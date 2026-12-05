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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2405_14719.MultistageSetting

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Decision-Focused Regret Loss and Recurrent DFF Rollout Architecture (Algorithm 1)

Formalization of Section 2 (`Decision-Focused Learning`, Equation (2)) and Section 3
(`Decision-Focused Forecasting`, Figure 1 and Algorithm 1) of Egon Peršak and Miguel F. Anjos,
*"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture"*,
`arXiv:2405.14719`:

1. **Decision-focused regret loss**: regret loss `decisionRegret`, non-negativity
   `decisionRegret_nonneg`, global minimization at exact forecasts
   `isMinOn_decisionRegret_of_eq`, and Fréchet-derivative equivalence between regret and raw
   downstream objective (`hasFDerivAt_decisionRegret_iff`,
   `differentiableAt_decisionRegret_iff`, `fderiv_decisionRegret_eq`).
2. **Sliding-window subtask partitioning**: sliding-window start set `subtaskStartFinset` with
   exact cardinality `H - h - l + 1` (`card_subtaskStartFinset`), lookback/forward bounds, and
   the battery-storage benchmark count `41953` (`H = 42048, h = l = 48`).
3. **Recurrent DFF rollout and Algorithm 1 forward/backward pass**: recurrent state and decision
   sequences `dffStateSeq` and `dffDecisionSeq` (bridged to `Dynamics.paramStateRollout` and
   `Dynamics.paramStageDecision`), strict forecast causality, multistage feasibility preservation
   (`dffDecisionSeq_mem_multistageFeasibleSet`), additive subtask loss `dffSubtaskLoss`,
   backward-index reversal identity (`dffBackwardSum_eq_dffSubtaskLoss`,
   `dffBackwardOmegaSum_eq_dffSubtaskLoss`), minibatch empirical loss `dffBatchLoss`, Fréchet
   derivatives (`hasFDerivAt_dffSubtaskLoss`, `hasFDerivAt_dffBatchLoss`,
   `hasFDerivAt_dffBatchLoss_backward`), and gradient-descent weight update `dffWeightStep`.

## Main declarations

- `Papers.arxiv_2405_14719.decisionRegret`,
  `Papers.arxiv_2405_14719.decisionRegret_self`,
  `Papers.arxiv_2405_14719.decisionRegret_nonneg`,
  `Papers.arxiv_2405_14719.isMinOn_decisionRegret_of_eq`,
  `Papers.arxiv_2405_14719.hasFDerivAt_decisionRegret_iff`,
  `Papers.arxiv_2405_14719.differentiableAt_decisionRegret_iff`,
  `Papers.arxiv_2405_14719.fderiv_decisionRegret_eq`.
- `Papers.arxiv_2405_14719.subtaskStartFinset`,
  `Papers.arxiv_2405_14719.mem_subtaskStartFinset_iff`,
  `Papers.arxiv_2405_14719.card_subtaskStartFinset`,
  `Papers.arxiv_2405_14719.card_subtaskStartFinset_batteryStorage_benchmark`.
- `Papers.arxiv_2405_14719.dffStateSeq`,
  `Papers.arxiv_2405_14719.dffDecisionSeq`,
  `Papers.arxiv_2405_14719.dffStateSeq_eq_paramStateRollout`,
  `Papers.arxiv_2405_14719.dffDecisionSeq_eq_paramStageDecision`,
  `Papers.arxiv_2405_14719.dffStateSeq_congr_forecast`,
  `Papers.arxiv_2405_14719.dffDecisionSeq_congr_forecast`,
  `Papers.arxiv_2405_14719.dffDecisionSeq_mem_multistageFeasibleSet`.
- `Papers.arxiv_2405_14719.dffSubtaskLoss`,
  `Papers.arxiv_2405_14719.dffBackwardSum_eq_dffSubtaskLoss`,
  `Papers.arxiv_2405_14719.dffBackwardOmegaSum_eq_dffSubtaskLoss`,
  `Papers.arxiv_2405_14719.hasFDerivAt_dffSubtaskLoss`,
  `Papers.arxiv_2405_14719.dffBatchLoss`,
  `Papers.arxiv_2405_14719.hasFDerivAt_dffBatchLoss`,
  `Papers.arxiv_2405_14719.hasFDerivAt_dffBatchLoss_backward`,
  `Papers.arxiv_2405_14719.dffWeightStep`.

## Source correspondence

In `main.tex`:
- Section 2 (`Decision-Focused Learning`, Equation (2)): `decisionRegret`,
  `decisionRegret_nonneg`, `isMinOn_decisionRegret_of_eq`, `hasFDerivAt_decisionRegret_iff`,
  `fderiv_decisionRegret_eq`.
- Section 3 (`Decision-Focused Forecasting`, , ):
  `subtaskStartFinset`, `card_subtaskStartFinset`, `dffStateSeq`, `dffDecisionSeq`,
  `dffDecisionSeq_mem_multistageFeasibleSet`, `dffSubtaskLoss`,
  `dffBackwardSum_eq_dffSubtaskLoss`, `dffBatchLoss`, `hasFDerivAt_dffBatchLoss`,
  `dffWeightStep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14719

/-! ### 1. Decision-focused learning and regret loss -/

section DecisionRegret

/-- Decision-focused regret loss `F (xStar θHat) θTrue - F (xStar θTrue) θTrue` measuring the
downstream objective suboptimality incurred by acting on predicted parameters `θHat` instead of true
parameters `θTrue`. -/
def decisionRegret {Plan Param : Type*} (F : Plan → Param → ℝ) (xStar : Param → Plan)
    (θHat θTrue : Param) : ℝ :=
  F (xStar θHat) θTrue - F (xStar θTrue) θTrue

theorem decisionRegret_def {Plan Param : Type*} (F : Plan → Param → ℝ) (xStar : Param → Plan)
    (θHat θTrue : Param) :
    decisionRegret F xStar θHat θTrue = F (xStar θHat) θTrue - F (xStar θTrue) θTrue := rfl

@[simp, grind =]
lemma decisionRegret_self {Plan Param : Type*} (F : Plan → Param → ℝ) (xStar : Param → Plan)
    (θ : Param) : decisionRegret F xStar θ θ = 0 := sub_self _

/-- **Non-negativity of decision regret**: when `xStar θTrue` minimizes `x ↦ F x θTrue` over `S`
and the predicted decision `xStar θHat` belongs to `S`, `0 ≤ decisionRegret F xStar θHat θTrue`. -/
theorem decisionRegret_nonneg {Plan Param : Type*} {F : Plan → Param → ℝ} {xStar : Param → Plan}
    {S : Set Plan} {θHat θTrue : Param} (hmem : xStar θHat ∈ S)
    (hmin : IsMinOn (fun x ↦ F x θTrue) S (xStar θTrue)) :
    0 ≤ decisionRegret F xStar θHat θTrue :=
  sub_nonneg.mpr (isMinOn_iff.mp hmin (xStar θHat) hmem)

/-- **Global regret optimality of exact forecasts**: if `xStar θTrue` minimizes `x ↦ F x θTrue` on
`S` and `xStar (forecast w) ∈ S` for all `w ∈ Wset`, then any parameter vector `w₀` achieving
`forecast w₀ = θTrue` minimizes `w ↦ decisionRegret F xStar (forecast w) θTrue` on `Wset`. -/
theorem isMinOn_decisionRegret_of_eq {W Plan Param : Type*} {F : Plan → Param → ℝ}
    {xStar : Param → Plan} {S : Set Plan} {forecast : W → Param} {Wset : Set W}
    {θTrue : Param} {w₀ : W}
    (hmin : IsMinOn (fun x ↦ F x θTrue) S (xStar θTrue))
    (hfeas : ∀ w ∈ Wset, xStar (forecast w) ∈ S)
    (hw₀ : forecast w₀ = θTrue) :
    IsMinOn (fun w ↦ decisionRegret F xStar (forecast w) θTrue) Wset w₀ := by
  intro w hw; simp only [hw₀, decisionRegret_self]
  exact decisionRegret_nonneg (hfeas w hw) hmin

/-- **Fréchet-derivative equivalence of regret and raw objective**: because the oracle value
`F (xStar θTrue) θTrue` is independent of model weights `w : W`, the regret loss has Fréchet
derivative `G` at `w₀` if and only if the raw downstream objective
`w ↦ F (xStar (forecast w)) θTrue` has Fréchet derivative `G` at `w₀`. -/
theorem hasFDerivAt_decisionRegret_iff {W Plan Param : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Plan → Param → ℝ) (xStar : Param → Plan) (forecast : W → Param)
    (θTrue : Param) (G : W →L[ℝ] ℝ) (w₀ : W) :
    HasFDerivAt (fun w ↦ decisionRegret F xStar (forecast w) θTrue) G w₀ ↔
      HasFDerivAt (fun w ↦ F (xStar (forecast w)) θTrue) G w₀ := by
  constructor
  · intro hr
    simpa only [decisionRegret_def, sub_add_cancel, add_zero] using
      hr.fun_add (hasFDerivAt_const (F (xStar θTrue) θTrue) w₀)
  · intro hf
    simpa only [decisionRegret_def, sub_zero] using
      hf.fun_sub (hasFDerivAt_const (F (xStar θTrue) θTrue) w₀)

/-- Differentiability equivalence between regret loss and raw downstream objective with respect to
model weights `w : W`. -/
theorem differentiableAt_decisionRegret_iff {W Plan Param : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Plan → Param → ℝ) (xStar : Param → Plan) (forecast : W → Param)
    (θTrue : Param) (w₀ : W) :
    DifferentiableAt ℝ (fun w ↦ decisionRegret F xStar (forecast w) θTrue) w₀ ↔
      DifferentiableAt ℝ (fun w ↦ F (xStar (forecast w)) θTrue) w₀ :=
  ⟨fun h ↦ ((hasFDerivAt_decisionRegret_iff F xStar forecast θTrue _ w₀).mp h.hasFDerivAt)
      |>.differentiableAt,
   fun h ↦ ((hasFDerivAt_decisionRegret_iff F xStar forecast θTrue _ w₀).mpr h.hasFDerivAt)
      |>.differentiableAt⟩

/-- Equality of Fréchet derivatives of regret loss and raw downstream objective with respect to
model weights `w : W`. -/
theorem fderiv_decisionRegret_eq {W Plan Param : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Plan → Param → ℝ) (xStar : Param → Plan) (forecast : W → Param)
    (θTrue : Param) (w₀ : W) :
    fderiv ℝ (fun w ↦ decisionRegret F xStar (forecast w) θTrue) w₀ =
      fderiv ℝ (fun w ↦ F (xStar (forecast w)) θTrue) w₀ := by
  by_cases h : DifferentiableAt ℝ (fun w ↦ F (xStar (forecast w)) θTrue) w₀
  · exact ((hasFDerivAt_decisionRegret_iff F xStar forecast θTrue _ w₀).mpr h.hasFDerivAt).fderiv
  · have h' : ¬ DifferentiableAt ℝ (fun w ↦ decisionRegret F xStar (forecast w) θTrue) w₀ :=
      mt (differentiableAt_decisionRegret_iff F xStar forecast θTrue w₀).mp h
    rw [fderiv_zero_of_not_differentiableAt h', fderiv_zero_of_not_differentiableAt h]

end DecisionRegret

/-! ### 2. Sliding-window subtask partitioning -/

section SubtaskPartition

/-- Sliding-window subtask start offsets `Finset.Icc l (H - h)` for a series of length `H`,
planning/subtask horizon `h`, and lookback context window `l`. -/
def subtaskStartFinset (H h l : ℕ) : Finset ℕ := Finset.Icc l (H - h)

theorem subtaskStartFinset_def (H h l : ℕ) :
    subtaskStartFinset H h l = Finset.Icc l (H - h) := rfl

@[simp, grind =]
lemma mem_subtaskStartFinset_iff_le {H h l τ : ℕ} :
    τ ∈ subtaskStartFinset H h l ↔ l ≤ τ ∧ τ ≤ H - h := Finset.mem_Icc

/-- Guarded membership characterization of `subtaskStartFinset H h l` when `h ≤ H`: start index `τ`
admits `l` lookback stages (`l ≤ τ`) and `h` forward subtask stages (`τ + h ≤ H`). -/
theorem mem_subtaskStartFinset_iff {H h l τ : ℕ} (hh : h ≤ H) :
    τ ∈ subtaskStartFinset H h l ↔ l ≤ τ ∧ τ + h ≤ H := by
  rw [mem_subtaskStartFinset_iff_le]; omega

/-- Every lookback offset `τ - l + j` (`j < l`) for a valid subtask start `τ` precedes `τ`
strictly. -/
theorem lookback_lt_of_mem_subtaskStartFinset {H h l τ j : ℕ}
    (hτ : τ ∈ subtaskStartFinset H h l) (hj : j < l) : τ - l + j < τ := by
  rw [mem_subtaskStartFinset_iff_le] at hτ; omega

/-- Every forward subtask stage `τ + i` (`i < h`) for a valid subtask start `τ` lies strictly inside
the series horizon `H` whenever `h ≤ H`. -/
theorem stage_lt_of_mem_subtaskStartFinset {H h l τ i : ℕ} (hh : h ≤ H)
    (hτ : τ ∈ subtaskStartFinset H h l) (hi : i < h) : τ + i < H := by
  rw [mem_subtaskStartFinset_iff hh] at hτ; omega

/-- **Exact sliding-window subtask count**: whenever `h + l ≤ H`, partitioning a series of length
`H` with planning/subtask horizon `h` and lookback horizon `l` yields `H - h - l + 1` subtasks. -/
theorem card_subtaskStartFinset {H h l : ℕ} (hhl : h + l ≤ H) :
    (subtaskStartFinset H h l).card = H - h - l + 1 := by
  rw [subtaskStartFinset_def, Nat.card_Icc]; omega

/-- Whenever `h + l ≤ H`, the sliding-window subtask start set is non-empty
(`l ∈ subtaskStartFinset H h l`). -/
theorem nonempty_subtaskStartFinset {H h l : ℕ} (hhl : h + l ≤ H) :
    (subtaskStartFinset H h l).Nonempty :=
  ⟨l, mem_subtaskStartFinset_iff_le.mpr ⟨le_rfl, by omega⟩⟩

/-- **Hourly electricity-price training subtask count**: `0.8 * 6 * 365 * 24 = 42048` hourly
observations with planning horizon `h = 48` and lookback window `l = 48` partition into `41953`
sliding-window subtasks. -/
theorem card_subtaskStartFinset_batteryStorage_benchmark :
    (subtaskStartFinset 42048 48 48).card = 41953 := by
  rw [card_subtaskStartFinset (by omega)]

end SubtaskPartition

/-! ### 3. Recurrent DFF forward rollout, subtask loss, and minibatch step -/

section DFFRollout
open PaperLib
variable {X S U Z W Θ : Type*}

/-- Recurrent DFF state rollout starting at subtask stage `ψ₀` from initial state `sInit : S` under
state readout `proj : X → S`, differentiable optimization layer `optLayer : ℕ → S × U → X`,
forecasting model `forecast : Z → W → U`, context series `z : ℕ → Z`, and weights `w : W`. -/
def dffStateSeq (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) : S :=
  Dynamics.paramStateRollout proj (fun i ↦ optLayer (ψ₀ + i)) sInit
    (fun i w' ↦ forecast (z (ψ₀ + i)) w') k w

theorem dffStateSeq_def (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffStateSeq proj optLayer forecast z ψ₀ sInit k w =
      Dynamics.stateRollout (fun i s u ↦ proj (optLayer (ψ₀ + i) (s, u))) sInit
        (fun i ↦ forecast (z (ψ₀ + i)) w) k := rfl

/-- Identification of `dffStateSeq` with `Dynamics.paramStateRollout`. -/
theorem dffStateSeq_eq_paramStateRollout (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffStateSeq proj optLayer forecast z ψ₀ sInit k w =
      Dynamics.paramStateRollout proj (fun i ↦ optLayer (ψ₀ + i)) sInit
        (fun i w' ↦ forecast (z (ψ₀ + i)) w') k w := rfl

@[simp, grind =]
lemma dffStateSeq_zero (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w : W) :
    dffStateSeq proj optLayer forecast z ψ₀ sInit 0 w = sInit := rfl

@[simp, grind =]
lemma dffStateSeq_succ (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffStateSeq proj optLayer forecast z ψ₀ sInit (k + 1) w =
      proj (optLayer (ψ₀ + k)
        (dffStateSeq proj optLayer forecast z ψ₀ sInit k w, forecast (z (ψ₀ + k)) w)) := rfl

/-- Recurrent DFF stage decision `optLayer (ψ₀ + k) (dffStateSeq ..., forecast (z (ψ₀ + k)) w)` at
subtask step `k`. -/
def dffDecisionSeq (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) : X :=
  Dynamics.paramStageDecision proj (fun i ↦ optLayer (ψ₀ + i)) sInit
    (fun i w' ↦ forecast (z (ψ₀ + i)) w') k w

theorem dffDecisionSeq_def (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffDecisionSeq proj optLayer forecast z ψ₀ sInit k w =
      optLayer (ψ₀ + k)
        (dffStateSeq proj optLayer forecast z ψ₀ sInit k w, forecast (z (ψ₀ + k)) w) := rfl

/-- Identification of `dffDecisionSeq` with `Dynamics.paramStageDecision`. -/
theorem dffDecisionSeq_eq_paramStageDecision (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffDecisionSeq proj optLayer forecast z ψ₀ sInit k w =
      Dynamics.paramStageDecision proj (fun i ↦ optLayer (ψ₀ + i)) sInit
        (fun i w' ↦ forecast (z (ψ₀ + i)) w') k w := rfl

/-- Identification of `dffDecisionSeq` with `Dynamics.rolledOutOutput` along the DFF state
transition law. -/
theorem dffDecisionSeq_eq_rolledOutOutput (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffDecisionSeq proj optLayer forecast z ψ₀ sInit k w =
      Dynamics.rolledOutOutput (fun i s u ↦ optLayer (ψ₀ + i) (s, u))
        (fun i s u ↦ proj (optLayer (ψ₀ + i) (s, u))) sInit
        (fun i ↦ forecast (z (ψ₀ + i)) w) k := rfl

/-- The state entering step `k + 1` is the state projection of the step-`k` decision. -/
theorem dffStateSeq_succ_eq_proj_dffDecisionSeq (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffStateSeq proj optLayer forecast z ψ₀ sInit (k + 1) w =
      proj (dffDecisionSeq proj optLayer forecast z ψ₀ sInit k w) := rfl

@[simp, grind =]
lemma dffDecisionSeq_zero (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (w : W) :
    dffDecisionSeq proj optLayer forecast z ψ₀ sInit 0 w =
      optLayer ψ₀ (sInit, forecast (z ψ₀) w) := by simp [dffDecisionSeq]

/-- Recursive one-step relation for `dffDecisionSeq`: the decision at step `k + 1` takes as state
input the projected decision `proj (dffDecisionSeq ... k w)` from step `k` together with the fresh
forecast `forecast (z (ψ₀ + (k + 1))) w`. -/
theorem dffDecisionSeq_succ (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (k : ℕ) (w : W) :
    dffDecisionSeq proj optLayer forecast z ψ₀ sInit (k + 1) w =
      optLayer (ψ₀ + (k + 1))
        (proj (dffDecisionSeq proj optLayer forecast z ψ₀ sInit k w),
          forecast (z (ψ₀ + (k + 1))) w) := rfl

/-- **Strict forecast causality of `dffStateSeq`**: the state entering step `k` depends only on
forecasts produced at strictly earlier steps `j < k`. -/
theorem dffStateSeq_congr_forecast {proj : X → S} {optLayer : ℕ → S × U → X}
    {forecast₁ forecast₂ : Z → W → U} {z₁ z₂ : ℕ → Z} {ψ₀ : ℕ} {sInit : S}
    {k : ℕ} {w₁ w₂ : W}
    (hf : ∀ j < k, forecast₁ (z₁ (ψ₀ + j)) w₁ = forecast₂ (z₂ (ψ₀ + j)) w₂) :
    dffStateSeq proj optLayer forecast₁ z₁ ψ₀ sInit k w₁ =
      dffStateSeq proj optLayer forecast₂ z₂ ψ₀ sInit k w₂ :=
  Dynamics.stateRollout_congr_control hf

/-- **Causal forecast dependence of `dffDecisionSeq`**: the decision at step `k` depends only on
forecasts at steps `j ≤ k` (directly at `j = k`, and recursively through earlier states for
`j < k`). -/
theorem dffDecisionSeq_congr_forecast {proj : X → S} {optLayer : ℕ → S × U → X}
    {forecast₁ forecast₂ : Z → W → U} {z₁ z₂ : ℕ → Z} {ψ₀ : ℕ} {sInit : S}
    {k : ℕ} {w₁ w₂ : W}
    (hf : ∀ j ≤ k, forecast₁ (z₁ (ψ₀ + j)) w₁ = forecast₂ (z₂ (ψ₀ + j)) w₂) :
    dffDecisionSeq proj optLayer forecast₁ z₁ ψ₀ sInit k w₁ =
      dffDecisionSeq proj optLayer forecast₂ z₂ ψ₀ sInit k w₂ := by
  rw [dffDecisionSeq_eq_rolledOutOutput, dffDecisionSeq_eq_rolledOutOutput]
  exact Dynamics.rolledOutOutput_congr_control hf

/-- Time-shift property of `dffStateSeq`: advancing `m + n` steps from `(ψ₀, sInit)` equals
advancing `n` steps from `(ψ₀ + m, dffStateSeq ... ψ₀ sInit m w)`. -/
theorem dffStateSeq_add (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (m n : ℕ) (w : W) :
    dffStateSeq proj optLayer forecast z ψ₀ sInit (m + n) w =
      dffStateSeq proj optLayer forecast z (ψ₀ + m)
        (dffStateSeq proj optLayer forecast z ψ₀ sInit m w) n w := by
  rw [dffStateSeq_def, Dynamics.stateRollout_add, dffStateSeq_def, dffStateSeq_def]
  exact Dynamics.stateRollout_congr
    (fun j _ ↦ by funext s u; rw [Nat.add_assoc])
    (fun j _ ↦ by rw [Nat.add_assoc])

/-- Time-shift property of `dffDecisionSeq` along `m + n`. -/
theorem dffDecisionSeq_add (proj : X → S) (optLayer : ℕ → S × U → X) (forecast : Z → W → U)
    (z : ℕ → Z) (ψ₀ : ℕ) (sInit : S) (m n : ℕ) (w : W) :
    dffDecisionSeq proj optLayer forecast z ψ₀ sInit (m + n) w =
      dffDecisionSeq proj optLayer forecast z (ψ₀ + m)
        (dffStateSeq proj optLayer forecast z ψ₀ sInit m w) n w := by
  simp only [dffDecisionSeq_def, dffStateSeq_add, Nat.add_assoc]

/-- Along a finite horizon `h`, the trajectory helper `trajPrevState` evaluated on `dffDecisionSeq`
recovers `dffStateSeq` at every stage `i : Fin h`. -/
theorem trajPrevState_dffDecisionSeq_eq_dffStateSeq (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ h : ℕ) (sInit : S) (w : W) (i : Fin h) :
    trajPrevState proj sInit
        (fun j : Fin h ↦ dffDecisionSeq proj optLayer forecast z ψ₀ sInit j.val w) i =
      dffStateSeq proj optLayer forecast z ψ₀ sInit i.val w := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k =>
    simp only [trajPrevState_def, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rfl

/-- Invariance of `S₀` along `dffStateSeq` whenever `sInit ∈ S₀` and `proj (optLayer k (s, u)) ∈ S₀`
for all `s ∈ S₀` and `u : U`. -/
theorem dffStateSeq_mem_of_invariant {S₀ : Set S} {proj : X → S} {optLayer : ℕ → S × U → X}
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ) {sInit : S} (k : ℕ) (w : W)
    (hs₀ : sInit ∈ S₀)
    (hinv : ∀ m, ∀ s ∈ S₀, ∀ u, proj (optLayer m (s, u)) ∈ S₀) :
    dffStateSeq proj optLayer forecast z ψ₀ sInit k w ∈ S₀ := by
  induction k with
  | zero => exact hs₀
  | succ k ih =>
    rw [dffStateSeq_succ]
    exact hinv (ψ₀ + k) _ ih (forecast (z (ψ₀ + k)) w)

/-- **Multistage feasibility preservation of the recurrent DFF rollout**: if `sInit ∈ S₀` and the
optimization layer produces feasible decisions preserving `S₀` (`optLayer k (s, u) ∈ 𝒳 k s` and
`proj (optLayer k (s, u)) ∈ S₀` for all `s ∈ S₀` and `u : U`), then for every subtask horizon `h`,
the rolled-out decision trajectory `i ↦ dffDecisionSeq ... i.val w` belongs to
`multistageFeasibleSet proj 𝒳 sInit ψ₀ h`. -/
theorem dffDecisionSeq_mem_multistageFeasibleSet {S₀ : Set S} {proj : X → S}
    {𝒳 : ℕ → S → Set X} {optLayer : ℕ → S × U → X}
    (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ h : ℕ) {sInit : S} (w : W)
    (hs₀ : sInit ∈ S₀)
    (hopt : ∀ k, ∀ s ∈ S₀, ∀ u, optLayer k (s, u) ∈ 𝒳 k s ∧ proj (optLayer k (s, u)) ∈ S₀) :
    (fun i : Fin h ↦ dffDecisionSeq proj optLayer forecast z ψ₀ sInit i.val w) ∈
      multistageFeasibleSet proj 𝒳 sInit ψ₀ h := by
  intro i
  rw [trajPrevState_dffDecisionSeq_eq_dffStateSeq]
  have hs : dffStateSeq proj optLayer forecast z ψ₀ sInit i.val w ∈ S₀ :=
    dffStateSeq_mem_of_invariant forecast z ψ₀ i.val w hs₀ fun m s hs u ↦ (hopt m s hs u).2
  exact (hopt (ψ₀ + i.val) _ hs (forecast (z (ψ₀ + i.val)) w)).1

/-- Projected states of `dffDecisionSeq` remain in `S₀` at every step `k` when `S₀` is invariant. -/
theorem proj_dffDecisionSeq_mem_of_invariant {S₀ : Set S} {proj : X → S}
    {optLayer : ℕ → S × U → X} (forecast : Z → W → U) (z : ℕ → Z) (ψ₀ : ℕ)
    {sInit : S} (k : ℕ) (w : W) (hs₀ : sInit ∈ S₀)
    (hinv : ∀ m, ∀ s ∈ S₀, ∀ u, proj (optLayer m (s, u)) ∈ S₀) :
    proj (dffDecisionSeq proj optLayer forecast z ψ₀ sInit k w) ∈ S₀ := by
  rw [← dffStateSeq_succ_eq_proj_dffDecisionSeq proj optLayer forecast z ψ₀ sInit k w]
  exact dffStateSeq_mem_of_invariant forecast z ψ₀ (k + 1) w hs₀ hinv

/-- Subtask loss `∑ i : Fin h, f (dffDecisionSeq ... i.val w) (θ (ψ₀ + i.val))` of a recurrent DFF
rollout over `h` stages starting at `ψ₀` evaluated against true realized parameters `θ : ℕ → Θ`. -/
def dffSubtaskLoss (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (ψ₀ h : ℕ) (sInit : S) (w : W) : ℝ :=
  ∑ i : Fin h, f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit i.val w) (θ (ψ₀ + i.val))

theorem dffSubtaskLoss_def (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (ψ₀ h : ℕ) (sInit : S) (w : W) :
    dffSubtaskLoss f proj optLayer forecast z θ ψ₀ h sInit w =
      ∑ i : Fin h,
        f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit i.val w) (θ (ψ₀ + i.val)) := rfl

/-- Identification of `dffSubtaskLoss` with `horizonObjective` applied to the rolled-out DFF
decisions and realized parameter window `i ↦ θ (ψ₀ + i.val)`. -/
theorem dffSubtaskLoss_eq_horizonObjective (f : X → Θ → ℝ) (proj : X → S)
    (optLayer : ℕ → S × U → X) (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ)
    (ψ₀ h : ℕ) (sInit : S) (w : W) :
    dffSubtaskLoss f proj optLayer forecast z θ ψ₀ h sInit w =
      horizonObjective f
        (fun i : Fin h ↦ dffDecisionSeq proj optLayer forecast z ψ₀ sInit i.val w)
        (fun i : Fin h ↦ θ (ψ₀ + i.val)) := rfl

@[simp, grind =]
lemma dffSubtaskLoss_zero (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (ψ₀ : ℕ) (sInit : S) (w : W) :
    dffSubtaskLoss f proj optLayer forecast z θ ψ₀ 0 sInit w = 0 := by simp [dffSubtaskLoss]

/-- Dynamic-programming stage decomposition of `dffSubtaskLoss` over horizon `h + 1`: stage `ψ₀`
cost plus `dffSubtaskLoss` over horizon `h` starting at `(ψ₀ + 1, proj x_{ψ₀})`. -/
theorem dffSubtaskLoss_succ (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (ψ₀ h : ℕ) (sInit : S) (w : W) :
    dffSubtaskLoss f proj optLayer forecast z θ ψ₀ (h + 1) sInit w =
      f (optLayer ψ₀ (sInit, forecast (z ψ₀) w)) (θ ψ₀) +
        dffSubtaskLoss f proj optLayer forecast z θ (ψ₀ + 1) h
          (proj (optLayer ψ₀ (sInit, forecast (z ψ₀) w))) w := by
  rw [dffSubtaskLoss_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, dffDecisionSeq_zero, Nat.add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hshift := dffDecisionSeq_add proj optLayer forecast z ψ₀ sInit 1 j.val w
  rw [Nat.add_comm 1 j.val] at hshift
  simp only [Fin.val_succ, hshift, dffStateSeq_succ, Nat.add_zero, dffStateSeq_zero]
  rw [show ψ₀ + (j.val + 1) = ψ₀ + 1 + j.val by omega]

/-- **Backward-index reversal identity**: summing stage costs backward along `h - 1 - i.val` for
`i : Fin h` equals the forward subtask loss `dffSubtaskLoss`. -/
theorem dffBackwardSum_eq_dffSubtaskLoss (f : X → Θ → ℝ) (proj : X → S)
    (optLayer : ℕ → S × U → X) (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ)
    (ψ₀ h : ℕ) (sInit : S) (w : W) :
    (∑ i : Fin h,
      f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit (h - 1 - i.val) w)
        (θ (ψ₀ + (h - 1 - i.val)))) =
      dffSubtaskLoss f proj optLayer forecast z θ ψ₀ h sInit w := by
  rw [dffSubtaskLoss_def]
  have hcongr :
      (∑ i : Fin h,
        f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit (h - 1 - i.val) w)
          (θ (ψ₀ + (h - 1 - i.val)))) =
      ∑ i : Fin h,
        f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit (Fin.revPerm i).val w)
          (θ (ψ₀ + (Fin.revPerm i).val)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrev : h - 1 - i.val = (Fin.revPerm i).val := by rw [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hrev]
  rw [hcongr]
  exact Equiv.sum_comp Fin.revPerm fun j : Fin h ↦
    f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit j.val w) (θ (ψ₀ + j.val))

/-- Terminal-stage `ω = ψ₀ + h - 1` form of the backward sum identity, matching `ω - i.val` stage
indexing directly. -/
theorem dffBackwardOmegaSum_eq_dffSubtaskLoss (f : X → Θ → ℝ) (proj : X → S)
    (optLayer : ℕ → S × U → X) (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ)
    (ψ₀ h : ℕ) (sInit : S) (w : W) :
    let ω := ψ₀ + h - 1
    (∑ i : Fin h,
      f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit (h - 1 - i.val) w)
        (θ (ω - i.val))) =
      dffSubtaskLoss f proj optLayer forecast z θ ψ₀ h sInit w := by
  intro ω; rw [← dffBackwardSum_eq_dffSubtaskLoss]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hω : ω - i.val = ψ₀ + (h - 1 - i.val) := by have := i.isLt; omega
  rw [hω]

/-- Minibatch empirical DFF loss
`(B.card : ℝ)⁻¹ * ∑ b ∈ B, dffSubtaskLoss ... (t + b) h (sInitBatch b) w` averaged over a subtask
batch `B : Finset ℕ`. -/
noncomputable def dffBatchLoss (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (t h : ℕ) (B : Finset ℕ)
    (sInitBatch : ℕ → S) (w : W) : ℝ :=
  (B.card : ℝ)⁻¹ *
    ∑ b ∈ B, dffSubtaskLoss f proj optLayer forecast z θ (t + b) h (sInitBatch b) w

theorem dffBatchLoss_def (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (t h : ℕ) (B : Finset ℕ)
    (sInitBatch : ℕ → S) (w : W) :
    dffBatchLoss f proj optLayer forecast z θ t h B sInitBatch w =
      (B.card : ℝ)⁻¹ *
        ∑ b ∈ B, dffSubtaskLoss f proj optLayer forecast z θ (t + b) h (sInitBatch b) w := rfl

@[simp, grind =]
lemma dffBatchLoss_empty (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (t h : ℕ)
    (sInitBatch : ℕ → S) (w : W) :
    dffBatchLoss f proj optLayer forecast z θ t h ∅ sInitBatch w = 0 := by simp [dffBatchLoss]

@[simp, grind =]
lemma dffBatchLoss_singleton (f : X → Θ → ℝ) (proj : X → S) (optLayer : ℕ → S × U → X)
    (forecast : Z → W → U) (z : ℕ → Z) (θ : ℕ → Θ) (t h b : ℕ)
    (sInitBatch : ℕ → S) (w : W) :
    dffBatchLoss f proj optLayer forecast z θ t h {b} sInitBatch w =
      dffSubtaskLoss f proj optLayer forecast z θ (t + b) h (sInitBatch b) w := by
  simp [dffBatchLoss]

end DFFRollout

section DFFCalculus
variable {X S U Z W Θ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Stagewise additive Fréchet derivative of `dffSubtaskLoss`**: if each stage cost
`w ↦ f (dffDecisionSeq ... i.val w) (θ (ψ₀ + i.val))` has Fréchet derivative `G i` at `w₀`, then
`dffSubtaskLoss` has Fréchet derivative `∑ i : Fin h, G i` at `w₀`. -/
theorem hasFDerivAt_dffSubtaskLoss {f : X → Θ → ℝ} {proj : X → S} {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ} {ψ₀ h : ℕ} {sInit : S}
    {G : Fin h → W →L[ℝ] ℝ} {w₀ : W}
    (hG : ∀ i : Fin h,
      HasFDerivAt
        (fun w ↦ f (dffDecisionSeq proj optLayer forecast z ψ₀ sInit i.val w) (θ (ψ₀ + i.val)))
        (G i) w₀) :
    HasFDerivAt (dffSubtaskLoss f proj optLayer forecast z θ ψ₀ h sInit)
      (∑ i : Fin h, G i) w₀ :=
  HasFDerivAt.fun_sum fun i _ ↦ hG i

/-- **Minibatch Fréchet derivative of `dffBatchLoss`**: if for every subtask index `b ∈ B`,
`dffSubtaskLoss ... (t + b) h (sInitBatch b)` has Fréchet derivative `G b` at `w₀`, then
`dffBatchLoss` has Fréchet derivative `(B.card : ℝ)⁻¹ • ∑ b ∈ B, G b` at `w₀`. -/
theorem hasFDerivAt_dffBatchLoss {f : X → Θ → ℝ} {proj : X → S} {optLayer : ℕ → S × U → X}
    {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ} {t h : ℕ} {B : Finset ℕ}
    {sInitBatch : ℕ → S} {G : ℕ → W →L[ℝ] ℝ} {w₀ : W}
    (hG : ∀ b ∈ B,
      HasFDerivAt (dffSubtaskLoss f proj optLayer forecast z θ (t + b) h (sInitBatch b))
        (G b) w₀) :
    HasFDerivAt (dffBatchLoss f proj optLayer forecast z θ t h B sInitBatch)
      ((B.card : ℝ)⁻¹ • ∑ b ∈ B, G b) w₀ := by
  have hsum : HasFDerivAt
      (fun w ↦ ∑ b ∈ B, dffSubtaskLoss f proj optLayer forecast z θ (t + b) h (sInitBatch b) w)
      (∑ b ∈ B, G b) w₀ :=
    HasFDerivAt.fun_sum hG
  let L : ℝ →L[ℝ] ℝ := (B.card : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hcomp : HasFDerivAt (dffBatchLoss f proj optLayer forecast z θ t h B sInitBatch)
      (L.comp (∑ b ∈ B, G b)) w₀ :=
    L.hasFDerivAt.comp w₀ hsum
  have hL : L.comp (∑ b ∈ B, G b) = (B.card : ℝ)⁻¹ • ∑ b ∈ B, G b := by ext v; rfl
  rwa [hL] at hcomp

/-- Backward-indexed minibatch Fréchet derivative of `dffBatchLoss` summing stage derivatives along
`h - 1 - i.val` for each `b ∈ B`. -/
theorem hasFDerivAt_dffBatchLoss_backward {f : X → Θ → ℝ} {proj : X → S}
    {optLayer : ℕ → S × U → X} {forecast : Z → W → U} {z : ℕ → Z} {θ : ℕ → Θ}
    {t h : ℕ} {B : Finset ℕ} {sInitBatch : ℕ → S} {G : ℕ → Fin h → W →L[ℝ] ℝ} {w₀ : W}
    (hG : ∀ b ∈ B, ∀ i : Fin h,
      HasFDerivAt
        (fun w ↦
          f (dffDecisionSeq proj optLayer forecast z (t + b) (sInitBatch b) (h - 1 - i.val) w)
            (θ (t + b + (h - 1 - i.val))))
        (G b i) w₀) :
    HasFDerivAt (dffBatchLoss f proj optLayer forecast z θ t h B sInitBatch)
      ((B.card : ℝ)⁻¹ • ∑ b ∈ B, ∑ i : Fin h, G b i) w₀ := by
  refine hasFDerivAt_dffBatchLoss fun b hb ↦ ?_
  have hback : HasFDerivAt
      (fun w ↦ ∑ i : Fin h,
        f (dffDecisionSeq proj optLayer forecast z (t + b) (sInitBatch b) (h - 1 - i.val) w)
          (θ (t + b + (h - 1 - i.val))))
      (∑ i : Fin h, G b i) w₀ :=
    HasFDerivAt.fun_sum fun i _ ↦ hG b hb i
  have heq :
      (fun w ↦ ∑ i : Fin h,
        f (dffDecisionSeq proj optLayer forecast z (t + b) (sInitBatch b) (h - 1 - i.val) w)
          (θ (t + b + (h - 1 - i.val)))) =
        dffSubtaskLoss f proj optLayer forecast z θ (t + b) h (sInitBatch b) := by
    funext w
    exact dffBackwardSum_eq_dffSubtaskLoss f proj optLayer forecast z θ (t + b) h (sInitBatch b) w
  rwa [heq] at hback

end DFFCalculus

section DFFWeightStep

/-- Gradient-descent weight update `w - η • grad` with learning rate `η : ℝ`. -/
def dffWeightStep {W : Type*} [AddCommGroup W] [Module ℝ W] (η : ℝ) (w grad : W) : W :=
  w - η • grad

theorem dffWeightStep_def {W : Type*} [AddCommGroup W] [Module ℝ W] (η : ℝ) :
    dffWeightStep (W := W) η = fun w grad ↦ w - η • grad := rfl

@[simp, grind =]
lemma dffWeightStep_apply {W : Type*} [AddCommGroup W] [Module ℝ W] (η : ℝ) (w grad : W) :
    dffWeightStep η w grad = w - η • grad := rfl

end DFFWeightStep

end Papers.arxiv_2405_14719
