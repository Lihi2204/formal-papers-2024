module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Hang Pham, Ariel Bachman,
   Bryan Boateng, Anirudha Majumdar, "Risk-Calibrated Human-Robot Interaction via Set-Valued
   Intent Prediction", arXiv:2403.15959 (v1), https://arxiv.org/abs/2403.15959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15959.SingleStep
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Multi-Step Risk Calibration, Causal Reconstruction, and OOD Multi-Risk Control

Formalizes sequence-level Learn-then-Test risk calibration, causal action-set reconstruction,
closed-loop trajectory coupling under set-valued interactive deployment, out-of-distribution
shift bounds, and multi-step multi-risk control (`subtex/approach.tex`, lines 177–301) of
`arXiv:2403.15959v1` under standard Lean axioms.

## Main declarations
- `seqOptimalAction`, `seqAggregatedScore`, `le_seqAggregatedScore_iff`,
  `seqAggregatedScore_congr_action`, `seqPredictedActionSet`, `causalPredictedActionSet`,
  `seqPredictedActionSet_eq_causalPredictedActionSet`
- `seqOptimalAction_mem_seqPredictedActionSet_iff`,
  `forall_le_aggregatedActionScore_iff_mem_predictedActionSet`,
  `forall_mem_predictedActionSet_iff_mem_causalPredictedActionSet`,
  `seqOptimalAction_mem_seqPredictedActionSet_iff_mem_causalPredictedActionSet`
- `seqMiscoverageEvent`, `seqMiscoverageLoss`, `seqMiscoverageRisk`,
  `seqMiscoverageRisk_seqPredictedActionSet_eq_causal`, `seqHelpEvent`, `seqHelpLoss`,
  `seqHelpRisk`, `seqOODEvent`, `stepOODEvent`, `seqOODEvent_subset_stepOODEvent`,
  `stepOODEvent_subset_seqMiscoverageEvent`
- `causalStateRollout`, `openLoopRolloutStates`, `nominalRolloutStates`, `nominalLiftedContext`,
  `rcipRolloutStates`, `rcipLiftedContext`, `rcipRolloutDeployments`,
  `rcipRollout_eq_nominalRollout_of_notMem_stepOODEvent`,
  `notMem_stepOODEvent_iff_forall_rcipRolloutDeployments_eq_some`
- `multiStep_singleRisk_control`, `multiStep_singleRisk_selector_control`,
  `multiStep_singleRisk_constAction_control`, `multiStep_singleRisk_rollout_control`
- `measureReal_union_le_of_populationRisk_indicator_le`, `multiStep_multiRisk_ood_control`,
  `multiStep_multiRisk_rollout_control`, `shiftAdjustedLevel`, `shiftAdjustedRiskLevels`,
  `multiStep_shiftAdjusted_calibration`, `multiStep_multiRisk_witness`

## Source correspondence
- `\label{eqn: sequence level score function knowno}`,
  `\label{eqn: sequence_causal_prediction_set_equality}` (`subtex/approach.tex:182-232`):
  `seqOptimalAction`, `seqAggregatedScore`, `seqPredictedActionSet`, `causalPredictedActionSet`,
  `seqPredictedActionSet_eq_causalPredictedActionSet`, `multiStep_singleRisk_control`.
- `\label{eqn: OOD_risk}`, `\label{eqn: union_bound}` (`subtex/approach.tex:237-270`):
  `seqOODEvent`, `stepOODEvent`, `rcipRolloutStates`, `rcipRolloutDeployments`,
  `measureReal_union_le_of_populationRisk_indicator_le`, `multiStep_multiRisk_ood_control`.
- Shift-adjusted calibration corollary (`subtex/approach.tex:299-301`): `shiftAdjustedLevel`,
  `shiftAdjustedRiskLevels`, `multiStep_shiftAdjusted_calibration`.

## Formalization Notes
- Shift-adjusted calibration (`subtex/approach.tex:299-301`): calibrating secondary risk `k` at
  `\alpha_k = \max(\alpha_k' - \alpha_1, 0)` yields union-bound ceiling `\max(\alpha_k', \alpha_1)`
  in general, attaining `\alpha_k'` under the admissibility condition `\alpha_1 \le \alpha_k'`
  (`multiStep_shiftAdjusted_calibration`). See `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2403_15959
open MeasureTheory PaperLib ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Sequence-Level Confidence and Causal Action-Set Reconstruction -/
section SequencePredictionSets
variable {Θ Ctx Z ActR : Type*} {T : ℕ}
/-- Sequence of step-wise optimal robot actions along lifted contexts and intents. -/
def seqOptimalAction (uStar : Fin T → Ctx → Z → ActR) (xTilde : Fin T → Ctx)
    (zBar : Fin T → Z) : Fin T → ActR := fun t ↦ uStar t (xTilde t) (zBar t)
lemma seqOptimalAction_def (uStar : Fin T → Ctx → Z → ActR) (xTilde : Fin T → Ctx)
    (zBar : Fin T → Z) :
    seqOptimalAction uStar xTilde zBar = fun t ↦ uStar t (xTilde t) (zBar t) := by rfl
@[simp] lemma seqOptimalAction_apply (uStar : Fin T → Ctx → Z → ActR) (xTilde : Fin T → Ctx)
    (zBar : Fin T → Z) (t : Fin T) :
    seqOptimalAction uStar xTilde zBar t = uStar t (xTilde t) (zBar t) := by rfl

section FintypeZ
variable [Fintype Z]
/-- Sequence-level aggregated confidence taking the minimum step-wise `aggregatedActionScore`. -/
noncomputable def seqAggregatedScore (hT : 0 < T) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (θ : Θ) (xTilde : Fin T → Ctx) (zBar : Fin T → Z) : ℝ :=
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  Finset.univ.inf' Finset.univ_nonempty
    (fun t ↦ aggregatedActionScore g (uStar t (xTilde t)) θ (xTilde t) (zBar t))
lemma seqAggregatedScore_def (hT : 0 < T) (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (θ : Θ) (xTilde : Fin T → Ctx) (zBar : Fin T → Z) :
    seqAggregatedScore hT g uStar θ xTilde zBar =
      have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
      Finset.univ.inf' Finset.univ_nonempty
        (fun t ↦ aggregatedActionScore g (uStar t (xTilde t)) θ (xTilde t) (zBar t)) := by rfl
lemma seqAggregatedScore_le (hT : 0 < T) (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (θ : Θ) (xTilde : Fin T → Ctx) (zBar : Fin T → Z) (t : Fin T) :
    seqAggregatedScore hT g uStar θ xTilde zBar ≤
      aggregatedActionScore g (uStar t (xTilde t)) θ (xTilde t) (zBar t) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  exact Finset.inf'_le _ (Finset.mem_univ t)
/-- Thresholding `seqAggregatedScore` at `lam` iff every step-wise score is at least `lam`. -/
@[simp] theorem le_seqAggregatedScore_iff (hT : 0 < T) {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {xTilde : Fin T → Ctx}
    {zBar : Fin T → Z} : lam ≤ seqAggregatedScore hT g uStar θ xTilde zBar ↔
      ∀ t : Fin T, lam ≤ aggregatedActionScore g (uStar t (xTilde t)) θ (xTilde t) (zBar t) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT; simp [seqAggregatedScore_def]
/-- Fiber invariance: intent sequences with equal `seqOptimalAction` have equal score. -/
theorem seqAggregatedScore_congr_action (hT : 0 < T) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (θ : Θ) (xTilde : Fin T → Ctx) {z₁ z₂ : Fin T → Z}
    (h : seqOptimalAction uStar xTilde z₁ = seqOptimalAction uStar xTilde z₂) :
    seqAggregatedScore hT g uStar θ xTilde z₁ = seqAggregatedScore hT g uStar θ xTilde z₂ := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  simp only [seqAggregatedScore_def]; refine Finset.inf'_congr Finset.univ_nonempty rfl fun t _ ↦
    aggregatedActionScore_congr_action g (uStar t (xTilde t)) θ (xTilde t) (congrFun h t)
lemma seqAggregatedScore_nonneg (hT : 0 < T) {g : Θ → Ctx → Z → ℝ}
    (uStar : Fin T → Ctx → Z → ActR) {θ : Θ} {xTilde : Fin T → Ctx}
    (hg : ∀ t z, 0 ≤ g θ (xTilde t) z) (zBar : Fin T → Z) :
    0 ≤ seqAggregatedScore hT g uStar θ xTilde zBar :=
  (le_seqAggregatedScore_iff hT).mpr fun t ↦
    aggregatedActionScore_nonneg (uStar t (xTilde t)) (hg t) (zBar t)
lemma seqAggregatedScore_le_one (hT : 0 < T) {g : Θ → Ctx → Z → ℝ}
    (uStar : Fin T → Ctx → Z → ActR) {θ : Θ} {xTilde : Fin T → Ctx}
    (hg : ∀ t, Finset.univ.IsSimplexWeightOn (g θ (xTilde t))) (zBar : Fin T → Z) :
    seqAggregatedScore hT g uStar θ xTilde zBar ≤ 1 :=
  (seqAggregatedScore_le hT g uStar θ xTilde zBar ⟨0, hT⟩).trans
    (aggregatedActionScore_le_one (uStar ⟨0, hT⟩ (xTilde ⟨0, hT⟩)) (hg ⟨0, hT⟩) (zBar ⟨0, hT⟩))
/-- Non-causal sequence-level predicted action set induced by `seqAggregatedScore`. -/
def seqPredictedActionSet (hT : 0 < T) (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (lam : ℝ) (θ : Θ) (xTilde : Fin T → Ctx) : Set (Fin T → ActR) :=
  {uBar | ∃ zBar : Fin T → Z,
    uBar = seqOptimalAction uStar xTilde zBar ∧ lam ≤ seqAggregatedScore hT g uStar θ xTilde zBar}
lemma seqPredictedActionSet_def (hT : 0 < T) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) (xTilde : Fin T → Ctx) :
    seqPredictedActionSet hT g uStar lam θ xTilde = {uBar | ∃ zBar : Fin T → Z,
      uBar = seqOptimalAction uStar xTilde zBar ∧
        lam ≤ seqAggregatedScore hT g uStar θ xTilde zBar} := by rfl
@[simp] lemma mem_seqPredictedActionSet_iff {hT : 0 < T} {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {xTilde : Fin T → Ctx}
    {uBar : Fin T → ActR} : uBar ∈ seqPredictedActionSet hT g uStar lam θ xTilde ↔
      ∃ zBar : Fin T → Z, uBar = seqOptimalAction uStar xTilde zBar ∧
        lam ≤ seqAggregatedScore hT g uStar θ xTilde zBar := by rfl
/-- Causally reconstructed Cartesian-product predicted action set over `t : Fin T`. -/
def causalPredictedActionSet (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (lam : ℝ) (θ : Θ) (xTilde : Fin T → Ctx) : Set (Fin T → ActR) :=
  {uBar | ∀ t : Fin T, uBar t ∈ predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t)}
lemma causalPredictedActionSet_def (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (lam : ℝ) (θ : Θ) (xTilde : Fin T → Ctx) : causalPredictedActionSet g uStar lam θ xTilde =
      {uBar | ∀ t : Fin T,
        uBar t ∈ predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t)} := by rfl
@[simp] lemma mem_causalPredictedActionSet_iff {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {xTilde : Fin T → Ctx}
    {uBar : Fin T → ActR} : uBar ∈ causalPredictedActionSet g uStar lam θ xTilde ↔
      ∀ t : Fin T, uBar t ∈ predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t) := by rfl
lemma causalPredictedActionSet_eq_pi (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (lam : ℝ) (θ : Θ) (xTilde : Fin T → Ctx) : causalPredictedActionSet g uStar lam θ xTilde =
      Set.univ.pi fun t : Fin T ↦ predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t) := by
  ext; simp
lemma finite_causalPredictedActionSet (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (lam : ℝ) (θ : Θ) (xTilde : Fin T → Ctx) :
    (causalPredictedActionSet g uStar lam θ xTilde).Finite := by
  rw [causalPredictedActionSet_eq_pi]
  exact Set.Finite.pi fun t ↦ finite_predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t)
/-- Exact equality between `seqPredictedActionSet` and `causalPredictedActionSet` (`0 < T`). -/
theorem seqPredictedActionSet_eq_causalPredictedActionSet (hT : 0 < T) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) (xTilde : Fin T → Ctx) :
    seqPredictedActionSet hT g uStar lam θ xTilde =
      causalPredictedActionSet g uStar lam θ xTilde := by
  ext uBar; simp only [mem_seqPredictedActionSet_iff, mem_causalPredictedActionSet_iff,
    le_seqAggregatedScore_iff hT, mem_predictedActionSet_iff]
  exact ⟨fun ⟨zBar, hu, hle⟩ t ↦ ⟨zBar t, congrFun hu t, hle t⟩,
    fun hall ↦ ⟨fun t ↦ (hall t).choose, funext fun t ↦ (hall t).choose_spec.1,
      fun t ↦ (hall t).choose_spec.2⟩⟩
/-- Coverage chain step 1: `seqOptimalAction ∈ seqPredictedActionSet ↔ lam ≤ seqAggregatedScore`. -/
theorem seqOptimalAction_mem_seqPredictedActionSet_iff (hT : 0 < T) {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {xTilde : Fin T → Ctx}
    {zBar : Fin T → Z} :
    seqOptimalAction uStar xTilde zBar ∈ seqPredictedActionSet hT g uStar lam θ xTilde ↔
      lam ≤ seqAggregatedScore hT g uStar θ xTilde zBar :=
  ⟨fun ⟨_, heq, hle⟩ ↦ (seqAggregatedScore_congr_action hT g uStar θ xTilde heq).symm ▸ hle,
    fun hle ↦ ⟨zBar, rfl, hle⟩⟩
/-- Coverage chain step 3: step-wise score bounds iff step-wise `predictedActionSet` membership. -/
theorem forall_le_aggregatedActionScore_iff_mem_predictedActionSet {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {xTilde : Fin T → Ctx}
    {zBar : Fin T → Z} :
    (∀ t : Fin T, lam ≤ aggregatedActionScore g (uStar t (xTilde t)) θ (xTilde t) (zBar t)) ↔
      ∀ t : Fin T,
        uStar t (xTilde t) (zBar t) ∈ predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t) :=
  forall_congr' fun _ ↦ uStar_mem_predictedActionSet_iff.symm
/-- Coverage chain step 4: step-wise membership iff
`seqOptimalAction ∈ causalPredictedActionSet`. -/
theorem forall_mem_predictedActionSet_iff_mem_causalPredictedActionSet {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {xTilde : Fin T → Ctx}
    {zBar : Fin T → Z} :
    (∀ t : Fin T,
        uStar t (xTilde t) (zBar t) ∈ predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t)) ↔
      seqOptimalAction uStar xTilde zBar ∈ causalPredictedActionSet g uStar lam θ xTilde := by rfl
/-- End-to-end equivalence of sequence-level and causal optimal-action coverage (`0 < T`). -/
theorem seqOptimalAction_mem_seqPredictedActionSet_iff_mem_causalPredictedActionSet (hT : 0 < T)
    {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ}
    {xTilde : Fin T → Ctx} {zBar : Fin T → Z} :
    seqOptimalAction uStar xTilde zBar ∈ seqPredictedActionSet hT g uStar lam θ xTilde ↔
      seqOptimalAction uStar xTilde zBar ∈ causalPredictedActionSet g uStar lam θ xTilde :=
  (seqOptimalAction_mem_seqPredictedActionSet_iff hT).trans ((le_seqAggregatedScore_iff hT).trans
    (forall_le_aggregatedActionScore_iff_mem_predictedActionSet.trans
      forall_mem_predictedActionSet_iff_mem_causalPredictedActionSet))
end FintypeZ
end SequencePredictionSets

/-! ### Sequence-Level Miscoverage, Help, OOD Events, and Closed-Loop Trajectory Coupling -/
section RolloutAndOOD
variable {Θ State Ctx Z ActR ActH : Type*} {T : ℕ}
/-- Sequence-level optimal-action miscoverage event on `(Fin T → Ctx) × (Fin T → Z)`. -/
def seqMiscoverageEvent (uStar : Fin T → Ctx → Z → ActR)
    (predSet : (Fin T → Ctx) → Set (Fin T → ActR)) : Set ((Fin T → Ctx) × (Fin T → Z)) :=
  {p | seqOptimalAction uStar p.1 p.2 ∉ predSet p.1}
lemma seqMiscoverageEvent_def (uStar : Fin T → Ctx → Z → ActR)
    (predSet : (Fin T → Ctx) → Set (Fin T → ActR)) :
    seqMiscoverageEvent uStar predSet = {p | seqOptimalAction uStar p.1 p.2 ∉ predSet p.1} := by
  rfl
@[simp] lemma mem_seqMiscoverageEvent_iff {uStar : Fin T → Ctx → Z → ActR}
    {predSet : (Fin T → Ctx) → Set (Fin T → ActR)} {p : (Fin T → Ctx) × (Fin T → Z)} :
    p ∈ seqMiscoverageEvent uStar predSet ↔
      seqOptimalAction uStar p.1 p.2 ∉ predSet p.1 := by rfl
/-- `[0, 1]`-valued indicator loss of sequence-level optimal-action miscoverage. -/
noncomputable def seqMiscoverageLoss (uStar : Fin T → Ctx → Z → ActR)
    (predSet : (Fin T → Ctx) → Set (Fin T → ActR)) (p : (Fin T → Ctx) × (Fin T → Z)) : ℝ :=
  (seqMiscoverageEvent uStar predSet).indicator (fun _ ↦ 1) p
lemma seqMiscoverageLoss_def (uStar : Fin T → Ctx → Z → ActR)
    (predSet : (Fin T → Ctx) → Set (Fin T → ActR)) (p : (Fin T → Ctx) × (Fin T → Z)) :
    seqMiscoverageLoss uStar predSet p =
      (seqMiscoverageEvent uStar predSet).indicator (fun _ ↦ 1) p := by rfl
lemma seqMiscoverageLoss_mem_Icc (uStar : Fin T → Ctx → Z → ActR)
    (predSet : (Fin T → Ctx) → Set (Fin T → ActR)) (p : (Fin T → Ctx) × (Fin T → Z)) :
    seqMiscoverageLoss uStar predSet p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : p ∈ seqMiscoverageEvent uStar predSet <;> simp [seqMiscoverageLoss_def, hp]
/-- Sequence-level miscoverage risk `Dbar.real (seqMiscoverageEvent uStar predSet)`. -/
noncomputable def seqMiscoverageRisk [MeasurableSpace Ctx] [MeasurableSpace Z]
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) (uStar : Fin T → Ctx → Z → ActR)
    (predSet : (Fin T → Ctx) → Set (Fin T → ActR)) : ℝ :=
  Dbar.real (seqMiscoverageEvent uStar predSet)
lemma seqMiscoverageRisk_def [MeasurableSpace Ctx] [MeasurableSpace Z]
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) (uStar : Fin T → Ctx → Z → ActR)
    (predSet : (Fin T → Ctx) → Set (Fin T → ActR)) :
    seqMiscoverageRisk Dbar uStar predSet = Dbar.real (seqMiscoverageEvent uStar predSet) := by rfl
theorem populationRisk_seqMiscoverageLoss_eq_seqMiscoverageRisk [MeasurableSpace Ctx]
    [MeasurableSpace Z] (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z)))
    {uStar : Fin T → Ctx → Z → ActR} {predSet : (Fin T → Ctx) → Set (Fin T → ActR)}
    (hMeas : MeasurableSet (seqMiscoverageEvent uStar predSet)) :
    populationRisk Dbar (seqMiscoverageLoss uStar predSet) =
      seqMiscoverageRisk Dbar uStar predSet :=
  populationRisk_indicator_eq_measureReal Dbar hMeas

section FintypeOOD
variable [Fintype Z]
/-- Non-causal and causal sequence miscoverage events coincide identically for `0 < T`. -/
theorem seqMiscoverageEvent_seqPredictedActionSet_eq_causal (hT : 0 < T) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    seqMiscoverageEvent uStar (seqPredictedActionSet hT g uStar lam θ) =
      seqMiscoverageEvent uStar (causalPredictedActionSet g uStar lam θ) := by
  ext; simp [seqPredictedActionSet_eq_causalPredictedActionSet hT]
/-- Non-causal and causal sequence miscoverage losses coincide identically for `0 < T`. -/
theorem seqMiscoverageLoss_seqPredictedActionSet_eq_causal (hT : 0 < T) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    seqMiscoverageLoss uStar (seqPredictedActionSet hT g uStar lam θ) =
      seqMiscoverageLoss uStar (causalPredictedActionSet g uStar lam θ) := by
  funext p; simp only [seqMiscoverageLoss_def, seqMiscoverageEvent_seqPredictedActionSet_eq_causal]
/-- Non-causal and causal sequence miscoverage risks coincide identically for `0 < T`. -/
theorem seqMiscoverageRisk_seqPredictedActionSet_eq_causal [MeasurableSpace Ctx]
    [MeasurableSpace Z] (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) (hT : 0 < T)
    (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    seqMiscoverageRisk Dbar uStar (seqPredictedActionSet hT g uStar lam θ) =
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar lam θ) := by
  simp only [seqMiscoverageRisk_def, seqMiscoverageEvent_seqPredictedActionSet_eq_causal hT]
/-- Sequence-level human-help event occurring when at least one step has cardinality `> 1`. -/
def seqHelpEvent (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    Set ((Fin T → Ctx) × (Fin T → Z)) :=
  {p | ∃ t : Fin T, 1 < (predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t)).ncard}
lemma seqHelpEvent_def (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    seqHelpEvent g uStar lam θ =
      {p | ∃ t : Fin T, 1 < (predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t)).ncard} := by
  rfl
@[simp] lemma mem_seqHelpEvent_iff {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR}
    {lam : ℝ} {θ : Θ} {p : (Fin T → Ctx) × (Fin T → Z)} : p ∈ seqHelpEvent g uStar lam θ ↔
      ∃ t : Fin T, 1 < (predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t)).ncard := by rfl
/-- `[0, 1]`-valued indicator loss of requesting human help during a `T`-step rollout. -/
noncomputable def seqHelpLoss (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ)
    (θ : Θ) (p : (Fin T → Ctx) × (Fin T → Z)) : ℝ :=
  (seqHelpEvent g uStar lam θ).indicator (fun _ ↦ 1) p
lemma seqHelpLoss_def (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ)
    (p : (Fin T → Ctx) × (Fin T → Z)) :
    seqHelpLoss g uStar lam θ p = (seqHelpEvent g uStar lam θ).indicator (fun _ ↦ 1) p := by rfl
lemma seqHelpLoss_mem_Icc (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ)
    (θ : Θ) (p : (Fin T → Ctx) × (Fin T → Z)) : seqHelpLoss g uStar lam θ p ∈ Set.Icc (0 : ℝ) 1 :=
  by by_cases hp : p ∈ seqHelpEvent g uStar lam θ <;> simp [seqHelpLoss_def, hp]
/-- Sequence-level human-help risk `Dbar.real (seqHelpEvent g uStar lam θ)`. -/
noncomputable def seqHelpRisk [MeasurableSpace Ctx] [MeasurableSpace Z]
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) : ℝ :=
  Dbar.real (seqHelpEvent g uStar lam θ)
lemma seqHelpRisk_def [MeasurableSpace Ctx] [MeasurableSpace Z]
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    seqHelpRisk Dbar g uStar lam θ = Dbar.real (seqHelpEvent g uStar lam θ) := by rfl
/-- On any covered sequence `uBar ∈ causalPredictedActionSet`, the product set has cardinality
greater than `1` iff at least one step has cardinality greater than `1`. -/
theorem one_lt_ncard_causalPredictedActionSet_iff_of_mem {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {xTilde : Fin T → Ctx}
    {uBar : Fin T → ActR} (hmem : uBar ∈ causalPredictedActionSet g uStar lam θ xTilde) :
    1 < (causalPredictedActionSet g uStar lam θ xTilde).ncard ↔
      ∃ t : Fin T, 1 < (predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t)).ncard := by
  classical
  rw [Set.one_lt_ncard_iff (finite_causalPredictedActionSet g uStar lam θ xTilde)]
  refine ⟨fun ⟨u₁, u₂, hu₁, hu₂, hne⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    exact ⟨t, (Set.one_lt_ncard_iff
      (finite_predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t))).mpr
        ⟨u₁ t, u₂ t, hu₁ t, hu₂ t, ht⟩⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff
      (finite_predictedActionSet g (uStar t (xTilde t)) lam θ (xTilde t))).mp ht
    refine ⟨Function.update uBar t a, Function.update uBar t b, fun s ↦ ?_, fun s ↦ ?_,
      fun heq ↦ hab (by simpa using congrFun heq t)⟩
    · by_cases hst : s = t <;> [simpa [hst] using ha; simpa [hst] using hmem s]
    · by_cases hst : s = t <;> [simpa [hst] using hb; simpa [hst] using hmem s]
/-- Product-level out-of-distribution event where `seqOptimalAction` is miscovered and
`causalPredictedActionSet` has cardinality at most `1`. -/
def seqOODEvent (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    Set ((Fin T → Ctx) × (Fin T → Z)) :=
  {p | seqOptimalAction uStar p.1 p.2 ∉ causalPredictedActionSet g uStar lam θ p.1 ∧
    (causalPredictedActionSet g uStar lam θ p.1).ncard ≤ 1}
lemma seqOODEvent_def (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    seqOODEvent g uStar lam θ =
      {p | seqOptimalAction uStar p.1 p.2 ∉ causalPredictedActionSet g uStar lam θ p.1 ∧
        (causalPredictedActionSet g uStar lam θ p.1).ncard ≤ 1} := by rfl
@[simp] lemma mem_seqOODEvent_iff {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR}
    {lam : ℝ} {θ : Θ} {p : (Fin T → Ctx) × (Fin T → Z)} : p ∈ seqOODEvent g uStar lam θ ↔
      seqOptimalAction uStar p.1 p.2 ∉ causalPredictedActionSet g uStar lam θ p.1 ∧
        (causalPredictedActionSet g uStar lam θ p.1).ncard ≤ 1 := by rfl
/-- Step-level out-of-distribution event occurring when at some step `t : Fin T` the optimal
action is miscovered and the instantaneous `predictedActionSet` has cardinality at most `1`. -/
def stepOODEvent (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    Set ((Fin T → Ctx) × (Fin T → Z)) :=
  {p | ∃ t : Fin T,
    uStar t (p.1 t) (p.2 t) ∉ predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t) ∧
      (predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t)).ncard ≤ 1}
lemma stepOODEvent_def (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    stepOODEvent g uStar lam θ = {p | ∃ t : Fin T,
      uStar t (p.1 t) (p.2 t) ∉ predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t) ∧
        (predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t)).ncard ≤ 1} := by rfl
@[simp] lemma mem_stepOODEvent_iff {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR}
    {lam : ℝ} {θ : Θ} {p : (Fin T → Ctx) × (Fin T → Z)} : p ∈ stepOODEvent g uStar lam θ ↔
      ∃ t : Fin T,
        uStar t (p.1 t) (p.2 t) ∉ predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t) ∧
          (predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t)).ncard ≤ 1 := by rfl
/-- `stepOODEvent` holds iff `rcipDeploy` fails to actuate the optimal action at some step `t`. -/
theorem mem_stepOODEvent_iff_exists_rcipDeploy_ne {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} {lam : ℝ} {θ : Θ} {p : (Fin T → Ctx) × (Fin T → Z)} :
    p ∈ stepOODEvent g uStar lam θ ↔
      ∃ t : Fin T, (rcipDeploy (uStar t (p.1 t))
        (predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t)) (p.2 t)).executedAction? ≠
          some (uStar t (p.1 t) (p.2 t)) :=
  exists_congr fun t ↦ (executedAction?_rcipDeploy_ne_some_iff
    (finite_predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t))).symm
/-- Inclusion `seqOODEvent ⊆ stepOODEvent`. -/
theorem seqOODEvent_subset_stepOODEvent (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR)
    (lam : ℝ) (θ : Θ) : seqOODEvent g uStar lam θ ⊆ stepOODEvent g uStar lam θ := by
  classical
  rintro p ⟨hnot, hcard⟩
  simp only [mem_causalPredictedActionSet_iff, seqOptimalAction_apply, not_forall] at hnot
  obtain ⟨t₀, ht₀⟩ := hnot
  by_cases hemp : ∃ t : Fin T, predictedActionSet g (uStar t (p.1 t)) lam θ (p.1 t) = ∅
  · obtain ⟨t₁, ht₁⟩ := hemp; exact ⟨t₁, by simp [ht₁]⟩
  · push Not at hemp
    let uBar : Fin T → ActR := fun t ↦ (hemp t).choose
    have huBar : uBar ∈ causalPredictedActionSet g uStar lam θ p.1 := fun t ↦ (hemp t).choose_spec
    refine ⟨t₀, ht₀, le_of_not_gt fun hgt ↦ ?_⟩
    exact absurd ((one_lt_ncard_causalPredictedActionSet_iff_of_mem huBar).mpr ⟨t₀, hgt⟩)
      (not_lt.mpr hcard)
/-- Inclusion `stepOODEvent ⊆ seqMiscoverageEvent` on `causalPredictedActionSet`. -/
theorem stepOODEvent_subset_seqMiscoverageEvent (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    stepOODEvent g uStar lam θ ⊆
      seqMiscoverageEvent uStar (causalPredictedActionSet g uStar lam θ) :=
  fun _ ⟨t, ht, _⟩ hmem ↦ ht (hmem t)
/-- Inclusion `seqOODEvent ⊆ seqMiscoverageEvent` on `causalPredictedActionSet`. -/
theorem seqOODEvent_subset_seqMiscoverageEvent (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    seqOODEvent g uStar lam θ ⊆
      seqMiscoverageEvent uStar (causalPredictedActionSet g uStar lam θ) := fun _ hp ↦ hp.1
theorem measureReal_stepOODEvent_le_seqMiscoverageRisk [MeasurableSpace Ctx] [MeasurableSpace Z]
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) [IsFiniteMeasure Dbar] (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    Dbar.real (stepOODEvent g uStar lam θ) ≤
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar lam θ) :=
  measureReal_mono (stepOODEvent_subset_seqMiscoverageEvent g uStar lam θ)
theorem measureReal_seqOODEvent_le_seqMiscoverageRisk [MeasurableSpace Ctx] [MeasurableSpace Z]
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) [IsFiniteMeasure Dbar] (g : Θ → Ctx → Z → ℝ)
    (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ) :
    Dbar.real (seqOODEvent g uStar lam θ) ≤
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar lam θ) :=
  measureReal_mono (seqOODEvent_subset_seqMiscoverageEvent g uStar lam θ)
end FintypeOOD

/-! #### Closed-Loop Causal Rollout under `rcipDeploy` -/
private def causalPrefixRollout (x₀ : State)
    (step : (k : ℕ) → (Fin (k + 1) → State) → State) : (k : ℕ) → Fin (k + 1) → State
  | 0 => fun _ ↦ x₀
  | k + 1 => Fin.snoc (causalPrefixRollout x₀ step k) (step k (causalPrefixRollout x₀ step k))
/-- History-dependent causal state trajectory satisfying `x (k + 1) = step k (stateHistory x k)`. -/
def causalStateRollout (x₀ : State) (step : (k : ℕ) → (Fin (k + 1) → State) → State)
    (k : ℕ) : State := causalPrefixRollout x₀ step k (Fin.last k)
private lemma causalPrefixRollout_eq_stateHistory (x₀ : State)
    (step : (k : ℕ) → (Fin (k + 1) → State) → State) (k : ℕ) :
    causalPrefixRollout x₀ step k = stateHistory (causalStateRollout x₀ step) k := by
  induction k with
  | zero =>
    ext s; rcases Fin.eq_zero s with rfl; simp [stateHistory_apply, causalStateRollout]
  | succ k ih =>
    ext s; refine Fin.lastCases ?_ (fun i ↦ ?_) s
    · simp [stateHistory_apply, causalStateRollout]
    · simp only [causalPrefixRollout, Fin.snoc_castSucc, ih, stateHistory_apply, Fin.val_castSucc]
@[simp] lemma causalStateRollout_zero (x₀ : State)
    (step : (k : ℕ) → (Fin (k + 1) → State) → State) : causalStateRollout x₀ step 0 = x₀ := by rfl
@[simp] lemma causalStateRollout_succ (x₀ : State)
    (step : (k : ℕ) → (Fin (k + 1) → State) → State) (k : ℕ) :
    causalStateRollout x₀ step (k + 1) = step k (stateHistory (causalStateRollout x₀ step) k) := by
  simp only [causalStateRollout, causalPrefixRollout, Fin.snoc_last,
    causalPrefixRollout_eq_stateHistory]

section DynamicsRollout
variable (f : Fin T → State → ActR × ActH → State)
  (obs : (t : Fin T) → (Fin (t.1 + 1) → State) → Ctx)
/-- Open-loop finite-horizon state trajectory via `Dynamics.stateRollout`. -/
def openLoopRolloutStates (x₀ : State) (uR : Fin T → ActR) (uH : Fin T → ActH) : ℕ → State :=
  Dynamics.stateRollout
    (fun k x u? ↦ if hk : k < T then match u? with | some u => f ⟨k, hk⟩ x u | none => x else x)
    x₀ (fun k ↦ if hk : k < T then some (uR ⟨k, hk⟩, uH ⟨k, hk⟩) else none)
lemma openLoopRolloutStates_def (x₀ : State) (uR : Fin T → ActR) (uH : Fin T → ActH) :
    openLoopRolloutStates f x₀ uR uH = Dynamics.stateRollout
      (fun k x u? ↦ if hk : k < T then match u? with | some u => f ⟨k, hk⟩ x u | none => x else x)
      x₀ (fun k ↦ if hk : k < T then some (uR ⟨k, hk⟩, uH ⟨k, hk⟩) else none) := by rfl
@[simp] lemma openLoopRolloutStates_zero (x₀ : State) (uR : Fin T → ActR) (uH : Fin T → ActH) :
    openLoopRolloutStates f x₀ uR uH 0 = x₀ := by rfl
@[simp] lemma openLoopRolloutStates_succ_lt (x₀ : State) (uR : Fin T → ActR) (uH : Fin T → ActH)
    (t : Fin T) : openLoopRolloutStates f x₀ uR uH (t.1 + 1) =
      f t (openLoopRolloutStates f x₀ uR uH t.1) (uR t, uH t) := by
  simp [openLoopRolloutStates_def, t.2]
/-- Nominal optimal-action closed-loop rollout executing `uStar` at every step `t : Fin T`. -/
def nominalRolloutStates (uStar : Fin T → Ctx → Z → ActR) (x₀ : State) (uH : Fin T → ActH)
    (zBar : Fin T → Z) : ℕ → State :=
  causalStateRollout x₀ fun k hist ↦
    if hk : k < T then
      f ⟨k, hk⟩ (hist (Fin.last k)) (uStar ⟨k, hk⟩ (obs ⟨k, hk⟩ hist) (zBar ⟨k, hk⟩), uH ⟨k, hk⟩)
    else hist (Fin.last k)
lemma nominalRolloutStates_def (uStar : Fin T → Ctx → Z → ActR) (x₀ : State) (uH : Fin T → ActH)
    (zBar : Fin T → Z) : nominalRolloutStates f obs uStar x₀ uH zBar =
      causalStateRollout x₀ fun k hist ↦
        if hk : k < T then f ⟨k, hk⟩ (hist (Fin.last k))
          (uStar ⟨k, hk⟩ (obs ⟨k, hk⟩ hist) (zBar ⟨k, hk⟩), uH ⟨k, hk⟩)
        else hist (Fin.last k) := by rfl
@[simp] lemma nominalRolloutStates_zero (uStar : Fin T → Ctx → Z → ActR) (x₀ : State)
    (uH : Fin T → ActH) (zBar : Fin T → Z) :
    nominalRolloutStates f obs uStar x₀ uH zBar 0 = x₀ := by rfl
/-- Lifted nominal context sequence observed along `nominalRolloutStates`. -/
def nominalLiftedContext (uStar : Fin T → Ctx → Z → ActR) (x₀ : State) (uH : Fin T → ActH)
    (zBar : Fin T → Z) : Fin T → Ctx :=
  fun t ↦ obs t (stateHistory (nominalRolloutStates f obs uStar x₀ uH zBar) t.1)
lemma nominalLiftedContext_def (uStar : Fin T → Ctx → Z → ActR) (x₀ : State) (uH : Fin T → ActH)
    (zBar : Fin T → Z) : nominalLiftedContext f obs uStar x₀ uH zBar =
      fun t ↦ obs t (stateHistory (nominalRolloutStates f obs uStar x₀ uH zBar) t.1) := by rfl
@[simp] lemma nominalLiftedContext_apply (uStar : Fin T → Ctx → Z → ActR) (x₀ : State)
    (uH : Fin T → ActH) (zBar : Fin T → Z) (t : Fin T) :
    nominalLiftedContext f obs uStar x₀ uH zBar t =
      obs t (stateHistory (nominalRolloutStates f obs uStar x₀ uH zBar) t.1) := by rfl
@[simp] lemma nominalRolloutStates_succ_lt (uStar : Fin T → Ctx → Z → ActR) (x₀ : State)
    (uH : Fin T → ActH) (zBar : Fin T → Z) (t : Fin T) :
    nominalRolloutStates f obs uStar x₀ uH zBar (t.1 + 1) =
      f t (nominalRolloutStates f obs uStar x₀ uH zBar t.1)
        (uStar t (nominalLiftedContext f obs uStar x₀ uH zBar t) (zBar t), uH t) := by
  rw [nominalRolloutStates_def, causalStateRollout_succ]
  simp [nominalRolloutStates_def, t.2]
/-- `nominalRolloutStates` equals `openLoopRolloutStates` driven by `seqOptimalAction`. -/
theorem nominalRolloutStates_eq_openLoopRolloutStates (uStar : Fin T → Ctx → Z → ActR)
    (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z) :
    nominalRolloutStates f obs uStar x₀ uH zBar = openLoopRolloutStates f x₀
      (seqOptimalAction uStar (nominalLiftedContext f obs uStar x₀ uH zBar) zBar) uH := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < T
    · rw [nominalRolloutStates_succ_lt f obs uStar x₀ uH zBar ⟨k, hk⟩,
        openLoopRolloutStates_succ_lt f x₀ _ uH ⟨k, hk⟩, ih, seqOptimalAction_apply]
    · rw [nominalRolloutStates_def, causalStateRollout_succ, openLoopRolloutStates_def,
        Dynamics.stateRollout_succ]
      simp [hk, ← nominalRolloutStates_def, ih]; rfl

section ClosedLoopRCIP
variable [Fintype Z] (g : Θ → Ctx → Z → ℝ) (uStar : Fin T → Ctx → Z → ActR) (lam : ℝ) (θ : Θ)
/-- Closed-loop multi-step rollout under `rcipDeploy` on the causal `predictedActionSet`. -/
noncomputable def rcipRolloutStates (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z) :
    ℕ → State :=
  causalStateRollout x₀ fun k hist ↦
    if hk : k < T then
      let t : Fin T := ⟨k, hk⟩; let xBar := obs t hist
      match (rcipDeploy (uStar t xBar)
        (predictedActionSet g (uStar t xBar) lam θ xBar) (zBar t)).executedAction? with
      | some uR => f t (hist (Fin.last k)) (uR, uH t) | none => hist (Fin.last k)
    else hist (Fin.last k)
lemma rcipRolloutStates_def (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z) :
    rcipRolloutStates f obs g uStar lam θ x₀ uH zBar = causalStateRollout x₀ fun k hist ↦
      if hk : k < T then
        let t : Fin T := ⟨k, hk⟩; let xBar := obs t hist
        match (rcipDeploy (uStar t xBar)
          (predictedActionSet g (uStar t xBar) lam θ xBar) (zBar t)).executedAction? with
        | some uR => f t (hist (Fin.last k)) (uR, uH t) | none => hist (Fin.last k)
      else hist (Fin.last k) := by rfl
@[simp] lemma rcipRolloutStates_zero (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z) :
    rcipRolloutStates f obs g uStar lam θ x₀ uH zBar 0 = x₀ := by rfl
/-- Causal context sequence actually observed along `rcipRolloutStates`. -/
noncomputable def rcipLiftedContext (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z) :
    Fin T → Ctx :=
  fun t ↦ obs t (stateHistory (rcipRolloutStates f obs g uStar lam θ x₀ uH zBar) t.1)
lemma rcipLiftedContext_def (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z) :
    rcipLiftedContext f obs g uStar lam θ x₀ uH zBar =
      fun t ↦ obs t (stateHistory (rcipRolloutStates f obs g uStar lam θ x₀ uH zBar) t.1) := by rfl
@[simp] lemma rcipLiftedContext_apply (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z)
    (t : Fin T) : rcipLiftedContext f obs g uStar lam θ x₀ uH zBar t =
      obs t (stateHistory (rcipRolloutStates f obs g uStar lam θ x₀ uH zBar) t.1) := by rfl
/-- Step-indexed `RCIPDeployment` outcomes along `rcipRolloutStates`. -/
noncomputable def rcipRolloutDeployments (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z)
    (t : Fin T) : RCIPDeployment ActR :=
  let xBar := rcipLiftedContext f obs g uStar lam θ x₀ uH zBar t
  rcipDeploy (uStar t xBar) (predictedActionSet g (uStar t xBar) lam θ xBar) (zBar t)
lemma rcipRolloutDeployments_def (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z) :
    rcipRolloutDeployments f obs g uStar lam θ x₀ uH zBar = fun t ↦
      let xBar := rcipLiftedContext f obs g uStar lam θ x₀ uH zBar t
      rcipDeploy (uStar t xBar) (predictedActionSet g (uStar t xBar) lam θ xBar) (zBar t) := by rfl
@[simp] lemma rcipRolloutDeployments_apply (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z)
    (t : Fin T) : rcipRolloutDeployments f obs g uStar lam θ x₀ uH zBar t =
      rcipDeploy (uStar t (rcipLiftedContext f obs g uStar lam θ x₀ uH zBar t))
        (predictedActionSet g (uStar t (rcipLiftedContext f obs g uStar lam θ x₀ uH zBar t))
          lam θ (rcipLiftedContext f obs g uStar lam θ x₀ uH zBar t)) (zBar t) := by rfl
@[simp] lemma rcipRolloutStates_succ_lt (x₀ : State) (uH : Fin T → ActH) (zBar : Fin T → Z)
    (t : Fin T) : rcipRolloutStates f obs g uStar lam θ x₀ uH zBar (t.1 + 1) =
      match (rcipRolloutDeployments f obs g uStar lam θ x₀ uH zBar t).executedAction? with
      | some uR => f t (rcipRolloutStates f obs g uStar lam θ x₀ uH zBar t.1) (uR, uH t)
      | none => rcipRolloutStates f obs g uStar lam θ x₀ uH zBar t.1 := by
  rw [rcipRolloutStates_def, causalStateRollout_succ]
  simp [rcipRolloutStates_def, t.2]

private lemma rcipRolloutStates_eq_nominal_upTo (x₀ : State) (uH : Fin T → ActH)
    (zBar : Fin T → Z) {m : ℕ}
    (hStep : ∀ s : Fin T, s.1 < m →
      let xNom := nominalLiftedContext f obs uStar x₀ uH zBar s
      (rcipDeploy (uStar s xNom)
        (predictedActionSet g (uStar s xNom) lam θ xNom) (zBar s)).executedAction? =
          some (uStar s xNom (zBar s))) :
    ∀ k ≤ m, rcipRolloutStates f obs g uStar lam θ x₀ uH zBar k =
      nominalRolloutStates f obs uStar x₀ uH zBar k := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | k
    · rfl
    · have ih_le : ∀ j ≤ k, rcipRolloutStates f obs g uStar lam θ x₀ uH zBar j =
          nominalRolloutStates f obs uStar x₀ uH zBar j :=
        fun j hj ↦ ih j (Nat.lt_succ_of_le hj) ((Nat.le_succ_of_le hj).trans hk)
      by_cases hkT : k < T
      · let s : Fin T := ⟨k, hkT⟩
        have hHist : stateHistory (rcipRolloutStates f obs g uStar lam θ x₀ uH zBar) s.1 =
            stateHistory (nominalRolloutStates f obs uStar x₀ uH zBar) s.1 :=
          funext fun i ↦ by simp [stateHistory_apply, ih_le i.1 (Nat.lt_succ_iff.mp i.2)]
        have hCtx : rcipLiftedContext f obs g uStar lam θ x₀ uH zBar s =
            nominalLiftedContext f obs uStar x₀ uH zBar s := by
          simp [rcipLiftedContext_apply, nominalLiftedContext_apply, hHist]
        have hExec : (rcipRolloutDeployments f obs g uStar lam θ x₀ uH zBar s).executedAction? =
            some (uStar s (nominalLiftedContext f obs uStar x₀ uH zBar s) (zBar s)) := by
          rw [rcipRolloutDeployments_apply, hCtx]; exact hStep s (Nat.lt_of_succ_le hk)
        rw [rcipRolloutStates_succ_lt f obs g uStar lam θ x₀ uH zBar s, hExec,
          nominalRolloutStates_succ_lt f obs uStar x₀ uH zBar s, ih_le k le_rfl]
      · rw [rcipRolloutStates_def, causalStateRollout_succ, nominalRolloutStates_def,
          causalStateRollout_succ]
        simp [hkT, ← rcipRolloutStates_def, ← nominalRolloutStates_def, ih_le k le_rfl]

/-- Closed-loop trajectory coupling: outside `stepOODEvent`, `rcipRolloutStates` coincides with
`nominalRolloutStates`, observes `nominalLiftedContext`, and executes `uStar` at every step. -/
theorem rcipRollout_eq_nominalRollout_of_notMem_stepOODEvent (x₀ : State) (uH : Fin T → ActH)
    (zBar : Fin T → Z)
    (hNoOOD : (nominalLiftedContext f obs uStar x₀ uH zBar, zBar) ∉
      stepOODEvent g uStar lam θ) :
    rcipRolloutStates f obs g uStar lam θ x₀ uH zBar =
        nominalRolloutStates f obs uStar x₀ uH zBar ∧
      rcipLiftedContext f obs g uStar lam θ x₀ uH zBar =
        nominalLiftedContext f obs uStar x₀ uH zBar ∧
      ∀ t : Fin T, (rcipRolloutDeployments f obs g uStar lam θ x₀ uH zBar t).executedAction? =
        some (uStar t (nominalLiftedContext f obs uStar x₀ uH zBar t) (zBar t)) := by
  rw [mem_stepOODEvent_iff_exists_rcipDeploy_ne, not_exists] at hNoOOD
  have hStep := fun t : Fin T ↦ not_ne_iff.mp (hNoOOD t)
  have hStates : rcipRolloutStates f obs g uStar lam θ x₀ uH zBar =
      nominalRolloutStates f obs uStar x₀ uH zBar :=
    funext fun k ↦ rcipRolloutStates_eq_nominal_upTo f obs g uStar lam θ x₀ uH zBar
      (fun s _ ↦ hStep s) k le_rfl
  have hCtx : rcipLiftedContext f obs g uStar lam θ x₀ uH zBar =
      nominalLiftedContext f obs uStar x₀ uH zBar := by
    funext t; simp [rcipLiftedContext_apply, nominalLiftedContext_apply, hStates]
  exact ⟨hStates, hCtx, fun t ↦ by rw [rcipRolloutDeployments_apply, hCtx]; exact hStep t⟩

/-- Coverage-implied trajectory coupling: whenever `seqOptimalAction ∈ causalPredictedActionSet`
along `nominalLiftedContext`, the closed-loop rollout coincides with `nominalRolloutStates`. -/
theorem rcipRollout_eq_nominalRollout_of_mem_causalPredictedActionSet (x₀ : State)
    (uH : Fin T → ActH) (zBar : Fin T → Z)
    (hMem : seqOptimalAction uStar (nominalLiftedContext f obs uStar x₀ uH zBar) zBar ∈
      causalPredictedActionSet g uStar lam θ (nominalLiftedContext f obs uStar x₀ uH zBar)) :
    rcipRolloutStates f obs g uStar lam θ x₀ uH zBar =
        nominalRolloutStates f obs uStar x₀ uH zBar ∧
      rcipLiftedContext f obs g uStar lam θ x₀ uH zBar =
        nominalLiftedContext f obs uStar x₀ uH zBar ∧
      ∀ t : Fin T, (rcipRolloutDeployments f obs g uStar lam θ x₀ uH zBar t).executedAction? =
        some (uStar t (nominalLiftedContext f obs uStar x₀ uH zBar t) (zBar t)) :=
  rcipRollout_eq_nominalRollout_of_notMem_stepOODEvent f obs g uStar lam θ x₀ uH zBar
    fun hOOD ↦ stepOODEvent_subset_seqMiscoverageEvent g uStar lam θ hOOD hMem

/-- Exact dynamical characterization: `(nominalLiftedContext, zBar) ∉ stepOODEvent` iff at every
step `t : Fin T` the closed-loop deployment executes `some (uStar t (rcipLiftedContext t) z_t)`. -/
theorem notMem_stepOODEvent_iff_forall_rcipRolloutDeployments_eq_some (x₀ : State)
    (uH : Fin T → ActH) (zBar : Fin T → Z) :
    (nominalLiftedContext f obs uStar x₀ uH zBar, zBar) ∉ stepOODEvent g uStar lam θ ↔
      ∀ t : Fin T, (rcipRolloutDeployments f obs g uStar lam θ x₀ uH zBar t).executedAction? =
        some (uStar t (rcipLiftedContext f obs g uStar lam θ x₀ uH zBar t) (zBar t)) := by
  classical
  refine ⟨fun hNoOOD t ↦ ?_, fun hAll hOOD ↦ ?_⟩
  · obtain ⟨_, hCtx, hExec⟩ :=
      rcipRollout_eq_nominalRollout_of_notMem_stepOODEvent f obs g uStar lam θ x₀ uH zBar hNoOOD
    rw [hCtx]; exact hExec t
  · rw [mem_stepOODEvent_iff_exists_rcipDeploy_ne] at hOOD
    let Bad : Finset (Fin T) := Finset.univ.filter fun t ↦
      (rcipDeploy (uStar t (nominalLiftedContext f obs uStar x₀ uH zBar t))
        (predictedActionSet g (uStar t (nominalLiftedContext f obs uStar x₀ uH zBar t)) lam θ
          (nominalLiftedContext f obs uStar x₀ uH zBar t)) (zBar t)).executedAction? ≠
        some (uStar t (nominalLiftedContext f obs uStar x₀ uH zBar t) (zBar t))
    obtain ⟨tWitness, htWitness⟩ := hOOD
    have hBad_ne : Bad.Nonempty := ⟨tWitness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htWitness⟩⟩
    let tMin := Bad.min' hBad_ne
    have hStep : ∀ s : Fin T, s.1 < tMin.1 →
        let xNom := nominalLiftedContext f obs uStar x₀ uH zBar s
        (rcipDeploy (uStar s xNom)
          (predictedActionSet g (uStar s xNom) lam θ xNom) (zBar s)).executedAction? =
            some (uStar s xNom (zBar s)) := fun s hs ↦ by
      by_contra hne
      exact not_le_of_gt (show s < tMin from hs)
        (Bad.min'_le s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hAgree := rcipRolloutStates_eq_nominal_upTo f obs g uStar lam θ x₀ uH zBar hStep
    have hHist : stateHistory (rcipRolloutStates f obs g uStar lam θ x₀ uH zBar) tMin.1 =
        stateHistory (nominalRolloutStates f obs uStar x₀ uH zBar) tMin.1 :=
      funext fun i ↦ by simp [stateHistory_apply, hAgree i.1 (Nat.lt_succ_iff.mp i.2)]
    have hCtx : rcipLiftedContext f obs g uStar lam θ x₀ uH zBar tMin =
        nominalLiftedContext f obs uStar x₀ uH zBar tMin := by
      simp [rcipLiftedContext_apply, nominalLiftedContext_apply, hHist]
    have hExec := hAll tMin; rw [rcipRolloutDeployments_apply, hCtx] at hExec
    exact (Finset.mem_filter.mp (Bad.min'_mem hBad_ne)).2 hExec
end ClosedLoopRCIP
end DynamicsRollout
end RolloutAndOOD

/-! ### Measurability of Sequence-Level Scores and Events -/
section SequenceMeasurability
variable {Θ Ctx Z ActR : Type*} [MeasurableSpace Ctx] [Fintype Z] {T : ℕ}
private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · simp_rw [Finset.inf'_cons ht]; exact (hf a (Finset.mem_cons_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
private lemma measurable_stepAggregatedScore {g : Θ → Ctx → Z → ℝ} {u : Ctx → Z → ActR} {θ : Θ}
    (hg : ∀ z', Measurable (fun xBar ↦ g θ xBar z'))
    (huEq : ∀ z₁ z₂, MeasurableSet {xBar : Ctx | u xBar z₁ = u xBar z₂}) (z : Z) :
    Measurable (fun xBar ↦ aggregatedActionScore g (u xBar) θ xBar z) := by
  have heq : (fun xBar ↦ aggregatedActionScore g (u xBar) θ xBar z) =
      fun xBar ↦ ∑ z' : Z, ({x : Ctx | u x z = u x z'}).indicator (fun x ↦ g θ x z') xBar := by
    funext xBar; rw [aggregatedActionScore_def]; refine Finset.sum_congr rfl fun z' _ ↦ ?_
    by_cases h : u xBar z = u xBar z' <;> simp [h]
  rw [heq]; exact Finset.measurable_sum Finset.univ fun z' _ ↦ (hg z').indicator (huEq z z')
/-- Measurability of `seqAggregatedScore` in `xTilde : Fin T → Ctx`. -/
theorem measurable_seqAggregatedScore (hT : 0 < T) {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} [MeasurableSpace ActR] [MeasurableEq ActR] {θ : Θ}
    (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) (zBar : Fin T → Z) :
    Measurable (fun xTilde : Fin T → Ctx ↦ seqAggregatedScore hT g uStar θ xTilde zBar) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  simp_rw [seqAggregatedScore_def]
  exact measurable_finset_inf' Finset.univ Finset.univ_nonempty fun t _ ↦
    (measurable_stepAggregatedScore hg
      (fun z₁ z₂ ↦ measurableSet_eq_fun (huStar t z₁) (huStar t z₂)) (zBar t)).comp
      (measurable_pi_apply t)
private lemma measurableSet_seqMiscoverageEvent_causal_of_eq [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR}
    (lam : ℝ) {θ : Θ} (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z))
    (huEq : ∀ t z₁ z₂, MeasurableSet {xBar : Ctx | uStar t xBar z₁ = uStar t xBar z₂}) :
    MeasurableSet (seqMiscoverageEvent uStar (causalPredictedActionSet g uStar lam θ)) := by
  have heq : seqMiscoverageEvent uStar (causalPredictedActionSet g uStar lam θ) =
      ⋃ t : Fin T, ⋃ z : Z,
        {p : (Fin T → Ctx) × (Fin T → Z) |
          aggregatedActionScore g (uStar t (p.1 t)) θ (p.1 t) z < lam} ∩
          {p : (Fin T → Ctx) × (Fin T → Z) | p.2 t = z} := by
    ext ⟨_, _⟩; simp [not_forall, uStar_mem_predictedActionSet_iff]
  rw [heq]; refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun z ↦
    (measurableSet_lt ((measurable_stepAggregatedScore hg (huEq t) z).comp
      ((measurable_pi_apply t).comp measurable_fst)) measurable_const).inter
      ((MeasurableSet.singleton z).preimage ((measurable_pi_apply t).comp measurable_snd))
private lemma measurableSet_seqHelpEvent_of_eq [MeasurableSpace Z] {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} (lam : ℝ) {θ : Θ}
    (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z))
    (huEq : ∀ t z₁ z₂, MeasurableSet {xBar : Ctx | uStar t xBar z₁ = uStar t xBar z₂}) :
    MeasurableSet (seqHelpEvent g uStar lam θ : Set ((Fin T → Ctx) × (Fin T → Z))) := by
  have heq : (seqHelpEvent g uStar lam θ : Set ((Fin T → Ctx) × (Fin T → Z))) =
      ⋃ t : Fin T, ⋃ z₁ : Z, ⋃ z₂ : Z,
        ((fun p : (Fin T → Ctx) × (Fin T → Z) ↦ p.1 t) ⁻¹'
          ({xBar : Ctx | uStar t xBar z₁ = uStar t xBar z₂}ᶜ ∩
            {xBar : Ctx | lam ≤ aggregatedActionScore g (uStar t xBar) θ xBar z₁} ∩
            {xBar : Ctx | lam ≤ aggregatedActionScore g (uStar t xBar) θ xBar z₂})) := by
    ext; simp [one_lt_ncard_predictedActionSet_iff, and_assoc]
  rw [heq]; refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun z₁ ↦
    MeasurableSet.iUnion fun z₂ ↦ (((huEq t z₁ z₂).compl.inter
      (measurableSet_le measurable_const (measurable_stepAggregatedScore hg (huEq t) z₁))).inter
      (measurableSet_le measurable_const (measurable_stepAggregatedScore hg (huEq t) z₂))).preimage
      ((measurable_pi_apply t).comp measurable_fst)
theorem measurableSet_seqMiscoverageEvent_causal [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace ActR] [MeasurableEq ActR] {g : Θ → Ctx → Z → ℝ}
    {uStar : Fin T → Ctx → Z → ActR} (lam : ℝ) {θ : Θ}
    (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) :
    MeasurableSet (seqMiscoverageEvent uStar (causalPredictedActionSet g uStar lam θ)) :=
  measurableSet_seqMiscoverageEvent_causal_of_eq lam hg
    fun t z₁ z₂ ↦ measurableSet_eq_fun (huStar t z₁) (huStar t z₂)
theorem measurableSet_seqHelpEvent [MeasurableSpace Z] [MeasurableSpace ActR] [MeasurableEq ActR]
    {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR} (lam : ℝ) {θ : Θ}
    (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) :
    MeasurableSet (seqHelpEvent g uStar lam θ : Set ((Fin T → Ctx) × (Fin T → Z))) :=
  measurableSet_seqHelpEvent_of_eq lam hg
    fun t z₁ z₂ ↦ measurableSet_eq_fun (huStar t z₁) (huStar t z₂)
end SequenceMeasurability

/-! ### Multi-Step Single-Risk Control -/
section MultiStepSingleRisk
variable {Θ Ctx Z ActR ι : Type*} [MeasurableSpace Ctx] [Fintype Z] [MeasurableSpace Z]
  [MeasurableSingletonClass Z] {T M : ℕ}
private theorem multiStep_singleRisk_control_of_eq (hT : 0 < T) (hM : 0 < M)
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) [IsProbabilityMeasure Dbar]
    {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR}
    (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (huEq : ∀ t z₁ z₂, MeasurableSet {xBar : Ctx | uStar t xBar z₁ = uStar t xBar z₂})
    (J : Finset ι) (branch : ι → List (ℝ × Θ)) (α₁ : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ rcipHBPValue
        (seqMiscoverageLoss uStar (seqPredictedActionSet hT g uStar φ.1 φ.2)) α₁ cal) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        Dbar.real (stepOODEvent g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        Dbar.real (seqOODEvent g uStar φ.1 φ.2) ≤ (α₁ : ℝ)} := by
  intro ΦHat
  have hMeasLoss : ∀ φ : ℝ × Θ,
      Measurable (seqMiscoverageLoss uStar (seqPredictedActionSet hT g uStar φ.1 φ.2)) := fun φ ↦
    by rw [seqMiscoverageLoss_seqPredictedActionSet_eq_causal hT]; exact measurable_const.indicator
         (measurableSet_seqMiscoverageEvent_causal_of_eq φ.1 (hg φ.2) huEq)
  refine (ltt_singleRisk_fwer Dbar hM J branch (fun _ _ φ _ ↦ hMeasLoss φ)
    (fun _ _ φ _ s ↦ seqMiscoverageLoss_mem_Icc uStar (seqPredictedActionSet hT g uStar φ.1 φ.2) s)
    α₁ hδ).1.trans (measureReal_mono fun cal hcal φ hφ ↦ ?_)
  have hCov : seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar φ.1 φ.2) ≤
      (α₁ : ℝ) := by
    have hPop := hcal φ hφ
    rw [seqMiscoverageLoss_seqPredictedActionSet_eq_causal hT,
      populationRisk_seqMiscoverageLoss_eq_seqMiscoverageRisk Dbar
        (measurableSet_seqMiscoverageEvent_causal_of_eq φ.1 (hg φ.2) huEq)] at hPop
    exact hPop
  exact ⟨hCov, (measureReal_stepOODEvent_le_seqMiscoverageRisk Dbar g uStar φ.1 φ.2).trans hCov,
    (measureReal_seqOODEvent_le_seqMiscoverageRisk Dbar g uStar φ.1 φ.2).trans hCov⟩

/-- Multi-step single-risk calibration: calibrating on `seqPredictedActionSet` via
`fixedSequenceSet` and `rcipHBPValue` controls causal miscoverage risk and step/sequence OOD
rates at level `α₁` with probability at least `1 - δ`. -/
theorem multiStep_singleRisk_control [MeasurableSpace ActR] [MeasurableEq ActR] (hT : 0 < T)
    (hM : 0 < M) (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) [IsProbabilityMeasure Dbar]
    {g : Θ → Ctx → Z → ℝ} (uStar : Fin T → Ctx → Z → ActR)
    (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) (J : Finset ι)
    (branch : ι → List (ℝ × Θ)) (α₁ : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ rcipHBPValue
        (seqMiscoverageLoss uStar (seqPredictedActionSet hT g uStar φ.1 φ.2)) α₁ cal) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        Dbar.real (stepOODEvent g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        Dbar.real (seqOODEvent g uStar φ.1 φ.2) ≤ (α₁ : ℝ)} :=
  multiStep_singleRisk_control_of_eq hT hM Dbar hg
    (fun t z₁ z₂ ↦ measurableSet_eq_fun (huStar t z₁) (huStar t z₂)) J branch α₁ hδ

/-- Selector corollary for multi-step single-risk calibration whenever `ΦHat cal` is nonempty. -/
theorem multiStep_singleRisk_selector_control [MeasurableSpace ActR] [MeasurableEq ActR]
    (hT : 0 < T) (hM : 0 < M) (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z)))
    [IsProbabilityMeasure Dbar] {g : Θ → Ctx → Z → ℝ} (uStar : Fin T → Ctx → Z → ActR)
    (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) (J : Finset ι)
    (branch : ι → List (ℝ × Θ)) (α₁ : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ)
    (sel : (Fin M → (Fin T → Ctx) × (Fin T → Z)) → ℝ × Θ) :
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ rcipHBPValue
        (seqMiscoverageLoss uStar (seqPredictedActionSet hT g uStar φ.1 φ.2)) α₁ cal) δ
    (∀ cal, (ΦHat cal).Nonempty → sel cal ∈ ΦHat cal) →
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | (ΦHat cal).Nonempty →
        seqMiscoverageRisk Dbar uStar
          (causalPredictedActionSet g uStar (sel cal).1 (sel cal).2) ≤ (α₁ : ℝ) ∧
          Dbar.real (stepOODEvent g uStar (sel cal).1 (sel cal).2) ≤ (α₁ : ℝ) ∧
          Dbar.real (seqOODEvent g uStar (sel cal).1 (sel cal).2) ≤ (α₁ : ℝ)} := by
  intro ΦHat hSel; exact (multiStep_singleRisk_control hT hM Dbar uStar hg huStar J branch α₁
    hδ).trans (measureReal_mono fun cal hcal hne ↦ hcal (sel cal) (hSel cal hne))

/-- Context-independent specialization of `multiStep_singleRisk_control` for `uStar : Z → ActR`. -/
theorem multiStep_singleRisk_constAction_control (hT : 0 < T) (hM : 0 < M)
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) [IsProbabilityMeasure Dbar]
    {g : Θ → Ctx → Z → ℝ} (uStar : Z → ActR) (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (J : Finset ι) (branch : ι → List (ℝ × Θ)) (α₁ : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let uLift : Fin T → Ctx → Z → ActR := fun _ _ ↦ uStar
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ rcipHBPValue
        (seqMiscoverageLoss uLift (seqPredictedActionSet hT g uLift φ.1 φ.2)) α₁ cal) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      seqMiscoverageRisk Dbar uLift (causalPredictedActionSet g uLift φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        Dbar.real (stepOODEvent g uLift φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        Dbar.real (seqOODEvent g uLift φ.1 φ.2) ≤ (α₁ : ℝ)} :=
  multiStep_singleRisk_control_of_eq hT hM Dbar hg
    (fun _ z₁ z₂ ↦ by by_cases h : uStar z₁ = uStar z₂ <;> simp [h]) J branch α₁ hδ

/-- Closed-loop dynamical rollout bound: when latent episodes `(x₀ ω, uH ω, zBar ω)` induce
`Dbar` via `nominalLiftedContext`, every calibrated `φ ∈ ΦHat cal` bounds the probability of
closed-loop trajectory or action deviation by `α₁`. -/
theorem multiStep_singleRisk_rollout_control {Ω State ActH : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ActR] [MeasurableEq ActR] (hT : 0 < T) (hM : 0 < M) (μEp : Measure Ω)
    [IsProbabilityMeasure μEp] (f : Fin T → State → ActR × ActH → State)
    (obs : (t : Fin T) → (Fin (t.1 + 1) → State) → Ctx) {g : Θ → Ctx → Z → ℝ}
    (uStar : Fin T → Ctx → Z → ActR) (x₀ : Ω → State) (uH : Ω → Fin T → ActH)
    (zBar : Ω → Fin T → Z)
    (hLiftMeas : Measurable (fun ω ↦
      (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω)))
    (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) (J : Finset ι)
    (branch : ι → List (ℝ × Θ)) (α₁ : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let Dbar := μEp.map (fun ω ↦
      (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω))
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ rcipHBPValue
        (seqMiscoverageLoss uStar (seqPredictedActionSet hT g uStar φ.1 φ.2)) α₁ cal) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      μEp.real {ω | rcipRolloutStates f obs g uStar φ.1 φ.2 (x₀ ω) (uH ω) (zBar ω) ≠
          nominalRolloutStates f obs uStar (x₀ ω) (uH ω) (zBar ω) ∨
        ∃ t : Fin T, (rcipRolloutDeployments f obs g uStar φ.1 φ.2 (x₀ ω) (uH ω) (zBar ω)
          t).executedAction? ≠ some (uStar t (nominalLiftedContext f obs uStar (x₀ ω) (uH ω)
            (zBar ω) t) (zBar ω t))} ≤ (α₁ : ℝ)} := by
  intro Dbar ΦHat
  have _ : IsProbabilityMeasure Dbar :=
    (Measure.isProbabilityMeasure_map_iff hLiftMeas.aemeasurable).mpr inferInstance
  refine (multiStep_singleRisk_control hT hM Dbar uStar hg huStar J branch α₁ hδ).trans
    (measureReal_mono fun cal hcal φ hφ ↦ ?_)
  have hSub : {ω | rcipRolloutStates f obs g uStar φ.1 φ.2 (x₀ ω) (uH ω) (zBar ω) ≠
        nominalRolloutStates f obs uStar (x₀ ω) (uH ω) (zBar ω) ∨
      ∃ t : Fin T, (rcipRolloutDeployments f obs g uStar φ.1 φ.2 (x₀ ω) (uH ω) (zBar ω)
        t).executedAction? ≠ some (uStar t (nominalLiftedContext f obs uStar (x₀ ω) (uH ω)
          (zBar ω) t) (zBar ω t))} ⊆
      (fun ω ↦ (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω)) ⁻¹'
        seqMiscoverageEvent uStar (causalPredictedActionSet g uStar φ.1 φ.2) := by
    intro ω hDev hMem
    obtain ⟨hStates, _, hExec⟩ := rcipRollout_eq_nominalRollout_of_mem_causalPredictedActionSet
      f obs g uStar φ.1 φ.2 (x₀ ω) (uH ω) (zBar ω) hMem
    rcases hDev with hNe | ⟨t, htNe⟩ <;> [exact hNe hStates; exact htNe (hExec t)]
  exact (measureReal_mono hSub).trans ((map_measureReal_apply hLiftMeas
    (measurableSet_seqMiscoverageEvent_causal φ.1 (hg φ.2) huStar)).symm.trans_le (hcal φ hφ).1)
end MultiStepSingleRisk

/-! ### Multi-Step Multi-Risk Control and Shift-Adjusted Calibration -/
section MultiStepMultiRisk
variable {Θ Ctx Z ActR ι κ : Type*} {T M : ℕ}
/-- Linearity and union-bound chain for indicator losses: expected sum equals probability sum and
upper-bounds the union probability. -/
theorem measureReal_union_le_of_populationRisk_indicator_le {Sample : Type*}
    [MeasurableSpace Sample] (D : Measure Sample) [IsProbabilityMeasure D]
    {E₁ E₂ : Set Sample} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) {a₁ a₂ : ℝ}
    (h₁ : populationRisk D (E₁.indicator fun _ ↦ (1 : ℝ)) ≤ a₁)
    (h₂ : populationRisk D (E₂.indicator fun _ ↦ (1 : ℝ)) ≤ a₂) :
    ∫ s, (E₁.indicator (fun _ ↦ (1 : ℝ)) s + E₂.indicator (fun _ ↦ (1 : ℝ)) s) ∂D =
        D.real E₁ + D.real E₂ ∧
      D.real (E₁ ∪ E₂) ≤ D.real E₁ + D.real E₂ ∧ D.real (E₁ ∪ E₂) ≤ a₁ + a₂ := by
  have hSum : ∫ s, (E₁.indicator (fun _ ↦ (1 : ℝ)) s + E₂.indicator (fun _ ↦ (1 : ℝ)) s) ∂D =
      D.real E₁ + D.real E₂ := by
    rw [integral_add ((integrable_const 1).indicator hE₁) ((integrable_const 1).indicator hE₂),
      ← populationRisk_def, ← populationRisk_def, populationRisk_indicator_eq_measureReal D hE₁,
      populationRisk_indicator_eq_measureReal D hE₂]
  have hUnion : D.real (E₁ ∪ E₂) ≤ D.real E₁ + D.real E₂ := measureReal_union_le E₁ E₂
  rw [populationRisk_indicator_eq_measureReal D hE₁] at h₁
  rw [populationRisk_indicator_eq_measureReal D hE₂] at h₂
  exact ⟨hSum, hUnion, hUnion.trans (add_le_add h₁ h₂)⟩

section CalibratedMultiRisk
variable [MeasurableSpace Ctx] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
omit [MeasurableSingletonClass Z] in
private theorem multiStep_multiRisk_ood_control_of_eq (hT : 0 < T) (hM : 0 < M)
    (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) [IsProbabilityMeasure Dbar]
    {g : Θ → Ctx → Z → ℝ} {uStar : Fin T → Ctx → Z → ActR}
    (J : Finset ι) (branch : ι → List (ℝ × Θ)) (K : Finset κ) {k₁ : κ} (hk₁ : k₁ ∈ K)
    {E : ℝ × Θ → κ → Set ((Fin T → Ctx) × (Fin T → Z))}
    (hE₁ : ∀ φ, E φ k₁ = seqMiscoverageEvent uStar (seqPredictedActionSet hT g uStar φ.1 φ.2))
    (hEMeas : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, MeasurableSet (E φ k))
    (α : κ → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let loss : ℝ × Θ → κ → (Fin T → Ctx) × (Fin T → Z) → ℝ :=
      fun φ k ↦ (E φ k).indicator (fun _ ↦ 1)
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ maxRiskPValue K ⟨k₁, hk₁⟩ (fun k ↦ rcipHBPValue (loss φ k) (α k) cal)) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar φ.1 φ.2) ≤ (α k₁ : ℝ) ∧
        Dbar.real (stepOODEvent g uStar φ.1 φ.2) ≤ (α k₁ : ℝ) ∧
        Dbar.real (seqOODEvent g uStar φ.1 φ.2) ≤ (α k₁ : ℝ) ∧
        ∀ k ∈ K, Dbar.real (E φ k) ≤ (α k : ℝ) ∧
          Dbar.real (seqMiscoverageEvent uStar
            (causalPredictedActionSet g uStar φ.1 φ.2) ∪ E φ k) ≤ (α k₁ : ℝ) + (α k : ℝ) ∧
          Dbar.real (stepOODEvent g uStar φ.1 φ.2 ∪ E φ k) ≤ (α k₁ : ℝ) + (α k : ℝ)} := by
  intro loss ΦHat
  have hLossMeas : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, Measurable (loss φ k) :=
    fun j hj φ hφ k hk ↦ measurable_const.indicator (hEMeas j hj φ hφ k hk)
  have hLossBdd : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, ∀ s, loss φ k s ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ φ _ k _ s ↦ by by_cases hs : s ∈ E φ k <;> simp [loss, hs]
  refine (ltt_multiRisk_fwer Dbar hM J branch K ⟨k₁, hk₁⟩ hLossMeas hLossBdd α hδ).trans
    (measureReal_mono fun cal hcal φ hφ ↦ ?_)
  obtain ⟨j, hj, idx, rfl, _⟩ := mem_fixedSequenceSet_iff.mp hφ
  set ψ := (branch j)[idx.1]
  have hMeas₁ : MeasurableSet (E ψ k₁) := hEMeas j hj ψ (List.getElem_mem idx.2) k₁ hk₁
  have hPop₁ : populationRisk Dbar (loss ψ k₁) ≤ (α k₁ : ℝ) := hcal ψ hφ k₁ hk₁
  have hCov : seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar ψ.1 ψ.2) ≤
      (α k₁ : ℝ) := by
    have hrw := (populationRisk_indicator_eq_measureReal Dbar hMeas₁).symm.trans_le hPop₁
    rwa [hE₁ ψ, ← seqMiscoverageRisk_def,
      seqMiscoverageRisk_seqPredictedActionSet_eq_causal Dbar hT] at hrw
  refine ⟨hCov, (measureReal_stepOODEvent_le_seqMiscoverageRisk Dbar g uStar ψ.1 ψ.2).trans hCov,
    (measureReal_seqOODEvent_le_seqMiscoverageRisk Dbar g uStar ψ.1 ψ.2).trans hCov, fun k hk ↦ ?_⟩
  have hMeask : MeasurableSet (E ψ k) := hEMeas j hj ψ (List.getElem_mem idx.2) k hk
  have hPopk : populationRisk Dbar (loss ψ k) ≤ (α k : ℝ) := hcal ψ hφ k hk
  have hUnion := (measureReal_union_le_of_populationRisk_indicator_le Dbar hMeas₁ hMeask
    hPop₁ hPopk).2.2
  rw [hE₁ ψ, seqMiscoverageEvent_seqPredictedActionSet_eq_causal hT] at hUnion
  exact ⟨(populationRisk_indicator_eq_measureReal Dbar hMeask).symm.trans_le hPopk, hUnion,
    (measureReal_mono (Set.union_subset_union_left _
      (stepOODEvent_subset_seqMiscoverageEvent g uStar ψ.1 ψ.2))).trans hUnion⟩

/-- Multi-step multi-risk OOD-aware control: calibrating indicator-event risks indexed by `K`
with `k₁ ∈ K` representing `seqMiscoverageEvent` simultaneously bounds causal miscoverage,
step/sequence OOD rates, every nominal event rate `Dbar.real (E φ k) ≤ α k`, and every
shift-inclusive union probability `Dbar.real (seqMiscoverageEvent ∪ E φ k) ≤ α k₁ + α k`. -/
theorem multiStep_multiRisk_ood_control [MeasurableSpace ActR] [MeasurableEq ActR] (hT : 0 < T)
    (hM : 0 < M) (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z))) [IsProbabilityMeasure Dbar]
    {g : Θ → Ctx → Z → ℝ} (uStar : Fin T → Ctx → Z → ActR)
    (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) (J : Finset ι)
    (branch : ι → List (ℝ × Θ)) (K : Finset κ) {k₁ : κ} (hk₁ : k₁ ∈ K)
    {E : ℝ × Θ → κ → Set ((Fin T → Ctx) × (Fin T → Z))}
    (hE₁ : ∀ φ, E φ k₁ = seqMiscoverageEvent uStar (seqPredictedActionSet hT g uStar φ.1 φ.2))
    (hEMeas : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, k ≠ k₁ → MeasurableSet (E φ k))
    (α : κ → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let loss : ℝ × Θ → κ → (Fin T → Ctx) × (Fin T → Z) → ℝ :=
      fun φ k ↦ (E φ k).indicator (fun _ ↦ 1)
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ maxRiskPValue K ⟨k₁, hk₁⟩ (fun k ↦ rcipHBPValue (loss φ k) (α k) cal)) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar φ.1 φ.2) ≤ (α k₁ : ℝ) ∧
        Dbar.real (stepOODEvent g uStar φ.1 φ.2) ≤ (α k₁ : ℝ) ∧
        Dbar.real (seqOODEvent g uStar φ.1 φ.2) ≤ (α k₁ : ℝ) ∧
        ∀ k ∈ K, Dbar.real (E φ k) ≤ (α k : ℝ) ∧
          Dbar.real (seqMiscoverageEvent uStar
            (causalPredictedActionSet g uStar φ.1 φ.2) ∪ E φ k) ≤ (α k₁ : ℝ) + (α k : ℝ) ∧
          Dbar.real (stepOODEvent g uStar φ.1 φ.2 ∪ E φ k) ≤ (α k₁ : ℝ) + (α k : ℝ)} := by
  refine multiStep_multiRisk_ood_control_of_eq hT hM Dbar J branch K hk₁ hE₁
    (fun j hj φ hφ k hk ↦ ?_) α hδ
  by_cases hkk₁ : k = k₁
  · rw [hkk₁, hE₁ φ, seqMiscoverageEvent_seqPredictedActionSet_eq_causal hT]
    exact measurableSet_seqMiscoverageEvent_causal φ.1 (hg φ.2) huStar
  · exact hEMeas j hj φ hφ k hk hkk₁

/-- Closed-loop multi-risk rollout corollary: any closed-loop trajectory event `ClosedEvent φ k`
that agrees with `E φ k` outside `stepOODEvent` occurs on the closed-loop rollout with
probability at most `α k₁ + α k` for all calibrated `φ ∈ ΦHat cal`. -/
theorem multiStep_multiRisk_rollout_control {Ω State ActH : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ActR] [MeasurableEq ActR] (hT : 0 < T) (hM : 0 < M) (μEp : Measure Ω)
    [IsProbabilityMeasure μEp] (f : Fin T → State → ActR × ActH → State)
    (obs : (t : Fin T) → (Fin (t.1 + 1) → State) → Ctx) {g : Θ → Ctx → Z → ℝ}
    (uStar : Fin T → Ctx → Z → ActR) (x₀ : Ω → State) (uH : Ω → Fin T → ActH)
    (zBar : Ω → Fin T → Z)
    (hLiftMeas : Measurable (fun ω ↦
      (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω)))
    (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) (J : Finset ι)
    (branch : ι → List (ℝ × Θ)) (K : Finset κ) {k₁ : κ} (hk₁ : k₁ ∈ K)
    {E : ℝ × Θ → κ → Set ((Fin T → Ctx) × (Fin T → Z))}
    (hE₁ : ∀ φ, E φ k₁ = seqMiscoverageEvent uStar (seqPredictedActionSet hT g uStar φ.1 φ.2))
    (hEMeas : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, k ≠ k₁ → MeasurableSet (E φ k))
    {ClosedEvent : ℝ × Θ → κ → Set Ω}
    (hAgree : ∀ φ k ω,
      (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω) ∉
        stepOODEvent g uStar φ.1 φ.2 →
      (ω ∈ ClosedEvent φ k ↔
        (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω) ∈ E φ k))
    (α : κ → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let Dbar := μEp.map (fun ω ↦
      (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω))
    let loss : ℝ × Θ → κ → (Fin T → Ctx) × (Fin T → Z) → ℝ :=
      fun φ k ↦ (E φ k).indicator (fun _ ↦ 1)
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ maxRiskPValue K ⟨k₁, hk₁⟩ (fun k ↦ rcipHBPValue (loss φ k) (α k) cal)) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      ∀ k ∈ K, μEp.real (ClosedEvent φ k) ≤ (α k₁ : ℝ) + (α k : ℝ)} := by
  intro Dbar loss ΦHat
  have _ : IsProbabilityMeasure Dbar :=
    (Measure.isProbabilityMeasure_map_iff hLiftMeas.aemeasurable).mpr inferInstance
  refine (multiStep_multiRisk_ood_control hT hM Dbar uStar hg huStar J branch K hk₁ hE₁ hEMeas α
    hδ).trans (measureReal_mono fun cal hcal φ hφ k hk ↦ ?_)
  obtain ⟨j, hj, idx, hψ_eq, _⟩ := mem_fixedSequenceSet_iff.mp hφ
  have hUnionMeas : MeasurableSet
      (seqMiscoverageEvent uStar (causalPredictedActionSet g uStar φ.1 φ.2) ∪ E φ k) := by
    refine (measurableSet_seqMiscoverageEvent_causal φ.1 (hg φ.2) huStar).union ?_
    by_cases hkk₁ : k = k₁
    · rw [hkk₁, hE₁ φ, seqMiscoverageEvent_seqPredictedActionSet_eq_causal hT]
      exact measurableSet_seqMiscoverageEvent_causal φ.1 (hg φ.2) huStar
    · exact hEMeas j hj φ (hψ_eq ▸ List.getElem_mem idx.2) k hk hkk₁
  have hSub : ClosedEvent φ k ⊆
      (fun ω ↦ (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω)) ⁻¹'
        (seqMiscoverageEvent uStar (causalPredictedActionSet g uStar φ.1 φ.2) ∪ E φ k) :=
    fun ω hω ↦ by
      by_cases hOOD : (nominalLiftedContext f obs uStar (x₀ ω) (uH ω) (zBar ω), zBar ω) ∈
          stepOODEvent g uStar φ.1 φ.2
      · exact Or.inl (stepOODEvent_subset_seqMiscoverageEvent g uStar φ.1 φ.2 hOOD)
      · exact Or.inr ((hAgree φ k ω hOOD).mp hω)
  exact (measureReal_mono hSub).trans
    ((map_measureReal_apply hLiftMeas hUnionMeas).symm.trans_le (((hcal φ hφ).2.2.2 k hk).2.1))
end CalibratedMultiRisk

/-! #### Shift-Adjusted Secondary Risk Calibration -/
/-- Clamped shift-adjusted nominal risk level `max (αPrime - α₁) 0` in `unitInterval`. -/
def shiftAdjustedLevel (α₁ αPrime : unitInterval) : unitInterval :=
  ⟨max ((αPrime : ℝ) - (α₁ : ℝ)) 0, le_max_right _ _,
    max_le ((sub_le_self (αPrime : ℝ) α₁.2.1).trans αPrime.2.2) zero_le_one⟩
lemma shiftAdjustedLevel_def (α₁ αPrime : unitInterval) : shiftAdjustedLevel α₁ αPrime =
    ⟨max ((αPrime : ℝ) - (α₁ : ℝ)) 0, le_max_right _ _,
      max_le ((sub_le_self (αPrime : ℝ) α₁.2.1).trans αPrime.2.2) zero_le_one⟩ := by rfl
@[simp] lemma coe_shiftAdjustedLevel (α₁ αPrime : unitInterval) :
    ((shiftAdjustedLevel α₁ αPrime : unitInterval) : ℝ) = max ((αPrime : ℝ) - (α₁ : ℝ)) 0 := by rfl
/-- Exact sum identity `(α₁ : ℝ) + shiftAdjustedLevel α₁ αPrime = max αPrime α₁`. -/
theorem add_coe_shiftAdjustedLevel (α₁ αPrime : unitInterval) :
    (α₁ : ℝ) + (shiftAdjustedLevel α₁ αPrime : ℝ) = max (αPrime : ℝ) (α₁ : ℝ) := by
  rw [coe_shiftAdjustedLevel]; rcases le_or_gt (α₁ : ℝ) (αPrime : ℝ) with hle | hgt
  · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_left hle]; ring
  · rw [max_eq_right (sub_nonpos.mpr hgt.le), max_eq_right hgt.le, add_zero]
theorem add_coe_shiftAdjustedLevel_of_le {α₁ αPrime : unitInterval}
    (hle : (α₁ : ℝ) ≤ (αPrime : ℝ)) :
    (α₁ : ℝ) + (shiftAdjustedLevel α₁ αPrime : ℝ) = (αPrime : ℝ) := by
  rw [add_coe_shiftAdjustedLevel, max_eq_left hle]
/-- Multi-risk calibration schedule assigning `α₁` to `k₁` and `shiftAdjustedLevel` otherwise. -/
noncomputable def shiftAdjustedRiskLevels (k₁ : κ) (α₁ : unitInterval)
    (αPrime : κ → unitInterval) (k : κ) : unitInterval := by
  classical
  exact if k = k₁ then α₁ else shiftAdjustedLevel α₁ (αPrime k)
lemma shiftAdjustedRiskLevels_def (k₁ : κ) (α₁ : unitInterval) (αPrime : κ → unitInterval)
    (k : κ) : shiftAdjustedRiskLevels k₁ α₁ αPrime k = by
      classical
      exact if k = k₁ then α₁ else shiftAdjustedLevel α₁ (αPrime k) := by rfl
@[simp] lemma shiftAdjustedRiskLevels_self (k₁ : κ) (α₁ : unitInterval)
    (αPrime : κ → unitInterval) : shiftAdjustedRiskLevels k₁ α₁ αPrime k₁ = α₁ := by
  classical
  simp [shiftAdjustedRiskLevels]
@[simp] lemma shiftAdjustedRiskLevels_of_ne {k₁ k : κ} (h : k ≠ k₁) (α₁ : unitInterval)
    (αPrime : κ → unitInterval) :
    shiftAdjustedRiskLevels k₁ α₁ αPrime k = shiftAdjustedLevel α₁ (αPrime k) := by
  classical
  simp [shiftAdjustedRiskLevels, h]

/-- Shift-adjusted multi-step calibration corollary: calibrating at `shiftAdjustedRiskLevels`
yields unconditional shift-inclusive bound `max (αPrime k) α₁` for every `k ≠ k₁`, and attains
the target overall ceiling `αPrime k` whenever `α₁ ≤ αPrime k`. -/
theorem multiStep_shiftAdjusted_calibration [MeasurableSpace Ctx] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace ActR] [MeasurableEq ActR]
    (hT : 0 < T) (hM : 0 < M) (Dbar : Measure ((Fin T → Ctx) × (Fin T → Z)))
    [IsProbabilityMeasure Dbar] {g : Θ → Ctx → Z → ℝ} (uStar : Fin T → Ctx → Z → ActR)
    (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    (huStar : ∀ t z, Measurable (fun xBar ↦ uStar t xBar z)) (J : Finset ι)
    (branch : ι → List (ℝ × Θ)) (K : Finset κ) {k₁ : κ} (hk₁ : k₁ ∈ K)
    {E : ℝ × Θ → κ → Set ((Fin T → Ctx) × (Fin T → Z))}
    (hE₁ : ∀ φ, E φ k₁ = seqMiscoverageEvent uStar (seqPredictedActionSet hT g uStar φ.1 φ.2))
    (hEMeas : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, k ≠ k₁ → MeasurableSet (E φ k))
    (α₁ : unitInterval) (αPrime : κ → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    let α := shiftAdjustedRiskLevels k₁ α₁ αPrime
    let loss : ℝ × Θ → κ → (Fin T → Ctx) × (Fin T → Z) → ℝ :=
      fun φ k ↦ (E φ k).indicator (fun _ ↦ 1)
    let ΦHat := fun cal : Fin M → (Fin T → Ctx) × (Fin T → Z) ↦ fixedSequenceSet J branch
      (fun φ : ℝ × Θ ↦ maxRiskPValue K ⟨k₁, hk₁⟩ (fun k ↦ rcipHBPValue (loss φ k) (α k) cal)) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
      seqMiscoverageRisk Dbar uStar (causalPredictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        ∀ k ∈ K, k ≠ k₁ →
          Dbar.real (seqMiscoverageEvent uStar
            (causalPredictedActionSet g uStar φ.1 φ.2) ∪ E φ k) ≤
              max (αPrime k : ℝ) (α₁ : ℝ) ∧
            ((α₁ : ℝ) ≤ (αPrime k : ℝ) →
              Dbar.real (seqMiscoverageEvent uStar
                (causalPredictedActionSet g uStar φ.1 φ.2) ∪ E φ k) ≤ (αPrime k : ℝ))} := by
  intro α loss ΦHat
  refine (multiStep_multiRisk_ood_control hT hM Dbar uStar hg huStar J branch K hk₁ hE₁ hEMeas α
    hδ).trans (measureReal_mono fun cal hcal φ hφ ↦ ?_)
  obtain ⟨hCov, _, _, hall⟩ := hcal φ hφ
  simp only [α, shiftAdjustedRiskLevels_self] at hCov
  refine ⟨hCov, fun k hk hne ↦ ?_⟩
  have hUnion := (hall k hk).2.1
  simp only [α, shiftAdjustedRiskLevels_self, shiftAdjustedRiskLevels_of_ne hne,
    add_coe_shiftAdjustedLevel] at hUnion
  exact ⟨hUnion, fun hle ↦ hUnion.trans_eq (max_eq_left hle)⟩
end MultiStepMultiRisk

/-! ### Intended-Domain Multi-Step Multi-Risk Non-Vacuity Witness -/
section MultiStepWitness
private noncomputable def multiStepWitnessLogits (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SortingIntent → ℝ
  | .vegetables | .produce => θ * x 0 | .toys => θ * x 1 | .orange => 0
private lemma measurable_multiStepWitnessLogits (θ : ℝ) (z : SortingIntent) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ multiStepWitnessLogits θ x z) := by
  cases z with
  | vegetables | produce =>
    exact measurable_const.mul (EuclideanSpace.proj 0).continuous.measurable
  | toys => exact measurable_const.mul (EuclideanSpace.proj 1).continuous.measurable
  | orange => exact measurable_const
private lemma sum_sortingIntent_witness {f : SortingIntent → ℝ} :
    (∑ z : SortingIntent, f z) = f .vegetables + f .produce + f .toys + f .orange := by
  rw [show (Finset.univ : Finset SortingIntent) = {.vegetables, .produce, .toys, .orange} by
    ext z; cases z <;> simp]; simp [add_assoc]
private lemma ne_eucl_00_10 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] :=
  fun h ↦ by have h0 := congrArg (· 0) h; norm_num at h0
private lemma ne_eucl_00_01 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] :=
  fun h ↦ by have h1 := congrArg (· 1) h; norm_num at h1
private lemma ne_eucl_10_01 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] :=
  fun h ↦ by have h0 := congrArg (· 0) h; norm_num at h0
private lemma multiStepWitness_agg (x : EuclideanSpace ℝ (Fin 2)) (z : SortingIntent) :
    let wV := Real.exp (Real.log 4 * x 0); let wT := Real.exp (Real.log 4 * x 1)
    aggregatedActionScore (intentConfidence multiStepWitnessLogits) sortingIntentBin (Real.log 4)
      x z = match z with
      | .vegetables | .produce => (wV + wV) / (wV + wV + wT + 1)
      | .toys => wT / (wV + wV + wT + 1) | .orange => 1 / (wV + wV + wT + 1) := by
  dsimp only; rw [aggregatedActionScore_eq_sum_ite]
  simp only [intentConfidence_eq_div, sum_sortingIntent_witness, multiStepWitnessLogits,
    Real.exp_zero, sortingIntentBin_vegetables, sortingIntentBin_produce, sortingIntentBin_toys,
    sortingIntentBin_orange]
  cases z <;> simp only [sortingIntentBin_vegetables, sortingIntentBin_produce,
    sortingIntentBin_toys, sortingIntentBin_orange, ne_eucl_00_10, ne_eucl_00_10.symm,
    ne_eucl_00_01, ne_eucl_00_01.symm, ne_eucl_10_01, ne_eucl_10_01.symm, ↓reduceIte] <;> ring

/-- Intended-domain `T = 2` closed-loop dynamical rollout witness on `EuclideanSpace ℝ (Fin 2)`
and `SortingIntent` with `intentConfidence`, strictly positive miscoverage/OOD and help risks,
nontrivial shift-inclusive target `4 / 5 < 1`, positive probability of nonempty `ΦHat`, and
simultaneous multi-step multi-risk control. -/
theorem multiStep_multiRisk_witness :
    ∃ (Dbar : Measure ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent)))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (obs : (t : Fin 2) → (Fin (t.1 + 1) → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
      (G : ℝ → EuclideanSpace ℝ (Fin 2) → SortingIntent → ℝ)
      (branch : Unit → List (ℝ × ℝ)) (α₁ : unitInterval) (αPrime : Bool → unitInterval),
      IsProbabilityMeasure Dbar ∧ (α₁ : ℝ) = 2 / 5 ∧ (αPrime true : ℝ) = 4 / 5 ∧
      (∀ θ z, Measurable (fun xBar ↦ intentConfidence G θ xBar z)) ∧
      let g := intentConfidence G
      let uLift : Fin 2 → EuclideanSpace ℝ (Fin 2) → SortingIntent → EuclideanSpace ℝ (Fin 2) :=
        fun _ _ ↦ sortingIntentBin
      let E : ℝ × ℝ → Bool →
          Set ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent)) :=
        fun φ b ↦ if b then seqHelpEvent g uLift φ.1 φ.2
          else seqMiscoverageEvent uLift
            (seqPredictedActionSet (by decide : 0 < 2) g uLift φ.1 φ.2)
      let α := shiftAdjustedRiskLevels false α₁ αPrime
      let loss := fun φ (b : Bool) ↦ (E φ b).indicator (fun _ ↦ (1 : ℝ))
      let ΦHat := fun cal : Fin 3 →
          (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent) ↦
        fixedSequenceSet ({()} : Finset Unit) branch (fun φ : ℝ × ℝ ↦
          maxRiskPValue ({false, true} : Finset Bool) ⟨false, by simp⟩
            (fun b ↦ rcipHBPValue (loss φ b) (α b) cal)) (1 / 2)
      (∃ x₀ uH zBar,
        nominalRolloutStates f obs uLift x₀ uH zBar 1 ≠ x₀ ∧
        rcipRolloutStates f obs g uLift (3 / 10) (Real.log 4) x₀ uH zBar =
          nominalRolloutStates f obs uLift x₀ uH zBar ∧
        (nominalLiftedContext f obs uLift x₀ uH zBar, zBar) ∈
          seqHelpEvent g uLift (3 / 10) (Real.log 4)) ∧
      0 < Dbar.real (stepOODEvent g uLift (3 / 10) (Real.log 4)) ∧
      0 < seqHelpRisk Dbar g uLift (3 / 10) (Real.log 4) ∧
      0 < (Measure.pi fun _ : Fin 3 ↦ Dbar).real {cal | (ΦHat cal).Nonempty} ∧
      1 / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ Dbar).real {cal | ∀ φ ∈ ΦHat cal,
        seqMiscoverageRisk Dbar uLift (causalPredictedActionSet g uLift φ.1 φ.2) ≤ 2 / 5 ∧
          Dbar.real (seqMiscoverageEvent uLift (causalPredictedActionSet g uLift φ.1 φ.2) ∪
            seqHelpEvent g uLift φ.1 φ.2) ≤ 4 / 5} := by
  have h4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ x u ↦ x + u.1 + u.2
  let obs : (t : Fin 2) → (Fin (t.1 + 1) → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun t h ↦ h (Fin.last t.1)
  let uLift : Fin 2 → EuclideanSpace ℝ (Fin 2) → SortingIntent → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ sortingIntentBin
  let g := intentConfidence multiStepWitnessLogits
  have hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z) :=
    fun θ z ↦ measurable_intentConfidence (measurable_multiStepWitnessLogits θ) z
  have huLift : ∀ t z, Measurable (fun xBar ↦ uLift t xBar z) := fun _ _ ↦ measurable_const
  let e₁ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent) :=
    (![!₂[1, 0], !₂[1, 0]], ![.vegetables, .produce])
  let x₀₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let uH₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 1], !₂[0, 0]]
  let zBar₂ : Fin 2 → SortingIntent := ![.vegetables, .toys]
  let e₂ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent) :=
    (nominalLiftedContext f obs uLift x₀₂ uH₂ zBar₂, zBar₂)
  let e₃ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent) :=
    (![!₂[0, 0], !₂[0, 0]], ![.orange, .vegetables])
  let Dbar : Measure ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent)) :=
    (5 : ℝ≥0∞)⁻¹ • (Measure.dirac e₁ + Measure.dirac e₁ + Measure.dirac e₁ +
      Measure.dirac e₂ + Measure.dirac e₃)
  have hq_pos : (0 : ℝ≥0∞) < (5 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  have hProb : IsProbabilityMeasure Dbar := ⟨by
    simp only [Dbar, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 + 1 = 5 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let α₁ : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
  let αPrime : Bool → unitInterval := fun b ↦
    if b then ⟨4 / 5, by norm_num, by norm_num⟩ else α₁
  let branch : Unit → List (ℝ × ℝ) := fun _ ↦ [(3 / 10, Real.log 4)]
  have hxNom₂_0 : nominalLiftedContext f obs uLift x₀₂ uH₂ zBar₂ 0 = !₂[1, 0] := by
    simp [nominalLiftedContext_apply, obs, stateHistory_apply, x₀₂]
  have hxNom₂_state1 : nominalRolloutStates f obs uLift x₀₂ uH₂ zBar₂ 1 = !₂[1, 1] := by
    have hstep := nominalRolloutStates_succ_lt f obs uLift x₀₂ uH₂ zBar₂ 0
    simp only [Fin.val_zero, zero_add] at hstep
    rw [hstep, nominalRolloutStates_zero]; ext i; fin_cases i <;> simp [f, x₀₂, uH₂, zBar₂, uLift]
  have hxNom₂_1 : nominalLiftedContext f obs uLift x₀₂ uH₂ zBar₂ 1 = !₂[1, 1] := by
    simp [nominalLiftedContext_apply, obs, stateHistory_apply, hxNom₂_state1]
  have hxNom₂_ne : nominalRolloutStates f obs uLift x₀₂ uH₂ zBar₂ 1 ≠ x₀₂ := by
    rw [hxNom₂_state1]; intro h; have h1 := congrArg (· 1) h; norm_num [x₀₂] at h1
  have he₂_mem : seqOptimalAction uLift e₂.1 e₂.2 ∈
      causalPredictedActionSet g uLift (3 / 10) (Real.log 4) e₂.1 := by
    intro t; fin_cases t
    · rw [seqOptimalAction_apply, uStar_mem_predictedActionSet_iff]
      change 3 / 10 ≤ aggregatedActionScore g sortingIntentBin (Real.log 4) (e₂.1 0) .vegetables
      rw [show e₂.1 0 = !₂[1, 0] from hxNom₂_0, multiStepWitness_agg]; simp [h4]; norm_num
    · rw [seqOptimalAction_apply, uStar_mem_predictedActionSet_iff]
      change 3 / 10 ≤ aggregatedActionScore g sortingIntentBin (Real.log 4) (e₂.1 1) .toys
      rw [show e₂.1 1 = !₂[1, 1] from hxNom₂_1, multiStepWitness_agg]; simp [h4]; norm_num
  have he₂_help : e₂ ∈ seqHelpEvent g uLift (3 / 10) (Real.log 4) := by
    refine ⟨1, (one_lt_ncard_predictedActionSet_iff g sortingIntentBin (3 / 10) (Real.log 4)
      (e₂.1 1)).mpr ⟨.vegetables, .toys,
        by rw [sortingIntentBin_vegetables, sortingIntentBin_toys]; exact ne_eucl_00_10, ?_,
        ?_⟩⟩ <;>
      · rw [show e₂.1 1 = !₂[1, 1] from hxNom₂_1, multiStepWitness_agg]; simp [h4]; norm_num
  have hSingle_10 : ∀ z, 3 / 10 ≤
      aggregatedActionScore g sortingIntentBin (Real.log 4) !₂[1, 0] z →
      sortingIntentBin z = !₂[0, 0] := fun z hz ↦ by
    rw [multiStepWitness_agg] at hz
    cases z <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      Real.exp_zero, h4] at hz <;> [exact sortingIntentBin_vegetables;
        exact sortingIntentBin_produce; norm_num at hz; norm_num at hz]
  have hSingle_00 : ∀ z, 3 / 10 ≤
      aggregatedActionScore g sortingIntentBin (Real.log 4) !₂[0, 0] z →
      sortingIntentBin z = !₂[0, 0] := fun z hz ↦ by
    rw [multiStepWitness_agg] at hz
    cases z <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      Real.exp_zero] at hz <;> [exact sortingIntentBin_vegetables;
        exact sortingIntentBin_produce; norm_num at hz; norm_num at hz]
  have he₃_ood : e₃ ∈ stepOODEvent g uLift (3 / 10) (Real.log 4) := by
    refine ⟨0, ?_, le_of_not_gt fun hgt ↦ ?_⟩
    · rw [uStar_mem_predictedActionSet_iff, show e₃.1 0 = !₂[0, 0] from rfl,
        show e₃.2 0 = .orange from rfl, multiStepWitness_agg]; simp; norm_num
    · obtain ⟨z₁, z₂, hne, h1, h2⟩ := (one_lt_ncard_predictedActionSet_iff g sortingIntentBin
        (3 / 10) (Real.log 4) !₂[0, 0]).mp hgt
      exact hne ((hSingle_00 z₁ h1).trans (hSingle_00 z₂ h2).symm)
  have he₁_not_miscov : e₁ ∉ seqMiscoverageEvent uLift
      (seqPredictedActionSet (by decide : 0 < 2) g uLift (3 / 10) (Real.log 4)) := by
    rw [seqMiscoverageEvent_seqPredictedActionSet_eq_causal (by decide : 0 < 2),
      mem_seqMiscoverageEvent_iff, not_not]
    intro t; rw [seqOptimalAction_apply, uStar_mem_predictedActionSet_iff]
    fin_cases t
    · change 3 / 10 ≤ aggregatedActionScore g sortingIntentBin (Real.log 4) !₂[1, 0] .vegetables
      rw [multiStepWitness_agg]; simp [h4]; norm_num
    · change 3 / 10 ≤ aggregatedActionScore g sortingIntentBin (Real.log 4) !₂[1, 0] .produce
      rw [multiStepWitness_agg]; simp [h4]; norm_num
  have he₁_not_help : e₁ ∉ seqHelpEvent g uLift (3 / 10) (Real.log 4) := by
    rw [mem_seqHelpEvent_iff]; rintro ⟨t, ht⟩
    have hx : e₁.1 t = !₂[1, 0] := by fin_cases t <;> rfl
    rw [hx] at ht
    obtain ⟨z₁, z₂, hne, h1, h2⟩ :=
      (one_lt_ncard_predictedActionSet_iff g sortingIntentBin (3 / 10) (Real.log 4) !₂[1, 0]).mp ht
    exact hne ((hSingle_10 z₁ h1).trans (hSingle_10 z₂ h2).symm)
  have hOOD_ge : (5 : ℝ≥0∞)⁻¹ ≤ Dbar (stepOODEvent g uLift (3 / 10) (Real.log 4)) := by
    simp only [Dbar, smul_apply, add_apply, Measure.dirac_apply_of_mem he₃_ood, smul_eq_mul]
    exact le_mul_of_one_le_right hq_pos.le le_add_self
  have hHelp_ge : (5 : ℝ≥0∞)⁻¹ ≤ Dbar (seqHelpEvent g uLift (3 / 10) (Real.log 4)) := by
    simp only [Dbar, smul_apply, add_apply, Measure.dirac_apply_of_mem he₂_help, smul_eq_mul]
    exact le_mul_of_one_le_right hq_pos.le (le_add_self.trans le_self_add)
  let E : ℝ × ℝ → Bool →
      Set ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent)) :=
    fun φ b ↦ if b then seqHelpEvent g uLift φ.1 φ.2
      else seqMiscoverageEvent uLift (seqPredictedActionSet (by decide : 0 < 2) g uLift φ.1 φ.2)
  let α := shiftAdjustedRiskLevels false α₁ αPrime
  let loss := fun φ (b : Bool) ↦ (E φ b).indicator (fun _ ↦ (1 : ℝ))
  let ΦHat := fun cal : Fin 3 →
      (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent) ↦
    fixedSequenceSet ({()} : Finset Unit) branch (fun φ : ℝ × ℝ ↦
      maxRiskPValue ({false, true} : Finset Bool) ⟨false, by simp⟩
        (fun b ↦ rcipHBPValue (loss φ b) (α b) cal)) (1 / 2)
  let cal₀ : Fin 3 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → SortingIntent) := fun _ ↦ e₁
  have hcal₀_ne : (ΦHat cal₀).Nonempty := by
    refine ⟨(3 / 10, Real.log 4), mem_fixedSequenceSet_iff.mpr ⟨(), Finset.mem_singleton_self (),
      ⟨0, Nat.zero_lt_one⟩, rfl, fun m _ ↦ ?_⟩⟩; rw [Fin.eq_zero m]
    change maxRiskPValue ({false, true} : Finset Bool) ⟨false, by simp⟩
      (fun b ↦ rcipHBPValue (loss (3 / 10, Real.log 4) b) (α b) cal₀) ≤
        (1 / 2) / (({()} : Finset Unit).card : ℝ)
    rw [Finset.card_singleton, Nat.cast_one, div_one]
    refine (maxRiskPValue_le_iff (K := ({false, true} : Finset Bool)) ⟨false, by simp⟩).mpr ?_
    intro b _; cases b
    · rw [rcipHBPValue_eq_zero_eval (α false)
        (by simp [empiricalRisk_def, loss, E, cal₀, he₁_not_miscov])]; simp [α, α₁]; norm_num
    · rw [rcipHBPValue_eq_zero_eval (α true)
        (by simp [empiricalRisk_def, loss, E, cal₀, he₁_not_help])]
      simp [α, α₁, αPrime]; norm_num
  have hPi_pos : 0 < (Measure.pi fun _ : Fin 3 ↦ Dbar).real {cal | (ΦHat cal).Nonempty} := by
    have hDe₁ : (5 : ℝ≥0∞)⁻¹ ≤ Dbar {e₁} := by
      simp only [Dbar, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton e₁),
        smul_eq_mul]
      exact le_mul_of_one_le_right hq_pos.le
        (((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add)
    have hpi_pos : 0 < (Measure.pi fun _ : Fin 3 ↦ Dbar)
        (Set.univ.pi fun _ : Fin 3 ↦ ({e₁} : Set _)) := by
      rw [Measure.pi_pi, Fin.prod_univ_three]
      exact (ENNReal.mul_pos (ENNReal.mul_pos hq_pos.ne' hq_pos.ne').ne' hq_pos.ne').trans_le
        (mul_le_mul' (mul_le_mul' hDe₁ hDe₁) hDe₁)
    refine lt_of_lt_of_le (ENNReal.toReal_pos hpi_pos.ne' (measure_ne_top _ _))
      (measureReal_mono fun cal hcal ↦ ?_)
    exact (funext fun i ↦ Set.mem_singleton_iff.mp (hcal i trivial) : cal = cal₀) ▸ hcal₀_ne
  have hCalib := multiStep_shiftAdjusted_calibration (by decide : 0 < 2) (by decide : 0 < 3)
    Dbar uLift hg huLift ({()} : Finset Unit) branch ({false, true} : Finset Bool)
    (k₁ := false) (by simp) (E := E) (fun _ ↦ rfl)
    (fun _ _ φ _ b _ hb ↦ by
      cases b with
      | false => exact absurd rfl hb
      | true => exact measurableSet_seqHelpEvent φ.1 (hg φ.2) huLift)
    α₁ αPrime (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨Dbar, f, obs, multiStepWitnessLogits, branch, α₁, αPrime, hProb, rfl, rfl, hg,
    ⟨x₀₂, uH₂, zBar₂, hxNom₂_ne,
      (rcipRollout_eq_nominalRollout_of_mem_causalPredictedActionSet f obs g uLift (3 / 10)
        (Real.log 4) x₀₂ uH₂ zBar₂ he₂_mem).1, he₂_help⟩,
    ENNReal.toReal_pos (hq_pos.trans_le hOOD_ge).ne' (measure_ne_top Dbar _),
    ENNReal.toReal_pos (hq_pos.trans_le hHelp_ge).ne' (measure_ne_top Dbar _), hPi_pos, ?_⟩
  refine (by norm_num : (1 : ℝ) / 2 = 1 - 1 / 2).trans_le (hCalib.trans
    (measureReal_mono fun cal hcal φ hφ ↦ ?_))
  obtain ⟨hCov, hSec⟩ := hcal φ hφ
  exact ⟨hCov, (hSec true (by simp) (by decide)).2 (by norm_num [α₁, αPrime])⟩
end MultiStepWitness
end Papers.arxiv_2403_15959
