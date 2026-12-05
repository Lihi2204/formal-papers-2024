module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "Self-Calibrated Transit
   Service Monitoring Using Automated Collected Data", arXiv:2401.03121,
   https://arxiv.org/abs/2401.03121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03121.Calibration
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic

/-!
# Hong Kong MTR Case Study Parameters, Exit-Flow RMSE, and Concrete Simulation Witness

This module formalizes the Hong Kong Mass Transit Railway (MTR) case study setting and
evaluation metrics from Section 4 (`\label{ref_case}`, Table 1 `\label{tab_beta}`) of Hongyu Guo,
*Self-Calibrated Transit Service Monitoring Using Automated Collected Data* (`arXiv:2401.03121`):

1. **MTR case study parameters (`MTRConfig`)**: study period 17:00–20:00 (warm-up 17:00–18:00,
   estimation window 18:00–19:00, cool-down 19:00–20:00), interval length $\tau = 15$ min
   (`900` s), commonality exponent $\gamma = 5$, KL trade-off weight $\eta = 600$, sample-size
   threshold $Q^{\mathrm{KL}} = 50$, walking speed $1.5\text{ m/s}$, and maximum iterations
   `100`.
2. **Table 1 C-logit parameters and relative walk time**: exact Table 1 vectors
   `mtrTrueParams` ($\boldsymbol{\beta}^* = (-0.147, -1.271, -0.573, -3.679)$) and
   `mtrEstimatedParams` ($\hat{\boldsymbol{\beta}} = (-0.183, -1.666, -0.715, -4.852)$),
   strict negativity of all preference weights, and `relativeWalkTime` ($\text{total walk time} /
   \text{map distance}$) with path-attribute construction `mtrPathAttr`.
3. **Aggregated OD exit-flow RMSE**: `exitFlowRMSE` bridged directly to
   `ProbabilityTheory.sampleRMSE` and `Statistics.sampleMSE` from
   `PaperLib.Statistics.ErrorMetrics.Basic`, with nonnegativity, self-vanishing, and
   minimizer equivalence.
4. **Concrete intended-domain MTR-style witness**: a 4-station, 2-line, 3-path transfer
   subnetwork with tight train capacity causing a left-behind passenger at departure, verifying
   joint satisfiability of `CapacityInvariant`, `totalPassengers_runSimulation`,
   `journeyTime_nonneg_of_initial`, strict commonality separation (`commonalityFactor`),
   strictly positive C-logit path probabilities (`cLogitProb`), and zero synthetic calibration
   objective at `mtrTrueParams` (`calibrationObjective_self_eq_zero`).

## Main declarations

- `Papers.arxiv_2401_03121.MTRConfig`, `Papers.arxiv_2401_03121.mtrConfig`:
  Section 4.2–4.3 case study configuration parameters.
- `Papers.arxiv_2401_03121.mtrTrueParams`, `Papers.arxiv_2401_03121.mtrEstimatedParams`:
  Table 1 true and estimated C-logit parameters.
- `Papers.arxiv_2401_03121.relativeWalkTime`, `Papers.arxiv_2401_03121.mtrPathAttr`:
  relative walk time and 3-attribute path feature vector (`Section 4.2`).
- `Papers.arxiv_2401_03121.exitFlowRMSE`, `Papers.arxiv_2401_03121.exitFlowRMSE_nonneg`,
  `Papers.arxiv_2401_03121.exitFlowRMSE_sq_eq_sampleMSE`,
  `Papers.arxiv_2401_03121.exitFlowRMSE_eq_zero_iff`:
  OD exit-flow RMSE evaluation metric (`Section 4.4`).
- `Papers.arxiv_2401_03121.exists_intended_domain_transit_witness`:
  concrete non-degenerate multi-path, multi-line transfer, capacity-constrained witness.

## Source correspondence

- `main.tex` (`arXiv:2401.03121`), Section 4:
  - Section 4.1–4.3: `MTRConfig`, `mtrConfig`, `mtrTrueParams`, `mtrEstimatedParams`,
    `relativeWalkTime`, `mtrPathAttr`.
  - Table 1: `mtrTrueParams`, `mtrEstimatedParams`,
    `mtrTrueParams_neg`, `mtrEstimatedParams_neg`.
  - Section 4.4 (RMSE evaluation): `exitFlowRMSE`, `exitFlowRMSE_nonneg`,
    `exitFlowRMSE_sq_eq_sampleMSE`, `exitFlowRMSE_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2401_03121

/-! ### MTR Case Study Configuration and Table 1 Parameters -/

section MTRParameters

/-- Case study configuration parameters (Sections 4.1–4.3). -/
@[ext]
structure MTRConfig where
  /-- Commonality factor exponent $\gamma$. -/
  gamma : ℝ
  /-- Objective trade-off weight $\eta$ for KL divergence. -/
  eta : ℝ
  /-- Minimum observed OD exit flow $Q^{\mathrm{KL}}$ for $\mathcal{WT}^*$. -/
  qKL : ℝ
  /-- Discrete time-interval length $\tau$ in seconds. -/
  intervalSec : ℝ
  /-- Average passenger walking speed in $\mathrm{m/s}$. -/
  walkSpeed : ℝ
  /-- Maximum optimization iterations. -/
  maxIter : ℕ

/-- Concrete Hong Kong MTR case study settings from Sections 4.2–4.3:
$\gamma = 5$, $\eta = 600$, $Q^{\mathrm{KL}} = 50$, $\tau = 900\text{ s}$ (15 min),
walking speed $1.5\text{ m/s}$, and maximum iterations $100$. -/
def mtrConfig : MTRConfig where
  gamma := 5
  eta := 600
  qKL := 50
  intervalSec := 900
  walkSpeed := 1.5
  maxIter := 100

lemma mtrConfig_pos :
    0 < mtrConfig.gamma ∧ 0 < mtrConfig.eta ∧ 0 < mtrConfig.qKL ∧
      0 < mtrConfig.intervalSec ∧ 0 < mtrConfig.walkSpeed := by
  simp [mtrConfig]
  norm_num

/-- Study-period discrete time grid: 17:00–20:00 (seconds past midnight `[61200, 72000)`),
partitioned into 12 intervals of 15 minutes (`900` s), matching Figures 7(a)–(b) time indices
`64800`–`68400` (`18:00`–`19:00`). -/
def mtrStudyGrid : TimeGrid where
  startTime := 61200
  stepLen := 900
  numIntervals := 12

lemma mtrStudyGrid_isPosStep : mtrStudyGrid.IsPosStep := by
  dsimp [mtrStudyGrid]
  rw [TimeGrid.isPosStep_iff]
  norm_num

/-- Ground-truth C-logit parameters $\boldsymbol{\beta}^*$ from Table 1:
in-vehicle time `-0.147`, relative walk time `-1.271`, number of transfers `-0.573`,
commonality factor `-3.679`. -/
noncomputable def mtrTrueParams : CLogitParams 3 where
  betaX := WithLp.toLp 2 ![-0.147, -1.271, -0.573]
  betaF := -3.679

/-- Estimated C-logit parameters $\hat{\boldsymbol{\beta}}$ from Table 1:
in-vehicle time `-0.183`, relative walk time `-1.666`, number of transfers `-0.715`,
commonality factor `-4.852`. -/
noncomputable def mtrEstimatedParams : CLogitParams 3 where
  betaX := WithLp.toLp 2 ![-0.183, -1.666, -0.715]
  betaF := -4.852

/-- All preference weights in `mtrTrueParams` are strictly negative (Section 4.2). -/
theorem mtrTrueParams_neg :
    (∀ k : Fin 3, mtrTrueParams.betaX.ofLp k < 0) ∧ mtrTrueParams.betaF < 0 := by
  refine ⟨fun k ↦ ?_, by norm_num [mtrTrueParams]⟩
  fin_cases k <;> norm_num [mtrTrueParams]

/-- All preference weights in `mtrEstimatedParams` are strictly negative. -/
theorem mtrEstimatedParams_neg :
    (∀ k : Fin 3, mtrEstimatedParams.betaX.ofLp k < 0) ∧ mtrEstimatedParams.betaF < 0 := by
  refine ⟨fun k ↦ ?_, by norm_num [mtrEstimatedParams]⟩
  fin_cases k <;> norm_num [mtrEstimatedParams]

/-- Relative walk time of a path (Section 4.2): total walk time (access + transfers + egress)
divided by the map distance of the path. -/
noncomputable def relativeWalkTime (accessWalk transferWalk egressWalk mapDistance : ℝ) : ℝ :=
  (accessWalk + transferWalk + egressWalk) / mapDistance

lemma relativeWalkTime_def (accessWalk transferWalk egressWalk mapDistance : ℝ) :
    relativeWalkTime accessWalk transferWalk egressWalk mapDistance =
      (accessWalk + transferWalk + egressWalk) / mapDistance :=
  rfl

lemma relativeWalkTime_nonneg {accessWalk transferWalk egressWalk mapDistance : ℝ}
    (ha : 0 ≤ accessWalk) (ht : 0 ≤ transferWalk) (he : 0 ≤ egressWalk)
    (hd : 0 < mapDistance) :
    0 ≤ relativeWalkTime accessWalk transferWalk egressWalk mapDistance := by
  rw [relativeWalkTime_def]
  exact div_nonneg (by linarith) hd.le

/-- Three-component path attribute vector `(inVehicleTime, relativeWalkTime, numTransfers)`
for the Hong Kong MTR case study (Section 4.2 and Table 1). -/
noncomputable def mtrPathAttr (inVehTime relWalkTime numTransfers : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![inVehTime, relWalkTime, numTransfers]

end MTRParameters

/-! ### Aggregated OD Exit-Flow RMSE (Section 4.4) -/

section ExitFlowRMSE

/-- Aggregated OD exit-flow root mean square error $\mathrm{RMSE}$ over a finite set of
origin-time pairs `s : Finset (Station × T)` (Section 4.4), defined via
`ProbabilityTheory.sampleRMSE`. -/
noncomputable def exitFlowRMSE {Station T : Type*} (s : Finset (Station × T))
    (predFlow trueFlow : Station × T → ℝ) : ℝ :=
  PaperLib.Statistics.sampleRMSE s (fun p ↦ predFlow p - trueFlow p)

lemma exitFlowRMSE_def {Station T : Type*} (s : Finset (Station × T))
    (predFlow trueFlow : Station × T → ℝ) :
    exitFlowRMSE s predFlow trueFlow =
      PaperLib.Statistics.sampleRMSE s (fun p ↦ predFlow p - trueFlow p) :=
  rfl

theorem exitFlowRMSE_nonneg {Station T : Type*} (s : Finset (Station × T))
    (predFlow trueFlow : Station × T → ℝ) :
    0 ≤ exitFlowRMSE s predFlow trueFlow :=
  PaperLib.Statistics.sampleRMSE_nonneg s _

theorem exitFlowRMSE_self {Station T : Type*} (s : Finset (Station × T))
    (trueFlow : Station × T → ℝ) :
    exitFlowRMSE s trueFlow trueFlow = 0 := by
  simp [exitFlowRMSE_def]

theorem exitFlowRMSE_symm {Station T : Type*} (s : Finset (Station × T))
    (predFlow trueFlow : Station × T → ℝ) :
    exitFlowRMSE s predFlow trueFlow = exitFlowRMSE s trueFlow predFlow := by
  rw [exitFlowRMSE_def, exitFlowRMSE_def]
  simp only [PaperLib.Statistics.sampleRMSE_apply]
  congr 2
  exact Finset.sum_congr rfl fun p _ ↦ sub_sq_comm _ _

/-- Quadratic equivalence between `exitFlowRMSE` and `PaperLib.Statistics.sampleMSE`. -/
theorem exitFlowRMSE_sq_eq_sampleMSE {Station T : Type*} (s : Finset (Station × T))
    (predFlow trueFlow : Station × T → ℝ) :
    exitFlowRMSE s predFlow trueFlow ^ 2 = PaperLib.Statistics.sampleMSE s predFlow trueFlow := by
  rw [exitFlowRMSE_def, ← PaperLib.Statistics.sampleMSE_eq_sampleRMSE_sq]

/-- On a nonempty evaluation grid `s`, `exitFlowRMSE` vanishes iff predicted and true OD exit
flows agree on every `(o, t) ∈ s`. -/
theorem exitFlowRMSE_eq_zero_iff {Station T : Type*} {s : Finset (Station × T)}
    (hs : s.Nonempty) (predFlow trueFlow : Station × T → ℝ) :
    exitFlowRMSE s predFlow trueFlow = 0 ↔ ∀ p ∈ s, predFlow p = trueFlow p := by
  constructor
  · intro h
    have hsq : PaperLib.Statistics.sampleMSE s predFlow trueFlow = 0 := by
      rw [← exitFlowRMSE_sq_eq_sampleMSE, h, zero_pow two_ne_zero]
    exact (PaperLib.Statistics.sampleMSE_eq_zero_iff hs predFlow trueFlow).mp hsq
  · intro h
    have hsq : exitFlowRMSE s predFlow trueFlow ^ 2 = 0 := by
      rw [exitFlowRMSE_sq_eq_sampleMSE]
      exact (PaperLib.Statistics.sampleMSE_eq_zero_iff hs predFlow trueFlow).mpr h
    exact sq_eq_zero_iff.mp hsq

/-- Minimizing `exitFlowRMSE` over a parameter set `S` is equivalent to minimizing
`PaperLib.Statistics.sampleMSE`. -/
theorem isMinOn_exitFlowRMSE_iff_sampleMSE {Station T α : Type*} (s : Finset (Station × T))
    (pred : α → Station × T → ℝ) (trueFlow : Station × T → ℝ) (S : Set α) (θ₀ : α) :
    IsMinOn (fun θ ↦ exitFlowRMSE s (pred θ) trueFlow) S θ₀ ↔
      IsMinOn (fun θ ↦ PaperLib.Statistics.sampleMSE s (pred θ) trueFlow) S θ₀ :=
  PaperLib.Statistics.isMinOn_sampleRMSE_iff_isMinOn_sampleMSE s pred trueFlow S θ₀

end ExitFlowRMSE

/-! ### Concrete Intended-Domain Transit Simulation & Calibration Witness -/

section Witness

private def wPathStations (p : Fin 3) : Finset (Fin 4) :=
  match p with
  | 0 => {0, 1, 3}
  | 1 => {0, 1, 2, 3}
  | 2 => {0, 2, 3}

private def wOps : TransitOps (Fin 4) (Fin 4) (Fin 2) (Fin 3) where
  pathSpec p :=
    match p with
    | 0 => ⟨0, 3, wPathStations 0, [⟨0, 1⟩, ⟨1, 3⟩]⟩
    | 1 => ⟨0, 3, wPathStations 1, [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩]⟩
    | 2 => ⟨0, 3, wPathStations 2, [⟨0, 2⟩, ⟨2, 3⟩]⟩
  trainCapacity tr := if tr = 0 then 2 else 1
  accessTime _ := 1
  transferTime _ _ := 2
  egressTime _ := 1

private def wEvents : List (TransitEvent (Fin 2) (Fin 4)) :=
  [ ⟨0, 5, 0, .departure⟩,
    ⟨0, 10, 1, .arrival⟩,
    ⟨1, 15, 1, .departure⟩,
    ⟨1, 20, 2, .arrival⟩,
    ⟨1, 22, 2, .departure⟩,
    ⟨1, 30, 3, .arrival⟩ ]

private def wDemand : List (PassengerEntry (Fin 4) (Fin 3)) :=
  [ ⟨0, 0, 3, 1, 0⟩,
    ⟨1, 0, 3, 2, 1⟩,
    ⟨2, 0, 3, 2, 2⟩ ]

private noncomputable def wAttr (p : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match p with
  | 0 => mtrPathAttr 12 (relativeWalkTime 60 120 60 1000) 1
  | 1 => mtrPathAttr 16 (relativeWalkTime 60 240 60 1200) 2
  | 2 => mtrPathAttr 14 (relativeWalkTime 60 120 60 1100) 1

private lemma wPathStations_nonempty (i : Fin 3) : (wPathStations i).Nonempty := by
  fin_cases i <;> decide

private lemma wEvents_pairwise : wEvents.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time) := by
  dsimp [wEvents]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  norm_num

private lemma wOps_nonneg : IsNonnegWalkTimes wOps := by
  rw [isNonnegWalkTimes_iff]
  refine ⟨fun _ ↦ by norm_num [wOps], fun _ _ ↦ by norm_num [wOps], fun _ ↦ by norm_num [wOps]⟩

private lemma wOps_stepTwo_leftBehind :
    ∃ q ∈ (runSimulation wOps (initialSimState wDemand)
      (wEvents.take 3)).queues 1, q.kind = .leftBehind := by
  classical
  have heq : wEvents.take 3 =
      [⟨0, 5, 0, .departure⟩, ⟨0, 10, 1, .arrival⟩, ⟨1, 15, 1, .departure⟩] := rfl
  rw [heq, runSimulation_cons, runSimulation_cons, runSimulation_cons, runSimulation_nil]
  have hp12 : (2 : ℝ) ≤ 5 := by norm_num
  have hAssign5 :
      assignEntering wOps (initialSimState (Platform := Fin 4) (Train := Fin 2) wDemand) 5 =
        { onboard := fun _ ↦ []
          queues := fun pl ↦
            if pl = 0 then
              [⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩,
               ⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩,
               ⟨.newTapIn, 3, 2, 0, 3, 2, 2, 0⟩]
            else []
          completed := []
          unassigned := [] } := by
    have hent :
        enteringPassengers (initialSimState (Platform := Fin 4) (Train := Fin 2)
          wDemand).unassigned 5 = wDemand := by
      rw [initialSimState_unassigned, enteringPassengers_def]
      dsimp [wDemand]
      simp [hp12]
    have hrem :
        remainingPassengers (initialSimState (Platform := Fin 4) (Train := Fin 2)
          wDemand).unassigned 5 = [] := by
      rw [initialSimState_unassigned, remainingPassengers_def]
      dsimp [wDemand]
      simp [hp12]
    rw [assignEntering_def, hent, hrem]
    dsimp [wDemand]
    rw [admitOneEntering_def, admitOneEntering_def, admitOneEntering_def]
    dsimp [wOps]
    have hadd1 : (1 : ℝ) + 1 = 2 := by norm_num
    have hadd2 : (2 : ℝ) + 1 = 3 := by norm_num
    have hf01 : fcfsLe (⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩ : QueuedPassenger (Fin 4) (Fin 3))
        ⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩ = false :=
      fcfsLe_false_of_arrivalTime_lt (by norm_num)
    have hf02 : fcfsLe (⟨.newTapIn, 3, 2, 0, 3, 2, 2, 0⟩ : QueuedPassenger (Fin 4) (Fin 3))
        ⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩ = false :=
      fcfsLe_false_of_arrivalTime_lt (by norm_num)
    have hf12 : fcfsLe (⟨.newTapIn, 3, 2, 0, 3, 2, 2, 0⟩ : QueuedPassenger (Fin 4) (Fin 3))
        ⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩ = false := by
      rw [fcfsLe_of_arrivalTime_eq (by norm_num)]
      decide
    have hins1 :
        insertQueueSorted fcfsLe
            (⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩ : QueuedPassenger (Fin 4) (Fin 3))
            [⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩] =
          [⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩, ⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩] := by
      rw [insertQueueSorted_cons, hf01]
      rfl
    have hins2 :
        insertQueueSorted fcfsLe
            (⟨.newTapIn, 3, 2, 0, 3, 2, 2, 0⟩ : QueuedPassenger (Fin 4) (Fin 3))
            [⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩, ⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩] =
          [⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩,
           ⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩,
           ⟨.newTapIn, 3, 2, 0, 3, 2, 2, 0⟩] := by
      rw [insertQueueSorted_cons, hf02]
      simp only [Bool.false_eq_true, ite_false, insertQueueSorted_cons, hf12]
      rfl
    simp only [enqueueAt_def, initialSimState_queues, Function.update_self,
      insertQueueSorted_nil, hadd1, hadd2, hins1, hins2]
    congr 1
    funext pl
    rcases eq_or_ne pl 0 with rfl | hpl
    · simp only [Function.update_self, ite_true]
    · simp [hpl]
  have hStep1 :
      stepEvent wOps (initialSimState (Platform := Fin 4) (Train := Fin 2) wDemand)
          ⟨0, 5, 0, .departure⟩ =
        { onboard := fun tr ↦
            if tr = 0 then
              [⟨0, 0, 3, 1, 0, 0⟩, ⟨1, 0, 3, 2, 1, 0⟩]
            else []
          queues := fun pl ↦
            if pl = 0 then [⟨.leftBehind, 3, 2, 0, 3, 2, 2, 0⟩] else []
          completed := []
          unassigned := [] } := by
    rw [stepEvent_def]
    dsimp only
    rw [hAssign5, processDeparture_def]
    dsimp [wOps]
    have h2 : (2 : ℝ) ≤ 5 := by norm_num
    have h3 : (3 : ℝ) ≤ 5 := by norm_num
    have hready :
        ∀ {q : List (QueuedPassenger (Fin 4) (Fin 3))},
          q = [⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩,
               ⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩,
               ⟨.newTapIn, 3, 2, 0, 3, 2, 2, 0⟩] →
          readyQueue q 5 = q := by
      rintro q rfl
      rw [readyQueue_def]
      simp [h2, h3]
    have hnot :
        ∀ {q : List (QueuedPassenger (Fin 4) (Fin 3))},
          q = [⟨.newTapIn, 2, 0, 0, 3, 1, 0, 0⟩,
               ⟨.newTapIn, 3, 1, 0, 3, 2, 1, 0⟩,
               ⟨.newTapIn, 3, 2, 0, 3, 2, 2, 0⟩] →
          notReadyQueue q 5 = [] := by
      rintro q rfl
      rw [notReadyQueue_def]
      simp [h2, h3]
    congr 1
    · funext tr
      rcases eq_or_ne tr 0 with rfl | htr
      · rw [Function.update_self]
        rw [hready rfl]
        simp [QueuedPassenger.toOnboard_def]
      · rw [Function.update_of_ne htr]
        simp [htr]
    · funext pl
      rcases eq_or_ne pl 0 with rfl | hpl
      · rw [Function.update_self]
        rw [hready rfl, hnot rfl]
        simp
      · simp [hpl]
  have hStep2 :
      stepEvent wOps (stepEvent wOps
          (initialSimState (Platform := Fin 4) (Train := Fin 2) wDemand)
          ⟨0, 5, 0, .departure⟩) ⟨0, 10, 1, .arrival⟩ =
        { onboard := fun _ ↦ []
          queues := fun pl ↦
            if pl = 1 then
              [⟨.transfer, 12, 0, 0, 3, 1, 0, 1⟩,
               ⟨.transfer, 12, 1, 0, 3, 2, 1, 1⟩]
            else if pl = 0 then
              [⟨.leftBehind, 3, 2, 0, 3, 2, 2, 0⟩]
            else []
          completed := []
          unassigned := [] } := by
    rw [stepEvent_def]
    dsimp only
    rw [hStep1, assignEntering_of_unassigned_nil wOps _ rfl, processArrival_def]
    dsimp only
    simp only [ite_true]
    have hsh0 : shouldOffloadPassenger wOps ⟨0, 10, 1, .arrival⟩ ⟨0, 0, 3, 1, 0, 0⟩ = true := by
      rw [shouldOffloadPassenger_def]
      dsimp [wOps]
      decide
    have hsh1 : shouldOffloadPassenger wOps ⟨0, 10, 1, .arrival⟩ ⟨1, 0, 3, 2, 1, 0⟩ = true := by
      rw [shouldOffloadPassenger_def]
      dsimp [wOps]
      decide
    have hfilt1 :
        List.filter (shouldOffloadPassenger wOps ⟨0, 10, 1, .arrival⟩)
          [⟨0, 0, 3, 1, 0, 0⟩, ⟨1, 0, 3, 2, 1, 0⟩] =
          [⟨0, 0, 3, 1, 0, 0⟩, ⟨1, 0, 3, 2, 1, 0⟩] := by
      simp [hsh0, hsh1]
    have hfilt2 :
        List.filter (fun p ↦ !shouldOffloadPassenger wOps ⟨0, 10, 1, .arrival⟩ p)
          [⟨0, 0, 3, 1, 0, 0⟩, ⟨1, 0, 3, 2, 1, 0⟩] = [] := by
      simp [hsh0, hsh1]
    rw [hfilt1, hfilt2, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    rw [offloadOne_def, offloadOne_def]
    dsimp [wOps]
    simp only [List.getElem?_cons_zero]
    have h12 : (10 : ℝ) + 2 = 12 := by norm_num
    have hf01 : fcfsLe (⟨.transfer, 12, 1, 0, 3, 2, 1, 1⟩ : QueuedPassenger (Fin 4) (Fin 3))
        ⟨.transfer, 12, 0, 0, 3, 1, 0, 1⟩ = false := by
      rw [fcfsLe_of_arrivalTime_eq (by norm_num)]
      decide
    have hins :
        insertQueueSorted fcfsLe
            (⟨.transfer, 12, 1, 0, 3, 2, 1, 1⟩ : QueuedPassenger (Fin 4) (Fin 3))
            [⟨.transfer, 12, 0, 0, 3, 1, 0, 1⟩] =
          [⟨.transfer, 12, 0, 0, 3, 1, 0, 1⟩, ⟨.transfer, 12, 1, 0, 3, 2, 1, 1⟩] := by
      rw [insertQueueSorted_cons, hf01]
      rfl
    rw [h12]
    simp only [enqueueAt_def]
    have hne10 : ((1 : Fin 4) = 0) ↔ False := by decide
    congr 1
    · funext tr
      rcases eq_or_ne tr 0 with rfl | htr
      · simp
      · simp [htr]
    · funext pl
      rcases eq_or_ne pl 1 with rfl | hpl
      · simp [hne10, hins]
      · simp [hpl]
  rw [stepEvent_def]
  dsimp only
  rw [hStep2, assignEntering_of_unassigned_nil wOps _ rfl, processDeparture_def]
  dsimp [wOps]
  have h12 : (12 : ℝ) ≤ 15 := by norm_num
  have hready :
      ∀ {q : List (QueuedPassenger (Fin 4) (Fin 3))},
        q = [⟨.transfer, 12, 0, 0, 3, 1, 0, 1⟩, ⟨.transfer, 12, 1, 0, 3, 2, 1, 1⟩] →
        readyQueue q 15 = q := by
    rintro q rfl
    rw [readyQueue_def]
    simp [h12]
  have hnot :
      ∀ {q : List (QueuedPassenger (Fin 4) (Fin 3))},
        q = [⟨.transfer, 12, 0, 0, 3, 1, 0, 1⟩, ⟨.transfer, 12, 1, 0, 3, 2, 1, 1⟩] →
        notReadyQueue q 15 = [] := by
    rintro q rfl
    rw [notReadyQueue_def]
    simp [h12]
  refine ⟨⟨.leftBehind, 12, 1, 0, 3, 2, 1, 1⟩, ?_, rfl⟩
  rw [Function.update_self, hready rfl, hnot rfl]
  simp

private def wDemandBase : List (DemandEntry (Fin 4)) :=
  [ ⟨0, 0, 3, 1⟩,
    ⟨1, 0, 3, 2⟩,
    ⟨2, 0, 3, 2⟩ ]

/-- Non-vacuous intended-domain witness combining all components of the paper:
4-station / 2-train / 3-overlapping-path transfer network with tight capacity (`train 1` cap `1`),
nonnegative walk times, sorted schedule, verified `CapacityInvariant`, exact `totalPassengers`
conservation (`3` passengers), nonnegative journey times, left-behind queuing at `train 1`'s
capacity-constrained departure, strictly positive C-logit choice probabilities under
`mtrTrueParams` and $\gamma = 5$, zero simulator-coupled `transitCalibrationObjective` at
`mtrTrueParams`, and vanishing self-RMSE. -/
theorem exists_intended_domain_transit_witness :
    ∃ (ops : TransitOps (Fin 4) (Fin 4) (Fin 2) (Fin 3))
      (stations : Fin 3 → Finset (Fin 4))
      (attr : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (demand : List (PassengerEntry (Fin 4) (Fin 3)))
      (demandBase : List (DemandEntry (Fin 4)))
      (events : List (TransitEvent (Fin 2) (Fin 4))),
      IsNonnegWalkTimes ops ∧
      (∀ i : Fin 3, (stations i).Nonempty) ∧
      events.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time) ∧
      CapacityInvariant ops (runSimulation ops (initialSimState demand) events) ∧
      totalPassengers (runSimulation ops (initialSimState demand) events) = 3 ∧
      (∀ c ∈ (runSimulation ops (initialSimState demand) events).completed,
        0 ≤ c.journeyTime) ∧
      (∃ q ∈ (runSimulation ops (initialSimState demand) (events.take 3)).queues 1,
        q.kind = .leftBehind) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 < cLogitProb Finset.univ mtrTrueParams attr
          (commonalityFactor Finset.univ stations mtrConfig.gamma) i) ∧
      (∀ (hOD : ∀ _ : Fin demandBase.length, ((Finset.univ : Finset (Fin 3))).Nonempty)
        (classifyBin : CompletedTrip (Fin 4) (Fin 3) → Option (Fin 4))
        (fallback : Fin 4 → ℝ),
        let cf := commonalityFactor Finset.univ stations mtrConfig.gamma
        let odAlts : Fin 4 × Fin 4 → Finset (Fin 3) := fun _ ↦ Finset.univ
        let obsFlow := expectedSimExitFlow ops demandBase events mtrStudyGrid odAlts hOD attr cf
          mtrTrueParams
        let obsDist := fun w t ↦ expectedSimJourneyDist ops demandBase events mtrStudyGrid odAlts
          hOD attr cf classifyBin mtrTrueParams fallback w t
        transitCalibrationObjective ops demandBase events mtrStudyGrid odAlts hOD attr cf
          classifyBin fallback Finset.univ Finset.univ obsFlow mtrConfig.qKL mtrConfig.eta
          obsDist mtrTrueParams = 0 ∧
        exitFlowRMSE (Finset.univ : Finset (Fin 4 × Fin 12))
          (fun p ↦ obsFlow (p.1, 3) p.2) (fun p ↦ obsFlow (p.1, 3) p.2) = 0) := by
  have hcap :=
    capacityInvariant_runSimulation wOps (capacityInvariant_initial wOps wDemand) wEvents
  have htot := totalPassengers_runSimulation wOps (initialSimState wDemand) wEvents
  have hj := journeyTime_nonneg_of_initial wOps_nonneg wDemand wEvents_pairwise
  refine ⟨wOps, wPathStations, wAttr, wDemand, wDemandBase, wEvents,
    wOps_nonneg, wPathStations_nonempty, wEvents_pairwise, hcap, htot, hj,
    wOps_stepTwo_leftBehind, fun i _ ↦ ?_, fun hOD classifyBin fallback ↦ ⟨?_, ?_⟩⟩
  · exact cLogitProb_pos Finset.univ_nonempty _ _ _ i
  · exact transitCalibrationObjective_self_eq_zero wOps wDemandBase wEvents mtrStudyGrid
      (fun _ ↦ Finset.univ) hOD wAttr
      (commonalityFactor Finset.univ wPathStations mtrConfig.gamma) classifyBin fallback
      Finset.univ Finset.univ mtrConfig.qKL mtrConfig.eta mtrTrueParams
  · exact exitFlowRMSE_self _ _

end Witness

end Papers.arxiv_2401_03121
