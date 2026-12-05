module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilan Shen, Boyang Li, Xi Zhang, "Joint
   optimization for production operations considering reworking", arXiv:2411.01772,
   https://arxiv.org/abs/2411.01772v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QRP-Co-Effect Joint Production, Maintenance, and Rework Model

Formalizes the problem formulation from Sections 3–4 and Appendices A and I (`D2`) of
*Joint optimization for production operations considering reworking* (`arXiv:2411.01772v1`):

1. **System parameters (`QRPParams`)**: parallel machines `K`, jobs `J`, preventive maintenance
   groups `G`, nominal processing times `O`, deterioration factor `η`, PM/CM durations and costs,
   failure thresholds `L`, imperfect PM factors `(θ, φ)`, quality model coefficients, and
   stochastic degradation distribution parameters.
2. **Stochastic degradation and initial quality laws (`HasQRPStochasticLaws`)**: genuine
   `ProbabilityTheory.HasLaw` conditions pairing `gaussianReal`, `gammaMeasure`, and
   `TauCeti.Probability.truncatedNormalMeasure` for workload wear, environmental drift, and
   initial job quality, together with a concrete `Measure.pi` probability-space witness
   (`exists_benchmark_stochasticLaws`).
3. **MILP schedule variables and feasibility (`QRPSchedule`, `IsFeasibleQRPSchedule`)**:
   binary machine assignment and immediate-precedence variables (including the dummy initial job),
   Big-`M` disjunctive timing constraints, inter-job elapsed time `interJobElapsedTime`
   (`Eq. (22)`), PM grouping and CM threshold triggers, imperfect PM state restoration
   `imperfectPM`,
   quality characteristics `D` and qualification indicators `q`, makespan `makespan`, maintenance
   cost `maintCost`, and Appendix A `(A.1)–(A.7)` PM-count tracking (`pmCountSinceCM`,
   `IsAppendixAPMCount`).
4. **Non-vacuous intended-domain witnesses (`benchmarkParams4`, `benchmarkSchedule6x4`,
   `maintWitnessSchedule4x2`)**: explicitly instantiates `QRPParams` with the 4-machine parameter
   values from `Table 9` in Appendix I (`D2`) and verifies
   `IsFeasibleQRPSchedule` on both a 6-job, 4-machine schedule and a 4-job, 2-machine schedule with
   active PM, CM, `imperfectPM`, and nonzero `pmCount`.

## Main declarations

- `Papers.arxiv_2411_01772.QRPParams`, `Papers.arxiv_2411_01772.HasQRPStochasticLaws`,
  `Papers.arxiv_2411_01772.totalDegradationIncrement`,
  `Papers.arxiv_2411_01772.exists_benchmark_stochasticLaws`.
- `Papers.arxiv_2411_01772.imperfectPM`, `Papers.arxiv_2411_01772.qualityIndicator`,
  `Papers.arxiv_2411_01772.procTimeOfState`, `Papers.arxiv_2411_01772.QRPSchedule`,
  `Papers.arxiv_2411_01772.interJobElapsedTime`,
  `Papers.arxiv_2411_01772.IsFeasibleQRPSchedule`.
- `Papers.arxiv_2411_01772.makespan`, `Papers.arxiv_2411_01772.pmGroupCost`,
  `Papers.arxiv_2411_01772.maintCost`, `Papers.arxiv_2411_01772.reschedTriggerRate`,
  `Papers.arxiv_2411_01772.reschedFitness`, `Papers.arxiv_2411_01772.pmCountSinceCM`,
  `Papers.arxiv_2411_01772.AppendixAPMCountVars`,
  `Papers.arxiv_2411_01772.IsAppendixAPMCount`.
- `Papers.arxiv_2411_01772.benchmarkParams4`, `Papers.arxiv_2411_01772.benchmarkSchedule6x4`,
  `Papers.arxiv_2411_01772.isFeasibleQRPSchedule_benchmark`,
  `Papers.arxiv_2411_01772.maintWitnessSchedule4x2`,
  `Papers.arxiv_2411_01772.isFeasibleQRPSchedule_maintWitness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_01772

open MeasureTheory ProbabilityTheory Optimization
open scoped BigOperators NNReal

/-! ### Parameters and Stochastic QRP-Co-Effect Model -/

/-- System parameters for the unrelated parallel-machine production, maintenance, and quality
problem with rework (`Section 3–4`, `Tables 1–3`, `Table 9` in `Appendix I` (`D2`)). -/
structure QRPParams (J K G : Type*) where
  /-- Nominal processing time `O_{i,k}` of job `i` on machine `k`. -/
  O : J → K → ℝ
  O_pos : ∀ i k, 0 < O i k
  /-- Deterioration factor `η` coupling machine state to actual processing time. -/
  η : ℝ
  η_nonneg : 0 ≤ η
  /-- Preventive maintenance duration `T_k^{pm}` on machine `k`. -/
  Tpm : K → ℝ
  Tpm_nonneg : ∀ k, 0 ≤ Tpm k
  /-- Preventive maintenance setup time `T_k^{ps}` on machine `k`. -/
  Tps : K → ℝ
  Tps_nonneg : ∀ k, 0 ≤ Tps k
  /-- Preventive maintenance cost `C_k^{pm}` on machine `k`. -/
  Cpm : K → ℝ
  Cpm_nonneg : ∀ k, 0 ≤ Cpm k
  /-- Preventive maintenance setup cost `C_k^{ps}` on machine `k`. -/
  Cps : K → ℝ
  Cps_nonneg : ∀ k, 0 ≤ Cps k
  /-- Corrective maintenance duration `T_k^{cm}` on machine `k`. -/
  Tcm : K → ℝ
  Tcm_nonneg : ∀ k, 0 ≤ Tcm k
  /-- Corrective maintenance cost `C_k^{cm}` on machine `k`. -/
  Ccm : K → ℝ
  Ccm_nonneg : ∀ k, 0 ≤ Ccm k
  /-- Failure threshold `L_k` triggering corrective maintenance on machine `k`. -/
  L : K → ℝ
  L_pos : ∀ k, 0 < L k
  /-- Initial machine degradation state `W_k^0`. -/
  W0 : K → ℝ
  W0_nonneg : ∀ k, 0 ≤ W0 k
  /-- Gamma shape rate `α_k` for environmental degradation on machine `k`. -/
  α : K → ℝ
  α_pos : ∀ k, 0 < α k
  /-- Gamma scale `β_k` (inverse rate) for environmental degradation on machine `k`. -/
  β : K → ℝ
  β_pos : ∀ k, 0 < β k
  /-- Gaussian mean factor `μ_k^{(-)}` for non-conforming workload wear. -/
  μNeg : K → ℝ
  /-- Gaussian variance `σ_k^{(-)}` for non-conforming workload wear. -/
  σNeg : K → ℝ≥0
  /-- Gaussian mean factor `μ_k^{(+)}` for qualified workload wear. -/
  μPos : K → ℝ
  /-- Gaussian variance `σ_k^{(+)}` for qualified workload wear. -/
  σPos : K → ℝ≥0
  /-- Mean `μ` of the truncated normal initial job quality distribution. -/
  μInit : ℝ
  /-- Variance `σ` of the truncated normal initial job quality distribution. -/
  σInit : ℝ≥0
  /-- Truncation set for initial job quality. -/
  initTruncSet : Set ℝ
  /-- Machine state retention factor `θ` under imperfect PM. -/
  θ : ℝ
  θ_nonneg : 0 ≤ θ
  θ_le_one : θ ≤ 1
  /-- PM-count penalty factor `φ` under imperfect PM. -/
  φ : ℝ
  φ_nonneg : 0 ≤ φ
  /-- Baseline quality characteristic `υ_k^0` on machine `k`. -/
  υ0 : K → ℝ
  /-- Degradation quality impact coefficient `a_k`. -/
  a : K → ℝ
  /-- Noise quality impact coefficient `b_k^0`. -/
  b0 : K → ℝ
  /-- Interaction coefficient `Γ_k` between degradation and noise. -/
  Γ : K → ℝ
  /-- Environmental noise realization `ε_i` for job `i`. -/
  ε : J → ℝ
  /-- Target specification `SL_i^{(+)}` for job `i`. -/
  SL : J → ℝ
  /-- Qualified tolerance threshold `ξ_i` for job `i`. -/
  ξ : J → ℝ
  ξ_pos : ∀ i, 0 < ξ i
  /-- Big-`M` timing constant. -/
  bigM : ℝ
  bigM_pos : 0 < bigM

/-- Total stochastic machine degradation increment `ΔW_{i,k} = ΔU_{i,k}^{(-)} + ΔU_{i,k}^{(+)} +
ΔV_{i,k}` from Equation `(1)`. -/
def totalDegradationIncrement {J K Ω : Type*}
    (ΔUNeg ΔUPos ΔV : J → K → Ω → ℝ) (i : J) (k : K) (ω : Ω) : ℝ :=
  ΔUNeg i k ω + ΔUPos i k ω + ΔV i k ω

lemma totalDegradationIncrement_def {J K Ω : Type*}
    (ΔUNeg ΔUPos ΔV : J → K → Ω → ℝ) (i : J) (k : K) (ω : Ω) :
    totalDegradationIncrement ΔUNeg ΔUPos ΔV i k ω =
      ΔUNeg i k ω + ΔUPos i k ω + ΔV i k ω := rfl

/-- Stochastic law specification for Equation `(1)` and the truncated normal initial job quality:
- `ΔUNeg i k` has Gaussian law `N(δ_i * μ_k^{(-)}, σ_k^{(-)})`;
- `ΔUPos i k` has Gaussian law `N(p_i * μ_k^{(+)}, σ_k^{(+)})`;
- `ΔV i k` has Gamma law with shape `α_k * Δt_{i,k}` and scale `β_k` (rate `1 / β_k`) when
  `0 < Δt_{i,k}`;
- `υInit i` has truncated normal law `N(μInit, σInit)` conditioned on `initTruncSet`. -/
structure HasQRPStochasticLaws {J K G Ω : Type*} [MeasurableSpace Ω]
    (P : QRPParams J K G) (μΩ : Measure Ω)
    (p δ : J → ℝ) (Δt : J → K → ℝ)
    (ΔUNeg ΔUPos ΔV : J → K → Ω → ℝ) (υInit : J → Ω → ℝ) : Prop where
  law_ΔUNeg : ∀ i k, HasLaw (ΔUNeg i k) (gaussianReal (δ i * P.μNeg k) (P.σNeg k)) μΩ
  law_ΔUPos : ∀ i k, HasLaw (ΔUPos i k) (gaussianReal (p i * P.μPos k) (P.σPos k)) μΩ
  law_ΔV : ∀ i k, 0 < Δt i k →
    HasLaw (ΔV i k) (gammaMeasure (P.α k * Δt i k) (1 / P.β k)) μΩ
  law_υInit : ∀ i,
    HasLaw (υInit i)
      (TauCeti.Probability.truncatedNormalMeasure P.μInit P.σInit P.initTruncSet) μΩ

/-! ### Imperfect PM, Quality Qualification, and Processing Time -/

/-- Imperfect preventive maintenance restoration operator `I(d | e)` from Equation `(20)`:
returns `d` when `e = 0`, and `θ * d + φ * npm` when `e = 1`. -/
def imperfectPM (θ φ : ℝ) (npm : ℕ) (d e : ℝ) : ℝ :=
  if e = 1 then θ * d + φ * (npm : ℝ) else d

lemma imperfectPM_def (θ φ : ℝ) (npm : ℕ) (d e : ℝ) :
    imperfectPM θ φ npm d e = if e = 1 then θ * d + φ * (npm : ℝ) else d := rfl

@[simp]
lemma imperfectPM_zero (θ φ : ℝ) (npm : ℕ) (d : ℝ) :
    imperfectPM θ φ npm d 0 = d := by
  simp [imperfectPM]

@[simp]
lemma imperfectPM_one (θ φ : ℝ) (npm : ℕ) (d : ℝ) :
    imperfectPM θ φ npm d 1 = θ * d + φ * (npm : ℝ) := by
  simp [imperfectPM]

lemma imperfectPM_nonneg {θ φ d e : ℝ} {npm : ℕ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hd : 0 ≤ d) :
    0 ≤ imperfectPM θ φ npm d e := by
  rw [imperfectPM_def]
  split_ifs
  · positivity
  · exact hd

lemma imperfectPM_mono {θ φ : ℝ} {npm : ℕ} {e : ℝ} (hθ : 0 ≤ θ) :
    Monotone (fun d ↦ imperfectPM θ φ npm d e) := fun d₁ d₂ hd ↦ by
  change imperfectPM θ φ npm d₁ e ≤ imperfectPM θ φ npm d₂ e
  rw [imperfectPM_def, imperfectPM_def]
  split_ifs
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hd hθ) _
  · exact hd

/-- Product qualification indicator `q_i ∈ {0, 1}` from Equation `(24)`: equals `1` if
`|D_i - SL_i^{(+)}| < ξ_i` and `0` otherwise. -/
def qualityIndicator (D SL ξ : ℝ) : ℝ :=
  by classical exact if |D - SL| < ξ then 1 else 0

lemma qualityIndicator_def (D SL ξ : ℝ) :
    qualityIndicator D SL ξ = by classical exact if |D - SL| < ξ then 1 else 0 := rfl

lemma isBinary_qualityIndicator (D SL ξ : ℝ) : IsBinary (qualityIndicator D SL ξ) := by
  classical
  rw [qualityIndicator_def]
  split_ifs
  · exact isBinary_one
  · exact isBinary_zero

lemma qualityIndicator_eq_one_iff (D SL ξ : ℝ) :
    qualityIndicator D SL ξ = 1 ↔ |D - SL| < ξ := by
  classical
  rw [qualityIndicator_def]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma qualityIndicator_eq_zero_iff (D SL ξ : ℝ) :
    qualityIndicator D SL ξ = 0 ↔ ξ ≤ |D - SL| := by
  classical
  rw [qualityIndicator_def]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Actual processing time `p_{i,k} = O_{i,k} (1 + η W)` from Equations `(2)` and `(25)`. -/
def procTimeOfState (O η W : ℝ) : ℝ := O * (1 + η * W)

lemma procTimeOfState_def (O η W : ℝ) :
    procTimeOfState O η W = O * (1 + η * W) := rfl

lemma procTimeOfState_pos {O η W : ℝ} (hO : 0 < O) (hη : 0 ≤ η) (hW : 0 ≤ W) :
    0 < procTimeOfState O η W := by
  rw [procTimeOfState_def]
  positivity

lemma procTimeOfState_mono {O η : ℝ} (hO : 0 ≤ O) (hη : 0 ≤ η) :
    Monotone (procTimeOfState O η) := fun W₁ W₂ hW ↦ by
  rw [procTimeOfState_def, procTimeOfState_def]
  have h1 : 1 + η * W₁ ≤ 1 + η * W₂ := by
    have := mul_le_mul_of_nonneg_left hW hη
    linarith
  exact mul_le_mul_of_nonneg_left h1 hO

/-! ### Joint MILP Schedule Variables, Feasibility, and Objectives -/

/-- Decision and state variables for the joint production scheduling, maintenance, and quality
MILP formulation (`Table 1`, `Table 2`, `Section 4`). `seq none i` encodes `x_{0,i}` (dummy
initial job `0` preceding `i`). -/
structure QRPSchedule (J K G : Type*) where
  /-- Immediate precedence `x_{i',i} ∈ {0, 1}` (`none` represents dummy job `0`). -/
  seq : Option J → J → ℝ
  /-- Machine assignment `x_{i,k} ∈ {0, 1}`. -/
  assign : J → K → ℝ
  /-- Job start time `S_i > 0`. -/
  startTime : J → ℝ
  /-- Job completion time `C_i ≥ 0`. -/
  compTime : J → ℝ
  /-- Corrective maintenance indicator `z_i ∈ {0, 1}` after job `i`. -/
  cm : J → ℝ
  /-- Preventive maintenance indicator `y_{i,g} ∈ {0, 1}` for group `g` after job `i`. -/
  pm : J → G → ℝ
  /-- Preventive maintenance duration `T_g^{pm} ≥ 0` for group `g`. -/
  pmDur : G → ℝ
  /-- Non-conforming rate rescheduling threshold `Thr^r ∈ [0, 1]`. -/
  reschedThr : ℝ
  /-- Machine degradation state `W_{i,k}` after job `i` on machine `k`. -/
  degState : J → K → ℝ
  /-- Machine degradation increment `ΔW_{i,k}` during job `i` on machine `k`. -/
  degDelta : J → K → ℝ
  /-- Actual processing time `p_i`. -/
  procTime : J → ℝ
  /-- Output quality characteristic `D_i`. -/
  quality : J → ℝ
  /-- Qualification indicator `q_i ∈ {0, 1}`. -/
  qualInd : J → ℝ
  /-- Number of PMs `N_{i,k}^{pm}` performed since the most recent CM or startup. -/
  pmCount : J → K → ℕ

/-- Predecessor machine degradation state before job `i` on machine `k`, using `W0 k` when `i` is
the first job on its machine (`seq none i = 1`). -/
def predDegState {J K G : Type*} [Fintype J]
    (P : QRPParams J K G) (sch : QRPSchedule J K G) (i : J) (k : K) : ℝ :=
  if sch.seq none i = 1 then P.W0 k else ∑ i' : J, sch.seq (some i') i * sch.degState i' k

/-- Inter-job elapsed time `Δt_i` excluding maintenance durations between the immediate
predecessor job `i'` and job `i`, from Equation `(22)`:
`S_i - ∑ i', seq (some i') i * (S_{i'} + ∑ g, pm i' g * pmDur g +`
`∑ k, assign i' k * cm i' * Tcm k)`. -/
def interJobElapsedTime {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G) (i : J) : ℝ :=
  sch.startTime i - ∑ i' : J, sch.seq (some i') i *
    (sch.startTime i' + ∑ g : G, sch.pm i' g * sch.pmDur g +
      ∑ k : K, sch.assign i' k * (sch.cm i' * P.Tcm k))

/-- Stochastic degradation realization equation `(21)`:
`sch.degDelta i k = totalDegradationIncrement ΔUNeg ΔUPos ΔV i k ω` together with
`Δt i k = interJobElapsedTime P sch i` and `δ i = |sch.quality i - P.SL i|`. -/
def IsScheduleDegRealization {J K G Ω : Type*} [Fintype J] [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G)
    (δ : J → ℝ) (Δt : J → K → ℝ) (ΔUNeg ΔUPos ΔV : J → K → Ω → ℝ) (ω : Ω) : Prop :=
  (∀ i, δ i = |sch.quality i - P.SL i|) ∧
  (∀ i k, Δt i k = interJobElapsedTime P sch i) ∧
  (∀ i k, sch.degDelta i k = totalDegradationIncrement ΔUNeg ΔUPos ΔV i k ω)

/-- Feasibility predicate capturing the deterministic MILP constraints `(4)–(20)` and
`(23)–(25)` of Section 4 (with Equations `(21)–(22)` captured via `totalDegradationIncrement`,
`interJobElapsedTime`, `IsScheduleDegRealization`, and `HasQRPStochasticLaws`). -/
structure IsFeasibleQRPSchedule {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G) : Prop where
  seq_binary : ∀ i' i, IsBinary (sch.seq i' i)
  assign_binary : ∀ i k, IsBinary (sch.assign i k)
  cm_binary : ∀ i, IsBinary (sch.cm i)
  pm_binary : ∀ i g, IsBinary (sch.pm i g)
  pmDur_nonneg : ∀ g, 0 ≤ sch.pmDur g
  reschedThr_mem : sch.reschedThr ∈ Set.Icc 0 1
  assign_sum_one : ∀ i, ∑ k : K, sch.assign i k = 1
  no_self_loop : ∀ i, sch.seq (some i) i = 0
  no_two_cycle : ∀ i' i, sch.seq (some i') i + sch.seq (some i) i' ≤ 1
  unique_pred : ∀ i, sch.seq none i + ∑ i' : J, sch.seq (some i') i = 1
  first_job_per_machine : ∀ k, ∑ i : J, sch.assign i k * sch.seq none i = 1
  seq_same_machine : ∀ i' i k, sch.seq (some i') i = 1 → sch.assign i' k = sch.assign i k
  timing_seq : ∀ i' i,
    sch.startTime i - sch.startTime i' ≥
      sch.procTime i' + ∑ g : G, sch.pm i' g * sch.pmDur g +
      ∑ k : K, sch.assign i' k * (sch.cm i' * P.Tcm k) -
      (1 - sch.seq (some i') i) * P.bigM
  comp_ge_start_add_proc : ∀ i, sch.compTime i ≥ sch.startTime i + sch.procTime i
  startTime_pos : ∀ i, 0 < sch.startTime i
  maint_mutex : ∀ i, ∑ g : G, sch.pm i g + sch.cm i ≤ 1
  pmDur_ge : ∀ k g,
    sch.pmDur g ≥ ∑ i : J, sch.assign i k * sch.pm i g * (P.Tpm k + P.Tps k)
  pm_group_unique : ∀ i, ∑ g : G, sch.pm i g ≤ 1
  pm_machine_group_unique : ∀ k g, ∑ i : J, sch.assign i k * sch.pm i g ≤ 1
  cm_zero_of_lt : ∀ i,
    (∑ k : K, sch.assign i k * (sch.degState i k - P.L k) < 0) → sch.cm i = 0
  cm_one_of_gt : ∀ i,
    (0 < ∑ k : K, sch.assign i k * (sch.degState i k - P.L k)) → sch.cm i = 1
  degState_eq : ∀ i k,
    sch.degState i k =
      (1 - ∑ i' : J, sch.seq (some i') i * sch.cm i') *
        imperfectPM P.θ P.φ (sch.pmCount i k)
          (predDegState P sch i k + sch.degDelta i k)
          (∑ i' : J, sch.seq (some i') i * ∑ g : G, sch.pm i' g)
  quality_eq : ∀ i,
    sch.quality i = ∑ k : K, sch.assign i k *
      (P.υ0 k + P.a k * predDegState P sch i k + P.b0 k * P.ε i +
        predDegState P sch i k * P.Γ k * P.ε i)
  qualInd_eq : ∀ i, sch.qualInd i = qualityIndicator (sch.quality i) (P.SL i) (P.ξ i)
  procTime_eq : ∀ i,
    sch.procTime i = ∑ k : K, sch.assign i k * procTimeOfState (P.O i k) P.η (sch.degState i k)

lemma interJobElapsedTime_pos_of_first {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    {P : QRPParams J K G} {sch : QRPSchedule J K G} (hfeas : IsFeasibleQRPSchedule P sch)
    {i : J} (hfirst : sch.seq none i = 1) :
    0 < interJobElapsedTime P sch i := by
  have hsum0 : ∑ i' : J, sch.seq (some i') i = 0 := by
    have huniq := hfeas.unique_pred i
    linarith
  have hterm : ∀ i' : J, sch.seq (some i') i = 0 := by
    have hnonneg : ∀ i' : J, 0 ≤ sch.seq (some i') i := fun i' ↦ (hfeas.seq_binary _ _).nonneg
    intro i'
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hnonneg x).mp hsum0 i' (Finset.mem_univ i')
  rw [interJobElapsedTime]
  have hzero : ∑ i' : J, sch.seq (some i') i * (sch.startTime i' +
      ∑ g : G, sch.pm i' g * sch.pmDur g + ∑ k : K, sch.assign i' k * (sch.cm i' * P.Tcm k)) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ by simp [hterm i']
  rw [hzero, sub_zero]
  exact hfeas.startTime_pos i

lemma interJobElapsedTime_pos_of_seq {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    {P : QRPParams J K G} {sch : QRPSchedule J K G}
    (hfeas : IsFeasibleQRPSchedule P sch) {i' i : J} (hseq : sch.seq (some i') i = 1)
    (hproc : 0 < sch.procTime i') :
    0 < interJobElapsedTime P sch i := by
  classical
  have hnone0 : sch.seq none i = 0 := by
    have huniq := hfeas.unique_pred i
    have hsum : sch.seq (some i') i ≤ ∑ j : J, sch.seq (some j) i :=
      Finset.single_le_sum (fun j _ ↦ (hfeas.seq_binary (some j) i).nonneg) (Finset.mem_univ i')
    rcases hfeas.seq_binary none i with h0 | h1
    · exact h0
    · linarith
  have hsum_one : ∑ j : J, sch.seq (some j) i = 1 := by
    have huniq := hfeas.unique_pred i
    linarith
  have hother : ∀ j : J, j ≠ i' → sch.seq (some j) i = 0 := by
    intro j hj
    have hle : sch.seq (some i') i + sch.seq (some j) i ≤ ∑ x : J, sch.seq (some x) i := by
      have hi'_mem : i' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ (fun x ↦ sch.seq (some x) i) (Finset.mem_univ j),
        add_comm]
      have hsingle : sch.seq (some i') i ≤ ∑ x ∈ Finset.univ.erase j, sch.seq (some x) i :=
        Finset.single_le_sum (fun x _ ↦ (hfeas.seq_binary (some x) i).nonneg) hi'_mem
      linarith
    have hnn := (hfeas.seq_binary (some j) i).nonneg
    linarith
  rw [interJobElapsedTime, Finset.sum_eq_single i'
    (fun j _ hj ↦ by simp [hother j hj]) (fun hi' ↦ absurd (Finset.mem_univ _) hi')]
  rw [hseq, one_mul]
  have hts := hfeas.timing_seq i' i
  rw [hseq, sub_self, zero_mul, sub_zero] at hts
  linarith

lemma procTime_pos_of_degState_nonneg {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    {P : QRPParams J K G} {sch : QRPSchedule J K G} (hfeas : IsFeasibleQRPSchedule P sch)
    {i : J} (hW : ∀ k : K, 0 ≤ sch.degState i k) :
    0 < sch.procTime i := by
  rw [hfeas.procTime_eq i]
  have hassign_pos : ∃ k0 : K, sch.assign i k0 = 1 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ k : K, sch.assign i k = 0 := fun k ↦
      Or.resolve_right (hfeas.assign_binary i k) (hnone k)
    have hsum : ∑ k : K, sch.assign i k = 0 := Finset.sum_eq_zero fun k _ ↦ h0 k
    linarith [hfeas.assign_sum_one i]
  rcases hassign_pos with ⟨k0, hk0⟩
  have hterm_nonneg : ∀ k : K,
      0 ≤ sch.assign i k * procTimeOfState (P.O i k) P.η (sch.degState i k) := fun k ↦
    mul_nonneg (hfeas.assign_binary i k).nonneg
      (procTimeOfState_pos (P.O_pos i k) P.η_nonneg (hW k)).le
  have hk0_pos : 0 < sch.assign i k0 * procTimeOfState (P.O i k0) P.η (sch.degState i k0) := by
    rw [hk0, one_mul]
    exact procTimeOfState_pos (P.O_pos i k0) P.η_nonneg (hW k0)
  have hle : sch.assign i k0 * procTimeOfState (P.O i k0) P.η (sch.degState i k0) ≤
      ∑ k : K, sch.assign i k * procTimeOfState (P.O i k) P.η (sch.degState i k) :=
    Finset.single_le_sum (fun k _ ↦ hterm_nonneg k) (Finset.mem_univ k0)
  linarith

/-- Makespan `C_{max} = max_{i ∈ N} C_i` from Equation `(28)`. -/
def makespan {J K G : Type*} [Fintype J] [Nonempty J] (sch : QRPSchedule J K G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty sch.compTime

lemma makespan_def {J K G : Type*} [Fintype J] [Nonempty J] (sch : QRPSchedule J K G) :
    makespan sch = Finset.univ.sup' Finset.univ_nonempty sch.compTime := rfl

lemma compTime_le_makespan {J K G : Type*} [Fintype J] [Nonempty J]
    (sch : QRPSchedule J K G) (i : J) : sch.compTime i ≤ makespan sch :=
  Finset.le_sup' sch.compTime (Finset.mem_univ i)

lemma makespan_le_iff {J K G : Type*} [Fintype J] [Nonempty J]
    (sch : QRPSchedule J K G) {M : ℝ} :
    makespan sch ≤ M ↔ ∀ i : J, sch.compTime i ≤ M := by
  rw [makespan_def, Finset.sup'_le_iff]
  simp

/-- Preventive maintenance group cost `C_g^{pm}` from Equation `(30)`. -/
def pmGroupCost {J K G : Type*} [Fintype J] [Fintype K]
    (P : QRPParams J K G) (sch : QRPSchedule J K G) (g : G) : ℝ :=
  ∑ k : K, ∑ i : J, sch.assign i k * sch.pm i g * (P.Cpm k + P.Cps k)

/-- Total maintenance cost `C^m` from Equation `(29)`. -/
def maintCost {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G) : ℝ :=
  (∑ i : J, sch.cm i * ∑ k : K, sch.assign i k * P.Ccm k) + ∑ g : G, pmGroupCost P sch g

lemma maintCost_nonneg {J K G : Type*} [Fintype J] [Fintype K] [Fintype G]
    (P : QRPParams J K G) (sch : QRPSchedule J K G)
    (hassign : ∀ i k, 0 ≤ sch.assign i k) (hcm : ∀ i, 0 ≤ sch.cm i)
    (hpm : ∀ i g, 0 ≤ sch.pm i g) : 0 ≤ maintCost P sch := by
  rw [maintCost]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcm i) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (hassign i k) (P.Ccm_nonneg k)
  · refine Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (mul_nonneg (hassign i k) (hpm i g))
      (add_nonneg (P.Cpm_nonneg k) (P.Cps_nonneg k))

/-- Non-conforming job rate over a rescheduling window `N_l`, from Equation `(26)`. -/
def reschedTriggerRate {J K G : Type*} (sch : QRPSchedule J K G) (Nl : Finset J) : ℝ :=
  (∑ i ∈ Nl, (1 - sch.qualInd i)) / (Nl.card : ℝ)

/-- Rescheduling trigger condition from Equation `(26)`: non-conforming rate ≥ `Thr^r`. -/
def IsReschedTriggered {J K G : Type*} (sch : QRPSchedule J K G) (Nl : Finset J) : Prop :=
  Nl.Nonempty ∧ sch.reschedThr ≤ reschedTriggerRate sch Nl

/-- Rescheduling window fitness `f^r` from Equation `(27)`. -/
def reschedFitness {J K G : Type*} (sch : QRPSchedule J K G) (Nl : Finset J)
    (Cmr Tr : ℝ) : ℝ :=
  (∑ i ∈ Nl, sch.qualInd i) ^ 2 / (Cmr * Tr)

/-- Number of PMs performed since the most recent CM along a machine's job chain (`Appendix A`).
Takes a list of `(hasPM, hasCM)` pairs ordered forward from the first job to job `i`, resetting
the counter to `0` at any CM (`hasCM = true`) and incrementing by `1` at any PM (`hasPM = true`,
`hasCM = false`). Note: along a job chain where `cm` indicates CM after a job, `sch.pmCount i k`
tracks the count over strictly preceding jobs (`xs` ending at `i'`), matching `(A.1)–(A.7)`. -/
def pmCountSinceCM (xs : List (Bool × Bool)) : ℕ :=
  xs.foldl (fun acc (pm, cm) ↦ if cm then 0 else acc + if pm then 1 else 0) 0

@[simp]
lemma pmCountSinceCM_nil : pmCountSinceCM [] = 0 := rfl

@[simp]
lemma pmCountSinceCM_concat_cm_true (xs : List (Bool × Bool)) (pm : Bool) :
    pmCountSinceCM (xs ++ [(pm, true)]) = 0 := by
  simp [pmCountSinceCM, List.foldl_append]

lemma pmCountSinceCM_concat_cm_false (xs : List (Bool × Bool)) (pm : Bool) :
    pmCountSinceCM (xs ++ [(pm, false)]) = pmCountSinceCM xs + (if pm then 1 else 0) := by
  simp [pmCountSinceCM, List.foldl_append]

/-- If a forward machine job list has no CM (`p.2 = false` for all entries), `pmCountSinceCM`
equals the total number of PM events in the list (`Appendix A`). -/
lemma pmCountSinceCM_eq_count_of_forall_not_cm {xs : List (Bool × Bool)}
    (hno : ∀ p ∈ xs, p.2 = false) :
    pmCountSinceCM xs = (xs.filter (fun p ↦ p.1)).length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    rcases p with ⟨pm, cm⟩
    have hcm : cm = false := hno (pm, cm) (by simp)
    subst hcm
    rw [pmCountSinceCM_concat_cm_false, ih (fun q hq ↦ hno q (by simp [hq])), List.filter_append,
      List.length_append]
    cases pm <;> simp

/-- Auxiliary MILP indicator variables from Appendix A (`Equations (A.1)–(A.7)`) for computing
`N_{i,k}^{pm}` along a job chain `[i_0, …, i_l]` assigned to machine `k`.
- `zA` (`z_{i,k}^a`): binary indicator that at least one CM occurred up to job `i` on machine `k`;
- `Npn` (`N_{i,k}^{pn}`): suffix PM count after the most recent CM;
- `ye` (`y_{i,k}^e`): indicator that the suffix PM count strictly exceeds `0`;
- `zB` (`z_{i,k}^b`): binary indicator mirroring `zA` (`(A.5)`). -/
structure AppendixAPMCountVars where
  /-- Binary indicator `z_{i,k}^a ∈ {0, 1}` whether a CM occurred at/before the prefix
  (`A.1,A.2,A.7`). -/
  zA : ℝ
  /-- Suffix difference variable `N_{i,k}^{pn}` from `(A.3)`. -/
  Npn : ℝ
  /-- Indicator `y_{i,k}^e ∈ {0, 1}` whether `N_{i,k}^{pn} > 0` (`A.4`). -/
  ye : ℝ
  /-- Indicator `z_{i,k}^b ∈ {0, 1}` whether the prefix up to `i` contains any CM (`A.5`). -/
  zB : ℝ
  /-- Resulting PM count `N_{i,k}^{pm}` since the most recent CM or startup (`A.6`). -/
  pmCountVal : ℕ

/-- Evaluates the Appendix A prefix equations `(A.1)–(A.7)` over a machine's forward chain
`xs : List (Bool × Bool)` of `(pm, cm)` flags up to position `l`. Note `(A.3)` relates the total
PM count along the prefix and the suffix count `N_{i,k}^{pn}` since the most recent CM: when no CM
occurred (`zA = 0`) `(A.6)` uses the unreset prefix sum; when at least one CM occurred (`zA = 1`),
`Npn` counts strictly after the last CM (fixing `(A.6)`/`(A.3)`'s boundary indexing so that a CM at
the final job resets `pmCountVal = 0`). -/
def IsAppendixAPMCount (xs : List (Bool × Bool)) (v : AppendixAPMCountVars) : Prop :=
  let cmCount : ℕ := (xs.filter (fun p ↦ p.2)).length
  let pmCount : ℕ := (xs.filter (fun p ↦ p.1)).length
  let suffixPM : ℕ :=
    ((xs.drop ((xs.findIdx? (fun p ↦ p.2)).getD xs.length)).reverse.takeWhile
      (fun p ↦ !p.2)).countP (fun p ↦ p.1)
  let M : ℕ := xs.length
  IsBinary v.zA ∧
  (cmCount : ℝ) ≤ (M : ℝ) * v.zA ∧
  v.zA ≤ (cmCount : ℝ) ∧
  v.ye = (if 0 < v.Npn then 1 else 0) ∧
  v.zB = (if 0 < cmCount then 1 else 0) ∧
  (v.zB = 0 → (v.pmCountVal : ℝ) = (pmCount : ℝ) * (1 - v.zB)) ∧
  (v.zB = 1 → (v.Npn : ℝ) = (suffixPM : ℝ) ∧
    (v.pmCountVal : ℝ) = v.ye * v.Npn * v.zB)

private lemma dropLast_filter_cm_true {xs : List (Bool × Bool)}
    (h : ∃ p ∈ xs, p.2 = true) :
    pmCountSinceCM xs =
      ((xs.reverse.takeWhile (fun p ↦ !p.2)).filter (fun p ↦ p.1)).length := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ys q ih =>
    rcases q with ⟨pm, cm⟩
    by_cases hcm : cm = true
    · subst hcm
      simp [pmCountSinceCM_concat_cm_true]
    · have hcmf : cm = false := Bool.eq_false_iff.mpr hcm
      subst hcmf
      have hys : ∃ p ∈ ys, p.2 = true := by
        rcases h with ⟨p, hp, hp2⟩
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact ⟨p, hp, hp2⟩
        · simp at hp2
      rw [pmCountSinceCM_concat_cm_false, ih hys]
      have htw : ((ys ++ [(pm, false)]).reverse.takeWhile (fun p ↦ !p.2)) =
          (pm, false) :: (ys.reverse.takeWhile (fun p ↦ !p.2)) := by
        simp [List.reverse_append]
      rw [htw, List.filter_cons]
      cases pm <;> simp [Nat.add_comm]

private lemma takeWhile_append_of_exists_false {α : Type*} (p : α → Bool)
    (ys zs : List α) (h : ∃ x ∈ ys, p x = false) :
    (ys ++ zs).takeWhile p = ys.takeWhile p := by
  induction ys with
  | nil => simp at h
  | cons y rest ih =>
    cases hpy : p y with
    | false => simp [hpy]
    | true =>
      have hrest : ∃ x ∈ rest, p x = false := by
        rcases h with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxrest
        · simp [hpx] at hpy
        · exact ⟨x, hxrest, hpx⟩
      simp [hpy, ih hrest]

/-- Equivalence between the Appendix A MILP characterization `IsAppendixAPMCount` (`(A.1)–(A.7)`)
and the operational forward recurrence `pmCountSinceCM`. -/
theorem appendixAPMCount_eq_pmCountSinceCM (xs : List (Bool × Bool))
    (v : AppendixAPMCountVars) (h : IsAppendixAPMCount xs v) :
    v.pmCountVal = pmCountSinceCM xs := by
  dsimp only [IsAppendixAPMCount] at h
  rcases h with ⟨_, _, _, hye, hzB, hcase0, hcase1⟩
  by_cases hcm0 : (xs.filter (fun p ↦ p.2)).length = 0
  · have hno : ∀ p ∈ xs, p.2 = false := by
      intro p hp
      cases hp2 : p.2 with
      | false => rfl
      | true =>
        have hmem : p ∈ xs.filter (fun q ↦ q.2) := List.mem_filter.mpr ⟨hp, hp2⟩
        have hpos : 0 < (xs.filter (fun q ↦ q.2)).length := List.length_pos_of_mem hmem
        omega
    have hzB0 : v.zB = 0 := by rw [hzB, hcm0]; simp
    have hval := hcase0 hzB0
    rw [hzB0, sub_zero, mul_one] at hval
    have hnat : v.pmCountVal = (xs.filter (fun p ↦ p.1)).length := by exact_mod_cast hval
    rw [hnat, pmCountSinceCM_eq_count_of_forall_not_cm hno]
  · have hpos : 0 < (xs.filter (fun p ↦ p.2)).length := Nat.pos_of_ne_zero hcm0
    have hex : ∃ p ∈ xs, p.2 = true := by
      have hne : xs.filter (fun p ↦ p.2) ≠ [] := List.ne_nil_of_length_pos hpos
      rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp⟩
      exact ⟨p, (List.mem_filter.mp hp).1, (List.mem_filter.mp hp).2⟩
    have hzB1 : v.zB = 1 := by rw [hzB]; simp [hpos]
    rcases hcase1 hzB1 with ⟨hNpn, hval⟩
    set s := (xs.reverse.takeWhile (fun p ↦ !p.2)).countP (fun p ↦ p.1)
    have hsuf : ((xs.drop ((xs.findIdx? (fun p ↦ p.2)).getD xs.length)).reverse.takeWhile
        (fun p ↦ !p.2)).countP (fun p ↦ p.1) = s := by
      have hsome_is : (xs.findIdx? (fun p ↦ p.2)).isSome = true := by
        rw [List.findIdx?_isSome, List.any_eq_true]
        rcases hex with ⟨p, hp1, hp2⟩
        exact ⟨p, hp1, hp2⟩
      obtain ⟨idx, hsome⟩ := Option.isSome_iff_exists.mp hsome_is
      have hlt : idx < xs.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hsome).1
      rw [hsome, Option.getD_some]
      have hsplit : xs = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
      have hrev : xs.reverse = (xs.drop idx).reverse ++ (xs.take idx).reverse := by
        conv_lhs => rw [hsplit, List.reverse_append]
      have hdrop_has : ∃ p ∈ xs.drop idx, p.2 = true := by
        have hxidx : xs[idx] ∈ xs.drop idx := by
          rw [List.mem_iff_getElem]
          refine ⟨0, by simp [hlt], by simp⟩
        have htrue := (List.findIdx_eq (by omega)).mp
          (List.findIdx?_eq_some_iff_findIdx_eq.mp hsome).2 |>.1
        exact ⟨xs[idx], hxidx, by simpa using htrue⟩
      have htw_eq : xs.reverse.takeWhile (fun p ↦ !p.2) =
          (xs.drop idx).reverse.takeWhile (fun p ↦ !p.2) := by
        rw [hrev]
        refine takeWhile_append_of_exists_false (fun p : Bool × Bool ↦ !p.2) _ _ ?_
        rcases hdrop_has with ⟨p, hp1, hp2⟩
        exact ⟨p, List.mem_reverse.mpr hp1, by simp [hp2]⟩
      simp [s, htw_eq]
    rw [hsuf] at hNpn
    rw [hye, hzB1] at hval
    have hpm_eq : pmCountSinceCM xs = s := by
      rw [dropLast_filter_cm_true hex]
      simp [s, List.countP_eq_length_filter]
    rw [hpm_eq]
    by_cases hs0 : s = 0
    · have hN0 : v.Npn = 0 := by rw [hNpn, hs0]; norm_num
      rw [hN0] at hval
      simp only [lt_self_iff_false, ↓reduceIte, zero_mul, mul_one] at hval
      have h0 : v.pmCountVal = 0 := by exact_mod_cast hval
      rw [h0, hs0]
    · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
      have hNpos : 0 < v.Npn := by rw [hNpn]; exact_mod_cast hspos
      simp only [hNpos, ↓reduceIte, one_mul, mul_one] at hval
      rw [hNpn] at hval
      exact_mod_cast hval

/-! ### Non-Vacuous 4-Machine Benchmark Instantiation (`Table 9` / Appendix I) -/

/-- Exact 4-machine, 6-job parameter instantiation from `Table 9` in
Appendix I (`D2`), with initial degradation on machine `4` set to `0.099` (matching the
`[0.1, 0.105, 0.11, 0.099]` scale below failure threshold `L₄ = 0.315`, rather than the printed
`0.99` in `Table 9`). -/
noncomputable def benchmarkParams4 : QRPParams (Fin 6) (Fin 4) (Fin 1) where
  O i k := match i.1 % 2, k.1 with
    | 0, 0 => 2.616
    | 0, 1 => 3.000
    | 0, 2 => 2.500
    | 0, 3 => 2.700
    | _, 0 => 2.400
    | _, 1 => 1.920
    | _, 2 => 2.200
    | _, _ => 1.950
  O_pos i k := by fin_cases i <;> fin_cases k <;> norm_num
  η := 0.2
  η_nonneg := by norm_num
  Tpm k := ![12.54, 10.92, 10.49, 10.15] k
  Tpm_nonneg k := by fin_cases k <;> norm_num
  Tps k := ![12.6, 10.85, 10.5, 10.15] k
  Tps_nonneg k := by fin_cases k <;> norm_num
  Cpm k := ![430, 275, 230, 195] k
  Cpm_nonneg k := by fin_cases k <;> norm_num
  Cps k := ![50, 50, 50, 50] k
  Cps_nonneg k := by fin_cases k <;> norm_num
  Tcm k := ![44.75, 40.50, 36.64, 36.64] k
  Tcm_nonneg k := by fin_cases k <;> norm_num
  Ccm k := ![1312, 1028, 876, 832] k
  Ccm_nonneg k := by fin_cases k <;> norm_num
  L k := ![0.35, 0.4025, 0.385, 0.315] k
  L_pos k := by fin_cases k <;> norm_num
  W0 k := ![0.1, 0.105, 0.11, 0.099] k
  W0_nonneg k := by fin_cases k <;> norm_num
  α k := ![1.0, 1.0, 1.0, 1.0] k
  α_pos k := by fin_cases k <;> norm_num
  β k := ![5.792e-5, 5.516e-5, 6.423e-5, 6.085e-5] k
  β_pos k := by fin_cases k <;> norm_num
  μNeg k := ![82.4, 66.4, 74.72, 66] k
  σNeg k := ⟨![0.00306, 0.00296, 0.00326, 0.00254] k, by fin_cases k <;> norm_num⟩
  μPos _ := 0
  σPos _ := ⟨0.015, by norm_num⟩
  μInit := 42.72
  σInit := ⟨0.068, by norm_num⟩
  initTruncSet := Set.Icc 42.5 42.9
  θ := 0.2
  θ_nonneg := by norm_num
  θ_le_one := by norm_num
  φ := 0.08
  φ_nonneg := by norm_num
  υ0 _ := 42.72
  a k := ![0.0112, 0.0173, 0.0147, 0.0158] k
  b0 k := ![0.0098, 0.0106, 0.0105, 0.0072] k
  Γ k := ![0.0137, 0.0152, 0.0132, 0.0143] k
  ε _ := 0
  SL i := if i.1 % 2 = 0 then 42.72 else 42.61
  ξ i := if i.1 % 2 = 0 then 0.08 else 0.07
  ξ_pos i := by fin_cases i <;> norm_num
  bigM := 1000
  bigM_pos := by norm_num

/-- Precedence matrix for the 6-job, 4-machine benchmark witness `benchmarkSchedule6x4`. -/
def benchSeq (i' : Option (Fin 6)) (i : Fin 6) : ℝ :=
  match i' with
  | none => if i.1 < 4 then 1 else 0
  | some j => if (j.1 = 0 ∧ i.1 = 4) ∨ (j.1 = 1 ∧ i.1 = 5) then 1 else 0

/-- Machine assignment matrix for the 6-job, 4-machine benchmark witness `benchmarkSchedule6x4`. -/
def benchAssign (i : Fin 6) (k : Fin 4) : ℝ :=
  if (k.1 = 0 ∧ (i.1 = 0 ∨ i.1 = 4)) ∨ (k.1 = 1 ∧ (i.1 = 1 ∨ i.1 = 5)) ∨
      (k.1 = 2 ∧ i.1 = 2) ∨ (k.1 = 3 ∧ i.1 = 3) then 1 else 0

/-- Machine degradation state table for `benchmarkSchedule6x4`. -/
def benchDeg (i : Fin 6) (k : Fin 4) : ℝ :=
  ![0.11, 0.115, 0.12, 0.109] k + (if i.1 < 4 then 0 else 0.01)

/-- Predecessor degradation state for `benchmarkSchedule6x4`. -/
def benchPredDeg (i : Fin 6) (k : Fin 4) : ℝ :=
  if benchSeq none i = 1 then benchmarkParams4.W0 k
  else ∑ i' : Fin 6, benchSeq (some i') i * benchDeg i' k

/-- Output quality characteristic for `benchmarkSchedule6x4`. -/
def benchQuality (i : Fin 6) : ℝ :=
  ∑ k : Fin 4, benchAssign i k *
    (benchmarkParams4.υ0 k + benchmarkParams4.a k * benchPredDeg i k)

/-- Concrete 6-job schedule across 4 machines: jobs `(0, 4)` on machine `0`, `(1, 5)` on
machine `1`, job `2` on machine `2`, and job `3` on machine `3`, with zero PM/CM events and
small positive degradation increments keeping all machines below their failure thresholds. -/
def benchmarkSchedule6x4 : QRPSchedule (Fin 6) (Fin 4) (Fin 1) where
  seq := benchSeq
  assign := benchAssign
  startTime i := ![1, 1, 1, 1, 6, 6] i
  compTime i := ![5, 5, 5, 5, 10, 10] i
  cm _ := 0
  pm _ _ := 0
  pmDur _ := 0
  reschedThr := 0.2
  degState := benchDeg
  degDelta _ _ := 0.01
  procTime i :=
    ∑ k : Fin 4, benchAssign i k * procTimeOfState (benchmarkParams4.O i k) benchmarkParams4.η
      (benchDeg i k)
  quality := benchQuality
  qualInd i := qualityIndicator (benchQuality i) (benchmarkParams4.SL i) (benchmarkParams4.ξ i)
  pmCount _ _ := 0

private lemma benchProcTime_le_four (i : Fin 6) : benchmarkSchedule6x4.procTime i ≤ 4 := by
  have hO : ∀ j k, benchmarkParams4.O j k ≤ 3 := by
    intro j k; fin_cases j <;> fin_cases k <;> norm_num [benchmarkParams4]
  have hdeg : ∀ k, benchDeg i k ≤ 0.13 := by
    intro k; fin_cases k <;> dsimp [benchDeg] <;> split_ifs <;> norm_num
  have hassign : ∀ k, 0 ≤ benchAssign i k := by
    intro k; dsimp [benchAssign]; split_ifs <;> norm_num
  have hsum : ∑ k : Fin 4, benchAssign i k = 1 := by
    rw [Fin.sum_univ_four]
    fin_cases i <;> norm_num [benchAssign]
  dsimp [benchmarkSchedule6x4, procTimeOfState]
  calc
    ∑ k : Fin 4, benchAssign i k *
        (benchmarkParams4.O i k * (1 + benchmarkParams4.η * benchDeg i k))
      ≤ ∑ k : Fin 4, benchAssign i k * (3 * (1 + 0.2 * 0.13)) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hassign k)
        have h1 : benchmarkParams4.η = 0.2 := rfl
        rw [h1]
        have h2 : 1 + 0.2 * benchDeg i k ≤ 1 + 0.2 * 0.13 := by linarith [hdeg k]
        have h3 : 0 ≤ 1 + 0.2 * benchDeg i k := by
          have : 0 ≤ benchDeg i k := by
            fin_cases k <;> dsimp [benchDeg] <;> split_ifs <;> norm_num
          linarith
        exact mul_le_mul (hO i k) h2 h3 (by norm_num)
    _ = (∑ k : Fin 4, benchAssign i k) * (3 * (1 + 0.2 * 0.13)) := by rw [Finset.sum_mul]
    _ ≤ 4 := by rw [hsum]; norm_num

private lemma benchParams4_W0 (k : Fin 4) :
    benchmarkParams4.W0 k = ![0.1, 0.105, 0.11, 0.099] k := rfl

private lemma benchSch_seq : benchmarkSchedule6x4.seq = benchSeq := rfl
private lemma benchSch_assign : benchmarkSchedule6x4.assign = benchAssign := rfl
private lemma benchSch_startTime (i : Fin 6) :
    benchmarkSchedule6x4.startTime i = ![1, 1, 1, 1, 6, 6] i := rfl
private lemma benchSch_compTime (i : Fin 6) :
    benchmarkSchedule6x4.compTime i = ![5, 5, 5, 5, 10, 10] i := rfl
private lemma benchSch_cm (i : Fin 6) : benchmarkSchedule6x4.cm i = 0 := rfl
private lemma benchSch_pm (i : Fin 6) (g : Fin 1) : benchmarkSchedule6x4.pm i g = 0 := rfl
private lemma benchSch_pmDur (g : Fin 1) : benchmarkSchedule6x4.pmDur g = 0 := rfl
private lemma benchSch_degState : benchmarkSchedule6x4.degState = benchDeg := rfl
private lemma benchSch_degDelta (i : Fin 6) (k : Fin 4) :
    benchmarkSchedule6x4.degDelta i k = 0.01 := rfl

/-- Joint non-vacuity witness: `benchmarkSchedule6x4` satisfies all constraints of
`IsFeasibleQRPSchedule` under the Appendix I (`D2`) 4-machine parameter setup `benchmarkParams4`. -/
theorem isFeasibleQRPSchedule_benchmark :
    IsFeasibleQRPSchedule benchmarkParams4 benchmarkSchedule6x4 := by
  refine
    { seq_binary := ?_
      assign_binary := ?_
      cm_binary := fun _ ↦ isBinary_zero
      pm_binary := fun _ _ ↦ isBinary_zero
      pmDur_nonneg := fun _ ↦ le_rfl
      reschedThr_mem := by dsimp only [benchmarkSchedule6x4]; norm_num
      assign_sum_one := ?_
      no_self_loop := ?_
      no_two_cycle := ?_
      unique_pred := ?_
      first_job_per_machine := ?_
      seq_same_machine := ?_
      timing_seq := ?_
      comp_ge_start_add_proc := ?_
      startTime_pos := ?_
      maint_mutex := fun _ ↦ by simp [benchSch_pm, benchSch_cm]
      pmDur_ge := fun _ _ ↦ by simp [benchSch_pm, benchSch_pmDur]
      pm_group_unique := fun _ ↦ by simp [benchSch_pm]
      pm_machine_group_unique := fun _ _ ↦ by simp [benchSch_pm]
      cm_zero_of_lt := fun _ _ ↦ rfl
      cm_one_of_gt := ?_
      degState_eq := ?_
      quality_eq := ?_
      qualInd_eq := fun _ ↦ rfl
      procTime_eq := fun _ ↦ rfl }
  · intro i' i
    rcases i' with _ | i' <;> dsimp only [benchmarkSchedule6x4, benchSeq] <;> split_ifs
    · exact isBinary_one
    · exact isBinary_zero
    · exact isBinary_one
    · exact isBinary_zero
  · intro i k
    dsimp only [benchmarkSchedule6x4, benchAssign]
    split_ifs
    · exact isBinary_one
    · exact isBinary_zero
  · intro i
    rw [benchSch_assign, Fin.sum_univ_four]
    fin_cases i <;> norm_num [benchAssign]
  · intro i
    rw [benchSch_seq]
    fin_cases i <;> norm_num [benchSeq]
  · intro i' i
    rw [benchSch_seq]
    fin_cases i' <;> fin_cases i <;> norm_num [benchSeq]
  · intro i
    rw [benchSch_seq, Fin.sum_univ_six]
    fin_cases i <;> norm_num [benchSeq]
  · intro k
    rw [benchSch_assign, benchSch_seq, Fin.sum_univ_six]
    fin_cases k <;> norm_num [benchAssign, benchSeq]
  · intro i' i k hseq
    rw [benchSch_seq] at hseq
    rw [benchSch_assign]
    fin_cases i' <;> fin_cases i <;> fin_cases k <;>
      simp_all [benchSeq, benchAssign]
  · intro i' i
    have hpt := benchProcTime_le_four i'
    have hpm : ∑ g : Fin 1, benchmarkSchedule6x4.pm i' g * benchmarkSchedule6x4.pmDur g = 0 := by
      simp [benchSch_pm]
    have hcm : ∑ k : Fin 4, benchmarkSchedule6x4.assign i' k *
        (benchmarkSchedule6x4.cm i' * benchmarkParams4.Tcm k) = 0 := by
      simp [benchSch_cm]
    rw [hpm, hcm, add_zero, add_zero]
    by_cases h : benchmarkSchedule6x4.seq (some i') i = 1
    · have hcase : (i'.1 = 0 ∧ i.1 = 4) ∨ (i'.1 = 1 ∧ i.1 = 5) := by
        rw [benchSch_seq] at h
        dsimp only [benchSeq] at h
        split_ifs at h with hc
        · exact hc
        · norm_num at h
      have hstart : benchmarkSchedule6x4.startTime i - benchmarkSchedule6x4.startTime i' = 5 := by
        rw [benchSch_startTime, benchSch_startTime]
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi' : i' = 0 := Fin.ext h1
          have hi : i = 4 := Fin.ext h2
          subst hi'; subst hi; norm_num
        · have hi' : i' = 1 := Fin.ext h1
          have hi : i = 5 := Fin.ext h2
          subst hi'; subst hi; norm_num
      rw [h, sub_self, zero_mul, sub_zero]
      linarith
    · have h0 : benchmarkSchedule6x4.seq (some i') i = 0 := by
        rw [benchSch_seq] at h ⊢
        dsimp only [benchSeq] at h ⊢
        split_ifs at h ⊢
        · exact absurd rfl h
        · rfl
      have hs1 : 1 ≤ benchmarkSchedule6x4.startTime i := by
        rw [benchSch_startTime]; fin_cases i <;> norm_num
      have hs2 : benchmarkSchedule6x4.startTime i' ≤ 6 := by
        rw [benchSch_startTime]; fin_cases i' <;> norm_num
      have hM : benchmarkParams4.bigM = 1000 := rfl
      rw [h0, hM]
      linarith
  · intro i
    have hpt := benchProcTime_le_four i
    rw [benchSch_compTime, benchSch_startTime]
    fin_cases i <;> norm_num at hpt ⊢ <;> linarith
  · intro i
    rw [benchSch_startTime]
    fin_cases i <;> norm_num
  · intro i hgt
    exfalso
    have hassign : ∀ k, 0 ≤ benchmarkSchedule6x4.assign i k := by
      intro k; rw [benchSch_assign]; dsimp [benchAssign]; split_ifs <;> norm_num
    have hneg : ∀ k, benchmarkSchedule6x4.degState i k - benchmarkParams4.L k ≤ 0 := by
      intro k; rw [benchSch_degState]
      fin_cases k <;> dsimp [benchDeg, benchmarkParams4] <;> split_ifs <;> norm_num
    have hle : ∑ k : Fin 4, benchmarkSchedule6x4.assign i k *
        (benchmarkSchedule6x4.degState i k - benchmarkParams4.L k) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hassign k) (hneg k)
    linarith
  · intro i k
    have h3 : (∑ i' : Fin 6, benchmarkSchedule6x4.seq (some i') i * benchmarkSchedule6x4.cm i') =
        0 := by simp [benchSch_cm]
    have h4 : (∑ i' : Fin 6, benchmarkSchedule6x4.seq (some i') i *
        ∑ g : Fin 1, benchmarkSchedule6x4.pm i' g) = 0 := by simp [benchSch_pm]
    rw [h3, h4, sub_zero, one_mul, imperfectPM_zero]
    rw [benchSch_degState, benchSch_degDelta]
    dsimp [predDegState]
    rw [benchSch_seq, benchSch_degState, Fin.sum_univ_six, benchParams4_W0]
    fin_cases i <;> fin_cases k <;> norm_num [benchSeq, benchDeg]
  · intro i
    have h0 : benchmarkParams4.ε i = 0 := rfl
    simp [predDegState, h0, benchmarkSchedule6x4, benchQuality, benchPredDeg]

/-- Benchmark inter-job elapsed times (`Eq. (22)`) on `benchmarkSchedule6x4` are strictly
positive for every job (`interJobElapsedTime benchmarkParams4 benchmarkSchedule6x4 i > 0`). -/
theorem interJobElapsedTime_benchmark_pos (i : Fin 6) :
    0 < interJobElapsedTime benchmarkParams4 benchmarkSchedule6x4 i := by
  have hW : ∀ j : Fin 6, ∀ k : Fin 4, 0 ≤ benchmarkSchedule6x4.degState j k := by
    intro j k
    fin_cases k <;> dsimp [benchmarkSchedule6x4, benchDeg] <;> split_ifs <;> norm_num
  have h01 : benchmarkSchedule6x4.seq none i = 1 ∨
      ∃ i', benchmarkSchedule6x4.seq (some i') i = 1 := by
    fin_cases i
    · left; rfl
    · left; rfl
    · left; rfl
    · left; rfl
    · right; exact ⟨0, rfl⟩
    · right; exact ⟨1, rfl⟩
  rcases h01 with hfirst | ⟨i', hseq⟩
  · exact interJobElapsedTime_pos_of_first isFeasibleQRPSchedule_benchmark hfirst
  · exact interJobElapsedTime_pos_of_seq isFeasibleQRPSchedule_benchmark hseq
      (procTime_pos_of_degState_nonneg isFeasibleQRPSchedule_benchmark (hW i'))

private abbrev BenchCoord :=
  ((Fin 6 × Fin 4) ⊕ (Fin 6 × Fin 4) ⊕ (Fin 6 × Fin 4)) ⊕ Fin 6

private def benchMeasureFactor (p δ : Fin 6 → ℝ) (Δt : Fin 6 → Fin 4 → ℝ) :
    BenchCoord → Measure ℝ
  | .inl (.inl (i, k)) =>
      gaussianReal (δ i * benchmarkParams4.μNeg k) (benchmarkParams4.σNeg k)
  | .inl (.inr (.inl (i, k))) =>
      gaussianReal (p i * benchmarkParams4.μPos k) (benchmarkParams4.σPos k)
  | .inl (.inr (.inr (i, k))) =>
      gammaMeasure (benchmarkParams4.α k * Δt i k) (1 / benchmarkParams4.β k)
  | .inr _ =>
      TauCeti.Probability.truncatedNormalMeasure
        benchmarkParams4.μInit benchmarkParams4.σInit benchmarkParams4.initTruncSet

/-- Concrete probability-measure witness instantiating `HasQRPStochasticLaws` on
`benchmarkParams4`, coupling `δ i = |benchmarkSchedule6x4.quality i - benchmarkParams4.SL i|`
and `Δt i k = interJobElapsedTime benchmarkParams4 benchmarkSchedule6x4 i` via `Measure.pi` on the
independent product space over `(ΔUNeg, ΔUPos, ΔV, υInit)`. -/
theorem exists_benchmark_stochasticLaws :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μΩ : Measure Ω)
      (ΔUNeg ΔUPos ΔV : Fin 6 → Fin 4 → Ω → ℝ) (υInit : Fin 6 → Ω → ℝ),
      IsProbabilityMeasure μΩ ∧
      (∀ i : Fin 6, 0 < interJobElapsedTime benchmarkParams4 benchmarkSchedule6x4 i) ∧
      HasQRPStochasticLaws benchmarkParams4 μΩ
        benchmarkSchedule6x4.procTime
        (fun i ↦ |benchmarkSchedule6x4.quality i - benchmarkParams4.SL i|)
        (fun i _ ↦ interJobElapsedTime benchmarkParams4 benchmarkSchedule6x4 i)
        ΔUNeg ΔUPos ΔV υInit := by
  let p := benchmarkSchedule6x4.procTime
  let δ := fun i ↦ |benchmarkSchedule6x4.quality i - benchmarkParams4.SL i|
  let Δt : Fin 6 → Fin 4 → ℝ :=
    fun i _ ↦ interJobElapsedTime benchmarkParams4 benchmarkSchedule6x4 i
  have hΔt_pos : ∀ i k, 0 < Δt i k := fun i _ ↦ interJobElapsedTime_benchmark_pos i
  have hprob : ∀ c : BenchCoord, IsProbabilityMeasure (benchMeasureFactor p δ Δt c) := by
    intro c
    rcases c with (⟨⟨i, k⟩⟩ | ⟨⟨i, k⟩⟩ | ⟨⟨i, k⟩⟩) | i
    · change IsProbabilityMeasure
        (gaussianReal (δ i * benchmarkParams4.μNeg k) (benchmarkParams4.σNeg k))
      infer_instance
    · change IsProbabilityMeasure
        (gaussianReal (p i * benchmarkParams4.μPos k) (benchmarkParams4.σPos k))
      infer_instance
    · change IsProbabilityMeasure
        (gammaMeasure (benchmarkParams4.α k * Δt i k) (1 / benchmarkParams4.β k))
      refine isProbabilityMeasure_gammaMeasure ?_ ?_
      · exact mul_pos (benchmarkParams4.α_pos k) (hΔt_pos i k)
      · exact div_pos one_pos (benchmarkParams4.β_pos k)
    · change IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure
        benchmarkParams4.μInit benchmarkParams4.σInit benchmarkParams4.initTruncSet)
      have hσ : benchmarkParams4.σInit ≠ 0 := by
        intro h
        have hval : (benchmarkParams4.σInit : ℝ) = 0 := congrArg NNReal.toReal h
        have h1 : (benchmarkParams4.σInit : ℝ) = 0.068 := rfl
        linarith
      refine TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt
        (l := (42.5 : ℝ)) (r := (42.9 : ℝ)) hσ (by norm_num) ?_
      intro x hx
      have hx1 : ((42.5 : ℝ) : EReal) < (x : EReal) := hx.1
      have hx2 : (x : EReal) < ((42.9 : ℝ) : EReal) := hx.2
      rw [EReal.coe_lt_coe_iff] at hx1 hx2
      exact ⟨hx1.le, hx2.le⟩
  refine ⟨BenchCoord → ℝ, inferInstance, Measure.pi (benchMeasureFactor p δ Δt),
    (fun i k ω ↦ ω (.inl (.inl (i, k)))),
    (fun i k ω ↦ ω (.inl (.inr (.inl (i, k))))),
    (fun i k ω ↦ ω (.inl (.inr (.inr (i, k))))),
    (fun i ω ↦ ω (.inr i)), MeasureTheory.Measure.pi.instIsProbabilityMeasure _,
    interJobElapsedTime_benchmark_pos, ?_⟩
  refine
    { law_ΔUNeg := fun i k ↦
        (measurePreserving_eval (benchMeasureFactor p δ Δt) (.inl (.inl (i, k)))).hasLaw
      law_ΔUPos := fun i k ↦
        (measurePreserving_eval (benchMeasureFactor p δ Δt) (.inl (.inr (.inl (i, k))))).hasLaw
      law_ΔV := fun i k _ ↦
        (measurePreserving_eval (benchMeasureFactor p δ Δt) (.inl (.inr (.inr (i, k))))).hasLaw
      law_υInit := fun i ↦
        (measurePreserving_eval (benchMeasureFactor p δ Δt) (.inr i)).hasLaw }

/-! ### Active-PM and Active-CM Feasibility Witness (`maintParams2`, `maintWitnessSchedule4x2`) -/

/-- Forward-order verification on `pmCountSinceCM`: PM before CM resets to `0`, while PM after CM
increments the count (`Appendix A`). -/
lemma pmCountSinceCM_order_examples :
    pmCountSinceCM [(false, false), (false, true), (true, false)] = 1 ∧
    pmCountSinceCM [(true, false), (false, true), (false, false)] = 0 := by
  decide

/-- Compact 2-machine, 1-PM-group parameter instantiation for verifying nonzero PM (`y = 1`),
active CM (`z = 1`), `imperfectPM` restoration (`θ * d + φ * npm`), and nonzero `pmCount`. -/
noncomputable def maintParams2 : QRPParams (Fin 4) (Fin 2) (Fin 1) where
  O _ _ := 2
  O_pos _ _ := by norm_num
  η := 0.2
  η_nonneg := by norm_num
  Tpm _ := 1
  Tpm_nonneg _ := by norm_num
  Tps _ := 0.5
  Tps_nonneg _ := by norm_num
  Cpm _ := 200
  Cpm_nonneg _ := by norm_num
  Cps _ := 50
  Cps_nonneg _ := by norm_num
  Tcm _ := 3
  Tcm_nonneg _ := by norm_num
  Ccm _ := 800
  Ccm_nonneg _ := by norm_num
  L _ := 0.5
  L_pos _ := by norm_num
  W0 _ := 0.1
  W0_nonneg _ := by norm_num
  α _ := 1
  α_pos _ := by norm_num
  β _ := 0.01
  β_pos _ := by norm_num
  μNeg _ := 1
  σNeg _ := ⟨0.01, by norm_num⟩
  μPos _ := 0
  σPos _ := ⟨0.01, by norm_num⟩
  μInit := 10
  σInit := ⟨0.1, by norm_num⟩
  initTruncSet := Set.Icc 9 11
  θ := 0.5
  θ_nonneg := by norm_num
  θ_le_one := by norm_num
  φ := 0.05
  φ_nonneg := by norm_num
  υ0 _ := 10
  a _ := 1
  b0 _ := 0
  Γ _ := 0
  ε _ := 0
  SL _ := 10
  ξ _ := 1
  ξ_pos _ := by norm_num
  bigM := 100
  bigM_pos := by norm_num

/-- Precedence table for `maintWitnessSchedule4x2`. -/
def mwSeq (i' : Option (Fin 4)) (i : Fin 4) : ℝ :=
  match i' with
  | none => if i.1 = 0 ∨ i.1 = 2 then 1 else 0
  | some j => if (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 2 ∧ i.1 = 3) then 1 else 0

/-- Machine assignment table for `maintWitnessSchedule4x2`. -/
def mwAssign (i : Fin 4) (k : Fin 2) : ℝ :=
  if (k.1 = 0 ∧ i.1 < 2) ∨ (k.1 = 1 ∧ 2 ≤ i.1) then 1 else 0

/-- Machine degradation state table for `maintWitnessSchedule4x2`. -/
def mwDeg (i : Fin 4) (k : Fin 2) : ℝ :=
  if k.1 = 0 then
    if i.1 = 0 then 0.4 else if i.1 = 1 then 0.35 else if i.1 = 2 then 0.2 else 0
  else
    if i.1 = 0 then 0.15 else if i.1 = 1 then 0.125 else if i.1 = 2 then 0.6 else 0

/-- Predecessor degradation state for `maintWitnessSchedule4x2`. -/
def mwPredDeg (i : Fin 4) (k : Fin 2) : ℝ :=
  if mwSeq none i = 1 then maintParams2.W0 k
  else ∑ i' : Fin 4, mwSeq (some i') i * mwDeg i' k

/-- Output quality characteristic for `maintWitnessSchedule4x2`. -/
def mwQuality (i : Fin 4) : ℝ :=
  ∑ k : Fin 2, mwAssign i k * (maintParams2.υ0 k + maintParams2.a k * mwPredDeg i k)

/-- 4-job, 2-machine feasible schedule exercising active PM (`pm 0 0 = 1` with `pmCount 1 0 = 1`
giving `imperfectPM 0.5 0.05 1 (0.4 + 0.2) 1 = 0.35`) and active CM (`cm 2 = 1` since
`degState 2 1 = 0.6 > L₁ = 0.5`, resetting machine `1` so `degState 3 1 = 0`). -/
def maintWitnessSchedule4x2 : QRPSchedule (Fin 4) (Fin 2) (Fin 1) where
  seq := mwSeq
  assign := mwAssign
  startTime i := ![1, 6, 1, 8] i
  compTime i := ![4, 9, 4, 11] i
  cm i := if i.1 = 2 then 1 else 0
  pm i _ := if i.1 = 0 then 1 else 0
  pmDur _ := 1.5
  reschedThr := 0.2
  degState := mwDeg
  degDelta i k :=
    if i.1 = 0 then if k.1 = 0 then 0.3 else 0.05
    else if i.1 = 1 then if k.1 = 0 then 0.2 else 0.1
    else if i.1 = 2 then if k.1 = 0 then 0.1 else 0.5
    else 0.1
  procTime i :=
    ∑ k : Fin 2, mwAssign i k * procTimeOfState (maintParams2.O i k) maintParams2.η (mwDeg i k)
  quality := mwQuality
  qualInd i := qualityIndicator (mwQuality i) (maintParams2.SL i) (maintParams2.ξ i)
  pmCount i k := if i.1 = 1 ∧ k.1 = 0 then 1 else 0

private lemma mwSch_seq : maintWitnessSchedule4x2.seq = mwSeq := rfl
private lemma mwSch_assign : maintWitnessSchedule4x2.assign = mwAssign := rfl
private lemma mwSch_startTime (i : Fin 4) :
    maintWitnessSchedule4x2.startTime i = ![1, 6, 1, 8] i := rfl
private lemma mwSch_compTime (i : Fin 4) :
    maintWitnessSchedule4x2.compTime i = ![4, 9, 4, 11] i := rfl
private lemma mwSch_cm (i : Fin 4) :
    maintWitnessSchedule4x2.cm i = (if i.1 = 2 then 1 else 0) := rfl
private lemma mwSch_pm (i : Fin 4) (g : Fin 1) :
    maintWitnessSchedule4x2.pm i g = (if i.1 = 0 then 1 else 0) := rfl
private lemma mwSch_pmDur (g : Fin 1) : maintWitnessSchedule4x2.pmDur g = 1.5 := rfl
private lemma mwSch_degState : maintWitnessSchedule4x2.degState = mwDeg := rfl

/-- Joint non-vacuity witness exercising active PM (`pm 0 0 = 1`), `imperfectPM` state
restoration, nonzero `pmCount 1 0 = 1`, active CM (`cm 2 = 1`), and nonzero `maintCost = 1050`. -/
theorem isFeasibleQRPSchedule_maintWitness :
    IsFeasibleQRPSchedule maintParams2 maintWitnessSchedule4x2 ∧
    maintCost maintParams2 maintWitnessSchedule4x2 = 1050 := by
  have hproc : ∀ i : Fin 4, maintWitnessSchedule4x2.procTime i ≤ 2.5 := by
    intro i
    dsimp [maintWitnessSchedule4x2, procTimeOfState, mwAssign, mwDeg, maintParams2]
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num
  refine ⟨?_, ?_⟩
  · refine
      { seq_binary := ?_
        assign_binary := ?_
        cm_binary := ?_
        pm_binary := ?_
        pmDur_nonneg := fun _ ↦ by rw [mwSch_pmDur]; norm_num
        reschedThr_mem := by dsimp [maintWitnessSchedule4x2]; norm_num
        assign_sum_one := ?_
        no_self_loop := fun i ↦ by rw [mwSch_seq]; fin_cases i <;> norm_num [mwSeq]
        no_two_cycle := fun i' i ↦ by
          rw [mwSch_seq]; fin_cases i' <;> fin_cases i <;> norm_num [mwSeq]
        unique_pred := fun i ↦ by
          rw [mwSch_seq, Fin.sum_univ_four]; fin_cases i <;> norm_num [mwSeq]
        first_job_per_machine := fun k ↦ by
          rw [mwSch_assign, mwSch_seq, Fin.sum_univ_four]
          fin_cases k <;> norm_num [mwAssign, mwSeq]
        seq_same_machine := fun i' i k hseq ↦ by
          rw [mwSch_seq] at hseq
          rw [mwSch_assign]
          fin_cases i' <;> fin_cases i <;> fin_cases k <;> simp_all [mwSeq, mwAssign]
        timing_seq := ?_
        comp_ge_start_add_proc := fun i ↦ by
          have hp := hproc i
          rw [mwSch_compTime, mwSch_startTime]
          fin_cases i <;> norm_num at hp ⊢ <;> linarith
        startTime_pos := fun i ↦ by rw [mwSch_startTime]; fin_cases i <;> norm_num
        maint_mutex := fun i ↦ by
          rw [Fin.sum_univ_one, mwSch_pm, mwSch_cm]
          fin_cases i <;> norm_num
        pmDur_ge := fun k g ↦ by
          rw [mwSch_pmDur, Fin.sum_univ_four]
          dsimp [maintWitnessSchedule4x2, mwAssign, maintParams2]
          fin_cases k <;> norm_num
        pm_group_unique := fun i ↦ by
          rw [Fin.sum_univ_one, mwSch_pm]
          fin_cases i <;> norm_num
        pm_machine_group_unique := fun k g ↦ by
          rw [Fin.sum_univ_four]
          dsimp [maintWitnessSchedule4x2, mwAssign]
          fin_cases k <;> norm_num
        cm_zero_of_lt := ?_
        cm_one_of_gt := ?_
        degState_eq := ?_
        quality_eq := fun i ↦ by
          have h0 : maintParams2.ε i = 0 := rfl
          simp [predDegState, h0, maintWitnessSchedule4x2, mwQuality, mwPredDeg, mwSeq]
        qualInd_eq := fun _ ↦ rfl
        procTime_eq := fun _ ↦ rfl }
    · intro i' i
      rcases i' with _ | i' <;> dsimp only [maintWitnessSchedule4x2, mwSeq] <;> split_ifs
      · exact isBinary_one
      · exact isBinary_zero
      · exact isBinary_one
      · exact isBinary_zero
    · intro i k
      dsimp only [maintWitnessSchedule4x2, mwAssign]
      split_ifs <;> [exact isBinary_one; exact isBinary_zero]
    · intro i
      dsimp only [maintWitnessSchedule4x2]
      split_ifs <;> [exact isBinary_one; exact isBinary_zero]
    · intro i _
      dsimp only [maintWitnessSchedule4x2]
      split_ifs <;> [exact isBinary_one; exact isBinary_zero]
    · intro i
      rw [mwSch_assign, Fin.sum_univ_two]
      fin_cases i <;> norm_num [mwAssign]
    · intro i' i
      have hp := hproc i'
      have hpm : ∑ g : Fin 1, maintWitnessSchedule4x2.pm i' g * maintWitnessSchedule4x2.pmDur g =
          if i'.1 = 0 then 1.5 else 0 := by
        rw [Fin.sum_univ_one, mwSch_pm, mwSch_pmDur]
        fin_cases i' <;> norm_num
      have hcm : ∑ k : Fin 2, maintWitnessSchedule4x2.assign i' k *
          (maintWitnessSchedule4x2.cm i' * maintParams2.Tcm k) =
          if i'.1 = 2 then 3 else 0 := by
        rw [Fin.sum_univ_two, mwSch_assign, mwSch_cm]
        have ht : ∀ k : Fin 2, maintParams2.Tcm k = 3 := fun _ ↦ rfl
        simp_rw [ht]
        fin_cases i' <;> norm_num [mwAssign]
      have hM : maintParams2.bigM = 100 := rfl
      rw [hpm, hcm, mwSch_seq, mwSch_startTime, mwSch_startTime, hM]
      fin_cases i' <;> fin_cases i <;> norm_num [mwSeq] at hp ⊢ <;> linarith
    · intro i hlt
      rw [mwSch_cm]
      rw [Fin.sum_univ_two, mwSch_assign, mwSch_degState] at hlt
      have hL : ∀ k : Fin 2, maintParams2.L k = 0.5 := fun _ ↦ rfl
      simp_rw [hL] at hlt
      fin_cases i
      · norm_num
      · norm_num
      · exfalso; norm_num [mwAssign, mwDeg] at hlt
      · norm_num
    · intro i hgt
      rw [mwSch_cm]
      rw [Fin.sum_univ_two, mwSch_assign, mwSch_degState] at hgt
      have hL : ∀ k : Fin 2, maintParams2.L k = 0.5 := fun _ ↦ rfl
      simp_rw [hL] at hgt
      fin_cases i
      · exfalso; norm_num [mwAssign, mwDeg] at hgt
      · exfalso; norm_num [mwAssign, mwDeg] at hgt
      · norm_num
      · exfalso; norm_num [mwAssign, mwDeg] at hgt
    · intro i k
      dsimp only [maintWitnessSchedule4x2]
      rw [Fin.sum_univ_four]
      have hpm_sum : ∑ i' : Fin 4, mwSeq (some i') i *
          ∑ g : Fin 1, (if i'.1 = 0 then (1 : ℝ) else 0) =
          ∑ i' : Fin 4, mwSeq (some i') i * (if i'.1 = 0 then 1 else 0) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Fin.sum_univ_one]
      rw [hpm_sum]
      dsimp only [imperfectPM, predDegState, maintParams2]
      fin_cases i <;> fin_cases k <;> simp [mwSeq, mwDeg, Fin.sum_univ_four] <;> norm_num
  · rw [maintCost, Fin.sum_univ_four, Fin.sum_univ_one, pmGroupCost, Fin.sum_univ_two]
    dsimp only [maintWitnessSchedule4x2, mwAssign, maintParams2]
    norm_num [Fin.sum_univ_four, Fin.sum_univ_two, mwAssign]

end Papers.arxiv_2411_01772
