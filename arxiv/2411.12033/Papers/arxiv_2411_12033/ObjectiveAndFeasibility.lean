module

/- Source paper attribution (adapted work):
   Title: GO Competition Challenge 3: Problem, Solvers, and Solution Analysis
   Authors: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, HyungSeon Oh
   Source: https://arxiv.org/abs/2411.12033 (arXiv:2411.12033, 2024-11-18)
   Copyright (c) 2024 the authors, retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (CC BY 4.0 Section 5).
   This Lean 4 module is an AI-generated adapted formalization derived from the source paper.
   No endorsement by the original authors or licensors is implied. -/

public import Papers.arxiv_2411_12033.SchedulingAndBounds
public import Papers.arxiv_2411_12033.SecurityDC

/-!
# Market Surplus Objective, Feasibility Hierarchy, and Ensemble Scoring

Formalization of the market surplus objective and component terms; cost/penalty predicates,
nonnegativity, contingency dominance, and angle-shift invariance; the evaluation, physical, and
engineering feasibility hierarchy; ensemble solver scoring; and concrete counterexamples for the
printed time-base shutdown-cost and post-contingency reactive-overload discrepancies in
`arXiv:2411.12033`.

## Main declarations

- **Objective terms**: `Papers.arxiv_2411_12033.energyTerm`, `Papers.arxiv_2411_12033.reserveTerm`,
  `Papers.arxiv_2411_12033.startupCostTerm`, `Papers.arxiv_2411_12033.shutdownCostTerm`,
  `Papers.arxiv_2411_12033.noLoadCostTerm`, `Papers.arxiv_2411_12033.pImbalancePenalty`,
  `Papers.arxiv_2411_12033.qImbalancePenalty`, `Papers.arxiv_2411_12033.computedRsvReq`,
  `Papers.arxiv_2411_12033.computedRsvShort`, `Papers.arxiv_2411_12033.zonalReservePenalty`,
  `Papers.arxiv_2411_12033.multiEnergyPenalty`, `Papers.arxiv_2411_12033.switchingCost`,
  `Papers.arxiv_2411_12033.branchOverloadPenalty`,
  `Papers.arxiv_2411_12033.ctgOverloadPenaltyPrinted`, `Papers.arxiv_2411_12033.ctgOverloadPenalty`,
  `Papers.arxiv_2411_12033.ctgPeriodPenalty`, `Papers.arxiv_2411_12033.ctgWorstPenalty`,
  `Papers.arxiv_2411_12033.ctgAvgPenalty`, `Papers.arxiv_2411_12033.timeBaseObjPrinted`,
  `Papers.arxiv_2411_12033.timeBaseObj`, `Papers.arxiv_2411_12033.baseCaseObj`,
  `Papers.arxiv_2411_12033.totalWorstCtgPenalty`, `Papers.arxiv_2411_12033.totalAvgCtgPenalty`,
  `Papers.arxiv_2411_12033.marketSurplusObj`, and `_def` lemmas.
- **Properties & invariance**: `Papers.arxiv_2411_12033.sqrt_sq_add_max_abs_sq_eq`,
  `Papers.arxiv_2411_12033.IsNonnegCostParams`, `Papers.arxiv_2411_12033.IsPosPenaltyParams`,
  nonnegativity lemmas, `Papers.arxiv_2411_12033.ctgAvgPenalty_le_ctgWorstPenalty`,
  `Papers.arxiv_2411_12033.switchingCost_eq_sum_canonical`,
  `Papers.arxiv_2411_12033.marketSurplusObj_shiftBaseAngles`,
  `Papers.arxiv_2411_12033.marketSurplusObj_shiftCtgAngles`.
- **Feasibility hierarchy**: `Papers.arxiv_2411_12033.IsZonalReserveConsistent`,
  `Papers.arxiv_2411_12033.IsEnergyDomainFeasible`, `Papers.arxiv_2411_12033.IsEvaluationFeasible`,
  `Papers.arxiv_2411_12033.IsPhysicallyFeasible`, `Papers.arxiv_2411_12033.IsEngineeringFeasible`,
  projections, gauge-shift invariance,
  `Papers.arxiv_2411_12033.IsPhysicallyFeasible.imbalance_penalties_zero`,
  `Papers.arxiv_2411_12033.IsEngineeringFeasible.all_penalties_zero`, and
  `Papers.arxiv_2411_12033.isEngineeringFeasible_iff_penalties_zero`.
- **Ensemble scoring**: `solverScore`, `ensembleObj`,
  `Papers.arxiv_2411_12033.ensembleScore`, `Papers.arxiv_2411_12033.solverScore_le_ensembleScore`,
  `Papers.arxiv_2411_12033.exists_ensembleSol_attains`,
  `Papers.arxiv_2411_12033.marketSurplusObj_le_ensembleObj`.
- **Errata counterexamples**: `Papers.arxiv_2411_12033.exists_timeBaseObj_printed_ne_repaired`,
  `Papers.arxiv_2411_12033.exists_ctgOverloadPenalty_printed_lt_baseOverload`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12033`), Sections
"Market Surplus Objective" (lines 592–628), "Components of objective terms" (lines 630–718),
and "Solution Evaluation and Scoring Procedures" (lines 965–979).
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Objective Component Functions -/

section ObjectiveTerms

section BasicTerms
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
variable (d : GridDecision Bus Device Contingency Zone nTime)
/-- Energy cost (producers) or value (consumers) $z^{en}_{jt}$. -/
def energyTerm (j : Device) (t : Fin nTime) : ℝ := G.duration t * G.energyFn j t (d.pDev j t)
lemma energyTerm_def (j : Device) (t : Fin nTime) :
    energyTerm G d j t = G.duration t * G.energyFn j t (d.pDev j t) := rfl
/-- Spinning reserve provision cost $z^{rsv}_{jt}$. -/
def reserveTerm (j : Device) (t : Fin nTime) : ℝ := G.duration t * G.rsvCost j * d.pRsv j t
lemma reserveTerm_def (j : Device) (t : Fin nTime) :
    reserveTerm G d j t = G.duration t * G.rsvCost j * d.pRsv j t := rfl
/-- Startup cost $z^{su}_{jt}$ of device $j$ in interval $t$. -/
noncomputable def startupCostTerm (j : Device) (t : Fin nTime) : ℝ :=
  G.suCost j * max 0 ((d.u j t : ℝ) - ((prevOrInit (d.u j) (G.initStatus j) t : ℤ) : ℝ))
lemma startupCostTerm_def (j : Device) (t : Fin nTime) : startupCostTerm G d j t =
    G.suCost j * max 0 ((d.u j t : ℝ) - ((prevOrInit (d.u j) (G.initStatus j) t : ℤ) : ℝ)) := rfl
/-- Shutdown cost $z^{sd}_{jt}$ of device $j$ in interval $t$. -/
noncomputable def shutdownCostTerm (j : Device) (t : Fin nTime) : ℝ :=
  G.sdCost j * max 0 (((prevOrInit (d.u j) (G.initStatus j) t : ℤ) : ℝ) - (d.u j t : ℝ))
lemma shutdownCostTerm_def (j : Device) (t : Fin nTime) : shutdownCostTerm G d j t =
    G.sdCost j * max 0 (((prevOrInit (d.u j) (G.initStatus j) t : ℤ) : ℝ) - (d.u j t : ℝ)) := rfl
/-- Fixed commitment (no-load) cost $z^{on}_{jt}$. -/
def noLoadCostTerm (j : Device) (t : Fin nTime) : ℝ := G.duration t * G.onCost j * (d.u j t : ℝ)
lemma noLoadCostTerm_def (j : Device) (t : Fin nTime) :
    noLoadCostTerm G d j t = G.duration t * G.onCost j * (d.u j t : ℝ) := rfl
/-- Bus real-power imbalance penalty $z^p_{it}$. -/
noncomputable def pImbalancePenalty (i : Bus) (t : Fin nTime) : ℝ :=
  G.duration t * G.pPenalty * |d.pBus i t|
lemma pImbalancePenalty_def (i : Bus) (t : Fin nTime) :
    pImbalancePenalty G d i t = G.duration t * G.pPenalty * |d.pBus i t| := rfl
/-- Bus reactive-power imbalance penalty $z^q_{it}$. -/
noncomputable def qImbalancePenalty (i : Bus) (t : Fin nTime) : ℝ :=
  G.duration t * G.qPenalty * |d.qBus i t|
lemma qImbalancePenalty_def (i : Bus) (t : Fin nTime) :
    qImbalancePenalty G d i t = G.duration t * G.qPenalty * |d.qBus i t| := rfl
/-- Zonal reserve shortage penalty $z^{rsv}_{nt}$. -/
def zonalReservePenalty (n : Zone) (t : Fin nTime) : ℝ :=
  G.duration t * G.zoneRsvPenalty n * d.pRsvShort n t
lemma zonalReservePenalty_def (n : Zone) (t : Fin nTime) :
    zonalReservePenalty G d n t = G.duration t * G.zoneRsvPenalty n * d.pRsvShort n t := rfl
/-- Multi-interval energy constraint violation penalty $z^{en}_{je}$. -/
noncomputable def multiEnergyPenalty (j : Device) (e : Constraint) : ℝ :=
  G.enPenalty * max 0 (G.enConst j e + ∑ t : Fin nTime, G.enCoeff j e t * d.pDev j t)
lemma multiEnergyPenalty_def (j : Device) (e : Constraint) : multiEnergyPenalty G d j e =
    G.enPenalty * max 0 (G.enConst j e + ∑ t : Fin nTime, G.enCoeff j e t * d.pDev j t) := rfl
/-- AC branch topology switching cost $z^{sw}_{jt}$. -/
noncomputable def switchingCost (j : Device) (t : Fin nTime) : ℝ :=
  G.duration t * G.swCost * |(d.u j t : ℝ) - ((prevOrInit (d.u j) (G.initStatus j) t : ℤ) : ℝ)|
lemma switchingCost_def (j : Device) (t : Fin nTime) : switchingCost G d j t = G.duration t *
    G.swCost * |(d.u j t : ℝ) - ((prevOrInit (d.u j) (G.initStatus j) t : ℤ) : ℝ)| := rfl
/-- Base-case AC branch thermal overload penalty $z^s_{jt}$. -/
noncomputable def branchOverloadPenalty (j : Device) (t : Fin nTime) : ℝ :=
  G.duration t * G.sPenalty * max 0 (max ‖d.sFr j t‖ ‖d.sTo j t‖ - G.sMax j)
lemma branchOverloadPenalty_def (j : Device) (t : Fin nTime) : branchOverloadPenalty G d j t =
    G.duration t * G.sPenalty * max 0 (max ‖d.sFr j t‖ ‖d.sTo j t‖ - G.sMax j) := rfl
/-- Literal printed post-contingency AC branch overload penalty using `max qFr qTo`. -/
noncomputable def ctgOverloadPenaltyPrinted (j : Device) (t : Fin nTime) (k : Contingency) : ℝ :=
  G.duration t * G.sPenalty *
    max 0 (Real.sqrt (d.pCtg j t k ^ 2 + (max (d.qFr j t) (d.qTo j t)) ^ 2) - G.sMaxCtg j)
lemma ctgOverloadPenaltyPrinted_def (j : Device) (t : Fin nTime) (k : Contingency) :
    ctgOverloadPenaltyPrinted G d j t k = G.duration t * G.sPenalty *
      max 0 (Real.sqrt (d.pCtg j t k ^ 2 + (max (d.qFr j t) (d.qTo j t)) ^ 2) - G.sMaxCtg j) := rfl
/-- Repaired post-contingency AC branch overload penalty $z^s_{jtk}$ using `max |qFr| |qTo|`. -/
noncomputable def ctgOverloadPenalty (j : Device) (t : Fin nTime) (k : Contingency) : ℝ :=
  G.duration t * G.sPenalty *
    max 0 (Real.sqrt (d.pCtg j t k ^ 2 + (max |d.qFr j t| |d.qTo j t|) ^ 2) - G.sMaxCtg j)
lemma ctgOverloadPenalty_def (j : Device) (t : Fin nTime) (k : Contingency) :
    ctgOverloadPenalty G d j t k = G.duration t * G.sPenalty *
      max 0 (Real.sqrt (d.pCtg j t k ^ 2 + (max |d.qFr j t| |d.qTo j t|) ^ 2) - G.sMaxCtg j) := rfl
end BasicTerms

section ReserveReqAndPeriodTerms
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
variable (d : GridDecision Bus Device Contingency Zone nTime)
/-- Computed endogenous zonal spinning reserve requirement, `0` if `G.prInZone n` is empty. -/
noncomputable def computedRsvReq (n : Zone) (t : Fin nTime) : ℝ :=
  if h : (G.prInZone n).Nonempty then G.reserveFactor n * (G.prInZone n).sup' h (fun j ↦ d.pDev j t)
  else 0
lemma computedRsvReq_def (n : Zone) (t : Fin nTime) : computedRsvReq G d n t =
    if h : (G.prInZone n).Nonempty then
      G.reserveFactor n * (G.prInZone n).sup' h (fun j ↦ d.pDev j t) else 0 := rfl
/-- Computed zonal spinning reserve shortage. -/
noncomputable def computedRsvShort (n : Zone) (t : Fin nTime) : ℝ :=
  max 0 (computedRsvReq G d n t - ∑ j ∈ G.prCsInZone n, d.pRsv j t)
lemma computedRsvShort_def (n : Zone) (t : Fin nTime) : computedRsvShort G d n t =
    max 0 (computedRsvReq G d n t - ∑ j ∈ G.prCsInZone n, d.pRsv j t) := rfl
/-- Total post-contingency overload penalty $z^{ctg}_{tk}$ in interval $t$, contingency $k$. -/
noncomputable def ctgPeriodPenalty (t : Fin nTime) (k : Contingency) : ℝ :=
  ∑ j ∈ G.acDevs ∩ G.inServiceDevs k, ctgOverloadPenalty G d j t k
lemma ctgPeriodPenalty_def (t : Fin nTime) (k : Contingency) : ctgPeriodPenalty G d t k =
    ∑ j ∈ G.acDevs ∩ G.inServiceDevs k, ctgOverloadPenalty G d j t k := rfl
end ReserveReqAndPeriodTerms

section CtgAggregates
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device] [Fintype Contingency]
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
variable (d : GridDecision Bus Device Contingency Zone nTime)
/-- Time-indexed worst-case contingency penalty $z^{ctg,worst}_t$, `0` if `K` is empty. -/
noncomputable def ctgWorstPenalty (t : Fin nTime) : ℝ :=
  if hK : (Finset.univ : Finset Contingency).Nonempty then
    Finset.univ.sup' hK (fun k ↦ ctgPeriodPenalty G d t k) else 0
lemma ctgWorstPenalty_def (t : Fin nTime) : ctgWorstPenalty G d t =
    if hK : (Finset.univ : Finset Contingency).Nonempty then
      Finset.univ.sup' hK (fun k ↦ ctgPeriodPenalty G d t k) else 0 := rfl
/-- Time-indexed average-case contingency penalty $z^{ctg,avg}_t$, `0` if `|K| = 0`. -/
noncomputable def ctgAvgPenalty (t : Fin nTime) : ℝ :=
  if (Fintype.card Contingency : ℝ) = 0 then 0
  else (Fintype.card Contingency : ℝ)⁻¹ * ∑ k : Contingency, ctgPeriodPenalty G d t k
lemma ctgAvgPenalty_def (t : Fin nTime) : ctgAvgPenalty G d t =
    if (Fintype.card Contingency : ℝ) = 0 then 0
    else (Fintype.card Contingency : ℝ)⁻¹ * ∑ k : Contingency, ctgPeriodPenalty G d t k := rfl
/-- Total worst-case contingency penalty $z^{ctg,worst}$. -/
noncomputable def totalWorstCtgPenalty : ℝ := ∑ t : Fin nTime, ctgWorstPenalty G d t
lemma totalWorstCtgPenalty_def :
    totalWorstCtgPenalty G d = ∑ t : Fin nTime, ctgWorstPenalty G d t := rfl
/-- Total average-case contingency penalty $z^{ctg,avg}$. -/
noncomputable def totalAvgCtgPenalty : ℝ := ∑ t : Fin nTime, ctgAvgPenalty G d t
lemma totalAvgCtgPenalty_def :
    totalAvgCtgPenalty G d = ∑ t : Fin nTime, ctgAvgPenalty G d t := rfl
end CtgAggregates

section BaseAndMarketSurplus
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Bus] [Fintype Device] [DecidableEq Device] [Fintype Zone]
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
variable (d : GridDecision Bus Device Contingency Zone nTime)
/-- Literal printed time-indexed base-case objective repeating `startupCostTerm` twice. -/
noncomputable def timeBaseObjPrinted (t : Fin nTime) : ℝ :=
  (∑ j ∈ G.csDevs, energyTerm G d j t) - (∑ j ∈ G.prDevs, energyTerm G d j t) -
    (∑ j ∈ G.prDevs ∪ G.csDevs, (reserveTerm G d j t + startupCostTerm G d j t +
      startupCostTerm G d j t + noLoadCostTerm G d j t)) -
    (∑ j ∈ G.acDevs, (switchingCost G d j t + branchOverloadPenalty G d j t)) -
    (∑ n : Zone, zonalReservePenalty G d n t) -
    (∑ i : Bus, (pImbalancePenalty G d i t + qImbalancePenalty G d i t))
lemma timeBaseObjPrinted_def (t : Fin nTime) : timeBaseObjPrinted G d t =
    (∑ j ∈ G.csDevs, energyTerm G d j t) - (∑ j ∈ G.prDevs, energyTerm G d j t) -
      (∑ j ∈ G.prDevs ∪ G.csDevs, (reserveTerm G d j t + startupCostTerm G d j t +
        startupCostTerm G d j t + noLoadCostTerm G d j t)) -
      (∑ j ∈ G.acDevs, (switchingCost G d j t + branchOverloadPenalty G d j t)) -
      (∑ n : Zone, zonalReservePenalty G d n t) -
      (∑ i : Bus, (pImbalancePenalty G d i t + qImbalancePenalty G d i t)) := rfl
/-- Repaired time-indexed base-case objective $z^{time}_t$ with `startupCostTerm +
shutdownCostTerm`. -/
noncomputable def timeBaseObj (t : Fin nTime) : ℝ :=
  (∑ j ∈ G.csDevs, energyTerm G d j t) - (∑ j ∈ G.prDevs, energyTerm G d j t) -
    (∑ j ∈ G.prDevs ∪ G.csDevs, (reserveTerm G d j t + startupCostTerm G d j t +
      shutdownCostTerm G d j t + noLoadCostTerm G d j t)) -
    (∑ j ∈ G.acDevs, (switchingCost G d j t + branchOverloadPenalty G d j t)) -
    (∑ n : Zone, zonalReservePenalty G d n t) -
    (∑ i : Bus, (pImbalancePenalty G d i t + qImbalancePenalty G d i t))
lemma timeBaseObj_def (t : Fin nTime) : timeBaseObj G d t =
    (∑ j ∈ G.csDevs, energyTerm G d j t) - (∑ j ∈ G.prDevs, energyTerm G d j t) -
      (∑ j ∈ G.prDevs ∪ G.csDevs, (reserveTerm G d j t + startupCostTerm G d j t +
        shutdownCostTerm G d j t + noLoadCostTerm G d j t)) -
      (∑ j ∈ G.acDevs, (switchingCost G d j t + branchOverloadPenalty G d j t)) -
      (∑ n : Zone, zonalReservePenalty G d n t) -
      (∑ i : Bus, (pImbalancePenalty G d i t + qImbalancePenalty G d i t)) := rfl
/-- Base-case objective $z^{base} = \sum_t z^{time}_t - \sum_{j,e} z^{en}_{je}$. -/
noncomputable def baseCaseObj : ℝ := (∑ t : Fin nTime, timeBaseObj G d t) -
  ∑ j ∈ G.prDevs ∪ G.csDevs, ∑ e ∈ G.enConstraints j, multiEnergyPenalty G d j e
lemma baseCaseObj_def : baseCaseObj G d = (∑ t : Fin nTime, timeBaseObj G d t) -
    ∑ j ∈ G.prDevs ∪ G.csDevs, ∑ e ∈ G.enConstraints j, multiEnergyPenalty G d j e := rfl
/-- Total market surplus objective $z^{ms} = z^{base} - z^{ctg,worst} - z^{ctg,avg}$. -/
noncomputable def marketSurplusObj [Fintype Contingency] : ℝ :=
  baseCaseObj G d - totalWorstCtgPenalty G d - totalAvgCtgPenalty G d
lemma marketSurplusObj_def [Fintype Contingency] : marketSurplusObj G d =
    baseCaseObj G d - totalWorstCtgPenalty G d - totalAvgCtgPenalty G d := rfl
end BaseAndMarketSurplus

end ObjectiveTerms

/-! ### Apparent Power Identity, Cost Predicates, Nonnegativity, and Gauge Invariance -/

section ObjectiveProperties

/-- Equivalence between `Real.sqrt (p ^ 2 + (max |q₁| |q₂|) ^ 2)` and
`max (Real.sqrt (p ^ 2 + q₁ ^ 2)) (Real.sqrt (p ^ 2 + q₂ ^ 2))`. -/
theorem sqrt_sq_add_max_abs_sq_eq (p q₁ q₂ : ℝ) : Real.sqrt (p ^ 2 + (max |q₁| |q₂|) ^ 2) =
    max (Real.sqrt (p ^ 2 + q₁ ^ 2)) (Real.sqrt (p ^ 2 + q₂ ^ 2)) := by
  rcases le_total |q₁| |q₂| with h | h
  · rw [max_eq_right h, sq_abs, max_eq_right (Real.sqrt_le_sqrt (by linarith [sq_le_sq.mpr h]))]
  · rw [max_eq_left h, sq_abs, max_eq_left (Real.sqrt_le_sqrt (by linarith [sq_le_sq.mpr h]))]

section CostPredicates
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
/-- Nonnegativity of all marginal operating cost, switching cost, and penalty coefficients. -/
def IsNonnegCostParams : Prop := (∀ j : Device, 0 ≤ G.rsvCost j) ∧ (∀ j : Device, 0 ≤ G.suCost j) ∧
  (∀ j : Device, 0 ≤ G.sdCost j) ∧ (∀ j : Device, 0 ≤ G.onCost j) ∧
  0 ≤ G.pPenalty ∧ 0 ≤ G.qPenalty ∧ 0 ≤ G.sPenalty ∧ 0 ≤ G.swCost ∧ 0 ≤ G.enPenalty ∧
  ∀ n : Zone, 0 ≤ G.zoneRsvPenalty n
lemma isNonnegCostParams_def : IsNonnegCostParams G = ((∀ j : Device, 0 ≤ G.rsvCost j) ∧
    (∀ j : Device, 0 ≤ G.suCost j) ∧ (∀ j : Device, 0 ≤ G.sdCost j) ∧
    (∀ j : Device, 0 ≤ G.onCost j) ∧ 0 ≤ G.pPenalty ∧ 0 ≤ G.qPenalty ∧ 0 ≤ G.sPenalty ∧
    0 ≤ G.swCost ∧ 0 ≤ G.enPenalty ∧ ∀ n : Zone, 0 ≤ G.zoneRsvPenalty n) := rfl
@[simp, grind =] theorem isNonnegCostParams_iff : IsNonnegCostParams G ↔
    (∀ j : Device, 0 ≤ G.rsvCost j) ∧ (∀ j : Device, 0 ≤ G.suCost j) ∧
      (∀ j : Device, 0 ≤ G.sdCost j) ∧ (∀ j : Device, 0 ≤ G.onCost j) ∧
      0 ≤ G.pPenalty ∧ 0 ≤ G.qPenalty ∧ 0 ≤ G.sPenalty ∧ 0 ≤ G.swCost ∧ 0 ≤ G.enPenalty ∧
      ∀ n : Zone, 0 ≤ G.zoneRsvPenalty n := Iff.rfl
/-- Strict positivity of all soft-constraint penalty coefficients. -/
def IsPosPenaltyParams : Prop := 0 < G.pPenalty ∧ 0 < G.qPenalty ∧ 0 < G.sPenalty ∧
  0 < G.enPenalty ∧ ∀ n : Zone, 0 < G.zoneRsvPenalty n
lemma isPosPenaltyParams_def : IsPosPenaltyParams G = (0 < G.pPenalty ∧ 0 < G.qPenalty ∧
    0 < G.sPenalty ∧ 0 < G.enPenalty ∧ ∀ n : Zone, 0 < G.zoneRsvPenalty n) := rfl
@[simp, grind =] theorem isPosPenaltyParams_iff : IsPosPenaltyParams G ↔
    0 < G.pPenalty ∧ 0 < G.qPenalty ∧ 0 < G.sPenalty ∧ 0 < G.enPenalty ∧
      ∀ n : Zone, 0 < G.zoneRsvPenalty n := Iff.rfl
end CostPredicates

section Nonnegativity
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
variable {d : GridDecision Bus Device Contingency Zone nTime}
/-- Nonnegativity of `reserveTerm`. -/
theorem reserveTerm_nonneg [Fintype Device] [DecidableEq Device] (hcost : IsNonnegCostParams G)
    (hdur : IsPositiveDurations G) (hrsv : IsReserveFeasible G d) {j : Device}
    (hj : j ∈ G.prDevs ∪ G.csDevs) (t : Fin nTime) : 0 ≤ reserveTerm G d j t :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le (hcost.1 j))
    ((((isReserveFeasible_iff G d).mp hrsv).1 j hj t).1)
/-- Nonnegativity of `startupCostTerm`. -/
theorem startupCostTerm_nonneg (hcost : IsNonnegCostParams G) (j : Device) (t : Fin nTime) :
    0 ≤ startupCostTerm G d j t :=
  mul_nonneg (hcost.2.1 j) (le_max_left 0 _)
/-- Nonnegativity of `shutdownCostTerm`. -/
theorem shutdownCostTerm_nonneg (hcost : IsNonnegCostParams G) (j : Device) (t : Fin nTime) :
    0 ≤ shutdownCostTerm G d j t :=
  mul_nonneg (hcost.2.2.1 j) (le_max_left 0 _)
/-- Nonnegativity of `noLoadCostTerm`. -/
theorem noLoadCostTerm_nonneg [Fintype Device] [DecidableEq Device] (hcost : IsNonnegCostParams G)
    (hdur : IsPositiveDurations G) (hdisc : IsDiscreteFeasible G d) {j : Device}
    (hj : j ∈ G.prDevs ∪ G.csDevs) (t : Fin nTime) : 0 ≤ noLoadCostTerm G d j t := by
  have hu : (0 : ℝ) ≤ (d.u j t : ℝ) := by
    exact_mod_cast u_nonneg_of_isDiscreteFeasible hdisc (Finset.mem_union_left G.acDevs hj) t
  exact mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le (hcost.2.2.2.1 j)) hu
/-- Nonnegativity of `pImbalancePenalty`. -/
theorem pImbalancePenalty_nonneg (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G)
    (i : Bus) (t : Fin nTime) : 0 ≤ pImbalancePenalty G d i t :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le hcost.2.2.2.2.1) (abs_nonneg _)
/-- Nonnegativity of `qImbalancePenalty`. -/
theorem qImbalancePenalty_nonneg (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G)
    (i : Bus) (t : Fin nTime) : 0 ≤ qImbalancePenalty G d i t :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le hcost.2.2.2.2.2.1)
    (abs_nonneg _)
/-- Nonnegativity of `computedRsvShort`. -/
theorem computedRsvShort_nonneg [Fintype Device] [DecidableEq Device]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (n : Zone) (t : Fin nTime) :
    0 ≤ computedRsvShort G d n t := le_max_left 0 _
/-- Nonnegativity of `zonalReservePenalty`. -/
theorem zonalReservePenalty_nonneg (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G)
    {n : Zone} {t : Fin nTime} (hshort : 0 ≤ d.pRsvShort n t) :
    0 ≤ zonalReservePenalty G d n t :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le
    (hcost.2.2.2.2.2.2.2.2.2 n)) hshort
/-- Nonnegativity of `multiEnergyPenalty`. -/
theorem multiEnergyPenalty_nonneg (hcost : IsNonnegCostParams G) (j : Device) (e : Constraint) :
    0 ≤ multiEnergyPenalty G d j e :=
  mul_nonneg hcost.2.2.2.2.2.2.2.2.1 (le_max_left 0 _)
/-- Nonnegativity of `switchingCost`. -/
theorem switchingCost_nonneg (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G)
    (j : Device) (t : Fin nTime) : 0 ≤ switchingCost G d j t :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le hcost.2.2.2.2.2.2.2.1)
    (abs_nonneg _)
/-- Nonnegativity of `branchOverloadPenalty`. -/
theorem branchOverloadPenalty_nonneg (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G)
    (j : Device) (t : Fin nTime) : 0 ≤ branchOverloadPenalty G d j t :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le hcost.2.2.2.2.2.2.1)
    (le_max_left 0 _)
/-- Nonnegativity of `ctgOverloadPenaltyPrinted`. -/
theorem ctgOverloadPenaltyPrinted_nonneg (hcost : IsNonnegCostParams G)
    (hdur : IsPositiveDurations G) (j : Device) (t : Fin nTime) (k : Contingency) :
    0 ≤ ctgOverloadPenaltyPrinted G d j t k :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le hcost.2.2.2.2.2.2.1)
    (le_max_left 0 _)
/-- Nonnegativity of `ctgOverloadPenalty`. -/
theorem ctgOverloadPenalty_nonneg (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G)
    (j : Device) (t : Fin nTime) (k : Contingency) : 0 ≤ ctgOverloadPenalty G d j t k :=
  mul_nonneg (mul_nonneg ((isPositiveDurations_iff G).mp hdur t).le hcost.2.2.2.2.2.2.1)
    (le_max_left 0 _)
/-- Nonnegativity of `ctgPeriodPenalty`. -/
theorem ctgPeriodPenalty_nonneg [Fintype Device] [DecidableEq Device]
    (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G)
    (t : Fin nTime) (k : Contingency) : 0 ≤ ctgPeriodPenalty G d t k :=
  Finset.sum_nonneg fun j _ ↦ ctgOverloadPenalty_nonneg hcost hdur j t k
/-- Nonnegativity of `ctgWorstPenalty`. -/
theorem ctgWorstPenalty_nonneg [Fintype Device] [DecidableEq Device] [Fintype Contingency]
    (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G) (t : Fin nTime) :
    0 ≤ ctgWorstPenalty G d t := by
  rw [ctgWorstPenalty_def]; split_ifs with hK
  · obtain ⟨k, hk⟩ := hK; exact (ctgPeriodPenalty_nonneg hcost hdur t k).trans (Finset.le_sup' _ hk)
  · exact le_rfl
/-- Nonnegativity of `ctgAvgPenalty`. -/
theorem ctgAvgPenalty_nonneg [Fintype Device] [DecidableEq Device] [Fintype Contingency]
    (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G) (t : Fin nTime) :
    0 ≤ ctgAvgPenalty G d t := by
  rw [ctgAvgPenalty_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ ctgPeriodPenalty_nonneg hcost hdur t k)
/-- Nonnegativity of `totalWorstCtgPenalty`. -/
theorem totalWorstCtgPenalty_nonneg [Fintype Device] [DecidableEq Device] [Fintype Contingency]
    (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G) :
    0 ≤ totalWorstCtgPenalty G d :=
  Finset.sum_nonneg fun t _ ↦ ctgWorstPenalty_nonneg hcost hdur t
/-- Nonnegativity of `totalAvgCtgPenalty`. -/
theorem totalAvgCtgPenalty_nonneg [Fintype Device] [DecidableEq Device] [Fintype Contingency]
    (hcost : IsNonnegCostParams G) (hdur : IsPositiveDurations G) :
    0 ≤ totalAvgCtgPenalty G d :=
  Finset.sum_nonneg fun t _ ↦ ctgAvgPenalty_nonneg hcost hdur t
/-- In every interval `t`, `ctgAvgPenalty G d t ≤ ctgWorstPenalty G d t`. -/
theorem ctgAvgPenalty_le_ctgWorstPenalty [Fintype Device] [DecidableEq Device]
    [Fintype Contingency] (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (t : Fin nTime) :
    ctgAvgPenalty G d t ≤ ctgWorstPenalty G d t := by
  rw [ctgAvgPenalty_def, ctgWorstPenalty_def]
  by_cases hK : (Finset.univ : Finset Contingency).Nonempty
  · have hpos : (0 : ℝ) < (Fintype.card Contingency : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos hK
    simp only [hK, ↓reduceDIte, hpos.ne', ↓reduceIte]
    have hsum : ∑ k : Contingency, ctgPeriodPenalty G d t k ≤ (Fintype.card Contingency : ℝ) *
        Finset.univ.sup' hK (fun k ↦ ctgPeriodPenalty G d t k) := by
      calc ∑ k : Contingency, ctgPeriodPenalty G d t k
        _ ≤ ∑ _k : Contingency, Finset.univ.sup' hK (fun k ↦ ctgPeriodPenalty G d t k) :=
            Finset.sum_le_sum fun k _ ↦
              Finset.le_sup' (fun k ↦ ctgPeriodPenalty G d t k) (Finset.mem_univ k)
        _ = (Fintype.card Contingency : ℝ) *
              Finset.univ.sup' hK (fun k ↦ ctgPeriodPenalty G d t k) := by simp
    calc (Fintype.card Contingency : ℝ)⁻¹ * ∑ k : Contingency, ctgPeriodPenalty G d t k
      _ ≤ (Fintype.card Contingency : ℝ)⁻¹ * ((Fintype.card Contingency : ℝ) *
            Finset.univ.sup' hK (fun k ↦ ctgPeriodPenalty G d t k)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = Finset.univ.sup' hK (fun k ↦ ctgPeriodPenalty G d t k) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · have hcard0 : (Fintype.card Contingency : ℝ) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hK
      simp [Fintype.card_eq_zero]
    simp only [hK, ↓reduceDIte, hcard0, ↓reduceIte, le_rfl]
end Nonnegativity

section CanonicalCostAlgebra
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
/-- Startup cost equals `G.suCost j` times the canonical startup indicator cast to `ℝ`. -/
theorem startupCostTerm_eq_canonicalSu
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (j : Device) (t : Fin nTime) :
    startupCostTerm G d j t =
      G.suCost j * (canonicalSu (d.u j t) (prevOrInit (d.u j) (G.initStatus j) t) : ℝ) := by
  rw [startupCostTerm_def, canonicalSu_def]; push_cast; rfl
/-- Shutdown cost equals `G.sdCost j` times the canonical shutdown indicator cast to `ℝ`. -/
theorem shutdownCostTerm_eq_canonicalSd
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (j : Device) (t : Fin nTime) :
    shutdownCostTerm G d j t =
      G.sdCost j * (canonicalSd (d.u j t) (prevOrInit (d.u j) (G.initStatus j) t) : ℝ) := by
  rw [shutdownCostTerm_def, canonicalSd_def]; push_cast; rfl
/-- AC branch switching cost equals `G.duration t * G.swCost` times the sum of canonical startup
and shutdown indicators. -/
theorem switchingCost_eq_sum_canonical
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (j : Device) (t : Fin nTime) :
    switchingCost G d j t = G.duration t * G.swCost *
      ((canonicalSu (d.u j t) (prevOrInit (d.u j) (G.initStatus j) t) : ℝ) +
        (canonicalSd (d.u j t) (prevOrInit (d.u j) (G.initStatus j) t) : ℝ)) := by
  rw [switchingCost_def]
  have hcast : |(d.u j t : ℝ) - ((prevOrInit (d.u j) (G.initStatus j) t : ℤ) : ℝ)| =
      ((|d.u j t - prevOrInit (d.u j) (G.initStatus j) t| : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_sub]
  rw [hcast, abs_sub_eq_canonicalSu_add_canonicalSd, Int.cast_add]
/-- Exact algebraic discrepancy between `timeBaseObjPrinted` and `timeBaseObj`. -/
theorem timeBaseObjPrinted_sub_timeBaseObj
    [Fintype Bus] [Fintype Device] [DecidableEq Device] [Fintype Zone]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (t : Fin nTime) :
    timeBaseObjPrinted G d t - timeBaseObj G d t =
      ∑ j ∈ G.prDevs ∪ G.csDevs, (shutdownCostTerm G d j t - startupCostTerm G d j t) := by
  have hcancel : ∀ a b c₁ c₂ d₀ e f : ℝ, (a - b - c₁ - d₀ - e - f) - (a - b - c₂ - d₀ - e - f) =
      c₂ - c₁ := fun _ _ _ _ _ _ _ ↦ by ring
  rw [timeBaseObjPrinted_def, timeBaseObj_def, hcancel, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
end CanonicalCostAlgebra

section ObjectiveGaugeInvariance
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Bus] [Fintype Device] [DecidableEq Device] [Fintype Contingency] [Fintype Zone]
/-- Total market surplus objective `marketSurplusObj` is invariant under `shiftBaseAngles`. -/
theorem marketSurplusObj_shiftBaseAngles
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (α : Fin nTime → ℝ) :
    marketSurplusObj G (shiftBaseAngles d α) = marketSurplusObj G d := by
  simp only [marketSurplusObj_def, baseCaseObj_def, timeBaseObj_def, totalWorstCtgPenalty_def,
    totalAvgCtgPenalty_def, ctgWorstPenalty_def, ctgAvgPenalty_def, ctgPeriodPenalty_def,
    energyTerm_def, reserveTerm_def, startupCostTerm_def, shutdownCostTerm_def, noLoadCostTerm_def,
    pImbalancePenalty_def, qImbalancePenalty_def, zonalReservePenalty_def, multiEnergyPenalty_def,
    switchingCost_def, branchOverloadPenalty_def, ctgOverloadPenalty_def, shiftBaseAngles_pDev,
    shiftBaseAngles_pRsv, shiftBaseAngles_u, shiftBaseAngles_pBus, shiftBaseAngles_qBus,
    shiftBaseAngles_pRsvShort, shiftBaseAngles_sFr, shiftBaseAngles_sTo, shiftBaseAngles_pCtg,
    shiftBaseAngles_qFr, shiftBaseAngles_qTo]
/-- Total market surplus objective `marketSurplusObj` is invariant under `shiftCtgAngles`. -/
theorem marketSurplusObj_shiftCtgAngles
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) (β : Fin nTime → Contingency → ℝ) :
    marketSurplusObj G (shiftCtgAngles d β) = marketSurplusObj G d := by
  simp only [marketSurplusObj_def, baseCaseObj_def, timeBaseObj_def, totalWorstCtgPenalty_def,
    totalAvgCtgPenalty_def, ctgWorstPenalty_def, ctgAvgPenalty_def, ctgPeriodPenalty_def,
    energyTerm_def, reserveTerm_def, startupCostTerm_def, shutdownCostTerm_def, noLoadCostTerm_def,
    pImbalancePenalty_def, qImbalancePenalty_def, zonalReservePenalty_def, multiEnergyPenalty_def,
    switchingCost_def, branchOverloadPenalty_def, ctgOverloadPenalty_def, shiftCtgAngles_pDev,
    shiftCtgAngles_pRsv, shiftCtgAngles_u, shiftCtgAngles_pBus, shiftCtgAngles_qBus,
    shiftCtgAngles_pRsvShort, shiftCtgAngles_sFr, shiftCtgAngles_sTo, shiftCtgAngles_pCtg,
    shiftCtgAngles_qFr, shiftCtgAngles_qTo]
end ObjectiveGaugeInvariance

end ObjectiveProperties

/-! ### Section 8.1 Feasibility Hierarchy -/

section FeasibilityHierarchy

section Predicates
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
variable (d : GridDecision Bus Device Contingency Zone nTime)
/-- Consistency of `d.pRsvReq` and `d.pRsvShort` with `computedRsvReq` and `computedRsvShort`. -/
def IsZonalReserveConsistent : Prop := ∀ n : Zone, ∀ t : Fin nTime,
  d.pRsvReq n t = computedRsvReq G d n t ∧ d.pRsvShort n t = computedRsvShort G d n t
lemma isZonalReserveConsistent_def : IsZonalReserveConsistent G d = (∀ n : Zone, ∀ t : Fin nTime,
    d.pRsvReq n t = computedRsvReq G d n t ∧ d.pRsvShort n t = computedRsvShort G d n t) := rfl
@[simp, grind =] theorem isZonalReserveConsistent_iff : IsZonalReserveConsistent G d ↔
    ∀ n : Zone, ∀ t : Fin nTime,
      d.pRsvReq n t = computedRsvReq G d n t ∧ d.pRsvShort n t = computedRsvShort G d n t := Iff.rfl
/-- Domain bounds ensuring each dispatch `d.pDev j t` lies in `[energyDomMin, energyDomMax]`. -/
def IsEnergyDomainFeasible : Prop := ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
  G.energyDomMin j t ≤ d.pDev j t ∧ d.pDev j t ≤ G.energyDomMax j t
lemma isEnergyDomainFeasible_def : IsEnergyDomainFeasible G d =
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      G.energyDomMin j t ≤ d.pDev j t ∧ d.pDev j t ≤ G.energyDomMax j t) := rfl
@[simp, grind =] theorem isEnergyDomainFeasible_iff : IsEnergyDomainFeasible G d ↔
    ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      G.energyDomMin j t ≤ d.pDev j t ∧ d.pDev j t ≤ G.energyDomMax j t := Iff.rfl
variable [DecidableEq Bus]
/-- Evaluation feasibility (hard constraints): coordinate laws, AC power flow and nodal balance,
discrete bounds and transitions, multi-interval scheduling, device bounds, repaired ramping,
spinning reserves, post-contingency DC security, network connectivity, zonal reserve consistency,
and energy cost-function domain bounds. -/
def IsEvaluationFeasible : Prop :=
  IsCoordinateFeasible G d ∧ IsPowerFlowFeasible G d ∧ IsDiscreteFeasible G d ∧
    IsScheduleFeasible G d ∧ IsDeviceBoundFeasible G d ∧ IsRampFeasible G d ∧
    IsReserveFeasible G d ∧ IsPostContingencyFeasible G d ∧ IsConnectedFeasible G d ∧
    IsZonalReserveConsistent G d ∧ IsEnergyDomainFeasible G d
lemma isEvaluationFeasible_def : IsEvaluationFeasible G d =
    (IsCoordinateFeasible G d ∧ IsPowerFlowFeasible G d ∧ IsDiscreteFeasible G d ∧
      IsScheduleFeasible G d ∧ IsDeviceBoundFeasible G d ∧ IsRampFeasible G d ∧
      IsReserveFeasible G d ∧ IsPostContingencyFeasible G d ∧ IsConnectedFeasible G d ∧
      IsZonalReserveConsistent G d ∧ IsEnergyDomainFeasible G d) := rfl
theorem isEvaluationFeasible_iff : IsEvaluationFeasible G d ↔
    IsCoordinateFeasible G d ∧ IsPowerFlowFeasible G d ∧ IsDiscreteFeasible G d ∧
      IsScheduleFeasible G d ∧ IsDeviceBoundFeasible G d ∧ IsRampFeasible G d ∧
      IsReserveFeasible G d ∧ IsPostContingencyFeasible G d ∧ IsConnectedFeasible G d ∧
      IsZonalReserveConsistent G d ∧ IsEnergyDomainFeasible G d := Iff.rfl
/-- Physical feasibility: evaluation feasibility plus zero real and reactive bus imbalances. -/
def IsPhysicallyFeasible : Prop :=
  IsEvaluationFeasible G d ∧ ∀ i : Bus, ∀ t : Fin nTime, d.pBus i t = 0 ∧ d.qBus i t = 0
lemma isPhysicallyFeasible_def : IsPhysicallyFeasible G d = (IsEvaluationFeasible G d ∧
    ∀ i : Bus, ∀ t : Fin nTime, d.pBus i t = 0 ∧ d.qBus i t = 0) := rfl
theorem isPhysicallyFeasible_iff : IsPhysicallyFeasible G d ↔ IsEvaluationFeasible G d ∧
    ∀ i : Bus, ∀ t : Fin nTime, d.pBus i t = 0 ∧ d.qBus i t = 0 := Iff.rfl
/-- Engineering feasibility: physical feasibility together with base-case and post-contingency AC
branch thermal limits, zero zonal reserve shortages, and multi-interval total energy limits. -/
def IsEngineeringFeasible : Prop :=
  IsPhysicallyFeasible G d ∧
    (∀ j ∈ G.acDevs, ∀ t : Fin nTime, ‖d.sFr j t‖ ≤ G.sMax j ∧ ‖d.sTo j t‖ ≤ G.sMax j) ∧
    (∀ j ∈ G.acDevs, ∀ k : Contingency, ∀ t : Fin nTime, j ∈ G.inServiceDevs k →
      Real.sqrt (d.pCtg j t k ^ 2 + (max |d.qFr j t| |d.qTo j t|) ^ 2) ≤ G.sMaxCtg j) ∧
    (∀ n : Zone, ∀ t : Fin nTime, d.pRsvShort n t = 0) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.enConstraints j,
      G.enConst j e + ∑ t : Fin nTime, G.enCoeff j e t * d.pDev j t ≤ 0)
lemma isEngineeringFeasible_def : IsEngineeringFeasible G d = (IsPhysicallyFeasible G d ∧
    (∀ j ∈ G.acDevs, ∀ t : Fin nTime, ‖d.sFr j t‖ ≤ G.sMax j ∧ ‖d.sTo j t‖ ≤ G.sMax j) ∧
    (∀ j ∈ G.acDevs, ∀ k : Contingency, ∀ t : Fin nTime, j ∈ G.inServiceDevs k →
      Real.sqrt (d.pCtg j t k ^ 2 + (max |d.qFr j t| |d.qTo j t|) ^ 2) ≤ G.sMaxCtg j) ∧
    (∀ n : Zone, ∀ t : Fin nTime, d.pRsvShort n t = 0) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.enConstraints j,
      G.enConst j e + ∑ t : Fin nTime, G.enCoeff j e t * d.pDev j t ≤ 0)) := rfl
theorem isEngineeringFeasible_iff : IsEngineeringFeasible G d ↔ IsPhysicallyFeasible G d ∧
    (∀ j ∈ G.acDevs, ∀ t : Fin nTime, ‖d.sFr j t‖ ≤ G.sMax j ∧ ‖d.sTo j t‖ ≤ G.sMax j) ∧
    (∀ j ∈ G.acDevs, ∀ k : Contingency, ∀ t : Fin nTime, j ∈ G.inServiceDevs k →
      Real.sqrt (d.pCtg j t k ^ 2 + (max |d.qFr j t| |d.qTo j t|) ^ 2) ≤ G.sMaxCtg j) ∧
    (∀ n : Zone, ∀ t : Fin nTime, d.pRsvShort n t = 0) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.enConstraints j,
      G.enConst j e + ∑ t : Fin nTime, G.enCoeff j e t * d.pDev j t ≤ 0) := Iff.rfl
end Predicates

section ShiftNeg
variable {Bus Device Contingency Zone : Type*} {nTime : ℕ}
private lemma shiftBaseAngles_neg
    (d : GridDecision Bus Device Contingency Zone nTime) (α : Fin nTime → ℝ) :
    shiftBaseAngles (shiftBaseAngles d α) (-α) = d := by
  apply GridDecision.ext
  all_goals first
    | rfl | (funext i t; simp only [shiftBaseAngles_θ, Pi.neg_apply]; ring)
    | (funext i t; simp only [shiftBaseAngles_w, Pi.neg_apply]; rw [← mul_assoc, polarComplex_mul,
        one_mul, neg_add_cancel, polarComplex_zero_angle, Complex.ofReal_one, one_mul])
private lemma shiftCtgAngles_neg
    (d : GridDecision Bus Device Contingency Zone nTime) (β : Fin nTime → Contingency → ℝ) :
    shiftCtgAngles (shiftCtgAngles d β) (-β) = d := by
  apply GridDecision.ext
  all_goals first | rfl | (funext i t k; simp only [shiftCtgAngles_thetaCtg, Pi.neg_apply]; ring)
end ShiftNeg

section ProjectionsAndGauge
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
/-- Every engineering-feasible decision is physically feasible. -/
theorem IsEngineeringFeasible.to_isPhysicallyFeasible
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (heng : IsEngineeringFeasible G d) : IsPhysicallyFeasible G d := heng.1
/-- Every physically feasible decision is evaluation feasible. -/
theorem IsPhysicallyFeasible.to_isEvaluationFeasible
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hphys : IsPhysicallyFeasible G d) : IsEvaluationFeasible G d := hphys.1
/-- Every engineering-feasible decision is evaluation feasible. -/
theorem IsEngineeringFeasible.to_isEvaluationFeasible
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (heng : IsEngineeringFeasible G d) : IsEvaluationFeasible G d :=
  heng.to_isPhysicallyFeasible.to_isEvaluationFeasible
/-- Evaluation feasibility `IsEvaluationFeasible` is invariant under `shiftBaseAngles`. -/
theorem isEvaluationFeasible_shiftBaseAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ) :
    IsEvaluationFeasible G (shiftBaseAngles d α) ↔ IsEvaluationFeasible G d := by
  have himp : ∀ (d' : GridDecision Bus Device Contingency Zone nTime) (α' : Fin nTime → ℝ),
      IsEvaluationFeasible G d' → IsEvaluationFeasible G (shiftBaseAngles d' α') := by
    intro d' α' h; rw [isEvaluationFeasible_iff] at h ⊢
    rcases h with ⟨hcoord, hpf, hdisc, hsched, hbnd, hramp, hrsv, hctg, hconn, hzrc, hedom⟩
    refine ⟨isCoordinateFeasible_shiftBaseAngles α' hcoord,
      isPowerFlowFeasible_shiftBaseAngles α' hcoord hpf,
      isDiscreteFeasible_shiftBaseAngles α' hdisc, isScheduleFeasible_shiftBaseAngles α' hsched,
      isDeviceBoundFeasible_shiftBaseAngles α' hbnd, isRampFeasible_shiftBaseAngles α' hramp,
      isReserveFeasible_shiftBaseAngles α' hrsv,
      (isPostContingencyFeasible_shiftBaseAngles α').mpr hctg,
      (isConnectedFeasible_shiftBaseAngles α').mpr hconn, ?_, ?_⟩
    · simpa only [isZonalReserveConsistent_iff, computedRsvReq_def, computedRsvShort_def,
        shiftBaseAngles_pRsvReq, shiftBaseAngles_pRsvShort, shiftBaseAngles_pDev,
        shiftBaseAngles_pRsv] using hzrc
    · simpa only [isEnergyDomainFeasible_iff, shiftBaseAngles_pDev] using hedom
  refine ⟨fun h ↦ ?_, himp d α⟩
  have hback := himp (shiftBaseAngles d α) (-α) h; rwa [shiftBaseAngles_neg] at hback
/-- Physical feasibility `IsPhysicallyFeasible` is invariant under `shiftBaseAngles`. -/
theorem isPhysicallyFeasible_shiftBaseAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ) :
    IsPhysicallyFeasible G (shiftBaseAngles d α) ↔ IsPhysicallyFeasible G d := by
  simp only [isPhysicallyFeasible_iff, isEvaluationFeasible_shiftBaseAngles,
    shiftBaseAngles_pBus, shiftBaseAngles_qBus]
/-- Engineering feasibility `IsEngineeringFeasible` is invariant under `shiftBaseAngles`. -/
theorem isEngineeringFeasible_shiftBaseAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (α : Fin nTime → ℝ) :
    IsEngineeringFeasible G (shiftBaseAngles d α) ↔ IsEngineeringFeasible G d := by
  simp only [isEngineeringFeasible_iff, isPhysicallyFeasible_shiftBaseAngles,
    shiftBaseAngles_sFr, shiftBaseAngles_sTo, shiftBaseAngles_pCtg, shiftBaseAngles_qFr,
    shiftBaseAngles_qTo, shiftBaseAngles_pRsvShort, shiftBaseAngles_pDev]
/-- Evaluation feasibility `IsEvaluationFeasible` is invariant under `shiftCtgAngles`. -/
theorem isEvaluationFeasible_shiftCtgAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (β : Fin nTime → Contingency → ℝ) :
    IsEvaluationFeasible G (shiftCtgAngles d β) ↔ IsEvaluationFeasible G d := by
  have himp : ∀ (d' : GridDecision Bus Device Contingency Zone nTime)
      (β' : Fin nTime → Contingency → ℝ),
      IsEvaluationFeasible G d' → IsEvaluationFeasible G (shiftCtgAngles d' β') := by
    intro d' β' h; rw [isEvaluationFeasible_iff] at h ⊢
    rcases h with ⟨hcoord, hpf, hdisc, hsched, hbnd, hramp, hrsv, hctg, hconn, hzrc, hedom⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, isPostContingencyFeasible_shiftCtgAngles hctg β',
      (isConnectedFeasible_shiftCtgAngles β').mpr hconn, ?_, ?_⟩
    · simpa only [isCoordinateFeasible_iff, shiftCtgAngles_w, shiftCtgAngles_v, shiftCtgAngles_θ,
        shiftCtgAngles_sBus, shiftCtgAngles_pBus, shiftCtgAngles_qBus, shiftCtgAngles_sDev,
        shiftCtgAngles_pDev, shiftCtgAngles_qDev, shiftCtgAngles_sFr, shiftCtgAngles_pFr,
        shiftCtgAngles_qFr, shiftCtgAngles_sTo, shiftCtgAngles_pTo, shiftCtgAngles_qTo,
        shiftCtgAngles_nu, shiftCtgAngles_tau, shiftCtgAngles_phi] using hcoord
    · simpa only [isPowerFlowFeasible_iff, shiftCtgAngles_sDev, shiftCtgAngles_u, shiftCtgAngles_v,
        shiftCtgAngles_tau, shiftCtgAngles_sFr, shiftCtgAngles_w, shiftCtgAngles_nu,
        shiftCtgAngles_sTo, shiftCtgAngles_sBus] using hpf
    · simpa only [isDiscreteFeasible_iff, shiftCtgAngles_u, shiftCtgAngles_uSu, shiftCtgAngles_uSd,
        shiftCtgAngles_tau, shiftCtgAngles_phi, shiftCtgAngles_pFr, shiftCtgAngles_pTo,
        shiftCtgAngles_qFr, shiftCtgAngles_qTo, shiftCtgAngles_v] using hdisc
    · simpa only [isScheduleFeasible_iff, shiftCtgAngles_uSu, shiftCtgAngles_uSd] using hsched
    · simpa only [isDeviceBoundFeasible_iff, shiftCtgAngles_u, shiftCtgAngles_pDev,
        shiftCtgAngles_qDev] using hbnd
    · simpa only [isRampFeasible_iff, shiftCtgAngles_u, shiftCtgAngles_uSu, shiftCtgAngles_uSd,
        shiftCtgAngles_pDev] using hramp
    · simpa only [isReserveFeasible_iff, shiftCtgAngles_pRsv, shiftCtgAngles_u,
        shiftCtgAngles_pDev] using hrsv
    · simpa only [isZonalReserveConsistent_iff, computedRsvReq_def, computedRsvShort_def,
        shiftCtgAngles_pRsvReq, shiftCtgAngles_pRsvShort, shiftCtgAngles_pDev,
        shiftCtgAngles_pRsv] using hzrc
    · simpa only [isEnergyDomainFeasible_iff, shiftCtgAngles_pDev] using hedom
  refine ⟨fun h ↦ ?_, himp d β⟩
  have hback := himp (shiftCtgAngles d β) (-β) h; rwa [shiftCtgAngles_neg] at hback
/-- Physical feasibility `IsPhysicallyFeasible` is invariant under `shiftCtgAngles`. -/
theorem isPhysicallyFeasible_shiftCtgAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (β : Fin nTime → Contingency → ℝ) :
    IsPhysicallyFeasible G (shiftCtgAngles d β) ↔ IsPhysicallyFeasible G d := by
  simp only [isPhysicallyFeasible_iff, isEvaluationFeasible_shiftCtgAngles, shiftCtgAngles_pBus,
    shiftCtgAngles_qBus]
/-- Engineering feasibility `IsEngineeringFeasible` is invariant under `shiftCtgAngles`. -/
theorem isEngineeringFeasible_shiftCtgAngles
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (β : Fin nTime → Contingency → ℝ) :
    IsEngineeringFeasible G (shiftCtgAngles d β) ↔ IsEngineeringFeasible G d := by
  simp only [isEngineeringFeasible_iff, isPhysicallyFeasible_shiftCtgAngles, shiftCtgAngles_sFr,
    shiftCtgAngles_sTo, shiftCtgAngles_pCtg, shiftCtgAngles_qFr, shiftCtgAngles_qTo,
    shiftCtgAngles_pRsvShort, shiftCtgAngles_pDev]
end ProjectionsAndGauge

section PenaltyVanishing
variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
/-- Under `IsPhysicallyFeasible`, all real and reactive bus imbalance penalties vanish. -/
theorem IsPhysicallyFeasible.imbalance_penalties_zero
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (hphys : IsPhysicallyFeasible G d) :
    ∀ i : Bus, ∀ t : Fin nTime, pImbalancePenalty G d i t = 0 ∧ qImbalancePenalty G d i t = 0 := by
  intro i t; obtain ⟨hp, hq⟩ := hphys.2 i t
  simp [pImbalancePenalty_def, qImbalancePenalty_def, hp, hq]
/-- Under `IsEngineeringFeasible`, every soft-constraint violation penalty vanishes, both
contingency aggregates vanish, and `marketSurplusObj G d = baseCaseObj G d`. -/
theorem IsEngineeringFeasible.all_penalties_zero [Fintype Bus] [Fintype Contingency] [Fintype Zone]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (heng : IsEngineeringFeasible G d) :
    (∀ i : Bus, ∀ t : Fin nTime,
      pImbalancePenalty G d i t = 0 ∧ qImbalancePenalty G d i t = 0) ∧
    (∀ j ∈ G.acDevs, ∀ t : Fin nTime, branchOverloadPenalty G d j t = 0) ∧
    (∀ j ∈ G.acDevs, ∀ k : Contingency, ∀ t : Fin nTime, j ∈ G.inServiceDevs k →
      ctgOverloadPenalty G d j t k = 0) ∧
    (∀ n : Zone, ∀ t : Fin nTime, zonalReservePenalty G d n t = 0) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.enConstraints j, multiEnergyPenalty G d j e = 0) ∧
    totalWorstCtgPenalty G d = 0 ∧ totalAvgCtgPenalty G d = 0 ∧
    marketSurplusObj G d = baseCaseObj G d := by
  obtain ⟨hphys, hbr, hctg, hrsv, hen⟩ := heng
  have hbr0 : ∀ j ∈ G.acDevs, ∀ t : Fin nTime, branchOverloadPenalty G d j t = 0 := fun j hj t ↦ by
    rw [branchOverloadPenalty_def,
      max_eq_left (sub_nonpos.mpr (max_le (hbr j hj t).1 (hbr j hj t).2)), mul_zero]
  have hctg0 : ∀ j ∈ G.acDevs, ∀ k : Contingency, ∀ t : Fin nTime,
      j ∈ G.inServiceDevs k → ctgOverloadPenalty G d j t k = 0 := fun j hj k t hs ↦ by
    rw [ctgOverloadPenalty_def, max_eq_left (sub_nonpos.mpr (hctg j hj k t hs)), mul_zero]
  have hrsv0 : ∀ n : Zone, ∀ t : Fin nTime, zonalReservePenalty G d n t = 0 := fun n t ↦ by
    rw [zonalReservePenalty_def, hrsv n t, mul_zero]
  have hen0 : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.enConstraints j,
      multiEnergyPenalty G d j e = 0 := fun j hj e he ↦ by
    rw [multiEnergyPenalty_def, max_eq_left (hen j hj e he), mul_zero]
  have hper0 : ∀ t : Fin nTime, ∀ k : Contingency, ctgPeriodPenalty G d t k = 0 := fun t k ↦
    Finset.sum_eq_zero fun j hj ↦ hctg0 j (Finset.mem_inter.mp hj).1 k t (Finset.mem_inter.mp hj).2
  have hworst : totalWorstCtgPenalty G d = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_; rw [ctgWorstPenalty_def]; split_ifs with hK
    · exact le_antisymm (Finset.sup'_le hK _ fun k _ ↦ (hper0 t k).le)
        (by obtain ⟨k, hk⟩ := hK; exact (hper0 t k).symm.le.trans (Finset.le_sup' _ hk))
    · rfl
  have havg : totalAvgCtgPenalty G d = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_; rw [ctgAvgPenalty_def]; split_ifs
    · rfl
    · simp [hper0]
  exact ⟨hphys.imbalance_penalties_zero, hbr0, hctg0, hrsv0, hen0, hworst, havg,
    by rw [marketSurplusObj_def, hworst, havg, sub_zero, sub_zero]⟩
/-- Under evaluation feasibility, positive durations, and strictly positive penalty coefficients,
engineering feasibility holds if and only if every soft-constraint violation penalty vanishes. -/
theorem isEngineeringFeasible_iff_penalties_zero
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime} (heval : IsEvaluationFeasible G d)
    (hdur : IsPositiveDurations G) (hpos : IsPosPenaltyParams G) :
    IsEngineeringFeasible G d ↔
      (∀ i : Bus, ∀ t : Fin nTime,
        pImbalancePenalty G d i t = 0 ∧ qImbalancePenalty G d i t = 0) ∧
      (∀ j ∈ G.acDevs, ∀ t : Fin nTime, branchOverloadPenalty G d j t = 0) ∧
      (∀ j ∈ G.acDevs, ∀ k : Contingency, ∀ t : Fin nTime, j ∈ G.inServiceDevs k →
        ctgOverloadPenalty G d j t k = 0) ∧
      (∀ n : Zone, ∀ t : Fin nTime, zonalReservePenalty G d n t = 0) ∧
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.enConstraints j, multiEnergyPenalty G d j e = 0) := by
  obtain ⟨hpP, hqP, hsP, henP, hzP⟩ := hpos
  have hd_pos : ∀ t : Fin nTime, 0 < G.duration t := (isPositiveDurations_iff G).mp hdur
  rw [isEngineeringFeasible_iff, isPhysicallyFeasible_iff]; constructor
  · rintro ⟨⟨-, himb⟩, hbr, hctg, hrsv, hen⟩
    refine ⟨fun i t ↦ by simp [pImbalancePenalty_def, qImbalancePenalty_def, himb i t],
      fun j hj t ↦ by rw [branchOverloadPenalty_def, max_eq_left
        (sub_nonpos.mpr (max_le (hbr j hj t).1 (hbr j hj t).2)), mul_zero],
      fun j hj k t hserv ↦ by rw [ctgOverloadPenalty_def,
        max_eq_left (sub_nonpos.mpr (hctg j hj k t hserv)), mul_zero],
      fun n t ↦ by rw [zonalReservePenalty_def, hrsv n t, mul_zero],
      fun j hj e he ↦ by rw [multiEnergyPenalty_def, max_eq_left (hen j hj e he), mul_zero]⟩
  · rintro ⟨himb, hbr, hctg, hrsv, hen⟩
    refine ⟨⟨heval, fun i t ↦ ⟨abs_eq_zero.mp ((mul_eq_zero.mp (himb i t).1).resolve_left
        (mul_pos (hd_pos t) hpP).ne'), abs_eq_zero.mp ((mul_eq_zero.mp (himb i t).2).resolve_left
        (mul_pos (hd_pos t) hqP).ne')⟩⟩,
      fun j hj t ↦ ?_, fun j hj k t hserv ↦ sub_nonpos.mp (max_eq_left_iff.mp
        ((mul_eq_zero.mp (hctg j hj k t hserv)).resolve_left (mul_pos (hd_pos t) hsP).ne')),
      fun n t ↦ (mul_eq_zero.mp (hrsv n t)).resolve_left (mul_pos (hd_pos t) (hzP n)).ne',
      fun j hj e he ↦ max_eq_left_iff.mp ((mul_eq_zero.mp (hen j hj e he)).resolve_left henP.ne')⟩
    have hle := sub_nonpos.mp (max_eq_left_iff.mp
      ((mul_eq_zero.mp (hbr j hj t)).resolve_left (mul_pos (hd_pos t) hsP).ne'))
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
end PenaltyVanishing

end FeasibilityHierarchy

/-! ### Section 8.1 Ensemble Solver and Scoring -/

section EnsembleScoring

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Bus] [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
variable [Fintype Contingency] [Fintype Zone]
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- Solver score awarding `max 0 (marketSurplusObj G sol)` when evaluation-feasible, else `0`. -/
noncomputable def solverScore (sol : GridDecision Bus Device Contingency Zone nTime) : ℝ :=
  @ite ℝ (IsEvaluationFeasible G sol) (Classical.propDecidable _) (max 0 (marketSurplusObj G sol)) 0
lemma solverScore_def (sol : GridDecision Bus Device Contingency Zone nTime) :
    solverScore G sol = @ite ℝ (IsEvaluationFeasible G sol) (Classical.propDecidable _)
      (max 0 (marketSurplusObj G sol)) 0 := rfl
/-- Evaluation of `solverScore` on an evaluation-feasible solution. -/
theorem solverScore_of_feasible {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {sol : GridDecision Bus Device Contingency Zone nTime} (hfeas : IsEvaluationFeasible G sol) :
    solverScore G sol = max 0 (marketSurplusObj G sol) := by
  classical
  rw [solverScore_def]; split_ifs; rfl
/-- Evaluation of `solverScore` on an evaluation-infeasible solution. -/
theorem solverScore_of_infeasible {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {sol : GridDecision Bus Device Contingency Zone nTime}
    (hinfeas : ¬ IsEvaluationFeasible G sol) : solverScore G sol = 0 := by
  classical
  rw [solverScore_def]; split_ifs; rfl
/-- Every solver evaluation score is nonnegative. -/
theorem solverScore_nonneg (sol : GridDecision Bus Device Contingency Zone nTime) :
    0 ≤ solverScore G sol := by
  classical
  rw [solverScore_def]; split_ifs
  · exact le_max_left 0 _
  · exact le_rfl
/-- `solverScore` is invariant under `shiftBaseAngles`. -/
theorem solverScore_shiftBaseAngles (sol : GridDecision Bus Device Contingency Zone nTime)
    (α : Fin nTime → ℝ) : solverScore G (shiftBaseAngles sol α) = solverScore G sol := by
  classical
  simp only [solverScore_def, isEvaluationFeasible_shiftBaseAngles,
    marketSurplusObj_shiftBaseAngles]
/-- `solverScore` is invariant under `shiftCtgAngles`. -/
theorem solverScore_shiftCtgAngles (sol : GridDecision Bus Device Contingency Zone nTime)
    (β : Fin nTime → Contingency → ℝ) :
    solverScore G (shiftCtgAngles sol β) = solverScore G sol := by
  classical
  simp only [solverScore_def, isEvaluationFeasible_shiftCtgAngles, marketSurplusObj_shiftCtgAngles]

section Ensemble
variable {S : Type*} [Fintype S]
/-- Ensemble objective value over `sols : S → GridDecision ...`: `Finset.sup'` of
`marketSurplusObj G (sols s)` over evaluation-feasible `s : S`, or `0` if none is feasible. -/
noncomputable def ensembleObj (sols : S → GridDecision Bus Device Contingency Zone nTime) : ℝ :=
  let F := @Finset.filter S (fun s ↦ IsEvaluationFeasible G (sols s))
    (Classical.decPred _) Finset.univ
  @dite ℝ F.Nonempty (Classical.propDecidable _)
    (fun h ↦ F.sup' h (fun s ↦ marketSurplusObj G (sols s))) (fun _ ↦ 0)
lemma ensembleObj_def (sols : S → GridDecision Bus Device Contingency Zone nTime) :
    ensembleObj G sols =
      let F := @Finset.filter S (fun s ↦ IsEvaluationFeasible G (sols s))
        (Classical.decPred _) Finset.univ
      @dite ℝ F.Nonempty (Classical.propDecidable _)
        (fun h ↦ F.sup' h (fun s ↦ marketSurplusObj G (sols s))) (fun _ ↦ 0) := rfl
/-- Ensemble solver score `max 0 (ensembleObj G sols)`. -/
noncomputable def ensembleScore
    (sols : S → GridDecision Bus Device Contingency Zone nTime) : ℝ :=
  max 0 (ensembleObj G sols)
lemma ensembleScore_def (sols : S → GridDecision Bus Device Contingency Zone nTime) :
    ensembleScore G sols = max 0 (ensembleObj G sols) := rfl
/-- Every evaluation-feasible solver's market surplus objective is bounded above by
`ensembleObj G sols`. -/
theorem marketSurplusObj_le_ensembleObj
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    (sols : S → GridDecision Bus Device Contingency Zone nTime)
    {s : S} (hs : IsEvaluationFeasible G (sols s)) :
    marketSurplusObj G (sols s) ≤ ensembleObj G sols := by
  classical
  rw [ensembleObj_def]
  have hs_mem : s ∈ @Finset.filter S (fun s' ↦ IsEvaluationFeasible G (sols s'))
      (Classical.decPred _) Finset.univ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
  have hne : (@Finset.filter S (fun s' ↦ IsEvaluationFeasible G (sols s'))
      (Classical.decPred _) Finset.univ).Nonempty := ⟨s, hs_mem⟩
  dsimp only; simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun s' ↦ marketSurplusObj G (sols s')) hs_mem
/-- Every individual solver's score is bounded above by `ensembleScore G sols`. -/
theorem solverScore_le_ensembleScore
    (sols : S → GridDecision Bus Device Contingency Zone nTime) (s : S) :
    solverScore G (sols s) ≤ ensembleScore G sols := by
  classical
  rw [ensembleScore_def]; by_cases hs : IsEvaluationFeasible G (sols s)
  · rw [solverScore_of_feasible hs]
    exact max_le_max_left 0 (marketSurplusObj_le_ensembleObj sols hs)
  · rw [solverScore_of_infeasible hs]; exact le_max_left 0 _
/-- Whenever at least one solver produces an evaluation-feasible solution, some evaluation-feasible
solver `s : S` attains both `ensembleObj G sols` and `ensembleScore G sols`. -/
theorem exists_ensembleSol_attains
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    (sols : S → GridDecision Bus Device Contingency Zone nTime)
    (hfeas : ∃ s : S, IsEvaluationFeasible G (sols s)) :
    ∃ s : S, IsEvaluationFeasible G (sols s) ∧
      marketSurplusObj G (sols s) = ensembleObj G sols ∧
      solverScore G (sols s) = ensembleScore G sols := by
  classical
  obtain ⟨s₀, hs₀⟩ := hfeas
  have hne : (@Finset.filter S (fun s' ↦ IsEvaluationFeasible G (sols s'))
      (Classical.decPred _) Finset.univ).Nonempty :=
    ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀⟩⟩
  obtain ⟨s, hs_mem, hsup⟩ :=
    (@Finset.filter S (fun s' ↦ IsEvaluationFeasible G (sols s'))
      (Classical.decPred _) Finset.univ).exists_mem_eq_sup' hne
      (fun s' ↦ marketSurplusObj G (sols s'))
  have hs_feas : IsEvaluationFeasible G (sols s) := (Finset.mem_filter.mp hs_mem).2
  have hobj : marketSurplusObj G (sols s) = ensembleObj G sols := by
    rw [ensembleObj_def]; dsimp only; simp only [hne, ↓reduceDIte, hsup]
  refine ⟨s, hs_feas, hobj, ?_⟩
  rw [solverScore_of_feasible hs_feas, ensembleScore_def, hobj]
end Ensemble

end EnsembleScoring

/-! ### Statement-Discrepancy Counterexamples (Errata 2 and 3) -/

section ErrataCounterexamples

private lemma fin2_connected (G : SimpleGraph (Fin 2)) (h01 : G.Adj 0 1) : G.Connected := by
  refine ⟨fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b
  exacts [.refl _, h01.reachable, h01.symm.reachable, .refl _]
private lemma fin3_path_connected (G : SimpleGraph (Fin 3)) (h01 : G.Adj 0 1)
    (h12 : G.Adj 1 2) : G.Connected := by
  refine ⟨fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b
  exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable, h01.symm.reachable, .refl _,
    h12.reachable, h12.symm.reachable.trans h01.symm.reachable, h12.symm.reachable, .refl _]

private noncomputable def mkWitnessGrid {nBus nDev nTime : ℕ}
    (kind : Fin nDev → DeviceKind) (bus fromB toB : Fin nDev → Fin nBus)
    (outage : Fin 1 → Fin nDev) :
    GridNetwork (Fin nBus) (Fin nDev) (Fin 1) (Fin 1) (Fin 1) nTime :=
  { deviceKind := kind, busOf := bus, fromBus := fromB, toBus := toB, outagedBranch := outage,
    inZoneDevs := fun _ ↦ Finset.univ, mustRun := fun _ ↦ ∅, forcedOutage := fun _ ↦ ∅,
    downtimeWindow := fun _ _ ↦ ∅, uptimeWindow := fun _ _ ↦ ∅, suConstraints := fun _ ↦ ∅,
    sdConstraints := fun _ ↦ ∅, enConstraints := fun _ ↦ ∅, suWindow := fun _ ↦ ∅,
    sdWindow := fun _ ↦ ∅, initStatus := fun _ ↦ 1, shuntMin := fun _ ↦ 0,
    shuntMax := fun _ ↦ 0, tauMin := fun _ ↦ 1, tauMax := fun _ ↦ 1, phiMin := fun _ ↦ 0,
    phiMax := fun _ ↦ 0, dcPMax := fun _ ↦ 50, dcQMinFr := fun _ ↦ -30,
    dcQMaxFr := fun _ ↦ 30, dcQMinTo := fun _ ↦ -30, dcQMaxTo := fun _ ↦ 30,
    vMin := fun _ ↦ 0.9, vMax := fun _ ↦ 1.1, suMax := fun _ _ ↦ 1, sdMax := fun _ _ ↦ 1,
    pMin := fun _ _ ↦ 0, pMax := fun _ _ ↦ 100, qMin := fun _ _ ↦ -30, qMax := fun _ _ ↦ 30,
    rsvMax := fun _ _ ↦ 10, initPower := fun _ ↦ 0, rampUp := fun _ ↦ 30,
    rampDown := fun _ ↦ 30, rampSu := fun _ ↦ 20, rampSd := fun _ ↦ 20, yShunt := fun _ ↦ 0,
    ySeries := fun _ ↦ (-20 : ℂ) * Complex.I, yFrom := fun _ ↦ 0, yTo := fun _ ↦ 0,
    bSeries := fun _ ↦ -20, slackFactor := uniformSlackFactor (Fin nBus), duration := fun _ ↦ 1,
    rsvCost := fun _ ↦ 1, suCost := fun _ ↦ 100, sdCost := fun _ ↦ 50, onCost := fun _ ↦ 2,
    pPenalty := 100, qPenalty := 100, sPenalty := 100, swCost := 10, enPenalty := 100,
    zoneRsvPenalty := fun _ ↦ 100, reserveFactor := fun _ ↦ 0.2, sMax := fun _ ↦ 100,
    sMaxCtg := fun _ ↦ 120, enConst := fun _ _ ↦ 0, enCoeff := fun _ _ _ ↦ 0,
    energyFn := fun _ _ p ↦ 20 * p, energyDomMin := fun _ _ ↦ 0, energyDomMax := fun _ _ ↦ 100 }

private def mkFlatDecision (nBus nDev nTime : ℕ) :
    GridDecision (Fin nBus) (Fin nDev) (Fin 1) (Fin 1) nTime :=
  { v := fun _ _ ↦ 1, θ := fun _ _ ↦ 0, w := fun _ _ ↦ 1, pBus := fun _ _ ↦ 0,
    qBus := fun _ _ ↦ 0, sBus := fun _ _ ↦ 0, pDev := fun _ _ ↦ 0, qDev := fun _ _ ↦ 0,
    sDev := fun _ _ ↦ 0, pFr := fun _ _ ↦ 0, qFr := fun _ _ ↦ 0, pTo := fun _ _ ↦ 0,
    qTo := fun _ _ ↦ 0, sFr := fun _ _ ↦ 0, sTo := fun _ _ ↦ 0, tau := fun _ _ ↦ 1,
    phi := fun _ _ ↦ 0, nu := fun _ _ ↦ 1, u := fun _ _ ↦ 1, uSu := fun _ _ ↦ 0,
    uSd := fun _ _ ↦ 0, pRsv := fun _ _ ↦ 0, pRsvReq := fun _ _ ↦ 0,
    pRsvShort := fun _ _ ↦ 0, thetaCtg := fun _ _ _ ↦ 0, pCtg := fun _ _ _ ↦ 0,
    pSlack := fun _ ↦ 0 }

private lemma witness_standing_costProps {nBus nDev nTime : ℕ}
    (G : GridNetwork (Fin nBus) (Fin nDev) (Fin 1) (Fin 1) (Fin 1) nTime)
    (hsl : G.slackFactor = uniformSlackFactor (Fin nBus)) (hdur : G.duration = fun _ ↦ 1)
    (hrsv : G.rsvCost = fun _ ↦ 1) (hsu : G.suCost = fun _ ↦ 100) (hsd : G.sdCost = fun _ ↦ 50)
    (hon : G.onCost = fun _ ↦ 2) (hp : G.pPenalty = 100) (hq : G.qPenalty = 100)
    (hs : G.sPenalty = 100) (hsw : G.swCost = 10) (hen : G.enPenalty = 100)
    (hz : G.zoneRsvPenalty = fun _ ↦ 100) :
    IsUniformSlack G ∧ IsPositiveDurations G ∧ IsNonnegCostParams G ∧ IsPosPenaltyParams G := by
  refine ⟨fun _ ↦ by rw [hsl], fun _ ↦ by rw [hdur]; norm_num, ?_, ?_⟩
  · rw [isNonnegCostParams_iff, hrsv, hsu, hsd, hon, hp, hq, hs, hsw, hen, hz]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num⟩
  · rw [isPosPenaltyParams_iff, hp, hq, hs, hen, hz]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num⟩

section Erratum2Witness
private def err2Kind : Fin 5 → DeviceKind | 0 => .producer | 1 => .consumer | _ => .acBranch
private def err2BusOf : Fin 5 → Fin 3 | 0 => 0 | 1 => 1 | _ => 0
private def err2FromBus : Fin 5 → Fin 3 | 2 => 0 | 3 => 1 | 4 => 0 | _ => 0
private def err2ToBus : Fin 5 → Fin 3 | 2 => 1 | 3 => 2 | 4 => 2 | _ => 1
private noncomputable def err2Grid : GridNetwork (Fin 3) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 2 :=
  { mkWitnessGrid err2Kind err2BusOf err2FromBus err2ToBus (fun _ ↦ 4) with
    mustRun := fun _ ↦ {0}, suConstraints := fun _ ↦ {0}, sdConstraints := fun _ ↦ {0},
    enConstraints := fun _ ↦ {0}, suWindow := fun _ ↦ Finset.univ,
    sdWindow := fun _ ↦ Finset.univ, initStatus := fun j ↦ if j = 4 then 0 else 1,
    pMin := fun _ _ ↦ 10, initPower := fun _ ↦ 20, enConst := fun _ _ ↦ -50,
    enCoeff := fun _ _ _ ↦ 1 }
private noncomputable def err2Decision : GridDecision (Fin 3) (Fin 5) (Fin 1) (Fin 1) 2 :=
  { mkFlatDecision 3 5 2 with
    θ := fun i t ↦ if i = 0 ∧ t = 0 then Real.pi / 2 else 0,
    w := fun i t ↦ if i = 0 ∧ t = 0 then Complex.I else 1,
    pDev := fun j t ↦ if (j = 0 ∨ j = 1) ∧ t = 0 then 20 else 0,
    qDev := fun j t ↦ if j = 0 ∧ t = 0 then 20 else if j = 1 ∧ t = 0 then -20 else 0,
    sDev := fun j t ↦ if j = 0 ∧ t = 0 then (20 : ℂ) + (20 : ℂ) * Complex.I
      else if j = 1 ∧ t = 0 then (20 : ℂ) - (20 : ℂ) * Complex.I else 0,
    pFr := fun j t ↦ if j = 2 ∧ t = 0 then 20 else 0,
    qFr := fun j t ↦ if j = 2 ∧ t = 0 then 20 else 0,
    pTo := fun j t ↦ if j = 2 ∧ t = 0 then -20 else 0,
    qTo := fun j t ↦ if j = 2 ∧ t = 0 then 20 else 0,
    sFr := fun j t ↦ if j = 2 ∧ t = 0 then (20 : ℂ) + (20 : ℂ) * Complex.I else 0,
    sTo := fun j t ↦ if j = 2 ∧ t = 0 then (-20 : ℂ) + (20 : ℂ) * Complex.I else 0,
    u := fun j t ↦ if j = 4 then 0 else if (j = 0 ∨ j = 1) ∧ t = 1 then 0 else 1,
    uSd := fun j t ↦ if (j = 0 ∨ j = 1) ∧ t = 1 then 1 else 0,
    pRsv := fun j t ↦ if (j = 0 ∨ j = 1) ∧ t = 0 then 5 else 0,
    pRsvReq := fun _ t ↦ if t = 0 then 4 else 0,
    thetaCtg := fun i t _ ↦ if i = 0 ∧ t = 0 then 1 else 0,
    pCtg := fun j t _ ↦ if j = 2 ∧ t = 0 then 20 else 0 }
private lemma err2Grid_sets : err2Grid.prDevs = {0} ∧ err2Grid.csDevs = {1} ∧
    err2Grid.shDevs = ∅ ∧ err2Grid.acDevs = {2, 3, 4} ∧ err2Grid.dcDevs = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext j; simp only [mem_prDevs, mem_csDevs, mem_shDevs, mem_acDevs, mem_dcDevs]
      fin_cases j <;> decide
private lemma err2Grid_incidences (i : Fin 3) :
    (err2Grid.busDevs i = match i with | 0 => {0} | 1 => {1} | 2 => ∅) ∧
    (err2Grid.fromBranches i = match i with | 0 => {2, 4} | 1 => {3} | 2 => ∅) ∧
    (err2Grid.toBranches i = match i with | 0 => ∅ | 1 => {2} | 2 => {3, 4}) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;>
    simp only [mem_busDevs, mem_fromBranches, mem_toBranches] <;> fin_cases i <;> fin_cases j <;>
    simp [err2Grid, mkWitnessGrid, err2Kind, err2BusOf, err2FromBus, err2ToBus]
private lemma err2_isEngineeringFeasible : IsEngineeringFeasible err2Grid err2Decision := by
  obtain ⟨hpr, hcs, hsh, hac, hdc⟩ := err2Grid_sets
  have hcoord : IsCoordinateFeasible err2Grid err2Decision := by
    rw [isCoordinateFeasible_iff]
    refine ⟨fun i t ↦ (by fin_cases t <;> fin_cases i <;>
        (apply Complex.ext <;> simp [err2Decision, mkFlatDecision])),
      fun i t ↦ (by fin_cases t <;> fin_cases i <;> simp [err2Decision, mkFlatDecision]),
      fun j hj t ↦ ?_, fun j hj t ↦ ?_,
      fun _ t ↦ (by fin_cases t <;> simp [err2Decision, mkFlatDecision])⟩
    · rw [mem_nonBranchDevs] at hj; fin_cases j <;> simp [err2Grid, mkWitnessGrid, err2Kind] at hj
      all_goals fin_cases t <;> apply Complex.ext <;> simp [err2Decision, mkFlatDecision]
    · rw [mem_branchDevs] at hj; fin_cases j <;> simp [err2Grid, mkWitnessGrid, err2Kind] at hj
      all_goals fin_cases t <;> constructor <;>
        (apply Complex.ext <;> simp [err2Decision, mkFlatDecision])
  have hpf : IsPowerFlowFeasible err2Grid err2Decision := by
    rw [isPowerFlowFeasible_iff]
    refine ⟨fun j hj _ ↦ by rw [hsh] at hj; simp at hj, fun j hj t ↦ ?_, fun i t ↦ ?_⟩
    · rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;>
        · refine ⟨by norm_num [err2Decision, mkFlatDecision], ?_, ?_⟩ <;>
            · rw [acBranchFlow_def]; fin_cases t <;> apply Complex.ext <;>
                simp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision, err2FromBus, err2ToBus]
    · rw [hcs, hsh, hpr, (err2Grid_incidences i).1, (err2Grid_incidences i).2.1,
        (err2Grid_incidences i).2.2]
      fin_cases t <;> fin_cases i <;> · apply Complex.ext <;> simp [err2Decision, mkFlatDecision]
  have hdisc : IsDiscreteFeasible err2Grid err2Decision := by
    rw [isDiscreteFeasible_iff]
    refine ⟨fun j _ t ↦ by fin_cases j <;> fin_cases t <;> simp [err2Decision, mkFlatDecision],
      fun j hj t ht ↦ ?_, fun _ _ _ ht ↦ by simp [err2Grid, mkWitnessGrid] at ht,
      fun j _ t ↦ by fin_cases j <;> fin_cases t <;> simp [err2Decision, mkFlatDecision],
      fun j _ t ↦ ?_, fun j hj _ ↦ by rw [hsh] at hj; simp at hj,
      fun _ _ t ↦ (by fin_cases t <;>
        (dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]; norm_num)),
      fun j hj _ ↦ by rw [hdc] at hj; simp at hj,
      fun _ _ ↦ by dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]; norm_num⟩
    · simp only [Finset.mem_union, hpr, hcs, Finset.mem_singleton] at hj
      simp only [err2Grid, Finset.mem_singleton] at ht; subst ht; rcases hj with rfl | rfl <;>
        simp [err2Decision]
    · fin_cases t
      · dsimp only; rw [prevOrInit_zero]; fin_cases j <;>
          simp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]
      · dsimp only; rw [prevOrInit_succ]; fin_cases j <;> simp [err2Decision, mkFlatDecision]
  have hsched : IsScheduleFeasible err2Grid err2Decision := by
    rw [isScheduleFeasible_iff]
    refine ⟨fun _ _ _ _ ↦ by simp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision],
      fun j _ _ _ ↦ by fin_cases j <;> simp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision],
      fun _ _ _ ↦ by simp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision],
      fun j _ t ↦ by fin_cases j <;> fin_cases t <;>
        simp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]⟩
  have hbnd : IsDeviceBoundFeasible err2Grid err2Decision := by
    rw [isDeviceBoundFeasible_iff]; intro j hj t; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> fin_cases t <;>
      · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
  have hramp : IsRampFeasible err2Grid err2Decision := by
    rw [isRampFeasible_iff]; intro j hj t; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> fin_cases t <;>
      (first | (dsimp only; rw [prevOrInit_zero]) | (dsimp only; rw [prevOrInit_succ])) <;>
      · dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]; norm_num
  have hrsv : IsReserveFeasible err2Grid err2Decision := by
    rw [isReserveFeasible_iff]; refine ⟨fun j _ t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_⟩
    · fin_cases j <;> fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
    · rw [hpr, Finset.mem_singleton] at hj; subst hj
      fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
    · rw [hcs, Finset.mem_singleton] at hj; subst hj
      fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
  have hctg : IsPostContingencyFeasible err2Grid err2Decision := by
    rw [isPostContingencyFeasible_iff]; refine ⟨fun t k j hj ↦ ?_, fun t ↦ ?_, fun i t k ↦ ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [Finset.mem_inter, hac, mem_inServiceDevs] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj.1 with rfl | rfl | rfl
      · fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision,
          err2FromBus, err2ToBus]; norm_num
      · fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision,
          err2FromBus, err2ToBus]; norm_num
      · exact (hj.2 (by decide)).elim
    · rw [hpr, hcs, hsh]; fin_cases t <;> · dsimp [err2Decision, mkFlatDecision]; norm_num
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      have hserv : err2Grid.inServiceDevs 0 = {0, 1, 2, 3} := by
        ext j; rw [mem_inServiceDevs]; fin_cases j <;> decide
      rw [hac, hdc, hpr, hcs, hsh, (err2Grid_incidences i).1, (err2Grid_incidences i).2.1,
        (err2Grid_incidences i).2.2, hserv]
      fin_cases t <;> fin_cases i <;>
        · dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]; norm_num
  have hconn : IsConnectedFeasible err2Grid err2Decision := by
    rw [isConnectedFeasible_iff]; refine ⟨fun t ↦ fin3_path_connected _ ?_ ?_, fun t k ↦ ?_⟩
    · rw [baseActiveGraph_adj]; fin_cases t <;> exact ⟨by decide, 2, Or.inr ⟨rfl, rfl⟩, rfl⟩
    · rw [baseActiveGraph_adj]; fin_cases t <;> exact ⟨by decide, 3, Or.inr ⟨rfl, rfl⟩, rfl⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0; refine fin3_path_connected _ ?_ ?_
      · rw [ctgActiveGraph_adj]; fin_cases t <;>
          exact ⟨by decide, 2, Or.inr ⟨rfl, rfl⟩, by decide, rfl⟩
      · rw [ctgActiveGraph_adj]; fin_cases t <;>
          exact ⟨by decide, 3, Or.inr ⟨rfl, rfl⟩, by decide, rfl⟩
  have hzrc : IsZonalReserveConsistent err2Grid err2Decision := by
    rw [isZonalReserveConsistent_iff]; intro n t; obtain rfl : n = 0 := Subsingleton.elim n 0
    have hprZ : err2Grid.prInZone 0 = {0} := by
      ext j; rw [mem_prInZone]; fin_cases j <;> simp [err2Grid, mkWitnessGrid, err2Kind]
    have hprCsZ : err2Grid.prCsInZone 0 = {0, 1} := by
      ext j; rw [mem_prCsInZone]; fin_cases j <;> simp [err2Grid, mkWitnessGrid, err2Kind]
    rw [computedRsvShort_def, computedRsvReq_def, hprZ, hprCsZ]
    simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton]
    fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]; norm_num
  have hedom : IsEnergyDomainFeasible err2Grid err2Decision := by
    rw [isEnergyDomainFeasible_iff]; intro j hj t; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> fin_cases t <;>
      · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
  have hphys : IsPhysicallyFeasible err2Grid err2Decision :=
    ⟨⟨hcoord, hpf, hdisc, hsched, hbnd, hramp, hrsv, hctg, hconn, hzrc, hedom⟩,
      fun i t ↦ by simp [err2Decision, mkFlatDecision]⟩
  refine ⟨hphys, fun j hj t ↦ ?_, fun j hj k t _ ↦ ?_,
    fun _ _ ↦ by simp [err2Decision, mkFlatDecision], fun j hj _ _ ↦ ?_⟩
  · rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · fin_cases t
      · constructor <;> · rw [Complex.norm_def, Real.sqrt_le_iff]
                          refine ⟨by dsimp [err2Grid, mkWitnessGrid]; norm_num, ?_⟩
                          dsimp [err2Grid, mkWitnessGrid, err2Decision]
                          simp [Complex.normSq_apply]; norm_num
      · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
    · fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
    · fin_cases t <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
  · rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rcases hj with rfl | rfl | rfl <;> fin_cases t <;>
      · rw [Real.sqrt_le_iff]; dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num
  · rw [hpr, hcs] at hj; simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> · dsimp [err2Grid, mkWitnessGrid, err2Decision]; norm_num

/-- Erratum 2 witness: concrete 3-bus 2-period engineering-feasible grid and decision where
producer `0` shuts down at `t = 1` (`u 0 0 = 1`, `u 0 1 = 0`, `suCost = 100`, `sdCost = 50`),
making `timeBaseObjPrinted G d 1 = 0 ≠ -100 = timeBaseObj G d 1`. -/
theorem exists_timeBaseObj_printed_ne_repaired :
    ∃ (G : GridNetwork (Fin 3) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 2)
      (d : GridDecision (Fin 3) (Fin 5) (Fin 1) (Fin 1) 2),
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      IsNonnegCostParams G ∧ IsPosPenaltyParams G ∧
      IsEvaluationFeasible G d ∧ IsPhysicallyFeasible G d ∧ IsEngineeringFeasible G d ∧
      G.suCost 0 = 100 ∧ G.sdCost 0 = 50 ∧ d.u 0 0 = 1 ∧ d.u 0 1 = 0 ∧
      timeBaseObjPrinted G d 1 ≠ timeBaseObj G d 1 ∧
      timeBaseObj G d 1 < timeBaseObjPrinted G d 1 := by
  obtain ⟨hpr, hcs, _, hac, _⟩ := err2Grid_sets
  obtain ⟨hslack, hdur, hcost, hpos⟩ := witness_standing_costProps err2Grid rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl
  have h1 : (1 : Fin 2) = ⟨0 + 1, by decide⟩ := rfl
  have hprev : ∀ j : Fin 5, prevOrInit (err2Decision.u j) (err2Grid.initStatus j) 1 =
      err2Decision.u j 0 := fun j ↦ by rw [h1, prevOrInit_succ]; rfl
  have hprinted1 : timeBaseObjPrinted err2Grid err2Decision 1 = 0 := by
    rw [timeBaseObjPrinted_def, hcs, hpr, hac, Finset.singleton_union, Finset.sum_pair (by decide),
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [energyTerm_def, reserveTerm_def, startupCostTerm_def, noLoadCostTerm_def,
      switchingCost_def, branchOverloadPenalty_def, zonalReservePenalty_def,
      pImbalancePenalty_def, qImbalancePenalty_def, hprev]
    dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]; norm_num
  have hrepaired1 : timeBaseObj err2Grid err2Decision 1 = -100 := by
    rw [timeBaseObj_def, hcs, hpr, hac, Finset.singleton_union, Finset.sum_pair (by decide),
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [energyTerm_def, reserveTerm_def, startupCostTerm_def, shutdownCostTerm_def,
      noLoadCostTerm_def, switchingCost_def, branchOverloadPenalty_def, zonalReservePenalty_def,
      pImbalancePenalty_def, qImbalancePenalty_def, hprev]
    dsimp [err2Grid, mkWitnessGrid, err2Decision, mkFlatDecision]; norm_num
  have hpass : IsPassiveNetwork err2Grid := by
    rw [isPassiveNetwork_iff]
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ⟨?_, ?_, ?_⟩⟩ <;> · dsimp [err2Grid, mkWitnessGrid]; norm_num
  refine ⟨err2Grid, err2Decision, hslack,
    (by rw [isConsistentSusceptance_iff]; intro j _; dsimp [err2Grid, mkWitnessGrid]; simp),
    (by rw [isBranchOutage_iff]; intro _; left; rfl), hdur, hpass, hcost, hpos,
    err2_isEngineeringFeasible.to_isEvaluationFeasible,
    err2_isEngineeringFeasible.to_isPhysicallyFeasible, err2_isEngineeringFeasible,
    rfl, rfl, by simp [err2Decision], by simp [err2Decision],
    by rw [hprinted1, hrepaired1]; norm_num, by rw [hprinted1, hrepaired1]; norm_num⟩
end Erratum2Witness

section Erratum3Witness
private def err3Kind : Fin 4 → DeviceKind
  | 0 => .producer | 1 => .consumer | 2 => .acBranch | 3 => .acBranch
private def err3BusOf : Fin 4 → Fin 2 | 0 => 0 | _ => 1
private noncomputable def err3Grid : GridNetwork (Fin 2) (Fin 4) (Fin 1) (Fin 1) (Fin 1) 1 :=
  { mkWitnessGrid err3Kind err3BusOf (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3) with
    initPower := fun j ↦ if j = 0 then 0.05 else 0,
    ySeries := fun j ↦ if j = 2 then (1 : ℂ) + (-1 : ℂ) * Complex.I else (-1 : ℂ) * Complex.I,
    yFrom := fun j ↦ if j = 2 then (0.05 : ℂ) + (2 : ℂ) * Complex.I else 0,
    bSeries := fun _ ↦ -1, sMax := fun _ ↦ 1, sMaxCtg := fun _ ↦ 1 }
private noncomputable def err3Decision : GridDecision (Fin 2) (Fin 4) (Fin 1) (Fin 1) 1 :=
  { mkFlatDecision 2 4 1 with
    pDev := fun j _ ↦ if j = 0 then 0.05 else 0, qDev := fun j _ ↦ if j = 0 then -2 else 0,
    sDev := fun j _ ↦ if j = 0 then (0.05 : ℂ) + (-2 : ℂ) * Complex.I else 0,
    pFr := fun j _ ↦ if j = 2 then 0.05 else 0, qFr := fun j _ ↦ if j = 2 then -2 else 0,
    sFr := fun j _ ↦ if j = 2 then (0.05 : ℂ) + (-2 : ℂ) * Complex.I else 0,
    pRsv := fun j _ ↦ if j = 0 then 0.01 else 0, pRsvReq := fun _ _ ↦ 0.01,
    thetaCtg := fun i _ _ ↦ if i = 0 then 0.025 else 0,
    pCtg := fun j _ _ ↦ if j = 2 then 0.025 else 0, pSlack := fun _ ↦ 0.05 }
private lemma err3Grid_sets : err3Grid.prDevs = {0} ∧ err3Grid.csDevs = {1} ∧
    err3Grid.shDevs = ∅ ∧ err3Grid.acDevs = {2, 3} ∧ err3Grid.dcDevs = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext j; simp only [mem_prDevs, mem_csDevs, mem_shDevs, mem_acDevs, mem_dcDevs]
      fin_cases j <;> decide
private lemma err3Grid_incidences (i : Fin 2) :
    (err3Grid.busDevs i = match i with | 0 => {0} | 1 => {1}) ∧
    (err3Grid.fromBranches i = match i with | 0 => {2, 3} | 1 => ∅) ∧
    (err3Grid.toBranches i = match i with | 0 => ∅ | 1 => {2, 3}) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;>
    simp only [mem_busDevs, mem_fromBranches, mem_toBranches] <;> fin_cases i <;> fin_cases j <;>
    simp [err3Grid, mkWitnessGrid, err3Kind, err3BusOf]
private lemma err3_isPhysicallyFeasible : IsPhysicallyFeasible err3Grid err3Decision := by
  obtain ⟨hpr, hcs, hsh, hac, hdc⟩ := err3Grid_sets
  have hcoord : IsCoordinateFeasible err3Grid err3Decision := by
    rw [isCoordinateFeasible_iff]
    refine ⟨fun _ _ ↦ by simp [err3Decision, mkFlatDecision],
      fun _ _ ↦ by simp [err3Decision, mkFlatDecision],
      fun j _ _ ↦ (by fin_cases j <;> (apply Complex.ext <;> simp [err3Decision, mkFlatDecision])),
      fun j _ _ ↦ (by fin_cases j <;> constructor <;>
        (apply Complex.ext <;> simp [err3Decision, mkFlatDecision])),
      fun _ _ ↦ by simp [err3Decision, mkFlatDecision]⟩
  have hpf : IsPowerFlowFeasible err3Grid err3Decision := by
    rw [isPowerFlowFeasible_iff]
    refine ⟨fun j hj _ ↦ by rw [hsh] at hj; simp at hj, fun j hj _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;>
        · refine ⟨by norm_num [err3Decision, mkFlatDecision], ?_, ?_⟩ <;>
            · rw [acBranchFlow_def]; apply Complex.ext <;>
                simp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]
    · rw [hcs, hsh, hpr, (err3Grid_incidences i).1, (err3Grid_incidences i).2.1,
        (err3Grid_incidences i).2.2]
      fin_cases i <;> · apply Complex.ext <;> simp [err3Decision, mkFlatDecision]
  have hdisc : IsDiscreteFeasible err3Grid err3Decision := by
    rw [isDiscreteFeasible_iff]
    refine ⟨fun _ _ _ ↦ by simp [err3Decision, mkFlatDecision],
      fun _ _ _ ht ↦ by simp [err3Grid, mkWitnessGrid] at ht,
      fun _ _ _ ht ↦ by simp [err3Grid, mkWitnessGrid] at ht,
      fun _ _ _ ↦ by simp [err3Decision, mkFlatDecision], fun _ _ t ↦ ?_,
      fun j hj _ ↦ by rw [hsh] at hj; simp at hj,
      fun _ _ _ ↦ by dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num,
      fun j hj _ ↦ by rw [hdc] at hj; simp at hj,
      fun _ _ ↦ by dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num⟩
    obtain rfl : t = 0 := Subsingleton.elim t 0; have h0 : (0 : Fin 1) = ⟨0, by decide⟩ := rfl
    rw [h0, prevOrInit_zero]; simp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]
  have hsched : IsScheduleFeasible err3Grid err3Decision := by
    rw [isScheduleFeasible_iff]
    refine ⟨fun _ _ _ he ↦ by simp [err3Grid, mkWitnessGrid] at he,
      fun _ _ _ he ↦ by simp [err3Grid, mkWitnessGrid] at he,
      fun _ _ _ ↦ by simp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision],
      fun _ _ _ ↦ by simp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]⟩
  have hbnd : IsDeviceBoundFeasible err3Grid err3Decision := by
    rw [isDeviceBoundFeasible_iff]; intro j hj _; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      · dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
  have hramp : IsRampFeasible err3Grid err3Decision := by
    rw [isRampFeasible_iff]; intro j hj t; obtain rfl : t = 0 := Subsingleton.elim t 0
    have h0 : (0 : Fin 1) = ⟨0, by decide⟩ := rfl
    rw [h0, prevOrInit_zero]; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      · dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
  have hrsv : IsReserveFeasible err3Grid err3Decision := by
    rw [isReserveFeasible_iff]; refine ⟨fun j hj _ ↦ ?_, fun j hj _ ↦ ?_, fun j hj _ ↦ ?_⟩
    · rw [hpr, hcs] at hj; simp only [Finset.mem_union, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;>
        · dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
    · rw [hpr, Finset.mem_singleton] at hj; subst hj
      dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
    · rw [hcs, Finset.mem_singleton] at hj; subst hj
      dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
  have hctg : IsPostContingencyFeasible err3Grid err3Decision := by
    rw [isPostContingencyFeasible_iff]
    refine ⟨fun t k j hj ↦ ?_,
      fun _ ↦ by rw [hpr, hcs, hsh]; dsimp [err3Decision, mkFlatDecision]; norm_num, fun i t k ↦ ?_⟩
    · obtain rfl : t = 0 := Subsingleton.elim t 0; obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [Finset.mem_inter, hac, mem_inServiceDevs] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj.1 with rfl | rfl
      · dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
      · exact (hj.2 (by decide)).elim
    · obtain rfl : t = 0 := Subsingleton.elim t 0; obtain rfl : k = 0 := Subsingleton.elim k 0
      have hserv : err3Grid.inServiceDevs 0 = {0, 1, 2} := by
        ext j; rw [mem_inServiceDevs]; fin_cases j <;> decide
      rw [hac, hdc, hpr, hcs, hsh, (err3Grid_incidences i).1, (err3Grid_incidences i).2.1,
        (err3Grid_incidences i).2.2, hserv]
      fin_cases i <;>
        · dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]
          rw [uniformSlackFactor_def]; norm_num
  have hconn : IsConnectedFeasible err3Grid err3Decision := by
    rw [isConnectedFeasible_iff]; refine ⟨fun t ↦ ?_, fun t k ↦ ?_⟩
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      exact fin2_connected _
        ((baseActiveGraph_adj _ _ _ _ _).mpr ⟨by decide, 2, Or.inr ⟨rfl, rfl⟩, rfl⟩)
    · obtain rfl : t = 0 := Subsingleton.elim t 0; obtain rfl : k = 0 := Subsingleton.elim k 0
      exact fin2_connected _
        ((ctgActiveGraph_adj _ _ _ _ _ _).mpr ⟨by decide, 2, Or.inr ⟨rfl, rfl⟩, by decide, rfl⟩)
  have hzrc : IsZonalReserveConsistent err3Grid err3Decision := by
    rw [isZonalReserveConsistent_iff]; intro n t
    obtain rfl : n = 0 := Subsingleton.elim n 0; obtain rfl : t = 0 := Subsingleton.elim t 0
    have hprZ : err3Grid.prInZone 0 = {0} := by
      ext j; rw [mem_prInZone]; fin_cases j <;> simp [err3Grid, mkWitnessGrid, err3Kind]
    have hprCsZ : err3Grid.prCsInZone 0 = {0, 1} := by
      ext j; rw [mem_prCsInZone]; fin_cases j <;> simp [err3Grid, mkWitnessGrid, err3Kind]
    rw [computedRsvShort_def, computedRsvReq_def, hprZ, hprCsZ]
    simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton]
    dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
  have hedom : IsEnergyDomainFeasible err3Grid err3Decision := by
    rw [isEnergyDomainFeasible_iff]; intro j hj _; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      · dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
  rw [isPhysicallyFeasible_iff, isEvaluationFeasible_iff]
  exact ⟨⟨hcoord, hpf, hdisc, hsched, hbnd, hramp, hrsv, hctg, hconn, hzrc, hedom⟩,
    fun i t ↦ by simp [err3Decision, mkFlatDecision]⟩
/-- Erratum 3 witness: concrete 2-bus grid with a capacitive pi-model AC branch (`j = 2`,
`yFrom 2 = 0.05 + 2 * I`, `yTo 2 = 0`, `qFr 2 0 = -2 < 0`, `qTo 2 0 = 0`, `sMax = sMaxCtg = 1`,
`sPenalty = 100`, `duration = 1`) satisfying physical feasibility, where `branchOverloadPenalty > 0`
and `ctgOverloadPenalty > 0`, yet `ctgOverloadPenaltyPrinted = 0`. -/
theorem exists_ctgOverloadPenalty_printed_lt_baseOverload :
    ∃ (G : GridNetwork (Fin 2) (Fin 4) (Fin 1) (Fin 1) (Fin 1) 1)
      (d : GridDecision (Fin 2) (Fin 4) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      IsNonnegCostParams G ∧ IsPosPenaltyParams G ∧
      IsEvaluationFeasible G d ∧ IsPhysicallyFeasible G d ∧
      G.yFrom 2 = (0.05 : ℂ) + (2 : ℂ) * Complex.I ∧
      G.sMax 2 = 1 ∧ G.sMaxCtg 2 = 1 ∧ G.sPenalty = 100 ∧ G.duration 0 = 1 ∧
      d.qFr 2 0 = -2 ∧ d.qTo 2 0 = 0 ∧
      0 < branchOverloadPenalty G d 2 0 ∧
      0 < ctgOverloadPenalty G d 2 0 0 ∧
      ctgOverloadPenaltyPrinted G d 2 0 0 = 0 ∧
      ctgOverloadPenaltyPrinted G d 2 0 0 < branchOverloadPenalty G d 2 0 := by
  obtain ⟨hslack, hdur, hcost, hpos⟩ := witness_standing_costProps err3Grid rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl
  have hbase_pos : 0 < branchOverloadPenalty err3Grid err3Decision 2 0 := by
    rw [branchOverloadPenalty_def]
    have hnorm : (1 : ℝ) < ‖err3Decision.sFr 2 0‖ := by
      rw [Complex.norm_def, Real.lt_sqrt (by norm_num)]
      dsimp [err3Decision, mkFlatDecision]; simp [Complex.normSq_apply]; norm_num
    have hmax := lt_of_lt_of_le hnorm (le_max_left _ ‖err3Decision.sTo 2 0‖)
    dsimp [err3Grid, mkWitnessGrid] at hmax ⊢
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_right 0 _))
  have hctg_pos : 0 < ctgOverloadPenalty err3Grid err3Decision 2 0 0 := by
    rw [ctgOverloadPenalty_def]
    have hsqrt : (1 : ℝ) < Real.sqrt (err3Decision.pCtg 2 0 0 ^ 2 +
        (max |err3Decision.qFr 2 0| |err3Decision.qTo 2 0|) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; dsimp [err3Decision, mkFlatDecision]; norm_num
    dsimp [err3Grid, mkWitnessGrid] at hsqrt ⊢
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_right 0 _))
  have hprinted0 : ctgOverloadPenaltyPrinted err3Grid err3Decision 2 0 0 = 0 := by
    rw [ctgOverloadPenaltyPrinted_def]
    have hle : Real.sqrt (err3Decision.pCtg 2 0 0 ^ 2 +
        (max (err3Decision.qFr 2 0) (err3Decision.qTo 2 0)) ^ 2) ≤ err3Grid.sMaxCtg 2 := by
      rw [Real.sqrt_le_iff]; refine ⟨by dsimp [err3Grid, mkWitnessGrid]; norm_num, ?_⟩
      dsimp [err3Grid, mkWitnessGrid, err3Decision, mkFlatDecision]; norm_num
    rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
  have hsusc : IsConsistentSusceptance err3Grid := by
    rw [isConsistentSusceptance_iff]; intro j _; fin_cases j <;> simp [err3Grid, mkWitnessGrid]
  refine ⟨err3Grid, err3Decision, hslack, hsusc,
    (by rw [isBranchOutage_iff]; intro _; left; rfl), hdur,
    (by rw [isPassiveNetwork_iff]; refine ⟨fun _ _ ↦ by dsimp [err3Grid, mkWitnessGrid]; norm_num,
        fun j _ ↦ ⟨?_, ?_, ?_⟩⟩ <;> [fin_cases j; fin_cases j; skip] <;>
        · dsimp [err3Grid, mkWitnessGrid]; norm_num),
    hcost, hpos, err3_isPhysicallyFeasible.to_isEvaluationFeasible, err3_isPhysicallyFeasible,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbase_pos, hctg_pos, hprinted0, by linarith⟩
end Erratum3Witness

end ErrataCounterexamples

end Papers.arxiv_2411_12033
