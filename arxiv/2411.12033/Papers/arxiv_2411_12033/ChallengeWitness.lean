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

public import Papers.arxiv_2411_12033.ObjectiveAndFeasibility

/-!
# Concrete 3-Bus 2-Period Challenge Witness

This module constructs a single concrete, non-degenerate, full-featured 3-bus, 2-period,
8-device, 1-contingency, 1-zone, 1-constraint security-constrained AC unit commitment and optimal
power flow witness `(challengeGrid, challengeDecision)` exercising every component of the
GO Competition Challenge 3 formulation in `arXiv:2411.12033` simultaneously.

## Main declarations

- **Concrete grid and decision**: `Papers.arxiv_2411_12033.challengeGrid`,
  `Papers.arxiv_2411_12033.challengeDecision`, `challengeGrid_def`, `challengeDecision_def`.
- **Standing assumptions**: `Papers.arxiv_2411_12033.challengeGrid_standing`.
- **Feasibility hierarchy**: `Papers.arxiv_2411_12033.challengeDecision_isEngineeringFeasible`.
- **Contingency connectivity and uniqueness**:
  `Papers.arxiv_2411_12033.challengeDecision_isACUniformCtgConnected`,
  `Papers.arxiv_2411_12033.challengeDecision_postContingency_uniqueShift`.
- **Market surplus value and non-degeneracy checks**:
  `Papers.arxiv_2411_12033.challengeDecision_marketSurplusObj_eq`,
  `Papers.arxiv_2411_12033.challengeWitness_nontrivial_features`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12033`), instantiating the
complete problem specification across Sections "Nomenclature", "Formulation", and "Solution
Evaluation and Scoring Procedures" on a single joint witness.
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Concrete 3-Bus 2-Period 8-Device Grid and Decision Witness -/

section Definitions

/-- Full-featured 3-bus, 2-period, 8-device, 1-contingency, 1-zone, 1-constraint power grid
exercising producers (online and starting up), consumer, active passive shunt, resistive-inductive
pi-model AC branches (with one outaged in contingency `0`), and lossless DC transfer. -/
noncomputable def challengeGrid : GridNetwork (Fin 3) (Fin 8) (Fin 1) (Fin 1) (Fin 1) 2 :=
  { deviceKind := fun j ↦ match j with
      | 0 => .producer | 1 => .producer | 2 => .consumer | 3 => .shunt
      | 4 => .acBranch | 5 => .acBranch | 6 => .acBranch | 7 => .dcBranch
    busOf := fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 0
    fromBus := fun j ↦ match j with | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 0 | _ => 0
    toBus := fun j ↦ match j with | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 | _ => 1
    outagedBranch := fun _ ↦ 6, inZoneDevs := fun _ ↦ Finset.univ
    mustRun := fun j ↦ if j = 0 then {0, 1} else ∅
    forcedOutage := fun j ↦ if j = 1 then {0} else ∅
    downtimeWindow := fun _ t ↦ if (t : ℕ) = 1 then {0} else ∅
    uptimeWindow := fun _ t ↦ if (t : ℕ) = 1 then {0} else ∅
    suConstraints := fun _ ↦ {0}, sdConstraints := fun _ ↦ {0}, enConstraints := fun _ ↦ {0}
    suWindow := fun _ ↦ Finset.univ, sdWindow := fun _ ↦ Finset.univ
    initStatus := fun j ↦ if j = 1 then 0 else 1, shuntMin := fun _ ↦ 0, shuntMax := fun _ ↦ 2
    tauMin := fun _ ↦ 9 / 10, tauMax := fun _ ↦ 11 / 10, phiMin := fun _ ↦ -(1 / 5)
    phiMax := fun _ ↦ 1 / 5, dcPMax := fun _ ↦ 10, dcQMinFr := fun _ ↦ -10
    dcQMaxFr := fun _ ↦ 10, dcQMinTo := fun _ ↦ -10, dcQMaxTo := fun _ ↦ 10
    vMin := fun _ ↦ 9 / 10, vMax := fun _ ↦ 11 / 10, suMax := fun _ _ ↦ 1, sdMax := fun _ _ ↦ 1
    pMin := fun _ _ ↦ 1, pMax := fun _ _ ↦ 20, qMin := fun _ _ ↦ -20, qMax := fun _ _ ↦ 20
    rsvMax := fun _ _ ↦ 5, initPower := fun j ↦ if j = 0 then 12 else if j = 2 then 10 else 0
    rampUp := fun _ ↦ 20, rampDown := fun _ ↦ 20, rampSu := fun _ ↦ 10, rampSd := fun _ ↦ 10
    yShunt := fun _ ↦ (1 / 10 : ℂ) + (-1 / 2 : ℂ) * Complex.I
    ySeries := fun j ↦
      if j = 6 then (1 / 10 : ℂ) + (-10 : ℂ) * Complex.I else (1 : ℂ) + (-2 : ℂ) * Complex.I
    yFrom := fun j ↦ if j = 5 then (2 / 5 : ℂ) + (37 / 20 : ℂ) * Complex.I else 0
    yTo := fun j ↦ if j = 4 then (2 / 5 : ℂ) + (37 / 20 : ℂ) * Complex.I else 0
    bSeries := fun j ↦ if j = 6 then -10 else -2, slackFactor := uniformSlackFactor (Fin 3)
    duration := fun _ ↦ 1, rsvCost := fun _ ↦ 1, suCost := fun _ ↦ 10, sdCost := fun _ ↦ 5
    onCost := fun _ ↦ 2, pPenalty := 1000, qPenalty := 1000, sPenalty := 1000, swCost := 5
    enPenalty := 500, zoneRsvPenalty := fun _ ↦ 500, reserveFactor := fun _ ↦ 1 / 5
    sMax := fun _ ↦ 20, sMaxCtg := fun _ ↦ 20, enConst := fun _ _ ↦ -30
    enCoeff := fun _ _ _ ↦ 1, energyFn := fun j _ p ↦ if j = 2 then 60 * p else 20 * p
    energyDomMin := fun _ _ ↦ 0, energyDomMax := fun _ _ ↦ 20 }

/-- Definitional unfolding of `challengeGrid`. -/
lemma challengeGrid_def :
    challengeGrid =
      { deviceKind := fun j ↦ match j with
          | 0 => .producer | 1 => .producer | 2 => .consumer | 3 => .shunt
          | 4 => .acBranch | 5 => .acBranch | 6 => .acBranch | 7 => .dcBranch
        busOf := fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 0
        fromBus := fun j ↦ match j with | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 0 | _ => 0
        toBus := fun j ↦ match j with | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 | _ => 1
        outagedBranch := fun _ ↦ 6, inZoneDevs := fun _ ↦ Finset.univ
        mustRun := fun j ↦ if j = 0 then {0, 1} else ∅
        forcedOutage := fun j ↦ if j = 1 then {0} else ∅
        downtimeWindow := fun _ t ↦ if (t : ℕ) = 1 then {0} else ∅
        uptimeWindow := fun _ t ↦ if (t : ℕ) = 1 then {0} else ∅
        suConstraints := fun _ ↦ {0}, sdConstraints := fun _ ↦ {0}
        enConstraints := fun _ ↦ {0}, suWindow := fun _ ↦ Finset.univ
        sdWindow := fun _ ↦ Finset.univ, initStatus := fun j ↦ if j = 1 then 0 else 1
        shuntMin := fun _ ↦ 0, shuntMax := fun _ ↦ 2, tauMin := fun _ ↦ 9 / 10
        tauMax := fun _ ↦ 11 / 10, phiMin := fun _ ↦ -(1 / 5), phiMax := fun _ ↦ 1 / 5
        dcPMax := fun _ ↦ 10, dcQMinFr := fun _ ↦ -10, dcQMaxFr := fun _ ↦ 10
        dcQMinTo := fun _ ↦ -10, dcQMaxTo := fun _ ↦ 10, vMin := fun _ ↦ 9 / 10
        vMax := fun _ ↦ 11 / 10, suMax := fun _ _ ↦ 1, sdMax := fun _ _ ↦ 1
        pMin := fun _ _ ↦ 1, pMax := fun _ _ ↦ 20, qMin := fun _ _ ↦ -20
        qMax := fun _ _ ↦ 20, rsvMax := fun _ _ ↦ 5
        initPower := fun j ↦ if j = 0 then 12 else if j = 2 then 10 else 0
        rampUp := fun _ ↦ 20, rampDown := fun _ ↦ 20, rampSu := fun _ ↦ 10
        rampSd := fun _ ↦ 10, yShunt := fun _ ↦ (1 / 10 : ℂ) + (-1 / 2 : ℂ) * Complex.I
        ySeries := fun j ↦
          if j = 6 then (1 / 10 : ℂ) + (-10 : ℂ) * Complex.I else (1 : ℂ) + (-2 : ℂ) * Complex.I
        yFrom := fun j ↦ if j = 5 then (2 / 5 : ℂ) + (37 / 20 : ℂ) * Complex.I else 0
        yTo := fun j ↦ if j = 4 then (2 / 5 : ℂ) + (37 / 20 : ℂ) * Complex.I else 0
        bSeries := fun j ↦ if j = 6 then -10 else -2, slackFactor := uniformSlackFactor (Fin 3)
        duration := fun _ ↦ 1, rsvCost := fun _ ↦ 1, suCost := fun _ ↦ 10, sdCost := fun _ ↦ 5
        onCost := fun _ ↦ 2, pPenalty := 1000, qPenalty := 1000, sPenalty := 1000, swCost := 5
        enPenalty := 500, zoneRsvPenalty := fun _ ↦ 500, reserveFactor := fun _ ↦ 1 / 5
        sMax := fun _ ↦ 20, sMaxCtg := fun _ ↦ 20, enConst := fun _ _ ↦ -30
        enCoeff := fun _ _ _ ↦ 1, energyFn := fun j _ p ↦ if j = 2 then 60 * p else 20 * p
        energyDomMin := fun _ _ ↦ 0, energyDomMax := fun _ _ ↦ 20 } := rfl

/-- Explicit engineering-feasible solution for `challengeGrid` using right-angle polar voltages,
exact rational branch flows, startup of producer `1` at `t = 1`, active shunt step `1`, nonzero
lossless DC transfer, and exact post-contingency DC balances under the outage of AC branch `6`. -/
noncomputable def challengeDecision : GridDecision (Fin 3) (Fin 8) (Fin 1) (Fin 1) 2 :=
  { v := fun i t ↦ if t = 0 ∧ i = 2 then 9 / 10 else 1
    θ := fun i t ↦
      if t = 0 then (match i with | 0 => 0 | 1 => -(Real.pi / 2) | 2 => -(Real.pi / 2))
      else (match i with | 0 => 0 | 1 => Real.pi / 2 | 2 => -(Real.pi / 2))
    w := fun i t ↦
      if t = 0 then (match i with | 0 => 1 | 1 => -Complex.I | 2 => -(9 / 10 : ℂ) * Complex.I)
      else (match i with | 0 => 1 | 1 => Complex.I | 2 => -Complex.I)
    pBus := fun _ _ ↦ 0, qBus := fun _ _ ↦ 0, sBus := fun _ _ ↦ 0
    pDev := fun j t ↦
      if t = 0 then (match j with | 0 => 131 / 10 | 2 => 10009 / 1000 | 3 => 1 / 10 | _ => 0)
      else (match j with | 0 => 101 / 10 | 1 => 59 / 10 | 2 => 89 / 10 | 3 => 1 / 10 | _ => 0)
    qDev := fun j t ↦
      if t = 0 then (match j with | 0 => 1091 / 100 | 2 => -(801 / 100) | 3 => 1 / 2 | _ => 0)
      else (match j with
        | 0 => 129 / 10 | 1 => 9 / 5 | 2 => -(141 / 10) | 3 => 1 / 2 | _ => 0)
    sDev := fun j t ↦ if t = 0 then (match j with
        | 0 => (131 / 10 : ℂ) + (1091 / 100 : ℂ) * Complex.I
        | 2 => (10009 / 1000 : ℂ) - (801 / 100 : ℂ) * Complex.I
        | 3 => (1 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I | _ => 0)
      else (match j with
        | 0 => (101 / 10 : ℂ) + (129 / 10 : ℂ) * Complex.I
        | 1 => (59 / 10 : ℂ) + (9 / 5 : ℂ) * Complex.I
        | 2 => (89 / 10 : ℂ) - (141 / 10 : ℂ) * Complex.I
        | 3 => (1 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I | _ => 0)
    pFr := fun j t ↦
      if t = 0 then (match j with | 4 => 3 | 5 => 1 / 2 | 6 => 91 / 10 | 7 => 1 | _ => 0)
      else (match j with | 4 => -1 | 5 => 12 / 5 | 6 => 101 / 10 | 7 => 1 | _ => 0)
    qFr := fun j t ↦
      if t = 0 then (match j with | 4 => 1 | 5 => -(33 / 20) | 6 => 991 / 100 | _ => 0)
      else (match j with | 4 => 3 | 5 => 43 / 20 | 6 => 99 / 10 | _ => 0)
    pTo := fun j t ↦
      if t = 0 then (match j with
        | 4 => -(3 / 5) | 5 => -(9 / 100) | 6 => -(8919 / 1000) | 7 => -1 | _ => 0)
      else (match j with | 4 => 17 / 5 | 5 => 2 | 6 => -(99 / 10) | 7 => -1 | _ => 0)
    qTo := fun j t ↦
      if t = 0 then (match j with | 4 => 23 / 20 | 5 => -(9 / 50) | 6 => 819 / 100 | _ => 0)
      else (match j with | 4 => -(17 / 20) | 5 => 4 | 6 => 101 / 10 | _ => 0)
    sFr := fun j t ↦ if t = 0 then (match j with
        | 4 => (3 : ℂ) + Complex.I | 5 => (1 / 2 : ℂ) - (33 / 20 : ℂ) * Complex.I
        | 6 => (91 / 10 : ℂ) + (991 / 100 : ℂ) * Complex.I | 7 => 1 | _ => 0)
      else (match j with
        | 4 => (-1 : ℂ) + (3 : ℂ) * Complex.I | 5 => (12 / 5 : ℂ) + (43 / 20 : ℂ) * Complex.I
        | 6 => (101 / 10 : ℂ) + (99 / 10 : ℂ) * Complex.I | 7 => 1 | _ => 0)
    sTo := fun j t ↦ if t = 0 then (match j with
        | 4 => -(3 / 5 : ℂ) + (23 / 20 : ℂ) * Complex.I
        | 5 => -(9 / 100 : ℂ) - (9 / 50 : ℂ) * Complex.I
        | 6 => -(8919 / 1000 : ℂ) + (819 / 100 : ℂ) * Complex.I | 7 => -1 | _ => 0)
      else (match j with
        | 4 => (17 / 5 : ℂ) - (17 / 20 : ℂ) * Complex.I | 5 => (2 : ℂ) + (4 : ℂ) * Complex.I
        | 6 => -(99 / 10 : ℂ) + (101 / 10 : ℂ) * Complex.I | 7 => -1 | _ => 0)
    tau := fun _ _ ↦ 1, phi := fun _ _ ↦ 0, nu := fun _ _ ↦ 1
    u := fun j t ↦ if j = 1 ∧ t = 0 then 0 else 1
    uSu := fun j t ↦ if j = 1 ∧ t = 1 then 1 else 0, uSd := fun _ _ ↦ 0
    pRsv := fun j t ↦ if j = 0 ∧ t = 0 then 3 else if (j = 0 ∨ j = 1) ∧ t = 1 then 2 else 0
    pRsvReq := fun _ t ↦ if t = 0 then 131 / 50 else 101 / 50, pRsvShort := fun _ _ ↦ 0
    thetaCtg := fun i t _ ↦
      if t = 0 then (match i with | 0 => 21109 / 2000 | 1 => 5003 / 1000 | 2 => 0)
      else (match i with | 0 => 17 / 2 | 1 => 307 / 60 | 2 => 0)
    pCtg := fun j t _ ↦
      if t = 0 then (match j with | 4 => 11103 / 1000 | 5 => 5003 / 500 | _ => 0)
      else (match j with | 4 => 203 / 30 | 5 => 307 / 30 | _ => 0)
    pSlack := fun t ↦ if t = 0 then 2991 / 1000 else 7 }

/-- Definitional unfolding of `challengeDecision`. -/
lemma challengeDecision_def :
    challengeDecision =
      { v := fun i t ↦ if t = 0 ∧ i = 2 then 9 / 10 else 1
        θ := fun i t ↦
          if t = 0 then (match i with | 0 => 0 | 1 => -(Real.pi / 2) | 2 => -(Real.pi / 2))
          else (match i with | 0 => 0 | 1 => Real.pi / 2 | 2 => -(Real.pi / 2))
        w := fun i t ↦
          if t = 0 then
            (match i with | 0 => 1 | 1 => -Complex.I | 2 => -(9 / 10 : ℂ) * Complex.I)
          else (match i with | 0 => 1 | 1 => Complex.I | 2 => -Complex.I)
        pBus := fun _ _ ↦ 0, qBus := fun _ _ ↦ 0, sBus := fun _ _ ↦ 0
        pDev := fun j t ↦
          if t = 0 then (match j with | 0 => 131 / 10 | 2 => 10009 / 1000 | 3 => 1 / 10 | _ => 0)
          else (match j with
            | 0 => 101 / 10 | 1 => 59 / 10 | 2 => 89 / 10 | 3 => 1 / 10 | _ => 0)
        qDev := fun j t ↦
          if t = 0 then (match j with | 0 => 1091 / 100 | 2 => -(801 / 100) | 3 => 1 / 2 | _ => 0)
          else (match j with
            | 0 => 129 / 10 | 1 => 9 / 5 | 2 => -(141 / 10) | 3 => 1 / 2 | _ => 0)
        sDev := fun j t ↦ if t = 0 then (match j with
            | 0 => (131 / 10 : ℂ) + (1091 / 100 : ℂ) * Complex.I
            | 2 => (10009 / 1000 : ℂ) - (801 / 100 : ℂ) * Complex.I
            | 3 => (1 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I | _ => 0)
          else (match j with
            | 0 => (101 / 10 : ℂ) + (129 / 10 : ℂ) * Complex.I
            | 1 => (59 / 10 : ℂ) + (9 / 5 : ℂ) * Complex.I
            | 2 => (89 / 10 : ℂ) - (141 / 10 : ℂ) * Complex.I
            | 3 => (1 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I | _ => 0)
        pFr := fun j t ↦
          if t = 0 then (match j with | 4 => 3 | 5 => 1 / 2 | 6 => 91 / 10 | 7 => 1 | _ => 0)
          else (match j with | 4 => -1 | 5 => 12 / 5 | 6 => 101 / 10 | 7 => 1 | _ => 0)
        qFr := fun j t ↦
          if t = 0 then (match j with | 4 => 1 | 5 => -(33 / 20) | 6 => 991 / 100 | _ => 0)
          else (match j with | 4 => 3 | 5 => 43 / 20 | 6 => 99 / 10 | _ => 0)
        pTo := fun j t ↦
          if t = 0 then (match j with
            | 4 => -(3 / 5) | 5 => -(9 / 100) | 6 => -(8919 / 1000) | 7 => -1 | _ => 0)
          else (match j with | 4 => 17 / 5 | 5 => 2 | 6 => -(99 / 10) | 7 => -1 | _ => 0)
        qTo := fun j t ↦
          if t = 0 then (match j with | 4 => 23 / 20 | 5 => -(9 / 50) | 6 => 819 / 100 | _ => 0)
          else (match j with | 4 => -(17 / 20) | 5 => 4 | 6 => 101 / 10 | _ => 0)
        sFr := fun j t ↦ if t = 0 then (match j with
            | 4 => (3 : ℂ) + Complex.I | 5 => (1 / 2 : ℂ) - (33 / 20 : ℂ) * Complex.I
            | 6 => (91 / 10 : ℂ) + (991 / 100 : ℂ) * Complex.I | 7 => 1 | _ => 0)
          else (match j with
            | 4 => (-1 : ℂ) + (3 : ℂ) * Complex.I | 5 => (12 / 5 : ℂ) + (43 / 20 : ℂ) * Complex.I
            | 6 => (101 / 10 : ℂ) + (99 / 10 : ℂ) * Complex.I | 7 => 1 | _ => 0)
        sTo := fun j t ↦ if t = 0 then (match j with
            | 4 => -(3 / 5 : ℂ) + (23 / 20 : ℂ) * Complex.I
            | 5 => -(9 / 100 : ℂ) - (9 / 50 : ℂ) * Complex.I
            | 6 => -(8919 / 1000 : ℂ) + (819 / 100 : ℂ) * Complex.I | 7 => -1 | _ => 0)
          else (match j with
            | 4 => (17 / 5 : ℂ) - (17 / 20 : ℂ) * Complex.I | 5 => (2 : ℂ) + (4 : ℂ) * Complex.I
            | 6 => -(99 / 10 : ℂ) + (101 / 10 : ℂ) * Complex.I | 7 => -1 | _ => 0)
        tau := fun _ _ ↦ 1, phi := fun _ _ ↦ 0, nu := fun _ _ ↦ 1
        u := fun j t ↦ if j = 1 ∧ t = 0 then 0 else 1
        uSu := fun j t ↦ if j = 1 ∧ t = 1 then 1 else 0, uSd := fun _ _ ↦ 0
        pRsv := fun j t ↦
          if j = 0 ∧ t = 0 then 3 else if (j = 0 ∨ j = 1) ∧ t = 1 then 2 else 0
        pRsvReq := fun _ t ↦ if t = 0 then 131 / 50 else 101 / 50, pRsvShort := fun _ _ ↦ 0
        thetaCtg := fun i t _ ↦
          if t = 0 then (match i with | 0 => 21109 / 2000 | 1 => 5003 / 1000 | 2 => 0)
          else (match i with | 0 => 17 / 2 | 1 => 307 / 60 | 2 => 0)
        pCtg := fun j t _ ↦
          if t = 0 then (match j with | 4 => 11103 / 1000 | 5 => 5003 / 500 | _ => 0)
          else (match j with | 4 => 203 / 30 | 5 => 307 / 30 | _ => 0)
        pSlack := fun t ↦ if t = 0 then 2991 / 1000 else 7 } := rfl

end Definitions

/-! ### Private Combinatorial, Projection, and Verification Helpers -/

section Helpers

private lemma cg_mustRun : challengeGrid.mustRun = fun j ↦ if j = 0 then {0, 1} else ∅ := rfl
private lemma cg_forcedOutage : challengeGrid.forcedOutage = fun j ↦ if j = 1 then {0} else ∅ := rfl
private lemma cg_downtimeWindow :
    challengeGrid.downtimeWindow = fun _ (t : Fin 2) ↦ if (t : ℕ) = 1 then {0} else ∅ := rfl
private lemma cg_uptimeWindow :
    challengeGrid.uptimeWindow = fun _ (t : Fin 2) ↦ if (t : ℕ) = 1 then {0} else ∅ := rfl
private lemma cg_suWindow : challengeGrid.suWindow = fun _ ↦ Finset.univ := rfl
private lemma cg_sdWindow : challengeGrid.sdWindow = fun _ ↦ Finset.univ := rfl
private lemma cg_initStatus : challengeGrid.initStatus = fun j ↦ if j = 1 then 0 else 1 := rfl
private lemma cg_shuntBounds :
    challengeGrid.shuntMin = (fun _ ↦ 0) ∧ challengeGrid.shuntMax = (fun _ ↦ 2) := ⟨rfl, rfl⟩
private lemma cg_tapPhaseBounds :
    challengeGrid.tauMin = (fun _ ↦ 9 / 10) ∧ challengeGrid.tauMax = (fun _ ↦ 11 / 10) ∧
    challengeGrid.phiMin = (fun _ ↦ -(1 / 5)) ∧ challengeGrid.phiMax = (fun _ ↦ 1 / 5) :=
  ⟨rfl, rfl, rfl, rfl⟩
private lemma cg_dcBounds :
    challengeGrid.dcPMax = (fun _ ↦ 10) ∧
    challengeGrid.dcQMinFr = (fun _ ↦ -10) ∧ challengeGrid.dcQMaxFr = (fun _ ↦ 10) ∧
    challengeGrid.dcQMinTo = (fun _ ↦ -10) ∧ challengeGrid.dcQMaxTo = (fun _ ↦ 10) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma cg_vBounds :
    challengeGrid.vMin = (fun _ ↦ 9 / 10) ∧ challengeGrid.vMax = (fun _ ↦ 11 / 10) := ⟨rfl, rfl⟩
private lemma cg_schedMax :
    challengeGrid.suMax = (fun _ _ ↦ 1) ∧ challengeGrid.sdMax = (fun _ _ ↦ 1) := ⟨rfl, rfl⟩
private lemma cg_devBounds :
    challengeGrid.pMin = (fun _ _ ↦ 1) ∧ challengeGrid.pMax = (fun _ _ ↦ 20) ∧
    challengeGrid.qMin = (fun _ _ ↦ -20) ∧ challengeGrid.qMax = (fun _ _ ↦ 20) ∧
    challengeGrid.rsvMax = (fun _ _ ↦ 5) := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma cg_initPower :
    challengeGrid.initPower = fun j ↦ if j = 0 then 12 else if j = 2 then 10 else 0 := rfl
private lemma cg_ramps :
    challengeGrid.rampUp = (fun _ ↦ 20) ∧ challengeGrid.rampDown = (fun _ ↦ 20) ∧
    challengeGrid.rampSu = (fun _ ↦ 10) ∧ challengeGrid.rampSd = (fun _ ↦ 10) :=
  ⟨rfl, rfl, rfl, rfl⟩
private lemma cg_admittances :
    challengeGrid.yShunt = (fun _ ↦ (1 / 10 : ℂ) + (-1 / 2 : ℂ) * Complex.I) ∧
    challengeGrid.ySeries = (fun j ↦
      if j = 6 then (1 / 10 : ℂ) + (-10 : ℂ) * Complex.I else (1 : ℂ) + (-2 : ℂ) * Complex.I) ∧
    challengeGrid.yFrom = (fun j ↦ if j = 5 then (2 / 5 : ℂ) + (37 / 20 : ℂ) * Complex.I else 0) ∧
    challengeGrid.yTo = (fun j ↦ if j = 4 then (2 / 5 : ℂ) + (37 / 20 : ℂ) * Complex.I else 0) ∧
    challengeGrid.bSeries = (fun j ↦ if j = 6 then -10 else -2) := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma cg_busOf :
    challengeGrid.busOf = fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 0 := rfl
private lemma cg_fromToBus :
    challengeGrid.fromBus = (fun j ↦ match j with | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 0 | _ => 0) ∧
    challengeGrid.toBus = (fun j ↦ match j with | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 | _ => 1) :=
  ⟨rfl, rfl⟩
private lemma cg_params :
    challengeGrid.duration = (fun _ ↦ 1) ∧ challengeGrid.reserveFactor = (fun _ ↦ 1 / 5) ∧
    challengeGrid.sMax = (fun _ ↦ 20) ∧ challengeGrid.sMaxCtg = (fun _ ↦ 20) ∧
    challengeGrid.enConst = (fun _ _ ↦ -30) ∧ challengeGrid.enCoeff = (fun _ _ _ ↦ 1) ∧
    challengeGrid.energyDomMin = (fun _ _ ↦ 0) ∧
    challengeGrid.energyDomMax = (fun _ _ ↦ 20) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma cg_costs :
    challengeGrid.rsvCost = (fun _ ↦ 1) ∧ challengeGrid.suCost = (fun _ ↦ 10) ∧
    challengeGrid.sdCost = (fun _ ↦ 5) ∧ challengeGrid.onCost = (fun _ ↦ 2) ∧
    challengeGrid.swCost = 5 ∧
    challengeGrid.energyFn = (fun j _ p ↦ if j = 2 then 60 * p else 20 * p) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cd_v : challengeDecision.v = fun i t ↦ if t = 0 ∧ i = 2 then 9 / 10 else 1 := rfl
private lemma cd_θ :
    challengeDecision.θ = fun i t ↦
      if t = 0 then (match i with | 0 => 0 | 1 => -(Real.pi / 2) | 2 => -(Real.pi / 2))
      else (match i with | 0 => 0 | 1 => Real.pi / 2 | 2 => -(Real.pi / 2)) := rfl
private lemma cd_w :
    challengeDecision.w = fun i t ↦
      if t = 0 then (match i with | 0 => 1 | 1 => -Complex.I | 2 => -(9 / 10 : ℂ) * Complex.I)
      else (match i with | 0 => 1 | 1 => Complex.I | 2 => -Complex.I) := rfl
private lemma cd_busImb :
    challengeDecision.pBus = (fun _ _ ↦ 0) ∧ challengeDecision.qBus = (fun _ _ ↦ 0) ∧
    challengeDecision.sBus = (fun _ _ ↦ 0) := ⟨rfl, rfl, rfl⟩
private lemma cd_pDev :
    challengeDecision.pDev = fun j t ↦
      if t = 0 then (match j with | 0 => 131 / 10 | 2 => 10009 / 1000 | 3 => 1 / 10 | _ => 0)
      else (match j with
        | 0 => 101 / 10 | 1 => 59 / 10 | 2 => 89 / 10 | 3 => 1 / 10 | _ => 0) := rfl
private lemma cd_qDev :
    challengeDecision.qDev = fun j t ↦
      if t = 0 then (match j with | 0 => 1091 / 100 | 2 => -(801 / 100) | 3 => 1 / 2 | _ => 0)
      else (match j with
        | 0 => 129 / 10 | 1 => 9 / 5 | 2 => -(141 / 10) | 3 => 1 / 2 | _ => 0) := rfl
private lemma cd_sDev :
    challengeDecision.sDev = fun j t ↦ if t = 0 then (match j with
        | 0 => (131 / 10 : ℂ) + (1091 / 100 : ℂ) * Complex.I
        | 2 => (10009 / 1000 : ℂ) - (801 / 100 : ℂ) * Complex.I
        | 3 => (1 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I | _ => 0)
      else (match j with
        | 0 => (101 / 10 : ℂ) + (129 / 10 : ℂ) * Complex.I
        | 1 => (59 / 10 : ℂ) + (9 / 5 : ℂ) * Complex.I
        | 2 => (89 / 10 : ℂ) - (141 / 10 : ℂ) * Complex.I
        | 3 => (1 / 10 : ℂ) + (1 / 2 : ℂ) * Complex.I | _ => 0) := rfl
private lemma cd_pFr :
    challengeDecision.pFr = fun j t ↦
      if t = 0 then (match j with | 4 => 3 | 5 => 1 / 2 | 6 => 91 / 10 | 7 => 1 | _ => 0)
      else (match j with | 4 => -1 | 5 => 12 / 5 | 6 => 101 / 10 | 7 => 1 | _ => 0) := rfl
private lemma cd_qFr :
    challengeDecision.qFr = fun j t ↦
      if t = 0 then (match j with | 4 => 1 | 5 => -(33 / 20) | 6 => 991 / 100 | _ => 0)
      else (match j with | 4 => 3 | 5 => 43 / 20 | 6 => 99 / 10 | _ => 0) := rfl
private lemma cd_pTo :
    challengeDecision.pTo = fun j t ↦
      if t = 0 then (match j with
        | 4 => -(3 / 5) | 5 => -(9 / 100) | 6 => -(8919 / 1000) | 7 => -1 | _ => 0)
      else (match j with | 4 => 17 / 5 | 5 => 2 | 6 => -(99 / 10) | 7 => -1 | _ => 0) := rfl
private lemma cd_qTo :
    challengeDecision.qTo = fun j t ↦
      if t = 0 then (match j with | 4 => 23 / 20 | 5 => -(9 / 50) | 6 => 819 / 100 | _ => 0)
      else (match j with | 4 => -(17 / 20) | 5 => 4 | 6 => 101 / 10 | _ => 0) := rfl
private lemma cd_sFr :
    challengeDecision.sFr = fun j t ↦ if t = 0 then (match j with
        | 4 => (3 : ℂ) + Complex.I | 5 => (1 / 2 : ℂ) - (33 / 20 : ℂ) * Complex.I
        | 6 => (91 / 10 : ℂ) + (991 / 100 : ℂ) * Complex.I | 7 => 1 | _ => 0)
      else (match j with
        | 4 => (-1 : ℂ) + (3 : ℂ) * Complex.I | 5 => (12 / 5 : ℂ) + (43 / 20 : ℂ) * Complex.I
        | 6 => (101 / 10 : ℂ) + (99 / 10 : ℂ) * Complex.I | 7 => 1 | _ => 0) := rfl
private lemma cd_sTo :
    challengeDecision.sTo = fun j t ↦ if t = 0 then (match j with
        | 4 => -(3 / 5 : ℂ) + (23 / 20 : ℂ) * Complex.I
        | 5 => -(9 / 100 : ℂ) - (9 / 50 : ℂ) * Complex.I
        | 6 => -(8919 / 1000 : ℂ) + (819 / 100 : ℂ) * Complex.I | 7 => -1 | _ => 0)
      else (match j with
        | 4 => (17 / 5 : ℂ) - (17 / 20 : ℂ) * Complex.I | 5 => (2 : ℂ) + (4 : ℂ) * Complex.I
        | 6 => -(99 / 10 : ℂ) + (101 / 10 : ℂ) * Complex.I | 7 => -1 | _ => 0) := rfl
private lemma cd_tap :
    challengeDecision.tau = (fun _ _ ↦ 1) ∧ challengeDecision.phi = (fun _ _ ↦ 0) ∧
    challengeDecision.nu = (fun _ _ ↦ 1) := ⟨rfl, rfl, rfl⟩
private lemma cd_disc :
    challengeDecision.u = (fun j t ↦ if j = 1 ∧ t = 0 then 0 else 1) ∧
    challengeDecision.uSu = (fun j t ↦ if j = 1 ∧ t = 1 then 1 else 0) ∧
    challengeDecision.uSd = (fun _ _ ↦ 0) := ⟨rfl, rfl, rfl⟩
private lemma cd_rsv :
    challengeDecision.pRsv = (fun j t ↦
      if j = 0 ∧ t = 0 then 3 else if (j = 0 ∨ j = 1) ∧ t = 1 then 2 else 0) ∧
    challengeDecision.pRsvReq = (fun _ t ↦ if t = 0 then 131 / 50 else 101 / 50) ∧
    challengeDecision.pRsvShort = (fun _ _ ↦ 0) := ⟨rfl, rfl, rfl⟩
private lemma cd_ctg :
    challengeDecision.thetaCtg = (fun i t _ ↦
      if t = 0 then (match i with | 0 => 21109 / 2000 | 1 => 5003 / 1000 | 2 => 0)
      else (match i with | 0 => 17 / 2 | 1 => 307 / 60 | 2 => 0)) ∧
    challengeDecision.pCtg = (fun j t _ ↦
      if t = 0 then (match j with | 4 => 11103 / 1000 | 5 => 5003 / 500 | _ => 0)
      else (match j with | 4 => 203 / 30 | 5 => 307 / 30 | _ => 0)) ∧
    challengeDecision.pSlack = (fun t ↦ if t = 0 then 2991 / 1000 else 7) := ⟨rfl, rfl, rfl⟩

private lemma challengeGrid_sets :
    challengeGrid.prDevs = {0, 1} ∧ challengeGrid.csDevs = {2} ∧
    challengeGrid.shDevs = {3} ∧ challengeGrid.acDevs = {4, 5, 6} ∧
    challengeGrid.dcDevs = {7} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext j
      simp only [mem_prDevs, mem_csDevs, mem_shDevs, mem_acDevs, mem_dcDevs]
      fin_cases j <;> decide

private lemma challengeGrid_incidences (i : Fin 3) :
    (challengeGrid.busDevs i = match i with | 0 => {0} | 1 => {1, 3} | 2 => {2}) ∧
    (challengeGrid.fromBranches i = match i with | 0 => {4, 6, 7} | 1 => {5} | 2 => ∅) ∧
    (challengeGrid.toBranches i = match i with | 0 => ∅ | 1 => {4} | 2 => {5, 6, 7}) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;>
    simp only [mem_busDevs, mem_fromBranches, mem_toBranches] <;>
    fin_cases i <;> fin_cases j <;> decide

private lemma challengeGrid_inService :
    challengeGrid.inServiceDevs 0 = {0, 1, 2, 3, 4, 5, 7} := by
  ext j
  rw [mem_inServiceDevs]
  fin_cases j <;> decide

private lemma challengeGrid_zones :
    challengeGrid.prInZone 0 = {0, 1} ∧ challengeGrid.prCsInZone 0 = {0, 1, 2} := by
  refine ⟨?_, ?_⟩ <;> ext j <;> simp only [mem_prInZone, mem_prCsInZone] <;>
    fin_cases j <;> decide

private lemma fin3_path_connected (G : SimpleGraph (Fin 3)) (h01 : G.Adj 0 1)
    (h12 : G.Adj 1 2) : G.Connected := by
  refine ⟨fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b
  exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable, h01.symm.reachable, .refl _,
    h12.reachable, h12.symm.reachable.trans h01.symm.reachable, h12.symm.reachable, .refl _]

private lemma complex_norm_le_20_of_normSq_le {z : ℂ} (hsq : z.re * z.re + z.im * z.im ≤ 400) :
    ‖z‖ ≤ 20 := by
  rw [Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [Complex.normSq_apply]
  linarith

private lemma challenge_acFr (j : Fin 8) (hj : j = 4 ∨ j = 5 ∨ j = 6) (t : Fin 2) :
    challengeDecision.sFr j t = (challengeDecision.u j t : ℂ) *
      acBranchFlow (challengeDecision.w (challengeGrid.fromBus j) t / challengeDecision.nu j t)
        (challengeDecision.w (challengeGrid.toBus j) t)
        (challengeGrid.ySeries j) (challengeGrid.yFrom j) := by
  rw [acBranchFlow_def, cd_sFr, cd_disc.1, cd_w, cd_tap.2.2, cg_fromToBus.1, cg_fromToBus.2,
    cg_admittances.2.1, cg_admittances.2.2.1]
  rcases hj with rfl | rfl | rfl <;> fin_cases t <;> (apply Complex.ext <;> simp <;> norm_num)

private lemma challenge_acTo (j : Fin 8) (hj : j = 4 ∨ j = 5 ∨ j = 6) (t : Fin 2) :
    challengeDecision.sTo j t = (challengeDecision.u j t : ℂ) *
      acBranchFlow (challengeDecision.w (challengeGrid.toBus j) t)
        (challengeDecision.w (challengeGrid.fromBus j) t / challengeDecision.nu j t)
        (challengeGrid.ySeries j) (challengeGrid.yTo j) := by
  rw [acBranchFlow_def, cd_sTo, cd_disc.1, cd_w, cd_tap.2.2, cg_fromToBus.1, cg_fromToBus.2,
    cg_admittances.2.1, cg_admittances.2.2.2.1]
  rcases hj with rfl | rfl | rfl <;> fin_cases t <;> (apply Complex.ext <;> simp <;> norm_num)

private lemma challenge_isCoordinateFeasible :
    IsCoordinateFeasible challengeGrid challengeDecision := by
  rw [isCoordinateFeasible_iff]
  refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun j _ t ↦ ?_⟩
  · rw [cd_w, cd_v, cd_θ]
    fin_cases t <;> fin_cases i <;> (apply Complex.ext; all_goals simp)
  · simp [cd_busImb]
  · rw [mem_nonBranchDevs] at hj
    rw [cd_sDev, cd_pDev, cd_qDev]
    fin_cases j
    any_goals (exfalso; revert hj; decide)
    all_goals fin_cases t <;> (apply Complex.ext; all_goals simp)
  · rw [mem_branchDevs] at hj
    rw [cd_sFr, cd_sTo, cd_pFr, cd_qFr, cd_pTo, cd_qTo]
    fin_cases j
    any_goals (exfalso; revert hj; decide)
    all_goals fin_cases t <;> constructor <;> (apply Complex.ext; all_goals simp)
  · simp [cd_tap]

private lemma challenge_isPowerFlowFeasible :
    IsPowerFlowFeasible challengeGrid challengeDecision := by
  obtain ⟨hpr, hcs, hsh, hac, -⟩ := challengeGrid_sets
  rw [isPowerFlowFeasible_iff]
  refine ⟨fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun i t ↦ ?_⟩
  · rw [hsh, Finset.mem_singleton] at hj
    subst hj
    rw [shuntPower_def, cd_sDev, cg_admittances.1, cd_disc.1, cd_v, cg_busOf]
    fin_cases t <;> apply Complex.ext <;> simp <;> norm_num
  · rw [hac] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact ⟨by simp [cd_tap], challenge_acFr j hj t, challenge_acTo j hj t⟩
  · rw [hcs, hsh, hpr, (challengeGrid_incidences i).1, (challengeGrid_incidences i).2.1,
      (challengeGrid_incidences i).2.2, cd_sDev, cd_sFr, cd_sTo, cd_busImb.2.2]
    fin_cases i
    · have h1 : ({2} ∪ {3} : Finset (Fin 8)) ∩ {0} = ∅ := by decide
      have h2 : ({0, 1} : Finset (Fin 8)) ∩ {0} = {0} := by decide
      rw [h1, h2]
      fin_cases t <;> apply Complex.ext <;> simp <;> norm_num
    · have h1 : ({2} ∪ {3} : Finset (Fin 8)) ∩ {1, 3} = {3} := by decide
      have h2 : ({0, 1} : Finset (Fin 8)) ∩ {1, 3} = {1} := by decide
      rw [h1, h2]
      fin_cases t <;> apply Complex.ext <;> simp <;> norm_num
    · have h1 : ({2} ∪ {3} : Finset (Fin 8)) ∩ {2} = {2} := by decide
      have h2 : ({0, 1} : Finset (Fin 8)) ∩ {2} = ∅ := by decide
      rw [h1, h2]
      fin_cases t <;> apply Complex.ext <;> simp <;> norm_num

private lemma challenge_isDiscreteFeasible :
    IsDiscreteFeasible challengeGrid challengeDecision := by
  obtain ⟨-, -, hsh, -, hdc⟩ := challengeGrid_sets
  rw [isDiscreteFeasible_iff]
  refine ⟨fun j _ t ↦ ?_, fun j _ t ht ↦ ?_, fun j _ t ht ↦ ?_, fun j _ t ↦ ?_,
    fun j _ t ↦ ?_, fun j hj t ↦ ?_, fun _ _ _ ↦ ?_, fun j hj t ↦ ?_, fun i t ↦ ?_⟩
  · rw [cd_disc.1]; fin_cases j <;> fin_cases t <;> simp
  · rw [cg_mustRun] at ht; rw [cd_disc.1]
    fin_cases j
    · fin_cases t <;> simp
    all_goals simp at ht
  · rw [cg_forcedOutage] at ht; rw [cd_disc.1]
    fin_cases j
    · simp at ht
    · have ht0 : t = 0 := by simpa using ht
      subst ht0; simp
    all_goals simp at ht
  · rw [cd_disc.2.1, cd_disc.2.2]; fin_cases j <;> fin_cases t <;> simp
  · fin_cases t
    · rw [prevOrInit_zero, cd_disc.1, cd_disc.2.1, cd_disc.2.2, cg_initStatus]
      fin_cases j <;> simp
    · rw [prevOrInit_succ, cd_disc.1, cd_disc.2.1, cd_disc.2.2]
      fin_cases j <;> simp
  · rw [hsh, Finset.mem_singleton] at hj; subst hj
    rw [cg_shuntBounds.1, cg_shuntBounds.2, cd_disc.1]
    fin_cases t <;> simp
  · rw [cg_tapPhaseBounds.1, cg_tapPhaseBounds.2.1, cg_tapPhaseBounds.2.2.1,
      cg_tapPhaseBounds.2.2.2, cd_tap.1, cd_tap.2.1]
    norm_num
  · rw [hdc, Finset.mem_singleton] at hj; subst hj
    rw [cg_dcBounds.1, cg_dcBounds.2.1, cg_dcBounds.2.2.1, cg_dcBounds.2.2.2.1,
      cg_dcBounds.2.2.2.2, cd_pFr, cd_pTo, cd_qFr, cd_qTo]
    fin_cases t <;> norm_num
  · rw [cg_vBounds.1, cg_vBounds.2, cd_v]
    fin_cases i <;> fin_cases t <;> norm_num

private lemma challenge_isScheduleAndBoundsFeasible :
    IsScheduleFeasible challengeGrid challengeDecision ∧
    IsDeviceBoundFeasible challengeGrid challengeDecision ∧
    IsRampFeasible challengeGrid challengeDecision ∧
    IsReserveFeasible challengeGrid challengeDecision := by
  obtain ⟨hpr, hcs, -, -, -⟩ := challengeGrid_sets
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isScheduleFeasible_iff]
    refine ⟨fun j _ _ _ ↦ ?_, fun j _ _ _ ↦ ?_, fun j _ t ↦ ?_, fun j _ t ↦ ?_⟩
    · rw [cg_suWindow, cg_schedMax.1, cd_disc.2.1, Fin.sum_univ_two]
      fin_cases j <;> simp
    · rw [cg_sdWindow, cg_schedMax.2, cd_disc.2.2]
      simp
    · rw [cg_downtimeWindow, cd_disc.2.1, cd_disc.2.2]
      fin_cases t <;> fin_cases j <;> simp
    · rw [cg_uptimeWindow, cd_disc.2.1, cd_disc.2.2]
      fin_cases t <;> fin_cases j <;> simp
  · rw [isDeviceBoundFeasible_iff]
    intro j hj t; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
    rw [cg_devBounds.1, cg_devBounds.2.1, cg_devBounds.2.2.1, cg_devBounds.2.2.2.1,
      cd_disc.1, cd_pDev, cd_qDev]
    rcases hj with (rfl | rfl) | rfl <;> fin_cases t <;> norm_num
  · rw [isRampFeasible_iff]
    intro j hj t; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
    rw [cg_params.1, cg_ramps.1, cg_ramps.2.1, cg_ramps.2.2.1, cg_ramps.2.2.2, cg_initPower,
      cd_disc.1, cd_disc.2.1, cd_disc.2.2, cd_pDev]
    rcases hj with (rfl | rfl) | rfl <;> fin_cases t <;>
      (first | rw [prevOrInit_zero] | rw [prevOrInit_succ]) <;> norm_num
  · rw [isReserveFeasible_iff]
    rw [cg_devBounds.1, cg_devBounds.2.1, cg_devBounds.2.2.2.2, cd_disc.1, cd_pDev, cd_rsv.1]
    refine ⟨fun j _ t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_⟩
    · fin_cases j <;> fin_cases t <;> norm_num
    · rw [hpr] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> fin_cases t <;> norm_num
    · rw [hcs, Finset.mem_singleton] at hj; subst hj
      fin_cases t <;> norm_num

private lemma challenge_isPostContingencyFeasible :
    IsPostContingencyFeasible challengeGrid challengeDecision := by
  obtain ⟨hpr, hcs, hsh, hac, hdc⟩ := challengeGrid_sets
  rw [isPostContingencyFeasible_iff]
  refine ⟨fun t k j hj ↦ ?_, fun t ↦ ?_, fun i t k ↦ ?_⟩
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [Finset.mem_inter, hac, challengeGrid_inService] at hj
    rw [cd_ctg.2.1, cd_ctg.1, cd_disc.1, cd_tap.2.1, cg_admittances.2.2.2.2,
      cg_fromToBus.1, cg_fromToBus.2]
    fin_cases j
    any_goals (exfalso; revert hj; decide)
    all_goals fin_cases t <;> norm_num
  · rw [hpr, hcs, hsh, cd_ctg.2.2, cd_pDev]
    fin_cases t <;> norm_num
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [hac, hdc, hpr, hcs, hsh, (challengeGrid_incidences i).1,
      (challengeGrid_incidences i).2.1, (challengeGrid_incidences i).2.2,
      challengeGrid_inService, cd_ctg.2.1, cd_ctg.2.2, cd_pDev, cd_pFr, cd_pTo]
    fin_cases i
    · have h1 : ({4, 5, 6} : Finset (Fin 8)) ∩ {4, 6, 7} ∩ {0, 1, 2, 3, 4, 5, 7} = {4} := by
        decide
      have h2 : ({4, 5, 6} : Finset (Fin 8)) ∩ ∅ ∩ {0, 1, 2, 3, 4, 5, 7} = ∅ := by decide
      have h3 : ({0, 1} : Finset (Fin 8)) ∩ {0} = {0} := by decide
      have h4 : ({2} ∪ {3} : Finset (Fin 8)) ∩ {0} = ∅ := by decide
      have h5 : ({7} : Finset (Fin 8)) ∩ {4, 6, 7} ∩ {0, 1, 2, 3, 4, 5, 7} = {7} := by decide
      have h6 : ({7} : Finset (Fin 8)) ∩ ∅ ∩ {0, 1, 2, 3, 4, 5, 7} = ∅ := by decide
      rw [h1, h2, h3, h4, h5, h6]
      fin_cases t <;> · dsimp [challengeGrid]; rw [uniformSlackFactor_def]; norm_num
    · have h1 : ({4, 5, 6} : Finset (Fin 8)) ∩ {5} ∩ {0, 1, 2, 3, 4, 5, 7} = {5} := by decide
      have h2 : ({4, 5, 6} : Finset (Fin 8)) ∩ {4} ∩ {0, 1, 2, 3, 4, 5, 7} = {4} := by decide
      have h3 : ({0, 1} : Finset (Fin 8)) ∩ {1, 3} = {1} := by decide
      have h4 : ({2} ∪ {3} : Finset (Fin 8)) ∩ {1, 3} = {3} := by decide
      have h5 : ({7} : Finset (Fin 8)) ∩ {5} ∩ {0, 1, 2, 3, 4, 5, 7} = ∅ := by decide
      have h6 : ({7} : Finset (Fin 8)) ∩ {4} ∩ {0, 1, 2, 3, 4, 5, 7} = ∅ := by decide
      rw [h1, h2, h3, h4, h5, h6]
      fin_cases t <;> · dsimp [challengeGrid]; rw [uniformSlackFactor_def]; norm_num
    · have h1 : ({4, 5, 6} : Finset (Fin 8)) ∩ ∅ ∩ {0, 1, 2, 3, 4, 5, 7} = ∅ := by decide
      have h2 : ({4, 5, 6} : Finset (Fin 8)) ∩ {5, 6, 7} ∩ {0, 1, 2, 3, 4, 5, 7} = {5} := by
        decide
      have h3 : ({0, 1} : Finset (Fin 8)) ∩ {2} = ∅ := by decide
      have h4 : ({2} ∪ {3} : Finset (Fin 8)) ∩ {2} = {2} := by decide
      have h5 : ({7} : Finset (Fin 8)) ∩ ∅ ∩ {0, 1, 2, 3, 4, 5, 7} = ∅ := by decide
      have h6 : ({7} : Finset (Fin 8)) ∩ {5, 6, 7} ∩ {0, 1, 2, 3, 4, 5, 7} = {7} := by decide
      rw [h1, h2, h3, h4, h5, h6]
      fin_cases t <;> · dsimp [challengeGrid]; rw [uniformSlackFactor_def]; norm_num

private lemma challenge_isConnectedFeasible :
    IsConnectedFeasible challengeGrid challengeDecision := by
  rw [isConnectedFeasible_iff]
  refine ⟨fun t ↦ fin3_path_connected _ ?_ ?_, fun t k ↦ ?_⟩
  · rw [baseActiveGraph_adj]; fin_cases t <;> exact ⟨by decide, 4, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · rw [baseActiveGraph_adj]; fin_cases t <;> exact ⟨by decide, 5, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    refine fin3_path_connected _ ?_ ?_
    · rw [ctgActiveGraph_adj]; fin_cases t <;>
        exact ⟨by decide, 4, Or.inr ⟨rfl, rfl⟩, by decide, rfl⟩
    · rw [ctgActiveGraph_adj]; fin_cases t <;>
        exact ⟨by decide, 5, Or.inr ⟨rfl, rfl⟩, by decide, rfl⟩

private lemma challenge_isZonalAndEnergyFeasible :
    IsZonalReserveConsistent challengeGrid challengeDecision ∧
    IsEnergyDomainFeasible challengeGrid challengeDecision := by
  obtain ⟨hpr, hcs, -, -, -⟩ := challengeGrid_sets
  obtain ⟨hprZ, hprCsZ⟩ := challengeGrid_zones
  constructor
  · rw [isZonalReserveConsistent_iff]
    intro n t
    obtain rfl : n = 0 := Subsingleton.elim n 0
    rw [computedRsvShort_def, computedRsvReq_def, hprZ, hprCsZ, cg_params.2.1, cd_rsv.1,
      cd_rsv.2.1, cd_rsv.2.2, cd_pDev]
    have hne : ({0, 1} : Finset (Fin 8)).Nonempty := by simp
    simp only [hne, ↓reduceDIte]
    rw [Finset.sup'_insert (H := Finset.singleton_nonempty 1), Finset.sup'_singleton]
    fin_cases t <;> norm_num
  · rw [isEnergyDomainFeasible_iff]
    intro j hj t
    rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
    rw [cg_params.2.2.2.2.2.2.1, cg_params.2.2.2.2.2.2.2, cd_pDev]
    rcases hj with (rfl | rfl) | rfl <;> fin_cases t <;> norm_num

end Helpers

/-! ### Main Standing, Feasibility, Connectivity, and Non-Degeneracy Theorems -/

section MainTheorems

/-- `challengeGrid` satisfies all standing network assumptions: uniform slack factors, consistent
susceptances, branch-only contingencies, strictly positive interval durations, passive shunt and
AC-branch admittances, nonnegative cost parameters, and strictly positive penalty coefficients. -/
theorem challengeGrid_standing :
    IsUniformSlack challengeGrid ∧ IsConsistentSusceptance challengeGrid ∧
    IsBranchOutage challengeGrid ∧ IsPositiveDurations challengeGrid ∧
    IsPassiveNetwork challengeGrid ∧ IsNonnegCostParams challengeGrid ∧
    IsPosPenaltyParams challengeGrid := by
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ Or.inl rfl, fun _ ↦ by rw [cg_params.1]; norm_num,
    ?_, ?_, ?_⟩
  · rw [isConsistentSusceptance_iff]
    intro j _
    rw [cg_admittances.2.1, cg_admittances.2.2.2.2]
    fin_cases j <;> simp
  · rw [isPassiveNetwork_iff]
    rw [cg_admittances.1, cg_admittances.2.1, cg_admittances.2.2.1, cg_admittances.2.2.2.1]
    refine ⟨fun _ _ ↦ by norm_num, fun j _ ↦ ⟨?_, ?_, ?_⟩⟩ <;>
      · fin_cases j <;> norm_num
  · rw [isNonnegCostParams_iff]
    rw [cg_costs.1, cg_costs.2.1, cg_costs.2.2.1, cg_costs.2.2.2.1, cg_costs.2.2.2.2.1]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, by dsimp [challengeGrid]; norm_num,
      by dsimp [challengeGrid]; norm_num, by dsimp [challengeGrid]; norm_num,
      by norm_num, by dsimp [challengeGrid]; norm_num,
      fun _ ↦ by dsimp [challengeGrid]; norm_num⟩
  · rw [isPosPenaltyParams_iff]
    exact ⟨by dsimp [challengeGrid]; norm_num, by dsimp [challengeGrid]; norm_num,
      by dsimp [challengeGrid]; norm_num, by dsimp [challengeGrid]; norm_num,
      fun _ ↦ by dsimp [challengeGrid]; norm_num⟩

/-- `challengeDecision` satisfies every level of the GO Competition Challenge 3 feasibility
hierarchy on `challengeGrid`: evaluation feasibility, physical feasibility, and full engineering
feasibility. -/
theorem challengeDecision_isEngineeringFeasible :
    IsEvaluationFeasible challengeGrid challengeDecision ∧
    IsPhysicallyFeasible challengeGrid challengeDecision ∧
    IsEngineeringFeasible challengeGrid challengeDecision := by
  obtain ⟨hsched, hbnd, hramp, hrsv⟩ := challenge_isScheduleAndBoundsFeasible
  obtain ⟨hzrc, hedom⟩ := challenge_isZonalAndEnergyFeasible
  have heval : IsEvaluationFeasible challengeGrid challengeDecision := by
    rw [isEvaluationFeasible_iff]
    exact ⟨challenge_isCoordinateFeasible, challenge_isPowerFlowFeasible,
      challenge_isDiscreteFeasible, hsched, hbnd, hramp, hrsv,
      challenge_isPostContingencyFeasible, challenge_isConnectedFeasible, hzrc, hedom⟩
  have hphys : IsPhysicallyFeasible challengeGrid challengeDecision := by
    rw [isPhysicallyFeasible_iff]
    exact ⟨heval, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨hpr, hcs, -, hac, -⟩ := challengeGrid_sets
  have heng : IsEngineeringFeasible challengeGrid challengeDecision := by
    rw [isEngineeringFeasible_iff]
    refine ⟨hphys, fun j hj t ↦ ?_, fun j hj k t hserv ↦ ?_, fun _ _ ↦ rfl,
      fun j hj _ _ ↦ ?_⟩
    · rw [hac] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [cd_sFr, cd_sTo, cg_params.2.2.1]
      rcases hj with rfl | rfl | rfl <;> fin_cases t <;> constructor <;>
        · apply complex_norm_le_20_of_normSq_le; simp; norm_num
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [hac] at hj
      rw [challengeGrid_inService] at hserv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [cd_ctg.2.1, cd_qFr, cd_qTo, cg_params.2.2.2.1]
      rcases hj with rfl | rfl | rfl
      · fin_cases t <;> · rw [Real.sqrt_le_iff]; norm_num
      · fin_cases t <;> · rw [Real.sqrt_le_iff]; norm_num
      · exact absurd hserv (by decide)
    · rw [hpr, hcs] at hj
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [cg_params.2.2.2.2.1, cg_params.2.2.2.2.2.1, cd_pDev, Fin.sum_univ_two]
      rcases hj with (rfl | rfl) | rfl <;> norm_num
  exact ⟨heval, hphys, heng⟩

/-- `challengeDecision` satisfies `IsACUniformCtgConnected` on `challengeGrid`, with the surviving
AC path `0 -- 1 -- 2` connected and uniform susceptance sign `sgn = 1` under contingency `0`. -/
theorem challengeDecision_isACUniformCtgConnected :
    IsACUniformCtgConnected challengeGrid challengeDecision := by
  rw [isACUniformCtgConnected_iff]
  intro t k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine ⟨fin3_path_connected _ ?_ ?_, 1, Or.inl rfl, fun j _ _ ↦ ?_⟩
  · rw [ctgActiveACGraph_adj]
    fin_cases t <;>
      exact ⟨by decide, 4, rfl, by decide, rfl, by rw [cg_admittances.2.2.2.2]; norm_num, rfl⟩
  · rw [ctgActiveACGraph_adj]
    fin_cases t <;>
      exact ⟨by decide, 5, rfl, by decide, rfl, by rw [cg_admittances.2.2.2.2]; norm_num, rfl⟩
  · rw [cg_admittances.2.2.2.2]; fin_cases j <;> norm_num

/-- Post-contingency DC voltage-angle shift uniqueness and AC branch-flow uniqueness on
`(challengeGrid, challengeDecision)`, instantiated from `existsUniqueShift_postContingencyDC`. -/
theorem challengeDecision_postContingency_uniqueShift :
    ∀ d₁ d₂ : GridDecision (Fin 3) (Fin 8) (Fin 1) (Fin 1) 2,
      d₁.pDev = challengeDecision.pDev → d₁.pFr = challengeDecision.pFr →
      d₁.pTo = challengeDecision.pTo → d₁.u = challengeDecision.u →
      d₁.phi = challengeDecision.phi →
      d₂.pDev = challengeDecision.pDev → d₂.pFr = challengeDecision.pFr →
      d₂.pTo = challengeDecision.pTo → d₂.u = challengeDecision.u →
      d₂.phi = challengeDecision.phi →
      IsPostContingencyFeasible challengeGrid d₁ →
      IsPostContingencyFeasible challengeGrid d₂ →
      ∀ t : Fin 2, ∀ k : Fin 1,
        (∃ c : ℝ, ∀ i : Fin 3, d₂.thetaCtg i t k = d₁.thetaCtg i t k + c) ∧
        ∀ j ∈ challengeGrid.acDevs ∩ challengeGrid.inServiceDevs k,
          d₂.pCtg j t k = d₁.pCtg j t k := by
  have hslack := challengeGrid_standing.1
  have hu : ∀ j ∈ challengeGrid.acDevs, ∀ t : Fin 2,
      challengeDecision.u j t = 0 ∨ challengeDecision.u j t = 1 := by
    intro j hj t
    rw [challengeGrid_sets.2.2.2.1] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [cd_disc.1]
    rcases hj with rfl | rfl | rfl <;> exact Or.inr (by fin_cases t <;> simp)
  have hdc : ∀ j ∈ challengeGrid.dcDevs, ∀ t : Fin 2,
      challengeDecision.pFr j t + challengeDecision.pTo j t = 0 :=
    fun _ hj t ↦ dc_zero_loss_of_isDiscreteFeasible
      ((isEvaluationFeasible_iff _ _).mp challengeDecision_isEngineeringFeasible.1).2.2.1 hj t
  exact (existsUniqueShift_postContingencyDC hslack hu hdc
    challengeDecision_isACUniformCtgConnected).2

/-- Exact market surplus objective value `26277 / 50` of `(challengeGrid, challengeDecision)`. -/
theorem challengeDecision_marketSurplusObj_eq :
    marketSurplusObj challengeGrid challengeDecision = 26277 / 50 := by
  obtain ⟨hpr, hcs, -, hac, -⟩ := challengeGrid_sets
  have heng := challengeDecision_isEngineeringFeasible.2.2
  have hzero := heng.all_penalties_zero
  rw [hzero.2.2.2.2.2.2.2, baseCaseObj_def]
  have hen0 :
      ∑ j ∈ challengeGrid.prDevs ∪ challengeGrid.csDevs,
        ∑ e ∈ challengeGrid.enConstraints j,
          multiEnergyPenalty challengeGrid challengeDecision j e = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun e he ↦ hzero.2.2.2.2.1 j hj e he
  have hbr0 : ∀ t : Fin 2,
      ∑ j ∈ challengeGrid.acDevs, branchOverloadPenalty challengeGrid challengeDecision j t = 0 :=
    fun t ↦ Finset.sum_eq_zero fun j hj ↦ hzero.2.1 j hj t
  have hzr0 : ∀ t : Fin 2,
      ∑ n : Fin 1, zonalReservePenalty challengeGrid challengeDecision n t = 0 :=
    fun t ↦ Finset.sum_eq_zero fun n _ ↦ hzero.2.2.2.1 n t
  have himb0 : ∀ t : Fin 2,
      ∑ i : Fin 3, (pImbalancePenalty challengeGrid challengeDecision i t +
        qImbalancePenalty challengeGrid challengeDecision i t) = 0 :=
    fun t ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [(hzero.1 i t).1, (hzero.1 i t).2, add_zero]
  rw [hen0, sub_zero, Fin.sum_univ_two]
  have hprcs : ({0, 1} ∪ {2} : Finset (Fin 8)) = {0, 1, 2} := by decide
  have ht0 : timeBaseObj challengeGrid challengeDecision 0 = 16577 / 50 := by
    rw [timeBaseObj_def, hcs, hpr, hprcs, Finset.sum_singleton, Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
    have hprev0 : ∀ j : Fin 8,
        prevOrInit (challengeDecision.u j) (challengeGrid.initStatus j) 0 =
          challengeGrid.initStatus j := fun j ↦ by rw [h0, prevOrInit_zero]
    have hsw0 :
        ∑ j ∈ challengeGrid.acDevs,
          (switchingCost challengeGrid challengeDecision j 0 +
            branchOverloadPenalty challengeGrid challengeDecision j 0) = 0 := by
      rw [Finset.sum_add_distrib, hbr0 0, add_zero, hac]
      simp only [switchingCost_def, hprev0]
      simp only [cg_params.1, cg_costs.2.2.2.2.1, cg_initStatus, cd_disc.1]
      norm_num
    rw [hsw0, hzr0 0, himb0 0]
    simp only [energyTerm_def, reserveTerm_def, startupCostTerm_def, shutdownCostTerm_def,
      noLoadCostTerm_def, hprev0]
    simp only [cg_params.1, cg_costs.1, cg_costs.2.1, cg_costs.2.2.1, cg_costs.2.2.2.1,
      cg_costs.2.2.2.2.2, cg_initStatus, cd_pDev, cd_rsv.1, cd_disc.1]
    norm_num
  have ht1 : timeBaseObj challengeGrid challengeDecision 1 = 194 := by
    rw [timeBaseObj_def, hcs, hpr, hprcs, Finset.sum_singleton, Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h1 : (1 : Fin 2) = ⟨0 + 1, by decide⟩ := rfl
    have hprev1 : ∀ j : Fin 8,
        prevOrInit (challengeDecision.u j) (challengeGrid.initStatus j) 1 =
          challengeDecision.u j 0 := fun j ↦ by rw [h1, prevOrInit_succ]; rfl
    have hsw1 :
        ∑ j ∈ challengeGrid.acDevs,
          (switchingCost challengeGrid challengeDecision j 1 +
            branchOverloadPenalty challengeGrid challengeDecision j 1) = 0 := by
      rw [Finset.sum_add_distrib, hbr0 1, add_zero, hac]
      simp only [switchingCost_def, hprev1]
      simp only [cg_params.1, cg_costs.2.2.2.2.1, cd_disc.1]
      norm_num
    rw [hsw1, hzr0 1, himb0 1]
    simp only [energyTerm_def, reserveTerm_def, startupCostTerm_def, shutdownCostTerm_def,
      noLoadCostTerm_def, hprev1]
    simp only [cg_params.1, cg_costs.1, cg_costs.2.1, cg_costs.2.2.1, cg_costs.2.2.2.1,
      cg_costs.2.2.2.2.2, cd_pDev, cd_rsv.1, cd_disc.1]
    norm_num
  rw [ht0, ht1]
  norm_num

/-- Simultaneous non-degeneracy verification on `(challengeGrid, challengeDecision)`:
distinct bus voltage angles, strictly positive AC resistive losses, nonzero lossless DC transfer,
active shunt withdrawal, producer startup with positive startup cost, exact equality of market
surplus and base-case objective with strictly positive surplus, and ensemble score attainment. -/
theorem challengeWitness_nontrivial_features :
    challengeDecision.θ 0 0 ≠ challengeDecision.θ 1 0 ∧
    0 < ∑ j ∈ challengeGrid.acDevs,
      (challengeDecision.pFr j 0 + challengeDecision.pTo j 0) ∧
    (challengeDecision.pFr 7 0 ≠ 0 ∧
      challengeDecision.pFr 7 0 + challengeDecision.pTo 7 0 = 0) ∧
    (challengeDecision.u 3 0 ≠ 0 ∧ challengeDecision.sDev 3 0 ≠ 0) ∧
    (challengeDecision.uSu 1 1 = 1 ∧
      0 < startupCostTerm challengeGrid challengeDecision 1 1) ∧
    (marketSurplusObj challengeGrid challengeDecision =
        baseCaseObj challengeGrid challengeDecision ∧
      0 < marketSurplusObj challengeGrid challengeDecision ∧
      solverScore challengeGrid challengeDecision =
        ensembleScore challengeGrid (fun _ : Fin 1 ↦ challengeDecision)) := by
  have heval := challengeDecision_isEngineeringFeasible.1
  have heng := challengeDecision_isEngineeringFeasible.2.2
  have hθ : challengeDecision.θ 0 0 ≠ challengeDecision.θ 1 0 := by
    rw [cd_θ]
    intro h
    dsimp only at h
    simp only [↓reduceIte] at h
    linarith [Real.pi_pos]
  have hac_loss :
      0 < ∑ j ∈ challengeGrid.acDevs,
        (challengeDecision.pFr j 0 + challengeDecision.pTo j 0) := by
    rw [challengeGrid_sets.2.2.2.1, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      cd_pFr, cd_pTo]
    norm_num
  have hdc_nonzero :
      challengeDecision.pFr 7 0 ≠ 0 ∧
        challengeDecision.pFr 7 0 + challengeDecision.pTo 7 0 = 0 := by
    rw [cd_pFr, cd_pTo]
    norm_num
  have hshunt : challengeDecision.u 3 0 ≠ 0 ∧ challengeDecision.sDev 3 0 ≠ 0 := by
    refine ⟨by rw [cd_disc.1]; simp, fun h ↦ ?_⟩
    have hre := congrArg Complex.re h
    rw [cd_sDev] at hre
    norm_num at hre
  have hstartup :
      challengeDecision.uSu 1 1 = 1 ∧
        0 < startupCostTerm challengeGrid challengeDecision 1 1 := by
    refine ⟨rfl, ?_⟩
    rw [startupCostTerm_def]
    have h1 : (1 : Fin 2) = ⟨0 + 1, by decide⟩ := rfl
    rw [h1, prevOrInit_succ, cg_costs.2.1, cd_disc.1]
    norm_num
  have hms_eq :
      marketSurplusObj challengeGrid challengeDecision =
        baseCaseObj challengeGrid challengeDecision :=
    heng.all_penalties_zero.2.2.2.2.2.2.2
  have hms_pos : 0 < marketSurplusObj challengeGrid challengeDecision := by
    rw [challengeDecision_marketSurplusObj_eq]
    norm_num
  have hens :
      solverScore challengeGrid challengeDecision =
        ensembleScore challengeGrid (fun _ : Fin 1 ↦ challengeDecision) := by
    obtain ⟨s, -, -, hs_eq⟩ :=
      exists_ensembleSol_attains (fun _ : Fin 1 ↦ challengeDecision) ⟨0, heval⟩
    exact hs_eq
  exact ⟨hθ, hac_loss, hdc_nonzero, hshunt, hstartup, hms_eq, hms_pos, hens⟩

end MainTheorems

end Papers.arxiv_2411_12033
