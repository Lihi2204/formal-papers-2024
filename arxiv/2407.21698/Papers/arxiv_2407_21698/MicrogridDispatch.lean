

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun
   Xu, "Long-Term Energy Management for Microgrid with Hybrid Hydrogen-Battery Energy Storage: A
   Prediction-Free Coordinated Optimization Framework", arXiv:2407.21698v2,
   https://arxiv.org/abs/2407.21698v2, DOI: https://doi.org/10.1016/j.apenergy.2024.124485.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_21698.HydrogenStorage

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Period Microgrid Dispatch, Storage Priority, and Online Corrective Subproblems

Formalizes the island microgrid hybrid hydrogen–battery energy storage (H-BES) dispatch problems
from Section 3 (`\eqref{object}`–`\eqref{P1}`), Appendix A (`\label{priority}`,
`\eqref{storage priority}`–`\eqref{costcompare}`), Section 4.3 (`\eqref{P2}`), and Section 4.4(2)
(`(\mathbf{P}_3)` `\eqref{P3}`–`\eqref{lanfun}`) of Qi–Huang–Fan–Xu (`arXiv:2407.21698`).

## Main declarations

- **Microgrid dispatch records and objectives**: `Papers.arxiv_2407_21698.MicrogridParams`,
  `Papers.arxiv_2407_21698.MicrogridUncertainty`, `Papers.arxiv_2407_21698.MicrogridSchedule`,
  `Papers.arxiv_2407_21698.microgridStageCost`, `Papers.arxiv_2407_21698.microgridTotalCost`,
  `Papers.arxiv_2407_21698.microgridOnlineStageObj`,
  `Papers.arxiv_2407_21698.microgridOnlineTotalObj`.
- **Feasibility and optimality (Eqs. (13), (14), (16))**:
  `Papers.arxiv_2407_21698.IsBatteryFeasible`, `Papers.arxiv_2407_21698.IsMicrogridFeasible`,
  `Papers.arxiv_2407_21698.IsMicrogridOptimal`,
  `Papers.arxiv_2407_21698.IsMicrogridFixedSegFeasible`,
  `Papers.arxiv_2407_21698.IsMicrogridFeasible.toFixedSeg`,
  `Papers.arxiv_2407_21698.convex_isMicrogridFixedSegFeasible`.
- **Appendix A storage dispatch priority**:
  `Papers.arxiv_2407_21698.hbesCostMixture`, `Papers.arxiv_2407_21698.hbes_priority_cost_lt`,
  `Papers.arxiv_2407_21698.singlePeriod_battery_priority_of_headroom`,
  `Papers.arxiv_2407_21698.not_isMicrogridOptimal_of_discharge_headroom`,
  `Papers.arxiv_2407_21698.twoPeriod_hydrogen_strictly_better_witness`.
- **Euclidean single-period online dispatch objective, constraints & Lagrangian (Eq. (16),
  Eqs. (17a)–(17b))**:
  `Papers.arxiv_2407_21698.microgridOnlineVecObj`,
  `Papers.arxiv_2407_21698.microgridOnlineVecSubgrad`,
  `Papers.arxiv_2407_21698.convexOn_microgridOnlineVecObj`,
  `Papers.arxiv_2407_21698.microgridOnlineVecSubgrad_mem_hilbertSubdiff`,
  `Papers.arxiv_2407_21698.norm_microgridOnlineVecSubgrad_le`,
  `Papers.arxiv_2407_21698.microgridPeriodConstraints`,
  `Papers.arxiv_2407_21698.convexOn_microgridPeriodConstraints`,
  `Papers.arxiv_2407_21698.continuousOn_microgridPeriodConstraints`,
  `Papers.arxiv_2407_21698.microgridLagrangian`,
  `Papers.arxiv_2407_21698.convexOn_microgridLagrangian`,
  `Papers.arxiv_2407_21698.microgridLagrangian_isMinOn_le_feasible`,
  `Papers.arxiv_2407_21698.microgridLagrangian_isMinOn_eq_of_complSlackness`.
- **Concrete Table-2-scale witness**: `Papers.arxiv_2407_21698.microgridBenchmarkParams`,
  `Papers.arxiv_2407_21698.microgridBenchmarkUncertainty`,
  `Papers.arxiv_2407_21698.microgridBenchmarkSchedule`,
  `Papers.arxiv_2407_21698.microgridBenchmark_feasible`.

## Source correspondence

From `LDES.tex`:

- Section 3 (Eqs. (7)–(13)): `Papers.arxiv_2407_21698.microgridStageCost`,
  `Papers.arxiv_2407_21698.microgridTotalCost`, `Papers.arxiv_2407_21698.IsBatteryFeasible`,
  `Papers.arxiv_2407_21698.IsMicrogridFeasible`, `Papers.arxiv_2407_21698.IsMicrogridOptimal`
  (note that Eq. (12) in `LDES.tex` writes `P_t^G` alongside Eqs. (8a)–(8b) on `P_t^D`;
  `IsMicrogridFeasible` formalizes both faithfully as written).
- Section 4.3 (Eq. (14)): `Papers.arxiv_2407_21698.IsMicrogridOptimal` applied to
  historical scenario realizations.
- Section 4.4(2) (Eq. (16), Eqs. (17a)–(17b)):
  `Papers.arxiv_2407_21698.microgridOnlineStageObj`,
  `Papers.arxiv_2407_21698.microgridOnlineTotalObj`,
  `Papers.arxiv_2407_21698.IsMicrogridFixedSegFeasible`,
  `Papers.arxiv_2407_21698.microgridOnlineVecObj`,
  `Papers.arxiv_2407_21698.microgridPeriodConstraints`,
  `Papers.arxiv_2407_21698.microgridLagrangian`,
  `Papers.arxiv_2407_21698.microgridLagrangian_isMinOn_le_feasible`.
- Appendix A: `Papers.arxiv_2407_21698.hbesCostMixture`,
  `Papers.arxiv_2407_21698.hbes_priority_cost_lt`,
  `Papers.arxiv_2407_21698.singlePeriod_battery_priority_of_headroom`,
  `Papers.arxiv_2407_21698.not_isMicrogridOptimal_of_discharge_headroom`.
-/

@[expose] public section

open Optimization
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2407_21698

/-! ### Microgrid parameters, uncertainty trajectories, and dispatch schedules -/

/-- Parameter specification for the microgrid with hybrid hydrogen–battery energy storage (H-BES)
and diesel generator. -/
@[ext]
structure MicrogridParams (P : ℕ) where
  /-- Piecewise-linear hydrogen storage parameters. -/
  h2 : HydrogenStorageParams P
  /-- Battery charging efficiency $\eta^{\mathrm{B,c}}$. -/
  batEtaC : ℝ
  /-- Battery discharging efficiency $\eta^{\mathrm{B,d}}$. -/
  batEtaD : ℝ
  /-- Battery self-discharge rate $\varepsilon$. -/
  batSelfDis : ℝ
  /-- Lower battery SoC bound $\underline{E}^{\mathrm{B}}$. -/
  batSocMin : ℝ
  /-- Upper battery SoC bound $\overline{E}^{\mathrm{B}}$. -/
  batSocMax : ℝ
  /-- Upper battery power bound $\overline{P}^{\mathrm{B}}$. -/
  batPowerMax : ℝ
  /-- Minimum diesel generator output $\underline{P}^{\mathrm{D}}$. -/
  dgPowerMin : ℝ
  /-- Maximum diesel generator output $\overline{P}^{\mathrm{D}}$. -/
  dgPowerMax : ℝ
  /-- Diesel generator downward ramp limit $RD^{\mathrm{D}}$. -/
  dgRampDown : ℝ
  /-- Diesel generator upward ramp limit $RU^{\mathrm{D}}$. -/
  dgRampUp : ℝ
  /-- Load curtailment penalty price $c^{\mathrm{L}}$. -/
  cL : ℝ
  /-- Diesel generator fuel price $c^{\mathrm{D}}$. -/
  cD : ℝ
  /-- Battery marginal discharge cost $c^{\mathrm{B}}$. -/
  cB : ℝ
  /-- Hydrogen storage marginal discharge cost $c^{\mathrm{H}}$. -/
  cH : ℝ
  /-- Reference-tracking penalty coefficient $\varphi$. -/
  phi : ℝ

/-- Exogenous microgrid uncertainty trajectory: grid feeder cap, electrical load demand,
available renewable generation, and external hydrogen demand. -/
@[ext]
structure MicrogridUncertainty where
  /-- Maximum main-grid import power $\overline{P}_t^{\mathrm{G}}$ (`0` in island mode). -/
  feederCap : ℕ → ℝ
  /-- Electrical load power $\xi_t^{\mathrm{L}}$. -/
  loadDemand : ℕ → ℝ
  /-- Available renewable power $\xi_t^{\mathrm{R}}$. -/
  resAvail : ℕ → ℝ
  /-- External industrial hydrogen demand $E_t^{\mathrm{H,L}}$. -/
  h2Demand : ℕ → ℝ

/-- Microgrid decision trajectory combining hydrogen storage, battery storage, diesel generation,
grid feeder import, dispatched RES, and load curtailment. -/
@[ext]
structure MicrogridSchedule (P : ℕ) where
  /-- Hydrogen storage schedule. -/
  h2 : HydrogenSchedule P
  /-- Battery state of charge $E_t^{\mathrm{B}}$. -/
  batSoc : ℕ → ℝ
  /-- Battery charging power $P_t^{\mathrm{B,c}}$. -/
  batPowerC : ℕ → ℝ
  /-- Battery discharging power $P_t^{\mathrm{B,d}}$. -/
  batPowerD : ℕ → ℝ
  /-- Diesel generator power $P_t^{\mathrm{D}}$. -/
  dgPower : ℕ → ℝ
  /-- Load curtailment power $P_t^{\mathrm{L}}$. -/
  loadCurtail : ℕ → ℝ
  /-- Dispatched renewable power $P_t^{\mathrm{R}}$. -/
  resDispatch : ℕ → ℝ
  /-- Main-grid feeder import power $P_t^{\mathrm{G}}$. -/
  feederPower : ℕ → ℝ

/-! ### Stage and multi-period costs (`\eqref{object}`) -/

/-- Single-period microgrid operational cost
$C_t^{\mathrm{L}} + C_t^{\mathrm{D}} + C_t^{\mathrm{B}} + C_t^{\mathrm{H}}$. -/
def microgridStageCost {P : ℕ} (spec : MicrogridParams P) (sched : MicrogridSchedule P)
    (t : ℕ) : ℝ :=
  (spec.cL * sched.loadCurtail t + spec.cD * sched.dgPower t +
    spec.cB * sched.batPowerD t + spec.cH * sched.h2.powerD t) * spec.h2.dt

theorem microgridStageCost_def {P : ℕ} (spec : MicrogridParams P) (sched : MicrogridSchedule P)
    (t : ℕ) :
    microgridStageCost spec sched t =
      (spec.cL * sched.loadCurtail t + spec.cD * sched.dgPower t +
        spec.cB * sched.batPowerD t + spec.cH * sched.h2.powerD t) * spec.h2.dt :=
  rfl

/-- Total multi-period operational cost $G(\bm{x}, \bm{\xi})$ over `T` periods. -/
def microgridTotalCost {P : ℕ} (spec : MicrogridParams P) (sched : MicrogridSchedule P)
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, microgridStageCost spec sched t

theorem microgridTotalCost_def {P : ℕ} (spec : MicrogridParams P) (sched : MicrogridSchedule P)
    (T : ℕ) :
    microgridTotalCost spec sched T = ∑ t ∈ Finset.range T, microgridStageCost spec sched t :=
  rfl

@[simp, grind =]
theorem microgridTotalCost_zero {P : ℕ} (spec : MicrogridParams P) (sched : MicrogridSchedule P) :
    microgridTotalCost spec sched 0 = 0 := by
  simp [microgridTotalCost_def]

/-- Nonnegativity of `microgridStageCost` when prices, dispatch powers, and `dt` are nonnegative.
-/
theorem microgridStageCost_nonneg {P : ℕ} (spec : MicrogridParams P) (sched : MicrogridSchedule P)
    (t : ℕ) (hdt : 0 ≤ spec.h2.dt) (hcL : 0 ≤ spec.cL) (hcD : 0 ≤ spec.cD)
    (hcB : 0 ≤ spec.cB) (hcH : 0 ≤ spec.cH) (hpL : 0 ≤ sched.loadCurtail t)
    (hpD : 0 ≤ sched.dgPower t) (hpB : 0 ≤ sched.batPowerD t)
    (hpH : 0 ≤ sched.h2.powerD t) :
    0 ≤ microgridStageCost spec sched t := by
  rw [microgridStageCost_def]
  positivity

/-- Reference-guided online stage objective
$G_t(\bm{x}_t, \bm{\xi}_t) + \varphi (E_t^{\mathrm{H}} - E_t^{\mathrm{H,R}})^2$. -/
def microgridOnlineStageObj {P : ℕ} (spec : MicrogridParams P) (eRef : ℕ → ℝ)
    (sched : MicrogridSchedule P) (t : ℕ) : ℝ :=
  microgridStageCost spec sched t + spec.phi * (sched.h2.soc t - eRef t) ^ 2

theorem microgridOnlineStageObj_def {P : ℕ} (spec : MicrogridParams P) (eRef : ℕ → ℝ)
    (sched : MicrogridSchedule P) (t : ℕ) :
    microgridOnlineStageObj spec eRef sched t =
      microgridStageCost spec sched t + spec.phi * (sched.h2.soc t - eRef t) ^ 2 :=
  rfl

/-- Total reference-guided online objective over `T` periods. -/
def microgridOnlineTotalObj {P : ℕ} (spec : MicrogridParams P) (eRef : ℕ → ℝ)
    (sched : MicrogridSchedule P) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, microgridOnlineStageObj spec eRef sched t

theorem microgridOnlineTotalObj_def {P : ℕ} (spec : MicrogridParams P) (eRef : ℕ → ℝ)
    (sched : MicrogridSchedule P) (T : ℕ) :
    microgridOnlineTotalObj spec eRef sched T =
      ∑ t ∈ Finset.range T, microgridOnlineStageObj spec eRef sched t :=
  rfl

/-! ### Battery and full microgrid feasibility (`\eqref{battery}`–`\eqref{P2}`) -/

/-- Battery energy storage constraints over horizon `T`. -/
structure IsBatteryFeasible {P : ℕ} (spec : MicrogridParams P) (sched : MicrogridSchedule P)
    (T : ℕ) : Prop where
  /-- Battery SoC dynamics with self-discharge. -/
  bat_soc_step : ∀ t < T,
    sched.batSoc (t + 1) = (1 - spec.batSelfDis * spec.h2.dt) * sched.batSoc t +
      spec.h2.dt * (spec.batEtaC * sched.batPowerC t - sched.batPowerD t / spec.batEtaD)
  /-- Battery SoC limits. -/
  bat_soc_bounds : ∀ t ≤ T, spec.batSocMin ≤ sched.batSoc t ∧ sched.batSoc t ≤ spec.batSocMax
  /-- Battery cycle sustainability `sched.batSoc 0 ≤ sched.batSoc T`. -/
  bat_soc_cycle : sched.batSoc 0 ≤ sched.batSoc T
  /-- Battery charging power bounds. -/
  bat_powerC_bounds : ∀ t < T, 0 ≤ sched.batPowerC t ∧ sched.batPowerC t ≤ spec.batPowerMax
  /-- Battery discharging power bounds. -/
  bat_powerD_bounds : ∀ t < T, 0 ≤ sched.batPowerD t ∧ sched.batPowerD t ≤ spec.batPowerMax

/-- Full MILP microgrid dispatch feasibility over horizon `T`. -/
structure IsMicrogridFeasible {P : ℕ} (spec : MicrogridParams P) (unc : MicrogridUncertainty)
    (sched : MicrogridSchedule P) (T : ℕ) : Prop where
  /-- Piecewise-linear hydrogen storage constraints. -/
  h2_feasible : IsHydrogenStorageFeasible spec.h2 sched.h2 T unc.h2Demand
  /-- Battery storage constraints. -/
  bat_feasible : IsBatteryFeasible spec sched T
  /-- Diesel generator output limits. -/
  dg_bounds : ∀ t < T, spec.dgPowerMin ≤ sched.dgPower t ∧ sched.dgPower t ≤ spec.dgPowerMax
  /-- Diesel generator ramping limits. -/
  dg_ramp : ∀ t, t + 1 < T →
    -spec.dgRampDown ≤ sched.dgPower (t + 1) - sched.dgPower t ∧
      sched.dgPower (t + 1) - sched.dgPower t ≤ spec.dgRampUp
  /-- Load curtailment bounds. -/
  load_curtail_bounds : ∀ t < T, 0 ≤ sched.loadCurtail t ∧ sched.loadCurtail t ≤ unc.loadDemand t
  /-- Dispatched renewable power bounds. -/
  res_dispatch_bounds : ∀ t < T, 0 ≤ sched.resDispatch t ∧ sched.resDispatch t ≤ unc.resAvail t
  /-- Grid feeder power bounds. -/
  feeder_bounds : ∀ t < T, 0 ≤ sched.feederPower t ∧ sched.feederPower t ≤ unc.feederCap t
  /-- Microgrid power balance. -/
  power_balance : ∀ t < T,
    sched.feederPower t + sched.resDispatch t + (sched.batPowerD t - sched.batPowerC t) +
      (sched.h2.powerD t - sched.h2.powerC t) + sched.loadCurtail t = unc.loadDemand t

/-- Global deterministic optimality predicate for multi-period microgrid dispatch. -/
def IsMicrogridOptimal {P : ℕ} (spec : MicrogridParams P) (unc : MicrogridUncertainty)
    (sched : MicrogridSchedule P) (T : ℕ) : Prop :=
  IsMicrogridFeasible spec unc sched T ∧
    ∀ sched', IsMicrogridFeasible spec unc sched' T →
      microgridTotalCost spec sched T ≤ microgridTotalCost spec sched' T

theorem isMicrogridOptimal_def {P : ℕ} (spec : MicrogridParams P) (unc : MicrogridUncertainty)
    (sched : MicrogridSchedule P) (T : ℕ) :
    IsMicrogridOptimal spec unc sched T =
      (IsMicrogridFeasible spec unc sched T ∧
        ∀ sched', IsMicrogridFeasible spec unc sched' T →
          microgridTotalCost spec sched T ≤ microgridTotalCost spec sched' T) :=
  rfl

@[simp, grind =]
theorem isMicrogridOptimal_iff {P : ℕ} (spec : MicrogridParams P) (unc : MicrogridUncertainty)
    (sched : MicrogridSchedule P) (T : ℕ) :
    IsMicrogridOptimal spec unc sched T ↔
      (IsMicrogridFeasible spec unc sched T ∧
        ∀ sched', IsMicrogridFeasible spec unc sched' T →
          microgridTotalCost spec sched T ≤ microgridTotalCost spec sched' T) :=
  Iff.rfl

/-- Fixed-segment convex relaxation of microgrid feasibility when hydrogen segments `segC, segD`
are fixed. -/
def IsMicrogridFixedSegFeasible {P : ℕ} (spec : MicrogridParams P) (unc : MicrogridUncertainty)
    (segC segD : ℕ → Fin P) (T : ℕ) (sched : MicrogridSchedule P) : Prop :=
  IsHydrogenStorageFixedSegFeasible spec.h2 segC segD T unc.h2Demand
      sched.h2.soc sched.h2.powerC sched.h2.powerD ∧
    IsBatteryFeasible spec sched T ∧
    (∀ t < T, spec.dgPowerMin ≤ sched.dgPower t ∧ sched.dgPower t ≤ spec.dgPowerMax) ∧
    (∀ t, t + 1 < T →
      -spec.dgRampDown ≤ sched.dgPower (t + 1) - sched.dgPower t ∧
        sched.dgPower (t + 1) - sched.dgPower t ≤ spec.dgRampUp) ∧
    (∀ t < T, 0 ≤ sched.loadCurtail t ∧ sched.loadCurtail t ≤ unc.loadDemand t) ∧
    (∀ t < T, 0 ≤ sched.resDispatch t ∧ sched.resDispatch t ≤ unc.resAvail t) ∧
    (∀ t < T, 0 ≤ sched.feederPower t ∧ sched.feederPower t ≤ unc.feederCap t) ∧
    (∀ t < T,
      sched.feederPower t + sched.resDispatch t + (sched.batPowerD t - sched.batPowerC t) +
        (sched.h2.powerD t - sched.h2.powerC t) + sched.loadCurtail t = unc.loadDemand t)

theorem isMicrogridFixedSegFeasible_def {P : ℕ} (spec : MicrogridParams P)
    (unc : MicrogridUncertainty) (segC segD : ℕ → Fin P) (T : ℕ)
    (sched : MicrogridSchedule P) :
    IsMicrogridFixedSegFeasible spec unc segC segD T sched =
      (IsHydrogenStorageFixedSegFeasible spec.h2 segC segD T unc.h2Demand
          sched.h2.soc sched.h2.powerC sched.h2.powerD ∧
        IsBatteryFeasible spec sched T ∧
        (∀ t < T, spec.dgPowerMin ≤ sched.dgPower t ∧ sched.dgPower t ≤ spec.dgPowerMax) ∧
        (∀ t, t + 1 < T →
          -spec.dgRampDown ≤ sched.dgPower (t + 1) - sched.dgPower t ∧
            sched.dgPower (t + 1) - sched.dgPower t ≤ spec.dgRampUp) ∧
        (∀ t < T, 0 ≤ sched.loadCurtail t ∧ sched.loadCurtail t ≤ unc.loadDemand t) ∧
        (∀ t < T, 0 ≤ sched.resDispatch t ∧ sched.resDispatch t ≤ unc.resAvail t) ∧
        (∀ t < T, 0 ≤ sched.feederPower t ∧ sched.feederPower t ≤ unc.feederCap t) ∧
        (∀ t < T,
          sched.feederPower t + sched.resDispatch t + (sched.batPowerD t - sched.batPowerC t) +
            (sched.h2.powerD t - sched.h2.powerC t) + sched.loadCurtail t = unc.loadDemand t)) :=
  rfl

@[simp, grind =]
theorem isMicrogridFixedSegFeasible_iff {P : ℕ} (spec : MicrogridParams P)
    (unc : MicrogridUncertainty) (segC segD : ℕ → Fin P) (T : ℕ)
    (sched : MicrogridSchedule P) :
    IsMicrogridFixedSegFeasible spec unc segC segD T sched ↔
      (IsHydrogenStorageFixedSegFeasible spec.h2 segC segD T unc.h2Demand
          sched.h2.soc sched.h2.powerC sched.h2.powerD ∧
        IsBatteryFeasible spec sched T ∧
        (∀ t < T, spec.dgPowerMin ≤ sched.dgPower t ∧ sched.dgPower t ≤ spec.dgPowerMax) ∧
        (∀ t, t + 1 < T →
          -spec.dgRampDown ≤ sched.dgPower (t + 1) - sched.dgPower t ∧
            sched.dgPower (t + 1) - sched.dgPower t ≤ spec.dgRampUp) ∧
        (∀ t < T, 0 ≤ sched.loadCurtail t ∧ sched.loadCurtail t ≤ unc.loadDemand t) ∧
        (∀ t < T, 0 ≤ sched.resDispatch t ∧ sched.resDispatch t ≤ unc.resAvail t) ∧
        (∀ t < T, 0 ≤ sched.feederPower t ∧ sched.feederPower t ≤ unc.feederCap t) ∧
        (∀ t < T,
          sched.feederPower t + sched.resDispatch t + (sched.batPowerD t - sched.batPowerC t) +
            (sched.h2.powerD t - sched.h2.powerC t) + sched.loadCurtail t = unc.loadDemand t)) :=
  Iff.rfl

/-- Every MILP-feasible microgrid schedule (`P ≥ 1`) induces a fixed-segment-feasible trajectory
along its uniquely activated hydrogen efficiency segments. -/
theorem IsMicrogridFeasible.toFixedSeg {P : ℕ} (hP : 0 < P) {spec : MicrogridParams P}
    {unc : MicrogridUncertainty} {sched : MicrogridSchedule P} {T : ℕ}
    (hfeas : IsMicrogridFeasible spec unc sched T) :
    ∃ segC segD : ℕ → Fin P, IsMicrogridFixedSegFeasible spec unc segC segD T sched := by
  obtain ⟨segC, segD, hfix⟩ := hfeas.h2_feasible.toFixedSeg hP
  exact ⟨segC, segD, hfix, hfeas.bat_feasible, hfeas.dg_bounds, hfeas.dg_ramp,
    hfeas.load_curtail_bounds, hfeas.res_dispatch_bounds, hfeas.feeder_bounds, hfeas.power_balance⟩

/-- Convexity of the fixed-segment microgrid feasible set in the trajectory coordinates
`(batSoc, batPowerC, batPowerD, dgPower, loadCurtail, resDispatch, feederPower)` together with
`(h2.soc, h2.powerC, h2.powerD)` (specifically, convex combinations of two fixed-segment-feasible
schedules remain fixed-segment-feasible). -/
theorem convex_isMicrogridFixedSegFeasible {P : ℕ} (spec : MicrogridParams P)
    (unc : MicrogridUncertainty) (segC segD : ℕ → Fin P) (T : ℕ)
    {s₁ s₂ : MicrogridSchedule P}
    (hs₁ : IsMicrogridFixedSegFeasible spec unc segC segD T s₁)
    (hs₂ : IsMicrogridFixedSegFeasible spec unc segC segD T s₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let sMix : MicrogridSchedule P :=
      { h2 :=
          { soc := fun t ↦ a * s₁.h2.soc t + b * s₂.h2.soc t
            powerC := fun t ↦ a * s₁.h2.powerC t + b * s₂.h2.powerC t
            powerD := fun t ↦ a * s₁.h2.powerD t + b * s₂.h2.powerD t
            segPowerC := fun t p ↦ a * s₁.h2.segPowerC t p + b * s₂.h2.segPowerC t p
            segPowerD := fun t p ↦ a * s₁.h2.segPowerD t p + b * s₂.h2.segPowerD t p
            segBinC := fun t p ↦ a * s₁.h2.segBinC t p + b * s₂.h2.segBinC t p
            segBinD := fun t p ↦ a * s₁.h2.segBinD t p + b * s₂.h2.segBinD t p
            hC := fun t ↦ a * s₁.h2.hC t + b * s₂.h2.hC t
            hD := fun t ↦ a * s₁.h2.hD t + b * s₂.h2.hD t }
        batSoc := fun t ↦ a * s₁.batSoc t + b * s₂.batSoc t
        batPowerC := fun t ↦ a * s₁.batPowerC t + b * s₂.batPowerC t
        batPowerD := fun t ↦ a * s₁.batPowerD t + b * s₂.batPowerD t
        dgPower := fun t ↦ a * s₁.dgPower t + b * s₂.dgPower t
        loadCurtail := fun t ↦ a * s₁.loadCurtail t + b * s₂.loadCurtail t
        resDispatch := fun t ↦ a * s₁.resDispatch t + b * s₂.resDispatch t
        feederPower := fun t ↦ a * s₁.feederPower t + b * s₂.feederPower t }
    IsMicrogridFixedSegFeasible spec unc segC segD T sMix := by
  have hconvH2 := convex_isHydrogenStorageFixedSegFeasible spec.h2 segC segD T unc.h2Demand
  have hm₁ : (s₁.h2.soc, s₁.h2.powerC, s₁.h2.powerD) ∈
      {triple : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) |
        IsHydrogenStorageFixedSegFeasible spec.h2 segC segD T unc.h2Demand
          triple.1 triple.2.1 triple.2.2} := hs₁.1
  have hm₂ : (s₂.h2.soc, s₂.h2.powerC, s₂.h2.powerD) ∈
      {triple : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) |
        IsHydrogenStorageFixedSegFeasible spec.h2 segC segD T unc.h2Demand
          triple.1 triple.2.1 triple.2.2} := hs₂.1
  have hh2 := hconvH2 hm₁ hm₂ ha hb hab
  obtain ⟨hbat1, hdg1, hramp1, hload1, hres1, hfeed1, hbal1⟩ := hs₁.2
  obtain ⟨hbat2, hdg2, hramp2, hload2, hres2, hfeed2, hbal2⟩ := hs₂.2
  refine ⟨hh2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only
      rw [hbat1.bat_soc_step t ht, hbat2.bat_soc_step t ht]
      ring
    · dsimp only
      have hmin : spec.batSocMin = a * spec.batSocMin + b * spec.batSocMin := by
        rw [← add_mul, hab, one_mul]
      have hmax : spec.batSocMax = a * spec.batSocMax + b * spec.batSocMax := by
        rw [← add_mul, hab, one_mul]
      exact ⟨by nlinarith [(hbat1.bat_soc_bounds t ht).1, (hbat2.bat_soc_bounds t ht).1],
        by nlinarith [(hbat1.bat_soc_bounds t ht).2, (hbat2.bat_soc_bounds t ht).2]⟩
    · dsimp only
      nlinarith [hbat1.bat_soc_cycle, hbat2.bat_soc_cycle]
    · dsimp only
      have hmax : spec.batPowerMax = a * spec.batPowerMax + b * spec.batPowerMax := by
        rw [← add_mul, hab, one_mul]
      exact ⟨by nlinarith [(hbat1.bat_powerC_bounds t ht).1, (hbat2.bat_powerC_bounds t ht).1],
        by nlinarith [(hbat1.bat_powerC_bounds t ht).2, (hbat2.bat_powerC_bounds t ht).2]⟩
    · dsimp only
      have hmax : spec.batPowerMax = a * spec.batPowerMax + b * spec.batPowerMax := by
        rw [← add_mul, hab, one_mul]
      exact ⟨by nlinarith [(hbat1.bat_powerD_bounds t ht).1, (hbat2.bat_powerD_bounds t ht).1],
        by nlinarith [(hbat1.bat_powerD_bounds t ht).2, (hbat2.bat_powerD_bounds t ht).2]⟩
  · intro t ht
    dsimp only
    have hmin : spec.dgPowerMin = a * spec.dgPowerMin + b * spec.dgPowerMin := by
      rw [← add_mul, hab, one_mul]
    have hmax : spec.dgPowerMax = a * spec.dgPowerMax + b * spec.dgPowerMax := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hdg1 t ht).1, (hdg2 t ht).1],
      by nlinarith [(hdg1 t ht).2, (hdg2 t ht).2]⟩
  · intro t ht
    dsimp only
    have hdown : -spec.dgRampDown = a * (-spec.dgRampDown) + b * (-spec.dgRampDown) := by
      rw [← add_mul, hab, one_mul]
    have hup : spec.dgRampUp = a * spec.dgRampUp + b * spec.dgRampUp := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hramp1 t ht).1, (hramp2 t ht).1],
      by nlinarith [(hramp1 t ht).2, (hramp2 t ht).2]⟩
  · intro t ht
    dsimp only
    have hl : unc.loadDemand t = a * unc.loadDemand t + b * unc.loadDemand t := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hload1 t ht).1, (hload2 t ht).1],
      by nlinarith [(hload1 t ht).2, (hload2 t ht).2]⟩
  · intro t ht
    dsimp only
    have hr : unc.resAvail t = a * unc.resAvail t + b * unc.resAvail t := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hres1 t ht).1, (hres2 t ht).1],
      by nlinarith [(hres1 t ht).2, (hres2 t ht).2]⟩
  · intro t ht
    dsimp only
    have hf : unc.feederCap t = a * unc.feederCap t + b * unc.feederCap t := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hfeed1 t ht).1, (hfeed2 t ht).1],
      by nlinarith [(hfeed1 t ht).2, (hfeed2 t ht).2]⟩
  · intro t ht
    dsimp only
    calc
      (a * s₁.feederPower t + b * s₂.feederPower t) +
          (a * s₁.resDispatch t + b * s₂.resDispatch t) +
          ((a * s₁.batPowerD t + b * s₂.batPowerD t) -
            (a * s₁.batPowerC t + b * s₂.batPowerC t)) +
          ((a * s₁.h2.powerD t + b * s₂.h2.powerD t) -
            (a * s₁.h2.powerC t + b * s₂.h2.powerC t)) +
          (a * s₁.loadCurtail t + b * s₂.loadCurtail t)
        = a * (s₁.feederPower t + s₁.resDispatch t + (s₁.batPowerD t - s₁.batPowerC t) +
            (s₁.h2.powerD t - s₁.h2.powerC t) + s₁.loadCurtail t) +
          b * (s₂.feederPower t + s₂.resDispatch t + (s₂.batPowerD t - s₂.batPowerC t) +
            (s₂.h2.powerD t - s₂.h2.powerC t) + s₂.loadCurtail t) := by ring
      _ = a * unc.loadDemand t + b * unc.loadDemand t := by rw [hbal1 t ht, hbal2 t ht]
      _ = unc.loadDemand t := by rw [← add_mul, hab, one_mul]

/-! ### Appendix A: Storage dispatch priority (`\label{priority}`) -/

/-- Mixed battery–hydrogen discharge cost `(cB * ρ * pB + cH * (1 - ρ) * pH) * dt`. -/
def hbesCostMixture (cB cH pB pH dt ρ : ℝ) : ℝ :=
  (cB * ρ * pB + cH * (1 - ρ) * pH) * dt

theorem hbesCostMixture_def (cB cH pB pH dt ρ : ℝ) :
    hbesCostMixture cB cH pB pH dt ρ = (cB * ρ * pB + cH * (1 - ρ) * pH) * dt :=
  rfl

/-- **Hybrid storage cost-dominance lemma**: when `cB < cH`, `0 < dt`, `ρ < 1`, `0 < pH`, and
`pB = ρ * pB + (1 - ρ) * pH`, pure battery discharge is strictly cheaper than a convex
battery–hydrogen mixture. -/
theorem hbes_priority_cost_lt {cB cH pB pH dt ρ : ℝ}
    (hc : cB < cH) (hdt : 0 < dt) (hρ : ρ < 1) (hpH : 0 < pH)
    (hpe : pB = ρ * pB + (1 - ρ) * pH) :
    cB * pB * dt < hbesCostMixture cB cH pB pH dt ρ := by
  rw [hbesCostMixture_def]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hdiff : hbesCostMixture cB cH pB pH dt ρ - cB * pB * dt =
      (cH - cB) * (1 - ρ) * pH * dt := by
    rw [hbesCostMixture_def]
    calc
      (cB * ρ * pB + cH * (1 - ρ) * pH) * dt - cB * pB * dt
          = (cB * ρ * pB + cH * (1 - ρ) * pH) * dt -
              cB * (ρ * pB + (1 - ρ) * pH) * dt := by rw [← hpe]
      _ = (cH - cB) * (1 - ρ) * pH * dt := by ring
  have hpos : 0 < (cH - cB) * (1 - ρ) * pH * dt := by positivity
  rw [hbesCostMixture_def] at hdiff
  linarith

private noncomputable def shiftedDischargeSchedule {P : ℕ} (spec : MicrogridParams P)
    (sched : MicrogridSchedule P) (t : ℕ) (p₀ : Fin P) (δ : ℝ) : MicrogridSchedule P :=
  let r : ℝ := 1 - spec.batSelfDis * spec.h2.dt
  let ΔE : ℝ := spec.h2.dt * δ / spec.batEtaD
  let Δh : ℝ := spec.h2.slopeD p₀ * δ
  { h2 :=
      { soc := fun τ ↦ if τ ≤ t then sched.h2.soc τ else sched.h2.soc τ + spec.h2.dt * Δh
        powerC := sched.h2.powerC
        powerD := fun τ ↦ if τ = t then sched.h2.powerD t - δ else sched.h2.powerD τ
        segPowerC := sched.h2.segPowerC
        segPowerD := fun τ p ↦
          if τ = t ∧ p = p₀ then sched.h2.segPowerD t p₀ - δ else sched.h2.segPowerD τ p
        segBinC := sched.h2.segBinC
        segBinD := sched.h2.segBinD
        hC := sched.h2.hC
        hD := fun τ ↦ if τ = t then sched.h2.hD t - Δh else sched.h2.hD τ }
    batSoc := fun τ ↦ if τ ≤ t then sched.batSoc τ else sched.batSoc τ - r ^ (τ - (t + 1)) * ΔE
    batPowerC := sched.batPowerC
    batPowerD := fun τ ↦ if τ = t then sched.batPowerD t + δ else sched.batPowerD τ
    dgPower := sched.dgPower
    loadCurtail := sched.loadCurtail
    resDispatch := sched.resDispatch
    feederPower := sched.feederPower }

private lemma isHydrogenStorageFeasible_shiftedDischargeSchedule {P : ℕ}
    {spec : MicrogridParams P} {unc : MicrogridUncertainty} {sched : MicrogridSchedule P}
    {T t : ℕ} (hfeas : IsMicrogridFeasible spec unc sched T) (ht : t < T)
    (hdt : 0 < spec.h2.dt) {δ : ℝ} (hδ : 0 < δ) (hh2_pow : δ ≤ sched.h2.powerD t)
    {p₀ : Fin P} (hp₀_bin1 : sched.h2.segBinD t p₀ = 1)
    (hp₀_pow : sched.h2.powerD t = sched.h2.segPowerD t p₀)
    (hp₀_max : sched.h2.powerD t ≤ spec.h2.pMax p₀)
    (hslp_nn : 0 ≤ spec.h2.slopeD p₀)
    (hh2_cap : ∀ τ, t < τ → τ ≤ T → sched.h2.soc τ + spec.h2.dt * spec.h2.slopeD p₀ * δ ≤
      spec.h2.eMax) :
    IsHydrogenStorageFeasible spec.h2 (shiftedDischargeSchedule spec sched t p₀ δ).h2 T
      unc.h2Demand := by
  let Δh : ℝ := spec.h2.slopeD p₀ * δ
  have hΔh_nn : 0 ≤ Δh := mul_nonneg hslp_nn hδ.le
  refine ⟨?_, ?_, ?_, hfeas.h2_feasible.pwl_charge, ?_, hfeas.h2_feasible.sum_powerC, ?_,
    hfeas.h2_feasible.bin_charge, hfeas.h2_feasible.bin_discharge,
    hfeas.h2_feasible.segPowerC_bounds, ?_⟩
  · intro τ hτ
    have horig := hfeas.h2_feasible.soc_step τ hτ
    dsimp only [shiftedDischargeSchedule]
    rcases lt_trichotomy τ t with hlt | rfl | hgt
    · have h1 : τ + 1 ≤ t := hlt
      simp only [hlt.le, ↓reduceIte, h1, hlt.ne, horig]
    · have h1 : ¬ (τ + 1 ≤ τ) := by omega
      simp only [le_rfl, ↓reduceIte, h1]
      rw [horig]; ring
    · have h1 : ¬ (τ ≤ t) := by omega
      have h2 : ¬ (τ + 1 ≤ t) := by omega
      simp only [h1, ↓reduceIte, h2, hgt.ne']
      rw [horig]; ring
  · intro τ hτ
    have horig := hfeas.h2_feasible.soc_bounds τ hτ
    dsimp only [shiftedDischargeSchedule]
    split_ifs with hτt
    · exact horig
    · have hgt : t < τ := Nat.lt_of_not_ge hτt
      have hdtΔh : 0 ≤ spec.h2.dt * Δh := mul_nonneg hdt.le hΔh_nn
      exact ⟨by linarith [horig.1], by rw [← mul_assoc]; exact hh2_cap τ hgt hτ⟩
  · dsimp only [shiftedDischargeSchedule]
    have hT_gt : ¬ (T ≤ t) := by omega
    simp only [Nat.zero_le, ↓reduceIte, hT_gt]
    have hdtΔh : 0 ≤ spec.h2.dt * Δh := mul_nonneg hdt.le hΔh_nn
    linarith [hfeas.h2_feasible.soc_cycle]
  · intro τ hτ
    have horig := hfeas.h2_feasible.pwl_discharge τ hτ
    dsimp only [shiftedDischargeSchedule]
    by_cases hτt : τ = t
    · subst hτt
      simp only [↓reduceIte, true_and]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀), horig,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hsum_eq :
          ∑ p ∈ Finset.univ.erase p₀,
            (spec.h2.slopeD p * (if p = p₀ then sched.h2.segPowerD τ p₀ - δ
              else sched.h2.segPowerD τ p) + spec.h2.interceptD p * sched.h2.segBinD τ p) =
          ∑ p ∈ Finset.univ.erase p₀,
            (spec.h2.slopeD p * sched.h2.segPowerD τ p +
              spec.h2.interceptD p * sched.h2.segBinD τ p) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [(Finset.mem_erase.mp hp).1, ↓reduceIte]
      rw [hsum_eq]
      simp only [↓reduceIte]
      ring
    · simp only [hτt, false_and, ↓reduceIte, horig]
  · intro τ hτ
    have horig := hfeas.h2_feasible.sum_powerD τ hτ
    dsimp only [shiftedDischargeSchedule]
    by_cases hτt : τ = t
    · subst hτt
      simp only [↓reduceIte, true_and]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀), horig,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hsum_eq :
          ∑ p ∈ Finset.univ.erase p₀,
            (if p = p₀ then sched.h2.segPowerD τ p₀ - δ else sched.h2.segPowerD τ p) =
          ∑ p ∈ Finset.univ.erase p₀, sched.h2.segPowerD τ p := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [(Finset.mem_erase.mp hp).1, ↓reduceIte]
      rw [hsum_eq]
      simp only [↓reduceIte]; ring
    · simp only [hτt, false_and, ↓reduceIte, horig]
  · intro τ hτ p
    have horig := hfeas.h2_feasible.segPowerD_bounds τ hτ p
    dsimp only [shiftedDischargeSchedule]
    by_cases hcond : τ = t ∧ p = p₀
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [hp₀_bin1, mul_one]
      exact ⟨by linarith [hp₀_pow], by linarith [hp₀_pow, hp₀_max]⟩
    · simp only [hcond, ↓reduceIte]; exact horig

private lemma isBatteryFeasible_shiftedDischargeSchedule {P : ℕ} {spec : MicrogridParams P}
    {unc : MicrogridUncertainty} {sched : MicrogridSchedule P} {T t : ℕ}
    (hfeas : IsMicrogridFeasible spec unc sched T) (ht : t < T)
    (hdt : 0 < spec.h2.dt) (hηD : 0 < spec.batEtaD)
    (hself0 : 0 ≤ 1 - spec.batSelfDis * spec.h2.dt)
    (hself1 : 1 - spec.batSelfDis * spec.h2.dt ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hbat_pow : sched.batPowerD t + δ ≤ spec.batPowerMax)
    (hbat_soc : ∀ τ, t < τ → τ ≤ T →
      spec.batSocMin + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc τ)
    (hbat_cyc : sched.batSoc 0 + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc T)
    (p₀ : Fin P) :
    IsBatteryFeasible spec (shiftedDischargeSchedule spec sched t p₀ δ) T := by
  let r : ℝ := 1 - spec.batSelfDis * spec.h2.dt
  let ΔE : ℝ := spec.h2.dt * δ / spec.batEtaD
  have hΔE_nn : 0 ≤ ΔE := by dsimp only [ΔE]; positivity
  have hr_pow_bounds : ∀ k : ℕ, 0 ≤ r ^ k ∧ r ^ k ≤ 1 := fun k ↦
    ⟨pow_nonneg hself0 k, pow_le_one₀ hself0 hself1⟩
  refine ⟨?_, ?_, ?_, hfeas.bat_feasible.bat_powerC_bounds, ?_⟩
  · intro τ hτ
    have horig := hfeas.bat_feasible.bat_soc_step τ hτ
    dsimp only [shiftedDischargeSchedule]
    rcases lt_trichotomy τ t with hlt | rfl | hgt
    · have h1 : τ + 1 ≤ t := hlt
      simp only [hlt.le, ↓reduceIte, h1, hlt.ne, horig]
    · have h1 : ¬ (τ + 1 ≤ τ) := by omega
      simp only [le_rfl, ↓reduceIte, h1, Nat.sub_self, pow_zero, one_mul]
      have hdiv : (sched.batPowerD τ + δ) / spec.batEtaD =
          sched.batPowerD τ / spec.batEtaD + δ / spec.batEtaD := add_div _ _ _
      rw [horig, hdiv]
      ring
    · have h1 : ¬ (τ ≤ t) := by omega
      have h2 : ¬ (τ + 1 ≤ t) := by omega
      have hexp : τ + 1 - (t + 1) = (τ - (t + 1)) + 1 := by omega
      simp only [h1, ↓reduceIte, h2, hgt.ne', hexp, pow_succ']
      rw [horig]
      ring
  · intro τ hτ
    have horig := hfeas.bat_feasible.bat_soc_bounds τ hτ
    dsimp only [shiftedDischargeSchedule]
    split_ifs with hτt
    · exact horig
    · have hgt : t < τ := Nat.lt_of_not_ge hτt
      obtain ⟨hr0, hr1⟩ := hr_pow_bounds (τ - (t + 1))
      have hmul0 : 0 ≤ r ^ (τ - (t + 1)) * ΔE := mul_nonneg hr0 hΔE_nn
      have hmul1 : r ^ (τ - (t + 1)) * ΔE ≤ ΔE := by
        simpa using mul_le_mul_of_nonneg_right hr1 hΔE_nn
      exact ⟨by linarith [hbat_soc τ hgt hτ], by linarith [horig.2]⟩
  · dsimp only [shiftedDischargeSchedule]
    have hT_gt : ¬ (T ≤ t) := by omega
    simp only [Nat.zero_le, ↓reduceIte, hT_gt]
    have hr1 : r ^ (T - (t + 1)) * ΔE ≤ ΔE := by
      simpa using mul_le_mul_of_nonneg_right (hr_pow_bounds (T - (t + 1))).2 hΔE_nn
    linarith
  · intro τ hτ
    have horig := hfeas.bat_feasible.bat_powerD_bounds τ hτ
    dsimp only [shiftedDischargeSchedule]
    split_ifs with hτt
    · subst hτt; exact ⟨by linarith [horig.1], hbat_pow⟩
    · exact horig

private lemma isMicrogridFeasible_shiftedDischargeSchedule {P : ℕ} {spec : MicrogridParams P}
    {unc : MicrogridUncertainty} {sched : MicrogridSchedule P} {T t : ℕ}
    (hfeas : IsMicrogridFeasible spec unc sched T) (ht : t < T)
    (hdt : 0 < spec.h2.dt) (hηD : 0 < spec.batEtaD)
    (hself0 : 0 ≤ 1 - spec.batSelfDis * spec.h2.dt)
    (hself1 : 1 - spec.batSelfDis * spec.h2.dt ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hh2_pow : δ ≤ sched.h2.powerD t)
    (hbat_pow : sched.batPowerD t + δ ≤ spec.batPowerMax)
    (hbat_soc : ∀ τ, t < τ → τ ≤ T →
      spec.batSocMin + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc τ)
    (hbat_cyc : sched.batSoc 0 + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc T)
    {p₀ : Fin P} (hp₀_bin1 : sched.h2.segBinD t p₀ = 1)
    (hp₀_pow : sched.h2.powerD t = sched.h2.segPowerD t p₀)
    (hp₀_max : sched.h2.powerD t ≤ spec.h2.pMax p₀)
    (hslp_nn : 0 ≤ spec.h2.slopeD p₀)
    (hh2_cap : ∀ τ, t < τ → τ ≤ T → sched.h2.soc τ + spec.h2.dt * spec.h2.slopeD p₀ * δ ≤
      spec.h2.eMax) :
    IsMicrogridFeasible spec unc (shiftedDischargeSchedule spec sched t p₀ δ) T := by
  refine ⟨isHydrogenStorageFeasible_shiftedDischargeSchedule hfeas ht hdt hδ hh2_pow hp₀_bin1
      hp₀_pow hp₀_max hslp_nn hh2_cap,
    isBatteryFeasible_shiftedDischargeSchedule hfeas ht hdt hηD hself0 hself1 hδ hbat_pow hbat_soc
      hbat_cyc p₀,
    hfeas.dg_bounds, hfeas.dg_ramp, hfeas.load_curtail_bounds, hfeas.res_dispatch_bounds,
    hfeas.feeder_bounds, fun τ hτ ↦ ?_⟩
  have horig := hfeas.power_balance τ hτ
  dsimp only [shiftedDischargeSchedule]
  by_cases hτt : τ = t
  · subst hτt; simp only [↓reduceIte]; linarith
  · simp only [hτt, ↓reduceIte, horig]

/-- **Single-period battery discharge priority**: if at period `t < T` a feasible schedule uses at
least `δ > 0` hydrogen discharge (`δ ≤ sched.h2.powerD t`), `cB < cH`, `0 < Δt`, `0 < batEtaD`,
`0 ≤ 1 - batSelfDis * Δt ≤ 1`, the battery has discharge-power and SoC headroom
(`batPowerD t + δ ≤ batPowerMax`, `batSocMin + Δt * δ / batEtaD ≤ batSoc τ` for `t < τ ≤ T`,
and `batSoc 0 + Δt * δ / batEtaD ≤ batSoc T`), and every active hydrogen discharge segment `p`
satisfies `0 ≤ slopeD p` with tank SoC headroom, then constructing the shifted schedule explicitly
reduces `microgridTotalCost` while preserving full MILP feasibility. -/
theorem singlePeriod_battery_priority_of_headroom {P : ℕ} {spec : MicrogridParams P}
    {unc : MicrogridUncertainty} {sched : MicrogridSchedule P} {T t : ℕ}
    (hfeas : IsMicrogridFeasible spec unc sched T) (ht : t < T)
    (hc : spec.cB < spec.cH) (hdt : 0 < spec.h2.dt)
    (hηD : 0 < spec.batEtaD) (hself0 : 0 ≤ 1 - spec.batSelfDis * spec.h2.dt)
    (hself1 : 1 - spec.batSelfDis * spec.h2.dt ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hh2_pow : δ ≤ sched.h2.powerD t)
    (hbat_pow : sched.batPowerD t + δ ≤ spec.batPowerMax)
    (hbat_soc : ∀ τ, t < τ → τ ≤ T →
      spec.batSocMin + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc τ)
    (hbat_cyc : sched.batSoc 0 + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc T)
    (hh2_seg : ∀ p : Fin P, sched.h2.segBinD t p = 1 →
      0 ≤ spec.h2.slopeD p ∧
        ∀ τ, t < τ → τ ≤ T → sched.h2.soc τ + spec.h2.dt * spec.h2.slopeD p * δ ≤ spec.h2.eMax) :
    ∃ sched' : MicrogridSchedule P,
      IsMicrogridFeasible spec unc sched' T ∧
        microgridTotalCost spec sched' T < microgridTotalCost spec sched T := by
  obtain ⟨p₀, ⟨hp₀_bin1, _, _, hp₀_pow, _, hp₀_max, _⟩, _⟩ :=
    hfeas.h2_feasible.collapse_discharge ht
  obtain ⟨hslp_nn, hh2_cap⟩ := hh2_seg p₀ hp₀_bin1
  let sched' := shiftedDischargeSchedule spec sched t p₀ δ
  have hfeas' : IsMicrogridFeasible spec unc sched' T :=
    isMicrogridFeasible_shiftedDischargeSchedule hfeas ht hdt hηD hself0 hself1 hδ hh2_pow
      hbat_pow hbat_soc hbat_cyc hp₀_bin1 hp₀_pow hp₀_max hslp_nn hh2_cap
  refine ⟨sched', hfeas', ?_⟩
  have hstage : microgridStageCost spec sched' t < microgridStageCost spec sched t := by
    rw [microgridStageCost_def, microgridStageCost_def]
    dsimp only [sched', shiftedDischargeSchedule]
    simp only [↓reduceIte]
    have hdiff : (spec.cL * sched.loadCurtail t + spec.cD * sched.dgPower t +
          spec.cB * (sched.batPowerD t + δ) + spec.cH * (sched.h2.powerD t - δ)) * spec.h2.dt -
        (spec.cL * sched.loadCurtail t + spec.cD * sched.dgPower t +
          spec.cB * sched.batPowerD t + spec.cH * sched.h2.powerD t) * spec.h2.dt =
        -((spec.cH - spec.cB) * δ * spec.h2.dt) := by ring
    have hpos : 0 < (spec.cH - spec.cB) * δ * spec.h2.dt := by positivity
    linarith
  have ht_mem : t ∈ Finset.range T := Finset.mem_range.mpr ht
  have hsum1 := Finset.add_sum_erase (Finset.range T) (microgridStageCost spec sched') ht_mem
  have hsum2 := Finset.add_sum_erase (Finset.range T) (microgridStageCost spec sched) ht_mem
  have herase : ∑ τ ∈ (Finset.range T).erase t, microgridStageCost spec sched' τ =
      ∑ τ ∈ (Finset.range T).erase t, microgridStageCost spec sched τ := by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hτ
    rw [microgridStageCost_def, microgridStageCost_def]
    dsimp only [sched', shiftedDischargeSchedule]
    simp only [hne, ↓reduceIte]
  rw [microgridTotalCost_def, microgridTotalCost_def, ← hsum1, ← hsum2, herase]
  linarith

/-- Corollary of `singlePeriod_battery_priority_of_headroom`: any feasible schedule that still has
positive hydrogen-to-battery discharge headroom at some `t < T` cannot be globally optimal for
`IsMicrogridOptimal`. -/
theorem not_isMicrogridOptimal_of_discharge_headroom {P : ℕ} {spec : MicrogridParams P}
    {unc : MicrogridUncertainty} {sched : MicrogridSchedule P} {T t : ℕ}
    (hfeas : IsMicrogridFeasible spec unc sched T) (ht : t < T)
    (hc : spec.cB < spec.cH) (hdt : 0 < spec.h2.dt)
    (hηD : 0 < spec.batEtaD) (hself0 : 0 ≤ 1 - spec.batSelfDis * spec.h2.dt)
    (hself1 : 1 - spec.batSelfDis * spec.h2.dt ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hh2_pow : δ ≤ sched.h2.powerD t)
    (hbat_pow : sched.batPowerD t + δ ≤ spec.batPowerMax)
    (hbat_soc : ∀ τ, t < τ → τ ≤ T →
      spec.batSocMin + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc τ)
    (hbat_cyc : sched.batSoc 0 + spec.h2.dt * δ / spec.batEtaD ≤ sched.batSoc T)
    (hh2_seg : ∀ p : Fin P, sched.h2.segBinD t p = 1 →
      0 ≤ spec.h2.slopeD p ∧
        ∀ τ, t < τ → τ ≤ T → sched.h2.soc τ + spec.h2.dt * spec.h2.slopeD p * δ ≤ spec.h2.eMax) :
    ¬ IsMicrogridOptimal spec unc sched T := by
  rintro ⟨_, hmin⟩
  obtain ⟨sched', hfeas', hlt⟩ := singlePeriod_battery_priority_of_headroom hfeas ht hc hdt hηD
    hself0 hself1 hδ hh2_pow hbat_pow hbat_soc hbat_cyc hh2_seg
  exact hlt.not_ge (hmin sched' hfeas')

/-- Concrete 2-period witness showing multi-period necessity of hydrogen storage: when battery
capacity cannot supply all net demand without load curtailment (`cL = 5` vs `cH = 0.03`), a feasible
multi-period schedule activating hydrogen discharge (`powerD = 20` kW) strictly outperforms every
battery-only schedule that never discharges hydrogen. -/
theorem twoPeriod_hydrogen_strictly_better_witness :
    let spec : MicrogridParams 1 :=
      { h2 :=
          { dt := 1, eMin := 0, eMax := 100, pMin := ![0], pMax := ![50],
            slopeC := ![0.02], interceptC := ![0], slopeD := ![0.05], interceptD := ![0] }
        batEtaC := 1, batEtaD := 1, batSelfDis := 0, batSocMin := 0, batSocMax := 10,
        batPowerMax := 10, dgPowerMin := 0, dgPowerMax := 0, dgRampDown := 0, dgRampUp := 0,
        cL := 5, cD := 0.3, cB := 0.02, cH := 0.03, phi := 0 }
    let unc : MicrogridUncertainty :=
      { feederCap := fun _ ↦ 0, loadDemand := fun t ↦ if t = 0 then 20 else 0,
        resAvail := fun t ↦ if t = 0 then 0 else 50, h2Demand := fun _ ↦ 0 }
    ∃ schedH2 : MicrogridSchedule 1,
      IsMicrogridFeasible spec unc schedH2 2 ∧
      ∀ schedNoH2 : MicrogridSchedule 1,
        IsMicrogridFeasible spec unc schedNoH2 2 →
        (∀ t < 2, schedNoH2.h2.powerD t = 0) →
        microgridTotalCost spec schedH2 2 < microgridTotalCost spec schedNoH2 2 := by
  let spec : MicrogridParams 1 :=
    { h2 :=
        { dt := 1, eMin := 0, eMax := 100, pMin := ![0], pMax := ![50],
          slopeC := ![0.02], interceptC := ![0], slopeD := ![0.05], interceptD := ![0] }
      batEtaC := 1, batEtaD := 1, batSelfDis := 0, batSocMin := 0, batSocMax := 10,
      batPowerMax := 10, dgPowerMin := 0, dgPowerMax := 0, dgRampDown := 0, dgRampUp := 0,
      cL := 5, cD := 0.3, cB := 0.02, cH := 0.03, phi := 0 }
  let unc : MicrogridUncertainty :=
    { feederCap := fun _ ↦ 0, loadDemand := fun t ↦ if t = 0 then 20 else 0,
      resAvail := fun t ↦ if t = 0 then 0 else 50, h2Demand := fun _ ↦ 0 }
  let schedH2 : MicrogridSchedule 1 :=
    { h2 :=
        { soc := fun t ↦ match t with | 0 => 1 | 1 => 0 | _ => 1
          powerC := fun t ↦ if t = 0 then 0 else 50
          powerD := fun t ↦ if t = 0 then 20 else 0
          segPowerC := fun t _ ↦ if t = 0 then 0 else 50
          segPowerD := fun t _ ↦ if t = 0 then 20 else 0
          segBinC := fun _ _ ↦ 1
          segBinD := fun _ _ ↦ 1
          hC := fun t ↦ if t = 0 then 0 else 1
          hD := fun t ↦ if t = 0 then 1 else 0 }
      batSoc := fun _ ↦ 0, batPowerC := fun _ ↦ 0, batPowerD := fun _ ↦ 0,
      dgPower := fun _ ↦ 0, loadCurtail := fun _ ↦ 0,
      resDispatch := fun t ↦ if t = 0 then 0 else 50, feederPower := fun _ ↦ 0 }
  refine ⟨schedH2, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; interval_cases t <;> simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
    · simp [schedH2]
    · intro t ht
      interval_cases t
      · simp [schedH2]
      · simp [schedH2]; norm_num
    · intro t ht
      interval_cases t
      · simp [schedH2]; norm_num
      · simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
    · intro _ _; refine ⟨fun _ ↦ by simp [schedH2], by simp [schedH2]⟩
    · intro _ _; refine ⟨fun _ ↦ by simp [schedH2], by simp [schedH2]⟩
    · intro t ht _; interval_cases t <;> simp [schedH2]
    · intro t ht _
      interval_cases t
      · simp [schedH2]; norm_num
      · simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
    · intro t _; simp [schedH2]
    · simp [schedH2]
    · intro _ _; simp [schedH2]
    · intro _ _; simp [schedH2]
    · intro _ _; simp [schedH2]
    · intro _ _; simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
    · intro t ht; interval_cases t <;> simp [schedH2]
  · intro schedNoH2 hfeas0 hnoH2
    have hcostH2 : microgridTotalCost spec schedH2 2 = 0.6 := by
      rw [microgridTotalCost_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp [microgridStageCost_def, spec, schedH2]
      norm_num
    have hbal0 := hfeas0.power_balance 0 (by norm_num)
    have hfeed0 := hfeas0.feeder_bounds 0 (by norm_num)
    have hres0 := hfeas0.res_dispatch_bounds 0 (by norm_num)
    have hbatD0 := hfeas0.bat_feasible.bat_powerD_bounds 0 (by norm_num)
    have hbatC0 := hfeas0.bat_feasible.bat_powerC_bounds 0 (by norm_num)
    have h2C0 : 0 ≤ schedNoH2.h2.powerC 0 := by
      obtain ⟨p₀, hp₀, -⟩ := hfeas0.h2_feasible.collapse_charge (by norm_num : 0 < 2)
      have hmin : 0 ≤ spec.h2.pMin p₀ := by fin_cases p₀; simp [spec]
      linarith [hp₀.2.2.2.2.1]
    have h2D0 := hnoH2 0 (by norm_num)
    simp only [↓reduceIte] at hbal0 hfeed0 hres0
    have hcurt_ge : 10 ≤ schedNoH2.loadCurtail 0 := by linarith
    have hstage0 : 50 ≤ microgridStageCost spec schedNoH2 0 := by
      rw [microgridStageCost_def]
      have hdg0 := (hfeas0.dg_bounds 0 (by norm_num)).1
      simp only [spec, h2D0, mul_zero, add_zero, mul_one] at hdg0 ⊢
      nlinarith [hbatD0.1]
    have hstage1 : 0 ≤ microgridStageCost spec schedNoH2 1 :=
      microgridStageCost_nonneg spec schedNoH2 1
        (by dsimp only [spec]; norm_num) (by dsimp only [spec]; norm_num)
        (by dsimp only [spec]; norm_num) (by dsimp only [spec]; norm_num)
        (by dsimp only [spec]; norm_num)
        (hfeas0.load_curtail_bounds 1 (by norm_num)).1
        (hfeas0.dg_bounds 1 (by norm_num)).1
        (hfeas0.bat_feasible.bat_powerD_bounds 1 (by norm_num)).1
        (le_of_eq (hnoH2 1 (by norm_num)).symm)
    have hcost_ge : 50 ≤ microgridTotalCost spec schedNoH2 2 := by
      rw [microgridTotalCost_def, Finset.sum_range_succ, Finset.sum_range_one]
      linarith
    dsimp only [spec] at hcostH2 hcost_ge
    linarith

/-! ### Euclidean single-period online dispatch objective and constraints (`\eqref{P3}`,
`\eqref{ft}`) -/

section OnlineEuclidean

/-- Single-period online convex objective on the 10-dimensional dispatch space
`EuclideanSpace ℝ (Fin 10)` ordered as
`(P^L, P^D, P^R, P^G, P^{B,c}, P^{B,d}, P^{H,c}, P^{H,d}, E^B, E^H)`. -/
def microgridOnlineVecObj {P : ℕ} (spec : MicrogridParams P) (eRef_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  (spec.cL * x 0 + spec.cD * x 1 + spec.cB * x 5 + spec.cH * x 7) * spec.h2.dt +
    spec.phi * (x 9 - eRef_t) ^ 2

theorem microgridOnlineVecObj_def {P : ℕ} (spec : MicrogridParams P) (eRef_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) :
    microgridOnlineVecObj spec eRef_t x =
      (spec.cL * x 0 + spec.cD * x 1 + spec.cB * x 5 + spec.cH * x 7) * spec.h2.dt +
        spec.phi * (x 9 - eRef_t) ^ 2 :=
  rfl

/-- Explicit Hilbert-space gradient of `microgridOnlineVecObj spec eRef_t` at `x`. -/
noncomputable def microgridOnlineVecSubgrad {P : ℕ} (spec : MicrogridParams P) (eRef_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun k ↦
    match k.val with
    | 0 => spec.cL * spec.h2.dt
    | 1 => spec.cD * spec.h2.dt
    | 5 => spec.cB * spec.h2.dt
    | 7 => spec.cH * spec.h2.dt
    | 9 => 2 * spec.phi * (x 9 - eRef_t)
    | _ => 0

theorem microgridOnlineVecSubgrad_apply {P : ℕ} (spec : MicrogridParams P) (eRef_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) (k : Fin 10) :
    microgridOnlineVecSubgrad spec eRef_t x k =
      match k.val with
      | 0 => spec.cL * spec.h2.dt
      | 1 => spec.cD * spec.h2.dt
      | 5 => spec.cB * spec.h2.dt
      | 7 => spec.cH * spec.h2.dt
      | 9 => 2 * spec.phi * (x 9 - eRef_t)
      | _ => 0 :=
  rfl

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

/-- Convexity of `microgridOnlineVecObj` on any convex set `X` whenever `0 ≤ spec.phi`. -/
theorem convexOn_microgridOnlineVecObj {P : ℕ} (spec : MicrogridParams P) (eRef_t : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin 10))} (hX : Convex ℝ X) (hphi : 0 ≤ spec.phi) :
    ConvexOn ℝ X (microgridOnlineVecObj spec eRef_t) := by
  refine ⟨hX, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [microgridOnlineVecObj_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hsq : (a * x 9 + b * y 9 - eRef_t) ^ 2 ≤
      a * (x 9 - eRef_t) ^ 2 + b * (y 9 - eRef_t) ^ 2 := by
    have heq : a * x 9 + b * y 9 - eRef_t = a * (x 9 - eRef_t) + b * (y 9 - eRef_t) := by
      calc
        a * x 9 + b * y 9 - eRef_t = a * x 9 + b * y 9 - (a + b) * eRef_t := by
          rw [hab, one_mul]
        _ = a * (x 9 - eRef_t) + b * (y 9 - eRef_t) := by ring
    have hdiff : a * (x 9 - eRef_t) ^ 2 + b * (y 9 - eRef_t) ^ 2 -
        (a * (x 9 - eRef_t) + b * (y 9 - eRef_t)) ^ 2 =
        a * b * ((x 9 - eRef_t) - (y 9 - eRef_t)) ^ 2 := by
      calc
        a * (x 9 - eRef_t) ^ 2 + b * (y 9 - eRef_t) ^ 2 -
            (a * (x 9 - eRef_t) + b * (y 9 - eRef_t)) ^ 2
          = (a - a ^ 2) * (x 9 - eRef_t) ^ 2 + (b - b ^ 2) * (y 9 - eRef_t) ^ 2 -
              2 * a * b * (x 9 - eRef_t) * (y 9 - eRef_t) := by ring
        _ = (a * (a + b) - a ^ 2) * (x 9 - eRef_t) ^ 2 +
              (b * (a + b) - b ^ 2) * (y 9 - eRef_t) ^ 2 -
              2 * a * b * (x 9 - eRef_t) * (y 9 - eRef_t) := by rw [hab, mul_one, mul_one]
        _ = a * b * ((x 9 - eRef_t) - (y 9 - eRef_t)) ^ 2 := by ring
    rw [heq]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 9 - eRef_t) - (y 9 - eRef_t)))]
  have hphi_mul : spec.phi * (a * x 9 + b * y 9 - eRef_t) ^ 2 ≤
      a * (spec.phi * (x 9 - eRef_t) ^ 2) + b * (spec.phi * (y 9 - eRef_t) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hphi]
  have hlin : (spec.cL * (a * x 0 + b * y 0) + spec.cD * (a * x 1 + b * y 1) +
        spec.cB * (a * x 5 + b * y 5) + spec.cH * (a * x 7 + b * y 7)) * spec.h2.dt =
      a * ((spec.cL * x 0 + spec.cD * x 1 + spec.cB * x 5 + spec.cH * x 7) * spec.h2.dt) +
        b * ((spec.cL * y 0 + spec.cD * y 1 + spec.cB * y 5 + spec.cH * y 7) * spec.h2.dt) := by
    ring
  linarith

/-- Subdifferential membership of `microgridOnlineVecSubgrad` in `hilbertSubdiff`. -/
theorem microgridOnlineVecSubgrad_mem_hilbertSubdiff {P : ℕ} (spec : MicrogridParams P)
    (eRef_t : ℝ) (hphi : 0 ≤ spec.phi) (x : EuclideanSpace ℝ (Fin 10)) :
    microgridOnlineVecSubgrad spec eRef_t x ∈
      hilbertSubdiff (microgridOnlineVecObj spec eRef_t) x := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  have hinner : ⟪microgridOnlineVecSubgrad spec eRef_t x, y - x⟫_ℝ =
      spec.cL * spec.h2.dt * (y 0 - x 0) + spec.cD * spec.h2.dt * (y 1 - x 1) +
        spec.cB * spec.h2.dt * (y 5 - x 5) + spec.cH * spec.h2.dt * (y 7 - x 7) +
        2 * spec.phi * (x 9 - eRef_t) * (y 9 - x 9) := by
    rw [PiLp.inner_apply, sum_fin_ten]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, microgridOnlineVecSubgrad_apply]
    norm_num
    ring
  rw [hinner, microgridOnlineVecObj_def, microgridOnlineVecObj_def]
  have hsq : 0 ≤ spec.phi * ((y 9 - eRef_t) - (x 9 - eRef_t)) ^ 2 :=
    mul_nonneg hphi (sq_nonneg _)
  linarith

/-- Explicit Euclidean norm bound on `microgridOnlineVecSubgrad` when `|x 9 - eRef_t| ≤ socSpan`.
-/
theorem norm_microgridOnlineVecSubgrad_le {P : ℕ} (spec : MicrogridParams P) (eRef_t : ℝ)
    {socSpan : ℝ} {x : EuclideanSpace ℝ (Fin 10)} (hspan : |x 9 - eRef_t| ≤ socSpan) :
    ‖microgridOnlineVecSubgrad spec eRef_t x‖ ≤
      |spec.cL * spec.h2.dt| + |spec.cD * spec.h2.dt| + |spec.cB * spec.h2.dt| +
        |spec.cH * spec.h2.dt| + 2 * |spec.phi| * socSpan := by
  have hsq : ‖microgridOnlineVecSubgrad spec eRef_t x‖ ^ 2 ≤
      (|spec.cL * spec.h2.dt| + |spec.cD * spec.h2.dt| + |spec.cB * spec.h2.dt| +
        |spec.cH * spec.h2.dt| + 2 * |spec.phi| * socSpan) ^ 2 := by
    have hsum : ‖microgridOnlineVecSubgrad spec eRef_t x‖ ^ 2 =
        (spec.cL * spec.h2.dt) ^ 2 + (spec.cD * spec.h2.dt) ^ 2 + (spec.cB * spec.h2.dt) ^ 2 +
          (spec.cH * spec.h2.dt) ^ 2 + (2 * spec.phi * (x 9 - eRef_t)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, sum_fin_ten]
      simp only [Real.norm_eq_abs, sq_abs, microgridOnlineVecSubgrad_apply]
      norm_num
    rw [hsum]
    have h9 : (2 * spec.phi * (x 9 - eRef_t)) ^ 2 ≤ (2 * |spec.phi| * socSpan) ^ 2 := by
      have habs : |2 * spec.phi * (x 9 - eRef_t)| ≤ 2 * |spec.phi| * socSpan := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left hspan (by positivity)
      rw [← sq_abs (2 * spec.phi * (x 9 - eRef_t))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hnn1 : 0 ≤ |spec.cL * spec.h2.dt| := abs_nonneg _
    have hnn2 : 0 ≤ |spec.cD * spec.h2.dt| := abs_nonneg _
    have hnn3 : 0 ≤ |spec.cB * spec.h2.dt| := abs_nonneg _
    have hnn4 : 0 ≤ |spec.cH * spec.h2.dt| := abs_nonneg _
    have hnn5 : 0 ≤ socSpan := (abs_nonneg _).trans hspan
    have hnn6 : 0 ≤ 2 * |spec.phi| * socSpan := by positivity
    nlinarith [sq_abs (spec.cL * spec.h2.dt), sq_abs (spec.cD * spec.h2.dt),
      sq_abs (spec.cB * spec.h2.dt), sq_abs (spec.cH * spec.h2.dt)]
  have hrhs_nn : 0 ≤ |spec.cL * spec.h2.dt| + |spec.cD * spec.h2.dt| +
      |spec.cB * spec.h2.dt| + |spec.cH * spec.h2.dt| + 2 * |spec.phi| * socSpan := by
    have h0 : 0 ≤ socSpan := (abs_nonneg _).trans hspan
    positivity
  nlinarith [norm_nonneg (microgridOnlineVecSubgrad spec eRef_t x)]

/-- Time-varying affine inequality constraints `g_t(x) : Fin 4 → ℝ` encoding power balance in
two-sided `≤ 0` form together with load curtailment and RES dispatch caps. -/
def microgridPeriodConstraints (loadDemand resAvail : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) (k : Fin 4) : ℝ :=
  match k with
  | 0 => x 3 + x 2 + (x 5 - x 4) + (x 7 - x 6) + x 0 - loadDemand
  | 1 => loadDemand - (x 3 + x 2 + (x 5 - x 4) + (x 7 - x 6) + x 0)
  | 2 => x 0 - loadDemand
  | 3 => x 2 - resAvail

theorem microgridPeriodConstraints_apply (loadDemand resAvail : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) (k : Fin 4) :
    microgridPeriodConstraints loadDemand resAvail x k =
      match k with
      | 0 => x 3 + x 2 + (x 5 - x 4) + (x 7 - x 6) + x 0 - loadDemand
      | 1 => loadDemand - (x 3 + x 2 + (x 5 - x 4) + (x 7 - x 6) + x 0)
      | 2 => x 0 - loadDemand
      | 3 => x 2 - resAvail :=
  rfl

/-- Equivalence between `∀ k, microgridPeriodConstraints loadDemand resAvail x k ≤ 0` and
satisfaction of power balance together with load curtailment and RES dispatch upper bounds. -/
theorem microgridPeriodConstraints_nonpos_iff (loadDemand resAvail : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) :
    (∀ k : Fin 4, microgridPeriodConstraints loadDemand resAvail x k ≤ 0) ↔
      x 3 + x 2 + (x 5 - x 4) + (x 7 - x 6) + x 0 = loadDemand ∧
        x 0 ≤ loadDemand ∧ x 2 ≤ resAvail := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [microgridPeriodConstraints_apply] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hbal, hL, hR⟩ k
    fin_cases k <;> simp only [microgridPeriodConstraints_apply] <;> linarith

/-- Every component of `microgridPeriodConstraints` is convex on any convex domain `X`. -/
theorem convexOn_microgridPeriodConstraints (loadDemand resAvail : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin 10))} (hX : Convex ℝ X) (k : Fin 4) :
    ConvexOn ℝ X (fun x ↦ microgridPeriodConstraints loadDemand resAvail x k) := by
  refine ⟨hX, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hcomb : ∀ j : Fin 10, (a • x + b • y) j = a * x j + b * y j := fun j ↦ by simp
  fin_cases k <;> simp only [microgridPeriodConstraints_apply, smul_eq_mul, hcomb]
  · have hld : loadDemand = a * loadDemand + b * loadDemand := by rw [← add_mul, hab, one_mul]
    linarith
  · have hld : loadDemand = a * loadDemand + b * loadDemand := by rw [← add_mul, hab, one_mul]
    linarith
  · have hld : loadDemand = a * loadDemand + b * loadDemand := by rw [← add_mul, hab, one_mul]
    linarith
  · have hr : resAvail = a * resAvail + b * resAvail := by rw [← add_mul, hab, one_mul]
    linarith

/-- Every component of `microgridPeriodConstraints` is continuous on `X`. -/
theorem continuousOn_microgridPeriodConstraints (loadDemand resAvail : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 10))) (k : Fin 4) :
    ContinuousOn (fun x ↦ microgridPeriodConstraints loadDemand resAvail x k) X := by
  have hcoord : ∀ j : Fin 10, Continuous (fun x : EuclideanSpace ℝ (Fin 10) ↦ x j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 10 ↦ ℝ) j)
  fin_cases k <;> simp only [microgridPeriodConstraints_apply] <;> fun_prop

/-- Single-period Lagrangian relaxation objective `f_t(x) + ∑ k, λ k * g_t(x, k)`. -/
def microgridLagrangian {P : ℕ} (spec : MicrogridParams P) (eRef_t loadDemand resAvail : ℝ)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  microgridOnlineVecObj spec eRef_t x +
    ∑ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail x k

theorem microgridLagrangian_def {P : ℕ} (spec : MicrogridParams P) (eRef_t loadDemand resAvail : ℝ)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 10)) :
    microgridLagrangian spec eRef_t loadDemand resAvail lam x =
      microgridOnlineVecObj spec eRef_t x +
        ∑ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail x k :=
  rfl

/-- Convexity of `microgridLagrangian` on `X` when `0 ≤ spec.phi` and `∀ k, 0 ≤ lam k`. -/
theorem convexOn_microgridLagrangian {P : ℕ} (spec : MicrogridParams P)
    (eRef_t loadDemand resAvail : ℝ) {lam : Fin 4 → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {X : Set (EuclideanSpace ℝ (Fin 10))} (hX : Convex ℝ X) (hphi : 0 ≤ spec.phi) :
    ConvexOn ℝ X (microgridLagrangian spec eRef_t loadDemand resAvail lam) := by
  have hf := convexOn_microgridOnlineVecObj spec eRef_t hX hphi
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [microgridLagrangian_def, smul_eq_mul]
  have h1 := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1
  have h2 : ∑ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail (a • x + b • y) k ≤
      a * ∑ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail x k +
        b * ∑ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail y k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (convexOn_microgridPeriodConstraints loadDemand resAvail hX k).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hk
    have hm := mul_le_mul_of_nonneg_left hk (hlam k)
    linarith
  linarith

/-- **Lagrangian weak-duality bound**: for nonnegative multipliers `lam ≥ 0`, the minimum
Lagrangian value bounds from below the online objective at every feasible `y ∈ X`. -/
theorem microgridLagrangian_isMinOn_le_feasible {P : ℕ} (spec : MicrogridParams P)
    (eRef_t loadDemand resAvail : ℝ) {lam : Fin 4 → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {X : Set (EuclideanSpace ℝ (Fin 10))} {xStar y : EuclideanSpace ℝ (Fin 10)}
    (hyX : y ∈ X) (hy_feas : ∀ k : Fin 4, microgridPeriodConstraints loadDemand resAvail y k ≤ 0)
    (hmin : IsMinOn (microgridLagrangian spec eRef_t loadDemand resAvail lam) X xStar) :
    microgridLagrangian spec eRef_t loadDemand resAvail lam xStar ≤
      microgridOnlineVecObj spec eRef_t y := by
  have hle : microgridLagrangian spec eRef_t loadDemand resAvail lam xStar ≤
      microgridLagrangian spec eRef_t loadDemand resAvail lam y := hmin hyX
  have hpen : ∑ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail y k ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam k) (hy_feas k)
  rw [microgridLagrangian_def, microgridLagrangian_def] at hle
  rw [microgridLagrangian_def]
  linarith

/-- **Lagrangian saddle-point optimality**: if `xStar` satisfies
`IsMinOn (microgridLagrangian spec eRef_t loadDemand resAvail lam) X xStar` under nonnegative
multipliers `∀ k, 0 ≤ lam k` and complementary slackness
`∀ k, lam k * microgridPeriodConstraints loadDemand resAvail xStar k = 0`, then
`microgridOnlineVecObj spec eRef_t xStar ≤ microgridOnlineVecObj spec eRef_t y` for every
`y ∈ X` satisfying `∀ k, microgridPeriodConstraints loadDemand resAvail y k ≤ 0`. -/
theorem microgridLagrangian_isMinOn_eq_of_complSlackness {P : ℕ} (spec : MicrogridParams P)
    (eRef_t loadDemand resAvail : ℝ) {lam : Fin 4 → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {X : Set (EuclideanSpace ℝ (Fin 10))} {xStar : EuclideanSpace ℝ (Fin 10)}
    (hmin : IsMinOn (microgridLagrangian spec eRef_t loadDemand resAvail lam) X xStar)
    (hcs : ∀ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail xStar k = 0) :
    ∀ y ∈ X, (∀ k : Fin 4, microgridPeriodConstraints loadDemand resAvail y k ≤ 0) →
      microgridOnlineVecObj spec eRef_t xStar ≤ microgridOnlineVecObj spec eRef_t y := by
  intro y hyX hy_feas
  have hweak := microgridLagrangian_isMinOn_le_feasible spec eRef_t loadDemand resAvail hlam
    hyX hy_feas hmin
  have hsum0 : ∑ k : Fin 4, lam k * microgridPeriodConstraints loadDemand resAvail xStar k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hcs k
  rw [microgridLagrangian_def, hsum0, add_zero] at hweak
  exact hweak

end OnlineEuclidean

/-! ### Concrete Table-2-scale microgrid dispatch benchmark -/

/-- Concrete benchmark-scale 2-segment microgrid parameters (`cB = 0.02`, `cH = 0.03`, `cD = 0.3`,
`cL = 5`, `batPowerMax = 50`, `dgPowerMax = 50`, `batEtaC = batEtaD = 0.9`). -/
noncomputable def microgridBenchmarkParams : MicrogridParams 2 where
  h2 := hydrogenBenchmarkParams
  batEtaC := 0.9
  batEtaD := 0.9
  batSelfDis := 0.001
  batSocMin := 10
  batSocMax := 100
  batPowerMax := 50
  dgPowerMin := 0
  dgPowerMax := 50
  dgRampDown := 25
  dgRampUp := 25
  cL := 5
  cD := 0.3
  cB := 0.02
  cH := 0.03
  phi := 0.01

@[simp]
theorem microgridBenchmarkParams_h2 : microgridBenchmarkParams.h2 = hydrogenBenchmarkParams := rfl

@[simp]
theorem microgridBenchmarkParams_cL : microgridBenchmarkParams.cL = 5 := rfl

@[simp]
theorem microgridBenchmarkParams_cD : microgridBenchmarkParams.cD = 0.3 := rfl

@[simp]
theorem microgridBenchmarkParams_cB : microgridBenchmarkParams.cB = 0.02 := rfl

@[simp]
theorem microgridBenchmarkParams_cH : microgridBenchmarkParams.cH = 0.03 := rfl

@[simp]
theorem microgridBenchmarkParams_phi : microgridBenchmarkParams.phi = 0.01 := rfl

/-- Concrete 2-period island-mode microgrid uncertainty profile (`feederCap = 0`). -/
noncomputable def microgridBenchmarkUncertainty : MicrogridUncertainty where
  feederCap := fun _ ↦ 0
  loadDemand := fun t ↦ if t = 0 then 30 else 48
  resAvail := fun t ↦ if t = 0 then 50 else 56
  h2Demand := fun _ ↦ 0

/-- Concrete 2-period feasible schedule realizing `hydrogenBenchmarkSchedule` inside the full
microgrid dispatch model with `batSoc 0 = 50`, `batSoc 1 = 49.95`, `batSoc 2 = 50.00005`. -/
noncomputable def microgridBenchmarkSchedule : MicrogridSchedule 2 where
  h2 := hydrogenBenchmarkSchedule
  batSoc := fun t ↦ match t with
    | 0 => 50
    | 1 => 49.95
    | _ => 50.00005
  batPowerC := fun t ↦ if t = 0 then 0 else 1 / 9
  batPowerD := fun _ ↦ 0
  dgPower := fun _ ↦ 0
  loadCurtail := fun _ ↦ 0
  resDispatch := fun t ↦ if t = 0 then 50 else 55 + 1 / 9
  feederPower := fun _ ↦ 0

/-- Verification that `microgridBenchmarkSchedule` satisfies all constraints of
`IsMicrogridFeasible` over `T = 2` and induces a fixed-segment-feasible relaxation. -/
theorem microgridBenchmark_feasible :
    IsMicrogridFeasible microgridBenchmarkParams microgridBenchmarkUncertainty
      microgridBenchmarkSchedule 2 ∧
      ∃ segC segD : ℕ → Fin 2,
        IsMicrogridFixedSegFeasible microgridBenchmarkParams microgridBenchmarkUncertainty
          segC segD 2 microgridBenchmarkSchedule := by
  have hfeas : IsMicrogridFeasible microgridBenchmarkParams microgridBenchmarkUncertainty
      microgridBenchmarkSchedule 2 := by
    refine ⟨hydrogenBenchmark_feasible, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      interval_cases t
      · simp [microgridBenchmarkParams, microgridBenchmarkSchedule]
        norm_num
      · simp [microgridBenchmarkParams, microgridBenchmarkSchedule]
        norm_num
    · intro t ht
      interval_cases t <;> simp [microgridBenchmarkParams, microgridBenchmarkSchedule] <;>
        norm_num
    · simp [microgridBenchmarkSchedule]; norm_num
    · intro t ht
      interval_cases t
      · simp [microgridBenchmarkParams, microgridBenchmarkSchedule]
      · simp [microgridBenchmarkParams, microgridBenchmarkSchedule]
        norm_num
    · intro t _
      simp [microgridBenchmarkParams, microgridBenchmarkSchedule]
    · intro t _
      simp [microgridBenchmarkParams, microgridBenchmarkSchedule]
    · intro t ht
      have : t = 0 := by omega
      subst this
      simp [microgridBenchmarkParams, microgridBenchmarkSchedule]
    · intro t ht
      interval_cases t <;> simp [microgridBenchmarkUncertainty, microgridBenchmarkSchedule]
    · intro t ht
      interval_cases t
      · simp [microgridBenchmarkUncertainty, microgridBenchmarkSchedule]
      · simp [microgridBenchmarkUncertainty, microgridBenchmarkSchedule]
        norm_num
    · intro t _
      simp [microgridBenchmarkUncertainty, microgridBenchmarkSchedule]
    · intro t ht
      interval_cases t <;>
        simp [microgridBenchmarkUncertainty, microgridBenchmarkSchedule] <;> norm_num
  exact ⟨hfeas, hfeas.toFixedSeg (by norm_num)⟩

end Papers.arxiv_2407_21698
