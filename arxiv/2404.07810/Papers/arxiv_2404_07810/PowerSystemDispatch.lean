module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "Problem-Driven Scenario Reduction Framework for Power System
   Stochastic Operation", arXiv:2404.07810 (v3), https://arxiv.org/abs/2404.07810v3, DOI:
   https://doi.org/10.1109/TPWRS.2024.3523220. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07810.ClusteringAndIndices

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Two-Stage Stochastic Power System Models and Non-Vacuity Witnesses

Formalizes Section 3, Appendix B, intended-domain non-vacuity witnesses, and the Appendix A
strict-inequality boundary counterexample of Zhuang, Cheng, Qi, Almassalkhi, and Liu,
*Problem-Driven Scenario Reduction Framework for Power System Stochastic Operation*
(`arXiv:2404.07810v3`):

1. **Two-stage stochastic economic dispatch for active distribution networks (Section 3)**:
   day-ahead transmission trading and energy storage capacity procurement (`AdnFirstStage`),
   intraday balancing, storage state-of-charge dynamics, renewable curtailment, load shedding, and
   LinDistFlow power flow (`AdnSecondStage`, `IsAdnSecondStageFeasible`), objective decomposition
   into day-ahead, balancing, and penalty costs, charge/discharge and up/down-regulation
   complementarity, telescoping state-of-charge periodicity, and network-wide active power balance.
2. **Two-stage stochastic unit commitment with DC power flow (Appendix B)**:
   day-ahead generator commitment and dispatch (`UcFirstStage`), intraday regulation and DC power
   flow (`UcSecondStage`, `IsUcSecondStageFeasible`), nonnegativity of start-up/shut-down costs,
   zero dispatch in off-line states, regulation complementarity, and DC flow skew-symmetry.
3. **Intended-domain non-vacuity and boundary counterexample**:
   a concrete three-scenario two-stage stochastic economic dispatch witness with strictly
   positive problem-driven distances, MILP-feasible two-cluster reduction, positive `spdd` and
   `pddbi`, and a verified optimality-gap bound, alongside a zero-objective counterexample to the
   unshifted strict envelope inequality in Appendix A.

## Main declarations

- **Active distribution network economic dispatch**:
  `AdnFirstStage`, `AdnSecondStage`, `IsAdnFirstStageFeasible`, `IsAdnSecondStageFeasible`,
  `adnScenarioDayAheadCost`, `adnScenarioBalancingCost`, `adnScenarioPenaltyCost`,
  `adnScenarioTotalCost`, `adnExpectedCost_eq_sum_scenarioObj`,
  `adnScenarioBalancingCost_nonneg`, `adnScenarioPenaltyCost_nonneg`,
  `adn_charge_discharge_complementarity`, `adn_up_down_regulation_complementarity`,
  `adn_soc_telescoping`, `adn_network_active_power_sum`.
- **Unit commitment with DC power flow**:
  `UcFirstStage`, `UcSecondStage`, `IsUcFirstStageFeasible`, `IsUcSecondStageFeasible`,
  `ucDayAheadCost`, `ucScenarioBalancingCost`, `ucScenarioPenaltyCost`,
  `uc_startup_cost_nonneg`, `uc_zero_output_when_off`, `uc_regulation_complementarity`,
  `uc_dc_flow_skew_symm`.
- **Witnesses & counterexample**:
  `exists_nondegenerate_pdsr_witness`, `exists_nondegenerate_adn_feasible`,
  `exists_nondegenerate_uc_feasible`, `c4_strict_zero_objective_counterexample`.

## Source correspondence

Corresponds to `PDSR.tex` (`arXiv:2404.07810v3`, Section III,
Appendix A, and Appendix B):
- Eqs. (17a)–(17d):
  `adnScenarioDayAheadCost`, `adnScenarioBalancingCost`, `adnScenarioPenaltyCost`,
  `adnScenarioTotalCost`, `adnExpectedCost_eq_sum_scenarioObj`,
  `adnScenarioBalancingCost_nonneg`, `adnScenarioPenaltyCost_nonneg`.
- Eqs. (18a)–(23):
  `AdnFirstStage`, `AdnSecondStage`, `IsAdnFirstStageFeasible`, `IsAdnSecondStageFeasible`,
  `adn_charge_discharge_complementarity`, `adn_up_down_regulation_complementarity`,
  `adn_soc_telescoping`, `adn_network_active_power_sum`.
- Appendix B (Eqs. (25a)–(26q)):
  `UcFirstStage`, `UcSecondStage`, `IsUcFirstStageFeasible`, `IsUcSecondStageFeasible`,
  `ucDayAheadCost`, `ucScenarioBalancingCost`, `ucScenarioPenaltyCost`,
  `uc_startup_cost_nonneg`, `uc_zero_output_when_off`, `uc_regulation_complementarity`,
  `uc_dc_flow_skew_symm`.
- Appendix A (Proposition 1, Property C4 strict-inequality boundary):
  `c4_strict_zero_objective_counterexample`.

## Formalization Notes

1. In Appendix A, the strict envelope inequality `d(ζₖ, ξᵢ) < λ(ζₖ) + λ(ξᵢ)`
   with `λ(ξᵢ) = 2 sup_{z ∈ Z} |F(z, ξᵢ)|` fails when `F(z, ξ) ≡ 0`, as demonstrated by
   `c4_strict_zero_objective_counterexample`.
2. In Appendix B (`IsUcFirstStageFeasible`), `uInit` specifies the `t = 0` prior commitment and
   minimum up/down time constraints are enforced on interior windows `t + tOn g < T` and
   `t + tOff g < T` (see `README.md#formalization-notes`).
-/

public section

open Optimization

namespace Papers.arxiv_2404_07810

/-! ### 1. Two-stage stochastic economic dispatch for active distribution networks -/

section ActiveDistributionNetwork

/-- First-stage (day-ahead) decision variables `Ξ₁ = (P^T_t, E_j)` of the active distribution
network stochastic economic dispatch problem (Section 3). -/
@[ext]
structure AdnFirstStage (V : Type*) (T : ℕ) where
  /-- Day-ahead scheduled active power traded with the transmission grid at period `t`. -/
  pTrade : Fin T → ℝ
  /-- Procured energy storage capacity at bus `j`. -/
  eCap : V → ℝ

/-- Second-stage (intraday) decision variables `Ξ₂` for a single scenario of the active
distribution network economic dispatch problem (Section 3). -/
@[ext]
structure AdnSecondStage (V : Type*) (T : ℕ) where
  /-- Intraday up-regulation (balancing purchase) power at period `t`. -/
  pUp : Fin T → ℝ
  /-- Intraday down-regulation (balancing sale) power at period `t`. -/
  pDown : Fin T → ℝ
  /-- Energy storage charging power at bus `j` and period `t`. -/
  pCh : V → Fin T → ℝ
  /-- Energy storage discharging power at bus `j` and period `t`. -/
  pDis : V → Fin T → ℝ
  /-- Renewable energy curtailment at bus `j` and period `t`. -/
  pCurt : V → Fin T → ℝ
  /-- Active load shedding at bus `j` and period `t`. -/
  pShed : V → Fin T → ℝ
  /-- Reactive load shedding at bus `j` and period `t`. -/
  qShed : V → Fin T → ℝ
  /-- Binary charging/discharging mode indicator `D^E_{j,s,t} ∈ {0, 1}`. -/
  dES : V → Fin T → ℝ
  /-- Binary intraday balancing state indicator `D^T_{s,t} ∈ {0, 1}`. -/
  dTrade : Fin T → ℝ
  /-- Net active power injection at bus `j` and period `t`. -/
  pInj : V → Fin T → ℝ
  /-- Net reactive power injection at bus `j` and period `t`. -/
  qInj : V → Fin T → ℝ
  /-- Directed line active power flow from bus `i` to bus `j` at period `t`. -/
  pFlow : V → V → Fin T → ℝ
  /-- Directed line reactive power flow from bus `i` to bus `j` at period `t`. -/
  qFlow : V → V → Fin T → ℝ
  /-- Squared nodal voltage magnitude `V_{j,s,t}` at bus `j` and period `t`. -/
  vSq : V → Fin T → ℝ
  /-- State of charge `SoC_{j,s,t}` at bus `j` and time boundary `t ∈ {0, …, T}`. -/
  soc : V → Fin (T + 1) → ℝ

/-- First-stage feasibility predicate for day-ahead trading limits `[-P̄^T, P̄^T]` and nonnegative
energy storage capacity procurement `0 ≤ E_j ≤ Ē_j`. -/
def IsAdnFirstStageFeasible {V : Type*} {T : ℕ} (pTradeMax : ℝ) (eCapMax : V → ℝ)
    (x₁ : AdnFirstStage V T) : Prop :=
  (∀ t : Fin T, -pTradeMax ≤ x₁.pTrade t ∧ x₁.pTrade t ≤ pTradeMax) ∧
    (∀ j : V, 0 ≤ x₁.eCap j ∧ x₁.eCap j ≤ eCapMax j)

/-- Operational feasibility predicate for intraday second-stage decisions `x₂` given day-ahead
decisions `x₁`, encoding Equations (18a)–(22b): LinDistFlow power flow along directed lines
`adj i j` with line resistance `r i j` and reactance `x i j`, RES curtailment and load shedding
bounds, energy storage SoC dynamics and complementarity, transmission trading limits, and nodal
power balance. -/
def IsAdnSecondStageFeasible {V : Type*} [Fintype V] {T : ℕ} (dt : ℝ)
    (adj : V → V → Prop) (r x : V → V → ℝ) (vMin vMax : V → ℝ)
    (etaC etaD pESMax : V → ℝ) (socMin socMax pTradeMax : ℝ)
    (pRES pLoad qLoad : V → Fin T → ℝ)
    (x₁ : AdnFirstStage V T) (x₂ : AdnSecondStage V T) : Prop :=
  (∀ i j : V, ∀ t : Fin T, adj i j →
    x₂.vSq j t = x₂.vSq i t - 2 * (r i j * x₂.pFlow i j t + x i j * x₂.qFlow i j t)) ∧
  (∀ i j : V, ∀ t : Fin T, ¬ adj i j → x₂.pFlow i j t = 0 ∧ x₂.qFlow i j t = 0) ∧
  (∀ j : V, ∀ t : Fin T,
    x₂.pInj j t = ∑ i : V, x₂.pFlow i j t - ∑ l : V, x₂.pFlow j l t) ∧
  (∀ j : V, ∀ t : Fin T,
    x₂.qInj j t = ∑ i : V, x₂.qFlow i j t - ∑ l : V, x₂.qFlow j l t) ∧
  (∀ j : V, ∀ t : Fin T, vMin j ≤ x₂.vSq j t ∧ x₂.vSq j t ≤ vMax j) ∧
  (∀ j : V, ∀ t : Fin T, 0 ≤ x₂.pCurt j t ∧ x₂.pCurt j t ≤ pRES j t) ∧
  (∀ j : V, ∀ t : Fin T, 0 ≤ x₂.pShed j t ∧ x₂.pShed j t ≤ pLoad j t) ∧
  (∀ j : V, ∀ t : Fin T,
    x₂.soc j t.succ = x₂.soc j t.castSucc +
      dt * (x₂.pCh j t * etaC j - x₂.pDis j t / etaD j) / x₁.eCap j) ∧
  (∀ j : V, ∑ t : Fin T, (x₂.pCh j t * etaC j - x₂.pDis j t / etaD j) * dt = 0) ∧
  (∀ j : V, ∀ t : Fin T, 0 ≤ x₂.pCh j t ∧ x₂.pCh j t ≤ (1 - x₂.dES j t) * pESMax j) ∧
  (∀ j : V, ∀ t : Fin T, 0 ≤ x₂.pDis j t ∧ x₂.pDis j t ≤ x₂.dES j t * pESMax j) ∧
  (∀ j : V, ∀ t : Fin (T + 1), socMin ≤ x₂.soc j t ∧ x₂.soc j t ≤ socMax) ∧
  (∀ j : V, ∀ t : Fin T, IsBinary (x₂.dES j t)) ∧
  (∀ t : Fin T, 0 ≤ x₂.pUp t ∧ x₂.pUp t ≤ (1 - x₂.dTrade t) * pTradeMax) ∧
  (∀ t : Fin T, 0 ≤ x₂.pDown t ∧ x₂.pDown t ≤ x₂.dTrade t * pTradeMax) ∧
  (∀ t : Fin T, -pTradeMax ≤ x₁.pTrade t + x₂.pUp t - x₂.pDown t ∧
    x₁.pTrade t + x₂.pUp t - x₂.pDown t ≤ pTradeMax) ∧
  (∀ t : Fin T, IsBinary (x₂.dTrade t)) ∧
  (∀ j : V, ∀ t : Fin T,
    x₂.pInj j t = x₂.pCh j t - x₂.pDis j t + (pLoad j t - x₂.pShed j t) -
      (pRES j t - x₂.pCurt j t)) ∧
  (∀ j : V, ∀ t : Fin T, x₂.qInj j t = qLoad j t - x₂.qShed j t)

/-- Scenario-specific day-ahead cost
`∑ t, π^T_{s,t} P^T_t Δt + ∑ j, π^E_j E_j` (Equation 17b). -/
def adnScenarioDayAheadCost {V : Type*} [Fintype V] {T : ℕ} (dt : ℝ)
    (piTrade : Fin T → ℝ) (piES : V → ℝ) (x₁ : AdnFirstStage V T) : ℝ :=
  ∑ t : Fin T, piTrade t * x₁.pTrade t * dt + ∑ j : V, piES j * x₁.eCap j

/-- Scenario-specific intraday balancing market cost
`∑ t, Δt * (π^{T+}_{s,t} P^{T+}_{s,t} + π^{T-}_{s,t} P^{T-}_{s,t})` (Equation 17c). -/
def adnScenarioBalancingCost {V : Type*} {T : ℕ} (dt : ℝ)
    (piTradeUp piTradeDown : Fin T → ℝ) (x₂ : AdnSecondStage V T) : ℝ :=
  ∑ t : Fin T, dt * (piTradeUp t * x₂.pUp t + piTradeDown t * x₂.pDown t)

/-- Scenario-specific intraday penalty cost for RES curtailment and load shedding
`∑ t, Δt * (∑ j, π^{R,c} P^{R,c}_{j,s,t} + ∑ j, π^{L,s} P^{L,s}_{j,s,t})` (Equation 17d). -/
def adnScenarioPenaltyCost {V : Type*} [Fintype V] {T : ℕ} (dt piCurt piShed : ℝ)
    (x₂ : AdnSecondStage V T) : ℝ :=
  ∑ t : Fin T, dt * (∑ j : V, piCurt * x₂.pCurt j t + ∑ j : V, piShed * x₂.pShed j t)

/-- Total scenario-specific operation cost `C^{DA}_s + C^{IN,im}_s + C^{IN,p}_s`
(Equation 17a). -/
def adnScenarioTotalCost {V : Type*} [Fintype V] {T : ℕ} (dt : ℝ)
    (piTrade piTradeUp piTradeDown : Fin T → ℝ) (piES : V → ℝ) (piCurt piShed : ℝ)
    (x₁ : AdnFirstStage V T) (x₂ : AdnSecondStage V T) : ℝ :=
  adnScenarioDayAheadCost dt piTrade piES x₁ +
    adnScenarioBalancingCost dt piTradeUp piTradeDown x₂ +
    adnScenarioPenaltyCost dt piCurt piShed x₂

/-- Under probability weights `IsProbWeights γ`, the scenario-weighted total ADN operation cost
equals `∑ s, γ s * adnScenarioTotalCost ...`, matching `twoStageObjective_eq_sum_scenarioObj`. -/
theorem adnExpectedCost_eq_sum_scenarioObj {ι V : Type*} [Fintype ι] [Fintype V] {T : ℕ}
    {γ : ι → ℝ} (hγ : IsProbWeights γ) (dt : ℝ)
    (piTrade piTradeUp piTradeDown : ι → Fin T → ℝ) (piES : V → ℝ) (piCurt piShed : ℝ)
    (x₁ : AdnFirstStage V T) (x₂ : ι → AdnSecondStage V T) :
    twoStageObjective (fun x ↦ ∑ j : V, piES j * x.eCap j) γ
      (fun s x ↦ ∑ t : Fin T, piTrade s t * x.pTrade t * dt +
        adnScenarioBalancingCost dt (piTradeUp s) (piTradeDown s) (x₂ s) +
        adnScenarioPenaltyCost dt piCurt piShed (x₂ s)) x₁ =
      ∑ s : ι, γ s * adnScenarioTotalCost dt (piTrade s) (piTradeUp s) (piTradeDown s)
        piES piCurt piShed x₁ (x₂ s) := by
  rw [twoStageObjective_eq_sum_scenarioObj _ hγ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [scenarioObj_apply, adnScenarioTotalCost, adnScenarioDayAheadCost]
  ring

/-- Nonnegativity of `adnScenarioBalancingCost` under nonnegative time step `dt`, nonnegative
balancing prices, and nonnegativity of up/down regulation power. -/
theorem adnScenarioBalancingCost_nonneg {V : Type*} {T : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {piTradeUp piTradeDown : Fin T → ℝ} (hUpP : ∀ t, 0 ≤ piTradeUp t)
    (hDownP : ∀ t, 0 ≤ piTradeDown t) {x₂ : AdnSecondStage V T}
    (hUp : ∀ t, 0 ≤ x₂.pUp t) (hDown : ∀ t, 0 ≤ x₂.pDown t) :
    0 ≤ adnScenarioBalancingCost dt piTradeUp piTradeDown x₂ :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg hdt
    (add_nonneg (mul_nonneg (hUpP t) (hUp t)) (mul_nonneg (hDownP t) (hDown t)))

/-- Nonnegativity of `adnScenarioPenaltyCost` under nonnegative time step `dt`, nonnegative
penalty prices, and nonnegative curtailment and load shedding. -/
theorem adnScenarioPenaltyCost_nonneg {V : Type*} [Fintype V] {T : ℕ} {dt piCurt piShed : ℝ}
    (hdt : 0 ≤ dt) (hCurtP : 0 ≤ piCurt) (hShedP : 0 ≤ piShed) {x₂ : AdnSecondStage V T}
    (hCurt : ∀ j t, 0 ≤ x₂.pCurt j t) (hShed : ∀ j t, 0 ≤ x₂.pShed j t) :
    0 ≤ adnScenarioPenaltyCost dt piCurt piShed x₂ :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg hdt
    (add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg hCurtP (hCurt j t))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg hShedP (hShed j t)))

/-- Simultaneous charging and discharging is excluded by the binary state `dES j t ∈ {0, 1}`
(Equations 20c–20d): `pCh j t * pDis j t = 0`. -/
theorem adn_charge_discharge_complementarity {d pCh pDis pMax : ℝ}
    (hd : IsBinary d) (hCh : 0 ≤ pCh ∧ pCh ≤ (1 - d) * pMax)
    (hDis : 0 ≤ pDis ∧ pDis ≤ d * pMax) :
    pCh * pDis = 0 := by
  rcases hd with rfl | rfl
  · have hDis0 : pDis = 0 := le_antisymm (by simpa using hDis.2) hDis.1
    simp [hDis0]
  · have hCh0 : pCh = 0 := le_antisymm (by simpa using hCh.2) hCh.1
    simp [hCh0]

/-- Simultaneous intraday up-regulation and down-regulation is excluded by the binary state
`dTrade t ∈ {0, 1}` (Equations 21a–21b): `pUp t * pDown t = 0`. -/
theorem adn_up_down_regulation_complementarity {d pUp pDown pMax : ℝ}
    (hd : IsBinary d) (hUp : 0 ≤ pUp ∧ pUp ≤ (1 - d) * pMax)
    (hDown : 0 ≤ pDown ∧ pDown ≤ d * pMax) :
    pUp * pDown = 0 :=
  adn_charge_discharge_complementarity hd hUp hDown

private lemma sum_fin_succ_sub {T : ℕ} (s : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, (s t.succ - s t.castSucc) = s (Fin.last T) - s 0 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ]
    rw [ih (fun i ↦ s i.castSucc)]
    have hLast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hLast, Fin.castSucc_zero]
    ring

/-- Telescoping state-of-charge periodicity (Equations 20a–20b): if
`soc (t + 1) = soc t + dt * netPower t / eCap` for all `t : Fin T` and
`∑ t : Fin T, netPower t * dt = 0`, then `soc (Fin.last T) = soc 0`. -/
theorem adn_soc_telescoping {T : ℕ} (dt eCap : ℝ) (netPower : Fin T → ℝ)
    (soc : Fin (T + 1) → ℝ)
    (hStep : ∀ t : Fin T, soc t.succ = soc t.castSucc + dt * netPower t / eCap)
    (hZero : ∑ t : Fin T, netPower t * dt = 0) :
    soc (Fin.last T) = soc 0 := by
  have hDiff : soc (Fin.last T) - soc 0 = ∑ t : Fin T, (soc t.succ - soc t.castSucc) :=
    (sum_fin_succ_sub soc).symm
  have hSum : ∑ t : Fin T, (soc t.succ - soc t.castSucc) = 0 := by
    calc
      ∑ t : Fin T, (soc t.succ - soc t.castSucc)
          = ∑ t : Fin T, (netPower t * dt) / eCap := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hStep t]
            ring
      _ = (∑ t : Fin T, netPower t * dt) / eCap := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [hZero, zero_div]
  linarith

/-- Network-wide active power balance (Equation 18b): summing nodal active injections over all
buses `j : V` cancels internal directed line flows `pFlow i j t`, giving `∑ j, pInj j t = 0`. -/
theorem adn_network_active_power_sum {V : Type*} [Fintype V] (pFlow : V → V → ℝ)
    (pInj : V → ℝ) (hBal : ∀ j : V, pInj j = ∑ i : V, pFlow i j - ∑ l : V, pFlow j l) :
    ∑ j : V, pInj j = 0 := by
  simp_rw [hBal, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

end ActiveDistributionNetwork

/-! ### 2. Two-stage stochastic unit commitment with DC power flow (Appendix B) -/

section UnitCommitment

/-- First-stage (day-ahead) decision variables `Ξ₁ = (P_{g,t}, u_{g,t}, C^{SC}_{g,t})` of the
two-stage stochastic unit commitment problem (Appendix B). -/
@[ext]
structure UcFirstStage (G : Type*) (T : ℕ) where
  /-- Scheduled day-ahead active power output of generator `g` at period `t`. -/
  pGen : G → Fin T → ℝ
  /-- Binary commitment status `u_{g,t} ∈ {0, 1}` of generator `g` at period `t`. -/
  uBin : G → Fin T → ℝ
  /-- Start-up and shut-down cost `C^{SC}_{g,t}` of generator `g` at period `t`. -/
  cStart : G → Fin T → ℝ

/-- Second-stage (intraday) decision variables `Ξ₂` of the two-stage stochastic unit commitment
problem (Appendix B). -/
@[ext]
structure UcSecondStage (V G R L : Type*) (T : ℕ) where
  /-- Binary regulation direction indicator `D_{g,s,t} ∈ {0, 1}`. -/
  dReg : G → Fin T → ℝ
  /-- Generator up-regulation power `P^+_{g,s,t}`. -/
  pUp : G → Fin T → ℝ
  /-- Generator down-regulation power `P^-_{g,s,t}`. -/
  pDown : G → Fin T → ℝ
  /-- Scenario-specific total generator output `P_{g,s,t}`. -/
  pGenScen : G → Fin T → ℝ
  /-- Curtailed renewable power `P^{R,c}_{r,s,t}`. -/
  pCurt : R → Fin T → ℝ
  /-- Shedded load `P^{L,s}_{l,s,t}`. -/
  pShed : L → Fin T → ℝ
  /-- Bus voltage phase angle `θ_{i,s,t}`. -/
  theta : V → Fin T → ℝ
  /-- Line active power flow `P_{ij,s,t}`. -/
  pFlow : V → V → Fin T → ℝ

/-- First-stage feasibility predicate for unit commitment (Equations 26e, 26h, 26k–26n, 26q):
binary commitment `u_{g,t} ∈ {0, 1}`, generation limits `u_{g,t} P̲_g ≤ P_{g,t} ≤ u_{g,t} P̄_g`,
day-ahead ramp limits `RD_g ≤ P_{g,t+1} - P_{g,t} ≤ RU_g`, start-up/shut-down cost bounds, and
minimum up/down time constraints over the scheduling horizon. -/
def IsUcFirstStageFeasible {G : Type*} {T : ℕ} (pMin pMax rd ru cOn cOff : G → ℝ)
    (tOn tOff : G → ℕ) (uInit : G → ℝ) (x₁ : UcFirstStage G T) : Prop :=
  (∀ g : G, ∀ t : Fin T, IsBinary (x₁.uBin g t)) ∧
  (∀ g : G, ∀ t : Fin T, x₁.uBin g t * pMin g ≤ x₁.pGen g t ∧
    x₁.pGen g t ≤ x₁.uBin g t * pMax g) ∧
  (∀ g : G, ∀ t : Fin T, ∀ h : t.val + 1 < T,
    rd g ≤ x₁.pGen g ⟨t.val + 1, h⟩ - x₁.pGen g t ∧
      x₁.pGen g ⟨t.val + 1, h⟩ - x₁.pGen g t ≤ ru g) ∧
  (∀ g : G, ∀ t : Fin T,
    let prev := if h : t.val = 0 then uInit g else x₁.uBin g ⟨t.val - 1, by omega⟩;
    let v := x₁.uBin g t - prev;
    v * cOn g ≤ x₁.cStart g t ∧ -v * cOff g ≤ x₁.cStart g t) ∧
  (∀ g : G, ∀ t : Fin T, ∀ hEnd : t.val + tOn g < T,
    let prev := if h : t.val = 0 then uInit g else x₁.uBin g ⟨t.val - 1, by omega⟩;
    let v := x₁.uBin g t - prev;
    v * (tOn g : ℝ) ≤
      ∑ k : Fin (tOn g), x₁.uBin g ⟨t.val + 1 + k.val, by omega⟩) ∧
  (∀ g : G, ∀ t : Fin T, ∀ hEnd : t.val + tOff g < T,
    let prev := if h : t.val = 0 then uInit g else x₁.uBin g ⟨t.val - 1, by omega⟩;
    let v := x₁.uBin g t - prev;
    -(v * (tOff g : ℝ)) ≤
      ∑ k : Fin (tOff g), (1 - x₁.uBin g ⟨t.val + 1 + k.val, by omega⟩))

/-- Second-stage feasibility predicate for unit commitment with DC power flow
(Equations 26a–26j, 26o–26q), including nodal DC active power balance (26b) at every bus `b : V`
and period `t : Fin T`. -/
def IsUcSecondStageFeasible {V G R L : Type*} [Fintype V] [Fintype G] [Fintype R] [Fintype L]
    [DecidableEq V] {T : ℕ}
    (refBus : V) (genBus : G → V) (resBus : R → V) (loadBus : L → V)
    (bSus : V → V → ℝ) (pMin pMax rd ru : G → ℝ)
    (pRES : R → Fin T → ℝ) (pLoad : L → Fin T → ℝ)
    (x₁ : UcFirstStage G T) (x₂ : UcSecondStage V G R L T) : Prop :=
  (∀ i j : V, ∀ t : Fin T, x₂.pFlow i j t = bSus i j * (x₂.theta i t - x₂.theta j t)) ∧
  (∀ b : V, ∀ t : Fin T,
    (∑ g : G with genBus g = b, x₂.pGenScen g t) +
    (∑ r : R with resBus r = b, (pRES r t - x₂.pCurt r t)) -
    (∑ l : L with loadBus l = b, (pLoad l t - x₂.pShed l t)) =
      -(∑ j : V, x₂.pFlow j b t - ∑ k : V, x₂.pFlow b k t)) ∧
  (∀ t : Fin T, x₂.theta refBus t = 0) ∧
  (∀ i : V, ∀ t : Fin T, -(Real.pi / 3) ≤ x₂.theta i t ∧ x₂.theta i t ≤ Real.pi / 3) ∧
  (∀ g : G, ∀ t : Fin T, x₂.pGenScen g t = x₁.pGen g t + x₂.pUp g t - x₂.pDown g t) ∧
  (∀ g : G, ∀ t : Fin T, 0 ≤ x₂.pUp g t ∧ x₂.pUp g t ≤ pMax g * x₁.uBin g t) ∧
  (∀ g : G, ∀ t : Fin T, 0 ≤ x₂.pDown g t ∧ x₂.pDown g t ≤ pMax g * x₁.uBin g t) ∧
  (∀ g : G, ∀ t : Fin T, x₂.pUp g t ≤ pMax g * x₂.dReg g t) ∧
  (∀ g : G, ∀ t : Fin T, x₂.pDown g t ≤ pMax g * (1 - x₂.dReg g t)) ∧
  (∀ g : G, ∀ t : Fin T, x₁.uBin g t * pMin g ≤ x₂.pGenScen g t ∧
    x₂.pGenScen g t ≤ x₁.uBin g t * pMax g) ∧
  (∀ g : G, ∀ t : Fin T, ∀ h : t.val + 1 < T,
    rd g ≤ x₂.pGenScen g ⟨t.val + 1, h⟩ - x₂.pGenScen g t ∧
      x₂.pGenScen g ⟨t.val + 1, h⟩ - x₂.pGenScen g t ≤ ru g) ∧
  (∀ r : R, ∀ t : Fin T, 0 ≤ x₂.pCurt r t ∧ x₂.pCurt r t ≤ pRES r t) ∧
  (∀ l : L, ∀ t : Fin T, 0 ≤ x₂.pShed l t ∧ x₂.pShed l t ≤ pLoad l t) ∧
  (∀ g : G, ∀ t : Fin T, IsBinary (x₂.dReg g t))

/-- Day-ahead generation, no-load, and start-up/shut-down cost `C^{DA,g}` (Equation 25b). -/
def ucDayAheadCost {G : Type*} [Fintype G] {T : ℕ} (cPG cNL : G → ℝ)
    (x₁ : UcFirstStage G T) : ℝ :=
  ∑ t : Fin T, ∑ g : G, (cPG g * x₁.pGen g t + cNL g * x₁.uBin g t + x₁.cStart g t)

/-- Scenario-specific intraday generator regulation cost `C^{IN,g}_s` (Equation 25c). -/
def ucScenarioBalancingCost {V G R L : Type*} [Fintype G] {T : ℕ} (cUp cDown : G → ℝ)
    (x₂ : UcSecondStage V G R L T) : ℝ :=
  ∑ t : Fin T, ∑ g : G, (cUp g * x₂.pUp g t + cDown g * x₂.pDown g t)

/-- Scenario-specific intraday RES curtailment and load shedding penalty cost `C^{IN,p}_s`
(Equation 25d). -/
def ucScenarioPenaltyCost {V G R L : Type*} [Fintype R] [Fintype L] {T : ℕ}
    (dt cCurt cShed : ℝ) (x₂ : UcSecondStage V G R L T) : ℝ :=
  ∑ t : Fin T, dt * (∑ r : R, cCurt * x₂.pCurt r t + ∑ l : L, cShed * x₂.pShed l t)

/-- Nonnegativity of start-up/shut-down cost `C^{SC}_{g,t}` from Equation (26l) when
`0 ≤ cOn` and `0 ≤ cOff`. -/
theorem uc_startup_cost_nonneg {v cOn cOff cStart : ℝ}
    (hcOn : 0 ≤ cOn) (hcOff : 0 ≤ cOff)
    (hOn : v * cOn ≤ cStart) (hOff : -v * cOff ≤ cStart) :
    0 ≤ cStart := by
  rcases le_total 0 v with hv | hv
  · exact (mul_nonneg hv hcOn).trans hOn
  · have hNeg : 0 ≤ -v := neg_nonneg.mpr hv
    exact (mul_nonneg hNeg hcOff).trans hOff

/-- When generator `g` is off (`u_{g,t} = 0`), its scheduled generation `P_{g,t}`, up/down
regulations `P^+_{g,s,t}, P^-_{g,s,t}`, and intraday output `P_{g,s,t}` all vanish
(Equations 26d, 26f, 26h, 26i). -/
theorem uc_zero_output_when_off {pGen pUp pDown pGenScen pMin pMax : ℝ}
    (hu : (0 : ℝ) * pMin ≤ pGen ∧ pGen ≤ (0 : ℝ) * pMax)
    (hUp : 0 ≤ pUp ∧ pUp ≤ pMax * 0)
    (hDown : 0 ≤ pDown ∧ pDown ≤ pMax * 0)
    (hScen : pGenScen = pGen + pUp - pDown) :
    pGen = 0 ∧ pUp = 0 ∧ pDown = 0 ∧ pGenScen = 0 := by
  simp only [zero_mul, mul_zero] at hu hUp hDown
  have hpGen : pGen = 0 := le_antisymm hu.2 hu.1
  have hpUp : pUp = 0 := le_antisymm hUp.2 hUp.1
  have hpDown : pDown = 0 := le_antisymm hDown.2 hDown.1
  refine ⟨hpGen, hpUp, hpDown, ?_⟩
  rw [hScen, hpGen, hpUp, hpDown]
  ring

/-- Generator up/down regulation complementarity `P^+_{g,s,t} * P^-_{g,s,t} = 0` from
`D_{g,s,t} ∈ {0, 1}` (Equation 26g). -/
theorem uc_regulation_complementarity {d pUp pDown pMax : ℝ}
    (hd : IsBinary d) (hUp : 0 ≤ pUp ∧ pUp ≤ pMax * d)
    (hDown : 0 ≤ pDown ∧ pDown ≤ pMax * (1 - d)) :
    pUp * pDown = 0 := by
  rcases hd with rfl | rfl
  · have hUp0 : pUp = 0 := le_antisymm (by simpa using hUp.2) hUp.1
    simp [hUp0]
  · have hDown0 : pDown = 0 := le_antisymm (by simpa using hDown.2) hDown.1
    simp [hDown0]

/-- Skew-symmetry of DC power flows `P_{ji,s,t} = -P_{ij,s,t}` when `B_{ji} = B_{ij}`
(Equation 26a). -/
theorem uc_dc_flow_skew_symm {b ij ji ti tj : ℝ}
    (hij : ij = b * (ti - tj)) (hji : ji = b * (tj - ti)) :
    ji = -ij := by
  rw [hij, hji]
  ring

end UnitCommitment

/-! ### 3. Intended-domain non-vacuity witness and Appendix A boundary counterexample -/

section NonVacuityAndCounterexample

private noncomputable def witnessWeights : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4
  | 2 => 1 / 4

private def witnessDemand : Fin 3 → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 4

private def witnessRecourse (i : Fin 3) (z : ℝ) : ℝ :=
  (z - witnessDemand i) ^ 2

private def witnessZStar : Fin 3 → ℝ :=
  witnessDemand

private def witnessCluster : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}

private def witnessRep : Fin 2 → Fin 3
  | 0 => 0
  | 1 => 2

private lemma witness_isProbWeights : IsProbWeights witnessWeights := by
  rw [isProbWeights_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [witnessWeights]
  · simp [Fin.sum_univ_three, witnessWeights]
    norm_num

private lemma witness_isScenarioPartition : IsScenarioPartition witnessCluster := by
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, fun i ↦ ?_⟩
  · fin_cases k <;> simp [witnessCluster]
  · fin_cases k₁ <;> fin_cases k₂ <;> simp_all [witnessCluster]
  · fin_cases i
    · exact ⟨0, by simp [witnessCluster]⟩
    · exact ⟨0, by simp [witnessCluster]⟩
    · exact ⟨1, by simp [witnessCluster]⟩

private lemma witness_opt :
    ∀ m : Fin 3, witnessZStar m ∈ Set.Icc (0 : ℝ) 4 ∧
      IsMinOn (scenarioObj (fun _ : ℝ ↦ (0 : ℝ)) witnessRecourse m) (Set.Icc (0 : ℝ) 4)
        (witnessZStar m) := by
  intro m
  refine ⟨?_, ?_⟩
  · fin_cases m <;> norm_num [witnessZStar, witnessDemand]
  · rw [isMinOn_iff]
    intro z _
    simp only [scenarioObj_apply, witnessRecourse, witnessZStar, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact sq_nonneg (z - witnessDemand m)

/-- **Intended-domain non-vacuity witness**: constructs a concrete three-scenario two-stage
stochastic optimization instance on `Z = [0, 4]` with probability weights `(1/2, 1/4, 1/4)`,
scenario-optimal decisions `(0, 2, 4)`, and a two-cluster reduction `{0, 1} ∪ {2}` (`K = 2`)
simultaneously satisfying:
1. `IsProbWeights`, `IsScenarioPartition`, and `IsMILPClusterFeasible` with `K = 2`,
2. Strictly positive pairwise problem-driven distances (`d(0, 1) = 8`, `d(0, 2) = 32`),
3. Strictly positive `spdd = 2` and `pddbi > 0`, and
4. The PDSR optimality gap sandwich `0 ≤ srOptimalityGap ≤ 2 * h M * spdd`. -/
theorem exists_nondegenerate_pdsr_witness :
    ∃ (Z : Set ℝ) (f : ℝ → ℝ) (G : Fin 3 → ℝ → ℝ) (γ : Fin 3 → ℝ)
      (zStar : Fin 3 → ℝ) (C : Fin 2 → Finset (Fin 3)) (rep : Fin 2 → Fin 3)
      (u : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (l : Fin 3 → ℝ),
      IsProbWeights γ ∧
      IsScenarioPartition C ∧
      IsMILPClusterFeasible γ (problemSpaceMatrix f G zStar) u v l 2 ∧
      0 < problemDrivenDist f G zStar 0 1 ∧
      0 < problemDrivenDist f G zStar 0 2 ∧
      0 < spdd f G γ zStar C rep ∧
      0 < pddbi f G γ zStar C rep ∧
      ∃ (zStarZeta zStarXi : ℝ),
        zStarZeta ∈ Z ∧
        zStarXi ∈ Z ∧
        IsMinOn (twoStageObjective f γ G) Z zStarXi ∧
        IsMinOn (reducedTwoStageObj f G γ C rep) Z zStarZeta ∧
        0 ≤ srOptimalityGap f G γ zStarZeta zStarXi ∧
        srOptimalityGap f G γ zStarZeta zStarXi ≤
          2 * (16 : ℝ) * spdd f G γ zStar C rep := by
  let Z : Set ℝ := Set.Icc 0 4
  let f : ℝ → ℝ := fun _ ↦ 0
  obtain ⟨u, v, l, hMILP, _⟩ :=
    exists_isMILPClusterFeasible_of_partition (f := f) (G := witnessRecourse)
      (γ := witnessWeights) (zStar := witnessZStar) (rep := witnessRep)
      witness_isScenarioPartition
      (fun k ↦ by fin_cases k <;> simp [witnessCluster, witnessRep])
  have hd01 : problemDrivenDist f witnessRecourse witnessZStar 0 1 = 8 := by
    simp [problemDrivenDist_apply, scenarioObj_apply, f, witnessRecourse, witnessZStar,
      witnessDemand]
    norm_num
  have hd02 : problemDrivenDist f witnessRecourse witnessZStar 0 2 = 32 := by
    simp [problemDrivenDist_apply, scenarioObj_apply, f, witnessRecourse, witnessZStar,
      witnessDemand]
    norm_num
  have hSpdd :
      spdd f witnessRecourse witnessWeights witnessZStar witnessCluster witnessRep = 2 := by
    rw [spdd_apply, Fin.sum_univ_two]
    simp [witnessCluster, witnessRep, witnessWeights, problemDrivenDist_apply,
      scenarioObj_apply, f, witnessRecourse, witnessZStar, witnessDemand]
    norm_num
  have hDisp0 :
      clusterDispersion f witnessRecourse witnessWeights witnessZStar
        (witnessCluster 0) (witnessRep 0) = 8 / 3 := by
    simp [clusterDispersion_apply, groupWeight_apply, witnessCluster, witnessRep,
      witnessWeights, problemDrivenDist_apply, scenarioObj_apply, f, witnessRecourse,
      witnessZStar, witnessDemand]
    norm_num
  have hDisp1 :
      clusterDispersion f witnessRecourse witnessWeights witnessZStar
        (witnessCluster 1) (witnessRep 1) = 0 := by
    simp [clusterDispersion_apply, witnessCluster, witnessRep, problemDrivenDist_apply,
      scenarioObj_apply, f, witnessRecourse, witnessZStar, witnessDemand]
  have hRatio0 :
      (1 / 12 : ℝ) ≤ pddbiClusterRatio f witnessRecourse witnessWeights witnessZStar
        witnessCluster witnessRep 0 := by
    rw [pddbiClusterRatio_apply]
    refine le_trans ?_ (le_csSup ((Set.toFinite _).bddAbove) ⟨1, by decide, rfl⟩)
    dsimp only
    rw [hDisp0, hDisp1, show witnessRep 0 = 0 from rfl, show witnessRep 1 = 2 from rfl, hd02]
    norm_num
  have hRatio1 :
      (1 / 12 : ℝ) ≤ pddbiClusterRatio f witnessRecourse witnessWeights witnessZStar
        witnessCluster witnessRep 1 := by
    rw [pddbiClusterRatio_apply]
    refine le_trans ?_ (le_csSup ((Set.toFinite _).bddAbove) ⟨0, by decide, rfl⟩)
    dsimp only
    have hd20 : problemDrivenDist f witnessRecourse witnessZStar 2 0 = 32 := by
      rw [problemDrivenDist_symm]; exact hd02
    rw [hDisp0, hDisp1, show witnessRep 0 = 0 from rfl, show witnessRep 1 = 2 from rfl, hd20]
    norm_num
  have hPddbiPos :
      0 < pddbi f witnessRecourse witnessWeights witnessZStar witnessCluster witnessRep := by
    rw [pddbi_apply, Fin.sum_univ_two]
    norm_num at *
    linarith
  have hXiMin : IsMinOn (twoStageObjective f witnessWeights witnessRecourse) Z (3 / 2) := by
    rw [isMinOn_iff]
    intro z _
    simp only [twoStageObjective_apply, Fin.sum_univ_three, f,
      witnessWeights, witnessRecourse, witnessDemand]
    nlinarith [sq_nonneg (z - 3 / 2)]
  have hZetaMin :
      IsMinOn
        (reducedTwoStageObj f witnessRecourse witnessWeights witnessCluster witnessRep) Z 1 := by
    rw [isMinOn_iff]
    intro z _
    simp only [reducedTwoStageObj_apply, Fin.sum_univ_two, groupWeight_apply,
      witnessCluster, witnessRep, witnessWeights, f, witnessRecourse, witnessDemand]
    norm_num
    nlinarith [sq_nonneg (z - 1)]
  have hGapVal :
      srOptimalityGap f witnessRecourse witnessWeights 1 (3 / 2) = 1 / 4 := by
    simp only [srOptimalityGap_apply, twoStageObjective_apply, Fin.sum_univ_three, f,
      witnessWeights, witnessRecourse, witnessDemand]
    norm_num
  refine ⟨Z, f, witnessRecourse, witnessWeights, witnessZStar, witnessCluster, witnessRep,
    u, v, l, witness_isProbWeights, witness_isScenarioPartition, hMILP,
    by linarith, by linarith, by linarith, hPddbiPos,
    1, 3 / 2, ?_, ?_, hXiMin, hZetaMin, ?_, ?_⟩
  · simp [Z]
  · simp [Z]; norm_num
  · linarith
  · rw [hGapVal, hSpdd]
    norm_num

/-- **Appendix A strict-inequality counterexample**: on `Z = {0} ⊂ ℝ` with identically zero
scenario objective `F(z, ξ) = 0`, `problemDrivenDist f G zStar 0 1 = 0` and
`pddBoundVal Z f G m = 0` for all `m`, so the strict inequality
`d(ζₖ, ξᵢ) < λ₀(ζₖ) + λ₀(ξᵢ)` (`0 < 0`) fails when `λ₀(ξ) = 2 sup_{z ∈ Z} |F(z, ξ)|`. -/
theorem c4_strict_zero_objective_counterexample :
    ∃ (Z : Set ℝ) (f : ℝ → ℝ) (G : Fin 2 → ℝ → ℝ) (zStar : Fin 2 → ℝ),
      Z.Nonempty ∧
      (∀ z ∈ Z, ‖z‖ ≤ 0) ∧
      (∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m)) ∧
      ¬ (problemDrivenDist f G zStar 0 1 < pddBoundVal Z f G 0 + pddBoundVal Z f G 1) := by
  refine ⟨{0}, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, Set.singleton_nonempty 0, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Set.mem_singleton_iff] at hz
    simp [hz]
  · intro m
    refine ⟨Set.mem_singleton 0, ?_⟩
    rw [isMinOn_iff]
    intro z _
    simp [scenarioObj_apply]
  · simp [problemDrivenDist_apply, pddBoundVal_apply, scenarioObj_apply]

/-- **Concrete ADN dispatch non-vacuity witness**: constructs a two-bus (`Fin 2`), two-period
(`T = 2`) active distribution network with directed line `0 → 1` (`r 0 1 = 1/100`, `x 0 1 = 2/100`),
jointly satisfying `IsAdnFirstStageFeasible` and `IsAdnSecondStageFeasible` with positive line
power flow (`pFlow 0 1 0 = 3 > 0`), nontrivial LinDistFlow voltage drop (`vSq 1 0 = 47/50 < 1`),
and active energy storage charging/discharging (`pCh 1 0 = 1 > 0`, `pDis 1 1 = 1 > 0`). -/
theorem exists_nondegenerate_adn_feasible :
    ∃ (dt : ℝ) (adj : Fin 2 → Fin 2 → Prop) (r x : Fin 2 → Fin 2 → ℝ)
      (vMin vMax etaC etaD pESMax eCapMax : Fin 2 → ℝ)
      (socMin socMax pTradeMax : ℝ) (pRES pLoad qLoad : Fin 2 → Fin 2 → ℝ)
      (x₁ : AdnFirstStage (Fin 2) 2) (x₂ : AdnSecondStage (Fin 2) 2),
      IsAdnFirstStageFeasible pTradeMax eCapMax x₁ ∧
      IsAdnSecondStageFeasible dt adj r x vMin vMax etaC etaD pESMax socMin socMax
        pTradeMax pRES pLoad qLoad x₁ x₂ ∧
      0 < x₂.pFlow 0 1 0 ∧
      x₂.vSq 1 0 < x₂.vSq 0 0 ∧
      0 < x₂.pCh 1 0 ∧
      0 < x₂.pDis 1 1 := by
  let adj : Fin 2 → Fin 2 → Prop := fun i j ↦ i = 0 ∧ j = 1
  let r : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 / 100 else 0
  let x : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 2 / 100 else 0
  let vMin : Fin 2 → ℝ := fun _ ↦ 9 / 10
  let vMax : Fin 2 → ℝ := fun _ ↦ 11 / 10
  let etaC : Fin 2 → ℝ := fun _ ↦ 1
  let etaD : Fin 2 → ℝ := fun _ ↦ 1
  let pESMax : Fin 2 → ℝ := fun _ ↦ 2
  let eCapMax : Fin 2 → ℝ := fun _ ↦ 5
  let pRES : Fin 2 → Fin 2 → ℝ := fun j t ↦ if j = 0 ∧ t = 0 then 3 else 0
  let pLoad : Fin 2 → Fin 2 → ℝ := fun j t ↦ if j = 1 then (if t = 0 then 2 else 1) else 0
  let qLoad : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let x₁ : AdnFirstStage (Fin 2) 2 :=
    { pTrade := fun t ↦ if t = 0 then 1 else -1
      eCap := fun j ↦ if j = 1 then 2 else 1 }
  let x₂ : AdnSecondStage (Fin 2) 2 :=
    { pCurt := fun _ _ ↦ 0
      pShed := fun _ _ ↦ 0
      qShed := fun _ _ ↦ 0
      pCh := fun j t ↦ if j = 1 ∧ t = 0 then 1 else 0
      pDis := fun j t ↦ if j = 1 ∧ t = 1 then 1 else 0
      dES := fun j t ↦ if j = 1 ∧ t = 1 then 1 else 0
      pUp := fun _ ↦ 0
      pDown := fun _ ↦ 0
      dTrade := fun _ ↦ 0
      pInj := fun j t ↦ if j = 0 then (if t = 0 then -3 else 0) else (if t = 0 then 3 else 0)
      qInj := fun _ _ ↦ 0
      pFlow := fun i j t ↦ if i = 0 ∧ j = 1 ∧ t = 0 then 3 else 0
      qFlow := fun _ _ _ ↦ 0
      vSq := fun j t ↦ if j = 1 ∧ t = 0 then 47 / 50 else 1
      soc := fun j t ↦ if j = 1 then (if t = 1 then 1 else 1 / 2) else 1 / 2 }
  refine ⟨1, adj, r, x, vMin, vMax, etaC, etaD, pESMax, eCapMax, 0, 1, 5, pRES, pLoad, qLoad,
    x₁, x₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t ↦ ?_, fun j ↦ ?_⟩
    · fin_cases t <;> simp [x₁] <;> norm_num
    · fin_cases j <;> simp [x₁, eCapMax]; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j t hadj
      rcases hadj with ⟨rfl, rfl⟩
      fin_cases t <;> simp [x₂, r, x]; norm_num
    · intro i j t hnad
      fin_cases i <;> fin_cases j <;> fin_cases t <;> simp_all [adj, x₂]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂, vMin, vMax] <;> norm_num
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂, pRES]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂, pLoad]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₁, x₂, etaC, etaD] <;> norm_num
    · intro j
      fin_cases j <;> simp [x₂, etaC, etaD]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂, pESMax]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂, pESMax]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂] <;> norm_num
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂]
    · intro t
      fin_cases t <;> simp [x₂]
    · intro t
      fin_cases t <;> simp [x₂]
    · intro t
      fin_cases t <;> simp [x₁, x₂] <;> norm_num
    · intro t
      fin_cases t <;> simp [x₂]
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂, pLoad, pRES]; norm_num
    · intro j t
      fin_cases j <;> fin_cases t <;> simp [x₂, qLoad]
  · simp [x₂]
  · simp [x₂]; norm_num
  · simp [x₂]
  · simp [x₂]

/-- **Concrete UC dispatch non-vacuity witness**: constructs a two-bus (`Fin 2`), two-period
(`T = 2`) unit commitment instance with DC power flow (`bSus 0 1 = 10`), jointly satisfying
`IsUcFirstStageFeasible` and `IsUcSecondStageFeasible` with positive DC line flow
(`pFlow 0 1 0 = 3 > 0`), nontrivial bus voltage phase angle difference (`theta 1 0 < theta 0 0`),
and active generator commitment and dispatch (`uBin 0 0 = 1`, `pGenScen 0 0 = 2 > 0`). -/
theorem exists_nondegenerate_uc_feasible :
    ∃ (refBus : Fin 2) (genBus : Fin 1 → Fin 2) (resBus : Fin 1 → Fin 2)
      (loadBus : Fin 1 → Fin 2) (bSus : Fin 2 → Fin 2 → ℝ)
      (pMin pMax rd ru cOn cOff : Fin 1 → ℝ) (tOn tOff : Fin 1 → ℕ) (uInit : Fin 1 → ℝ)
      (pRES : Fin 1 → Fin 2 → ℝ) (pLoad : Fin 1 → Fin 2 → ℝ)
      (x₁ : UcFirstStage (Fin 1) 2) (x₂ : UcSecondStage (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2),
      IsUcFirstStageFeasible pMin pMax rd ru cOn cOff tOn tOff uInit x₁ ∧
      IsUcSecondStageFeasible refBus genBus resBus loadBus bSus pMin pMax rd ru
        pRES pLoad x₁ x₂ ∧
      0 < x₂.pFlow 0 1 0 ∧
      x₂.theta 1 0 < x₂.theta 0 0 ∧
      0 < x₂.pGenScen 0 0 := by
  let bSus : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 10 else 0
  let pMin : Fin 1 → ℝ := fun _ ↦ 1
  let pMax : Fin 1 → ℝ := fun _ ↦ 5
  let rd : Fin 1 → ℝ := fun _ ↦ -2
  let ru : Fin 1 → ℝ := fun _ ↦ 2
  let cOn : Fin 1 → ℝ := fun _ ↦ 10
  let cOff : Fin 1 → ℝ := fun _ ↦ 5
  let tOn : Fin 1 → ℕ := fun _ ↦ 1
  let tOff : Fin 1 → ℕ := fun _ ↦ 1
  let uInit : Fin 1 → ℝ := fun _ ↦ 1
  let pRES : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let pLoad : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 3
  let x₁ : UcFirstStage (Fin 1) 2 :=
    { pGen := fun _ _ ↦ 2
      uBin := fun _ _ ↦ 1
      cStart := fun _ _ ↦ 0 }
  let x₂ : UcSecondStage (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2 :=
    { dReg := fun _ _ ↦ 0
      pUp := fun _ _ ↦ 0
      pDown := fun _ _ ↦ 0
      pGenScen := fun _ _ ↦ 2
      pCurt := fun _ _ ↦ 0
      pShed := fun _ _ ↦ 0
      theta := fun b _ ↦ if b = 0 then 3 / 10 else 0
      pFlow := fun i j _ ↦ if i = 0 ∧ j = 1 then 3 else 0 }
  have hPi : (3 / 10 : ℝ) ≤ Real.pi / 3 := by
    have hGe : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  have hPiNonneg : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, bSus, pMin, pMax, rd, ru, cOn, cOff, tOn, tOff,
    uInit, pRES, pLoad, x₁, x₂, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun g t ↦ ?_, fun g t ↦ ?_, fun g t h ↦ ?_, fun g t ↦ ?_, fun g t hEnd ↦ ?_,
      fun g t hEnd ↦ ?_⟩
    · simp [x₁]
    · simp [x₁, pMin, pMax]; norm_num
    · simp [x₁, rd, ru]
    · fin_cases g; fin_cases t <;> simp [x₁, uInit]
    · fin_cases g; fin_cases t <;> simp [x₁, tOn, uInit]
    · fin_cases g; fin_cases t <;> simp [x₁, tOff, uInit]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j t
      fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [x₂, bSus] <;> norm_num
    · intro b t
      fin_cases b <;> fin_cases t <;> simp [x₂, pRES, pLoad] <;> norm_num
    · intro t
      simp [x₂]
    · intro i t
      fin_cases i <;> (dsimp [x₂]; constructor <;> linarith)
    · intro g t
      simp [x₁, x₂]
    · intro g t
      simp [x₁, x₂, pMax]
    · intro g t
      simp [x₁, x₂, pMax]
    · intro g t
      simp [x₂]
    · intro g t
      simp [x₂, pMax]
    · intro g t
      simp [x₁, x₂, pMin, pMax]; norm_num
    · intro g t h
      simp [x₂, rd, ru]
    · intro r t
      simp [x₂, pRES]
    · intro l t
      simp [x₂, pLoad]
    · intro g t
      simp [x₂]
  · simp [x₂]
  · simp [x₂]
  · simp [x₂]

end NonVacuityAndCounterexample

end Papers.arxiv_2404_07810
