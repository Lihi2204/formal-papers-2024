module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Brown, Greg Droge, Jacob Gunther,
   "A Position Allocation Approach to the Scheduling of Battery-Electric Bus Charging",
   arXiv:2405.11365 (v1), https://arxiv.org/abs/2405.11365v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11365.FleetQueuing
public import PaperLib.Optimization.IntegerProgramming.RectanglePacking.BilinearProduct

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Battery Charge Dynamics, Glover Linearization, and the BEB Charging MILP

Formalization of Section 3.2 (`\label{sec:batt_dynamics}`, Eqs. `(4)`–`(8)`) and Section 3.3
(`\label{sec:BEB_MILP}`, Eqs. `(9)`–`(10)`) together with the Section 4.1 cost-weight specialization
of Alexander Brown, Greg Droge, and Jacob Gunther, "A Position Allocation Approach to the Scheduling
of Battery-Electric Bus Charging" (`arXiv:2405.11365v1`).

## Main declarations

- **BEB charging problem instance and standing assumptions**: `BEBChargingProblem`,
  `BEBChargingProblem.IsWellPosed`, `bebObjective`, `bebObjective_def`.
- **BEB Charging MILP feasibility Eq. `(10a)`–`(10u)`**: `IsBEBChargingFeasible`,
  `isBEBChargingFeasible_def`, `isBEBChargingFeasible_iff`.
- **Unique active queue selection and Glover linearization**:
  `IsBEBChargingFeasible.existsUnique_activeQueue`, `IsBEBChargingFeasible.activeQueue`,
  `IsBEBChargingFeasible.activeQueue_spec`, `IsBEBChargingFeasible.activeQueue_eq`,
  `IsBEBChargingFeasible.g_eq_s_mul_w`, `IsBEBChargingFeasible.s_mem_Icc_bigM`,
  `IsBEBChargingFeasible.v_eq_queueIndex_activeQueue`,
  `IsBEBChargingFeasible.toIsDiscreteQueuingFeasible`.
- **Linear SOC propagation, day-long SOC invariants, and fleet energy conservation**:
  `IsBEBChargingFeasible.next_charge_eq`, `IsBEBChargingFeasible.idle_next_charge_eq`,
  `IsBEBChargingFeasible.min_soc_all_visits`, `IsBEBChargingFeasible.max_soc_all_visits`,
  `IsBEBChargingFeasible.bus_energy_balance`, `IsBEBChargingFeasible.total_energy_consumed_eq`,
  `IsBEBChargingFeasible.total_energy_consumed_ge`.
- **Objective decomposition and joint non-vacuity witness**:
  `bebObjective_eq_assign_plus_energy`, `bebObjective_eq_assign_plus_consumed_energy`,
  `twoBusFiveVisitBEB`, `twoBusFiveVisitBEB_isWellPosed`, `twoBusFiveVisitBEB_feasible_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11365v1`):

- `\label{sec:batt_dynamics}` (standing assumptions $\alpha_b \kappa_b \ge \beta_b \kappa_b$,
  idle queues $r_q = 0$ for $q \le n_B$, Eqs. `(4)`–`(8)`): `BEBChargingProblem`,
  `BEBChargingProblem.IsWellPosed`, `IsBEBChargingFeasible.g_eq_s_mul_w`,
  `IsBEBChargingFeasible.v_eq_queueIndex_activeQueue`, `IsBEBChargingFeasible.next_charge_eq`,
  `IsBEBChargingFeasible.idle_next_charge_eq`, `IsBEBChargingFeasible.min_soc_all_visits`,
  `IsBEBChargingFeasible.max_soc_all_visits`.
- `\label{eq:objective}` and `\label{eq:dynconstrs}`: `bebObjective`,
  `IsBEBChargingFeasible`, `IsBEBChargingFeasible.toIsDiscreteQueuingFeasible`,
  `IsBEBChargingFeasible.bus_energy_balance`, `IsBEBChargingFeasible.total_energy_consumed_eq`,
  `IsBEBChargingFeasible.total_energy_consumed_ge`.
- `\label{beb-scenario}` (lines 556–561 cost weights $m_q$ and $\epsilon_q = r_q$):
  `bebObjective_eq_assign_plus_energy`, `bebObjective_eq_assign_plus_consumed_energy`,
  `twoBusFiveVisitBEB`, `twoBusFiveVisitBEB_isWellPosed`, `twoBusFiveVisitBEB_feasible_witness`.

## Formalization Notes

- **Subscript typos in Eq. `(10g)`, `(10j)`, and `(10m)`**: Section 3.3 Eq. `(10g)` writes
  $\eta_{\Gamma^0_b} = \alpha_{\Gamma_i} \kappa_{\Gamma_i}$
  with an unbound index $i$ in place of $b$; Eq. `(10j)` writes
  $\eta_{\gamma_i}$ (lowercase $\gamma_i$) in place of $\eta_{\Upsilon_i}$ for non-final visits
  $\Upsilon_i \ne \varnothing$; and Eq. `(10m)` writes
  $\eta_{\Gamma^f_b} \ge \beta_{\Gamma_f} \kappa_{\Gamma_f}$ in place of $\beta_b \kappa_b$.
  `IsBEBChargingFeasible` formalizes the intended bus-indexed equations $\eta_{\Gamma^0_b} =
  \alpha_b \kappa_b$, $\eta_{\Upsilon_i} = \eta_i + \sum_q g_{iq} r_q - \Delta_i$ for
  $\Upsilon_i \ne \varnothing$, and $\eta_{\Gamma^f_b} \ge \beta_b \kappa_b$.
- **End-of-day SOC equality `(3.2)` vs. inequality `(10m)`**: Section 3.2 line 366 writes
  $\eta_{\Gamma^f_b} = \beta_b \kappa_b$, whereas Section 3.2 line 352 prose and Section 3.3
  Eq. `(10m)` specify the minimum threshold $\eta_{\Gamma^f_b} \ge \beta_b \kappa_b$.
-/

@[expose] public section

namespace Papers.arxiv_2405_11365

open Optimization PaperLib.Optimization

/-! ### 1. BEB charging problem instance, standing assumptions, and objective -/

section BEBDefinition

/-- Full problem instance of the Battery-Electric Bus (BEB) Charging MILP,
extending `FleetVisitStructure nB nC nV` with battery capacities $\kappa_b$, initial/final/minimum
SOC fractions $(\alpha_b, \beta_b, \nu_b)$, inter-visit route discharges $\Delta_i$, queue charge
rates $r_q$, assignment costs $m_q$, usage costs $\epsilon_q$, and Glover Big-$M$ constant $M$. -/
@[ext]
structure BEBChargingProblem (nB nC nV : ℕ) extends FleetVisitStructure nB nC nV where
  /-- Battery capacity $\kappa_b$ (kWh) of bus `b`. -/
  capacity : Fin nB → ℝ
  /-- Beginning-of-day SOC fraction $\alpha_b$ of bus `b`. -/
  initSocPct : Fin nB → ℝ
  /-- Minimum required end-of-day SOC fraction $\beta_b$ of bus `b`. -/
  finalSocPct : Fin nB → ℝ
  /-- Minimum allowed operational SOC fraction $\nu_b$ of bus `b`. -/
  minSocPct : Fin nB → ℝ
  /-- Pre-calculated route energy discharge $\Delta_i$ (kWh) after visit `i`. -/
  routeDischarge : Fin nV → ℝ
  /-- Charge rate $r_q$ (kW) of queue `q` (`0` on idle queues). -/
  chargeRate : Fin (nB + nC) → ℝ
  /-- Fixed assignment cost $m_q$ of assigning a visit to queue `q`. -/
  assignCost : Fin (nB + nC) → ℝ
  /-- Per-unit-time usage cost $\epsilon_q$ of charging on queue `q`. -/
  usageCost : Fin (nB + nC) → ℝ
  /-- Glover linearization upper bound $M$ on charging durations $s_i$. -/
  bigM : ℝ

/-- Standing parameter assumptions of Section 3.2: coherent per-bus
visit chains, positive battery capacities $\kappa_b > 0$, initial SOC bounds
$\nu_b \le \alpha_b \le 1$ and $\beta_b \le \alpha_b$, zero charge rate $r_q = 0$ on the first
$n_B$ idle queues, nonnegative charge rates on charger queues, and $T \le M$. -/
def BEBChargingProblem.IsWellPosed {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV) : Prop :=
  P.toFleetVisitStructure.IsCoherentChain ∧
  (∀ b : Fin nB, 0 < P.capacity b) ∧
  (∀ b : Fin nB,
    P.minSocPct b ≤ P.initSocPct b ∧ P.initSocPct b ≤ 1 ∧ P.finalSocPct b ≤ P.initSocPct b) ∧
  (∀ q : Fin (nB + nC), IsIdleQueue q → P.chargeRate q = 0) ∧
  (∀ q : Fin (nB + nC), IsChargerQueue q → 0 ≤ P.chargeRate q) ∧
  P.horizon ≤ P.bigM

lemma BEBChargingProblem.isWellPosed_def {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV) :
    P.IsWellPosed =
      (P.toFleetVisitStructure.IsCoherentChain ∧
        (∀ b : Fin nB, 0 < P.capacity b) ∧
        (∀ b : Fin nB,
          P.minSocPct b ≤ P.initSocPct b ∧ P.initSocPct b ≤ 1 ∧ P.finalSocPct b ≤ P.initSocPct b) ∧
        (∀ q : Fin (nB + nC), IsIdleQueue q → P.chargeRate q = 0) ∧
        (∀ q : Fin (nB + nC), IsChargerQueue q → 0 ≤ P.chargeRate q) ∧
        P.horizon ≤ P.bigM) := rfl

@[simp, grind =]
lemma BEBChargingProblem.isWellPosed_iff {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV) :
    P.IsWellPosed ↔
      P.toFleetVisitStructure.IsCoherentChain ∧
      (∀ b : Fin nB, 0 < P.capacity b) ∧
      (∀ b : Fin nB,
        P.minSocPct b ≤ P.initSocPct b ∧ P.initSocPct b ≤ 1 ∧ P.finalSocPct b ≤ P.initSocPct b) ∧
      (∀ q : Fin (nB + nC), IsIdleQueue q → P.chargeRate q = 0) ∧
      (∀ q : Fin (nB + nC), IsChargerQueue q → 0 ≤ P.chargeRate q) ∧
      P.horizon ≤ P.bigM := Iff.rfl

/-- Section 3.3 Eq. `(9)` BEB Charging MILP objective:
`∑ i, ∑ q, (w i q * P.assignCost q + g i q * P.usageCost q)`. -/
def bebObjective {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (w g : Fin nV → Fin (nB + nC) → ℝ) : ℝ :=
  ∑ i : Fin nV, ∑ q : Fin (nB + nC), (w i q * P.assignCost q + g i q * P.usageCost q)

lemma bebObjective_def {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (w g : Fin nV → Fin (nB + nC) → ℝ) :
    bebObjective P w g =
      ∑ i : Fin nV, ∑ q : Fin (nB + nC), (w i q * P.assignCost q + g i q * P.usageCost q) := rfl

end BEBDefinition

/-! ### 2. BEB Charging MILP constraint system Eq. `(10a)`–`(10u)` -/

section BEBFeasibility

/-- Full Section 3.3 BEB Charging MILP constraint system Eq. `(10a)`–`(10u)`:
- `(10a)`–`(10e)` and `(10t)` for $\sigma, \psi$: `IsUnitStripPackingBigM`;
- `(10n)`–`(10q)` and `(10t)` for $w$: binary $w_{iq} \in \{0, 1\}$ and Glover linearization
  `IsNonnegBinProduct P.bigM (s i) (w i q) (g i q)`;
- `(10r)`–`(10s)`: SOS1 simplex $\sum_q w_{iq} = 1$ and discrete queue coordinate
  $v_i = \sum_q \mathrm{queueIndex}(q) w_{iq}$;
- `(10f)`, `(10h)`, `(10i)`: $s_i + u_i = d_i$, $a_i \le u_i \le T - s_i$, and $d_i \le \tau_i$;
- `(10g)`, `(10j)`–`(10m)`: initial SOC $\eta_{\Gamma^0_b} = \alpha_b \kappa_b$, chain SOC
  propagation $\eta_i + \sum_q g_{iq} r_q - \Delta_i = \eta_j$ for $\Upsilon_i = \mathrm{some}\,j$,
  post-route minimum SOC
  $\eta_i + \sum_q g_{iq} r_q - \Delta_i \ge \nu_{\Gamma_i} \kappa_{\Gamma_i}$, battery capacity cap
  $\eta_i + \sum_q g_{iq} r_q \le \kappa_{\Gamma_i}$, and end-of-day minimum SOC
  $\eta_{\Gamma^f_b} \ge \beta_b \kappa_b$. -/
def IsBEBChargingFeasible {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (u d s v eta : Fin nV → ℝ) (w g : Fin nV → Fin (nB + nC) → ℝ)
    (σ ψ : Fin nV → Fin nV → ℝ) : Prop :=
  IsUnitStripPackingBigM P.horizon P.numQueues s u v σ ψ ∧
  (∀ i : Fin nV, ∀ q : Fin (nB + nC),
    IsBinary (w i q) ∧ IsNonnegBinProduct P.bigM (s i) (w i q) (g i q)) ∧
  (∀ i : Fin nV, ∑ q : Fin (nB + nC), w i q = 1) ∧
  (∀ i : Fin nV, v i = ∑ q : Fin (nB + nC), queueIndex q * w i q) ∧
  (∀ i : Fin nV,
    s i + u i = d i ∧
    P.arrivalTime i ≤ u i ∧
    u i ≤ P.horizon - s i ∧
    d i ≤ P.departDeadline i) ∧
  (∀ b : Fin nB, eta (P.firstVisit b) = P.initSocPct b * P.capacity b) ∧
  (∀ b : Fin nB, P.finalSocPct b * P.capacity b ≤ eta (P.finalVisit b)) ∧
  (∀ i j : Fin nV, P.nextVisit i = some j →
    eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) - P.routeDischarge i = eta j) ∧
  (∀ i : Fin nV,
    P.minSocPct (P.busOf i) * P.capacity (P.busOf i) ≤
      eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) - P.routeDischarge i) ∧
  (∀ i : Fin nV,
    eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) ≤ P.capacity (P.busOf i))

lemma isBEBChargingFeasible_def {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (u d s v eta : Fin nV → ℝ) (w g : Fin nV → Fin (nB + nC) → ℝ)
    (σ ψ : Fin nV → Fin nV → ℝ) :
    IsBEBChargingFeasible P u d s v eta w g σ ψ =
      (IsUnitStripPackingBigM P.horizon P.numQueues s u v σ ψ ∧
        (∀ i : Fin nV, ∀ q : Fin (nB + nC),
          IsBinary (w i q) ∧ IsNonnegBinProduct P.bigM (s i) (w i q) (g i q)) ∧
        (∀ i : Fin nV, ∑ q : Fin (nB + nC), w i q = 1) ∧
        (∀ i : Fin nV, v i = ∑ q : Fin (nB + nC), queueIndex q * w i q) ∧
        (∀ i : Fin nV,
          s i + u i = d i ∧
          P.arrivalTime i ≤ u i ∧
          u i ≤ P.horizon - s i ∧
          d i ≤ P.departDeadline i) ∧
        (∀ b : Fin nB, eta (P.firstVisit b) = P.initSocPct b * P.capacity b) ∧
        (∀ b : Fin nB, P.finalSocPct b * P.capacity b ≤ eta (P.finalVisit b)) ∧
        (∀ i j : Fin nV, P.nextVisit i = some j →
          eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) - P.routeDischarge i = eta j) ∧
        (∀ i : Fin nV,
          P.minSocPct (P.busOf i) * P.capacity (P.busOf i) ≤
            eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) - P.routeDischarge i) ∧
        (∀ i : Fin nV,
          eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) ≤ P.capacity (P.busOf i))) :=
  rfl

@[simp, grind =]
lemma isBEBChargingFeasible_iff {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (u d s v eta : Fin nV → ℝ) (w g : Fin nV → Fin (nB + nC) → ℝ)
    (σ ψ : Fin nV → Fin nV → ℝ) :
    IsBEBChargingFeasible P u d s v eta w g σ ψ ↔
      IsUnitStripPackingBigM P.horizon P.numQueues s u v σ ψ ∧
      (∀ i : Fin nV, ∀ q : Fin (nB + nC),
        IsBinary (w i q) ∧ IsNonnegBinProduct P.bigM (s i) (w i q) (g i q)) ∧
      (∀ i : Fin nV, ∑ q : Fin (nB + nC), w i q = 1) ∧
      (∀ i : Fin nV, v i = ∑ q : Fin (nB + nC), queueIndex q * w i q) ∧
      (∀ i : Fin nV,
        s i + u i = d i ∧
        P.arrivalTime i ≤ u i ∧
        u i ≤ P.horizon - s i ∧
        d i ≤ P.departDeadline i) ∧
      (∀ b : Fin nB, eta (P.firstVisit b) = P.initSocPct b * P.capacity b) ∧
      (∀ b : Fin nB, P.finalSocPct b * P.capacity b ≤ eta (P.finalVisit b)) ∧
      (∀ i j : Fin nV, P.nextVisit i = some j →
        eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) - P.routeDischarge i = eta j) ∧
      (∀ i : Fin nV,
        P.minSocPct (P.busOf i) * P.capacity (P.busOf i) ≤
          eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) - P.routeDischarge i) ∧
      (∀ i : Fin nV,
        eta i + (∑ q : Fin (nB + nC), g i q * P.chargeRate q) ≤ P.capacity (P.busOf i)) :=
  Iff.rfl

end BEBFeasibility

/-! ### 3. Exact linearization, unique queue selection, and SOC/energy theorems -/

section BEBTheorems

/-- Unique active queue selection: under `IsBEBChargingFeasible`, every visit `i` activates a
unique queue `q* : Fin (nB + nC)` with `w i q* = 1`. -/
theorem IsBEBChargingFeasible.existsUnique_activeQueue {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) (i : Fin nV) :
    ∃! q : Fin (nB + nC), w i q = 1 :=
  existsUnique_eq_one_of_sum_binary_eq_one
    (fun q ↦ (h.2.1 i q).1) (h.2.2.1 i)

/-- Unique active queue `q*_i : Fin (nB + nC)` selected by visit `i` in a feasible BEB schedule. -/
noncomputable def IsBEBChargingFeasible.activeQueue {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) (i : Fin nV) : Fin (nB + nC) :=
  (h.existsUnique_activeQueue i).choose

/-- Defining specification of `activeQueue`: `w i (h.activeQueue i) = 1`. -/
theorem IsBEBChargingFeasible.activeQueue_spec {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) (i : Fin nV) :
    w i (h.activeQueue i) = 1 :=
  (h.existsUnique_activeQueue i).choose_spec.1

/-- Uniqueness characterization of `activeQueue`: any queue `q` with `w i q = 1` equals
`h.activeQueue i`. -/
theorem IsBEBChargingFeasible.activeQueue_eq {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) {i : Fin nV} {q : Fin (nB + nC)}
    (hwq : w i q = 1) :
    q = h.activeQueue i :=
  (h.existsUnique_activeQueue i).choose_spec.2 q hwq

/-- Exact bilinear recovery: in every feasible BEB schedule, `g i q = s i * w i q` for all
visits `i` and queues `q`. -/
theorem IsBEBChargingFeasible.g_eq_s_mul_w {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) (i : Fin nV) (q : Fin (nB + nC)) :
    g i q = s i * w i q :=
  (h.2.1 i q).2.eq_mul_of_isBinary (h.2.1 i q).1

/-- Implicit duration bounds: in every feasible BEB schedule, `s i ∈ [0, P.bigM]` (in particular,
`0 ≤ s i`) for every visit `i`. -/
theorem IsBEBChargingFeasible.s_mem_Icc_bigM {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) (i : Fin nV) :
    s i ∈ Set.Icc 0 P.bigM :=
  mem_Icc_of_isNonnegBinProduct_of_sum_eq_one (Q := Finset.univ)
    (fun q _ ↦ (h.2.1 i q).1) (h.2.2.1 i) (fun q _ ↦ (h.2.1 i q).2)

/-- Automatic discrete queue coordinate: Eq. `(10r)`–`(10t)` force
`v i = queueIndex (h.activeQueue i)` for every visit `i`, deriving Eq. `(10u)` (`v_i ∈ ℚ`) from
the binary simplex. -/
theorem IsBEBChargingFeasible.v_eq_queueIndex_activeQueue {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) (i : Fin nV) :
    v i = queueIndex (h.activeQueue i) := by
  rw [h.2.2.2.1 i]
  have hsum := sum_binary_mul_eq_of_eq_one (Q := Finset.univ)
    (fun q _ ↦ (h.2.1 i q).1) (h.2.2.1 i) (Finset.mem_univ (h.activeQueue i))
    (h.activeQueue_spec i) queueIndex
  simpa only [mul_comm] using hsum

/-- Projection to discrete queuing feasibility: every feasible BEB charging schedule induces a
feasible discrete queuing schedule
`IsDiscreteQueuingFeasible P.toFleetVisitStructure u d s v σ ψ`. -/
theorem IsBEBChargingFeasible.toIsDiscreteQueuingFeasible {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) :
    IsDiscreteQueuingFeasible P.toFleetVisitStructure u d s v σ ψ := by
  refine (isDiscreteQueuingFeasible_iff P.toFleetVisitStructure u d s v σ ψ).mpr ⟨h.1, fun i ↦ ?_⟩
  obtain ⟨hdet, ha, huT, hd⟩ := h.2.2.2.2.1 i
  exact ⟨hdet, ha, huT, hd, (h.s_mem_Icc_bigM i).1,
    ⟨h.activeQueue i, h.v_eq_queueIndex_activeQueue i⟩⟩

/-- Exact active-queue SOC transition: whenever `P.nextVisit i = some j`, the arrival SOC at
visit `j` equals `eta i + s i * P.chargeRate (h.activeQueue i) - P.routeDischarge i`. -/
theorem IsBEBChargingFeasible.next_charge_eq {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) {i j : Fin nV}
    (hnext : P.nextVisit i = some j) :
    eta j = eta i + s i * P.chargeRate (h.activeQueue i) - P.routeDischarge i := by
  have hsum : ∑ q : Fin (nB + nC), g i q * P.chargeRate q =
      s i * P.chargeRate (h.activeQueue i) :=
    sum_univ_mul_eq_of_isNonnegBinProduct_of_sum_eq_one
      (fun q ↦ (h.2.1 i q).1) (h.2.2.1 i) (fun q ↦ (h.2.1 i q).2)
      (h.activeQueue_spec i) P.chargeRate
  have hstep := h.2.2.2.2.2.2.2.1 i j hnext
  linarith

/-- Idle-queue SOC discharge law: when visit `i` is assigned to an idle queue
(`IsIdleQueue (h.activeQueue i)`) in a well-posed problem, `eta j = eta i - P.routeDischarge i`. -/
theorem IsBEBChargingFeasible.idle_next_charge_eq {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} (hP : P.IsWellPosed)
    {u d s v eta : Fin nV → ℝ} {w g : Fin nV → Fin (nB + nC) → ℝ}
    {σ ψ : Fin nV → Fin nV → ℝ} (h : IsBEBChargingFeasible P u d s v eta w g σ ψ)
    {i j : Fin nV} (hnext : P.nextVisit i = some j) (hidle : IsIdleQueue (h.activeQueue i)) :
    eta j = eta i - P.routeDischarge i := by
  rw [h.next_charge_eq hnext, hP.2.2.2.1 (h.activeQueue i) hidle, mul_zero, add_zero]

/-- Day-long minimum-SOC invariant (recovering Section 3.2 Eq. `(6b)` from Section 3.3 Eq. `(10g)`,
`(10j)`, and `(10k)`): under standing assumptions `P.IsWellPosed`, every visit `i` of every bus
arrives with SOC at least `P.minSocPct (P.busOf i) * P.capacity (P.busOf i)`. -/
theorem IsBEBChargingFeasible.min_soc_all_visits {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} (hP : P.IsWellPosed)
    {u d s v eta : Fin nV → ℝ} {w g : Fin nV → Fin (nB + nC) → ℝ}
    {σ ψ : Fin nV → Fin nV → ℝ} (h : IsBEBChargingFeasible P u d s v eta w g σ ψ)
    (i : Fin nV) :
    P.minSocPct (P.busOf i) * P.capacity (P.busOf i) ≤ eta i := by
  let b := P.busOf i
  refine hP.1.forall_ge_of_firstVisit_and_step b eta
    (P.minSocPct b * P.capacity b) ?_ ?_ i rfl
  · rw [h.2.2.2.2.2.1 b]
    exact mul_le_mul_of_nonneg_right (hP.2.2.1 b).1 (hP.2.1 b).le
  · intro u_v w_v hbus hnext
    have hstep := h.2.2.2.2.2.2.2.1 u_v w_v hnext
    have hmin := h.2.2.2.2.2.2.2.2.1 u_v
    rw [hbus] at hmin
    linarith

/-- Day-long maximum-SOC capacity invariant (recovering Section 3.2 Eq. `(6a)`): when queue charge
rates are nonnegative (`0 ≤ P.chargeRate q`), every visit `i` has arrival SOC
`eta i ≤ P.capacity (P.busOf i)`. -/
theorem IsBEBChargingFeasible.max_soc_all_visits {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} (hP : P.IsWellPosed)
    {u d s v eta : Fin nV → ℝ} {w g : Fin nV → Fin (nB + nC) → ℝ}
    {σ ψ : Fin nV → Fin nV → ℝ} (h : IsBEBChargingFeasible P u d s v eta w g σ ψ)
    (i : Fin nV) :
    eta i ≤ P.capacity (P.busOf i) := by
  have hmax := h.2.2.2.2.2.2.2.2.2 i
  have hsum : ∑ q : Fin (nB + nC), g i q * P.chargeRate q =
      s i * P.chargeRate (h.activeQueue i) :=
    sum_univ_mul_eq_of_isNonnegBinProduct_of_sum_eq_one
      (fun q ↦ (h.2.1 i q).1) (h.2.2.1 i) (fun q ↦ (h.2.1 i q).2)
      (h.activeQueue_spec i) P.chargeRate
  have hs0 : 0 ≤ s i := (h.s_mem_Icc_bigM i).1
  have hr0 : 0 ≤ P.chargeRate (h.activeQueue i) := by
    by_cases hidle : IsIdleQueue (h.activeQueue i)
    · rw [hP.2.2.2.1 (h.activeQueue i) hidle]
    · exact hP.2.2.2.2.1 (h.activeQueue i) ((isChargerQueue_iff_not_isIdleQueue _).mpr hidle)
  have hprod : 0 ≤ s i * P.chargeRate (h.activeQueue i) := mul_nonneg hs0 hr0
  linarith

/-- Per-bus telescoping energy conservation across all non-final visits of bus `b`:
`∑ i ∈ P.nonFinalBusVisits b, s i * P.chargeRate (h.activeQueue i) =
  (eta (P.finalVisit b) - P.initSocPct b * P.capacity b) +
    ∑ i ∈ P.nonFinalBusVisits b, P.routeDischarge i`. -/
theorem IsBEBChargingFeasible.bus_energy_balance {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} (hP : P.IsWellPosed)
    {u d s v eta : Fin nV → ℝ} {w g : Fin nV → Fin (nB + nC) → ℝ}
    {σ ψ : Fin nV → Fin nV → ℝ} (h : IsBEBChargingFeasible P u d s v eta w g σ ψ)
    (b : Fin nB) :
    (∑ i ∈ P.nonFinalBusVisits b, s i * P.chargeRate (h.activeQueue i)) =
      (eta (P.finalVisit b) - P.initSocPct b * P.capacity b) +
        ∑ i ∈ P.nonFinalBusVisits b, P.routeDischarge i := by
  have htele := hP.1.sum_nonFinalBusVisits_step b eta
    (fun i ↦ s i * P.chargeRate (h.activeQueue i) - P.routeDischarge i)
    (fun i j hnext ↦ by linarith [h.next_charge_eq hnext])
  rw [Finset.sum_sub_distrib, h.2.2.2.2.2.1 b] at htele
  linarith

/-- Objective decomposition in terms of the unique active queue `h.activeQueue i` per visit:
`bebObjective P w g =
  (∑ i, P.assignCost (h.activeQueue i)) + (∑ i, s i * P.usageCost (h.activeQueue i))`. -/
theorem bebObjective_eq_assign_plus_usage {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) :
    bebObjective P w g =
      (∑ i : Fin nV, P.assignCost (h.activeQueue i)) +
        ∑ i : Fin nV, s i * P.usageCost (h.activeQueue i) := by
  rw [bebObjective_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_add_distrib]
  have hw_sum : ∑ q : Fin (nB + nC), w i q * P.assignCost q = P.assignCost (h.activeQueue i) :=
    sum_binary_mul_eq_of_eq_one (Q := Finset.univ)
      (fun q _ ↦ (h.2.1 i q).1) (h.2.2.1 i) (Finset.mem_univ (h.activeQueue i))
      (h.activeQueue_spec i) P.assignCost
  have hg_sum : ∑ q : Fin (nB + nC), g i q * P.usageCost q =
      s i * P.usageCost (h.activeQueue i) :=
    sum_univ_mul_eq_of_isNonnegBinProduct_of_sum_eq_one
      (fun q ↦ (h.2.1 i q).1) (h.2.2.1 i) (fun q ↦ (h.2.1 i q).2)
      (h.activeQueue_spec i) P.usageCost
  rw [hw_sum, hg_sum]

/-- Section 4.1 energy-consumption objective identity: when `P.usageCost = P.chargeRate`
($\epsilon_q = r_q$, `\label{beb-scenario}` line 558), the usage term of `bebObjective` equals
the exact total electrical energy `∑ i, s i * P.chargeRate (h.activeQueue i)` (kWh) consumed across
all visits. -/
theorem bebObjective_eq_assign_plus_consumed_energy {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {u d s v eta : Fin nV → ℝ}
    {w g : Fin nV → Fin (nB + nC) → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsBEBChargingFeasible P u d s v eta w g σ ψ) (heps : P.usageCost = P.chargeRate) :
    bebObjective P w g =
      (∑ i : Fin nV, P.assignCost (h.activeQueue i)) +
        ∑ i : Fin nV, s i * P.chargeRate (h.activeQueue i) := by
  rw [bebObjective_eq_assign_plus_usage h, heps]

end BEBTheorems

/-! ### 4. Joint non-vacuity witness for the BEB Charging MILP -/

section BEBWitness

/-- Concrete two-bus, two-charger (one slow `30` kW, one fast `100` kW), five-visit BEB charging
problem on `twoBusFiveVisitFleet`, with battery capacities `100` kWh, initial SOC `90%`, final
required SOC `70%`, minimum SOC `20%`, route discharges `30, 30, 0, 30, 0` kWh, Section 4.1
cost weights (`m_q = 0` on idle queues, `m_q = 1000 * (q + 1)` on charger queues,
`\epsilon_q = r_q`), and Big-$M$ bound `12`. -/
def twoBusFiveVisitBEB : BEBChargingProblem 2 2 5 where
  toFleetVisitStructure := twoBusFiveVisitFleet
  capacity := fun _ ↦ 100
  initSocPct := fun _ ↦ 0.9
  finalSocPct := fun _ ↦ 0.7
  minSocPct := fun _ ↦ 0.2
  routeDischarge := fun i ↦ if i.val = 0 ∨ i.val = 1 ∨ i.val = 3 then 30 else 0
  chargeRate := fun q ↦
    if q.val = 2 then 30
    else if q.val = 3 then 100
    else 0
  assignCost := fun q ↦ if q.val < 2 then 0 else 1000 * (q.val + 1 : ℝ)
  usageCost := fun q ↦
    if q.val = 2 then 30
    else if q.val = 3 then 100
    else 0
  bigM := 12

/-- `twoBusFiveVisitBEB` satisfies all standing assumptions `BEBChargingProblem.IsWellPosed`. -/
theorem twoBusFiveVisitBEB_isWellPosed : twoBusFiveVisitBEB.IsWellPosed := by
  rw [BEBChargingProblem.isWellPosed_iff]
  refine ⟨twoBusFiveVisitFleet_isCoherentChain, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; norm_num [twoBusFiveVisitBEB]
  · intro b; norm_num [twoBusFiveVisitBEB]
  · intro q hq
    rw [isIdleQueue_iff] at hq
    fin_cases q <;> simp [twoBusFiveVisitBEB] at hq ⊢
  · intro q hq
    rw [isChargerQueue_iff] at hq
    fin_cases q <;> simp [twoBusFiveVisitBEB] at hq ⊢
  · simp [twoBusFiveVisitBEB]

/-- Concrete feasible MILP schedule on `twoBusFiveVisitBEB`: visit `0` idles on queue `0`
(`s_0 = 0`), while visits `1, 2, 3, 4` charge sequentially on the slow charger queue `2` (`30` kW)
for durations `1/3`, `1`, `1`, and `1/3` hours during `[1, 4/3]`, `[4, 5]`, `[5, 6]`, and
`[9, 28/3]`, maintaining `20 ≤ η_i` and `η_i + s_i r_q ≤ 100` throughout and ending with
`η_4 = 90 ≥ 70` kWh on bus `0` and `η_3 = 70 ≥ 70` kWh on bus `1`, with objective value `12080`. -/
theorem twoBusFiveVisitBEB_feasible_witness :
    ∃ (u d s v eta : Fin 5 → ℝ) (w g : Fin 5 → Fin 4 → ℝ) (σ ψ : Fin 5 → Fin 5 → ℝ),
      IsBEBChargingFeasible twoBusFiveVisitBEB u d s v eta w g σ ψ ∧
      bebObjective twoBusFiveVisitBEB w g = 12080 := by
  let qOf : Fin 5 → Fin 4 := fun i ↦
    if i.val = 0 then ⟨0, by decide⟩
    else ⟨2, by decide⟩
  let u : Fin 5 → ℝ := fun i ↦
    if i.val = 0 then 0
    else if i.val = 1 then 1
    else if i.val = 2 then 4
    else if i.val = 3 then 5
    else 9
  let s : Fin 5 → ℝ := fun i ↦
    if i.val = 0 then 0
    else if i.val = 1 then (1 / 3 : ℝ)
    else if i.val = 2 then 1
    else if i.val = 3 then 1
    else (1 / 3 : ℝ)
  let d : Fin 5 → ℝ := fun i ↦ s i + u i
  let v : Fin 5 → ℝ := fun i ↦ queueIndex (qOf i)
  let eta : Fin 5 → ℝ := fun i ↦
    if i.val = 0 then 90
    else if i.val = 1 then 90
    else if i.val = 2 then 60
    else if i.val = 3 then 70
    else 90
  let w : Fin 5 → Fin 4 → ℝ := fun i q ↦ if q = qOf i then 1 else 0
  let g : Fin 5 → Fin 4 → ℝ := fun i q ↦ if q = qOf i then s i else 0
  let σ : Fin 5 → Fin 5 → ℝ := fun i j ↦
    if (i.val = 1 ∧ j.val ∈ ({2, 3, 4} : Finset ℕ)) ∨
       (i.val = 2 ∧ j.val ∈ ({3, 4} : Finset ℕ)) ∨
       (i.val = 3 ∧ j.val = 4) then 1 else 0
  let ψ : Fin 5 → Fin 5 → ℝ := fun i j ↦
    if i.val = 0 ∧ j.val ∈ ({1, 2, 3, 4} : Finset ℕ) then 1 else 0
  refine ⟨u, d, s, v, eta, w, g, σ, ψ, ?_, ?_⟩
  · rw [isBEBChargingFeasible_iff, isUnitStripPackingBigM_iff]
    refine ⟨⟨fun i j ↦ ⟨isBinary_ite _, isBinary_ite _⟩, fun i j hij ↦ ?_⟩,
      fun i q ↦ ⟨isBinary_ite _, ?_⟩,
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
      fun i j hnext ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp [twoBusFiveVisitBEB, u, s, v, qOf, queueIndex_apply, σ, ψ]; norm_num)
    · fin_cases i <;> fin_cases q <;>
        norm_num [twoBusFiveVisitBEB, s, w, g, qOf, isNonnegBinProduct_iff]
    · fin_cases i <;> simp [w, qOf]
    · fin_cases i <;> simp [v, w, qOf, queueIndex_apply]
    · fin_cases i <;> simp [twoBusFiveVisitBEB, u, d, s] <;> norm_num
    · fin_cases b <;> simp [twoBusFiveVisitBEB, eta] <;> norm_num
    · fin_cases b <;> simp [twoBusFiveVisitBEB, eta] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hnext (by decide)
        | (simp [Fin.sum_univ_four, twoBusFiveVisitBEB, eta, g, qOf, s]; norm_num)
    · fin_cases i <;>
        simp [Fin.sum_univ_four, twoBusFiveVisitBEB, eta, g, qOf, s] <;>
        norm_num
    · fin_cases i <;>
        simp [Fin.sum_univ_four, twoBusFiveVisitBEB, eta, g, qOf, s] <;>
        norm_num
  · simp [bebObjective_def, Fin.sum_univ_five, Fin.sum_univ_four,
      twoBusFiveVisitBEB, w, g, qOf, s]
    norm_num

end BEBWitness

end Papers.arxiv_2405_11365
