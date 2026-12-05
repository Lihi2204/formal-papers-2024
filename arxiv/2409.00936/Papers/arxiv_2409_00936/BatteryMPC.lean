module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehui Lu, Shaoshuai Mou, "Distributed
   Optimization under Edge Agreement with Application in Battery Network Management",
   arXiv:2409.00936, https://arxiv.org/abs/2409.00936. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00936.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import all Papers.arxiv_2409_00936.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Distributed Model Predictive Control for Battery Network Energy Management

Formalization of the lithium-ion battery energy storage system (LiBESS) network model,
hysteresis efficiency linearization, centralized model predictive control (MPC) problem,
and distributed replica reformulation under edge agreement constraints.

## Main declarations

- `BatteryNodeParams`, `BatteryNetworkSpec`, `BatteryNetworkSpec.alpha`,
  `BatteryNetworkSpec.alpha_pos`.
- `hysteresisNetPower`, `hysteresisNetPower_eq_split`.
- `BatteryNetworkSpec.IsCentralizedFeasible`, `BatteryNetworkSpec.centralizedObj`,
  `BatteryNetworkSpec.IsCentralizedOptimal`, `CentralizedBatteryTraj`.
- `batteryExtendedDim`, `BatteryAgentDecision`, `ofAgentVec`, `toAgentVec`.
- `batteryLocalBoxSet`, `batteryDynamicsDemandPred`, `batteryConstrainedLocalSet`,
  `batteryConstrainedLocalSet_isClosed`, `batteryConstrainedLocalSet_convex`.
- `batteryEdgeAgreementData`, `batteryDistributedProblem`, `batteryDistributedObj_convexOn`,
  `BatteryNetworkSpec.SatisfiesControlConsensus`, `BatteryNetworkSpec.IsDistributedFeasible`,
  `BatteryNetworkSpec.IsDistributedOptimal`, `connected_edgeAgreement_iff_globalConsensus`,
  `batteryDistributed_equiv_centralized`, `BatteryNetworkSpec.IsDistributedAdmmBatteryStep`.
- `simpleFourNodeGraph`, `simpleFourNodeGraph_connected`, `simpleFourExampleEdgeData`,
  `simpleFourExampleProblem`, `simpleFourExampleProblem_feasible`,
  `libessSixNodeGraph`, `libessSixNodeGraph_connected`, `libessSixNodeSpec`.

## Source correspondence

Anchored to `main_new.tex` (`arXiv:2409.00936`):

- Section III-C:
  `simpleFourNodeGraph`, `simpleFourNodeGraph_connected`, `simpleFourExampleEdgeData`,
  `simpleFourExampleProblem`, `simpleFourExampleProblem_feasible`.
- Section IV-A:
  `BatteryNodeParams`, `BatteryNetworkSpec`, `hysteresisNetPower`, `hysteresisNetPower_eq_split`,
  `BatteryNetworkSpec.IsCentralizedFeasible`, `BatteryNetworkSpec.centralizedObj`,
  `BatteryNetworkSpec.IsCentralizedOptimal`.
- Section IV-B:
  `batteryExtendedDim`, `BatteryAgentDecision`, `batteryLocalBoxSet`,
  `batteryDynamicsDemandPred`, `batteryConstrainedLocalSet`,
  `batteryConstrainedLocalSet_isClosed`, `batteryConstrainedLocalSet_convex`,
  `batteryEdgeAgreementData`, `batteryDistributedProblem`, `batteryDistributedObj_convexOn`,
  `connected_edgeAgreement_iff_globalConsensus`, `batteryDistributed_equiv_centralized`,
  `BatteryNetworkSpec.IsDistributedAdmmBatteryStep`.
- Section IV-C:
  `libessSixNodeGraph`, `libessSixNodeGraph_connected`, `libessSixNodeSpec`.

## Formalization notes

See `Papers/arxiv_2409_00936/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2409_00936/ErrataCounterexamples.lean` for the Remark 3 cyclic-network
counterexamples and Section IV index/dimension
notes.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2409_00936

/-! ### LiBESS network parameters and hysteresis linearization -/

section BatteryModel

/-- Physical parameters and operating bounds of a single lithium-ion battery energy storage
system (LiBESS) node. -/
@[ext]
structure BatteryNodeParams where
  /-- Nominal maximum energy capacity `Q_{i,\mathrm{max}}` [kWh]. -/
  qMax : ℝ
  /-- Positivity of nominal capacity `Q_{i,\mathrm{max}} > 0`. -/
  qMax_pos : 0 < qMax
  /-- Charging efficiency `\eta_{\mathrm{c},i} \in (0, 1]`. -/
  etaC : ℝ
  /-- Positivity of charging efficiency `\eta_{\mathrm{c},i} > 0`. -/
  etaC_pos : 0 < etaC
  /-- Upper bound `\eta_{\mathrm{c},i} \le 1`. -/
  etaC_le_one : etaC ≤ 1
  /-- Discharging efficiency `\eta_{\mathrm{d},i} \in [1, \infty)`. -/
  etaD : ℝ
  /-- Lower bound `1 \le \eta_{\mathrm{d},i}`. -/
  one_le_etaD : 1 ≤ etaD
  /-- Lower state-of-charge bound `\underline{s}_i` [%]. -/
  sMin : ℝ
  /-- Upper state-of-charge bound `\overline{s}_i` [%]. -/
  sMax : ℝ
  /-- Ordering `\underline{s}_i \le \overline{s}_i`. -/
  sBounds : sMin ≤ sMax
  /-- Initial state of charge `s_{i,0}` [%]. -/
  sInit : ℝ
  /-- Initial state of charge lies within `[\underline{s}_i, \overline{s}_i]`. -/
  sInit_bounds : sMin ≤ sInit ∧ sInit ≤ sMax
  /-- Discharging power lower limit `\underline{u}_i < 0` [kW]. -/
  uMin : ℝ
  /-- Negativity of discharging limit `\underline{u}_i < 0`. -/
  uMin_neg : uMin < 0
  /-- Charging power upper limit `\overline{u}_i > 0` [kW]. -/
  uMax : ℝ
  /-- Positivity of charging limit `\overline{u}_i > 0`. -/
  uMax_pos : 0 < uMax
  /-- Quadratic control cost weight `r_i > 0`. -/
  costWeight : ℝ
  /-- Positivity of cost weight `r_i > 0`. -/
  costWeight_pos : 0 < costWeight

/-- Specification of an `m`-node LiBESS network over a prediction horizon of `T` steps. -/
@[ext]
structure BatteryNetworkSpec (m T : ℕ) where
  /-- Sampling discretization step `\Delta > 0` [s]. -/
  delta : ℝ
  /-- Positivity of sampling step `\Delta > 0`. -/
  delta_pos : 0 < delta
  /-- Node-wise battery parameters. -/
  nodes : Fin m → BatteryNodeParams
  /-- External power demand trajectory `P_l` [kW] for `l \in \{0, \dots, T - 1\}`. -/
  demand : Fin T → ℝ

/-- State-of-charge scaling coefficient `\alpha_i = \Delta / (3600 Q_{i,\mathrm{max}})`. -/
noncomputable def BatteryNetworkSpec.alpha {m T : ℕ} (B : BatteryNetworkSpec m T)
    (i : Fin m) : ℝ :=
  B.delta / (3600 * (B.nodes i).qMax)

/-- Definitional unfolding of `BatteryNetworkSpec.alpha`. -/
theorem BatteryNetworkSpec.alpha_def {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    B.alpha i = B.delta / (3600 * (B.nodes i).qMax) := by
  rfl

/-- Positivity `\alpha_i > 0` for every node `i`. -/
theorem BatteryNetworkSpec.alpha_pos {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    0 < B.alpha i :=
  div_pos B.delta_pos (mul_pos (by norm_num) (B.nodes i).qMax_pos)

/-- Piecewise-linear net battery power `\tilde{\eta}_i(\mathrm{sgn}(u)) u` with charging
efficiency `\eta_{\mathrm{c}}` for `u > 0` and discharging efficiency `\eta_{\mathrm{d}}` for
`u \le 0`. -/
noncomputable def hysteresisNetPower (etaC etaD u : ℝ) : ℝ :=
  if 0 < u then etaC * u else etaD * u

/-- Definitional unfolding of `hysteresisNetPower`. -/
theorem hysteresisNetPower_def (etaC etaD u : ℝ) :
    hysteresisNetPower etaC etaD u = if 0 < u then etaC * u else etaD * u := by
  rfl

/-- Splitting any bounded power command `u \in [\underline{u}, \overline{u}]` into
`u_{\mathrm{c}} = \max(u, 0)` and `u_{\mathrm{d}} = \min(u, 0)` linearizes the piecewise
hysteresis power law. -/
theorem hysteresisNetPower_eq_split {etaC etaD uMin uMax u : ℝ}
    (huMin : uMin < 0) (huMax : 0 < uMax) (hu : u ∈ Set.Icc uMin uMax) :
    max u 0 ∈ Set.Icc 0 uMax ∧
    min u 0 ∈ Set.Icc uMin 0 ∧
    max u 0 + min u 0 = u ∧
    max u 0 * min u 0 = 0 ∧
    hysteresisNetPower etaC etaD u = etaC * max u 0 + etaD * min u 0 := by
  by_cases h : 0 < u
  · have hle : 0 ≤ u := h.le
    simp only [hysteresisNetPower, max_eq_left hle, min_eq_right hle, Set.mem_Icc]
    split_ifs
    exact ⟨⟨hle, hu.2⟩, ⟨huMin.le, le_rfl⟩, add_zero u, mul_zero u, by ring⟩
  · have hle : u ≤ 0 := not_lt.mp h
    simp only [hysteresisNetPower, max_eq_right hle, min_eq_left hle, Set.mem_Icc]
    split_ifs
    exact ⟨⟨le_rfl, huMax.le⟩, ⟨hu.1, hle⟩, zero_add u, zero_mul u, by ring⟩

end BatteryModel

/-! ### Centralized battery MPC problem -/

section CentralizedMPC

/-- Primal feasibility of state trajectory `s` and split charging/discharging controls
`(u_{\mathrm{c}}, u_{\mathrm{d}})` for the centralized battery MPC problem. -/
def BatteryNetworkSpec.IsCentralizedFeasible {m T : ℕ} (B : BatteryNetworkSpec m T)
    (s : Fin m → Fin (T + 1) → ℝ) (uC uD : Fin m → Fin T → ℝ) : Prop :=
  (∀ i : Fin m, s i 0 = (B.nodes i).sInit) ∧
  (∀ i : Fin m, ∀ l : Fin T,
    s i l.succ = s i l.castSucc +
      B.alpha i * ((B.nodes i).etaC * uC i l + (B.nodes i).etaD * uD i l)) ∧
  (∀ i : Fin m, ∀ l : Fin (T + 1),
    (B.nodes i).sMin ≤ s i l ∧ s i l ≤ (B.nodes i).sMax) ∧
  (∀ i : Fin m, ∀ l : Fin T,
    uC i l ∈ Set.Icc 0 (B.nodes i).uMax ∧ uD i l ∈ Set.Icc (B.nodes i).uMin 0) ∧
  (∀ l : Fin T, -∑ i : Fin m, (uC i l + uD i l) = B.demand l)

/-- Quadratic control effort objective `\sum_{i=1}^m \sum_{l=0}^{T-1} r_i (u_{\mathrm{c},i,l}^2 +
u_{\mathrm{d},i,l}^2)`. -/
def BatteryNetworkSpec.centralizedObj {m T : ℕ} (B : BatteryNetworkSpec m T)
    (uC uD : Fin m → Fin T → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ l : Fin T, (B.nodes i).costWeight * (uC i l ^ 2 + uD i l ^ 2)

/-- Definitional unfolding of `BatteryNetworkSpec.centralizedObj`. -/
theorem BatteryNetworkSpec.centralizedObj_def {m T : ℕ} (B : BatteryNetworkSpec m T)
    (uC uD : Fin m → Fin T → ℝ) :
    B.centralizedObj uC uD =
      ∑ i : Fin m, ∑ l : Fin T, (B.nodes i).costWeight * (uC i l ^ 2 + uD i l ^ 2) := by
  rfl

/-- Global optimality for the centralized battery MPC problem. -/
def BatteryNetworkSpec.IsCentralizedOptimal {m T : ℕ} (B : BatteryNetworkSpec m T)
    (sStar : Fin m → Fin (T + 1) → ℝ) (uCStar uDStar : Fin m → Fin T → ℝ) : Prop :=
  B.IsCentralizedFeasible sStar uCStar uDStar ∧
  ∀ s uC uD, B.IsCentralizedFeasible s uC uD →
    B.centralizedObj uCStar uDStar ≤ B.centralizedObj uC uD

/-- Bundled feasible solution `(s, u_{\mathrm{c}}, u_{\mathrm{d}})` to the centralized battery
MPC problem. -/
@[ext]
structure CentralizedBatteryTraj {m T : ℕ} (B : BatteryNetworkSpec m T) where
  /-- State-of-charge trajectory `s_{i,l}` for `l \in \{0, \dots, T\}`. -/
  state : Fin m → Fin (T + 1) → ℝ
  /-- Charging power inputs `u_{\mathrm{c},i,l}`. -/
  charge : Fin m → Fin T → ℝ
  /-- Discharging power inputs `u_{\mathrm{d},i,l}`. -/
  discharge : Fin m → Fin T → ℝ
  /-- Centralized feasibility certificate. -/
  feasible : B.IsCentralizedFeasible state charge discharge

end CentralizedMPC

/-! ### Distributed replica variables, local sets, and edge-agreement formulation -/

section DistributedMPC

/-- Dimension `(2m + 1)T = T + 2mT` of each node's extended decision vector `\boldsymbol{\xi}_i`. -/
abbrev batteryExtendedDim (m T : ℕ) : ℕ := T + 2 * m * T

/-- Structured coordinates of node `i`'s extended decision vector
`\boldsymbol{\xi}_i = \mathrm{col}(\boldsymbol{x}_i, \boldsymbol{u}_i)`. -/
@[ext]
structure BatteryAgentDecision (m T : ℕ) where
  /-- Predicted state trajectory `(s_{i,1}, \dots, s_{i,T})`. -/
  state : Fin T → ℝ
  /-- Node `i`'s replica of charging controls `u_{\mathrm{c},i,l,j}`. -/
  chargeReplica : Fin T → Fin m → ℝ
  /-- Node `i`'s replica of discharging controls `u_{\mathrm{d},i,l,j}`. -/
  dischargeReplica : Fin T → Fin m → ℝ

/-- Coordinate index of predicted state `s_{i,l+1}` inside `Fin (batteryExtendedDim m T)`. -/
def batteryStateIdx {m T : ℕ} (l : Fin T) : Fin (batteryExtendedDim m T) :=
  finSumFinEquiv (Sum.inl l)

/-- Coordinate index of charging control replica `u_{\mathrm{c},i,l,j}` inside
`Fin (batteryExtendedDim m T)`. -/
def batteryChargeIdx {m T : ℕ} (l : Fin T) (j : Fin m) : Fin (batteryExtendedDim m T) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (finProdFinEquiv ((0 : Fin 2), j), l)))

/-- Coordinate index of discharging control replica `u_{\mathrm{d},i,l,j}` inside
`Fin (batteryExtendedDim m T)`. -/
def batteryDischargeIdx {m T : ℕ} (l : Fin T) (j : Fin m) : Fin (batteryExtendedDim m T) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (finProdFinEquiv ((1 : Fin 2), j), l)))

/-- Extract structured state and control replicas from `\boldsymbol{\xi}_i \in
\mathbb{R}^{T+2mT}`. -/
noncomputable def ofAgentVec {m T : ℕ} (ξ : AgentVec (batteryExtendedDim m T)) :
    BatteryAgentDecision m T where
  state l := ξ.ofLp (batteryStateIdx l)
  chargeReplica l j := ξ.ofLp (batteryChargeIdx l j)
  dischargeReplica l j := ξ.ofLp (batteryDischargeIdx l j)

/-- Pack structured state and control replicas into `\boldsymbol{\xi}_i \in \mathbb{R}^{T+2mT}`. -/
noncomputable def toAgentVec {m T : ℕ} (d : BatteryAgentDecision m T) :
    AgentVec (batteryExtendedDim m T) :=
  WithLp.toLp 2 fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl l => d.state l
    | Sum.inr q =>
      let p := finProdFinEquiv.symm q
      let b := finProdFinEquiv.symm p.1
      if b.1 = 0 then d.chargeReplica p.2 b.2 else d.dischargeReplica p.2 b.2

@[simp]
theorem ofAgentVec_state {m T : ℕ} (ξ : AgentVec (batteryExtendedDim m T)) (l : Fin T) :
    (ofAgentVec ξ).state l = ξ.ofLp (batteryStateIdx l) := by
  unfold ofAgentVec
  rfl

@[simp]
theorem ofAgentVec_chargeReplica {m T : ℕ} (ξ : AgentVec (batteryExtendedDim m T))
    (l : Fin T) (j : Fin m) :
    (ofAgentVec ξ).chargeReplica l j = ξ.ofLp (batteryChargeIdx l j) := by
  unfold ofAgentVec
  rfl

@[simp]
theorem ofAgentVec_dischargeReplica {m T : ℕ} (ξ : AgentVec (batteryExtendedDim m T))
    (l : Fin T) (j : Fin m) :
    (ofAgentVec ξ).dischargeReplica l j = ξ.ofLp (batteryDischargeIdx l j) := by
  unfold ofAgentVec
  rfl

@[simp]
theorem ofAgentVec_toAgentVec {m T : ℕ} (d : BatteryAgentDecision m T) :
    ofAgentVec (toAgentVec d) = d := by
  ext l
  · simp only [ofAgentVec_state, toAgentVec, batteryStateIdx, Equiv.symm_apply_apply]
  · simp only [ofAgentVec_chargeReplica, toAgentVec, batteryChargeIdx, Equiv.symm_apply_apply,
      ↓reduceIte]
  · simp only [ofAgentVec_dischargeReplica, toAgentVec, batteryDischargeIdx, Equiv.symm_apply_apply]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl

@[simp]
theorem toAgentVec_ofAgentVec {m T : ℕ} (ξ : AgentVec (batteryExtendedDim m T)) :
    toAgentVec (ofAgentVec ξ) = ξ := by
  ext r
  simp only [toAgentVec]
  rcases h : finSumFinEquiv.symm r with l | q
  · have hr : r = finSumFinEquiv (Sum.inl l) := finSumFinEquiv.symm_apply_eq.mp h
    subst hr
    rfl
  · have hr : r = finSumFinEquiv (Sum.inr q) := finSumFinEquiv.symm_apply_eq.mp h
    subst hr
    rcases hq : finProdFinEquiv.symm q with ⟨u, l⟩
    have hq' : q = finProdFinEquiv (u, l) := finProdFinEquiv.symm_apply_eq.mp hq
    subst hq'
    rcases hu : finProdFinEquiv.symm u with ⟨c, j⟩
    have hu' : u = finProdFinEquiv (c, j) := finProdFinEquiv.symm_apply_eq.mp hu
    subst hu'
    fin_cases c <;> simp only [Equiv.symm_apply_apply, ofAgentVec_chargeReplica,
      ofAgentVec_dischargeReplica, batteryChargeIdx, batteryDischargeIdx] <;> rfl

/-- Local box constraint set `\Xi_i = \mathcal{X}_i \times \mathcal{U}_i` for node `i`. -/
def batteryLocalBoxSet {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    Set (AgentVec (batteryExtendedDim m T)) :=
  { ξ | (∀ l : Fin T, (ofAgentVec ξ).state l ∈ Set.Icc (B.nodes i).sMin (B.nodes i).sMax) ∧
        (∀ l : Fin T, ∀ j : Fin m,
          (ofAgentVec ξ).chargeReplica l j ∈ Set.Icc 0 (B.nodes j).uMax ∧
          (ofAgentVec ξ).dischargeReplica l j ∈ Set.Icc (B.nodes j).uMin 0) }

/-- Previous state `s_{i,l}` before step `l \in \mathrm{Fin}\, T` (`s_{i,0}` when `l = 0`, and
`s_{i,l}` from the state vector when `l > 0`). -/
noncomputable def batteryPrevState {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m)
    (ξ : AgentVec (batteryExtendedDim m T)) (l : Fin T) : ℝ :=
  if h : l.val = 0 then (B.nodes i).sInit else (ofAgentVec ξ).state ⟨l.val - 1, by omega⟩

/-- Local affine dynamics and demand-balance constraint `\overline{\boldsymbol{A}}_i
\boldsymbol{\xi}_i = \overline{\boldsymbol{B}}_i` for node `i`. -/
def batteryDynamicsDemandPred {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m)
    (ξ : AgentVec (batteryExtendedDim m T)) : Prop :=
  (∀ l : Fin T,
    (ofAgentVec ξ).state l =
      batteryPrevState B i ξ l +
        B.alpha i * ((B.nodes i).etaC * (ofAgentVec ξ).chargeReplica l i +
          (B.nodes i).etaD * (ofAgentVec ξ).dischargeReplica l i)) ∧
  (∀ l : Fin T,
    -∑ j : Fin m, ((ofAgentVec ξ).chargeReplica l j + (ofAgentVec ξ).dischargeReplica l j) =
      B.demand l)

/-- Constrained local set `\overline{\Xi}_i = \{ \boldsymbol{\xi}_i \in \Xi_i \mid
\overline{\boldsymbol{A}}_i \boldsymbol{\xi}_i = \overline{\boldsymbol{B}}_i \}`. -/
def batteryConstrainedLocalSet {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    Set (AgentVec (batteryExtendedDim m T)) :=
  { ξ ∈ batteryLocalBoxSet B i | batteryDynamicsDemandPred B i ξ }

private noncomputable def coordCLM {n : ℕ} (idx : Fin n) : AgentVec n →L[ℝ] ℝ :=
  (LinearMap.proj idx |>.comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap).toContinuousLinearMap

private lemma coordCLM_apply {n : ℕ} (idx : Fin n) (x : AgentVec n) :
    coordCLM idx x = x.ofLp idx :=
  rfl

/-- Closedness of the local box constraint set `\Xi_i`. -/
theorem batteryLocalBoxSet_isClosed {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    IsClosed (batteryLocalBoxSet B i) := by
  have hs : IsClosed { ξ : AgentVec (batteryExtendedDim m T) |
      ∀ l : Fin T, (ofAgentVec ξ).state l ∈ Set.Icc (B.nodes i).sMin (B.nodes i).sMax } := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun l ↦
      isClosed_Icc.preimage (coordCLM (batteryStateIdx l)).continuous
  have hc : IsClosed { ξ : AgentVec (batteryExtendedDim m T) |
      ∀ l : Fin T, ∀ j : Fin m,
        (ofAgentVec ξ).chargeReplica l j ∈ Set.Icc 0 (B.nodes j).uMax ∧
        (ofAgentVec ξ).dischargeReplica l j ∈ Set.Icc (B.nodes j).uMin 0 } := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun l ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    rw [Set.ofPred_and]
    exact (isClosed_Icc.preimage (coordCLM (batteryChargeIdx l j)).continuous).inter
      (isClosed_Icc.preimage (coordCLM (batteryDischargeIdx l j)).continuous)
  exact hs.inter hc

/-- Convexity of the local box constraint set `\Xi_i`. -/
theorem batteryLocalBoxSet_convex {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    Convex ℝ (batteryLocalBoxSet B i) := by
  have hs : Convex ℝ { ξ : AgentVec (batteryExtendedDim m T) |
      ∀ l : Fin T, (ofAgentVec ξ).state l ∈ Set.Icc (B.nodes i).sMin (B.nodes i).sMax } := by
    rw [Set.ofPred_forall]
    exact convex_iInter fun l ↦
      (convex_Icc _ _).linear_preimage (coordCLM (batteryStateIdx l)).toLinearMap
  have hc : Convex ℝ { ξ : AgentVec (batteryExtendedDim m T) |
      ∀ l : Fin T, ∀ j : Fin m,
        (ofAgentVec ξ).chargeReplica l j ∈ Set.Icc 0 (B.nodes j).uMax ∧
        (ofAgentVec ξ).dischargeReplica l j ∈ Set.Icc (B.nodes j).uMin 0 } := by
    rw [Set.ofPred_forall]
    refine convex_iInter fun l ↦ ?_
    rw [Set.ofPred_forall]
    refine convex_iInter fun j ↦ ?_
    rw [Set.ofPred_and]
    exact ((convex_Icc _ _).linear_preimage (coordCLM (batteryChargeIdx l j)).toLinearMap).inter
      ((convex_Icc _ _).linear_preimage (coordCLM (batteryDischargeIdx l j)).toLinearMap)
  exact hs.inter hc

private noncomputable def dynStepLM {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) (l : Fin T) :
    AgentVec (batteryExtendedDim m T) →ₗ[ℝ] ℝ where
  toFun ξ :=
    (ofAgentVec ξ).state l -
      (if h : l.val = 0 then 0 else (ofAgentVec ξ).state ⟨l.val - 1, by omega⟩) -
      B.alpha i * ((B.nodes i).etaC * (ofAgentVec ξ).chargeReplica l i +
        (B.nodes i).etaD * (ofAgentVec ξ).dischargeReplica l i)
  map_add' x y := by
    simp only [ofAgentVec_state, ofAgentVec_chargeReplica, ofAgentVec_dischargeReplica,
      PiLp.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    simp only [ofAgentVec_state, ofAgentVec_chargeReplica, ofAgentVec_dischargeReplica,
      PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private noncomputable def demandStepLM {m T : ℕ} (l : Fin T) :
    AgentVec (batteryExtendedDim m T) →ₗ[ℝ] ℝ where
  toFun ξ :=
    -∑ j : Fin m, ((ofAgentVec ξ).chargeReplica l j + (ofAgentVec ξ).dischargeReplica l j)
  map_add' x y := by
    simp only [ofAgentVec_chargeReplica, ofAgentVec_dischargeReplica, PiLp.add_apply]
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  map_smul' a x := by
    simp only [ofAgentVec_chargeReplica, ofAgentVec_dischargeReplica, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma batteryDynamicsDemandPred_eq_affine {m T : ℕ} (B : BatteryNetworkSpec m T)
    (i : Fin m) :
    { ξ | batteryDynamicsDemandPred B i ξ } =
      (⋂ l : Fin T, { ξ | dynStepLM B i l ξ = if l.val = 0 then (B.nodes i).sInit else 0 }) ∩
      (⋂ l : Fin T, { ξ | demandStepLM l ξ = B.demand l }) := by
  ext ξ
  simp only [Set.mem_ofPred_eq, batteryDynamicsDemandPred, batteryPrevState, Set.mem_inter_iff,
    Set.mem_iInter, dynStepLM, demandStepLM, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨hdyn, hdem⟩
    refine ⟨fun l ↦ ?_, hdem⟩
    have h := hdyn l
    by_cases h0 : l.val = 0 <;> simp only [h0, ↓reduceDIte, ↓reduceIte] at h ⊢ <;> linarith
  · rintro ⟨hdyn, hdem⟩
    refine ⟨fun l ↦ ?_, hdem⟩
    have h := hdyn l
    by_cases h0 : l.val = 0 <;> simp only [h0, ↓reduceDIte, ↓reduceIte] at h ⊢ <;> linarith

/-- Closedness of the constrained local set `\overline{\Xi}_i`. -/
theorem batteryConstrainedLocalSet_isClosed {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    IsClosed (batteryConstrainedLocalSet B i) := by
  have haff : IsClosed { ξ | batteryDynamicsDemandPred B i ξ } := by
    rw [batteryDynamicsDemandPred_eq_affine]
    refine (isClosed_iInter fun l ↦ ?_).inter (isClosed_iInter fun l ↦ ?_)
    · exact (isClosed_singleton (x := if l.val = 0 then (B.nodes i).sInit else 0)).preimage
        (dynStepLM B i l).toContinuousLinearMap.continuous
    · exact (isClosed_singleton (x := B.demand l)).preimage
        (demandStepLM l).toContinuousLinearMap.continuous
  exact (batteryLocalBoxSet_isClosed B i).inter haff

/-- Convexity of the constrained local set `\overline{\Xi}_i`. -/
theorem batteryConstrainedLocalSet_convex {m T : ℕ} (B : BatteryNetworkSpec m T) (i : Fin m) :
    Convex ℝ (batteryConstrainedLocalSet B i) := by
  have haff : Convex ℝ { ξ | batteryDynamicsDemandPred B i ξ } := by
    rw [batteryDynamicsDemandPred_eq_affine]
    refine (convex_iInter fun l ↦ ?_).inter (convex_iInter fun l ↦ ?_)
    · exact (convex_singleton _).linear_preimage (dynStepLM B i l)
    · exact (convex_singleton _).linear_preimage (demandStepLM l)
  exact (batteryLocalBoxSet_convex B i).inter haff

/-- Edge control-consensus matrix `\boldsymbol{A}_e = [\boldsymbol{0}_{2mT \times T},
\boldsymbol{I}_{2mT}]` extracting the `2mT` control replica coordinates. -/
noncomputable def batteryConsensusMat (m T : ℕ) :
    Matrix (Fin (2 * m * T)) (Fin (batteryExtendedDim m T)) ℝ :=
  Matrix.of fun r c ↦ if c = finSumFinEquiv (Sum.inr r) then 1 else 0

/-- Entry formula for `batteryConsensusMat`. -/
theorem batteryConsensusMat_apply (m T : ℕ) (r : Fin (2 * m * T))
    (c : Fin (batteryExtendedDim m T)) :
    batteryConsensusMat m T r c = if c = finSumFinEquiv (Sum.inr r) then 1 else 0 := by
  unfold batteryConsensusMat
  rfl

/-- Edge agreement data enforcing `\boldsymbol{u}_i = \boldsymbol{u}_j` across every edge of an
oriented communication graph. -/
noncomputable def batteryEdgeAgreementData (m mbar T : ℕ) :
    EdgeAgreementData mbar (batteryExtendedDim m T) where
  dim _ := 2 * m * T
  mat _ := batteryConsensusMat m T
  rhs _ := 0
  gram_invertible _ := by
    have hmul : batteryConsensusMat m T * (batteryConsensusMat m T)ᵀ = 1 := by
      ext r₁ r₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, batteryConsensusMat, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (Fin.natAdd T r₁)]
      · by_cases h : r₁ = r₂
        · subst h; simp
        · have hne : (Fin.natAdd T r₁ : Fin (T + 2 * m * T)) ≠ Fin.natAdd T r₂ :=
            fun heq ↦ h (Fin.natAdd_inj T |>.mp heq)
          simp [h, hne]
      · intro c _ hc
        simp [hc]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hmul, Matrix.det_one]
    exact isUnit_one

/-- Row dimension of `batteryEdgeAgreementData`. -/
theorem batteryEdgeAgreementData_dim (m mbar T : ℕ) (e : Fin mbar) :
    (batteryEdgeAgreementData m mbar T).dim e = 2 * m * T := by
  unfold batteryEdgeAgreementData
  rfl

/-- All edges in `batteryEdgeAgreementData` share the same orthogonal projector. -/
theorem batteryEdgeAgreementData_edgeProjCLM_eq (m mbar T : ℕ) (e₁ e₂ : Fin mbar) :
    (batteryEdgeAgreementData m mbar T).edgeProjCLM e₁ =
      (batteryEdgeAgreementData m mbar T).edgeProjCLM e₂ := by
  ext x r
  simp [EdgeAgreementData.edgeProjCLM_apply, EdgeAgreementData.projMatrix_def,
    batteryEdgeAgreementData]

/-- Right-hand side of `batteryEdgeAgreementData`. -/
theorem batteryEdgeAgreementData_rhs (m mbar T : ℕ) (e : Fin mbar) :
    (batteryEdgeAgreementData m mbar T).rhs e = 0 := by
  unfold batteryEdgeAgreementData
  rfl

/-- Row evaluation of `(batteryEdgeAgreementData m mbar T).mat e *ᵥ x`. -/
theorem batteryEdgeAgreementData_mat_mulVec_apply (m mbar T : ℕ) (e : Fin mbar)
    (x : Fin (batteryExtendedDim m T) → ℝ) (r : Fin (2 * m * T)) :
    ((batteryEdgeAgreementData m mbar T).mat e *ᵥ x)
        (batteryEdgeAgreementData_dim m mbar T e ▸ r) =
      x (finSumFinEquiv (Sum.inr r)) := by
  unfold batteryEdgeAgreementData batteryConsensusMat
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.natAdd T r)]
  · simp
  · intro c _ hc; simp [hc]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Quadratic replica objective `\boldsymbol{\xi}_i^\top \overline{\boldsymbol{R}}
\boldsymbol{\xi}_i` for node `i`. -/
noncomputable def batteryNodeReplicaQuadObj {m T : ℕ} (B : BatteryNetworkSpec m T)
    (ξ : AgentVec (batteryExtendedDim m T)) : ℝ :=
  ∑ l : Fin T, ∑ j : Fin m,
    (B.nodes j).costWeight *
      ((ofAgentVec ξ).chargeReplica l j ^ 2 + (ofAgentVec ξ).dischargeReplica l j ^ 2)

/-- Distributed edge-agreement optimization formulation of the battery network MPC problem. -/
noncomputable def batteryDistributedProblem {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T) :
    EdgeAgreementProblem m mbar (batteryExtendedDim m T) where
  graph := G
  edgeData := batteryEdgeAgreementData m mbar T
  localObj _ ξ := batteryNodeReplicaQuadObj B ξ
  localSet i := batteryConstrainedLocalSet B i

/-- Edge control-consensus predicate `\boldsymbol{A}_e (\boldsymbol{\xi}_{\mathrm{src}(e)} -
\boldsymbol{\xi}_{\mathrm{dst}(e)}) = \boldsymbol{0}` for all edges `e`. -/
def BatteryNetworkSpec.SatisfiesControlConsensus {m mbar T : ℕ}
    (B : BatteryNetworkSpec m T) (G : OrientedGraph m mbar)
    (ξ : NetworkVec m (batteryExtendedDim m T)) : Prop :=
  let _ := B
  ∀ e : Fin mbar,
    (batteryConsensusMat m T) *ᵥ
      (agentBlockCLM m (batteryExtendedDim m T) (G.src e) ξ -
        agentBlockCLM m (batteryExtendedDim m T) (G.dst e) ξ).ofLp = 0

/-- Primal feasibility of `\boldsymbol{\xi}` in the distributed battery MPC problem. -/
def BatteryNetworkSpec.IsDistributedFeasible {m mbar T : ℕ}
    (B : BatteryNetworkSpec m T) (G : OrientedGraph m mbar)
    (ξ : NetworkVec m (batteryExtendedDim m T)) : Prop :=
  (∀ i : Fin m,
    agentBlockCLM m (batteryExtendedDim m T) i ξ ∈ batteryConstrainedLocalSet B i) ∧
  B.SatisfiesControlConsensus G ξ

/-- Global optimality of `\boldsymbol{\xi}^*` in the distributed battery MPC problem. -/
def BatteryNetworkSpec.IsDistributedOptimal {m mbar T : ℕ}
    (B : BatteryNetworkSpec m T) (G : OrientedGraph m mbar)
    (ξStar : NetworkVec m (batteryExtendedDim m T)) : Prop :=
  B.IsDistributedFeasible G ξStar ∧
  ∀ ξ : NetworkVec m (batteryExtendedDim m T),
    B.IsDistributedFeasible G ξ →
      (batteryDistributedProblem G B).totalObj ξStar ≤
        (batteryDistributedProblem G B).totalObj ξ

private lemma finset_sum_convexOn {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  have h : ConvexOn ℝ Set.univ (∑ i ∈ s, f i) :=
    Finset.sum_induction f (fun g ↦ ConvexOn ℝ Set.univ g)
      (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) (convexOn_const 0 convex_univ) hf
  convert h using 1
  ext x
  simp only [Finset.sum_apply]

/-- Global convexity of the distributed battery MPC objective `\sum_{i=1}^m \boldsymbol{\xi}_i^\top
\overline{\boldsymbol{R}} \boldsymbol{\xi}_i`. -/
theorem batteryDistributedObj_convexOn {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T) :
    ConvexOn ℝ Set.univ (batteryDistributedProblem G B).totalObj := by
  have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hterm : ∀ (i : Fin m) (l : Fin T) (j : Fin m),
      ConvexOn ℝ Set.univ (fun x : NetworkVec m (batteryExtendedDim m T) ↦
        (B.nodes j).costWeight *
          ((ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i x)).chargeReplica l j ^ 2 +
           (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i x)).dischargeReplica l j ^ 2)) :=
    by
      intro i l j
      let Lc : NetworkVec m (batteryExtendedDim m T) →ₗ[ℝ] ℝ :=
        (coordCLM (batteryChargeIdx l j)).toLinearMap.comp
          (agentBlockCLM m (batteryExtendedDim m T) i).toLinearMap
      let Ld : NetworkVec m (batteryExtendedDim m T) →ₗ[ℝ] ℝ :=
        (coordCLM (batteryDischargeIdx l j)).toLinearMap.comp
          (agentBlockCLM m (batteryExtendedDim m T) i).toLinearMap
      have hc : ConvexOn ℝ Set.univ (fun x ↦ (Lc x) ^ 2) := hsq.comp_linearMap Lc
      have hd : ConvexOn ℝ Set.univ (fun x ↦ (Ld x) ^ 2) := hsq.comp_linearMap Ld
      simpa [Lc, Ld, coordCLM_apply] using (hc.add hd).smul (B.nodes j).costWeight_pos.le
  have hnode : ∀ i : Fin m,
      ConvexOn ℝ Set.univ (fun x : NetworkVec m (batteryExtendedDim m T) ↦
        batteryNodeReplicaQuadObj B (agentBlockCLM m (batteryExtendedDim m T) i x)) := by
    intro i
    simp only [batteryNodeReplicaQuadObj]
    exact finset_sum_convexOn Finset.univ _ fun l _ ↦
      finset_sum_convexOn Finset.univ _ fun j _ ↦ hterm i l j
  have htot : (batteryDistributedProblem G B).totalObj =
      fun x ↦ ∑ i : Fin m,
        batteryNodeReplicaQuadObj B (agentBlockCLM m (batteryExtendedDim m T) i x) := by
    ext x
    rw [EdgeAgreementProblem.totalObj_def]
    rfl
  rw [htot]
  exact finset_sum_convexOn Finset.univ _ fun i _ ↦ hnode i

private lemma edgeConsensus_iff_controlReplicas_eq {m T : ℕ}
    (ξ₁ ξ₂ : AgentVec (batteryExtendedDim m T)) :
    (batteryConsensusMat m T) *ᵥ (ξ₁ - ξ₂).ofLp = 0 ↔
      (ofAgentVec ξ₁).chargeReplica = (ofAgentVec ξ₂).chargeReplica ∧
      (ofAgentVec ξ₁).dischargeReplica = (ofAgentVec ξ₂).dischargeReplica := by
  have hrow : ∀ r : Fin (2 * m * T),
      ((batteryConsensusMat m T) *ᵥ (ξ₁ - ξ₂).ofLp) r =
        ξ₁.ofLp (Fin.natAdd T r) - ξ₂.ofLp (Fin.natAdd T r) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, batteryConsensusMat, Matrix.of_apply, PiLp.sub_apply]
    rw [Finset.sum_eq_single (Fin.natAdd T r)]
    · simp
    · intro c _ hc; simp [hc]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  constructor
  · intro h
    refine ⟨funext fun l ↦ funext fun j ↦ ?_, funext fun l ↦ funext fun j ↦ ?_⟩
    · have hr := congrFun h (finProdFinEquiv (finProdFinEquiv ((0 : Fin 2), j), l))
      rw [hrow, Pi.zero_apply, sub_eq_zero] at hr
      exact hr
    · have hr := congrFun h (finProdFinEquiv (finProdFinEquiv ((1 : Fin 2), j), l))
      rw [hrow, Pi.zero_apply, sub_eq_zero] at hr
      exact hr
  · rintro ⟨hc, hd⟩
    ext r
    rw [hrow, Pi.zero_apply, sub_eq_zero]
    rcases hq : finProdFinEquiv.symm r with ⟨u, l⟩
    have hq' : r = finProdFinEquiv (u, l) := finProdFinEquiv.symm_apply_eq.mp hq
    subst hq'
    rcases hu : finProdFinEquiv.symm u with ⟨c, j⟩
    have hu' : u = finProdFinEquiv (c, j) := finProdFinEquiv.symm_apply_eq.mp hu
    subst hu'
    fin_cases c
    · exact congrFun (congrFun hc l) j
    · exact congrFun (congrFun hd l) j

/-- On any connected undirected communication graph whose edges are represented in `G`, pairwise
edge control agreement is equivalent to global network-wide consensus on control replicas. -/
theorem connected_edgeAgreement_iff_globalConsensus {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (hconn : G.graph.Connected)
    (hrep : ∀ u v : Fin m, G.graph.Adj u v →
      ∃ e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (ξ : NetworkVec m (batteryExtendedDim m T)) :
    B.SatisfiesControlConsensus G ξ ↔
      ∀ i j : Fin m,
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).chargeReplica =
          (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) j ξ)).chargeReplica ∧
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).dischargeReplica =
          (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) j ξ)).dischargeReplica := by
  constructor
  · intro hagree
    have hadj_eq : ∀ {u v : Fin m}, G.graph.Adj u v →
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) u ξ)).chargeReplica =
          (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) v ξ)).chargeReplica ∧
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) u ξ)).dischargeReplica =
          (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) v ξ)).dischargeReplica := by
      intro u v hadj
      rcases hrep u v hadj with ⟨e, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩⟩
      · have he := (edgeConsensus_iff_controlReplicas_eq _ _).mp (hagree e)
        simpa [hsrc, hdst] using he
      · have he := (edgeConsensus_iff_controlReplicas_eq _ _).mp (hagree e)
        simp only [hsrc, hdst] at he
        exact ⟨he.1.symm, he.2.symm⟩
    intro i j
    rcases hconn i j with ⟨p⟩
    induction p with
    | nil => exact ⟨rfl, rfl⟩
    | @cons u w z hadj _ ih =>
      have h1 := hadj_eq hadj
      exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩
  · intro hcons e
    exact (edgeConsensus_iff_controlReplicas_eq _ _).mpr (hcons (G.src e) (G.dst e))

private noncomputable def distributedToCentralizedTraj {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (hconn : G.graph.Connected)
    (hrep : ∀ u v : Fin m, G.graph.Adj u v →
      ∃ e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (ξ : NetworkVec m (batteryExtendedDim m T))
    (hfeas : B.IsDistributedFeasible G ξ) :
    CentralizedBatteryTraj B := by
  let i₀ : Fin m := hconn.nonempty.some
  have hcons := (connected_edgeAgreement_iff_globalConsensus G B hconn hrep ξ).mp hfeas.2
  refine
    { state := fun i l ↦
        if h : l.val = 0 then (B.nodes i).sInit
        else (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).state ⟨l.val - 1, by omega⟩
      charge := fun j l ↦
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ ξ)).chargeReplica l j
      discharge := fun j l ↦
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ ξ)).dischargeReplica l j
      feasible := ?_ }
  rcases hfeas with ⟨hloc, _⟩
  refine ⟨fun i ↦ by simp only [Fin.val_zero, ↓reduceDIte],
    fun i l ↦ ?_, fun i l ↦ ?_, fun j l ↦ ?_, fun l ↦ ?_⟩
  · have hdyn := (hloc i).2.1 l
    have hc_eq : (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ ξ)).chargeReplica l i =
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).chargeReplica l i :=
      congrFun (congrFun (hcons i₀ i).1 l) i
    have hd_eq : (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ ξ)).dischargeReplica l i =
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).dischargeReplica l i :=
      congrFun (congrFun (hcons i₀ i).2 l) i
    have hsucc : (if h : l.succ.val = 0 then (B.nodes i).sInit
        else (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).state
          ⟨l.succ.val - 1, by omega⟩) =
        (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).state l := by
      simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
      split_ifs <;> first | contradiction | rfl
    have hprev : (if h : l.castSucc.val = 0 then (B.nodes i).sInit
        else (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i ξ)).state
          ⟨l.castSucc.val - 1, by omega⟩) =
        batteryPrevState B i (agentBlockCLM m (batteryExtendedDim m T) i ξ) l :=
      rfl
    dsimp only
    rw [hsucc, hprev, hc_eq, hd_eq]
    exact hdyn
  · by_cases h0 : l.val = 0
    · simp only [h0, ↓reduceDIte]
      exact (B.nodes i).sInit_bounds
    · simp only [h0, ↓reduceDIte]
      exact (hloc i).1.1 ⟨l.val - 1, by omega⟩
  · exact (hloc i₀).1.2 l j
  · exact (hloc i₀).2.2 l

private noncomputable def centralizedToDistributedVec {m T : ℕ} (B : BatteryNetworkSpec m T)
    (traj : CentralizedBatteryTraj B) : NetworkVec m (batteryExtendedDim m T) :=
  assembleNetworkVec m (batteryExtendedDim m T) fun i ↦
    toAgentVec
      { state := fun l ↦ traj.state i l.succ
        chargeReplica := fun l j ↦ traj.charge j l
        dischargeReplica := fun l j ↦ traj.discharge j l }

private lemma centralizedToDistributedVec_feasible {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (traj : CentralizedBatteryTraj B) :
    B.IsDistributedFeasible G (centralizedToDistributedVec B traj) := by
  rcases traj.feasible with ⟨hinit, hdyn, hsbounds, hubounds, hdem⟩
  refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
  · simp only [batteryConstrainedLocalSet, batteryLocalBoxSet,
      batteryDynamicsDemandPred, centralizedToDistributedVec, agentBlockCLM_assembleNetworkVec,
      ofAgentVec_toAgentVec, Set.mem_ofPred_eq]
    refine ⟨⟨fun l ↦ hsbounds i l.succ, fun l j ↦ hubounds j l⟩, fun l ↦ ?_, fun l ↦ hdem l⟩
    have hprev : batteryPrevState B i
        (toAgentVec
          { state := fun k ↦ traj.state i k.succ
            chargeReplica := fun k j ↦ traj.charge j k
            dischargeReplica := fun k j ↦ traj.discharge j k }) l =
        traj.state i l.castSucc := by
      simp only [batteryPrevState, ofAgentVec_toAgentVec]
      by_cases h0 : l.val = 0
      · simp only [h0, ↓reduceDIte]
        have hl0 : l.castSucc = 0 := Fin.ext h0
        rw [hl0, hinit i]
      · simp only [h0, ↓reduceDIte]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
    rw [hprev]
    exact hdyn i l
  · refine (edgeConsensus_iff_controlReplicas_eq _ _).mpr ?_
    simp [centralizedToDistributedVec]

/-- Equivalence between feasible solutions of the distributed edge-agreement formulation and the
centralized battery MPC problem on any
connected communication network, preserving objective scaling and global minimizers. -/
noncomputable def batteryDistributed_equiv_centralized {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (hconn : G.graph.Connected)
    (hrep : ∀ u v : Fin m, G.graph.Adj u v →
      ∃ e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) :
    { ξ : NetworkVec m (batteryExtendedDim m T) // B.IsDistributedFeasible G ξ } ≃
      CentralizedBatteryTraj B where
  toFun x := distributedToCentralizedTraj G B hconn hrep x.1 x.2
  invFun traj := ⟨centralizedToDistributedVec B traj, centralizedToDistributedVec_feasible G B traj⟩
  left_inv x := by
    ext p
    simp only [centralizedToDistributedVec, distributedToCentralizedTraj]
    have hcons := (connected_edgeAgreement_iff_globalConsensus G B hconn hrep x.1).mp x.2.2
    let i₀ : Fin m := hconn.nonempty.some
    have hi : ∀ i : Fin m,
        toAgentVec
          { state := fun l : Fin T ↦
              if h : l.succ.val = 0 then (B.nodes i).sInit
              else (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i x.1)).state
                ⟨l.succ.val - 1, by omega⟩
            chargeReplica := fun l j ↦
              (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ x.1)).chargeReplica l j
            dischargeReplica := fun l j ↦
              (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ x.1)).dischargeReplica
                l j } =
        agentBlockCLM m (batteryExtendedDim m T) i x.1 := by
      intro i
      have hd :
          ({ state := fun l : Fin T ↦
              if h : l.succ.val = 0 then (B.nodes i).sInit
              else (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i x.1)).state
                ⟨l.succ.val - 1, by omega⟩
             chargeReplica := fun l j ↦
              (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ x.1)).chargeReplica l j
             dischargeReplica := fun l j ↦
              (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ x.1)).dischargeReplica
                l j } : BatteryAgentDecision m T) =
          ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i x.1) := by
        ext l
        · simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
          split_ifs <;> first | contradiction | rfl
        · exact congrFun (congrFun (hcons i₀ i).1 l) _
        · exact congrFun (congrFun (hcons i₀ i).2 l) _
      rw [hd, toAgentVec_ofAgentVec]
    rw [assembleNetworkVec_apply, hi p.1, agentBlockCLM_apply]
  right_inv traj := by
    ext i l
    · simp only [distributedToCentralizedTraj]
      by_cases h0 : l.val = 0
      · simp only [h0, ↓reduceDIte]
        have hl0 : l = 0 := Fin.ext h0
        rw [hl0, traj.feasible.1 i]
      · simp only [h0, ↓reduceDIte, centralizedToDistributedVec,
          agentBlockCLM_assembleNetworkVec, ofAgentVec_toAgentVec]
        congr 1
        ext
        simp only [Fin.val_succ]
        omega
    · simp only [distributedToCentralizedTraj, centralizedToDistributedVec,
        agentBlockCLM_assembleNetworkVec, ofAgentVec_toAgentVec]
    · simp only [distributedToCentralizedTraj, centralizedToDistributedVec,
        agentBlockCLM_assembleNetworkVec, ofAgentVec_toAgentVec]

@[simp]
theorem batteryDistributed_equiv_centralized_charge {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (hconn : G.graph.Connected)
    (hrep : ∀ u v : Fin m, G.graph.Adj u v →
      ∃ e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (x : { ξ : NetworkVec m (batteryExtendedDim m T) // B.IsDistributedFeasible G ξ }) :
    (batteryDistributed_equiv_centralized G B hconn hrep x).charge =
      fun j l ↦
        (ofAgentVec
          (agentBlockCLM m (batteryExtendedDim m T) hconn.nonempty.some x.1)).chargeReplica
          l j := by
  unfold batteryDistributed_equiv_centralized distributedToCentralizedTraj
  rfl

@[simp]
theorem batteryDistributed_equiv_centralized_discharge {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (hconn : G.graph.Connected)
    (hrep : ∀ u v : Fin m, G.graph.Adj u v →
      ∃ e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (x : { ξ : NetworkVec m (batteryExtendedDim m T) // B.IsDistributedFeasible G ξ }) :
    (batteryDistributed_equiv_centralized G B hconn hrep x).discharge =
      fun j l ↦
        (ofAgentVec
          (agentBlockCLM m (batteryExtendedDim m T) hconn.nonempty.some x.1)).dischargeReplica
          l j := by
  unfold batteryDistributed_equiv_centralized distributedToCentralizedTraj
  rfl

/-- Objective scaling `(batteryDistributedProblem G B).totalObj ξ = m * B.centralizedObj uC uD`
for any distributed feasible point `ξ`. -/
theorem batteryDistributed_totalObj_eq_mul_centralizedObj {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (hconn : G.graph.Connected)
    (hrep : ∀ u v : Fin m, G.graph.Adj u v →
      ∃ e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (x : { ξ : NetworkVec m (batteryExtendedDim m T) // B.IsDistributedFeasible G ξ }) :
    (batteryDistributedProblem G B).totalObj x.1 =
      (m : ℝ) * B.centralizedObj
        (batteryDistributed_equiv_centralized G B hconn hrep x).charge
        (batteryDistributed_equiv_centralized G B hconn hrep x).discharge := by
  have hcons := (connected_edgeAgreement_iff_globalConsensus G B hconn hrep x.1).mp x.2.2
  let i₀ : Fin m := hconn.nonempty.some
  rw [EdgeAgreementProblem.totalObj_def]
  simp only [batteryDistributedProblem, batteryNodeReplicaQuadObj,
    BatteryNetworkSpec.centralizedObj, batteryDistributed_equiv_centralized_charge,
    batteryDistributed_equiv_centralized_discharge]
  have hi : ∀ i : Fin m,
      (∑ l : Fin T, ∑ j : Fin m,
        (B.nodes j).costWeight *
          ((ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i x.1)).chargeReplica l j ^ 2 +
           (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i x.1)).dischargeReplica l j ^
             2)) =
      ∑ j : Fin m, ∑ l : Fin T,
        (B.nodes j).costWeight *
          ((ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ x.1)).chargeReplica l j ^ 2 +
           (ofAgentVec (agentBlockCLM m (batteryExtendedDim m T) i₀ x.1)).dischargeReplica l j ^
             2) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [congrFun (congrFun (hcons i i₀).1 l) j, congrFun (congrFun (hcons i i₀).2 l) j]
  simp_rw [hi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Equivalence of global optimality between the distributed edge-agreement formulation and the
centralized battery MPC problem. -/
theorem batteryDistributed_isOptimal_iff_centralized {m mbar T : ℕ}
    (G : OrientedGraph m mbar) (B : BatteryNetworkSpec m T)
    (hconn : G.graph.Connected)
    (hrep : ∀ u v : Fin m, G.graph.Adj u v →
      ∃ e : Fin mbar, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (x : { ξ : NetworkVec m (batteryExtendedDim m T) // B.IsDistributedFeasible G ξ }) :
    B.IsDistributedOptimal G x.1 ↔
      B.IsCentralizedOptimal
        (batteryDistributed_equiv_centralized G B hconn hrep x).state
        (batteryDistributed_equiv_centralized G B hconn hrep x).charge
        (batteryDistributed_equiv_centralized G B hconn hrep x).discharge := by
  let e := batteryDistributed_equiv_centralized G B hconn hrep
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 hconn.nonempty.some
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  constructor
  · rintro ⟨_, hmin⟩
    refine ⟨(e x).feasible, fun s uC uD hfeas ↦ ?_⟩
    let traj : CentralizedBatteryTraj B := ⟨s, uC, uD, hfeas⟩
    have hle := hmin (e.symm traj).1 (e.symm traj).2
    rw [batteryDistributed_totalObj_eq_mul_centralizedObj G B hconn hrep x,
      batteryDistributed_totalObj_eq_mul_centralizedObj G B hconn hrep (e.symm traj),
      e.apply_symm_apply] at hle
    exact le_of_mul_le_mul_left hle hm
  · rintro ⟨_, hmin⟩
    refine ⟨x.2, fun y hyfeas ↦ ?_⟩
    let y' : { ξ : NetworkVec m (batteryExtendedDim m T) // B.IsDistributedFeasible G ξ } :=
      ⟨y, hyfeas⟩
    have hle := hmin (e y').state (e y').charge (e y').discharge (e y').feasible
    rw [batteryDistributed_totalObj_eq_mul_centralizedObj G B hconn hrep x,
      batteryDistributed_totalObj_eq_mul_centralizedObj G B hconn hrep y']
    exact mul_le_mul_of_nonneg_left hle hm.le

/-- Two-penalty distributed ADMM iteration step with
consensus penalty `\rho_1 > 0` and edge-agreement penalty `\rho_2 > 0`. -/
def BatteryNetworkSpec.IsDistributedAdmmBatteryStep {m mbar T : ℕ}
    (B : BatteryNetworkSpec m T) (G : OrientedGraph m mbar) (ρ₁ ρ₂ : ℝ)
    (ξk zk lamk muk ξk1 zk1 lamk1 muk1 : NetworkVec m (batteryExtendedDim m T)) : Prop :=
  let P := batteryDistributedProblem G B
  let n := batteryExtendedDim m T
  (∀ i : Fin m, ∀ ξi : AgentVec n,
    batteryNodeReplicaQuadObj B (agentBlockCLM m n i ξk1) +
      ⟪agentBlockCLM m n i lamk, agentBlockCLM m n i ξk1⟫_ℝ +
      (ρ₁ / 2) * ‖agentBlockCLM m n i ξk1 - agentBlockCLM m n i zk‖ ^ 2 +
      ⟪agentBlockCLM m n i muk,
        P.edgeNeighborResidualSum i (agentBlockCLM m n i ξk1) ξk⟫_ℝ +
      (ρ₂ / 2) * P.edgeNeighborPenaltySqSum i (agentBlockCLM m n i ξk1) ξk ≤
    batteryNodeReplicaQuadObj B ξi +
      ⟪agentBlockCLM m n i lamk, ξi⟫_ℝ +
      (ρ₁ / 2) * ‖ξi - agentBlockCLM m n i zk‖ ^ 2 +
      ⟪agentBlockCLM m n i muk, P.edgeNeighborResidualSum i ξi ξk⟫_ℝ +
      (ρ₂ / 2) * P.edgeNeighborPenaltySqSum i ξi ξk) ∧
  (∀ i : Fin m,
    agentBlockCLM m n i zk1 ∈ batteryConstrainedLocalSet B i ∧
    ∀ zi ∈ batteryConstrainedLocalSet B i,
      ‖agentBlockCLM m n i zk1 -
        (agentBlockCLM m n i ξk1 + ρ₁⁻¹ • agentBlockCLM m n i lamk)‖ ^ 2 ≤
      ‖zi - (agentBlockCLM m n i ξk1 + ρ₁⁻¹ • agentBlockCLM m n i lamk)‖ ^ 2) ∧
  (lamk1 = lamk + (ξk1 - zk1)) ∧
  (∀ i : Fin m,
    agentBlockCLM m n i muk1 =
      agentBlockCLM m n i muk +
        P.edgeNeighborResidualSum i (agentBlockCLM m n i ξk1) ξk1)

end DistributedMPC

/-! ### Concrete 4-node and 6-node LiBESS communication networks -/

section ConcreteNetworks

private def simpleFourEdges : Fin 4 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (0, 2)
  | 3 => (2, 3)

/-- 4-agent communication network from the numerical example. -/
def simpleFourNodeGraph : OrientedGraph 4 4 where
  graph :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ e : Fin 4,
        simpleFourEdges e = (u, v) ∨ simpleFourEdges e = (v, u)
      symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  src e := (simpleFourEdges e).1
  dst e := (simpleFourEdges e).2
  adj e := by
    refine ⟨?_, ⟨e, Or.inl rfl⟩⟩
    fin_cases e <;> decide

/-- Oriented endpoints of the 4 edges of `simpleFourNodeGraph`. -/
theorem simpleFourNodeGraph_endpoints :
    (simpleFourNodeGraph.src 0 = 0 ∧ simpleFourNodeGraph.dst 0 = 1) ∧
    (simpleFourNodeGraph.src 1 = 1 ∧ simpleFourNodeGraph.dst 1 = 2) ∧
    (simpleFourNodeGraph.src 2 = 0 ∧ simpleFourNodeGraph.dst 2 = 2) ∧
    (simpleFourNodeGraph.src 3 = 2 ∧ simpleFourNodeGraph.dst 3 = 3) := by
  unfold simpleFourNodeGraph simpleFourEdges
  decide

/-- Connectivity of `simpleFourNodeGraph`. -/
theorem simpleFourNodeGraph_connected : simpleFourNodeGraph.graph.Connected where
  preconnected := by
    have h0 : ∀ u : Fin 4, simpleFourNodeGraph.graph.Reachable 0 u := by
      intro u
      fin_cases u
      · exact SimpleGraph.Reachable.refl 0
      · exact (simpleFourNodeGraph.adj 0).reachable
      · exact (simpleFourNodeGraph.adj 2).reachable
      · exact (simpleFourNodeGraph.adj 2).reachable.trans (simpleFourNodeGraph.adj 3).reachable
    intro u v
    exact (h0 u).symm.trans (h0 v)
  nonempty := ⟨0⟩

private def libessSixEdges : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (3, 4)
  | 4 => (4, 0)
  | 5 => (0, 3)
  | 6 => (0, 5)
  | 7 => (4, 5)
  | 8 => (2, 5)

/-- 6-node LiBESS communication topology. -/
def libessSixNodeGraph : OrientedGraph 6 9 where
  graph :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ e : Fin 9,
        libessSixEdges e = (u, v) ∨ libessSixEdges e = (v, u)
      symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  src e := (libessSixEdges e).1
  dst e := (libessSixEdges e).2
  adj e := by
    refine ⟨?_, ⟨e, Or.inl rfl⟩⟩
    fin_cases e <;> decide

/-- Oriented endpoints of the 5-cycle `0 → 1 → 2 → 3 → 4 → 0` in `libessSixNodeGraph`. -/
theorem libessSixNodeGraph_cycle_endpoints :
    (libessSixNodeGraph.src 0 = 0 ∧ libessSixNodeGraph.dst 0 = 1) ∧
    (libessSixNodeGraph.src 1 = 1 ∧ libessSixNodeGraph.dst 1 = 2) ∧
    (libessSixNodeGraph.src 2 = 2 ∧ libessSixNodeGraph.dst 2 = 3) ∧
    (libessSixNodeGraph.src 3 = 3 ∧ libessSixNodeGraph.dst 3 = 4) ∧
    (libessSixNodeGraph.src 4 = 4 ∧ libessSixNodeGraph.dst 4 = 0) := by
  unfold libessSixNodeGraph libessSixEdges
  decide

/-- Connectivity of `libessSixNodeGraph`. -/
theorem libessSixNodeGraph_connected : libessSixNodeGraph.graph.Connected where
  preconnected := by
    have h0 : ∀ u : Fin 6, libessSixNodeGraph.graph.Reachable 0 u := by
      intro u
      fin_cases u
      · exact SimpleGraph.Reachable.refl 0
      · exact (libessSixNodeGraph.adj 0).reachable
      · exact (libessSixNodeGraph.adj 0).reachable.trans (libessSixNodeGraph.adj 1).reachable
      · exact (libessSixNodeGraph.adj 5).reachable
      · exact (libessSixNodeGraph.adj 4).symm.reachable
      · exact (libessSixNodeGraph.adj 6).reachable
    intro u v
    exact (h0 u).symm.trans (h0 v)
  nonempty := ⟨0⟩

private def libessQMax : Fin 6 → ℝ
  | 0 => 125
  | 1 => 100
  | 2 => 80
  | 3 => 90
  | 4 => 75
  | 5 => 200

private def libessSMax : Fin 6 → ℝ
  | 0 => 80
  | 1 => 90
  | 2 => 90
  | 3 => 80
  | 4 => 90
  | 5 => 80

private def libessSMin : Fin 6 → ℝ
  | 0 => 30
  | 1 => 20
  | 2 => 20
  | 3 => 30
  | 4 => 20
  | 5 => 30

private def libessSInit : Fin 6 → ℝ
  | 0 => 50
  | 1 => 70
  | 2 => 80
  | 3 => 80
  | 4 => 75
  | 5 => 40

private def libessUMax : Fin 6 → ℝ
  | 0 => 110
  | 1 => 100
  | 2 => 70
  | 3 => 85
  | 4 => 60
  | 5 => 180

private def libessCostWeight : Fin 6 → ℝ
  | 0 => 1
  | 1 => 0.9
  | 2 => 0.5
  | 3 => 0.8
  | 4 => 0.5
  | 5 => 2

/-- Sampled sinusoidal power demand trajectory `P(t_l) = 300 \sin(0.005\pi t_l) +
250 \sin(0.003\pi t_l + 20)` at `t_l = 5 l` (`l \in \{0, \dots, 19\}`). -/
noncomputable def libessSampleDemand (l : Fin 20) : ℝ :=
  300 * Real.sin (0.005 * Real.pi * (5 * (l : ℝ))) +
    250 * Real.sin (0.003 * Real.pi * (5 * (l : ℝ)) + 20)

/-- 6-node, 20-step LiBESS network specification from the numerical benchmark. -/
noncomputable def libessSixNodeSpec : BatteryNetworkSpec 6 20 where
  delta := 5
  delta_pos := by norm_num
  nodes i :=
    { qMax := libessQMax i
      qMax_pos := by fin_cases i <;> norm_num [libessQMax]
      etaC := 0.9
      etaC_pos := by norm_num
      etaC_le_one := by norm_num
      etaD := 1.1
      one_le_etaD := by norm_num
      sMin := libessSMin i
      sMax := libessSMax i
      sBounds := by fin_cases i <;> norm_num [libessSMin, libessSMax]
      sInit := libessSInit i
      sInit_bounds := by fin_cases i <;> norm_num [libessSMin, libessSInit, libessSMax]
      uMin := -libessUMax i
      uMin_neg := by fin_cases i <;> norm_num [libessUMax]
      uMax := libessUMax i
      uMax_pos := by fin_cases i <;> norm_num [libessUMax]
      costWeight := libessCostWeight i
      costWeight_pos := by fin_cases i <;> norm_num [libessCostWeight] }
  demand := libessSampleDemand

/-- Every undirected adjacency of `simpleFourNodeGraph` is witnessed by an oriented edge. -/
theorem simpleFourNodeGraph_edges_represented (u v : Fin 4)
    (hadj : simpleFourNodeGraph.graph.Adj u v) :
    ∃ e : Fin 4,
      (simpleFourNodeGraph.src e = u ∧ simpleFourNodeGraph.dst e = v) ∨
      (simpleFourNodeGraph.src e = v ∧ simpleFourNodeGraph.dst e = u) := by
  rcases hadj.2 with ⟨e, h | h⟩
  · exact ⟨e, Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  · exact ⟨e, Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Every undirected adjacency of `libessSixNodeGraph` is witnessed by an oriented edge. -/
theorem libessSixNodeGraph_edges_represented (u v : Fin 6)
    (hadj : libessSixNodeGraph.graph.Adj u v) :
    ∃ e : Fin 9,
      (libessSixNodeGraph.src e = u ∧ libessSixNodeGraph.dst e = v) ∨
      (libessSixNodeGraph.src e = v ∧ libessSixNodeGraph.dst e = u) := by
  rcases hadj.2 with ⟨e, h | h⟩
  · exact ⟨e, Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  · exact ⟨e, Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Non-vacuity witness: on the 6-node LiBESS network `libessSixNodeGraph` with Table I battery
parameters and zero external demand, both the centralized and distributed MPC problems admit
explicit feasible points. -/
theorem libessSixNode_zeroDemand_feasible :
    let B₀ : BatteryNetworkSpec 6 20 := { libessSixNodeSpec with demand := fun _ ↦ 0 }
    ∃ ξ : NetworkVec 6 (batteryExtendedDim 6 20),
      B₀.IsDistributedFeasible libessSixNodeGraph ξ := by
  intro B₀
  have hcen : B₀.IsCentralizedFeasible
      (fun i _ ↦ (B₀.nodes i).sInit) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    refine ⟨fun _ ↦ rfl, fun i _ ↦ ?_, fun i _ ↦ (B₀.nodes i).sInit_bounds,
      fun i _ ↦ ⟨⟨le_rfl, (B₀.nodes i).uMax_pos.le⟩, ⟨(B₀.nodes i).uMin_neg.le, le_rfl⟩⟩,
      fun _ ↦ ?_⟩
    · ring
    · simp [B₀]
  let traj : CentralizedBatteryTraj B₀ :=
    ⟨fun i _ ↦ (B₀.nodes i).sInit, fun _ _ ↦ 0, fun _ _ ↦ 0, hcen⟩
  let e := batteryDistributed_equiv_centralized libessSixNodeGraph B₀
    libessSixNodeGraph_connected libessSixNodeGraph_edges_represented
  exact ⟨(e.symm traj).1, (e.symm traj).2⟩

private lemma libessSampleDemand_bounds (l : Fin 20) :
    -250 ≤ libessSampleDemand l ∧ libessSampleDemand l ≤ 550 := by
  have hs1_le : Real.sin (0.005 * Real.pi * (5 * (l : ℝ))) ≤ 1 := Real.sin_le_one _
  have hs1_ge : 0 ≤ Real.sin (0.005 * Real.pi * (5 * (l : ℝ))) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hl : (l : ℝ) ≤ 19 := by
        have hlt : (l : ℕ) < 20 := l.isLt
        exact_mod_cast Nat.le_of_lt_succ hlt
      nlinarith [Real.pi_pos]
  have hs2 := abs_le.mp (Real.abs_sin_le_one (0.003 * Real.pi * (5 * (l : ℝ)) + 20))
  rw [libessSampleDemand]
  exact ⟨by linarith, by linarith⟩

private def libessChargeCap : Fin 6 → ℝ := fun i ↦ if i = 3 then 0 else libessUMax i

private lemma sum_libessChargeCap_eq : (∑ i : Fin 6, libessChargeCap i) = 520 := by
  simp only [Fin.sum_univ_six, libessChargeCap, libessUMax]
  norm_num

private lemma sum_libessUMax_eq : (∑ i : Fin 6, libessUMax i) = 605 := by
  simp only [Fin.sum_univ_six, libessUMax]
  norm_num

private lemma libessSixNode_step_bound (i : Fin 6) :
    libessSixNodeSpec.alpha i * (1.1 * libessUMax i) ≤ 0.004 := by
  fin_cases i <;>
    norm_num [BatteryNetworkSpec.alpha_def, libessSixNodeSpec, libessQMax, libessUMax]

/-- Non-vacuity witness for the actual benchmark specification `libessSixNodeSpec` with
sinusoidal demand `libessSampleDemand`: both the centralized and distributed MPC problems
admit explicit feasible points. -/
theorem libessSixNode_sampleDemand_feasible :
    ∃ ξ : NetworkVec 6 (batteryExtendedDim 6 20),
      libessSixNodeSpec.IsDistributedFeasible libessSixNodeGraph ξ := by
  let uC : Fin 6 → Fin 20 → ℝ := fun i l ↦
    if libessSampleDemand l < 0 then (-libessSampleDemand l / 520) * libessChargeCap i else 0
  let uD : Fin 6 → Fin 20 → ℝ := fun i l ↦
    if 0 ≤ libessSampleDemand l then -(libessSampleDemand l / 605) * libessUMax i else 0
  let s : Fin 6 → Fin 21 → ℝ := fun i ↦
    Fin.induction (libessSInit i) (fun l prev ↦
      prev + libessSixNodeSpec.alpha i * (0.9 * uC i l + 1.1 * uD i l))
  have huC_bounds : ∀ (i : Fin 6) (l : Fin 20),
      0 ≤ uC i l ∧ uC i l ≤ (libessSixNodeSpec.nodes i).uMax := by
    intro i l
    have humax : 0 < (libessSixNodeSpec.nodes i).uMax := (libessSixNodeSpec.nodes i).uMax_pos
    have humax_eq : (libessSixNodeSpec.nodes i).uMax = libessUMax i := rfl
    have hcap_le : libessChargeCap i ≤ libessUMax i := by
      dsimp only [libessChargeCap]
      split_ifs
      · linarith [humax_eq ▸ humax]
      · exact le_rfl
    have hcap_nonneg : 0 ≤ libessChargeCap i := by
      dsimp only [libessChargeCap]
      split_ifs
      · exact le_rfl
      · linarith [humax_eq ▸ humax]
    dsimp only [uC]
    split_ifs with hneg
    · have hlow := (libessSampleDemand_bounds l).1
      have hpos : 0 ≤ -libessSampleDemand l / 520 := by linarith
      have hle1 : -libessSampleDemand l / 520 ≤ 1 := by linarith
      rw [humax_eq]
      exact ⟨mul_nonneg hpos hcap_nonneg,
        (mul_le_of_le_one_left hcap_nonneg hle1).trans hcap_le⟩
    · exact ⟨le_rfl, humax.le⟩
  have huD_bounds : ∀ (i : Fin 6) (l : Fin 20),
      (libessSixNodeSpec.nodes i).uMin ≤ uD i l ∧ uD i l ≤ 0 := by
    intro i l
    have humin : (libessSixNodeSpec.nodes i).uMin < 0 := (libessSixNodeSpec.nodes i).uMin_neg
    have humin_eq : (libessSixNodeSpec.nodes i).uMin = -libessUMax i := rfl
    have humax_pos : 0 < libessUMax i := by
      rw [← show (libessSixNodeSpec.nodes i).uMax = libessUMax i from rfl]
      exact (libessSixNodeSpec.nodes i).uMax_pos
    dsimp only [uD]
    split_ifs with hnonneg
    · have hhigh := (libessSampleDemand_bounds l).2
      have hle1 : libessSampleDemand l / 605 ≤ 1 := by linarith
      have hnonneg' : 0 ≤ libessSampleDemand l / 605 := by linarith
      rw [humin_eq]
      refine ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    · exact ⟨humin.le, le_rfl⟩
  have hs_diff : ∀ (i : Fin 6) (k : Fin 21), |s i k - libessSInit i| ≤ (k : ℝ) * 0.004 := by
    intro i k
    induction k using Fin.inductionOn with
    | zero =>
      simp [s]
    | succ l ih =>
      have hstep : s i l.succ =
          s i l.castSucc + libessSixNodeSpec.alpha i * (0.9 * uC i l + 1.1 * uD i l) := by
        simp [s]
      have halpha : 0 < libessSixNodeSpec.alpha i := libessSixNodeSpec.alpha_pos i
      have hstep_abs : |libessSixNodeSpec.alpha i * (0.9 * uC i l + 1.1 * uD i l)| ≤ 0.004 := by
        have hc := huC_bounds i l
        have hd := huD_bounds i l
        have humax : (libessSixNodeSpec.nodes i).uMax = libessUMax i := rfl
        have humin : (libessSixNodeSpec.nodes i).uMin = -libessUMax i := rfl
        rw [humax] at hc
        rw [humin] at hd
        have hb := libessSixNode_step_bound i
        have hlow : -(1.1 * libessUMax i) ≤ 0.9 * uC i l + 1.1 * uD i l := by linarith
        have hhigh : 0.9 * uC i l + 1.1 * uD i l ≤ 1.1 * libessUMax i := by linarith
        have habs_u : |0.9 * uC i l + 1.1 * uD i l| ≤ 1.1 * libessUMax i :=
          abs_le.mpr ⟨hlow, hhigh⟩
        rw [abs_mul, abs_of_pos halpha]
        nlinarith
      rw [hstep, show s i l.castSucc + libessSixNodeSpec.alpha i * (0.9 * uC i l + 1.1 * uD i l) -
          libessSInit i = (s i l.castSucc - libessSInit i) +
          libessSixNodeSpec.alpha i * (0.9 * uC i l + 1.1 * uD i l) by ring]
      have htri := abs_add_le (s i l.castSucc - libessSInit i)
        (libessSixNodeSpec.alpha i * (0.9 * uC i l + 1.1 * uD i l))
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc] at ih ⊢
      linarith
  have hs3_le : ∀ (k : Fin 21), s 3 k ≤ libessSInit 3 := by
    intro k
    induction k using Fin.inductionOn with
    | zero => simp [s]
    | succ l ih =>
      have hstep : s 3 l.succ =
          s 3 l.castSucc + libessSixNodeSpec.alpha 3 * (0.9 * uC 3 l + 1.1 * uD 3 l) := by
        simp [s]
      have huC3 : uC 3 l = 0 := by simp [uC, libessChargeCap]
      have huD3 : uD 3 l ≤ 0 := (huD_bounds 3 l).2
      have halpha : 0 < libessSixNodeSpec.alpha 3 := libessSixNodeSpec.alpha_pos 3
      rw [hstep, huC3]
      nlinarith
  have hcen : libessSixNodeSpec.IsCentralizedFeasible s uC uD := by
    refine ⟨fun i ↦ by simp [s, libessSixNodeSpec], fun i l ↦ ?_, fun i k ↦ ?_,
      fun i l ↦ ⟨huC_bounds i l, huD_bounds i l⟩, fun l ↦ ?_⟩
    · simp [s, libessSixNodeSpec]
    · have hd := hs_diff i k
      have hk : (k : ℝ) ≤ 20 := by
        have hlt : (k : ℕ) < 21 := k.isLt
        exact_mod_cast Nat.le_of_lt_succ hlt
      rw [abs_le] at hd
      by_cases hi3 : i = 3
      · subst hi3
        have h3_up := hs3_le k
        dsimp only [libessSixNodeSpec]
        have hlow3 : libessSMin 3 + 1 ≤ libessSInit 3 := by
          norm_num [libessSMin, libessSInit]
        exact ⟨by linarith, h3_up⟩
      · have hmargin : (libessSixNodeSpec.nodes i).sMin + 1 ≤ libessSInit i ∧
            libessSInit i + 1 ≤ (libessSixNodeSpec.nodes i).sMax := by
          fin_cases i <;> first
            | exact absurd rfl hi3
            | norm_num [libessSixNodeSpec, libessSMin, libessSInit, libessSMax]
        exact ⟨by linarith, by linarith⟩
    · dsimp only [uC, uD, libessSixNodeSpec]
      by_cases hneg : libessSampleDemand l < 0
      · have hnot : ¬ (0 ≤ libessSampleDemand l) := not_le.mpr hneg
        simp only [hneg, ↓reduceIte, hnot, add_zero]
        rw [← Finset.mul_sum, sum_libessChargeCap_eq]
        ring
      · have hnonneg : 0 ≤ libessSampleDemand l := not_lt.mp hneg
        simp only [hneg, ↓reduceIte, hnonneg, zero_add]
        rw [← Finset.mul_sum, sum_libessUMax_eq]
        ring
  let traj : CentralizedBatteryTraj libessSixNodeSpec := ⟨s, uC, uD, hcen⟩
  let e := batteryDistributed_equiv_centralized libessSixNodeGraph libessSixNodeSpec
    libessSixNodeGraph_connected libessSixNodeGraph_edges_represented
  exact ⟨(e.symm traj).1, (e.symm traj).2⟩

private noncomputable def simpleFourExampleRhs : Fin 4 → AgentVec 2
  | 0 => WithLp.toLp 2 ![0, 3]
  | 1 => WithLp.toLp 2 ![-2.6, -1.5]
  | 2 => WithLp.toLp 2 ![-2.6, 1.5]
  | 3 => WithLp.toLp 2 ![-3, 0]

/-- Edge-agreement constraint data for the 4-agent benchmark. -/
noncomputable def simpleFourExampleEdgeData : EdgeAgreementData 4 2 where
  dim _ := 2
  mat _ := 1
  rhs := simpleFourExampleRhs
  gram_invertible _ := by simp

/-- Complete 4-agent numerical benchmark problem. -/
noncomputable def simpleFourExampleProblem : EdgeAgreementProblem 4 4 2 where
  graph := simpleFourNodeGraph
  edgeData := simpleFourExampleEdgeData
  localObj i v :=
    match i with
    | 0 => ‖v‖ ^ 2
    | 1 => ‖v - WithLp.toLp 2 ![2, 2]‖ ^ 2
    | 2 => ‖v + WithLp.toLp 2 ![3, 3]‖ ^ 2
    | 3 => Real.exp (v.ofLp 0) + Real.exp (v.ofLp 1)
  localSet _ :=
    {v : AgentVec 2 | v.ofLp 0 ∈ Set.Icc (-100 : ℝ) 100 ∧ v.ofLp 1 ∈ Set.Icc (-100 : ℝ) 100}

/-- Non-vacuity feasibility witness for `simpleFourExampleProblem`. -/
theorem simpleFourExampleProblem_feasible :
    ∃ x : NetworkVec 4 2, simpleFourExampleProblem.IsFeasible x := by
  let xs : Fin 4 → AgentVec 2
    | 0 => WithLp.toLp 2 ![0, 0]
    | 1 => WithLp.toLp 2 ![0, -3]
    | 2 => WithLp.toLp 2 ![2.6, -1.5]
    | 3 => WithLp.toLp 2 ![5.6, -1.5]
  refine ⟨assembleNetworkVec 4 2 xs, And.intro (fun i ↦ ?_) (fun e ↦ ?_)⟩
  · simp only [simpleFourExampleProblem, agentBlockCLM_assembleNetworkVec, Set.mem_ofPred_eq,
      Set.mem_Icc]
    fin_cases i <;> simp [xs] <;> constructor <;> norm_num
  · ext r
    simp only [simpleFourExampleProblem, simpleFourExampleEdgeData, simpleFourNodeGraph,
      simpleFourEdges, agentBlockCLM_assembleNetworkVec, Matrix.one_mulVec, simpleFourExampleRhs]
    fin_cases e <;> fin_cases r <;> simp [xs] <;> norm_num <;> rfl

end ConcreteNetworks

end Papers.arxiv_2409_00936
