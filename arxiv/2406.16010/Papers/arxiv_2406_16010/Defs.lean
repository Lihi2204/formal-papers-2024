module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Jingze Li, Mathieu Dahan,
   Benoit Montreuil, "Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
   Transportation", arXiv:2406.16010 (v1), https://arxiv.org/abs/2406.16010. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Combinatorics.Quiver.Path

/-!
# Definitions and Mixed-Integer Stochastic Program for Multi-Period Hub Capacity Planning

Core mathematical structures, objective functionals, feasibility predicates, scenario-reduction
metrics, and discrete decision-problem carriers under standard Lean axioms for
`arXiv:2406.16010v1` (*Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
Transportation* by Xiaoyue Liu, Jingze Li, Mathieu Dahan, and Benoit Montreuil):

1. **Directed relay networks (`RelayNetwork`)**: finite sets of origins, destinations, hubs,
   origin-destination pairs, and directed arcs; endpoint roles (`RelayNetwork.HasEndpointRoles`);
   outgoing/incoming arc sets (`RelayNetwork.outArcs`, `RelayNetwork.inArcs`) with disjointness
   and fiberwise sum identities; directed paths (`RelayNetwork.toQuiver`,
   `RelayNetwork.HasDirectedPath`); and single-leg / round-trip driving-hour compliance
   (`RelayNetwork.IsRelayCompliant`, `RelayNetwork.roundTrip_le_two_mul_of_isRelayCompliant`).
2. **Two-stage multi-period stochastic program (`HubCapacityProgram`, `PeriodRecourse`,
   `RecoursePlan`)**: season-indexed periods and scenarios, hub transition/operating costs, hourly
   flow unit cost, extra-capacity penalties, modular capacities, period duration, and scenario
   probability weights (`HubCapacityProgram.HasSeasonProbWeights`).
3. **Objective function and constraints**: first-stage hub cost (`firstStageHubCost`), recourse
   costs (`periodTransportCost`, `periodExtraCapCost`, `periodRecourseCost`,
   `expectedSecondStageCost`, `totalObjective`), verbatim printed flow equations
   (`IsOriginOutflowEq`, `IsDestInflowEq`, `IsHubFlowBalanced`, `IsLiteralFlowConserved`) and full
   node-balance multicommodity flow conservation (`netNodeFlow`, `nodeSupply`,
   `IsProperFlowConserved`), hub capacity constraints (`contractedHubCap`, `hubInflowVolume`,
   `hubOutflowVolume`, `IsHubCapSatisfied`), first-stage schedule constraints (`IsBinaryVal`,
   `IsInitialCapEmpty`, `IsSingleStrategyPerSeason`, `IsConsecutiveCapTransition`,
   `IsFirstStageLPFeasible`, `IsFirstStageFeasible`, `IsStaticFirstStage`), and two-stage MSHCRP
   feasibility (`IsPeriodRecourseNonneg`, `IsPeriodLiteralFeasible`, `IsPeriodProperFeasible`,
   `IsLiteralMSHCRPFeasible`, `IsMSHCRPFeasible`, `IsMSHCRPLPFeasible`, `IsStaticMSHCRPFeasible`).
4. **Uncertainty, fast forward selection, and performance metrics**: weekly arrival rate
   (`weeklyArrivalRate`), hub disruptions (`IsIncidentToDisruptedHub`, `disruptedTravelTime`),
   Kantorovich scenario reduction and FFS (`kantorovichReductionDist`, `IsNearestScenarioMap`,
   `redistributedWeights`, `assignmentCoupling`, `ffsCandidateCost`), and performance metrics
   (`totalContractedCap`, `seasonActiveHubs`, `expectedTotalExtraCap`, `extraCapUsageRatio`).
5. **Discrete decision carrier (`MSHCRPDecisionInstance`)**: purely discrete finite encoding with
   embedding `MSHCRPDecisionInstance.toProgram`, verified probability weights
   (`MSHCRPDecisionInstance.hasSeasonProbWeights_toProgram`), and decision languages
   `mshcrpDecisionLanguage` and `literalMSHCRPDecisionLanguage`.

## Main declarations

- **Relay network**: `RelayNetwork`, `RelayNetwork.HasEndpointRoles`, `RelayNetwork.outArcs`,
  `RelayNetwork.sum_outArcs_eq_sum_arcs`, `RelayNetwork.inArcs`,
  `RelayNetwork.sum_inArcs_eq_sum_arcs`, `RelayNetwork.toQuiver`, `RelayNetwork.HasDirectedPath`,
  `RelayNetwork.hasDirectedPath_refl`, `RelayNetwork.hasDirectedPath_single_of_mem_arcs`,
  `RelayNetwork.HasDirectedPath.trans`, `RelayNetwork.IsRelayCompliant`,
  `RelayNetwork.roundTrip_le_two_mul_of_isRelayCompliant`.
- **Two-stage program & recourse**: `HubCapacityProgram`, `PeriodRecourse`, `RecoursePlan`,
  `RecoursePlan.atPeriod`, `HubCapacityProgram.HasSeasonProbWeights`.
- **Objective & constraints**: `firstStageHubCost`, `periodTransportCost`, `periodExtraCapCost`,
  `periodRecourseCost`, `expectedSecondStageCost`, `totalObjective`, `IsOriginOutflowEq`,
  `IsDestInflowEq`, `IsHubFlowBalanced`, `IsLiteralFlowConserved`, `netNodeFlow`, `nodeSupply`,
  `IsProperFlowConserved`, `contractedHubCap`, `hubInflowVolume`, `hubOutflowVolume`,
  `IsHubCapSatisfied`, `IsBinaryVal`, `IsInitialCapEmpty`, `IsSingleStrategyPerSeason`,
  `IsConsecutiveCapTransition`, `IsFirstStageLPFeasible`, `IsFirstStageFeasible`,
  `IsStaticFirstStage`, `IsPeriodRecourseNonneg`, `IsPeriodLiteralFeasible`,
  `IsPeriodProperFeasible`, `IsLiteralMSHCRPFeasible`, `IsMSHCRPFeasible`,
  `IsMSHCRPLPFeasible`, `IsStaticMSHCRPFeasible`.
- **Uncertainty, FFS & metrics**: `weeklyArrivalRate`, `IsIncidentToDisruptedHub`,
  `disruptedTravelTime`, `kantorovichReductionDist`, `IsNearestScenarioMap`,
  `redistributedWeights`, `assignmentCoupling`, `ffsCandidateCost`, `totalContractedCap`,
  `seasonActiveHubs`, `expectedTotalExtraCap`, `extraCapUsageRatio`.
- **Decision problem**: `MSHCRPDecisionInstance`, `MSHCRPDecisionInstance.probNum`,
  `MSHCRPDecisionInstance.probDenom`, `MSHCRPDecisionInstance.probDenom_pos`,
  `MSHCRPDecisionInstance.toProgram`, `MSHCRPDecisionInstance.hasSeasonProbWeights_toProgram`,
  `mshcrpDecisionLanguage`, `literalMSHCRPDecisionLanguage`.

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
`\label{Sec:pd}`, `\label{Sec:model}`, `\label{tab:notations}`, `\label{eq:1}`--`\label{eq:9}`,
`\label{Sec:er}`, and `\label{tab:results}`.

Equations `\label{eq:2}`--`\label{eq:4}` in `arXiv:2406.16010v1` state origin outflow, destination
inflow, and hub flow balance for `h ∈ H` without constraining inflow at `o`, outflow at `d`, or
balance at non-hub intermediate vertices. Both the verbatim predicate (`IsLiteralFlowConserved`)
and full node-balance conservation (`IsProperFlowConserved`) are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2406_16010

/-! ### 1. Directed relay network -/

/-- Finite directed relay transportation network on vertex type `V`, recording origin nodes,
destination nodes, logistic hub facilities, origin-destination demand pairs, and directed arcs. -/
@[ext] structure RelayNetwork (V : Type*) where
  /-- Finite set of shipment origin nodes. -/
  origins : Finset V
  /-- Finite set of shipment destination nodes. -/
  destinations : Finset V
  /-- Finite set of logistic hub nodes. -/
  hubs : Finset V
  /-- Finite set of origin-destination demand pairs. -/
  odPairs : Finset (V × V)
  /-- Finite set of directed transportation arcs. -/
  arcs : Finset (V × V)

namespace RelayNetwork

section Basic

variable {V : Type*}

/-- Every demand pair `(o, d)` in `net.odPairs` has `o ∈ net.origins` and `d ∈ net.destinations`. -/
def HasEndpointRoles (net : RelayNetwork V) : Prop :=
  ∀ p ∈ net.odPairs, p.1 ∈ net.origins ∧ p.2 ∈ net.destinations
lemma hasEndpointRoles_def (net : RelayNetwork V) :
    net.HasEndpointRoles = ∀ p ∈ net.odPairs, p.1 ∈ net.origins ∧ p.2 ∈ net.destinations := rfl
@[simp, grind =] lemma hasEndpointRoles_iff {net : RelayNetwork V} :
    net.HasEndpointRoles ↔ ∀ p ∈ net.odPairs, p.1 ∈ net.origins ∧ p.2 ∈ net.destinations := Iff.rfl

/-- Origin membership for the first component of a demand pair under `HasEndpointRoles`. -/
theorem HasEndpointRoles.fst_mem_origins {net : RelayNetwork V} (h : net.HasEndpointRoles)
    {p : V × V} (hp : p ∈ net.odPairs) : p.1 ∈ net.origins := (h p hp).1

/-- Destination membership for the second component of a demand pair under `HasEndpointRoles`. -/
theorem HasEndpointRoles.snd_mem_destinations {net : RelayNetwork V} (h : net.HasEndpointRoles)
    {p : V × V} (hp : p ∈ net.odPairs) : p.2 ∈ net.destinations := (h p hp).2

/-- Quiver structure associated with a relay network `net`, whose arrows from `u` to `v` witness
membership `(u, v) ∈ net.arcs` lifted to `Type`. -/
@[instance_reducible] def toQuiver (net : RelayNetwork V) : Quiver V where
  Hom u v := PLift ((u, v) ∈ net.arcs)
lemma toQuiver_hom_def (net : RelayNetwork V) (u v : V) :
    @Quiver.Hom V net.toQuiver u v = PLift ((u, v) ∈ net.arcs) := rfl

/-- Existence of a directed path from `u` to `v` along arcs of `net`, modeled via `Quiver.Path` on
`net.toQuiver`. -/
def HasDirectedPath (net : RelayNetwork V) (u v : V) : Prop :=
  @Nonempty (@Quiver.Path V net.toQuiver u v)
lemma hasDirectedPath_def (net : RelayNetwork V) (u v : V) :
    net.HasDirectedPath u v = @Nonempty (@Quiver.Path V net.toQuiver u v) := rfl
@[simp, grind =] lemma hasDirectedPath_iff {net : RelayNetwork V} {u v : V} :
    net.HasDirectedPath u v ↔ @Nonempty (@Quiver.Path V net.toQuiver u v) := Iff.rfl

/-- Reflexivity of directed reachability via the empty path at `u`. -/
theorem hasDirectedPath_refl (net : RelayNetwork V) (u : V) : net.HasDirectedPath u u :=
  ⟨@Quiver.Path.nil V net.toQuiver u⟩

/-- Any single arc `(u, v) ∈ net.arcs` induces a directed path of length one from `u` to `v`. -/
theorem hasDirectedPath_single_of_mem_arcs {net : RelayNetwork V} {u v : V}
    (ha : (u, v) ∈ net.arcs) : net.HasDirectedPath u v :=
  ⟨@Quiver.Hom.toPath V net.toQuiver u v (PLift.up ha)⟩

/-- Transitivity of directed reachability in `net` by path concatenation. -/
theorem HasDirectedPath.trans {net : RelayNetwork V} {u v w : V}
    (huv : net.HasDirectedPath u v) (hvw : net.HasDirectedPath v w) :
    net.HasDirectedPath u w := by
  rcases huv with ⟨p⟩
  rcases hvw with ⟨q⟩
  exact ⟨@Quiver.Path.comp V net.toQuiver u v w p q⟩

/-- Stepwise characterization of `HasDirectedPath` at the terminal vertex. -/
theorem hasDirectedPath_iff_eq_or_exists_arc {net : RelayNetwork V} {u v : V} :
    net.HasDirectedPath u v ↔ u = v ∨ ∃ w : V, net.HasDirectedPath u w ∧ (w, v) ∈ net.arcs := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons p' e => exact Or.inr ⟨_, ⟨p'⟩, e.down⟩
  · rintro (rfl | ⟨w, hw, ha⟩)
    · exact net.hasDirectedPath_refl u
    · exact hw.trans (hasDirectedPath_single_of_mem_arcs ha)

/-- Relay single-leg driving-hour compliance: every arc in `net.arcs` has strictly positive base
travel time bounded above by `maxLegHours`. -/
def IsRelayCompliant (net : RelayNetwork V) (maxLegHours : ℝ) (baseTime : V × V → ℝ) : Prop :=
  ∀ a ∈ net.arcs, 0 < baseTime a ∧ baseTime a ≤ maxLegHours
lemma isRelayCompliant_def (net : RelayNetwork V) (maxLegHours : ℝ) (baseTime : V × V → ℝ) :
    net.IsRelayCompliant maxLegHours baseTime =
      (∀ a ∈ net.arcs, 0 < baseTime a ∧ baseTime a ≤ maxLegHours) := rfl
@[simp, grind =]
lemma isRelayCompliant_iff {net : RelayNetwork V} {maxLegHours : ℝ} {baseTime : V × V → ℝ} :
    net.IsRelayCompliant maxLegHours baseTime ↔
      ∀ a ∈ net.arcs, 0 < baseTime a ∧ baseTime a ≤ maxLegHours := Iff.rfl

/-- Strict positivity of base travel time on every arc under `IsRelayCompliant`. -/
theorem IsRelayCompliant.baseTime_pos {net : RelayNetwork V} {maxLegHours : ℝ}
    {baseTime : V × V → ℝ} (h : net.IsRelayCompliant maxLegHours baseTime) {a : V × V}
    (ha : a ∈ net.arcs) : 0 < baseTime a := (h a ha).1

/-- Single-leg upper bound on base travel time under `IsRelayCompliant`. -/
theorem IsRelayCompliant.baseTime_le {net : RelayNetwork V} {maxLegHours : ℝ}
    {baseTime : V × V → ℝ} (h : net.IsRelayCompliant maxLegHours baseTime) {a : V × V}
    (ha : a ∈ net.arcs) : baseTime a ≤ maxLegHours := (h a ha).2

/-- Under `IsRelayCompliant`, a round trip traversing arc `a ∈ net.arcs` twice takes at most
`2 * maxLegHours` hours. -/
theorem roundTrip_le_two_mul_of_isRelayCompliant {net : RelayNetwork V} {maxLegHours : ℝ}
    {baseTime : V × V → ℝ} (h : net.IsRelayCompliant maxLegHours baseTime) {a : V × V}
    (ha : a ∈ net.arcs) : 2 * baseTime a ≤ 2 * maxLegHours := by
  linarith [(h a ha).2]

end Basic

section Incidence

variable {V : Type*} [DecidableEq V]

/-- Outgoing arcs `δ⁺(i)` exiting vertex `i` in `net`. -/
def outArcs (net : RelayNetwork V) (i : V) : Finset (V × V) := net.arcs.filter (fun a ↦ a.1 = i)
lemma outArcs_def (net : RelayNetwork V) (i : V) :
    net.outArcs i = net.arcs.filter (fun a ↦ a.1 = i) := rfl
@[simp, grind =] lemma mem_outArcs_iff {net : RelayNetwork V} {i : V} {a : V × V} :
    a ∈ net.outArcs i ↔ a ∈ net.arcs ∧ a.1 = i := Finset.mem_filter

/-- Every outgoing arc from `i` belongs to `net.arcs`. -/
theorem outArcs_subset_arcs (net : RelayNetwork V) (i : V) : net.outArcs i ⊆ net.arcs :=
  Finset.filter_subset _ _

/-- Outgoing arc sets of distinct vertices are disjoint. -/
theorem disjoint_outArcs {net : RelayNetwork V} {i j : V} (hij : i ≠ j) :
    Disjoint (net.outArcs i) (net.outArcs j) := by
  rw [Finset.disjoint_left]
  intro a hai haj
  exact hij ((mem_outArcs_iff.mp hai).2.symm.trans (mem_outArcs_iff.mp haj).2)

/-- Pairwise disjointness of `net.outArcs` across any vertex set `S`. -/
theorem pairwiseDisjoint_outArcs (net : RelayNetwork V) (S : Set V) :
    S.PairwiseDisjoint net.outArcs := fun _ _ _ _ hij ↦ net.disjoint_outArcs hij

/-- Incoming arcs `δ⁻(i)` entering vertex `i` in `net`. -/
def inArcs (net : RelayNetwork V) (i : V) : Finset (V × V) := net.arcs.filter (fun a ↦ a.2 = i)
lemma inArcs_def (net : RelayNetwork V) (i : V) :
    net.inArcs i = net.arcs.filter (fun a ↦ a.2 = i) := rfl
@[simp, grind =] lemma mem_inArcs_iff {net : RelayNetwork V} {i : V} {a : V × V} :
    a ∈ net.inArcs i ↔ a ∈ net.arcs ∧ a.2 = i := Finset.mem_filter

/-- Every incoming arc into `i` belongs to `net.arcs`. -/
theorem inArcs_subset_arcs (net : RelayNetwork V) (i : V) : net.inArcs i ⊆ net.arcs :=
  Finset.filter_subset _ _

/-- Incoming arc sets of distinct vertices are disjoint. -/
theorem disjoint_inArcs {net : RelayNetwork V} {i j : V} (hij : i ≠ j) :
    Disjoint (net.inArcs i) (net.inArcs j) := by
  rw [Finset.disjoint_left]
  intro a hai haj
  exact hij ((mem_inArcs_iff.mp hai).2.symm.trans (mem_inArcs_iff.mp haj).2)

/-- Pairwise disjointness of `net.inArcs` across any vertex set `S`. -/
theorem pairwiseDisjoint_inArcs (net : RelayNetwork V) (S : Set V) :
    S.PairwiseDisjoint net.inArcs := fun _ _ _ _ hij ↦ net.disjoint_inArcs hij

end Incidence

section FiberwiseSums

variable {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]

/-- Summing an arc weight over outgoing arcs `net.outArcs i` across all `i : V` recovers the sum
over `net.arcs`. -/
theorem sum_outArcs_eq_sum_arcs (net : RelayNetwork V) (f : V × V → M) :
    ∑ i : V, ∑ a ∈ net.outArcs i, f a = ∑ a ∈ net.arcs, f a :=
  Finset.sum_fiberwise net.arcs Prod.fst f

/-- Summing an arc weight over incoming arcs `net.inArcs i` across all `i : V` recovers the sum
over `net.arcs`. -/
theorem sum_inArcs_eq_sum_arcs (net : RelayNetwork V) (f : V × V → M) :
    ∑ i : V, ∑ a ∈ net.inArcs i, f a = ∑ a ∈ net.arcs, f a :=
  Finset.sum_fiberwise net.arcs Prod.snd f

end FiberwiseSums

end RelayNetwork

/-! ### 2. Two-stage multi-period stochastic hub capacity-routing program -/

/-- Problem parameters for the multi-period stochastic logistic hub capacity planning and relay
routing problem over node type `V`, `K + 1` planning seasons, `L + 1` modular hub capacity levels,
season-indexed operational period types `Period`, and season-indexed scenario types `Scenario`. -/
@[ext] structure HubCapacityProgram (V : Type*) (K L : ℕ)
    (Period Scenario : Fin (K + 1) → Type*) where
  /-- Underlying directed relay network. -/
  net : RelayNetwork V
  /-- Shipment demand `demand t φ ω o d` from `o` to `d` in period `φ` under scenario `ω`. -/
  demand : ∀ (t : Fin (K + 1)), Period t → Scenario t → V → V → ℝ
  /-- Arc travel time `travelTime t φ ω a` on arc `a` in period `φ` under scenario `ω`. -/
  travelTime : ∀ (t : Fin (K + 1)), Period t → Scenario t → (V × V) → ℝ
  /-- Hub cost `hubCost h l₁ l₂` to transition hub `h` from `l₁` to `l₂` and operate at `l₂`. -/
  hubCost : V → Fin (L + 1) → Fin (L + 1) → ℝ
  /-- Transportation cost per unit of freight flow per hour of travel time. -/
  flowUnitCost : ℝ
  /-- Unit penalty cost `extraCapPenalty h` for extra capacity usage at hub `h`. -/
  extraCapPenalty : V → ℝ
  /-- Daily throughput capacity `hubCap h l` of hub `h` at modular capacity level `l`. -/
  hubCap : V → Fin (L + 1) → ℝ
  /-- Number of operational days per operational period. -/
  periodDays : ℝ
  /-- Scenario probability weight `prob t ω` in planning season `t`. -/
  prob : ∀ (t : Fin (K + 1)), Scenario t → ℝ

/-- Single-period second-stage recourse decisions consisting of multicommodity arc flows and
hub-level extra capacity usage. -/
@[ext] structure PeriodRecourse (V : Type*) where
  /-- Freight volume `flow o d a` routed from origin `o` to destination `d` along arc `a`. -/
  flow : V → V → (V × V) → ℝ
  /-- Extra daily throughput capacity `extraCap h` used at hub `h`. -/
  extraCap : V → ℝ

/-- Full second-stage recourse plan across all planning seasons `t`, operational periods `φ`, and
scenarios `ω`. -/
@[ext] structure RecoursePlan (V : Type*) (K : ℕ) (Period Scenario : Fin (K + 1) → Type*) where
  /-- Multicommodity freight volume `flow t φ ω o d a` in season `t`, period `φ`, scenario `ω`. -/
  flow : ∀ (t : Fin (K + 1)), Period t → Scenario t → V → V → (V × V) → ℝ
  /-- Extra daily hub capacity `extraCap t φ ω h` in season `t`, period `φ`, scenario `ω`. -/
  extraCap : ∀ (t : Fin (K + 1)), Period t → Scenario t → V → ℝ

section RecourseProjections

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Projection of a `RecoursePlan` to the `PeriodRecourse` at season `t`, period `φ`, scenario
`ω`. -/
def RecoursePlan.atPeriod (rec : RecoursePlan V K Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) : PeriodRecourse V :=
  ⟨rec.flow t φ ω, rec.extraCap t φ ω⟩
lemma RecoursePlan.atPeriod_def (rec : RecoursePlan V K Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) :
    rec.atPeriod t φ ω = ⟨rec.flow t φ ω, rec.extraCap t φ ω⟩ := rfl
@[simp, grind =] lemma RecoursePlan.atPeriod_flow (rec : RecoursePlan V K Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) :
    (rec.atPeriod t φ ω).flow = rec.flow t φ ω := rfl
@[simp, grind =] lemma RecoursePlan.atPeriod_extraCap (rec : RecoursePlan V K Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) :
    (rec.atPeriod t φ ω).extraCap = rec.extraCap t φ ω := rfl

/-- Two recourse plans coincide whenever their `atPeriod` projections agree everywhere. -/
theorem RecoursePlan.ext_atPeriod {rec₁ rec₂ : RecoursePlan V K Period Scenario}
    (h : ∀ t φ ω, rec₁.atPeriod t φ ω = rec₂.atPeriod t φ ω) : rec₁ = rec₂ := by
  ext t φ ω o d a
  · exact congr_fun (congr_fun (congr_fun (congr_arg PeriodRecourse.flow (h t φ ω)) o) d) a
  · exact congr_fun (congr_arg PeriodRecourse.extraCap (h t φ ω)) o

/-- Every planning season `t` carries valid probability weights `Optimization.IsProbWeights` on
`Scenario t`. -/
def HubCapacityProgram.HasSeasonProbWeights [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) : Prop :=
  ∀ t : Fin (K + 1), Optimization.IsProbWeights (P.prob t)
lemma HubCapacityProgram.hasSeasonProbWeights_def [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) :
    P.HasSeasonProbWeights = ∀ t : Fin (K + 1), Optimization.IsProbWeights (P.prob t) := rfl
@[simp, grind =] lemma HubCapacityProgram.hasSeasonProbWeights_iff [∀ t, Fintype (Scenario t)]
    {P : HubCapacityProgram V K L Period Scenario} :
    P.HasSeasonProbWeights ↔ ∀ t : Fin (K + 1), Optimization.IsProbWeights (P.prob t) := Iff.rfl

/-- Nonnegativity of scenario weights `P.prob t ω` under `HasSeasonProbWeights`. -/
theorem HubCapacityProgram.HasSeasonProbWeights.prob_nonneg [∀ t, Fintype (Scenario t)]
    {P : HubCapacityProgram V K L Period Scenario} (hP : P.HasSeasonProbWeights)
    (t : Fin (K + 1)) (ω : Scenario t) : 0 ≤ P.prob t ω := (hP t).nonneg ω

/-- Unit-mass normalization `∑ ω, P.prob t ω = 1` in each season under `HasSeasonProbWeights`. -/
theorem HubCapacityProgram.HasSeasonProbWeights.sum_prob_eq_one [∀ t, Fintype (Scenario t)]
    {P : HubCapacityProgram V K L Period Scenario} (hP : P.HasSeasonProbWeights)
    (t : Fin (K + 1)) : ∑ ω : Scenario t, P.prob t ω = 1 := (hP t).sum_eq_one

end RecourseProjections

/-! ### 3. Objective function and flow, capacity, and schedule constraints -/

section ObjectiveFunctions

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Deterministic first-stage hub capacity transition and operating cost across all seasons and
hubs. -/
def firstStageHubCost (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : ℝ :=
  ∑ t : Fin (K + 1), ∑ h ∈ P.net.hubs, ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1),
    P.hubCost h l₁ l₂ * X h l₁ l₂ t
lemma firstStageHubCost_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    firstStageHubCost P X = ∑ t : Fin (K + 1), ∑ h ∈ P.net.hubs,
      ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), P.hubCost h l₁ l₂ * X h l₁ l₂ t := rfl
@[simp, grind =] lemma firstStageHubCost_apply (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    firstStageHubCost P X = ∑ t : Fin (K + 1), ∑ h ∈ P.net.hubs,
      ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), P.hubCost h l₁ l₂ * X h l₁ l₂ t := rfl

/-- Freight transportation cost during season `t`, period `φ`, and scenario `ω` for flow `F`. -/
def periodTransportCost (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (F : V → V → (V × V) → ℝ) : ℝ :=
  ∑ a ∈ P.net.arcs, ∑ p ∈ P.net.odPairs, P.flowUnitCost * P.travelTime t φ ω a * F p.1 p.2 a
lemma periodTransportCost_def (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (F : V → V → (V × V) → ℝ) :
    periodTransportCost P t φ ω F = ∑ a ∈ P.net.arcs, ∑ p ∈ P.net.odPairs,
      P.flowUnitCost * P.travelTime t φ ω a * F p.1 p.2 a := rfl
@[simp, grind =] lemma periodTransportCost_apply (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (F : V → V → (V × V) → ℝ) :
    periodTransportCost P t φ ω F = ∑ a ∈ P.net.arcs, ∑ p ∈ P.net.odPairs,
      P.flowUnitCost * P.travelTime t φ ω a * F p.1 p.2 a := rfl

/-- Extra hub capacity penalty cost for single-period extra capacity vector `E`. -/
def periodExtraCapCost (P : HubCapacityProgram V K L Period Scenario) (E : V → ℝ) : ℝ :=
  ∑ h ∈ P.net.hubs, P.extraCapPenalty h * E h
lemma periodExtraCapCost_def (P : HubCapacityProgram V K L Period Scenario) (E : V → ℝ) :
    periodExtraCapCost P E = ∑ h ∈ P.net.hubs, P.extraCapPenalty h * E h := rfl
@[simp, grind =]
lemma periodExtraCapCost_apply (P : HubCapacityProgram V K L Period Scenario) (E : V → ℝ) :
    periodExtraCapCost P E = ∑ h ∈ P.net.hubs, P.extraCapPenalty h * E h := rfl

/-- Combined single-period second-stage recourse cost in season `t`, period `φ`, scenario `ω`. -/
def periodRecourseCost (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (r : PeriodRecourse V) : ℝ :=
  periodTransportCost P t φ ω r.flow + periodExtraCapCost P r.extraCap
lemma periodRecourseCost_def (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (r : PeriodRecourse V) :
    periodRecourseCost P t φ ω r =
      periodTransportCost P t φ ω r.flow + periodExtraCapCost P r.extraCap := rfl
@[simp, grind =] lemma periodRecourseCost_apply (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (r : PeriodRecourse V) :
    periodRecourseCost P t φ ω r =
      periodTransportCost P t φ ω r.flow + periodExtraCapCost P r.extraCap := rfl

/-- Expected second-stage recourse cost across all planning seasons, scenarios, and periods. -/
def expectedSecondStageCost [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario)
    (rec : RecoursePlan V K Period Scenario) : ℝ :=
  ∑ t : Fin (K + 1), ∑ ω : Scenario t, ∑ φ : Period t,
    P.prob t ω * periodRecourseCost P t φ ω (rec.atPeriod t φ ω)
lemma expectedSecondStageCost_def [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (rec : RecoursePlan V K Period Scenario) :
    expectedSecondStageCost P rec = ∑ t : Fin (K + 1), ∑ ω : Scenario t, ∑ φ : Period t,
      P.prob t ω * periodRecourseCost P t φ ω (rec.atPeriod t φ ω) := rfl
@[simp, grind =]
lemma expectedSecondStageCost_apply [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (rec : RecoursePlan V K Period Scenario) :
    expectedSecondStageCost P rec = ∑ t : Fin (K + 1), ∑ ω : Scenario t, ∑ φ : Period t,
      P.prob t ω * periodRecourseCost P t φ ω (rec.atPeriod t φ ω) := rfl

/-- Bridge expressing `expectedSecondStageCost` as the season sum of
`Optimization.recourseObjective` evaluations. -/
theorem expectedSecondStageCost_eq_sum_recourseObjective
    [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (rec : RecoursePlan V K Period Scenario) :
    expectedSecondStageCost P rec =
      ∑ t : Fin (K + 1), Optimization.recourseObjective (P.prob t)
        (fun ω (r : RecoursePlan V K Period Scenario) ↦
          ∑ φ : Period t, periodRecourseCost P t φ ω (r.atPeriod t φ ω)) rec := by
  rw [expectedSecondStageCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Optimization.recourseObjective_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ (Finset.mul_sum _ _ _).symm

/-- Total two-stage objective value combining first-stage hub contract costs and expected
second-stage recourse costs. -/
def totalObjective [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) : ℝ :=
  firstStageHubCost P X + expectedSecondStageCost P rec
lemma totalObjective_def [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    totalObjective P X rec = firstStageHubCost P X + expectedSecondStageCost P rec := rfl
@[simp, grind =] lemma totalObjective_apply [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    totalObjective P X rec = firstStageHubCost P X + expectedSecondStageCost P rec := rfl

end ObjectiveFunctions

section FlowConservation

variable {V : Type*} [DecidableEq V]

/-- Origin outflow equation: for every `p = (o, d) ∈ net.odPairs`, total flow leaving `o` equals
demand `q o d`. -/
def IsOriginOutflowEq (net : RelayNetwork V) (q : V → V → ℝ) (F : V → V → (V × V) → ℝ) : Prop :=
  ∀ p ∈ net.odPairs, ∑ a ∈ net.outArcs p.1, F p.1 p.2 a = q p.1 p.2
lemma isOriginOutflowEq_def (net : RelayNetwork V) (q : V → V → ℝ) (F : V → V → (V × V) → ℝ) :
    IsOriginOutflowEq net q F =
      ∀ p ∈ net.odPairs, ∑ a ∈ net.outArcs p.1, F p.1 p.2 a = q p.1 p.2 := rfl
@[simp, grind =] lemma isOriginOutflowEq_iff {net : RelayNetwork V} {q : V → V → ℝ}
    {F : V → V → (V × V) → ℝ} :
    IsOriginOutflowEq net q F ↔
      ∀ p ∈ net.odPairs, ∑ a ∈ net.outArcs p.1, F p.1 p.2 a = q p.1 p.2 := Iff.rfl

/-- Destination inflow equation: for every `p = (o, d) ∈ net.odPairs`, total flow entering `d`
equals demand `q o d`. -/
def IsDestInflowEq (net : RelayNetwork V) (q : V → V → ℝ) (F : V → V → (V × V) → ℝ) : Prop :=
  ∀ p ∈ net.odPairs, ∑ a ∈ net.inArcs p.2, F p.1 p.2 a = q p.1 p.2
lemma isDestInflowEq_def (net : RelayNetwork V) (q : V → V → ℝ) (F : V → V → (V × V) → ℝ) :
    IsDestInflowEq net q F =
      ∀ p ∈ net.odPairs, ∑ a ∈ net.inArcs p.2, F p.1 p.2 a = q p.1 p.2 := rfl
@[simp, grind =] lemma isDestInflowEq_iff {net : RelayNetwork V} {q : V → V → ℝ}
    {F : V → V → (V × V) → ℝ} :
    IsDestInflowEq net q F ↔
      ∀ p ∈ net.odPairs, ∑ a ∈ net.inArcs p.2, F p.1 p.2 a = q p.1 p.2 := Iff.rfl

/-- Hub flow-balance equation: at every `h ∈ net.hubs` and `p ∈ net.odPairs`, outgoing commodity
flow equals incoming commodity flow. -/
def IsHubFlowBalanced (net : RelayNetwork V) (F : V → V → (V × V) → ℝ) : Prop :=
  ∀ h ∈ net.hubs, ∀ p ∈ net.odPairs,
    ∑ a ∈ net.outArcs h, F p.1 p.2 a = ∑ a ∈ net.inArcs h, F p.1 p.2 a
lemma isHubFlowBalanced_def (net : RelayNetwork V) (F : V → V → (V × V) → ℝ) :
    IsHubFlowBalanced net F = ∀ h ∈ net.hubs, ∀ p ∈ net.odPairs,
      ∑ a ∈ net.outArcs h, F p.1 p.2 a = ∑ a ∈ net.inArcs h, F p.1 p.2 a := rfl
@[simp, grind =] lemma isHubFlowBalanced_iff {net : RelayNetwork V} {F : V → V → (V × V) → ℝ} :
    IsHubFlowBalanced net F ↔ ∀ h ∈ net.hubs, ∀ p ∈ net.odPairs,
      ∑ a ∈ net.outArcs h, F p.1 p.2 a = ∑ a ∈ net.inArcs h, F p.1 p.2 a := Iff.rfl

/-- Verbatim printed flow-conservation system combining origin outflow, destination inflow, and
hub flow balance. -/
def IsLiteralFlowConserved (net : RelayNetwork V) (q : V → V → ℝ)
    (F : V → V → (V × V) → ℝ) : Prop :=
  IsOriginOutflowEq net q F ∧ IsDestInflowEq net q F ∧ IsHubFlowBalanced net F
lemma isLiteralFlowConserved_def (net : RelayNetwork V) (q : V → V → ℝ)
    (F : V → V → (V × V) → ℝ) :
    IsLiteralFlowConserved net q F =
      (IsOriginOutflowEq net q F ∧ IsDestInflowEq net q F ∧ IsHubFlowBalanced net F) := rfl
@[simp, grind =] lemma isLiteralFlowConserved_iff {net : RelayNetwork V} {q : V → V → ℝ}
    {F : V → V → (V × V) → ℝ} :
    IsLiteralFlowConserved net q F ↔
      IsOriginOutflowEq net q F ∧ IsDestInflowEq net q F ∧ IsHubFlowBalanced net F := Iff.rfl

/-- Net outgoing-minus-incoming arc flow of `f` at vertex `v` in `net`. -/
def netNodeFlow (net : RelayNetwork V) (f : V × V → ℝ) (v : V) : ℝ :=
  (∑ a ∈ net.outArcs v, f a) - (∑ a ∈ net.inArcs v, f a)
lemma netNodeFlow_def (net : RelayNetwork V) (f : V × V → ℝ) (v : V) :
    netNodeFlow net f v = (∑ a ∈ net.outArcs v, f a) - (∑ a ∈ net.inArcs v, f a) := rfl
@[simp, grind =] lemma netNodeFlow_apply (net : RelayNetwork V) (f : V × V → ℝ) (v : V) :
    netNodeFlow net f v = (∑ a ∈ net.outArcs v, f a) - (∑ a ∈ net.inArcs v, f a) := rfl

/-- Signed net supply at vertex `v` for volume `qVal` shipped from `o` to `d`: `+qVal` at `o`
(for `o ≠ d`), `-qVal` at `d` (for `o ≠ d`), and `0` elsewhere. -/
def nodeSupply (qVal : ℝ) (o d v : V) : ℝ :=
  (if v = o then qVal else 0) - (if v = d then qVal else 0)
lemma nodeSupply_def (qVal : ℝ) (o d v : V) :
    nodeSupply qVal o d v = (if v = o then qVal else 0) - (if v = d then qVal else 0) := rfl
@[simp, grind =] lemma nodeSupply_apply (qVal : ℝ) (o d v : V) :
    nodeSupply qVal o d v = (if v = o then qVal else 0) - (if v = d then qVal else 0) := rfl

/-- When origin and destination coincide (`o = d`), net supply vanishes at every vertex. -/
theorem nodeSupply_self_od (qVal : ℝ) (o v : V) : nodeSupply qVal o o v = 0 := by
  rw [nodeSupply_def, sub_self]

/-- At distinct endpoints `o ≠ d`, net supply at `o` equals `qVal`. -/
theorem nodeSupply_origin_of_ne {o d : V} (hod : o ≠ d) (qVal : ℝ) :
    nodeSupply qVal o d o = qVal := by simp [hod]

/-- At distinct endpoints `o ≠ d`, net supply at `d` equals `-qVal`. -/
theorem nodeSupply_dest_of_ne {o d : V} (hod : o ≠ d) (qVal : ℝ) :
    nodeSupply qVal o d d = -qVal := by simp [hod.symm]

/-- At any intermediate vertex `v ≠ o` and `v ≠ d`, net supply equals `0`. -/
theorem nodeSupply_of_ne {o d v : V} (hvo : v ≠ o) (hvd : v ≠ d) (qVal : ℝ) :
    nodeSupply qVal o d v = 0 := by simp [hvo, hvd]

/-- Full node-balance multicommodity flow conservation across all vertices `v : V`. -/
def IsProperFlowConserved (net : RelayNetwork V) (q : V → V → ℝ)
    (F : V → V → (V × V) → ℝ) : Prop :=
  ∀ p ∈ net.odPairs, ∀ v : V, netNodeFlow net (F p.1 p.2) v = nodeSupply (q p.1 p.2) p.1 p.2 v
lemma isProperFlowConserved_def (net : RelayNetwork V) (q : V → V → ℝ)
    (F : V → V → (V × V) → ℝ) :
    IsProperFlowConserved net q F = ∀ p ∈ net.odPairs, ∀ v : V,
      netNodeFlow net (F p.1 p.2) v = nodeSupply (q p.1 p.2) p.1 p.2 v := rfl
@[simp, grind =] lemma isProperFlowConserved_iff {net : RelayNetwork V} {q : V → V → ℝ}
    {F : V → V → (V × V) → ℝ} :
    IsProperFlowConserved net q F ↔ ∀ p ∈ net.odPairs, ∀ v : V,
      netNodeFlow net (F p.1 p.2) v = nodeSupply (q p.1 p.2) p.1 p.2 v := Iff.rfl

end FlowConservation

section FlowBalanceSums

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total net node flow summed over all vertices of a finite relay network vanishes identically. -/
theorem sum_netNodeFlow_eq_zero (net : RelayNetwork V) (f : V × V → ℝ) :
    ∑ v : V, netNodeFlow net f v = 0 := by
  simp only [netNodeFlow_apply, Finset.sum_sub_distrib, net.sum_outArcs_eq_sum_arcs,
    net.sum_inArcs_eq_sum_arcs, sub_self]

/-- Total signed supply summed over all vertices vanishes identically. -/
theorem sum_nodeSupply_eq_zero (qVal : ℝ) (o d : V) :
    ∑ v : V, nodeSupply qVal o d v = 0 := by
  simp [Finset.sum_sub_distrib]

end FlowBalanceSums

section HubCapacityConstraints

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Contracted daily throughput capacity at hub `h` in season `t` under first-stage plan `X`. -/
def contractedHubCap (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) (h : V) (t : Fin (K + 1)) : ℝ :=
  ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), P.hubCap h l₂ * X h l₁ l₂ t
lemma contractedHubCap_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) (h : V) (t : Fin (K + 1)) :
    contractedHubCap P X h t =
      ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), P.hubCap h l₂ * X h l₁ l₂ t := rfl
@[simp, grind =] lemma contractedHubCap_apply (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) (h : V) (t : Fin (K + 1)) :
    contractedHubCap P X h t =
      ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), P.hubCap h l₂ * X h l₁ l₂ t := rfl

section DecidableNode

variable [DecidableEq V]

/-- Total freight inflow volume entering hub `h` across all demand pairs in `net.odPairs`. -/
def hubInflowVolume (net : RelayNetwork V) (F : V → V → (V × V) → ℝ) (h : V) : ℝ :=
  ∑ p ∈ net.odPairs, ∑ a ∈ net.inArcs h, F p.1 p.2 a
lemma hubInflowVolume_def (net : RelayNetwork V) (F : V → V → (V × V) → ℝ) (h : V) :
    hubInflowVolume net F h = ∑ p ∈ net.odPairs, ∑ a ∈ net.inArcs h, F p.1 p.2 a := rfl
@[simp, grind =] lemma hubInflowVolume_apply (net : RelayNetwork V) (F : V → V → (V × V) → ℝ)
    (h : V) : hubInflowVolume net F h = ∑ p ∈ net.odPairs, ∑ a ∈ net.inArcs h, F p.1 p.2 a := rfl

/-- Total freight outflow volume leaving hub `h` across all demand pairs in `net.odPairs`. -/
def hubOutflowVolume (net : RelayNetwork V) (F : V → V → (V × V) → ℝ) (h : V) : ℝ :=
  ∑ p ∈ net.odPairs, ∑ a ∈ net.outArcs h, F p.1 p.2 a
lemma hubOutflowVolume_def (net : RelayNetwork V) (F : V → V → (V × V) → ℝ) (h : V) :
    hubOutflowVolume net F h = ∑ p ∈ net.odPairs, ∑ a ∈ net.outArcs h, F p.1 p.2 a := rfl
@[simp, grind =] lemma hubOutflowVolume_apply (net : RelayNetwork V) (F : V → V → (V × V) → ℝ)
    (h : V) : hubOutflowVolume net F h = ∑ p ∈ net.odPairs, ∑ a ∈ net.outArcs h, F p.1 p.2 a := rfl

/-- Under `IsHubFlowBalanced`, aggregate outflow and inflow volumes coincide at every `h ∈ hubs`. -/
theorem hubOutflowVolume_eq_hubInflowVolume_of_isHubFlowBalanced {net : RelayNetwork V}
    {F : V → V → (V × V) → ℝ} (hBal : IsHubFlowBalanced net F) {h : V} (hh : h ∈ net.hubs) :
    hubOutflowVolume net F h = hubInflowVolume net F h :=
  Finset.sum_congr rfl fun p hp ↦ hBal h hh p hp

/-- Hub throughput capacity constraint in season `t`: at every `h ∈ P.net.hubs`, period freight
inflow is at most `P.periodDays` times daily contracted plus extra capacity. -/
def IsHubCapSatisfied (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (r : PeriodRecourse V) : Prop :=
  ∀ h ∈ P.net.hubs,
    hubInflowVolume P.net r.flow h ≤ P.periodDays * (contractedHubCap P X h t + r.extraCap h)
lemma isHubCapSatisfied_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (r : PeriodRecourse V) :
    IsHubCapSatisfied P X t r = ∀ h ∈ P.net.hubs,
      hubInflowVolume P.net r.flow h ≤
        P.periodDays * (contractedHubCap P X h t + r.extraCap h) := rfl
@[simp, grind =] lemma isHubCapSatisfied_iff {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {t : Fin (K + 1)} {r : PeriodRecourse V} :
    IsHubCapSatisfied P X t r ↔ ∀ h ∈ P.net.hubs,
      hubInflowVolume P.net r.flow h ≤
        P.periodDays * (contractedHubCap P X h t + r.extraCap h) := Iff.rfl

end DecidableNode

end HubCapacityConstraints

section ScheduleAndFeasibility

/-- Real binary integrality predicate `x ∈ {0, 1}`. -/
def IsBinaryVal (x : ℝ) : Prop := x = 0 ∨ x = 1
lemma isBinaryVal_def (x : ℝ) : IsBinaryVal x = (x = 0 ∨ x = 1) := rfl
@[simp, grind =] lemma isBinaryVal_iff {x : ℝ} : IsBinaryVal x ↔ x = 0 ∨ x = 1 := Iff.rfl

/-- `0` is a binary real value. -/
theorem IsBinaryVal.zero : IsBinaryVal 0 := Or.inl rfl

/-- `1` is a binary real value. -/
theorem IsBinaryVal.one : IsBinaryVal 1 := Or.inr rfl

/-- Any binary real value is nonnegative. -/
theorem IsBinaryVal.nonneg {x : ℝ} (hx : IsBinaryVal x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Any binary real value is bounded above by `1`. -/
theorem IsBinaryVal.le_one {x : ℝ} (hx : IsBinaryVal x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Idempotence `x * x = x` for binary real values. -/
theorem IsBinaryVal.mul_self {x : ℝ} (hx : IsBinaryVal x) : x * x = x := by
  rcases hx with rfl | rfl <;> norm_num

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Initial empty-capacity boundary condition at the start of season `0`. -/
def IsInitialCapEmpty (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : Prop :=
  ∀ h ∈ net.hubs, ∑ l : Fin (L + 1), X h 0 l 0 = 1
lemma isInitialCapEmpty_def (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    IsInitialCapEmpty net X = ∀ h ∈ net.hubs, ∑ l : Fin (L + 1), X h 0 l 0 = 1 := rfl
@[simp, grind =] lemma isInitialCapEmpty_iff {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ} :
    IsInitialCapEmpty net X ↔ ∀ h ∈ net.hubs, ∑ l : Fin (L + 1), X h 0 l 0 = 1 := Iff.rfl

/-- Single capacity deployment strategy per season at every hub. -/
def IsSingleStrategyPerSeason (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : Prop :=
  ∀ h ∈ net.hubs, ∀ t : Fin (K + 1), ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), X h l₁ l₂ t = 1
lemma isSingleStrategyPerSeason_def (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    IsSingleStrategyPerSeason net X = ∀ h ∈ net.hubs, ∀ t : Fin (K + 1),
      ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), X h l₁ l₂ t = 1 := rfl
@[simp, grind =] lemma isSingleStrategyPerSeason_iff {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ} :
    IsSingleStrategyPerSeason net X ↔ ∀ h ∈ net.hubs, ∀ t : Fin (K + 1),
      ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), X h l₁ l₂ t = 1 := Iff.rfl

/-- Consecutive seasonal capacity-transition continuity across adjacent seasons `s.castSucc` and
`s.succ`. -/
def IsConsecutiveCapTransition (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : Prop :=
  ∀ l : Fin (L + 1), ∀ h ∈ net.hubs, ∀ s : Fin K,
    ∑ l₁ : Fin (L + 1), X h l₁ l s.castSucc = ∑ l₂ : Fin (L + 1), X h l l₂ s.succ
lemma isConsecutiveCapTransition_def (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    IsConsecutiveCapTransition net X = ∀ l : Fin (L + 1), ∀ h ∈ net.hubs, ∀ s : Fin K,
      ∑ l₁ : Fin (L + 1), X h l₁ l s.castSucc = ∑ l₂ : Fin (L + 1), X h l l₂ s.succ := rfl
@[simp, grind =] lemma isConsecutiveCapTransition_iff {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ} :
    IsConsecutiveCapTransition net X ↔ ∀ l : Fin (L + 1), ∀ h ∈ net.hubs, ∀ s : Fin K,
      ∑ l₁ : Fin (L + 1), X h l₁ l s.castSucc = ∑ l₂ : Fin (L + 1), X h l l₂ s.succ := Iff.rfl

/-- LP-relaxed first-stage feasibility: nonnegativity on hubs with initial empty capacity, single
strategy per season, and consecutive transition continuity. -/
def IsFirstStageLPFeasible (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : Prop :=
  (∀ h ∈ net.hubs, ∀ l₁ l₂ t, 0 ≤ X h l₁ l₂ t) ∧ IsInitialCapEmpty net X ∧
    IsSingleStrategyPerSeason net X ∧ IsConsecutiveCapTransition net X
lemma isFirstStageLPFeasible_def (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    IsFirstStageLPFeasible net X = ((∀ h ∈ net.hubs, ∀ l₁ l₂ t, 0 ≤ X h l₁ l₂ t) ∧
      IsInitialCapEmpty net X ∧ IsSingleStrategyPerSeason net X ∧
      IsConsecutiveCapTransition net X) := rfl
@[simp, grind =] lemma isFirstStageLPFeasible_iff {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ} :
    IsFirstStageLPFeasible net X ↔ (∀ h ∈ net.hubs, ∀ l₁ l₂ t, 0 ≤ X h l₁ l₂ t) ∧
      IsInitialCapEmpty net X ∧ IsSingleStrategyPerSeason net X ∧
      IsConsecutiveCapTransition net X := Iff.rfl

/-- Binary first-stage feasibility: `X h l₁ l₂ t ∈ {0, 1}` on hubs with initial empty capacity,
single strategy per season, and consecutive transition continuity. -/
def IsFirstStageFeasible (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : Prop :=
  (∀ h ∈ net.hubs, ∀ l₁ l₂ t, IsBinaryVal (X h l₁ l₂ t)) ∧ IsInitialCapEmpty net X ∧
    IsSingleStrategyPerSeason net X ∧ IsConsecutiveCapTransition net X
lemma isFirstStageFeasible_def (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    IsFirstStageFeasible net X = ((∀ h ∈ net.hubs, ∀ l₁ l₂ t, IsBinaryVal (X h l₁ l₂ t)) ∧
      IsInitialCapEmpty net X ∧ IsSingleStrategyPerSeason net X ∧
      IsConsecutiveCapTransition net X) := rfl
@[simp, grind =] lemma isFirstStageFeasible_iff {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ} :
    IsFirstStageFeasible net X ↔ (∀ h ∈ net.hubs, ∀ l₁ l₂ t, IsBinaryVal (X h l₁ l₂ t)) ∧
      IsInitialCapEmpty net X ∧ IsSingleStrategyPerSeason net X ∧
      IsConsecutiveCapTransition net X := Iff.rfl

/-- Every binary-feasible first-stage schedule is LP-feasible. -/
theorem IsFirstStageFeasible.toLPFeasible {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hX : IsFirstStageFeasible net X) : IsFirstStageLPFeasible net X :=
  ⟨fun h hh l₁ l₂ t ↦ (hX.1 h hh l₁ l₂ t).nonneg, hX.2.1, hX.2.2.1, hX.2.2.2⟩

/-- Static first-stage schedule: binary-feasible first-stage decision in which no hub changes its
capacity level after season `0`. -/
def IsStaticFirstStage (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : Prop :=
  IsFirstStageFeasible net X ∧
    ∀ h ∈ net.hubs, ∀ s : Fin K, ∀ l₁ l₂ : Fin (L + 1), l₁ ≠ l₂ → X h l₁ l₂ s.succ = 0
lemma isStaticFirstStage_def (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    IsStaticFirstStage net X = (IsFirstStageFeasible net X ∧
      ∀ h ∈ net.hubs, ∀ s : Fin K, ∀ l₁ l₂ : Fin (L + 1), l₁ ≠ l₂ → X h l₁ l₂ s.succ = 0) := rfl
@[simp, grind =] lemma isStaticFirstStage_iff {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ} :
    IsStaticFirstStage net X ↔ IsFirstStageFeasible net X ∧
      ∀ h ∈ net.hubs, ∀ s : Fin K, ∀ l₁ l₂ : Fin (L + 1), l₁ ≠ l₂ → X h l₁ l₂ s.succ = 0 :=
  Iff.rfl

/-- Every static first-stage schedule is a feasible dynamic first-stage schedule. -/
theorem IsStaticFirstStage.toFirstStageFeasible {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hX : IsStaticFirstStage net X) : IsFirstStageFeasible net X := hX.1

/-- Nonnegativity of second-stage flow variables on active demand pairs and arcs and extra
capacity variables on hubs. -/
def IsPeriodRecourseNonneg (net : RelayNetwork V) (r : PeriodRecourse V) : Prop :=
  (∀ p ∈ net.odPairs, ∀ a ∈ net.arcs, 0 ≤ r.flow p.1 p.2 a) ∧ (∀ h ∈ net.hubs, 0 ≤ r.extraCap h)
lemma isPeriodRecourseNonneg_def (net : RelayNetwork V) (r : PeriodRecourse V) :
    IsPeriodRecourseNonneg net r = ((∀ p ∈ net.odPairs, ∀ a ∈ net.arcs, 0 ≤ r.flow p.1 p.2 a) ∧
      (∀ h ∈ net.hubs, 0 ≤ r.extraCap h)) := rfl
@[simp, grind =] lemma isPeriodRecourseNonneg_iff {net : RelayNetwork V} {r : PeriodRecourse V} :
    IsPeriodRecourseNonneg net r ↔ (∀ p ∈ net.odPairs, ∀ a ∈ net.arcs, 0 ≤ r.flow p.1 p.2 a) ∧
      (∀ h ∈ net.hubs, 0 ≤ r.extraCap h) := Iff.rfl

section DecidableFeasibility

variable [DecidableEq V]

/-- Single-period recourse feasibility under `IsLiteralFlowConserved`. -/
def IsPeriodLiteralFeasible (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (r : PeriodRecourse V) : Prop :=
  IsLiteralFlowConserved P.net (P.demand t φ ω) r.flow ∧ IsHubCapSatisfied P X t r ∧
    IsPeriodRecourseNonneg P.net r
lemma isPeriodLiteralFeasible_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (r : PeriodRecourse V) :
    IsPeriodLiteralFeasible P X t φ ω r = (IsLiteralFlowConserved P.net (P.demand t φ ω) r.flow ∧
      IsHubCapSatisfied P X t r ∧ IsPeriodRecourseNonneg P.net r) := rfl
@[simp, grind =] lemma isPeriodLiteralFeasible_iff {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {t : Fin (K + 1)} {φ : Period t} {ω : Scenario t} {r : PeriodRecourse V} :
    IsPeriodLiteralFeasible P X t φ ω r ↔ IsLiteralFlowConserved P.net (P.demand t φ ω) r.flow ∧
      IsHubCapSatisfied P X t r ∧ IsPeriodRecourseNonneg P.net r := Iff.rfl

/-- Single-period recourse feasibility under full node-balance `IsProperFlowConserved`. -/
def IsPeriodProperFeasible (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (r : PeriodRecourse V) : Prop :=
  IsProperFlowConserved P.net (P.demand t φ ω) r.flow ∧ IsHubCapSatisfied P X t r ∧
    IsPeriodRecourseNonneg P.net r
lemma isPeriodProperFeasible_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (r : PeriodRecourse V) :
    IsPeriodProperFeasible P X t φ ω r = (IsProperFlowConserved P.net (P.demand t φ ω) r.flow ∧
      IsHubCapSatisfied P X t r ∧ IsPeriodRecourseNonneg P.net r) := rfl
@[simp, grind =] lemma isPeriodProperFeasible_iff {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {t : Fin (K + 1)} {φ : Period t} {ω : Scenario t} {r : PeriodRecourse V} :
    IsPeriodProperFeasible P X t φ ω r ↔ IsProperFlowConserved P.net (P.demand t φ ω) r.flow ∧
      IsHubCapSatisfied P X t r ∧ IsPeriodRecourseNonneg P.net r := Iff.rfl

/-- Two-stage MSHCRP feasibility under binary first-stage decisions and `IsLiteralFlowConserved`. -/
def IsLiteralMSHCRPFeasible (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) : Prop :=
  IsFirstStageFeasible P.net X ∧ ∀ t φ ω, IsPeriodLiteralFeasible P X t φ ω (rec.atPeriod t φ ω)
lemma isLiteralMSHCRPFeasible_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    IsLiteralMSHCRPFeasible P X rec = (IsFirstStageFeasible P.net X ∧
      ∀ t φ ω, IsPeriodLiteralFeasible P X t φ ω (rec.atPeriod t φ ω)) := rfl
@[simp, grind =] lemma isLiteralMSHCRPFeasible_iff {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario} :
    IsLiteralMSHCRPFeasible P X rec ↔ IsFirstStageFeasible P.net X ∧
      ∀ t φ ω, IsPeriodLiteralFeasible P X t φ ω (rec.atPeriod t φ ω) := Iff.rfl

/-- Two-stage MSHCRP feasibility under binary first-stage decisions and `IsProperFlowConserved`. -/
def IsMSHCRPFeasible (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) : Prop :=
  IsFirstStageFeasible P.net X ∧ ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω)
lemma isMSHCRPFeasible_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    IsMSHCRPFeasible P X rec = (IsFirstStageFeasible P.net X ∧
      ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω)) := rfl
@[simp, grind =] lemma isMSHCRPFeasible_iff {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario} :
    IsMSHCRPFeasible P X rec ↔ IsFirstStageFeasible P.net X ∧
      ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω) := Iff.rfl

/-- LP-relaxed two-stage MSHCRP feasibility under `IsFirstStageLPFeasible` and
`IsPeriodProperFeasible`. -/
def IsMSHCRPLPFeasible (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) : Prop :=
  IsFirstStageLPFeasible P.net X ∧ ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω)
lemma isMSHCRPLPFeasible_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    IsMSHCRPLPFeasible P X rec = (IsFirstStageLPFeasible P.net X ∧
      ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω)) := rfl
@[simp, grind =] lemma isMSHCRPLPFeasible_iff {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario} :
    IsMSHCRPLPFeasible P X rec ↔ IsFirstStageLPFeasible P.net X ∧
      ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω) := Iff.rfl

/-- Every feasible mixed-integer MSHCRP solution is LP-relaxation feasible. -/
theorem IsMSHCRPFeasible.toLPFeasible {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario}
    (h : IsMSHCRPFeasible P X rec) : IsMSHCRPLPFeasible P X rec := ⟨h.1.toLPFeasible, h.2⟩

/-- Static two-stage MSHCRP feasibility where first-stage capacities remain fixed across seasons
after season `0`. -/
def IsStaticMSHCRPFeasible (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) : Prop :=
  IsStaticFirstStage P.net X ∧ ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω)
lemma isStaticMSHCRPFeasible_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    IsStaticMSHCRPFeasible P X rec = (IsStaticFirstStage P.net X ∧
      ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω)) := rfl
@[simp, grind =] lemma isStaticMSHCRPFeasible_iff {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario} :
    IsStaticMSHCRPFeasible P X rec ↔ IsStaticFirstStage P.net X ∧
      ∀ t φ ω, IsPeriodProperFeasible P X t φ ω (rec.atPeriod t φ ω) := Iff.rfl

/-- Every static feasible MSHCRP solution is a feasible dynamic MSHCRP solution. -/
theorem IsStaticMSHCRPFeasible.toMSHCRPFeasible {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario}
    (h : IsStaticMSHCRPFeasible P X rec) : IsMSHCRPFeasible P X rec :=
  ⟨h.1.toFirstStageFeasible, h.2⟩

end DecidableFeasibility

end ScheduleAndFeasibility

/-! ### 4. Stochastic demand, hub disruption, fast forward selection, and performance metrics -/

section DemandAndDisruption

/-- Weekly Poisson arrival rate obtained by dividing monthly demand evenly across four weeks. -/
noncomputable def weeklyArrivalRate (yearlyDemand monthlyShare : ℝ) : ℝ :=
  yearlyDemand * monthlyShare / 4
lemma weeklyArrivalRate_def (yearlyDemand monthlyShare : ℝ) :
    weeklyArrivalRate yearlyDemand monthlyShare = yearlyDemand * monthlyShare / 4 := rfl
@[simp, grind =] lemma weeklyArrivalRate_apply (yearlyDemand monthlyShare : ℝ) :
    weeklyArrivalRate yearlyDemand monthlyShare = yearlyDemand * monthlyShare / 4 := rfl

/-- Four weekly arrival periods sum back to the monthly demand `yearlyDemand * monthlyShare`. -/
theorem four_mul_weeklyArrivalRate (yearlyDemand monthlyShare : ℝ) :
    4 * weeklyArrivalRate yearlyDemand monthlyShare = yearlyDemand * monthlyShare := by
  rw [weeklyArrivalRate_def]; ring

/-- Nonnegativity of `weeklyArrivalRate` for nonnegative yearly demand and monthly share. -/
theorem weeklyArrivalRate_nonneg {yearlyDemand monthlyShare : ℝ}
    (hy : 0 ≤ yearlyDemand) (hm : 0 ≤ monthlyShare) :
    0 ≤ weeklyArrivalRate yearlyDemand monthlyShare := by
  rw [weeklyArrivalRate_def]; positivity

variable {V : Type*}

/-- Arc `a` is incident to a disrupted hub if either endpoint lies in `disrupted`. -/
def IsIncidentToDisruptedHub (disrupted : Set V) (a : V × V) : Prop :=
  a.1 ∈ disrupted ∨ a.2 ∈ disrupted
lemma isIncidentToDisruptedHub_def (disrupted : Set V) (a : V × V) :
    IsIncidentToDisruptedHub disrupted a = (a.1 ∈ disrupted ∨ a.2 ∈ disrupted) := rfl
@[simp, grind =] lemma isIncidentToDisruptedHub_iff {disrupted : Set V} {a : V × V} :
    IsIncidentToDisruptedHub disrupted a ↔ a.1 ∈ disrupted ∨ a.2 ∈ disrupted := Iff.rfl

/-- Travel time on arc `a` under hub disruption set `disrupted` and multiplicative delay factor
`intensity`: scales `baseTime a` by `intensity` if `a` is incident to `disrupted`, else `baseTime
a`. -/
noncomputable def disruptedTravelTime (baseTime : V × V → ℝ) (intensity : ℝ)
    (disrupted : Set V) (a : V × V) : ℝ :=
  @ite ℝ (a.1 ∈ disrupted ∨ a.2 ∈ disrupted) (Classical.propDecidable _)
    (intensity * baseTime a) (baseTime a)
lemma disruptedTravelTime_def (baseTime : V × V → ℝ) (intensity : ℝ)
    (disrupted : Set V) (a : V × V) :
    disruptedTravelTime baseTime intensity disrupted a =
      @ite ℝ (a.1 ∈ disrupted ∨ a.2 ∈ disrupted) (Classical.propDecidable _)
        (intensity * baseTime a) (baseTime a) := rfl
@[simp, grind =] lemma disruptedTravelTime_apply (baseTime : V × V → ℝ) (intensity : ℝ)
    (disrupted : Set V) (a : V × V) :
    disruptedTravelTime baseTime intensity disrupted a =
      @ite ℝ (a.1 ∈ disrupted ∨ a.2 ∈ disrupted) (Classical.propDecidable _)
        (intensity * baseTime a) (baseTime a) := rfl

/-- On any arc incident to a disrupted hub, `disruptedTravelTime` equals `intensity * baseTime
a`. -/
theorem disruptedTravelTime_of_disrupted {baseTime : V × V → ℝ} {intensity : ℝ}
    {disrupted : Set V} {a : V × V} (h : IsIncidentToDisruptedHub disrupted a) :
    disruptedTravelTime baseTime intensity disrupted a = intensity * baseTime a := by
  classical
  rw [isIncidentToDisruptedHub_iff] at h
  simp [h]

/-- On any arc with neither endpoint in `disrupted`, `disruptedTravelTime` equals `baseTime a`. -/
theorem disruptedTravelTime_of_undisrupted {baseTime : V × V → ℝ} {intensity : ℝ}
    {disrupted : Set V} {a : V × V} (h : ¬ IsIncidentToDisruptedHub disrupted a) :
    disruptedTravelTime baseTime intensity disrupted a = baseTime a := by
  classical
  rw [isIncidentToDisruptedHub_iff] at h
  simp [h]

/-- With an empty disrupted-hub set `∅`, `disruptedTravelTime` equals `baseTime a` on all arcs. -/
theorem disruptedTravelTime_empty (baseTime : V × V → ℝ) (intensity : ℝ) (a : V × V) :
    disruptedTravelTime baseTime intensity ∅ a = baseTime a :=
  disruptedTravelTime_of_undisrupted (by simp)

end DemandAndDisruption

section FastForwardSelection

variable {Ω : Type*}

/-- Nearest-scenario projection predicate onto a nonempty selected subset `J ⊆ Ω`: `π` maps all
scenarios into `J`, fixes `J` pointwise, and attains `J.inf' hJ (fun ω' ↦ c ω ω')`. -/
def IsNearestScenarioMap (c : Ω → Ω → ℝ) (J : Finset Ω) (hJ : J.Nonempty) (π : Ω → Ω) : Prop :=
  (∀ ω, π ω ∈ J) ∧ (∀ ω ∈ J, π ω = ω) ∧ (∀ ω, c ω (π ω) = J.inf' hJ (fun ω' ↦ c ω ω'))
lemma isNearestScenarioMap_def (c : Ω → Ω → ℝ) (J : Finset Ω) (hJ : J.Nonempty) (π : Ω → Ω) :
    IsNearestScenarioMap c J hJ π = ((∀ ω, π ω ∈ J) ∧ (∀ ω ∈ J, π ω = ω) ∧
      (∀ ω, c ω (π ω) = J.inf' hJ (fun ω' ↦ c ω ω'))) := rfl
@[simp, grind =]
lemma isNearestScenarioMap_iff {c : Ω → Ω → ℝ} {J : Finset Ω} {hJ : J.Nonempty} {π : Ω → Ω} :
    IsNearestScenarioMap c J hJ π ↔ (∀ ω, π ω ∈ J) ∧ (∀ ω ∈ J, π ω = ω) ∧
      (∀ ω, c ω (π ω) = J.inf' hJ (fun ω' ↦ c ω ω')) := Iff.rfl

/-- Every image `π ω` of a nearest-scenario map lies in `J`. -/
theorem IsNearestScenarioMap.apply_mem {c : Ω → Ω → ℝ} {J : Finset Ω} {hJ : J.Nonempty}
    {π : Ω → Ω} (hπ : IsNearestScenarioMap c J hJ π) (ω : Ω) : π ω ∈ J := hπ.1 ω

/-- A nearest-scenario map fixes every selected scenario `ω ∈ J`. -/
theorem IsNearestScenarioMap.apply_eq_self {c : Ω → Ω → ℝ} {J : Finset Ω} {hJ : J.Nonempty}
    {π : Ω → Ω} (hπ : IsNearestScenarioMap c J hJ π) {ω : Ω} (hω : ω ∈ J) : π ω = ω :=
  hπ.2.1 ω hω

/-- A nearest-scenario map attains `J.inf' hJ (fun ω' ↦ c ω ω')` at every `ω`. -/
theorem IsNearestScenarioMap.cost_eq_inf' {c : Ω → Ω → ℝ} {J : Finset Ω} {hJ : J.Nonempty}
    {π : Ω → Ω} (hπ : IsNearestScenarioMap c J hJ π) (ω : Ω) :
    c ω (π ω) = J.inf' hJ (fun ω' ↦ c ω ω') := hπ.2.2 ω

section DecidableScenario

variable [DecidableEq Ω]

/-- Deterministic transport coupling assigning each scenario `ω₁` with weight `p ω₁` to `π ω₁`. -/
def assignmentCoupling (p : Ω → ℝ) (π : Ω → Ω) (ω₁ ω₂ : Ω) : ℝ :=
  if π ω₁ = ω₂ then p ω₁ else 0
lemma assignmentCoupling_def (p : Ω → ℝ) (π : Ω → Ω) (ω₁ ω₂ : Ω) :
    assignmentCoupling p π ω₁ ω₂ = if π ω₁ = ω₂ then p ω₁ else 0 := rfl
@[simp, grind =] lemma assignmentCoupling_apply (p : Ω → ℝ) (π : Ω → Ω) (ω₁ ω₂ : Ω) :
    assignmentCoupling p π ω₁ ω₂ = if π ω₁ = ω₂ then p ω₁ else 0 := rfl

/-- Evaluation of `assignmentCoupling` along `π ω₁ = ω₂`. -/
theorem assignmentCoupling_of_eq (p : Ω → ℝ) (π : Ω → Ω) {ω₁ ω₂ : Ω} (h : π ω₁ = ω₂) :
    assignmentCoupling p π ω₁ ω₂ = p ω₁ := by simp [h]

/-- Evaluation of `assignmentCoupling` off the graph `π ω₁ ≠ ω₂`. -/
theorem assignmentCoupling_of_ne (p : Ω → ℝ) (π : Ω → Ω) {ω₁ ω₂ : Ω} (h : π ω₁ ≠ ω₂) :
    assignmentCoupling p π ω₁ ω₂ = 0 := by simp [h]

section FiniteScenario

variable [Fintype Ω]

/-- Kantorovich scenario-reduction functional (Heitsch--Römisch) measuring weighted distance from
unselected scenarios `ω ∉ J` to their closest representative in nonempty `J`. -/
def kantorovichReductionDist (p : Ω → ℝ) (c : Ω → Ω → ℝ) (J : Finset Ω) (hJ : J.Nonempty) : ℝ :=
  ∑ ω ∈ Finset.univ \ J, p ω * J.inf' hJ (fun ω' ↦ c ω ω')
lemma kantorovichReductionDist_def (p : Ω → ℝ) (c : Ω → Ω → ℝ) (J : Finset Ω) (hJ : J.Nonempty) :
    kantorovichReductionDist p c J hJ =
      ∑ ω ∈ Finset.univ \ J, p ω * J.inf' hJ (fun ω' ↦ c ω ω') := rfl
@[simp, grind =] lemma kantorovichReductionDist_apply (p : Ω → ℝ) (c : Ω → Ω → ℝ)
    (J : Finset Ω) (hJ : J.Nonempty) :
    kantorovichReductionDist p c J hJ =
      ∑ ω ∈ Finset.univ \ J, p ω * J.inf' hJ (fun ω' ↦ c ω ω') := rfl

/-- Redistributed scenario probability weights supported on `J`, aggregating original weights of
each fiber `{ω | π ω = ω'}` onto `ω' ∈ J`. -/
def redistributedWeights (p : Ω → ℝ) (J : Finset Ω) (π : Ω → Ω) (ω' : Ω) : ℝ :=
  if ω' ∈ J then ∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω else 0
lemma redistributedWeights_def (p : Ω → ℝ) (J : Finset Ω) (π : Ω → Ω) (ω' : Ω) :
    redistributedWeights p J π ω' =
      if ω' ∈ J then ∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω else 0 := rfl
@[simp, grind =] lemma redistributedWeights_apply (p : Ω → ℝ) (J : Finset Ω) (π : Ω → Ω) (ω' : Ω) :
    redistributedWeights p J π ω' =
      if ω' ∈ J then ∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω else 0 := rfl

/-- On a selected scenario `ω' ∈ J`, `redistributedWeights` sums `p ω` over the `π`-fiber. -/
theorem redistributedWeights_of_mem (p : Ω → ℝ) {J : Finset Ω} (π : Ω → Ω) {ω' : Ω}
    (hω' : ω' ∈ J) :
    redistributedWeights p J π ω' = ∑ ω ∈ Finset.univ.filter (fun ω ↦ π ω = ω'), p ω := by
  simp [hω']

/-- Outside the selected set `J`, `redistributedWeights` vanishes. -/
theorem redistributedWeights_of_notMem (p : Ω → ℝ) {J : Finset Ω} (π : Ω → Ω) {ω' : Ω}
    (hω' : ω' ∉ J) : redistributedWeights p J π ω' = 0 := by simp [hω']

/-- Fast forward selection (FFS) candidate objective when augmenting `J` by `u : Ω`. -/
def ffsCandidateCost (p : Ω → ℝ) (c : Ω → Ω → ℝ) (J : Finset Ω) (u : Ω) : ℝ :=
  kantorovichReductionDist p c (insert u J) (Finset.insert_nonempty u J)
lemma ffsCandidateCost_def (p : Ω → ℝ) (c : Ω → Ω → ℝ) (J : Finset Ω) (u : Ω) :
    ffsCandidateCost p c J u =
      kantorovichReductionDist p c (insert u J) (Finset.insert_nonempty u J) := rfl
@[simp, grind =] lemma ffsCandidateCost_apply (p : Ω → ℝ) (c : Ω → Ω → ℝ) (J : Finset Ω) (u : Ω) :
    ffsCandidateCost p c J u =
      kantorovichReductionDist p c (insert u J) (Finset.insert_nonempty u J) := rfl

end FiniteScenario

end DecidableScenario

end FastForwardSelection

section PerformanceMetrics

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Total contracted daily throughput capacity summed across all planning seasons and hubs. -/
def totalContractedCap (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) : ℝ :=
  ∑ t : Fin (K + 1), ∑ h ∈ P.net.hubs, contractedHubCap P X h t
lemma totalContractedCap_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    totalContractedCap P X = ∑ t : Fin (K + 1), ∑ h ∈ P.net.hubs, contractedHubCap P X h t := rfl
@[simp, grind =] lemma totalContractedCap_apply (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    totalContractedCap P X = ∑ t : Fin (K + 1), ∑ h ∈ P.net.hubs, contractedHubCap P X h t := rfl

/-- Subset of hubs in `net.hubs` deployed at a nonzero capacity level `l₂ ≠ 0` in season `t`. -/
noncomputable def seasonActiveHubs (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) (t : Fin (K + 1)) : Finset V :=
  @Finset.filter V
    (fun h ↦ ∑ l₁ : Fin (L + 1), ∑ l₂ ∈ Finset.univ.erase 0, X h l₁ l₂ t ≠ 0)
    (fun _ ↦ Classical.propDecidable _) net.hubs
lemma seasonActiveHubs_def (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) (t : Fin (K + 1)) :
    seasonActiveHubs net X t = @Finset.filter V
      (fun h ↦ ∑ l₁ : Fin (L + 1), ∑ l₂ ∈ Finset.univ.erase 0, X h l₁ l₂ t ≠ 0)
      (fun _ ↦ Classical.propDecidable _) net.hubs := rfl
@[simp, grind =] lemma mem_seasonActiveHubs_iff {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ} {t : Fin (K + 1)} {h : V} :
    h ∈ seasonActiveHubs net X t ↔
      h ∈ net.hubs ∧ ∑ l₁ : Fin (L + 1), ∑ l₂ ∈ Finset.univ.erase 0, X h l₁ l₂ t ≠ 0 :=
  @Finset.mem_filter V
    (fun h ↦ ∑ l₁ : Fin (L + 1), ∑ l₂ ∈ Finset.univ.erase 0, X h l₁ l₂ t ≠ 0)
    (fun _ ↦ Classical.propDecidable _) net.hubs h

/-- Every active hub in season `t` belongs to `net.hubs`. -/
theorem seasonActiveHubs_subset_hubs (net : RelayNetwork V)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) (t : Fin (K + 1)) :
    seasonActiveHubs net X t ⊆ net.hubs :=
  fun _ hh ↦ (mem_seasonActiveHubs_iff.mp hh).1

/-- Expected total extra daily throughput capacity used across seasons, scenarios, periods, and
hubs. -/
def expectedTotalExtraCap [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (rec : RecoursePlan V K Period Scenario) : ℝ :=
  ∑ t : Fin (K + 1), ∑ ω : Scenario t, ∑ φ : Period t,
    P.prob t ω * ∑ h ∈ P.net.hubs, (rec.atPeriod t φ ω).extraCap h
lemma expectedTotalExtraCap_def [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (rec : RecoursePlan V K Period Scenario) :
    expectedTotalExtraCap P rec = ∑ t : Fin (K + 1), ∑ ω : Scenario t, ∑ φ : Period t,
      P.prob t ω * ∑ h ∈ P.net.hubs, (rec.atPeriod t φ ω).extraCap h := rfl
@[simp, grind =]
lemma expectedTotalExtraCap_apply [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (rec : RecoursePlan V K Period Scenario) :
    expectedTotalExtraCap P rec = ∑ t : Fin (K + 1), ∑ ω : Scenario t, ∑ φ : Period t,
      P.prob t ω * ∑ h ∈ P.net.hubs, (rec.atPeriod t φ ω).extraCap h := rfl

/-- Ratio of expected total extra capacity used to total contracted throughput capacity. -/
noncomputable def extraCapUsageRatio [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) : ℝ :=
  expectedTotalExtraCap P rec / totalContractedCap P X
lemma extraCapUsageRatio_def [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    extraCapUsageRatio P X rec = expectedTotalExtraCap P rec / totalContractedCap P X := rfl
@[simp, grind =]
lemma extraCapUsageRatio_apply [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    extraCapUsageRatio P X rec = expectedTotalExtraCap P rec / totalContractedCap P X := rfl

/-- Under `0 < totalContractedCap P X`, multiplying `extraCapUsageRatio` by
`totalContractedCap P X` recovers `expectedTotalExtraCap P rec`. -/
theorem extraCapUsageRatio_mul_totalContractedCap
    [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario} (hCap : 0 < totalContractedCap P X) :
    extraCapUsageRatio P X rec * totalContractedCap P X = expectedTotalExtraCap P rec :=
  div_mul_cancel₀ _ hCap.ne'

/-- Nonnegativity of `extraCapUsageRatio` when `0 < totalContractedCap P X`, scenario weights are
nonnegative, and recourse extra capacities are nonnegative on hubs. -/
theorem extraCapUsageRatio_nonneg [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario} (hCap : 0 < totalContractedCap P X)
    (hProb : ∀ t ω, 0 ≤ P.prob t ω)
    (hExtra : ∀ t φ ω, ∀ h ∈ P.net.hubs, 0 ≤ (rec.atPeriod t φ ω).extraCap h) :
    0 ≤ extraCapUsageRatio P X rec := by
  rw [extraCapUsageRatio_def]
  refine div_nonneg ?_ hCap.le
  rw [expectedTotalExtraCap_def]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun ω _ ↦ Finset.sum_nonneg fun φ _ ↦
    mul_nonneg (hProb t ω) (Finset.sum_nonneg fun h hh ↦ hExtra t φ ω h hh)

end PerformanceMetrics

/-! ### 5. Discrete decision problem carrier -/

/-- Purely discrete finite instance of the MSHCRP decision problem with bounded integer costs,
demands, capacities, travel times, rational scenario probabilities, and total cost budget. -/
@[ext] structure MSHCRPDecisionInstance where
  /-- Number of network vertices (`Fin numNodes`). -/
  numNodes : ℕ
  /-- Number of planning-season transitions (`numSeasonSteps + 1` seasons). -/
  numSeasonSteps : ℕ
  /-- Number of positive modular capacity levels (`numCapLevels + 1` total levels). -/
  numCapLevels : ℕ
  /-- Number of additional operational periods per season (`numPeriods + 1` periods). -/
  numPeriods : ℕ
  /-- Number of additional scenarios per season (`numScenarios + 1` scenarios). -/
  numScenarios : ℕ
  /-- Upper bound on integer-valued parameter entries (`Fin (entryBound + 1)`). -/
  entryBound : ℕ
  /-- Finite set of origin nodes. -/
  origins : Finset (Fin numNodes)
  /-- Finite set of destination nodes. -/
  destinations : Finset (Fin numNodes)
  /-- Finite set of logistic hub nodes. -/
  hubs : Finset (Fin numNodes)
  /-- Finite set of origin-destination demand pairs. -/
  odPairs : Finset (Fin numNodes × Fin numNodes)
  /-- Finite set of directed transportation arcs. -/
  arcs : Finset (Fin numNodes × Fin numNodes)
  /-- Bounded integer shipment demands across seasons, periods, scenarios, and node pairs. -/
  demand : Fin (numSeasonSteps + 1) → Fin (numPeriods + 1) → Fin (numScenarios + 1) →
    Fin numNodes → Fin numNodes → Fin (entryBound + 1)
  /-- Bounded integer arc travel times across seasons, periods, scenarios, and arcs. -/
  travelTime : Fin (numSeasonSteps + 1) → Fin (numPeriods + 1) → Fin (numScenarios + 1) →
    (Fin numNodes × Fin numNodes) → Fin (entryBound + 1)
  /-- Bounded integer hub capacity-transition and operating costs. -/
  hubCost : Fin numNodes → Fin (numCapLevels + 1) → Fin (numCapLevels + 1) → Fin (entryBound + 1)
  /-- Bounded integer flow unit cost per hour. -/
  flowUnitCost : Fin (entryBound + 1)
  /-- Bounded integer extra-capacity unit penalty per hub. -/
  extraCapPenalty : Fin numNodes → Fin (entryBound + 1)
  /-- Bounded integer daily hub throughput capacity per hub and modular level. -/
  hubCap : Fin numNodes → Fin (numCapLevels + 1) → Fin (entryBound + 1)
  /-- Operational period length minus one (`periodDays = periodDaysMinusOne + 1 ≥ 1`). -/
  periodDaysMinusOne : ℕ
  /-- Unnormalized integer scenario weight increments (`probNum` adds `1` at scenario `0`). -/
  probExtra : Fin (numSeasonSteps + 1) → Fin (numScenarios + 1) → Fin (entryBound + 1)
  /-- Target upper bound on total expected two-stage cost. -/
  budget : ℕ

namespace MSHCRPDecisionInstance

/-- Unnormalized integer numerator of scenario `ω` in season `t`, positive at `ω = 0`. -/
def probNum (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1))
    (ω : Fin (I.numScenarios + 1)) : ℕ :=
  (if ω.1 = 0 then 1 else 0) + (I.probExtra t ω).1
lemma probNum_def (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1))
    (ω : Fin (I.numScenarios + 1)) :
    I.probNum t ω = (if ω.1 = 0 then 1 else 0) + (I.probExtra t ω).1 := rfl
@[simp, grind =] lemma probNum_apply (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1))
    (ω : Fin (I.numScenarios + 1)) :
    I.probNum t ω = (if ω.1 = 0 then 1 else 0) + (I.probExtra t ω).1 := rfl

/-- At scenario `0`, `I.probNum t 0` is strictly positive. -/
theorem probNum_zero_pos (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1)) :
    0 < I.probNum t 0 := by simp

/-- Normalizing denominator summing `I.probNum t ω` across all scenarios in season `t`. -/
def probDenom (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1)) : ℕ :=
  ∑ ω : Fin (I.numScenarios + 1), I.probNum t ω
lemma probDenom_def (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1)) :
    I.probDenom t = ∑ ω : Fin (I.numScenarios + 1), I.probNum t ω := rfl
@[simp, grind =] lemma probDenom_apply (I : MSHCRPDecisionInstance)
    (t : Fin (I.numSeasonSteps + 1)) :
    I.probDenom t = ∑ ω : Fin (I.numScenarios + 1), I.probNum t ω := rfl

/-- The probability denominator `I.probDenom t` is strictly positive in every season `t`. -/
theorem probDenom_pos (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1)) :
    0 < I.probDenom t :=
  lt_of_lt_of_le (I.probNum_zero_pos t)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))

/-- Canonical embedding of a discrete `MSHCRPDecisionInstance` into `HubCapacityProgram`. -/
noncomputable def toProgram (I : MSHCRPDecisionInstance) :
    HubCapacityProgram (Fin I.numNodes) I.numSeasonSteps I.numCapLevels
      (fun _ ↦ Fin (I.numPeriods + 1)) (fun _ ↦ Fin (I.numScenarios + 1)) where
  net := ⟨I.origins, I.destinations, I.hubs, I.odPairs, I.arcs⟩
  demand t φ ω o d := ((I.demand t φ ω o d).1 : ℝ)
  travelTime t φ ω a := ((I.travelTime t φ ω a).1 : ℝ)
  hubCost h l₁ l₂ := ((I.hubCost h l₁ l₂).1 : ℝ)
  flowUnitCost := (I.flowUnitCost.1 : ℝ)
  extraCapPenalty h := ((I.extraCapPenalty h).1 : ℝ)
  hubCap h l := ((I.hubCap h l).1 : ℝ)
  periodDays := (I.periodDaysMinusOne + 1 : ℝ)
  prob t ω := (I.probNum t ω : ℝ) / (I.probDenom t : ℝ)
lemma toProgram_def (I : MSHCRPDecisionInstance) :
    I.toProgram = {
      net := ⟨I.origins, I.destinations, I.hubs, I.odPairs, I.arcs⟩
      demand := fun t φ ω o d ↦ ((I.demand t φ ω o d).1 : ℝ)
      travelTime := fun t φ ω a ↦ ((I.travelTime t φ ω a).1 : ℝ)
      hubCost := fun h l₁ l₂ ↦ ((I.hubCost h l₁ l₂).1 : ℝ)
      flowUnitCost := (I.flowUnitCost.1 : ℝ)
      extraCapPenalty := fun h ↦ ((I.extraCapPenalty h).1 : ℝ)
      hubCap := fun h l ↦ ((I.hubCap h l).1 : ℝ)
      periodDays := (I.periodDaysMinusOne + 1 : ℝ)
      prob := fun t ω ↦ (I.probNum t ω : ℝ) / (I.probDenom t : ℝ)
    } := rfl
@[simp, grind =] lemma toProgram_net_origins (I : MSHCRPDecisionInstance) :
    I.toProgram.net.origins = I.origins := rfl
@[simp, grind =] lemma toProgram_net_destinations (I : MSHCRPDecisionInstance) :
    I.toProgram.net.destinations = I.destinations := rfl
@[simp, grind =] lemma toProgram_net_hubs (I : MSHCRPDecisionInstance) :
    I.toProgram.net.hubs = I.hubs := rfl
@[simp, grind =] lemma toProgram_net_odPairs (I : MSHCRPDecisionInstance) :
    I.toProgram.net.odPairs = I.odPairs := rfl
@[simp, grind =] lemma toProgram_net_arcs (I : MSHCRPDecisionInstance) :
    I.toProgram.net.arcs = I.arcs := rfl
@[simp, grind =] lemma toProgram_demand (I : MSHCRPDecisionInstance)
    (t : Fin (I.numSeasonSteps + 1)) (φ : Fin (I.numPeriods + 1)) (ω : Fin (I.numScenarios + 1))
    (o d : Fin I.numNodes) :
    I.toProgram.demand t φ ω o d = ((I.demand t φ ω o d).1 : ℝ) := rfl
@[simp, grind =] lemma toProgram_travelTime (I : MSHCRPDecisionInstance)
    (t : Fin (I.numSeasonSteps + 1)) (φ : Fin (I.numPeriods + 1)) (ω : Fin (I.numScenarios + 1))
    (a : Fin I.numNodes × Fin I.numNodes) :
    I.toProgram.travelTime t φ ω a = ((I.travelTime t φ ω a).1 : ℝ) := rfl
@[simp, grind =] lemma toProgram_hubCost (I : MSHCRPDecisionInstance) (h : Fin I.numNodes)
    (l₁ l₂ : Fin (I.numCapLevels + 1)) :
    I.toProgram.hubCost h l₁ l₂ = ((I.hubCost h l₁ l₂).1 : ℝ) := rfl
@[simp, grind =] lemma toProgram_flowUnitCost (I : MSHCRPDecisionInstance) :
    I.toProgram.flowUnitCost = (I.flowUnitCost.1 : ℝ) := rfl
@[simp, grind =] lemma toProgram_extraCapPenalty (I : MSHCRPDecisionInstance) (h : Fin I.numNodes) :
    I.toProgram.extraCapPenalty h = ((I.extraCapPenalty h).1 : ℝ) := rfl
@[simp, grind =] lemma toProgram_hubCap (I : MSHCRPDecisionInstance) (h : Fin I.numNodes)
    (l : Fin (I.numCapLevels + 1)) :
    I.toProgram.hubCap h l = ((I.hubCap h l).1 : ℝ) := rfl
@[simp, grind =] lemma toProgram_periodDays (I : MSHCRPDecisionInstance) :
    I.toProgram.periodDays = (I.periodDaysMinusOne + 1 : ℝ) := rfl
@[simp, grind =] lemma toProgram_prob (I : MSHCRPDecisionInstance) (t : Fin (I.numSeasonSteps + 1))
    (ω : Fin (I.numScenarios + 1)) :
    I.toProgram.prob t ω = (I.probNum t ω : ℝ) / (I.probDenom t : ℝ) := rfl

/-- Operational period duration `I.toProgram.periodDays` is strictly positive. -/
theorem toProgram_periodDays_pos (I : MSHCRPDecisionInstance) : 0 < I.toProgram.periodDays := by
  rw [toProgram_periodDays]; positivity

/-- The normalized scenario probabilities of `I.toProgram` satisfy `HasSeasonProbWeights` in
every planning season. -/
theorem hasSeasonProbWeights_toProgram (I : MSHCRPDecisionInstance) :
    I.toProgram.HasSeasonProbWeights := by
  intro t
  rw [Optimization.isProbWeights_iff]
  refine ⟨fun ω ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp only [toProgram_prob, div_eq_mul_inv, ← Finset.sum_mul]
  have hDenomNe : (I.probDenom t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (I.probDenom_pos t).ne'
  rw [← Nat.cast_sum, ← probDenom_def, mul_inv_cancel₀ hDenomNe]

end MSHCRPDecisionInstance

/-- Decision language of discrete MSHCRP instances admitting a proper-flow feasible two-stage
solution whose total expected cost is at most `I.budget`. -/
def mshcrpDecisionLanguage : Set MSHCRPDecisionInstance :=
  { I | ∃ X rec, IsMSHCRPFeasible I.toProgram X rec ∧ totalObjective I.toProgram X rec ≤ I.budget }
lemma mshcrpDecisionLanguage_def :
    mshcrpDecisionLanguage = { I | ∃ X rec,
      IsMSHCRPFeasible I.toProgram X rec ∧ totalObjective I.toProgram X rec ≤ I.budget } := rfl
@[simp, grind =] lemma mem_mshcrpDecisionLanguage_iff {I : MSHCRPDecisionInstance} :
    I ∈ mshcrpDecisionLanguage ↔
      ∃ X rec, IsMSHCRPFeasible I.toProgram X rec ∧ totalObjective I.toProgram X rec ≤ I.budget :=
  Iff.rfl

/-- Decision language of discrete MSHCRP instances admitting a verbatim-flow feasible two-stage
solution whose total expected cost is at most `I.budget`. -/
def literalMSHCRPDecisionLanguage : Set MSHCRPDecisionInstance :=
  { I | ∃ X rec,
      IsLiteralMSHCRPFeasible I.toProgram X rec ∧ totalObjective I.toProgram X rec ≤ I.budget }
lemma literalMSHCRPDecisionLanguage_def :
    literalMSHCRPDecisionLanguage = { I | ∃ X rec,
      IsLiteralMSHCRPFeasible I.toProgram X rec ∧
        totalObjective I.toProgram X rec ≤ I.budget } := rfl
@[simp, grind =] lemma mem_literalMSHCRPDecisionLanguage_iff {I : MSHCRPDecisionInstance} :
    I ∈ literalMSHCRPDecisionLanguage ↔ ∃ X rec,
      IsLiteralMSHCRPFeasible I.toProgram X rec ∧
        totalObjective I.toProgram X rec ≤ I.budget := Iff.rfl

end Papers.arxiv_2406_16010
