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

public import Papers.arxiv_2406_16010.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# First-Stage Capacity Schedules, Multicommodity Flow Conservation, and Errata Witnesses

Structural characterizations, linear-programming integrality, multicommodity cut-divergence and
reachability theorems, equivalence criteria between verbatim and full node-balance flow
conservation, and standing-assumption-compliant errata counterexamples under standard Lean axioms
for `arXiv:2406.16010v1` (*Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
Transportation* by Xiaoyue Liu, Jingze Li, Mathieu Dahan, and Benoit Montreuil):

1. **First-stage capacity schedule characterization and LP integrality**: trajectory-to-transition
   encoding (`transitionOfTrajectory`), binary feasibility
   (`isFirstStageFeasible_transitionOfTrajectory`), closed-form contracted capacities and
   telescoping hub costs (`contractedHubCap_transitionOfTrajectory`,
   `firstStageHubCost_transitionOfTrajectory`), converse trajectory extraction and hubwise
   uniqueness (`exists_trajectory_of_isFirstStageFeasible`), static schedule characterization
   (`isStaticFirstStage_transitionOfTrajectory_iff`, `IsStaticFirstStage.contractedHubCap_eq`),
   and Bellman dynamic-programming integrality of the LP-relaxed first-stage schedule polytope
   (`exists_integral_firstStage_le_of_isFirstStageLPFeasible`,
   `exists_integral_firstStageHubCost_le_of_isFirstStageLPFeasible`).
2. **Flow conservation, cut divergence, directed reachability, and equivalence**: algebraic
   cut-divergence (`sum_netNodeFlow_eq_cut_sub`, `IsProperFlowConserved.cut_sub_eq_demand`,
   `IsProperFlowConserved.cut_outflow_ge_demand`), directed path reachability from positive shipped
   demand (`hasDirectedPath_of_isProperFlowConserved_pos`), endpoint flow-gap identities, exact
   structural equivalence (`isLiteralFlowConserved_iff_isProperFlowConserved`), and hub throughput
   symmetry (`hubOutflowVolume_eq_hubInflowVolume`, `isHubCapSatisfied_iff_hubOutflowVolume_le`).
3. **Standing-assumption-compliant errata witnesses**: a connected, relay-compliant 6-node
   two-region network (`erratumRelayNet`, `erratumProgram`) demonstrating local spoke recirculation
   with zero inter-regional bridge flow and a strict optimal-value gap between
   `IsLiteralMSHCRPFeasible` and `IsMSHCRPFeasible`, together with an 8-node four-region relay ring
   (`erratumMultiRegionNet`) demonstrating acyclic non-hub regional-center flow leakage even with
   zero origin inflow and zero destination outflow.

## Main declarations

- **Schedule trajectories & LP integrality**: `transitionOfTrajectory`,
  `isFirstStageFeasible_transitionOfTrajectory`, `contractedHubCap_transitionOfTrajectory`,
  `totalContractedCap_transitionOfTrajectory`, `firstStageHubCost_transitionOfTrajectory`,
  `eq_on_hubs_of_transitionOfTrajectory_eq`, `exists_trajectory_of_isFirstStageFeasible`,
  `isStaticFirstStage_transitionOfTrajectory_iff`, `IsStaticFirstStage.contractedHubCap_eq`,
  `exists_integral_firstStage_le_of_isFirstStageLPFeasible`,
  `exists_integral_firstStageHubCost_le_of_isFirstStageLPFeasible`.
- **Flow conservation & reachability**: `sum_netNodeFlow_eq_cut_sub`,
  `IsProperFlowConserved.sum_nodeSupply_eq_cut_sub`, `IsProperFlowConserved.cut_sub_eq_demand`,
  `IsProperFlowConserved.cut_outflow_ge_demand`, `hasDirectedPath_of_isProperFlowConserved_pos`,
  `IsProperFlowConserved.toIsLiteralFlowConserved`,
  `IsLiteralFlowConserved.toIsProperFlowConserved`,
  `isLiteralFlowConserved_iff_isProperFlowConserved`, `hubOutflowVolume_eq_hubInflowVolume`,
  `isHubCapSatisfied_iff_hubOutflowVolume_le`.
- **Errata witnesses**: `erratumRelayNet`, `erratumDemand`, `erratumLoopFlow`, `erratumBaseTime`,
  `erratumProgram`, `erratumSchedule`, `erratumLiteralRecourse`, `erratumProperRecourse`,
  `isLiteralFlowConserved_erratumLoopFlow`, `sum_erratumBridgeCut_erratumLoopFlow_eq_zero`,
  `not_isProperFlowConserved_erratumLoopFlow`, `isLiteralMSHCRPFeasible_erratumLiteralRecourse`,
  `isMSHCRPFeasible_erratumProperRecourse`, `bridge_cut_flow_ge_ten_of_isMSHCRPFeasible`,
  `strict_objective_gap_erratumProgram`, `erratumMultiRegionNet`, `erratumLeakageFlow`,
  `isLiteralFlowConserved_erratumLeakageFlow`, `not_isProperFlowConserved_erratumLeakageFlow`.

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
`\label{Sec:model}`, `\label{eq:1}`--`\label{eq:9}`, `\label{Sec:er}`, and
`\label{fig:dataset_region2}`.

In `arXiv:2406.16010v1`, printed flow-conservation equations `\label{eq:2}`--`\label{eq:4}` omit
zero-inflow/net-outflow conditions at origins, zero-outflow/net-inflow conditions at destinations,
and flow balance at intermediate non-hub regional centers. Section 3 constructs concrete, strongly
connected, relay-compliant networks satisfying all standing model assumptions on which
`\label{eq:2}`--`\label{eq:4}` admit feasible flows delivering zero freight across OD cuts and
strictly undercutting the true `IsMSHCRPFeasible` optimal objective value.
-/

@[expose] public section

namespace Papers.arxiv_2406_16010

/-! ### 1. First-stage capacity schedule characterization and LP integrality -/

section FirstStageSchedules

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Binary first-stage transition tensor induced by a hub capacity-level trajectory `lvl`: sets
`X h l₁ l₂ t = 1` when `h ∈ net.hubs`, `l₂ = lvl h t`, and `l₁` equals `0` at `t = 0` or
`lvl h s.castSucc` at `t = s.succ`, and `0` otherwise. -/
def transitionOfTrajectory [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) (h : V) (l₁ l₂ : Fin (L + 1))
    (t : Fin (K + 1)) : ℝ :=
  if h ∈ net.hubs ∧
      l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t ∧ l₂ = lvl h t then 1 else 0

lemma transitionOfTrajectory_def [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) (h : V) (l₁ l₂ : Fin (L + 1)) (t : Fin (K + 1)) :
    transitionOfTrajectory net lvl h l₁ l₂ t =
      if h ∈ net.hubs ∧
          l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t ∧ l₂ = lvl h t then 1 else 0 := rfl

@[simp, grind =]
lemma transitionOfTrajectory_apply [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) (h : V) (l₁ l₂ : Fin (L + 1)) (t : Fin (K + 1)) :
    transitionOfTrajectory net lvl h l₁ l₂ t =
      if h ∈ net.hubs ∧
          l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t ∧ l₂ = lvl h t then 1 else 0 := rfl

/-- Evaluation of `transitionOfTrajectory` at initial planning season `t = 0`. -/
theorem transitionOfTrajectory_zero [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) (h : V) (l₁ l₂ : Fin (L + 1)) :
    transitionOfTrajectory net lvl h l₁ l₂ 0 =
      if h ∈ net.hubs ∧ l₁ = 0 ∧ l₂ = lvl h 0 then 1 else 0 := rfl

/-- Evaluation of `transitionOfTrajectory` at successor planning season `t = s.succ`. -/
theorem transitionOfTrajectory_succ [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) (h : V) (l₁ l₂ : Fin (L + 1)) (s : Fin K) :
    transitionOfTrajectory net lvl h l₁ l₂ s.succ =
      if h ∈ net.hubs ∧ l₁ = lvl h s.castSucc ∧ l₂ = lvl h s.succ then 1 else 0 := by
  rw [transitionOfTrajectory_def, Fin.cases_succ]

/-- Outside `net.hubs`, `transitionOfTrajectory` vanishes identically. -/
theorem transitionOfTrajectory_of_notMem [DecidableEq V] {net : RelayNetwork V}
    (lvl : V → Fin (K + 1) → Fin (L + 1)) {h : V} (hh : h ∉ net.hubs)
    (l₁ l₂ : Fin (L + 1)) (t : Fin (K + 1)) :
    transitionOfTrajectory net lvl h l₁ l₂ t = 0 := by simp [hh]

/-- Every entry of `transitionOfTrajectory` is binary-valued in `{0, 1}`. -/
theorem isBinaryVal_transitionOfTrajectory [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) (h : V) (l₁ l₂ : Fin (L + 1)) (t : Fin (K + 1)) :
    IsBinaryVal (transitionOfTrajectory net lvl h l₁ l₂ t) := by
  rw [transitionOfTrajectory_def]
  split_ifs
  · exact IsBinaryVal.one
  · exact IsBinaryVal.zero

/-- Weighted transition sum at a single hub `h ∈ net.hubs` and season `t` along
`transitionOfTrajectory`. -/
theorem sum_mul_transitionOfTrajectory_of_mem [DecidableEq V] {net : RelayNetwork V}
    (lvl : V → Fin (K + 1) → Fin (L + 1)) {h : V} (hh : h ∈ net.hubs)
    (w : Fin (L + 1) → Fin (L + 1) → ℝ) (t : Fin (K + 1)) :
    ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), w l₁ l₂ * transitionOfTrajectory net lvl h l₁ l₂ t =
      w (Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t) (lvl h t) := by
  have houter : ∀ l₁ : Fin (L + 1),
      ∑ l₂ : Fin (L + 1), w l₁ l₂ * transitionOfTrajectory net lvl h l₁ l₂ t =
        if l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t then w l₁ (lvl h t) else 0 := by
    intro l₁
    have hcongr : ∀ l₂ : Fin (L + 1), w l₁ l₂ * transitionOfTrajectory net lvl h l₁ l₂ t =
        if l₂ = lvl h t then
          (if l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t then w l₁ l₂ else 0) else 0 :=
      fun l₂ ↦ by rw [transitionOfTrajectory_def]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun l₂ _ ↦ hcongr l₂]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun l₁ _ ↦ houter l₁]; simp

private lemma sum_fst_transitionOfTrajectory_of_mem [DecidableEq V] {net : RelayNetwork V}
    (lvl : V → Fin (K + 1) → Fin (L + 1)) {h : V} (hh : h ∈ net.hubs)
    (l₂ : Fin (L + 1)) (t : Fin (K + 1)) :
    ∑ l₁ : Fin (L + 1), transitionOfTrajectory net lvl h l₁ l₂ t =
      if l₂ = lvl h t then 1 else 0 := by
  have hcongr : ∀ l₁ : Fin (L + 1), transitionOfTrajectory net lvl h l₁ l₂ t =
      if l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t then
        (if l₂ = lvl h t then (1 : ℝ) else 0) else 0 :=
    fun l₁ ↦ by rw [transitionOfTrajectory_def]; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun l₁ _ ↦ hcongr l₁]; simp

private lemma sum_snd_transitionOfTrajectory_of_mem [DecidableEq V] {net : RelayNetwork V}
    (lvl : V → Fin (K + 1) → Fin (L + 1)) {h : V} (hh : h ∈ net.hubs)
    (l₁ : Fin (L + 1)) (t : Fin (K + 1)) :
    ∑ l₂ : Fin (L + 1), transitionOfTrajectory net lvl h l₁ l₂ t =
      if l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t then 1 else 0 := by
  have hcongr : ∀ l₂ : Fin (L + 1), transitionOfTrajectory net lvl h l₁ l₂ t =
      if l₂ = lvl h t then
        (if l₁ = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t then (1 : ℝ) else 0) else 0 :=
    fun l₂ ↦ by rw [transitionOfTrajectory_def]; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun l₂ _ ↦ hcongr l₂]; simp

/-- Every hub capacity-level trajectory `lvl` induces a binary-feasible first-stage schedule
`transitionOfTrajectory net lvl`. -/
theorem isFirstStageFeasible_transitionOfTrajectory [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) :
    IsFirstStageFeasible net (transitionOfTrajectory net lvl) := by
  rw [isFirstStageFeasible_iff]
  refine ⟨fun h _ l₁ l₂ t ↦ isBinaryVal_transitionOfTrajectory net lvl h l₁ l₂ t, ?_, ?_, ?_⟩
  · rw [isInitialCapEmpty_iff]
    intro h hh; rw [sum_snd_transitionOfTrajectory_of_mem lvl hh 0 0]; simp
  · rw [isSingleStrategyPerSeason_iff]
    intro h hh t
    simpa using sum_mul_transitionOfTrajectory_of_mem lvl hh (fun _ _ ↦ (1 : ℝ)) t
  · rw [isConsecutiveCapTransition_iff]
    intro l h hh s
    rw [sum_fst_transitionOfTrajectory_of_mem lvl hh l s.castSucc,
      sum_snd_transitionOfTrajectory_of_mem lvl hh l s.succ, Fin.cases_succ]

/-- Every hub capacity-level trajectory `lvl` induces an LP-feasible first-stage schedule. -/
theorem isFirstStageLPFeasible_transitionOfTrajectory [DecidableEq V] (net : RelayNetwork V)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) :
    IsFirstStageLPFeasible net (transitionOfTrajectory net lvl) :=
  (isFirstStageFeasible_transitionOfTrajectory net lvl).toLPFeasible

/-- Closed form for contracted daily hub capacity at `h ∈ P.net.hubs` under
`transitionOfTrajectory`. -/
theorem contractedHubCap_transitionOfTrajectory [DecidableEq V]
    (P : HubCapacityProgram V K L Period Scenario)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) {h : V} (hh : h ∈ P.net.hubs) (t : Fin (K + 1)) :
    contractedHubCap P (transitionOfTrajectory P.net lvl) h t = P.hubCap h (lvl h t) := by
  rw [contractedHubCap_apply]
  exact sum_mul_transitionOfTrajectory_of_mem lvl hh (fun _ l₂ ↦ P.hubCap h l₂) t

/-- Outside `P.net.hubs`, contracted daily hub capacity under `transitionOfTrajectory` is `0`. -/
theorem contractedHubCap_transitionOfTrajectory_of_notMem [DecidableEq V]
    (P : HubCapacityProgram V K L Period Scenario)
    (lvl : V → Fin (K + 1) → Fin (L + 1)) {h : V} (hh : h ∉ P.net.hubs) (t : Fin (K + 1)) :
    contractedHubCap P (transitionOfTrajectory P.net lvl) h t = 0 := by
  rw [contractedHubCap_apply]; simp [hh]

/-- Total contracted capacity across seasons and hubs under `transitionOfTrajectory`. -/
theorem totalContractedCap_transitionOfTrajectory [DecidableEq V]
    (P : HubCapacityProgram V K L Period Scenario) (lvl : V → Fin (K + 1) → Fin (L + 1)) :
    totalContractedCap P (transitionOfTrajectory P.net lvl) =
      ∑ t : Fin (K + 1), ∑ h ∈ P.net.hubs, P.hubCap h (lvl h t) := by
  rw [totalContractedCap_apply]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun h hh ↦
    contractedHubCap_transitionOfTrajectory P lvl hh t

/-- Characterization of active hubs `seasonActiveHubs` under `transitionOfTrajectory`: hub `h` is
active in season `t` iff `h ∈ net.hubs` and `lvl h t ≠ 0`. -/
theorem mem_seasonActiveHubs_transitionOfTrajectory_iff [DecidableEq V] {net : RelayNetwork V}
    {lvl : V → Fin (K + 1) → Fin (L + 1)} {t : Fin (K + 1)} {h : V} :
    h ∈ seasonActiveHubs net (transitionOfTrajectory net lvl) t ↔
      h ∈ net.hubs ∧ lvl h t ≠ 0 := by
  rw [mem_seasonActiveHubs_iff]
  refine and_congr_right fun hh ↦ ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl
    (fun l₂ _ ↦ sum_fst_transitionOfTrajectory_of_mem lvl hh l₂ t), Finset.sum_ite_eq']
  simp

/-- Exact telescoping closed form for deterministic first-stage hub cost along
`transitionOfTrajectory`. -/
theorem firstStageHubCost_transitionOfTrajectory [DecidableEq V]
    (P : HubCapacityProgram V K L Period Scenario) (lvl : V → Fin (K + 1) → Fin (L + 1)) :
    firstStageHubCost P (transitionOfTrajectory P.net lvl) =
      ∑ h ∈ P.net.hubs,
        (P.hubCost h 0 (lvl h 0) + ∑ s : Fin K, P.hubCost h (lvl h s.castSucc) (lvl h s.succ)) := by
  rw [firstStageHubCost_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  simp_rw [sum_mul_transitionOfTrajectory_of_mem lvl hh (P.hubCost h)]
  rw [Fin.sum_univ_succ]; simp

private lemma exists_indicator_of_isBinaryVal_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ} (hbin : ∀ i, IsBinaryVal (f i)) (hsum : ∑ i : ι, f i = 1) :
    ∃ i₀ : ι, ∀ i : ι, f i = if i = i₀ then 1 else 0 := by
  have hex : ∃ i₀ : ι, f i₀ = 1 := by
    by_contra! hno
    have hzero : ∀ i : ι, f i = 0 := fun i ↦ (hbin i).resolve_right (hno i)
    simp [hzero] at hsum
  rcases hex with ⟨i₀, hi₀⟩
  refine ⟨i₀, fun i ↦ ?_⟩
  split_ifs with h
  · exact h ▸ hi₀
  · have hnn : ∀ j : ι, 0 ≤ f j := fun j ↦ (hbin j).nonneg
    have hpair : f i₀ + f i ≤ ∑ j : ι, f j := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i₀, i} : Finset ι))
        (fun j _ _ ↦ hnn j)
      rwa [Finset.sum_pair (Ne.symm h)] at this
    linarith [hnn i]

/-- Hubwise injectivity of `transitionOfTrajectory`: if two trajectories induce identical transition
tensors at `h ∈ net.hubs` and season `t`, their capacity levels coincide at `(h, t)`. -/
theorem eq_on_hubs_of_transitionOfTrajectory_eq [DecidableEq V] {net : RelayNetwork V}
    {lvl₁ lvl₂ : V → Fin (K + 1) → Fin (L + 1)} {h : V} (hh : h ∈ net.hubs) {t : Fin (K + 1)}
    (heq : ∀ l₁ l₂ : Fin (L + 1),
      transitionOfTrajectory net lvl₁ h l₁ l₂ t = transitionOfTrajectory net lvl₂ h l₁ l₂ t) :
    lvl₁ h t = lvl₂ h t := by
  have hval := heq (Fin.cases 0 (fun s : Fin K ↦ lvl₁ h s.castSucc) t) (lvl₁ h t)
  simp only [transitionOfTrajectory_apply, hh, true_and, and_self, ↓reduceIte] at hval
  split_ifs at hval with hcond
  · exact hcond.2
  · norm_num at hval

/-- Converse characterization of `IsFirstStageFeasible`: every binary-feasible first-stage schedule
`X` agrees on all `h ∈ net.hubs` with `transitionOfTrajectory net lvl` for a capacity-level
trajectory `lvl` uniquely determined on `net.hubs`. -/
theorem exists_trajectory_of_isFirstStageFeasible [DecidableEq V] {net : RelayNetwork V}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hX : IsFirstStageFeasible net X) :
    ∃ lvl : V → Fin (K + 1) → Fin (L + 1),
      (∀ h ∈ net.hubs, ∀ l₁ l₂ t,
        X h l₁ l₂ t = transitionOfTrajectory net lvl h l₁ l₂ t) ∧
      ∀ lvl' : V → Fin (K + 1) → Fin (L + 1),
        (∀ h ∈ net.hubs, ∀ l₁ l₂ t,
          X h l₁ l₂ t = transitionOfTrajectory net lvl' h l₁ l₂ t) →
        ∀ h ∈ net.hubs, ∀ t, lvl' h t = lvl h t := by
  rw [isFirstStageFeasible_iff] at hX
  rcases hX with ⟨hBin, hInit, hSingle, hConsec⟩
  rw [isInitialCapEmpty_iff] at hInit
  rw [isSingleStrategyPerSeason_iff] at hSingle
  rw [isConsecutiveCapTransition_iff] at hConsec
  have hPair : ∀ h ∈ net.hubs, ∀ t : Fin (K + 1),
      ∃ p : Fin (L + 1) × Fin (L + 1), ∀ l₁ l₂ : Fin (L + 1),
        X h l₁ l₂ t = if l₁ = p.1 ∧ l₂ = p.2 then 1 else 0 := by
    intro h hh t
    have hsum : ∑ p : Fin (L + 1) × Fin (L + 1), X h p.1 p.2 t = 1 := by
      rw [Fintype.sum_prod_type]; exact hSingle h hh t
    rcases exists_indicator_of_isBinaryVal_sum_eq_one
      (fun p : Fin (L + 1) × Fin (L + 1) ↦ hBin h hh p.1 p.2 t) hsum with ⟨p, hp⟩
    exact ⟨p, fun l₁ l₂ ↦ by simpa [Prod.ext_iff] using hp (l₁, l₂)⟩
  let chosenPair : V → Fin (K + 1) → Fin (L + 1) × Fin (L + 1) := fun h t ↦
    if hh : h ∈ net.hubs then Classical.choose (hPair h hh t) else (0, 0)
  have hChosen : ∀ h (hh : h ∈ net.hubs) (t : Fin (K + 1)) (l₁ l₂ : Fin (L + 1)),
      X h l₁ l₂ t = if l₁ = (chosenPair h t).1 ∧ l₂ = (chosenPair h t).2 then 1 else 0 := by
    intro h hh t l₁ l₂
    simpa [chosenPair, hh] using Classical.choose_spec (hPair h hh t) l₁ l₂
  let lvl : V → Fin (K + 1) → Fin (L + 1) := fun h t ↦ (chosenPair h t).2
  have hZeroFst : ∀ h (hh : h ∈ net.hubs), (chosenPair h 0).1 = 0 := by
    intro h hh
    have h0 := hInit h hh
    have hite : ∀ l : Fin (L + 1), X h 0 l 0 =
        if l = (chosenPair h 0).2 then
          (if (0 : Fin (L + 1)) = (chosenPair h 0).1 then (1 : ℝ) else 0) else 0 := by
      intro l; rw [hChosen h hh 0 0 l]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun l _ ↦ hite l, Finset.sum_ite_eq'] at h0
    simp only [Finset.mem_univ, ↓reduceIte] at h0
    split_ifs at h0 with heq
    · exact heq.symm
    · norm_num at h0
  have hSuccFst : ∀ h (hh : h ∈ net.hubs) (s : Fin K),
      (chosenPair h s.succ).1 = lvl h s.castSucc := by
    intro h hh s
    have hc := hConsec (lvl h s.castSucc) h hh s
    have hlhs : ∑ l₁ : Fin (L + 1), X h l₁ (lvl h s.castSucc) s.castSucc = 1 := by
      have hite : ∀ l₁ : Fin (L + 1), X h l₁ (lvl h s.castSucc) s.castSucc =
          if l₁ = (chosenPair h s.castSucc).1 then 1 else 0 := by
        intro l₁; rw [hChosen h hh s.castSucc l₁]; simp [lvl]
      rw [Finset.sum_congr rfl fun l₁ _ ↦ hite l₁]; simp
    have hrhs : ∑ l₂ : Fin (L + 1), X h (lvl h s.castSucc) l₂ s.succ =
        if lvl h s.castSucc = (chosenPair h s.succ).1 then 1 else 0 := by
      have hite : ∀ l₂ : Fin (L + 1), X h (lvl h s.castSucc) l₂ s.succ =
          if l₂ = (chosenPair h s.succ).2 then
            (if lvl h s.castSucc = (chosenPair h s.succ).1 then (1 : ℝ) else 0) else 0 := by
        intro l₂; rw [hChosen h hh s.succ]; split_ifs <;> simp_all
      rw [Finset.sum_congr rfl fun l₂ _ ↦ hite l₂]; simp
    rw [hlhs, hrhs] at hc
    split_ifs at hc with heq
    · exact heq.symm
    · norm_num at hc
  have hRep : ∀ h ∈ net.hubs, ∀ l₁ l₂ t,
      X h l₁ l₂ t = transitionOfTrajectory net lvl h l₁ l₂ t := by
    intro h hh l₁ l₂ t
    rw [hChosen h hh t l₁ l₂, transitionOfTrajectory_apply]
    have hFst : (chosenPair h t).1 = Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t :=
      Fin.cases (hZeroFst h hh) (fun s ↦ by simpa using hSuccFst h hh s) t
    rw [hFst]; simp [hh, lvl]
  refine ⟨lvl, hRep, fun lvl' hlvl' h hh t ↦ ?_⟩
  exact eq_on_hubs_of_transitionOfTrajectory_eq hh fun l₁ l₂ ↦
    (hlvl' h hh l₁ l₂ t).symm.trans (hRep h hh l₁ l₂ t)

/-- Static schedule characterization along `transitionOfTrajectory`: `transitionOfTrajectory net
lvl` satisfies `IsStaticFirstStage` iff `lvl h t = lvl h 0` for every `h ∈ net.hubs` and season
`t`. -/
theorem isStaticFirstStage_transitionOfTrajectory_iff [DecidableEq V] {net : RelayNetwork V}
    {lvl : V → Fin (K + 1) → Fin (L + 1)} :
    IsStaticFirstStage net (transitionOfTrajectory net lvl) ↔
      ∀ h ∈ net.hubs, ∀ t : Fin (K + 1), lvl h t = lvl h 0 := by
  rw [isStaticFirstStage_iff]
  constructor
  · rintro ⟨_, hNoChange⟩ h hh t
    refine Fin.induction rfl (fun s ih ↦ ?_) t
    by_contra hne
    have hstep : lvl h s.castSucc ≠ lvl h s.succ := fun heq ↦ hne (heq.symm.trans ih)
    have hzero := hNoChange h hh s (lvl h s.castSucc) (lvl h s.succ) hstep
    rw [transitionOfTrajectory_succ] at hzero
    simp [hh] at hzero
  · intro hConst
    refine ⟨isFirstStageFeasible_transitionOfTrajectory net lvl, fun h hh s l₁ l₂ hne ↦ ?_⟩
    rw [transitionOfTrajectory_succ]
    have heq : lvl h s.castSucc = lvl h s.succ :=
      (hConst h hh s.castSucc).trans (hConst h hh s.succ).symm
    split_ifs with hcond
    · exact absurd (hcond.2.1.trans (heq.trans hcond.2.2.symm)) hne
    · rfl

/-- Under `IsStaticFirstStage`, contracted daily hub capacity at every `h ∈ P.net.hubs` remains
constant across all planning seasons and equals its season-`0` value. -/
theorem IsStaticFirstStage.contractedHubCap_eq
    {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hStatic : IsStaticFirstStage P.net X) {h : V} (hh : h ∈ P.net.hubs) (t : Fin (K + 1)) :
    contractedHubCap P X h t = contractedHubCap P X h 0 := by
  classical
  rcases exists_trajectory_of_isFirstStageFeasible hStatic.toFirstStageFeasible with
    ⟨lvl, hlvl, _⟩
  have hStaticTraj : IsStaticFirstStage P.net (transitionOfTrajectory P.net lvl) := by
    rw [isStaticFirstStage_iff] at hStatic ⊢
    refine ⟨isFirstStageFeasible_transitionOfTrajectory P.net lvl, fun h' hh' s l₁ l₂ hne ↦ ?_⟩
    rw [← hlvl h' hh' l₁ l₂ s.succ]
    exact hStatic.2 h' hh' s l₁ l₂ hne
  have hConst := isStaticFirstStage_transitionOfTrajectory_iff.mp hStaticTraj h hh t
  have hEqCap : ∀ u : Fin (K + 1),
      contractedHubCap P X h u = contractedHubCap P (transitionOfTrajectory P.net lvl) h u := by
    intro u; rw [contractedHubCap_apply, contractedHubCap_apply]
    exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦
      by rw [hlvl h hh l₁ l₂ u]
  rw [hEqCap t, hEqCap 0, contractedHubCap_transitionOfTrajectory P lvl hh t,
    contractedHubCap_transitionOfTrajectory P lvl hh 0, hConst]

/-- Under `IsStaticFirstStage`, `totalContractedCap` equals `(K + 1)` times season-`0` contracted
hub capacity summed over `P.net.hubs`. -/
theorem IsStaticFirstStage.totalContractedCap_eq
    {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hStatic : IsStaticFirstStage P.net X) :
    totalContractedCap P X =
      (K + 1 : ℝ) * ∑ h ∈ P.net.hubs, contractedHubCap P X h 0 := by
  rw [totalContractedCap_apply]
  have hcongr : ∀ t : Fin (K + 1),
      ∑ h ∈ P.net.hubs, contractedHubCap P X h t =
        ∑ h ∈ P.net.hubs, contractedHubCap P X h 0 :=
    fun t ↦ Finset.sum_congr rfl fun h hh ↦ hStatic.contractedHubCap_eq hh t
  rw [Finset.sum_congr rfl fun t _ ↦ hcongr t]
  simp

private theorem exists_single_hub_trajectory_le :
    ∀ {K : ℕ} (c : Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
      (x : Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ),
      (∀ l₁ l₂ t, 0 ≤ x l₁ l₂ t) →
      (∑ l : Fin (L + 1), x 0 l 0 = 1) →
      (∀ t : Fin (K + 1), ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), x l₁ l₂ t = 1) →
      (∀ l : Fin (L + 1), ∀ s : Fin K,
        ∑ l₁ : Fin (L + 1), x l₁ l s.castSucc = ∑ l₂ : Fin (L + 1), x l l₂ s.succ) →
      ∃ τ : Fin (K + 1) → Fin (L + 1),
        ∑ t : Fin (K + 1), c (Fin.cases 0 (fun s : Fin K ↦ τ s.castSucc) t) (τ t) t ≤
          ∑ t : Fin (K + 1), ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), c l₁ l₂ t * x l₁ l₂ t
  | 0, c, x, hx_nn, hx_init, hx_single, _ => by
    obtain ⟨lStar, _, hlStar⟩ :=
      Finset.exists_min_image Finset.univ (fun l : Fin (L + 1) ↦ c 0 l 0) Finset.univ_nonempty
    refine ⟨fun _ ↦ lStar, ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.cases_zero]
    have hRestZero : ∀ l₁ : Fin (L + 1), l₁ ≠ 0 → ∀ l₂ : Fin (L + 1), x l₁ l₂ 0 = 0 := by
      intro l₁ hl₁ l₂
      have htot := hx_single 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (L + 1))), hx_init] at htot
      have hEraseZero :
          ∑ a ∈ Finset.univ.erase (0 : Fin (L + 1)), ∑ b : Fin (L + 1), x a b 0 = 0 := by linarith
      have hRowZero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hx_nn a b 0).mp hEraseZero l₁
        (Finset.mem_erase.mpr ⟨hl₁, Finset.mem_univ _⟩)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn l₁ b 0).mp hRowZero l₂
        (Finset.mem_univ _)
    have hCollapse : ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), c l₁ l₂ 0 * x l₁ l₂ 0 =
        ∑ l₂ : Fin (L + 1), c 0 l₂ 0 * x 0 l₂ 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (L + 1)))]
      have hTail : ∑ l₁ ∈ Finset.univ.erase (0 : Fin (L + 1)),
          ∑ l₂ : Fin (L + 1), c l₁ l₂ 0 * x l₁ l₂ 0 = 0 :=
        Finset.sum_eq_zero fun l₁ hl₁ ↦ Finset.sum_eq_zero fun l₂ _ ↦ by
          rw [hRestZero l₁ (Finset.mem_erase.mp hl₁).1 l₂, mul_zero]
      rw [hTail, add_zero]
    rw [hCollapse]
    calc c 0 lStar 0 = c 0 lStar 0 * ∑ l₂ : Fin (L + 1), x 0 l₂ 0 := by rw [hx_init, mul_one]
      _ = ∑ l₂ : Fin (L + 1), c 0 lStar 0 * x 0 l₂ 0 := Finset.mul_sum _ _ _
      _ ≤ ∑ l₂ : Fin (L + 1), c 0 l₂ 0 * x 0 l₂ 0 :=
          Finset.sum_le_sum fun l₂ _ ↦
            mul_le_mul_of_nonneg_right (hlStar l₂ (Finset.mem_univ _)) (hx_nn 0 l₂ 0)
  | K + 1, c, x, hx_nn, hx_init, hx_single, hx_consec => by
    let lastT : Fin (K + 2) := Fin.last (K + 1)
    let penult : Fin (K + 1) := Fin.last K
    have hMin : ∀ l₁ : Fin (L + 1), ∃ l₂ : Fin (L + 1),
        ∀ l₂' : Fin (L + 1), c l₁ l₂ lastT ≤ c l₁ l₂' lastT := fun l₁ ↦ by
      obtain ⟨l₂, _, hl₂⟩ :=
        Finset.exists_min_image Finset.univ (fun l ↦ c l₁ l lastT) Finset.univ_nonempty
      exact ⟨l₂, fun l₂' ↦ hl₂ l₂' (Finset.mem_univ _)⟩
    let nextLvl : Fin (L + 1) → Fin (L + 1) := fun l₁ ↦ Classical.choose (hMin l₁)
    have hNextLe : ∀ l₁ l₂ : Fin (L + 1), c l₁ (nextLvl l₁) lastT ≤ c l₁ l₂ lastT :=
      fun l₁ l₂ ↦ Classical.choose_spec (hMin l₁) l₂
    let c' : Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ := fun l₀ l₁ s ↦
      c l₀ l₁ s.castSucc + if s = penult then c l₁ (nextLvl l₁) lastT else 0
    let x' : Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ := fun l₀ l₁ s ↦ x l₀ l₁ s.castSucc
    have hx'_consec : ∀ l : Fin (L + 1), ∀ r : Fin K,
        ∑ l₀ : Fin (L + 1), x' l₀ l r.castSucc = ∑ l₁ : Fin (L + 1), x' l l₁ r.succ := by
      intro l r
      have hstep := hx_consec l r.castSucc
      have hsucc : (r.castSucc : Fin (K + 1)).succ = r.succ.castSucc := rfl
      rwa [hsucc] at hstep
    obtain ⟨τ', hτ'⟩ := exists_single_hub_trajectory_le c' x'
      (fun l₀ l₁ s ↦ hx_nn l₀ l₁ s.castSucc) hx_init (fun s ↦ hx_single s.castSucc) hx'_consec
    let τ : Fin (K + 2) → Fin (L + 1) := Fin.snoc τ' (nextLvl (τ' penult))
    refine ⟨τ, ?_⟩
    have hCasesCast : ∀ s : Fin (K + 1),
        (Fin.cases 0 (fun r : Fin (K + 1) ↦ τ r.castSucc) s.castSucc : Fin (L + 1)) =
          Fin.cases 0 (fun r : Fin K ↦ τ' r.castSucc) s := by
      intro s
      rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨r, rfl⟩
      · rfl
      · change (Fin.cases 0 (fun q : Fin (K + 1) ↦ τ q.castSucc) (r.castSucc).succ : Fin (L + 1)) =
          Fin.cases 0 (fun q : Fin K ↦ τ' q.castSucc) r.succ
        simp [τ]
    have hTrajEq :
        ∑ t : Fin (K + 2), c (Fin.cases 0 (fun r : Fin (K + 1) ↦ τ r.castSucc) t) (τ t) t =
          ∑ s : Fin (K + 1), c' (Fin.cases 0 (fun r : Fin K ↦ τ' r.castSucc) s) (τ' s) s := by
      rw [Fin.sum_univ_castSucc]
      have hLastEq :
          c (Fin.cases 0 (fun r : Fin (K + 1) ↦ τ r.castSucc) lastT) (τ lastT) lastT =
            c (τ' penult) (nextLvl (τ' penult)) lastT := by
        have hlast : lastT = penult.succ := (Fin.succ_last K).symm
        change c (Fin.cases 0 (fun r : Fin (K + 1) ↦ τ r.castSucc) lastT) (τ lastT) lastT = _
        rw [hlast, Fin.cases_succ]; simp [τ, penult]
      have hInitSum :
          ∑ s : Fin (K + 1), c (Fin.cases 0 (fun r : Fin (K + 1) ↦ τ r.castSucc) s.castSucc)
              (τ s.castSucc) s.castSucc =
            ∑ s : Fin (K + 1),
              c (Fin.cases 0 (fun r : Fin K ↦ τ' r.castSucc) s) (τ' s) s.castSucc := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hCasesCast s]; simp [τ]
      have hSplitC' :
          ∑ s : Fin (K + 1), c' (Fin.cases 0 (fun r : Fin K ↦ τ' r.castSucc) s) (τ' s) s =
            (∑ s : Fin (K + 1),
              c (Fin.cases 0 (fun r : Fin K ↦ τ' r.castSucc) s) (τ' s) s.castSucc) +
            c (τ' penult) (nextLvl (τ' penult)) lastT := by simp [c', Finset.sum_add_distrib]
      change (∑ s : Fin (K + 1), c (Fin.cases 0 (fun r : Fin (K + 1) ↦ τ r.castSucc) s.castSucc)
          (τ s.castSucc) s.castSucc) +
        c (Fin.cases 0 (fun r : Fin (K + 1) ↦ τ r.castSucc) lastT) (τ lastT) lastT = _
      rw [hInitSum, hLastEq, hSplitC']
    have hLPBound :
        ∑ s : Fin (K + 1), ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1), c' l₀ l₁ s * x' l₀ l₁ s ≤
          ∑ t : Fin (K + 2), ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1), c l₀ l₁ t * x l₀ l₁ t := by
      have hSplitLP :
          ∑ s : Fin (K + 1), ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1), c' l₀ l₁ s * x' l₀ l₁ s =
            (∑ s : Fin (K + 1), ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1),
              c l₀ l₁ s.castSucc * x l₀ l₁ s.castSucc) +
            ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1),
              c l₁ (nextLvl l₁) lastT * x l₀ l₁ penult.castSucc := by
        have hexp : ∀ s : Fin (K + 1),
            ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1), c' l₀ l₁ s * x' l₀ l₁ s =
              (∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1),
                c l₀ l₁ s.castSucc * x l₀ l₁ s.castSucc) +
              if s = penult then ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1),
                c l₁ (nextLvl l₁) lastT * x l₀ l₁ s.castSucc else 0 := by
          intro s; simp only [c', x', add_mul, Finset.sum_add_distrib]; split_ifs <;> simp
        simp [hexp, Finset.sum_add_distrib]
      have hRHS : ∑ t : Fin (K + 2), ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1), c l₀ l₁ t * x l₀ l₁ t =
          (∑ s : Fin (K + 1), ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1),
            c l₀ l₁ s.castSucc * x l₀ l₁ s.castSucc) +
          ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1), c l₀ l₁ lastT * x l₀ l₁ lastT :=
        Fin.sum_univ_castSucc _
      have hLastLe :
          ∑ l₀ : Fin (L + 1), ∑ l₁ : Fin (L + 1),
            c l₁ (nextLvl l₁) lastT * x l₀ l₁ penult.castSucc ≤
          ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), c l₁ l₂ lastT * x l₁ l₂ lastT := by
        rw [Finset.sum_comm]
        calc ∑ l₁ : Fin (L + 1), ∑ l₀ : Fin (L + 1),
              c l₁ (nextLvl l₁) lastT * x l₀ l₁ penult.castSucc
            = ∑ l₁ : Fin (L + 1),
                c l₁ (nextLvl l₁) lastT * (∑ l₀ : Fin (L + 1), x l₀ l₁ penult.castSucc) :=
              Finset.sum_congr rfl fun l₁ _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ l₁ : Fin (L + 1),
                c l₁ (nextLvl l₁) lastT * (∑ l₂ : Fin (L + 1), x l₁ l₂ lastT) := by
              refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
              have hc := hx_consec l₁ penult
              have hlast : penult.succ = lastT := Fin.succ_last K
              rw [hlast] at hc; rw [hc]
          _ = ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), c l₁ (nextLvl l₁) lastT * x l₁ l₂ lastT :=
              Finset.sum_congr rfl fun l₁ _ ↦ Finset.mul_sum _ _ _
          _ ≤ ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), c l₁ l₂ lastT * x l₁ l₂ lastT :=
              Finset.sum_le_sum fun l₁ _ ↦ Finset.sum_le_sum fun l₂ _ ↦
                mul_le_mul_of_nonneg_right (hNextLe l₁ l₂) (hx_nn l₁ l₂ lastT)
      linarith [hSplitLP, hRHS, hLastLe]
    exact hTrajEq.trans_le (hτ'.trans hLPBound)

/-- **LP Integrality of the First-Stage Capacity-Schedule Polytope**: for every LP-feasible
first-stage transition tensor `X` (`IsFirstStageLPFeasible net X`) and arbitrary season-hub cost
tensor `cost`, there exists an integral capacity-level trajectory `lvl` such that
`transitionOfTrajectory net lvl` is binary-feasible and achieves weighted transition cost at most
that of `X`. -/
theorem exists_integral_firstStage_le_of_isFirstStageLPFeasible [DecidableEq V]
    {net : RelayNetwork V} {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hX : IsFirstStageLPFeasible net X)
    (cost : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    ∃ lvl : V → Fin (K + 1) → Fin (L + 1),
      IsFirstStageFeasible net (transitionOfTrajectory net lvl) ∧
        (∑ t : Fin (K + 1), ∑ h ∈ net.hubs, ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1),
          cost h l₁ l₂ t * transitionOfTrajectory net lvl h l₁ l₂ t) ≤
        ∑ t : Fin (K + 1), ∑ h ∈ net.hubs, ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1),
          cost h l₁ l₂ t * X h l₁ l₂ t := by
  rw [isFirstStageLPFeasible_iff] at hX
  rcases hX with ⟨hNn, hInit, hSingle, hConsec⟩
  rw [isInitialCapEmpty_iff] at hInit
  rw [isSingleStrategyPerSeason_iff] at hSingle
  rw [isConsecutiveCapTransition_iff] at hConsec
  have hHub : ∀ h (hh : h ∈ net.hubs), ∃ τ : Fin (K + 1) → Fin (L + 1),
      ∑ t : Fin (K + 1), cost h (Fin.cases 0 (fun s : Fin K ↦ τ s.castSucc) t) (τ t) t ≤
        ∑ t : Fin (K + 1), ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), cost h l₁ l₂ t * X h l₁ l₂ t :=
    fun h hh ↦ exists_single_hub_trajectory_le (cost h) (X h) (hNn h hh) (hInit h hh)
      (hSingle h hh) (fun l s ↦ hConsec l h hh s)
  let lvl : V → Fin (K + 1) → Fin (L + 1) := fun h t ↦
    if hh : h ∈ net.hubs then Classical.choose (hHub h hh) t else 0
  refine ⟨lvl, isFirstStageFeasible_transitionOfTrajectory net lvl, ?_⟩
  rw [Finset.sum_comm (s := Finset.univ) (t := net.hubs),
    Finset.sum_comm (s := Finset.univ) (t := net.hubs)]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  have hSpec := Classical.choose_spec (hHub h hh)
  have hlvl : ∀ u : Fin (K + 1), lvl h u = Classical.choose (hHub h hh) u :=
    fun u ↦ by simp [lvl, hh]
  have hEq : ∑ t : Fin (K + 1), ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1),
      cost h l₁ l₂ t * transitionOfTrajectory net lvl h l₁ l₂ t =
      ∑ t : Fin (K + 1),
        cost h (Fin.cases 0 (fun s : Fin K ↦ (Classical.choose (hHub h hh)) s.castSucc) t)
          (Classical.choose (hHub h hh) t) t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sum_mul_transitionOfTrajectory_of_mem lvl hh (fun l₁ l₂ ↦ cost h l₁ l₂ t) t]
    have hPrev : (Fin.cases 0 (fun s : Fin K ↦ lvl h s.castSucc) t : Fin (L + 1)) =
        Fin.cases 0 (fun s : Fin K ↦ Classical.choose (hHub h hh) s.castSucc) t := by
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨s, rfl⟩
      · rfl
      · rw [Fin.cases_succ, Fin.cases_succ, hlvl s.castSucc]
    rw [hPrev, hlvl t]
  exact hEq.trans_le hSpec

/-- Specialization of first-stage LP integrality to `firstStageHubCost`: every LP-feasible
first-stage decision `X` is dominated in `firstStageHubCost` by an integral trajectory schedule
`transitionOfTrajectory P.net lvl`. -/
theorem exists_integral_firstStageHubCost_le_of_isFirstStageLPFeasible [DecidableEq V]
    (P : HubCapacityProgram V K L Period Scenario)
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hX : IsFirstStageLPFeasible P.net X) :
    ∃ lvl : V → Fin (K + 1) → Fin (L + 1),
      IsFirstStageFeasible P.net (transitionOfTrajectory P.net lvl) ∧
        firstStageHubCost P (transitionOfTrajectory P.net lvl) ≤ firstStageHubCost P X := by
  rw [firstStageHubCost_apply]
  obtain ⟨lvl, hFeas, hLe⟩ :=
    exists_integral_firstStage_le_of_isFirstStageLPFeasible hX (fun h l₁ l₂ _ ↦ P.hubCost h l₁ l₂)
  refine ⟨lvl, hFeas, ?_⟩
  rwa [firstStageHubCost_apply]

end FirstStageSchedules

/-! ### 2. Flow conservation, cut divergence, path reachability, and equivalence -/

section FlowAndReachability

variable {V : Type*} [DecidableEq V]

/-- Algebraic cut-divergence identity on a directed relay network: for any vertex subset `S` and
single-commodity arc flow `f`, summing `netNodeFlow net f v` over `v ∈ S` equals net flow exiting
`S` minus net flow entering `S` across `net.arcs`. -/
theorem sum_netNodeFlow_eq_cut_sub (net : RelayNetwork V) (f : V × V → ℝ) (S : Finset V) :
    ∑ v ∈ S, netNodeFlow net f v =
      (∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S), f a) -
        (∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S), f a) := by
  simp only [netNodeFlow_apply, Finset.sum_sub_distrib]
  have hOutUnion : S.biUnion net.outArcs = net.arcs.filter (fun a ↦ a.1 ∈ S) := by
    ext a; simp [and_comm]
  have hInUnion : S.biUnion net.inArcs = net.arcs.filter (fun a ↦ a.2 ∈ S) := by
    ext a; simp [and_comm]
  rw [← Finset.sum_biUnion (net.pairwiseDisjoint_outArcs ↑S), hOutUnion,
    ← Finset.sum_biUnion (net.pairwiseDisjoint_inArcs ↑S), hInUnion]
  have hSplitOut := (Finset.sum_filter_add_sum_filter_not
    (s := net.arcs.filter (fun a ↦ a.1 ∈ S)) (p := fun a : V × V ↦ a.2 ∈ S) f).symm
  have hSplitIn := (Finset.sum_filter_add_sum_filter_not
    (s := net.arcs.filter (fun a ↦ a.2 ∈ S)) (p := fun a : V × V ↦ a.1 ∈ S) f).symm
  simp only [Finset.filter_filter] at hSplitOut hSplitIn
  have hComm : net.arcs.filter (fun a ↦ a.2 ∈ S ∧ a.1 ∈ S) =
      net.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∈ S) := by ext a; simp [and_comm]
  have hCommNot : net.arcs.filter (fun a ↦ a.2 ∈ S ∧ a.1 ∉ S) =
      net.arcs.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S) := by ext a; simp [and_comm]
  rw [hComm, hCommNot] at hSplitIn
  linarith

/-- Under `IsProperFlowConserved`, for any commodity `p ∈ net.odPairs` and vertex cut `S`, the net
flow crossing out of `S` minus into `S` equals `∑ v ∈ S, nodeSupply (q p.1 p.2) p.1 p.2 v`. -/
theorem IsProperFlowConserved.sum_nodeSupply_eq_cut_sub {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ} (hFlow : IsProperFlowConserved net q F)
    {p : V × V} (hp : p ∈ net.odPairs) (S : Finset V) :
    ∑ v ∈ S, nodeSupply (q p.1 p.2) p.1 p.2 v =
      (∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S), F p.1 p.2 a) -
        (∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S), F p.1 p.2 a) := by
  rw [isProperFlowConserved_iff] at hFlow
  rw [← sum_netNodeFlow_eq_cut_sub net (F p.1 p.2) S]
  exact Finset.sum_congr rfl fun v _ ↦ (hFlow p hp v).symm

/-- Across any origin-destination cut `S` (`p.1 ∈ S`, `p.2 ∉ S`), net commodity flow crossing out
of `S` minus into `S` under `IsProperFlowConserved` equals the shipped demand `q p.1 p.2`. -/
theorem IsProperFlowConserved.cut_sub_eq_demand {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ} (hFlow : IsProperFlowConserved net q F)
    {p : V × V} (hp : p ∈ net.odPairs) {S : Finset V} (ho : p.1 ∈ S) (hd : p.2 ∉ S) :
    (∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S), F p.1 p.2 a) -
      (∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S), F p.1 p.2 a) = q p.1 p.2 := by
  rw [← hFlow.sum_nodeSupply_eq_cut_sub hp S]
  simp [nodeSupply_apply, Finset.sum_sub_distrib, ho, hd]

/-- Under `IsProperFlowConserved` and arcwise flow nonnegativity for commodity `p`, gross commodity
flow exiting any origin-destination cut `S` (`p.1 ∈ S`, `p.2 ∉ S`) is at least `q p.1 p.2`. -/
theorem IsProperFlowConserved.cut_outflow_ge_demand {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ} (hFlow : IsProperFlowConserved net q F)
    {p : V × V} (hp : p ∈ net.odPairs) (hNonneg : ∀ a ∈ net.arcs, 0 ≤ F p.1 p.2 a)
    {S : Finset V} (ho : p.1 ∈ S) (hd : p.2 ∉ S) :
    q p.1 p.2 ≤ ∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S), F p.1 p.2 a := by
  have hCut := hFlow.cut_sub_eq_demand hp ho hd
  have hInNn : 0 ≤ ∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S), F p.1 p.2 a :=
    Finset.sum_nonneg fun a ha ↦ hNonneg a (Finset.mem_filter.mp ha).1
  linarith

/-- Single-commodity reachability from node-balance conservation: if `f` is nonnegative on
`net.arcs` and satisfies `netNodeFlow net f v = nodeSupply qVal o d v` at all vertices with
`0 < qVal`, then `net` contains a directed path from `o` to `d`. -/
theorem hasDirectedPath_of_netNodeFlow_eq_nodeSupply_pos
    {net : RelayNetwork V} {f : V × V → ℝ} {qVal : ℝ} {o d : V}
    (hBal : ∀ v : V, netNodeFlow net f v = nodeSupply qVal o d v)
    (hNonneg : ∀ a ∈ net.arcs, 0 ≤ f a) (hq : 0 < qVal) :
    net.HasDirectedPath o d := by
  by_contra hNoPath
  let V₀ : Finset V := insert o (net.arcs.image Prod.fst ∪ net.arcs.image Prod.snd)
  let S : Finset V :=
    @Finset.filter V (net.HasDirectedPath o) (fun _ ↦ Classical.propDecidable _) V₀
  have hMemS : ∀ {v : V}, v ∈ S ↔ v ∈ V₀ ∧ net.HasDirectedPath o v := fun {v} ↦
    @Finset.mem_filter V (net.HasDirectedPath o) (fun _ ↦ Classical.propDecidable _) V₀ v
  have ho : o ∈ S := hMemS.mpr ⟨Finset.mem_insert_self _ _, net.hasDirectedPath_refl o⟩
  have hd : d ∉ S := fun hdMem ↦ hNoPath (hMemS.mp hdMem).2
  have hEmpty : net.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ ha ⟨hu, hv⟩
    have hvV₀ : v ∈ V₀ := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), ha, rfl⟩))
    have hvPath : net.HasDirectedPath o v :=
      (hMemS.mp hu).2.trans (RelayNetwork.hasDirectedPath_single_of_mem_arcs ha)
    exact hv (hMemS.mpr ⟨hvV₀, hvPath⟩)
  have hCut := sum_netNodeFlow_eq_cut_sub net f S
  have hLHS : ∑ v ∈ S, netNodeFlow net f v = qVal := by
    rw [Finset.sum_congr rfl fun v _ ↦ (hBal v).trans (nodeSupply_apply qVal o d v),
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [ho, hd]
  have hInNn : 0 ≤ ∑ a ∈ net.arcs.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S), f a :=
    Finset.sum_nonneg fun a ha ↦ hNonneg a (Finset.mem_filter.mp ha).1
  rw [hLHS, hEmpty, Finset.sum_empty] at hCut
  linarith

/-- **Directed Path Reachability**: if `F` is nonnegative on `net.arcs` and satisfies
`IsProperFlowConserved net q F`, then every demand pair `p ∈ net.odPairs` with strictly positive
demand `0 < q p.1 p.2` admits a directed path from `p.1` to `p.2` in `net`. -/
theorem hasDirectedPath_of_isProperFlowConserved_pos
    {net : RelayNetwork V} {q : V → V → ℝ} {F : V → V → (V × V) → ℝ}
    (hFlow : IsProperFlowConserved net q F)
    (hNonneg : ∀ p ∈ net.odPairs, ∀ a ∈ net.arcs, 0 ≤ F p.1 p.2 a)
    {p : V × V} (hp : p ∈ net.odPairs) (hq : 0 < q p.1 p.2) :
    net.HasDirectedPath p.1 p.2 := by
  rw [isProperFlowConserved_iff] at hFlow
  exact hasDirectedPath_of_netNodeFlow_eq_nodeSupply_pos (hFlow p hp) (hNonneg p hp) hq

/-- Period-level reachability consequence of `IsPeriodProperFeasible`: positive scenario demand
between `p.1` and `p.2` forces existence of a directed path from `p.1` to `p.2` in `P.net`. -/
theorem IsPeriodProperFeasible.hasDirectedPath_of_demand_pos
    {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}
    {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {t : Fin (K + 1)} {φ : Period t} {ω : Scenario t} {r : PeriodRecourse V}
    (hFeas : IsPeriodProperFeasible P X t φ ω r) {p : V × V} (hp : p ∈ P.net.odPairs)
    (hq : 0 < P.demand t φ ω p.1 p.2) :
    P.net.HasDirectedPath p.1 p.2 := by
  rw [isPeriodProperFeasible_iff] at hFeas
  rcases hFeas with ⟨hFlow, _, hNn⟩
  rw [isPeriodRecourseNonneg_iff] at hNn
  exact hasDirectedPath_of_isProperFlowConserved_pos hFlow hNn.1 hp hq

/-- Exact origin outflow identity under `IsProperFlowConserved`: for `p ∈ net.odPairs` with
`p.1 ≠ p.2`, gross outflow at `p.1` equals `q p.1 p.2` plus gross inflow returning to `p.1`. -/
theorem IsProperFlowConserved.origin_outflow_eq_demand_add_inflow {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ} (hFlow : IsProperFlowConserved net q F)
    {p : V × V} (hp : p ∈ net.odPairs) (hNe : p.1 ≠ p.2) :
    ∑ a ∈ net.outArcs p.1, F p.1 p.2 a =
      q p.1 p.2 + ∑ a ∈ net.inArcs p.1, F p.1 p.2 a := by
  rw [isProperFlowConserved_iff] at hFlow
  have hOrig := hFlow p hp p.1
  rw [netNodeFlow_apply, nodeSupply_origin_of_ne hNe] at hOrig
  linarith

/-- Exact destination inflow identity under `IsProperFlowConserved`: for `p ∈ net.odPairs` with
`p.1 ≠ p.2`, gross inflow at `p.2` equals `q p.1 p.2` plus gross outflow leaving `p.2`. -/
theorem IsProperFlowConserved.dest_inflow_eq_demand_add_outflow {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ} (hFlow : IsProperFlowConserved net q F)
    {p : V × V} (hp : p ∈ net.odPairs) (hNe : p.1 ≠ p.2) :
    ∑ a ∈ net.inArcs p.2, F p.1 p.2 a =
      q p.1 p.2 + ∑ a ∈ net.outArcs p.2, F p.1 p.2 a := by
  rw [isProperFlowConserved_iff] at hFlow
  have hDest := hFlow p hp p.2
  rw [netNodeFlow_apply, nodeSupply_dest_of_ne hNe] at hDest
  linarith

/-- Under distinct non-hub endpoints and vanishing inflow at origins and outflow at destinations,
`IsProperFlowConserved` implies `IsLiteralFlowConserved`. -/
theorem IsProperFlowConserved.toIsLiteralFlowConserved {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ} (hFlow : IsProperFlowConserved net q F)
    (hDistinct : ∀ p ∈ net.odPairs, p.1 ≠ p.2)
    (hNotHub : ∀ p ∈ net.odPairs, p.1 ∉ net.hubs ∧ p.2 ∉ net.hubs)
    (hZeroOrigIn : ∀ p ∈ net.odPairs, ∑ a ∈ net.inArcs p.1, F p.1 p.2 a = 0)
    (hZeroDestOut : ∀ p ∈ net.odPairs, ∑ a ∈ net.outArcs p.2, F p.1 p.2 a = 0) :
    IsLiteralFlowConserved net q F := by
  rw [isLiteralFlowConserved_iff, isOriginOutflowEq_iff, isDestInflowEq_iff, isHubFlowBalanced_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun h hh p hp ↦ ?_⟩
  · rw [hFlow.origin_outflow_eq_demand_add_inflow hp (hDistinct p hp), hZeroOrigIn p hp, add_zero]
  · rw [hFlow.dest_inflow_eq_demand_add_outflow hp (hDistinct p hp), hZeroDestOut p hp, add_zero]
  · rw [isProperFlowConserved_iff] at hFlow
    have hbal := hFlow p hp h
    have hho : h ≠ p.1 := fun heq ↦ (hNotHub p hp).1 (heq ▸ hh)
    have hhd : h ≠ p.2 := fun heq ↦ (hNotHub p hp).2 (heq ▸ hh)
    rw [netNodeFlow_apply, nodeSupply_of_ne hho hhd] at hbal
    linarith

/-- When all intermediate vertices outside `{p.1, p.2}` belong to `net.hubs`, endpoints are
distinct, and commodity flow vanishes on `inArcs p.1` and `outArcs p.2`, `IsLiteralFlowConserved`
implies `IsProperFlowConserved`. -/
theorem IsLiteralFlowConserved.toIsProperFlowConserved {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ} (hLit : IsLiteralFlowConserved net q F)
    (hDistinct : ∀ p ∈ net.odPairs, p.1 ≠ p.2)
    (hInterm : ∀ p ∈ net.odPairs, ∀ v : V, v ≠ p.1 → v ≠ p.2 → v ∈ net.hubs)
    (hZeroOrigIn : ∀ p ∈ net.odPairs, ∑ a ∈ net.inArcs p.1, F p.1 p.2 a = 0)
    (hZeroDestOut : ∀ p ∈ net.odPairs, ∑ a ∈ net.outArcs p.2, F p.1 p.2 a = 0) :
    IsProperFlowConserved net q F := by
  rw [isLiteralFlowConserved_iff, isOriginOutflowEq_iff, isDestInflowEq_iff,
    isHubFlowBalanced_iff] at hLit
  rcases hLit with ⟨hOrig, hDest, hHub⟩
  rw [isProperFlowConserved_iff]
  intro p hp v
  by_cases hvo : v = p.1
  · subst hvo
    rw [netNodeFlow_apply, hOrig p hp, hZeroOrigIn p hp, sub_zero,
      nodeSupply_origin_of_ne (hDistinct p hp)]
  · by_cases hvd : v = p.2
    · subst hvd
      rw [netNodeFlow_apply, hZeroDestOut p hp, hDest p hp, zero_sub,
        nodeSupply_dest_of_ne (hDistinct p hp)]
    · rw [netNodeFlow_apply, hHub v (hInterm p hp v hvo hvd) p hp, sub_self,
        nodeSupply_of_ne hvo hvd]

/-- **Structural Equivalence of Verbatim and Proper Flow Conservation**: when every demand pair
`p ∈ net.odPairs` has distinct non-hub endpoints, every intermediate vertex outside `{p.1, p.2}`
belongs to `net.hubs`, origins have no incoming arcs, and destinations have no outgoing arcs,
`IsLiteralFlowConserved` and `IsProperFlowConserved` are equivalent. -/
theorem isLiteralFlowConserved_iff_isProperFlowConserved {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ}
    (hDistinct : ∀ p ∈ net.odPairs, p.1 ≠ p.2)
    (hNotHub : ∀ p ∈ net.odPairs, p.1 ∉ net.hubs ∧ p.2 ∉ net.hubs)
    (hInterm : ∀ p ∈ net.odPairs, ∀ v : V, v ≠ p.1 → v ≠ p.2 → v ∈ net.hubs)
    (hOrigIn : ∀ p ∈ net.odPairs, net.inArcs p.1 = ∅)
    (hDestOut : ∀ p ∈ net.odPairs, net.outArcs p.2 = ∅) :
    IsLiteralFlowConserved net q F ↔ IsProperFlowConserved net q F := by
  have hZeroIn : ∀ p ∈ net.odPairs, ∑ a ∈ net.inArcs p.1, F p.1 p.2 a = 0 :=
    fun p hp ↦ by simp [hOrigIn p hp]
  have hZeroOut : ∀ p ∈ net.odPairs, ∑ a ∈ net.outArcs p.2, F p.1 p.2 a = 0 :=
    fun p hp ↦ by simp [hDestOut p hp]
  exact ⟨fun hLit ↦ hLit.toIsProperFlowConserved hDistinct hInterm hZeroIn hZeroOut,
    fun hProp ↦ hProp.toIsLiteralFlowConserved hDistinct hNotHub hZeroIn hZeroOut⟩

/-- **Hub Throughput Symmetry**: under `IsLiteralFlowConserved`, aggregate freight outflow and
aggregate freight inflow coincide at every hub `h ∈ net.hubs`. -/
theorem hubOutflowVolume_eq_hubInflowVolume {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ}
    (hLit : IsLiteralFlowConserved net q F) {h : V} (hh : h ∈ net.hubs) :
    hubOutflowVolume net F h = hubInflowVolume net F h := by
  rw [isLiteralFlowConserved_iff] at hLit
  exact hubOutflowVolume_eq_hubInflowVolume_of_isHubFlowBalanced hLit.2.2 hh

/-- Under `IsProperFlowConserved` with hubs disjoint from demand-pair endpoints, aggregate hub
outflow equals aggregate hub inflow at every `h ∈ net.hubs`. -/
theorem IsProperFlowConserved.hubOutflowVolume_eq_hubInflowVolume {net : RelayNetwork V}
    {q : V → V → ℝ} {F : V → V → (V × V) → ℝ}
    (hFlow : IsProperFlowConserved net q F)
    (hNotHub : ∀ p ∈ net.odPairs, p.1 ∉ net.hubs ∧ p.2 ∉ net.hubs)
    {h : V} (hh : h ∈ net.hubs) :
    hubOutflowVolume net F h = hubInflowVolume net F h := by
  rw [isProperFlowConserved_iff] at hFlow
  refine hubOutflowVolume_eq_hubInflowVolume_of_isHubFlowBalanced ?_ hh
  rw [isHubFlowBalanced_iff]
  intro h' hh' p hp
  have hbal := hFlow p hp h'
  have hho : h' ≠ p.1 := fun heq ↦ (hNotHub p hp).1 (heq ▸ hh')
  have hhd : h' ≠ p.2 := fun heq ↦ (hNotHub p hp).2 (heq ▸ hh')
  rw [netNodeFlow_apply, nodeSupply_of_ne hho hhd] at hbal
  linarith

/-- Under `IsHubFlowBalanced`, the hub throughput capacity constraint bounds aggregate hub outflow
and aggregate hub inflow identically. -/
theorem isHubCapSatisfied_iff_hubOutflowVolume_le
    {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}
    {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {t : Fin (K + 1)} {r : PeriodRecourse V} (hBal : IsHubFlowBalanced P.net r.flow) :
    IsHubCapSatisfied P X t r ↔ ∀ h ∈ P.net.hubs,
      hubOutflowVolume P.net r.flow h ≤
        P.periodDays * (contractedHubCap P X h t + r.extraCap h) := by
  rw [isHubCapSatisfied_iff]
  refine forall₂_congr fun h hh ↦ ?_
  rw [hubOutflowVolume_eq_hubInflowVolume_of_isHubFlowBalanced hBal hh]

end FlowAndReachability

/-! ### 3. Standing-assumption-compliant errata counterexamples -/

section ErrataCounterexamples

private lemma hasDirectedPath_of_succ_iter {n : ℕ} {net : RelayNetwork (Fin (n + 1))}
    (hCycle : ∀ i : Fin (n + 1), (i, i + 1) ∈ net.arcs) (u : Fin (n + 1)) :
    ∀ k : ℕ, net.HasDirectedPath u ((· + 1)^[k] u)
  | 0 => net.hasDirectedPath_refl u
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hasDirectedPath_of_succ_iter hCycle u k).trans
      (RelayNetwork.hasDirectedPath_single_of_mem_arcs (hCycle _))

/-! #### 3a. Local spoke recirculation on a strongly connected 6-node relay network -/

/-- Strongly connected 6-node bidirectional two-region relay network on `Fin 6`: regional centers
`{0, 3}`, relay hubs `{1, 2, 4, 5}` partitioned cleanly from regional centers, bidirectional demand
pairs `{(0, 3), (3, 0)}`, and a 12-arc bidirectional relay ring. -/
def erratumRelayNet : RelayNetwork (Fin 6) where
  origins := {0, 3}
  destinations := {0, 3}
  hubs := {1, 2, 4, 5}
  odPairs := {(0, 3), (3, 0)}
  arcs := {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2),
           (3, 4), (4, 3), (4, 5), (5, 4), (5, 0), (0, 5)}

lemma erratumRelayNet_def :
    erratumRelayNet = ⟨{0, 3}, {0, 3}, {1, 2, 4, 5}, {(0, 3), (3, 0)},
      {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2),
       (3, 4), (4, 3), (4, 5), (5, 4), (5, 0), (0, 5)}⟩ := rfl
@[simp, grind =] lemma erratumRelayNet_origins : erratumRelayNet.origins = {0, 3} := rfl
@[simp, grind =] lemma erratumRelayNet_destinations : erratumRelayNet.destinations = {0, 3} := rfl
@[simp, grind =] lemma erratumRelayNet_hubs : erratumRelayNet.hubs = {1, 2, 4, 5} := rfl
@[simp, grind =] lemma erratumRelayNet_odPairs : erratumRelayNet.odPairs = {(0, 3), (3, 0)} := rfl
@[simp, grind =] lemma erratumRelayNet_arcs :
    erratumRelayNet.arcs = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2),
      (3, 4), (4, 3), (4, 5), (5, 4), (5, 0), (0, 5)} := rfl

/-- Endpoint role validity on `erratumRelayNet`. -/
theorem hasEndpointRoles_erratumRelayNet : erratumRelayNet.HasEndpointRoles := by
  rw [RelayNetwork.hasEndpointRoles_iff]; decide

/-- Regional origin/destination centers and logistic hubs partition `Fin 6` disjointly. -/
theorem disjoint_origins_hubs_erratumRelayNet :
    Disjoint erratumRelayNet.origins erratumRelayNet.hubs ∧
      Disjoint erratumRelayNet.destinations erratumRelayNet.hubs ∧
      erratumRelayNet.origins ∪ erratumRelayNet.hubs = Finset.univ := by decide

/-- Strong directed connectivity of `erratumRelayNet`: every vertex reaches every vertex along
directed relay arcs. -/
theorem hasDirectedPath_erratumRelayNet (u v : Fin 6) :
    erratumRelayNet.HasDirectedPath u v := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 6, (· + 1)^[k.val] u = v := by revert u v; decide
  exact hk ▸ hasDirectedPath_of_succ_iter (by decide) u k.val

/-- Uniform `4`-hour arc travel times satisfy single-leg driving-hour compliance (`≤ 5.5` hours) on
`erratumRelayNet`. -/
theorem isRelayCompliant_erratumRelayNet_four :
    erratumRelayNet.IsRelayCompliant 5.5 (fun _ ↦ 4) := by
  rw [RelayNetwork.isRelayCompliant_iff]; intro _ _; norm_num

/-- Relay-compliant base arc travel times on `erratumRelayNet`: `1` hour on short regional
center-to-hub spokes and `5` hours (`≤ 5.5`) on inter-regional hub-to-hub bridge legs
`(1, 2), (2, 1), (4, 5), (5, 4)`. -/
def erratumBaseTime (a : Fin 6 × Fin 6) : ℝ :=
  ((if a = (1, 2) ∨ a = (2, 1) ∨ a = (4, 5) ∨ a = (5, 4) then 5 else 1 : ℕ) : ℝ)

lemma erratumBaseTime_def (a : Fin 6 × Fin 6) :
    erratumBaseTime a =
      ((if a = (1, 2) ∨ a = (2, 1) ∨ a = (4, 5) ∨ a = (5, 4) then 5 else 1 : ℕ) : ℝ) := rfl
@[simp, grind =] lemma erratumBaseTime_apply (a : Fin 6 × Fin 6) :
    erratumBaseTime a =
      ((if a = (1, 2) ∨ a = (2, 1) ∨ a = (4, 5) ∨ a = (5, 4) then 5 else 1 : ℕ) : ℝ) := rfl

/-- `erratumBaseTime` satisfies single-leg relay compliance (`0 < t_a ≤ 5.5` hours) on every arc of
`erratumRelayNet`. -/
theorem isRelayCompliant_erratumRelayNet :
    erratumRelayNet.IsRelayCompliant 5.5 erratumBaseTime := by
  rw [RelayNetwork.isRelayCompliant_iff]
  intro a _
  rw [erratumBaseTime_def]
  split_ifs <;> norm_num

/-- Symmetric positive shipment demand on `erratumRelayNet`: `10` units on both active demand pairs
`(0, 3)` and `(3, 0)`, and `0` elsewhere. -/
def erratumDemand (o d : Fin 6) : ℝ :=
  ((if (o = 0 ∧ d = 3) ∨ (o = 3 ∧ d = 0) then 10 else 0 : ℕ) : ℝ)

lemma erratumDemand_def (o d : Fin 6) :
    erratumDemand o d = ((if (o = 0 ∧ d = 3) ∨ (o = 3 ∧ d = 0) then 10 else 0 : ℕ) : ℝ) := rfl
@[simp, grind =] lemma erratumDemand_apply (o d : Fin 6) :
    erratumDemand o d = ((if (o = 0 ∧ d = 3) ∨ (o = 3 ∧ d = 0) then 10 else 0 : ℕ) : ℝ) := rfl

/-- Every active demand pair in `erratumRelayNet.odPairs` has strictly positive shipment demand
(`10 > 0`). -/
theorem erratumDemand_pos :
    ∀ p ∈ erratumRelayNet.odPairs, 0 < erratumDemand p.1 p.2 := by
  intro p hp
  rw [erratumDemand_def]
  exact_mod_cast (by revert p hp; decide :
    0 < (if (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 0) then 10 else 0))

/-- Local-recirculation multicommodity flow on `erratumRelayNet`: commodity `(0, 3)` circulates
`10` units around disconnected local spoke loops `0 ↔ 1` and `3 ↔ 2`, commodity `(3, 0)` circulates
`10` units around `3 ↔ 4` and `0 ↔ 5`, and all four inter-regional bridge arcs carry `0` flow. -/
def erratumLoopFlow (o d : Fin 6) (a : Fin 6 × Fin 6) : ℝ :=
  ((if (o = 0 ∧ d = 3 ∧ (a = (0, 1) ∨ a = (1, 0) ∨ a = (3, 2) ∨ a = (2, 3))) ∨
       (o = 3 ∧ d = 0 ∧ (a = (3, 4) ∨ a = (4, 3) ∨ a = (0, 5) ∨ a = (5, 0)))
    then 10 else 0 : ℕ) : ℝ)

lemma erratumLoopFlow_def (o d : Fin 6) (a : Fin 6 × Fin 6) :
    erratumLoopFlow o d a =
      ((if (o = 0 ∧ d = 3 ∧ (a = (0, 1) ∨ a = (1, 0) ∨ a = (3, 2) ∨ a = (2, 3))) ∨
           (o = 3 ∧ d = 0 ∧ (a = (3, 4) ∨ a = (4, 3) ∨ a = (0, 5) ∨ a = (5, 0)))
        then 10 else 0 : ℕ) : ℝ) := rfl
@[simp, grind =] lemma erratumLoopFlow_apply (o d : Fin 6) (a : Fin 6 × Fin 6) :
    erratumLoopFlow o d a =
      ((if (o = 0 ∧ d = 3 ∧ (a = (0, 1) ∨ a = (1, 0) ∨ a = (3, 2) ∨ a = (2, 3))) ∨
           (o = 3 ∧ d = 0 ∧ (a = (3, 4) ∨ a = (4, 3) ∨ a = (0, 5) ∨ a = (5, 0)))
        then 10 else 0 : ℕ) : ℝ) := rfl

/-- Nonnegativity of `erratumLoopFlow` across all commodities and arcs. -/
theorem erratumLoopFlow_nonneg (o d : Fin 6) (a : Fin 6 × Fin 6) :
    0 ≤ erratumLoopFlow o d a := Nat.cast_nonneg _

/-- `erratumLoopFlow` satisfies the verbatim printed flow-conservation system
`IsLiteralFlowConserved erratumRelayNet erratumDemand erratumLoopFlow`. -/
theorem isLiteralFlowConserved_erratumLoopFlow :
    IsLiteralFlowConserved erratumRelayNet erratumDemand erratumLoopFlow := by
  rw [isLiteralFlowConserved_iff, isOriginOutflowEq_iff, isDestInflowEq_iff, isHubFlowBalanced_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun h hh p hp ↦ ?_⟩
  · simp_rw [erratumLoopFlow_def, erratumDemand_def, ← Nat.cast_sum]
    exact_mod_cast (by revert p hp; decide)
  · simp_rw [erratumLoopFlow_def, erratumDemand_def, ← Nat.cast_sum]
    exact_mod_cast (by revert p hp; decide)
  · simp_rw [erratumLoopFlow_def, ← Nat.cast_sum]
    exact_mod_cast (by revert h hh p hp; decide)

/-- Despite satisfying `IsLiteralFlowConserved` for `erratumDemand 0 3 = 10`, `erratumLoopFlow`
sends **zero** freight across the regional cut `{0, 1, 5}` separating origin `0` from destination
`3`. -/
theorem sum_erratumBridgeCut_erratumLoopFlow_eq_zero :
    ∑ a ∈ erratumRelayNet.arcs.filter
      (fun a ↦ a.1 ∈ ({0, 1, 5} : Finset (Fin 6)) ∧ a.2 ∉ ({0, 1, 5} : Finset (Fin 6))),
      erratumLoopFlow 0 3 a = 0 := by
  simp_rw [erratumLoopFlow_def, ← Nat.cast_sum]
  exact_mod_cast (by decide)

/-- `erratumLoopFlow` violates full node-balance multicommodity conservation
`IsProperFlowConserved` because net node flow of commodity `(0, 3)` at origin `0` is `10 - 10 = 0`
rather than `10`. -/
theorem not_isProperFlowConserved_erratumLoopFlow :
    ¬ IsProperFlowConserved erratumRelayNet erratumDemand erratumLoopFlow := by
  intro hProp
  have hp : ((0 : Fin 6), (3 : Fin 6)) ∈ erratumRelayNet.odPairs := by decide
  have hGe := hProp.cut_outflow_ge_demand hp (fun a _ ↦ erratumLoopFlow_nonneg 0 3 a)
    (S := ({0, 1, 5} : Finset (Fin 6))) (by decide) (by decide)
  rw [sum_erratumBridgeCut_erratumLoopFlow_eq_zero] at hGe
  norm_num at hGe

/-- Two-season (`K = 1`), two-level (`L = 1`) stochastic hub capacity program built on
`erratumRelayNet` with strictly positive costs, strictly positive active demands, positive period
duration, valid probability weights, and `5.5`-hour relay-compliant arc travel times. -/
def erratumProgram : HubCapacityProgram (Fin 6) 1 1 (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) where
  net := erratumRelayNet
  demand _ _ _ := erratumDemand
  travelTime _ _ _ := erratumBaseTime
  hubCost _ _ l₂ := if l₂ = 0 then 1 else 2
  flowUnitCost := 1
  extraCapPenalty _ := 20
  hubCap _ l := if l = 0 then 0 else 10
  periodDays := 1
  prob _ _ := 1

lemma erratumProgram_def :
    erratumProgram = ⟨erratumRelayNet, fun _ _ _ ↦ erratumDemand, fun _ _ _ ↦ erratumBaseTime,
      fun _ _ l₂ ↦ if l₂ = 0 then 1 else 2, 1, fun _ ↦ 20,
      fun _ l ↦ if l = 0 then 0 else 10, 1, fun _ _ ↦ 1⟩ := rfl
@[simp, grind =] lemma erratumProgram_net : erratumProgram.net = erratumRelayNet := rfl
@[simp, grind =] lemma erratumProgram_demand (t : Fin 2) (φ ω : Fin 1) :
    erratumProgram.demand t φ ω = erratumDemand := rfl
@[simp, grind =] lemma erratumProgram_travelTime (t : Fin 2) (φ ω : Fin 1) :
    erratumProgram.travelTime t φ ω = erratumBaseTime := rfl
@[simp, grind =] lemma erratumProgram_hubCost (h : Fin 6) (l₁ l₂ : Fin 2) :
    erratumProgram.hubCost h l₁ l₂ = if l₂ = 0 then 1 else 2 := rfl
@[simp, grind =] lemma erratumProgram_flowUnitCost : erratumProgram.flowUnitCost = 1 := rfl
@[simp, grind =] lemma erratumProgram_extraCapPenalty (h : Fin 6) :
    erratumProgram.extraCapPenalty h = 20 := rfl
@[simp, grind =] lemma erratumProgram_hubCap (h : Fin 6) (l : Fin 2) :
    erratumProgram.hubCap h l = if l = 0 then 0 else 10 := rfl
@[simp, grind =] lemma erratumProgram_periodDays : erratumProgram.periodDays = 1 := rfl
@[simp, grind =] lemma erratumProgram_prob (t : Fin 2) (ω : Fin 1) :
    erratumProgram.prob t ω = 1 := rfl

/-- Valid season probability weights on `erratumProgram`. -/
theorem hasSeasonProbWeights_erratumProgram : erratumProgram.HasSeasonProbWeights := by
  rw [HubCapacityProgram.hasSeasonProbWeights_iff]
  intro t; rw [Optimization.isProbWeights_iff]; simp

/-- Standing positivity and relay-compliance assumptions satisfied by `erratumProgram`. -/
theorem erratumProgram_standing_assumptions :
    erratumProgram.HasSeasonProbWeights ∧
      erratumProgram.net.HasEndpointRoles ∧
      (∀ t φ ω, erratumProgram.net.IsRelayCompliant 5.5 (erratumProgram.travelTime t φ ω)) ∧
      (∀ t φ ω, ∀ p ∈ erratumProgram.net.odPairs, 0 < erratumProgram.demand t φ ω p.1 p.2) ∧
      0 < erratumProgram.flowUnitCost ∧
      0 < erratumProgram.periodDays ∧
      (∀ h, 0 < erratumProgram.extraCapPenalty h) ∧
      (∀ h l₁ l₂, 0 < erratumProgram.hubCost h l₁ l₂) := by
  refine ⟨hasSeasonProbWeights_erratumProgram, hasEndpointRoles_erratumRelayNet,
    fun _ _ _ ↦ isRelayCompliant_erratumRelayNet, fun _ _ _ ↦ erratumDemand_pos,
    by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ _ l₂ ↦ ?_⟩
  rw [erratumProgram_hubCost]; split_ifs <;> norm_num

/-- First-stage schedule deploying modular capacity level `1` (`10` units) at every hub across both
planning seasons of `erratumProgram`. -/
def erratumSchedule : Fin 6 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  transitionOfTrajectory erratumProgram.net (fun _ _ ↦ 1)

lemma erratumSchedule_def :
    erratumSchedule = transitionOfTrajectory erratumProgram.net (fun _ _ ↦ 1) := rfl

/-- Second-stage recourse plan routing `erratumLoopFlow` with zero extra hub capacity. -/
def erratumLiteralRecourse : RecoursePlan (Fin 6) 1 (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) :=
  ⟨fun _ _ _ ↦ erratumLoopFlow, fun _ _ _ _ ↦ 0⟩

lemma erratumLiteralRecourse_def :
    erratumLiteralRecourse = ⟨fun _ _ _ ↦ erratumLoopFlow, fun _ _ _ _ ↦ 0⟩ := rfl
@[simp, grind =] lemma erratumLiteralRecourse_flow (t : Fin 2) (φ ω : Fin 1) :
    erratumLiteralRecourse.flow t φ ω = erratumLoopFlow := rfl
@[simp, grind =] lemma erratumLiteralRecourse_extraCap (t : Fin 2) (φ ω : Fin 1) (h : Fin 6) :
    erratumLiteralRecourse.extraCap t φ ω h = 0 := rfl

/-- Genuine end-to-end relay flow on `erratumRelayNet`: routes `10` units of `(0, 3)` along
`0 → 1 → 2 → 3` and `10` units of `(3, 0)` along `3 → 4 → 5 → 0`. -/
def erratumProperFlow (o d : Fin 6) (a : Fin 6 × Fin 6) : ℝ :=
  ((if (o = 0 ∧ d = 3 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 3))) ∨
       (o = 3 ∧ d = 0 ∧ (a = (3, 4) ∨ a = (4, 5) ∨ a = (5, 0)))
    then 10 else 0 : ℕ) : ℝ)

lemma erratumProperFlow_def (o d : Fin 6) (a : Fin 6 × Fin 6) :
    erratumProperFlow o d a =
      ((if (o = 0 ∧ d = 3 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 3))) ∨
           (o = 3 ∧ d = 0 ∧ (a = (3, 4) ∨ a = (4, 5) ∨ a = (5, 0)))
        then 10 else 0 : ℕ) : ℝ) := rfl
@[simp, grind =] lemma erratumProperFlow_apply (o d : Fin 6) (a : Fin 6 × Fin 6) :
    erratumProperFlow o d a =
      ((if (o = 0 ∧ d = 3 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 3))) ∨
           (o = 3 ∧ d = 0 ∧ (a = (3, 4) ∨ a = (4, 5) ∨ a = (5, 0)))
        then 10 else 0 : ℕ) : ℝ) := rfl

/-- Genuine end-to-end recourse plan routing `erratumProperFlow` with zero extra hub capacity. -/
def erratumProperRecourse : RecoursePlan (Fin 6) 1 (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) :=
  ⟨fun _ _ _ ↦ erratumProperFlow, fun _ _ _ _ ↦ 0⟩

lemma erratumProperRecourse_def :
    erratumProperRecourse = ⟨fun _ _ _ ↦ erratumProperFlow, fun _ _ _ _ ↦ 0⟩ := rfl
@[simp, grind =] lemma erratumProperRecourse_flow (t : Fin 2) (φ ω : Fin 1) :
    erratumProperRecourse.flow t φ ω = erratumProperFlow := rfl
@[simp, grind =] lemma erratumProperRecourse_extraCap (t : Fin 2) (φ ω : Fin 1) (h : Fin 6) :
    erratumProperRecourse.extraCap t φ ω h = 0 := rfl

/-- `(erratumSchedule, erratumLiteralRecourse)` is feasible for the verbatim two-stage model
`IsLiteralMSHCRPFeasible` while routing zero flow across the inter-regional bridge cut. -/
theorem isLiteralMSHCRPFeasible_erratumLiteralRecourse :
    IsLiteralMSHCRPFeasible erratumProgram erratumSchedule erratumLiteralRecourse := by
  rw [isLiteralMSHCRPFeasible_iff, erratumSchedule_def]
  refine ⟨isFirstStageFeasible_transitionOfTrajectory erratumProgram.net _, fun t φ ω ↦ ?_⟩
  rw [isPeriodLiteralFeasible_iff]
  refine ⟨isLiteralFlowConserved_erratumLoopFlow, ?_, ?_⟩
  · rw [isHubCapSatisfied_iff]
    intro h hh
    rw [contractedHubCap_transitionOfTrajectory erratumProgram (fun _ _ ↦ 1) hh t]
    have hCap : erratumProgram.periodDays *
        (erratumProgram.hubCap h 1 + (erratumLiteralRecourse.atPeriod t φ ω).extraCap h) =
        ((10 : ℕ) : ℝ) := by simp
    rw [hCap, hubInflowVolume_apply]
    clear hCap
    simp only [RecoursePlan.atPeriod_flow, erratumLiteralRecourse_flow, erratumProgram_net]
    simp_rw [erratumLoopFlow_def, ← Nat.cast_sum]
    exact_mod_cast (by revert h hh; decide)
  · rw [isPeriodRecourseNonneg_iff]
    exact ⟨fun _ _ a _ ↦ erratumLoopFlow_nonneg _ _ a, fun _ _ ↦ le_rfl⟩

/-- `(erratumSchedule, erratumProperRecourse)` is feasible for the proper node-balance two-stage
model `IsMSHCRPFeasible`, confirming non-vacuity of `erratumProgram`. -/
theorem isMSHCRPFeasible_erratumProperRecourse :
    IsMSHCRPFeasible erratumProgram erratumSchedule erratumProperRecourse := by
  rw [isMSHCRPFeasible_iff, erratumSchedule_def]
  refine ⟨isFirstStageFeasible_transitionOfTrajectory erratumProgram.net _, fun t φ ω ↦ ?_⟩
  rw [isPeriodProperFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isProperFlowConserved_iff]
    intro p hp v
    simp only [RecoursePlan.atPeriod_flow, erratumProperRecourse_flow, erratumProgram_demand,
      netNodeFlow_apply, nodeSupply_apply, erratumProgram_net]
    simp_rw [erratumProperFlow_def, erratumDemand_def, ← Nat.cast_sum]
    have hZ := (by revert p hp v; decide :
      (∑ a ∈ erratumRelayNet.outArcs v,
        (if (p.1 = 0 ∧ p.2 = 3 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 3))) ∨
            (p.1 = 3 ∧ p.2 = 0 ∧ (a = (3, 4) ∨ a = (4, 5) ∨ a = (5, 0))) then 10 else 0 : ℕ) : ℤ) -
      (∑ a ∈ erratumRelayNet.inArcs v,
        (if (p.1 = 0 ∧ p.2 = 3 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 3))) ∨
            (p.1 = 3 ∧ p.2 = 0 ∧ (a = (3, 4) ∨ a = (4, 5) ∨ a = (5, 0))) then 10 else 0 : ℕ) : ℤ) =
      (if v = p.1 then (if (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 0) then 10 else 0 : ℤ) else 0) -
      (if v = p.2 then (if (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 0) then 10 else 0 : ℤ) else 0))
    have hR := congr_arg (Int.cast : ℤ → ℝ) hZ
    push_cast at hR
    simpa using hR
  · rw [isHubCapSatisfied_iff]
    intro h hh
    rw [contractedHubCap_transitionOfTrajectory erratumProgram (fun _ _ ↦ 1) hh t]
    have hCap : erratumProgram.periodDays *
        (erratumProgram.hubCap h 1 + (erratumProperRecourse.atPeriod t φ ω).extraCap h) =
        ((10 : ℕ) : ℝ) := by simp
    rw [hCap, hubInflowVolume_apply]
    clear hCap
    simp only [RecoursePlan.atPeriod_flow, erratumProperRecourse_flow, erratumProgram_net]
    simp_rw [erratumProperFlow_def, ← Nat.cast_sum]
    exact_mod_cast (by revert h hh; decide)
  · rw [isPeriodRecourseNonneg_iff]
    exact ⟨fun _ _ _ _ ↦ Nat.cast_nonneg _, fun _ _ ↦ le_rfl⟩

/-- Every `IsMSHCRPFeasible` solution of `erratumProgram` must route at least `10` units of
commodity `(0, 3)` across the inter-regional cut `{0, 1, 5}` in every season, period, and
scenario. -/
theorem bridge_cut_flow_ge_ten_of_isMSHCRPFeasible
    {X : Fin 6 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    {rec : RecoursePlan (Fin 6) 1 (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)}
    (hFeas : IsMSHCRPFeasible erratumProgram X rec) (t : Fin 2) (φ ω : Fin 1) :
    10 ≤ ∑ a ∈ erratumRelayNet.arcs.filter
      (fun a ↦ a.1 ∈ ({0, 1, 5} : Finset (Fin 6)) ∧ a.2 ∉ ({0, 1, 5} : Finset (Fin 6))),
      rec.flow t φ ω 0 3 a := by
  rw [isMSHCRPFeasible_iff] at hFeas
  have hPer := hFeas.2 t φ ω
  rw [isPeriodProperFeasible_iff] at hPer
  rcases hPer with ⟨hFlow, _, hNn⟩
  rw [isPeriodRecourseNonneg_iff] at hNn
  have hp : ((0 : Fin 6), (3 : Fin 6)) ∈ erratumProgram.net.odPairs := by decide
  have hCut := hFlow.cut_outflow_ge_demand hp (hNn.1 _ hp)
    (S := ({0, 1, 5} : Finset (Fin 6))) (by decide) (by decide)
  simpa using hCut

private lemma totalObjective_erratumLiteralRecourse_eq :
    totalObjective erratumProgram erratumSchedule erratumLiteralRecourse = 176 := by
  rw [totalObjective_apply, erratumSchedule_def,
    firstStageHubCost_transitionOfTrajectory erratumProgram (fun _ _ ↦ 1)]
  have hHub : ∑ h ∈ erratumProgram.net.hubs,
      (erratumProgram.hubCost h 0 1 + ∑ s : Fin 1, erratumProgram.hubCost h 1 1) = 16 := by
    simp; norm_num
  have hTrans : ∀ t φ ω, periodTransportCost erratumProgram t φ ω erratumLoopFlow = 80 := by
    intro t φ ω
    rw [periodTransportCost_apply]
    simp only [erratumProgram_flowUnitCost, one_mul, erratumProgram_travelTime, erratumProgram_net]
    simp_rw [erratumBaseTime_def, erratumLoopFlow_def, ← Nat.cast_mul, ← Nat.cast_sum]
    exact_mod_cast (by decide)
  rw [hHub, expectedSecondStageCost_apply, Fin.sum_univ_two]
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [erratumProgram_prob, one_mul, periodRecourseCost_apply, RecoursePlan.atPeriod_flow,
    RecoursePlan.atPeriod_extraCap, erratumLiteralRecourse_flow, hTrans, periodExtraCapCost_apply,
    erratumLiteralRecourse_extraCap, mul_zero, Finset.sum_const_zero, add_zero]
  norm_num

private lemma bridge_cut_cost_ge_fifty {F : Fin 6 → Fin 6 → (Fin 6 × Fin 6) → ℝ}
    (hNn : ∀ p ∈ erratumRelayNet.odPairs, ∀ a ∈ erratumRelayNet.arcs, 0 ≤ F p.1 p.2 a)
    {p₀ : Fin 6 × Fin 6} (hp₀ : p₀ ∈ erratumRelayNet.odPairs)
    {cut : Finset (Fin 6 × Fin 6)} (hCutSub : cut ⊆ erratumRelayNet.arcs)
    (hCutTime : ∀ a ∈ cut, erratumBaseTime a = 5) (hCutFlow : 10 ≤ ∑ a ∈ cut, F p₀.1 p₀.2 a) :
    50 ≤ ∑ a ∈ cut, ∑ p ∈ erratumRelayNet.odPairs, erratumBaseTime a * F p.1 p.2 a := by
  calc (50 : ℝ) = 5 * 10 := by norm_num
    _ ≤ 5 * ∑ a ∈ cut, F p₀.1 p₀.2 a := mul_le_mul_of_nonneg_left hCutFlow (by norm_num)
    _ = ∑ a ∈ cut, 5 * F p₀.1 p₀.2 a := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ cut, ∑ p ∈ erratumRelayNet.odPairs, erratumBaseTime a * F p.1 p.2 a := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hSingle := Finset.single_le_sum (f := fun p : Fin 6 × Fin 6 ↦
          erratumBaseTime a * F p.1 p.2 a)
          (fun p hp ↦ mul_nonneg (by rw [hCutTime a ha]; norm_num) (hNn p hp a (hCutSub ha))) hp₀
        exact (by rw [hCutTime a ha] : 5 * F p₀.1 p₀.2 a = _).trans_le hSingle

/-- **Strict Optimal-Value Separation**: the verbatim-feasible solution
`(erratumSchedule, erratumLiteralRecourse)` achieves total objective `176`, whereas every proper
node-balance feasible solution `(X, rec)` (`IsMSHCRPFeasible erratumProgram X rec`) incurs total
objective at least `208` (`176 < totalObjective erratumProgram X rec`). -/
theorem strict_objective_gap_erratumProgram
    {X : Fin 6 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    {rec : RecoursePlan (Fin 6) 1 (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)}
    (hFeas : IsMSHCRPFeasible erratumProgram X rec) :
    totalObjective erratumProgram erratumSchedule erratumLiteralRecourse <
      totalObjective erratumProgram X rec := by
  rw [totalObjective_erratumLiteralRecourse_eq, totalObjective_apply]
  have hLP := hFeas.1.toLPFeasible
  rw [isFirstStageLPFeasible_iff] at hLP
  rcases hLP with ⟨hXNn, _, hSingle, _⟩
  rw [isSingleStrategyPerSeason_iff] at hSingle
  have hFirstGe : 8 ≤ firstStageHubCost erratumProgram X := by
    rw [firstStageHubCost_apply]
    have hPerSeason : ∀ t : Fin 2, 4 ≤ ∑ h ∈ erratumProgram.net.hubs,
        ∑ l₁ : Fin 2, ∑ l₂ : Fin 2, erratumProgram.hubCost h l₁ l₂ * X h l₁ l₂ t := by
      intro t
      have hcard : (erratumProgram.net.hubs.card : ℝ) = 4 :=
        by exact_mod_cast (by decide : erratumProgram.net.hubs.card = 4)
      calc (4 : ℝ) = ∑ _ ∈ erratumProgram.net.hubs, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        _ ≤ _ := Finset.sum_le_sum fun h hh ↦ by
            rw [← hSingle h hh t]
            refine Finset.sum_le_sum fun l₁ _ ↦ Finset.sum_le_sum fun l₂ _ ↦ ?_
            have hc : (1 : ℝ) ≤ erratumProgram.hubCost h l₁ l₂ := by
              rw [erratumProgram_hubCost]; split_ifs <;> norm_num
            simpa using mul_le_mul_of_nonneg_right hc (hXNn h hh l₁ l₂ t)
    calc (8 : ℝ) = ∑ _ : Fin 2, (4 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hPerSeason t
  have hSecondGe : 200 ≤ expectedSecondStageCost erratumProgram rec := by
    rw [expectedSecondStageCost_apply]
    have hPerSeason : ∀ t : Fin 2, 100 ≤ ∑ ω : Fin 1, ∑ φ : Fin 1,
        erratumProgram.prob t ω * periodRecourseCost erratumProgram t φ ω (rec.atPeriod t φ ω) := by
      intro t
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [erratumProgram_prob, one_mul, periodRecourseCost_apply,
        RecoursePlan.atPeriod_flow, RecoursePlan.atPeriod_extraCap]
      have hPer := (isMSHCRPFeasible_iff.mp hFeas).2 t 0 0
      rw [isPeriodProperFeasible_iff] at hPer
      rcases hPer with ⟨hFlow, _, hNn⟩
      rw [isPeriodRecourseNonneg_iff] at hNn
      simp only [erratumProgram_net, RecoursePlan.atPeriod_flow,
        RecoursePlan.atPeriod_extraCap] at hNn
      have hExtraNn : 0 ≤ periodExtraCapCost erratumProgram (rec.extraCap t 0 0) := by
        rw [periodExtraCapCost_apply]
        exact Finset.sum_nonneg fun h hh ↦ mul_nonneg (by simp) (hNn.2 h hh)
      let cutAB := erratumRelayNet.arcs.filter
        (fun a ↦ a.1 ∈ ({0, 1, 5} : Finset (Fin 6)) ∧ a.2 ∉ ({0, 1, 5} : Finset (Fin 6)))
      let cutBA := erratumRelayNet.arcs.filter
        (fun a ↦ a.1 ∈ ({2, 3, 4} : Finset (Fin 6)) ∧ a.2 ∉ ({2, 3, 4} : Finset (Fin 6)))
      have hCutABEq : cutAB = {(1, 2), (5, 4)} := by decide
      have hCutBAEq : cutBA = {(2, 1), (4, 5)} := by decide
      have hDisj : Disjoint cutAB cutBA := by rw [hCutABEq, hCutBAEq]; decide
      have hSub : cutAB ∪ cutBA ⊆ erratumRelayNet.arcs :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hCut03 : 10 ≤ ∑ a ∈ cutAB, rec.flow t 0 0 0 3 a :=
        bridge_cut_flow_ge_ten_of_isMSHCRPFeasible hFeas t 0 0
      have hCut30 : 10 ≤ ∑ a ∈ cutBA, rec.flow t 0 0 3 0 a := by
        have hp30 : ((3 : Fin 6), (0 : Fin 6)) ∈ erratumProgram.net.odPairs := by decide
        simpa [cutBA] using hFlow.cut_outflow_ge_demand hp30 (hNn.1 _ hp30)
          (S := ({2, 3, 4} : Finset (Fin 6))) (by decide) (by decide)
      have hABGe := bridge_cut_cost_ge_fifty hNn.1 (p₀ := (0, 3)) (by decide)
        (cut := cutAB) (Finset.filter_subset _ _)
        (fun a ha ↦ by rw [hCutABEq] at ha; fin_cases ha <;> norm_num) hCut03
      have hBAGe := bridge_cut_cost_ge_fifty hNn.1 (p₀ := (3, 0)) (by decide)
        (cut := cutBA) (Finset.filter_subset _ _)
        (fun a ha ↦ by rw [hCutBAEq] at ha; fin_cases ha <;> norm_num) hCut30
      have hTransGe : 100 ≤ periodTransportCost erratumProgram t 0 0 (rec.flow t 0 0) := by
        rw [periodTransportCost_apply]
        simp only [erratumProgram_flowUnitCost, one_mul, erratumProgram_travelTime,
          erratumProgram_net]
        have hUnionLe := Finset.sum_le_sum_of_subset_of_nonneg hSub fun a ha _ ↦
          Finset.sum_nonneg fun p hp ↦
            mul_nonneg (isRelayCompliant_erratumRelayNet.baseTime_pos ha).le (hNn.1 p hp a ha)
        rw [Finset.sum_union hDisj] at hUnionLe
        linarith
      linarith
    calc (200 : ℝ) = ∑ _ : Fin 2, (100 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hPerSeason t
  linarith

/-! #### 3b. Acyclic non-hub regional-center leakage without endpoint recirculation -/

/-- Strongly connected 8-node four-region bidirectional relay ring on `Fin 8`: regional centers
`{0, 2, 4, 6}`, logistic hubs `{1, 3, 5, 7}` alternating around an 8-cycle, and bidirectional
demand pairs `{(0, 4), (4, 0)}`. -/
def erratumMultiRegionNet : RelayNetwork (Fin 8) where
  origins := {0, 2, 4, 6}
  destinations := {0, 2, 4, 6}
  hubs := {1, 3, 5, 7}
  odPairs := {(0, 4), (4, 0)}
  arcs := {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3),
           (4, 5), (5, 4), (5, 6), (6, 5), (6, 7), (7, 6), (7, 0), (0, 7)}

lemma erratumMultiRegionNet_def :
    erratumMultiRegionNet = ⟨{0, 2, 4, 6}, {0, 2, 4, 6}, {1, 3, 5, 7}, {(0, 4), (4, 0)},
      {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3),
       (4, 5), (5, 4), (5, 6), (6, 5), (6, 7), (7, 6), (7, 0), (0, 7)}⟩ := rfl
@[simp, grind =] lemma erratumMultiRegionNet_origins :
    erratumMultiRegionNet.origins = ({0, 2, 4, 6} : Finset (Fin 8)) := rfl
@[simp, grind =] lemma erratumMultiRegionNet_destinations :
    erratumMultiRegionNet.destinations = ({0, 2, 4, 6} : Finset (Fin 8)) := rfl
@[simp, grind =] lemma erratumMultiRegionNet_hubs :
    erratumMultiRegionNet.hubs = ({1, 3, 5, 7} : Finset (Fin 8)) := rfl
@[simp, grind =] lemma erratumMultiRegionNet_odPairs :
    erratumMultiRegionNet.odPairs = ({(0, 4), (4, 0)} : Finset (Fin 8 × Fin 8)) := rfl
@[simp, grind =] lemma erratumMultiRegionNet_arcs :
    erratumMultiRegionNet.arcs = ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3),
      (4, 5), (5, 4), (5, 6), (6, 5), (6, 7), (7, 6), (7, 0), (0, 7)} :
      Finset (Fin 8 × Fin 8)) := rfl

/-- Positive shipment demand on `erratumMultiRegionNet`: `10` units on `(0, 4)` and `(4, 0)`. -/
def erratumMultiRegionDemand (o d : Fin 8) : ℝ :=
  ((if (o = 0 ∧ d = 4) ∨ (o = 4 ∧ d = 0) then 10 else 0 : ℕ) : ℝ)

lemma erratumMultiRegionDemand_def (o d : Fin 8) :
    erratumMultiRegionDemand o d =
      ((if (o = 0 ∧ d = 4) ∨ (o = 4 ∧ d = 0) then 10 else 0 : ℕ) : ℝ) := rfl
@[simp, grind =] lemma erratumMultiRegionDemand_apply (o d : Fin 8) :
    erratumMultiRegionDemand o d =
      ((if (o = 0 ∧ d = 4) ∨ (o = 4 ∧ d = 0) then 10 else 0 : ℕ) : ℝ) := rfl

/-- Acyclic non-hub leakage flow on `erratumMultiRegionNet`: commodity `(0, 4)` sends `10` units
along `0 → 1 → 2` (absorbed at non-hub regional center `2`) and `10` units along `6 → 5 → 4`
(injected at non-hub regional center `6`), with zero inflow at origin `0` and zero outflow at
destination `4`. -/
def erratumLeakageFlow (o d : Fin 8) (a : Fin 8 × Fin 8) : ℝ :=
  ((if (o = 0 ∧ d = 4 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (6, 5) ∨ a = (5, 4))) ∨
       (o = 4 ∧ d = 0 ∧ (a = (4, 3) ∨ a = (3, 2) ∨ a = (6, 7) ∨ a = (7, 0)))
    then 10 else 0 : ℕ) : ℝ)

lemma erratumLeakageFlow_def (o d : Fin 8) (a : Fin 8 × Fin 8) :
    erratumLeakageFlow o d a =
      ((if (o = 0 ∧ d = 4 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (6, 5) ∨ a = (5, 4))) ∨
           (o = 4 ∧ d = 0 ∧ (a = (4, 3) ∨ a = (3, 2) ∨ a = (6, 7) ∨ a = (7, 0)))
        then 10 else 0 : ℕ) : ℝ) := rfl
@[simp, grind =] lemma erratumLeakageFlow_apply (o d : Fin 8) (a : Fin 8 × Fin 8) :
    erratumLeakageFlow o d a =
      ((if (o = 0 ∧ d = 4 ∧ (a = (0, 1) ∨ a = (1, 2) ∨ a = (6, 5) ∨ a = (5, 4))) ∨
           (o = 4 ∧ d = 0 ∧ (a = (4, 3) ∨ a = (3, 2) ∨ a = (6, 7) ∨ a = (7, 0)))
        then 10 else 0 : ℕ) : ℝ) := rfl

/-- `erratumMultiRegionNet` is strongly connected, relay-compliant at `4 ≤ 5.5` hours, and
satisfies `HasEndpointRoles` with hubs disjoint from regional centers. -/
theorem standing_assumptions_erratumMultiRegionNet :
    erratumMultiRegionNet.HasEndpointRoles ∧
      Disjoint erratumMultiRegionNet.origins erratumMultiRegionNet.hubs ∧
      erratumMultiRegionNet.IsRelayCompliant 5.5 (fun _ ↦ 4) ∧
      ∀ u v : Fin 8, erratumMultiRegionNet.HasDirectedPath u v :=
  ⟨by rw [RelayNetwork.hasEndpointRoles_iff]; decide, by decide,
    by rw [RelayNetwork.isRelayCompliant_iff]; intro _ _; norm_num, fun u v ↦ by
      obtain ⟨k, hk⟩ : ∃ k : Fin 8, (· + 1)^[k.val] u = v := by revert u v; decide
      exact hk ▸ hasDirectedPath_of_succ_iter (by decide) u k.val⟩

/-- `erratumLeakageFlow` satisfies `IsLiteralFlowConserved` **and** has zero inflow at commodity
origins and zero outflow at commodity destinations. -/
theorem isLiteralFlowConserved_erratumLeakageFlow :
    IsLiteralFlowConserved erratumMultiRegionNet erratumMultiRegionDemand erratumLeakageFlow ∧
      (∀ p ∈ erratumMultiRegionNet.odPairs,
        ∀ a ∈ erratumMultiRegionNet.inArcs p.1, erratumLeakageFlow p.1 p.2 a = 0) ∧
      (∀ p ∈ erratumMultiRegionNet.odPairs,
        ∀ a ∈ erratumMultiRegionNet.outArcs p.2, erratumLeakageFlow p.1 p.2 a = 0) := by
  rw [isLiteralFlowConserved_iff, isOriginOutflowEq_iff, isDestInflowEq_iff, isHubFlowBalanced_iff]
  refine ⟨⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun h hh p hp ↦ ?_⟩,
    fun p hp a ha ↦ ?_, fun p hp a ha ↦ ?_⟩
  · simp_rw [erratumLeakageFlow_def, erratumMultiRegionDemand_def, ← Nat.cast_sum]
    exact_mod_cast (by revert p hp; decide)
  · simp_rw [erratumLeakageFlow_def, erratumMultiRegionDemand_def, ← Nat.cast_sum]
    exact_mod_cast (by revert p hp; decide)
  · simp_rw [erratumLeakageFlow_def, ← Nat.cast_sum]
    exact_mod_cast (by revert h hh p hp; decide)
  · rw [erratumLeakageFlow_def]; exact_mod_cast (by revert p hp a ha; decide)
  · rw [erratumLeakageFlow_def]; exact_mod_cast (by revert p hp a ha; decide)

/-- Even with zero origin inflow and zero destination outflow, `erratumLeakageFlow` violates
`IsProperFlowConserved` because intermediate non-hub regional centers `2, 6 ∉ hubs` are left
unconstrained, routing zero flow across the cut `{0, 1, 2, 7}` separating `0` from `4`. -/
theorem not_isProperFlowConserved_erratumLeakageFlow :
    (∑ a ∈ erratumMultiRegionNet.arcs.filter
      (fun a ↦ a.1 ∈ ({0, 1, 2, 7} : Finset (Fin 8)) ∧ a.2 ∉ ({0, 1, 2, 7} : Finset (Fin 8))),
      erratumLeakageFlow 0 4 a = 0) ∧
    ¬ IsProperFlowConserved erratumMultiRegionNet erratumMultiRegionDemand erratumLeakageFlow := by
  have hZeroCut : ∑ a ∈ erratumMultiRegionNet.arcs.filter
      (fun a ↦ a.1 ∈ ({0, 1, 2, 7} : Finset (Fin 8)) ∧ a.2 ∉ ({0, 1, 2, 7} : Finset (Fin 8))),
      erratumLeakageFlow 0 4 a = 0 := by
    simp_rw [erratumLeakageFlow_def, ← Nat.cast_sum]
    exact_mod_cast (by decide)
  refine ⟨hZeroCut, fun hProp ↦ ?_⟩
  have hp : ((0 : Fin 8), (4 : Fin 8)) ∈ erratumMultiRegionNet.odPairs := by decide
  have hGe := hProp.cut_outflow_ge_demand hp (fun _ _ ↦ Nat.cast_nonneg _)
    (S := ({0, 1, 2, 7} : Finset (Fin 8))) (by decide) (by decide)
  rw [hZeroCut] at hGe
  norm_num at hGe

end ErrataCounterexamples

end Papers.arxiv_2406_16010
