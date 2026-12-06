module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming

import Mathlib.Tactic.Linarith

/-!
# Pricing Acceleration Strategies

Formalization under standard Lean axioms of the pricing acceleration strategies from Section 5.4
of Hagn, Kolisch, Dall'Olio, and Weltge
(`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.routeStepRecords_qTime_ordered`: strictly increasing `qTime` step
  records lying in `(leaveTime, returnTime]`.
- `Papers.arxiv_2405_20912.leaveTimeContainer`,
  `Papers.arxiv_2405_20912.container_search_exactness`,
  `Papers.arxiv_2405_20912.container_first_hit_exactness`: containerized initial-label
  pricing search and sequential first-hit stopping exactness.
- `Papers.arxiv_2405_20912.RouteUsesArcSubset`,
  `Papers.arxiv_2405_20912.deltaLargestDualArcs`,
  `Papers.arxiv_2405_20912.delta_arc_fallback_exactness`: $\Delta$-largest-dual outgoing-arc
  restriction with full-graph fallback preserving exact pricing optimality.
- `Papers.arxiv_2405_20912.IsFeasibleRelaxedRoute`,
  `Papers.arxiv_2405_20912.relaxedWalkReducedCost`,
  `Papers.arxiv_2405_20912.IsCriticalElementary`,
  `Papers.arxiv_2405_20912.dssr_exactness_of_elementary`,
  `Papers.arxiv_2405_20912.dssr_nonneg_of_opt_elementary`: Decremental State Space Relaxation
  (DSSR) critical-vertex augmentation and exactness on elementary optimal relaxed routes.

## Source correspondence

- `sections/solution_approach.tex` (Section 5.4, `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Section 5.4: Container Search, $\Delta$-Arc Fallback, and DSSR -/

section AccelerationStrategies

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

private lemma evalTaskSteps_qTime_chain (q : Fin P.numProfiles)
    (st : StochasticTravelModel.PathTimingState P) (tasks : List (Fin P.numTasks)) :
    (∀ rec ∈ (M.evalTaskSteps q st tasks).1, st.qTime < rec.qTime) ∧
      ((M.evalTaskSteps q st tasks).1.map StochasticTravelModel.TaskStepRecord.qTime).IsChain
        (· < ·) := by
  induction tasks generalizing st with
  | nil => simp
  | cons i rest ih =>
    simp only [StochasticTravelModel.evalTaskSteps_cons, List.map_cons]
    have hstep := M.stepTimingState_qTime_gt q st i
    obtain ⟨hmem, hchain⟩ := ih (M.stepTimingState q st i)
    refine ⟨fun rec hrec ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hrec with rfl | hrest
      · exact hstep
      · exact hstep.trans (hmem rec hrest)
    · cases hrecs : (M.evalTaskSteps q (M.stepTimingState q st i) rest).1 with
      | nil => simp
      | cons hd tl =>
        rw [hrecs, List.map_cons] at hchain
        exact List.isChain_cons_cons.mpr ⟨hmem hd (by simp [hrecs]), hchain⟩

private lemma evalTaskSteps_last_qTime_le_final (q : Fin P.numProfiles)
    (st : StochasticTravelModel.PathTimingState P) (tasks : List (Fin P.numTasks)) :
    ∀ rec ∈ (M.evalTaskSteps q st tasks).1,
      rec.qTime ≤ (M.evalTaskSteps q st tasks).2.qTime := by
  induction tasks generalizing st with
  | nil => intro _ h; simp at h
  | cons i rest ih =>
    intro rec hrec
    rw [StochasticTravelModel.evalTaskSteps_cons, List.mem_cons] at hrec
    rw [StochasticTravelModel.evalTaskSteps_cons]
    rcases hrec with rfl | hrest
    · exact M.evalTaskSteps_qTime_le_final q (M.stepTimingState q st i) rest
    · exact ih (M.stepTimingState q st i) rec hrest

/-- Every `TeamRoute` has strictly increasing `qTime` records lying in `(leaveTime, returnTime]`. -/
theorem routeStepRecords_qTime_ordered (tr : TeamRoute P M) :
    let recs := M.routeStepRecords tr.route tr.profile tr.leaveTime
    0 < recs.length ∧
      (∀ rec ∈ recs, tr.leaveTime < rec.qTime ∧ rec.qTime ≤ tr.returnTime) ∧
      (recs.map StochasticTravelModel.TaskStepRecord.qTime).IsChain (· < ·) := by
  intro recs
  have hlen : recs.length = tr.route.tasks.length := by
    have hmap := M.evalTaskSteps_tasks_map tr.profile
      (StochasticTravelModel.initTimingState P tr.leaveTime) tr.route.tasks
    simpa [recs, StochasticTravelModel.routeStepRecords_def] using congrArg List.length hmap
  have hpos : 0 < recs.length := by
    rw [hlen]; exact List.length_pos_of_ne_nil tr.route.tasks_ne_nil
  obtain ⟨hlt_all, hchain⟩ := evalTaskSteps_qTime_chain P M tr.profile
    (StochasticTravelModel.initTimingState P tr.leaveTime) tr.route.tasks
  have hle_final := evalTaskSteps_last_qTime_le_final P M tr.profile
    (StochasticTravelModel.initTimingState P tr.leaveTime) tr.route.tasks
  refine ⟨hpos, fun rec hrec ↦ ?_, ?_⟩
  · dsimp only [recs] at hrec
    rw [StochasticTravelModel.routeStepRecords_def] at hrec
    refine ⟨?_, ?_⟩
    · simpa [StochasticTravelModel.initTimingState_def] using hlt_all rec hrec
    · have h1 := hle_final rec hrec
      rw [TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
        StochasticTravelModel.routeFinalTaskState_def]
      dsimp only; omega
  · dsimp only [recs]
    rw [StochasticTravelModel.routeStepRecords_def]
    exact hchain

/-- Container of feasible team routes whose depot leave time belongs to `T`. -/
def leaveTimeContainer (T : Set ℕ) : Set (TeamRoute P M) :=
  {tr | tr.leaveTime ∈ T}

theorem leaveTimeContainer_def (T : Set ℕ) :
    leaveTimeContainer P M T = {tr | tr.leaveTime ∈ T} := by rfl

@[simp, grind =]
theorem mem_leaveTimeContainer_iff (T : Set ℕ) (tr : TeamRoute P M) :
    tr ∈ leaveTimeContainer P M T ↔ tr.leaveTime ∈ T := by rfl

/-- Partitioning the planning horizon into depot leave-time containers covers all feasible
`TeamRoute`s. -/
theorem iUnion_leaveTimeContainer_eq_univ {m : ℕ} (T : Fin m → Set ℕ)
    (hcov : (⋃ c : Fin m, T c) = (P.horizon : Set ℕ)) :
    (⋃ c : Fin m, leaveTimeContainer P M (T c)) = Set.univ := by
  ext tr
  simp only [Set.mem_iUnion, mem_leaveTimeContainer_iff, Set.mem_univ, iff_true]
  obtain ⟨hpos, hbounds, _⟩ := routeStepRecords_qTime_ordered P M tr
  have hrec := hbounds _ (List.getElem_mem hpos)
  have hle : tr.leaveTime ≤ tr.returnTime := hrec.1.le.trans hrec.2
  have hmem : tr.leaveTime ∈ (P.horizon : Set ℕ) :=
    tr.interval_subset_horizon (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)
  rw [← hcov, Set.mem_iUnion] at hmem
  exact hmem

/-- Exactness of containerized initial-label pricing search: across containers covering
`Set.univ`, a negative-reduced-cost route exists globally iff one exists in some container,
and global nonnegativity holds iff all containers have nonnegative reduced costs. -/
theorem container_search_exactness (dual : DualSolution P) {m : ℕ}
    (C : Fin m → Set (TeamRoute P M)) (hcov : (⋃ c : Fin m, C c) = Set.univ) :
    ((∃ tr : TeamRoute P M, ampReducedCost P M dual tr < 0) ↔
      ∃ c : Fin m, ∃ tr ∈ C c, ampReducedCost P M dual tr < 0) ∧
    ((∀ c : Fin m, ∀ tr ∈ C c, 0 ≤ ampReducedCost P M dual tr) ↔
      ∀ tr : TeamRoute P M, 0 ≤ ampReducedCost P M dual tr) := by
  have hmem_all : ∀ tr : TeamRoute P M, ∃ c : Fin m, tr ∈ C c := fun tr ↦ by
    have h : tr ∈ ⋃ c : Fin m, C c := by rw [hcov]; trivial
    exact Set.mem_iUnion.mp h
  refine ⟨⟨fun ⟨tr, hlt⟩ ↦ ?_, fun ⟨_, tr, _, hlt⟩ ↦ ⟨tr, hlt⟩⟩,
    ⟨fun hall tr ↦ ?_, fun hall _ tr _ ↦ hall tr⟩⟩
  · obtain ⟨c, hc⟩ := hmem_all tr
    exact ⟨c, tr, hc, hlt⟩
  · obtain ⟨c, hc⟩ := hmem_all tr
    exact hall c tr hc

/-- Sequential container stopping rule: if all containers `< c₀` have nonnegative reduced costs
and `tr₀ ∈ C c₀` has negative reduced cost, then `c₀` contains an improving column and is the
earliest container containing a negative-reduced-cost route. -/
theorem container_first_hit_exactness (dual : DualSolution P) {m : ℕ}
    (C : Fin m → Set (TeamRoute P M)) {c₀ : Fin m} {tr₀ : TeamRoute P M}
    (hprev : ∀ c < c₀, ∀ tr ∈ C c, 0 ≤ ampReducedCost P M dual tr)
    (hmem : tr₀ ∈ C c₀) (hneg : ampReducedCost P M dual tr₀ < 0) :
    (∃ tr ∈ C c₀, ampReducedCost P M dual tr < 0) ∧
      ∀ c : Fin m, (∃ tr ∈ C c, ampReducedCost P M dual tr < 0) → c₀ ≤ c := by
  refine ⟨⟨tr₀, hmem, hneg⟩, fun c ⟨tr, htr, hlt⟩ ↦ ?_⟩
  by_contra hnot
  linarith [hprev c (lt_of_not_ge hnot) tr htr]

/-- Predicate stating that every consecutive task-to-task transition in `r.tasks` lies in `A`. -/
def RouteUsesArcSubset {n : ℕ} (A : Fin n → Finset (Fin n)) (r : Route n) : Prop :=
  r.tasks.IsChain (fun i j ↦ j ∈ A i)

theorem routeUsesArcSubset_def {n : ℕ} (A : Fin n → Finset (Fin n)) (r : Route n) :
    RouteUsesArcSubset A r = r.tasks.IsChain (fun i j ↦ j ∈ A i) := by rfl

@[simp, grind =]
theorem routeUsesArcSubset_iff {n : ℕ} (A : Fin n → Finset (Fin n)) (r : Route n) :
    RouteUsesArcSubset A r ↔ r.tasks.IsChain (fun i j ↦ j ∈ A i) := by rfl

/-- Subset of outgoing neighbors `adj i` retaining at most the `Δ` largest task duals `dual.mu`,
breaking ties deterministically by task index. -/
noncomputable def deltaLargestDualArcs (dual : DualSolution P)
    (adj : Fin P.numTasks → Finset (Fin P.numTasks)) (Δ : ℕ)
    (i : Fin P.numTasks) : Finset (Fin P.numTasks) :=
  @Finset.filter _
    (fun j ↦ (@Finset.filter _
      (fun k ↦ dual.mu j < dual.mu k ∨ (dual.mu j = dual.mu k ∧ j < k))
      (Classical.decPred _) (adj i)).card < Δ)
    (Classical.decPred _) (adj i)

theorem deltaLargestDualArcs_def (dual : DualSolution P)
    (adj : Fin P.numTasks → Finset (Fin P.numTasks)) (Δ : ℕ) (i : Fin P.numTasks) :
    deltaLargestDualArcs P dual adj Δ i =
      @Finset.filter _
        (fun j ↦ (@Finset.filter _
          (fun k ↦ dual.mu j < dual.mu k ∨ (dual.mu j = dual.mu k ∧ j < k))
          (Classical.decPred _) (adj i)).card < Δ)
        (Classical.decPred _) (adj i) := by rfl

/-- Every retained $\Delta$-largest-dual arc belongs to the underlying neighbor set `adj i`. -/
theorem deltaLargestDualArcs_subset (dual : DualSolution P)
    (adj : Fin P.numTasks → Finset (Fin P.numTasks)) (Δ : ℕ) (i : Fin P.numTasks) :
    deltaLargestDualArcs P dual adj Δ i ⊆ adj i := by
  rw [deltaLargestDualArcs_def P dual adj Δ i]
  exact @Finset.filter_subset _ _ (Classical.decPred _) (adj i)

/-- Every neighbor kept in `deltaLargestDualArcs` has task dual `≥` every omitted neighbor. -/
theorem mu_le_of_mem_deltaLargestDualArcs (dual : DualSolution P)
    (adj : Fin P.numTasks → Finset (Fin P.numTasks)) (Δ : ℕ) (i : Fin P.numTasks)
    {j k : Fin P.numTasks} (hj : j ∈ deltaLargestDualArcs P dual adj Δ i)
    (hk_adj : k ∈ adj i) (hk_not : k ∉ deltaLargestDualArcs P dual adj Δ i) :
    dual.mu k ≤ dual.mu j := by
  rw [deltaLargestDualArcs_def, @Finset.mem_filter] at hj hk_not
  have hk_ge : Δ ≤ (@Finset.filter _
      (fun m ↦ dual.mu k < dual.mu m ∨ (dual.mu k = dual.mu m ∧ k < m))
      (Classical.decPred _) (adj i)).card := by
    by_contra hlt
    exact hk_not ⟨hk_adj, Nat.lt_of_not_le hlt⟩
  by_contra hgt
  have hjk : dual.mu j < dual.mu k := lt_of_not_ge hgt
  have hsub : @Finset.filter _
      (fun m ↦ dual.mu k < dual.mu m ∨ (dual.mu k = dual.mu m ∧ k < m))
      (Classical.decPred _) (adj i) ⊆
      @Finset.filter _
      (fun m ↦ dual.mu j < dual.mu m ∨ (dual.mu j = dual.mu m ∧ j < m))
      (Classical.decPred _) (adj i) := by
    intro m hm
    rw [@Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, Or.inl ?_⟩
    rcases hm.2 with hkm | ⟨heq, _⟩
    · exact hjk.trans hkm
    · exact hjk.trans_eq heq
  exact absurd (hk_ge.trans (Finset.card_le_card hsub)) (Nat.not_le_of_lt hj.2)

/-- Exactness of $\Delta$-largest-dual arc restriction with full-graph fallback: first searching
restricted routes across initial-label containers `C c` and falling back to all admissible routes
iff no restricted negative-reduced-cost route is found preserves exact pricing optimality. -/
theorem delta_arc_fallback_exactness (dual : DualSolution P) {m : ℕ}
    (C : Fin m → Set (TeamRoute P M))
    (A : Fin P.numProfiles → Fin P.numTasks → Finset (Fin P.numTasks)) :
    (((∃ c : Fin m, ∃ tr ∈ C c,
        RouteUsesArcSubset (A tr.profile) tr.route ∧ ampReducedCost P M dual tr < 0) ∨
      ((∀ c : Fin m, ∀ tr ∈ C c,
        RouteUsesArcSubset (A tr.profile) tr.route → 0 ≤ ampReducedCost P M dual tr) ∧
        ∃ tr : TeamRoute P M, ampReducedCost P M dual tr < 0)) ↔
      ∃ tr : TeamRoute P M, ampReducedCost P M dual tr < 0) ∧
    (((∀ c : Fin m, ∀ tr ∈ C c,
        RouteUsesArcSubset (A tr.profile) tr.route → 0 ≤ ampReducedCost P M dual tr) ∧
      (∀ tr : TeamRoute P M, 0 ≤ ampReducedCost P M dual tr)) ↔
      ∀ tr : TeamRoute P M, 0 ≤ ampReducedCost P M dual tr) := by
  refine ⟨⟨?_, fun hex ↦ ?_⟩,
    ⟨fun h ↦ h.2, fun hall ↦ ⟨fun _ tr _ _ ↦ hall tr, hall⟩⟩⟩
  · rintro (⟨_, tr, _, _, hlt⟩ | ⟨_, hex⟩)
    · exact ⟨tr, hlt⟩
    · exact hex
  · by_cases h1 : ∃ c : Fin m, ∃ tr ∈ C c,
        RouteUsesArcSubset (A tr.profile) tr.route ∧ ampReducedCost P M dual tr < 0
    · exact Or.inl h1
    · refine Or.inr ⟨fun c tr htr harc ↦ ?_, hex⟩
      by_contra hlt
      exact h1 ⟨c, tr, htr, harc, lt_of_not_ge hlt⟩

/-- Relaxed feasibility of `(r, q, tl)`, dropping elementarity (`Route.IsElementary`). -/
def IsFeasibleRelaxedRoute (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) : Prop :=
  q ∈ P.routeProfiles r ∧ Finset.Icc tl (M.routeReturnTime r q tl) ⊆ P.horizon ∧
    ∀ rec ∈ M.routeStepRecords r q tl,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist

theorem isFeasibleRelaxedRoute_def (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) :
    IsFeasibleRelaxedRoute P M r q tl =
      (q ∈ P.routeProfiles r ∧ Finset.Icc tl (M.routeReturnTime r q tl) ⊆ P.horizon ∧
        ∀ rec ∈ M.routeStepRecords r q tl,
          SatisfiesChanceConstraint P rec.task rec.dist ∧
            SatisfiesExtTimeWindow P rec.task rec.dist) := by rfl

/-- Team-route feasibility splits into `r.IsElementary` and `IsFeasibleRelaxedRoute`. -/
theorem isFeasibleTeamRoute_iff_isElementary_and_relaxed (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) :
    IsFeasibleTeamRoute P M r q tl ↔
      r.IsElementary ∧ IsFeasibleRelaxedRoute P M r q tl := by
  rw [isFeasibleTeamRoute_def P M r q tl, isFeasibleRelaxedRoute_def]

/-- Reduced cost of a relaxed walk `(r, q, tl)`, summing `dual.mu` over `r.tasks`. -/
noncomputable def relaxedWalkReducedCost (dual : DualSolution P) (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) : ℝ :=
  expectedRouteCost P M r q tl - (r.tasks.map dual.mu).sum -
    ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tl (M.routeReturnTime r q tl),
      dual.delta k τ * (P.req q k : ℝ)

theorem relaxedWalkReducedCost_def (dual : DualSolution P) (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) :
    relaxedWalkReducedCost P M dual r q tl =
      expectedRouteCost P M r q tl - (r.tasks.map dual.mu).sum -
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tl (M.routeReturnTime r q tl),
          dual.delta k τ * (P.req q k : ℝ) := by rfl

/-- On any feasible `TeamRoute`, `relaxedWalkReducedCost` coincides with `ampReducedCost`. -/
theorem relaxedWalkReducedCost_eq_ampReducedCost (dual : DualSolution P) (tr : TeamRoute P M) :
    relaxedWalkReducedCost P M dual tr.route tr.profile tr.leaveTime =
      ampReducedCost P M dual tr := by
  rw [relaxedWalkReducedCost_def, ampReducedCost_def,
    sum_mu_taskSet_eq_list_of_teamRoute P M dual tr, TeamRoute.returnTime_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [Finset.mem_Icc, ← TeamRoute.returnTime_def] at hτ
  rw [aggWorkforceUsage_of_mem P M hτ.1 hτ.2 k]

/-- Critical-set elementarity: every task `i ∈ C` appears at most once in `r.tasks`. -/
def IsCriticalElementary {n : ℕ} (C : Finset (Fin n)) (r : Route n) : Prop :=
  ∀ i ∈ C, r.tasks.count i ≤ 1

theorem isCriticalElementary_def {n : ℕ} (C : Finset (Fin n)) (r : Route n) :
    IsCriticalElementary C r = ∀ i ∈ C, r.tasks.count i ≤ 1 := by rfl

@[grind =]
theorem isCriticalElementary_iff {n : ℕ} (C : Finset (Fin n)) (r : Route n) :
    IsCriticalElementary C r ↔ ∀ i ∈ C, r.tasks.count i ≤ 1 := by rfl

/-- Any elementary route satisfies `IsCriticalElementary C` for every critical set `C`. -/
theorem isCriticalElementary_of_isElementary {n : ℕ} (C : Finset (Fin n)) {r : Route n}
    (helem : r.IsElementary) : IsCriticalElementary C r :=
  fun i _ ↦ List.nodup_iff_count_le_one.mp ((r.isElementary_def).mp helem) i

/-- If every task `i : Fin n` occurs at most once in `r.tasks`, then `r` is elementary. -/
theorem isElementary_of_forall_count_le_one {n : ℕ} {r : Route n}
    (hcnt : ∀ i : Fin n, r.tasks.count i ≤ 1) : r.IsElementary :=
  (r.isElementary_def).mpr (List.nodup_iff_count_le_one.mpr hcnt)

/-- Any non-elementary `IsCriticalElementary C` route repeats a non-critical task, strictly
increasing the critical set cardinality upon insertion. -/
theorem exists_noncritical_repeated_of_not_isElementary {n : ℕ} (C : Finset (Fin n))
    {r : Route n} (hcrit : IsCriticalElementary C r) (hne : ¬ r.IsElementary) :
    ∃ i : Fin n, i ∉ C ∧ 1 < r.tasks.count i ∧ C.card < (insert i C).card := by
  classical
  have hnot : ¬ ∀ i : Fin n, r.tasks.count i ≤ 1 :=
    fun h ↦ hne (isElementary_of_forall_count_le_one h)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hn : i ∉ C := fun hC ↦ Nat.not_lt.mpr (hcrit i hC) hi
  exact ⟨i, hn, hi, by rw [Finset.card_insert_of_notMem hn]; exact Nat.lt_succ_self _⟩

/-- Exactness of DSSR: an elementary optimal relaxed route over `IsCriticalElementary C`
minimizes `ampReducedCost` over all `TeamRoute P M`. -/
theorem dssr_exactness_of_elementary (dual : DualSolution P) (C : Finset (Fin P.numTasks))
    {r : Route P.numTasks} {q : Fin P.numProfiles} {tl : ℕ}
    (hrel : IsFeasibleRelaxedRoute P M r q tl) (helem : r.IsElementary)
    (hopt : ∀ (r' : Route P.numTasks) (q' : Fin P.numProfiles) (tl' : ℕ),
      IsFeasibleRelaxedRoute P M r' q' tl' → IsCriticalElementary C r' →
      relaxedWalkReducedCost P M dual r q tl ≤ relaxedWalkReducedCost P M dual r' q' tl') :
    ∃ hfeas : IsFeasibleTeamRoute P M r q tl,
      let tr : TeamRoute P M := ⟨r, q, tl, hfeas⟩
      ∀ tr' : TeamRoute P M, ampReducedCost P M dual tr ≤ ampReducedCost P M dual tr' := by
  have hfeas : IsFeasibleTeamRoute P M r q tl :=
    (isFeasibleTeamRoute_iff_isElementary_and_relaxed P M r q tl).mpr ⟨helem, hrel⟩
  refine ⟨hfeas, fun tr' ↦ ?_⟩
  have hrel' := ((isFeasibleTeamRoute_iff_isElementary_and_relaxed P M _ _ _).mp tr'.feasible).2
  have hle := hopt tr'.route tr'.profile tr'.leaveTime hrel'
    (isCriticalElementary_of_isElementary C tr'.isElementary)
  rwa [relaxedWalkReducedCost_eq_ampReducedCost P M dual ⟨r, q, tl, hfeas⟩,
    relaxedWalkReducedCost_eq_ampReducedCost P M dual tr'] at hle

/-- If an elementary optimal relaxed route has nonnegative reduced cost, all feasible team routes
have nonnegative reduced cost. -/
theorem dssr_nonneg_of_opt_elementary (dual : DualSolution P) (C : Finset (Fin P.numTasks))
    {r : Route P.numTasks} {q : Fin P.numProfiles} {tl : ℕ}
    (hrel : IsFeasibleRelaxedRoute P M r q tl) (helem : r.IsElementary)
    (hopt : ∀ (r' : Route P.numTasks) (q' : Fin P.numProfiles) (tl' : ℕ),
      IsFeasibleRelaxedRoute P M r' q' tl' → IsCriticalElementary C r' →
      relaxedWalkReducedCost P M dual r q tl ≤ relaxedWalkReducedCost P M dual r' q' tl')
    (hnonneg : 0 ≤ relaxedWalkReducedCost P M dual r q tl) :
    ∀ tr' : TeamRoute P M, 0 ≤ ampReducedCost P M dual tr' := by
  obtain ⟨hfeas, hmin⟩ := dssr_exactness_of_elementary P M dual C hrel helem hopt
  have htr : 0 ≤ ampReducedCost P M dual ⟨r, q, tl, hfeas⟩ := by
    rwa [← relaxedWalkReducedCost_eq_ampReducedCost P M dual ⟨r, q, tl, hfeas⟩]
  exact fun tr' ↦ htr.trans (hmin tr')

end AccelerationStrategies

end Papers.arxiv_2405_20912
