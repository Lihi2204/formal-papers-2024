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
public import Papers.arxiv_2405_20912.StochasticOrder

import Mathlib.Tactic.Linarith

/-!
# Stochastic Travel Times, Route Timing Propagation, and Chance Constraints

Formalization of the time-bin-indexed stochastic travel-time model, route timing state
propagation, task chance constraints (Eq. (3)), extended time-window
constraints (Eq. (4)), feasible team routes `(r, q) ∈ \mathcal{R}`, and
expected route cost nonnegativity (Eq. (30)) from Section 2 and
Appendix B of Hagn, Kolisch, Dall'Olio, and Weltge
(`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.StochasticTravelModel`: time-bin-indexed stochastic travel times
  $t_{i,j}^b(\omega) = t_{i,j}^{\mathrm{det}} + \omega_{i,j}$, $\gamma$-quantile scenarios
  $\omega_\gamma$, $\alpha$-quantile scenarios $\omega_\alpha$, and worst-case scenarios
  $\omega_{\max}$.
- `Papers.arxiv_2405_20912.StochasticTravelModel.PathTimingState`,
  `Papers.arxiv_2405_20912.StochasticTravelModel.stepTimingState`,
  `Papers.arxiv_2405_20912.StochasticTravelModel.evalTaskSteps`,
  `Papers.arxiv_2405_20912.StochasticTravelModel.routeReturnTime`: recursive route finish-time
  distribution and $\omega_\gamma$-scenario timing propagation along task sequences.
- `Papers.arxiv_2405_20912.SatisfiesChanceConstraint`,
  `Papers.arxiv_2405_20912.SatisfiesExtTimeWindow`,
  `Papers.arxiv_2405_20912.IsFeasibleTeamRoute`, `Papers.arxiv_2405_20912.TeamRoute`: task
  chance constraints (Eq. (3)), extended time window constraints
  (Eq. (4)), elementarity, horizon containment, and feasible team routes
  $(r, q) \in \mathcal{R}$.
- `Papers.arxiv_2405_20912.expectedRouteCost`,
  `Papers.arxiv_2405_20912.expectedRouteCost_nonneg`: expected route cost $\mathbb{E}(c^r)$ and
  nonnegativity (Eq. (30)).

## Source correspondence

- `sections/problem_description.tex` (Section 2, Eq. (3), Eq. (4), Eq. (30),
  `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Stochastic Travel-Time Model and Route Timing Propagation -/

/-- Time-bin-indexed stochastic travel times $t_{u,v}^b(\omega) = t_{u,v}^{\mathrm{det}} +
\omega_{u,v}$ for `P : TaskRoutingProblem`. -/
@[ext]
structure StochasticTravelModel (P : TaskRoutingProblem) where
  /-- Deterministic (best-case) travel time $t_{u,v}^{\mathrm{det}} \in \mathbb{N}$. -/
  detTravelTime : P.Location → P.Location → ℕ
  /-- Finite-support travel time delay distribution $\omega_{u,v}^b$ in time bin `b` along
  `(u, v)`. -/
  delayDist : Fin P.numBins → P.Location → P.Location → FinDist

namespace StochasticTravelModel

/-- Total travel time distribution $t_{u,v}^b = t_{u,v}^{\mathrm{det}} + \omega_{u,v}^b$ in time
bin `b` along `(u, v)`. -/
noncomputable def travelTimeDist {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) : FinDist :=
  (M.delayDist b u v).map (fun δ ↦ M.detTravelTime u v + δ)

/-- Definitional unfolding for `StochasticTravelModel.travelTimeDist`. -/
theorem travelTimeDist_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) :
    M.travelTimeDist b u v = (M.delayDist b u v).map (fun δ ↦ M.detTravelTime u v + δ) := by rfl

/-- Workforce-quantile travel time $t_{u,v}^b(\omega_\gamma)$ in time bin `b`. -/
noncomputable def quantileTravelTime {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) : ℕ :=
  (M.travelTimeDist b u v).quantile P.workforceQuantile

/-- Definitional unfolding for `StochasticTravelModel.quantileTravelTime`. -/
theorem quantileTravelTime_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) :
    M.quantileTravelTime b u v = (M.travelTimeDist b u v).quantile P.workforceQuantile := by rfl

/-- Service-level-quantile travel time $t_{u,v}^b(\omega_\alpha)$ in time bin `b`. -/
noncomputable def serviceQuantileTravelTime {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) : ℕ :=
  (M.travelTimeDist b u v).quantile P.minServiceLevel

/-- Definitional unfolding for `StochasticTravelModel.serviceQuantileTravelTime`. -/
theorem serviceQuantileTravelTime_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) :
    M.serviceQuantileTravelTime b u v = (M.travelTimeDist b u v).quantile P.minServiceLevel :=
  by rfl

/-- Worst-case travel time $t_{u,v}^b(\omega_{\max})$ in time bin `b`. -/
noncomputable def worstCaseTravelTime {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) : ℕ :=
  (M.travelTimeDist b u v).maxSupport

/-- Definitional unfolding for `StochasticTravelModel.worstCaseTravelTime`. -/
theorem worstCaseTravelTime_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) :
    M.worstCaseTravelTime b u v = (M.travelTimeDist b u v).maxSupport := by rfl

/-- Every realized travel time is at least `detTravelTime u v`. -/
theorem detTravelTime_le_minSupport {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) :
    M.detTravelTime u v ≤ (M.travelTimeDist b u v).minSupport := by
  have hmem := (M.travelTimeDist b u v).minSupport_mem_support
  rw [travelTimeDist_def, FinDist.support_map, Finset.mem_image] at hmem
  obtain ⟨δ, _, hδ⟩ := hmem
  rw [travelTimeDist_def, ← hδ]
  omega

/-- Workforce-quantile travel time is bounded by worst-case travel time. -/
theorem quantileTravelTime_le_worstCase {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (b : Fin P.numBins) (u v : P.Location) :
    M.quantileTravelTime b u v ≤ M.worstCaseTravelTime b u v :=
  (M.travelTimeDist b u v).quantile_le_maxSupport P.workforceQuantile

/-- Service-level quantile travel time is bounded by worst-case travel time. -/
theorem serviceQuantileTravelTime_le_worstCase {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (b : Fin P.numBins) (u v : P.Location) :
    M.serviceQuantileTravelTime b u v ≤ M.worstCaseTravelTime b u v :=
  (M.travelTimeDist b u v).quantile_le_maxSupport P.minServiceLevel

/-- Step-by-step timing state along a partial route: current location, finish time distribution
$F_v$, and $\omega_\gamma$-scenario finish time $F_v(\omega_\gamma)$. -/
structure PathTimingState (P : TaskRoutingProblem) where
  /-- Current location (`none` for depot $d$, `some i` for task $i$). -/
  loc : P.Location
  /-- Finish time distribution $F_v$ at `loc`. -/
  dist : FinDist
  /-- $\omega_\gamma$-scenario finish time $F_v(\omega_\gamma)$ at `loc`. -/
  qTime : ℕ

/-- Initial timing state at the depot $d$ for depot leave time `tl : ℕ`. -/
noncomputable def initTimingState (P : TaskRoutingProblem) (tl : ℕ) : PathTimingState P where
  loc := none
  dist := FinDist.dirac tl
  qTime := tl

/-- Definitional unfolding for `StochasticTravelModel.initTimingState`. -/
theorem initTimingState_def (P : TaskRoutingProblem) (tl : ℕ) :
    initTimingState P tl = ⟨none, FinDist.dirac tl, tl⟩ := by rfl

/-- Single-arc timing transition from state `st` to task `i` under profile `q`. -/
noncomputable def stepTimingState {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) (i : Fin P.numTasks) :
    PathTimingState P :=
  let b := P.binOf st.dist.median
  let travel := M.travelTimeDist b st.loc (some i)
  let tq := M.quantileTravelTime b st.loc (some i)
  { loc := some i
    dist := FinDist.stepDist st.dist travel (P.earliestStart i) (P.procTime i q)
    qTime := max (st.qTime + tq) (P.earliestStart i) + P.procTime i q }

/-- Definitional unfolding for `StochasticTravelModel.stepTimingState`. -/
theorem stepTimingState_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) (i : Fin P.numTasks) :
    M.stepTimingState q st i =
      { loc := some i
        dist := FinDist.stepDist st.dist
          (M.travelTimeDist (P.binOf st.dist.median) st.loc (some i))
          (P.earliestStart i) (P.procTime i q)
        qTime := max (st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc (some i))
          (P.earliestStart i) + P.procTime i q } := by rfl

/-- Each step strictly increases the $\omega_\gamma$-scenario finish time. -/
theorem stepTimingState_qTime_gt {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) (i : Fin P.numTasks) :
    st.qTime < (M.stepTimingState q st i).qTime := by
  rw [stepTimingState_def M q st i]
  dsimp only
  have hp := P.procTime_pos i q
  omega

/-- Single-step invariant `qTime ≤ dist.maxSupport`. -/
theorem stepTimingState_qTime_le_maxSupport {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) {st : PathTimingState P} (hle : st.qTime ≤ st.dist.maxSupport)
    (i : Fin P.numTasks) :
    (M.stepTimingState q st i).qTime ≤ (M.stepTimingState q st i).dist.maxSupport := by
  rw [stepTimingState_def]
  dsimp only
  let travel := M.travelTimeDist (P.binOf st.dist.median) st.loc (some i)
  have htq : M.quantileTravelTime (P.binOf st.dist.median) st.loc (some i) ≤ travel.maxSupport :=
    M.quantileTravelTime_le_worstCase _ _ _
  have hmax_mem :
      max (st.dist.maxSupport + travel.maxSupport) (P.earliestStart i) + P.procTime i q ∈
        (FinDist.stepDist st.dist travel (P.earliestStart i) (P.procTime i q)).support := by
    rw [FinDist.stepDist_eq_map_add, FinDist.support_map, FinDist.support_add]
    exact Finset.mem_image.mpr
      ⟨st.dist.maxSupport + travel.maxSupport,
        Finset.mem_image₂.mpr ⟨st.dist.maxSupport, st.dist.maxSupport_mem_support,
          travel.maxSupport, travel.maxSupport_mem_support, rfl⟩, rfl⟩
  have hle_sum :
      st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc (some i) ≤
        st.dist.maxSupport + travel.maxSupport :=
    Nat.add_le_add hle htq
  have hle_max :
      max (st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc (some i))
          (P.earliestStart i) + P.procTime i q ≤
        max (st.dist.maxSupport + travel.maxSupport) (P.earliestStart i) + P.procTime i q :=
    Nat.add_le_add_right (max_le_max_right (P.earliestStart i) hle_sum) (P.procTime i q)
  exact hle_max.trans
    ((FinDist.stepDist st.dist travel (P.earliestStart i) (P.procTime i q)).le_maxSupport
      hmax_mem)

/-- Lower bound on `minSupport` after one step. -/
theorem stepTimingState_minSupport_ge {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) (i : Fin P.numTasks) :
    P.earliestStart i + P.procTime i q ≤ (M.stepTimingState q st i).dist.minSupport := by
  rw [stepTimingState_def M q st i]
  exact FinDist.es_add_proc_le_minSupport_stepDist _ _ _ _

/-- Per-task timing record produced along a sequence of tasks. -/
structure TaskStepRecord (P : TaskRoutingProblem) where
  /-- Task visited at this step. -/
  task : Fin P.numTasks
  /-- Finish time distribution $F_i$ at `task`. -/
  dist : FinDist
  /-- $\omega_\gamma$-scenario finish time $F_i(\omega_\gamma)$ at `task`. -/
  qTime : ℕ

/-- Recursive evaluation of task steps from an initial `PathTimingState`. -/
noncomputable def evalTaskSteps {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) :
    PathTimingState P → List (Fin P.numTasks) →
      List (TaskStepRecord P) × PathTimingState P
  | st, [] => ([], st)
  | st, i :: rest =>
    let st' := M.stepTimingState q st i
    let rec' : TaskStepRecord P := ⟨i, st'.dist, st'.qTime⟩
    let res := M.evalTaskSteps q st' rest
    (rec' :: res.1, res.2)

@[simp]
theorem evalTaskSteps_nil {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) :
    M.evalTaskSteps q st [] = ([], st) := by rfl

@[simp]
theorem evalTaskSteps_cons {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P)
    (i : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    M.evalTaskSteps q st (i :: rest) =
      let st' := M.stepTimingState q st i
      let res := M.evalTaskSteps q st' rest
      (⟨i, st'.dist, st'.qTime⟩ :: res.1, res.2) := by rfl

/-- Mapping `TaskStepRecord.task` over evaluated records recovers the input task list. -/
theorem evalTaskSteps_tasks_map {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) (tasks : List (Fin P.numTasks)) :
    (M.evalTaskSteps q st tasks).1.map TaskStepRecord.task = tasks := by
  induction tasks generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp [ih (M.stepTimingState q st i)]

/-- Final `qTime` is at least initial `st.qTime`. -/
theorem evalTaskSteps_qTime_le_final {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) (tasks : List (Fin P.numTasks)) :
    st.qTime ≤ (M.evalTaskSteps q st tasks).2.qTime := by
  induction tasks generalizing st with
  | nil => exact le_rfl
  | cons i rest ih =>
    simp only [evalTaskSteps_cons]
    exact (M.stepTimingState_qTime_gt q st i).le.trans (ih _)

/-- For a nonempty task list, final `qTime` strictly exceeds `st.qTime`. -/
theorem evalTaskSteps_qTime_lt_final_of_ne_nil {P : TaskRoutingProblem}
    (M : StochasticTravelModel P) (q : Fin P.numProfiles) (st : PathTimingState P)
    {tasks : List (Fin P.numTasks)} (hne : tasks ≠ []) :
    st.qTime < (M.evalTaskSteps q st tasks).2.qTime := by
  cases tasks with
  | nil => exact absurd rfl hne
  | cons i rest =>
    simp only [evalTaskSteps_cons]
    exact lt_of_lt_of_le (M.stepTimingState_qTime_gt q st i)
      (M.evalTaskSteps_qTime_le_final _ _ _)

/-- Propagation of `qTime ≤ dist.maxSupport` through `evalTaskSteps`. -/
theorem evalTaskSteps_qTime_le_maxSupport {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) {st : PathTimingState P} (hle : st.qTime ≤ st.dist.maxSupport)
    (tasks : List (Fin P.numTasks)) :
    (M.evalTaskSteps q st tasks).2.qTime ≤ (M.evalTaskSteps q st tasks).2.dist.maxSupport ∧
      ∀ rec ∈ (M.evalTaskSteps q st tasks).1, rec.qTime ≤ rec.dist.maxSupport := by
  induction tasks generalizing st with
  | nil =>
    exact ⟨hle, fun _ hmem ↦ by simp at hmem⟩
  | cons i rest ih =>
    have hstep := M.stepTimingState_qTime_le_maxSupport q hle i
    obtain ⟨hfin, hrecs⟩ := ih hstep
    refine ⟨hfin, fun rec hrec ↦ ?_⟩
    simp only [evalTaskSteps_cons, List.mem_cons] at hrec
    rcases hrec with rfl | hrest
    · exact hstep
    · exact hrecs rec hrest

/-- Task step records along route `r` with profile `q` and depot leave time `tl`. -/
noncomputable def routeStepRecords {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) : List (TaskStepRecord P) :=
  (M.evalTaskSteps q (initTimingState P tl) r.tasks).1

/-- Definitional unfolding for `StochasticTravelModel.routeStepRecords`. -/
theorem routeStepRecords_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) :
    M.routeStepRecords r q tl = (M.evalTaskSteps q (initTimingState P tl) r.tasks).1 := by rfl

/-- Final task timing state along route `r` with profile `q` and depot leave time `tl`. -/
noncomputable def routeFinalTaskState {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) : PathTimingState P :=
  (M.evalTaskSteps q (initTimingState P tl) r.tasks).2

/-- Definitional unfolding for `StochasticTravelModel.routeFinalTaskState`. -/
theorem routeFinalTaskState_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) :
    M.routeFinalTaskState r q tl = (M.evalTaskSteps q (initTimingState P tl) r.tasks).2 := by rfl

/-- Depot return time $\mathrm{tr}^{r,q}$ realized under the $\gamma$-quantile scenario
$\omega_\gamma$. -/
noncomputable def routeReturnTime {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) : ℕ :=
  let st := M.routeFinalTaskState r q tl
  st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc none

/-- Definitional unfolding for `StochasticTravelModel.routeReturnTime`. -/
theorem routeReturnTime_def {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) :
    M.routeReturnTime r q tl =
      let st := M.routeFinalTaskState r q tl
      st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc none := by rfl

/-- Every route with positive processing times satisfies $\mathrm{tl}^{r,q} < \mathrm{tr}^{r,q}$. -/
theorem leaveTime_lt_routeReturnTime {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) :
    tl < M.routeReturnTime r q tl := by
  rw [routeReturnTime_def, routeFinalTaskState_def, initTimingState_def]
  dsimp only
  have hlt := M.evalTaskSteps_qTime_lt_final_of_ne_nil q (initTimingState P tl) r.tasks_ne_nil
  rw [initTimingState_def] at hlt
  dsimp only at hlt
  omega

/-- Every route satisfies `tl ≤ M.routeReturnTime r q tl`. -/
theorem leaveTime_le_routeReturnTime {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ) :
    tl ≤ M.routeReturnTime r q tl :=
  (M.leaveTime_lt_routeReturnTime r q tl).le

/-- Evaluation along concatenated task lists splits sequentially. -/
theorem evalTaskSteps_append {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P)
    (tasks₁ tasks₂ : List (Fin P.numTasks)) :
    M.evalTaskSteps q st (tasks₁ ++ tasks₂) =
      let res₁ := M.evalTaskSteps q st tasks₁
      let res₂ := M.evalTaskSteps q res₁.2 tasks₂
      (res₁.1 ++ res₂.1, res₂.2) := by
  induction tasks₁ generalizing st with
  | nil => simp
  | cons i rest ih =>
    simp only [List.cons_append, evalTaskSteps_cons, ih]

/-- Single-step FSD and quantile-time dominance when the current finish distributions share the
same median (hence the same travel-time bin). -/
theorem stepTimingState_fsdLe_of_median_eq {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) {st₁ st₂ : PathTimingState P}
    (hloc : st₁.loc = st₂.loc) (hfsd : FinDist.FsdLe st₁.dist st₂.dist)
    (hmed : st₁.dist.median = st₂.dist.median) (hq : st₁.qTime ≤ st₂.qTime)
    (i : Fin P.numTasks) :
    (M.stepTimingState q st₁ i).loc = (M.stepTimingState q st₂ i).loc ∧
      FinDist.FsdLe (M.stepTimingState q st₁ i).dist (M.stepTimingState q st₂ i).dist ∧
      (M.stepTimingState q st₁ i).qTime ≤ (M.stepTimingState q st₂ i).qTime := by
  rw [stepTimingState_def, stepTimingState_def, hloc, hmed]
  refine ⟨rfl, hfsd.stepDist (FinDist.FsdLe.refl _) _ _, ?_⟩
  dsimp only
  omega

/-- Time-bin FSD monotonicity: earlier median times never yield stochastically larger travel-time
distributions than later median times (`t₁ ≤ t₂ → travelTimeDist (binOf t₁) u v ⪯_FSD
travelTimeDist (binOf t₂) u v`). Strictly generalizes bin-invariance (covering e.g. monotonically
increasing congestion across ordered time bins). -/
def IsBinFsdMonotone {P : TaskRoutingProblem} (M : StochasticTravelModel P) : Prop :=
  ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → ∀ u v : P.Location,
    FinDist.FsdLe (M.travelTimeDist (P.binOf t₁) u v) (M.travelTimeDist (P.binOf t₂) u v)

/-- Definitional unfolding for `StochasticTravelModel.IsBinFsdMonotone`. -/
theorem isBinFsdMonotone_def {P : TaskRoutingProblem} (M : StochasticTravelModel P) :
    M.IsBinFsdMonotone =
      (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → ∀ u v : P.Location,
        FinDist.FsdLe (M.travelTimeDist (P.binOf t₁) u v) (M.travelTimeDist (P.binOf t₂) u v)) :=
  by rfl

/-- Bin-invariant travel-time models are `IsBinFsdMonotone`. -/
theorem isBinFsdMonotone_of_binInvariant {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v) :
    M.IsBinFsdMonotone := by
  intro t₁ t₂ _ u v
  rw [hbin (P.binOf t₁) (P.binOf t₂) u v]
  exact FinDist.FsdLe.refl _

/-- Ordered time bins (`Monotone P.binOf`) with FSD-nondecreasing travel-time distributions across
bin indices satisfy `IsBinFsdMonotone`. -/
theorem isBinFsdMonotone_of_monotone_binOf {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    (hbinOf : Monotone P.binOf)
    (hfsd : ∀ b₁ b₂ : Fin P.numBins, b₁ ≤ b₂ → ∀ u v : P.Location,
      FinDist.FsdLe (M.travelTimeDist b₁ u v) (M.travelTimeDist b₂ u v)) :
    M.IsBinFsdMonotone :=
  fun _ _ ht u v ↦ hfsd _ _ (hbinOf ht) u v

/-- Multi-step FSD and quantile-time dominance along an arbitrary task suffix under time-bin
FSD monotonicity (`IsBinFsdMonotone`). -/
theorem evalTaskSteps_fsdLe_of_binMono {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (hmono : M.IsBinFsdMonotone)
    (q : Fin P.numProfiles) {st₁ st₂ : PathTimingState P}
    (hloc : st₁.loc = st₂.loc) (hfsd : FinDist.FsdLe st₁.dist st₂.dist)
    (hq : st₁.qTime ≤ st₂.qTime) (tasks : List (Fin P.numTasks)) :
    (M.evalTaskSteps q st₁ tasks).2.loc = (M.evalTaskSteps q st₂ tasks).2.loc ∧
      FinDist.FsdLe (M.evalTaskSteps q st₁ tasks).2.dist (M.evalTaskSteps q st₂ tasks).2.dist ∧
      (M.evalTaskSteps q st₁ tasks).2.qTime ≤ (M.evalTaskSteps q st₂ tasks).2.qTime ∧
      List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist ∧
        r₁.qTime ≤ r₂.qTime) (M.evalTaskSteps q st₁ tasks).1 (M.evalTaskSteps q st₂ tasks).1 := by
  induction tasks generalizing st₁ st₂ with
  | nil =>
    exact ⟨hloc, hfsd, hq, List.Forall₂.nil⟩
  | cons i rest ih =>
    have hmed : st₁.dist.median ≤ st₂.dist.median := by
      simpa only [FinDist.median_def] using FinDist.quantile_le_of_fsdLe hfsd (by norm_num)
    have htr : FinDist.FsdLe (M.travelTimeDist (P.binOf st₁.dist.median) st₂.loc (some i))
        (M.travelTimeDist (P.binOf st₂.dist.median) st₂.loc (some i)) :=
      hmono _ _ hmed st₂.loc (some i)
    have hstep_dist :
        FinDist.FsdLe (M.stepTimingState q st₁ i).dist (M.stepTimingState q st₂ i).dist := by
      rw [stepTimingState_def, stepTimingState_def, hloc]
      exact hfsd.stepDist htr _ _
    have hstep_q : (M.stepTimingState q st₁ i).qTime ≤ (M.stepTimingState q st₂ i).qTime := by
      rw [stepTimingState_def, stepTimingState_def, hloc]
      dsimp only
      have htq :
          M.quantileTravelTime (P.binOf st₁.dist.median) st₂.loc (some i) ≤
            M.quantileTravelTime (P.binOf st₂.dist.median) st₂.loc (some i) :=
        FinDist.quantile_le_of_fsdLe htr P.gamma_le_one
      omega
    obtain ⟨hloc', hfsd', hq', hfor⟩ :=
      ih (st₁ := M.stepTimingState q st₁ i) (st₂ := M.stepTimingState q st₂ i)
        rfl hstep_dist hstep_q
    exact ⟨hloc', hfsd', hq', List.Forall₂.cons ⟨rfl, hstep_dist, hstep_q⟩ hfor⟩

/-- Multi-step FSD and quantile-time dominance along an arbitrary task suffix when travel-time
distributions are bin-invariant. -/
theorem evalTaskSteps_fsdLe_of_binInvariant {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    (q : Fin P.numProfiles) {st₁ st₂ : PathTimingState P}
    (hloc : st₁.loc = st₂.loc) (hfsd : FinDist.FsdLe st₁.dist st₂.dist)
    (hq : st₁.qTime ≤ st₂.qTime) (tasks : List (Fin P.numTasks)) :
    (M.evalTaskSteps q st₁ tasks).2.loc = (M.evalTaskSteps q st₂ tasks).2.loc ∧
      FinDist.FsdLe (M.evalTaskSteps q st₁ tasks).2.dist (M.evalTaskSteps q st₂ tasks).2.dist ∧
      (M.evalTaskSteps q st₁ tasks).2.qTime ≤ (M.evalTaskSteps q st₂ tasks).2.qTime ∧
      List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist ∧
        r₁.qTime ≤ r₂.qTime) (M.evalTaskSteps q st₁ tasks).1 (M.evalTaskSteps q st₂ tasks).1 :=
  M.evalTaskSteps_fsdLe_of_binMono (isBinFsdMonotone_of_binInvariant hbin) q hloc hfsd hq tasks

end StochasticTravelModel

/-! ### Chance Constraints, Route Feasibility, and Expected Route Cost -/

section RouteFeasibilityAndCost

variable (P : TaskRoutingProblem)

/-- Service-level chance constraint (Eq. (3)):
$\mathbb{P}(F_i^{r,q} \le \mathrm{LF}_i) \ge \alpha$. -/
def SatisfiesChanceConstraint (i : Fin P.numTasks) (dist : FinDist) : Prop :=
  P.minServiceLevel ≤ dist.cdf (P.latestFinish i)

/-- Definitional unfolding for `SatisfiesChanceConstraint`. -/
theorem satisfiesChanceConstraint_def (i : Fin P.numTasks) (dist : FinDist) :
    SatisfiesChanceConstraint P i dist = (P.minServiceLevel ≤ dist.cdf (P.latestFinish i)) := by rfl

/-- Extended time-window constraint (Eq. (4)):
$\mathbb{P}(F_i^{r,q} > \mathrm{LF}_i^{\mathrm{e}}) = 0$, i.e. $\mathbb{P}(F_i^{r,q} \le
\mathrm{LF}_i^{\mathrm{e}}) = 1$. -/
def SatisfiesExtTimeWindow (i : Fin P.numTasks) (dist : FinDist) : Prop :=
  dist.expect (fun t ↦ if P.extLatestFinish i < t then (1 : ℝ) else 0) = 0

/-- Definitional unfolding for `SatisfiesExtTimeWindow`. -/
theorem satisfiesExtTimeWindow_def (i : Fin P.numTasks) (dist : FinDist) :
    SatisfiesExtTimeWindow P i dist =
      (dist.expect (fun t ↦ if P.extLatestFinish i < t then (1 : ℝ) else 0) = 0) := by rfl

/-- Equivalence between Eq. (4) and pointwise support containment
$t \le \mathrm{LF}_i^{\mathrm{e}}$ for all $t \in \mathrm{supp}(F_i)$. -/
theorem satisfiesExtTimeWindow_iff_forall_support (i : Fin P.numTasks) (dist : FinDist) :
    SatisfiesExtTimeWindow P i dist ↔ ∀ t ∈ dist.support, t ≤ P.extLatestFinish i := by
  rw [satisfiesExtTimeWindow_def, FinDist.expect_def]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ by
    split_ifs
    · exact mul_nonneg (dist.prob_nonneg t) zero_le_one
    · rw [mul_zero])]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hmul := h t ht
    by_contra hnot
    push Not at hnot
    split_ifs at hmul with hlt
    · rw [mul_one] at hmul
      linarith [dist.prob_pos_of_mem_support ht]
    · exact absurd hnot hlt
  · split_ifs with hlt
    · exfalso; linarith [h t ht]
    · rw [mul_zero]

/-- Chance constraints are preserved downward under first-order stochastic dominance. -/
theorem satisfiesChanceConstraint_of_fsdLe {i : Fin P.numTasks} {d₁ d₂ : FinDist}
    (hfsd : FinDist.FsdLe d₁ d₂) (h : SatisfiesChanceConstraint P i d₂) :
    SatisfiesChanceConstraint P i d₁ := by
  rw [satisfiesChanceConstraint_def] at h ⊢
  exact h.trans ((FinDist.fsdLe_def _ _).mp hfsd (P.latestFinish i))

/-- Extended time windows are preserved downward under first-order stochastic dominance. -/
theorem satisfiesExtTimeWindow_of_fsdLe {i : Fin P.numTasks} {d₁ d₂ : FinDist}
    (hfsd : FinDist.FsdLe d₁ d₂) (h : SatisfiesExtTimeWindow P i d₂) :
    SatisfiesExtTimeWindow P i d₁ := by
  rw [satisfiesExtTimeWindow_def] at h ⊢
  have hle :
      d₁.expect (fun t ↦ if P.extLatestFinish i < t then (1 : ℝ) else 0) ≤
        d₂.expect (fun t ↦ if P.extLatestFinish i < t then (1 : ℝ) else 0) := by
    refine hfsd.expect_le ?_
    intro t₁ t₂ ht
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h₁ ht) h₂
    · exact zero_le_one
    · exact le_rfl
  have hnonneg : 0 ≤ d₁.expect (fun t ↦ if P.extLatestFinish i < t then (1 : ℝ) else 0) := by
    refine d₁.expect_nonneg fun t _ ↦ ?_
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  linarith

/-- Feasibility of a team route `(r, q)` with depot leave time `tl`: `r` is elementary (`Nodup`),
profile `q` is compatible with every task on `r`, the occupation interval `[tl, tr]` lies inside
the planning horizon `P.horizon`, and every task step satisfies Eq. (3) and Eq. (4). -/
def IsFeasibleTeamRoute (M : StochasticTravelModel P) (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) : Prop :=
  r.IsElementary ∧
    q ∈ P.routeProfiles r ∧
    Finset.Icc tl (M.routeReturnTime r q tl) ⊆ P.horizon ∧
    ∀ rec ∈ M.routeStepRecords r q tl,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist

/-- Definitional unfolding for `IsFeasibleTeamRoute`. -/
theorem isFeasibleTeamRoute_def (M : StochasticTravelModel P) (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) :
    IsFeasibleTeamRoute P M r q tl =
      (r.IsElementary ∧
        q ∈ P.routeProfiles r ∧
        Finset.Icc tl (M.routeReturnTime r q tl) ⊆ P.horizon ∧
        ∀ rec ∈ M.routeStepRecords r q tl,
          SatisfiesChanceConstraint P rec.task rec.dist ∧
            SatisfiesExtTimeWindow P rec.task rec.dist) := by rfl

/-- A feasible team route `(r, q) ∈ \mathcal{R}` equipped with its depot leave time `tl`. -/
@[ext]
structure TeamRoute (M : StochasticTravelModel P) where
  /-- Underlying task sequence $r = (d, v_1, \dots, v_l, d)$. -/
  route : Route P.numTasks
  /-- Assigned working profile $q \in \mathcal{Q}^r$. -/
  profile : Fin P.numProfiles
  /-- Depot leave time $\mathrm{tl}^{r,q}$. -/
  leaveTime : ℕ
  /-- Feasibility certificate for `(route, profile, leaveTime)`. -/
  feasible : IsFeasibleTeamRoute P M route profile leaveTime

end RouteFeasibilityAndCost

section TeamRouteAPI

variable {P : TaskRoutingProblem} {M : StochasticTravelModel P}

/-- Depot return time $\mathrm{tr}^{r,q}$ of a `TeamRoute`. -/
noncomputable def TeamRoute.returnTime (tr : TeamRoute P M) : ℕ :=
  M.routeReturnTime tr.route tr.profile tr.leaveTime

/-- Definitional unfolding for `TeamRoute.returnTime`. -/
theorem TeamRoute.returnTime_def (tr : TeamRoute P M) :
    tr.returnTime = M.routeReturnTime tr.route tr.profile tr.leaveTime := by rfl

/-- Strict inequality `tr.leaveTime < tr.returnTime`. -/
theorem TeamRoute.leaveTime_lt_returnTime (tr : TeamRoute P M) :
    tr.leaveTime < tr.returnTime :=
  M.leaveTime_lt_routeReturnTime tr.route tr.profile tr.leaveTime

/-- Every feasible `TeamRoute` visits an elementary task sequence. -/
theorem TeamRoute.isElementary (tr : TeamRoute P M) :
    tr.route.IsElementary :=
  tr.feasible.1

/-- The assigned profile belongs to `P.routeProfiles tr.route`. -/
theorem TeamRoute.profile_mem_routeProfiles (tr : TeamRoute P M) :
    tr.profile ∈ P.routeProfiles tr.route :=
  tr.feasible.2.1

/-- The occupation interval `[tr.leaveTime, tr.returnTime]` lies in `P.horizon`. -/
theorem TeamRoute.interval_subset_horizon (tr : TeamRoute P M) :
    Finset.Icc tr.leaveTime tr.returnTime ⊆ P.horizon :=
  tr.feasible.2.2.1

/-- The leave time `tr.leaveTime` lies in `P.horizon`. -/
theorem TeamRoute.leaveTime_mem_horizon (tr : TeamRoute P M) :
    tr.leaveTime ∈ P.horizon :=
  tr.interval_subset_horizon (Finset.mem_Icc.mpr ⟨le_rfl, tr.leaveTime_lt_returnTime.le⟩)

/-- The return time `tr.returnTime` lies in `P.horizon`. -/
theorem TeamRoute.returnTime_mem_horizon (tr : TeamRoute P M) :
    tr.returnTime ∈ P.horizon :=
  tr.interval_subset_horizon (Finset.mem_Icc.mpr ⟨tr.leaveTime_lt_returnTime.le, le_rfl⟩)

/-- Every task step record along `tr` satisfies both chance and extended time-window
constraints. -/
theorem TeamRoute.stepRecords_feasible (tr : TeamRoute P M) :
    ∀ rec ∈ M.routeStepRecords tr.route tr.profile tr.leaveTime,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist :=
  tr.feasible.2.2.2

end TeamRouteAPI

section RouteCost

variable (P : TaskRoutingProblem)

/-- Expected weighted finish-time and delay-penalty contribution
$w_i \cdot \mathbb{E}((F_i - \mathrm{EF}_i) + P_i(F_i))$ of task $i$ under finish distribution
`dist`. -/
noncomputable def taskExpectedCost (i : Fin P.numTasks) (dist : FinDist) : ℝ :=
  P.weight i *
    dist.expect (fun t ↦ ((t : ℝ) - (P.earliestPossibleFinish i : ℝ)) + P.delayPenalty i t)

/-- Definitional unfolding for `taskExpectedCost`. -/
theorem taskExpectedCost_def (i : Fin P.numTasks) (dist : FinDist) :
    taskExpectedCost P i dist =
      P.weight i * dist.expect
        (fun t ↦ ((t : ℝ) - (P.earliestPossibleFinish i : ℝ)) + P.delayPenalty i t) := by rfl

/-- Expected task cost is monotone with respect to first-order stochastic dominance. -/
theorem taskExpectedCost_le_of_fsdLe (i : Fin P.numTasks) {d₁ d₂ : FinDist}
    (hfsd : FinDist.FsdLe d₁ d₂) :
    taskExpectedCost P i d₁ ≤ taskExpectedCost P i d₂ := by
  rw [taskExpectedCost_def, taskExpectedCost_def]
  refine mul_le_mul_of_nonneg_left (hfsd.expect_le ?_) (P.weight_nonneg i)
  intro t₁ t₂ ht
  have hcast : (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht
  linarith [P.delayPenalty_monotone i ht]

/-- Expected cost $\mathbb{E}(c^r)$ of executing route `r` with profile `q` and leave time `tl`. -/
noncomputable def expectedRouteCost (M : StochasticTravelModel P) (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) : ℝ :=
  ((M.routeStepRecords r q tl).map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum

/-- Definitional unfolding for `expectedRouteCost`. -/
theorem expectedRouteCost_def (M : StochasticTravelModel P) (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) :
    expectedRouteCost P M r q tl =
      ((M.routeStepRecords r q tl).map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum :=
  by rfl

/-- Along any compatible task list, each step's `minSupport` is at least
`earliestPossibleFinish`. -/
theorem evalTaskSteps_minSupport_ge (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (st : StochasticTravelModel.PathTimingState P) (tasks : List (Fin P.numTasks))
    (hcompat : ∀ i ∈ tasks, q ∈ P.compatProfiles i) :
    ∀ rec ∈ (M.evalTaskSteps q st tasks).1,
      P.earliestPossibleFinish rec.task ≤ rec.dist.minSupport := by
  induction tasks generalizing st with
  | nil =>
    intro rec hrec
    simp at hrec
  | cons i rest ih =>
    intro rec hrec
    simp only [StochasticTravelModel.evalTaskSteps_cons, List.mem_cons] at hrec
    rcases hrec with rfl | hrest
    · have hbase : P.earliestStart i + P.procTime i q ≤
          (FinDist.stepDist st.dist
            (M.travelTimeDist (P.binOf st.dist.median) st.loc (some i))
            (P.earliestStart i) (P.procTime i q)).minSupport :=
        FinDist.es_add_proc_le_minSupport_stepDist _ _ _ _
      exact (P.earliestPossibleFinish_le i (hcompat i (by simp))).trans hbase
    · exact ih _ (fun j hj ↦ hcompat j (by simp [hj])) rec hrest

/-- Nonnegativity of expected route costs (Eq. (30)):
$\mathbb{E}(c^r) \ge 0$ for every compatible team route `(r, q, tl)`. -/
theorem expectedRouteCost_nonneg (M : StochasticTravelModel P) (r : Route P.numTasks)
    (q : Fin P.numProfiles) (tl : ℕ) (hq : q ∈ P.routeProfiles r) :
    0 ≤ expectedRouteCost P M r q tl := by
  rw [expectedRouteCost_def]
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨rec, hrec, rfl⟩ := hx
  rw [taskExpectedCost_def]
  refine mul_nonneg (P.weight_nonneg rec.task) ?_
  refine rec.dist.expect_nonneg fun t ht ↦ ?_
  have hmin : P.earliestPossibleFinish rec.task ≤ rec.dist.minSupport := by
    apply evalTaskSteps_minSupport_ge P M q (StochasticTravelModel.initTimingState P tl) r.tasks
    · intro i hi
      exact (P.mem_routeProfiles_iff r q).mp hq i ((r.mem_taskSet_iff i).mpr hi)
    · exact hrec
  have hle : P.earliestPossibleFinish rec.task ≤ t := hmin.trans (rec.dist.minSupport_le ht)
  have hcast : (P.earliestPossibleFinish rec.task : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
  linarith [P.delayPenalty_nonneg rec.task t]

end RouteCost

end Papers.arxiv_2405_20912
