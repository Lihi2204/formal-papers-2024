module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch
Approach for Optimizing Team Formation and Routing for Airport Baggage Handling Tasks with
Stochastic Travel Times", arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming
public import Papers.arxiv_2405_20912.MasterProblems

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_20912.ArcPruning

/-!
# Pricing Networks and Dynamic Arc Weights (Sections 5.1 and 5.3)

Formalization of the pricing networks $\mathcal{G}^q$ and $\mathcal{G}^{q,s}$ and their
time-dynamic arc weights (Sections 5.1 and 5.3) of Hagn, Kolisch, Dall'Olio, and Weltge
(`arXiv:2405.20912v6`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_20912.PricingNode`, `Papers.arxiv_2405_20912.PricingArc`,
  `Papers.arxiv_2405_20912.pricingArcAllowed`: nodes and repaired admissible arcs of
  $\mathcal{G}^q$ and $\mathcal{G}^{q,s}$.
- `Papers.arxiv_2405_20912.rawTaskCostWeight`,
  `Papers.arxiv_2405_20912.labelWorkforcePenalty`: unshifted task expected cost and interval
  workforce dual sum.
- `Papers.arxiv_2405_20912.ampArcWeightStart`, `Papers.arxiv_2405_20912.ampArcWeightStep`,
  `Papers.arxiv_2405_20912.ampArcWeightEnd`,
  `Papers.arxiv_2405_20912.dmpArcWeightStart`, `Papers.arxiv_2405_20912.dmpArcWeightStep`,
  `Papers.arxiv_2405_20912.dmpArcWeightEnd`,
  `Papers.arxiv_2405_20912.pathWeight_eq_ampReducedCost`,
  `Papers.arxiv_2405_20912.dmpPathWeight_eq_dmpReducedCost`: time-dynamic arc weights and
  telescoping identities to `ampReducedCost` and `dmpReducedCost`.

## Source correspondence

- `sections/solution_approach.tex` (Section 5.1, `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Pricing Networks and Dynamic Arc Weights (Section 5.1) -/

section PricingNetwork

/-- Vertices of the pricing network $\mathcal{G}^q$ and $\mathcal{G}^{q,s}$: depot origin $o$,
task nodes $i \in \mathcal{I}$, and depot sink $o'$. -/
inductive PricingNode (n : ℕ) : Type
  | origin : PricingNode n
  | task (i : Fin n) : PricingNode n
  | sink : PricingNode n
  deriving DecidableEq

/-- Directed arcs of the pricing network $\mathcal{G}^q$ and $\mathcal{G}^{q,s}$. -/
abbrev PricingArc (n : ℕ) : Type :=
  PricingNode n × PricingNode n

variable (P : TaskRoutingProblem)

/-- Repaired admissibility predicate for arcs in $\mathcal{A}^q$ (Section 5.1, L758–768):
connects `origin` to compatible tasks, compatible tasks to `sink`, and distinct compatible task
pairs `(i, j)` not pruned across all `t ∈ [ES_i + p_{i,q}, LF_i^e]` and all time bins `b`. -/
def pricingArcAllowed (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (e : PricingArc P.numTasks) : Prop :=
  match e with
  | (.origin, .task j) => q ∈ P.compatProfiles j
  | (.task i, .sink) => q ∈ P.compatProfiles i
  | (.task i, .task j) =>
    i ≠ j ∧ q ∈ P.compatProfiles i ∧ q ∈ P.compatProfiles j ∧
      ∃ t ∈ Finset.Icc (P.earliestStart i + P.procTime i q) (P.extLatestFinish i),
      ∃ b : Fin P.numBins,
        ¬ (0 < P.minServiceLevel ∧
            P.latestFinish j <
              t + M.serviceQuantileTravelTime b (some i) (some j) + P.procTime j q) ∧
        ¬ (P.extLatestFinish j <
            t + M.worstCaseTravelTime b (some i) (some j) + P.procTime j q)
  | _ => False

/-- Definitional unfolding for `pricingArcAllowed`. -/
theorem pricingArcAllowed_def (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (e : PricingArc P.numTasks) :
    pricingArcAllowed P M q e =
      match e with
      | (.origin, .task j) => q ∈ P.compatProfiles j
      | (.task i, .sink) => q ∈ P.compatProfiles i
      | (.task i, .task j) =>
        i ≠ j ∧ q ∈ P.compatProfiles i ∧ q ∈ P.compatProfiles j ∧
          ∃ t ∈ Finset.Icc (P.earliestStart i + P.procTime i q) (P.extLatestFinish i),
          ∃ b : Fin P.numBins,
            ¬ (0 < P.minServiceLevel ∧
                P.latestFinish j <
                  t + M.serviceQuantileTravelTime b (some i) (some j) + P.procTime j q) ∧
            ¬ (P.extLatestFinish j <
                t + M.worstCaseTravelTime b (some i) (some j) + P.procTime j q)
      | _ => False := by rfl

/-- Characterization of start arcs `(origin, task j)` in `pricingArcAllowed`. -/
@[simp] theorem pricingArcAllowed_start_iff (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (j : Fin P.numTasks) :
    pricingArcAllowed P M q (.origin, .task j) ↔ q ∈ P.compatProfiles j := by
  rw [pricingArcAllowed_def P M q]

/-- Characterization of finish arcs `(task i, sink)` in `pricingArcAllowed`. -/
@[simp] theorem pricingArcAllowed_finish_iff (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (i : Fin P.numTasks) :
    pricingArcAllowed P M q (.task i, .sink) ↔ q ∈ P.compatProfiles i := by
  rw [pricingArcAllowed_def P M q]

/-- Characterization of inter-task arcs `(task i, task j)` in `pricingArcAllowed`. -/
theorem pricingArcAllowed_step_iff (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (i j : Fin P.numTasks) :
    pricingArcAllowed P M q (.task i, .task j) ↔
      i ≠ j ∧ q ∈ P.compatProfiles i ∧ q ∈ P.compatProfiles j ∧
        ∃ t ∈ Finset.Icc (P.earliestStart i + P.procTime i q) (P.extLatestFinish i),
        ∃ b : Fin P.numBins,
          ¬ (0 < P.minServiceLevel ∧
              P.latestFinish j <
                t + M.serviceQuantileTravelTime b (some i) (some j) + P.procTime j q) ∧
          ¬ (P.extLatestFinish j <
              t + M.worstCaseTravelTime b (some i) (some j) + P.procTime j q) := by
  rw [pricingArcAllowed_def P M q]

/-- Any feasible single-step transition between distinct compatible tasks traverses an admissible
arc in `pricingArcAllowed`. -/
theorem pricingArcAllowed_of_feasible_step (M : StochasticTravelModel P)
    {i j : Fin P.numTasks} {q : Fin P.numProfiles} (hne : i ≠ j)
    (hqi : q ∈ P.compatProfiles i) (hqj : q ∈ P.compatProfiles j)
    {prev : FinDist} (hmin : P.earliestStart i + P.procTime i q ≤ prev.minSupport)
    (hext_prev : SatisfiesExtTimeWindow P i prev)
    (hnext :
      let next := FinDist.stepDist prev
        (M.travelTimeDist (P.binOf prev.median) (some i) (some j))
        (P.earliestStart j) (P.procTime j q)
      SatisfiesChanceConstraint P j next ∧ SatisfiesExtTimeWindow P j next) :
    pricingArcAllowed P M q (.task i, .task j) := by
  dsimp only at hnext; rw [pricingArcAllowed_step_iff]
  refine ⟨hne, hqi, hqj, prev.minSupport, Finset.mem_Icc.mpr ⟨hmin, ?_⟩,
    P.binOf prev.median, fun ⟨hα, hgt⟩ ↦ ?_, fun hgt ↦ ?_⟩
  · exact (satisfiesExtTimeWindow_iff_forall_support P i prev).mp hext_prev _
      prev.minSupport_mem_support
  · exact not_satisfiesChanceConstraint_stepDist_of_serviceQuantile_gt P M hα hgt hnext.1
  · exact not_satisfiesExtTimeWindow_stepDist_of_worstCase_gt P M prev.minSupport_mem_support
      hgt hnext.2

/-- Every arc traversed by a feasible `TeamRoute` is admissible in `pricingArcAllowed`. -/
theorem IsFeasibleTeamRoute.arcAllowed (M : StochasticTravelModel P) (tr : TeamRoute P M) :
    (match tr.route.tasks with
     | [] => True
     | j :: _ => pricingArcAllowed P M tr.profile (.origin, .task j)) ∧
    tr.route.tasks.IsChain (fun i j ↦ pricingArcAllowed P M tr.profile (.task i, .task j)) := by
  have hcompat : ∀ i ∈ tr.route.tasks, tr.profile ∈ P.compatProfiles i := fun i hi ↦
    (P.mem_routeProfiles_iff tr.route tr.profile).mp tr.profile_mem_routeProfiles i
      ((tr.route.mem_taskSet_iff i).mpr hi)
  have hrecs := tr.stepRecords_feasible; rw [StochasticTravelModel.routeStepRecords_def] at hrecs
  refine ⟨?_, ?_⟩
  · cases htasks : tr.route.tasks with
    | nil => trivial
    | cons j _ =>
      dsimp only; rw [pricingArcAllowed_start_iff]; exact hcompat j (htasks ▸ by simp)
  · suffices hgen : ∀ (st : StochasticTravelModel.PathTimingState P) (ts : List (Fin P.numTasks)),
        ts.Nodup → (∀ x ∈ ts, tr.profile ∈ P.compatProfiles x) →
        (∀ rec ∈ (M.evalTaskSteps tr.profile st ts).1,
          SatisfiesChanceConstraint P rec.task rec.dist ∧
            SatisfiesExtTimeWindow P rec.task rec.dist) →
        (∀ i, st.loc = some i → tr.profile ∈ P.compatProfiles i ∧
          P.earliestStart i + P.procTime i tr.profile ≤ st.dist.minSupport ∧
          SatisfiesExtTimeWindow P i st.dist) →
        (match ts with
         | [] => True
         | j :: _ => ∀ i, st.loc = some i → i ∉ ts →
             pricingArcAllowed P M tr.profile (.task i, .task j)) ∧
        ts.IsChain (fun a b ↦ pricingArcAllowed P M tr.profile (.task a, .task b)) by
      exact (hgen _ _ ((tr.route.isElementary_def).mp tr.isElementary) hcompat hrecs
        fun _ h ↦ by rw [StochasticTravelModel.initTimingState_def] at h; simp at h).2
    intro st ts; induction ts generalizing st with
    | nil => intro _ _ _ _; exact ⟨trivial, List.IsChain.nil⟩
    | cons j rest ih =>
      intro hnd hc hr hst; rw [List.nodup_cons] at hnd
      let st' := M.stepTimingState tr.profile st j
      have hj_rec :
          SatisfiesChanceConstraint P j st'.dist ∧ SatisfiesExtTimeWindow P j st'.dist :=
        hr ⟨j, st'.dist, st'.qTime⟩ (by simp [st'])
      have hst' : ∀ x, st'.loc = some x → tr.profile ∈ P.compatProfiles x ∧
          P.earliestStart x + P.procTime x tr.profile ≤ st'.dist.minSupport ∧
          SatisfiesExtTimeWindow P x st'.dist := fun x hx ↦ by
        dsimp only [st'] at hx; rw [StochasticTravelModel.stepTimingState_def] at hx; cases hx
        exact ⟨hc j (by simp), M.stepTimingState_minSupport_ge tr.profile st j, hj_rec.2⟩
      obtain ⟨hlink, hchain⟩ := ih st' hnd.2 (fun x hx ↦ hc x (List.mem_cons_of_mem j hx))
        (fun rec hrec ↦ hr rec
          (by rw [StochasticTravelModel.evalTaskSteps_cons]; exact List.mem_cons_of_mem _ hrec))
        hst'
      refine ⟨fun i hi hnot ↦ ?_, ?_⟩
      · obtain ⟨hqi, hmin_i, hext_i⟩ := hst i hi
        have hstep_eq : st'.dist = FinDist.stepDist st.dist
            (M.travelTimeDist (P.binOf st.dist.median) (some i) (some j))
            (P.earliestStart j) (P.procTime j tr.profile) := by
          dsimp only [st']; rw [StochasticTravelModel.stepTimingState_def, hi]
        exact pricingArcAllowed_of_feasible_step P M (fun h ↦ hnot (h ▸ by simp))
          hqi (hc j (by simp)) hmin_i hext_i (hstep_eq ▸ hj_rec)
      · cases rest with
        | nil => exact List.IsChain.singleton j
        | cons _ _ =>
          rw [List.isChain_cons_cons]
          exact ⟨hlink j (by dsimp only [st']; rw [StochasticTravelModel.stepTimingState_def])
            hnd.1, hchain⟩

/-! ### Dynamic Arc Weights and Telescoping Identities (Section 5.1, L788–792) -/

/-- Unshifted expected task-finish and delay cost $w_j \cdot \mathbb{E}(F_j + P_j(F_j))$ as
written in Section 5.1 (L790). -/
noncomputable def rawTaskCostWeight (j : Fin P.numTasks) (dist : FinDist) : ℝ :=
  P.weight j * dist.expect (fun t ↦ (t : ℝ) + P.delayPenalty j t)

/-- Definitional unfolding for `rawTaskCostWeight`. -/
theorem rawTaskCostWeight_def (j : Fin P.numTasks) (dist : FinDist) :
    rawTaskCostWeight P j dist =
      P.weight j * dist.expect (fun t ↦ (t : ℝ) + P.delayPenalty j t) := by rfl

/-- Exact relation between `taskExpectedCost` (Section 2) and `rawTaskCostWeight` (Section 5.1). -/
theorem taskExpectedCost_eq_rawTaskCostWeight_sub (j : Fin P.numTasks) (dist : FinDist) :
    taskExpectedCost P j dist =
      rawTaskCostWeight P j dist - P.weight j * (P.earliestPossibleFinish j : ℝ) := by
  rw [taskExpectedCost_def, rawTaskCostWeight_def]
  have heq : (fun t : ℕ ↦ ((t : ℝ) - (P.earliestPossibleFinish j : ℝ)) + P.delayPenalty j t) =
      fun t : ℕ ↦ ((t : ℝ) + P.delayPenalty j t) - (P.earliestPossibleFinish j : ℝ) := by
    ext t; ring
  rw [heq, dist.expect_sub, dist.expect_const]; ring

/-- Workforce dual penalty $\sum_{k \in \mathcal{K}} \sum_{\tau = a}^{b} \delta_{k,\tau} w_k$
over time window `[a, b]`. -/
noncomputable def labelWorkforcePenalty (dual : DualSolution P) (w : Fin P.numSkills → ℕ)
    (a b : ℕ) : ℝ :=
  ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc a b, dual.delta k τ * (w k : ℝ)

/-- Definitional unfolding for `labelWorkforcePenalty`. -/
theorem labelWorkforcePenalty_def (dual : DualSolution P) (w : Fin P.numSkills → ℕ) (a b : ℕ) :
    labelWorkforcePenalty P dual w a b =
      ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc a b, dual.delta k τ * (w k : ℝ) := by rfl

/-- Splitting `labelWorkforcePenalty` over `[a, b]` and `[b + 1, c]` for `a ≤ b ≤ c`. -/
theorem labelWorkforcePenalty_split (dual : DualSolution P) (w : Fin P.numSkills → ℕ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    labelWorkforcePenalty P dual w a b + labelWorkforcePenalty P dual w (b + 1) c =
      labelWorkforcePenalty P dual w a c := by
  rw [labelWorkforcePenalty_def P dual w a b, labelWorkforcePenalty_def P dual w (b + 1) c,
    labelWorkforcePenalty_def P dual w a c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← Finset.sum_union
    (Finset.disjoint_left.mpr fun τ h₁ h₂ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega), hunion]

/-- Interval monotonicity of `labelWorkforcePenalty` under `dual.delta_nonpos`: enlarging `[a₁, b₁]`
to `[a₂, b₂]` (`a₂ ≤ a₁`, `b₁ ≤ b₂`) decreases (or preserves) the nonpositive sum. -/
theorem labelWorkforcePenalty_mono_interval (dual : DualSolution P) (w : Fin P.numSkills → ℕ)
    {a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    labelWorkforcePenalty P dual w a₂ b₂ ≤ labelWorkforcePenalty P dual w a₁ b₁ := by
  rw [labelWorkforcePenalty_def, labelWorkforcePenalty_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonpos
    (f := fun τ ↦ dual.delta k τ * (w k : ℝ))
    (fun τ hτ ↦ by rw [Finset.mem_Icc] at hτ ⊢; omega)
    fun τ _ _ ↦ mul_nonpos_of_nonpos_of_nonneg (dual.delta_nonpos k τ) (Nat.cast_nonneg (w k))

section
variable (M : StochasticTravelModel P) (dual : DualSolution P)

/-- Dynamic arc weight for start arc `(o, j)` in $\mathcal{G}^q$, summing workforce duals over
`Finset.Icc tl st.qTime`. -/
noncomputable def ampArcWeightStart (q : Fin P.numProfiles) (tl : ℕ) (j : Fin P.numTasks) : ℝ :=
  let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
  taskExpectedCost P j st.dist - dual.mu j - labelWorkforcePenalty P dual (P.req q) tl st.qTime

/-- Definitional unfolding for `ampArcWeightStart`. -/
theorem ampArcWeightStart_def (q : Fin P.numProfiles) (tl : ℕ) (j : Fin P.numTasks) :
    ampArcWeightStart P M dual q tl j =
      taskExpectedCost P j
          (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).dist -
        dual.mu j -
        labelWorkforcePenalty P dual (P.req q) tl
          (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime := by rfl

/-- Dynamic arc weight for task-to-task arc `(i, j)` in $\mathcal{G}^q$ from state `prev`. -/
noncomputable def ampArcWeightStep (q : Fin P.numProfiles)
    (prev : StochasticTravelModel.PathTimingState P) (j : Fin P.numTasks) : ℝ :=
  let next := M.stepTimingState q prev j
  taskExpectedCost P j next.dist - dual.mu j -
    labelWorkforcePenalty P dual (P.req q) (prev.qTime + 1) next.qTime

/-- Definitional unfolding for `ampArcWeightStep`. -/
theorem ampArcWeightStep_def (q : Fin P.numProfiles)
    (prev : StochasticTravelModel.PathTimingState P) (j : Fin P.numTasks) :
    ampArcWeightStep P M dual q prev j =
      taskExpectedCost P j (M.stepTimingState q prev j).dist - dual.mu j -
        labelWorkforcePenalty P dual (P.req q) (prev.qTime + 1)
          (M.stepTimingState q prev j).qTime := by rfl

/-- Dynamic arc weight for sink arc `(last, o')` in $\mathcal{G}^q$ from final task state `last`. -/
noncomputable def ampArcWeightEnd (q : Fin P.numProfiles)
    (last : StochasticTravelModel.PathTimingState P) : ℝ :=
  let tr := last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none;
  -labelWorkforcePenalty P dual (P.req q) (last.qTime + 1) tr

/-- Definitional unfolding for `ampArcWeightEnd`. -/
theorem ampArcWeightEnd_def (q : Fin P.numProfiles)
    (last : StochasticTravelModel.PathTimingState P) :
    ampArcWeightEnd P M dual q last =
      -labelWorkforcePenalty P dual (P.req q) (last.qTime + 1)
        (last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none) := by rfl

/-- Dynamic arc weight for start arc `(o, j)` in $\mathcal{G}^{q,s}$. -/
noncomputable def dmpArcWeightStart (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (tl : ℕ) (j : Fin P.numTasks) : ℝ :=
  let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
  taskExpectedCost P j st.dist - dual.mu j - labelWorkforcePenalty P dual s tl st.qTime

/-- Definitional unfolding for `dmpArcWeightStart`. -/
theorem dmpArcWeightStart_def (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (tl : ℕ) (j : Fin P.numTasks) :
    dmpArcWeightStart P M dual q s tl j =
      taskExpectedCost P j
          (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).dist -
        dual.mu j -
        labelWorkforcePenalty P dual s tl
          (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime := by rfl

/-- Dynamic arc weight for task-to-task arc `(i, j)` in $\mathcal{G}^{q,s}$. -/
noncomputable def dmpArcWeightStep (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (prev : StochasticTravelModel.PathTimingState P) (j : Fin P.numTasks) : ℝ :=
  let next := M.stepTimingState q prev j
  taskExpectedCost P j next.dist - dual.mu j -
    labelWorkforcePenalty P dual s (prev.qTime + 1) next.qTime

/-- Definitional unfolding for `dmpArcWeightStep`. -/
theorem dmpArcWeightStep_def (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (prev : StochasticTravelModel.PathTimingState P) (j : Fin P.numTasks) :
    dmpArcWeightStep P M dual q s prev j =
      taskExpectedCost P j (M.stepTimingState q prev j).dist - dual.mu j -
        labelWorkforcePenalty P dual s (prev.qTime + 1)
          (M.stepTimingState q prev j).qTime := by rfl

/-- Dynamic arc weight for sink arc `(last, o')` in $\mathcal{G}^{q,s}$. -/
noncomputable def dmpArcWeightEnd (s : Fin P.numSkills → ℕ)
    (last : StochasticTravelModel.PathTimingState P) : ℝ :=
  let tr := last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none;
  -labelWorkforcePenalty P dual s (last.qTime + 1) tr

/-- Definitional unfolding for `dmpArcWeightEnd`. -/
theorem dmpArcWeightEnd_def (s : Fin P.numSkills → ℕ)
    (last : StochasticTravelModel.PathTimingState P) :
    dmpArcWeightEnd P M dual s last =
      -labelWorkforcePenalty P dual s (last.qTime + 1)
        (last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none) := by rfl

section
variable (q : Fin P.numProfiles)

/-- Sum of task-step dynamic arc weights along a task suffix for workforce vector `w`. -/
noncomputable def chainWeightWith (w : Fin P.numSkills → ℕ) :
    StochasticTravelModel.PathTimingState P → List (Fin P.numTasks) → ℝ
  | _, [] => 0
  | prev, j :: rest =>
    let next := M.stepTimingState q prev j
    (taskExpectedCost P j next.dist - dual.mu j -
      labelWorkforcePenalty P dual w (prev.qTime + 1) next.qTime) +
    chainWeightWith w next rest

@[simp] theorem chainWeightWith_nil (w : Fin P.numSkills → ℕ)
    (prev : StochasticTravelModel.PathTimingState P) : chainWeightWith P M dual q w prev [] = 0 :=
  by rfl
@[simp] theorem chainWeightWith_cons (w : Fin P.numSkills → ℕ)
    (prev : StochasticTravelModel.PathTimingState P) (j : Fin P.numTasks)
    (rest : List (Fin P.numTasks)) :
    chainWeightWith P M dual q w prev (j :: rest) =
      (taskExpectedCost P j (M.stepTimingState q prev j).dist - dual.mu j -
        labelWorkforcePenalty P dual w (prev.qTime + 1) (M.stepTimingState q prev j).qTime) +
        chainWeightWith P M dual q w (M.stepTimingState q prev j) rest := by rfl

/-- Telescoping formula for `chainWeightWith` along any task suffix `rest`. -/
theorem chainWeightWith_eq (w : Fin P.numSkills → ℕ)
    (prev : StochasticTravelModel.PathTimingState P) (rest : List (Fin P.numTasks)) :
    chainWeightWith P M dual q w prev rest =
      ((M.evalTaskSteps q prev rest).1.map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum -
        (rest.map dual.mu).sum -
        labelWorkforcePenalty P dual w (prev.qTime + 1) (M.evalTaskSteps q prev rest).2.qTime := by
  induction rest generalizing prev with
  | nil => simp [chainWeightWith, labelWorkforcePenalty_def]
  | cons j rest' ih =>
    simp only [chainWeightWith, StochasticTravelModel.evalTaskSteps_cons, List.map_cons,
      List.sum_cons]
    let next := M.stepTimingState q prev j
    have hsplit := labelWorkforcePenalty_split P dual w (M.stepTimingState_qTime_gt q prev j)
      (M.evalTaskSteps_qTime_le_final q next rest')
    rw [ih next]; dsimp only [next] at hsplit ⊢; linarith

/-- Sum of dynamic arc weights along `(o, v_1, ..., v_m)` for workforce vector `w`. -/
noncomputable def prefixWeightWith (w : Fin P.numSkills → ℕ) (tl : ℕ) :
    List (Fin P.numTasks) → ℝ
  | [] => 0
  | j :: rest =>
    let st₁ := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
    (taskExpectedCost P j st₁.dist - dual.mu j - labelWorkforcePenalty P dual w tl st₁.qTime) +
      chainWeightWith P M dual q w st₁ rest

@[simp] theorem prefixWeightWith_nil (w : Fin P.numSkills → ℕ) (tl : ℕ) :
    prefixWeightWith P M dual q w tl [] = 0 := by rfl
@[simp] theorem prefixWeightWith_cons (w : Fin P.numSkills → ℕ) (tl : ℕ)
    (j : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    prefixWeightWith P M dual q w tl (j :: rest) =
      (taskExpectedCost P j
          (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).dist -
        dual.mu j - labelWorkforcePenalty P dual w tl
          (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime) +
        chainWeightWith P M dual q w
          (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j) rest := by rfl

/-- Sum of dynamic arc weights along partial path `(o, v_1, ..., v_m)` in $\mathcal{G}^q$. -/
noncomputable def ampPrefixWeight (tl : ℕ) (tasks : List (Fin P.numTasks)) : ℝ :=
  prefixWeightWith P M dual q (P.req q) tl tasks

theorem ampPrefixWeight_def (tl : ℕ) (tasks : List (Fin P.numTasks)) :
    ampPrefixWeight P M dual q tl tasks = prefixWeightWith P M dual q (P.req q) tl tasks := by rfl

/-- Closed `o - o'` path weight in $\mathcal{G}^q$. -/
noncomputable def ampPathWeight (tl : ℕ) : List (Fin P.numTasks) → ℝ
  | [] => 0
  | j :: rest =>
    let st₁ := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
    ampPrefixWeight P M dual q tl (j :: rest) +
      ampArcWeightEnd P M dual q (M.evalTaskSteps q st₁ rest).2

@[simp] theorem ampPathWeight_nil (tl : ℕ) : ampPathWeight P M dual q tl [] = 0 := by rfl
@[simp] theorem ampPathWeight_cons (tl : ℕ) (j : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    ampPathWeight P M dual q tl (j :: rest) = ampPrefixWeight P M dual q tl (j :: rest) +
      ampArcWeightEnd P M dual q (M.evalTaskSteps q
        (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j) rest).2 := by rfl

/-- Sum of dynamic arc weights along partial path `(o, v_1, ..., v_m)` in $\mathcal{G}^{q,s}$. -/
noncomputable def dmpPrefixWeight (s : Fin P.numSkills → ℕ) (tl : ℕ)
    (tasks : List (Fin P.numTasks)) : ℝ :=
  prefixWeightWith P M dual q s tl tasks

theorem dmpPrefixWeight_def (s : Fin P.numSkills → ℕ) (tl : ℕ) (tasks : List (Fin P.numTasks)) :
    dmpPrefixWeight P M dual q s tl tasks = prefixWeightWith P M dual q s tl tasks := by rfl

/-- Closed `o - o'` path weight in $\mathcal{G}^{q,s}$. -/
noncomputable def dmpPathWeight (s : Fin P.numSkills → ℕ) (tl : ℕ) : List (Fin P.numTasks) → ℝ
  | [] => 0
  | j :: rest =>
    let st₁ := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
    dmpPrefixWeight P M dual q s tl (j :: rest) +
      dmpArcWeightEnd P M dual s (M.evalTaskSteps q st₁ rest).2

@[simp] theorem dmpPathWeight_nil (s : Fin P.numSkills → ℕ) (tl : ℕ) :
    dmpPathWeight P M dual q s tl [] = 0 := by rfl
@[simp] theorem dmpPathWeight_cons (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks)
    (rest : List (Fin P.numTasks)) :
    dmpPathWeight P M dual q s tl (j :: rest) = dmpPrefixWeight P M dual q s tl (j :: rest) +
      dmpArcWeightEnd P M dual s (M.evalTaskSteps q
        (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j) rest).2 := by rfl

private lemma prefixWeightWith_eq (w : Fin P.numSkills → ℕ) (tl : ℕ)
    {tasks : List (Fin P.numTasks)} (hne : tasks ≠ []) :
    prefixWeightWith P M dual q w tl tasks =
      ((M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).1.map
        (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum - (tasks.map dual.mu).sum -
        labelWorkforcePenalty P dual w tl
          (M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).2.qTime := by
  cases tasks with
  | nil => exact absurd rfl hne
  | cons j rest =>
    let st₀ := StochasticTravelModel.initTimingState P tl
    let st₁ := M.stepTimingState q st₀ j
    have h1 : tl ≤ st₁.qTime := by
      have hgt := M.stepTimingState_qTime_gt q st₀ j
      dsimp only [st₀] at hgt; dsimp only [st₁, st₀]
      rw [StochasticTravelModel.initTimingState_def] at hgt ⊢; exact hgt.le
    have hsplit := labelWorkforcePenalty_split P dual w h1
      (M.evalTaskSteps_qTime_le_final q st₁ rest)
    simp only [prefixWeightWith, StochasticTravelModel.evalTaskSteps_cons, List.map_cons,
      List.sum_cons, chainWeightWith_eq]
    dsimp only [st₀, st₁] at hsplit ⊢; linarith

/-- Telescoping identity for `ampPrefixWeight` along any nonempty task sequence. -/
theorem ampPrefixWeight_eq (tl : ℕ) {tasks : List (Fin P.numTasks)} (hne : tasks ≠ []) :
    ampPrefixWeight P M dual q tl tasks =
      ((M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).1.map
        (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum - (tasks.map dual.mu).sum -
        labelWorkforcePenalty P dual (P.req q) tl
          (M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).2.qTime :=
  prefixWeightWith_eq P M dual q (P.req q) tl hne

/-- Telescoping identity for `dmpPrefixWeight` along any nonempty task sequence. -/
theorem dmpPrefixWeight_eq (s : Fin P.numSkills → ℕ) (tl : ℕ)
    {tasks : List (Fin P.numTasks)} (hne : tasks ≠ []) :
    dmpPrefixWeight P M dual q s tl tasks =
      ((M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).1.map
        (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum - (tasks.map dual.mu).sum -
        labelWorkforcePenalty P dual s tl
          (M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).2.qTime :=
  prefixWeightWith_eq P M dual q s tl hne

private lemma prefixWeightWith_append_singleton (w : Fin P.numSkills → ℕ) (tl : ℕ)
    {tasks : List (Fin P.numTasks)} (hne : tasks ≠ []) (j : Fin P.numTasks) :
    prefixWeightWith P M dual q w tl (tasks ++ [j]) =
      prefixWeightWith P M dual q w tl tasks +
        (let prev := (M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).2
         let next := M.stepTimingState q prev j
         taskExpectedCost P j next.dist - dual.mu j -
           labelWorkforcePenalty P dual w (prev.qTime + 1) next.qTime) := by
  let st₀ := StochasticTravelModel.initTimingState P tl
  let prev := (M.evalTaskSteps q st₀ tasks).2
  rw [prefixWeightWith_eq P M dual q w tl (List.append_ne_nil_of_left_ne_nil hne [j]),
    prefixWeightWith_eq P M dual q w tl hne, M.evalTaskSteps_append]
  simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero]
  have h1 : tl ≤ prev.qTime := by
    have hgt := M.evalTaskSteps_qTime_lt_final_of_ne_nil q st₀ hne
    dsimp only [st₀] at hgt; dsimp only [prev, st₀]
    rw [StochasticTravelModel.initTimingState_def] at hgt ⊢; exact hgt.le
  have hsplit := labelWorkforcePenalty_split P dual w h1 (M.stepTimingState_qTime_gt q prev j).le
  dsimp only [prev] at hsplit ⊢; linarith

/-- Single-arc step increment identity for `ampPrefixWeight`. -/
theorem ampPrefixWeight_append_singleton (tl : ℕ) {tasks : List (Fin P.numTasks)}
    (hne : tasks ≠ []) (j : Fin P.numTasks) :
    ampPrefixWeight P M dual q tl (tasks ++ [j]) = ampPrefixWeight P M dual q tl tasks +
      ampArcWeightStep P M dual q
        (M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).2 j :=
  prefixWeightWith_append_singleton P M dual q (P.req q) tl hne j

/-- Single-arc step increment identity for `dmpPrefixWeight`. -/
theorem dmpPrefixWeight_append_singleton (s : Fin P.numSkills → ℕ) (tl : ℕ)
    {tasks : List (Fin P.numTasks)} (hne : tasks ≠ []) (j : Fin P.numTasks) :
    dmpPrefixWeight P M dual q s tl (tasks ++ [j]) = dmpPrefixWeight P M dual q s tl tasks +
      dmpArcWeightStep P M dual q s
        (M.evalTaskSteps q (StochasticTravelModel.initTimingState P tl) tasks).2 j :=
  prefixWeightWith_append_singleton P M dual q s tl hne j

end

private lemma closedPathWeightAux_eq (w : Fin P.numSkills → ℕ) (tr : TeamRoute P M) :
    (match tr.route.tasks with
     | [] => 0
     | j :: rest =>
       let st₁ := M.stepTimingState tr.profile
         (StochasticTravelModel.initTimingState P tr.leaveTime) j
       let last := (M.evalTaskSteps tr.profile st₁ rest).2
       prefixWeightWith P M dual tr.profile w tr.leaveTime (j :: rest) -
         labelWorkforcePenalty P dual w (last.qTime + 1)
           (last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none)) =
      expectedRouteCost P M tr.route tr.profile tr.leaveTime - (∑ i ∈ tr.route.taskSet, dual.mu i) -
        labelWorkforcePenalty P dual w tr.leaveTime tr.returnTime := by
  cases htasks : tr.route.tasks with
  | nil => exact absurd htasks tr.route.tasks_ne_nil
  | cons j rest =>
    dsimp only
    let st₀ := StochasticTravelModel.initTimingState P tr.leaveTime
    let last := (M.evalTaskSteps tr.profile (M.stepTimingState tr.profile st₀ j) rest).2
    have hne : j :: rest ≠ [] := by simp
    have hpref := prefixWeightWith_eq P M dual tr.profile w tr.leaveTime hne
    have htr_eq : tr.returnTime =
        last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none := by
      rw [TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
        StochasticTravelModel.routeFinalTaskState_def, htasks,
        StochasticTravelModel.evalTaskSteps_cons]
    have h1 : tr.leaveTime ≤ last.qTime := by
      have hgt := M.evalTaskSteps_qTime_lt_final_of_ne_nil tr.profile st₀ hne
      have hq0 : st₀.qTime = tr.leaveTime := by
        dsimp only [st₀]; rw [StochasticTravelModel.initTimingState_def]
      rw [hq0, StochasticTravelModel.evalTaskSteps_cons] at hgt
      exact hgt.le
    have hsplit := labelWorkforcePenalty_split P dual w h1 (c := tr.returnTime)
      (by rw [htr_eq]; exact Nat.le_add_right _ _)
    have hcost : expectedRouteCost P M tr.route tr.profile tr.leaveTime =
        ((M.evalTaskSteps tr.profile st₀ (j :: rest)).1.map
          (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum := by
      rw [expectedRouteCost_def, StochasticTravelModel.routeStepRecords_def, htasks]
    rw [StochasticTravelModel.evalTaskSteps_cons] at hpref hcost
    dsimp only [st₀] at hpref hcost
    rw [hpref, ← htr_eq, sum_mu_taskSet_eq_list_of_teamRoute P M dual tr, htasks, hcost]
    dsimp only [st₀, last] at hsplit ⊢; linarith

/-- Exact telescoping identity (`Section 5.1`, L790–792): the `ampPathWeight` of any feasible
`TeamRoute` equals its ARMP reduced cost `ampReducedCost`. -/
theorem pathWeight_eq_ampReducedCost (tr : TeamRoute P M) :
    ampPathWeight P M dual tr.profile tr.leaveTime tr.route.tasks = ampReducedCost P M dual tr := by
  have haux := closedPathWeightAux_eq P M dual (P.req tr.profile) tr
  have hwork : (∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
      dual.delta k τ * (aggWorkforceUsage P M tr k τ : ℝ)) =
      labelWorkforcePenalty P dual (P.req tr.profile) tr.leaveTime tr.returnTime :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ hτ ↦ by
      rw [aggWorkforceUsage_of_mem P M (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2 k]
  rw [ampReducedCost_def, hwork, ← haux]
  cases tr.route.tasks with
  | nil => rfl
  | cons j rest => simp [ampPathWeight, ampPrefixWeight, ampArcWeightEnd, sub_eq_add_neg]

/-- Exact telescoping identity (`Section 5.3`): the `dmpPathWeight` of any feasible
`DisaggTeamRoute` equals its DRMP reduced cost `dmpReducedCost`. -/
theorem dmpPathWeight_eq_dmpReducedCost (dtr : DisaggTeamRoute P M) :
    dmpPathWeight P M dual dtr.teamRoute.profile dtr.skillComp dtr.teamRoute.leaveTime
        dtr.teamRoute.route.tasks = dmpReducedCost P M dual dtr := by
  have haux := closedPathWeightAux_eq P M dual dtr.skillComp dtr.teamRoute
  have hwork : (∑ k : Fin P.numSkills,
      ∑ τ ∈ Finset.Icc dtr.teamRoute.leaveTime dtr.teamRoute.returnTime,
        dual.delta k τ * (disaggWorkforceUsage P M dtr k τ : ℝ)) =
      labelWorkforcePenalty P dual dtr.skillComp dtr.teamRoute.leaveTime
        dtr.teamRoute.returnTime :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ hτ ↦ by
      rw [disaggWorkforceUsage_of_mem P M (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2 k]
  rw [dmpReducedCost_def, hwork, ← haux]
  cases dtr.teamRoute.route.tasks with
  | nil => rfl
  | cons j rest => simp [dmpPathWeight, dmpPrefixWeight, dmpArcWeightEnd, sub_eq_add_neg]

end

end PricingNetwork

end Papers.arxiv_2405_20912
