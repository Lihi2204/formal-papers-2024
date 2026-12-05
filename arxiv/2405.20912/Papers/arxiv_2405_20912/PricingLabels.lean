module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch
Approach for Optimizing Team Formation and Routing for Airport Baggage Handling Tasks with
Stochastic Travel Times", arXiv:2405.20912 (v1), https://arxiv.org/abs/2405.20912. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_20912/README.md. -/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.PricingNetwork

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pricing Labels, Feasibility Predicates, and Core Resource Extensions (Sections 5.2–5.3)

Formalization of task and sink pricing labels, label feasibility predicates, `HasSafePerf`, core
resource extension functions (`initLabel*`, unreset `extendLabel*`, `closeLabel*`), and conversions
between feasible routes and sink labels from Sections 5.2–5.3 of Hagn, Kolisch, Dall'Olio, and
Weltge (`arXiv:2405.20912v1`), proved under standard Lean axioms. Task-resource reset extensions,
soundness, and the Section 5.2 counterexample live in `PricingReset`.

## Main declarations

- `Papers.arxiv_2405_20912.PricingLabel`, `Papers.arxiv_2405_20912.SinkLabel`,
  `Papers.arxiv_2405_20912.IsFeasibleLabel`, `Papers.arxiv_2405_20912.HasSafePerf`,
  `Papers.arxiv_2405_20912.IsFeasibleAMPLabel`, `Papers.arxiv_2405_20912.IsFeasibleDMPLabel`,
  `Papers.arxiv_2405_20912.IsFeasibleSinkLabel`,
  `Papers.arxiv_2405_20912.IsFeasibleAMPSinkLabel`,
  `Papers.arxiv_2405_20912.IsFeasibleDMPSinkLabel`: label structures and feasibility predicates.
- `Papers.arxiv_2405_20912.initLabelAMP`, `Papers.arxiv_2405_20912.initLabelDMP`,
  `Papers.arxiv_2405_20912.extendLabelAMP`, `Papers.arxiv_2405_20912.extendLabelDMP`,
  `Papers.arxiv_2405_20912.closeLabelAMP`, `Papers.arxiv_2405_20912.closeLabelDMP`:
  initialization, unreset task extension, and sink closing resource extension functions.
- `Papers.arxiv_2405_20912.sinkLabelOfTeamRoute`,
  `Papers.arxiv_2405_20912.sinkLabelOfDisaggTeamRoute`,
  `Papers.arxiv_2405_20912.teamRouteOfSinkLabel`,
  `Papers.arxiv_2405_20912.disaggTeamRouteOfSinkLabel`: conversions between feasible routes and
  sink labels preserving reduced costs.

## Source correspondence

- `main.tex` (`\label{section:pricing_step_amp}`, `arXiv:2405.20912v1`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Labels and Feasibility Predicates (Section 5.2) -/

section LabelDefs

variable (P : TaskRoutingProblem)

/-- Pricing label $L = (\mathrm{tl}^L, v, P, T_v^{\mathrm{cost}}, (T_{v,i}^{\mathrm{perf}})_i,
F_v^L, F_v^L(\omega_\gamma))$ ending at task `lastTask` (Section 5.2, L814). -/
@[ext] structure PricingLabel where
  /-- Depot leave time $\mathrm{tl}^L$. -/
  leaveTime : ℕ
  /-- Current terminal task $v$. -/
  lastTask : Fin P.numTasks
  /-- Nonempty task sequence $(v_1, \dots, v_l, v)$ visited from the depot. -/
  path : List (Fin P.numTasks)
  /-- Accumulated reduced cost $T_v^{\mathrm{cost}}$. -/
  cost : ℝ
  /-- Task availability indicators $T_{v,i}^{\mathrm{perf}} \in \{0, 1\}$. -/
  perf : Fin P.numTasks → ℕ
  /-- Finish time distribution $F_v^L$ at `lastTask`. -/
  dist : FinDist
  /-- $\omega_\gamma$-scenario finish time $F_v^L(\omega_\gamma)$ at `lastTask`. -/
  qTime : ℕ

/-- Closed `o - o'` label at the sink node $o'$. -/
@[ext] structure SinkLabel where
  /-- Depot leave time $\mathrm{tl}^L$. -/
  leaveTime : ℕ
  /-- Nonempty elementary task sequence $(v_1, \dots, v_l)$. -/
  path : List (Fin P.numTasks)
  /-- Total reduced cost $T_{o'}^{\mathrm{cost}}$. -/
  cost : ℝ
  /-- Final task availability indicators. -/
  perf : Fin P.numTasks → ℕ
  /-- Finish time distribution at the final visited task. -/
  dist : FinDist
  /-- Depot return time $\mathrm{tr}^L$ under $\omega_\gamma$. -/
  returnTime : ℕ

/-- Extract the `PathTimingState` represented by a `PricingLabel`. -/
def PricingLabel.toTimingState {P : TaskRoutingProblem} (L : PricingLabel P) :
    StochasticTravelModel.PathTimingState P := ⟨some L.lastTask, L.dist, L.qTime⟩

theorem PricingLabel.toTimingState_def {P : TaskRoutingProblem} (L : PricingLabel P) :
    L.toTimingState = ⟨some L.lastTask, L.dist, L.qTime⟩ := by rfl
@[simp] theorem PricingLabel.toTimingState_loc {P : TaskRoutingProblem} (L : PricingLabel P) :
    L.toTimingState.loc = some L.lastTask := by rfl
@[simp] theorem PricingLabel.toTimingState_dist {P : TaskRoutingProblem} (L : PricingLabel P) :
    L.toTimingState.dist = L.dist := by rfl
@[simp] theorem PricingLabel.toTimingState_qTime {P : TaskRoutingProblem} (L : PricingLabel P) :
    L.toTimingState.qTime = L.qTime := by rfl

/-- Standard unreset `perf` invariant: `L.perf i = 1 ↔ i ∉ L.path`. -/
def HasExactPerf {P : TaskRoutingProblem} (L : PricingLabel P) : Prop :=
  ∀ i : Fin P.numTasks, L.perf i = 1 ↔ i ∉ L.path

theorem hasExactPerf_def {P : TaskRoutingProblem} (L : PricingLabel P) :
    HasExactPerf L = (∀ i : Fin P.numTasks, L.perf i = 1 ↔ i ∉ L.path) := by rfl

section
variable (M : StochasticTravelModel P) (dual : DualSolution P)

/-- Feasibility of a task `PricingLabel` in $\mathcal{G}^q$ / $\mathcal{G}^{q,s}$. -/
def IsFeasibleLabel (q : Fin P.numProfiles) (L : PricingLabel P) : Prop :=
  L.path ≠ [] ∧ L.path.getLast? = some L.lastTask ∧ L.path.Nodup ∧
  (∀ i ∈ L.path, q ∈ P.compatProfiles i) ∧ Finset.Icc L.leaveTime L.qTime ⊆ P.horizon ∧
  (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2 =
    L.toTimingState ∧
  (∀ rec ∈ (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).1,
    SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist) ∧
  (∀ i : Fin P.numTasks, L.perf i ≤ 1) ∧ (∀ i : Fin P.numTasks, L.perf i = 0 → i ∈ L.path)

theorem isFeasibleLabel_def (q : Fin P.numProfiles) (L : PricingLabel P) :
    IsFeasibleLabel P M q L =
      (L.path ≠ [] ∧ L.path.getLast? = some L.lastTask ∧ L.path.Nodup ∧
       (∀ i ∈ L.path, q ∈ P.compatProfiles i) ∧ Finset.Icc L.leaveTime L.qTime ⊆ P.horizon ∧
       (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2 =
         L.toTimingState ∧
       (∀ rec ∈
         (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).1,
           SatisfiesChanceConstraint P rec.task rec.dist ∧
             SatisfiesExtTimeWindow P rec.task rec.dist) ∧
       (∀ i : Fin P.numTasks, L.perf i ≤ 1) ∧
       (∀ i : Fin P.numTasks, L.perf i = 0 → i ∈ L.path)) := by rfl

/-- Safe-reset `perf` invariant: if `L.perf i = 1` then either `i ∉ L.path` or no suffix reaching
`i` from `L` can satisfy both chance and extended time-window constraints at all tasks. -/
def HasSafePerf (q : Fin P.numProfiles) (L : PricingLabel P) : Prop :=
  ∀ i : Fin P.numTasks, L.perf i = 1 →
    i ∉ L.path ∨
    ∀ sfx : List (Fin P.numTasks), i ∈ sfx →
      ∃ rec ∈ (M.evalTaskSteps q L.toTimingState sfx).1,
        ¬ (SatisfiesChanceConstraint P rec.task rec.dist ∧
            SatisfiesExtTimeWindow P rec.task rec.dist)

theorem hasSafePerf_def (q : Fin P.numProfiles) (L : PricingLabel P) :
    HasSafePerf P M q L =
      (∀ i : Fin P.numTasks, L.perf i = 1 →
        i ∉ L.path ∨
        ∀ sfx : List (Fin P.numTasks), i ∈ sfx →
          ∃ rec ∈ (M.evalTaskSteps q L.toTimingState sfx).1,
            ¬ (SatisfiesChanceConstraint P rec.task rec.dist ∧
                SatisfiesExtTimeWindow P rec.task rec.dist)) := by rfl

/-- Exact unreset `perf` immediately implies `HasSafePerf`. -/
theorem HasExactPerf.to_safe {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L : PricingLabel P} (h : HasExactPerf L) : HasSafePerf P M q L :=
  fun i hi ↦ Or.inl ((h i).mp hi)

/-- Feasible AMP task label whose reduced cost matches `ampPrefixWeight`. -/
def IsFeasibleAMPLabel (q : Fin P.numProfiles) (L : PricingLabel P) : Prop :=
  IsFeasibleLabel P M q L ∧ L.cost = ampPrefixWeight P M dual q L.leaveTime L.path

theorem isFeasibleAMPLabel_def (q : Fin P.numProfiles) (L : PricingLabel P) :
    IsFeasibleAMPLabel P M dual q L =
      (IsFeasibleLabel P M q L ∧ L.cost = ampPrefixWeight P M dual q L.leaveTime L.path) := by rfl

/-- Feasible DMP task label in $\mathcal{G}^{q,s}$ whose reduced cost matches `dmpPrefixWeight`. -/
def IsFeasibleDMPLabel (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (L : PricingLabel P) : Prop :=
  IsFeasibleLabel P M q L ∧ L.cost = dmpPrefixWeight P M dual q s L.leaveTime L.path

theorem isFeasibleDMPLabel_def (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (L : PricingLabel P) :
    IsFeasibleDMPLabel P M dual q s L =
      (IsFeasibleLabel P M q L ∧
        L.cost = dmpPrefixWeight P M dual q s L.leaveTime L.path) := by rfl

/-- Feasibility of a closed `SinkLabel` in $\mathcal{G}^q$ / $\mathcal{G}^{q,s}$. -/
def IsFeasibleSinkLabel (q : Fin P.numProfiles) (L : SinkLabel P) : Prop :=
  L.path ≠ [] ∧ L.path.Nodup ∧ (∀ i ∈ L.path, q ∈ P.compatProfiles i) ∧
  Finset.Icc L.leaveTime L.returnTime ⊆ P.horizon ∧
  (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2.dist =
    L.dist ∧
  (let st := (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2
   st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc none = L.returnTime) ∧
  (∀ rec ∈ (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).1,
    SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist) ∧
  (∀ i : Fin P.numTasks, L.perf i ≤ 1) ∧ (∀ i : Fin P.numTasks, L.perf i = 0 → i ∈ L.path)

theorem isFeasibleSinkLabel_def (q : Fin P.numProfiles) (L : SinkLabel P) :
    IsFeasibleSinkLabel P M q L =
      (L.path ≠ [] ∧ L.path.Nodup ∧ (∀ i ∈ L.path, q ∈ P.compatProfiles i) ∧
       Finset.Icc L.leaveTime L.returnTime ⊆ P.horizon ∧
       (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2.dist =
         L.dist ∧
       (let st :=
         (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2
        st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc none = L.returnTime) ∧
       (∀ rec ∈
         (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).1,
           SatisfiesChanceConstraint P rec.task rec.dist ∧
             SatisfiesExtTimeWindow P rec.task rec.dist) ∧
       (∀ i : Fin P.numTasks, L.perf i ≤ 1) ∧
       (∀ i : Fin P.numTasks, L.perf i = 0 → i ∈ L.path)) := by rfl

/-- Feasible AMP sink label whose reduced cost matches `ampPathWeight`. -/
def IsFeasibleAMPSinkLabel (q : Fin P.numProfiles) (L : SinkLabel P) : Prop :=
  IsFeasibleSinkLabel P M q L ∧ L.cost = ampPathWeight P M dual q L.leaveTime L.path

theorem isFeasibleAMPSinkLabel_def (q : Fin P.numProfiles) (L : SinkLabel P) :
    IsFeasibleAMPSinkLabel P M dual q L =
      (IsFeasibleSinkLabel P M q L ∧ L.cost = ampPathWeight P M dual q L.leaveTime L.path) :=
  by rfl

/-- Feasible DMP sink label in $\mathcal{G}^{q,s}$ whose reduced cost matches `dmpPathWeight`. -/
def IsFeasibleDMPSinkLabel (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (L : SinkLabel P) : Prop :=
  IsFeasibleSinkLabel P M q L ∧ L.cost = dmpPathWeight P M dual q s L.leaveTime L.path

theorem isFeasibleDMPSinkLabel_def (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (L : SinkLabel P) :
    IsFeasibleDMPSinkLabel P M dual q s L =
      (IsFeasibleSinkLabel P M q L ∧ L.cost = dmpPathWeight P M dual q s L.leaveTime L.path) :=
  by rfl

end

end LabelDefs

section LabelAPI

variable {P : TaskRoutingProblem} {M : StochasticTravelModel P} {dual : DualSolution P}
variable {q : Fin P.numProfiles}

section
variable {L : PricingLabel P}

theorem IsFeasibleLabel.path_ne_nil (h : IsFeasibleLabel P M q L) : L.path ≠ [] := by exact h.1
theorem IsFeasibleLabel.getLast? (h : IsFeasibleLabel P M q L) :
    L.path.getLast? = some L.lastTask := by exact h.2.1
theorem IsFeasibleLabel.nodup (h : IsFeasibleLabel P M q L) : L.path.Nodup := by exact h.2.2.1
theorem IsFeasibleLabel.compat (h : IsFeasibleLabel P M q L) :
    ∀ i ∈ L.path, q ∈ P.compatProfiles i := by exact h.2.2.2.1
theorem IsFeasibleLabel.horizon (h : IsFeasibleLabel P M q L) :
    Finset.Icc L.leaveTime L.qTime ⊆ P.horizon := by exact h.2.2.2.2.1
theorem IsFeasibleLabel.eval_eq (h : IsFeasibleLabel P M q L) :
    (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2 =
      L.toTimingState := by exact h.2.2.2.2.2.1
theorem IsFeasibleLabel.stepRecords_feasible (h : IsFeasibleLabel P M q L) :
    ∀ rec ∈ (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := by exact h.2.2.2.2.2.2.1
theorem IsFeasibleLabel.perf_le_one (h : IsFeasibleLabel P M q L) :
    ∀ i : Fin P.numTasks, L.perf i ≤ 1 := by exact h.2.2.2.2.2.2.2.1
theorem IsFeasibleLabel.perf_eq_zero_mem (h : IsFeasibleLabel P M q L) :
    ∀ i : Fin P.numTasks, L.perf i = 0 → i ∈ L.path := by exact h.2.2.2.2.2.2.2.2
theorem IsFeasibleAMPLabel.feasible (h : IsFeasibleAMPLabel P M dual q L) :
    IsFeasibleLabel P M q L := by exact h.1
theorem IsFeasibleAMPLabel.cost_eq (h : IsFeasibleAMPLabel P M dual q L) :
    L.cost = ampPrefixWeight P M dual q L.leaveTime L.path := by exact h.2
theorem IsFeasibleDMPLabel.feasible {s : Fin P.numSkills → ℕ}
    (h : IsFeasibleDMPLabel P M dual q s L) : IsFeasibleLabel P M q L := by exact h.1
theorem IsFeasibleDMPLabel.cost_eq {s : Fin P.numSkills → ℕ}
    (h : IsFeasibleDMPLabel P M dual q s L) :
    L.cost = dmpPrefixWeight P M dual q s L.leaveTime L.path := by exact h.2

end

section
variable {L : SinkLabel P}

theorem IsFeasibleSinkLabel.path_ne_nil (h : IsFeasibleSinkLabel P M q L) :
    L.path ≠ [] := by exact h.1
theorem IsFeasibleSinkLabel.nodup (h : IsFeasibleSinkLabel P M q L) :
    L.path.Nodup := by exact h.2.1
theorem IsFeasibleSinkLabel.compat (h : IsFeasibleSinkLabel P M q L) :
    ∀ i ∈ L.path, q ∈ P.compatProfiles i := by exact h.2.2.1
theorem IsFeasibleSinkLabel.horizon (h : IsFeasibleSinkLabel P M q L) :
    Finset.Icc L.leaveTime L.returnTime ⊆ P.horizon := by exact h.2.2.2.1
theorem IsFeasibleSinkLabel.eval_dist_eq (h : IsFeasibleSinkLabel P M q L) :
    (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2.dist =
      L.dist := by exact h.2.2.2.2.1
theorem IsFeasibleSinkLabel.returnTime_eq (h : IsFeasibleSinkLabel P M q L) :
    let st := (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2
    st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc none =
      L.returnTime := by exact h.2.2.2.2.2.1
theorem IsFeasibleSinkLabel.stepRecords_feasible (h : IsFeasibleSinkLabel P M q L) :
    ∀ rec ∈ (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := by exact h.2.2.2.2.2.2.1
theorem IsFeasibleSinkLabel.perf_le_one (h : IsFeasibleSinkLabel P M q L) :
    ∀ i : Fin P.numTasks, L.perf i ≤ 1 := by exact h.2.2.2.2.2.2.2.1
theorem IsFeasibleSinkLabel.perf_eq_zero_mem (h : IsFeasibleSinkLabel P M q L) :
    ∀ i : Fin P.numTasks, L.perf i = 0 → i ∈ L.path := by exact h.2.2.2.2.2.2.2.2
theorem IsFeasibleAMPSinkLabel.feasible (h : IsFeasibleAMPSinkLabel P M dual q L) :
    IsFeasibleSinkLabel P M q L := by exact h.1
theorem IsFeasibleAMPSinkLabel.cost_eq (h : IsFeasibleAMPSinkLabel P M dual q L) :
    L.cost = ampPathWeight P M dual q L.leaveTime L.path := by exact h.2
theorem IsFeasibleDMPSinkLabel.feasible {s : Fin P.numSkills → ℕ}
    (h : IsFeasibleDMPSinkLabel P M dual q s L) : IsFeasibleSinkLabel P M q L := by exact h.1
theorem IsFeasibleDMPSinkLabel.cost_eq {s : Fin P.numSkills → ℕ}
    (h : IsFeasibleDMPSinkLabel P M dual q s L) :
    L.cost = dmpPathWeight P M dual q s L.leaveTime L.path := by exact h.2

end

end LabelAPI

section LabelsAndREF

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
variable (q : Fin P.numProfiles)

/-- Initial AMP label for single-task tour `(o, j)` leaving depot at `tl`. -/
noncomputable def initLabelAMP (tl : ℕ) (j : Fin P.numTasks) : PricingLabel P :=
  let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
  ⟨tl, j, [j], ampArcWeightStart P M dual q tl j, fun i ↦ if i = j then 0 else 1, st.dist,
    st.qTime⟩

theorem initLabelAMP_def (tl : ℕ) (j : Fin P.numTasks) :
    initLabelAMP P M dual q tl j =
      let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
      ⟨tl, j, [j], ampArcWeightStart P M dual q tl j, fun i ↦ if i = j then 0 else 1, st.dist,
        st.qTime⟩ := by rfl
@[simp] theorem initLabelAMP_leaveTime (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).leaveTime = tl := by rfl
@[simp] theorem initLabelAMP_lastTask (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).lastTask = j := by rfl
@[simp] theorem initLabelAMP_path (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).path = [j] := by rfl
@[simp] theorem initLabelAMP_cost (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).cost = ampArcWeightStart P M dual q tl j := by rfl
@[simp] theorem initLabelAMP_perf (tl : ℕ) (j i : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).perf i = if i = j then 0 else 1 := by rfl
@[simp] theorem initLabelAMP_dist (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).dist =
      (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).dist := by rfl
@[simp] theorem initLabelAMP_qTime (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).qTime =
      (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime := by rfl
@[simp] theorem initLabelAMP_toTimingState (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelAMP P M dual q tl j).toTimingState =
      M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j := by
  simp [initLabelAMP, PricingLabel.toTimingState_def, StochasticTravelModel.stepTimingState_def]

/-- Initial DMP label for single-task tour `(o, j)` in $\mathcal{G}^{q,s}$ leaving at `tl`. -/
noncomputable def initLabelDMP (s : Fin P.numSkills → ℕ) (tl : ℕ)
    (j : Fin P.numTasks) : PricingLabel P :=
  let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
  ⟨tl, j, [j], dmpArcWeightStart P M dual q s tl j, fun i ↦ if i = j then 0 else 1, st.dist,
    st.qTime⟩

theorem initLabelDMP_def (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    initLabelDMP P M dual q s tl j =
      let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
      ⟨tl, j, [j], dmpArcWeightStart P M dual q s tl j, fun i ↦ if i = j then 0 else 1, st.dist,
        st.qTime⟩ := by rfl
@[simp] theorem initLabelDMP_leaveTime (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).leaveTime = tl := by rfl
@[simp] theorem initLabelDMP_lastTask (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).lastTask = j := by rfl
@[simp] theorem initLabelDMP_path (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).path = [j] := by rfl
@[simp] theorem initLabelDMP_cost (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).cost = dmpArcWeightStart P M dual q s tl j := by rfl
@[simp] theorem initLabelDMP_perf (s : Fin P.numSkills → ℕ) (tl : ℕ) (j i : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).perf i = if i = j then 0 else 1 := by rfl
@[simp] theorem initLabelDMP_dist (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).dist =
      (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).dist := by rfl
@[simp] theorem initLabelDMP_qTime (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).qTime =
      (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime := by rfl
@[simp] theorem initLabelDMP_toTimingState (s : Fin P.numSkills → ℕ) (tl : ℕ)
    (j : Fin P.numTasks) :
    (initLabelDMP P M dual q s tl j).toTimingState =
      M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j := by
  simp [initLabelDMP, PricingLabel.toTimingState_def, StochasticTravelModel.stepTimingState_def]

section
variable (s : Fin P.numSkills → ℕ) (L : PricingLabel P)

/-- Standard unreset AMP label extension along task `j`. -/
noncomputable def extendLabelAMP (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else L.perf i, next.dist, next.qTime⟩

theorem extendLabelAMP_def (j : Fin P.numTasks) :
    extendLabelAMP P M dual q L j =
      let next := M.stepTimingState q L.toTimingState j
      ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j,
        fun i ↦ if i = j then L.perf i - 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelAMP_leaveTime (j : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelAMP_lastTask (j : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).lastTask = j := by rfl
@[simp] theorem extendLabelAMP_path (j : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelAMP_cost (j : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).cost =
      L.cost + ampArcWeightStep P M dual q L.toTimingState j := by rfl
@[simp] theorem extendLabelAMP_perf (j i : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).perf i = if i = j then L.perf i - 1 else L.perf i := by rfl
@[simp] theorem extendLabelAMP_dist (j : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).dist = (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelAMP_qTime (j : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).qTime = (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelAMP_toTimingState (j : Fin P.numTasks) :
    (extendLabelAMP P M dual q L j).toTimingState = M.stepTimingState q L.toTimingState j := by
  simp [extendLabelAMP, PricingLabel.toTimingState_def, StochasticTravelModel.stepTimingState_def]

/-- Standard unreset DMP label extension along task `j` in $\mathcal{G}^{q,s}$. -/
noncomputable def extendLabelDMP (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else L.perf i, next.dist, next.qTime⟩

theorem extendLabelDMP_def (j : Fin P.numTasks) :
    extendLabelDMP P M dual q s L j =
      let next := M.stepTimingState q L.toTimingState j
      ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j,
        fun i ↦ if i = j then L.perf i - 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelDMP_leaveTime (j : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelDMP_lastTask (j : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).lastTask = j := by rfl
@[simp] theorem extendLabelDMP_path (j : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelDMP_cost (j : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).cost =
      L.cost + dmpArcWeightStep P M dual q s L.toTimingState j := by rfl
@[simp] theorem extendLabelDMP_perf (j i : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).perf i =
      if i = j then L.perf i - 1 else L.perf i := by rfl
@[simp] theorem extendLabelDMP_dist (j : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).dist =
      (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelDMP_qTime (j : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).qTime =
      (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelDMP_toTimingState (j : Fin P.numTasks) :
    (extendLabelDMP P M dual q s L j).toTimingState = M.stepTimingState q L.toTimingState j := by
  simp [extendLabelDMP, PricingLabel.toTimingState_def, StochasticTravelModel.stepTimingState_def]

/-- Close a task label `L` along `(L.lastTask, o')` to obtain an AMP `SinkLabel`. -/
noncomputable def closeLabelAMP : SinkLabel P :=
  let tr := L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none
  ⟨L.leaveTime, L.path, L.cost + ampArcWeightEnd P M dual q L.toTimingState, L.perf, L.dist, tr⟩

theorem closeLabelAMP_def :
    closeLabelAMP P M dual q L =
      let tr := L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none
      ⟨L.leaveTime, L.path, L.cost + ampArcWeightEnd P M dual q L.toTimingState, L.perf,
        L.dist, tr⟩ := by rfl
@[simp] theorem closeLabelAMP_leaveTime : (closeLabelAMP P M dual q L).leaveTime = L.leaveTime :=
  by rfl
@[simp] theorem closeLabelAMP_path : (closeLabelAMP P M dual q L).path = L.path := by rfl
@[simp] theorem closeLabelAMP_cost :
    (closeLabelAMP P M dual q L).cost =
      L.cost + ampArcWeightEnd P M dual q L.toTimingState := by rfl
@[simp] theorem closeLabelAMP_perf : (closeLabelAMP P M dual q L).perf = L.perf := by rfl
@[simp] theorem closeLabelAMP_dist : (closeLabelAMP P M dual q L).dist = L.dist := by rfl
@[simp] theorem closeLabelAMP_returnTime :
    (closeLabelAMP P M dual q L).returnTime =
      L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none := by rfl

/-- Close a task label `L` along `(L.lastTask, o')` to obtain a DMP `SinkLabel`. -/
noncomputable def closeLabelDMP : SinkLabel P :=
  let tr := L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none
  ⟨L.leaveTime, L.path, L.cost + dmpArcWeightEnd P M dual s L.toTimingState, L.perf, L.dist, tr⟩

theorem closeLabelDMP_def :
    closeLabelDMP P M dual s L =
      let tr := L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none
      ⟨L.leaveTime, L.path, L.cost + dmpArcWeightEnd P M dual s L.toTimingState, L.perf,
        L.dist, tr⟩ := by rfl
@[simp] theorem closeLabelDMP_leaveTime : (closeLabelDMP P M dual s L).leaveTime = L.leaveTime :=
  by rfl
@[simp] theorem closeLabelDMP_path : (closeLabelDMP P M dual s L).path = L.path := by rfl
@[simp] theorem closeLabelDMP_cost :
    (closeLabelDMP P M dual s L).cost =
      L.cost + dmpArcWeightEnd P M dual s L.toTimingState := by rfl
@[simp] theorem closeLabelDMP_perf : (closeLabelDMP P M dual s L).perf = L.perf := by rfl
@[simp] theorem closeLabelDMP_dist : (closeLabelDMP P M dual s L).dist = L.dist := by rfl
@[simp] theorem closeLabelDMP_returnTime :
    (closeLabelDMP P M dual s L).returnTime =
      L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none := by rfl

end

/-- Build a feasible AMP `SinkLabel` from a feasible `TeamRoute`. -/
noncomputable def sinkLabelOfTeamRoute (tr : TeamRoute P M) : SinkLabel P :=
  let st := M.routeFinalTaskState tr.route tr.profile tr.leaveTime
  ⟨tr.leaveTime, tr.route.tasks, ampReducedCost P M dual tr,
    fun i ↦ if i ∈ tr.route.tasks then 0 else 1, st.dist, tr.returnTime⟩

theorem sinkLabelOfTeamRoute_def (tr : TeamRoute P M) :
    sinkLabelOfTeamRoute P M dual tr =
      let st := M.routeFinalTaskState tr.route tr.profile tr.leaveTime
      ⟨tr.leaveTime, tr.route.tasks, ampReducedCost P M dual tr,
        fun i ↦ if i ∈ tr.route.tasks then 0 else 1, st.dist, tr.returnTime⟩ := by rfl
@[simp] theorem sinkLabelOfTeamRoute_leaveTime (tr : TeamRoute P M) :
    (sinkLabelOfTeamRoute P M dual tr).leaveTime = tr.leaveTime := by rfl
@[simp] theorem sinkLabelOfTeamRoute_path (tr : TeamRoute P M) :
    (sinkLabelOfTeamRoute P M dual tr).path = tr.route.tasks := by rfl
@[simp] theorem sinkLabelOfTeamRoute_cost (tr : TeamRoute P M) :
    (sinkLabelOfTeamRoute P M dual tr).cost = ampReducedCost P M dual tr := by rfl
@[simp] theorem sinkLabelOfTeamRoute_perf (tr : TeamRoute P M) (i : Fin P.numTasks) :
    (sinkLabelOfTeamRoute P M dual tr).perf i = if i ∈ tr.route.tasks then 0 else 1 := by rfl
@[simp] theorem sinkLabelOfTeamRoute_dist (tr : TeamRoute P M) :
    (sinkLabelOfTeamRoute P M dual tr).dist =
      (M.routeFinalTaskState tr.route tr.profile tr.leaveTime).dist := by rfl
@[simp] theorem sinkLabelOfTeamRoute_returnTime (tr : TeamRoute P M) :
    (sinkLabelOfTeamRoute P M dual tr).returnTime = tr.returnTime := by rfl

/-- Build a feasible DMP `SinkLabel` from a feasible `DisaggTeamRoute`. -/
noncomputable def sinkLabelOfDisaggTeamRoute (dtr : DisaggTeamRoute P M) : SinkLabel P :=
  let st := M.routeFinalTaskState dtr.teamRoute.route dtr.teamRoute.profile
    dtr.teamRoute.leaveTime
  ⟨dtr.teamRoute.leaveTime, dtr.teamRoute.route.tasks, dmpReducedCost P M dual dtr,
    fun i ↦ if i ∈ dtr.teamRoute.route.tasks then 0 else 1, st.dist, dtr.teamRoute.returnTime⟩

theorem sinkLabelOfDisaggTeamRoute_def (dtr : DisaggTeamRoute P M) :
    sinkLabelOfDisaggTeamRoute P M dual dtr =
      let st := M.routeFinalTaskState dtr.teamRoute.route dtr.teamRoute.profile
        dtr.teamRoute.leaveTime
      ⟨dtr.teamRoute.leaveTime, dtr.teamRoute.route.tasks, dmpReducedCost P M dual dtr,
        fun i ↦ if i ∈ dtr.teamRoute.route.tasks then 0 else 1, st.dist,
        dtr.teamRoute.returnTime⟩ := by rfl
@[simp] theorem sinkLabelOfDisaggTeamRoute_leaveTime (dtr : DisaggTeamRoute P M) :
    (sinkLabelOfDisaggTeamRoute P M dual dtr).leaveTime = dtr.teamRoute.leaveTime := by rfl
@[simp] theorem sinkLabelOfDisaggTeamRoute_path (dtr : DisaggTeamRoute P M) :
    (sinkLabelOfDisaggTeamRoute P M dual dtr).path = dtr.teamRoute.route.tasks := by rfl
@[simp] theorem sinkLabelOfDisaggTeamRoute_cost (dtr : DisaggTeamRoute P M) :
    (sinkLabelOfDisaggTeamRoute P M dual dtr).cost = dmpReducedCost P M dual dtr := by rfl
@[simp] theorem sinkLabelOfDisaggTeamRoute_perf (dtr : DisaggTeamRoute P M)
    (i : Fin P.numTasks) :
    (sinkLabelOfDisaggTeamRoute P M dual dtr).perf i =
      if i ∈ dtr.teamRoute.route.tasks then 0 else 1 := by rfl
@[simp] theorem sinkLabelOfDisaggTeamRoute_dist (dtr : DisaggTeamRoute P M) :
    (sinkLabelOfDisaggTeamRoute P M dual dtr).dist =
      (M.routeFinalTaskState dtr.teamRoute.route dtr.teamRoute.profile
        dtr.teamRoute.leaveTime).dist := by rfl
@[simp] theorem sinkLabelOfDisaggTeamRoute_returnTime (dtr : DisaggTeamRoute P M) :
    (sinkLabelOfDisaggTeamRoute P M dual dtr).returnTime = dtr.teamRoute.returnTime := by rfl

private lemma isFeasibleSinkLabel_of_teamRoute (tr : TeamRoute P M) (c : ℝ) :
    IsFeasibleSinkLabel P M tr.profile
      ⟨tr.leaveTime, tr.route.tasks, c, fun i ↦ if i ∈ tr.route.tasks then 0 else 1,
        (M.routeFinalTaskState tr.route tr.profile tr.leaveTime).dist, tr.returnTime⟩ := by
  refine ⟨tr.route.tasks_ne_nil, (tr.route.isElementary_def).mp tr.isElementary,
    fun i hi ↦ (P.mem_routeProfiles_iff tr.route tr.profile).mp tr.profile_mem_routeProfiles i
      ((tr.route.mem_taskSet_iff i).mpr hi), tr.interval_subset_horizon,
    by rw [StochasticTravelModel.routeFinalTaskState_def],
    by simp [TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
         StochasticTravelModel.routeFinalTaskState_def],
    by simpa [StochasticTravelModel.routeStepRecords_def] using tr.stepRecords_feasible,
    fun i ↦ by dsimp only; split_ifs <;> omega,
    fun i hi ↦ by dsimp only at hi; by_cases h : i ∈ tr.route.tasks <;> simp [h] at hi ⊢⟩

/-- A feasible `TeamRoute` induces a feasible AMP sink label of cost `ampReducedCost`. -/
theorem isFeasibleAMPSinkLabel_sinkLabelOfTeamRoute (tr : TeamRoute P M) :
    IsFeasibleAMPSinkLabel P M dual tr.profile (sinkLabelOfTeamRoute P M dual tr) :=
  ⟨isFeasibleSinkLabel_of_teamRoute P M tr _, (pathWeight_eq_ampReducedCost P M dual tr).symm⟩

/-- A feasible `DisaggTeamRoute` induces a feasible DMP sink label of cost `dmpReducedCost`. -/
theorem isFeasibleDMPSinkLabel_sinkLabelOfDisaggTeamRoute (dtr : DisaggTeamRoute P M) :
    IsFeasibleDMPSinkLabel P M dual dtr.teamRoute.profile dtr.skillComp
      (sinkLabelOfDisaggTeamRoute P M dual dtr) :=
  ⟨isFeasibleSinkLabel_of_teamRoute P M dtr.teamRoute _,
    (dmpPathWeight_eq_dmpReducedCost P M dual dtr).symm⟩

/-- Reconstruct a feasible `TeamRoute` from a feasible `SinkLabel`. -/
noncomputable def teamRouteOfSinkLabel (L : SinkLabel P)
    (hfeas : IsFeasibleSinkLabel P M q L) : TeamRoute P M :=
  let r : Route P.numTasks := ⟨L.path, hfeas.1⟩
  { route := r, profile := q, leaveTime := L.leaveTime
    feasible := by
      rw [isFeasibleTeamRoute_def]
      refine ⟨hfeas.2.1, (P.mem_routeProfiles_iff r q).mpr fun i hi ↦
        hfeas.2.2.1 i ((r.mem_taskSet_iff i).mp hi), ?_, ?_⟩
      · have hret : M.routeReturnTime r q L.leaveTime = L.returnTime := by
          rw [StochasticTravelModel.routeReturnTime_def,
            StochasticTravelModel.routeFinalTaskState_def]
          exact hfeas.2.2.2.2.2.1
        exact hret ▸ hfeas.2.2.2.1
      · simpa [StochasticTravelModel.routeStepRecords_def] using hfeas.2.2.2.2.2.2.1 }

@[simp] theorem teamRouteOfSinkLabel_route (L : SinkLabel P)
    (hfeas : IsFeasibleSinkLabel P M q L) :
    (teamRouteOfSinkLabel P M q L hfeas).route = ⟨L.path, hfeas.path_ne_nil⟩ := by rfl
theorem teamRouteOfSinkLabel_tasks (L : SinkLabel P) (hfeas : IsFeasibleSinkLabel P M q L) :
    (teamRouteOfSinkLabel P M q L hfeas).route.tasks = L.path := by rfl
@[simp] theorem teamRouteOfSinkLabel_profile (L : SinkLabel P)
    (hfeas : IsFeasibleSinkLabel P M q L) :
    (teamRouteOfSinkLabel P M q L hfeas).profile = q := by rfl
@[simp] theorem teamRouteOfSinkLabel_leaveTime (L : SinkLabel P)
    (hfeas : IsFeasibleSinkLabel P M q L) :
    (teamRouteOfSinkLabel P M q L hfeas).leaveTime = L.leaveTime := by rfl
@[simp] theorem teamRouteOfSinkLabel_returnTime (L : SinkLabel P)
    (hfeas : IsFeasibleSinkLabel P M q L) :
    (teamRouteOfSinkLabel P M q L hfeas).returnTime = L.returnTime := by
  rw [TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
    StochasticTravelModel.routeFinalTaskState_def]
  exact hfeas.returnTime_eq

/-- Reconstruct a feasible `DisaggTeamRoute` from a feasible `SinkLabel` and assignable `s`. -/
noncomputable def disaggTeamRouteOfSinkLabel (s : Fin P.numSkills → ℕ)
    (hs : s ∈ P.skillComps q) (L : SinkLabel P) (hfeas : IsFeasibleSinkLabel P M q L) :
    DisaggTeamRoute P M :=
  ⟨teamRouteOfSinkLabel P M q L hfeas, s, (P.mem_skillComps_iff q s).mp hs⟩

@[simp] theorem disaggTeamRouteOfSinkLabel_teamRoute (s : Fin P.numSkills → ℕ)
    (hs : s ∈ P.skillComps q) (L : SinkLabel P) (hfeas : IsFeasibleSinkLabel P M q L) :
    (disaggTeamRouteOfSinkLabel P M q s hs L hfeas).teamRoute =
      teamRouteOfSinkLabel P M q L hfeas := by rfl
@[simp] theorem disaggTeamRouteOfSinkLabel_skillComp (s : Fin P.numSkills → ℕ)
    (hs : s ∈ P.skillComps q) (L : SinkLabel P) (hfeas : IsFeasibleSinkLabel P M q L) :
    (disaggTeamRouteOfSinkLabel P M q s hs L hfeas).skillComp = s := by rfl

/-- The AMP reduced cost of `teamRouteOfSinkLabel` agrees with `L.cost`. -/
theorem ampReducedCost_teamRouteOfSinkLabel (L : SinkLabel P)
    (hfeas : IsFeasibleAMPSinkLabel P M dual q L) :
    ampReducedCost P M dual (teamRouteOfSinkLabel P M q L hfeas.feasible) = L.cost := by
  rw [← pathWeight_eq_ampReducedCost]; exact hfeas.cost_eq.symm

/-- The DMP reduced cost of `disaggTeamRouteOfSinkLabel` agrees with `L.cost`. -/
theorem dmpReducedCost_disaggTeamRouteOfSinkLabel (s : Fin P.numSkills → ℕ)
    (hs : s ∈ P.skillComps q) (L : SinkLabel P)
    (hfeas : IsFeasibleDMPSinkLabel P M dual q s L) :
    dmpReducedCost P M dual (disaggTeamRouteOfSinkLabel P M q s hs L hfeas.feasible) = L.cost := by
  rw [← dmpPathWeight_eq_dmpReducedCost]; exact hfeas.cost_eq.symm

private lemma isFeasibleLabel_init (tl : ℕ) (j : Fin P.numTasks) (c : ℝ)
    (hq : q ∈ P.compatProfiles j)
    (hhor : Finset.Icc tl (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime
      ⊆ P.horizon)
    (hstep :
      let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
      SatisfiesChanceConstraint P j st.dist ∧ SatisfiesExtTimeWindow P j st.dist) :
    let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
    IsFeasibleLabel P M q ⟨tl, j, [j], c, fun i ↦ if i = j then 0 else 1, st.dist, st.qTime⟩ := by
  refine ⟨by simp, by simp, by simp,
    fun i hi ↦ by rw [List.mem_singleton] at hi; subst hi; exact hq, hhor,
    by simp [PricingLabel.toTimingState_def, StochasticTravelModel.stepTimingState_def],
    fun rec hrec ↦ by
      simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hrec; subst hrec; exact hstep,
    fun i ↦ by dsimp only; split_ifs <;> omega,
    fun i hi ↦ by dsimp only at hi; by_cases hij : i = j <;> simp [hij] at hi ⊢⟩

/-- Feasibility of `initLabelAMP` when the single task satisfies horizon, chance, and extended
time-window constraints. -/
theorem isFeasibleAMPLabel_initLabelAMP (tl : ℕ) (j : Fin P.numTasks)
    (hq : q ∈ P.compatProfiles j)
    (hhor : Finset.Icc tl (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime
      ⊆ P.horizon)
    (hstep :
      let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
      SatisfiesChanceConstraint P j st.dist ∧ SatisfiesExtTimeWindow P j st.dist) :
    IsFeasibleAMPLabel P M dual q (initLabelAMP P M dual q tl j) := by
  refine ⟨isFeasibleLabel_init P M q tl j _ hq hhor hstep, ?_⟩
  rw [initLabelAMP_cost, initLabelAMP_leaveTime, initLabelAMP_path, ampPrefixWeight_def,
    prefixWeightWith_cons, chainWeightWith_nil, ampArcWeightStart_def]
  ring

/-- Feasibility of `initLabelDMP` when the single task satisfies horizon, chance, and extended
time-window constraints. -/
theorem isFeasibleDMPLabel_initLabelDMP (s : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks)
    (hq : q ∈ P.compatProfiles j)
    (hhor : Finset.Icc tl (M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j).qTime
      ⊆ P.horizon)
    (hstep :
      let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) j
      SatisfiesChanceConstraint P j st.dist ∧ SatisfiesExtTimeWindow P j st.dist) :
    IsFeasibleDMPLabel P M dual q s (initLabelDMP P M dual q s tl j) := by
  refine ⟨isFeasibleLabel_init P M q tl j _ hq hhor hstep, ?_⟩
  rw [initLabelDMP_cost, initLabelDMP_leaveTime, initLabelDMP_path, dmpPrefixWeight_def,
    prefixWeightWith_cons, chainWeightWith_nil, dmpArcWeightStart_def]
  ring

/-- Extending a feasible label along an unvisited compatible task `j` yields a feasible label
when the new step satisfies horizon, chance, and extended time-window constraints. -/
theorem isFeasibleLabel_extend (L L' : PricingLabel P) (j : Fin P.numTasks)
    (hfeas : IsFeasibleLabel P M q L) (hnot : j ∉ L.path) (hq : q ∈ P.compatProfiles j)
    (hleave : L'.leaveTime = L.leaveTime) (hlast : L'.lastTask = j)
    (hpath : L'.path = L.path ++ [j])
    (hdist : L'.dist = (M.stepTimingState q L.toTimingState j).dist)
    (hqT : L'.qTime = (M.stepTimingState q L.toTimingState j).qTime)
    (hperf_le : ∀ i, L'.perf i ≤ 1) (hperf_zero : ∀ i, L'.perf i = 0 → i ∈ L'.path)
    (hhor : Finset.Icc L.leaveTime (M.stepTimingState q L.toTimingState j).qTime ⊆ P.horizon)
    (hstep :
      let next := M.stepTimingState q L.toTimingState j
      SatisfiesChanceConstraint P j next.dist ∧ SatisfiesExtTimeWindow P j next.dist) :
    IsFeasibleLabel P M q L' := by
  rcases hfeas with ⟨_, _, hnd, hc, _, hst, hrecs, _, _⟩
  refine ⟨by rw [hpath]; simp, by rw [hpath, hlast]; simp, ?_, ?_, ?_, ?_, ?_, hperf_le,
    hperf_zero⟩
  · rw [hpath, List.nodup_append]
    exact ⟨hnd, List.nodup_singleton j, fun a ha b hb ↦ by
      rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hnot (h ▸ ha)⟩
  · intro i hi; rw [hpath, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact hc i hi
    · exact hq
  · rw [hleave, hqT]; exact hhor
  · rw [hleave, hpath, M.evalTaskSteps_append]; dsimp only; rw [hst]
    simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
    rw [PricingLabel.toTimingState_def L', hlast, hdist, hqT,
      StochasticTravelModel.stepTimingState_def]
  · intro rec hrec; rw [hleave, hpath, M.evalTaskSteps_append] at hrec
    dsimp only at hrec; rw [hst] at hrec
    simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrec
    rcases hrec with hrec | rfl
    · exact hrecs rec hrec
    · exact hstep

/-- Exact `perf` (`HasExactPerf`) is preserved by standard unreset `extendLabelAMP` and
`extendLabelDMP`. -/
theorem hasExactPerf_extend_of_hasExactPerf {P : TaskRoutingProblem} {L L' : PricingLabel P}
    {j : Fin P.numTasks} (h : HasExactPerf L) (hpath : L'.path = L.path ++ [j])
    (hperf : ∀ i, L'.perf i = if i = j then L.perf i - 1 else L.perf i)
    (hle : ∀ i, L.perf i ≤ 1) : HasExactPerf L' := by
  intro i; rw [hperf i, hpath, List.mem_append, List.mem_singleton, not_or]
  split_ifs with hij
  · subst hij; have h0 : L.perf i - 1 = 0 := by have := hle i; omega
    simp [h0]
  · exact (h i).trans (by simp [hij])

private lemma isFeasibleSinkLabel_close (L : PricingLabel P) (c : ℝ)
    (hfeas : IsFeasibleLabel P M q L)
    (hhor : Finset.Icc L.leaveTime
      (L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none) ⊆
      P.horizon) :
    IsFeasibleSinkLabel P M q ⟨L.leaveTime, L.path, c, L.perf, L.dist,
      L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none⟩ := by
  rcases hfeas with ⟨hne, _, hnd, hc, _, hst, hrecs, hple, hpz⟩
  let ev := (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2
  have hd : ev.dist = L.dist := by dsimp only [ev]; rw [hst, PricingLabel.toTimingState_def]
  have hl : ev.loc = some L.lastTask := by dsimp only [ev]; rw [hst, PricingLabel.toTimingState_def]
  have hq : ev.qTime = L.qTime := by dsimp only [ev]; rw [hst, PricingLabel.toTimingState_def]
  refine ⟨hne, hnd, hc, hhor, hd, ?_, hrecs, hple, hpz⟩
  dsimp only; rw [hd, hl, hq]

/-- Closing a feasible AMP task label produces a feasible AMP sink label when
`[tl, tr] ⊆ horizon`. -/
theorem isFeasibleAMPSinkLabel_closeLabelAMP (L : PricingLabel P)
    (hfeas : IsFeasibleAMPLabel P M dual q L)
    (hhor : Finset.Icc L.leaveTime
      (L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none) ⊆
      P.horizon) :
    IsFeasibleAMPSinkLabel P M dual q (closeLabelAMP P M dual q L) := by
  refine ⟨isFeasibleSinkLabel_close P M q L _ hfeas.1 hhor, ?_⟩
  cases htasks : L.path with
  | nil => exact absurd htasks hfeas.1.1
  | cons j rest =>
    rw [closeLabelAMP_cost, closeLabelAMP_leaveTime, closeLabelAMP_path, hfeas.2, htasks]
    have hfinal : (M.evalTaskSteps q (M.stepTimingState q
        (StochasticTravelModel.initTimingState P L.leaveTime) j) rest).2 = L.toTimingState := by
      simpa [StochasticTravelModel.evalTaskSteps_cons, htasks] using hfeas.1.2.2.2.2.2.1
    rw [ampPathWeight_cons, hfinal, ← htasks]

/-- Closing a feasible DMP task label produces a feasible DMP sink label when
`[tl, tr] ⊆ horizon`. -/
theorem isFeasibleDMPSinkLabel_closeLabelDMP (s : Fin P.numSkills → ℕ) (L : PricingLabel P)
    (hfeas : IsFeasibleDMPLabel P M dual q s L)
    (hhor : Finset.Icc L.leaveTime
      (L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none) ⊆
      P.horizon) :
    IsFeasibleDMPSinkLabel P M dual q s (closeLabelDMP P M dual s L) := by
  refine ⟨isFeasibleSinkLabel_close P M q L _ hfeas.1 hhor, ?_⟩
  cases htasks : L.path with
  | nil => exact absurd htasks hfeas.1.1
  | cons j rest =>
    rw [closeLabelDMP_cost, closeLabelDMP_leaveTime, closeLabelDMP_path, hfeas.2, htasks]
    have hfinal : (M.evalTaskSteps q (M.stepTimingState q
        (StochasticTravelModel.initTimingState P L.leaveTime) j) rest).2 = L.toTimingState := by
      simpa [StochasticTravelModel.evalTaskSteps_cons, htasks] using hfeas.1.2.2.2.2.2.1
    rw [dmpPathWeight_cons, hfinal, ← htasks]

end LabelsAndREF

end Papers.arxiv_2405_20912
