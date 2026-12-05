module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roel Brouwer, Marjan van den Akker, Han
   Hoogeveen, "A hybrid optimization framework for the General Continuous Energy-Constrained
   Scheduling Problem", arXiv:2403.03039 (v1), https://arxiv.org/abs/2403.03039v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03039.ContinuousModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Event-Based MILP Formulation, Simultaneous-Event Erratum, and Tournament Bijection

This module formalizes the mixed-integer linear programming (MILP) formulation for the General
Continuous Energy-Constrained Scheduling Problem (GCECSP) with step-wise completion cost functions,
establishes a counterexample to the literal printed constraints on simultaneous events, and proves
the tournament bijection and immediate-successor variable characterization for the repaired
transitive MILP from Brouwer, van den Akker, and Hoogeveen (`arXiv:2403.03039v1`) under standard
Lean axioms.

## Main declarations

- `MILPSolution`, `milpObjective`: MILP decision variables and step-wise objective value.
- `IsPrintedMILPFeasible`: literal feasibility predicate encoding the printed MILP constraints and
  variable domains.
- `erratum1Instance`, `erratum1Cost`, `isStrictlyWellFormed_erratum1Instance`,
  `isWellFormedCost_erratum1Cost`, `not_exists_isFeasibleSchedule_erratum1`,
  `exists_isPrintedMILPFeasible_erratum1`: standing-assumption-compliant nine-job counterexample
  showing that simultaneous plannable events with a non-transitive binary tournament make the
  literal printed MILP feasible when no continuous-time feasible schedule exists.
- `sum_plannableEvent`: canonical decomposition of sums over `PlannableEvent n` into start and
  completion sums.
- `IsTransitiveOrderVars`, `IsMILPFeasible`: repaired transitive MILP formulation.
- `orderOfTournament`, `orderOfTournament_spec`, `eventOrder_unique_of_orderVars`, `orderOfMILP`:
  canonical bijection from transitive binary order variables to `EventOrder`, together with
  projection and immediate-successor characterization lemmas (`IsMILPFeasible.a_eq_ite_posOf`,
  `IsMILPFeasible.t_le_of_posOf_lt`, `IsMILPFeasible.sum_a_plannable_eq`,
  `IsMILPFeasible.b_eq_one_iff`).

## Source correspondence

- `gcecsp-paper.tex`,
  `\label{eq:objective}` through `\label{eq:min-processing-window}`: `MILPSolution`,
  `milpObjective`, `IsPrintedMILPFeasible`, `IsTransitiveOrderVars`, `IsMILPFeasible`,
  `orderOfTournament`, `orderOfMILP`, and `IsMILPFeasible.b_eq_one_iff`.

## Formalization Notes

- In `arXiv:2403.03039v1`, Section 3.1, Equations (2)–(16) (`\label{eq:event-order}` through
  `\label{eq:min-processing-window}`) and the variable-domain constraints omit tournament
  transitivity `a_{u, v} + a_{v, w} ≤ 1 + a_{u, w}` on the binary event-order variables `a`.
  Whenever three or more events occur at identical timestamps `t_u = t_v = t_w`, Equation (2)
  places no restriction on `a` among those simultaneous events, permitting cyclic `3`-tournaments
  that disconnect the successor variables `b` from consecutive time intervals (`erratum1Instance`,
  `not_exists_isFeasibleSchedule_erratum1`, `exists_isPrintedMILPFeasible_erratum1`). Adding
  `IsTransitiveOrderVars` restores exact tournament-order correspondence (`IsMILPFeasible`,
  `orderOfMILP`, `IsMILPFeasible.b_eq_one_iff`).
-/

public section

namespace Papers.arxiv_2403_03039

/-! ### MILP Decision Variables, Objective, and Printed Constraints -/

/-- Assignment of continuous and binary decision variables in the event-based MILP formulation for
`n` jobs and `k`-piece step-wise cost functions. -/
@[ext]
structure MILPSolution (n k : ℕ) where
  /-- Event timestamp variables `t_i` for all plannable and fixed-time events. -/
  t : Event n k → ℝ
  /-- Resource energy consumption variables `p_{j, i}` of job `j` attributed to plannable event
  `i`. -/
  p : Fin n → PlannableEvent n → ℝ
  /-- Binary pairwise event-ordering variables `a_{u, v}` across all events. -/
  a : Event n k → Event n k → ℝ
  /-- Binary immediate-successor variables `b_{i, i'}` across plannable events. -/
  b : PlannableEvent n → PlannableEvent n → ℝ

/-- MILP step-wise completion cost objective accumulating base weights `w_{j, 0}` and jump
penalties `w_{j, m+1} * a_{\mathrm{jump}(j, m), \mathrm{completion}(j)}` when `1 ≤ k` (and `0`
when `k = 0`). -/
noncomputable def milpObjective {n k : ℕ} (cost : StepwiseCostParams n k)
    (sol : MILPSolution n k) : ℝ :=
  if hk : 1 ≤ k then
    ∑ j : Fin n, (cost.weight j ⟨0, hk⟩ +
      ∑ m : Fin (k - 1), cost.weight j ⟨m.1 + 1, by omega⟩ * sol.a (.jump j m) (.completion j))
  else 0

theorem milpObjective_def {n k : ℕ} (cost : StepwiseCostParams n k) (sol : MILPSolution n k) :
    milpObjective cost sol = if hk : 1 ≤ k then
      ∑ j : Fin n, (cost.weight j ⟨0, hk⟩ +
        ∑ m : Fin (k - 1), cost.weight j ⟨m.1 + 1, by omega⟩ * sol.a (.jump j m) (.completion j))
    else 0 := by rfl

/-- Formula for `milpObjective` when `1 ≤ k`. -/
@[simp] theorem milpObjective_of_one_le {n k : ℕ} (cost : StepwiseCostParams n k)
    (sol : MILPSolution n k) (hk : 1 ≤ k) :
    milpObjective cost sol = ∑ j : Fin n, (cost.weight j ⟨0, hk⟩ +
      ∑ m : Fin (k - 1),
        cost.weight j ⟨m.1 + 1, by omega⟩ * sol.a (.jump j m) (.completion j)) := by
  simp [milpObjective, hk]

/-- When `k = 0`, `milpObjective` evaluates to `0`. -/
@[simp] theorem milpObjective_zero {n : ℕ} (cost : StepwiseCostParams n 0)
    (sol : MILPSolution n 0) : milpObjective cost sol = 0 := by
  simp [milpObjective]

/-- Literal feasibility predicate for the printed event-based MILP formulation with big-`M`
constant `M`, consisting of the fifteen linear constraint families and six variable-domain
conditions as written in the source formulation. -/
def IsPrintedMILPFeasible {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (M : ℝ) (sol : MILPSolution n k) : Prop :=
  (∀ u v : Event n k, u ≠ v → sol.t u ≤ sol.t v + M * sol.a v u) ∧
  (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
  (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
  (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
  (∀ (j : Fin n) (i i' : PlannableEvent n), i ≠ i' →
    inst.lowerRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) -
      (1 - sol.b i i') * M - (1 - sol.a (.start j) (.ofPlannable i')) * M -
      (1 - sol.a (.ofPlannable i) (.completion j)) * M ≤ sol.p j i) ∧
  (∀ (j : Fin n) (i i' : PlannableEvent n), i ≠ i' →
    sol.p j i ≤ inst.upperRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
      M * sol.a (.ofPlannable i') (.ofPlannable i)) ∧
  (∀ (j : Fin n) (i : PlannableEvent n),
    sol.p j i ≤ sol.a (.ofPlannable i) (.completion j) * M) ∧
  (∀ (j : Fin n) (i : PlannableEvent n),
    sol.p j i ≤ (1 - sol.a (.ofPlannable i) (.start j)) * M) ∧
  (∀ i i' : PlannableEvent n, i ≠ i' →
    (∑ j : Fin n, sol.p j i) ≤
      inst.capacity * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
        M * sol.a (.ofPlannable i') (.ofPlannable i)) ∧
  (∀ u v : Event n k, eventEquivFin n k u < eventEquivFin n k v →
    sol.a u v + sol.a v u = 1) ∧
  (∀ i i' : PlannableEvent n, i ≠ i' →
    (∑ i'' : PlannableEvent n,
      (sol.a (.ofPlannable i) (.ofPlannable i'') -
        sol.a (.ofPlannable i') (.ofPlannable i''))) ≤ 1 + (1 - sol.b i i') * M) ∧
  (∀ i i' : PlannableEvent n, i ≠ i' →
    1 - (1 - sol.b i i') * M ≤
      (∑ i'' : PlannableEvent n,
        (sol.a (.ofPlannable i) (.ofPlannable i'') -
          sol.a (.ofPlannable i') (.ofPlannable i'')))) ∧
  ((∑ i : PlannableEvent n, ∑ i' ∈ Finset.univ.erase i, sol.b i i') =
    ((2 * n - 1 : ℕ) : ℝ)) ∧
  (∀ j : Fin n, sol.t (.completion j) - sol.t (.start j) ≤
    inst.energyReq j / inst.lowerRate j) ∧
  (∀ j : Fin n, inst.energyReq j / inst.upperRate j ≤
    sol.t (.completion j) - sol.t (.start j)) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
  (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
  (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
  (∀ u v : Event n k, u ≠ v → (sol.a u v = 0 ∨ sol.a u v = 1)) ∧
  (∀ u : Event n k, sol.a u u = 0) ∧
  (∀ i i' : PlannableEvent n, i ≠ i' → (sol.b i i' = 0 ∨ sol.b i i' = 1))

theorem isPrintedMILPFeasible_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (M : ℝ) (sol : MILPSolution n k) :
    IsPrintedMILPFeasible inst cost M sol =
      ((∀ u v : Event n k, u ≠ v → sol.t u ≤ sol.t v + M * sol.a v u) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (i i' : PlannableEvent n), i ≠ i' →
        inst.lowerRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) -
          (1 - sol.b i i') * M - (1 - sol.a (.start j) (.ofPlannable i')) * M -
          (1 - sol.a (.ofPlannable i) (.completion j)) * M ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i i' : PlannableEvent n), i ≠ i' →
        sol.p j i ≤ inst.upperRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
          M * sol.a (.ofPlannable i') (.ofPlannable i)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n),
        sol.p j i ≤ sol.a (.ofPlannable i) (.completion j) * M) ∧
      (∀ (j : Fin n) (i : PlannableEvent n),
        sol.p j i ≤ (1 - sol.a (.ofPlannable i) (.start j)) * M) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' →
        (∑ j : Fin n, sol.p j i) ≤
          inst.capacity * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
            M * sol.a (.ofPlannable i') (.ofPlannable i)) ∧
      (∀ u v : Event n k, eventEquivFin n k u < eventEquivFin n k v →
        sol.a u v + sol.a v u = 1) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' →
        (∑ i'' : PlannableEvent n,
          (sol.a (.ofPlannable i) (.ofPlannable i'') -
            sol.a (.ofPlannable i') (.ofPlannable i''))) ≤ 1 + (1 - sol.b i i') * M) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' →
        1 - (1 - sol.b i i') * M ≤
          (∑ i'' : PlannableEvent n,
            (sol.a (.ofPlannable i) (.ofPlannable i'') -
              sol.a (.ofPlannable i') (.ofPlannable i'')))) ∧
      ((∑ i : PlannableEvent n, ∑ i' ∈ Finset.univ.erase i, sol.b i i') =
        ((2 * n - 1 : ℕ) : ℝ)) ∧
      (∀ j : Fin n, sol.t (.completion j) - sol.t (.start j) ≤
        inst.energyReq j / inst.lowerRate j) ∧
      (∀ j : Fin n, inst.energyReq j / inst.upperRate j ≤
        sol.t (.completion j) - sol.t (.start j)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ u v : Event n k, u ≠ v → (sol.a u v = 0 ∨ sol.a u v = 1)) ∧
      (∀ u : Event n k, sol.a u u = 0) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' → (sol.b i i' = 0 ∨ sol.b i i' = 1))) := by rfl

@[simp, grind =] theorem isPrintedMILPFeasible_iff {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {M : ℝ} {sol : MILPSolution n k} :
    IsPrintedMILPFeasible inst cost M sol ↔
      (∀ u v : Event n k, u ≠ v → sol.t u ≤ sol.t v + M * sol.a v u) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (i i' : PlannableEvent n), i ≠ i' →
        inst.lowerRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) -
          (1 - sol.b i i') * M - (1 - sol.a (.start j) (.ofPlannable i')) * M -
          (1 - sol.a (.ofPlannable i) (.completion j)) * M ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i i' : PlannableEvent n), i ≠ i' →
        sol.p j i ≤ inst.upperRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
          M * sol.a (.ofPlannable i') (.ofPlannable i)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n),
        sol.p j i ≤ sol.a (.ofPlannable i) (.completion j) * M) ∧
      (∀ (j : Fin n) (i : PlannableEvent n),
        sol.p j i ≤ (1 - sol.a (.ofPlannable i) (.start j)) * M) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' →
        (∑ j : Fin n, sol.p j i) ≤
          inst.capacity * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
            M * sol.a (.ofPlannable i') (.ofPlannable i)) ∧
      (∀ u v : Event n k, eventEquivFin n k u < eventEquivFin n k v →
        sol.a u v + sol.a v u = 1) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' →
        (∑ i'' : PlannableEvent n,
          (sol.a (.ofPlannable i) (.ofPlannable i'') -
            sol.a (.ofPlannable i') (.ofPlannable i''))) ≤ 1 + (1 - sol.b i i') * M) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' →
        1 - (1 - sol.b i i') * M ≤
          (∑ i'' : PlannableEvent n,
            (sol.a (.ofPlannable i) (.ofPlannable i'') -
              sol.a (.ofPlannable i') (.ofPlannable i'')))) ∧
      ((∑ i : PlannableEvent n, ∑ i' ∈ Finset.univ.erase i, sol.b i i') =
        ((2 * n - 1 : ℕ) : ℝ)) ∧
      (∀ j : Fin n, sol.t (.completion j) - sol.t (.start j) ≤
        inst.energyReq j / inst.lowerRate j) ∧
      (∀ j : Fin n, inst.energyReq j / inst.upperRate j ≤
        sol.t (.completion j) - sol.t (.start j)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ u v : Event n k, u ≠ v → (sol.a u v = 0 ∨ sol.a u v = 1)) ∧
      (∀ u : Event n k, sol.a u u = 0) ∧
      (∀ i i' : PlannableEvent n, i ≠ i' → (sol.b i i' = 0 ∨ sol.b i i' = 1)) := Iff.rfl

section PrintedMILPAPI
variable {n k : ℕ} {inst : GCECSPInstance n} {cost : StepwiseCostParams n k}
  {M : ℝ} {sol : MILPSolution n k}

theorem IsPrintedMILPFeasible.time_order (h : IsPrintedMILPFeasible inst cost M sol)
    {u v : Event n k} (hne : u ≠ v) : sol.t u ≤ sol.t v + M * sol.a v u := h.1 u v hne

theorem IsPrintedMILPFeasible.completion_le_deadline (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) : sol.t (.completion j) ≤ inst.deadline j := h.2.1 j

theorem IsPrintedMILPFeasible.release_le_start (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) : inst.releaseTime j ≤ sol.t (.start j) := h.2.2.1 j

theorem IsPrintedMILPFeasible.sum_p_eq_energyReq (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) : (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j := h.2.2.2.1 j

theorem IsPrintedMILPFeasible.lower_bound (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) {i i' : PlannableEvent n} (hne : i ≠ i') :
    inst.lowerRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) -
      (1 - sol.b i i') * M - (1 - sol.a (.start j) (.ofPlannable i')) * M -
      (1 - sol.a (.ofPlannable i) (.completion j)) * M ≤ sol.p j i :=
  h.2.2.2.2.1 j i i' hne

theorem IsPrintedMILPFeasible.upper_bound (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) {i i' : PlannableEvent n} (hne : i ≠ i') :
    sol.p j i ≤ inst.upperRate j * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
      M * sol.a (.ofPlannable i') (.ofPlannable i) :=
  h.2.2.2.2.2.1 j i i' hne

theorem IsPrintedMILPFeasible.zero_finish (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) (i : PlannableEvent n) :
    sol.p j i ≤ sol.a (.ofPlannable i) (.completion j) * M :=
  h.2.2.2.2.2.2.1 j i

theorem IsPrintedMILPFeasible.zero_start (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) (i : PlannableEvent n) :
    sol.p j i ≤ (1 - sol.a (.ofPlannable i) (.start j)) * M :=
  h.2.2.2.2.2.2.2.1 j i

theorem IsPrintedMILPFeasible.interval_capacity (h : IsPrintedMILPFeasible inst cost M sol)
    {i i' : PlannableEvent n} (hne : i ≠ i') :
    (∑ j : Fin n, sol.p j i) ≤
      inst.capacity * (sol.t (.ofPlannable i') - sol.t (.ofPlannable i)) +
        M * sol.a (.ofPlannable i') (.ofPlannable i) :=
  h.2.2.2.2.2.2.2.2.1 i i' hne

theorem IsPrintedMILPFeasible.exclusive_order_lt (h : IsPrintedMILPFeasible inst cost M sol)
    {u v : Event n k} (hlt : eventEquivFin n k u < eventEquivFin n k v) :
    sol.a u v + sol.a v u = 1 :=
  h.2.2.2.2.2.2.2.2.2.1 u v hlt

theorem IsPrintedMILPFeasible.successor_upper (h : IsPrintedMILPFeasible inst cost M sol)
    {i i' : PlannableEvent n} (hne : i ≠ i') :
    (∑ i'' : PlannableEvent n,
      (sol.a (.ofPlannable i) (.ofPlannable i'') -
        sol.a (.ofPlannable i') (.ofPlannable i''))) ≤ 1 + (1 - sol.b i i') * M :=
  h.2.2.2.2.2.2.2.2.2.2.1 i i' hne

theorem IsPrintedMILPFeasible.successor_lower (h : IsPrintedMILPFeasible inst cost M sol)
    {i i' : PlannableEvent n} (hne : i ≠ i') :
    1 - (1 - sol.b i i') * M ≤
      (∑ i'' : PlannableEvent n,
        (sol.a (.ofPlannable i) (.ofPlannable i'') -
          sol.a (.ofPlannable i') (.ofPlannable i''))) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 i i' hne

theorem IsPrintedMILPFeasible.total_successors (h : IsPrintedMILPFeasible inst cost M sol) :
    (∑ i : PlannableEvent n, ∑ i' ∈ Finset.univ.erase i, sol.b i i') =
      ((2 * n - 1 : ℕ) : ℝ) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsPrintedMILPFeasible.max_window (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) :
    sol.t (.completion j) - sol.t (.start j) ≤ inst.energyReq j / inst.lowerRate j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

theorem IsPrintedMILPFeasible.min_window (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) :
    inst.energyReq j / inst.upperRate j ≤ sol.t (.completion j) - sol.t (.start j) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

theorem IsPrintedMILPFeasible.p_nonneg (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) (i : PlannableEvent n) : 0 ≤ sol.p j i :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i

theorem IsPrintedMILPFeasible.t_plannable_nonneg (h : IsPrintedMILPFeasible inst cost M sol)
    (i : PlannableEvent n) : 0 ≤ sol.t (.ofPlannable i) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i

theorem IsPrintedMILPFeasible.t_jump (h : IsPrintedMILPFeasible inst cost M sol)
    (j : Fin n) (m : Fin (k - 1)) : sol.t (.jump j m) = cost.jumpPoint j m :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j m

theorem IsPrintedMILPFeasible.a_binary (h : IsPrintedMILPFeasible inst cost M sol)
    {u v : Event n k} (hne : u ≠ v) : sol.a u v = 0 ∨ sol.a u v = 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u v hne

theorem IsPrintedMILPFeasible.a_diag (h : IsPrintedMILPFeasible inst cost M sol)
    (u : Event n k) : sol.a u u = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u

theorem IsPrintedMILPFeasible.b_binary (h : IsPrintedMILPFeasible inst cost M sol)
    {i i' : PlannableEvent n} (hne : i ≠ i') : sol.b i i' = 0 ∨ sol.b i i' = 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i i' hne

/-- Symmetric pairwise exclusivity `sol.a u v + sol.a v u = 1` for all distinct events `u ≠ v`. -/
theorem IsPrintedMILPFeasible.a_add_a_eq_one (h : IsPrintedMILPFeasible inst cost M sol)
    {u v : Event n k} (hne : u ≠ v) : sol.a u v + sol.a v u = 1 := by
  have hne_fin : eventEquivFin n k u ≠ eventEquivFin n k v := fun heq ↦
    hne ((eventEquivFin n k).injective heq)
  rcases lt_or_gt_of_ne hne_fin with hlt | hgt
  · exact h.exclusive_order_lt hlt
  · rw [add_comm]; exact h.exclusive_order_lt hgt

theorem IsPrintedMILPFeasible.a_nonneg (h : IsPrintedMILPFeasible inst cost M sol)
    (u v : Event n k) : 0 ≤ sol.a u v := by
  by_cases hne : u = v
  · subst hne; simp [h.a_diag]
  · rcases h.a_binary hne with h0 | h1 <;> linarith

theorem IsPrintedMILPFeasible.a_le_one (h : IsPrintedMILPFeasible inst cost M sol)
    (u v : Event n k) : sol.a u v ≤ 1 := by
  by_cases hne : u = v
  · subst hne; linarith [h.a_diag u]
  · rcases h.a_binary hne with h0 | h1 <;> linarith

theorem IsPrintedMILPFeasible.b_nonneg (h : IsPrintedMILPFeasible inst cost M sol)
    {i i' : PlannableEvent n} (hne : i ≠ i') : 0 ≤ sol.b i i' := by
  rcases h.b_binary hne with h0 | h1 <;> linarith

theorem IsPrintedMILPFeasible.b_le_one (h : IsPrintedMILPFeasible inst cost M sol)
    {i i' : PlannableEvent n} (hne : i ≠ i') : sol.b i i' ≤ 1 := by
  rcases h.b_binary hne with h0 | h1 <;> linarith

end PrintedMILPAPI

/-! ### Simultaneous-Event Counterexample to the Literal Printed MILP -/

/-- Nine-job strictly well-formed `GCECSPInstance` witnessing that omitting tournament transitivity
from the printed MILP allows feasible MILP solutions when no continuous-time schedule exists. -/
noncomputable def erratum1Instance : GCECSPInstance 9 where
  capacity := 30
  energyReq j := match j.1 with | 0 => 80 | 1 => 20 | _ => 5
  releaseTime j := match j.1 with | 1 => 2 | _ => 0
  deadline j := match j.1 with | 0 => 5 | 1 => 3 | _ => 9
  lowerRate j := match j.1 with | 0 => 16 | 1 => 15 | _ => 1 / 2
  upperRate j := match j.1 with | 0 => 25 | 1 => 25 | _ => 10

/-- Two-piece step-wise cost parameters (`k = 2`, one jump point per job) for
`erratum1Instance`. -/
noncomputable def erratum1Cost : StepwiseCostParams 9 2 where
  jumpPoint j _ := match j.1 with | 1 => 29 / 10 | _ => 4
  weight _ _ := 1

/-- `erratum1Instance` satisfies `IsStrictlyWellFormed`. -/
theorem isStrictlyWellFormed_erratum1Instance : IsStrictlyWellFormed erratum1Instance := by
  rw [isStrictlyWellFormed_iff]
  refine ⟨by norm_num [erratum1Instance], fun j ↦ ?_⟩
  fin_cases j <;> norm_num [erratum1Instance]

/-- `erratum1Cost` satisfies `IsWellFormedCost` with respect to `erratum1Instance`. -/
theorem isWellFormedCost_erratum1Cost : IsWellFormedCost erratum1Instance erratum1Cost := by
  rw [isWellFormedCost_iff]
  refine ⟨by omega, fun _ _ ↦ by norm_num [erratum1Cost], fun _ a b hab ↦ ?_, fun j m ↦ ?_⟩
  · fin_cases a; fin_cases b; exact absurd rfl hab.ne
  · fin_cases j <;> fin_cases m <;> norm_num [erratum1Instance, erratum1Cost]

/-- No feasible continuous-time GCECSP schedule exists for `erratum1Instance`: job `0` must span
all of `[2, 3)` at rate at least `16`, leaving at most `14 < 20` energy for job `1` on `[2, 3)`. -/
theorem not_exists_isFeasibleSchedule_erratum1 :
    ¬ ∃ S : ContinuousSchedule 9, IsFeasibleSchedule erratum1Instance S := by
  rintro ⟨S, hfeas⟩
  have hwf := isStrictlyWellFormed_erratum1Instance.isWellFormed
  let j0 : Fin 9 := ⟨0, by omega⟩
  let j1 : Fin 9 := ⟨1, by omega⟩
  have hr0 : 0 ≤ S.startTime j0 := by simpa [erratum1Instance, j0] using hfeas.release_le_start j0
  have hd0 : S.completionTime j0 ≤ 5 := by
    simpa [erratum1Instance, j0] using hfeas.completion_le_deadline j0
  have hdur0 : (80 : ℝ) ≤ 25 * (S.completionTime j0 - S.startTime j0) := by
    simpa [erratum1Instance, j0] using hfeas.le_upperRate_mul_duration j0
  have hs0 : S.startTime j0 < 2 := by linarith
  have hc0 : 3 < S.completionTime j0 := by linarith
  have hr1 : 2 ≤ S.startTime j1 := by simpa [erratum1Instance, j1] using hfeas.release_le_start j1
  have hd1 : S.completionTime j1 ≤ 3 := by
    simpa [erratum1Instance, j1] using hfeas.completion_le_deadline j1
  have hp1_le : ∀ t ∈ Set.Ico (S.startTime j1) (S.completionTime j1), S.profile j1 t ≤ 14 := by
    intro t ht
    have ht0 : t ∈ Set.Ico (S.startTime j0) (S.completionTime j0) :=
      ⟨(hs0.trans_le (hr1.trans ht.1)).le, ht.2.trans_le (hd1.trans hc0.le)⟩
    have hp0 : 16 ≤ S.profile j0 t := by
      simpa [erratum1Instance, j0] using hfeas.lowerRate_le_profile j0 ht0
    have hsum : S.profile j0 t + S.profile j1 t ≤ ∑ j : Fin 9, S.profile j t := by
      have hpair : S.profile j0 t + S.profile j1 t =
          ∑ j ∈ ({j0, j1} : Finset (Fin 9)), S.profile j t :=
        (Finset.sum_pair (f := fun j ↦ S.profile j t) (by decide : j0 ≠ j1)).symm
      rw [hpair]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦
        hfeas.profile_nonneg (hwf.lowerRate_nonneg j) t
    have hcap : (∑ j : Fin 9, S.profile j t) ≤ 30 := by
      simpa [erratum1Instance] using hfeas.sum_profile_le_capacity t
    linarith
  have hfin : MeasureTheory.volume (Set.Ico (S.startTime j1) (S.completionTime j1)) ≠ ⊤ := by
    simp [Real.volume_Ico]
  have hint_le := MeasureTheory.setIntegral_mono_on (hfeas.integrable_profile j1).integrableOn
    (MeasureTheory.integrableOn_const hfin (by simp)) measurableSet_Ico hp1_le
  rw [hfeas.setIntegral_Ico_eq_energyReq j1, MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico_of_le (hfeas.start_le_completion j1)] at hint_le
  have he1 : erratum1Instance.energyReq j1 = 20 := rfl
  rw [he1] at hint_le
  nlinarith

/-- Canonical decomposition of sums over `PlannableEvent n` into start and completion sums. -/
theorem sum_plannableEvent {n : ℕ} {M : Type*} [AddCommMonoid M] (f : PlannableEvent n → M) :
    (∑ i : PlannableEvent n, f i) =
      (∑ j : Fin n, f (.start j)) + (∑ j : Fin n, f (.completion j)) := by
  let e : Fin n ⊕ Fin n ≃ PlannableEvent n :=
    { toFun := Sum.elim .start .completion
      invFun := fun | .start j => .inl j | .completion j => .inr j
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun u ↦ by cases u <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; rfl

private lemma forall_plannableEvent {n : ℕ} {P : PlannableEvent n → Prop} :
    (∀ i : PlannableEvent n, P i) ↔
      (∀ j : Fin n, P (.start j)) ∧ (∀ j : Fin n, P (.completion j)) :=
  ⟨fun h ↦ ⟨fun j ↦ h (.start j), fun j ↦ h (.completion j)⟩,
    fun ⟨hs, hc⟩ i ↦ by cases i with | start j => exact hs j | completion j => exact hc j⟩

private lemma forall_event {n k : ℕ} {P : Event n k → Prop} :
    (∀ u : Event n k, P u) ↔
      (∀ j : Fin n, P (.start j)) ∧ (∀ j : Fin n, P (.completion j)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), P (.jump j m)) :=
  ⟨fun h ↦ ⟨fun j ↦ h (.start j), fun j ↦ h (.completion j), fun j m ↦ h (.jump j m)⟩,
    fun ⟨hs, hc, hj⟩ u ↦ by
      cases u with | start j => exact hs j | completion j => exact hc j | jump j m => exact hj j m⟩

private def erratum1T7 (x y : Fin 7) : Bool :=
  if x.1 == 0 && y.1 == 5 then true
  else if x.1 == 5 && y.1 == 0 then false
  else if x.1 == 1 && y.1 == 6 then true
  else if x.1 == 6 && y.1 == 1 then false
  else
    let d := (y.1 + 7 - x.1) % 7
    d == 1 || d == 2 || d == 3

private def erratum1TimeTenths : Event 9 2 → ℕ
  | .start j => match j.1 with | 0 => 0 | _ => 20
  | .completion j => match j.1 with | 0 => 50 | 1 => 30 | _ => 45 + 5 * j.1
  | .jump j _ => match j.1 with | 1 => 29 | _ => 40

private def erratum1EventCode : Event 9 2 → ℕ
  | .start j => 2 * j.1
  | .completion j => 2 * j.1 + 1
  | .jump j m => 18 + j.1 + m.1

private def erratum1PlannableEq : PlannableEvent 9 → PlannableEvent 9 → Bool
  | .start j₁, .start j₂ => j₁.1 == j₂.1
  | .completion j₁, .completion j₂ => j₁.1 == j₂.1
  | _, _ => false

private lemma erratum1PlannableEq_iff {i i' : PlannableEvent 9} :
    erratum1PlannableEq i i' = true ↔ i = i' := by
  cases i <;> cases i' <;> simp [erratum1PlannableEq, Fin.ext_iff]

private def erratum1OrderBool (u v : Event 9 2) : Bool :=
  if erratum1EventCode u == erratum1EventCode v then false
  else match u, v with
    | .start j₁, .start j₂ =>
        if j₁.1 == 0 then true
        else if j₂.1 == 0 then false
        else if j₁.1 == 1 then false
        else if j₂.1 == 1 then true
        else erratum1T7 ⟨j₁.1 - 2, by omega⟩ ⟨j₂.1 - 2, by omega⟩
    | _, _ =>
        let tu := erratum1TimeTenths u
        let tv := erratum1TimeTenths v
        if tu == tv then decide (erratum1EventCode u < erratum1EventCode v)
        else decide (tu < tv)

private def erratum1SuccBool : PlannableEvent 9 → PlannableEvent 9 → Bool
  | .start j₁, .start j₂ =>
      ((j₁.1 == 2 || j₁.1 == 3) && (j₂.1 == 4 || j₂.1 == 5 || j₂.1 == 6)) ||
      ((j₁.1 == 4 || j₁.1 == 5 || j₁.1 == 6) && j₂.1 == 7)
  | .completion j₁, .completion j₂ =>
      (j₁.1 == 1 && j₂.1 == 0) || (j₁.1 == 0 && j₂.1 == 2) ||
      (2 ≤ j₁.1 && j₁.1 ≤ 7 && j₂.1 == j₁.1 + 1)
  | _, _ => false

private def erratum1EnergyQuarters (j : Fin 9) : PlannableEvent 9 → ℕ
  | .start i =>
      if j.1 == 0 && i.1 == 0 then 160
      else if j.1 == 1 && i.1 == 1 then 80
      else 0
  | .completion i =>
      if j.1 == 0 then if i.1 == 1 then 160 else 0
      else if j.1 == 1 then 0
      else
        if i.1 == 1 then 4
        else if i.1 == 0 then if j.1 == 2 then 16 else 1
        else if 2 ≤ i.1 && i.1 ≤ 7 then
          if i.1 + 1 < j.1 then 1
          else if i.1 + 1 == j.1 then 16 - (j.1 - 2)
          else 0
        else 0

private noncomputable def erratum1Sol : MILPSolution 9 2 where
  t ev := (erratum1TimeTenths ev : ℝ) / 10
  p j i := (erratum1EnergyQuarters j i : ℝ) / 4
  a u v := if erratum1OrderBool u v then 1 else 0
  b i i' := if erratum1SuccBool i i' then 1 else 0

private lemma erratum1EventCode_injective : Function.Injective erratum1EventCode := by
  have heq_fin : ∀ u : Event 9 2, erratum1EventCode u = (eventEquivFin 9 2 u).1 := fun u ↦ by
    cases u with
    | start j => rw [eventEquivFin_start]; rfl
    | completion j => rw [eventEquivFin_completion]; rfl
    | jump j m => rw [eventEquivFin_jump]; dsimp only [erratum1EventCode]; omega
  intro u v h
  rw [heq_fin u, heq_fin v] at h
  exact (eventEquivFin 9 2).injective (Fin.ext h)

private lemma erratum1OrderBool_diag : ∀ u : Event 9 2, erratum1OrderBool u u = false := by
  rw [forall_event]; exact ⟨by decide, by decide, by decide⟩

private lemma erratum1OrderBool_asym :
    ∀ u v : Event 9 2, u ≠ v → erratum1OrderBool u v = !erratum1OrderBool v u := by
  have hcode : ∀ u v : Event 9 2, erratum1EventCode u ≠ erratum1EventCode v →
      erratum1OrderBool u v = !erratum1OrderBool v u := by
    simp only [forall_event]; decide
  intro u v hne
  exact hcode u v fun heq ↦ hne (erratum1EventCode_injective heq)

private lemma erratum1OrderBool_time :
    ∀ u v : Event 9 2, erratum1TimeTenths u < erratum1TimeTenths v →
      erratum1OrderBool u v = true := by
  simp only [forall_event]; decide

private lemma erratum1SuccBool_irrefl :
    ∀ i : PlannableEvent 9, erratum1SuccBool i i = false := by
  rw [forall_plannableEvent]; decide

private lemma erratum1SuccBool_count :
    (∑ i : PlannableEvent 9, ∑ i' ∈ Finset.univ.erase i,
      if erratum1SuccBool i i' then (1 : ℕ) else 0) = 17 := by
  have hinner : ∀ i : PlannableEvent 9,
      (∑ i' ∈ Finset.univ.erase i, if erratum1SuccBool i i' then (1 : ℕ) else 0) =
        ∑ i' : PlannableEvent 9, if erratum1SuccBool i i' then (1 : ℕ) else 0 := by
    intro i
    exact Finset.sum_erase (Finset.univ : Finset (PlannableEvent 9))
      (f := fun i' ↦ if erratum1SuccBool i i' then (1 : ℕ) else 0)
      (by simp [erratum1SuccBool_irrefl i])
  simp only [hinner, sum_plannableEvent]; decide

private def erratum1PlannableScore : PlannableEvent 9 → ℤ
  | .start i =>
      (∑ j : Fin 9, if erratum1OrderBool (.start i) (.start j) then (1 : ℤ) else 0) +
        (∑ j : Fin 9, if erratum1OrderBool (.start i) (.completion j) then (1 : ℤ) else 0)
  | .completion i =>
      (∑ j : Fin 9, if erratum1OrderBool (.completion i) (.start j) then (1 : ℤ) else 0) +
        (∑ j : Fin 9, if erratum1OrderBool (.completion i) (.completion j) then (1 : ℤ) else 0)

private lemma erratum1PlannableScore_bounds :
    ∀ i : PlannableEvent 9, 0 ≤ erratum1PlannableScore i ∧ erratum1PlannableScore i ≤ 17 := by
  rw [forall_plannableEvent]; decide

private lemma erratum1SuccBool_score_diff :
    ∀ i i' : PlannableEvent 9, erratum1SuccBool i i' = true →
      erratum1PlannableScore i - erratum1PlannableScore i' = 1 := by
  simp only [forall_plannableEvent]; decide

private lemma erratum1EnergyQuarters_sum :
    ∀ j : Fin 9, (∑ i : PlannableEvent 9, erratum1EnergyQuarters j i) =
      match j.1 with | 0 => 320 | 1 => 80 | _ => 20 := by
  simp only [sum_plannableEvent]; decide

private lemma erratum1EnergyQuarters_zero_finish :
    ∀ (j : Fin 9) (i : PlannableEvent 9),
      erratum1EnergyQuarters j i = 0 ∨
        erratum1OrderBool (.ofPlannable i) (.completion j) = true := by
  simp only [forall_plannableEvent, Event.ofPlannable_start, Event.ofPlannable_completion]
  decide

private lemma erratum1EnergyQuarters_zero_start :
    ∀ (j : Fin 9) (i : PlannableEvent 9),
      erratum1EnergyQuarters j i = 0 ∨
        erratum1OrderBool (.ofPlannable i) (.start j) = false := by
  simp only [forall_plannableEvent, Event.ofPlannable_start, Event.ofPlannable_completion]
  decide

private def erratum1LowerRateHalf (j : Fin 9) : ℕ :=
  match j.1 with | 0 => 32 | 1 => 30 | _ => 1

private def erratum1UpperRateNat (j : Fin 9) : ℕ :=
  match j.1 with | 0 => 25 | 1 => 25 | _ => 10

private lemma erratum1_lower_check :
    ∀ (j : Fin 9) (i i' : PlannableEvent 9),
      (!erratum1PlannableEq i i' && erratum1SuccBool i i' &&
        erratum1OrderBool (.start j) (.ofPlannable i') &&
        erratum1OrderBool (.ofPlannable i) (.completion j)) = true →
      (erratum1LowerRateHalf j : ℤ) *
        ((erratum1TimeTenths (.ofPlannable i') : ℤ) - (erratum1TimeTenths (.ofPlannable i) : ℤ)) ≤
        5 * (erratum1EnergyQuarters j i : ℤ) := by
  simp only [forall_plannableEvent, Event.ofPlannable_start, Event.ofPlannable_completion]
  decide

private lemma erratum1_upper_check :
    ∀ (j : Fin 9) (i i' : PlannableEvent 9),
      erratum1PlannableEq i i' = false →
      erratum1OrderBool (.ofPlannable i') (.ofPlannable i) = false →
      5 * (erratum1EnergyQuarters j i : ℤ) ≤
        2 * (erratum1UpperRateNat j : ℤ) *
          ((erratum1TimeTenths (.ofPlannable i') : ℤ) -
            (erratum1TimeTenths (.ofPlannable i) : ℤ)) := by
  simp only [forall_plannableEvent, Event.ofPlannable_start, Event.ofPlannable_completion]
  decide

private lemma erratum1_cap_check :
    ∀ i i' : PlannableEvent 9,
      erratum1PlannableEq i i' = false →
      erratum1OrderBool (.ofPlannable i') (.ofPlannable i) = false →
      5 * (∑ j : Fin 9, (erratum1EnergyQuarters j i : ℤ)) ≤
        60 * ((erratum1TimeTenths (.ofPlannable i') : ℤ) -
          (erratum1TimeTenths (.ofPlannable i) : ℤ)) := by
  simp only [forall_plannableEvent, Event.ofPlannable_start, Event.ofPlannable_completion]
  decide

/-- For every `M ≥ 1000`, `erratum1Instance` and `erratum1Cost` admit a solution satisfying all
constraints of `IsPrintedMILPFeasible`, despite `not_exists_isFeasibleSchedule_erratum1`. -/
theorem exists_isPrintedMILPFeasible_erratum1 (M : ℝ) (hM : 1000 ≤ M) :
    ∃ sol : MILPSolution 9 2, IsPrintedMILPFeasible erratum1Instance erratum1Cost M sol := by
  refine ⟨erratum1Sol, ?_⟩
  have hts_le : ∀ ev : Event 9 2, 0 ≤ erratum1Sol.t ev ∧ erratum1Sol.t ev ≤ 9 := by
    intro ev
    have hb : erratum1TimeTenths ev ≤ 90 := by revert ev; rw [forall_event]; decide
    dsimp only [erratum1Sol]
    have hbr : (erratum1TimeTenths ev : ℝ) ≤ 90 := by exact_mod_cast hb
    exact ⟨by positivity, by linarith⟩
  have hp_le : ∀ (j : Fin 9) (i : PlannableEvent 9),
      0 ≤ erratum1Sol.p j i ∧ erratum1Sol.p j i ≤ 40 := by
    intro j i
    have hb : erratum1EnergyQuarters j i ≤ 160 := by
      revert j i; simp only [forall_plannableEvent]; decide
    dsimp only [erratum1Sol]
    have hbr : (erratum1EnergyQuarters j i : ℝ) ≤ 160 := by exact_mod_cast hb
    exact ⟨by positivity, by linarith⟩
  have hscore_eq : ∀ i : PlannableEvent 9,
      (∑ i'' : PlannableEvent 9, erratum1Sol.a (.ofPlannable i) (.ofPlannable i'')) =
        (erratum1PlannableScore i : ℝ) := by
    intro i; rw [sum_plannableEvent]
    cases i <;> simp only [Event.ofPlannable_start, Event.ofPlannable_completion, erratum1Sol,
      erratum1PlannableScore] <;> push_cast <;> rfl
  rw [isPrintedMILPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Eq. (2): time ordering
    intro u v _
    rcases lt_or_ge (erratum1TimeTenths v) (erratum1TimeTenths u) with hlt | hle
    · have ha : erratum1OrderBool v u = true := erratum1OrderBool_time v u hlt
      have hsol_a : erratum1Sol.a v u = 1 := by simp [erratum1Sol, ha]
      rw [hsol_a]; linarith [(hts_le u).2, (hts_le v).1]
    · have hle_r : (erratum1TimeTenths u : ℝ) ≤ (erratum1TimeTenths v : ℝ) := by exact_mod_cast hle
      have ha_nn : 0 ≤ erratum1Sol.a v u := by dsimp only [erratum1Sol]; split_ifs <;> norm_num
      have htu : erratum1Sol.t u ≤ erratum1Sol.t v := by dsimp only [erratum1Sol]; linarith
      nlinarith
  · -- Eq. (3): deadline
    intro j; fin_cases j <;> norm_num [erratum1Sol, erratum1TimeTenths, erratum1Instance]
  · -- Eq. (4): release time
    intro j; fin_cases j <;> norm_num [erratum1Sol, erratum1TimeTenths, erratum1Instance]
  · -- Eq. (5): energy requirement
    intro j
    have hsum := erratum1EnergyQuarters_sum j
    dsimp only [erratum1Sol]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum]
    fin_cases j <;> norm_num [erratum1Instance]
  · -- Eq. (6): lower bound
    intro j i i' hne
    have hpeq : erratum1PlannableEq i i' = false :=
      Bool.eq_false_iff.mpr fun h ↦ hne (erratum1PlannableEq_iff.mp h)
    by_cases hall : erratum1SuccBool i i' = true ∧
        erratum1OrderBool (.start j) (.ofPlannable i') = true ∧
        erratum1OrderBool (.ofPlannable i) (.completion j) = true
    · rcases hall with ⟨hb1, ha1, ha2⟩
      have hcond : (!erratum1PlannableEq i i' && erratum1SuccBool i i' &&
          erratum1OrderBool (.start j) (.ofPlannable i') &&
          erratum1OrderBool (.ofPlannable i) (.completion j)) = true := by
        simp [hpeq, hb1, ha1, ha2]
      have hchk := erratum1_lower_check j i i' hcond
      have hchk_r : (erratum1LowerRateHalf j : ℝ) *
          ((erratum1TimeTenths (.ofPlannable i') : ℝ) -
            (erratum1TimeTenths (.ofPlannable i) : ℝ)) ≤
          5 * (erratum1EnergyQuarters j i : ℝ) := by exact_mod_cast hchk
      have hlr : erratum1Instance.lowerRate j = (erratum1LowerRateHalf j : ℝ) / 2 := by
        fin_cases j <;> norm_num [erratum1Instance, erratum1LowerRateHalf]
      simp only [erratum1Sol, hb1, ha1, ha2, ↓reduceIte, sub_self, zero_mul, sub_zero, hlr]
      linarith
    · have hrel : 1 ≤ (1 - erratum1Sol.b i i') +
          (1 - erratum1Sol.a (.start j) (.ofPlannable i')) +
          (1 - erratum1Sol.a (.ofPlannable i) (.completion j)) := by
        dsimp only [erratum1Sol]
        cases hb : erratum1SuccBool i i' <;>
        cases h1 : erratum1OrderBool (.start j) (.ofPlannable i') <;>
        cases h2 : erratum1OrderBool (.ofPlannable i) (.completion j)
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · exact absurd ⟨hb, h1, h2⟩ hall
      have hlr_le : 0 ≤ erratum1Instance.lowerRate j ∧ erratum1Instance.lowerRate j ≤ 16 := by
        fin_cases j <;> norm_num [erratum1Instance]
      have hdt1 : -9 ≤ erratum1Sol.t (.ofPlannable i') - erratum1Sol.t (.ofPlannable i) := by
        linarith [(hts_le (.ofPlannable i')).1, (hts_le (.ofPlannable i)).2]
      have hdt2 : erratum1Sol.t (.ofPlannable i') - erratum1Sol.t (.ofPlannable i) ≤ 9 := by
        linarith [(hts_le (.ofPlannable i')).2, (hts_le (.ofPlannable i)).1]
      have hp0 := (hp_le j i).1
      nlinarith
  · -- Eq. (7): upper bound
    intro j i i' hne
    have hpeq : erratum1PlannableEq i i' = false :=
      Bool.eq_false_iff.mpr fun h ↦ hne (erratum1PlannableEq_iff.mp h)
    cases ha : erratum1OrderBool (.ofPlannable i') (.ofPlannable i)
    · have hchk_r : 5 * (erratum1EnergyQuarters j i : ℝ) ≤
          2 * (erratum1UpperRateNat j : ℝ) *
            ((erratum1TimeTenths (.ofPlannable i') : ℝ) -
              (erratum1TimeTenths (.ofPlannable i) : ℝ)) := by
        exact_mod_cast erratum1_upper_check j i i' hpeq ha
      have hur : erratum1Instance.upperRate j = (erratum1UpperRateNat j : ℝ) := by
        fin_cases j <;> norm_num [erratum1Instance, erratum1UpperRateNat]
      have ha0 : erratum1Sol.a (.ofPlannable i') (.ofPlannable i) = 0 := by simp [erratum1Sol, ha]
      rw [ha0, mul_zero, add_zero, hur]
      dsimp only [erratum1Sol]; linarith
    · have hur : 0 ≤ erratum1Instance.upperRate j ∧ erratum1Instance.upperRate j ≤ 25 := by
        fin_cases j <;> norm_num [erratum1Instance]
      have hsol_a : erratum1Sol.a (.ofPlannable i') (.ofPlannable i) = 1 := by
        simp [erratum1Sol, ha]
      have hdt : -9 ≤ erratum1Sol.t (.ofPlannable i') - erratum1Sol.t (.ofPlannable i) := by
        linarith [(hts_le (.ofPlannable i')).1, (hts_le (.ofPlannable i)).2]
      rw [hsol_a, mul_one]; nlinarith [(hp_le j i).2]
  · -- Eq. (8): zero after finish
    intro j i
    rcases erratum1EnergyQuarters_zero_finish j i with h0 | ha
    · have hp0 : erratum1Sol.p j i = 0 := by simp [erratum1Sol, h0]
      have ha_nn : 0 ≤ erratum1Sol.a (.ofPlannable i) (.completion j) := by
        dsimp only [erratum1Sol]; split_ifs <;> norm_num
      nlinarith
    · have ha1 : erratum1Sol.a (.ofPlannable i) (.completion j) = 1 := by simp [erratum1Sol, ha]
      rw [ha1, one_mul]; linarith [(hp_le j i).2]
  · -- Eq. (9): zero before start
    intro j i
    rcases erratum1EnergyQuarters_zero_start j i with h0 | ha
    · have hp0 : erratum1Sol.p j i = 0 := by simp [erratum1Sol, h0]
      have ha_le : erratum1Sol.a (.ofPlannable i) (.start j) ≤ 1 := by
        dsimp only [erratum1Sol]; split_ifs <;> norm_num
      nlinarith
    · have ha0 : erratum1Sol.a (.ofPlannable i) (.start j) = 0 := by simp [erratum1Sol, ha]
      rw [ha0, sub_zero, one_mul]; linarith [(hp_le j i).2]
  · -- Eq. (10): interval capacity
    intro i i' hne
    have hpeq : erratum1PlannableEq i i' = false :=
      Bool.eq_false_iff.mpr fun h ↦ hne (erratum1PlannableEq_iff.mp h)
    cases ha : erratum1OrderBool (.ofPlannable i') (.ofPlannable i)
    · have hchk_r : 5 * (∑ j : Fin 9, (erratum1EnergyQuarters j i : ℝ)) ≤
          60 * ((erratum1TimeTenths (.ofPlannable i') : ℝ) -
            (erratum1TimeTenths (.ofPlannable i) : ℝ)) := by
        exact_mod_cast erratum1_cap_check i i' hpeq ha
      have hsum_p : (∑ j : Fin 9, erratum1Sol.p j i) =
          (∑ j : Fin 9, (erratum1EnergyQuarters j i : ℝ)) / 4 := by
        dsimp only [erratum1Sol]; rw [Finset.sum_div]
      have ha0 : erratum1Sol.a (.ofPlannable i') (.ofPlannable i) = 0 := by simp [erratum1Sol, ha]
      have hcap : erratum1Instance.capacity = 30 := rfl
      rw [hsum_p, ha0, mul_zero, add_zero, hcap]
      dsimp only [erratum1Sol]; linarith
    · have hsum_le : (∑ j : Fin 9, erratum1Sol.p j i) ≤ 360 := by
        calc (∑ j : Fin 9, erratum1Sol.p j i) ≤ ∑ _ : Fin 9, (40 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ (hp_le j i).2
          _ = 360 := by norm_num
      have ha1 : erratum1Sol.a (.ofPlannable i') (.ofPlannable i) = 1 := by simp [erratum1Sol, ha]
      have hdt : -9 ≤ erratum1Sol.t (.ofPlannable i') - erratum1Sol.t (.ofPlannable i) := by
        linarith [(hts_le (.ofPlannable i')).1, (hts_le (.ofPlannable i)).2]
      have hcap : erratum1Instance.capacity = 30 := rfl
      rw [hcap, ha1, mul_one]
      linarith
  · -- Eq. (11): exclusive order
    intro u v hlt
    have hne : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    have hasym := erratum1OrderBool_asym u v hne
    dsimp only [erratum1Sol]
    cases hvu : erratum1OrderBool v u <;> simp [hvu] at hasym ⊢ <;> simp [hasym]
  · -- Eq. (12): successor upper
    intro i i' _
    rw [Finset.sum_sub_distrib, hscore_eq i, hscore_eq i']
    have hbi : 0 ≤ (erratum1PlannableScore i : ℝ) ∧ (erratum1PlannableScore i : ℝ) ≤ 17 := by
      exact_mod_cast erratum1PlannableScore_bounds i
    have hbi' : 0 ≤ (erratum1PlannableScore i' : ℝ) ∧ (erratum1PlannableScore i' : ℝ) ≤ 17 := by
      exact_mod_cast erratum1PlannableScore_bounds i'
    cases hb : erratum1SuccBool i i'
    · have hb0 : erratum1Sol.b i i' = 0 := by simp [erratum1Sol, hb]
      rw [hb0]; linarith
    · have hdiff : (erratum1PlannableScore i : ℝ) - (erratum1PlannableScore i' : ℝ) = 1 := by
        exact_mod_cast erratum1SuccBool_score_diff i i' hb
      have hb1 : erratum1Sol.b i i' = 1 := by simp [erratum1Sol, hb]
      rw [hb1]; linarith
  · -- Eq. (13): successor lower
    intro i i' _
    rw [Finset.sum_sub_distrib, hscore_eq i, hscore_eq i']
    have hbi : 0 ≤ (erratum1PlannableScore i : ℝ) ∧ (erratum1PlannableScore i : ℝ) ≤ 17 := by
      exact_mod_cast erratum1PlannableScore_bounds i
    have hbi' : 0 ≤ (erratum1PlannableScore i' : ℝ) ∧ (erratum1PlannableScore i' : ℝ) ≤ 17 := by
      exact_mod_cast erratum1PlannableScore_bounds i'
    cases hb : erratum1SuccBool i i'
    · have hb0 : erratum1Sol.b i i' = 0 := by simp [erratum1Sol, hb]
      rw [hb0]; linarith
    · have hdiff : (erratum1PlannableScore i : ℝ) - (erratum1PlannableScore i' : ℝ) = 1 := by
        exact_mod_cast erratum1SuccBool_score_diff i i' hb
      have hb1 : erratum1Sol.b i i' = 1 := by simp [erratum1Sol, hb]
      rw [hb1]; linarith
  · -- Eq. (14): total successors
    have hc : ((∑ i : PlannableEvent 9, ∑ i' ∈ Finset.univ.erase i,
        if erratum1SuccBool i i' then (1 : ℕ) else 0 : ℕ) : ℝ) = ((2 * 9 - 1 : ℕ) : ℝ) := by
      rw [erratum1SuccBool_count]
    push_cast at hc
    simpa [erratum1Sol] using hc
  · -- Eq. (15): max processing window
    intro j; fin_cases j <;> norm_num [erratum1Sol, erratum1TimeTenths, erratum1Instance]
  · -- Eq. (16): min processing window
    intro j; fin_cases j <;> norm_num [erratum1Sol, erratum1TimeTenths, erratum1Instance]
  · -- Domain: p >= 0
    exact fun j i ↦ (hp_le j i).1
  · -- Domain: t >= 0 on plannable
    exact fun i ↦ (hts_le (.ofPlannable i)).1
  · -- Domain: fixed jump times
    intro j m
    fin_cases j <;> fin_cases m <;> norm_num [erratum1Sol, erratum1TimeTenths, erratum1Cost]
  · -- Domain: a binary
    intro u v _; dsimp only [erratum1Sol]; split_ifs <;> simp
  · -- Domain: a_uu = 0
    intro u; simp [erratum1Sol, erratum1OrderBool_diag]
  · -- Domain: b binary
    intro i i' _; dsimp only [erratum1Sol]; split_ifs <;> simp

/-! ### Repaired Transitive MILP, Tournament Bijection, and Successor Uniqueness -/

/-- Pairwise tournament transitivity `a_{u, v} + a_{v, w} ≤ 1 + a_{u, w}` on MILP event-ordering
variables, ruling out `3`-cycles among simultaneous events. -/
def IsTransitiveOrderVars {n k : ℕ} (a : Event n k → Event n k → ℝ) : Prop :=
  ∀ u v w : Event n k, a u v + a v w ≤ 1 + a u w

theorem isTransitiveOrderVars_def {n k : ℕ} (a : Event n k → Event n k → ℝ) :
    IsTransitiveOrderVars a = (∀ u v w : Event n k, a u v + a v w ≤ 1 + a u w) := by rfl

@[simp, grind =] theorem isTransitiveOrderVars_iff {n k : ℕ} {a : Event n k → Event n k → ℝ} :
    IsTransitiveOrderVars a ↔ ∀ u v w : Event n k, a u v + a v w ≤ 1 + a u w := Iff.rfl

/-- Repaired MILP feasibility predicate combining the printed constraints `IsPrintedMILPFeasible`
with pairwise tournament transitivity `IsTransitiveOrderVars`. -/
def IsMILPFeasible {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (M : ℝ) (sol : MILPSolution n k) : Prop :=
  IsPrintedMILPFeasible inst cost M sol ∧ IsTransitiveOrderVars sol.a

theorem isMILPFeasible_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (M : ℝ) (sol : MILPSolution n k) :
    IsMILPFeasible inst cost M sol =
      (IsPrintedMILPFeasible inst cost M sol ∧ IsTransitiveOrderVars sol.a) := by rfl

@[simp, grind =] theorem isMILPFeasible_iff {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {M : ℝ} {sol : MILPSolution n k} :
    IsMILPFeasible inst cost M sol ↔
      IsPrintedMILPFeasible inst cost M sol ∧ IsTransitiveOrderVars sol.a := Iff.rfl

theorem IsMILPFeasible.printed {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {M : ℝ} {sol : MILPSolution n k}
    (h : IsMILPFeasible inst cost M sol) : IsPrintedMILPFeasible inst cost M sol := h.1

theorem IsMILPFeasible.transitive {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {M : ℝ} {sol : MILPSolution n k}
    (h : IsMILPFeasible inst cost M sol) : IsTransitiveOrderVars sol.a := h.2

private noncomputable def tournamentPredSet {n k : ℕ} (a : Event n k → Event n k → ℝ)
    (u : Event n k) : Finset (Event n k) := by
  classical
  exact Finset.univ.filter fun w ↦ a w u = 1

private lemma tournamentPredSet_ssubset {n k : ℕ} {a : Event n k → Event n k → ℝ}
    (hdiag : ∀ u, a u u = 0) (hbin : ∀ u v, u ≠ v → (a u v = 0 ∨ a u v = 1))
    (htrans : IsTransitiveOrderVars a) {u v : Event n k} (huv : a u v = 1) :
    tournamentPredSet a u ⊂ tournamentPredSet a v := by
  classical
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, ?_, ?_⟩
    · simp [tournamentPredSet, huv]
    · simp [tournamentPredSet, hdiag u]
  · intro w hw
    simp only [tournamentPredSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have htr := htrans w u v
    have hle : a w v ≤ 1 := by
      by_cases hwv : w = v
      · subst hwv; linarith [hdiag w]
      · rcases hbin w v hwv with h0 | h1 <;> linarith
    linarith

private lemma card_tournamentPredSet_lt {n k : ℕ} {a : Event n k → Event n k → ℝ}
    (hdiag : ∀ u, a u u = 0) (u : Event n k) :
    (tournamentPredSet a u).card < 2 * n + n * (k - 1) := by
  classical
  have hsub : tournamentPredSet a u ⊆ Finset.univ.erase u := by
    intro w hw
    simp only [tournamentPredSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; linarith [hdiag w], Finset.mem_univ w⟩
  have hpos : 0 < Fintype.card (Event n k) := Fintype.card_pos_iff.mpr ⟨u⟩
  calc (tournamentPredSet a u).card
      ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
    _ = Fintype.card (Event n k) - 1 := Finset.card_erase_of_mem (Finset.mem_univ u)
    _ < Fintype.card (Event n k) := Nat.sub_lt hpos Nat.zero_lt_one
    _ = 2 * n + n * (k - 1) := card_event_eq n k

/-- Canonical `EventOrder` induced by any transitive binary tournament `a` on `Event n k`,
ordering events by the cardinality of their strict predecessor sets `{w | a w u = 1}`. -/
noncomputable def orderOfTournament {n k : ℕ} (a : Event n k → Event n k → ℝ)
    (hdiag : ∀ u, a u u = 0) (hbin : ∀ u v, u ≠ v → (a u v = 0 ∨ a u v = 1))
    (hexcl : ∀ u v, u ≠ v → a u v + a v u = 1) (htrans : IsTransitiveOrderVars a) :
    EventOrder n k :=
  let posFn : Event n k → Fin (2 * n + n * (k - 1)) :=
    fun u ↦ ⟨(tournamentPredSet a u).card, card_tournamentPredSet_lt hdiag u⟩
  have hinj : Function.Injective posFn := fun u v heq ↦ by
    by_contra hne
    have hcard : (tournamentPredSet a u).card = (tournamentPredSet a v).card :=
      congrArg Fin.val heq
    rcases hbin u v hne with h0 | h1
    · have hvu : a v u = 1 := by linarith [hexcl u v hne]
      exact (Finset.card_lt_card (tournamentPredSet_ssubset hdiag hbin htrans hvu)).ne' hcard
    · exact (Finset.card_lt_card (tournamentPredSet_ssubset hdiag hbin htrans h1)).ne hcard
  (Equiv.ofBijective posFn
    ((Fintype.bijective_iff_injective_and_card posFn).mpr ⟨hinj, by simp⟩)).symm

/-- Position characterization of `orderOfTournament`: `a u v` equals `1` if `u` precedes `v` in
`orderOfTournament` and `0` otherwise. -/
theorem orderOfTournament_spec {n k : ℕ} (a : Event n k → Event n k → ℝ)
    (hdiag : ∀ u, a u u = 0) (hbin : ∀ u v, u ≠ v → (a u v = 0 ∨ a u v = 1))
    (hexcl : ∀ u v, u ≠ v → a u v + a v u = 1) (htrans : IsTransitiveOrderVars a)
    (u v : Event n k) :
    a u v = if posOf (orderOfTournament a hdiag hbin hexcl htrans) u <
        posOf (orderOfTournament a hdiag hbin hexcl htrans) v then 1 else 0 := by
  let ord := orderOfTournament a hdiag hbin hexcl htrans
  change a u v = if posOf ord u < posOf ord v then 1 else 0
  have hpos_val : ∀ x, (posOf ord x).1 = (tournamentPredSet a x).card := fun x ↦ by
    rw [posOf_def]; dsimp only [ord, orderOfTournament]; rw [Equiv.symm_symm]; rfl
  by_cases hne : u = v
  · subst hne; simp [hdiag]
  · rcases hbin u v hne with h0 | h1
    · have hvu : a v u = 1 := by linarith [hexcl u v hne]
      have hlt : posOf ord v < posOf ord u := by
        rw [Fin.lt_def, hpos_val, hpos_val]
        exact Finset.card_lt_card (tournamentPredSet_ssubset hdiag hbin htrans hvu)
      simp [h0, not_lt_of_gt hlt]
    · have hlt : posOf ord u < posOf ord v := by
        rw [Fin.lt_def, hpos_val, hpos_val]
        exact Finset.card_lt_card (tournamentPredSet_ssubset hdiag hbin htrans h1)
      simp [h1, hlt]

/-- Uniqueness of the `EventOrder` representing a binary tournament `a`. -/
theorem eventOrder_unique_of_orderVars {n k : ℕ} {a : Event n k → Event n k → ℝ}
    {ord₁ ord₂ : EventOrder n k}
    (h₁ : ∀ u v, a u v = if posOf ord₁ u < posOf ord₁ v then 1 else 0)
    (h₂ : ∀ u v, a u v = if posOf ord₂ u < posOf ord₂ v then 1 else 0) :
    ord₁ = ord₂ := by
  let g := ord₁.trans ord₂.symm
  have hg : StrictMono g := fun x y hxy ↦ by
    have ha := (h₁ (ord₁ x) (ord₁ y)).symm.trans (h₂ (ord₁ x) (ord₁ y))
    have hx : posOf ord₁ (ord₁ x) < posOf ord₁ (ord₁ y) := by simpa [posOf_def] using hxy
    simp only [hx, ↓reduceIte] at ha
    by_contra hnot
    have hnot' : ¬ posOf ord₂ (ord₁ x) < posOf ord₂ (ord₁ y) := by
      simpa [g, posOf_def] using hnot
    simp [hnot'] at ha
  have hiso : hg.orderIsoOfSurjective g g.surjective = OrderIso.refl _ := Subsingleton.elim _ _
  ext x
  have hx : ord₂.symm (ord₁ x) = x := congr($hiso x)
  simpa using congrArg ord₂ hx

/-- Canonical `EventOrder` extracted from any feasible solution `sol` of the repaired MILP. -/
noncomputable def orderOfMILP {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {M : ℝ} (sol : MILPSolution n k)
    (h : IsMILPFeasible inst cost M sol) : EventOrder n k :=
  orderOfTournament sol.a h.printed.a_diag (fun _ _ ↦ h.printed.a_binary)
    (fun _ _ ↦ h.printed.a_add_a_eq_one) h.transitive

section MILPOrderAPI
variable {n k : ℕ} {inst : GCECSPInstance n} {cost : StepwiseCostParams n k}
  {M : ℝ} {sol : MILPSolution n k}

/-- Exact indicator formula for `sol.a u v` in terms of `orderOfMILP sol h`. -/
theorem IsMILPFeasible.a_eq_ite_posOf (h : IsMILPFeasible inst cost M sol) (u v : Event n k) :
    sol.a u v = if posOf (orderOfMILP sol h) u < posOf (orderOfMILP sol h) v then 1 else 0 :=
  orderOfTournament_spec sol.a h.printed.a_diag (fun _ _ ↦ h.printed.a_binary)
    (fun _ _ ↦ h.printed.a_add_a_eq_one) h.transitive u v

theorem IsMILPFeasible.a_eq_one_of_posOf_lt (h : IsMILPFeasible inst cost M sol)
    {u v : Event n k} (hlt : posOf (orderOfMILP sol h) u < posOf (orderOfMILP sol h) v) :
    sol.a u v = 1 := by
  rw [h.a_eq_ite_posOf]; simp [hlt]

theorem IsMILPFeasible.a_eq_zero_of_posOf_le (h : IsMILPFeasible inst cost M sol)
    {u v : Event n k} (hle : posOf (orderOfMILP sol h) v ≤ posOf (orderOfMILP sol h) u) :
    sol.a u v = 0 := by
  rw [h.a_eq_ite_posOf]; simp [not_lt_of_ge hle]

/-- Any `EventOrder` representing `sol.a` coincides with `orderOfMILP sol h`. -/
theorem IsMILPFeasible.orderOfMILP_unique (h : IsMILPFeasible inst cost M sol)
    (ord : EventOrder n k)
    (hord : ∀ u v, sol.a u v = if posOf ord u < posOf ord v then 1 else 0) :
    ord = orderOfMILP sol h :=
  eventOrder_unique_of_orderVars hord h.a_eq_ite_posOf

/-- Under `IsMILPFeasible`, `sol.t` is monotone along `orderOfMILP sol h`. -/
theorem IsMILPFeasible.t_le_of_posOf_lt (h : IsMILPFeasible inst cost M sol)
    {u v : Event n k} (hlt : posOf (orderOfMILP sol h) u < posOf (orderOfMILP sol h) v) :
    sol.t u ≤ sol.t v := by
  have hne : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  have hvu : sol.a v u = 0 := h.a_eq_zero_of_posOf_le hlt.le
  have ht := h.printed.time_order hne
  rwa [hvu, mul_zero, add_zero] at ht

private lemma card_fin_gt {m : ℕ} (r : Fin m) :
    (Finset.univ.filter fun s : Fin m ↦ r < s).card = m - 1 - r.1 := by
  let emb : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : (Finset.univ.filter fun s : Fin m ↦ r < s).map emb = Finset.Ico (r.1 + 1) m := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      emb, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨s, hrs, hsx⟩ ↦ ⟨by omega, hsx ▸ s.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map, Nat.card_Ico] at hc; omega

/-- Out-degree formula on `PlannableEvent n`: the number of plannable events following `i` in
`orderOfMILP sol h` equals `2 * n - 1` minus `i`'s plannable rank. -/
theorem IsMILPFeasible.sum_a_plannable_eq (h : IsMILPFeasible inst cost M sol)
    (i : PlannableEvent n) :
    (∑ i'' : PlannableEvent n, sol.a (.ofPlannable i) (.ofPlannable i'')) =
      ((2 * n - 1 - ((plannableOrder (orderOfMILP sol h)).symm i).1 : ℕ) : ℝ) := by
  let ord := orderOfMILP sol h
  let r := (plannableOrder ord).symm i
  have hr : plannableOrder ord r = i := (plannableOrder ord).apply_symm_apply i
  rw [← Equiv.sum_comp (plannableOrder ord)]
  have hcongr : (∑ s : Fin (2 * n), sol.a (.ofPlannable i) (.ofPlannable (plannableOrder ord s))) =
      ∑ s : Fin (2 * n), if r < s then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [h.a_eq_ite_posOf]
    change (if posOf ord (.ofPlannable i) < posOf ord (.ofPlannable (plannableOrder ord s))
      then (1 : ℝ) else 0) = if r < s then 1 else 0
    rw [← hr]; simp only [posOf_plannableOrder_lt_iff]
  rw [hcongr, Finset.sum_boole, card_fin_gt r]

/-- Exact characterization of the immediate-successor variables `sol.b` under `IsMILPFeasible`:
for distinct plannable events `i ≠ i'`, `sol.b i i' = 1` iff `i` and `i'` occupy consecutive
positions `r` and `r + 1` in `plannableOrder (orderOfMILP sol h)`. -/
theorem IsMILPFeasible.b_eq_one_iff (h : IsMILPFeasible inst cost M sol)
    {i i' : PlannableEvent n} (hne : i ≠ i') :
    sol.b i i' = 1 ↔ ∃ r : Fin (2 * n - 1),
      plannableOrder (orderOfMILP sol h) ⟨r.1, by omega⟩ = i ∧
        plannableOrder (orderOfMILP sol h) ⟨r.1 + 1, by omega⟩ = i' := by
  let ord := orderOfMILP sol h
  have hn : 1 ≤ n := by have := (plannableEquivFin n i).2; omega
  have hb_imp : ∀ u v : PlannableEvent n, u ≠ v → sol.b u v = 1 →
      ((plannableOrder ord).symm v).1 = ((plannableOrder ord).symm u).1 + 1 := by
    intro u v huv hb1
    have hup := h.printed.successor_upper huv
    have hlo := h.printed.successor_lower huv
    rw [Finset.sum_sub_distrib, h.sum_a_plannable_eq u, h.sum_a_plannable_eq v, hb1] at hup hlo
    have hdiff : ((2 * n - 1 - ((plannableOrder ord).symm u).1 : ℕ) : ℝ) -
        ((2 * n - 1 - ((plannableOrder ord).symm v).1 : ℕ) : ℝ) = 1 := by linarith
    have hu_lt := ((plannableOrder ord).symm u).2
    have hv_lt := ((plannableOrder ord).symm v).2
    have hz : ((2 * n - 1 - ((plannableOrder ord).symm u).1 : ℕ) : ℤ) -
        ((2 * n - 1 - ((plannableOrder ord).symm v).1 : ℕ) : ℤ) = 1 := by exact_mod_cast hdiff
    omega
  constructor
  · intro hb1
    have hstep := hb_imp i i' hne hb1
    have hi'_lt := ((plannableOrder ord).symm i').2
    refine ⟨⟨((plannableOrder ord).symm i).1, by omega⟩, (plannableOrder ord).apply_symm_apply i,
      ?_⟩
    have hfin : (⟨((plannableOrder ord).symm i).1 + 1, by omega⟩ : Fin (2 * n)) =
        (plannableOrder ord).symm i' := Fin.ext hstep.symm
    rw [hfin, Equiv.apply_symm_apply]
  · rintro ⟨r, rfl, rfl⟩
    let stepPair : Fin (2 * n - 1) → PlannableEvent n := fun q ↦ plannableOrder ord ⟨q.1, by omega⟩
    let nextPair : Fin (2 * n - 1) → PlannableEvent n :=
      fun q ↦ plannableOrder ord ⟨q.1 + 1, by omega⟩
    have hpair_ne : ∀ q : Fin (2 * n - 1), stepPair q ≠ nextPair q := fun q heq ↦ by
      have := congrArg Fin.val ((plannableOrder ord).injective heq); dsimp only at this; omega
    have hinner : ∀ a : Fin (2 * n),
        (∑ v ∈ Finset.univ.erase (plannableOrder ord a), sol.b (plannableOrder ord a) v) =
          if ha : a.1 < 2 * n - 1 then sol.b (stepPair ⟨a.1, ha⟩) (nextPair ⟨a.1, ha⟩) else 0 := by
      intro a; split_ifs with ha
      · refine Finset.sum_eq_single (nextPair ⟨a.1, ha⟩) (fun v hv hv_ne ↦ ?_) (fun hnot ↦ ?_)
        · have huv : plannableOrder ord a ≠ v := (Finset.mem_erase.mp hv).1.symm
          rcases h.printed.b_binary huv with h0 | h1; · exact h0
          exfalso; apply hv_ne
          have hstep := hb_imp (plannableOrder ord a) v huv h1
          rw [Equiv.symm_apply_apply] at hstep
          have hfin : (plannableOrder ord).symm v = ⟨a.1 + 1, by omega⟩ := Fin.ext hstep
          simpa [nextPair] using congrArg (plannableOrder ord) hfin
        · exact absurd (Finset.mem_erase.mpr ⟨(hpair_ne ⟨a.1, ha⟩).symm, Finset.mem_univ _⟩) hnot
      · refine Finset.sum_eq_zero fun v hv ↦ ?_
        have huv : plannableOrder ord a ≠ v := (Finset.mem_erase.mp hv).1.symm
        rcases h.printed.b_binary huv with h0 | h1; · exact h0
        exfalso; have hstep := hb_imp (plannableOrder ord a) v huv h1
        rw [Equiv.symm_apply_apply] at hstep
        have hv_lt := ((plannableOrder ord).symm v).2; have := a.2; omega
    have htot := h.printed.total_successors
    rw [← Equiv.sum_comp (plannableOrder ord)] at htot
    have hsum_eq : (∑ a : Fin (2 * n),
        ∑ v ∈ Finset.univ.erase (plannableOrder ord a), sol.b (plannableOrder ord a) v) =
        ∑ q : Fin (2 * n - 1), sol.b (stepPair q) (nextPair q) := by
      have hm : (2 * n - 1) + 1 = 2 * n := by omega
      rw [Finset.sum_congr rfl fun a _ ↦ hinner a, ← Equiv.sum_comp (finCongr hm),
        Fin.sum_univ_castSucc]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
        Fin.val_last, lt_self_iff_false, add_zero]
    rw [hsum_eq] at htot
    have hones : ((2 * n - 1 : ℕ) : ℝ) = ∑ _ : Fin (2 * n - 1), (1 : ℝ) := by simp
    rw [hones] at htot
    exact (Finset.sum_eq_sum_iff_of_le
      (fun q _ ↦ h.printed.b_le_one (hpair_ne q))).mp htot r (Finset.mem_univ r)

end MILPOrderAPI

end Papers.arxiv_2403_03039
