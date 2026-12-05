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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fixed-Order Subproblem Linear Program for the GCECSP

This module formalizes the fixed-order subproblem linear program with violation variables, the
characterization of zero-penalty subproblem LP solutions via feasible continuous-time schedules,
feasibility from valid event timings, and the standing-assumption counterexample to the literal
non-strict completion boundary in the displayed LP active-event indicator for the General Continuous
Energy-Constrained Scheduling Problem (GCECSP) from Brouwer, van den Akker, and Hoogeveen
(`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `SubproblemLPSolution`, `lpPenalty`, `lpPenalty_eq_linear_comb`, `lpPenalty_eq_zero_iff`:
  decision variables and weighted violation objective of the fixed-order subproblem LP.
- `isActiveEvent`, `HasValidJobPrecedence`, `HasValidJobPrecedence.of_feasibleSchedule`:
  active-event indicator and job start-before-completion precedence validity.
- `IsSubproblemLPFeasible`, `exists_isSubproblemLPFeasible_of_timing`: repaired fixed-order
  subproblem LP constraints and feasibility from valid event timings.
- `exists_zero_lpPenalty_iff_exists_feasibleSchedule`, `exists_zero_lpPenalty_figure1`:
  equivalence between zero LP penalty and continuous-time schedule feasibility, with a concrete
  witness on `figure1Instance`.
- `IsPrintedCompletionBoundaryLPFeasible`,
  `exists_feasibleSchedule_printedCompletionBoundary_pos_lpPenalty`: literal displayed LP variant
  with weak completion inequality and strictly well-formed two-job counterexample.

## Source correspondence

- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-eval-order}`
  (fixed-order subproblem LP formulation): `SubproblemLPSolution`, `lpPenalty`, `isActiveEvent`,
  `HasValidJobPrecedence`, `IsSubproblemLPFeasible`,
  `exists_zero_lpPenalty_iff_exists_feasibleSchedule`, `exists_zero_lpPenalty_figure1`, and
  `exists_isSubproblemLPFeasible_of_timing`.

## Formalization Notes

In `arXiv:2403.03039v1`, the displayed subproblem LP in `\label{sec:gcecsp-sub-eval-order}` defines
the active-interval indicator $X_{j,i}$ using a weak inequality $I(t_{2j}) \ge I(t_i)$ at job
completion (and omits the outside-window zero-consumption equations `\eqref{eq:zero-finish}` and
`\eqref{eq:zero-start}` when fixing the MILP variables from `\label{sec:gcecsp-sub-model}`).
Treating the interval starting at job $J_j$'s completion event as active can force a strictly
positive lower-rate violation $s^-_{j,2j} > 0$ even when a feasible continuous-time schedule
following the event order exists
(`exists_feasibleSchedule_printedCompletionBoundary_pos_lpPenalty`). `IsSubproblemLPFeasible`
incorporates the strict completion boundary (`JobActiveInInterval`) and zero outside-window
consumption from `\label{sec:gcecsp-sub-model}`, restoring the equivalence between zero LP penalty
and continuous-time feasibility (`exists_zero_lpPenalty_iff_exists_feasibleSchedule`).
-/

public section

namespace Papers.arxiv_2403_03039

/-! ### Subproblem LP Decision Variables, Penalty Objective, and Active Events -/

/-- Decision variables of the fixed-order subproblem linear program for `n` jobs and `k`-piece
step-wise cost functions, indexing interval consumption and violation variables by the plannable
event starting each interval (including the terminal plannable event). -/
@[ext]
structure SubproblemLPSolution (n k : ℕ) where
  /-- Occurrence time `t_u` of each event `u`. -/
  t : Event n k → ℝ
  /-- Resource amount `p_{j, i}` consumed by job `j` in the interval starting at plannable event
  `i`. -/
  p : Fin n → PlannableEvent n → ℝ
  /-- Lower-rate violation `s^-_{j, i}` of job `j` in the interval starting at `i`. -/
  sMinus : Fin n → PlannableEvent n → ℝ
  /-- Upper-rate violation `s^+_{j, i}` of job `j` in the interval starting at `i`. -/
  sPlus : Fin n → PlannableEvent n → ℝ
  /-- Capacity violation `s^t_i` in the interval starting at `i`. -/
  sCap : PlannableEvent n → ℝ

/-- Weighted violation objective `∑_i (L^R s^t_i + ∑_j L^B (s^-_{j, i} + s^+_{j, i}))` of the
fixed-order subproblem linear program. -/
noncomputable def lpPenalty {n k : ℕ} (LR LB : ℝ) (sol : SubproblemLPSolution n k) : ℝ :=
  ∑ i : PlannableEvent n,
    (LR * sol.sCap i + ∑ j : Fin n, LB * (sol.sMinus j i + sol.sPlus j i))

theorem lpPenalty_def {n k : ℕ} (LR LB : ℝ) (sol : SubproblemLPSolution n k) :
    lpPenalty LR LB sol = ∑ i : PlannableEvent n,
      (LR * sol.sCap i + ∑ j : Fin n, LB * (sol.sMinus j i + sol.sPlus j i)) := by rfl

/-- Rearranged decomposition of `lpPenalty` into total capacity, lower-rate, and upper-rate
violations. -/
theorem lpPenalty_eq_linear_comb {n k : ℕ} (LR LB : ℝ) (sol : SubproblemLPSolution n k) :
    lpPenalty LR LB sol =
      LR * (∑ i : PlannableEvent n, sol.sCap i) +
      LB * ((∑ j : Fin n, ∑ i : PlannableEvent n, sol.sMinus j i) +
        (∑ j : Fin n, ∑ i : PlannableEvent n, sol.sPlus j i)) := by
  rw [lpPenalty_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp only [← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ sol.sMinus j i),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ sol.sPlus j i)]

/-- Nonnegativity of `lpPenalty` under nonnegative weights and violation variables. -/
theorem lpPenalty_nonneg {n k : ℕ} {LR LB : ℝ} {sol : SubproblemLPSolution n k}
    (hLR : 0 ≤ LR) (hLB : 0 ≤ LB) (hMinus : ∀ j i, 0 ≤ sol.sMinus j i)
    (hPlus : ∀ j i, 0 ≤ sol.sPlus j i) (hCap : ∀ i, 0 ≤ sol.sCap i) :
    0 ≤ lpPenalty LR LB sol := by
  rw [lpPenalty_def]
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg hLR (hCap i)) ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg hLB (add_nonneg (hMinus j i) (hPlus j i))

/-- With strictly positive weights `L^R, L^B > 0` and nonnegative violation variables, `lpPenalty`
vanishes if and only if every violation variable vanishes. -/
theorem lpPenalty_eq_zero_iff {n k : ℕ} {LR LB : ℝ} {sol : SubproblemLPSolution n k}
    (hLR : 0 < LR) (hLB : 0 < LB) (hMinus : ∀ j i, 0 ≤ sol.sMinus j i)
    (hPlus : ∀ j i, 0 ≤ sol.sPlus j i) (hCap : ∀ i, 0 ≤ sol.sCap i) :
    lpPenalty LR LB sol = 0 ↔
      (∀ i, sol.sCap i = 0) ∧ (∀ j i, sol.sMinus j i = 0) ∧ (∀ j i, sol.sPlus j i = 0) := by
  refine ⟨fun hzero ↦ ?_, fun ⟨hc, hm, hp⟩ ↦ by simp [lpPenalty_def, hc, hm, hp]⟩
  rw [lpPenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ add_nonneg
    (mul_nonneg hLR.le (hCap i)) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg hLB.le (add_nonneg (hMinus j i) (hPlus j i))))] at hzero
  have hboth : ∀ j i, sol.sMinus j i + sol.sPlus j i = 0 := fun j i ↦ by
    have hi := hzero i (Finset.mem_univ i)
    have hsum0 : (∑ j' : Fin n, LB * (sol.sMinus j' i + sol.sPlus j' i)) = 0 := by
      linarith [mul_nonneg hLR.le (hCap i), Finset.sum_nonneg fun j' (_ : j' ∈ Finset.univ) ↦
        mul_nonneg hLB.le (add_nonneg (hMinus j' i) (hPlus j' i))]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
      mul_nonneg hLB.le (add_nonneg (hMinus j' i) (hPlus j' i)))] at hsum0
    exact (mul_eq_zero.mp (hsum0 j (Finset.mem_univ j))).resolve_left hLB.ne'
  refine ⟨fun i ↦ ?_, fun j i ↦ by linarith [hboth j i, hMinus j i, hPlus j i],
    fun j i ↦ by linarith [hboth j i, hMinus j i, hPlus j i]⟩
  have hi := hzero i (Finset.mem_univ i)
  have hcap0 : LR * sol.sCap i = 0 := by
    linarith [mul_nonneg hLR.le (hCap i), Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg hLB.le (add_nonneg (hMinus j i) (hPlus j i))]
  exact (mul_eq_zero.mp hcap0).resolve_left hLR.ne'

/-- Boolean indicator testing whether job `j` is active on the resource interval starting at
plannable event `i`, i.e., `posOf ord (.start j) ≤ posOf ord (.ofPlannable i)` and
`posOf ord (.ofPlannable i) < posOf ord (.completion j)`. -/
def isActiveEvent {n k : ℕ} (ord : EventOrder n k) (j : Fin n) (i : PlannableEvent n) : Bool :=
  decide (posOf ord (.start j) ≤ posOf ord (.ofPlannable i) ∧
    posOf ord (.ofPlannable i) < posOf ord (.completion j))

theorem isActiveEvent_def {n k : ℕ} (ord : EventOrder n k) (j : Fin n) (i : PlannableEvent n) :
    isActiveEvent ord j i = decide (posOf ord (.start j) ≤ posOf ord (.ofPlannable i) ∧
      posOf ord (.ofPlannable i) < posOf ord (.completion j)) := by rfl

@[simp, grind =] theorem isActiveEvent_eq_true_iff {n k : ℕ} {ord : EventOrder n k} {j : Fin n}
    {i : PlannableEvent n} : isActiveEvent ord j i = true ↔
      posOf ord (.start j) ≤ posOf ord (.ofPlannable i) ∧
        posOf ord (.ofPlannable i) < posOf ord (.completion j) := by simp [isActiveEvent_def]

@[simp, grind =] theorem isActiveEvent_eq_false_iff {n k : ℕ} {ord : EventOrder n k} {j : Fin n}
    {i : PlannableEvent n} : isActiveEvent ord j i = false ↔
      ¬ (posOf ord (.start j) ≤ posOf ord (.ofPlannable i) ∧
        posOf ord (.ofPlannable i) < posOf ord (.completion j)) := by simp [isActiveEvent_def]

/-- Bridge between `isActiveEvent` at the `r`-th plannable event and `JobActiveInInterval`. -/
theorem isActiveEvent_plannableOrder_iff {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (r : Fin (2 * n - 1)) :
    isActiveEvent ord j (plannableOrder ord ⟨r.1, by omega⟩) = true ↔
      JobActiveInInterval ord j r := by
  rw [isActiveEvent_eq_true_iff, jobActiveInInterval_iff]
  let a_s := (plannableOrder ord).symm (.start j)
  let a_c := (plannableOrder ord).symm (.completion j)
  have hs : Event.start (k := k) j = .ofPlannable (plannableOrder ord a_s) := by
    rw [Equiv.apply_symm_apply, Event.ofPlannable_start]
  have hc : Event.completion (k := k) j = .ofPlannable (plannableOrder ord a_c) := by
    rw [Equiv.apply_symm_apply, Event.ofPlannable_completion]
  rw [hs, hc, posOf_plannableOrder_le_iff, posOf_plannableOrder_lt_iff]
  change (a_s.1 ≤ r.1 ∧ r.1 < a_c.1) ↔ (a_s.1 ≤ r.1 ∧ r.1 + 1 ≤ a_c.1); omega

/-- No job is active starting at the terminal `(2n - 1)`-st plannable event. -/
@[simp] theorem isActiveEvent_last_plannableOrder {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (hn : 1 ≤ n) :
    isActiveEvent ord j (plannableOrder ord ⟨2 * n - 1, by omega⟩) = false := by
  rw [isActiveEvent_eq_false_iff]; rintro ⟨_, hlt⟩
  let a_c := (plannableOrder ord).symm (.completion j)
  have hc : Event.completion (k := k) j = .ofPlannable (plannableOrder ord a_c) := by
    rw [Equiv.apply_symm_apply, Event.ofPlannable_completion]
  rw [hc, posOf_plannableOrder_lt_iff] at hlt
  have hval : 2 * n - 1 < a_c.1 := hlt
  have := a_c.2; omega

/-- Precedence validity of an `EventOrder`: every job's start event precedes its completion
event. -/
def HasValidJobPrecedence {n k : ℕ} (ord : EventOrder n k) : Prop :=
  ∀ j : Fin n, posOf ord (.start j) < posOf ord (.completion j)

theorem hasValidJobPrecedence_def {n k : ℕ} (ord : EventOrder n k) :
    HasValidJobPrecedence ord =
      (∀ j : Fin n, posOf ord (.start j) < posOf ord (.completion j)) := by rfl

@[simp, grind =] theorem hasValidJobPrecedence_iff {n k : ℕ} {ord : EventOrder n k} :
    HasValidJobPrecedence ord ↔
      ∀ j : Fin n, posOf ord (.start j) < posOf ord (.completion j) := Iff.rfl

/-- Any schedule with strictly positive energy requirements that follows `ord` forces
`HasValidJobPrecedence ord`. -/
theorem HasValidJobPrecedence.of_feasibleSchedule {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (he : ∀ j, 0 < inst.energyReq j) (hfeas : IsFeasibleSchedule inst S)
    (hord : FollowsEventOrder cost ord S) : HasValidJobPrecedence ord := fun j ↦ by
  have hlt := hfeas.start_lt_completion_of_energyReq_pos (he j)
  by_contra hnot
  have htle := hord.eventTime_le_of_posOf_le (not_lt.mp hnot)
  simp only [eventTime_completion, eventTime_start] at htle; linarith

/-! ### Repaired Fixed-Order Subproblem LP and Zero-Penalty Equivalence -/

/-- Feasibility of a `SubproblemLPSolution` for the fixed-order subproblem linear program with
strict completion boundary (`JobActiveInInterval`) and zero outside-window consumption from the
fixed-order MILP. -/
def IsSubproblemLPFeasible {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (sol : SubproblemLPSolution n k) : Prop :=
  (∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
  (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
  (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
  (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
  (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
    inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
      sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
      sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
    sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
        sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
    inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
      sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
      sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), isActiveEvent ord j i = false → sol.p j i = 0) ∧
  (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
  (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
  (∀ i : PlannableEvent n, 0 ≤ sol.sCap i)

theorem isSubproblemLPFeasible_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (sol : SubproblemLPSolution n k) :
    IsSubproblemLPFeasible inst cost ord sol =
      ((∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
          sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
            sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
            sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
        inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
          sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), isActiveEvent ord j i = false → sol.p j i = 0) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.sCap i)) := by rfl

@[simp, grind =] theorem isSubproblemLPFeasible_iff {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k} :
    IsSubproblemLPFeasible inst cost ord sol ↔
      (∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
          sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)), JobActiveInInterval ord j r →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
            sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
            sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
        inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
          sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), isActiveEvent ord j i = false → sol.p j i = 0) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.sCap i) := Iff.rfl

section SubproblemLPAPI
variable {n k : ℕ} {inst : GCECSPInstance n} {cost : StepwiseCostParams n k}
  {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
theorem IsSubproblemLPFeasible.t_le_of_posOf_lt (h : IsSubproblemLPFeasible inst cost ord sol)
    {u v : Event n k} (hpos : posOf ord u < posOf ord v) : sol.t u ≤ sol.t v := h.1 u v hpos
theorem IsSubproblemLPFeasible.t_le_of_posOf_le (h : IsSubproblemLPFeasible inst cost ord sol)
    {u v : Event n k} (hpos : posOf ord u ≤ posOf ord v) : sol.t u ≤ sol.t v :=
  hpos.lt_or_eq.elim (h.t_le_of_posOf_lt) fun heq ↦ by rw [posOf_inj.mp heq]
theorem IsSubproblemLPFeasible.t_completion_le_deadline
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    sol.t (.completion j) ≤ inst.deadline j := h.2.1 j
theorem IsSubproblemLPFeasible.releaseTime_le_t_start
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    inst.releaseTime j ≤ sol.t (.start j) := h.2.2.1 j
theorem IsSubproblemLPFeasible.sum_p_eq_energyReq
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j := h.2.2.2.1 j
theorem IsSubproblemLPFeasible.lowerRate_bound
    (h : IsSubproblemLPFeasible inst cost ord sol) {j : Fin n} {r : Fin (2 * n - 1)}
    (hact : JobActiveInInterval ord j r) :
    inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
      sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
      sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      sol.p j (plannableOrder ord ⟨r.1, by omega⟩) := h.2.2.2.2.1 j r hact
theorem IsSubproblemLPFeasible.upperRate_bound
    (h : IsSubproblemLPFeasible inst cost ord sol) {j : Fin n} {r : Fin (2 * n - 1)}
    (hact : JobActiveInInterval ord j r) :
    sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
        sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩) := h.2.2.2.2.2.1 j r hact
theorem IsSubproblemLPFeasible.capacity_bound
    (h : IsSubproblemLPFeasible inst cost ord sol) (r : Fin (2 * n - 1)) :
    (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
      inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
        sol.sCap (plannableOrder ord ⟨r.1, by omega⟩) := h.2.2.2.2.2.2.1 r
theorem IsSubproblemLPFeasible.p_eq_zero_of_inactive
    (h : IsSubproblemLPFeasible inst cost ord sol) {j : Fin n} {i : PlannableEvent n}
    (hinact : isActiveEvent ord j i = false) : sol.p j i = 0 := h.2.2.2.2.2.2.2.1 j i hinact
theorem IsSubproblemLPFeasible.t_ofPlannable_nonneg
    (h : IsSubproblemLPFeasible inst cost ord sol) (i : PlannableEvent n) :
    0 ≤ sol.t (.ofPlannable i) := h.2.2.2.2.2.2.2.2.1 i
theorem IsSubproblemLPFeasible.t_jump_eq
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) (m : Fin (k - 1)) :
    sol.t (.jump j m) = cost.jumpPoint j m := h.2.2.2.2.2.2.2.2.2.1 j m
theorem IsSubproblemLPFeasible.p_nonneg
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) (i : PlannableEvent n) :
    0 ≤ sol.p j i := h.2.2.2.2.2.2.2.2.2.2.1 j i
theorem IsSubproblemLPFeasible.sMinus_nonneg
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) (i : PlannableEvent n) :
    0 ≤ sol.sMinus j i := h.2.2.2.2.2.2.2.2.2.2.2.1 j i
theorem IsSubproblemLPFeasible.sPlus_nonneg
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) (i : PlannableEvent n) :
    0 ≤ sol.sPlus j i := h.2.2.2.2.2.2.2.2.2.2.2.2.1 j i
theorem IsSubproblemLPFeasible.sCap_nonneg
    (h : IsSubproblemLPFeasible inst cost ord sol) (i : PlannableEvent n) :
    0 ≤ sol.sCap i := h.2.2.2.2.2.2.2.2.2.2.2.2.2 i

/-- Monotonicity of plannable event times along `plannableOrder ord`. -/
theorem IsSubproblemLPFeasible.plannable_t_mono
    (h : IsSubproblemLPFeasible inst cost ord sol) :
    Monotone (fun a : Fin (2 * n) ↦ sol.t (.ofPlannable (plannableOrder ord a))) :=
  fun _ _ hab ↦ h.t_le_of_posOf_le ((posOf_plannableOrder_le_iff ord).mpr hab)

/-- Sum of `sol.p j` over the `2n - 1` resource intervals equals `inst.energyReq j`. -/
theorem IsSubproblemLPFeasible.sum_resourceIntervals_p_eq_energyReq
    (h : IsSubproblemLPFeasible inst cost ord sol) (j : Fin n) :
    (∑ r : Fin (2 * n - 1), sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) = inst.energyReq j := by
  have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
  have hbij : (∑ i : PlannableEvent n, sol.p j i) =
      ∑ a : Fin (2 * n), sol.p j (plannableOrder ord a) :=
    (Equiv.sum_comp (plannableOrder ord) (fun i ↦ sol.p j i)).symm
  let m := 2 * n - 1
  have hm : 2 * n = m + 1 := by omega
  have hsplit : (∑ a : Fin (2 * n), sol.p j (plannableOrder ord a)) =
      (∑ r : Fin m, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) +
        sol.p j (plannableOrder ord ⟨m, by omega⟩) := by
    let e : Fin (m + 1) ≃ Fin (2 * n) := finCongr hm.symm
    rw [← Equiv.sum_comp e (fun a ↦ sol.p j (plannableOrder ord a)), Fin.sum_univ_castSucc]; rfl
  have hlast : sol.p j (plannableOrder ord ⟨m, by omega⟩) = 0 :=
    h.p_eq_zero_of_inactive (isActiveEvent_last_plannableOrder ord j hn)
  rw [← h.sum_p_eq_energyReq j, hbij, hsplit, hlast, add_zero]
end SubproblemLPAPI

private lemma sum_plannable_eq_sum_intervals {n k : ℕ} (ord : EventOrder n k) (hn : 1 ≤ n)
    (g : Fin (2 * n - 1) → ℝ) :
    (∑ i : PlannableEvent n,
      if h : ((plannableOrder ord).symm i).1 < 2 * n - 1 then
        g ⟨((plannableOrder ord).symm i).1, h⟩ else 0) =
      ∑ r : Fin (2 * n - 1), g r := by
  rw [← Equiv.sum_comp (plannableOrder ord)]
  simp only [Equiv.symm_apply_apply]
  let m := 2 * n - 1
  have hm : 2 * n = m + 1 := by omega
  let e : Fin (m + 1) ≃ Fin (2 * n) := finCongr hm.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hlast : (if h : (e (Fin.last m)).1 < m then g ⟨(e (Fin.last m)).1, h⟩ else 0) = 0 := by
    split_ifs with h
    · exfalso; change m < m at h; omega
    · rfl
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hr
  · rfl
  · exfalso; exact hr r.2

/-- Zero-penalty characterization: under positive violation weights and valid job precedence,
there exists a subproblem LP solution with `lpPenalty LR LB sol = 0` if and only if there exists a
feasible continuous-time schedule following `ord`. -/
theorem exists_zero_lpPenalty_iff_exists_feasibleSchedule {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    {LR LB : ℝ} (hcap : 0 ≤ inst.capacity) (hrel : ∀ j, 0 ≤ inst.releaseTime j)
    (hlow : ∀ j, 0 ≤ inst.lowerRate j) (hLR : 0 < LR) (hLB : 0 < LB)
    (hprec : HasValidJobPrecedence ord) :
    (∃ sol : SubproblemLPSolution n k,
      IsSubproblemLPFeasible inst cost ord sol ∧ lpPenalty LR LB sol = 0) ↔
    (∃ S : ContinuousSchedule n, IsFeasibleSchedule inst S ∧ FollowsEventOrder cost ord S) := by
  constructor
  · rintro ⟨sol, hsol, hpen⟩
    rcases (lpPenalty_eq_zero_iff hLR hLB hsol.sMinus_nonneg hsol.sPlus_nonneg hsol.sCap_nonneg).mp
        hpen with ⟨hsCap, hsMinus, hsPlus⟩
    let s : Fin n → ℝ := fun j ↦ sol.t (.start j)
    let c : Fin n → ℝ := fun j ↦ sol.t (.completion j)
    let pInt : Fin n → Fin (2 * n - 1) → ℝ :=
      fun j r ↦ sol.p j (plannableOrder ord ⟨r.1, by omega⟩)
    let S := mkPiecewiseConstantSchedule s c ord pInt
    have hev : ∀ ev : Event n k, eventTime cost S ev = sol.t ev := by
      intro ev; rcases ev with j | j | ⟨j, m⟩
      · simp [S, s]
      · simp [S, c]
      · simp [hsol.t_jump_eq j m]
    have hordS : FollowsEventOrder cost ord S := by
      rw [followsEventOrder_iff]
      intro u v huv; rw [hev u, hev v]; exact hsol.t_le_of_posOf_lt huv
    have hmono := hordS.plannableTime_mono
    have hpt : ∀ a : Fin (2 * n),
        plannableTime S (plannableOrder ord a) = sol.t (.ofPlannable (plannableOrder ord a)) := by
      intro a; rw [← eventTime_ofPlannable (cost := cost), hev]
    have hdeg : ∀ j r, resourceIntervalRight ord S r ≤ resourceIntervalLeft ord S r →
        pInt j r = 0 := by
      intro j r hle
      rw [resourceIntervalLeft_def, resourceIntervalRight_def, hpt, hpt] at hle
      have hge : sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ≤
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) :=
        hsol.plannable_t_mono (by change r.1 ≤ r.1 + 1; omega)
      have heq : sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) = 0 := by linarith
      by_cases hact : JobActiveInInterval ord j r
      · have hub := hsol.upperRate_bound hact
        rw [heq, mul_zero, hsPlus, add_zero] at hub
        exact le_antisymm hub (hsol.p_nonneg j _)
      · have hinact : isActiveEvent ord j (plannableOrder ord ⟨r.1, by omega⟩) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hact ((isActiveEvent_plannableOrder_iff ord j r).mp ht)
        exact hsol.p_eq_zero_of_inactive hinact
    refine ⟨S, ?_, hordS⟩
    rw [isFeasibleSchedule_mkPiecewiseConstantSchedule_iff inst s c ord pInt hmono hdeg]
    refine ⟨hcap, fun j ↦ hsol.t_le_of_posOf_lt (hprec j), hsol.releaseTime_le_t_start,
      hsol.t_completion_le_deadline, fun j ↦ hsol.sum_resourceIntervals_p_eq_energyReq j,
      fun j r _ hnot ↦ ?_, fun j r _ hact ↦ ?_, fun r ↦ ?_⟩
    · have hinact : isActiveEvent ord j (plannableOrder ord ⟨r.1, by omega⟩) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hnot ((isActiveEvent_plannableOrder_iff ord j r).mp ht)
      exact hsol.p_eq_zero_of_inactive hinact
    · rw [resourceIntervalLeft_def, resourceIntervalRight_def, hpt, hpt]
      have hlb := hsol.lowerRate_bound hact
      have hub := hsol.upperRate_bound hact
      rw [hsMinus, sub_zero] at hlb
      rw [hsPlus, add_zero] at hub
      exact ⟨hlb, hub⟩
    · rw [resourceIntervalLeft_def, resourceIntervalRight_def, hpt, hpt]
      have hcb := hsol.capacity_bound r
      rwa [hsCap, add_zero] at hcb
  · rintro ⟨S₀, hfeas₀, hord₀⟩
    rcases exists_constantOnResourceIntervals_stepCost inst cost ord S₀ (totalStepCost cost S₀)
        hfeas₀ hord₀ rfl with ⟨S, hfeas, hord, _, hconst, _, _⟩
    have hmono := hord.plannableTime_mono
    let pInt : Fin n → Fin (2 * n - 1) → ℝ := fun j r ↦
      if resourceIntervalLeft ord S r < resourceIntervalRight ord S r then
        S.profile j (resourceIntervalLeft ord S r) *
          (resourceIntervalRight ord S r - resourceIntervalLeft ord S r)
      else 0
    let S' := mkPiecewiseConstantSchedule S.startTime S.completionTime ord pInt
    have hpt : plannableTime S' = plannableTime S := by
      funext u; cases u <;> simp [S']
    have hleft : resourceIntervalLeft ord S' = resourceIntervalLeft ord S := by
      funext r; simp only [resourceIntervalLeft_def, hpt]
    have hright : resourceIntervalRight ord S' = resourceIntervalRight ord S := by
      funext r; simp only [resourceIntervalRight_def, hpt]
    have hres : resourceInterval ord S' = resourceInterval ord S := by
      funext r; simp only [resourceInterval_def, hleft, hright]
    have hmono' : Monotone (fun a : Fin (2 * n) ↦ plannableTime S' (plannableOrder ord a)) := by
      simpa only [hpt] using hmono
    have hdeg' : ∀ j r, resourceIntervalRight ord S' r ≤ resourceIntervalLeft ord S' r →
        pInt j r = 0 := by
      intro j r hle; rw [hleft, hright] at hle
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge hle)
    have hS'_eq : S' = S := by
      ext j t
      · simp [S']
      · simp [S']
      · by_cases hmem : ∃ r, t ∈ resourceInterval ord S r
        · rcases hmem with ⟨r, hr⟩
          have hr' : t ∈ resourceInterval ord S' r := by rwa [hres]
          rw [mkPiecewiseConstantSchedule_profile_of_mem S.startTime S.completionTime ord pInt
            hmono' j hr', hleft, hright]
          have hrIco : t ∈ Set.Ico (resourceIntervalLeft ord S r) (resourceIntervalRight ord S r) :=
            resourceInterval_def ord S r ▸ hr
          have hlt : resourceIntervalLeft ord S r < resourceIntervalRight ord S r :=
            hrIco.1.trans_lt hrIco.2
          have hp : pInt j r = S.profile j (resourceIntervalLeft ord S r) *
              (resourceIntervalRight ord S r - resourceIntervalLeft ord S r) :=
            ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
          rw [hp, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hlt.ne')]
          rcases hconst.exists_const j r with ⟨c, hc⟩
          have hleft_mem : resourceIntervalLeft ord S r ∈ resourceInterval ord S r := by
            rw [resourceInterval_def]; exact ⟨le_rfl, hlt⟩
          rw [hc t hr, hc (resourceIntervalLeft ord S r) hleft_mem]
        · push Not at hmem
          have hmem' : ∀ r, t ∉ resourceInterval ord S' r := fun r ↦ by rw [hres]; exact hmem r
          rw [mkPiecewiseConstantSchedule_profile_of_notMem S.startTime S.completionTime ord pInt
            j hmem']
          have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
          have hnot_u : t ∉ ⋃ r, resourceInterval ord S r := by simp [hmem]
          rw [iUnion_resourceInterval_eq_Ico hn hmono] at hnot_u
          refine (hfeas.zero_of_notMem_Ico j fun ht ↦ hnot_u ?_).symm
          let a_s := (plannableOrder ord).symm (.start j)
          let a_c := (plannableOrder ord).symm (.completion j)
          have hs : plannableTime S (plannableOrder ord ⟨0, by omega⟩) ≤ S.startTime j := by
            have hm : plannableTime S (plannableOrder ord ⟨0, by omega⟩) ≤
                plannableTime S (plannableOrder ord a_s) :=
              hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
            rwa [Equiv.apply_symm_apply, plannableTime_start] at hm
          have hc : S.completionTime j ≤
              plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩) := by
            have ha_c : a_c.1 ≤ 2 * n - 1 := by have := a_c.2; omega
            have hm : plannableTime S (plannableOrder ord a_c) ≤
                plannableTime S (plannableOrder ord ⟨2 * n - 1, by omega⟩) :=
              hmono (Fin.le_iff_val_le_val.mpr ha_c)
            rwa [Equiv.apply_symm_apply, plannableTime_completion] at hm
          exact ⟨hs.trans ht.1, ht.2.trans_le hc⟩
    have hfeas' : IsFeasibleSchedule inst S' := hS'_eq ▸ hfeas
    rcases (isFeasibleSchedule_mkPiecewiseConstantSchedule_iff inst S.startTime S.completionTime
      ord pInt hmono' hdeg').mp hfeas' with
      ⟨_, _, hrelS, hdeadS, henergyS, hinactS, hactS, hcapS⟩
    let sol : SubproblemLPSolution n k := {
      t := eventTime cost S
      p := fun j i ↦
        if h : ((plannableOrder ord).symm i).1 < 2 * n - 1 then
          pInt j ⟨((plannableOrder ord).symm i).1, h⟩
        else 0
      sMinus := fun _ _ ↦ 0
      sPlus := fun _ _ ↦ 0
      sCap := fun _ ↦ 0
    }
    have hsol_p : ∀ j (r : Fin (2 * n - 1)),
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) = pInt j r := by
      intro j r
      dsimp only [sol]
      simp only [Equiv.symm_apply_apply, r.2, ↓reduceDIte]
    refine ⟨sol, ?_, by simp [lpPenalty_def, sol]⟩
    rw [isSubproblemLPFeasible_iff]
    refine ⟨fun u v huv ↦ followsEventOrder_iff.mp hord u v huv,
      fun j ↦ by simpa [sol] using hdeadS j, fun j ↦ by simpa [sol] using hrelS j,
      fun j ↦ ?_, fun j r hact ↦ ?_, fun j r hact ↦ ?_, fun r ↦ ?_, fun j i hinact ↦ ?_,
      fun i ↦ ?_, fun j m ↦ by simp [sol], fun j i ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ ↦ le_rfl⟩
    · have hn : 1 ≤ n := Nat.one_le_of_lt ((Nat.zero_le j.1).trans_lt j.2)
      dsimp only [sol]
      rw [sum_plannable_eq_sum_intervals ord hn (pInt j), henergyS j]
    · rw [hsol_p j r]
      dsimp only [sol]
      simp only [eventTime_ofPlannable, sub_zero]
      rcases (resourceIntervalLeft_le_right_of_mono hmono r).lt_or_eq with hlt | heq
      · have hlt' : resourceIntervalLeft ord S' r < resourceIntervalRight ord S' r := by
          rwa [hleft, hright]
        have hb := (hactS j r hlt' hact).1
        rwa [hleft, hright, resourceIntervalLeft_def, resourceIntervalRight_def] at hb
      · have hdeg0 : pInt j r = 0 :=
          ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge (le_of_eq heq.symm))
        rw [resourceIntervalLeft_def, resourceIntervalRight_def] at heq
        rw [hdeg0, heq, sub_self, mul_zero]
    · rw [hsol_p j r]
      dsimp only [sol]
      simp only [eventTime_ofPlannable, add_zero]
      rcases (resourceIntervalLeft_le_right_of_mono hmono r).lt_or_eq with hlt | heq
      · have hlt' : resourceIntervalLeft ord S' r < resourceIntervalRight ord S' r := by
          rwa [hleft, hright]
        have hb := (hactS j r hlt' hact).2
        rwa [hleft, hright, resourceIntervalLeft_def, resourceIntervalRight_def] at hb
      · have hdeg0 : pInt j r = 0 :=
          ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge (le_of_eq heq.symm))
        rw [resourceIntervalLeft_def, resourceIntervalRight_def] at heq
        rw [hdeg0, heq, sub_self, mul_zero]
    · simp only [hsol_p _ r]
      dsimp only [sol]
      simp only [eventTime_ofPlannable, add_zero]
      have hc := hcapS r
      rwa [hleft, hright, resourceIntervalLeft_def, resourceIntervalRight_def] at hc
    · dsimp only [sol]
      split_ifs with hr
      · let r : Fin (2 * n - 1) := ⟨((plannableOrder ord).symm i).1, hr⟩
        have hnot : ¬ JobActiveInInterval ord j r := fun hact ↦ by
          have htrue := (isActiveEvent_plannableOrder_iff ord j r).mpr hact
          have hi : plannableOrder ord ⟨r.1, by omega⟩ = i :=
            (plannableOrder ord).apply_symm_apply i
          rw [hi, hinact] at htrue; cases htrue
        rcases (resourceIntervalLeft_le_right_of_mono hmono r).lt_or_eq with hlt | heq
        · have hlt' : resourceIntervalLeft ord S' r < resourceIntervalRight ord S' r := by
            rwa [hleft, hright]
          exact hinactS j r hlt' hnot
        · exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge (le_of_eq heq.symm))
      · rfl
    · cases i with
      | start j =>
        simpa [sol] using (hrel j).trans (hfeas.release_le_start j)
      | completion j =>
        simpa [sol] using
          ((hrel j).trans (hfeas.release_le_start j)).trans (hfeas.start_le_completion j)
    · dsimp only [sol]
      split_ifs with hr
      · dsimp only [pInt]
        split_ifs with hlt
        · exact mul_nonneg (hfeas.profile_nonneg (hlow j) _) (sub_nonneg.mpr hlt.le)
        · exact le_rfl
      · exact le_rfl

/-- Concrete non-vacuity witness on the three-job benchmark `figure1Instance`: the repaired
subproblem LP admits a feasible solution with zero penalty under `figure1EventOrder`. -/
theorem exists_zero_lpPenalty_figure1 :
    ∃ sol : SubproblemLPSolution 3 3,
      IsSubproblemLPFeasible figure1Instance figure1CostParams figure1EventOrder sol ∧
        lpPenalty 5 5 sol = 0 := by
  have hwf := isStrictlyWellFormed_figure1Instance.isWellFormed
  have hprec : HasValidJobPrecedence figure1EventOrder :=
    HasValidJobPrecedence.of_feasibleSchedule hwf.energyReq_pos
      isFeasibleSchedule_figure1RampSchedule followsEventOrder_figure1RampSchedule
  exact (exists_zero_lpPenalty_iff_exists_feasibleSchedule figure1Instance figure1CostParams
    figure1EventOrder hwf.capacity_nonneg hwf.releaseTime_nonneg hwf.lowerRate_nonneg
    (by norm_num) (by norm_num) hprec).mpr
    ⟨figure1RampSchedule, isFeasibleSchedule_figure1RampSchedule,
      followsEventOrder_figure1RampSchedule⟩

/-- Whenever event timing assignments exist respecting `ord`, release times, deadlines, and fixed
jump points under `HasValidJobPrecedence ord`, `IsSubproblemLPFeasible inst cost ord` is inhabited
by absorbing any rate or capacity excess into the violation variables. -/
theorem exists_isSubproblemLPFeasible_of_timing {n k : ℕ}
    (inst : GCECSPInstance n) (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (τ : Event n k → ℝ) (hcap : 0 ≤ inst.capacity) (henergy : ∀ j, 0 ≤ inst.energyReq j)
    (hlow : ∀ j, 0 ≤ inst.lowerRate j) (hup : ∀ j, 0 ≤ inst.upperRate j)
    (hprec : HasValidJobPrecedence ord)
    (hmono : ∀ u v, posOf ord u < posOf ord v → τ u ≤ τ v)
    (hdead : ∀ j, τ (.completion j) ≤ inst.deadline j)
    (hrel : ∀ j, inst.releaseTime j ≤ τ (.start j))
    (hnn : ∀ i, 0 ≤ τ (.ofPlannable i))
    (hjump : ∀ j m, τ (.jump j m) = cost.jumpPoint j m) :
    ∃ sol : SubproblemLPSolution n k, IsSubproblemLPFeasible inst cost ord sol := by
  let pFun : Fin n → PlannableEvent n → ℝ := fun j i ↦
    if i = .start j then inst.energyReq j else 0
  let dur : PlannableEvent n → ℝ := fun i ↦
    if h : ((plannableOrder ord).symm i).1 + 1 < 2 * n then
      τ (.ofPlannable (plannableOrder ord ⟨((plannableOrder ord).symm i).1 + 1, h⟩)) -
        τ (.ofPlannable i)
    else 0
  have hdur_nn : ∀ i, 0 ≤ dur i := fun i ↦ by
    dsimp only [dur]; split_ifs with h
    · refine sub_nonneg.mpr (hmono _ _ ?_)
      let a := (plannableOrder ord).symm i
      have hi : i = plannableOrder ord a := ((plannableOrder ord).apply_symm_apply i).symm
      conv_lhs => rw [hi]
      exact (posOf_plannableOrder_lt_iff ord).mpr (by change a.1 < a.1 + 1; omega)
    · exact le_rfl
  have hdur_eq : ∀ r : Fin (2 * n - 1), dur (plannableOrder ord ⟨r.1, by omega⟩) =
      τ (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        τ (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) := fun r ↦ by
    dsimp only [dur]; simp only [Equiv.symm_apply_apply]
    have hr : r.1 + 1 < 2 * n := by omega
    simp only [hr, ↓reduceDIte]
  refine ⟨⟨τ, pFun, fun j i ↦ inst.lowerRate j * dur i, fun j i ↦ pFun j i,
      fun i ↦ ∑ j, pFun j i⟩, ?_⟩
  rw [isSubproblemLPFeasible_iff]
  refine ⟨hmono, hdead, hrel, fun j ↦ by simp [pFun], fun j r _ ↦ ?_, fun j r _ ↦ ?_,
    fun r ↦ ?_, fun j i hinact ↦ ?_, hnn, hjump, fun j i ↦ ?_,
    fun j i ↦ mul_nonneg (hlow j) (hdur_nn i), fun j i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; rw [hdur_eq r, sub_self]
    dsimp only [pFun]; split_ifs <;> [exact henergy j; exact le_rfl]
  · dsimp only
    have hnn_up : 0 ≤ inst.upperRate j *
        (τ (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          τ (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) := by
      rw [← hdur_eq r]; exact mul_nonneg (hup j) (hdur_nn _)
    linarith
  · dsimp only
    have hnn_cap : 0 ≤ inst.capacity *
        (τ (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          τ (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) := by
      rw [← hdur_eq r]; exact mul_nonneg hcap (hdur_nn _)
    linarith
  · dsimp only [pFun]; split_ifs with hi
    · subst hi
      rw [isActiveEvent_eq_false_iff, Event.ofPlannable_start] at hinact
      exact absurd ⟨le_rfl, hprec j⟩ hinact
    · rfl
  · dsimp only [pFun]; split_ifs <;> [exact henergy j; exact le_rfl]
  · dsimp only [pFun]; split_ifs <;> [exact henergy j; exact le_rfl]
  · dsimp only
    exact Finset.sum_nonneg fun j _ ↦ by
      dsimp only [pFun]; split_ifs <;> [exact henergy j; exact le_rfl]

/-! ### Displayed Completion-Boundary Variant and Standing-Assumption Counterexample -/

/-- Feasibility for the literal displayed subproblem LP variant using the non-strict completion
boundary `posOf ord (.ofPlannable i) ≤ posOf ord (.completion j)` in active-interval rate
constraints, while retaining zero outside-window consumption. -/
def IsPrintedCompletionBoundaryLPFeasible {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (sol : SubproblemLPSolution n k) :
    Prop :=
  (∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
  (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
  (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
  (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
  (∀ (j : Fin n) (r : Fin (2 * n - 1)),
    posOf ord (.start j) ≤ posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ≤ posOf ord (.completion j) →
    inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
      sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
      sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ (j : Fin n) (r : Fin (2 * n - 1)),
    posOf ord (.start j) ≤ posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ≤ posOf ord (.completion j) →
    sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
      inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
        sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
        sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
    inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
      sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
      sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), isActiveEvent ord j i = false → sol.p j i = 0) ∧
  (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
  (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
  (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
  (∀ i : PlannableEvent n, 0 ≤ sol.sCap i)

theorem isPrintedCompletionBoundaryLPFeasible_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (sol : SubproblemLPSolution n k) :
    IsPrintedCompletionBoundaryLPFeasible inst cost ord sol =
      ((∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)),
        posOf ord (.start j) ≤ posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ∧
          posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ≤
            posOf ord (.completion j) →
        inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
          sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)),
        posOf ord (.start j) ≤ posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ∧
          posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ≤
            posOf ord (.completion j) →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
            sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
            sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
        inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
          sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), isActiveEvent ord j i = false → sol.p j i = 0) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.sCap i)) := by rfl

@[simp, grind =] theorem isPrintedCompletionBoundaryLPFeasible_iff {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {sol : SubproblemLPSolution n k} :
    IsPrintedCompletionBoundaryLPFeasible inst cost ord sol ↔
      (∀ u v : Event n k, posOf ord u < posOf ord v → sol.t u ≤ sol.t v) ∧
      (∀ j : Fin n, sol.t (.completion j) ≤ inst.deadline j) ∧
      (∀ j : Fin n, inst.releaseTime j ≤ sol.t (.start j)) ∧
      (∀ j : Fin n, (∑ i : PlannableEvent n, sol.p j i) = inst.energyReq j) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)),
        posOf ord (.start j) ≤ posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ∧
          posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ≤
            posOf ord (.completion j) →
        inst.lowerRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) -
          sol.sMinus j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (r : Fin (2 * n - 1)),
        posOf ord (.start j) ≤ posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ∧
          posOf ord (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩)) ≤
            posOf ord (.completion j) →
        sol.p j (plannableOrder ord ⟨r.1, by omega⟩) ≤
          inst.upperRate j * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
            sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
            sol.sPlus j (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ r : Fin (2 * n - 1), (∑ j : Fin n, sol.p j (plannableOrder ord ⟨r.1, by omega⟩)) ≤
        inst.capacity * (sol.t (.ofPlannable (plannableOrder ord ⟨r.1 + 1, by omega⟩)) -
          sol.t (.ofPlannable (plannableOrder ord ⟨r.1, by omega⟩))) +
          sol.sCap (plannableOrder ord ⟨r.1, by omega⟩)) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), isActiveEvent ord j i = false → sol.p j i = 0) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.t (.ofPlannable i)) ∧
      (∀ (j : Fin n) (m : Fin (k - 1)), sol.t (.jump j m) = cost.jumpPoint j m) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.p j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sMinus j i) ∧
      (∀ (j : Fin n) (i : PlannableEvent n), 0 ≤ sol.sPlus j i) ∧
      (∀ i : PlannableEvent n, 0 ≤ sol.sCap i) := Iff.rfl

private noncomputable def erratum2aInstance : GCECSPInstance 2 where
  capacity := 20
  energyReq j := if j.1 = 0 then 9 else 10
  releaseTime j := if j.1 = 0 then 0 else 3
  deadline j := if j.1 = 0 then 1 else 5
  lowerRate j := if j.1 = 0 then 8 else 4
  upperRate _ := 10

private noncomputable def erratum2aCost : StepwiseCostParams 2 2 where
  jumpPoint j _ := if j.1 = 0 then 19 / 20 else 9 / 2
  weight _ _ := 1

private def erratum2aOrder : EventOrder 2 2 where
  toFun e := match e.1 with
    | 0 => .start 0 | 1 => .jump 0 0 | 2 => .completion 0
    | 3 => .start 1 | 4 => .jump 1 0 | _ => .completion 1
  invFun
    | .start j => if j.1 = 0 then 0 else 3
    | .completion j => if j.1 = 0 then 2 else 5
    | .jump j _ => if j.1 = 0 then 1 else 4
  left_inv e := by
    rcases e with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv ev := by
    rcases ev with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩ <;> try omega
    all_goals rfl

private def erratum2aPlannableEquiv : Fin (2 * 2) ≃ PlannableEvent 2 where
  toFun a := match a.1 with
    | 0 => .start 0 | 1 => .completion 0 | 2 => .start 1 | _ => .completion 1
  invFun
    | .start j => if j.1 = 0 then 0 else 2
    | .completion j => if j.1 = 0 then 1 else 3
  left_inv a := by
    rcases a with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals rfl
  right_inv u := by
    rcases u with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;> try omega
    all_goals rfl

private lemma erratum2aPlannableEquiv_mk_zero (h : 0 < 2 * 2) :
    erratum2aPlannableEquiv ⟨0, h⟩ = .start 0 := rfl
private lemma erratum2aPlannableEquiv_mk_one (h : 1 < 2 * 2) :
    erratum2aPlannableEquiv ⟨1, h⟩ = .completion 0 := rfl
private lemma erratum2aPlannableEquiv_mk_two (h : 2 < 2 * 2) :
    erratum2aPlannableEquiv ⟨2, h⟩ = .start 1 := rfl
private lemma erratum2aPlannableEquiv_mk_three (h : 3 < 2 * 2) :
    erratum2aPlannableEquiv ⟨3, h⟩ = .completion 1 := rfl

private lemma plannableOrder_erratum2a :
    plannableOrder erratum2aOrder = erratum2aPlannableEquiv :=
  (plannableOrder_unique erratum2aOrder erratum2aPlannableEquiv fun a b hab ↦ by
    dsimp only
    rw [posOf_def, posOf_def, Fin.lt_def]
    rw [Fin.lt_def] at hab
    rcases a with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
    all_goals
      rcases b with ⟨_ | _ | _ | _ | _, _⟩ <;> dsimp only at hab <;> try omega
      all_goals
        simp only [Nat.reduceAdd, erratum2aPlannableEquiv_mk_zero, erratum2aPlannableEquiv_mk_one,
          erratum2aPlannableEquiv_mk_two, erratum2aPlannableEquiv_mk_three,
          Event.ofPlannable_start, Event.ofPlannable_completion]
        dsimp [erratum2aOrder]
        norm_num).symm

/-- Standing-assumption counterexample for the non-strict completion boundary `≤`: there exists a
strictly well-formed two-job instance, well-formed cost parameters, and event order admitting a
feasible continuous-time schedule, yet every `IsPrintedCompletionBoundaryLPFeasible` solution
incurs `s^-_{0, .completion 0} ≥ 7` and strictly positive `lpPenalty`. -/
theorem exists_feasibleSchedule_printedCompletionBoundary_pos_lpPenalty :
    ∃ (inst : GCECSPInstance 2) (cost : StepwiseCostParams 2 2) (ord : EventOrder 2 2),
      IsStrictlyWellFormed inst ∧ IsWellFormedCost inst cost ∧
      (∃ S, IsFeasibleSchedule inst S ∧ FollowsEventOrder cost ord S) ∧
      (∃ sol, IsPrintedCompletionBoundaryLPFeasible inst cost ord sol) ∧
      ∀ sol, IsPrintedCompletionBoundaryLPFeasible inst cost ord sol →
        7 ≤ sol.sMinus 0 (.completion 0) ∧
        ∀ {LR LB : ℝ}, 0 < LR → 0 < LB → 0 < lpPenalty LR LB sol := by
  let sol₀ : SubproblemLPSolution 2 2 := {
    t := fun
      | .start j => if j.1 = 0 then 0 else 3
      | .jump j _ => if j.1 = 0 then 19 / 20 else 9 / 2
      | .completion j => if j.1 = 0 then 1 else 5
    p := fun j i ↦ match i with
      | .start i' => if j.1 = 0 ∧ i'.1 = 0 then 9 else if j.1 = 1 ∧ i'.1 = 1 then 10 else 0
      | .completion _ => 0
    sMinus := fun _ _ ↦ 0
    sPlus := fun _ _ ↦ 0
    sCap := fun _ ↦ 0
  }
  have hsol₀ : IsSubproblemLPFeasible erratum2aInstance erratum2aCost erratum2aOrder sol₀ := by
    rw [isSubproblemLPFeasible_iff]
    refine ⟨?_,
      fun j ↦ by rcases j with ⟨_ | _ | _, _⟩ <;>
        [norm_num [sol₀, erratum2aInstance]; norm_num [sol₀, erratum2aInstance]; omega],
      fun j ↦ by rcases j with ⟨_ | _ | _, _⟩ <;>
        [norm_num [sol₀, erratum2aInstance]; norm_num [sol₀, erratum2aInstance]; omega],
      fun j ↦ ?_, fun j r hact ↦ ?_, fun j r hact ↦ ?_, fun r ↦ ?_,
      fun j i hinact ↦ ?_,
      fun i ↦ by
        rcases i with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;> try omega
        all_goals
          simp only [Event.ofPlannable_start, Event.ofPlannable_completion]
          norm_num [sol₀],
      fun _ _ ↦ rfl,
      fun j i ↦ by
        rcases i with i' | _
        · dsimp only [sol₀]; split_ifs <;> norm_num
        · exact le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · intro u v huv
      rw [posOf_def, posOf_def, Fin.lt_def] at huv
      rcases u with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, _⟩ <;> try omega
      all_goals
        rcases v with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ | ⟨⟨_ | _ | _, _⟩, _⟩ <;> try omega
        all_goals dsimp [erratum2aOrder] at huv; norm_num [sol₀] at huv
        all_goals norm_num [sol₀]
    · rw [← Equiv.sum_comp erratum2aPlannableEquiv, Fin.sum_univ_four]
      rcases j with ⟨_ | _ | _, _⟩ <;> try omega
      all_goals
        dsimp [erratum2aPlannableEquiv]
        norm_num [sol₀, erratum2aInstance]
    · rw [jobActiveInInterval_iff, plannableOrder_erratum2a] at hact
      rw [plannableOrder_erratum2a]
      rcases j with ⟨_ | _ | _, _⟩ <;> try omega
      all_goals
        rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals
          dsimp [erratum2aPlannableEquiv] at hact
          simp only [Nat.reduceAdd, erratum2aPlannableEquiv_mk_zero, erratum2aPlannableEquiv_mk_one,
            erratum2aPlannableEquiv_mk_two, erratum2aPlannableEquiv_mk_three,
            Event.ofPlannable_start, Event.ofPlannable_completion]
          norm_num [sol₀, erratum2aInstance] at hact
        norm_num [sol₀, erratum2aInstance]
    · rw [jobActiveInInterval_iff, plannableOrder_erratum2a] at hact
      rw [plannableOrder_erratum2a]
      rcases j with ⟨_ | _ | _, _⟩ <;> try omega
      all_goals
        rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals
          dsimp [erratum2aPlannableEquiv] at hact
          simp only [Nat.reduceAdd, erratum2aPlannableEquiv_mk_zero, erratum2aPlannableEquiv_mk_one,
            erratum2aPlannableEquiv_mk_two, erratum2aPlannableEquiv_mk_three,
            Event.ofPlannable_start, Event.ofPlannable_completion]
          norm_num [sol₀, erratum2aInstance] at hact
        norm_num [sol₀, erratum2aInstance]
    · simp only [plannableOrder_erratum2a, Fin.sum_univ_two]
      rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
      all_goals
        simp only [Nat.reduceAdd, erratum2aPlannableEquiv_mk_zero, erratum2aPlannableEquiv_mk_one,
          erratum2aPlannableEquiv_mk_two, erratum2aPlannableEquiv_mk_three,
          Event.ofPlannable_start, Event.ofPlannable_completion]
        norm_num [sol₀, erratum2aInstance]
    · rcases i with ⟨_ | _ | _, _⟩ | _ <;> try omega
      · rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        · exfalso
          rw [isActiveEvent_eq_false_iff, Event.ofPlannable_start, posOf_def, posOf_def,
            Fin.le_iff_val_le_val, Fin.lt_def] at hinact
          dsimp [erratum2aOrder] at hinact
          norm_num at hinact
        · rfl
      · rcases j with ⟨_ | _ | _, _⟩ <;> try omega
        · rfl
        · exfalso
          rw [isActiveEvent_eq_false_iff, Event.ofPlannable_start, posOf_def, posOf_def,
            Fin.le_iff_val_le_val, Fin.lt_def] at hinact
          dsimp [erratum2aOrder] at hinact
          norm_num at hinact
      · rfl
  refine ⟨erratum2aInstance, erratum2aCost, erratum2aOrder, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStrictlyWellFormed_iff]
    refine ⟨by norm_num [erratum2aInstance], fun j ↦ ?_⟩
    rcases j with ⟨_ | _ | _, _⟩ <;>
      [norm_num [erratum2aInstance]; norm_num [erratum2aInstance]; omega]
  · rw [isWellFormedCost_iff]
    refine ⟨by omega, fun _ _ ↦ by norm_num [erratum2aCost],
      fun _ a b hab ↦ by rw [Fin.lt_def] at hab; have := a.2; have := b.2; omega,
      fun j _ ↦ by
        rcases j with ⟨_ | _ | _, _⟩ <;>
          [norm_num [erratum2aInstance, erratum2aCost];
            norm_num [erratum2aInstance, erratum2aCost]; omega]⟩
  · have hprec : HasValidJobPrecedence erratum2aOrder := fun j ↦ by
      rw [posOf_def, posOf_def, Fin.lt_def]
      rcases j with ⟨_ | _ | _, _⟩ <;> try omega
      all_goals dsimp [erratum2aOrder]; norm_num
    exact (exists_zero_lpPenalty_iff_exists_feasibleSchedule erratum2aInstance erratum2aCost
      erratum2aOrder (by norm_num [erratum2aInstance])
      (fun j ↦ by rcases j with ⟨_ | _ | _, _⟩ <;>
        [norm_num [erratum2aInstance]; norm_num [erratum2aInstance]; omega])
      (fun j ↦ by rcases j with ⟨_ | _ | _, _⟩ <;>
        [norm_num [erratum2aInstance]; norm_num [erratum2aInstance]; omega])
      zero_lt_one zero_lt_one hprec).mp ⟨sol₀, hsol₀, by simp [lpPenalty_def, sol₀]⟩
  · let sol₁ : SubproblemLPSolution 2 2 := { sol₀ with
      sMinus := fun j i ↦ match i with
        | .completion i' => if j.1 = 0 ∧ i'.1 = 0 then 16 else 0
        | .start _ => 0
    }
    refine ⟨sol₁, ?_⟩
    rw [isPrintedCompletionBoundaryLPFeasible_iff]
    refine ⟨fun _ _ h ↦ hsol₀.t_le_of_posOf_lt h, hsol₀.t_completion_le_deadline,
      hsol₀.releaseTime_le_t_start, hsol₀.sum_p_eq_energyReq,
      fun j r hact ↦ ?_, fun j r hact ↦ ?_, hsol₀.capacity_bound,
      fun _ _ h ↦ hsol₀.p_eq_zero_of_inactive h, hsol₀.t_ofPlannable_nonneg, hsol₀.t_jump_eq,
      hsol₀.p_nonneg,
      fun j i ↦ by
        rcases i with _ | i'
        · exact le_rfl
        · dsimp only [sol₁]; split_ifs <;> norm_num,
      fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · simp only [plannableOrder_erratum2a, posOf_def, Fin.le_iff_val_le_val] at hact
      rw [plannableOrder_erratum2a]
      rcases j with ⟨_ | _ | _, _⟩ <;> try omega
      all_goals
        rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals
          simp only [Nat.reduceAdd, erratum2aPlannableEquiv_mk_zero, erratum2aPlannableEquiv_mk_one,
            erratum2aPlannableEquiv_mk_two, erratum2aPlannableEquiv_mk_three,
            Event.ofPlannable_start, Event.ofPlannable_completion] at hact ⊢
          dsimp [erratum2aOrder] at hact
          norm_num [sol₁, sol₀, erratum2aInstance] at hact
        all_goals norm_num [sol₁, sol₀, erratum2aInstance]
    · simp only [plannableOrder_erratum2a, posOf_def, Fin.le_iff_val_le_val] at hact
      rw [plannableOrder_erratum2a]
      rcases j with ⟨_ | _ | _, _⟩ <;> try omega
      all_goals
        rcases r with ⟨_ | _ | _ | _, _⟩ <;> try omega
        all_goals
          simp only [Nat.reduceAdd, erratum2aPlannableEquiv_mk_zero, erratum2aPlannableEquiv_mk_one,
            erratum2aPlannableEquiv_mk_two, erratum2aPlannableEquiv_mk_three,
            Event.ofPlannable_start, Event.ofPlannable_completion] at hact ⊢
          dsimp [erratum2aOrder] at hact
          norm_num [sol₁, sol₀, erratum2aInstance] at hact
        all_goals norm_num [sol₁, sol₀, erratum2aInstance]
  · intro sol hsol
    rw [isPrintedCompletionBoundaryLPFeasible_iff] at hsol
    rcases hsol with ⟨_, hdead, hrel, henergy, hlow_bd, _, _, _, _, _, hp_nn, hsMinus_nn,
      hsPlus_nn, hsCap_nn⟩
    have hact1 : posOf erratum2aOrder (.start 0) ≤
        posOf erratum2aOrder (.ofPlannable (plannableOrder erratum2aOrder ⟨1, by omega⟩)) ∧
        posOf erratum2aOrder (.ofPlannable (plannableOrder erratum2aOrder ⟨1, by omega⟩)) ≤
          posOf erratum2aOrder (.completion 0) := by
      simp only [plannableOrder_erratum2a, posOf_def, Fin.le_iff_val_le_val,
        erratum2aPlannableEquiv_mk_one, Event.ofPlannable_completion]
      dsimp [erratum2aOrder]
      norm_num
    have hlb := hlow_bd 0 ⟨1, by omega⟩ hact1
    simp only [plannableOrder_erratum2a, Nat.reduceAdd, erratum2aPlannableEquiv_mk_one,
      erratum2aPlannableEquiv_mk_two, Event.ofPlannable_start, Event.ofPlannable_completion] at hlb
    have hc0 : sol.t (.completion 0) ≤ 1 := by simpa [erratum2aInstance] using hdead 0
    have hs1 : 3 ≤ sol.t (.start 1) := by simpa [erratum2aInstance] using hrel 1
    have hp_le : sol.p 0 (.completion 0) ≤ 9 := by
      have hle := Finset.single_le_sum (fun i _ ↦ hp_nn 0 i) (Finset.mem_univ (.completion 0))
      have he0 : (∑ i, sol.p 0 i) = 9 := by simpa [erratum2aInstance] using henergy 0
      linarith
    have hs7 : 7 ≤ sol.sMinus 0 (.completion 0) := by
      have hr0 : erratum2aInstance.lowerRate 0 = 8 := rfl
      rw [hr0] at hlb; linarith
    refine ⟨hs7, fun {LR LB} hLR hLB ↦ ?_⟩
    by_contra hnot
    have hzero : lpPenalty LR LB sol = 0 :=
      le_antisymm (not_lt.mp hnot) (lpPenalty_nonneg hLR.le hLB.le hsMinus_nn hsPlus_nn hsCap_nn)
    have hm0 := ((lpPenalty_eq_zero_iff hLR hLB hsMinus_nn hsPlus_nn hsCap_nn).mp hzero).2.1
      0 (.completion 0)
    linarith

end Papers.arxiv_2403_03039
