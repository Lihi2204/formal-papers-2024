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

public import PaperLib.Optimization.IntegerProgramming.RectanglePacking.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fleet Visit-Chain Structure and Discrete Queuing Constraints

Formalization of the discrete queuing constraints and fleet visit-chain structure for the
battery-electric bus (BEB) Position Allocation Problem (PAP) from Section 3.1 and Section 3.2
(initial/final visit mappings and queue partition) together with the corresponding Section 3.3
queuing equations of Alexander Brown, Greg Droge, and Jacob Gunther, "A Position Allocation
Approach to the Scheduling of Battery-Electric Bus Charging" (`arXiv:2405.11365v1`).

## Main declarations

- **1-based queue indices and idle/charger queue partition**: `queueIndex`, `queueIndex_pos`,
  `queueIndex_mem_Icc`, `queueIndex_injective`, `queueIndex_lt_iff`,
  `queueIndex_add_one_le_of_lt`, `abs_queueIndex_sub_ge_one_of_ne`, `IsIdleQueue`,
  `IsChargerQueue`, `isChargerQueue_iff_not_isIdleQueue`, `busIdleQueue`,
  `isIdleQueue_busIdleQueue`, `busIdleQueue_injective`.
- **Fleet visit-chain structure and chain invariants**: `FleetVisitStructure`,
  `FleetVisitStructure.numQueues`, `FleetVisitStructure.busVisits`,
  `FleetVisitStructure.nonFinalBusVisits`, `FleetVisitStructure.IsCoherentChain`,
  `FleetVisitStructure.IsCoherentChain.reaches_from_firstVisit`,
  `FleetVisitStructure.IsCoherentChain.same_bus_time_sep`,
  `FleetVisitStructure.IsCoherentChain.sum_nonFinalBusVisits_step`,
  `FleetVisitStructure.IsCoherentChain.forall_ge_of_firstVisit_and_step`.
- **Discrete queuing constraints, Eq. `(3a)` vs. Eq. `(10b)` analysis, and idle-queue theory**:
  `IsPrintedQueuingFeasible`, `IsDiscreteQueuingFeasible`,
  `IsDiscreteQueuingFeasible.time_chain`, `printed_eq3a_forces_reverse_order`,
  `discrete_eq10b_forces_prose_order`, `printed_eq3a_counterexample`,
  `isPrintedQueuingFeasible_iff_transpose_psi`,
  `exists_sigma_psi_isDiscreteQueuingFeasible_iff`,
  `exists_idle_queuing_schedule_of_isCoherentChain`, `not_exists_idle_queuing_of_lt_buses`,
  `twoBusFiveVisitFleet`, `twoBusFiveVisitFleet_isCoherentChain`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11365v1`):

- `\label{sec:problemformulation}`, `\label{tab:variables}`: 1-based queue
  indices `queueIndex`, idle/charger queue split `IsIdleQueue`, `IsChargerQueue`, `busIdleQueue`,
  and fleet visit-chain structure `FleetVisitStructure` with `IsCoherentChain`.
- `\label{sec:batt_dynamics}` (visit-chain mappings $\Upsilon$, $\Gamma^0$, $\Gamma^f$ and queue
  ordering): `busVisits`, `nonFinalBusVisits`, `IsCoherentChain.reaches_from_firstVisit`,
  `IsCoherentChain.same_bus_time_sep`, `IsCoherentChain.sum_nonFinalBusVisits_step`,
  `IsCoherentChain.forall_ge_of_firstVisit_and_step`.
- `\label{eq:packconstrs}` (`\label{subeq:space}`–`\label{subeq:vspace}`) and
  `\label{eq:dynconstrs}` (`\label{subeq:m_time}`–`\label{subeq:m_detach}`,
  `\label{subeq:m_valid_starts}`–`\label{subeq:m_valid_depart}`): `IsPrintedQueuingFeasible`,
  `IsDiscreteQueuingFeasible`,
  `IsDiscreteQueuingFeasible.time_chain`, `printed_eq3a_forces_reverse_order`,
  `discrete_eq10b_forces_prose_order`, `printed_eq3a_counterexample`,
  `isPrintedQueuingFeasible_iff_transpose_psi`,
  `exists_sigma_psi_isDiscreteQueuingFeasible_iff`,
  `exists_idle_queuing_schedule_of_isCoherentChain`, and `not_exists_idle_queuing_of_lt_buses`.

## Formalization Notes

- **Statement discrepancy between Eq. `(3a)` and Eq. `(10b)`**: Section 3.1 states in prose that
  $\psi_{ij} = 1$ places visit $j$
  in a queue with a strictly larger index than visit $i$ ($v_j > v_i$), and Section 3.3 Eq. `(10b)`
  writes $v_j - v_i - (\psi_{ij} - 1) n_Q \ge 1$. However, Section 3.1 Eq. `(3a)` prints the
  reversed difference $v_i - v_j - (\psi_{ij} - 1) n_Q \ge 1$, which forces $v_j + 1 \le v_i$
  whenever $\psi_{ij} = 1$. Both formulations are formalized side by side
  (`IsPrintedQueuingFeasible` and `IsDiscreteQueuingFeasible`), together with the concrete
  counterexample `printed_eq3a_counterexample` and the exact transpose equivalence
  `isPrintedQueuingFeasible_iff_transpose_psi`.
- **Implicit off-diagonal scope $i \ne j$**: As in the continuous PAP formulation, the pairwise
  ordering constraints `(10a)`–`(10e)` require $i \ne j$ (since no binary $(\sigma_{ii}, \psi_{ii})$
  satisfies `1 ≤ 2 * σ_ii + 2 * ψ_ii` with `2 * σ_ii ≤ 1` and `2 * ψ_ii ≤ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2405_11365

open Optimization PaperLib.Optimization

/-! ### 1. 1-based queue indices and idle/charger queue partition -/

section QueueIndices

/-- 1-based real queue coordinate `(q.val + 1 : ℝ)` representing the discrete queue index
`q ∈ {1, ..., nQ}` in `ℝ`. -/
def queueIndex {nQ : ℕ} (q : Fin nQ) : ℝ :=
  (q.val + 1 : ℝ)

lemma queueIndex_def {nQ : ℕ} (q : Fin nQ) :
    queueIndex q = (q.val + 1 : ℝ) := rfl

@[simp, grind =]
lemma queueIndex_apply {nQ : ℕ} (q : Fin nQ) :
    queueIndex q = (q.val + 1 : ℝ) := rfl

/-- Every 1-based queue index is strictly positive. -/
theorem queueIndex_pos {nQ : ℕ} (q : Fin nQ) : 0 < queueIndex q := by
  rw [queueIndex_apply]
  positivity

/-- Every 1-based queue index `queueIndex q` lies in the closed interval `[1, nQ]`. -/
theorem queueIndex_mem_Icc {nQ : ℕ} (q : Fin nQ) :
    queueIndex q ∈ Set.Icc (1 : ℝ) (nQ : ℝ) := by
  rw [queueIndex_apply, Set.mem_Icc]
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) q.val], ?_⟩
  exact_mod_cast q.isLt

/-- The 1-based queue coordinate map `queueIndex : Fin nQ → ℝ` is injective. -/
theorem queueIndex_injective {nQ : ℕ} : Function.Injective (queueIndex (nQ := nQ)) := by
  intro q₁ q₂ h
  rw [queueIndex_apply, queueIndex_apply] at h
  have hval : (q₁.val : ℝ) = (q₂.val : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hval)

/-- Strict monotonicity of 1-based queue indices: `queueIndex q₁ < queueIndex q₂ ↔ q₁ < q₂`. -/
theorem queueIndex_lt_iff {nQ : ℕ} {q₁ q₂ : Fin nQ} :
    queueIndex q₁ < queueIndex q₂ ↔ q₁ < q₂ := by
  rw [queueIndex_apply, queueIndex_apply, Fin.lt_def]
  constructor
  · intro h
    have hlt : (q₁.val : ℝ) < (q₂.val : ℝ) := by linarith
    exact_mod_cast hlt
  · intro h
    have hlt : (q₁.val : ℝ) < (q₂.val : ℝ) := by exact_mod_cast h
    linarith

/-- Strictly ordered queue indices are separated by at least `1`. -/
theorem queueIndex_add_one_le_of_lt {nQ : ℕ} {q₁ q₂ : Fin nQ} (h : q₁ < q₂) :
    queueIndex q₁ + 1 ≤ queueIndex q₂ := by
  rw [queueIndex_apply, queueIndex_apply]
  have hsucc : (q₁.val : ℝ) + 1 ≤ (q₂.val : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp h)
  linarith

/-- Distinct queue indices are separated by at least `1` in absolute value. -/
theorem abs_queueIndex_sub_ge_one_of_ne {nQ : ℕ} {q₁ q₂ : Fin nQ} (hne : q₁ ≠ q₂) :
    1 ≤ |queueIndex q₁ - queueIndex q₂| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := queueIndex_add_one_le_of_lt hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · have hle := queueIndex_add_one_le_of_lt hgt
    rw [abs_of_pos (by linarith)]
    linarith

/-- Predicate identifying the first `nB` queues of `Fin (nB + nC)` as zero-rate idle queues. -/
def IsIdleQueue {nB nC : ℕ} (q : Fin (nB + nC)) : Prop :=
  q.val < nB

lemma isIdleQueue_def {nB nC : ℕ} (q : Fin (nB + nC)) :
    IsIdleQueue q = (q.val < nB) := rfl

@[simp, grind =]
lemma isIdleQueue_iff {nB nC : ℕ} (q : Fin (nB + nC)) :
    IsIdleQueue q ↔ q.val < nB := Iff.rfl

/-- Predicate identifying the last `nC` queues of `Fin (nB + nC)` as physical charger queues. -/
def IsChargerQueue {nB nC : ℕ} (q : Fin (nB + nC)) : Prop :=
  nB ≤ q.val

lemma isChargerQueue_def {nB nC : ℕ} (q : Fin (nB + nC)) :
    IsChargerQueue q = (nB ≤ q.val) := rfl

@[simp, grind =]
lemma isChargerQueue_iff {nB nC : ℕ} (q : Fin (nB + nC)) :
    IsChargerQueue q ↔ nB ≤ q.val := Iff.rfl

/-- Every queue in `Fin (nB + nC)` is a charger queue if and only if it is not an idle queue. -/
theorem isChargerQueue_iff_not_isIdleQueue {nB nC : ℕ} (q : Fin (nB + nC)) :
    IsChargerQueue q ↔ ¬ IsIdleQueue q := by
  rw [isChargerQueue_iff, isIdleQueue_iff, not_lt]

/-- Dedicated idle queue assigned to bus `b : Fin nB` inside the combined queue index set
`Fin (nB + nC)`. -/
def busIdleQueue {nB nC : ℕ} (b : Fin nB) : Fin (nB + nC) :=
  ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_add_right nB nC)⟩

lemma busIdleQueue_def {nB nC : ℕ} (b : Fin nB) :
    busIdleQueue (nC := nC) b = ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_add_right nB nC)⟩ :=
  rfl

@[simp, grind =]
lemma val_busIdleQueue {nB nC : ℕ} (b : Fin nB) :
    (busIdleQueue (nC := nC) b).val = b.val := rfl

/-- The dedicated queue `busIdleQueue b` is always an idle queue. -/
theorem isIdleQueue_busIdleQueue {nB nC : ℕ} (b : Fin nB) :
    IsIdleQueue (busIdleQueue (nC := nC) b) := by
  rw [isIdleQueue_iff, val_busIdleQueue]
  exact b.isLt

/-- Distinct buses receive distinct dedicated idle queues. -/
theorem busIdleQueue_injective {nB nC : ℕ} :
    Function.Injective (busIdleQueue (nB := nB) (nC := nC)) := by
  intro b₁ b₂ h
  have hval : (busIdleQueue (nC := nC) b₁).val = (busIdleQueue (nC := nC) b₂).val :=
    congrArg Fin.val h
  rw [val_busIdleQueue, val_busIdleQueue] at hval
  exact Fin.ext hval

end QueueIndices

/-! ### 2. Fleet visit-chain structure and chain theorems -/

section FleetVisitChain

/-- Combinatorial and temporal fleet visit-chain structure for `nB` buses, `nC` physical chargers,
and `nV` scheduled station visits over a time horizon `horizon`, packaging the bus-assignment map
`busOf` ($\Gamma$), next-visit partial successor `nextVisit` ($\Upsilon$), first and final visit
maps `firstVisit` ($\Gamma^0$) and `finalVisit` ($\Gamma^f$), arrival times `arrivalTime` ($a_i$),
and departure deadlines `departDeadline` ($\tau_i$). -/
@[ext]
structure FleetVisitStructure (nB nC nV : ℕ) where
  /-- Bus index $\Gamma_i \in \mathbb{B}$ performing visit `i`. -/
  busOf : Fin nV → Fin nB
  /-- Next visit $\Upsilon_i \in \mathbb{V} \cup \{\varnothing\}$ of the same bus after visit `i`,
  or `none` when `i` is the final visit of its bus. -/
  nextVisit : Fin nV → Option (Fin nV)
  /-- First visit $\Gamma^0_b \in \mathbb{V}$ of bus `b`. -/
  firstVisit : Fin nB → Fin nV
  /-- Final visit $\Gamma^f_b \in \mathbb{V}$ of bus `b`. -/
  finalVisit : Fin nB → Fin nV
  /-- Station arrival time $a_i$ for visit `i`. -/
  arrivalTime : Fin nV → ℝ
  /-- Station departure deadline $\tau_i$ for visit `i`. -/
  departDeadline : Fin nV → ℝ
  /-- Time horizon $T$ of the planning period. -/
  horizon : ℝ

/-- Total number of discrete queues $n_Q = n_B + n_C$ (the `nB` idle queues plus the `nC` charger
queues). -/
abbrev FleetVisitStructure.numQueues {nB nC nV : ℕ} (_ : FleetVisitStructure nB nC nV) : ℕ :=
  nB + nC

/-- Finset of all station visits belonging to bus `b`. -/
def FleetVisitStructure.busVisits {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (b : Fin nB) : Finset (Fin nV) :=
  Finset.univ.filter (fun i ↦ F.busOf i = b)

lemma FleetVisitStructure.busVisits_def {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (b : Fin nB) :
    F.busVisits b = Finset.univ.filter (fun i ↦ F.busOf i = b) := rfl

@[simp, grind =]
lemma FleetVisitStructure.mem_busVisits_iff {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (b : Fin nB) (i : Fin nV) :
    i ∈ F.busVisits b ↔ F.busOf i = b := by
  rw [FleetVisitStructure.busVisits_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

/-- Finset of all non-final station visits belonging to bus `b` (those `i` with
`F.nextVisit i ≠ none`). -/
def FleetVisitStructure.nonFinalBusVisits {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (b : Fin nB) : Finset (Fin nV) :=
  Finset.univ.filter (fun i ↦ F.busOf i = b ∧ F.nextVisit i ≠ none)

lemma FleetVisitStructure.nonFinalBusVisits_def {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (b : Fin nB) :
    F.nonFinalBusVisits b = Finset.univ.filter (fun i ↦ F.busOf i = b ∧ F.nextVisit i ≠ none) :=
  rfl

@[simp, grind =]
lemma FleetVisitStructure.mem_nonFinalBusVisits_iff {nB nC nV : ℕ}
    (F : FleetVisitStructure nB nC nV) (b : Fin nB) (i : Fin nV) :
    i ∈ F.nonFinalBusVisits b ↔ F.busOf i = b ∧ F.nextVisit i ≠ none := by
  rw [FleetVisitStructure.nonFinalBusVisits_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

/-- Coherence predicate asserting that `F : FleetVisitStructure nB nC nV` partitions `Fin nV` into
acyclic, chronologically ordered per-bus visit chains running from `F.firstVisit b` to
`F.finalVisit b` within `[0, F.horizon]`. -/
def FleetVisitStructure.IsCoherentChain {nB nC nV : ℕ}
    (F : FleetVisitStructure nB nC nV) : Prop :=
  0 ≤ F.horizon ∧
  (∀ i : Fin nV, 0 ≤ F.arrivalTime i ∧ F.arrivalTime i ≤ F.departDeadline i ∧
    F.departDeadline i ≤ F.horizon) ∧
  (∀ b : Fin nB, F.busOf (F.firstVisit b) = b ∧ F.busOf (F.finalVisit b) = b) ∧
  (∀ i : Fin nV, F.nextVisit i = none ↔ i = F.finalVisit (F.busOf i)) ∧
  (∀ i j : Fin nV, F.nextVisit i = some j →
    F.busOf j = F.busOf i ∧ F.departDeadline i ≤ F.arrivalTime j ∧
    j ≠ F.firstVisit (F.busOf j)) ∧
  (∀ i₁ i₂ j : Fin nV, F.nextVisit i₁ = some j → F.nextVisit i₂ = some j → i₁ = i₂) ∧
  (∀ j : Fin nV, j = F.firstVisit (F.busOf j) ∨ ∃ i : Fin nV, F.nextVisit i = some j) ∧
  (∃ rank : Fin nV → ℕ, ∀ i j : Fin nV, F.nextVisit i = some j → rank i < rank j)

lemma FleetVisitStructure.isCoherentChain_def {nB nC nV : ℕ}
    (F : FleetVisitStructure nB nC nV) :
    F.IsCoherentChain =
      (0 ≤ F.horizon ∧
        (∀ i : Fin nV, 0 ≤ F.arrivalTime i ∧ F.arrivalTime i ≤ F.departDeadline i ∧
          F.departDeadline i ≤ F.horizon) ∧
        (∀ b : Fin nB, F.busOf (F.firstVisit b) = b ∧ F.busOf (F.finalVisit b) = b) ∧
        (∀ i : Fin nV, F.nextVisit i = none ↔ i = F.finalVisit (F.busOf i)) ∧
        (∀ i j : Fin nV, F.nextVisit i = some j →
          F.busOf j = F.busOf i ∧ F.departDeadline i ≤ F.arrivalTime j ∧
          j ≠ F.firstVisit (F.busOf j)) ∧
        (∀ i₁ i₂ j : Fin nV, F.nextVisit i₁ = some j → F.nextVisit i₂ = some j → i₁ = i₂) ∧
        (∀ j : Fin nV, j = F.firstVisit (F.busOf j) ∨ ∃ i : Fin nV, F.nextVisit i = some j) ∧
        (∃ rank : Fin nV → ℕ, ∀ i j : Fin nV, F.nextVisit i = some j → rank i < rank j)) := rfl

@[simp, grind =]
lemma FleetVisitStructure.isCoherentChain_iff {nB nC nV : ℕ}
    (F : FleetVisitStructure nB nC nV) :
    F.IsCoherentChain ↔
      0 ≤ F.horizon ∧
      (∀ i : Fin nV, 0 ≤ F.arrivalTime i ∧ F.arrivalTime i ≤ F.departDeadline i ∧
        F.departDeadline i ≤ F.horizon) ∧
      (∀ b : Fin nB, F.busOf (F.firstVisit b) = b ∧ F.busOf (F.finalVisit b) = b) ∧
      (∀ i : Fin nV, F.nextVisit i = none ↔ i = F.finalVisit (F.busOf i)) ∧
      (∀ i j : Fin nV, F.nextVisit i = some j →
        F.busOf j = F.busOf i ∧ F.departDeadline i ≤ F.arrivalTime j ∧
        j ≠ F.firstVisit (F.busOf j)) ∧
      (∀ i₁ i₂ j : Fin nV, F.nextVisit i₁ = some j → F.nextVisit i₂ = some j → i₁ = i₂) ∧
      (∀ j : Fin nV, j = F.firstVisit (F.busOf j) ∨ ∃ i : Fin nV, F.nextVisit i = some j) ∧
      (∃ rank : Fin nV → ℕ, ∀ i j : Fin nV, F.nextVisit i = some j → rank i < rank j) :=
  Iff.rfl

/-- Iterated `k`-step partial successor along `F.nextVisit`, returning `none` if the chain
terminates before `k` steps. -/
def FleetVisitStructure.nextVisitIter {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV) :
    ℕ → Fin nV → Option (Fin nV)
  | 0, i => some i
  | k + 1, i => (F.nextVisitIter k i).bind F.nextVisit

@[simp]
lemma FleetVisitStructure.nextVisitIter_zero {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (i : Fin nV) : F.nextVisitIter 0 i = some i := rfl

@[simp]
lemma FleetVisitStructure.nextVisitIter_succ {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (k : ℕ) (i : Fin nV) :
    F.nextVisitIter (k + 1) i = (F.nextVisitIter k i).bind F.nextVisit := rfl

/-- Composing iterated partial successors adds step counts. -/
private lemma FleetVisitStructure.nextVisitIter_add {nB nC nV : ℕ}
    (F : FleetVisitStructure nB nC nV) (k m : ℕ) (i : Fin nV) :
    F.nextVisitIter (k + m) i = (F.nextVisitIter k i).bind (F.nextVisitIter m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, nextVisitIter_zero]
    cases F.nextVisitIter k i <;> rfl
  | succ m ih =>
    rw [← Nat.add_assoc, nextVisitIter_succ, ih]
    cases F.nextVisitIter k i with
    | none => rfl
    | some v => rfl

/-- If `j` is reached from `i` in `k + 1` steps along a coherent chain, then `F.departDeadline i ≤
F.arrivalTime j`. -/
private lemma
    FleetVisitStructure.IsCoherentChain.departDeadline_le_arrivalTime_of_nextVisitIter_succ
    {nB nC nV : ℕ} {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain) :
    ∀ k : ℕ, ∀ i j : Fin nV, F.nextVisitIter (k + 1) i = some j →
      F.departDeadline i ≤ F.arrivalTime j
  | 0, i, j, h => by
    simp only [nextVisitIter_succ, nextVisitIter_zero, Option.bind_some] at h
    exact (hF.2.2.2.2.1 i j h).2.1
  | k + 1, i, j, h => by
    rw [nextVisitIter_succ] at h
    cases hmid : F.nextVisitIter (k + 1) i with
    | none =>
      rw [hmid, Option.bind_none] at h
      exact absurd h (by simp)
    | some m =>
      rw [hmid, Option.bind_some] at h
      have h1 := departDeadline_le_arrivalTime_of_nextVisitIter_succ hF k i m hmid
      have h2 := (hF.2.1 m).2.1
      have h3 := (hF.2.2.2.2.1 m j h).2.1
      linarith

/-- Reachability from the bus's first visit: under `F.IsCoherentChain`, every visit `j` is reached
from `F.firstVisit (F.busOf j)` by a finite number of iterations of `F.nextVisit`. -/
theorem FleetVisitStructure.IsCoherentChain.reaches_from_firstVisit {nB nC nV : ℕ}
    {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain) (j : Fin nV) :
    ∃ k : ℕ, F.nextVisitIter k (F.firstVisit (F.busOf j)) = some j := by
  obtain ⟨rank, hrank⟩ := hF.2.2.2.2.2.2.2
  have hstrong : ∀ r : ℕ, ∀ v : Fin nV, rank v = r →
      ∃ k : ℕ, F.nextVisitIter k (F.firstVisit (F.busOf v)) = some v := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hv
      rcases hF.2.2.2.2.2.2.1 v with heq | ⟨u, hu⟩
      · exact ⟨0, by rw [nextVisitIter_zero, ← heq]⟩
      · have hlt : rank u < r := hv ▸ hrank u v hu
        obtain ⟨k, hk⟩ := ih (rank u) hlt u rfl
        have hbus : F.busOf v = F.busOf u := (hF.2.2.2.2.1 u v hu).1
        refine ⟨k + 1, ?_⟩
        rw [hbus, nextVisitIter_succ, hk, Option.bind_some, hu]
  exact hstrong (rank j) j rfl

/-- Same-bus temporal separation: under `F.IsCoherentChain`, any two distinct visits `i ≠ j` of the
same bus (`F.busOf i = F.busOf j`) have non-overlapping layover windows: either
`F.departDeadline i ≤ F.arrivalTime j` or `F.departDeadline j ≤ F.arrivalTime i`. -/
theorem FleetVisitStructure.IsCoherentChain.same_bus_time_sep {nB nC nV : ℕ}
    {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain) {i j : Fin nV}
    (hij : i ≠ j) (hbus : F.busOf i = F.busOf j) :
    F.departDeadline i ≤ F.arrivalTime j ∨ F.departDeadline j ≤ F.arrivalTime i := by
  obtain ⟨ki, hki⟩ := hF.reaches_from_firstVisit i
  obtain ⟨kj, hkj⟩ := hF.reaches_from_firstVisit j
  rw [← hbus] at hkj
  rcases lt_trichotomy ki kj with hlt | heq | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show ki + m + 1 = ki + (m + 1) by omega, F.nextVisitIter_add, hki,
      Option.bind_some] at hkj
    exact Or.inl (hF.departDeadline_le_arrivalTime_of_nextVisitIter_succ m i j hkj)
  · rw [heq] at hki
    have : some i = some j := hki.symm.trans hkj
    exact absurd (Option.some.inj this) hij
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [show kj + m + 1 = kj + (m + 1) by omega, F.nextVisitIter_add, hkj,
      Option.bind_some] at hki
    exact Or.inr (hF.departDeadline_le_arrivalTime_of_nextVisitIter_succ m j i hki)

/-- Under `F.IsCoherentChain`, the non-final visits of bus `b` equal `(F.busVisits b).erase
(F.finalVisit b)`. -/
lemma FleetVisitStructure.IsCoherentChain.nonFinalBusVisits_eq_erase_finalVisit {nB nC nV : ℕ}
    {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain) (b : Fin nB) :
    F.nonFinalBusVisits b = (F.busVisits b).erase (F.finalVisit b) := by
  ext i
  simp only [FleetVisitStructure.mem_nonFinalBusVisits_iff, Finset.mem_erase,
    FleetVisitStructure.mem_busVisits_iff]
  constructor
  · rintro ⟨hbus, hne⟩
    refine ⟨?_, hbus⟩
    intro heq
    apply hne
    rw [hF.2.2.2.1 i, hbus]
    exact heq
  · rintro ⟨hne, hbus⟩
    refine ⟨hbus, ?_⟩
    intro hnone
    apply hne
    have := (hF.2.2.2.1 i).mp hnone
    rwa [hbus] at this

/-- Telescoping conservation identity along a coherent bus visit chain: for any bus `b`, state
function `eta : Fin nV → ℝ`, and step increment `stepDelta : Fin nV → ℝ` satisfying
`eta j - eta i = stepDelta i` whenever `F.nextVisit i = some j`, the sum of `stepDelta i` over all
non-final visits of bus `b` equals `eta (F.finalVisit b) - eta (F.firstVisit b)`. -/
theorem FleetVisitStructure.IsCoherentChain.sum_nonFinalBusVisits_step {nB nC nV : ℕ}
    {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain) (b : Fin nB)
    (eta stepDelta : Fin nV → ℝ)
    (hstep : ∀ i j : Fin nV, F.nextVisit i = some j → eta j - eta i = stepDelta i) :
    ∑ i ∈ F.nonFinalBusVisits b, stepDelta i =
      eta (F.finalVisit b) - eta (F.firstVisit b) := by
  let succ : Fin nV → Fin nV := fun i ↦ (F.nextVisit i).getD i
  have hsucc_eq : ∀ i ∈ F.nonFinalBusVisits b, F.nextVisit i = some (succ i) := by
    intro i hi
    have hne : F.nextVisit i ≠ none := (F.mem_nonFinalBusVisits_iff b i).mp hi |>.2
    cases h : F.nextVisit i with
    | none => exact absurd h hne
    | some j => simp [succ, h]
  have hsum_split :
      ∑ i ∈ F.nonFinalBusVisits b, stepDelta i =
        (∑ i ∈ F.nonFinalBusVisits b, eta (succ i)) - ∑ i ∈ F.nonFinalBusVisits b, eta i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (hstep i (succ i) (hsucc_eq i hi)).symm
  have hsum_succ :
      ∑ i ∈ F.nonFinalBusVisits b, eta (succ i) =
        ∑ j ∈ (F.busVisits b).erase (F.firstVisit b), eta j := by
    refine Finset.sum_nbij succ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      have hbus_i : F.busOf i = b := (F.mem_nonFinalBusVisits_iff b i).mp hi |>.1
      have hnext := hsucc_eq i hi
      obtain ⟨hbus_j, _, hj_ne⟩ := hF.2.2.2.2.1 i (succ i) hnext
      rw [Finset.mem_erase, F.mem_busVisits_iff]
      refine ⟨?_, hbus_j.trans hbus_i⟩
      rwa [hbus_j, hbus_i] at hj_ne
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := hsucc_eq i₁ hi₁
      have h2 := hsucc_eq i₂ hi₂
      rw [heq] at h1
      exact hF.2.2.2.2.2.1 i₁ i₂ (succ i₂) h1 h2
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_erase, F.mem_busVisits_iff] at hj
      rcases hj with ⟨hj_ne, hbus_j⟩
      rcases hF.2.2.2.2.2.2.1 j with heq | ⟨i, hi⟩
      · rw [hbus_j] at heq
        exact absurd heq hj_ne
      · have hbus_i : F.busOf i = b :=
          ((hF.2.2.2.2.1 i j hi).1).symm.trans hbus_j
        have hi_mem : i ∈ F.nonFinalBusVisits b := by
          rw [F.mem_nonFinalBusVisits_iff]
          exact ⟨hbus_i, by simp [hi]⟩
        refine ⟨i, hi_mem, ?_⟩
        simp [succ, hi]
  have hfirst_mem : F.firstVisit b ∈ F.busVisits b := by
    rw [F.mem_busVisits_iff]
    exact (hF.2.2.1 b).1
  have hfinal_mem : F.finalVisit b ∈ F.busVisits b := by
    rw [F.mem_busVisits_iff]
    exact (hF.2.2.1 b).2
  have hfirst_sum :
      eta (F.firstVisit b) + ∑ j ∈ (F.busVisits b).erase (F.firstVisit b), eta j =
        ∑ j ∈ F.busVisits b, eta j :=
    Finset.add_sum_erase (F.busVisits b) eta hfirst_mem
  have hfinal_sum :
      eta (F.finalVisit b) + ∑ i ∈ (F.busVisits b).erase (F.finalVisit b), eta i =
        ∑ i ∈ F.busVisits b, eta i :=
    Finset.add_sum_erase (F.busVisits b) eta hfinal_mem
  rw [hsum_split, hsum_succ, hF.nonFinalBusVisits_eq_erase_finalVisit b]
  linarith

/-- One-step lower-bound propagation along a coherent visit chain: if `eta (F.firstVisit b) ≥ bound`
and every transition `F.nextVisit i = some j` on bus `b` guarantees `eta j ≥ bound`, then every
visit `i` of bus `b` satisfies `eta i ≥ bound`. -/
theorem FleetVisitStructure.IsCoherentChain.forall_ge_of_firstVisit_and_step {nB nC nV : ℕ}
    {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain) (b : Fin nB)
    (eta : Fin nV → ℝ) (bound : ℝ)
    (hfirst : bound ≤ eta (F.firstVisit b))
    (hstep : ∀ i j : Fin nV, F.busOf i = b → F.nextVisit i = some j → bound ≤ eta j) :
    ∀ i : Fin nV, F.busOf i = b → bound ≤ eta i := by
  intro j hbus_j
  rcases hF.2.2.2.2.2.2.1 j with heq | ⟨i, hi⟩
  · rw [heq, hbus_j]
    exact hfirst
  · have hbus_i : F.busOf i = b := ((hF.2.2.2.2.1 i j hi).1).symm.trans hbus_j
    exact hstep i j hbus_i hi

end FleetVisitChain

/-! ### 3. Discrete queuing constraints, Eq. `(3a)` vs. Eq. `(10b)`, and idle-queue theory -/

section DiscreteQueuing

/-- Printed Section 3.1 discrete queuing constraints using literal Eq. `(3a)`
(`\label{subeq:space}`: `1 ≤ v i - v j - (ψ i j - 1) * (F.numQueues : ℝ)`), together with the
temporal Big-$M$ and disjunctive ordering constraints, `s i + u i = d i`,
`F.arrivalTime i ≤ u i ≤ F.horizon - s i`, `d i ≤ F.departDeadline i`, `0 ≤ s i`, discrete queue
assignment `v i = queueIndex q`, and binary indicators `σ, ψ`. -/
def IsPrintedQueuingFeasible {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (u d s v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) : Prop :=
  (∀ i j : Fin nV, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
  (∀ i j : Fin nV, i ≠ j →
    0 ≤ u j - u i - s i - (σ i j - 1) * F.horizon ∧
    1 ≤ v i - v j - (ψ i j - 1) * (F.numQueues : ℝ) ∧
    1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
    σ i j + σ j i ≤ 1 ∧
    ψ i j + ψ j i ≤ 1) ∧
  (∀ i : Fin nV,
    s i + u i = d i ∧
    F.arrivalTime i ≤ u i ∧
    u i ≤ F.horizon - s i ∧
    d i ≤ F.departDeadline i ∧
    0 ≤ s i ∧
    ∃ q : Fin (nB + nC), v i = queueIndex q)

lemma isPrintedQueuingFeasible_def {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (u d s v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsPrintedQueuingFeasible F u d s v σ ψ =
      ((∀ i j : Fin nV, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
        (∀ i j : Fin nV, i ≠ j →
          0 ≤ u j - u i - s i - (σ i j - 1) * F.horizon ∧
          1 ≤ v i - v j - (ψ i j - 1) * (F.numQueues : ℝ) ∧
          1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
          σ i j + σ j i ≤ 1 ∧
          ψ i j + ψ j i ≤ 1) ∧
        (∀ i : Fin nV,
          s i + u i = d i ∧
          F.arrivalTime i ≤ u i ∧
          u i ≤ F.horizon - s i ∧
          d i ≤ F.departDeadline i ∧
          0 ≤ s i ∧
          ∃ q : Fin (nB + nC), v i = queueIndex q)) := rfl

@[simp, grind =]
lemma isPrintedQueuingFeasible_iff {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (u d s v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsPrintedQueuingFeasible F u d s v σ ψ ↔
      (∀ i j : Fin nV, IsBinary (σ i j) ∧ IsBinary (ψ i j)) ∧
      (∀ i j : Fin nV, i ≠ j →
        0 ≤ u j - u i - s i - (σ i j - 1) * F.horizon ∧
        1 ≤ v i - v j - (ψ i j - 1) * (F.numQueues : ℝ) ∧
        1 ≤ σ i j + σ j i + ψ i j + ψ j i ∧
        σ i j + σ j i ≤ 1 ∧
        ψ i j + ψ j i ≤ 1) ∧
      (∀ i : Fin nV,
        s i + u i = d i ∧
        F.arrivalTime i ≤ u i ∧
        u i ≤ F.horizon - s i ∧
        d i ≤ F.departDeadline i ∧
        0 ≤ s i ∧
        ∃ q : Fin (nB + nC), v i = queueIndex q) := Iff.rfl

/-- Section 3.3 discrete queuing constraints using Eq. `(10b)` (`\label{subeq:m_space}`:
`1 ≤ v j - v i - (ψ i j - 1) * (F.numQueues : ℝ)` via `Optimization.IsUnitStripPackingBigM`),
together with `s i + u i = d i`, `F.arrivalTime i ≤ u i ≤ F.horizon - s i`,
`d i ≤ F.departDeadline i`, `0 ≤ s i`, and discrete queue assignment `v i = queueIndex q`. -/
def IsDiscreteQueuingFeasible {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (u d s v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) : Prop :=
  IsUnitStripPackingBigM F.horizon F.numQueues s u v σ ψ ∧
  (∀ i : Fin nV,
    s i + u i = d i ∧
    F.arrivalTime i ≤ u i ∧
    u i ≤ F.horizon - s i ∧
    d i ≤ F.departDeadline i ∧
    0 ≤ s i ∧
    ∃ q : Fin (nB + nC), v i = queueIndex q)

lemma isDiscreteQueuingFeasible_def {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (u d s v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsDiscreteQueuingFeasible F u d s v σ ψ =
      (IsUnitStripPackingBigM F.horizon F.numQueues s u v σ ψ ∧
        ∀ i : Fin nV,
          s i + u i = d i ∧
          F.arrivalTime i ≤ u i ∧
          u i ≤ F.horizon - s i ∧
          d i ≤ F.departDeadline i ∧
          0 ≤ s i ∧
          ∃ q : Fin (nB + nC), v i = queueIndex q) := rfl

@[simp, grind =]
lemma isDiscreteQueuingFeasible_iff {nB nC nV : ℕ} (F : FleetVisitStructure nB nC nV)
    (u d s v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsDiscreteQueuingFeasible F u d s v σ ψ ↔
      IsUnitStripPackingBigM F.horizon F.numQueues s u v σ ψ ∧
      (∀ i : Fin nV,
        s i + u i = d i ∧
        F.arrivalTime i ≤ u i ∧
        u i ≤ F.horizon - s i ∧
        d i ≤ F.departDeadline i ∧
        0 ≤ s i ∧
        ∃ q : Fin (nB + nC), v i = queueIndex q) := Iff.rfl

/-- Temporal ordering chain for any feasible discrete queuing schedule:
`F.arrivalTime i ≤ u i ≤ d i ≤ F.departDeadline i` for every visit `i`. -/
theorem IsDiscreteQueuingFeasible.time_chain {nB nC nV : ℕ} {F : FleetVisitStructure nB nC nV}
    {u d s v : Fin nV → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsDiscreteQueuingFeasible F u d s v σ ψ) (i : Fin nV) :
    F.arrivalTime i ≤ u i ∧ u i ≤ d i ∧ d i ≤ F.departDeadline i := by
  obtain ⟨hdet, ha, _, hd, hs, _⟩ := (isDiscreteQueuingFeasible_iff F u d s v σ ψ).mp h |>.2 i
  exact ⟨ha, by linarith, hd⟩

/-- Literal Eq. `(3a)` reverses the prose spatial convention: under `IsPrintedQueuingFeasible`,
`i ≠ j` and `ψ i j = 1` force `v j + 1 ≤ v i` (hence `v j < v i`). -/
theorem printed_eq3a_forces_reverse_order {nB nC nV : ℕ} {F : FleetVisitStructure nB nC nV}
    {u d s v : Fin nV → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsPrintedQueuingFeasible F u d s v σ ψ) {i j : Fin nV} (hij : i ≠ j)
    (hψ : ψ i j = 1) :
    v j + 1 ≤ v i := by
  have hv := ((isPrintedQueuingFeasible_iff F u d s v σ ψ).mp h).2.1 i j hij |>.2.1
  rw [hψ] at hv
  linarith

/-- Section 3.3 Eq. `(10b)` matches the prose spatial convention: under `IsDiscreteQueuingFeasible`,
`i ≠ j` and `ψ i j = 1` force `v i + 1 ≤ v j` (hence `v i < v j`). -/
theorem discrete_eq10b_forces_prose_order {nB nC nV : ℕ} {F : FleetVisitStructure nB nC nV}
    {u d s v : Fin nV → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsDiscreteQueuingFeasible F u d s v σ ψ) {i j : Fin nV} (hij : i ≠ j)
    (hψ : ψ i j = 1) :
    v i + 1 ≤ v j := by
  have hpack := ((isDiscreteQueuingFeasible_iff F u d s v σ ψ).mp h).1
  have hv :=
    ((isUnitStripPackingBigM_iff F.horizon F.numQueues s u v σ ψ).mp hpack).2 i j hij |>.2.1
  rw [hψ] at hv
  linarith

/-- Concrete counterexample separating Section 3.3 Eq. `(10b)` from printed Section 3.1 Eq. `(3a)`
on a coherent `FleetVisitStructure 1 1 2`: with `v 0 = 1 < 2 = v 1` and `ψ 0 1 = 1`, the schedule
satisfies `IsDiscreteQueuingFeasible` but violates `IsPrintedQueuingFeasible`. -/
theorem printed_eq3a_counterexample :
    ∃ (F : FleetVisitStructure 1 1 2) (u d s v : Fin 2 → ℝ) (σ ψ : Fin 2 → Fin 2 → ℝ),
      F.IsCoherentChain ∧
      v 0 = 1 ∧ v 1 = 2 ∧ ψ 0 1 = 1 ∧
      IsDiscreteQueuingFeasible F u d s v σ ψ ∧
      ¬ IsPrintedQueuingFeasible F u d s v σ ψ := by
  let F : FleetVisitStructure 1 1 2 := {
    busOf := fun _ ↦ 0
    nextVisit := fun i ↦ if i = 0 then some 1 else none
    firstVisit := fun _ ↦ 0
    finalVisit := fun _ ↦ 1
    arrivalTime := fun i ↦ if i = 0 then 0 else 2
    departDeadline := fun i ↦ if i = 0 then 2 else 4
    horizon := 4
  }
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let σ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let ψ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨F, u, d, s, v, σ, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FleetVisitStructure.isCoherentChain_iff]
    refine ⟨by norm_num [F], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [F]
    · intro b
      fin_cases b
      simp [F]
    · intro i
      fin_cases i <;> simp [F]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢
    · intro i₁ i₂ j h1 h2
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp [F] at h1 h2 ⊢
    · intro j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by simp [F]⟩
    · refine ⟨fun i ↦ i.val, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢
  · norm_num [v]
  · norm_num [v]
  · norm_num [ψ]
  · rw [isDiscreteQueuingFeasible_iff, isUnitStripPackingBigM_iff]
    refine ⟨⟨fun i j ↦ ⟨isBinary_zero, isBinary_ite (i = 0 ∧ j = 1)⟩, fun i j hij ↦ ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | norm_num [F, u, s, v, σ, ψ]
    · intro i
      fin_cases i
      · refine ⟨by norm_num [s, u, d], by norm_num [F, u], by norm_num [F, u, s],
          by norm_num [F, d], by norm_num [s], ⟨0, by norm_num [v, queueIndex_apply]⟩⟩
      · refine ⟨by norm_num [s, u, d], by norm_num [F, u], by norm_num [F, u, s],
          by norm_num [F, d], by norm_num [s], ⟨1, by norm_num [v, queueIndex_apply]⟩⟩
  · intro hprint
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hle := printed_eq3a_forces_reverse_order hprint h01 (by norm_num [ψ])
    norm_num [v] at hle

/-- Exact transpose equivalence between printed Eq. `(3a)` and Section 3.3 Eq. `(10b)`:
`IsPrintedQueuingFeasible F u d s v σ ψ` holds if and only if
`IsDiscreteQueuingFeasible F u d s v σ (fun i j ↦ ψ j i)`. -/
theorem isPrintedQueuingFeasible_iff_transpose_psi {nB nC nV : ℕ}
    (F : FleetVisitStructure nB nC nV) (u d s v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsPrintedQueuingFeasible F u d s v σ ψ ↔
      IsDiscreteQueuingFeasible F u d s v σ (fun i j ↦ ψ j i) := by
  rw [isPrintedQueuingFeasible_iff, isDiscreteQueuingFeasible_iff, isUnitStripPackingBigM_iff]
  constructor
  · rintro ⟨hbin, hpair, hvisit⟩
    refine ⟨⟨fun i j ↦ ⟨(hbin i j).1, (hbin j i).2⟩, fun i j hij ↦ ?_⟩, hvisit⟩
    obtain ⟨hu, _, hsum, hσ, hψ⟩ := hpair i j hij
    have hv_ji := (hpair j i hij.symm).2.1
    exact ⟨hu, hv_ji, by linarith, hσ, by linarith⟩
  · rintro ⟨⟨hbin, hpair⟩, hvisit⟩
    refine ⟨fun i j ↦ ⟨(hbin i j).1, (hbin j i).2⟩, fun i j hij ↦ ?_, hvisit⟩
    obtain ⟨hu, _, hsum, hσ, hψ⟩ := hpair i j hij
    have hv_ji := (hpair j i hij.symm).2.1
    exact ⟨hu, hv_ji, by linarith, hσ, by linarith⟩

/-- Exact same-queue non-overlap characterization for discrete queuing schedules: on any coherent
fleet visit chain `F`, a tuple `(u, d, s, v)` extends to binary ordering indicators `(σ, ψ)`
satisfying `IsDiscreteQueuingFeasible F u d s v σ ψ` if and only if every visit satisfies the
per-visit bounds and discrete queue assignment, and any two distinct visits assigned to the same
queue are temporally separated (`d i ≤ u j ∨ d j ≤ u i`). -/
theorem exists_sigma_psi_isDiscreteQueuingFeasible_iff {nB nC nV : ℕ}
    {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain) (u d s v : Fin nV → ℝ) :
    (∃ σ ψ : Fin nV → Fin nV → ℝ, IsDiscreteQueuingFeasible F u d s v σ ψ) ↔
      (∀ i : Fin nV,
        s i + u i = d i ∧
        F.arrivalTime i ≤ u i ∧
        u i ≤ F.horizon - s i ∧
        d i ≤ F.departDeadline i ∧
        0 ≤ s i ∧
        ∃ q : Fin (nB + nC), v i = queueIndex q) ∧
      (∀ i j : Fin nV, i ≠ j → v i = v j → d i ≤ u j ∨ d j ≤ u i) := by
  constructor
  · rintro ⟨σ, ψ, h⟩
    obtain ⟨hpack, hvisit⟩ := (isDiscreteQueuingFeasible_iff F u d s v σ ψ).mp h
    refine ⟨hvisit, fun i j hij hv ↦ ?_⟩
    have hsep := hpack.time_sep_of_eq_strip hij hv
    have hdi := (hvisit i).1
    have hdj := (hvisit j).1
    rcases hsep with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨hvisit, hsep⟩
    have hdom : ∀ i : Fin nV,
        0 ≤ s i ∧ 0 ≤ u i ∧ u i + s i ≤ F.horizon ∧
          ∃ q : Fin F.numQueues, v i = (q.val + 1 : ℝ) := by
      intro i
      obtain ⟨_, ha, huT, _, hs, q, hq⟩ := hvisit i
      have ha0 : 0 ≤ F.arrivalTime i := (hF.2.1 i).1
      exact ⟨hs, le_trans ha0 ha, by linarith, ⟨q, by simpa only [queueIndex_apply] using hq⟩⟩
    have hsep' : ∀ i j : Fin nV, i ≠ j → v i = v j → u i + s i ≤ u j ∨ u j + s j ≤ u i := by
      intro i j hij hv
      have hdi := (hvisit i).1
      have hdj := (hvisit j).1
      rcases hsep i j hij hv with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    obtain ⟨σ, ψ, hpack⟩ :=
      (exists_isUnitStripPackingBigM_iff_same_strip_sep hdom).mpr hsep'
    exact ⟨σ, ψ, (isDiscreteQueuingFeasible_iff F u d s v σ ψ).mpr ⟨hpack, hvisit⟩⟩

/-- Dedicated idle-queue feasibility theorem: on any coherent fleet visit chain `F` and for any
valid per-visit dwell choices `(u, d, s)` inside `[a_i, τ_i]`, assigning every visit `i` to its
bus's dedicated idle queue `v i = queueIndex (busIdleQueue (F.busOf i))` admits binary indicators
`(σ, ψ)` satisfying `IsDiscreteQueuingFeasible`, even when all `nB` buses overlap simultaneously at
the station. -/
theorem exists_idle_queuing_schedule_of_isCoherentChain {nB nC nV : ℕ}
    {F : FleetVisitStructure nB nC nV} (hF : F.IsCoherentChain)
    {u d s : Fin nV → ℝ}
    (hdwell : ∀ i : Fin nV,
      s i + u i = d i ∧ F.arrivalTime i ≤ u i ∧ d i ≤ F.departDeadline i ∧ 0 ≤ s i) :
    let v : Fin nV → ℝ := fun i ↦ queueIndex (busIdleQueue (nC := nC) (F.busOf i))
    ∃ σ ψ : Fin nV → Fin nV → ℝ, IsDiscreteQueuingFeasible F u d s v σ ψ := by
  intro v
  rw [exists_sigma_psi_isDiscreteQueuingFeasible_iff hF]
  refine ⟨fun i ↦ ?_, fun i j hij hv ↦ ?_⟩
  · obtain ⟨hdet, ha, hd, hs⟩ := hdwell i
    have hτT : F.departDeadline i ≤ F.horizon := (hF.2.1 i).2.2
    exact ⟨hdet, ha, by linarith, hd, hs, ⟨busIdleQueue (nC := nC) (F.busOf i), rfl⟩⟩
  · have hbus : F.busOf i = F.busOf j :=
      busIdleQueue_injective (queueIndex_injective hv)
    rcases hF.same_bus_time_sep hij hbus with h1 | h2
    · exact Or.inl (le_trans (hdwell i).2.2.1 (le_trans h1 (hdwell j).2.1))
    · exact Or.inr (le_trans (hdwell j).2.2.1 (le_trans h2 (hdwell i).2.1))

/-- Sharpness of allocating `nB` idle queues: if `nQ < nB` queues are available and `nB` visits all
occupy the simultaneous positive-duration interval `[0, 1)`, then no queue assignment
`v i ∈ {1, ..., nQ}` and binary matrices `(σ, ψ)` can satisfy `IsUnitStripPackingBigM`. -/
theorem not_exists_idle_queuing_of_lt_buses {nB nQ : ℕ} (h : nQ < nB) (T : ℝ) :
    ¬ ∃ (v : Fin nB → ℝ) (σ ψ : Fin nB → Fin nB → ℝ),
      (∀ i : Fin nB, ∃ q : Fin nQ, v i = queueIndex q) ∧
      IsUnitStripPackingBigM T nQ (fun _ ↦ 1) (fun _ ↦ 0) v σ ψ := by
  rintro ⟨v, σ, ψ, hq, hpack⟩
  choose qf hqf using hq
  have hcard : Fintype.card (Fin nQ) < Fintype.card (Fin nB) := by
    simpa only [Fintype.card_fin] using h
  obtain ⟨i, j, hij, hqeq⟩ := Fintype.exists_ne_map_eq_of_card_lt qf hcard
  have hv : v i = v j := by rw [hqf i, hqf j, hqeq]
  have hsep := hpack.time_sep_of_eq_strip hij hv
  rcases hsep with h1 | h2 <;> linarith

/-! ### 4. Concrete multi-bus, multi-visit benchmark fleet -/

/-- Concrete two-bus, two-charger, five-visit fleet benchmark over horizon `T = 12`:
bus `0` executes visits `0 → 2 → 4` (`[0, 2]`, `[4, 6]`, `[9, 12]`) and bus `1` executes visits
`1 → 3` (`[1, 3]`, `[5, 8]`), exhibiting overlapping inter-bus layovers (`[1, 2]` and `[5, 6]`). -/
def twoBusFiveVisitFleet : FleetVisitStructure 2 2 5 where
  busOf := fun i ↦ if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then 0 else 1
  nextVisit := fun i ↦
    if i.val = 0 then some ⟨2, by decide⟩
    else if i.val = 1 then some ⟨3, by decide⟩
    else if i.val = 2 then some ⟨4, by decide⟩
    else none
  firstVisit := fun b ↦ if b = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  finalVisit := fun b ↦ if b = 0 then ⟨4, by decide⟩ else ⟨3, by decide⟩
  arrivalTime := fun i ↦
    if i.val = 0 then 0
    else if i.val = 1 then 1
    else if i.val = 2 then 4
    else if i.val = 3 then 5
    else 9
  departDeadline := fun i ↦
    if i.val = 0 then 2
    else if i.val = 1 then 3
    else if i.val = 2 then 6
    else if i.val = 3 then 8
    else 12
  horizon := 12

@[simp]
lemma twoBusFiveVisitFleet_busOf (i : Fin 5) :
    twoBusFiveVisitFleet.busOf i =
      if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then 0 else 1 := rfl

@[simp]
lemma twoBusFiveVisitFleet_nextVisit (i : Fin 5) :
    twoBusFiveVisitFleet.nextVisit i =
      if i.val = 0 then some ⟨2, by decide⟩
      else if i.val = 1 then some ⟨3, by decide⟩
      else if i.val = 2 then some ⟨4, by decide⟩
      else none := rfl

@[simp]
lemma twoBusFiveVisitFleet_firstVisit (b : Fin 2) :
    twoBusFiveVisitFleet.firstVisit b =
      if b = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := rfl

@[simp]
lemma twoBusFiveVisitFleet_finalVisit (b : Fin 2) :
    twoBusFiveVisitFleet.finalVisit b =
      if b = 0 then ⟨4, by decide⟩ else ⟨3, by decide⟩ := rfl

@[simp]
lemma twoBusFiveVisitFleet_arrivalTime (i : Fin 5) :
    twoBusFiveVisitFleet.arrivalTime i =
      if i.val = 0 then 0
      else if i.val = 1 then 1
      else if i.val = 2 then 4
      else if i.val = 3 then 5
      else 9 := rfl

@[simp]
lemma twoBusFiveVisitFleet_departDeadline (i : Fin 5) :
    twoBusFiveVisitFleet.departDeadline i =
      if i.val = 0 then 2
      else if i.val = 1 then 3
      else if i.val = 2 then 6
      else if i.val = 3 then 8
      else 12 := rfl

@[simp]
lemma twoBusFiveVisitFleet_horizon :
    twoBusFiveVisitFleet.horizon = 12 := rfl

/-- `twoBusFiveVisitFleet` satisfies `FleetVisitStructure.IsCoherentChain`. -/
theorem twoBusFiveVisitFleet_isCoherentChain : twoBusFiveVisitFleet.IsCoherentChain := by
  rw [FleetVisitStructure.isCoherentChain_iff]
  refine ⟨by norm_num [twoBusFiveVisitFleet], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [twoBusFiveVisitFleet]
  · intro b
    fin_cases b <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [twoBusFiveVisitFleet] at hij ⊢ <;> norm_num
  · intro i₁ i₂ j h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;>
      simp [twoBusFiveVisitFleet] at h1 h2 ⊢
  · intro j
    fin_cases j
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨⟨0, by decide⟩, by decide⟩
    · exact Or.inr ⟨⟨1, by decide⟩, by decide⟩
    · exact Or.inr ⟨⟨2, by decide⟩, by decide⟩
  · refine ⟨fun i ↦ i.val, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [twoBusFiveVisitFleet] at hij ⊢

end DiscreteQueuing

end Papers.arxiv_2405_11365
