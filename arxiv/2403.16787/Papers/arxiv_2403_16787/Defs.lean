module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy A. G. Araújo, Ernesto G. Birgin,
   Débora P. Ronconi, "Local search and trajectory metaheuristics for the flexible job shop
   scheduling problem with sequencing flexibility and position-based learning effect",
   arXiv:2403.16787 (v1), https://arxiv.org/abs/2403.16787v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.CriticalPath
public import PaperLib.Optimization.Scheduling.Sequencing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.NormNum

/-!
# Flexible Job Shop Scheduling with Sequencing Flexibility and Position-Based Learning: Core Model

This module formalizes the foundational mathematical model of the flexible job shop scheduling
problem with sequencing flexibility and position-based learning effect (FJS-SF-LE) from Section 2
of Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`):

1. **Position-based learning function (`learningTime`)**: the rounded position-dependent processing
   time `⌊100 * p / r ^ α + 1 / 2⌋`, together with its evaluation at position `1` and zero learning
   rate, nonnegativity, monotonicity in standard processing time `p`, and antitonicity in machine
   position `r ≥ 1`.
2. **Problem instances (`FJSInstance`, `FJSInstance.IsWellFormed`)**: operation-to-eligible-machine
   sets, standard processing times, arbitrary precedence DAGs on operations, and positive learning
   rate.
3. **Solution digraph (`baseDigraph`, `machineDigraph`, `solutionDigraph`)**: the augmented network
   on `Bool ⊕ O` combining precedence arcs, dummy arcs from `Scheduling.sourceNode` to precedence
   sources and from precedence sinks to `Scheduling.sinkNode`, and consecutive machine-queue arcs,
   together with acyclicity of `baseDigraph` and full reachability from `sourceNode`.
4. **Schedules, feasibility, weights, critical paths, and makespan (`queuePos`, `Schedule`)**:
   1-based machine queue positions, queue-assignment consistency (`Schedule.IsQueueConsistent`),
   schedule feasibility (`Schedule.IsFeasible`), vertex weights (`Schedule.opWeight`,
   `Schedule.vertexWeight`), critical paths (`Schedule.IsCriticalPath`), makespan
   (`Schedule.makespan`), and equivalence with topological tail-weighted dynamic programming.

## Main declarations

- `Papers.arxiv_2403_16787.learningTime`, `Papers.arxiv_2403_16787.learningTime_nonneg`,
  `Papers.arxiv_2403_16787.learningTime_mono_proc`,
  `Papers.arxiv_2403_16787.learningTime_antitone_pos`
- `Papers.arxiv_2403_16787.FJSInstance`, `Papers.arxiv_2403_16787.FJSInstance.IsWellFormed`
- `Papers.arxiv_2403_16787.baseDigraph`, `Papers.arxiv_2403_16787.IsConsecutiveIn`,
  `Papers.arxiv_2403_16787.machineDigraph`, `Papers.arxiv_2403_16787.solutionDigraph`,
  `Papers.arxiv_2403_16787.isAcyclic_baseDigraph`,
  `Papers.arxiv_2403_16787.reflTransGen_sourceNode_sinkNode_solutionDigraph`,
  `Papers.arxiv_2403_16787.reflTransGen_sourceNode_all_solutionDigraph`
- `Papers.arxiv_2403_16787.queuePos`, `Papers.arxiv_2403_16787.Schedule`,
  `Papers.arxiv_2403_16787.Schedule.IsQueueConsistent`,
  `Papers.arxiv_2403_16787.Schedule.IsFeasible`, `Papers.arxiv_2403_16787.Schedule.opWeight`,
  `Papers.arxiv_2403_16787.Schedule.vertexWeight`,
  `Papers.arxiv_2403_16787.Schedule.IsCriticalPath`,
  `Papers.arxiv_2403_16787.Schedule.makespan`,
  `Papers.arxiv_2403_16787.Schedule.topoTailLongestDist_sinkNode_eq_makespan`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 2 (`\label{ls}`, lines 89–90): `learningTime`, `FJSInstance`,
    `FJSInstance.IsWellFormed`.
  - Section 2 (`\label{ls}`, lines 91–92 and 190): `baseDigraph`, `IsConsecutiveIn`,
    `machineDigraph`, `solutionDigraph`, `queuePos`, `Schedule`, `Schedule.IsQueueConsistent`,
    `Schedule.IsFeasible`, `Schedule.opWeight`, `Schedule.vertexWeight`,
    `Schedule.IsCriticalPath`, `Schedule.makespan`.
  - Section 2, Algorithm 4 (`\label{algo4}`, lines 256–276):
    `Schedule.topoTailLongestDist_sinkNode_eq_makespan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Position-based learning function -/

section LearningFunction

/-- Rounded actual processing time `⌊100 * p / r ^ α + 1 / 2⌋` of an operation with standard
processing time `p` executed at 1-based position `r` under learning rate `α`. -/
noncomputable def learningTime (α p : ℝ) (r : ℕ) : ℤ := ⌊100 * p / (r : ℝ) ^ α + 1 / 2⌋
/-- Definitional unfolding of `learningTime`. -/
lemma learningTime_def (α p : ℝ) (r : ℕ) :
    learningTime α p r = ⌊100 * p / (r : ℝ) ^ α + 1 / 2⌋ := rfl
/-- At the first queue position `r = 1`, `learningTime α p 1` equals `⌊100 * p + 1 / 2⌋`. -/
@[simp] theorem learningTime_one (α p : ℝ) : learningTime α p 1 = ⌊100 * p + 1 / 2⌋ := by
  simp [learningTime_def]
/-- When `α = 0`, `learningTime 0 p r` is independent of position `r` and equals
`⌊100 * p + 1 / 2⌋`. -/
@[simp] theorem learningTime_zero_rate (p : ℝ) (r : ℕ) :
    learningTime 0 p r = ⌊100 * p + 1 / 2⌋ := by simp [learningTime_def]

/-- Nonnegative standard processing times `0 ≤ p` produce nonnegative `learningTime α p r`. -/
theorem learningTime_nonneg {α p : ℝ} (hp : 0 ≤ p) (r : ℕ) : 0 ≤ learningTime α p r := by
  rw [learningTime_def, Int.floor_nonneg]
  exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) hp)
    (Real.rpow_nonneg (Nat.cast_nonneg r) α)) (by norm_num)

/-- For fixed `α` and `r`, `learningTime α · r` is monotone in the standard processing time `p`. -/
theorem learningTime_mono_proc (α : ℝ) (r : ℕ) : Monotone (fun p ↦ learningTime α p r) := by
  intro p₁ p₂ hp; dsimp only; rw [learningTime_def, learningTime_def]
  exact Int.floor_mono (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg r) α)) _)

/-- Under `0 ≤ α` and `0 ≤ p`, `learningTime` is antitone across positive positions `1 ≤ r₁ ≤ r₂`.
-/
theorem learningTime_antitone_pos {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) : learningTime α p r₂ ≤ learningTime α p r₁ := by
  rw [learningTime_def, learningTime_def]
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  have hrpow_pos : 0 < (r₁ : ℝ) ^ α := Real.rpow_pos_of_pos hr₁_pos α
  have hrpow_le : (r₁ : ℝ) ^ α ≤ (r₂ : ℝ) ^ α :=
    Real.rpow_le_rpow hr₁_pos.le (Nat.cast_le.mpr hle) hα
  exact Int.floor_mono (add_le_add_left
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hp) hrpow_pos hrpow_le) _)

end LearningFunction

/-! ### FJS-SF-LE problem instance -/

section ProblemInstance

/-- Problem data for an instance of the flexible job shop scheduling problem with sequencing
flexibility and position-based learning effect on operations `O` and machines `F`. -/
@[ext]
structure FJSInstance (O : Type u) (F : Type v) where
  /-- Subset of machines capable of processing each operation. -/
  eligible : O → Set F
  /-- Standard processing time `p_{i,k}` of operation `i` on machine `k`. -/
  procTime : O → F → ℝ
  /-- Directed precedence graph between operations. -/
  prec : Digraph O
  /-- Position-based learning effect rate `α`. -/
  learningRate : ℝ

variable {O : Type u} {F : Type v}

/-- Well-formedness of an `FJSInstance`: acyclic operation precedences, positive learning rate,
nonempty eligible machine sets, and nonnegative standard processing times on eligible machines. -/
def FJSInstance.IsWellFormed (I : FJSInstance O F) : Prop :=
  I.prec.IsAcyclic ∧ 0 < I.learningRate ∧ (∀ i : O, (I.eligible i).Nonempty) ∧
    ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k
/-- Definitional unfolding of `FJSInstance.IsWellFormed`. -/
lemma FJSInstance.isWellFormed_def (I : FJSInstance O F) :
    I.IsWellFormed = (I.prec.IsAcyclic ∧ 0 < I.learningRate ∧ (∀ i : O, (I.eligible i).Nonempty) ∧
      ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k) := rfl
/-- Characterization of `FJSInstance.IsWellFormed`. -/
@[simp, grind =] theorem FJSInstance.isWellFormed_iff {I : FJSInstance O F} :
    I.IsWellFormed ↔ I.prec.IsAcyclic ∧ 0 < I.learningRate ∧ (∀ i : O, (I.eligible i).Nonempty) ∧
      ∀ (i : O) (k : F), k ∈ I.eligible i → 0 ≤ I.procTime i k := .rfl
/-- The precedence digraph of a well-formed instance is acyclic. -/
theorem FJSInstance.IsWellFormed.prec_isAcyclic {I : FJSInstance O F} (h : I.IsWellFormed) :
    I.prec.IsAcyclic := h.1
/-- The learning rate of a well-formed instance is strictly positive. -/
theorem FJSInstance.IsWellFormed.learningRate_pos {I : FJSInstance O F} (h : I.IsWellFormed) :
    0 < I.learningRate := h.2.1
/-- The learning rate of a well-formed instance is nonnegative. -/
theorem FJSInstance.IsWellFormed.learningRate_nonneg {I : FJSInstance O F} (h : I.IsWellFormed) :
    0 ≤ I.learningRate := h.learningRate_pos.le
/-- Every operation in a well-formed instance admits at least one eligible machine. -/
theorem FJSInstance.IsWellFormed.eligible_nonempty {I : FJSInstance O F} (h : I.IsWellFormed)
    (i : O) : (I.eligible i).Nonempty := h.2.2.1 i
/-- Eligible operation-machine pairs in a well-formed instance have nonnegative processing time. -/
theorem FJSInstance.IsWellFormed.procTime_nonneg {I : FJSInstance O F} (h : I.IsWellFormed)
    {i : O} {k : F} (hk : k ∈ I.eligible i) : 0 ≤ I.procTime i k := h.2.2.2 i k hk

end ProblemInstance

/-! ### Solution digraph on `Bool ⊕ O` -/

section SolutionDigraph

variable {O : Type u} {F : Type v}

/-- Base precedence-and-dummy digraph on `Bool ⊕ O`, combining operation precedence arcs from
`prec`, dummy arcs from `sourceNode` to sources of `prec`, and dummy arcs from sinks of `prec` to
`sinkNode`. -/
def baseDigraph (prec : Digraph O) : Digraph (Bool ⊕ O) where
  Adj u v :=
    (∃ i j : O, u = Sum.inr i ∧ v = Sum.inr j ∧ prec.Adj i j) ∨
      (∃ j : O, u = sourceNode ∧ v = Sum.inr j ∧ prec.IsSource j) ∨
      (∃ i : O, u = Sum.inr i ∧ v = sinkNode ∧ prec.IsSink i)
/-- Definitional unfolding of `baseDigraph`. -/
lemma baseDigraph_def (prec : Digraph O) :
    baseDigraph prec = ⟨fun u v ↦ (∃ i j : O, u = Sum.inr i ∧ v = Sum.inr j ∧ prec.Adj i j) ∨
      (∃ j : O, u = sourceNode ∧ v = Sum.inr j ∧ prec.IsSource j) ∨
      (∃ i : O, u = Sum.inr i ∧ v = sinkNode ∧ prec.IsSink i)⟩ := rfl
/-- Adjacency between two operation nodes in `baseDigraph prec` coincides with `prec.Adj`. -/
@[simp, grind =] theorem baseDigraph_adj_inr_inr (prec : Digraph O) (i j : O) :
    (baseDigraph prec).Adj (Sum.inr i) (Sum.inr j) ↔ prec.Adj i j := by simp [baseDigraph_def]
/-- `sourceNode` has an arc to `Sum.inr j` in `baseDigraph prec` iff `j` is a source of `prec`. -/
@[simp, grind =] theorem baseDigraph_adj_sourceNode_inr (prec : Digraph O) (j : O) :
    (baseDigraph prec).Adj sourceNode (Sum.inr j) ↔ prec.IsSource j := by simp [baseDigraph_def]
/-- `Sum.inr i` has an arc to `sinkNode` in `baseDigraph prec` iff `i` is a sink of `prec`. -/
@[simp, grind =] theorem baseDigraph_adj_inr_sinkNode (prec : Digraph O) (i : O) :
    (baseDigraph prec).Adj (Sum.inr i) sinkNode ↔ prec.IsSink i := by simp [baseDigraph_def]
/-- No arc of `baseDigraph prec` enters `sourceNode`. -/
@[simp] theorem not_baseDigraph_adj_sourceNode (prec : Digraph O) (u : Bool ⊕ O) :
    ¬ (baseDigraph prec).Adj u sourceNode := by
  rintro (⟨_, j, _, h, _⟩ | ⟨j, _, h, _⟩ | ⟨_, _, h, _⟩)
  exacts [sourceNode_ne_inr j h, sourceNode_ne_inr j h, sourceNode_ne_sinkNode h]
/-- No arc of `baseDigraph prec` leaves `sinkNode`. -/
@[simp] theorem not_baseDigraph_adj_sinkNode (prec : Digraph O) (v : Bool ⊕ O) :
    ¬ (baseDigraph prec).Adj sinkNode v := by
  rintro (⟨i, _, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨i, h, _, _⟩)
  exacts [sinkNode_ne_inr i h, sinkNode_ne_sourceNode h, sinkNode_ne_inr i h]
/-- There is no direct arc from `sourceNode` to `sinkNode` in `baseDigraph prec`. -/
@[simp] theorem not_baseDigraph_adj_sourceNode_sinkNode (prec : Digraph O) :
    ¬ (baseDigraph prec).Adj sourceNode sinkNode := by
  rintro (⟨i, _, h, _, _⟩ | ⟨j, _, h, _⟩ | ⟨i, h, _, _⟩)
  exacts [sourceNode_ne_inr i h, sinkNode_ne_inr j h, sourceNode_ne_inr i h]

/-- `IsConsecutiveIn a b q` holds when `a` is immediately followed by `b` in machine queue `q`. -/
def IsConsecutiveIn (a b : O) (q : List O) : Prop := ∃ l₁ l₂ : List O, q = l₁ ++ a :: b :: l₂
/-- Definitional unfolding of `IsConsecutiveIn`. -/
lemma isConsecutiveIn_def (a b : O) (q : List O) :
    IsConsecutiveIn a b q = (∃ l₁ l₂ : List O, q = l₁ ++ a :: b :: l₂) := rfl
/-- No two operations occur consecutively in the empty list. -/
@[simp] theorem not_isConsecutiveIn_nil (a b : O) : ¬ IsConsecutiveIn a b [] := by
  rintro ⟨l₁, _, h⟩; cases l₁ <;> simp at h
/-- No two operations occur consecutively in a singleton list. -/
@[simp] theorem not_isConsecutiveIn_singleton (a b c : O) : ¬ IsConsecutiveIn a b [c] := by
  rintro ⟨l₁, _, h⟩; cases l₁ with
  | nil => simp at h
  | cons _ xs => cases xs <;> simp at h
/-- Consecutive occurrence in `x :: y :: l` splits into matching `(x, y)` or `y :: l`. -/
@[simp] theorem isConsecutiveIn_cons_cons (a b x y : O) (l : List O) :
    IsConsecutiveIn a b (x :: y :: l) ↔ (a = x ∧ b = y) ∨ IsConsecutiveIn a b (y :: l) := by
  rw [isConsecutiveIn_def, isConsecutiveIn_def]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ⟨[], l, by simp [ha, hb]⟩)
    fun ⟨l₁, l₂, hq⟩ ↦ ⟨x :: l₁, l₂, by simp [hq]⟩⟩
  rintro ⟨l₁, l₂, h⟩
  cases l₁ with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact .inl ⟨h.1.symm, h.2.1.symm⟩
  | cons _ zs => simp only [List.cons_append, List.cons.injEq] at h; exact .inr ⟨zs, l₂, h.2⟩
/-- Left membership projection from `IsConsecutiveIn a b q`. -/
theorem IsConsecutiveIn.mem_left {a b : O} {q : List O} (h : IsConsecutiveIn a b q) : a ∈ q := by
  rcases h with ⟨l₁, l₂, rfl⟩; simp
/-- Right membership projection from `IsConsecutiveIn a b q`. -/
theorem IsConsecutiveIn.mem_right {a b : O} {q : List O} (h : IsConsecutiveIn a b q) : b ∈ q := by
  rcases h with ⟨l₁, l₂, rfl⟩; simp

/-- Characterization of `IsConsecutiveIn a b q` via adjacent list indices `idx` and `idx + 1`. -/
theorem isConsecutiveIn_iff_getElem {a b : O} {q : List O} :
    IsConsecutiveIn a b q ↔
      ∃ (idx : ℕ) (h : idx + 1 < q.length), q[idx] = a ∧ q[idx + 1] = b := by
  refine ⟨fun ⟨l₁, l₂, hq⟩ ↦ ⟨l₁.length, by rw [hq]; simp, by simp [hq],
    by simp [hq, List.getElem_append_right]⟩, fun ⟨idx, h, ha, hb⟩ ↦
    ⟨q.take idx, q.drop (idx + 2), ?_⟩⟩
  have h1 := (List.take_succ_eq_append_getElem (l := q) (i := idx) (by omega)).symm
  have h2 := (List.take_succ_eq_append_getElem (l := q) (i := idx + 1) h).symm
  rw [← ha, ← hb]
  calc q = q.take (idx + 2) ++ q.drop (idx + 2) := (List.take_append_drop (idx + 2) q).symm
    _ = (q.take (idx + 1) ++ [q[idx + 1]]) ++ q.drop (idx + 2) := by rw [h2]
    _ = ((q.take idx ++ [q[idx]]) ++ [q[idx + 1]]) ++ q.drop (idx + 2) := by rw [h1]
    _ = q.take idx ++ q[idx] :: q[idx + 1] :: q.drop (idx + 2) := by simp

/-- If `q = l₁ ++ a :: l₂` and `b ∈ a :: l₂`, then `b` is reachable from `a` in zero or more
consecutive steps along `q`. -/
theorem reflTransGen_of_mem_before {q l₁ l₂ : List O} {a b : O}
    (hq : q = l₁ ++ a :: l₂) (hb : b ∈ a :: l₂) :
    ReflTransGen (fun x y ↦ IsConsecutiveIn x y q) a b := by
  induction l₂ generalizing l₁ a with
  | nil => rcases List.mem_singleton.mp hb with rfl; exact .refl
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact .refl
    · exact .head ⟨l₁, cs, hq⟩ (ih (l₁ := l₁ ++ [a]) (by simp [hq]) hmem)

/-- Machine-arc digraph on `Bool ⊕ O` induced by consecutive operation pairs across `Q`. -/
def machineDigraph (Q : F → List O) : Digraph (Bool ⊕ O) where
  Adj u v := ∃ (k : F) (a b : O), u = Sum.inr a ∧ v = Sum.inr b ∧ IsConsecutiveIn a b (Q k)
/-- Definitional unfolding of `machineDigraph`. -/
lemma machineDigraph_def (Q : F → List O) :
    machineDigraph Q = ⟨fun u v ↦ ∃ (k : F) (a b : O),
      u = Sum.inr a ∧ v = Sum.inr b ∧ IsConsecutiveIn a b (Q k)⟩ := rfl
/-- Adjacency between operation nodes in `machineDigraph Q` holds iff they occur consecutively in
some queue `Q k`. -/
@[simp, grind =] theorem machineDigraph_adj_inr_inr (Q : F → List O) (a b : O) :
    (machineDigraph Q).Adj (Sum.inr a) (Sum.inr b) ↔ ∃ k : F, IsConsecutiveIn a b (Q k) := by
  simp [machineDigraph_def]
/-- No arc of `machineDigraph Q` enters `sourceNode`. -/
@[simp] theorem not_machineDigraph_adj_sourceNode (Q : F → List O) (u : Bool ⊕ O) :
    ¬ (machineDigraph Q).Adj u sourceNode := by
  rintro ⟨_, _, b, _, h, _⟩; exact sourceNode_ne_inr b h
/-- No arc of `machineDigraph Q` leaves `sourceNode`. -/
@[simp] theorem not_machineDigraph_adj_sourceNode_left (Q : F → List O) (v : Bool ⊕ O) :
    ¬ (machineDigraph Q).Adj sourceNode v := by
  rintro ⟨_, a, _, h, _, _⟩; exact sourceNode_ne_inr a h
/-- No arc of `machineDigraph Q` leaves `sinkNode`. -/
@[simp] theorem not_machineDigraph_adj_sinkNode (Q : F → List O) (v : Bool ⊕ O) :
    ¬ (machineDigraph Q).Adj sinkNode v := by
  rintro ⟨_, a, _, h, _, _⟩; exact sinkNode_ne_inr a h
/-- No arc of `machineDigraph Q` enters `sinkNode`. -/
@[simp] theorem not_machineDigraph_adj_sinkNode_right (Q : F → List O) (u : Bool ⊕ O) :
    ¬ (machineDigraph Q).Adj u sinkNode := by
  rintro ⟨_, _, b, _, h, _⟩; exact sinkNode_ne_inr b h

/-- Full solution digraph on `Bool ⊕ O` uniting `baseDigraph prec` and `machineDigraph Q`. -/
def solutionDigraph (prec : Digraph O) (Q : F → List O) : Digraph (Bool ⊕ O) :=
  baseDigraph prec ⊔ machineDigraph Q
/-- Definitional unfolding of `solutionDigraph`. -/
lemma solutionDigraph_def (prec : Digraph O) (Q : F → List O) :
    solutionDigraph prec Q = baseDigraph prec ⊔ machineDigraph Q := rfl
/-- Adjacency in `solutionDigraph prec Q` splits into base arcs or machine-queue arcs. -/
@[simp, grind =] theorem solutionDigraph_adj (prec : Digraph O) (Q : F → List O)
    (u v : Bool ⊕ O) :
    (solutionDigraph prec Q).Adj u v ↔
      (baseDigraph prec).Adj u v ∨ (machineDigraph Q).Adj u v := .rfl
/-- `baseDigraph prec` is a spanning subdigraph of `solutionDigraph prec Q`. -/
theorem baseDigraph_le_solutionDigraph (prec : Digraph O) (Q : F → List O) :
    baseDigraph prec ≤ solutionDigraph prec Q := le_sup_left
/-- `machineDigraph Q` is a spanning subdigraph of `solutionDigraph prec Q`. -/
theorem machineDigraph_le_solutionDigraph (prec : Digraph O) (Q : F → List O) :
    machineDigraph Q ≤ solutionDigraph prec Q := le_sup_right
/-- `sourceNode` is a source of `solutionDigraph prec Q`. -/
theorem isSource_sourceNode_solutionDigraph (prec : Digraph O) (Q : F → List O) :
    (solutionDigraph prec Q).IsSource sourceNode := fun _ ↦ by simp
/-- `sinkNode` is a sink of `solutionDigraph prec Q`. -/
theorem isSink_sinkNode_solutionDigraph (prec : Digraph O) (Q : F → List O) :
    (solutionDigraph prec Q).IsSink sinkNode := fun _ ↦ by simp

private theorem transGen_baseDigraph_from_inr {prec : Digraph O} {u w : Bool ⊕ O}
    (ht : TransGen (baseDigraph prec).Adj u w) :
    ∀ a : O, u = Sum.inr a → w = sinkNode ∨ ∃ b : O, w = Sum.inr b ∧ TransGen prec.Adj a b := by
  induction ht with
  | @single z hadj =>
    intro a hu; subst hu
    rcases eq_sourceNode_or_sinkNode_or_inr z with rfl | rfl | ⟨b, rfl⟩
    · exact (not_baseDigraph_adj_sourceNode prec _ hadj).elim
    · exact .inl rfl
    · exact .inr ⟨b, rfl, .single ((baseDigraph_adj_inr_inr prec a b).mp hadj)⟩
  | @tail y z _ hyz ih =>
    intro a hu
    rcases ih a hu with rfl | ⟨c, rfl, hac⟩
    · exact (not_baseDigraph_adj_sinkNode prec z hyz).elim
    · rcases eq_sourceNode_or_sinkNode_or_inr z with rfl | rfl | ⟨b, rfl⟩
      · exact (not_baseDigraph_adj_sourceNode prec _ hyz).elim
      · exact .inl rfl
      · exact .inr ⟨b, rfl, hac.tail ((baseDigraph_adj_inr_inr prec c b).mp hyz)⟩

/-- Whenever the operation precedence digraph `prec` is acyclic, `baseDigraph prec` is acyclic. -/
theorem isAcyclic_baseDigraph {prec : Digraph O} (hprec : prec.IsAcyclic) :
    (baseDigraph prec).IsAcyclic := by
  intro v hvv
  rcases eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨a, rfl⟩
  · obtain ⟨u, _, hu⟩ := TransGen.tail'_iff.mp hvv
    exact not_baseDigraph_adj_sourceNode prec u hu
  · obtain ⟨w, hw, _⟩ := TransGen.head'_iff.mp hvv
    exact not_baseDigraph_adj_sinkNode prec w hw
  · rcases transGen_baseDigraph_from_inr hvv a rfl with hsnk | ⟨b, heq, hab⟩
    · exact inr_ne_sinkNode a hsnk
    · cases Sum.inr.inj heq; exact hprec a hab

/-- On a finite operation type, every operation vertex `Sum.inr i` is reachable from `sourceNode`
in `baseDigraph prec` when `prec` is acyclic. -/
theorem reflTransGen_sourceNode_inr_baseDigraph [Finite O] {prec : Digraph O}
    (hprec : prec.IsAcyclic) (i : O) :
    ReflTransGen (baseDigraph prec).Adj sourceNode (Sum.inr i) := by
  have : IsTrans O (TransGen prec.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl (TransGen prec.Adj) := ⟨hprec⟩
  refine (Finite.wellFounded_of_trans_of_irrefl (TransGen prec.Adj)).induction
    (C := fun j ↦ ReflTransGen (baseDigraph prec).Adj sourceNode (Sum.inr j)) i fun j ih ↦ ?_
  by_cases hsrc : prec.IsSource j
  · exact .single ((baseDigraph_adj_sourceNode_inr prec j).mpr hsrc)
  · rw [isSource_iff] at hsrc; push Not at hsrc; obtain ⟨x, hxj⟩ := hsrc
    exact (ih x (.single hxj)).tail ((baseDigraph_adj_inr_inr prec x j).mpr hxj)

/-- On a finite operation type, `sinkNode` is reachable from every operation vertex `Sum.inr i` in
`baseDigraph prec` when `prec` is acyclic. -/
theorem reflTransGen_inr_sinkNode_baseDigraph [Finite O] {prec : Digraph O}
    (hprec : prec.IsAcyclic) (i : O) :
    ReflTransGen (baseDigraph prec).Adj (Sum.inr i) sinkNode := by
  have : IsTrans O (flip (TransGen prec.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen prec.Adj)) := ⟨hprec⟩
  refine (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen prec.Adj))).induction
    (C := fun j ↦ ReflTransGen (baseDigraph prec).Adj (Sum.inr j) sinkNode) i fun j ih ↦ ?_
  by_cases hsnk : prec.IsSink j
  · exact .single ((baseDigraph_adj_inr_sinkNode prec j).mpr hsnk)
  · rw [isSink_iff] at hsnk; push Not at hsnk; obtain ⟨y, hjy⟩ := hsnk
    exact .head ((baseDigraph_adj_inr_inr prec j y).mpr hjy) (ih y (.single hjy))

/-- On a finite nonempty operation type, `sinkNode` is reachable from `sourceNode` in
`baseDigraph prec` when `prec` is acyclic. -/
theorem reflTransGen_sourceNode_sinkNode_baseDigraph [Finite O] [Nonempty O] {prec : Digraph O}
    (hprec : prec.IsAcyclic) : ReflTransGen (baseDigraph prec).Adj sourceNode sinkNode := by
  obtain ⟨i⟩ := ‹Nonempty O›
  exact (reflTransGen_sourceNode_inr_baseDigraph hprec i).trans
    (reflTransGen_inr_sinkNode_baseDigraph hprec i)

/-- On a finite nonempty operation type, `sinkNode` is reachable from `sourceNode` in
`solutionDigraph prec Q` for every machine queue family `Q` when `prec` is acyclic. -/
theorem reflTransGen_sourceNode_sinkNode_solutionDigraph [Finite O] [Nonempty O]
    {prec : Digraph O} (hprec : prec.IsAcyclic) (Q : F → List O) :
    ReflTransGen (solutionDigraph prec Q).Adj sourceNode sinkNode :=
  ReflTransGen.mono (baseDigraph_le_solutionDigraph prec Q) _ _
    (reflTransGen_sourceNode_sinkNode_baseDigraph hprec)

/-- On a finite nonempty operation type, every vertex `x : Bool ⊕ O` is reachable from
`sourceNode` in `solutionDigraph prec Q` when `prec` is acyclic. -/
theorem reflTransGen_sourceNode_all_solutionDigraph [Finite O] [Nonempty O] {prec : Digraph O}
    (hprec : prec.IsAcyclic) (Q : F → List O) (x : Bool ⊕ O) :
    ReflTransGen (solutionDigraph prec Q).Adj sourceNode x := by
  rcases eq_sourceNode_or_sinkNode_or_inr x with rfl | rfl | ⟨i, rfl⟩
  · exact .refl
  · exact reflTransGen_sourceNode_sinkNode_solutionDigraph hprec Q
  · exact ReflTransGen.mono (baseDigraph_le_solutionDigraph prec Q) _ _
      (reflTransGen_sourceNode_inr_baseDigraph hprec i)

end SolutionDigraph

/-! ### Queue positions, schedules, feasibility, critical paths, and makespan -/

section Schedules

variable {O : Type u} {F : Type v}

/-- 1-based position of operation `i` in a machine queue `q` (`q.idxOf i + 1`). -/
def queuePos [DecidableEq O] (q : List O) (i : O) : ℕ := q.idxOf i + 1
/-- Definitional unfolding of `queuePos`. -/
lemma queuePos_def [DecidableEq O] (q : List O) (i : O) : queuePos q i = q.idxOf i + 1 := rfl
/-- Evaluation of `queuePos` on a nonempty queue `a :: q`. -/
@[simp] theorem queuePos_cons [DecidableEq O] (a : O) (q : List O) (i : O) :
    queuePos (a :: q) i = if a = i then 1 else queuePos q i + 1 := by
  by_cases h : a = i
  · subst h; simp [queuePos_def]
  · simp [queuePos_def, h, List.idxOf_cons_ne _ h]
/-- Every `queuePos q i` is at least `1`. -/
theorem one_le_queuePos [DecidableEq O] (q : List O) (i : O) : 1 ≤ queuePos q i :=
  Nat.le_add_left 1 (q.idxOf i)
/-- For any member `i ∈ q`, its 1-based position `queuePos q i` is at most `q.length`. -/
theorem queuePos_le_length_of_mem [DecidableEq O] {q : List O} {i : O} (hi : i ∈ q) :
    queuePos q i ≤ q.length := Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem hi)
/-- Indexing `q` at `queuePos q i - 1` recovers `i` whenever `i ∈ q`. -/
theorem getElem_queuePos_sub_one [DecidableEq O] {q : List O} {i : O} (hi : i ∈ q) :
    q[queuePos q i - 1]'(by
      have := queuePos_le_length_of_mem hi; have := one_le_queuePos q i; omega) = i := by
  simp [queuePos_def, List.getElem_idxOf]
/-- In a duplicate-free queue `q`, the 1-based position of `q[idx]` equals `idx + 1`. -/
theorem queuePos_getElem_of_nodup [DecidableEq O] {q : List O} (hq : q.Nodup) {idx : ℕ}
    (h : idx < q.length) : queuePos q q[idx] = idx + 1 := by
  rw [queuePos_def, hq.idxOf_getElem idx h]

/-- Candidate FJS-SF-LE schedule consisting of an operation-to-machine assignment `assign` and an
ordered processing queue `queues k` on each machine `k`. -/
@[ext]
structure Schedule (O : Type u) (F : Type v) where
  /-- Machine assigned to each operation. -/
  assign : O → F
  /-- Ordered list of operations processed by each machine. -/
  queues : F → List O

/-- Solution digraph on `Bool ⊕ O` associated with schedule `S` on instance `I`. -/
def Schedule.digraph (I : FJSInstance O F) (S : Schedule O F) : Digraph (Bool ⊕ O) :=
  solutionDigraph I.prec S.queues
/-- Definitional unfolding of `Schedule.digraph`. -/
lemma Schedule.digraph_def (I : FJSInstance O F) (S : Schedule O F) :
    S.digraph I = solutionDigraph I.prec S.queues := rfl
/-- Adjacency in `S.digraph I` unfolds to base or machine-queue adjacency. -/
@[simp, grind =] theorem Schedule.digraph_adj (I : FJSInstance O F) (S : Schedule O F)
    (u v : Bool ⊕ O) :
    (S.digraph I).Adj u v ↔
      (baseDigraph I.prec).Adj u v ∨ (machineDigraph S.queues).Adj u v := .rfl

/-- Consistency between `S.queues` and `S.assign`: every machine queue is duplicate-free and
contains precisely the operations assigned to that machine. -/
def Schedule.IsQueueConsistent (S : Schedule O F) : Prop :=
  (∀ k : F, (S.queues k).Nodup) ∧ ∀ (i : O) (k : F), i ∈ S.queues k ↔ S.assign i = k
/-- Definitional unfolding of `Schedule.IsQueueConsistent`. -/
lemma Schedule.isQueueConsistent_def (S : Schedule O F) :
    S.IsQueueConsistent =
      ((∀ k : F, (S.queues k).Nodup) ∧ ∀ (i : O) (k : F), i ∈ S.queues k ↔ S.assign i = k) := rfl
/-- Characterization of `Schedule.IsQueueConsistent`. -/
@[simp, grind =] theorem Schedule.isQueueConsistent_iff {S : Schedule O F} :
    S.IsQueueConsistent ↔
      (∀ k : F, (S.queues k).Nodup) ∧ ∀ (i : O) (k : F), i ∈ S.queues k ↔ S.assign i = k := .rfl
/-- Every machine queue of a queue-consistent schedule is duplicate-free. -/
theorem Schedule.IsQueueConsistent.nodup_queues {S : Schedule O F} (h : S.IsQueueConsistent)
    (k : F) : (S.queues k).Nodup := h.1 k
/-- Membership in `S.queues k` coincides with `S.assign i = k` under `IsQueueConsistent`. -/
theorem Schedule.IsQueueConsistent.mem_queues_iff {S : Schedule O F} (h : S.IsQueueConsistent)
    {i : O} {k : F} : i ∈ S.queues k ↔ S.assign i = k := h.2 i k
/-- Under `IsQueueConsistent`, every operation `i` belongs to its assigned machine's queue. -/
theorem Schedule.IsQueueConsistent.mem_queues_assign {S : Schedule O F} (h : S.IsQueueConsistent)
    (i : O) : i ∈ S.queues (S.assign i) := (h.2 i (S.assign i)).mpr rfl

/-- Feasibility of schedule `S` for instance `I`: eligible machine assignments, queue-assignment
consistency, and acyclicity of the solution digraph `S.digraph I`. -/
def Schedule.IsFeasible (I : FJSInstance O F) (S : Schedule O F) : Prop :=
  (∀ i : O, S.assign i ∈ I.eligible i) ∧ S.IsQueueConsistent ∧ (S.digraph I).IsAcyclic
/-- Definitional unfolding of `Schedule.IsFeasible`. -/
lemma Schedule.isFeasible_def (I : FJSInstance O F) (S : Schedule O F) :
    S.IsFeasible I =
      ((∀ i : O, S.assign i ∈ I.eligible i) ∧ S.IsQueueConsistent ∧ (S.digraph I).IsAcyclic) := rfl
/-- Characterization of `Schedule.IsFeasible`. -/
@[simp, grind =] theorem Schedule.isFeasible_iff {I : FJSInstance O F} {S : Schedule O F} :
    S.IsFeasible I ↔
      (∀ i : O, S.assign i ∈ I.eligible i) ∧ S.IsQueueConsistent ∧ (S.digraph I).IsAcyclic := .rfl
/-- Every operation in a feasible schedule is assigned to an eligible machine. -/
theorem Schedule.IsFeasible.assign_mem_eligible {I : FJSInstance O F} {S : Schedule O F}
    (h : S.IsFeasible I) (i : O) : S.assign i ∈ I.eligible i := h.1 i
/-- Every feasible schedule is queue-consistent. -/
theorem Schedule.IsFeasible.queueConsistent {I : FJSInstance O F} {S : Schedule O F}
    (h : S.IsFeasible I) : S.IsQueueConsistent := h.2.1
/-- Every machine queue of a feasible schedule is duplicate-free. -/
theorem Schedule.IsFeasible.nodup_queues {I : FJSInstance O F} {S : Schedule O F}
    (h : S.IsFeasible I) (k : F) : (S.queues k).Nodup := h.queueConsistent.nodup_queues k
/-- Queue membership equivalence for a feasible schedule. -/
theorem Schedule.IsFeasible.mem_queues_iff {I : FJSInstance O F} {S : Schedule O F}
    (h : S.IsFeasible I) {i : O} {k : F} : i ∈ S.queues k ↔ S.assign i = k :=
  h.queueConsistent.mem_queues_iff
/-- Every operation in a feasible schedule lies in the queue of its assigned machine. -/
theorem Schedule.IsFeasible.mem_queues_assign {I : FJSInstance O F} {S : Schedule O F}
    (h : S.IsFeasible I) (i : O) : i ∈ S.queues (S.assign i) :=
  h.queueConsistent.mem_queues_assign i
/-- The solution digraph `S.digraph I` of a feasible schedule is acyclic. -/
theorem Schedule.IsFeasible.digraph_isAcyclic {I : FJSInstance O F} {S : Schedule O F}
    (h : S.IsFeasible I) : (S.digraph I).IsAcyclic := h.2.2

/-- Effective processing time `w_i` of operation `i` in schedule `S` under instance `I`. -/
noncomputable def Schedule.opWeight [DecidableEq O] (I : FJSInstance O F) (S : Schedule O F)
    (i : O) : ℤ :=
  learningTime I.learningRate (I.procTime i (S.assign i)) (queuePos (S.queues (S.assign i)) i)
/-- Definitional unfolding of `Schedule.opWeight`. -/
lemma Schedule.opWeight_def [DecidableEq O] (I : FJSInstance O F) (S : Schedule O F) (i : O) :
    S.opWeight I i = learningTime I.learningRate (I.procTime i (S.assign i))
      (queuePos (S.queues (S.assign i)) i) := rfl
/-- Nonnegativity of `S.opWeight I i` when `0 ≤ I.procTime i (S.assign i)`. -/
theorem Schedule.opWeight_nonneg [DecidableEq O] {I : FJSInstance O F} {S : Schedule O F}
    {i : O} (hp : 0 ≤ I.procTime i (S.assign i)) : 0 ≤ S.opWeight I i := learningTime_nonneg hp _

/-- Vertex weight on `Bool ⊕ O` for schedule `S`: `0` at `sourceNode` and `sinkNode`, and
`S.opWeight I i` at each operation vertex `Sum.inr i`. -/
noncomputable def Schedule.vertexWeight [DecidableEq O] (I : FJSInstance O F)
    (S : Schedule O F) : (Bool ⊕ O) → ℤ
  | Sum.inl _ => 0
  | Sum.inr i => S.opWeight I i
/-- Definitional unfolding of `Schedule.vertexWeight`. -/
lemma Schedule.vertexWeight_def [DecidableEq O] (I : FJSInstance O F) (S : Schedule O F)
    (v : Bool ⊕ O) :
    S.vertexWeight I v = match v with | Sum.inl _ => 0 | Sum.inr i => S.opWeight I i := by
  cases v <;> rfl
/-- Both dummy endpoints `Sum.inl b` have zero `vertexWeight`. -/
@[simp] theorem Schedule.vertexWeight_inl [DecidableEq O] (I : FJSInstance O F)
    (S : Schedule O F) (b : Bool) : S.vertexWeight I (Sum.inl b) = 0 := rfl
/-- `sourceNode` has zero `vertexWeight`. -/
@[simp] theorem Schedule.vertexWeight_sourceNode [DecidableEq O] (I : FJSInstance O F)
    (S : Schedule O F) : S.vertexWeight I sourceNode = 0 := rfl
/-- `sinkNode` has zero `vertexWeight`. -/
@[simp] theorem Schedule.vertexWeight_sinkNode [DecidableEq O] (I : FJSInstance O F)
    (S : Schedule O F) : S.vertexWeight I sinkNode = 0 := rfl
/-- At an operation node `Sum.inr i`, `vertexWeight` equals `S.opWeight I i`. -/
@[simp] theorem Schedule.vertexWeight_inr [DecidableEq O] (I : FJSInstance O F)
    (S : Schedule O F) (i : O) : S.vertexWeight I (Sum.inr i) = S.opWeight I i := rfl
/-- Nonnegativity of `S.vertexWeight I v` when assigned processing times are nonnegative. -/
theorem Schedule.vertexWeight_nonneg [DecidableEq O] {I : FJSInstance O F} {S : Schedule O F}
    (hp : ∀ i : O, 0 ≤ I.procTime i (S.assign i)) (v : Bool ⊕ O) :
    0 ≤ S.vertexWeight I v := by
  cases v with
  | inl _ => exact le_rfl
  | inr i => exact S.opWeight_nonneg (hp i)

/-- A directed walk `p` from `sourceNode` to `sinkNode` in `S.digraph I` is a *critical path* of
schedule `S` if it maximizes `walkVertexWeight` under `S.vertexWeight I`. -/
def Schedule.IsCriticalPath [DecidableEq O] (I : FJSInstance O F) (S : Schedule O F)
    (p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode) : Prop :=
  (S.digraph I).IsCriticalWalk (S.vertexWeight I) p
/-- Definitional unfolding of `Schedule.IsCriticalPath`. -/
lemma Schedule.isCriticalPath_def [DecidableEq O] (I : FJSInstance O F) (S : Schedule O F)
    (p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode) :
    S.IsCriticalPath I p = (S.digraph I).IsCriticalWalk (S.vertexWeight I) p := rfl
/-- Characterization of `Schedule.IsCriticalPath` via `Digraph.IsCriticalWalk`. -/
@[simp, grind =] theorem Schedule.isCriticalPath_iff [DecidableEq O] {I : FJSInstance O F}
    {S : Schedule O F} {p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode} :
    S.IsCriticalPath I p ↔ (S.digraph I).IsCriticalWalk (S.vertexWeight I) p := .rfl

/-- Makespan `C_max` of an acyclic schedule `S` on a finite nonempty operation set `O`, defined as
the maximum vertex weight over all directed walks from `sourceNode` to `sinkNode` in `S.digraph I`.
-/
noncomputable def Schedule.makespan [Finite O] [Nonempty O] [DecidableEq O]
    (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic) : ℤ :=
  (S.digraph I).criticalWalkWeight hacyc (S.vertexWeight I)
    (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec S.queues)
/-- Definitional unfolding of `Schedule.makespan`. -/
lemma Schedule.makespan_def [Finite O] [Nonempty O] [DecidableEq O] (I : FJSInstance O F)
    (S : Schedule O F) (hprec : I.prec.IsAcyclic) (hacyc : (S.digraph I).IsAcyclic) :
    S.makespan I hprec hacyc = (S.digraph I).criticalWalkWeight hacyc (S.vertexWeight I)
      (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec S.queues) := rfl
/-- Coercing `S.makespan I hprec hacyc` into `WithBot ℤ` recovers `longestWalkWeight`. -/
@[simp] theorem Schedule.coe_makespan [Finite O] [Nonempty O] [DecidableEq O]
    (I : FJSInstance O F) (S : Schedule O F) (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic) :
    ((S.makespan I hprec hacyc : ℤ) : WithBot ℤ) =
      (S.digraph I).longestWalkWeight hacyc (S.vertexWeight I) sourceNode sinkNode :=
  Digraph.coe_criticalWalkWeight (S.digraph I) hacyc (S.vertexWeight I) _
/-- Every `sourceNode`-to-`sinkNode` walk in `S.digraph I` has weight at most `makespan`. -/
theorem Schedule.walkVertexWeight_le_makespan [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S : Schedule O F} (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic)
    (p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode) :
    (S.digraph I).walkVertexWeight (S.vertexWeight I) p ≤ S.makespan I hprec hacyc :=
  Digraph.walkVertexWeight_le_criticalWalkWeight hacyc (S.vertexWeight I) p _
/-- Upper-bound characterization of `Schedule.makespan`. -/
theorem Schedule.makespan_le_iff [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S : Schedule O F} (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic) {m : ℤ} :
    S.makespan I hprec hacyc ≤ m ↔
      ∀ p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode,
        (S.digraph I).walkVertexWeight (S.vertexWeight I) p ≤ m :=
  Digraph.criticalWalkWeight_le_iff hacyc _
/-- Lower-bound characterization of `Schedule.makespan` via an attaining walk. -/
theorem Schedule.le_makespan_iff [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S : Schedule O F} (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic) {m : ℤ} :
    m ≤ S.makespan I hprec hacyc ↔
      ∃ p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode,
        m ≤ (S.digraph I).walkVertexWeight (S.vertexWeight I) p :=
  Digraph.le_criticalWalkWeight_iff hacyc _
/-- Every acyclic schedule on a finite nonempty operation set admits a critical path. -/
theorem Schedule.exists_isCriticalPath [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S : Schedule O F} (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic) :
    ∃ p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode, S.IsCriticalPath I p :=
  Digraph.exists_isCriticalWalk hacyc (S.vertexWeight I)
    (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec S.queues)
/-- A walk from `sourceNode` to `sinkNode` is a critical path of `S` iff its vertex weight equals
`S.makespan I hprec hacyc`. -/
theorem Schedule.isCriticalPath_iff_walkVertexWeight_eq_makespan
    [Finite O] [Nonempty O] [DecidableEq O] {I : FJSInstance O F} {S : Schedule O F}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.digraph I).IsAcyclic)
    (p : ArrowWalk (S.digraph I).AdjHom sourceNode sinkNode) :
    S.IsCriticalPath I p ↔
      (S.digraph I).walkVertexWeight (S.vertexWeight I) p = S.makespan I hprec hacyc :=
  Digraph.isCriticalWalk_iff_walkVertexWeight_eq hacyc p _
/-- Nonnegativity of `S.makespan I hprec hacyc` when assigned processing times are nonnegative. -/
theorem Schedule.makespan_nonneg [Finite O] [Nonempty O] [DecidableEq O]
    {I : FJSInstance O F} {S : Schedule O F} (hprec : I.prec.IsAcyclic)
    (hacyc : (S.digraph I).IsAcyclic) (hp : ∀ i : O, 0 ≤ I.procTime i (S.assign i)) :
    0 ≤ S.makespan I hprec hacyc := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec S.queues)
  exact ((S.digraph I).walkVertexWeight_nonneg p fun x _ ↦ S.vertexWeight_nonneg hp x).trans
    (S.walkVertexWeight_le_makespan hprec hacyc p)

/-- **Topological tail-weighted dynamic-programming characterization of makespan**: along any
topological ordering `U` of `S.digraph I`, the tail-weighted longest-path relaxation from
`sourceNode` evaluated at `sinkNode` equals `(S.makespan I hprec hacyc : WithBot ℤ)`. -/
theorem Schedule.topoTailLongestDist_sinkNode_eq_makespan
    [Finite O] [Nonempty O] [DecidableEq O] {I : FJSInstance O F} {S : Schedule O F}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.digraph I).IsAcyclic)
    {U : List (Bool ⊕ O)} (hU : (S.digraph I).IsTopologicalOrder U) :
    (S.digraph I).topoTailLongestDist (S.vertexWeight I) sourceNode U sinkNode =
      ((S.makespan I hprec hacyc : ℤ) : WithBot ℤ) := by
  rw [S.coe_makespan I hprec hacyc]
  exact Digraph.topoTailLongestDist_eq_longestWalkWeight hacyc (S.vertexWeight I) sourceNode hU
    (S.vertexWeight_sinkNode I)

end Schedules

end Papers.arxiv_2403_16787
