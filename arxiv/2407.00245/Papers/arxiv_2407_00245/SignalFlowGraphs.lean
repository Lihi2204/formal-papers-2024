module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, Leo Lobski, Fabio
   Zanasi, "Learning Closed Signal Flow Graphs", arXiv:2407.00245,
   https://arxiv.org/abs/2407.00245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2407_00245.WeightedAutomata

import Cslib.Foundations.Relation.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Signal Flow Graphs and Closed Signal Flow Graphs (cSFGs)

Formalizes Section 2.2 (`main.tex:86-100`) of *Learning Closed Signal Flow Graphs*
(`arXiv:2407.00245`): signal flow graphs, closed signal flow graphs, their
unique operational and equational stream semantics, and the reduction from any cSFG to a finite
linear recurrence bounded by its register count.

## Main definitions

* `Papers.arxiv_2407_00245.SFGLabel`: vertex labels (`input`, `output`, `adder`, `copier`,
  `mul a`, `reg a`) from `main.tex:90-92`.
* `Papers.arxiv_2407_00245.SignalFlowGraph`: finite directed multigraph with exact generator
  degree invariants and the cycle-through-register feedback invariant (`main.tex:90`).
* `Papers.arxiv_2407_00245.ClosedSFG`: Definition (`\label{cSFGs}`, `main.tex:97-100`) of an
  SFG with no inputs and exactly one output.
* `Papers.arxiv_2407_00245.ClosedSFG.IsSemantics`, `ClosedSFG.evalVertex`, and
  `ClosedSFG.stream`: exact operational and equational stream semantics (`main.tex:92-93, 247`).

## Main results

* `SignalFlowGraph.wellFounded_nonRegDep`: acyclicity of same-step dependencies in any finite SFG.
* `ClosedSFG.isSemantics_evalVertex` and `ClosedSFG.evalVertex_unique`: existence and uniqueness
  of the stream assignment solving the local cSFG equations.
* `ClosedSFG.isRationalStream_of_csfg` and `ClosedSFG.rationalOrder_le_numRegisters`: every cSFG
  implements a rational stream of order at most its number of registers.
-/

public section

namespace Papers.arxiv_2407_00245

universe u v w

/-- Vertex labels of a signal flow graph over a field `k` (`main.tex:90-92`): inputs, outputs,
adders (`+`), copiers (`c`), scalar multipliers (`a`), and delay registers (`x_a`). -/
inductive SFGLabel (k : Type u)
  | input
  | output
  | adder
  | copier
  | mul (a : k)
  | reg (a : k)

/-- Predicate indicating whether an SFG vertex label is a delay register `x_a`. -/
@[expose]
def SFGLabel.isReg {k : Type u} : SFGLabel k → Bool
  | .reg _ => true
  | _ => false

@[simp]
theorem SFGLabel.isReg_input {k : Type u} : (SFGLabel.input : SFGLabel k).isReg = false := by
  rfl

@[simp]
theorem SFGLabel.isReg_output {k : Type u} : (SFGLabel.output : SFGLabel k).isReg = false := by
  rfl

@[simp]
theorem SFGLabel.isReg_adder {k : Type u} : (SFGLabel.adder : SFGLabel k).isReg = false := by
  rfl

@[simp]
theorem SFGLabel.isReg_copier {k : Type u} : (SFGLabel.copier : SFGLabel k).isReg = false := by
  rfl

@[simp]
theorem SFGLabel.isReg_mul {k : Type u} (a : k) : (SFGLabel.mul a).isReg = false := by
  rfl

@[simp]
theorem SFGLabel.isReg_reg {k : Type u} (a : k) : (SFGLabel.reg a).isReg = true := by
  rfl

/-- A finite signal flow graph (SFG) over a scalar type `k` on vertex type `V` and edge type `E`
(`main.tex:90-92`). Every vertex satisfies the exact in-degree and out-degree constraints of its
label, and every directed cycle passes through at least one register (`x_a`) vertex. -/
@[ext]
structure SignalFlowGraph (k : Type u) (V : Type v) (E : Type w) where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Target vertex of each directed edge. -/
  tgt : E → V
  /-- Label attached to each vertex. -/
  label : V → SFGLabel k
  /-- Exact generator in-degree and out-degree constraints (`main.tex:90`). -/
  deg_spec : ∀ v : V,
    match label v with
    | .input => (∀ e : E, tgt e ≠ v) ∧ ∃ e : E, src e = v
    | .output => (∃! e : E, tgt e = v) ∧ ∀ e : E, src e ≠ v
    | .adder => (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ tgt e₁ = v ∧ tgt e₂ = v) ∧ ∃! e : E, src e = v
    | .copier => (∃! e : E, tgt e = v) ∧ ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ = v ∧ src e₂ = v
    | .mul _ => (∃! e : E, tgt e = v) ∧ ∃! e : E, src e = v
    | .reg _ => (∃! e : E, tgt e = v) ∧ ∃! e : E, src e = v
  /-- Every directed cycle passes through at least one register vertex (`main.tex:90`). -/
  no_nonReg_cycle : ∀ (m : ℕ) (hm : 0 < m) (p : Fin m → E),
    (∀ i : Fin m, tgt (p i) = src (p ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) →
    ∃ i : Fin m, (label (tgt (p i))).isReg = true

/-- **Definition (`\label{cSFGs}`, `main.tex:97-100`)**: a closed signal flow graph (cSFG) is an
SFG with no inputs and exactly one output. -/
@[ext]
structure ClosedSFG (k : Type u) (V : Type v) (E : Type w) extends SignalFlowGraph k V E where
  /-- A cSFG has no input vertices. -/
  no_inputs : ∀ v : V, label v ≠ .input
  /-- A cSFG has a unique output vertex. -/
  existsUnique_output : ∃! v : V, label v = .output

namespace SignalFlowGraph

variable {k : Type u} {V : Type v} {E : Type w}

/-- Instantaneous (same-step) dependency relation: `u` feeds `v` via an edge and `v` is not a
register. -/
def nonRegDep (G : SignalFlowGraph k V E) (u v : V) : Prop :=
  ∃ e : E, G.src e = u ∧ G.tgt e = v ∧ (G.label v).isReg = false

private theorem transGen_nonRegDep_iff_path (G : SignalFlowGraph k V E) {u v : V}
    (h : Relation.TransGen G.nonRegDep u v) :
    ∃ (m : ℕ) (hm : 0 < m) (p : Fin m → E),
      G.src (p ⟨0, hm⟩) = u ∧
      G.tgt (p ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) = v ∧
      (∀ i : Fin m, (G.label (G.tgt (p i))).isReg = false) ∧
      ∀ (i : Fin m) (hi : i.1 + 1 < m), G.tgt (p i) = G.src (p ⟨i.1 + 1, hi⟩) := by
  induction h with
  | single hstep =>
    rcases hstep with ⟨e, hsrc, htgt, hnr⟩
    refine ⟨1, Nat.zero_lt_one, fun _ ↦ e, hsrc, htgt, fun _ ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [htgt] using hnr
    · omega
  | tail _ hstep ih =>
    rcases ih with ⟨m, hm, p, hstart, hend, hnrp, hchain⟩
    rcases hstep with ⟨e, hsrc, htgt, hnre⟩
    let p' : Fin (m + 1) → E := fun i ↦
      if hi : i.1 < m then p ⟨i.1, hi⟩ else e
    refine ⟨m + 1, Nat.succ_pos m, p', ?_, ?_, ?_, ?_⟩
    · simp only [p', hm, ↓reduceDIte]
      exact hstart
    · have hnot : ¬ m < m := Nat.lt_irrefl m
      simp only [p', Nat.add_sub_cancel, hnot, ↓reduceDIte]
      exact htgt
    · intro i
      by_cases hi : i.1 < m
      · simp only [p', hi, ↓reduceDIte]
        exact hnrp ⟨i.1, hi⟩
      · simp only [p', hi, ↓reduceDIte]
        simpa [htgt] using hnre
    · intro i hi
      by_cases him : i.1 + 1 < m
      · have hi0 : i.1 < m := by omega
        simp only [p', hi0, him, ↓reduceDIte]
        exact hchain ⟨i.1, hi0⟩ him
      · have hi0 : i.1 < m := by omega
        have heq : i.1 = m - 1 := by omega
        simp only [p', hi0, him, ↓reduceDIte]
        have hfin : (⟨i.1, hi0⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ :=
          Fin.ext heq
        rw [hfin, hend, hsrc]

/-- In any finite SFG, the same-step dependency relation `nonRegDep` is well-founded (acyclic). -/
theorem wellFounded_nonRegDep [Finite V] (G : SignalFlowGraph k V E) :
    WellFounded G.nonRegDep := by
  have hirrefl : Std.Irrefl (Relation.TransGen G.nonRegDep) := ⟨fun v hvv ↦ by
    rcases transGen_nonRegDep_iff_path G hvv with ⟨m, hm, p, hstart, hend, hnr, hchain⟩
    have hcyc : ∀ i : Fin m,
        G.tgt (p i) = G.src (p ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
      intro i
      by_cases hi : i.1 + 1 < m
      · have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hi
        have hfin : (⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨i.1 + 1, hi⟩ :=
          Fin.ext hmod
        rw [hfin]
        exact hchain i hi
      · have heq : i.1 = m - 1 := by omega
        have hmod : (i.1 + 1) % m = 0 := by
          have : i.1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        have hfin1 : i = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext heq
        have hfin2 : (⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hmod
        rw [hfin2, hfin1, hend, hstart]
    rcases G.no_nonReg_cycle m hm p hcyc with ⟨i, hreg⟩
    have hfalse := hnr i
    rw [hreg] at hfalse
    exact Bool.noConfusion hfalse⟩
  have hwfTrans : WellFounded (Relation.TransGen G.nonRegDep) :=
    Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.nonRegDep)
  exact WellFounded.ofTransGen hwfTrans

/-- Rank-function criterion for `no_nonReg_cycle`: if every edge into a non-register vertex
strictly increases `rank`, then every directed cycle passes through a register. -/
theorem noNonRegCycle_of_rank {src tgt : E → V} {label : V → SFGLabel k}
    (rank : V → ℕ)
    (hrank : ∀ e : E, (label (tgt e)).isReg = false → rank (src e) < rank (tgt e)) :
    ∀ (m : ℕ) (hm : 0 < m) (p : Fin m → E),
      (∀ i : Fin m, tgt (p i) = src (p ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) →
      ∃ i : Fin m, (label (tgt (p i))).isReg = true := by
  intro m hm p hcyc
  by_contra hno
  push Not at hno
  have hfalse : ∀ i : Fin m, (label (tgt (p i))).isReg = false := by
    intro i
    cases hb : (label (tgt (p i))).isReg
    · rfl
    · exact absurd hb (hno i)
  have hgrow : ∀ r : ℕ, rank (src (p ⟨0, hm⟩)) + r ≤
      rank (src (p ⟨r % m, Nat.mod_lt _ hm⟩)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt : rank (src (p ⟨r % m, Nat.mod_lt _ hm⟩)) <
          rank (tgt (p ⟨r % m, Nat.mod_lt _ hm⟩)) :=
        hrank (p ⟨r % m, Nat.mod_lt _ hm⟩) (hfalse ⟨r % m, Nat.mod_lt _ hm⟩)
      have hnext := hcyc ⟨r % m, Nat.mod_lt _ hm⟩
      have hmod : (r % m + 1) % m = (r + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hfin : (⟨(r % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(r + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
      rw [hfin] at hnext
      rw [hnext] at hlt
      omega
  have hcontra := hgrow m
  have hmod0 : m % m = 0 := Nat.mod_self m
  have hfin0 : (⟨m % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hmod0
  rw [hfin0] at hcontra
  omega

/-- Sum of `f (G.src e)` over all edges `e` entering vertex `v`. -/
noncomputable def inSum [AddCommMonoid k] [Fintype E] (G : SignalFlowGraph k V E)
    (f : V → k) (v : V) : k := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v), f (G.src e)

theorem inSum_congr [AddCommMonoid k] [Fintype E] (G : SignalFlowGraph k V E)
    {f g : V → k} {v : V} (h : ∀ e : E, G.tgt e = v → f (G.src e) = g (G.src e)) :
    G.inSum f v = G.inSum g v := by
  classical
  unfold inSum
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  exact h e he.2

theorem inSum_add [AddCommMonoid k] [Fintype E] (G : SignalFlowGraph k V E)
    (f g : V → k) (v : V) :
    G.inSum (f + g) v = G.inSum f v + G.inSum g v := by
  classical
  unfold inSum
  simp [Finset.sum_add_distrib]

theorem inSum_smul [Semiring k] [Fintype E] (G : SignalFlowGraph k V E)
    (c : k) (f : V → k) (v : V) :
    G.inSum (c • f) v = c * G.inSum f v := by
  classical
  unfold inSum
  simp [Finset.mul_sum]

/-- Explicit `Finset.filter` formula for `inSum` when `[DecidableEq V]` is available. -/
theorem inSum_eq_sum_filter [AddCommMonoid k] [Fintype E] [DecidableEq V]
    (G : SignalFlowGraph k V E) (f : V → k) (v : V) :
    G.inSum f v = ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v), f (G.src e) := by
  classical
  unfold inSum
  congr 1
  ext e
  simp

/-- When `v` has a unique incoming edge `e₀`, `G.inSum f v = f (G.src e₀)`. -/
theorem inSum_eq_of_unique [AddCommMonoid k] [Fintype E] (G : SignalFlowGraph k V E)
    (f : V → k) {v : V} {e₀ : E} (huniq : ∀ e : E, G.tgt e = v ↔ e = e₀) :
    G.inSum f v = f (G.src e₀) := by
  classical
  unfold inSum
  have hfilt : Finset.univ.filter (fun e : E ↦ G.tgt e = v) = {e₀} := by
    ext e
    simp [huniq]
  rw [hfilt, Finset.sum_singleton]

end SignalFlowGraph

namespace ClosedSFG

section Semantics

variable {k : Type u} {V : Type v} {E : Type w}

/-- The unique output vertex of a closed signal flow graph (`main.tex:99`). -/
noncomputable def outVertex (G : ClosedSFG k V E) : V :=
  G.existsUnique_output.choose

theorem outVertex_label (G : ClosedSFG k V E) : G.label G.outVertex = .output :=
  G.existsUnique_output.choose_spec.1

theorem eq_outVertex_of_label (G : ClosedSFG k V E) {v : V} (hv : G.label v = .output) :
    v = G.outVertex :=
  G.existsUnique_output.choose_spec.2 v hv

/-- Register vertices of a closed signal flow graph. -/
abbrev RegVertex (G : ClosedSFG k V E) : Type v :=
  { v : V // (G.label v).isReg = true }

/-- Number of delay registers in a finite closed signal flow graph. -/
noncomputable def numRegisters [Fintype V] (G : ClosedSFG k V E) : ℕ := by
  classical
  exact Fintype.card G.RegVertex

/-- Computing `numRegisters` from an equivalence between `G.RegVertex` and a finite type `ι`. -/
theorem numRegisters_eq_card_of_equiv [Fintype V] (G : ClosedSFG k V E)
    {ι : Type*} [Fintype ι] (e : G.RegVertex ≃ ι) :
    G.numRegisters = Fintype.card ι := by
  classical
  unfold numRegisters
  exact Fintype.card_congr e

/-- Local equational semantics of a closed signal flow graph (`main.tex:92-93, 247`): at step `n`,
adders sum incoming values, copiers and the output forward their incoming value, multipliers scale
by `a`, and each register `x_a` outputs `a` at step `0` and its previous incoming value at step
`n + 1`. -/
def IsSemantics [Semiring k] [Fintype E] (G : ClosedSFG k V E) (val : V → ℕ → k) : Prop :=
  ∀ (v : V) (n : ℕ),
    match G.label v with
    | .input => False
    | .output => val v n = G.inSum (fun u ↦ val u n) v
    | .adder => val v n = G.inSum (fun u ↦ val u n) v
    | .copier => val v n = G.inSum (fun u ↦ val u n) v
    | .mul a => val v n = a * G.inSum (fun u ↦ val u n) v
    | .reg a => match n with
        | 0 => val v 0 = a
        | m + 1 => val v (m + 1) = G.inSum (fun u ↦ val u m) v

/-- Characterization of `ClosedSFG.IsSemantics` by local vertex equations. -/
theorem isSemantics_iff [Semiring k] [Fintype E] (G : ClosedSFG k V E) (val : V → ℕ → k) :
    G.IsSemantics val ↔
      ∀ (v : V) (n : ℕ),
        match G.label v with
        | .input => False
        | .output => val v n = G.inSum (fun u ↦ val u n) v
        | .adder => val v n = G.inSum (fun u ↦ val u n) v
        | .copier => val v n = G.inSum (fun u ↦ val u n) v
        | .mul a => val v n = a * G.inSum (fun u ↦ val u n) v
        | .reg a => match n with
            | 0 => val v 0 = a
            | m + 1 => val v (m + 1) = G.inSum (fun u ↦ val u m) v := by
  rfl

/-- Single-step combinational evaluation given the current register outputs `regVal`. -/
noncomputable def evalStep [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (regVal : V → k) : V → k := by
  classical
  exact G.wellFounded_nonRegDep.fix fun v rec ↦
    match h : G.label v with
    | .input => absurd h (G.no_inputs v)
    | .reg _ => regVal v
    | .output =>
      ∑ e : E, if he : G.tgt e = v then
        rec (G.src e) ⟨e, rfl, he, by rw [h]; rfl⟩ else 0
    | .adder =>
      ∑ e : E, if he : G.tgt e = v then
        rec (G.src e) ⟨e, rfl, he, by rw [h]; rfl⟩ else 0
    | .copier =>
      ∑ e : E, if he : G.tgt e = v then
        rec (G.src e) ⟨e, rfl, he, by rw [h]; rfl⟩ else 0
    | .mul a =>
      a * ∑ e : E, if he : G.tgt e = v then
        rec (G.src e) ⟨e, rfl, he, by rw [h]; rfl⟩ else 0

private theorem evalStep_unfold_reg [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (regVal : V → k) {v : V} {a : k} (hv : G.label v = .reg a) :
    G.evalStep regVal v = regVal v := by
  classical
  unfold evalStep
  rw [WellFounded.fix_eq]
  split
  · exfalso; exact G.no_inputs v ‹_›
  · rfl
  all_goals simp_all

private theorem evalStep_sum_eq_inSum [Semiring k] [Fintype V] [Fintype E] [DecidableEq V]
    (G : ClosedSFG k V E) (regVal : V → k) (v : V) :
    (∑ e : E, if G.tgt e = v then G.evalStep regVal (G.src e) else 0) =
      G.inSum (G.evalStep regVal) v := by
  classical
  unfold SignalFlowGraph.inSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : G.tgt e = v <;> simp [h]

private theorem evalStep_unfold_output [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (regVal : V → k) {v : V} (hv : G.label v = .output) :
    G.evalStep regVal v = G.inSum (G.evalStep regVal) v := by
  classical
  have hsum := evalStep_sum_eq_inSum G regVal v
  unfold evalStep
  rw [WellFounded.fix_eq]
  split
  · exfalso; exact G.no_inputs v ‹_›
  · simp_all
  · simpa [evalStep] using hsum
  all_goals simp_all

private theorem evalStep_unfold_adder [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (regVal : V → k) {v : V} (hv : G.label v = .adder) :
    G.evalStep regVal v = G.inSum (G.evalStep regVal) v := by
  classical
  have hsum := evalStep_sum_eq_inSum G regVal v
  unfold evalStep
  rw [WellFounded.fix_eq]
  split
  · exfalso; exact G.no_inputs v ‹_›
  · simp_all
  · simp_all
  · simpa [evalStep] using hsum
  all_goals simp_all

private theorem evalStep_unfold_copier [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (regVal : V → k) {v : V} (hv : G.label v = .copier) :
    G.evalStep regVal v = G.inSum (G.evalStep regVal) v := by
  classical
  have hsum := evalStep_sum_eq_inSum G regVal v
  unfold evalStep
  rw [WellFounded.fix_eq]
  split
  · exfalso; exact G.no_inputs v ‹_›
  · simp_all
  · simp_all
  · simp_all
  · simpa [evalStep] using hsum
  · simp_all

private theorem evalStep_unfold_mul [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (regVal : V → k) {v : V} {a : k} (hv : G.label v = .mul a) :
    G.evalStep regVal v = a * G.inSum (G.evalStep regVal) v := by
  classical
  have hsum := evalStep_sum_eq_inSum G regVal v
  unfold evalStep
  rw [WellFounded.fix_eq]
  split
  · exfalso; exact G.no_inputs v ‹_›
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · have ha : a = ‹k› := SFGLabel.mul.inj (by simp_all)
    subst ha
    simpa [evalStep] using congrArg (a * ·) hsum

/-- `evalStep` depends on `regVal` only at register vertices. -/
theorem evalStep_eq_of_eq_on_regs [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) {x y : V → k}
    (hxy : ∀ v : V, (G.label v).isReg = true → x v = y v) :
    G.evalStep x = G.evalStep y := by
  funext v
  refine G.wellFounded_nonRegDep.induction (C := fun v ↦ G.evalStep x v = G.evalStep y v)
    v fun v ih ↦ ?_
  cases hv : G.label v with
  | input => exact absurd hv (G.no_inputs v)
  | reg a =>
    rw [G.evalStep_unfold_reg x hv, G.evalStep_unfold_reg y hv]
    exact hxy v (by simp [hv, SFGLabel.isReg])
  | output =>
    rw [G.evalStep_unfold_output x hv, G.evalStep_unfold_output y hv]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | adder =>
    rw [G.evalStep_unfold_adder x hv, G.evalStep_unfold_adder y hv]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | copier =>
    rw [G.evalStep_unfold_copier x hv, G.evalStep_unfold_copier y hv]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | mul a =>
    rw [G.evalStep_unfold_mul x hv, G.evalStep_unfold_mul y hv]
    congr 1
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩

theorem evalStep_add [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (x y : V → k) :
    G.evalStep (x + y) = G.evalStep x + G.evalStep y := by
  funext v
  refine G.wellFounded_nonRegDep.induction
    (C := fun v ↦ G.evalStep (x + y) v = (G.evalStep x + G.evalStep y) v) v fun v ih ↦ ?_
  cases hv : G.label v with
  | input => exact absurd hv (G.no_inputs v)
  | reg a =>
    rw [G.evalStep_unfold_reg (x + y) hv, Pi.add_apply, Pi.add_apply, G.evalStep_unfold_reg x hv,
      G.evalStep_unfold_reg y hv]
  | output =>
    rw [G.evalStep_unfold_output (x + y) hv, Pi.add_apply,
      G.evalStep_unfold_output x hv, G.evalStep_unfold_output y hv, ← G.inSum_add]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | adder =>
    rw [G.evalStep_unfold_adder (x + y) hv, Pi.add_apply,
      G.evalStep_unfold_adder x hv, G.evalStep_unfold_adder y hv, ← G.inSum_add]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | copier =>
    rw [G.evalStep_unfold_copier (x + y) hv, Pi.add_apply,
      G.evalStep_unfold_copier x hv, G.evalStep_unfold_copier y hv, ← G.inSum_add]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | mul a =>
    rw [G.evalStep_unfold_mul (x + y) hv, Pi.add_apply,
      G.evalStep_unfold_mul x hv, G.evalStep_unfold_mul y hv, ← mul_add, ← G.inSum_add]
    congr 1
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩

theorem evalStep_smul [CommSemiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (c : k) (x : V → k) :
    G.evalStep (c • x) = c • G.evalStep x := by
  funext v
  refine G.wellFounded_nonRegDep.induction
    (C := fun v ↦ G.evalStep (c • x) v = (c • G.evalStep x) v) v fun v ih ↦ ?_
  cases hv : G.label v with
  | input => exact absurd hv (G.no_inputs v)
  | reg a =>
    rw [G.evalStep_unfold_reg (c • x) hv, Pi.smul_apply, Pi.smul_apply, G.evalStep_unfold_reg x hv]
  | output =>
    rw [G.evalStep_unfold_output (c • x) hv, Pi.smul_apply, smul_eq_mul,
      G.evalStep_unfold_output x hv, ← G.inSum_smul]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | adder =>
    rw [G.evalStep_unfold_adder (c • x) hv, Pi.smul_apply, smul_eq_mul,
      G.evalStep_unfold_adder x hv, ← G.inSum_smul]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | copier =>
    rw [G.evalStep_unfold_copier (c • x) hv, Pi.smul_apply, smul_eq_mul,
      G.evalStep_unfold_copier x hv, ← G.inSum_smul]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  | mul a =>
    rw [G.evalStep_unfold_mul (c • x) hv, Pi.smul_apply, smul_eq_mul,
      G.evalStep_unfold_mul x hv, ← mul_assoc, mul_comm c a, mul_assoc]
    congr 1
    rw [← G.inSum_smul]
    exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩

/-- Initial register values vector of a closed signal flow graph. -/
def regInitVec [Zero k] (G : ClosedSFG k V E) : V → k :=
  fun v ↦ match G.label v with
    | .reg a => a
    | _ => 0

/-- Next register values computed from the current step's vertex outputs. -/
noncomputable def nextRegVec [AddCommMonoid k] [Fintype E]
    (G : ClosedSFG k V E) (cur : V → k) : V → k :=
  fun v ↦ match G.label v with
    | .reg _ => G.inSum cur v
    | _ => 0

/-- Step-by-step vertex evaluation state `evalState n : V → k` of a closed SFG (`main.tex:92`). -/
noncomputable def evalState [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) : ℕ → (V → k)
  | 0 => G.evalStep G.regInitVec
  | n + 1 => G.evalStep (G.nextRegVec (G.evalState n))

/-- The stream produced at vertex `v` of a closed SFG. -/
noncomputable def evalVertex [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) (v : V) : ℕ → k :=
  fun n ↦ G.evalState n v

/-- The output stream implemented by a closed SFG (`main.tex:92, 99`). -/
noncomputable def stream [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) : ℕ → k :=
  G.evalVertex G.outVertex

/-- Evaluation of the output stream of a closed SFG at any vertex equal to `G.outVertex`. -/
theorem stream_eq_evalVertex [Semiring k] [Fintype V] [Fintype E]
    (G : ClosedSFG k V E) {v : V} (hv : G.label v = .output) :
    G.stream = G.evalVertex v := by
  unfold stream
  rw [G.eq_outVertex_of_label hv]

/-- `G.evalVertex` satisfies all local vertex semantic equations `G.IsSemantics`. -/
theorem isSemantics_evalVertex [Semiring k] [Fintype V] [Fintype E] (G : ClosedSFG k V E) :
    G.IsSemantics G.evalVertex := by
  intro v n
  cases hv : G.label v with
  | input => exact absurd hv (G.no_inputs v)
  | output =>
    cases n with
    | zero => exact G.evalStep_unfold_output G.regInitVec hv
    | succ m => exact G.evalStep_unfold_output (G.nextRegVec (G.evalState m)) hv
  | adder =>
    cases n with
    | zero => exact G.evalStep_unfold_adder G.regInitVec hv
    | succ m => exact G.evalStep_unfold_adder (G.nextRegVec (G.evalState m)) hv
  | copier =>
    cases n with
    | zero => exact G.evalStep_unfold_copier G.regInitVec hv
    | succ m => exact G.evalStep_unfold_copier (G.nextRegVec (G.evalState m)) hv
  | mul a =>
    cases n with
    | zero => exact G.evalStep_unfold_mul G.regInitVec hv
    | succ m => exact G.evalStep_unfold_mul (G.nextRegVec (G.evalState m)) hv
  | reg a =>
    cases n with
    | zero =>
      change G.evalStep G.regInitVec v = a
      rw [G.evalStep_unfold_reg G.regInitVec hv]
      simp [regInitVec, hv]
    | succ m =>
      change G.evalStep (G.nextRegVec (G.evalState m)) v = G.inSum (fun u ↦ G.evalState m u) v
      rw [G.evalStep_unfold_reg _ hv]
      simp [nextRegVec, hv]

/-- Uniqueness of cSFG semantics: any stream assignment solving `G.IsSemantics` equals
`G.evalVertex`. -/
theorem evalVertex_unique [Semiring k] [Fintype V] [Fintype E] (G : ClosedSFG k V E)
    {val : V → ℕ → k} (hval : G.IsSemantics val) :
    val = G.evalVertex := by
  have hstep : ∀ n v, val v n = G.evalVertex v n := by
    intro n
    induction n with
    | zero =>
      intro v
      refine G.wellFounded_nonRegDep.induction (C := fun v ↦ val v 0 = G.evalVertex v 0)
        v fun v ih ↦ ?_
      have h1 := hval v 0
      have h2 := G.isSemantics_evalVertex v 0
      cases hv : G.label v with
      | input => exact absurd hv (G.no_inputs v)
      | reg a =>
        simp only [hv] at h1 h2
        rw [h1, h2]
      | output =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
      | adder =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
      | copier =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
      | mul a =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        congr 1
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
    | succ m ihm =>
      intro v
      refine G.wellFounded_nonRegDep.induction
        (C := fun v ↦ val v (m + 1) = G.evalVertex v (m + 1)) v fun v ih ↦ ?_
      have h1 := hval v (m + 1)
      have h2 := G.isSemantics_evalVertex v (m + 1)
      cases hv : G.label v with
      | input => exact absurd hv (G.no_inputs v)
      | reg a =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        exact G.inSum_congr fun e _ ↦ ihm (G.src e)
      | output =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
      | adder =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
      | copier =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
      | mul a =>
        simp only [hv] at h1 h2
        rw [h1, h2]
        congr 1
        exact G.inSum_congr fun e he ↦ ih (G.src e) ⟨e, rfl, he, by simp [hv, SFGLabel.isReg]⟩
  funext v n
  exact hstep n v

end Semantics

section LinearEvolution

variable {k : Type u} {V : Type v} {E : Type w} [Field k] [Fintype V] [Fintype E]

/-- Every closed signal flow graph implements a stream satisfying a linear recurrence of order
equal to its number of registers `G.numRegisters`. -/
theorem exists_linearRecurrence_of_csfg (G : ClosedSFG k V E) :
    ∃ Erec : LinearRecurrence k, Erec.order = G.numRegisters ∧ Erec.IsSolution G.stream := by
  classical
  let extend : (G.RegVertex → k) →ₗ[k] (V → k) :=
    { toFun := fun x v ↦ if hv : (G.label v).isReg = true then x ⟨v, hv⟩ else 0
      map_add' := fun x y ↦ by
        funext v
        by_cases h : (G.label v).isReg = true <;> simp [h]
      map_smul' := fun c x ↦ by
        funext v
        by_cases h : (G.label v).isReg = true <;> simp [h] }
  let evalLin : (V → k) →ₗ[k] (V → k) :=
    { toFun := G.evalStep
      map_add' := G.evalStep_add
      map_smul' := G.evalStep_smul }
  let nextLin : (V → k) →ₗ[k] (V → k) :=
    { toFun := G.nextRegVec
      map_add' := fun x y ↦ by
        funext v
        simp only [nextRegVec, Pi.add_apply]
        cases G.label v <;> simp [SignalFlowGraph.inSum_add]
      map_smul' := fun c x ↦ by
        funext v
        simp only [nextRegVec, Pi.smul_apply, smul_eq_mul]
        cases G.label v <;> simp [SignalFlowGraph.inSum_smul] }
  let restrict : (V → k) →ₗ[k] (G.RegVertex → k) :=
    { toFun := fun x r ↦ x r.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let stepLin : (G.RegVertex → k) →ₗ[k] (G.RegVertex → k) :=
    restrict.comp (nextLin.comp (evalLin.comp extend))
  let outLin : (G.RegVertex → k) →ₗ[k] k :=
    (LinearMap.proj G.outVertex).comp (evalLin.comp extend)
  let initR : G.RegVertex → k := restrict G.regInitVec
  let A : Matrix G.RegVertex G.RegVertex k := LinearMap.toMatrix' stepLin
  have hstate : ∀ n : ℕ, G.evalState n = evalLin (extend (Matrix.mulVec (A ^ n) initR)) := by
    intro n
    induction n with
    | zero =>
      simp only [evalState, pow_zero, Matrix.one_mulVec, evalLin, LinearMap.coe_mk,
        AddHom.coe_mk]
      refine G.evalStep_eq_of_eq_on_regs fun v hv ↦ ?_
      simp [extend, initR, restrict, hv]
    | succ n ih =>
      have hmul : Matrix.mulVec (A ^ (n + 1)) initR = stepLin (Matrix.mulVec (A ^ n) initR) := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        change Matrix.toLin' A (Matrix.mulVec (A ^ n) initR) = _
        rw [Matrix.toLin'_toMatrix']
      rw [hmul]
      change G.evalStep (G.nextRegVec (G.evalState n)) = _
      rw [ih]
      refine G.evalStep_eq_of_eq_on_regs fun v hv ↦ ?_
      simp [extend, stepLin, restrict, nextLin, evalLin, hv]
  have hstream : ∀ n : ℕ, G.stream n = outLin (Matrix.mulVec (A ^ n) initR) := by
    intro n
    change G.evalState n G.outVertex = _
    rw [hstate n]
    rfl
  set d := Fintype.card G.RegVertex
  have hd : d = G.numRegisters := by
    unfold numRegisters
    congr 1
  set P := A.charpoly
  have hdeg : P.natDegree = d := Matrix.charpoly_natDegree_eq_dim A
  have hmonic : P.Monic := Matrix.charpoly_monic A
  have hch : Polynomial.aeval A P = 0 := Matrix.aeval_self_charpoly A
  have hpow : A ^ d = ∑ i : Fin d, (-P.coeff i.1) • A ^ i.1 := by
    have hexpand :
        Polynomial.aeval A P =
          (∑ i ∈ Finset.range d, P.coeff i • A ^ i) + A ^ d := by
      rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ,
        ← hdeg, hmonic.coeff_natDegree, one_smul]
    rw [hexpand] at hch
    have hneg : A ^ d = -(∑ i ∈ Finset.range d, P.coeff i • A ^ i) :=
      eq_neg_of_add_eq_zero_right hch
    rw [hneg, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_smul]
  refine ⟨⟨d, fun i ↦ -P.coeff i.1⟩, hd, fun n ↦ ?_⟩
  change G.stream (n + d) = ∑ i : Fin d, (-P.coeff i.1) * G.stream (n + i.1)
  rw [hstream (n + d), pow_add, hpow, Finset.mul_sum, Matrix.sum_mulVec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec, map_smul, smul_eq_mul, ← pow_add, ← hstream (n + i.1)]

/-- Every closed signal flow graph implements a rational stream (`main.tex:104-106`, `⇐`). -/
theorem isRationalStream_of_csfg (G : ClosedSFG k V E) : IsRationalStream G.stream := by
  rcases G.exists_linearRecurrence_of_csfg with ⟨Erec, _, hsol⟩
  exact isRationalStream_of_linearRecurrence hsol

/-- Register-count lower bound: any closed signal flow graph implementing `σ` has at least
`rationalOrder σ` registers (`main.tex:264`). -/
theorem rationalOrder_le_numRegisters (G : ClosedSFG k V E) :
    rationalOrder G.stream ≤ G.numRegisters := by
  rcases G.exists_linearRecurrence_of_csfg with ⟨Erec, hord, hsol⟩
  simpa [hord] using rationalOrder_le_of_isSolution hsol

end LinearEvolution

end ClosedSFG

end Papers.arxiv_2407_00245
