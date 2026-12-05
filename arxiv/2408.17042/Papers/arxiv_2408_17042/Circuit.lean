module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Sun, Yihong Zhang, Haobin Ni,
   "E-Graphs as Circuits, and Optimal Extraction via Treewidth", arXiv:2408.17042,
   https://arxiv.org/abs/2408.17042. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Weighted Cyclic Monotone Circuits

This module formalizes Section 2 (circuit definitions and semantics) of
"E-Graphs as Circuits, and Optimal Extraction via Treewidth" (`arXiv:2408.17042`,
`main.tex:153-177`).

## Main definitions

* `Papers.arxiv_2408_17042.GateType`: monotone Boolean gate types (`and`, `or`).
* `Papers.arxiv_2408_17042.WeightedCircuit`: a weighted cyclic monotone circuit
  `G = (V, E, V_out, g, c)` over a `Digraph V`.
* `Papers.arxiv_2408_17042.WeightedCircuit.IsValidEval`, `IsSatisfyingEval`,
  `IsMinimalSatisfyingEval`, `IsAcyclicEval`, `evalCost`, `IsOptimalAcyclicEval`:
  circuit evaluation semantics (Definition 2.2, `main.tex:159-164`).

## Main results

* `Papers.arxiv_2408_17042.WeightedCircuit.acyclic_eval_eq_of_eq_on_inputs`:
  Proposition 2.3 (`main.tex:168-177`): on a finite circuit, an acyclic valid evaluation
  is uniquely determined by its values on the inputs.
* `Papers.arxiv_2408_17042.WeightedCircuit.exists_minimalSatisfyingEval_le`:
  every acyclic satisfying evaluation on a finite circuit dominates a minimal acyclic
  satisfying evaluation, of no greater cost when input costs are nonnegative.
-/

public section

namespace Papers.arxiv_2408_17042

/-- Gate types of a monotone Boolean circuit (`AND` or `OR`). -/
inductive GateType : Type
  | and : GateType
  | or : GateType
  deriving DecidableEq, Repr

namespace GateType

/-- Swap `AND` and `OR`. -/
@[expose] def swap : GateType → GateType
  | .and => .or
  | .or => .and

@[simp] theorem swap_and : GateType.and.swap = .or := rfl

@[simp] theorem swap_or : GateType.or.swap = .and := rfl

@[simp] theorem swap_swap (g : GateType) : g.swap.swap = g := by
  cases g <;> rfl

end GateType

/-- A weighted cyclic monotone circuit `G = (V, E, V_out, g, c)` (Definition 2.1,
`main.tex:153-155`). The input set `V_in` consists of all vertices of in-degree `0`;
`gate` determines the gate type on `V \ V_in`, and `cost` assigns real costs on `V_in`. -/
@[ext]
structure WeightedCircuit (V : Type*) where
  /-- The underlying directed graph `(V, E)`. -/
  graph : Digraph V
  /-- The set of output vertices `V_out ⊆ V`. -/
  outputs : Set V
  /-- The gate type function (`AND` or `OR`) on non-input vertices `V \ V_in`. -/
  gate : V → GateType
  /-- The real cost function on input vertices `V_in`. -/
  cost : V → ℝ

namespace WeightedCircuit

variable {V : Type*}

/-- A vertex `v` is an input of `G` if it has in-degree `0` in `G.graph`. -/
def IsInput (G : WeightedCircuit V) (v : V) : Prop :=
  ∀ w : V, ¬ G.graph.Adj w v

/-- The set `V_in ⊆ V` of input vertices of `G`. -/
def inputs (G : WeightedCircuit V) : Set V :=
  {v : V | G.IsInput v}

theorem mem_inputs_iff (G : WeightedCircuit V) {v : V} :
    v ∈ G.inputs ↔ ∀ w : V, ¬ G.graph.Adj w v :=
  Iff.rfl

theorem isInput_iff (G : WeightedCircuit V) {v : V} :
    G.IsInput v ↔ ∀ w : V, ¬ G.graph.Adj w v :=
  Iff.rfl

theorem not_isInput_iff (G : WeightedCircuit V) {v : V} :
    ¬ G.IsInput v ↔ ∃ w : V, G.graph.Adj w v := by
  simp only [IsInput, not_forall, not_not]

/-- The cost `c(U) = ∑ u ∈ U, c(u)` of a finite set of vertices `U`. -/
def setCost (G : WeightedCircuit V) (U : Finset V) : ℝ :=
  ∑ u ∈ U, G.cost u

/-- The cost of an evaluation `α : V → Bool`, defined as the sum of `G.cost u` over all
input vertices `u ∈ V_in` with `α u = true`. -/
noncomputable def evalCost [Fintype V] (G : WeightedCircuit V) (α : V → Bool) : ℝ := by
  classical
  exact ∑ u : V, if G.IsInput u ∧ α u = true then G.cost u else 0

theorem evalCost_eq_sum_ite [Fintype V] (G : WeightedCircuit V) (α : V → Bool)
    [DecidablePred fun u : V ↦ G.IsInput u ∧ α u = true] :
    G.evalCost α =
      ∑ u : V, if G.IsInput u ∧ α u = true then G.cost u else 0 := by
  classical
  unfold evalCost
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : G.IsInput u ∧ α u = true <;> simp [h]

theorem evalCost_eq_sum_filter [Fintype V] (G : WeightedCircuit V) (α : V → Bool)
    [DecidablePred fun u : V ↦ G.IsInput u ∧ α u = true] :
    G.evalCost α =
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.IsInput u ∧ α u = true), G.cost u := by
  rw [evalCost_eq_sum_ite, Finset.sum_filter]

theorem evalCost_eq_setCost [Fintype V] (G : WeightedCircuit V) (α : V → Bool)
    [DecidablePred fun u : V ↦ G.IsInput u ∧ α u = true] :
    G.evalCost α =
      G.setCost (Finset.univ.filter (fun u : V ↦ G.IsInput u ∧ α u = true)) :=
  G.evalCost_eq_sum_filter α

theorem evalCost_le_of_imp [Fintype V] (G : WeightedCircuit V) {α β : V → Bool}
    (hcost : ∀ u, G.IsInput u → 0 ≤ G.cost u)
    (hle : ∀ u, G.IsInput u → α u = true → β u = true) :
    G.evalCost α ≤ G.evalCost β := by
  classical
  unfold evalCost
  refine Finset.sum_le_sum fun u _ ↦ ?_
  split_ifs with ha hb hb
  · exact le_rfl
  · exact absurd ⟨ha.1, hle u ha.1 ha.2⟩ hb
  · exact hcost u hb.1
  · exact le_rfl

theorem evalCost_congr [Fintype V] (G : WeightedCircuit V) {α β : V → Bool}
    (h : ∀ u, G.IsInput u → α u = β u) :
    G.evalCost α = G.evalCost β := by
  classical
  unfold evalCost
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hin : G.IsInput u
  · simp [hin, h u hin]
  · simp [hin]

/-- The set of vertices evaluated to `true` by `α`. -/
def trueSet (α : V → Bool) : Set V :=
  {u : V | α u = true}

theorem mem_trueSet_iff {α : V → Bool} {u : V} : u ∈ trueSet α ↔ α u = true :=
  Iff.rfl

/-- Restriction `α|_A` setting `α` to `false` outside `A` (Definition 2.2, `main.tex:161`). -/
noncomputable def evalRestrict (α : V → Bool) (A : Set V) : V → Bool := by
  classical
  exact fun u ↦ if u ∈ A then α u else false

theorem evalRestrict_of_mem {α : V → Bool} {A : Set V} {u : V} (hu : u ∈ A) :
    evalRestrict α A u = α u := by
  classical
  simp [evalRestrict, hu]

theorem evalRestrict_of_notMem {α : V → Bool} {A : Set V} {u : V} (hu : u ∉ A) :
    evalRestrict α A u = false := by
  classical
  simp [evalRestrict, hu]

theorem evalRestrict_eq_true_iff {α : V → Bool} {A : Set V} {u : V} :
    evalRestrict α A u = true ↔ u ∈ A ∧ α u = true := by
  classical
  by_cases hu : u ∈ A <;> simp [evalRestrict, hu]

theorem trueSet_evalRestrict (α : V → Bool) (A : Set V) :
    trueSet (evalRestrict α A) = A ∩ trueSet α := by
  ext u
  exact evalRestrict_eq_true_iff

theorem evalRestrict_evalRestrict (α : V → Bool) (A B : Set V) :
    evalRestrict (evalRestrict α A) B = evalRestrict α (B ∩ A) := by
  classical
  funext u
  by_cases hB : u ∈ B <;> by_cases hA : u ∈ A <;> simp [evalRestrict, hB, hA]

/-- Local gate-validity condition at a single vertex `u` (Definition 2.2, `main.tex:160`):
if `u ∉ V_in`, then `α u` equals the Boolean operation `G.gate u` applied to the in-neighbors
of `u`. -/
def IsValidAt (G : WeightedCircuit V) (α : V → Bool) (u : V) : Prop :=
  ¬ G.IsInput u →
    (α u = true ↔
      match G.gate u with
      | .and => ∀ v : V, G.graph.Adj v u → α v = true
      | .or => ∃ v : V, G.graph.Adj v u ∧ α v = true)

/-- A total evaluation `α : V → Bool` is valid for `G` if every non-input gate evaluates
consistently with its in-neighbors (Definition 2.2, `main.tex:160`). -/
def IsValidEval (G : WeightedCircuit V) (α : V → Bool) : Prop :=
  ∀ u : V, G.IsValidAt α u

theorem isValidAt_iff (G : WeightedCircuit V) (α : V → Bool) (u : V) :
    G.IsValidAt α u ↔
      (¬ G.IsInput u →
        (α u = true ↔
          match G.gate u with
          | .and => ∀ v : V, G.graph.Adj v u → α v = true
          | .or => ∃ v : V, G.graph.Adj v u ∧ α v = true)) :=
  Iff.rfl

theorem isValidEval_iff (G : WeightedCircuit V) (α : V → Bool) :
    G.IsValidEval α ↔ ∀ u : V, G.IsValidAt α u :=
  Iff.rfl

theorem IsValidEval.and_iff {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsValidEval α) {u : V} (hu : ¬ G.IsInput u) (hg : G.gate u = .and) :
    α u = true ↔ ∀ v : V, G.graph.Adj v u → α v = true := by
  have hvalid := h u hu
  rwa [hg] at hvalid

theorem IsValidEval.or_iff {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsValidEval α) {u : V} (hu : ¬ G.IsInput u) (hg : G.gate u = .or) :
    α u = true ↔ ∃ v : V, G.graph.Adj v u ∧ α v = true := by
  have hvalid := h u hu
  rwa [hg] at hvalid

theorem IsValidEval.exists_in_true {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsValidEval α) {u : V} (hu : ¬ G.IsInput u) (hα : α u = true) :
    ∃ v : V, G.graph.Adj v u ∧ α v = true := by
  cases hg : G.gate u with
  | and =>
    obtain ⟨v, hv⟩ := (G.not_isInput_iff).mp hu
    exact ⟨v, hv, ((h.and_iff hu hg).mp hα) v hv⟩
  | or =>
    exact (h.or_iff hu hg).mp hα

/-- `α` satisfies the output requirement of `G` if `α u = true` for all `u ∈ G.outputs`. -/
def Satisfies (G : WeightedCircuit V) (α : V → Bool) : Prop :=
  ∀ u ∈ G.outputs, α u = true

theorem satisfies_iff (G : WeightedCircuit V) (α : V → Bool) :
    G.Satisfies α ↔ ∀ u ∈ G.outputs, α u = true :=
  Iff.rfl

/-- `α` is a valid satisfying evaluation of `G` (Definition 2.2, `main.tex:160`). -/
def IsSatisfyingEval (G : WeightedCircuit V) (α : V → Bool) : Prop :=
  G.IsValidEval α ∧ G.Satisfies α

theorem isSatisfyingEval_iff (G : WeightedCircuit V) (α : V → Bool) :
    G.IsSatisfyingEval α ↔ G.IsValidEval α ∧ G.Satisfies α :=
  Iff.rfl

theorem IsSatisfyingEval.valid {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsSatisfyingEval α) : G.IsValidEval α :=
  h.1

theorem IsSatisfyingEval.satisfies {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsSatisfyingEval α) : G.Satisfies α :=
  h.2

/-- `α` minimally satisfies `G` if it is a valid satisfying evaluation and no strict subset
`A ⊂ {u | α u = true}` yields a valid satisfying evaluation `α|_A` (Definition 2.2,
`main.tex:160-163`). -/
def IsMinimalSatisfyingEval (G : WeightedCircuit V) (α : V → Bool) : Prop :=
  G.IsSatisfyingEval α ∧
    ∀ A : Set V, A ⊂ trueSet α → ¬ G.IsSatisfyingEval (evalRestrict α A)

theorem isMinimalSatisfyingEval_iff (G : WeightedCircuit V) (α : V → Bool) :
    G.IsMinimalSatisfyingEval α ↔
      G.IsSatisfyingEval α ∧
        ∀ A : Set V, A ⊂ trueSet α → ¬ G.IsSatisfyingEval (evalRestrict α A) :=
  Iff.rfl

theorem IsMinimalSatisfyingEval.satisfying {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsMinimalSatisfyingEval α) : G.IsSatisfyingEval α :=
  h.1

theorem IsMinimalSatisfyingEval.minimal {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsMinimalSatisfyingEval α) {A : Set V} (hA : A ⊂ trueSet α) :
    ¬ G.IsSatisfyingEval (evalRestrict α A) :=
  h.2 A hA

/-- Directed edge relation of the induced subgraph `G[α]` on `{u | α u = true}`
(Definition 2.2, `main.tex:163`). -/
def inducedEdge (G : WeightedCircuit V) (α : V → Bool) (u v : V) : Prop :=
  α u = true ∧ α v = true ∧ G.graph.Adj u v

theorem inducedEdge_iff (G : WeightedCircuit V) (α : V → Bool) {u v : V} :
    G.inducedEdge α u v ↔ α u = true ∧ α v = true ∧ G.graph.Adj u v :=
  Iff.rfl

/-- The induced subgraph `G[α]` as a `Digraph V`. -/
def inducedDigraph (G : WeightedCircuit V) (α : V → Bool) : Digraph V :=
  ⟨G.inducedEdge α⟩

/-- An evaluation `α` is acyclic if `G[α]` has no directed cycles (Definition 2.2,
`main.tex:163`). -/
def IsAcyclicEval (G : WeightedCircuit V) (α : V → Bool) : Prop :=
  Relation.Acyclic (G.inducedEdge α)

theorem isAcyclicEval_iff (G : WeightedCircuit V) (α : V → Bool) :
    G.IsAcyclicEval α ↔ ∀ u : V, ¬ Relation.TransGen (G.inducedEdge α) u u :=
  ⟨fun h u ↦ h.irrefl u, fun h ↦ ⟨h⟩⟩

theorem IsAcyclicEval.mono {G : WeightedCircuit V} {α β : V → Bool}
    (hβ : G.IsAcyclicEval β) (hle : ∀ u, α u = true → β u = true) :
    G.IsAcyclicEval α := by
  rw [isAcyclicEval_iff] at hβ ⊢
  intro u hu
  exact hβ u (Relation.TransGen.mono (fun _ _ h ↦ ⟨hle _ h.1, hle _ h.2.1, h.2.2⟩) u u hu)

theorem IsAcyclicEval.evalRestrict {G : WeightedCircuit V} {α : V → Bool}
    (hα : G.IsAcyclicEval α) (A : Set V) :
    G.IsAcyclicEval (WeightedCircuit.evalRestrict α A) :=
  hα.mono fun _ h ↦ (evalRestrict_eq_true_iff.mp h).2

/-- On a finite circuit, the induced edge relation of an acyclic evaluation is well-founded. -/
theorem wellFounded_inducedEdge_of_acyclic [Finite V] {G : WeightedCircuit V} {α : V → Bool}
    (hα : G.IsAcyclicEval α) :
    WellFounded (G.inducedEdge α) := by
  have _ : Std.Irrefl (Relation.TransGen (G.inducedEdge α)) := hα
  have hwf : WellFounded (Relation.TransGen (G.inducedEdge α)) :=
    Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (G.inducedEdge α))
  exact Subrelation.wf (fun h ↦ Relation.TransGen.single h) hwf

/-- Monotonicity from inputs for finite acyclic evaluations: if `α` is an acyclic valid
evaluation and `β` is any valid evaluation with `α ≤ β` on inputs, then `α ≤ β` everywhere. -/
theorem acyclic_true_imp_of_inputs_imp [Finite V] {G : WeightedCircuit V} {α β : V → Bool}
    (hαv : G.IsValidEval α) (hαa : G.IsAcyclicEval α) (hβv : G.IsValidEval β)
    (hin : ∀ u, G.IsInput u → α u = true → β u = true) :
    ∀ u : V, α u = true → β u = true := by
  have hwf := wellFounded_inducedEdge_of_acyclic hαa
  intro u
  induction u using hwf.induction with
  | h u ih =>
    intro hαu
    by_cases hu : G.IsInput u
    · exact hin u hu hαu
    · cases hg : G.gate u with
      | and =>
        refine (hβv.and_iff hu hg).mpr fun v hvu ↦ ?_
        have hαv' : α v = true := ((hαv.and_iff hu hg).mp hαu) v hvu
        exact ih v ⟨hαv', hαu, hvu⟩ hαv'
      | or =>
        obtain ⟨v, hvu, hαv'⟩ := (hαv.or_iff hu hg).mp hαu
        exact (hβv.or_iff hu hg).mpr ⟨v, hvu, ih v ⟨hαv', hαu, hvu⟩ hαv'⟩

/-- **Proposition 2.3** (`main.tex:168-177`): On a finite weighted cyclic monotone circuit,
an acyclic valid evaluation is uniquely determined by its values on the inputs `V_in`. -/
theorem acyclic_eval_eq_of_eq_on_inputs [Finite V] {G : WeightedCircuit V} {α β : V → Bool}
    (hαv : G.IsValidEval α) (hαa : G.IsAcyclicEval α)
    (hβv : G.IsValidEval β) (hβa : G.IsAcyclicEval β)
    (hin : ∀ u, G.IsInput u → α u = β u) :
    α = β := by
  funext u
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact acyclic_true_imp_of_inputs_imp hαv hαa hβv (fun v hv h ↦ by rw [← hin v hv, h]) u
  · exact acyclic_true_imp_of_inputs_imp hβv hβa hαv (fun v hv h ↦ by rw [hin v hv, h]) u

/-- Every valid satisfying evaluation on a finite circuit dominates a minimal satisfying
evaluation, preserving acyclicity (and not increasing cost when input costs are nonnegative). -/
theorem exists_minimalSatisfyingEval_le [Finite V] {G : WeightedCircuit V} {α : V → Bool}
    (hα : G.IsSatisfyingEval α) :
    ∃ β : V → Bool, G.IsMinimalSatisfyingEval β ∧ trueSet β ⊆ trueSet α := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun n ↦
    ∃ A : Finset V, (A : Set V) ⊆ trueSet α ∧ A.card = n ∧
      G.IsSatisfyingEval (evalRestrict α (A : Set V))
  have hP : ∃ n, P n := by
    refine ⟨(Finset.univ.filter fun u ↦ α u = true).card,
      Finset.univ.filter fun u ↦ α u = true, ?_, rfl, ?_⟩
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · have heq :
          evalRestrict α ((Finset.univ.filter fun u ↦ α u = true : Finset V) : Set V) = α := by
        funext u
        by_cases h : α u = true
        · rw [evalRestrict_of_mem (by simp [h])]
        · rw [evalRestrict_of_notMem (by simp [h])]
          cases h' : α u with
          | false => rfl
          | true => exact absurd h' h
      rwa [heq]
  obtain ⟨A, hAsub, hAcard, hAsat⟩ := Nat.find_spec hP
  refine ⟨evalRestrict α (A : Set V), ⟨hAsat, ?_⟩, ?_⟩
  · intro B hB hBsat
    have hBsubA : B ⊆ (A : Set V) := by
      intro u hu
      have := hB.subset hu
      rw [trueSet_evalRestrict] at this
      exact this.1
    have hBfin : B.Finite := A.finite_toSet.subset hBsubA
    let Bf : Finset V := hBfin.toFinset
    have hBf_coe : (Bf : Set V) = B := hBfin.coe_toFinset
    have hBf_ssub : Bf ⊂ A := by
      rw [← Finset.coe_ssubset, hBf_coe]
      refine ⟨hBsubA, fun hAB ↦ hB.2 ?_⟩
      intro u hu
      rw [trueSet_evalRestrict] at hu
      exact hAB hu.1
    have hlt : Bf.card < Nat.find hP := hAcard ▸ Finset.card_lt_card hBf_ssub
    refine Nat.find_min hP hlt ⟨Bf, ?_, rfl, ?_⟩
    · rw [hBf_coe]
      exact hBsubA.trans hAsub
    · rw [evalRestrict_evalRestrict, Set.inter_eq_left.mpr hBsubA] at hBsat
      rwa [hBf_coe]
  · rw [trueSet_evalRestrict]
    exact Set.inter_subset_right

/-- `α` is an optimal acyclic satisfying evaluation of `G`. -/
def IsOptimalAcyclicEval [Fintype V] (G : WeightedCircuit V) (α : V → Bool) : Prop :=
  G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧
    ∀ β : V → Bool, G.IsSatisfyingEval β → G.IsAcyclicEval β → G.evalCost α ≤ G.evalCost β

theorem isOptimalAcyclicEval_iff [Fintype V] (G : WeightedCircuit V) (α : V → Bool) :
    G.IsOptimalAcyclicEval α ↔
      G.IsSatisfyingEval α ∧ G.IsAcyclicEval α ∧
        ∀ β : V → Bool, G.IsSatisfyingEval β → G.IsAcyclicEval β →
          G.evalCost α ≤ G.evalCost β :=
  Iff.rfl

/-- `α` is an optimal minimal acyclic satisfying evaluation of `G`. -/
def IsOptimalMinimalAcyclicEval [Fintype V] (G : WeightedCircuit V) (α : V → Bool) : Prop :=
  G.IsMinimalSatisfyingEval α ∧ G.IsAcyclicEval α ∧
    ∀ β : V → Bool, G.IsMinimalSatisfyingEval β → G.IsAcyclicEval β →
      G.evalCost α ≤ G.evalCost β

theorem isOptimalMinimalAcyclicEval_iff [Fintype V] (G : WeightedCircuit V) (α : V → Bool) :
    G.IsOptimalMinimalAcyclicEval α ↔
      G.IsMinimalSatisfyingEval α ∧ G.IsAcyclicEval α ∧
        ∀ β : V → Bool, G.IsMinimalSatisfyingEval β → G.IsAcyclicEval β →
          G.evalCost α ≤ G.evalCost β :=
  Iff.rfl

theorem IsOptimalMinimalAcyclicEval.minimal [Fintype V] {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsOptimalMinimalAcyclicEval α) : G.IsMinimalSatisfyingEval α :=
  h.1

theorem IsOptimalMinimalAcyclicEval.acyclic [Fintype V] {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsOptimalMinimalAcyclicEval α) : G.IsAcyclicEval α :=
  h.2.1

theorem IsOptimalMinimalAcyclicEval.le_cost [Fintype V] {G : WeightedCircuit V} {α : V → Bool}
    (h : G.IsOptimalMinimalAcyclicEval α) {β : V → Bool}
    (hβmin : G.IsMinimalSatisfyingEval β) (hβacyc : G.IsAcyclicEval β) :
    G.evalCost α ≤ G.evalCost β :=
  h.2.2 β hβmin hβacyc

/-- For nonnegative input costs, any optimal minimal acyclic evaluation is also globally
optimal among all acyclic satisfying evaluations. -/
theorem isOptimalAcyclicEval_of_minimal [Fintype V] {G : WeightedCircuit V} {α : V → Bool}
    (hcost : ∀ u, G.IsInput u → 0 ≤ G.cost u)
    (hopt : G.IsOptimalMinimalAcyclicEval α) :
    G.IsOptimalAcyclicEval α := by
  refine ⟨hopt.1.1, hopt.2.1, fun β hβsat hβacyc ↦ ?_⟩
  obtain ⟨γ, hγmin, hγle⟩ := exists_minimalSatisfyingEval_le hβsat
  have hγacyc : G.IsAcyclicEval γ := hβacyc.mono fun u hu ↦ hγle hu
  exact (hopt.2.2 γ hγmin hγacyc).trans (G.evalCost_le_of_imp hcost fun u _ hu ↦ hγle hu)

/-- For nonnegative input costs, a finite circuit admits an optimal acyclic evaluation
if and only if it admits an optimal minimal acyclic evaluation of the same cost. -/
theorem exists_optimalAcyclicEval_iff_minimal [Fintype V] {G : WeightedCircuit V}
    (hcost : ∀ u, G.IsInput u → 0 ≤ G.cost u) {c : ℝ} :
    (∃ α, G.IsOptimalAcyclicEval α ∧ G.evalCost α = c) ↔
      (∃ α, G.IsOptimalMinimalAcyclicEval α ∧ G.evalCost α = c) := by
  constructor
  · rintro ⟨α, hopt, rfl⟩
    obtain ⟨β, hβmin, hβle⟩ := exists_minimalSatisfyingEval_le hopt.1
    have hβacyc : G.IsAcyclicEval β := hopt.2.1.mono fun u hu ↦ hβle hu
    have hle1 : G.evalCost β ≤ G.evalCost α := G.evalCost_le_of_imp hcost fun u _ hu ↦ hβle hu
    have hle2 : G.evalCost α ≤ G.evalCost β := hopt.2.2 β hβmin.1 hβacyc
    have heq : G.evalCost β = G.evalCost α := le_antisymm hle1 hle2
    refine ⟨β, ⟨hβmin, hβacyc, fun γ hγmin hγacyc ↦ ?_⟩, heq⟩
    rw [heq]
    exact hopt.2.2 γ hγmin.1 hγacyc
  · rintro ⟨α, hopt, hc⟩
    exact ⟨α, isOptimalAcyclicEval_of_minimal hcost hopt, hc⟩

/-- Non-vacuity witness for Proposition 2.3 on a 4-vertex cyclic monotone circuit containing
two inputs, an `AND` gate, an `OR` gate, and a directed 2-cycle between the gates. -/
theorem nonvacuity_proposition_2_3 :
    ∃ (G : WeightedCircuit (Fin 4)) (α : Fin 4 → Bool),
      (∃ u v, G.graph.Adj u v ∧ G.graph.Adj v u) ∧
      G.IsMinimalSatisfyingEval α ∧
      G.IsAcyclicEval α ∧
      G.evalCost α = 2 := by
  let G : WeightedCircuit (Fin 4) :=
    { graph := ⟨fun u v ↦
        (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩
      outputs := {2}
      gate := fun v ↦ if v = 2 then .or else .and
      cost := fun v ↦ if v = 0 then 2 else 5 }
  let α : Fin 4 → Bool := fun v ↦ v == 0 || v == 2
  have hval : G.IsValidEval α := by
    intro u hu
    fin_cases u
    · exfalso; exact hu (fun w hw ↦ by fin_cases w <;> simp [G] at hw)
    · exfalso; exact hu (fun w hw ↦ by fin_cases w <;> simp [G] at hw)
    · simp only [G, α]
      constructor
      · intro _; exact ⟨0, by simp, rfl⟩
      · intro _; rfl
    · simp only [G, α]
      constructor
      · intro h; simp at h
      · intro h; exact absurd (h 1 (by simp)) (by decide)
  have hsat : G.Satisfies α := by
    intro u hu
    simp only [G, Set.mem_singleton_iff] at hu
    subst hu
    rfl
  have hmin : G.IsMinimalSatisfyingEval α := by
    refine ⟨⟨hval, hsat⟩, fun A hA hAsat ↦ ?_⟩
    have h2 : (2 : Fin 4) ∈ A := by
      have := hAsat.2 2 (by simp [G])
      exact (evalRestrict_eq_true_iff.mp this).1
    have h0 : (0 : Fin 4) ∈ A := by
      have h2valid := hAsat.1.or_iff (u := 2) (by
        rw [G.not_isInput_iff]; exact ⟨0, by simp [G]⟩) (by simp [G])
      obtain ⟨v, hv, hvt⟩ := h2valid.mp (hAsat.2 2 (by simp [G]))
      have hvA := evalRestrict_eq_true_iff.mp hvt
      fin_cases v
      · exact hvA.1
      · simp [G] at hv
      · simp [G] at hv
      · simp [α] at hvA
    apply hA.2
    intro u hu
    fin_cases u <;> simp only [trueSet, Set.mem_ofPred_eq, α] at hu
    · exact h0
    · simp at hu
    · exact h2
    · simp at hu
  have hacyc : G.IsAcyclicEval α := by
    rw [isAcyclicEval_iff]
    intro u hu
    have hstep : ∀ a b : Fin 4, G.inducedEdge α a b → a = 0 ∧ b = 2 := by
      intro a b ⟨ha, hb, hab⟩
      fin_cases a <;> fin_cases b <;> simp [G, α] at ha hb hab ⊢
    have htrans : ∀ a b : Fin 4, Relation.TransGen (G.inducedEdge α) a b → a = 0 ∧ b = 2 := by
      intro a b hab
      induction hab with
      | single h => exact hstep _ _ h
      | tail _ h ih =>
        have h' := hstep _ _ h
        exact absurd (ih.2.symm.trans h'.1) (by decide)
    have h02 := htrans u u hu
    exact absurd (h02.1.symm.trans h02.2) (by decide)
  have hcost : G.evalCost α = 2 := by
    classical
    rw [G.evalCost_eq_sum_filter α]
    have hfilt : Finset.univ.filter (fun u : Fin 4 ↦ G.IsInput u ∧ α u = true) = {0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases u
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun w hw ↦ by fin_cases w <;> simp [G] at hw, rfl⟩⟩
      · simp [α]
      · refine ⟨fun ⟨hin, _⟩ ↦ absurd (by simp [G] : G.graph.Adj 0 2) (hin 0),
          fun h ↦ absurd h (by decide)⟩
      · simp [α]
    rw [hfilt, Finset.sum_singleton]
    simp [G]
  exact ⟨G, α, ⟨2, 3, by simp [G], by simp [G]⟩, hmin, hacyc, hcost⟩

end WeightedCircuit

end Papers.arxiv_2408_17042
