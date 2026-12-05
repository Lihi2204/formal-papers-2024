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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2408_17042.EGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Treewidth Preliminaries, Partial Evaluations, and Bag Summaries

This module formalizes Section 3.1 (Definitions 3.1–3.2), Step 1 of Section 3.2 (`u_out`),
tree-decomposition edge separation, and bag-summary counting for
"E-Graphs as Circuits, and Optimal Extraction via Treewidth" (`arXiv:2408.17042`,
`main.tex:207-304`), reusing upstream `SimpleGraph.TreeDecomposition`, `SimpleGraph.treewidth`,
`SimpleGraph.NiceTree`, and `SimpleGraph.NiceTreeDecomposition` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2408_17042.TreeDecomposition`, `treewidth`, `NiceTree`,
  `NiceTreeDecomposition`: direct recalls of `CslibFrontier` treewidth carriers
  (Definition 3.1, `main.tex:215-240`).
* `Papers.arxiv_2408_17042.WeightedCircuit.underlyingGraph`: the undirected underlying
  `SimpleGraph V` of a circuit (`main.tex:270`).
* `Papers.arxiv_2408_17042.WeightedCircuit.addOutputGate`: Step 1 of Section 3.2
  (`main.tex:268`), adjoining a single output `AND` gate `u_out` whose inputs are `V_out`.
* `Papers.arxiv_2408_17042.WeightedCircuit.IsLocallyValidPartialEval`: Definition 3.2
  (`main.tex:256-258`), locally valid partial evaluations on `U ⊆ V`.
* `Papers.arxiv_2408_17042.BagSummary`: DP bag summary `(α|_X, justified|_X, G[α]^+[X])`
  (`main.tex:274-279`).

## Main results

* `Papers.arxiv_2408_17042.WeightedCircuit.exists_niceTreeDecomposition_of_treewidth`:
  linear-size nice tree decomposition of width at most `treewidth` (`main.tex:250`,
  recalled from `CslibFrontier`).
* `Papers.arxiv_2408_17042.WeightedCircuit.addOutputGate_equiv`: equivalence of
  satisfying acyclic evaluations and costs under Step 1 (`main.tex:268`).
* `Papers.arxiv_2408_17042.card_bagSummary_le`: exact `2 ^ ((w + 1) ^ 2 + 2 * (w + 1))`
  upper bound on the number of bag summaries (`main.tex:300`).
-/

public section

namespace Papers.arxiv_2408_17042

/-! ### Upstream Tree Decomposition Recalls (`main.tex:215-250`) -/

/-- Tree decomposition of an undirected graph (Definition 3.1, `main.tex:215-224`),
directly reusing `CslibFrontier`'s `SimpleGraph.TreeDecomposition`. -/
abbrev TreeDecomposition := @SimpleGraph.TreeDecomposition

/-- Treewidth of an undirected graph (Definition 3.1, `main.tex:226`),
directly reusing `CslibFrontier`'s `SimpleGraph.treewidth`. -/
noncomputable abbrev treewidth := @SimpleGraph.treewidth

/-- Algebraic syntax of a nice tree decomposition (Definition 3.1, `main.tex:226-240`),
directly reusing `CslibFrontier`'s `SimpleGraph.NiceTree`. -/
abbrev NiceTree := @SimpleGraph.NiceTree

/-- Bundled nice tree decomposition of an undirected graph (Definition 3.1, `main.tex:226-240`),
directly reusing `CslibFrontier`'s `SimpleGraph.NiceTreeDecomposition`. -/
abbrev NiceTreeDecomposition := @SimpleGraph.NiceTreeDecomposition

namespace WeightedCircuit

variable {V : Type*}

/-- The undirected underlying graph of a weighted cyclic monotone circuit (`main.tex:270`),
with an undirected edge between distinct vertices `u` and `v` whenever `(u, v) ∈ E` or
`(v, u) ∈ E`. -/
def underlyingGraph (G : WeightedCircuit V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.graph.Adj u v ∨ G.graph.Adj v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem underlyingGraph_adj_iff (G : WeightedCircuit V) {u v : V} :
    G.underlyingGraph.Adj u v ↔ u ≠ v ∧ (G.graph.Adj u v ∨ G.graph.Adj v u) :=
  Iff.rfl

/-- Every finite circuit admits a nice tree decomposition of its underlying undirected graph
of width at most `treewidth` and size at most `(3 * w + 5) * (|V| + 1)` (`main.tex:250`),
directly recalling `CslibFrontier`. -/
theorem exists_niceTreeDecomposition_of_treewidth [Fintype V] [DecidableEq V]
    (G : WeightedCircuit V) :
    ∃ N : G.underlyingGraph.NiceTreeDecomposition,
      N.width ≤ G.underlyingGraph.treewidth ∧
      N.size ≤ (3 * G.underlyingGraph.treewidth + 5) * (Fintype.card V + 1) := by
  obtain ⟨_, D, hD⟩ := G.underlyingGraph.exists_width_eq_treewidth
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  exact ⟨N, hD ▸ hNw, hD ▸ hNs⟩

/-! ### Step 1 (`main.tex:268`): Adjoining a Single Output `AND` Gate `u_out` -/

/-- Adjoin a fresh output `AND` gate `none` (`u_out`) receiving all vertices of `G.outputs`
as inputs (Section 3.2, Step 1, `main.tex:268`). -/
def addOutputGate (G : WeightedCircuit V) : WeightedCircuit (Option V) where
  graph := ⟨fun u v ↦
    match u, v with
    | some x, some y => G.graph.Adj x y
    | some x, none => x ∈ G.outputs
    | none, _ => False⟩
  outputs := {none}
  gate
    | none => .and
    | some v => G.gate v
  cost
    | none => 0
    | some v => G.cost v

theorem addOutputGate_isInput_some_iff (G : WeightedCircuit V) (v : V) :
    G.addOutputGate.IsInput (some v) ↔ G.IsInput v := by
  rw [WeightedCircuit.isInput_iff, WeightedCircuit.isInput_iff]
  constructor
  · intro h w hw
    exact h (some w) hw
  · intro h w hw
    cases w with
    | none => exact hw
    | some x => exact h x hw

theorem addOutputGate_not_isInput_none (G : WeightedCircuit V) (hout : G.outputs.Nonempty) :
    ¬ G.addOutputGate.IsInput none := by
  rw [WeightedCircuit.not_isInput_iff]
  obtain ⟨v, hv⟩ := hout
  exact ⟨some v, hv⟩

/-- When `G.outputs` is nonempty, adjoining `u_out` yields a cost- and acyclicity-preserving
bijection between satisfying evaluations of `G` and satisfying evaluations of
`G.addOutputGate` (Section 3.2, Step 1, `main.tex:268`). -/
def addOutputGate_equiv (G : WeightedCircuit V) (hout : G.outputs.Nonempty) :
    {α : V → Bool // G.IsSatisfyingEval α} ≃
      {β : Option V → Bool // G.addOutputGate.IsSatisfyingEval β} where
  toFun α :=
    ⟨Option.elim' true α.1, by
      rw [WeightedCircuit.isSatisfyingEval_iff, WeightedCircuit.isValidEval_iff,
        WeightedCircuit.satisfies_iff]
      refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
      · rw [WeightedCircuit.isValidAt_iff]
        intro hu
        cases u with
        | none =>
          change true = true ↔
            ∀ w, G.addOutputGate.graph.Adj w none → Option.elim' true α.1 w = true
          refine ⟨fun _ w hw ↦ ?_, fun _ ↦ rfl⟩
          cases w with
          | none => exact False.elim hw
          | some x => exact (WeightedCircuit.satisfies_iff _ _).mp α.2.satisfies x hw
        | some v =>
          have hv : ¬ G.IsInput v := fun hin ↦
            hu ((G.addOutputGate_isInput_some_iff v).mpr hin)
          have hval := (WeightedCircuit.isValidAt_iff _ _ _).mp
            ((WeightedCircuit.isValidEval_iff _ _).mp α.2.valid v) hv
          cases hg : G.gate v with
          | and =>
            simp only [addOutputGate, hg, Option.elim'_some] at hval ⊢
            rw [hval]
            constructor
            · intro h w hw
              cases w with
              | none => exact False.elim hw
              | some x => exact h x hw
            · intro h x hx
              exact h (some x) hx
          | or =>
            simp only [addOutputGate, hg, Option.elim'_some] at hval ⊢
            rw [hval]
            constructor
            · rintro ⟨x, hx, hxt⟩
              exact ⟨some x, hx, hxt⟩
            · rintro ⟨w, hw, hwt⟩
              cases w with
              | none => exact False.elim hw
              | some x => exact ⟨x, hw, hwt⟩
      · simp only [addOutputGate, Set.mem_singleton_iff] at hu
        subst hu
        rfl⟩
  invFun β :=
    ⟨fun v ↦ β.1 (some v), by
      rw [WeightedCircuit.isSatisfyingEval_iff, WeightedCircuit.isValidEval_iff,
        WeightedCircuit.satisfies_iff]
      refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
      · rw [WeightedCircuit.isValidAt_iff]
        intro hv
        have hv' : ¬ G.addOutputGate.IsInput (some v) := fun hin ↦
          hv ((G.addOutputGate_isInput_some_iff v).mp hin)
        have hval := (WeightedCircuit.isValidAt_iff _ _ _).mp
          ((WeightedCircuit.isValidEval_iff _ _).mp β.2.valid (some v)) hv'
        cases hg : G.gate v with
        | and =>
          change β.1 (some v) = true ↔ ∀ x, G.graph.Adj x v → β.1 (some x) = true
          have hval' : β.1 (some v) = true ↔
              ∀ w, G.addOutputGate.graph.Adj w (some v) → β.1 w = true := by
            simpa [addOutputGate, hg] using hval
          rw [hval']
          constructor
          · intro h x hx
            exact h (some x) hx
          · intro h w hw
            cases w with
            | none => exact False.elim hw
            | some x => exact h x hw
        | or =>
          change β.1 (some v) = true ↔ ∃ x, G.graph.Adj x v ∧ β.1 (some x) = true
          have hval' : β.1 (some v) = true ↔
              ∃ w, G.addOutputGate.graph.Adj w (some v) ∧ β.1 w = true := by
            simpa [addOutputGate, hg] using hval
          rw [hval']
          constructor
          · rintro ⟨w, hw, hwt⟩
            cases w with
            | none => exact False.elim hw
            | some x => exact ⟨x, hw, hwt⟩
          · rintro ⟨x, hx, hxt⟩
            exact ⟨some x, hx, hxt⟩
      · have hnone : β.1 none = true :=
          (WeightedCircuit.satisfies_iff _ _).mp β.2.satisfies none (by simp [addOutputGate])
        have hvalid := β.2.valid.and_iff (G.addOutputGate_not_isInput_none hout) rfl
        exact (hvalid.mp hnone) (some v) hv⟩
  left_inv α := by
    apply Subtype.ext
    funext v
    rfl
  right_inv β := by
    apply Subtype.ext
    funext u
    cases u with
    | none =>
      exact ((WeightedCircuit.satisfies_iff _ _).mp β.2.satisfies none
        (by simp [addOutputGate])).symm
    | some v => rfl

private def addOutputReachRel (G : WeightedCircuit V) (α : V → Bool) :
    Option V → Option V → Prop
  | none, _ => False
  | some _, none => True
  | some x, some y => Relation.TransGen (G.inducedEdge α) x y

theorem addOutputGate_acyclic_iff (G : WeightedCircuit V) (α : V → Bool) :
    G.addOutputGate.IsAcyclicEval (Option.elim' true α) ↔ G.IsAcyclicEval α := by
  rw [WeightedCircuit.isAcyclicEval_iff, WeightedCircuit.isAcyclicEval_iff]
  have hlift : ∀ x y : V, Relation.TransGen (G.inducedEdge α) x y →
      Relation.TransGen (G.addOutputGate.inducedEdge (Option.elim' true α)) (some x) (some y) := by
    intro x y h
    induction h with
    | single hstep =>
      obtain ⟨hx, hy, hadj⟩ := (WeightedCircuit.inducedEdge_iff _ _).mp hstep
      exact Relation.TransGen.single
        ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hx, hy, hadj⟩)
    | tail _ hstep ih =>
      obtain ⟨hx, hy, hadj⟩ := (WeightedCircuit.inducedEdge_iff _ _).mp hstep
      exact ih.tail ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hx, hy, hadj⟩)
  have hproj : ∀ u w : Option V,
      Relation.TransGen (G.addOutputGate.inducedEdge (Option.elim' true α)) u w →
      G.addOutputReachRel α u w := by
    intro u w h
    induction h with
    | @single w' hstep =>
      obtain ⟨hu, hw, hadj⟩ := (WeightedCircuit.inducedEdge_iff _ _).mp hstep
      cases u with
      | none => exact False.elim hadj
      | some x =>
        cases w' with
        | none => trivial
        | some y =>
          exact Relation.TransGen.single
            ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hu, hw, hadj⟩)
    | @tail b d _ hbd ih =>
      obtain ⟨hb, hd, hadj⟩ := (WeightedCircuit.inducedEdge_iff _ _).mp hbd
      cases b with
      | none => exact False.elim hadj
      | some xb =>
        cases u with
        | none => exact False.elim ih
        | some xu =>
          cases d with
          | none => trivial
          | some xd =>
            exact ih.tail ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hb, hd, hadj⟩)
  constructor
  · intro h x hxx
    exact h (some x) (hlift x x hxx)
  · intro h u huu
    have hp := hproj u u huu
    cases u with
    | none => exact hp
    | some x => exact h x hp

theorem addOutputGate_cost [Fintype V] (G : WeightedCircuit V) (hout : G.outputs.Nonempty)
    (α : V → Bool) :
    G.addOutputGate.evalCost (Option.elim' true α) = G.evalCost α := by
  classical
  rw [G.addOutputGate.evalCost_eq_sum_ite, G.evalCost_eq_sum_ite, Fintype.sum_option]
  have hnone : ¬ G.addOutputGate.IsInput none := G.addOutputGate_not_isInput_none hout
  simp only [hnone, false_and, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [G.addOutputGate_isInput_some_iff, Option.elim'_some]
  rfl

/-! ### Definition 3.2 (`main.tex:256-258`): Locally Valid Partial Evaluations -/

/-- A function `α : V → Bool` is a locally valid partial evaluation on `U ⊆ V`
(Definition 3.2, `main.tex:256-258`) if for every non-input gate `u ∈ U`, there exist
Boolean values on the inputs of `u` outside `U` making the gate equation hold at `u`. -/
def IsLocallyValidPartialEval (G : WeightedCircuit V) (U : Set V) (α : V → Bool) : Prop :=
  ∀ u ∈ U, ∃ β : V → Bool, (∀ v ∈ U, β v = α v) ∧ G.IsValidAt β u

theorem isLocallyValidPartialEval_iff (G : WeightedCircuit V) (U : Set V) (α : V → Bool) :
    G.IsLocallyValidPartialEval U α ↔
      ∀ u ∈ U, ∃ β : V → Bool, (∀ v ∈ U, β v = α v) ∧ G.IsValidAt β u :=
  Iff.rfl

theorem isLocallyValidPartialEval_univ_iff (G : WeightedCircuit V) (α : V → Bool) :
    G.IsLocallyValidPartialEval Set.univ α ↔ G.IsValidEval α := by
  rw [WeightedCircuit.isValidEval_iff]
  constructor
  · intro h u
    obtain ⟨β, hβ, hval⟩ := h u (Set.mem_univ u)
    have hβα : β = α := funext fun v ↦ hβ v (Set.mem_univ v)
    rwa [hβα] at hval
  · intro h u _
    exact ⟨α, fun _ _ ↦ rfl, h u⟩

end WeightedCircuit

/-! ### Graph Decomposition Helpers for `NiceTree` DP -/

section TransGenDecomp

variable {V : Type*}

/-- Abstract reachability decomposition for the union of two directed edge relations `rA` and
`rB` supported on `A` and `B` respectively, with overlap `X = A ∩ B`. -/
theorem transGen_sup_decomp {A B X : Set V} {rA rB : V → V → Prop}
    (hA : ∀ u v, rA u v → u ∈ A ∧ v ∈ A)
    (hB : ∀ u v, rB u v → u ∈ B ∧ v ∈ B)
    (hAB : ∀ u, u ∈ A → u ∈ B → u ∈ X)
    {a b : V} (h : Relation.TransGen (fun u v ↦ rA u v ∨ rB u v) a b) :
    Relation.TransGen rA a b ∨ Relation.TransGen rB a b ∨
      ∃ x ∈ X, ∃ y ∈ X,
        (Relation.TransGen rA a x ∨ Relation.TransGen rB a x) ∧
        Relation.ReflTransGen (fun u v ↦ u ∈ X ∧ v ∈ X ∧
          (Relation.TransGen rA u v ∨ Relation.TransGen rB u v)) x y ∧
        (Relation.TransGen rA y b ∨ Relation.TransGen rB y b) := by
  have hmemA : ∀ u v, Relation.TransGen rA u v → u ∈ A ∧ v ∈ A := by
    intro u v ht
    induction ht with
    | single h1 => exact hA _ _ h1
    | tail _ h1 ih => exact ⟨ih.1, (hA _ _ h1).2⟩
  have hmemB : ∀ u v, Relation.TransGen rB u v → u ∈ B ∧ v ∈ B := by
    intro u v ht
    induction ht with
    | single h1 => exact hB _ _ h1
    | tail _ h1 ih => exact ⟨ih.1, (hB _ _ h1).2⟩
  induction h with
  | single hstep =>
    rcases hstep with h1 | h1
    · exact Or.inl (Relation.TransGen.single h1)
    · exact Or.inr (Or.inl (Relation.TransGen.single h1))
  | @tail c d _ hcd ih =>
    rcases ih with hAac | hBac | ⟨x, hx, y, hy, hax, hxy, hyc⟩
    · rcases hcd with hAcd | hBcd
      · exact Or.inl (hAac.tail hAcd)
      · have hcX : c ∈ X := hAB c (hmemA _ _ hAac).2 (hB _ _ hBcd).1
        exact Or.inr (Or.inr ⟨c, hcX, c, hcX, Or.inl hAac, Relation.ReflTransGen.refl,
          Or.inr (Relation.TransGen.single hBcd)⟩)
    · rcases hcd with hAcd | hBcd
      · have hcX : c ∈ X := hAB c (hA _ _ hAcd).1 (hmemB _ _ hBac).2
        exact Or.inr (Or.inr ⟨c, hcX, c, hcX, Or.inr hBac, Relation.ReflTransGen.refl,
          Or.inl (Relation.TransGen.single hAcd)⟩)
      · exact Or.inr (Or.inl (hBac.tail hBcd))
    · rcases hyc with hAyc | hByc
      · rcases hcd with hAcd | hBcd
        · exact Or.inr (Or.inr ⟨x, hx, y, hy, hax, hxy, Or.inl (hAyc.tail hAcd)⟩)
        · have hcX : c ∈ X := hAB c (hmemA _ _ hAyc).2 (hB _ _ hBcd).1
          exact Or.inr (Or.inr ⟨x, hx, c, hcX, hax,
            hxy.tail ⟨hy, hcX, Or.inl hAyc⟩, Or.inr (Relation.TransGen.single hBcd)⟩)
      · rcases hcd with hAcd | hBcd
        · have hcX : c ∈ X := hAB c (hA _ _ hAcd).1 (hmemB _ _ hByc).2
          exact Or.inr (Or.inr ⟨x, hx, c, hcX, hax,
            hxy.tail ⟨hy, hcX, Or.inr hByc⟩, Or.inl (Relation.TransGen.single hAcd)⟩)
        · exact Or.inr (Or.inr ⟨x, hx, y, hy, hax, hxy, Or.inr (hByc.tail hBcd)⟩)

/-- Reachability between separator vertices in `rA ⊔ rB` reduces to transitive closure on `X`. -/
theorem transGen_sup_iff_on_sep {A B X : Set V} {rA rB : V → V → Prop}
    (hA : ∀ u v, rA u v → u ∈ A ∧ v ∈ A)
    (hB : ∀ u v, rB u v → u ∈ B ∧ v ∈ B)
    (hAB : ∀ u, u ∈ A → u ∈ B → u ∈ X)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    Relation.TransGen (fun u v ↦ rA u v ∨ rB u v) a b ↔
      Relation.TransGen (fun u v ↦ u ∈ X ∧ v ∈ X ∧
        (Relation.TransGen rA u v ∨ Relation.TransGen rB u v)) a b := by
  constructor
  · intro h
    rcases transGen_sup_decomp hA hB hAB h with h1 | h1 | ⟨x, hx, y, hy, hax, hxy, hyb⟩
    · exact Relation.TransGen.single ⟨ha, hb, Or.inl h1⟩
    · exact Relation.TransGen.single ⟨ha, hb, Or.inr h1⟩
    · exact (Relation.TransGen.head' ⟨ha, hx, hax⟩ hxy).tail ⟨hy, hb, hyb⟩
  · intro h
    clear ha hb
    induction h with
    | single hstep =>
      rcases hstep.2.2 with h1 | h1
      · exact Relation.TransGen.mono (fun _ _ h ↦ Or.inl h) _ _ h1
      · exact Relation.TransGen.mono (fun _ _ h ↦ Or.inr h) _ _ h1
    | tail _ hstep ih =>
      rcases hstep.2.2 with h1 | h1
      · exact ih.trans (Relation.TransGen.mono (fun _ _ h ↦ Or.inl h) _ _ h1)
      · exact ih.trans (Relation.TransGen.mono (fun _ _ h ↦ Or.inr h) _ _ h1)

/-- Acyclicity of `rA ⊔ rB` (when `rA` and `rB` are individually acyclic) reduces to acyclicity
of the induced reachability relation on the separator `X`. -/
theorem acyclic_sup_iff_on_sep {A B X : Set V} {rA rB : V → V → Prop}
    (hA : ∀ u v, rA u v → u ∈ A ∧ v ∈ A)
    (hB : ∀ u v, rB u v → u ∈ B ∧ v ∈ B)
    (hAB : ∀ u, u ∈ A → u ∈ B → u ∈ X)
    (hA_ac : Relation.Acyclic rA) (hB_ac : Relation.Acyclic rB) :
    Relation.Acyclic (fun u v ↦ rA u v ∨ rB u v) ↔
      Relation.Acyclic (fun u v ↦ u ∈ X ∧ v ∈ X ∧
        (Relation.TransGen rA u v ∨ Relation.TransGen rB u v)) := by
  have hmemA : ∀ u v, Relation.TransGen rA u v → u ∈ A ∧ v ∈ A := by
    intro u v ht
    induction ht with
    | single h1 => exact hA _ _ h1
    | tail _ h1 ih => exact ⟨ih.1, (hA _ _ h1).2⟩
  have hmemB : ∀ u v, Relation.TransGen rB u v → u ∈ B ∧ v ∈ B := by
    intro u v ht
    induction ht with
    | single h1 => exact hB _ _ h1
    | tail _ h1 ih => exact ⟨ih.1, (hB _ _ h1).2⟩
  constructor
  · intro hac
    refine ⟨fun x hxx ↦ ?_⟩
    have hxX : x ∈ X := by
      cases hxx with
      | single h1 => exact h1.1
      | tail _ h1 => exact h1.2.1
    exact hac.irrefl x ((transGen_sup_iff_on_sep hA hB hAB hxX hxX).mpr hxx)
  · intro hJac
    refine ⟨fun a haa ↦ ?_⟩
    rcases transGen_sup_decomp hA hB hAB haa with h1 | h1 | ⟨x, hx, y, hy, hax, hxy, hya⟩
    · exact hA_ac.irrefl a h1
    · exact hB_ac.irrefl a h1
    · rcases hya with hAya | hBya <;> rcases hax with hAax | hBax
      · exact hJac.irrefl x (Relation.TransGen.tail' hxy ⟨hy, hx, Or.inl (hAya.trans hAax)⟩)
      · have haX : a ∈ X := hAB a (hmemA _ _ hAya).2 (hmemB _ _ hBax).1
        exact hJac.irrefl x ((Relation.TransGen.tail' hxy ⟨hy, haX, Or.inl hAya⟩).tail
          ⟨haX, hx, Or.inr hBax⟩)
      · have haX : a ∈ X := hAB a (hmemA _ _ hAax).1 (hmemB _ _ hBya).2
        exact hJac.irrefl x ((Relation.TransGen.tail' hxy ⟨hy, haX, Or.inr hBya⟩).tail
          ⟨haX, hx, Or.inl hAax⟩)
      · exact hJac.irrefl x (Relation.TransGen.tail' hxy ⟨hy, hx, Or.inr (hBya.trans hBax)⟩)

/-- Reachability decomposition tailored for introduce bags: `rA` is supported on `A`, `rB` is
supported on `X'`, and `A ∩ X' ⊆ Y ⊆ X'`. -/
theorem introduce_reach_decomp {A X' Y : Set V} {rA rB : V → V → Prop}
    (hA : ∀ u v, rA u v → u ∈ A ∧ v ∈ A)
    (hB : ∀ u v, rB u v → u ∈ X' ∧ v ∈ X')
    (hAY : ∀ u, u ∈ A → u ∈ X' → u ∈ Y)
    {a b : V} (h : Relation.TransGen (fun u v ↦ rA u v ∨ rB u v) a b) :
    Relation.TransGen rA a b ∨
      ∃ x ∈ X', ∃ y ∈ X',
        (x = a ∨ Relation.TransGen rA a x) ∧
        Relation.TransGen (fun u v ↦ (u ∈ Y ∧ v ∈ Y ∧ Relation.TransGen rA u v) ∨ rB u v) x y ∧
        (y = b ∨ Relation.TransGen rA y b) := by
  have hmemA : ∀ u v, Relation.TransGen rA u v → u ∈ A ∧ v ∈ A := by
    intro u v ht
    induction ht with
    | single h1 => exact hA _ _ h1
    | tail _ h1 ih => exact ⟨ih.1, (hA _ _ h1).2⟩
  induction h with
  | @single b' hstep =>
    rcases hstep with h1 | h1
    · exact Or.inl (Relation.TransGen.single h1)
    · exact Or.inr ⟨a, (hB _ _ h1).1, b', (hB _ _ h1).2, Or.inl rfl,
        Relation.TransGen.single (Or.inr h1), Or.inl rfl⟩
  | @tail c d _ hcd ih =>
    rcases ih with hAac | ⟨x, hx, y, hy, hax, hxy, hyc⟩
    · rcases hcd with hAcd | hBcd
      · exact Or.inl (hAac.tail hAcd)
      · exact Or.inr ⟨c, (hB _ _ hBcd).1, d, (hB _ _ hBcd).2, Or.inr hAac,
          Relation.TransGen.single (Or.inr hBcd), Or.inl rfl⟩
    · rcases hcd with hAcd | hBcd
      · rcases hyc with rfl | hAyc
        · exact Or.inr ⟨x, hx, y, hy, hax, hxy, Or.inr (Relation.TransGen.single hAcd)⟩
        · exact Or.inr ⟨x, hx, y, hy, hax, hxy, Or.inr (hAyc.tail hAcd)⟩
      · rcases hyc with rfl | hAyc
        · exact Or.inr ⟨x, hx, d, (hB _ _ hBcd).2, hax, hxy.tail (Or.inr hBcd), Or.inl rfl⟩
        · have hyY : y ∈ Y := hAY y (hmemA _ _ hAyc).1 hy
          have hcY : c ∈ Y := hAY c (hmemA _ _ hAyc).2 (hB _ _ hBcd).1
          exact Or.inr ⟨x, hx, d, (hB _ _ hBcd).2, hax,
            (hxy.tail (Or.inl ⟨hyY, hcY, hAyc⟩)).tail (Or.inr hBcd), Or.inl rfl⟩

end TransGenDecomp

/-! ### Subtree Edge-Separation Invariant on `SimpleGraph.NiceTree` -/

section NiceTreeSep

variable {V : Type*} [DecidableEq V]

/-- Subtree edge-separation invariant inherited by every subtree of a
`SimpleGraph.NiceTreeDecomposition`: `T` is locally valid, every edge touching a forgotten
vertex stays inside `T.subtreeVerts`, and every edge inside `T.subtreeVerts` is covered. -/
def SubtreeEdgeSep (G : SimpleGraph V) (T : SimpleGraph.NiceTree V) : Prop :=
  T.LocalValid ∧
    (∀ u ∈ T.subtreeVerts \ T.bag, ∀ v : V, G.Adj u v → v ∈ T.subtreeVerts) ∧
    (∀ u v : V, G.Adj u v → u ∈ T.subtreeVerts → v ∈ T.subtreeVerts → T.CoversFinset {u, v})

theorem subtreeEdgeSep_iff (G : SimpleGraph V) (T : SimpleGraph.NiceTree V) :
    SubtreeEdgeSep G T ↔
      T.LocalValid ∧
        (∀ u ∈ T.subtreeVerts \ T.bag, ∀ v : V, G.Adj u v → v ∈ T.subtreeVerts) ∧
        (∀ u v : V, G.Adj u v → u ∈ T.subtreeVerts → v ∈ T.subtreeVerts →
          T.CoversFinset {u, v}) :=
  Iff.rfl

theorem subtreeEdgeSep_of_niceTreeDecomposition {G : SimpleGraph V}
    (N : G.NiceTreeDecomposition) : SubtreeEdgeSep G N.tree :=
  ⟨N.localValid, fun _ _ v _ ↦ N.exists_mem_bag v, fun _ _ huv _ _ ↦ N.exists_adj_mem_bag huv⟩

/-- Child subtree of an `introduce` node inherits `SubtreeEdgeSep`. -/
theorem subtreeEdgeSep_introduce_child {G : SimpleGraph V} {x : V}
    {child : SimpleGraph.NiceTree V} (h : SubtreeEdgeSep G (.introduce x child)) :
    SubtreeEdgeSep G child := by
  obtain ⟨⟨hx_not, hloc⟩, hfor, hcov⟩ := h
  refine ⟨hloc, fun u hu v huv ↦ ?_, fun u v huv hu hv ↦ ?_⟩
  · have hu_sub : u ∈ child.subtreeVerts := (Finset.mem_sdiff.mp hu).1
    have hu_notbag : u ∉ child.bag := (Finset.mem_sdiff.mp hu).2
    have hux : u ≠ x := fun heq ↦ hx_not (heq ▸ hu_sub)
    have hu_p : u ∈ (SimpleGraph.NiceTree.introduce x child).subtreeVerts \
        (SimpleGraph.NiceTree.introduce x child).bag := by
      simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag,
        Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨Or.inr hu_sub, fun hmem ↦ hmem.elim hux hu_notbag⟩
    have hv_p := hfor u hu_p v huv
    simp only [SimpleGraph.NiceTree.subtreeVerts, Finset.mem_insert] at hv_p
    rcases hv_p with rfl | hv_c
    · exfalso
      have hc := hcov u v huv (Finset.mem_insert_of_mem hu_sub) (Finset.mem_insert_self _ _)
      rcases hc with hbag | hch
      · have hu_in : u ∈ insert v child.bag := hbag (by simp)
        exact (Finset.mem_insert.mp hu_in).elim hux hu_notbag
      · exact hx_not (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hch (by simp))
    · exact hv_c
  · have hux : u ≠ x := fun heq ↦ hx_not (heq ▸ hu)
    have hvx : v ≠ x := fun heq ↦ hx_not (heq ▸ hv)
    rcases hcov u v huv (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv) with
      hbag | hch
    · refine SimpleGraph.NiceTree.coversFinset_of_subset_bag fun z hz ↦ ?_
      have hz' := hbag hz
      rcases Finset.mem_insert.mp hz' with rfl | hzb
      · rcases Finset.mem_insert.mp hz with hzu | hzv
        · exact absurd hzu.symm hux
        · exact absurd (Finset.mem_singleton.mp hzv).symm hvx
      · exact hzb
    · exact hch

/-- At an `introduce x child` node, every neighbor of `x` in `child.subtreeVerts` lies in
`child.bag`. -/
theorem introduce_adj_mem_bag {G : SimpleGraph V} {x : V}
    {child : SimpleGraph.NiceTree V} (h : SubtreeEdgeSep G (.introduce x child))
    {v : V} (hv : v ∈ child.subtreeVerts) (hadj : G.Adj x v) :
    v ∈ child.bag := by
  by_contra hnot
  have hchild := subtreeEdgeSep_introduce_child h
  exact h.1.1 (hchild.2.1 v (Finset.mem_sdiff.mpr ⟨hv, hnot⟩) x hadj.symm)

/-- Child subtree of a `forget` node inherits `SubtreeEdgeSep`. -/
theorem subtreeEdgeSep_forget_child {G : SimpleGraph V} {x : V}
    {child : SimpleGraph.NiceTree V} (h : SubtreeEdgeSep G (.forget x child)) :
    SubtreeEdgeSep G child := by
  obtain ⟨⟨_, hloc⟩, hfor, hcov⟩ := h
  refine ⟨hloc, fun u hu v huv ↦ ?_, fun u v huv hu hv ↦ ?_⟩
  · have hu_p : u ∈ (SimpleGraph.NiceTree.forget x child).subtreeVerts \
        (SimpleGraph.NiceTree.forget x child).bag := by
      simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag,
        Finset.mem_sdiff, Finset.mem_erase] at hu ⊢
      exact ⟨hu.1, fun hmem ↦ hu.2 hmem.2⟩
    exact hfor u hu_p v huv
  · rcases hcov u v huv hu hv with hbag | hch
    · exact SimpleGraph.NiceTree.coversFinset_of_subset_bag
        (hbag.trans (Finset.erase_subset x _))
    · exact hch

/-- Left child subtree of a `join` node inherits `SubtreeEdgeSep`. -/
theorem subtreeEdgeSep_join_left {G : SimpleGraph V}
    {left right : SimpleGraph.NiceTree V} (h : SubtreeEdgeSep G (.join left right)) :
    SubtreeEdgeSep G left := by
  obtain ⟨⟨hbag, hdisj, hlocL, _⟩, hfor, hcov⟩ := h
  refine ⟨hlocL, fun u hu v huv ↦ ?_, fun u v huv hu hv ↦ ?_⟩
  · have hu_sub : u ∈ left.subtreeVerts := (Finset.mem_sdiff.mp hu).1
    have hu_notbag : u ∉ left.bag := (Finset.mem_sdiff.mp hu).2
    have hu_p : u ∈ (SimpleGraph.NiceTree.join left right).subtreeVerts \
        (SimpleGraph.NiceTree.join left right).bag := by
      simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag,
        Finset.mem_sdiff, Finset.mem_union]
      exact ⟨Or.inl hu_sub, hu_notbag⟩
    have hv_p := hfor u hu_p v huv
    simp only [SimpleGraph.NiceTree.subtreeVerts, Finset.mem_union] at hv_p
    rcases hv_p with hvL | hvR
    · exact hvL
    · by_contra hvnotL
      rcases hcov u v huv (Finset.mem_union_left _ hu_sub) (Finset.mem_union_right _ hvR) with
        hb | hL | hR
      · exact hu_notbag (hb (by simp))
      · exact hvnotL (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hL (by simp))
      · exact Finset.disjoint_left.mp hdisj hu
          (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hR (by simp))
  · rcases hcov u v huv (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv) with
      hb | hL | hR
    · exact SimpleGraph.NiceTree.coversFinset_of_subset_bag hb
    · exact hL
    · refine SimpleGraph.NiceTree.coversFinset_of_subset_bag fun z hz ↦ by_contra fun hznot ↦ ?_
      have hzL : z ∈ left.subtreeVerts := by
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · exact hu
        · exact (Finset.mem_singleton.mp hzv) ▸ hv
      exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hzL, hznot⟩)
        (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hR hz)

/-- Right child subtree of a `join` node inherits `SubtreeEdgeSep`. -/
theorem subtreeEdgeSep_join_right {G : SimpleGraph V}
    {left right : SimpleGraph.NiceTree V} (h : SubtreeEdgeSep G (.join left right)) :
    SubtreeEdgeSep G right := by
  obtain ⟨⟨hbag, hdisj, hlocL, hlocR⟩, hfor, hcov⟩ := h
  have hdisjR := SimpleGraph.NiceTree.disjoint_join_right hbag hdisj
  have hswap : SubtreeEdgeSep G (.join right left) := by
    refine ⟨⟨hbag.symm, hdisjR, hlocR, hlocL⟩, fun u hu v huv ↦ ?_, fun u v huv hu hv ↦ ?_⟩
    · simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag,
        Finset.mem_sdiff, Finset.mem_union] at hu ⊢
      have hv_p := hfor u (by
        simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag,
          Finset.mem_sdiff, Finset.mem_union]
        exact ⟨hu.1.symm, hbag.symm ▸ hu.2⟩) v huv
      simp only [SimpleGraph.NiceTree.subtreeVerts, Finset.mem_union] at hv_p
      exact hv_p.symm
    · simp only [SimpleGraph.NiceTree.subtreeVerts, Finset.mem_union] at hu hv
      rcases hcov u v huv (Finset.mem_union.mpr hu.symm) (Finset.mem_union.mpr hv.symm) with
        hb | hL | hR
      · exact Or.inl (hbag ▸ hb)
      · exact Or.inr (Or.inr hL)
      · exact Or.inr (Or.inl hR)
  exact subtreeEdgeSep_join_left hswap

end NiceTreeSep

/-! ### Bag Summaries and Minimum-Cost Option Fold (`main.tex:274-303`) -/

/-- Dynamic-programming summary of a partial evaluation at bag `X` (`main.tex:274-279`),
recording:
1. the restriction `val = α|_X`;
2. the witness/justification flag `justified|_X` for both `OR` gates set to `true` and
   `AND` gates set to `false`; and
3. the induced transitive reachability relation `reach = G[α]^+[X]`. -/
@[ext]
structure BagSummary {V : Type*} (X : Finset V) where
  /-- Restriction `α|_X` of the partial evaluation to the bag `X`. -/
  val : X → Bool
  /-- Justification bit at each vertex of `X`. -/
  justified : X → Bool
  /-- Transitive reachability relation `G[α]^+[X]` induced on `X`. -/
  reach : X → X → Bool

/-- Equivalence between `BagSummary X` and `(X → Bool) × (X → Bool) × (X → X → Bool)`. -/
def bagSummaryEquiv {V : Type*} (X : Finset V) :
    BagSummary X ≃ (X → Bool) × (X → Bool) × (X → X → Bool) where
  toFun s := (s.val, s.justified, s.reach)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqBagSummary {V : Type*} (X : Finset V) :
    DecidableEq (BagSummary X) :=
  (bagSummaryEquiv X).decidableEq

instance instFintypeBagSummary {V : Type*} [DecidableEq V] (X : Finset V) :
    Fintype (BagSummary X) :=
  Fintype.ofEquiv _ (bagSummaryEquiv X).symm

/-- Exact count of distinct DP summaries on a bag `X` of cardinality `k`:
`2 ^ (k ^ 2 + 2 * k)`. -/
theorem card_bagSummary {V : Type*} [DecidableEq V] (X : Finset V) :
    Fintype.card (BagSummary X) = 2 ^ (X.card ^ 2 + 2 * X.card) := by
  rw [Fintype.card_congr (bagSummaryEquiv X)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

/-- **Summary Count Bound (`main.tex:300`)**: for any bag `X` of size at most `w + 1` in a
tree decomposition of width `w`, the number of distinct DP summaries at `X` is at most
`2 ^ ((w + 1) ^ 2 + 2 * (w + 1))` (i.e. `2^{O(w^2)}`). -/
theorem card_bagSummary_le {V : Type*} [DecidableEq V] {X : Finset V} {w : ℕ}
    (hX : X.card ≤ w + 1) :
    Fintype.card (BagSummary X) ≤ 2 ^ ((w + 1) ^ 2 + 2 * (w + 1)) := by
  rw [card_bagSummary]
  refine Nat.pow_le_pow_right (by omega) ?_
  nlinarith

/-- Minimum operation on `Option ℝ` treating `none` as `+∞`. -/
def optMin : Option ℝ → Option ℝ → Option ℝ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

private theorem optMin_comm (x y : Option ℝ) : optMin x y = optMin y x := by
  cases x <;> cases y <;> simp [optMin, min_comm]

private theorem optMin_assoc (x y z : Option ℝ) :
    optMin (optMin x y) z = optMin x (optMin y z) := by
  cases x <;> cases y <;> cases z <;> simp [optMin, min_assoc]

private theorem optMin_idem (x : Option ℝ) : optMin x x = x := by
  cases x <;> simp [optMin]

local instance instCommOptMin : Std.Commutative optMin := ⟨optMin_comm⟩

local instance instAssocOptMin : Std.Associative optMin := ⟨optMin_assoc⟩

local instance instIdemOptMin : Std.IdempotentOp optMin := ⟨optMin_idem⟩

/-- Minimum value of `f : ι → Option ℝ` over a finite set `s : Finset ι`. -/
def finsetOptMin {ι : Type*} (s : Finset ι) (f : ι → Option ℝ) : Option ℝ :=
  s.fold optMin none f

private theorem finsetOptMin_empty {ι : Type*} (f : ι → Option ℝ) :
    finsetOptMin (∅ : Finset ι) f = none :=
  Finset.fold_empty

private theorem finsetOptMin_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (f : ι → Option ℝ) :
    finsetOptMin (insert a s) f = optMin (f a) (finsetOptMin s f) :=
  Finset.fold_insert_idem

/-- `finsetOptMin s f` is `some _` if and only if some element `i ∈ s` has `(f i).isSome`. -/
theorem finsetOptMin_isSome_iff {ι : Type*} (s : Finset ι) (f : ι → Option ℝ) :
    (finsetOptMin s f).isSome ↔ ∃ i ∈ s, (f i).isSome := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [finsetOptMin_empty]
  | @insert a s _ ih =>
    rw [finsetOptMin_insert]
    have hopt : ∀ x y : Option ℝ, (optMin x y).isSome ↔ x.isSome ∨ y.isSome := by
      intro x y
      cases x <;> cases y <;> simp [optMin]
    rw [hopt, ih]
    constructor
    · rintro (ha | ⟨i, hi, hfi⟩)
      · exact ⟨a, Finset.mem_insert_self _ _, ha⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hfi
      · exact Or.inr ⟨i, his, hfi⟩

/-- Exact characterization of `finsetOptMin s f = some c`: `c` is attained at some `i ∈ s`
and is a lower bound for all values attained on `s`. -/
theorem finsetOptMin_eq_some_iff {ι : Type*} (s : Finset ι) (f : ι → Option ℝ) (c : ℝ) :
    finsetOptMin s f = some c ↔
      (∃ i ∈ s, f i = some c) ∧ ∀ i ∈ s, ∀ d : ℝ, f i = some d → c ≤ d := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    simp [finsetOptMin_empty]
  | @insert a s _ ih =>
    rw [finsetOptMin_insert]
    cases hfa : f a with
    | none =>
      simp only [optMin, ih]
      constructor
      · rintro ⟨⟨i, hi, hfi⟩, hle⟩
        refine ⟨⟨i, Finset.mem_insert_of_mem hi, hfi⟩, fun j hj d hfd ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · rw [hfa] at hfd; cases hfd
        · exact hle j hjs d hfd
      · rintro ⟨⟨i, hi, hfi⟩, hle⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hfa] at hfi; cases hfi
        · exact ⟨⟨i, his, hfi⟩, fun j hj d hfd ↦ hle j (Finset.mem_insert_of_mem hj) d hfd⟩
    | some ca =>
      cases hfold : finsetOptMin s f with
      | none =>
        have hnone : ∀ i ∈ s, f i = none := by
          intro i hi
          cases hfi : f i with
          | none => rfl
          | some d =>
            exfalso
            have hsome : (finsetOptMin s f).isSome :=
              (finsetOptMin_isSome_iff s f).mpr ⟨i, hi, by simp [hfi]⟩
            simp [hfold] at hsome
        simp only [optMin, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨⟨a, Finset.mem_insert_self _ _, hfa⟩, fun j hj d hfd ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · rw [hfa] at hfd; cases hfd; exact le_rfl
          · rw [hnone j hjs] at hfd; cases hfd
        · rintro ⟨⟨i, hi, hfi⟩, _⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · rw [hfa] at hfi; exact Option.some.inj hfi
          · rw [hnone i his] at hfi; cases hfi
      | some cs =>
        obtain ⟨⟨i₀, hi₀, hfi₀⟩, hcs_le⟩ := (ih cs).mp hfold
        simp only [optMin, Option.some.injEq]
        constructor
        · intro hmin
          subst hmin
          refine ⟨?_, fun j hj d hfd ↦ ?_⟩
          · rcases min_cases ca cs with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact ⟨a, Finset.mem_insert_self _ _, by rw [hm, hfa]⟩
            · exact ⟨i₀, Finset.mem_insert_of_mem hi₀, by rw [hm, hfi₀]⟩
          · rcases Finset.mem_insert.mp hj with rfl | hjs
            · rw [hfa] at hfd; cases hfd; exact min_le_left _ _
            · exact (min_le_right _ _).trans (hcs_le j hjs d hfd)
        · rintro ⟨⟨i, hi, hfi⟩, hle⟩
          have h1 : c ≤ ca := hle a (Finset.mem_insert_self _ _) ca hfa
          have h2 : c ≤ cs := hle i₀ (Finset.mem_insert_of_mem hi₀) cs hfi₀
          have h3 : min ca cs ≤ c := by
            rcases Finset.mem_insert.mp hi with rfl | his
            · rw [hfa] at hfi; cases hfi; exact min_le_left _ _
            · exact (min_le_right _ _).trans (hcs_le i his c hfi)
          exact le_antisymm h3 (le_min h1 h2)

end Papers.arxiv_2408_17042
