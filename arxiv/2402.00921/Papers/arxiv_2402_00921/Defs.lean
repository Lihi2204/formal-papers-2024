module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Antichain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Common Preference Graphs, Allocations, and Dissatisfaction

Core definitions and foundational API for `arXiv:2402.00921` (*Allocation of Indivisible Items
with a Common Preference Graph: Minimizing Total Dissatisfaction*, Section 2).

## Main definitions

* `Papers.arxiv_2402_00921.IsDAG`: acyclic directed graph (preference graph).
* `Papers.arxiv_2402_00921.underlying`: underlying undirected simple graph of a digraph.
* `Papers.arxiv_2402_00921.pred`, `predClosed`, `succ`, `succClosed`, `Dominates`:
  predecessors, successors, and dominance in a preference graph.
* `Papers.arxiv_2402_00921.IsAntichain`, `IsChain`, `width`: antichains, chains, and width.
* `Papers.arxiv_2402_00921.Allocation`: allocation of pairwise disjoint item sets to agents,
  with equivalence `Allocation.equivLabeling` to item labelings `V → Option K`.
* `Papers.arxiv_2402_00921.dissatisfaction`, `satisfaction`, `totalDissatisfaction`,
  `IsOptimal`, `optDissatisfaction`: dissatisfaction/satisfaction measures and optimality.

## Main results

* `Papers.arxiv_2402_00921.IsDAG.exists_source`, `IsDAG.exists_source_reaching`:
  existence of sources and source reachability in finite DAGs.
* `Papers.arxiv_2402_00921.satisfaction_add_dissatisfaction`:
  `s_π(i) + δ_π(i) = |V|` for every agent `i`.
* `Papers.arxiv_2402_00921.exists_isOptimal`: existence of an optimal allocation on finite
  vertex and agent sets.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921.
-/

public section

namespace Papers.arxiv_2402_00921

open Relation

/-! ### Acyclic directed graphs (preference graphs) -/

/-- A directed graph is acyclic (a DAG / preference graph) if it contains no directed cycle of
positive length. -/
def IsDAG {V : Type*} (G : Digraph V) : Prop :=
  ∀ v : V, ¬ TransGen G.Adj v v

theorem isDAG_iff {V : Type*} {G : Digraph V} :
    IsDAG G ↔ ∀ v : V, ¬ TransGen G.Adj v v := by rfl

/-- The underlying undirected simple graph of a directed graph `G`. -/
def underlying {V : Type*} (G : Digraph V) : SimpleGraph V :=
  SimpleGraph.fromRel G.Adj

/-- Two vertices are adjacent in `underlying G` iff they are distinct and joined by an arc in
either direction. -/
theorem underlying_adj {V : Type*} {G : Digraph V} {u v : V} :
    (underlying G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) :=
  SimpleGraph.fromRel_adj G.Adj u v

/-- A vertex `v` is a source if it has no incoming arcs. -/
def IsSource {V : Type*} (G : Digraph V) (v : V) : Prop :=
  ∀ u : V, ¬ G.Adj u v

theorem isSource_iff {V : Type*} {G : Digraph V} {v : V} :
    IsSource G v ↔ ∀ u : V, ¬ G.Adj u v := by rfl

/-- A vertex `v` is a sink if it has no outgoing arcs. -/
def IsSink {V : Type*} (G : Digraph V) (v : V) : Prop :=
  ∀ u : V, ¬ G.Adj v u

theorem isSink_iff {V : Type*} {G : Digraph V} {v : V} :
    IsSink G v ↔ ∀ u : V, ¬ G.Adj v u := by rfl

/-- Item `u` dominates item `v` if there is a directed path (possibly of length `0`) from `u` to
`v` in `G`. -/
def Dominates {V : Type*} (G : Digraph V) (u v : V) : Prop :=
  ReflTransGen G.Adj u v

theorem dominates_iff {V : Type*} {G : Digraph V} {u v : V} :
    Dominates G u v ↔ ReflTransGen G.Adj u v := by rfl

namespace IsDAG

variable {V : Type*} {G : Digraph V}

theorem irrefl (hG : IsDAG G) (v : V) : ¬ G.Adj v v :=
  fun h => hG v (TransGen.single h)

theorem ne_of_transGen (hG : IsDAG G) {u v : V} (h : TransGen G.Adj u v) : u ≠ v :=
  fun heq => hG u (heq ▸ h)

theorem ne_of_adj (hG : IsDAG G) {u v : V} (h : G.Adj u v) : u ≠ v :=
  hG.ne_of_transGen (TransGen.single h)

theorem asymm (hG : IsDAG G) {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  fun h' => hG u (TransGen.trans (TransGen.single h) (TransGen.single h'))

theorem not_transGen_symm (hG : IsDAG G) {u v : V} (h : TransGen G.Adj u v) :
    ¬ TransGen G.Adj v u :=
  fun h' => hG u (TransGen.trans h h')

theorem antisymm_reflTransGen (hG : IsDAG G) {u v : V}
    (huv : ReflTransGen G.Adj u v) (hvu : ReflTransGen G.Adj v u) : u = v := by
  by_contra hne
  have h1 : TransGen G.Adj u v :=
    (reflTransGen_iff_eq_or_transGen.mp huv).resolve_left (Ne.symm hne)
  have h2 : TransGen G.Adj v u :=
    (reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left hne
  exact hG u (TransGen.trans h1 h2)

theorem transGen_iff_reflTransGen_and_ne (hG : IsDAG G) {u v : V} :
    TransGen G.Adj u v ↔ ReflTransGen G.Adj u v ∧ u ≠ v := by
  constructor
  · intro h
    exact ⟨h.to_reflTransGen, hG.ne_of_transGen h⟩
  · rintro ⟨h, hne⟩
    exact (reflTransGen_iff_eq_or_transGen.mp h).resolve_left (Ne.symm hne)

/-- The partial order induced on `V` by reachability in an acyclic digraph `G` (`u ≤ v` iff `u`
dominates `v`). -/
@[expose, instance_reducible]
def toPartialOrder (hG : IsDAG G) : PartialOrder V where
  le := ReflTransGen G.Adj
  lt := TransGen G.Adj
  le_refl _ := ReflTransGen.refl
  le_trans _ _ _ := ReflTransGen.trans
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨hab.to_reflTransGen, fun hba => ?_⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hba with rfl | hba'
      · exact hG a hab
      · exact hG a (TransGen.trans hab hba')
    · rintro ⟨hab, hn⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hab with rfl | h
      · exact (hn ReflTransGen.refl).elim
      · exact h
  le_antisymm _ _ := hG.antisymm_reflTransGen

/-- Reverse reachability is well-founded on a finite DAG. -/
theorem wellFounded_transGen [Finite V] (hG : IsDAG G) : WellFounded (TransGen G.Adj) := by
  have : Std.Irrefl (TransGen G.Adj) := ⟨hG⟩
  have : IsTrans V (TransGen G.Adj) := ⟨fun _ _ _ => TransGen.trans⟩
  exact Finite.wellFounded_of_trans_of_irrefl (TransGen G.Adj)

/-- Forward reachability reversed (`fun u v => TransGen G.Adj v u`) is well-founded on a finite
DAG. -/
theorem wellFounded_transGen_swap [Finite V] (hG : IsDAG G) :
    WellFounded (fun u v => TransGen G.Adj v u) := by
  have : Std.Irrefl (fun u v => TransGen G.Adj v u) := ⟨fun v h => hG v h⟩
  have : IsTrans V (fun u v => TransGen G.Adj v u) := ⟨fun _ _ _ h1 h2 => TransGen.trans h2 h1⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Every nonempty finite DAG has at least one source vertex. -/
theorem exists_source [Finite V] [Nonempty V] (hG : IsDAG G) : ∃ s : V, IsSource G s := by
  obtain ⟨s, -, hs⟩ := hG.wellFounded_transGen.has_min Set.univ Set.univ_nonempty
  exact ⟨s, fun u hu => hs u (Set.mem_univ u) (TransGen.single hu)⟩

/-- Every nonempty finite DAG has at least one sink vertex. -/
theorem exists_sink [Finite V] [Nonempty V] (hG : IsDAG G) : ∃ t : V, IsSink G t := by
  obtain ⟨t, -, ht⟩ := hG.wellFounded_transGen_swap.has_min Set.univ Set.univ_nonempty
  exact ⟨t, fun u hu => ht u (Set.mem_univ u) (TransGen.single hu)⟩

/-- Every vertex in a finite DAG is dominated by some source vertex. -/
theorem exists_source_reaching [Finite V] (hG : IsDAG G) (v : V) :
    ∃ s : V, IsSource G s ∧ ReflTransGen G.Adj s v := by
  induction v using hG.wellFounded_transGen.induction with
  | h v ih =>
    by_cases hs : IsSource G v
    · exact ⟨v, hs, ReflTransGen.refl⟩
    · simp only [IsSource, not_forall, Classical.not_not] at hs
      obtain ⟨u, huv⟩ := hs
      obtain ⟨s, hs', hsu⟩ := ih u (TransGen.single huv)
      exact ⟨s, hs', ReflTransGen.tail hsu huv⟩

/-- Every vertex in a finite DAG reaches some sink vertex. -/
theorem exists_sink_reachable [Finite V] (hG : IsDAG G) (v : V) :
    ∃ t : V, IsSink G t ∧ ReflTransGen G.Adj v t := by
  induction v using hG.wellFounded_transGen_swap.induction with
  | h v ih =>
    by_cases ht : IsSink G v
    · exact ⟨v, ht, ReflTransGen.refl⟩
    · simp only [IsSink, not_forall, Classical.not_not] at ht
      obtain ⟨u, hvu⟩ := ht
      obtain ⟨t, ht', hut⟩ := ih u (TransGen.single hvu)
      exact ⟨t, ht', ReflTransGen.head hvu hut⟩

/-- A spanning subgraph of a DAG is a DAG. -/
theorem mono {H : Digraph V} (hG : IsDAG G) (hHG : H ≤ G) : IsDAG H := by
  intro v hv
  have hlift : ∀ {a b : V}, TransGen H.Adj a b → TransGen G.Adj a b := by
    intro a b hab
    induction hab with
    | single h => exact TransGen.single (hHG h)
    | tail _ h ih => exact TransGen.tail ih (hHG h)
  exact hG v (hlift hv)

/-- An induced subgraph of a DAG on a subtype is a DAG. -/
theorem induce {P : V → Prop} (hG : IsDAG G) :
    IsDAG (⟨fun (a b : Subtype P) => G.Adj a.1 b.1⟩ : Digraph (Subtype P)) := by
  intro v hv
  have hlift : ∀ {a b : Subtype P},
      TransGen (fun (x y : Subtype P) => G.Adj x.1 y.1) a b → TransGen G.Adj a.1 b.1 := by
    intro a b hab
    induction hab with
    | single h => exact TransGen.single h
    | tail _ h ih => exact TransGen.tail ih h
  exact hG v.1 (hlift hv)

end IsDAG

/-! ### Neighborhoods, predecessors, successors, antichains, and width -/

section GraphFinsets

variable {V : Type*} [Fintype V] (G : Digraph V)

/-- In-neighbors `N⁻(v)` of vertex `v` in `G`. -/
noncomputable def inNeighbors (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => G.Adj u v

/-- Out-neighbors `N⁺(v)` of vertex `v` in `G`. -/
noncomputable def outNeighbors (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => G.Adj v u

/-- The set of all source vertices of `G`. -/
noncomputable def sources : Finset V := by
  classical exact Finset.univ.filter fun v => IsSource G v

/-- Maximum in-degree `Δ⁻(G)` of `G`. -/
noncomputable def maxInDegree : ℕ :=
  Finset.univ.sup fun v => (inNeighbors G v).card

/-- Strict predecessors `pred(v)` of `v` in `G` (vertices `u ≠ v` with a directed path to `v`). -/
noncomputable def pred (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => u ≠ v ∧ TransGen G.Adj u v

/-- Closed predecessors `pred[v] = pred(v) ∪ {v}` of `v` in `G`. -/
noncomputable def predClosed (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => ReflTransGen G.Adj u v

/-- Strict successors `succ(v)` of `v` in `G` (vertices `u ≠ v` reachable from `v`). -/
noncomputable def succ (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => u ≠ v ∧ TransGen G.Adj v u

/-- Closed successors `succ[v] = succ(v) ∪ {v}` of `v` in `G`. -/
noncomputable def succClosed (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => ReflTransGen G.Adj v u

@[simp]
theorem mem_inNeighbors {u v : V} : u ∈ inNeighbors G v ↔ G.Adj u v := by
  classical simp [inNeighbors]

@[simp]
theorem mem_outNeighbors {u v : V} : u ∈ outNeighbors G v ↔ G.Adj v u := by
  classical simp [outNeighbors]

@[simp]
theorem mem_sources {v : V} : v ∈ sources G ↔ IsSource G v := by
  classical simp [sources]

theorem inNeighbors_eq_empty_iff {v : V} : inNeighbors G v = ∅ ↔ IsSource G v := by
  simp [Finset.eq_empty_iff_forall_notMem, IsSource]

theorem card_inNeighbors_le_maxInDegree (v : V) : (inNeighbors G v).card ≤ maxInDegree G :=
  Finset.le_sup (f := fun w => (inNeighbors G w).card) (Finset.mem_univ v)

theorem maxInDegree_le_iff {d : ℕ} :
    maxInDegree G ≤ d ↔ ∀ v : V, (inNeighbors G v).card ≤ d := by
  simp [maxInDegree]

@[simp]
theorem mem_pred {u v : V} : u ∈ pred G v ↔ u ≠ v ∧ TransGen G.Adj u v := by
  classical simp [pred]

theorem mem_pred_of_isDAG (hG : IsDAG G) {u v : V} : u ∈ pred G v ↔ TransGen G.Adj u v := by
  rw [mem_pred]
  exact ⟨fun h => h.2, fun h => ⟨hG.ne_of_transGen h, h⟩⟩

@[simp]
theorem mem_predClosed {u v : V} : u ∈ predClosed G v ↔ ReflTransGen G.Adj u v := by
  classical simp [predClosed]

theorem self_mem_predClosed (v : V) : v ∈ predClosed G v :=
  (mem_predClosed G).mpr ReflTransGen.refl

theorem not_self_mem_pred (v : V) : v ∉ pred G v := by
  simp [mem_pred]

theorem predClosed_eq_insert_pred [DecidableEq V] (v : V) :
    predClosed G v = insert v (pred G v) := by
  ext u
  simp only [mem_predClosed, Finset.mem_insert, mem_pred, reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, h⟩
  · rintro (rfl | ⟨-, h⟩)
    · exact Or.inl rfl
    · exact Or.inr h

theorem card_predClosed (v : V) : (predClosed G v).card = (pred G v).card + 1 := by
  classical
  rw [predClosed_eq_insert_pred, Finset.card_insert_of_notMem (not_self_mem_pred G v)]

theorem card_predClosed_pos (v : V) : 0 < (predClosed G v).card := by
  rw [card_predClosed]
  omega

theorem predClosed_eq_singleton_of_isSource {v : V} (hv : IsSource G v) :
    predClosed G v = {v} := by
  ext u
  simp only [mem_predClosed, Finset.mem_singleton]
  constructor
  · intro huv
    rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | ht
    · rfl
    · cases ht with
      | single h => exact (hv u h).elim
      | tail _ h => exact (hv _ h).elim
  · rintro rfl
    exact ReflTransGen.refl

@[simp]
theorem mem_succ {u v : V} : u ∈ succ G v ↔ u ≠ v ∧ TransGen G.Adj v u := by
  classical simp [succ]

theorem mem_succ_of_isDAG (hG : IsDAG G) {u v : V} : u ∈ succ G v ↔ TransGen G.Adj v u := by
  rw [mem_succ]
  exact ⟨fun h => h.2, fun h => ⟨(hG.ne_of_transGen h).symm, h⟩⟩

@[simp]
theorem mem_succClosed {u v : V} : u ∈ succClosed G v ↔ ReflTransGen G.Adj v u := by
  classical simp [succClosed]

theorem self_mem_succClosed (v : V) : v ∈ succClosed G v :=
  (mem_succClosed G).mpr ReflTransGen.refl

theorem predClosed_subset_of_reflTransGen {u v : V} (h : ReflTransGen G.Adj u v) :
    predClosed G u ⊆ predClosed G v :=
  fun _ hw => (mem_predClosed G).mpr (ReflTransGen.trans ((mem_predClosed G).mp hw) h)

theorem succClosed_subset_of_reflTransGen {u v : V} (h : ReflTransGen G.Adj u v) :
    succClosed G v ⊆ succClosed G u :=
  fun _ hw => (mem_succClosed G).mpr (ReflTransGen.trans h ((mem_succClosed G).mp hw))

theorem pred_eq_biUnion_inNeighbors [DecidableEq V] (hG : IsDAG G) (v : V) :
    pred G v = (inNeighbors G v).biUnion (predClosed G) := by
  ext u
  rw [mem_pred_of_isDAG G hG, Finset.mem_biUnion]
  constructor
  · intro huv
    cases huv with
    | single h => exact ⟨u, (mem_inNeighbors G).mpr h, self_mem_predClosed G u⟩
    | tail h1 h2 =>
      exact ⟨_, (mem_inNeighbors G).mpr h2, (mem_predClosed G).mpr h1.to_reflTransGen⟩
  · rintro ⟨w, hwv, huw⟩
    exact TransGen.tail' ((mem_predClosed G).mp huw) ((mem_inNeighbors G).mp hwv)

end GraphFinsets

/-- An antichain in `G`: a set of vertices pairwise unreachable from each other. -/
def IsAntichain {V : Type*} (G : Digraph V) (S : Finset V) : Prop :=
  _root_.IsAntichain (ReflTransGen G.Adj) (S : Set V)

/-- A chain in `G`: a set of vertices pairwise comparable by directed reachability. -/
def IsChain {V : Type*} (G : Digraph V) (C : Finset V) : Prop :=
  _root_.IsChain (ReflTransGen G.Adj) (C : Set V)

theorem isAntichain_iff {V : Type*} {G : Digraph V} {S : Finset V} :
    IsAntichain G S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ ReflTransGen G.Adj u v := by
  simp [IsAntichain, _root_.IsAntichain, Set.Pairwise]

theorem isChain_iff {V : Type*} {G : Digraph V} {C : Finset V} :
    IsChain G C ↔
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ReflTransGen G.Adj u v ∨ ReflTransGen G.Adj v u := by
  simp [IsChain, _root_.IsChain, Set.Pairwise]

theorem isAntichain_empty {V : Type*} (G : Digraph V) : IsAntichain G ∅ := by
  simp [isAntichain_iff]

theorem isAntichain_singleton {V : Type*} (G : Digraph V) (v : V) : IsAntichain G {v} := by
  simp [isAntichain_iff]

theorem IsAntichain.subset {V : Type*} {G : Digraph V} {S T : Finset V}
    (hT : IsAntichain G T) (hST : S ⊆ T) : IsAntichain G S :=
  _root_.IsAntichain.subset hT (Finset.coe_subset.mpr hST)

/-- The width of a finite digraph `G`: maximum cardinality of an antichain in `G`. -/
noncomputable def width {V : Type*} [Fintype V] (G : Digraph V) : ℕ := by
  classical exact Finset.univ.sup fun S : Finset V => if IsAntichain G S then S.card else 0

theorem card_le_width_of_isAntichain {V : Type*} [Fintype V] {G : Digraph V}
    {S : Finset V} (hS : IsAntichain G S) : S.card ≤ width G := by
  classical
  have := Finset.le_sup (s := (Finset.univ : Finset (Finset V)))
    (f := fun T : Finset V => if IsAntichain G T then T.card else 0) (Finset.mem_univ S)
  simpa [width, hS] using this

theorem width_le_iff {V : Type*} [Fintype V] {G : Digraph V} {k : ℕ} :
    width G ≤ k ↔ ∀ S : Finset V, IsAntichain G S → S.card ≤ k := by
  classical
  simp only [width, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h S hS
    simpa [hS] using h S
  · intro h S
    split_ifs with hS
    · exact h S hS
    · exact Nat.zero_le k

theorem exists_isAntichain_card_eq_width {V : Type*} [Fintype V] (G : Digraph V) :
    ∃ S : Finset V, IsAntichain G S ∧ S.card = width G := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset V))
    Finset.univ_nonempty (fun T : Finset V => if IsAntichain G T then T.card else 0)
  by_cases hA : IsAntichain G S
  · refine ⟨S, hA, ?_⟩
    simpa [width, hA] using hS.symm
  · refine ⟨∅, isAntichain_empty G, ?_⟩
    have hw : width G = 0 := by simpa [width, hA] using hS
    simp [hw]

/-! ### Allocations and item labelings -/

/-- An allocation of indivisible items in `V` to agents in `K`: assigns pairwise disjoint sets
of items to distinct agents. -/
@[ext]
structure Allocation (V K : Type*) where
  /-- Set of items assigned to each agent. -/
  assign : K → Finset V
  /-- Distinct agents receive pairwise disjoint item bundles. -/
  disjoint : Pairwise fun i j => Disjoint (assign i) (assign j)

namespace Allocation

variable {V K : Type*}

/-- The empty allocation assigning no items to any agent. -/
def empty : Allocation V K where
  assign _ := ∅
  disjoint _ _ _ := Finset.disjoint_empty_left _

instance instInhabited : Inhabited (Allocation V K) := ⟨empty⟩

theorem eq_of_mem_assign (π : Allocation V K) {i j : K} {v : V}
    (hi : v ∈ π.assign i) (hj : v ∈ π.assign j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (π.disjoint hne) hi hj

/-- The item labeling `λ_π : V → Option K` induced by an allocation `π`. -/
noncomputable def toLabeling (π : Allocation V K) (v : V) : Option K := by
  classical exact if h : ∃ i : K, v ∈ π.assign i then some h.choose else none

theorem toLabeling_eq_some_iff (π : Allocation V K) {v : V} {i : K} :
    π.toLabeling v = some i ↔ v ∈ π.assign i := by
  classical
  unfold toLabeling
  split_ifs with h
  · constructor
    · intro heq
      have hci : h.choose = i := Option.some.inj heq
      exact hci ▸ h.choose_spec
    · intro hv
      exact congrArg some (π.eq_of_mem_assign h.choose_spec hv)
  · constructor
    · intro heq; cases heq
    · intro hv; exact (h ⟨i, hv⟩).elim

theorem toLabeling_eq_none_iff (π : Allocation V K) {v : V} :
    π.toLabeling v = none ↔ ∀ i : K, v ∉ π.assign i := by
  classical
  unfold toLabeling
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · intro hall; obtain ⟨i, hi⟩ := h; exact (hall i hi).elim
  · push Not at h
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- Construct an allocation from an item labeling `f : V → Option K`. -/
noncomputable def ofLabeling [Fintype V] (f : V → Option K) : Allocation V K where
  assign i := by classical exact Finset.univ.filter fun v => f v = some i
  disjoint i j hij := by
    classical
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Option.some.inj (hvi.symm.trans hvj))

@[simp]
theorem mem_ofLabeling_assign [Fintype V] (f : V → Option K) (i : K) (v : V) :
    v ∈ (ofLabeling f).assign i ↔ f v = some i := by
  classical simp [ofLabeling]

@[simp]
theorem toLabeling_ofLabeling [Fintype V] (f : V → Option K) :
    (ofLabeling f).toLabeling = f := by
  funext v
  cases hfv : f v with
  | none =>
    rw [toLabeling_eq_none_iff]
    intro i hi
    rw [mem_ofLabeling_assign] at hi
    rw [hfv] at hi
    cases hi
  | some i =>
    rw [toLabeling_eq_some_iff, mem_ofLabeling_assign, hfv]

@[simp]
theorem ofLabeling_toLabeling [Fintype V] (π : Allocation V K) :
    ofLabeling π.toLabeling = π := by
  ext i v
  rw [mem_ofLabeling_assign, toLabeling_eq_some_iff]

/-- Equivalence between allocations `Allocation V K` and item labelings `V → Option K`. -/
noncomputable def equivLabeling [Fintype V] : Allocation V K ≃ (V → Option K) where
  toFun := toLabeling
  invFun := ofLabeling
  left_inv := ofLabeling_toLabeling
  right_inv := toLabeling_ofLabeling

/-- Finite type instance on allocations over finite item and agent sets. -/
noncomputable instance instFinite [Finite V] [Finite K] : Finite (Allocation V K) := by
  cases nonempty_fintype V
  exact Finite.of_equiv (V → Option K) equivLabeling.symm

/-- Construct an allocation from an injective map `f : V ↪ K`, assigning `{v}` to agent `f v`. -/
noncomputable def ofEmbedding [Fintype V] (f : V ↪ K) : Allocation V K :=
  ofLabeling (fun v => some (f v))

theorem mem_ofEmbedding_assign [Fintype V] (f : V ↪ K) (i : K) (v : V) :
    v ∈ (ofEmbedding f).assign i ↔ f v = i := by
  simp [ofEmbedding]

theorem ofEmbedding_toLabeling [Fintype V] (f : V ↪ K) (v : V) :
    (ofEmbedding f).toLabeling v = some (f v) := by
  simp [ofEmbedding]

end Allocation

/-! ### Dominance, satisfaction, dissatisfaction, and optimality -/

section Dissatisfaction

variable {V K : Type*}

/-- Agent `i` dominates item `v` under allocation `π` if `i` receives some item in `pred[v]`. -/
def agentDominates (G : Digraph V) (π : Allocation V K) (i : K) (v : V) : Prop :=
  ∃ u ∈ π.assign i, ReflTransGen G.Adj u v

theorem agentDominates_iff {G : Digraph V} {π : Allocation V K} {i : K} {v : V} :
    agentDominates G π i v ↔ ∃ u ∈ π.assign i, ReflTransGen G.Adj u v := by rfl

theorem agentDominates_iff_predClosed [Fintype V] {G : Digraph V} {π : Allocation V K}
    {i : K} {v : V} :
    agentDominates G π i v ↔ ∃ u ∈ predClosed G v, π.toLabeling u = some i := by
  simp only [agentDominates, mem_predClosed, Allocation.toLabeling_eq_some_iff]
  exact ⟨fun ⟨u, hui, huv⟩ => ⟨u, huv, hui⟩, fun ⟨u, huv, hui⟩ => ⟨u, hui, huv⟩⟩

theorem agentDominates_of_mem {G : Digraph V} {π : Allocation V K} {i : K} {v : V}
    (hv : v ∈ π.assign i) : agentDominates G π i v :=
  ⟨v, hv, ReflTransGen.refl⟩

theorem agentDominates_trans {G : Digraph V} {π : Allocation V K} {i : K} {u v : V}
    (hu : agentDominates G π i u) (huv : ReflTransGen G.Adj u v) : agentDominates G π i v := by
  obtain ⟨w, hwi, hwu⟩ := hu
  exact ⟨w, hwi, ReflTransGen.trans hwu huv⟩

/-- The set of agents dominating vertex `v` under allocation `π`. -/
noncomputable def dominatingAgents [Fintype K] (G : Digraph V) (π : Allocation V K) (v : V) :
    Finset K := by
  classical exact Finset.univ.filter fun i => agentDominates G π i v

@[simp]
theorem mem_dominatingAgents [Fintype K] {G : Digraph V} {π : Allocation V K} {i : K} {v : V} :
    i ∈ dominatingAgents G π v ↔ agentDominates G π i v := by
  classical simp [dominatingAgents]

/-- Dissatisfaction `δ_π(i)` of agent `i`: number of items in `V` not dominated by agent `i`. -/
noncomputable def dissatisfaction [Fintype V] (G : Digraph V) (π : Allocation V K) (i : K) : ℕ := by
  classical exact (Finset.univ.filter fun v => ¬ agentDominates G π i v).card

theorem dissatisfaction_eq_card_filter [Fintype V] (G : Digraph V) (π : Allocation V K) (i : K)
    [DecidablePred fun v => ¬ agentDominates G π i v] :
    dissatisfaction G π i = (Finset.univ.filter fun v => ¬ agentDominates G π i v).card := by
  classical
  unfold dissatisfaction
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem dissatisfaction_congr [Fintype V] {G : Digraph V} {π₁ π₂ : Allocation V K} {i₁ i₂ : K}
    (h : ∀ v : V, agentDominates G π₁ i₁ v ↔ agentDominates G π₂ i₂ v) :
    dissatisfaction G π₁ i₁ = dissatisfaction G π₂ i₂ := by
  classical
  rw [dissatisfaction_eq_card_filter, dissatisfaction_eq_card_filter]
  congr 1
  ext v
  simp [h]

theorem card_sources_eq_sum [Fintype V] (G : Digraph V) [DecidablePred (IsSource G)] :
    (sources G).card = ∑ v : V, if IsSource G v then 1 else 0 := by
  classical
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp [mem_sources]

/-- Satisfaction `s_π(i)` of agent `i`: number of items in `V` dominated by agent `i`. -/
noncomputable def satisfaction [Fintype V] (G : Digraph V) (π : Allocation V K) (i : K) : ℕ := by
  classical exact (Finset.univ.filter fun v => agentDominates G π i v).card

theorem satisfaction_add_dissatisfaction [Fintype V] (G : Digraph V) (π : Allocation V K) (i : K) :
    satisfaction G π i + dissatisfaction G π i = Fintype.card V := by
  classical
  unfold satisfaction dissatisfaction
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem satisfaction_eq_card_biUnion_succClosed [Fintype V] [DecidableEq V] (G : Digraph V)
    (π : Allocation V K) (i : K) :
    satisfaction G π i = ((π.assign i).biUnion (succClosed G)).card := by
  classical
  unfold satisfaction
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_biUnion]
  simp [agentDominates]

theorem dissatisfaction_empty [Fintype V] (G : Digraph V) (π : Allocation V K) {i : K}
    (hi : π.assign i = ∅) : dissatisfaction G π i = Fintype.card V := by
  classical
  have hs : satisfaction G π i = 0 := by
    rw [satisfaction_eq_card_biUnion_succClosed, hi]
    simp
  have h := satisfaction_add_dissatisfaction G π i
  omega

/-- Total dissatisfaction `∑_{i ∈ K} δ_π(i)` of an allocation `π`. -/
noncomputable def totalDissatisfaction [Fintype V] [Fintype K]
    (G : Digraph V) (π : Allocation V K) : ℕ :=
  ∑ i : K, dissatisfaction G π i

theorem totalDissatisfaction_eq_sum [Fintype V] [Fintype K]
    (G : Digraph V) (π : Allocation V K) :
    totalDissatisfaction G π = ∑ i : K, dissatisfaction G π i := by rfl

/-- Double-counting identity: total dissatisfaction equals the sum over items `v ∈ V` of the
number of agents not dominating `v`. -/
theorem totalDissatisfaction_eq_sum_vertices [Fintype V] [Fintype K]
    (G : Digraph V) (π : Allocation V K) :
    totalDissatisfaction G π = ∑ v : V, (Fintype.card K - (dominatingAgents G π v).card) := by
  classical
  unfold totalDissatisfaction dissatisfaction
  have h1 : ∀ i : K,
      (Finset.univ.filter fun v : V => ¬ agentDominates G π i v).card =
        ∑ v : V, if ¬ agentDominates G π i v then 1 else 0 := by
    intro i; simp [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h2 : (∑ i : K, if ¬ agentDominates G π i v then 1 else 0) =
      (Finset.univ.filter fun i : K => ¬ agentDominates G π i v).card := by
    simp [Finset.card_filter]
  rw [h2]
  have h3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset K)) (p := fun i => agentDominates G π i v)
  rw [Finset.card_univ] at h3
  have h4 : (dominatingAgents G π v).card =
      (Finset.univ.filter fun i : K => agentDominates G π i v).card := by
    simp [dominatingAgents]
  omega

/-- An allocation `π` is optimal for `CG Min-Sum Dissatisfaction` on `G` if it minimizes total
dissatisfaction over all allocations. -/
def IsOptimal [Fintype V] [Fintype K] (G : Digraph V) (π : Allocation V K) : Prop :=
  ∀ π' : Allocation V K, totalDissatisfaction G π ≤ totalDissatisfaction G π'

theorem isOptimal_iff [Fintype V] [Fintype K] {G : Digraph V} {π : Allocation V K} :
    IsOptimal G π ↔
      ∀ π' : Allocation V K, totalDissatisfaction G π ≤ totalDissatisfaction G π' := by
  rfl

/-- Every finite preference graph and finite agent set admits an optimal allocation. -/
theorem exists_isOptimal [Fintype V] [Fintype K] (G : Digraph V) :
    ∃ π : Allocation V K, IsOptimal G π := by
  classical
  have : Fintype (Allocation V K) := Fintype.ofFinite (Allocation V K)
  obtain ⟨π, -, hπ⟩ := Finset.exists_min_image (Finset.univ : Finset (Allocation V K))
    (totalDissatisfaction G) ⟨Allocation.empty, Finset.mem_univ _⟩
  exact ⟨π, fun π' => hπ π' (Finset.mem_univ π')⟩

/-- Minimum achievable total dissatisfaction over all allocations on `(G, K)`. -/
noncomputable def optDissatisfaction [Fintype V] (K : Type*) [Fintype K] (G : Digraph V) : ℕ :=
  sInf (Set.range (totalDissatisfaction (K := K) G))

theorem optDissatisfaction_le [Fintype V] [Fintype K] (G : Digraph V) (π : Allocation V K) :
    optDissatisfaction K G ≤ totalDissatisfaction G π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem IsOptimal.totalDissatisfaction_eq [Fintype V] [Fintype K] {G : Digraph V}
    {π : Allocation V K} (hπ : IsOptimal G π) :
    totalDissatisfaction G π = optDissatisfaction K G := by
  refine le_antisymm ?_ (optDissatisfaction_le G π)
  exact le_csInf ⟨totalDissatisfaction G π, π, rfl⟩ (by rintro _ ⟨π', rfl⟩; exact hπ π')

theorem isOptimal_iff_eq_optDissatisfaction [Fintype V] [Fintype K] {G : Digraph V}
    {π : Allocation V K} :
    IsOptimal G π ↔ totalDissatisfaction G π = optDissatisfaction K G := by
  constructor
  · exact IsOptimal.totalDissatisfaction_eq
  · intro heq π'
    rw [heq]
    exact optDissatisfaction_le G π'

end Dissatisfaction

end Papers.arxiv_2402_00921
