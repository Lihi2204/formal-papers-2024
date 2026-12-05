module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Dijkstra, Andrei Gagarin, Padraig
   Corcoran, Rhyd Lewis, "Greedy and randomized heuristics for optimization of k-domination
   models in digraphs and road networks", arXiv:2409.04226 (v1),
   https://arxiv.org/abs/2409.04226v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.KDomination.Basic
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Digraph Models, Reachability Digraphs, and Facility-Location Duality in Road Networks

This module formalizes the foundational digraph preliminaries, arc-weighted road network models,
reachability digraphs, refuelling-versus-emergency facility duality, integer linear programming
(ILP) characterization, and concrete network witnesses from Dijkstra, Gagarin, Corcoran, and
Lewis (`arXiv:2409.04226v1`):

1. **Digraph and simple-graph preliminaries**:
   undirected vertex adjacency `AreAdjacent` in a digraph `D`, its invariance under arc reversal,
   the arc-count identity `G.toDigraph.arcCount = 2 * G.edgeFinset.card` for bidirected simple
   graphs, and directed handshaking `∑ v, D.outDegree v = ∑ v, D.inDegree v`.
2. **Arc-weighted road networks and reachability digraphs**:
   `RoadNetwork V` (a loopless digraph equipped with real-valued arc weights permitting negative
   weights from regenerative braking), directed walk weights `walkWeight`, the threshold
   reachability digraph `reachabilityDigraph N r`, monotonicity in `r` and antitonicity of
   `kDominationNumber`, the nonnegative-weight simple-path equivalence
   `exists_isPath_walkWeight_le` underlying Dijkstra's shortest-path computation, and an explicit
   `Fin 3` regenerative-braking counterexample `regenerativeRoadNetwork` where a non-simple walk
   achieves strictly smaller weight than every simple path.
3. **Refuelling-facility vs. emergency-facility duality**:
   characterization of `k`-dominating finsets of `D.reverse` via out-neighborhood intersections
   (`isKDominatingFinset_reverse_iff`), and the dual characterization of `k`-dominating finsets in
   `(reachabilityDigraph N r).reverse` (refuelling facilities reachable from drivers within cost
   `r`) versus `reachabilityDigraph N r` (emergency facilities reaching destinations within cost
   `r`).
4. **ILP formulation and Birmingham-style road-network witness**:
   equivalence and optimality theorems (`roadNetwork_ilp_equivalence`,
   `roadNetwork_ilp_optimality`) connecting `Digraph.IsKDominatingILP` on
   `(reachabilityDigraph N r).reverse` to `kDominationNumber`, together with a concrete `Fin 5`
   road network `birminghamSampleNetwork` featuring a directed roundabout cycle, a two-way street,
   and a one-way exit street, with verified `k`-domination numbers for `k = 1` and `k = 2`.

## Main declarations

- `AreAdjacent`, `simpleGraph_toDigraph_arcCount`, `sum_outDegree_eq_sum_inDegree_paper`
- `RoadNetwork`, `walkWeight`, `reachabilityDigraph`, `reachabilityDigraph_mono`,
  `kDominationNumber_reachabilityDigraph_anti`, `exists_isPath_walkWeight_le`,
  `reachabilityDigraph_adj_iff_isPath_of_nonneg`, `regenerativeRoadNetwork`
- `isKDominatingFinset_reverse_iff`, `isKDominatingFinset_reverse_reachabilityDigraph_iff`,
  `isKDominatingFinset_reachabilityDigraph_iff`
- `roadNetwork_ilp_equivalence`, `roadNetwork_ilp_optimality`, `birminghamSampleNetwork`

## Source correspondence

- `DiGraphs_v14a_arXiv.tex`:
  - Section 1.1 (*Digraphs*): `AreAdjacent`, `areAdjacent_reverse_iff`,
    `simpleGraph_toDigraph_arcCount`, `sum_outDegree_eq_sum_inDegree_paper`.
  - Section 1.2 (*Reachability digraphs for vehicles in road networks*) and Figure 1:
    `RoadNetwork`, `walkWeight`, `reachabilityDigraph`, `reachabilityDigraph_isLoopless`,
    `reachabilityDigraph_mono`, `kDominationNumber_reachabilityDigraph_anti`.
  - Section 1.3 (*Multiple dominating sets in digraphs*): `isKDominatingFinset_reverse_iff`,
    `isKDominatingFinset_reverse_reachabilityDigraph_iff`,
    `isKDominatingFinset_reachabilityDigraph_iff`.
  - Section 4.1 (*ILP formulation and experiments with a deterministic ILP solver*):
    `roadNetwork_ilp_equivalence`, `roadNetwork_ilp_optimality`.
  - Section 4.3 (*Road networks of Birmingham and the West Midlands conurbation*):
    `exists_isPath_walkWeight_le`, `reachabilityDigraph_adj_iff_isPath_of_nonneg`,
    `regenerativeRoadNetwork`, `birminghamSampleNetwork`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_04226

open Finset

/-! ### 1. Digraph and Simple-Graph Preliminaries -/

section DigraphPreliminaries

variable {V : Type*}

/-- Two vertices `u` and `v` are adjacent in a digraph `D` if at least one of the directed arcs
`(u, v)` or `(v, u)` is present in `D`. -/
def AreAdjacent (D : Digraph V) (u v : V) : Prop :=
  D.Adj u v ∨ D.Adj v u

/-- Definitional unfolding of `AreAdjacent`. -/
lemma areAdjacent_def (D : Digraph V) (u v : V) :
    AreAdjacent D u v = (D.Adj u v ∨ D.Adj v u) := rfl

/-- Characterization of undirected adjacency `AreAdjacent D u v` in terms of arcs of `D`. -/
@[simp, grind =] theorem areAdjacent_iff {D : Digraph V} {u v : V} :
    AreAdjacent D u v ↔ D.Adj u v ∨ D.Adj v u := .rfl

/-- Undirected adjacency in a digraph is symmetric. -/
theorem areAdjacent_symm {D : Digraph V} {u v : V} (h : AreAdjacent D u v) :
    AreAdjacent D v u :=
  h.symm

/-- Commutativity of undirected adjacency in a digraph. -/
theorem areAdjacent_comm (D : Digraph V) (u v : V) :
    AreAdjacent D u v ↔ AreAdjacent D v u :=
  or_comm

/-- Reversing all arcs of a digraph preserves undirected vertex adjacency. -/
theorem areAdjacent_reverse_iff {D : Digraph V} {u v : V} :
    AreAdjacent D.reverse u v ↔ AreAdjacent D u v := by
  simp [areAdjacent_iff, or_comm]

/-- Undirected adjacency in the bidirected digraph `G.toDigraph` coincides with adjacency in `G`. -/
theorem areAdjacent_toDigraph_iff {G : SimpleGraph V} {u v : V} :
    AreAdjacent G.toDigraph u v ↔ G.Adj u v :=
  ⟨fun h ↦ h.elim id fun hvu ↦ hvu.symm, fun h ↦ .inl h⟩

/-- The bidirected digraph associated with a finite simple graph `G` has `2 * G.edgeFinset.card`
directed arcs. -/
theorem simpleGraph_toDigraph_arcCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.arcCount = 2 * G.edgeFinset.card := by
  classical
  rw [← Digraph.sum_outDegree_eq_arcCount]
  have hdeg : ∀ v : V, G.toDigraph.outDegree v = G.degree v := fun v ↦ by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]
  exact G.sum_degrees_eq_twice_card_edges

/-- Directed handshaking balance: the sum of outdegrees over all vertices of a finite digraph
equals the sum of indegrees. -/
theorem sum_outDegree_eq_sum_inDegree_paper [Fintype V] (D : Digraph V) :
    ∑ v : V, D.outDegree v = ∑ v : V, D.inDegree v :=
  D.sum_outDegree_eq_sum_inDegree

/-- Average outdegree equals average indegree on any finite digraph. -/
theorem averageOutDegree_eq_averageInDegree [Fintype V] (D : Digraph V) :
    (∑ v : V, (D.outDegree v : ℝ)) / Fintype.card V =
      (∑ v : V, (D.inDegree v : ℝ)) / Fintype.card V := by
  have hsum : (∑ v : V, (D.outDegree v : ℝ)) = ∑ v : V, (D.inDegree v : ℝ) := by
    exact_mod_cast D.sum_outDegree_eq_sum_inDegree
  rw [hsum]

end DigraphPreliminaries

/-! ### 2. Arc-Weighted Road Networks and Reachability Digraphs -/

section RoadNetworks

/-- An arc-weighted road network on vertex type `V`, modeled as a loopless digraph equipped with
real-valued arc weights (permitting negative weights such as energy recovery from regenerative
braking). -/
@[ext] structure RoadNetwork (V : Type*) where
  /-- Underlying directed road-segment graph on intersections and dead-ends. -/
  graph : Digraph V
  /-- Road segments connect distinct vertices (no self-loops). -/
  isLoopless : graph.IsLoopless
  /-- Real-valued travel distance or energy cost assigned to ordered pairs of vertices. -/
  weight : V → V → ℝ

variable {V : Type*}

/-- Adjacent vertices in a road network are distinct. -/
theorem RoadNetwork.ne_of_adj (N : RoadNetwork V) {u v : V} (h : N.graph.Adj u v) : u ≠ v :=
  N.isLoopless.ne_of_adj h

/-- The total weight of a directed walk in a road network `N`, summing `N.weight` along all
traversed arcs. -/
def walkWeight (N : RoadNetwork V) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk N.graph.AdjHom u v → ℝ
  | _, .nil _ => 0
  | w, .cons (t := v) p _ => walkWeight N p + N.weight v w

/-- The empty walk at `u` has weight `0`. -/
@[simp] theorem walkWeight_nil (N : RoadNetwork V) (u : V) :
    walkWeight N (TauCeti.ArrowWalk.nil u) = 0 := rfl

/-- Appending an arc `(v, w)` to a walk adds `N.weight v w` to its total weight. -/
@[simp] theorem walkWeight_cons (N : RoadNetwork V) {u v w : V}
    (p : TauCeti.ArrowWalk N.graph.AdjHom u v) (e : N.graph.AdjHom v w) :
    walkWeight N (p.cons e) = walkWeight N p + N.weight v w := rfl

/-- A single-arc walk along `e : N.graph.AdjHom u v` has weight `N.weight u v`. -/
theorem walkWeight_single (N : RoadNetwork V) {u v : V} (e : N.graph.AdjHom u v) :
    walkWeight N ((TauCeti.ArrowWalk.nil u).cons e) = N.weight u v := by
  simp

/-- Concatenating two walks adds their weights. -/
theorem walkWeight_append (N : RoadNetwork V) {u v w : V}
    (p : TauCeti.ArrowWalk N.graph.AdjHom u v) (q : TauCeti.ArrowWalk N.graph.AdjHom v w) :
    walkWeight N (p.comp q) = walkWeight N p + walkWeight N q := by
  induction q with
  | nil => simp
  | cons q e ih => simp [ih, add_assoc]

/-- If every arc of `N` has nonnegative weight, then every directed walk has nonnegative weight. -/
theorem walkWeight_nonneg_of_nonneg (N : RoadNetwork V)
    (hnn : ∀ u v : V, N.graph.Adj u v → 0 ≤ N.weight u v) {u v : V}
    (p : TauCeti.ArrowWalk N.graph.AdjHom u v) :
    0 ≤ walkWeight N p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [walkWeight_cons]
    exact add_nonneg ih (hnn _ _ e.down)

private def pathWeight {V : Type*} [Quiver V] (w : ∀ x y : V, (x ⟶ y) → ℝ) {u : V} :
    ∀ {v : V}, Quiver.Path u v → ℝ
  | _, .nil => 0
  | y, @Quiver.Path.cons _ _ _ x _ p e => pathWeight w p + w x y e

@[simp] private lemma pathWeight_nil {V : Type*} [Quiver V] (w : ∀ x y : V, (x ⟶ y) → ℝ)
    (u : V) : pathWeight w (Quiver.Path.nil : Quiver.Path u u) = 0 := rfl

@[simp] private lemma pathWeight_cons {V : Type*} [Quiver V] (w : ∀ x y : V, (x ⟶ y) → ℝ)
    {u x y : V} (p : Quiver.Path u x) (e : x ⟶ y) :
    pathWeight w (p.cons e) = pathWeight w p + w x y e := rfl

private lemma pathWeight_comp {V : Type*} [Quiver V] (w : ∀ x y : V, (x ⟶ y) → ℝ)
    {u v z : V} (p : Quiver.Path u v) (q : Quiver.Path v z) :
    pathWeight w (p.comp q) = pathWeight w p + pathWeight w q := by
  induction q with
  | nil => simp
  | cons q e ih => simp [ih, add_assoc]

private lemma pathWeight_nonneg {V : Type*} [Quiver V] (w : ∀ x y : V, (x ⟶ y) → ℝ)
    (hw : ∀ x y e, 0 ≤ w x y e) {u v : V} (p : Quiver.Path u v) :
    0 ≤ pathWeight w p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [pathWeight_cons]
    exact add_nonneg ih (hw _ _ e)

private lemma exists_isPath_pathWeight_le {Q : V → V → Type*} (w : ∀ x y, Q x y → ℝ)
    (hw : ∀ x y e, 0 ≤ w x y e) {u v : V} (p : TauCeti.ArrowWalk Q u v) :
    ∃ q : TauCeti.ArrowWalk Q u v, q.IsPath ∧
      @pathWeight V ⟨Q⟩ w u v q ≤ @pathWeight V ⟨Q⟩ w u v p := by
  induction p with
  | nil => exact ⟨.nil u, TauCeti.ArrowWalk.isPath_nil u, le_rfl⟩
  | @cons x y p e ih =>
    obtain ⟨p', hp', hle⟩ := ih
    by_cases hy : y ∈ TauCeti.ArrowWalk.vertices p'
    · obtain ⟨q₁, q₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p' _ hy
      have hp : p' = TauCeti.ArrowWalk.comp (Q := Q) q₁ q₂ := hp
      subst hp
      refine ⟨q₁, hp'.of_comp_left, ?_⟩
      have hq₂ : 0 ≤ @pathWeight V ⟨Q⟩ w y x q₂ := @pathWeight_nonneg V ⟨Q⟩ w hw y x q₂
      have he : 0 ≤ w x y e := hw x y e
      rw [@pathWeight_comp V ⟨Q⟩ w u y x q₁ q₂] at hle
      simp only [@pathWeight_cons V ⟨Q⟩ w u x y p e]
      linarith
    · refine ⟨p'.cons e, ?_, ?_⟩
      · rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
        exact List.Nodup.concat hy ((TauCeti.ArrowWalk.isPath_def p').mp hp')
      · simp only [@pathWeight_cons V ⟨Q⟩ w u x y p' e, @pathWeight_cons V ⟨Q⟩ w u x y p e]
        linarith

private lemma walkWeight_eq_pathWeight (N : RoadNetwork V) {u v : V}
    (p : TauCeti.ArrowWalk N.graph.AdjHom u v) :
    walkWeight N p = @pathWeight V ⟨N.graph.AdjHom⟩ (fun x y _ ↦ N.weight x y) u v p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [walkWeight_cons, ih]

/-- The reachability digraph associated with a road network `N` and reachability threshold `r`:
an arc `(u, v)` is present iff `u ≠ v` and `v` is reachable from `u` along a directed walk in `N`
of total weight at most `r`. -/
def reachabilityDigraph (N : RoadNetwork V) (r : ℝ) : Digraph V where
  Adj u v := u ≠ v ∧ ∃ p : TauCeti.ArrowWalk N.graph.AdjHom u v, walkWeight N p ≤ r

/-- Definitional unfolding of `reachabilityDigraph`. -/
lemma reachabilityDigraph_def (N : RoadNetwork V) (r : ℝ) :
    reachabilityDigraph N r =
      ⟨fun u v ↦ u ≠ v ∧ ∃ p : TauCeti.ArrowWalk N.graph.AdjHom u v, walkWeight N p ≤ r⟩ := rfl

/-- Adjacency characterization for `reachabilityDigraph N r`. -/
@[simp, grind =] theorem reachabilityDigraph_adj (N : RoadNetwork V) (r : ℝ) (u v : V) :
    (reachabilityDigraph N r).Adj u v ↔
      u ≠ v ∧ ∃ p : TauCeti.ArrowWalk N.graph.AdjHom u v, walkWeight N p ≤ r := .rfl

/-- Every reachability digraph is loopless. -/
theorem reachabilityDigraph_isLoopless (N : RoadNetwork V) (r : ℝ) :
    (reachabilityDigraph N r).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v ⟨hne, _⟩
  exact hne rfl

/-- Increasing the reachability threshold `r` enlarges the reachability digraph. -/
@[gcongr, mono] theorem reachabilityDigraph_mono (N : RoadNetwork V) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    reachabilityDigraph N r₁ ≤ reachabilityDigraph N r₂ :=
  fun _ _ ⟨hne, p, hp⟩ ↦ ⟨hne, p, hp.trans hr⟩

/-- Increasing the reachability threshold `r` cannot increase the `k`-domination number of
`reachabilityDigraph N r`. -/
theorem kDominationNumber_reachabilityDigraph_anti [Fintype V] (N : RoadNetwork V)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (k : ℕ) :
    (reachabilityDigraph N r₂).kDominationNumber k ≤
      (reachabilityDigraph N r₁).kDominationNumber k :=
  Digraph.kDominationNumber_anti (reachabilityDigraph_mono N hr) k

/-- Increasing the reachability threshold `r` cannot increase the `k`-domination number of
`(reachabilityDigraph N r).reverse`. -/
theorem kDominationNumber_reverse_reachabilityDigraph_anti [Fintype V] (N : RoadNetwork V)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (k : ℕ) :
    (reachabilityDigraph N r₂).reverse.kDominationNumber k ≤
      (reachabilityDigraph N r₁).reverse.kDominationNumber k :=
  Digraph.kDominationNumber_anti (Digraph.reverse_mono (reachabilityDigraph_mono N hr)) k

/-- When all arc weights of `N` are nonnegative, every directed walk from `u` to `v` contains a
simple directed path from `u` to `v` of no greater total weight. -/
theorem exists_isPath_walkWeight_le (N : RoadNetwork V)
    (hnn : ∀ u v : V, N.graph.Adj u v → 0 ≤ N.weight u v) {u v : V}
    (p : TauCeti.ArrowWalk N.graph.AdjHom u v) :
    ∃ q : TauCeti.ArrowWalk N.graph.AdjHom u v, q.IsPath ∧ walkWeight N q ≤ walkWeight N p := by
  simp_rw [walkWeight_eq_pathWeight]
  exact exists_isPath_pathWeight_le (fun x y _ ↦ N.weight x y) (fun x y e ↦ hnn x y e.down) p

/-- Under nonnegative arc weights, reachability within threshold `r` is equivalent to the
existence of a simple directed path of weight at most `r` (justifying Dijkstra's algorithm). -/
theorem reachabilityDigraph_adj_iff_isPath_of_nonneg (N : RoadNetwork V)
    (hnn : ∀ u v : V, N.graph.Adj u v → 0 ≤ N.weight u v) (r : ℝ) (u v : V) :
    (reachabilityDigraph N r).Adj u v ↔
      u ≠ v ∧ ∃ q : TauCeti.ArrowWalk N.graph.AdjHom u v, q.IsPath ∧ walkWeight N q ≤ r := by
  rw [reachabilityDigraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨q, _, hq⟩ ↦ ⟨q, hq⟩⟩
  rintro ⟨p, hp⟩
  obtain ⟨q, hqpath, hqle⟩ := exists_isPath_walkWeight_le N hnn p
  exact ⟨q, hqpath, hqle.trans hp⟩

/-- Explicit `Fin 3` road network illustrating regenerative braking: uphill segment `(0, 1)` has
cost `1`, downhill segment `(1, 0)` recovers `-2` units of energy, and exit segment `(1, 2)` has
cost `1`. -/
def regenerativeRoadNetwork : RoadNetwork (Fin 3) where
  graph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) }
  isLoopless := by
    rw [Digraph.isLoopless_iff]
    intro v hv
    fin_cases v <;> simp at hv
  weight := fun u v ↦
    if u = 1 ∧ v = 0 then -2
    else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1
    else 0

private lemma list_fin3_eq_012_of_nodup_chain
    {l : List (Fin 3)} (hnd : l.Nodup) (hh : l.head? = some 0) (hl : l.getLast? = some 2)
    (hc : l.IsChain regenerativeRoadNetwork.graph.Adj) :
    l = [0, 1, 2] := by
  rcases l with _ | ⟨x, t⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨h0t, hndt⟩
    rcases t with _ | ⟨a, t'⟩
    · simp at hl
    · have ha0 : a ≠ 0 := fun h ↦ h0t (h ▸ List.mem_cons_self)
      rw [List.nodup_cons] at hndt
      rcases hndt with ⟨hat', hndt'⟩
      rcases t' with _ | ⟨b, t''⟩
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        rw [List.isChain_cons_cons] at hc
        exfalso
        have hadj : regenerativeRoadNetwork.graph.Adj 0 2 := hc.1
        simp [regenerativeRoadNetwork] at hadj
      · have hb0 : b ≠ 0 := fun h ↦ h0t (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
        have hba : b ≠ a := fun h ↦ hat' (h ▸ List.mem_cons_self)
        rcases t'' with _ | ⟨c, _⟩
        · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          have ha1 : a = 1 := by omega
          subst ha1
          rfl
        · exfalso
          have hc0 : c ≠ 0 := fun h ↦
            h0t (List.mem_cons_of_mem a (List.mem_cons_of_mem b (h ▸ List.mem_cons_self)))
          have hca : c ≠ a := fun h ↦
            hat' (List.mem_cons_of_mem b (h ▸ List.mem_cons_self))
          rw [List.nodup_cons] at hndt'
          have hcb : c ≠ b := fun h ↦ hndt'.1 (h ▸ List.mem_cons_self)
          omega

private lemma regenerativeRoadNetwork_isPath_weight_ge
    (q : TauCeti.ArrowWalk regenerativeRoadNetwork.graph.AdjHom 0 2) (hq : q.IsPath) :
    2 ≤ walkWeight regenerativeRoadNetwork q := by
  let e01 : regenerativeRoadNetwork.graph.AdjHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e12 : regenerativeRoadNetwork.graph.AdjHom 1 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let q₀ : TauCeti.ArrowWalk regenerativeRoadNetwork.graph.AdjHom 0 2 :=
    ((TauCeti.ArrowWalk.nil 0).cons e01).cons e12
  have hl : q.vertices = [0, 1, 2] :=
    list_fin3_eq_012_of_nodup_chain ((TauCeti.ArrowWalk.isPath_def q).mp hq)
      (@Quiver.Path.vertices_head? (Fin 3) ⟨regenerativeRoadNetwork.graph.AdjHom⟩ 0 2 q)
      q.vertices_getLast?
      (Digraph.isChain_vertices q)
  have hq_eq : q = q₀ := TauCeti.ArrowWalk.vertices_injective (hl.trans (by simp [q₀]))
  subst hq_eq
  simp only [q₀, walkWeight_cons, walkWeight_nil]
  have hw01 : regenerativeRoadNetwork.weight 0 1 = 1 := by simp [regenerativeRoadNetwork]
  have hw12 : regenerativeRoadNetwork.weight 1 2 = 1 := by simp [regenerativeRoadNetwork]
  linarith

/-- Regenerative-braking contrast: in `regenerativeRoadNetwork`, the non-simple walk
`0 → 1 → 0 → 1 → 2` has weight `1`, strictly less than the weight `2` of every simple path from
`0` to `2` (so `(0, 2)` is an arc of `reachabilityDigraph regenerativeRoadNetwork 1` despite no
simple path having weight `≤ 1`). -/
theorem regenerativeRoadNetwork_nonSimple_lt_isPath :
    (∃ p : TauCeti.ArrowWalk regenerativeRoadNetwork.graph.AdjHom 0 2,
      ¬ p.IsPath ∧ walkWeight regenerativeRoadNetwork p = 1 ∧
      ∀ q : TauCeti.ArrowWalk regenerativeRoadNetwork.graph.AdjHom 0 2,
        q.IsPath → walkWeight regenerativeRoadNetwork p < walkWeight regenerativeRoadNetwork q) ∧
    ((reachabilityDigraph regenerativeRoadNetwork 1).Adj 0 2 ∧
      ¬ ∃ q : TauCeti.ArrowWalk regenerativeRoadNetwork.graph.AdjHom 0 2,
        q.IsPath ∧ walkWeight regenerativeRoadNetwork q ≤ 1) := by
  let e01 : regenerativeRoadNetwork.graph.AdjHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e10 : regenerativeRoadNetwork.graph.AdjHom 1 0 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let e12 : regenerativeRoadNetwork.graph.AdjHom 1 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let p : TauCeti.ArrowWalk regenerativeRoadNetwork.graph.AdjHom 0 2 :=
    ((((TauCeti.ArrowWalk.nil 0).cons e01).cons e10).cons e01).cons e12
  have hp_wt : walkWeight regenerativeRoadNetwork p = 1 := by
    simp only [p, walkWeight_cons, walkWeight_nil]
    have hw01 : regenerativeRoadNetwork.weight 0 1 = 1 := by simp [regenerativeRoadNetwork]
    have hw10 : regenerativeRoadNetwork.weight 1 0 = -2 := by simp [regenerativeRoadNetwork]
    have hw12 : regenerativeRoadNetwork.weight 1 2 = 1 := by simp [regenerativeRoadNetwork]
    linarith
  have hp_not_path : ¬ p.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def]
    simp [p]
  have hlt : ∀ q : TauCeti.ArrowWalk regenerativeRoadNetwork.graph.AdjHom 0 2,
      q.IsPath → walkWeight regenerativeRoadNetwork p < walkWeight regenerativeRoadNetwork q := by
    intro q hq
    rw [hp_wt]
    linarith [regenerativeRoadNetwork_isPath_weight_ge q hq]
  refine ⟨⟨p, hp_not_path, hp_wt, hlt⟩, ⟨⟨by decide, p, le_of_eq hp_wt⟩, ?_⟩⟩
  rintro ⟨q, hqpath, hqle⟩
  linarith [regenerativeRoadNetwork_isPath_weight_ge q hqpath]

end RoadNetworks

/-! ### 3. Refuelling-Facility vs. Emergency-Facility Duality -/

section FacilityDuality

variable {V : Type*}

/-- The in-neighborhood finset of `v` in `D.reverse` coincides with the out-neighborhood finset
of `v` in `D`. -/
@[scoped simp] theorem inNbrFinset_reverse [Fintype V] (D : Digraph V) (v : V) :
    D.reverse.inNbrFinset v = D.outNbrFinset v := by
  ext u
  simp

/-- The out-neighborhood finset of `v` in `D.reverse` coincides with the in-neighborhood finset
of `v` in `D`. -/
@[scoped simp] theorem outNbrFinset_reverse [Fintype V] (D : Digraph V) (v : V) :
    D.reverse.outNbrFinset v = D.inNbrFinset v := by
  ext u
  simp

/-- A finset `X` is a `k`-dominating finset of the reversed digraph `D.reverse` iff every vertex
outside `X` has at least `k` out-neighbors in `X` with respect to `D`. -/
theorem isKDominatingFinset_reverse_iff [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ)
    (X : Finset V) :
    D.reverse.IsKDominatingFinset k X ↔
      ∀ v : V, v ∉ X → k ≤ (D.outNbrFinset v ∩ X).card := by
  rw [Digraph.isKDominatingFinset_iff]
  refine forall_congr' fun v ↦ ?_
  rw [inNbrFinset_reverse, or_iff_not_imp_left]

private lemma card_outNbrFinset_reachability_inter_eq_ncard [Fintype V] [DecidableEq V]
    (N : RoadNetwork V) (r : ℝ) (X : Finset V) {v : V} (hv : v ∉ X) :
    ((reachabilityDigraph N r).outNbrFinset v ∩ X).card =
      ({u ∈ (X : Set V) |
        ∃ p : TauCeti.ArrowWalk N.graph.AdjHom v u, walkWeight N p ≤ r}).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
    Digraph.mem_outNbrFinset_iff, reachabilityDigraph_adj]
  refine ⟨fun ⟨⟨_, hp⟩, huX⟩ ↦ ⟨huX, hp⟩, fun ⟨huX, hp⟩ ↦ ⟨⟨fun heq ↦ hv (heq ▸ huX), hp⟩, huX⟩⟩

private lemma card_inNbrFinset_reachability_inter_eq_ncard [Fintype V] [DecidableEq V]
    (N : RoadNetwork V) (r : ℝ) (X : Finset V) {v : V} (hv : v ∉ X) :
    ((reachabilityDigraph N r).inNbrFinset v ∩ X).card =
      ({u ∈ (X : Set V) |
        ∃ p : TauCeti.ArrowWalk N.graph.AdjHom u v, walkWeight N p ≤ r}).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
    Digraph.mem_inNbrFinset_iff, reachabilityDigraph_adj]
  refine ⟨fun ⟨⟨_, hp⟩, huX⟩ ↦ ⟨huX, hp⟩, fun ⟨huX, hp⟩ ↦ ⟨⟨fun heq ↦ hv (heq ▸ huX), hp⟩, huX⟩⟩

/-- **Refuelling-facility model**: a finset `X` is a `k`-dominating finset of
`(reachabilityDigraph N r).reverse` iff from every non-facility vertex `v ∉ X`, at least `k`
facility vertices `u ∈ X` are reachable within cost/distance `r` in `N`. -/
theorem isKDominatingFinset_reverse_reachabilityDigraph_iff [Fintype V]
    (N : RoadNetwork V) (r : ℝ) (k : ℕ) (X : Finset V) :
    (reachabilityDigraph N r).reverse.IsKDominatingFinset k X ↔
      ∀ v : V, v ∉ X →
        k ≤ ({u ∈ (X : Set V) |
          ∃ p : TauCeti.ArrowWalk N.graph.AdjHom v u, walkWeight N p ≤ r}).ncard := by
  classical
  rw [isKDominatingFinset_reverse_iff]
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  rw [card_outNbrFinset_reachability_inter_eq_ncard N r X hv]

/-- **Emergency-facility model**: a finset `X` is a `k`-dominating finset of
`reachabilityDigraph N r` iff every non-facility vertex `v ∉ X` can be reached within
cost/distance `r` in `N` from at least `k` facility vertices `u ∈ X`. -/
theorem isKDominatingFinset_reachabilityDigraph_iff [Fintype V]
    (N : RoadNetwork V) (r : ℝ) (k : ℕ) (X : Finset V) :
    (reachabilityDigraph N r).IsKDominatingFinset k X ↔
      ∀ v : V, v ∉ X →
        k ≤ ({u ∈ (X : Set V) |
          ∃ p : TauCeti.ArrowWalk N.graph.AdjHom u v, walkWeight N p ≤ r}).ncard := by
  classical
  rw [Digraph.isKDominatingFinset_iff]
  refine forall_congr' fun v ↦ ?_
  rw [or_iff_not_imp_left]
  refine forall_congr' fun hv ↦ ?_
  rw [card_inNbrFinset_reachability_inter_eq_ncard N r X hv]

end FacilityDuality

/-! ### 4. ILP Formulation and Birmingham-Style Road-Network Witness -/

section ILPAndBirminghamWitness

variable {V : Type*}

/-- **ILP feasibility equivalence for road-network `k`-domination**: `x : V → ℤ` satisfies
`(reachabilityDigraph N r).reverse.IsKDominatingILP k x` iff `x` is binary (`x v ∈ {0, 1}`),
satisfies `k ≤ k * x v + ∑ u ∈ (reachabilityDigraph N r).outNbrFinset v, x u` at every vertex
`v`, and coincides with the `{0, 1}` indicator vector of a `k`-dominating finset `X` of
`(reachabilityDigraph N r).reverse`. -/
theorem roadNetwork_ilp_equivalence [Fintype V] (N : RoadNetwork V) (r : ℝ) (k : ℕ)
    (x : V → ℤ) :
    ((reachabilityDigraph N r).reverse.IsKDominatingILP k x ↔
      (∀ v, x v = 0 ∨ x v = 1) ∧
        ∀ v, (k : ℤ) ≤ (k : ℤ) * x v + ∑ u ∈ (reachabilityDigraph N r).outNbrFinset v, x u) ∧
    ((reachabilityDigraph N r).reverse.IsKDominatingILP k x ↔
      ∃ X : Finset V, (reachabilityDigraph N r).reverse.IsKDominatingFinset k X ∧
        (∀ v ∈ X, x v = 1) ∧ (∀ v ∉ X, x v = 0)) := by
  refine ⟨?_, (reachabilityDigraph N r).reverse.isKDominatingILP_iff_isKDominatingFinset k x⟩
  rw [Digraph.isKDominatingILP_def]
  simp only [inNbrFinset_reverse]

/-- **ILP optimality for road-network `k`-domination**: every feasible binary vector `x` for the
refuelling `k`-domination ILP has objective sum `∑ v, x v` at least
`(reachabilityDigraph N r).reverse.kDominationNumber k`, and there exists a feasible binary vector
achieving this minimum value. -/
theorem roadNetwork_ilp_optimality [Fintype V] (N : RoadNetwork V) (r : ℝ) (k : ℕ) :
    (∀ x : V → ℤ, (reachabilityDigraph N r).reverse.IsKDominatingILP k x →
      ((reachabilityDigraph N r).reverse.kDominationNumber k : ℤ) ≤ ∑ v, x v) ∧
    (∃ x : V → ℤ, (reachabilityDigraph N r).reverse.IsKDominatingILP k x ∧
      ∑ v, x v = ((reachabilityDigraph N r).reverse.kDominationNumber k : ℤ)) :=
  ⟨fun _ hx ↦ Digraph.kDominationNumber_le_sum_of_isKDominatingILP hx,
    Digraph.exists_isKDominatingILP_sum_eq (reachabilityDigraph N r).reverse k⟩

/-- Concrete `Fin 5` road network inspired by the Birmingham city-centre street layout:
vertices `0 → 1 → 2 → 0` form a directed one-way roundabout cycle (unit segment weights `1`),
`3 ↔ 0` models a two-way street (weight `2` in each direction), and `2 → 4` models a one-way exit
street (weight `1`) terminating at dead-end `4`. -/
def birminghamSampleNetwork : RoadNetwork (Fin 5) where
  graph :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
          (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 4) }
  isLoopless := by
    rw [Digraph.isLoopless_iff]
    intro v hv
    fin_cases v <;> simp at hv
  weight := fun u v ↦
    if (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then 2
    else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 4) then 1
    else 0

private lemma birmingham_walk_from_four_aux
    {Q : Fin 5 → Fin 5 → Type} (hQ : ∀ x y, Q x y → birminghamSampleNetwork.graph.Adj x y)
    {v : Fin 5} (p : TauCeti.ArrowWalk Q 4 v) :
    (4 : Fin 5) = v := by
  induction p with
  | nil => rfl
  | @cons x y p e ih =>
    subst ih
    have hadj := hQ 4 y e
    fin_cases y <;> simp [birminghamSampleNetwork] at hadj

private lemma birmingham_walk_from_three_lb_aux
    {Q : Fin 5 → Fin 5 → Type} (hQ : ∀ x y, Q x y → birminghamSampleNetwork.graph.Adj x y)
    {v : Fin 5} (p : TauCeti.ArrowWalk Q 3 v) :
    (v = 3 → 0 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 3 v p) ∧
    (v = 0 → 2 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 3 v p) ∧
    (v = 1 → 3 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 3 v p) ∧
    ((v = 2 ∨ v = 4) →
      4 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 3 v p) := by
  induction p with
  | nil =>
    simp only [@pathWeight_nil (Fin 5) ⟨Q⟩]
    refine ⟨fun _ ↦ le_rfl, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ h.elim (fun h2 ↦ absurd h2 (by decide)) (fun h4 ↦ absurd h4 (by decide))⟩
  | @cons x y p e ih =>
    obtain ⟨ih3, ih0, ih1, ih24⟩ := ih
    have hadj := hQ x y e
    fin_cases x <;> fin_cases y <;> simp [birminghamSampleNetwork] at hadj
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_,
        fun h ↦ h.elim (fun h2 ↦ absurd h2 (by decide)) (fun h4 ↦ absurd h4 (by decide))⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih0 rfl]
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ h.elim (fun h2 ↦ absurd h2 (by decide)) (fun h4 ↦ absurd h4 (by decide))⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨0, by decide⟩ ⟨3, by decide⟩ = 2 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih0 rfl]
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih1 rfl]
    · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_, fun h ↦ absurd h (by decide),
        fun h ↦ h.elim (fun h2 ↦ absurd h2 (by decide)) (fun h4 ↦ absurd h4 (by decide))⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih24 (Or.inl rfl)]
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨2, by decide⟩ ⟨4, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih24 (Or.inl rfl)]
    · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_, fun h ↦ absurd h (by decide),
        fun h ↦ h.elim (fun h2 ↦ absurd h2 (by decide)) (fun h4 ↦ absurd h4 (by decide))⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨3, by decide⟩ ⟨0, by decide⟩ = 2 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih3 rfl]

private lemma birmingham_walk_from_one_lb_aux
    {Q : Fin 5 → Fin 5 → Type} (hQ : ∀ x y, Q x y → birminghamSampleNetwork.graph.Adj x y)
    {v : Fin 5} (p : TauCeti.ArrowWalk Q 1 v) :
    (v = 1 → 0 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 1 v p) ∧
    (v = 2 → 1 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 1 v p) ∧
    ((v = 0 ∨ v = 4) →
      2 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 1 v p) ∧
    (v = 3 →
      4 ≤ @pathWeight (Fin 5) ⟨Q⟩ (fun x y _ ↦ birminghamSampleNetwork.weight x y) 1 v p) := by
  induction p with
  | nil =>
    simp only [@pathWeight_nil (Fin 5) ⟨Q⟩]
    refine ⟨fun _ ↦ le_rfl, fun h ↦ absurd h (by decide),
      fun h ↦ h.elim (fun h0 ↦ absurd h0 (by decide)) (fun h4 ↦ absurd h4 (by decide)),
      fun h ↦ absurd h (by decide)⟩
  | @cons x y p e ih =>
    obtain ⟨ih1, ih2, ih04, ih3⟩ := ih
    have hadj := hQ x y e
    fin_cases x <;> fin_cases y <;> simp [birminghamSampleNetwork] at hadj
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide),
        fun h ↦ h.elim (fun h0 ↦ absurd h0 (by decide)) (fun h4 ↦ absurd h4 (by decide)),
        fun h ↦ absurd h (by decide)⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih04 (Or.inl rfl)]
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ h.elim (fun h0 ↦ absurd h0 (by decide)) (fun h4 ↦ absurd h4 (by decide)),
        fun _ ↦ ?_⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨0, by decide⟩ ⟨3, by decide⟩ = 2 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih04 (Or.inl rfl)]
    · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_,
        fun h ↦ h.elim (fun h0 ↦ absurd h0 (by decide)) (fun h4 ↦ absurd h4 (by decide)),
        fun h ↦ absurd h (by decide)⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih1 rfl]
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_,
        fun h ↦ absurd h (by decide)⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih2 rfl]
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_,
        fun h ↦ absurd h (by decide)⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨2, by decide⟩ ⟨4, by decide⟩ = 1 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih2 rfl]
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_,
        fun h ↦ absurd h (by decide)⟩
      rw [@pathWeight_cons (Fin 5) ⟨Q⟩]
      dsimp only at *
      have hwt : birminghamSampleNetwork.weight ⟨3, by decide⟩ ⟨0, by decide⟩ = 2 := by
        simp [birminghamSampleNetwork]
      rw [hwt]
      linarith [ih3 rfl]

private def bWalk01 : TauCeti.ArrowWalk birminghamSampleNetwork.graph.AdjHom 0 1 :=
  (TauCeti.ArrowWalk.nil 0).cons ⟨by simp [birminghamSampleNetwork]⟩

private def bWalk12 : TauCeti.ArrowWalk birminghamSampleNetwork.graph.AdjHom 1 2 :=
  (TauCeti.ArrowWalk.nil 1).cons ⟨by simp [birminghamSampleNetwork]⟩

private def bWalk20 : TauCeti.ArrowWalk birminghamSampleNetwork.graph.AdjHom 2 0 :=
  (TauCeti.ArrowWalk.nil 2).cons ⟨by simp [birminghamSampleNetwork]⟩

private def bWalk30 : TauCeti.ArrowWalk birminghamSampleNetwork.graph.AdjHom 3 0 :=
  (TauCeti.ArrowWalk.nil 3).cons ⟨by simp [birminghamSampleNetwork]⟩

private def bWalk03 : TauCeti.ArrowWalk birminghamSampleNetwork.graph.AdjHom 0 3 :=
  (TauCeti.ArrowWalk.nil 0).cons ⟨by simp [birminghamSampleNetwork]⟩

private def bWalk24 : TauCeti.ArrowWalk birminghamSampleNetwork.graph.AdjHom 2 4 :=
  (TauCeti.ArrowWalk.nil 2).cons ⟨by simp [birminghamSampleNetwork]⟩

@[simp] private lemma walkWeight_bWalk01 : walkWeight birminghamSampleNetwork bWalk01 = 1 := by
  simp [bWalk01, birminghamSampleNetwork]

@[simp] private lemma walkWeight_bWalk12 : walkWeight birminghamSampleNetwork bWalk12 = 1 := by
  simp [bWalk12, birminghamSampleNetwork]

@[simp] private lemma walkWeight_bWalk20 : walkWeight birminghamSampleNetwork bWalk20 = 1 := by
  simp [bWalk20, birminghamSampleNetwork]

@[simp] private lemma walkWeight_bWalk30 : walkWeight birminghamSampleNetwork bWalk30 = 2 := by
  simp [bWalk30, birminghamSampleNetwork]

@[simp] private lemma walkWeight_bWalk03 : walkWeight birminghamSampleNetwork bWalk03 = 2 := by
  simp [bWalk03, birminghamSampleNetwork]

@[simp] private lemma walkWeight_bWalk24 : walkWeight birminghamSampleNetwork bWalk24 = 1 := by
  simp [bWalk24, birminghamSampleNetwork]

/-- Exact adjacency characterization of `(reachabilityDigraph birminghamSampleNetwork 3).reverse`
for the Birmingham-style `Fin 5` road network at threshold `r = 3`. -/
theorem reverse_reachabilityDigraph_birminghamSampleNetwork_adj (u v : Fin 5) :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.Adj u v ↔
      match v with
      | 0 => u ≠ 0
      | 1 => u = 0 ∨ u = 2 ∨ u = 4
      | 2 => u ≠ 2
      | 3 => u = 0 ∨ u = 1
      | 4 => False := by
  rw [Digraph.reverse_adj, reachabilityDigraph_adj]
  constructor
  · rintro ⟨hne, p, hp⟩
    rw [walkWeight_eq_pathWeight] at hp
    fin_cases v
    · exact hne.symm
    · have h1 := (birmingham_walk_from_one_lb_aux (fun _ _ e ↦ e.down) p).2.2.2
      fin_cases u
      · exact .inl rfl
      · exact absurd rfl hne
      · exact .inr (.inl rfl)
      · linarith [h1 rfl]
      · exact .inr (.inr rfl)
    · exact hne.symm
    · have h3 := (birmingham_walk_from_three_lb_aux (fun _ _ e ↦ e.down) p).2.2.2
      fin_cases u
      · exact .inl rfl
      · exact .inr rfl
      · linarith [h3 (Or.inl rfl)]
      · exact absurd rfl hne
      · linarith [h3 (Or.inr rfl)]
    · exact hne (birmingham_walk_from_four_aux (fun _ _ e ↦ e.down) p)
  · intro hspec
    fin_cases v <;> fin_cases u <;> simp at hspec
    · exact ⟨by decide, bWalk01, by norm_num⟩
    · exact ⟨by decide, bWalk01.comp bWalk12, by rw [walkWeight_append]; norm_num⟩
    · exact ⟨by decide, bWalk03, by norm_num⟩
    · exact ⟨by decide, (bWalk01.comp bWalk12).comp bWalk24,
        by rw [walkWeight_append, walkWeight_append]; norm_num⟩
    · exact ⟨by decide, bWalk12.comp bWalk20, by rw [walkWeight_append]; norm_num⟩
    · exact ⟨by decide, bWalk12, by norm_num⟩
    · exact ⟨by decide, bWalk12.comp bWalk24, by rw [walkWeight_append]; norm_num⟩
    · exact ⟨by decide, bWalk20, by norm_num⟩
    · exact ⟨by decide, bWalk20.comp bWalk01, by rw [walkWeight_append]; norm_num⟩
    · exact ⟨by decide, bWalk20.comp bWalk03, by rw [walkWeight_append]; norm_num⟩
    · exact ⟨by decide, bWalk24, by norm_num⟩
    · exact ⟨by decide, bWalk30, by norm_num⟩
    · exact ⟨by decide, bWalk30.comp bWalk01, by rw [walkWeight_append]; norm_num⟩

private lemma birmingham_outNbrFinset (v : Fin 5) :
    (reachabilityDigraph birminghamSampleNetwork 3).outNbrFinset v =
      match v with
      | 0 => {1, 2, 3, 4}
      | 1 => {0, 2, 4}
      | 2 => {0, 1, 3, 4}
      | 3 => {0, 1}
      | 4 => ∅ := by
  ext w
  rw [Digraph.mem_outNbrFinset_iff, ← Digraph.reverse_adj,
    reverse_reachabilityDigraph_birminghamSampleNetwork_adj]
  fin_cases v <;> fin_cases w <;> decide

/-- At threshold `r = 3`, `{0, 4}` is a `1`-dominating finset of
`(reachabilityDigraph birminghamSampleNetwork 3).reverse`. -/
theorem birminghamSample_isKDominatingFinset_one :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.IsKDominatingFinset 1
      ({0, 4} : Finset (Fin 5)) := by
  rw [isKDominatingFinset_reverse_iff]
  intro v hv
  fin_cases v <;> rw [birmingham_outNbrFinset]
  · exact absurd (by decide : (0 : Fin 5) ∈ ({0, 4} : Finset (Fin 5))) hv
  · decide
  · decide
  · decide
  · exact absurd (by decide : (4 : Fin 5) ∈ ({0, 4} : Finset (Fin 5))) hv

/-- At threshold `r = 3`, `{0, 4}` is a minimal `1`-dominating finset of
`(reachabilityDigraph birminghamSampleNetwork 3).reverse`. -/
theorem birminghamSample_isMinimalKDominatingFinset_one :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.IsMinimalKDominatingFinset 1
      ({0, 4} : Finset (Fin 5)) := by
  rw [Digraph.isMinimalKDominatingFinset_iff]
  refine ⟨birminghamSample_isKDominatingFinset_one, fun v hv ↦ ?_⟩
  rw [isKDominatingFinset_reverse_iff]
  push Not
  fin_cases v <;> simp at hv
  · refine ⟨3, by decide, ?_⟩
    rw [birmingham_outNbrFinset]
    decide
  · refine ⟨4, by decide, ?_⟩
    rw [birmingham_outNbrFinset]
    decide

/-- At threshold `r = 3`, the refuelling `1`-domination number of
`(reachabilityDigraph birminghamSampleNetwork 3).reverse` equals `2`. -/
theorem birminghamSample_kDominationNumber_one :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.kDominationNumber 1 = 2 := by
  let R := (reachabilityDigraph birminghamSampleNetwork 3).reverse
  refine le_antisymm ?_ ?_
  · exact (R.kDominationNumber_le_of_isKDominatingFinset
      birminghamSample_isKDominatingFinset_one).trans_eq (by decide)
  · obtain ⟨X, hX, hcard⟩ := R.exists_isKDominatingFinset_card_eq_kDominationNumber 1
    rw [← hcard]
    by_contra hlt
    have hle : X.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    rw [isKDominatingFinset_reverse_iff] at hX
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · obtain rfl := Finset.card_eq_zero.mp h0
      have hv4 := hX 4 (by decide)
      rw [birmingham_outNbrFinset] at hv4
      simp at hv4
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have ha4 : a = 4 := by
        by_contra hne
        have hv4 := hX 4 (Finset.notMem_singleton.mpr (Ne.symm hne))
        rw [birmingham_outNbrFinset] at hv4
        simp at hv4
      subst ha4
      have hv3 := hX 3 (by decide)
      rw [birmingham_outNbrFinset] at hv3
      simp at hv3

/-- At threshold `r = 3`, `{0, 1, 4}` is a `2`-dominating finset of
`(reachabilityDigraph birminghamSampleNetwork 3).reverse`. -/
theorem birminghamSample_isKDominatingFinset_two :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.IsKDominatingFinset 2
      ({0, 1, 4} : Finset (Fin 5)) := by
  rw [isKDominatingFinset_reverse_iff]
  intro v hv
  fin_cases v <;> rw [birmingham_outNbrFinset]
  · exact absurd (by decide : (0 : Fin 5) ∈ ({0, 1, 4} : Finset (Fin 5))) hv
  · exact absurd (by decide : (1 : Fin 5) ∈ ({0, 1, 4} : Finset (Fin 5))) hv
  · decide
  · decide
  · exact absurd (by decide : (4 : Fin 5) ∈ ({0, 1, 4} : Finset (Fin 5))) hv

/-- At threshold `r = 3`, `{0, 1, 4}` is a minimal `2`-dominating finset of
`(reachabilityDigraph birminghamSampleNetwork 3).reverse`. -/
theorem birminghamSample_isMinimalKDominatingFinset_two :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.IsMinimalKDominatingFinset 2
      ({0, 1, 4} : Finset (Fin 5)) := by
  rw [Digraph.isMinimalKDominatingFinset_iff]
  refine ⟨birminghamSample_isKDominatingFinset_two, fun v hv ↦ ?_⟩
  rw [isKDominatingFinset_reverse_iff]
  push Not
  fin_cases v <;> simp at hv
  · refine ⟨3, by decide, ?_⟩
    rw [birmingham_outNbrFinset]
    decide
  · refine ⟨3, by decide, ?_⟩
    rw [birmingham_outNbrFinset]
    decide
  · refine ⟨4, by decide, ?_⟩
    rw [birmingham_outNbrFinset]
    decide

private lemma three_le_card_of_three_mem {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {X : Finset α}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) : 3 ≤ X.card := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ X :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
      ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact hcard ▸ Finset.card_le_card hsub

/-- At threshold `r = 3`, the refuelling `2`-domination number of
`(reachabilityDigraph birminghamSampleNetwork 3).reverse` equals `3`. -/
theorem birminghamSample_kDominationNumber_two :
    (reachabilityDigraph birminghamSampleNetwork 3).reverse.kDominationNumber 2 = 3 := by
  let R := (reachabilityDigraph birminghamSampleNetwork 3).reverse
  refine le_antisymm ?_ ?_
  · exact (R.kDominationNumber_le_of_isKDominatingFinset
      birminghamSample_isKDominatingFinset_two).trans_eq (by decide)
  · obtain ⟨X, hX, hcard⟩ := R.exists_isKDominatingFinset_card_eq_kDominationNumber 2
    rw [← hcard]
    rw [isKDominatingFinset_reverse_iff] at hX
    have h4 : (4 : Fin 5) ∈ X := by
      by_contra hnot4
      have hv4 := hX 4 hnot4
      rw [birmingham_outNbrFinset] at hv4
      simp at hv4
    by_cases h3 : (3 : Fin 5) ∈ X
    · by_cases h2 : (2 : Fin 5) ∈ X
      · exact three_le_card_of_three_mem (by decide) (by decide) (by decide) h2 h3 h4
      · have h01 : ((0 : Fin 5) ∈ X) ∨ ((1 : Fin 5) ∈ X) := by
          by_contra hnot
          push Not at hnot
          have hv1 := hX 1 hnot.2
          rw [birmingham_outNbrFinset] at hv1
          dsimp only at hv1
          have hsub : (({0, 2, 4} : Finset (Fin 5)) ∩ X) ⊆ ({4} : Finset (Fin 5)) := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwL, hwR⟩
            rcases Finset.mem_insert.mp hwL with rfl | hwL
            · exact absurd hwR hnot.1
            · rcases Finset.mem_insert.mp hwL with rfl | hwL
              · exact absurd hwR h2
              · exact hwL
          have hle1 : (({0, 2, 4} : Finset (Fin 5)) ∩ X).card ≤ 1 :=
            (Finset.card_le_card hsub).trans_eq (by decide)
          omega
        rcases h01 with h0 | h1
        · exact three_le_card_of_three_mem (by decide) (by decide) (by decide) h0 h3 h4
        · exact three_le_card_of_three_mem (by decide) (by decide) (by decide) h1 h3 h4
    · have hv3 := hX 3 h3
      rw [birmingham_outNbrFinset] at hv3
      have heq_inter : ({0, 1} : Finset (Fin 5)) ∩ X = {0, 1} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simpa using hv3)
      have h0mem : (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) ∩ X := by
        rw [heq_inter]
        decide
      have h1mem : (1 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) ∩ X := by
        rw [heq_inter]
        decide
      have h0 : (0 : Fin 5) ∈ X := (Finset.mem_inter.mp h0mem).2
      have h1 : (1 : Fin 5) ∈ X := (Finset.mem_inter.mp h1mem).2
      exact three_le_card_of_three_mem (by decide) (by decide) (by decide) h0 h1 h4

/-- Emergency-facility vs. refuelling-facility separation on `birminghamSampleNetwork`:
at threshold `r = 3`, `{0}` is a `1`-dominating finset of
`reachabilityDigraph birminghamSampleNetwork 3` (an emergency facility at `0` reaches every other
intersection within cost `3`), whereas `{0}` is not a `1`-dominating finset of
`(reachabilityDigraph birminghamSampleNetwork 3).reverse` (drivers at the one-way dead-end `4`
cannot reach `0`). -/
theorem birminghamSample_emergency_vs_refuelling_separation :
    (reachabilityDigraph birminghamSampleNetwork 3).IsKDominatingFinset 1
      ({0} : Finset (Fin 5)) ∧
    ¬ (reachabilityDigraph birminghamSampleNetwork 3).reverse.IsKDominatingFinset 1
      ({0} : Finset (Fin 5)) := by
  refine ⟨?_, ?_⟩
  · rw [Digraph.isKDominatingFinset_iff]
    intro v
    have hcov : ∀ w : Fin 5, w ≠ 0 →
        (0 : Fin 5) ∈ (reachabilityDigraph birminghamSampleNetwork 3).inNbrFinset w ∩
          ({0} : Finset (Fin 5)) := fun w hw ↦
      Finset.mem_inter.mpr ⟨Digraph.mem_inNbrFinset_iff.mpr
        ((Digraph.reverse_adj _ _ _).mp
          ((reverse_reachabilityDigraph_birminghamSampleNetwork_adj w 0).mpr hw)),
        by simp⟩
    fin_cases v
    · exact .inl (by simp)
    · exact .inr (Finset.card_pos.mpr ⟨0, hcov 1 (by decide)⟩)
    · exact .inr (Finset.card_pos.mpr ⟨0, hcov 2 (by decide)⟩)
    · exact .inr (Finset.card_pos.mpr ⟨0, hcov 3 (by decide)⟩)
    · exact .inr (Finset.card_pos.mpr ⟨0, hcov 4 (by decide)⟩)
  · rw [isKDominatingFinset_reverse_iff]
    push Not
    refine ⟨4, by decide, ?_⟩
    rw [birmingham_outNbrFinset]
    decide

end ILPAndBirminghamWitness

end Papers.arxiv_2409_04226
