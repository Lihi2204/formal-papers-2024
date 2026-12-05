module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Transversal

import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Distributed Minimum Triangle Edge Transversal

This module defines the combinatorial, distributed-computing, and hypergraph objects used
throughout the formalization of *On Distributed Computation of the Minimum Triangle Edge
Transversal* (`arXiv:2402.13985`).

## Main definitions

* `Papers.arxiv_2402_13985.EdgeCoversTriangle`, `IsTriangleEdgeTransversal`,
  `mtetNum`, `IsMinTriangleEdgeTransversal`: triangle edge transversals (TETs), the minimum
  triangle edge transversal number `τ(G)`, and minimum triangle edge transversals (MTETs).
* `Papers.arxiv_2402_13985.incidentIn`, `maxIncidentInMTET`, `cliqueMu`: incident edge counts
  `μ(G, v)` and the complete-graph invariant `μ_n`.
* `Papers.arxiv_2402_13985.edgeMap`, `IsWellDefinedEdgeMap`: edge mappings `φ_g(S)` under a
  vertex bijection `g : V ≃ V`.
* `Papers.arxiv_2402_13985.triangleLine`, `IsTriangleRingRaw`, `IsTriangleRing`: the `t`-line
  of triangles (Definition 1) and the `t`-ring of triangles (Definition 2).
* `Papers.arxiv_2402_13985.LocalProtocol`, `CongestProtocol`, `RandLocalProtocol`,
  `RandCongestProtocol`: deterministic and randomized synchronous message-passing `LOCAL` and
  `CONGEST` protocols with unique node identifiers, together with embeddings from
  `Cslib.Distributed.LocalGraph.BroadcastProtocol`.
* `Papers.arxiv_2402_13985.LowerBoundGraphFamily`: two-party lower-bound graph families
  (Definition 4) bridging `CONGEST` protocols to `Cslib.Communication`.
* `Papers.arxiv_2402_13985.FinHypergraph`, `reducedHypergraph`, `HypergraphProtocol`,
  `EssentialInfo`, `IsCoherent`: finite hypergraphs (bridging to `Hypergraph` and
  `Hypergraph.IsVertexCover`), the `3`-uniform reduced hypergraph `H_G`, synchronous
  vertex-hyperedge protocols, essential information, and `I`-coherency (Definition 5).

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024.
-/

public section

namespace Papers.arxiv_2402_13985

open SimpleGraph

/-! ### Triangle edge transversals and MTET invariants -/

section TriangleTransversal

variable {V : Type*}

/-- An undirected edge `e : Sym2 V` covers a triangle `t : Finset V` if both endpoints of `e`
belong to `t`. -/
@[expose] def EdgeCoversTriangle (e : Sym2 V) (t : Finset V) : Prop :=
  ∀ u ∈ e, u ∈ t

/-- Membership characterization of `EdgeCoversTriangle`. -/
theorem edgeCoversTriangle_iff {e : Sym2 V} {t : Finset V} :
    EdgeCoversTriangle e t ↔ ∀ u ∈ e, u ∈ t := Iff.rfl

/-- An unordered pair `s(u, v)` covers `t` iff both `u ∈ t` and `v ∈ t`. -/
@[simp] theorem edgeCoversTriangle_mk_iff {u v : V} {t : Finset V} :
    EdgeCoversTriangle s(u, v) t ↔ u ∈ t ∧ v ∈ t := by
  simp [EdgeCoversTriangle, Sym2.mem_iff]

/-- Decidability of `EdgeCoversTriangle`. -/
instance instDecidableEdgeCoversTriangle [DecidableEq V] (e : Sym2 V) (t : Finset V) :
    Decidable (EdgeCoversTriangle e t) :=
  decidable_of_iff
    (Sym2.lift ⟨fun u v => decide (u ∈ t ∧ v ∈ t), fun _ _ => by simp [and_comm]⟩ e = true)
    (by
      induction e using Sym2.ind with
      | _ u v => simp [edgeCoversTriangle_mk_iff])

/-- A subset of edges `S : Finset (Sym2 V)` is a *triangle edge transversal* (TET) of a simple
graph `G` if every edge in `S` belongs to `G` and every triangle (`3`-clique) of `G` contains at
least one edge in `S`. -/
def IsTriangleEdgeTransversal (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ S, e ∈ G.edgeSet) ∧ ∀ t : Finset V, G.IsNClique 3 t → ∃ e ∈ S, EdgeCoversTriangle e t

/-- Characterization of `IsTriangleEdgeTransversal`. -/
theorem isTriangleEdgeTransversal_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    IsTriangleEdgeTransversal G S ↔
      (∀ e ∈ S, e ∈ G.edgeSet) ∧
        ∀ t : Finset V, G.IsNClique 3 t → ∃ e ∈ S, EdgeCoversTriangle e t := Iff.rfl

/-- Every edge of a triangle edge transversal belongs to `G.edgeSet`. -/
theorem IsTriangleEdgeTransversal.subset_edgeSet {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsTriangleEdgeTransversal G S) : ∀ e ∈ S, e ∈ G.edgeSet := hS.1

/-- Every triangle of `G` is covered by an edge in a triangle edge transversal. -/
theorem IsTriangleEdgeTransversal.covers {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsTriangleEdgeTransversal G S) {t : Finset V} (ht : G.IsNClique 3 t) :
    ∃ e ∈ S, EdgeCoversTriangle e t := hS.2 t ht

/-- On a finite graph, `S` is a triangle edge transversal of `G` iff `S ⊆ G.edgeFinset` and `S`
covers every triangle in `G.cliqueFinset 3`. -/
theorem isTriangleEdgeTransversal_iff_finset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset (Sym2 V)} :
    IsTriangleEdgeTransversal G S ↔
      S ⊆ G.edgeFinset ∧ ∀ t ∈ G.cliqueFinset 3, ∃ e ∈ S, EdgeCoversTriangle e t := by
  constructor
  · rintro ⟨hsub, hcov⟩
    exact ⟨fun e he => G.mem_edgeFinset.mpr (hsub e he),
      fun t ht => hcov t (SimpleGraph.mem_cliqueFinset_iff.mp ht)⟩
  · rintro ⟨hsub, hcov⟩
    exact ⟨fun e he => G.mem_edgeFinset.mp (hsub he),
      fun t ht => hcov t (SimpleGraph.mem_cliqueFinset_iff.mpr ht)⟩

/-- Removing a triangle edge transversal from `G` yields a triangle-free graph, and conversely any
subset of edges of `G` whose deletion leaves a triangle-free graph is a triangle edge transversal.
-/
theorem isTriangleEdgeTransversal_iff_cliqueFree_deleteEdges
    {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    IsTriangleEdgeTransversal G S ↔
      (∀ e ∈ S, e ∈ G.edgeSet) ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  classical
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun t ht => ?_⟩
    have htG : G.IsNClique 3 t := by
      refine ⟨fun a ha b hb hab => (ht.1 ha hb hab).1, ht.2⟩
    obtain ⟨e, heS, hecov⟩ := hcov t htG
    induction e using Sym2.ind with
    | _ u v =>
      have huvG : G.Adj u v := G.mem_edgeSet.mp (hsub s(u, v) heS)
      have huv_ne : u ≠ v := G.ne_of_adj huvG
      have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp hecov
      have hnot := (SimpleGraph.deleteEdges_adj.mp (ht.1 hu hv huv_ne)).2
      exact hnot heS
  · rintro ⟨hsub, hfree⟩
    refine ⟨hsub, fun t ht => ?_⟩
    by_contra hno
    push Not at hno
    apply hfree t
    refine ⟨fun u hu v hv huv => ?_, ht.2⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨ht.1 hu hv huv, fun hmem => ?_⟩
    exact hno s(u, v) hmem (edgeCoversTriangle_mk_iff.mpr ⟨hu, hv⟩)

/-- Every finite graph admits at least one triangle edge transversal (namely `G.edgeFinset`). -/
theorem edgeFinset_isTriangleEdgeTransversal [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTriangleEdgeTransversal G G.edgeFinset := by
  classical
  rw [isTriangleEdgeTransversal_iff_finset]
  refine ⟨Finset.Subset.rfl, fun t ht => ?_⟩
  have hcl : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp ht
  have hcard : 1 < t.card := by
    have h3 : t.card = 3 := hcl.2
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  exact ⟨s(u, v), G.mem_edgeFinset.mpr (hcl.1 hu hv huv), edgeCoversTriangle_mk_iff.mpr ⟨hu, hv⟩⟩

/-- Existence of a triangle edge transversal on any finite graph. -/
theorem exists_isTriangleEdgeTransversal [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset (Sym2 V), IsTriangleEdgeTransversal G S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ⟨G.edgeFinset, edgeFinset_isTriangleEdgeTransversal G⟩

/-- The *minimum triangle edge transversal number* `τ(G)` of a graph `G`, defined as the smallest
cardinality of a triangle edge transversal of `G`. -/
noncomputable def mtetNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Sym2 V), IsTriangleEdgeTransversal G S ∧ S.card = k}

/-- A subset of edges `S` is a *minimum triangle edge transversal* (MTET) of `G` if it is a
triangle edge transversal of `G` of minimum cardinality among all triangle edge transversals. -/
def IsMinTriangleEdgeTransversal (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  IsTriangleEdgeTransversal G S ∧ ∀ S' : Finset (Sym2 V),
    IsTriangleEdgeTransversal G S' → S.card ≤ S'.card

/-- Characterization of `IsMinTriangleEdgeTransversal`. -/
theorem isMinTriangleEdgeTransversal_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    IsMinTriangleEdgeTransversal G S ↔
      IsTriangleEdgeTransversal G S ∧
        ∀ S' : Finset (Sym2 V), IsTriangleEdgeTransversal G S' → S.card ≤ S'.card := Iff.rfl

/-- Every MTET is a triangle edge transversal. -/
theorem IsMinTriangleEdgeTransversal.isTET {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsMinTriangleEdgeTransversal G S) : IsTriangleEdgeTransversal G S := hS.1

/-- Every MTET has cardinality at most any triangle edge transversal. -/
theorem IsMinTriangleEdgeTransversal.card_le {G : SimpleGraph V} {S S' : Finset (Sym2 V)}
    (hS : IsMinTriangleEdgeTransversal G S) (hS' : IsTriangleEdgeTransversal G S') :
    S.card ≤ S'.card := hS.2 S' hS'

/-- Every triangle edge transversal has cardinality at least `mtetNum G`. -/
theorem mtetNum_le_card {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsTriangleEdgeTransversal G S) : mtetNum G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- Any finite graph attains its minimum triangle edge transversal number `mtetNum G`. -/
theorem exists_isMinTriangleEdgeTransversal [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset (Sym2 V), IsMinTriangleEdgeTransversal G S ∧ S.card = mtetNum G := by
  have hne : {k : ℕ | ∃ S : Finset (Sym2 V), IsTriangleEdgeTransversal G S ∧ S.card = k}.Nonempty :=
    let ⟨S, hS⟩ := exists_isTriangleEdgeTransversal G
    ⟨S.card, S, hS, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, ⟨hS, fun S' hS' => hcard.symm ▸ mtetNum_le_card hS'⟩, hcard⟩

/-- A triangle edge transversal is minimum iff its cardinality equals `mtetNum G`. -/
theorem isMinTriangleEdgeTransversal_iff_card_eq [Finite V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} :
    IsMinTriangleEdgeTransversal G S ↔ IsTriangleEdgeTransversal G S ∧ S.card = mtetNum G := by
  constructor
  · rintro ⟨hS, hmin⟩
    obtain ⟨S₀, ⟨hS₀, _⟩, hcard₀⟩ := exists_isMinTriangleEdgeTransversal G
    exact ⟨hS, le_antisymm (hcard₀ ▸ hmin S₀ hS₀) (mtetNum_le_card hS)⟩
  · rintro ⟨hS, hcard⟩
    exact ⟨hS, fun S' hS' => hcard ▸ mtetNum_le_card hS'⟩

/-- Weighted triangle edge transversal weight of an edge subset `S` under nonneg edge weights `w`.
-/
@[expose] def edgeSetWeight (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ S, w e

/-- The subset of edges in `S` incident to vertex `v`. -/
@[expose] noncomputable def incidentIn (v : V) (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  S.filter (fun e => v ∈ e)

/-- Membership in `incidentIn v S`. -/
@[simp] theorem mem_incidentIn {v : V} {S : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ incidentIn v S ↔ e ∈ S ∧ v ∈ e := by
  classical
  simp [incidentIn]

/-- No edges are incident to `v` in the empty edge set. -/
@[simp] theorem incidentIn_empty (v : V) : incidentIn v (∅ : Finset (Sym2 V)) = ∅ := by
  ext e; simp

/-- Cardinality of `incidentIn v S` as a sum of indicators over `S`. -/
theorem card_incidentIn_eq_sum [DecidableEq V] (v : V) (S : Finset (Sym2 V)) :
    (incidentIn v S).card = ∑ e ∈ S, if v ∈ e then 1 else 0 := by
  classical
  rw [incidentIn, Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

/-- `μ(G, v)`: the maximum number of edges incident to `v` that belong to a single MTET of `G`. -/
noncomputable def maxIncidentInMTET (G : SimpleGraph V) (v : V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Sym2 V),
    IsMinTriangleEdgeTransversal G S ∧ (incidentIn v S).card = k}

/-- For a finite graph `G` and vertex `v`, the set of incident MTET edge counts is nonempty and
bounded above. -/
theorem bddAbove_incidentIn_mtet [Finite V] (G : SimpleGraph V) (v : V) :
    BddAbove {k : ℕ | ∃ S : Finset (Sym2 V),
      IsMinTriangleEdgeTransversal G S ∧ (incidentIn v S).card = k} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨G.edgeFinset.card, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  calc (incidentIn v S).card ≤ S.card := Finset.card_filter_le _ _
    _ ≤ G.edgeFinset.card :=
      Finset.card_le_card fun e he => G.mem_edgeFinset.mpr (hS.1.1 e he)

/-- On a finite graph, `maxIncidentInMTET G v` is attained by some MTET of `G`. -/
theorem exists_mtet_card_incidentIn_eq [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ S : Finset (Sym2 V),
      IsMinTriangleEdgeTransversal G S ∧ (incidentIn v S).card = maxIncidentInMTET G v := by
  have hne : {k : ℕ | ∃ S : Finset (Sym2 V),
      IsMinTriangleEdgeTransversal G S ∧ (incidentIn v S).card = k}.Nonempty :=
    let ⟨S, hS, _⟩ := exists_isMinTriangleEdgeTransversal G
    ⟨(incidentIn v S).card, S, hS, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_incidentIn_mtet G v)

/-- Upper bound property of `maxIncidentInMTET G v`. -/
theorem card_incidentIn_le_maxIncidentInMTET [Finite V] {G : SimpleGraph V} {v : V}
    {S : Finset (Sym2 V)} (hS : IsMinTriangleEdgeTransversal G S) :
    (incidentIn v S).card ≤ maxIncidentInMTET G v :=
  le_csSup (bddAbove_incidentIn_mtet G v) ⟨S, hS, rfl⟩

/-- `μ_n`: the maximum number of edges incident to a fixed vertex in an MTET of the complete graph
`K_n = (⊤ : SimpleGraph (Fin n))` (defined as `0` for `n = 0`). -/
noncomputable def cliqueMu (n : ℕ) : ℕ :=
  if h : 0 < n then maxIncidentInMTET (⊤ : SimpleGraph (Fin n)) ⟨0, h⟩ else 0

/-- For `0 < n`, `cliqueMu n` equals `maxIncidentInMTET ⊤ ⟨0, hn⟩`. -/
theorem cliqueMu_of_pos {n : ℕ} (hn : 0 < n) :
    cliqueMu n = maxIncidentInMTET (⊤ : SimpleGraph (Fin n)) ⟨0, hn⟩ := by
  simp [cliqueMu, hn]

/-- For `n = 0`, `cliqueMu 0 = 0`. -/
@[simp] theorem cliqueMu_zero : cliqueMu 0 = 0 := by
  simp [cliqueMu]

/-- The edge mapping `φ_g(S) = {{g u, g v} | {u, v} ∈ S}` induced by a vertex bijection
`g : V ≃ V` (Definition 3, Section 2.3). -/
@[expose] noncomputable def edgeMap (g : V ≃ V) (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  S.image (Sym2.map g)

/-- Membership in `edgeMap g S`. -/
theorem mem_edgeMap {g : V ≃ V} {S : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ edgeMap g S ↔ ∃ e' ∈ S, Sym2.map g e' = e := by
  classical
  simp [edgeMap]

/-- `Sym2.map g` is injective for any equivalence `g : V ≃ V`, so `edgeMap g` preserves
cardinality. -/
@[simp] theorem card_edgeMap (g : V ≃ V) (S : Finset (Sym2 V)) :
    (edgeMap g S).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (Sym2.map.injective g.injective)

/-- Applying `edgeMap g` to `s(u, v)` yields `s(g u, g v)`. -/
theorem mk_mem_edgeMap_iff {g : V ≃ V} {S : Finset (Sym2 V)} {u v : V} :
    s(g u, g v) ∈ edgeMap g S ↔ s(u, v) ∈ S := by
  classical
  rw [mem_edgeMap]
  constructor
  · rintro ⟨e', he', heq⟩
    have hinv : e' = s(u, v) := Sym2.map.injective g.injective (by simpa using heq)
    exact hinv ▸ he'
  · intro h
    exact ⟨s(u, v), h, rfl⟩

/-- `edgeMap g` is well-defined on `S` in `G` if `φ_g(S) ⊆ E(G)` (Definition 3). -/
def IsWellDefinedEdgeMap (G : SimpleGraph V) (g : V ≃ V) (S : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ edgeMap g S, e ∈ G.edgeSet

/-- Characterization of `IsWellDefinedEdgeMap`. -/
theorem isWellDefinedEdgeMap_iff {G : SimpleGraph V} {g : V ≃ V} {S : Finset (Sym2 V)} :
    IsWellDefinedEdgeMap G g S ↔ ∀ e ∈ edgeMap g S, e ∈ G.edgeSet := Iff.rfl

end TriangleTransversal

/-! ### Lines and rings of triangles (Definitions 1 and 2) -/

section LinesAndRings

/-- The `(2 * m)`-line of triangles (Definition 1, with `t = 2 * m` triangles and `2 * m + 2`
vertices). Vertex `(false, i)` represents `v_i` and `(true, i)` represents `u_i` for
`0 ≤ i ≤ m`. Edges are `{v_i, v_{i+1}}`, `{u_i, u_{i+1}}`, `{v_i, u_i}`, and `{v_i, u_{i+1}}`. -/
@[expose] def triangleLine (m : ℕ) : SimpleGraph (Bool × Fin (m + 1)) where
  Adj x y :=
    match x, y with
    | (false, i), (false, j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | (true, i), (true, j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | (false, i), (true, j) => i.val = j.val ∨ i.val + 1 = j.val
    | (true, i), (false, j) => j.val = i.val ∨ j.val + 1 = i.val
  symm := ⟨by
    rintro ⟨b₁, i⟩ ⟨b₂, j⟩ h
    cases b₁ <;> cases b₂ <;> simpa [or_comm] using h⟩
  loopless := ⟨by
    rintro ⟨b, i⟩ h
    cases b <;> simp at h⟩

/-- Decidability of adjacency in `triangleLine m`. -/
instance instDecidableAdjTriangleLine (m : ℕ) : DecidableRel (triangleLine m).Adj := by
  intro x y
  rcases x with ⟨b₁, i⟩
  rcases y with ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> dsimp [triangleLine] <;> infer_instance

/-- Adjacency between two bottom-path vertices in `triangleLine m`. -/
@[simp] theorem triangleLine_adj_false_false {m : ℕ} {i j : Fin (m + 1)} :
    (triangleLine m).Adj (false, i) (false, j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- Adjacency between two top-path vertices in `triangleLine m`. -/
@[simp] theorem triangleLine_adj_true_true {m : ℕ} {i j : Fin (m + 1)} :
    (triangleLine m).Adj (true, i) (true, j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- Adjacency from a bottom vertex to a top vertex in `triangleLine m`. -/
@[simp] theorem triangleLine_adj_false_true {m : ℕ} {i j : Fin (m + 1)} :
    (triangleLine m).Adj (false, i) (true, j) ↔ i.val = j.val ∨ i.val + 1 = j.val := Iff.rfl

/-- Adjacency from a top vertex to a bottom vertex in `triangleLine m`. -/
@[simp] theorem triangleLine_adj_true_false {m : ℕ} {i j : Fin (m + 1)} :
    (triangleLine m).Adj (true, i) (false, j) ↔ j.val = i.val ∨ j.val + 1 = i.val := Iff.rfl

/-- The canonical diagonal MTET `{{v_i, u_{i+1}} | 0 ≤ i < m}` of `triangleLine m`. -/
@[expose] def triangleLineOptSet (m : ℕ) : Finset (Sym2 (Bool × Fin (m + 1))) :=
  Finset.univ.image fun i : Fin m =>
    s(((false : Bool), ⟨i.val, by omega⟩), ((true : Bool), ⟨i.val + 1, by omega⟩))

/-- Membership characterization of `triangleLineOptSet m`. -/
theorem mem_triangleLineOptSet_iff {m : ℕ} {e : Sym2 (Bool × Fin (m + 1))} :
    e ∈ triangleLineOptSet m ↔
      ∃ i : Fin m,
        s(((false : Bool), ⟨i.val, by omega⟩), ((true : Bool), ⟨i.val + 1, by omega⟩)) = e := by
  simp [triangleLineOptSet]

/-- Literal Definition 2 (`def:ring_of_triangles`) of a `t`-ring of triangles (without the `4 ≤ t`
bound), retained so counterexamples at `t = 0` and `t = 2` can be stated faithfully. -/
def IsTriangleRingRaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Prop :=
  Even t ∧ (G.cliqueFinset 3).card = t ∧
    ∃ T : Fin t ≃ {c : Finset V // c ∈ G.cliqueFinset 3},
      (∀ i : Fin t, ∃ e : Sym2 V, e ∈ G.edgeSet ∧
        EdgeCoversTriangle e (T i).1 ∧
        EdgeCoversTriangle e (T ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          rintro rfl; exact Fin.elim0 i))⟩).1) ∧
      (∀ i j : Fin t, i ≠ j →
        (i.val + 1) % t ≠ j.val → (j.val + 1) % t ≠ i.val →
        ∀ e : Sym2 V, e ∈ G.edgeSet →
          ¬ (EdgeCoversTriangle e (T i).1 ∧ EdgeCoversTriangle e (T j).1))

/-- A `t`-ring of triangles (Definition 2, with the non-degeneracy hypothesis `4 ≤ t` required for
Claim 2): an undirected graph with `t` triangles (`t ≥ 4` even) ordered `T_0, ..., T_{t-1}` so
that every consecutive pair `T_i, T_{(i+1) mod t}` shares an edge and every non-consecutive pair
is edge-disjoint. -/
def IsTriangleRing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Prop :=
  4 ≤ t ∧ IsTriangleRingRaw G t

/-- Characterization of `IsTriangleRingRaw`. -/
theorem isTriangleRingRaw_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} :
    IsTriangleRingRaw G t ↔
      Even t ∧ (G.cliqueFinset 3).card = t ∧
        ∃ T : Fin t ≃ {c : Finset V // c ∈ G.cliqueFinset 3},
          (∀ i : Fin t, ∃ e : Sym2 V, e ∈ G.edgeSet ∧
            EdgeCoversTriangle e (T i).1 ∧
            EdgeCoversTriangle e (T ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
              rintro rfl; exact Fin.elim0 i))⟩).1) ∧
          (∀ i j : Fin t, i ≠ j →
            (i.val + 1) % t ≠ j.val → (j.val + 1) % t ≠ i.val →
            ∀ e : Sym2 V, e ∈ G.edgeSet →
              ¬ (EdgeCoversTriangle e (T i).1 ∧ EdgeCoversTriangle e (T j).1)) := Iff.rfl

/-- Characterization of `IsTriangleRing`. -/
theorem isTriangleRing_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} :
    IsTriangleRing G t ↔ 4 ≤ t ∧ IsTriangleRingRaw G t := Iff.rfl

end LinesAndRings

/-! ### Distributed `LOCAL` and `CONGEST` models -/

section DistributedModels

/-- A synchronous message-passing `LOCAL` protocol on simple graphs with node identifiers in `ID`,
local state space `State`, message alphabet `Msg`, and local output type `Out`.

Each node `u` initializes its state from its identifier `id u`, the global parameter input `inp u`
(e.g. `(n, ε)` or `Unit`), and its neighbor identifier set. In round `r`, node `u` sends a possibly
distinct message `send r s (id w)` to each neighbor `w`, and updates its state using `recv r s`
applied to the partial map of messages received from its neighbors. -/
structure LocalProtocol (ID Input State Msg Out : Type*) where
  /-- Initial local state of a node from its ID, local input, and set of neighbor IDs. -/
  init : ID → Input → Finset ID → State
  /-- Message sent in round `r` from state `s` to the neighbor with identifier `dst`. -/
  send : ℕ → State → ID → Msg
  /-- State update in round `r` from current state and incoming neighbor messages indexed by
  sender ID. -/
  recv : ℕ → State → (ID → Option Msg) → State
  /-- Local output computed from the final state. -/
  output : State → Out

namespace LocalProtocol

variable {V ID Input State Msg Out : Type*}

/-- Incoming message table received by node `u` in round `r` under state profile `st` and
injective identifier assignment `id`. -/
@[expose] noncomputable def incoming (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) (id : V → ID) (r : ℕ) (st : V → State) (u : V) : ID → Option Msg :=
  fun senderId =>
    let _ := Classical.dec
    if h : ∃ w : V, G.Adj u w ∧ id w = senderId then
      some (P.send r (st (Classical.choose h)) (id u))
    else
      none

/-- Local state of node `u` after `r` synchronous rounds of `P` on `(G, id, inp)`. -/
@[expose] noncomputable def state [Fintype V] [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) (id : V → ID) (inp : V → Input) : ℕ → V → State
  | 0, u =>
      let _ := Classical.decPred (G.Adj u)
      P.init (id u) (inp u) ((Finset.univ.filter (G.Adj u)).image id)
  | r + 1, u =>
      P.recv r (P.state G id inp r u) (P.incoming G id r (P.state G id inp r) u)

/-- Local output of node `u` after `r` synchronous rounds of `P` on `(G, id, inp)`. -/
@[expose] noncomputable def run [Fintype V] [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) (id : V → ID) (inp : V → Input) (r : ℕ) (u : V) : Out :=
  P.output (P.state G id inp r u)

/-- Zero-round state equation. -/
@[simp] theorem state_zero [Fintype V] [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) (id : V → ID) (inp : V → Input) (u : V) :
    P.state G id inp 0 u =
      let _ := Classical.decPred (G.Adj u)
      P.init (id u) (inp u) ((Finset.univ.filter (G.Adj u)).image id) := rfl

/-- Round-step state equation. -/
theorem state_succ [Fintype V] [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) (id : V → ID) (inp : V → Input) (r : ℕ) (u : V) :
    P.state G id inp (r + 1) u =
      P.recv r (P.state G id inp r u) (P.incoming G id r (P.state G id inp r) u) := rfl

/-- Evaluation of `LocalProtocol.run` via `output` and `state`. -/
theorem run_eq [Fintype V] [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) (id : V → ID) (inp : V → Input) (r : ℕ) (u : V) :
    P.run G id inp r u = P.output (P.state G id inp r u) := rfl

/-- Incoming message from an adjacent neighbor `v` when identifiers are injective. -/
theorem incoming_eq_some_of_adj (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) {id : V → ID} (hid : Function.Injective id)
    (r : ℕ) (st : V → State) {u v : V} (huv : G.Adj u v) :
    P.incoming G id r st u (id v) = some (P.send r (st v) (id u)) := by
  classical
  dsimp only [incoming]
  have hex : ∃ w : V, G.Adj u w ∧ id w = id v := ⟨v, huv, rfl⟩
  rw [dite_eq_left hex, hid (Classical.choose_spec hex).2]

/-- Incoming message entry is `none` when no neighbor of `u` carries `senderId`. -/
theorem incoming_eq_none_of_not_exists (P : LocalProtocol ID Input State Msg Out)
    (G : SimpleGraph V) (id : V → ID) (r : ℕ) (st : V → State) (u : V) (senderId : ID)
    (h : ¬ ∃ w : V, G.Adj u w ∧ id w = senderId) :
    P.incoming G id r st u senderId = none := by
  classical
  dsimp only [incoming]
  exact dite_eq_right h

/-- Congruence for `LocalProtocol.incoming` when two protocols agree on `send` and neighbor
states. -/
theorem incoming_congr {Input₁ Input₂ Out₁ Out₂ : Type*}
    (P₁ : LocalProtocol ID Input₁ State Msg Out₁) (P₂ : LocalProtocol ID Input₂ State Msg Out₂)
    (G : SimpleGraph V) (id : V → ID) (r : ℕ) {st₁ st₂ : V → State} (u : V)
    (hsend : ∀ w, G.Adj u w → P₁.send r (st₁ w) (id u) = P₂.send r (st₂ w) (id u)) :
    P₁.incoming G id r st₁ u = P₂.incoming G id r st₂ u := by
  classical
  funext senderId
  dsimp only [incoming]
  split_ifs with hex
  · exact congrArg some (hsend (Classical.choose hex) (Classical.choose_spec hex).1)
  · rfl

/-- If two `LocalProtocol`s have identical `send` and `recv` transitions and identical initial
states on `(G, id, inp₁)` and `(G, id, inp₂)`, then they produce identical states at every round.
-/
theorem state_eq_of_eq_transitions {Input₁ Input₂ Out₁ Out₂ : Type*} [Fintype V] [DecidableEq ID]
    (P₁ : LocalProtocol ID Input₁ State Msg Out₁) (P₂ : LocalProtocol ID Input₂ State Msg Out₂)
    (G : SimpleGraph V) (id : V → ID) (inp₁ : V → Input₁) (inp₂ : V → Input₂)
    (hinit : ∀ u nbs, P₁.init (id u) (inp₁ u) nbs = P₂.init (id u) (inp₂ u) nbs)
    (hsend : ∀ r s dst, P₁.send r s dst = P₂.send r s dst)
    (hrecv : ∀ r s inc, P₁.recv r s inc = P₂.recv r s inc) :
    ∀ r u, P₁.state G id inp₁ r u = P₂.state G id inp₂ r u := by
  intro r
  induction r with
  | zero => intro u; exact hinit u _
  | succ r ih =>
    intro u
    rw [state_succ, state_succ, hrecv, ih u,
      incoming_congr P₁ P₂ G id r u fun w _ => by rw [ih w, hsend]]

/-- Embed any `Cslib.Distributed.LocalGraph.BroadcastProtocol` into `LocalProtocol` over finite
graphs with arbitrary unique identifiers. -/
@[expose] noncomputable def ofBroadcast
    (P : Cslib.Distributed.LocalGraph.BroadcastProtocol Input State Msg Out) :
    LocalProtocol ID Input (State × Finset ID) Msg Out where
  init _ x nbrs := (P.init x, nbrs)
  send r s _ := P.send r s.1
  recv r s inc :=
    let msgs : Multiset Msg :=
      s.2.val.filterMap inc
    (P.recv r s.1 msgs, s.2)
  output s := P.output s.1

/-- `ofBroadcast` preserves the underlying `BroadcastProtocol` state at every round whenever `id`
is injective. -/
theorem ofBroadcast_state_fst [Fintype V] [DecidableEq ID]
    (P : Cslib.Distributed.LocalGraph.BroadcastProtocol Input State Msg Out)
    (G : SimpleGraph V) [G.LocallyFinite] {id : V → ID} (hid : Function.Injective id)
    (inp : V → Input) (r : ℕ) (u : V) :
    ((ofBroadcast (ID := ID) P).state G id inp r u).1 = P.state G inp r u := by
  classical
  induction r generalizing u with
  | zero =>
    simp [ofBroadcast, state_zero, Cslib.Distributed.LocalGraph.BroadcastProtocol.state_zero]
  | succ r ih =>
    have hsnd : ∀ k (v : V), ((ofBroadcast (ID := ID) P).state G id inp k v).2 =
        (G.neighborFinset v).image id := by
      intro k v
      induction k with
      | zero =>
        simp only [ofBroadcast, state_zero]
        congr 1
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      | succ k ihk =>
        simpa [ofBroadcast, state_succ] using ihk
    rw [state_succ, Cslib.Distributed.LocalGraph.BroadcastProtocol.state_succ]
    change P.recv r (((ofBroadcast (ID := ID) P).state G id inp r u).1)
        ((((ofBroadcast (ID := ID) P).state G id inp r u).2).val.filterMap
          ((ofBroadcast (ID := ID) P).incoming G id r
            ((ofBroadcast (ID := ID) P).state G id inp r) u)) = _
    rw [ih u, hsnd r u]
    congr 1
    have hinj : Set.InjOn id (G.neighborFinset u : Set V) := fun _ _ _ _ h => hid h
    rw [Finset.image_val_of_injOn hinj, Multiset.filterMap_map]
    have hcomp :
        ((ofBroadcast (ID := ID) P).incoming G id r
            ((ofBroadcast (ID := ID) P).state G id inp r) u ∘ id) =
          fun w => if G.Adj u w then some (P.send r (P.state G inp r w)) else none := by
      funext w
      dsimp only [Function.comp_apply, incoming]
      by_cases h1 : ∃ x : V, G.Adj u x ∧ id x = id w
      · simp only [h1, ↓reduceDIte]
        have hspec := Classical.choose_spec h1
        have hw : Classical.choose h1 = w := hid hspec.2
        have hadj : G.Adj u w := hw ▸ hspec.1
        simp only [hadj, ↓reduceIte, hw]
        change some (P.send r (((ofBroadcast (ID := ID) P).state G id inp r w).1)) = _
        rw [ih w]
      · simp only [h1, ↓reduceDIte]
        have hnot : ¬ G.Adj u w := fun hadj => h1 ⟨w, hadj, rfl⟩
        simp only [hnot, ↓reduceIte]
    rw [hcomp]
    have hfm : ∀ (s : Multiset V), (∀ w ∈ s, G.Adj u w) →
        Multiset.filterMap (fun w => if G.Adj u w then some (P.send r (P.state G inp r w))
          else none) s =
        s.map (fun w => P.send r (P.state G inp r w)) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; rfl
      | cons a t iht =>
        intro hmem
        have ha : G.Adj u a := hmem a (Multiset.mem_cons_self a t)
        have ht : ∀ w ∈ t, G.Adj u w := fun w hw => hmem w (Multiset.mem_cons_of_mem hw)
        simp [ha, iht ht]
    exact hfm (G.neighborFinset u).val (fun w hw => (G.mem_neighborFinset u w).mp hw)

end LocalProtocol

/-- A synchronous `CONGEST` protocol with `B`-bit messages per edge per round is a `LocalProtocol`
whose message alphabet is `BitVec B`. -/
abbrev CongestProtocol (ID Input State Out : Type*) (B : ℕ) :=
  LocalProtocol ID Input State (BitVec B) Out

/-- A randomized `LOCAL` protocol (public-coin distribution over deterministic `LOCAL` protocols,
which strictly subsumes private-coin randomized `LOCAL` protocols). -/
abbrev RandLocalProtocol (ID Input State Msg Out : Type*) :=
  PMF (LocalProtocol ID Input State Msg Out)

/-- A randomized `CONGEST` protocol with `B`-bit messages per edge per round. -/
abbrev RandCongestProtocol (ID Input State Out : Type*) (B : ℕ) :=
  PMF (CongestProtocol ID Input State Out B)

/-- Edge set selected by a distributed MTET algorithm where each node `u` outputs a predicate
`out u : ID → Bool` marking a subset of its incident edges; an edge `{u, v} ∈ E(G)` is marked
iff at least one (or equivalently, under agreement, both) of its endpoints marks the other. -/
@[expose] noncomputable def selectedEdges {V ID : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ID) (out : V → ID → Bool) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => out u (id v) || out v (id u), fun _ _ => Bool.or_comm _ _⟩ e

/-- Membership in `selectedEdges` for an explicit pair `s(u, v)`. -/
theorem mk_mem_selectedEdges_iff {V ID : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ID} {out : V → ID → Bool} {u v : V} :
    s(u, v) ∈ selectedEdges G id out ↔
      G.Adj u v ∧ (out u (id v) = true ∨ out v (id u) = true) := by
  simp [selectedEdges, SimpleGraph.mem_edgeFinset]

/-- Every selected edge belongs to `G.edgeFinset`. -/
theorem selectedEdges_subset_edgeFinset {V ID : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ID) (out : V → ID → Bool) :
    selectedEdges G id out ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- A distributed decision algorithm decides graph predicate `P` on `G` if a designated node `v₀`
outputs `ans`. Using a single designated output node makes lower bounds strictly stronger. -/
def DecidesAt {V ID Input State Msg : Type*} [Fintype V] [DecidableEq ID]
    (P : LocalProtocol ID Input State Msg Bool) (G : SimpleGraph V)
    (id : V → ID) (inp : V → Input) (r : ℕ) (v₀ : V) (ans : Bool) : Prop :=
  P.run G id inp r v₀ = ans

/-- Characterization of `DecidesAt`. -/
theorem decidesAt_iff {V ID Input State Msg : Type*} [Fintype V] [DecidableEq ID]
    {P : LocalProtocol ID Input State Msg Bool} {G : SimpleGraph V}
    {id : V → ID} {inp : V → Input} {r : ℕ} {v₀ : V} {ans : Bool} :
    DecidesAt P G id inp r v₀ ans ↔ P.run G id inp r v₀ = ans := Iff.rfl

/-- A family of lower-bound graphs with respect to a two-party Boolean function
`f : (Fin K → Bool) → (Fin K → Bool) → Bool` and a graph predicate `P` (Definition 4).

Vertices are partitioned into Alice's side `inA v = true` and Bob's side `inA v = false`.
Edges strictly inside `V_A` depend only on `x`, edges strictly inside `V_B` depend only on `y`,
and edges crossing the cut `(V_A, V_B)` are fixed independent of `(x, y)`. -/
structure LowerBoundGraphFamily (K : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (f : (Fin K → Bool) → (Fin K → Bool) → Bool) (P : SimpleGraph V → Prop) where
  /-- The graph `G_{x,y}` associated with inputs `(x, y)`. -/
  graph : (Fin K → Bool) → (Fin K → Bool) → SimpleGraph V
  /-- Partition indicator: `true` for `V_A` (Alice), `false` for `V_B` (Bob). -/
  inA : V → Bool
  /-- Edges with both endpoints in `V_A` do not depend on Bob's input `y`. -/
  adj_A_indep : ∀ x y₁ y₂ u v, inA u = true → inA v = true →
    ((graph x y₁).Adj u v ↔ (graph x y₂).Adj u v)
  /-- Edges with both endpoints in `V_B` do not depend on Alice's input `x`. -/
  adj_B_indep : ∀ x₁ x₂ y u v, inA u = false → inA v = false →
    ((graph x₁ y).Adj u v ↔ (graph x₂ y).Adj u v)
  /-- Cut edges crossing `(V_A, V_B)` are fixed independent of `(x, y)`. -/
  adj_cut_indep : ∀ x₁ y₁ x₂ y₂ u v, inA u ≠ inA v →
    ((graph x₁ y₁).Adj u v ↔ (graph x₂ y₂).Adj u v)
  /-- `G_{x,y}` satisfies `P` iff `f x y = true`. -/
  predicate_iff : ∀ x y, P (graph x y) ↔ f x y = true

/-- The fixed cut edge set `E(V_A, V_B)` of a `LowerBoundGraphFamily` (evaluated at the all-false
inputs, equal for every `(x, y)` by `adj_cut_indep`). -/
@[expose] noncomputable def LowerBoundGraphFamily.cutEdges {K : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P) : Finset (Sym2 V) :=
  let _ := Classical.decRel (F.graph (fun _ => false) (fun _ => false)).Adj
  (F.graph (fun _ => false) (fun _ => false)).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (F.inA u ≠ F.inA v),
      fun u v => by simp [ne_comm]⟩ e

/-- Membership characterization of `LowerBoundGraphFamily.cutEdges`. -/
theorem LowerBoundGraphFamily.mem_cutEdges_iff {K : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    {F : LowerBoundGraphFamily K V f P} {e : Sym2 V} :
    e ∈ F.cutEdges ↔
      e ∈ (F.graph (fun _ => false) (fun _ => false)).edgeSet ∧
      Sym2.lift ⟨fun u v => F.inA u ≠ F.inA v, fun _ _ => propext ne_comm⟩ e := by
  classical
  simp only [LowerBoundGraphFamily.cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => simp

end DistributedModels

/-! ### Finite hypergraphs, reduced hypergraph `H_G`, and hypergraph distributed model -/

section HypergraphModel

/-- A finite indexed hypergraph with finite vertex set `V`, finite hyperedge index set `E`, and
incidence relation `mem : V → E → Prop`. Bridges cleanly to `Hypergraph V` from Mathlib /
`PaperLib.Combinatorics.Hypergraph.Defs`. -/
@[ext] structure FinHypergraph (V E : Type*) where
  /-- Incidence: `verts e` is the finite set of vertices belonging to hyperedge `e`. -/
  verts : E → Finset V

namespace FinHypergraph

variable {V E : Type*}

/-- The Mathlib / `PaperLib` set-based `Hypergraph V` associated with a `FinHypergraph V E`. -/
@[expose] def toHypergraph (H : FinHypergraph V E) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := Set.range fun e : E => (H.verts e : Set V)
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := trivial

/-- A vertex subset `C : Finset V` is a vertex cover of `H` if it hits every hyperedge `e : E`. -/
def IsVertexCover (H : FinHypergraph V E) (C : Finset V) : Prop :=
  ∀ e : E, ∃ v ∈ H.verts e, v ∈ C

/-- Characterization of `FinHypergraph.IsVertexCover`. -/
theorem isVertexCover_iff {H : FinHypergraph V E} {C : Finset V} :
    H.IsVertexCover C ↔ ∀ e : E, ∃ v ∈ H.verts e, v ∈ C := Iff.rfl

/-- Bridge between `FinHypergraph.IsVertexCover` and `PaperLib`'s `Hypergraph.IsVertexCover`. -/
theorem isVertexCover_iff_paperLib (H : FinHypergraph V E) (C : Finset V) :
    H.IsVertexCover C ↔ H.toHypergraph.IsVertexCover (C : Set V) := by
  constructor
  · intro h s hs
    rcases hs with ⟨e, rfl⟩
    obtain ⟨v, hve, hvC⟩ := h e
    exact ⟨v, hve, hvC⟩
  · intro h e
    obtain ⟨v, hve, hvC⟩ := h (H.verts e : Set V) ⟨e, rfl⟩
    exact ⟨v, hve, hvC⟩

/-- Weighted vertex cover cost under vertex weights `w : V → ℝ`. -/
@[expose] def coverWeight (w : V → ℝ) (C : Finset V) : ℝ :=
  ∑ v ∈ C, w v

/-- Sum expression for `FinHypergraph.coverWeight`. -/
theorem coverWeight_eq_sum (w : V → ℝ) (C : Finset V) :
    coverWeight w C = ∑ v ∈ C, w v := rfl

/-- Maximum rank `f` of a finite hypergraph (every hyperedge has cardinality at most `f`). -/
def HasRankLe (H : FinHypergraph V E) (f : ℕ) : Prop :=
  ∀ e : E, (H.verts e).card ≤ f

/-- Characterization of `FinHypergraph.HasRankLe`. -/
theorem hasRankLe_iff {H : FinHypergraph V E} {f : ℕ} :
    H.HasRankLe f ↔ ∀ e : E, (H.verts e).card ≤ f := Iff.rfl

/-- `H` is `r`-uniform if every hyperedge has cardinality `r`. -/
def IsUniform (H : FinHypergraph V E) (r : ℕ) : Prop :=
  ∀ e : E, (H.verts e).card = r

/-- Characterization of `FinHypergraph.IsUniform`. -/
theorem isUniform_iff {H : FinHypergraph V E} {r : ℕ} :
    H.IsUniform r ↔ ∀ e : E, (H.verts e).card = r := Iff.rfl

/-- Degree of vertex `v` in `H`: the number of hyperedges containing `v`. -/
@[expose] noncomputable def deg [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E => v ∈ H.verts e).card

/-- Cardinality expression for `FinHypergraph.deg`. -/
theorem deg_eq_card [Fintype E] [DecidableEq V] (H : FinHypergraph V E) (v : V) :
    H.deg v = (Finset.univ.filter fun e : E => v ∈ H.verts e).card := rfl

/-- Maximum vertex degree bound `Δ` of `H`. -/
def HasMaxDegLe [Fintype E] [DecidableEq V] (H : FinHypergraph V E) (Δ : ℕ) : Prop :=
  ∀ v : V, H.deg v ≤ Δ

/-- Characterization of `FinHypergraph.HasMaxDegLe`. -/
theorem hasMaxDegLe_iff [Fintype E] [DecidableEq V] {H : FinHypergraph V E} {Δ : ℕ} :
    H.HasMaxDegLe Δ ↔ ∀ v : V, H.deg v ≤ Δ := Iff.rfl

/-- Minimum unweighted hypergraph vertex cover number of `H`. -/
noncomputable def mhvcNum (H : FinHypergraph V E) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset V, H.IsVertexCover C ∧ C.card = k}

/-- Every vertex cover of `H` has cardinality at least `H.mhvcNum`. -/
theorem mhvcNum_le_card {H : FinHypergraph V E} {C : Finset V} (hC : H.IsVertexCover C) :
    H.mhvcNum ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- When every hyperedge is nonempty and `V` is finite, `Finset.univ` is a vertex cover of `H`. -/
theorem univ_isVertexCover [Fintype V] (H : FinHypergraph V E)
    (hne : ∀ e : E, (H.verts e).Nonempty) : H.IsVertexCover Finset.univ :=
  fun e => let ⟨v, hv⟩ := hne e; ⟨v, hv, Finset.mem_univ v⟩

end FinHypergraph

/-- The reduced `3`-uniform hypergraph `H_G` of a finite simple graph `G` (Section 4):
hypergraph vertices are edges of `G`, hyperedges are triangles of `G`, and edge `e` belongs to
triangle `t` iff `EdgeCoversTriangle e t`. -/
@[expose] def reducedHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    FinHypergraph {e : Sym2 V // e ∈ G.edgeFinset} {t : Finset V // t ∈ G.cliqueFinset 3} where
  verts t := Finset.univ.filter fun e => EdgeCoversTriangle e.1 t.1

/-- Membership in a hyperedge of `reducedHypergraph G` is equivalent to covering the triangle. -/
@[simp] theorem mem_reducedHypergraph_verts_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : {t : Finset V // t ∈ G.cliqueFinset 3}} {e : {e : Sym2 V // e ∈ G.edgeFinset}} :
    e ∈ (reducedHypergraph G).verts t ↔ EdgeCoversTriangle e.1 t.1 := by
  simp [reducedHypergraph]

/-- `reducedHypergraph G` is `3`-uniform (every triangle contains exactly `3` edges of `G`). -/
theorem reducedHypergraph_isUniform {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (reducedHypergraph G).IsUniform 3 := by
  intro ⟨t, ht⟩
  have hcl : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcl.2
  have heab : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hcl.1 (by simp) (by simp) hab)
  have heac : s(a, c) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hcl.1 (by simp) (by simp) hac)
  have hebc : s(b, c) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hcl.1 (by simp) (by simp) hbc)
  have hset : (reducedHypergraph G).verts ⟨{a, b, c}, ht⟩ =
      {⟨s(a, b), heab⟩, ⟨s(a, c), heac⟩, ⟨s(b, c), hebc⟩} := by
    ext ⟨e, he⟩
    simp only [reducedHypergraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      simp only [edgeCoversTriangle_mk_iff, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨hu, hv⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact (huv rfl).elim
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact (huv rfl).elim
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hab, hac, hbc.symm]
  · simp [hab, hac, hbc, hab.symm]

/-- Vertex covers of `reducedHypergraph G` correspond bijectively to triangle edge transversals of
`G`. -/
theorem reducedHypergraph_isVertexCover_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset {e : Sym2 V // e ∈ G.edgeFinset}) :
    (reducedHypergraph G).IsVertexCover C ↔
      IsTriangleEdgeTransversal G (C.map (Function.Embedding.subtype _)) := by
  rw [isTriangleEdgeTransversal_iff_finset]
  constructor
  · intro hC
    refine ⟨fun e he => ?_, fun t ht => ?_⟩
    · rcases Finset.mem_map.mp he with ⟨⟨e', he'⟩, _, rfl⟩
      exact he'
    · obtain ⟨e, hemem, heC⟩ := hC ⟨t, ht⟩
      refine ⟨e.1, Finset.mem_map.mpr ⟨e, heC, rfl⟩, ?_⟩
      simpa [reducedHypergraph] using hemem
  · rintro ⟨_, hcov⟩ ⟨t, ht⟩
    obtain ⟨e, hemap, hecov⟩ := hcov t ht
    rcases Finset.mem_map.mp hemap with ⟨e', he'C, rfl⟩
    exact ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hecov⟩, he'C⟩

/-- The minimum hypergraph vertex cover number of `reducedHypergraph G` equals `mtetNum G`. -/
theorem reducedHypergraph_mhvcNum_eq_mtetNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (reducedHypergraph G).mhvcNum = mtetNum G := by
  apply le_antisymm
  · obtain ⟨S, ⟨hS, _⟩, hcard⟩ := exists_isMinTriangleEdgeTransversal G
    let C : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
      Finset.univ.filter fun e => e.1 ∈ S
    have hmap : C.map (Function.Embedding.subtype _) = S := by
      ext e
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, C, Finset.mem_filter,
        Finset.mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.mem_edgeFinset.mpr (hS.1 e h), h⟩⟩
    have hC : (reducedHypergraph G).IsVertexCover C :=
      (reducedHypergraph_isVertexCover_iff G C).mpr (hmap ▸ hS)
    have hCcard : C.card = S.card := by
      rw [← hmap, Finset.card_map]
    exact hcard ▸ hCcard ▸ FinHypergraph.mhvcNum_le_card hC
  · have hne : {k : ℕ | ∃ C, (reducedHypergraph G).IsVertexCover C ∧ C.card = k}.Nonempty := by
      refine ⟨(Finset.univ : Finset {e : Sym2 V // e ∈ G.edgeFinset}).card, Finset.univ, ?_, rfl⟩
      exact FinHypergraph.univ_isVertexCover _ fun t => by
        have hc := reducedHypergraph_isUniform G t
        exact Finset.card_pos.mp (by omega)
    obtain ⟨C, hC, hcard⟩ := Nat.sInf_mem hne
    have hS : IsTriangleEdgeTransversal G (C.map (Function.Embedding.subtype _)) :=
      (reducedHypergraph_isVertexCover_iff G C).mp hC
    calc mtetNum G ≤ (C.map (Function.Embedding.subtype _)).card := mtetNum_le_card hS
      _ = C.card := Finset.card_map _
      _ = (reducedHypergraph G).mhvcNum := hcard

/-- A synchronous bipartite vertex-hyperedge distributed protocol on a `FinHypergraph V E`
(Section 4): in each round `r`, every hypergraph node `v : V` sends messages in `MsgV` to its
incident hyperedges and every hyperedge `e : E` sends messages in `MsgE` to its incident nodes,
and both update their local states. -/
structure HypergraphProtocol (V E VState EState MsgV MsgE : Type*)
    (H : FinHypergraph V E) where
  /-- Initial state of hypergraph node `v`. -/
  initV : V → VState
  /-- Initial state of hyperedge `e`. -/
  initE : E → EState
  /-- Message sent by hypergraph node `v` to incident hyperedge `e` in round `r`. -/
  sendV : ℕ → V → VState → E → MsgV
  /-- Message sent by hyperedge `e` to incident node `v` in round `r`. -/
  sendE : ℕ → E → EState → V → MsgE
  /-- State transition of hypergraph node `v` from its state and incoming hyperedge messages. -/
  recvV : ℕ → V → VState → (E → Option MsgE) → VState
  /-- State transition of hyperedge `e` from its state and incoming vertex messages. -/
  recvE : ℕ → E → EState → (V → Option MsgV) → EState
  /-- Final decision of whether hypergraph node `v` joins the vertex cover. -/
  outputV : V → VState → Bool

namespace HypergraphProtocol

variable {V E VState EState MsgV MsgE : Type*} {H : FinHypergraph V E}

/-- Synchronous state pair `(vState r, eState r)` of `P` after `r` rounds. -/
@[expose] noncomputable def states (P : HypergraphProtocol V E VState EState MsgV MsgE H) :
    ℕ → (V → VState) × (E → EState)
  | 0 => (P.initV, P.initE)
  | r + 1 =>
      let prev := P.states r
      let _ := Classical.decEq V
      (fun v => P.recvV r v (prev.1 v)
          (fun e => if v ∈ H.verts e then some (P.sendE r e (prev.2 e) v) else none),
       fun e => P.recvE r e (prev.2 e)
          (fun v => if v ∈ H.verts e then some (P.sendV r v (prev.1 v) e) else none))

/-- Node state after `r` rounds. -/
@[expose] noncomputable def vState (P : HypergraphProtocol V E VState EState MsgV MsgE H)
    (r : ℕ) (v : V) : VState :=
  (P.states r).1 v

/-- Hyperedge state after `r` rounds. -/
@[expose] noncomputable def eState (P : HypergraphProtocol V E VState EState MsgV MsgE H)
    (r : ℕ) (e : E) : EState :=
  (P.states r).2 e

/-- Vertex cover output by `P` after `r` rounds. -/
@[expose] noncomputable def outputCover [Fintype V]
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (r : ℕ) : Finset V :=
  Finset.univ.filter fun v => P.outputV v (P.vState r v)

/-- Initial vertex state of a hypergraph protocol. -/
@[simp] theorem vState_zero (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) :
    P.vState 0 v = P.initV v := rfl

/-- Initial hyperedge state of a hypergraph protocol. -/
@[simp] theorem eState_zero (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) :
    P.eState 0 e = P.initE e := rfl

/-- Round-step vertex state transition of a hypergraph protocol. -/
theorem vState_succ (P : HypergraphProtocol V E VState EState MsgV MsgE H) (r : ℕ) (v : V) :
    P.vState (r + 1) v =
      let _ := Classical.decEq V
      P.recvV r v (P.vState r v)
        (fun e => if v ∈ H.verts e then some (P.sendE r e (P.eState r e) v) else none) := rfl

/-- Round-step hyperedge state transition of a hypergraph protocol. -/
theorem eState_succ (P : HypergraphProtocol V E VState EState MsgV MsgE H) (r : ℕ) (e : E) :
    P.eState (r + 1) e =
      let _ := Classical.decEq V
      P.recvE r e (P.eState r e)
        (fun v => if v ∈ H.verts e then some (P.sendV r v (P.vState r v) e) else none) := rfl

/-- Membership characterization of `HypergraphProtocol.outputCover`. -/
@[simp] theorem mem_outputCover_iff [Fintype V]
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (r : ℕ) (v : V) :
    v ∈ P.outputCover r ↔ P.outputV v (P.vState r v) = true := by
  simp [outputCover]

end HypergraphProtocol

/-- Essential information `I^{Alg}_{v, i}` of a hypergraph node `v` after round `i` (Definition 5):
its full trace of states and sent/received messages through round `i`. -/
@[ext] structure VertexEssentialInfo {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) (i : ℕ) where
  /-- Local state of `v` at every round `r ≤ i`. -/
  stateTrace : Fin (i + 1) → VState
  /-- Messages sent by `v` in every round `r < i`. -/
  sentTrace : Fin i → E → MsgV
  /-- Messages received by `v` in every round `r < i`. -/
  recvTrace : Fin i → E → Option MsgE

/-- Essential information `I^{Alg}_{e, i}` of a hyperedge `e` after round `i` (Definition 5):
its full trace of states and sent/received messages through round `i`. -/
@[ext] structure EdgeEssentialInfo {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) (i : ℕ) where
  /-- Local state of `e` at every round `r ≤ i`. -/
  stateTrace : Fin (i + 1) → EState
  /-- Messages sent by `e` in every round `r < i`. -/
  sentTrace : Fin i → V → MsgE
  /-- Messages received by `e` in every round `r < i`. -/
  recvTrace : Fin i → V → Option MsgV

/-- The canonical essential information `I^{Alg}_{v, i}` produced by running `P` for `i` rounds. -/
@[expose] noncomputable def vertexEssentialInfo {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) (i : ℕ) :
    VertexEssentialInfo P v i where
  stateTrace r := P.vState r.val v
  sentTrace r e := P.sendV r.val v (P.vState r.val v) e
  recvTrace r e :=
    let _ := Classical.decEq V
    if v ∈ H.verts e then some (P.sendE r.val e (P.eState r.val e) v) else none

/-- State trace projection of `vertexEssentialInfo`. -/
@[simp] theorem vertexEssentialInfo_stateTrace {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) (i : ℕ) (r : Fin (i + 1)) :
    (vertexEssentialInfo P v i).stateTrace r = P.vState r.val v := rfl

/-- Sent message trace projection of `vertexEssentialInfo`. -/
@[simp] theorem vertexEssentialInfo_sentTrace {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) (i : ℕ) (r : Fin i) (e : E) :
    (vertexEssentialInfo P v i).sentTrace r e = P.sendV r.val v (P.vState r.val v) e := rfl

/-- Received message trace projection of `vertexEssentialInfo`. -/
theorem vertexEssentialInfo_recvTrace {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) (i : ℕ) (r : Fin i) (e : E) :
    (vertexEssentialInfo P v i).recvTrace r e =
      let _ := Classical.decEq V
      if v ∈ H.verts e then some (P.sendE r.val e (P.eState r.val e) v) else none := rfl

/-- The canonical essential information `I^{Alg}_{e, i}` produced by running `P` for `i` rounds. -/
@[expose] noncomputable def edgeEssentialInfo {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) (i : ℕ) :
    EdgeEssentialInfo P e i where
  stateTrace r := P.eState r.val e
  sentTrace r v := P.sendE r.val e (P.eState r.val e) v
  recvTrace r v :=
    let _ := Classical.decEq V
    if v ∈ H.verts e then some (P.sendV r.val v (P.vState r.val v) e) else none

/-- State trace projection of `edgeEssentialInfo`. -/
@[simp] theorem edgeEssentialInfo_stateTrace {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) (i : ℕ) (r : Fin (i + 1)) :
    (edgeEssentialInfo P e i).stateTrace r = P.eState r.val e := rfl

/-- Sent message trace projection of `edgeEssentialInfo`. -/
@[simp] theorem edgeEssentialInfo_sentTrace {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) (i : ℕ) (r : Fin i) (v : V) :
    (edgeEssentialInfo P e i).sentTrace r v = P.sendE r.val e (P.eState r.val e) v := rfl

/-- Received message trace projection of `edgeEssentialInfo`. -/
theorem edgeEssentialInfo_recvTrace {V E VState EState MsgV MsgE : Type*}
    {H : FinHypergraph V E}
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) (i : ℕ) (r : Fin i) (v : V) :
    (edgeEssentialInfo P e i).recvTrace r v =
      let _ := Classical.decEq V
      if v ∈ H.verts e then some (P.sendV r.val v (P.vState r.val v) e) else none := rfl

/-- A set of simulating nodes `S : Set W` is `I`-coherent with respect to a local knowledge
extraction map `know : W → Option α` if every node `w ∈ S` knows `I` (Definition 5). -/
def IsCoherent {W α : Type*} (S : Set W) (know : W → Option α) (I : α) : Prop :=
  ∀ w ∈ S, know w = some I

/-- Characterization of `IsCoherent`. -/
theorem isCoherent_iff {W α : Type*} {S : Set W} {know : W → Option α} {I : α} :
    IsCoherent S know I ↔ ∀ w ∈ S, know w = some I := Iff.rfl

end HypergraphModel

end Papers.arxiv_2402_13985
