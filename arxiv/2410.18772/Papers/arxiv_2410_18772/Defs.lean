module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Melent'ev, "Search for shortest paths
   based on a projective description of unweighted graphs", arXiv:2410.18772,
   https://arxiv.org/abs/2410.18772, DOI: https://doi.org/10.1134/S1995080225610161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Chain
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
# Core Definitions for Projective Shortest Paths in Unweighted Mixed Graphs

This module introduces the mathematical definitions from Sections 2 and 3 of V. A. Melent'ev,
"Search for shortest paths based on a projective description of unweighted graphs"
(`arXiv:2410.18772`):

* Simple unweighted mixed graphs modeled on Mathlib's `Digraph V` (irreflexive adjacency relation),
  along with their decomposition into undirected edges and directed arcs (`MixedGraphParts`) and
  their `0`-`1` adjacency matrix representation (`adjMatrix`, §2, Table 1).
* Directed unweighted extended distance (`edist`), finite distance (`dist`), out-eccentricity
  (`outEccentricity`, $\varepsilon(u)$), inverse eccentricity (`inEccentricity`,
  $\bar{\varepsilon}(u)$), diameter (`ediameter`, `diameter`), and inverse diameter
  (`inEdiameter`, $\bar{D}(G)$), built directly over `TauCeti.ArrowWalk` (§2).
* $k$-level graph projections $P_k(u)$ (`projLevelSet`, `projUpTo`), inverse projections
  $\bar{P}_k(u)$ (`invProjLevelSet`, `invProjUpTo`), vertex completeness (`IsVertexComplete`),
  replicas (`HasReplica`), and refined projections $P'(u)$ (`refinedProjLevelSet`,
  `refinedProjUpTo`, §§2–3).
* The step-by-step refined projection construction (`RefineState`, `refineInit`, `refineStep`,
  `refineIter`, `refinedPredRow`, `shortestPathMatrix`, §3.1) and backward path reconstruction
  (`IsReconstructedPath`, `IsSinglePredSelector`, `extractShortestPath`, §3.2).
-/

public section

namespace Papers.arxiv_2410_18772

section MixedGraphs

variable {V : Type*}

/-- A simple (loopless, without multiple edges) unweighted mixed graph on vertex set `V` is a
`Digraph V` with no self-loops. Symmetric adjacent pairs represent undirected edges and
asymmetric adjacent pairs represent directed arcs (§2, `paper.md:27,58`). -/
def IsSimpleMixedGraph (G : Digraph V) : Prop :=
  ∀ v : V, ¬ G.Adj v v

/-- Characterization of `IsSimpleMixedGraph` via irreflexivity of adjacency. -/
theorem isSimpleMixedGraph_iff {G : Digraph V} :
    IsSimpleMixedGraph G ↔ ∀ v : V, ¬ G.Adj v v :=
  Iff.rfl

/-- No vertex is adjacent to itself in a simple mixed graph. -/
theorem IsSimpleMixedGraph.loopless {G : Digraph V} (hG : IsSimpleMixedGraph G) (v : V) :
    ¬ G.Adj v v :=
  hG v

/-- Adjacent vertices in a simple mixed graph are distinct. -/
theorem IsSimpleMixedGraph.ne_of_adj {G : Digraph V} (hG : IsSimpleMixedGraph G) {u v : V}
    (h : G.Adj u v) : u ≠ v :=
  fun heq ↦ hG u (heq ▸ h)

/-- Reversing all arcs of a simple mixed graph preserves simplicity. -/
theorem IsSimpleMixedGraph.reverse {G : Digraph V} (hG : IsSimpleMixedGraph G) :
    IsSimpleMixedGraph G.reverse :=
  fun v hv ↦ hG v (Digraph.reverse_adj.mp hv)

/-- An undirected edge `{u, v}` in a mixed graph: both `(u, v)` and `(v, u)` are adjacent
(§2, `paper.md:27,58`). -/
def IsUndirectedEdge (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧ G.Adj v u

/-- Characterization of undirected edges in a mixed graph. -/
theorem isUndirectedEdge_iff {G : Digraph V} {u v : V} :
    IsUndirectedEdge G u v ↔ G.Adj u v ∧ G.Adj v u :=
  Iff.rfl

/-- Undirected edge adjacency is symmetric. -/
theorem IsUndirectedEdge.symm {G : Digraph V} {u v : V} (h : IsUndirectedEdge G u v) :
    IsUndirectedEdge G v u :=
  ⟨h.2, h.1⟩

/-- Reverse adjacency holds for an undirected edge. -/
theorem IsUndirectedEdge.adj_symm {G : Digraph V} {u v : V} (h : IsUndirectedEdge G u v) :
    G.Adj v u :=
  h.2

/-- A directed arc `(u, v)` (oriented edge) in a mixed graph: `u` is adjacent to `v` and `v` is
not adjacent to `u` (§2, `paper.md:27,58`). -/
def IsDirectedArc (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ G.Adj v u

/-- Characterization of directed arcs in a mixed graph. -/
theorem isDirectedArc_iff {G : Digraph V} {u v : V} :
    IsDirectedArc G u v ↔ G.Adj u v ∧ ¬ G.Adj v u :=
  Iff.rfl

/-- An adjacency step in a mixed graph is either an undirected edge or a directed arc. -/
theorem adj_iff_isUndirectedEdge_or_isDirectedArc {G : Digraph V} {u v : V} :
    G.Adj u v ↔ IsUndirectedEdge G u v ∨ IsDirectedArc G u v := by
  classical
  by_cases hvu : G.Adj v u
  · simp [IsUndirectedEdge, IsDirectedArc, hvu]
  · simp [IsUndirectedEdge, IsDirectedArc, hvu]

/-- Undirected edges and directed arcs are mutually exclusive. -/
theorem IsDirectedArc.not_isUndirectedEdge {G : Digraph V} {u v : V} (h : IsDirectedArc G u v) :
    ¬ IsUndirectedEdge G u v :=
  fun h' ↦ h.2 h'.2

/-- View an undirected `SimpleGraph V` as a symmetric loopless `Digraph V`. -/
@[expose]
def ofSimpleGraph (S : SimpleGraph V) : Digraph V where
  Adj := S.Adj

@[simp]
theorem ofSimpleGraph_adj {S : SimpleGraph V} {u v : V} :
    (ofSimpleGraph S).Adj u v ↔ S.Adj u v :=
  Iff.rfl

/-- Every undirected simple graph embeds as a simple mixed graph. -/
theorem isSimpleMixedGraph_ofSimpleGraph (S : SimpleGraph V) :
    IsSimpleMixedGraph (ofSimpleGraph S) :=
  fun v ↦ S.loopless.irrefl v

/-- Reversing an undirected simple graph leaves it unchanged. -/
@[simp]
theorem ofSimpleGraph_reverse (S : SimpleGraph V) :
    (ofSimpleGraph S).reverse = ofSimpleGraph S := by
  ext u v
  exact S.adj_comm v u

/-- Embedding `SimpleGraph V → Digraph V` is monotone in subgraph inclusion. -/
theorem ofSimpleGraph_mono {S₁ S₂ : SimpleGraph V} (h : S₁ ≤ S₂) :
    ofSimpleGraph S₁ ≤ ofSimpleGraph S₂ :=
  fun _ _ huv ↦ h huv

/-- Every adjacency in an embedded simple graph is an undirected edge. -/
theorem isUndirectedEdge_ofSimpleGraph_iff {S : SimpleGraph V} {u v : V} :
    IsUndirectedEdge (ofSimpleGraph S) u v ↔ S.Adj u v :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- An embedded simple graph has no directed arcs. -/
theorem not_isDirectedArc_ofSimpleGraph (S : SimpleGraph V) (u v : V) :
    ¬ IsDirectedArc (ofSimpleGraph S) u v :=
  fun h ↦ h.2 h.1.symm

/-- Explicit two-component decomposition of a simple mixed graph into an undirected `SimpleGraph`
and a disjoint asymmetric loopless `Digraph` of oriented arcs (§2, `paper.md:27`). -/
@[ext]
structure MixedGraphParts (V : Type*) where
  /-- The undirected edges of the mixed graph. -/
  undirected : SimpleGraph V
  /-- The oriented arcs of the mixed graph. -/
  directed : Digraph V
  /-- Oriented arcs have no self-loops. -/
  loopless : ∀ v : V, ¬ directed.Adj v v
  /-- Oriented arcs are asymmetric (a bidirectional pair is an undirected edge). -/
  asymmetric : ∀ ⦃u v : V⦄, directed.Adj u v → ¬ directed.Adj v u
  /-- Undirected edges and oriented arcs do not overlap on the same pair of vertices. -/
  disjoint : ∀ ⦃u v : V⦄, undirected.Adj u v → ¬ directed.Adj u v

/-- Combine the undirected and directed parts into a single loopless `Digraph V`. -/
def MixedGraphParts.toDigraph (M : MixedGraphParts V) : Digraph V where
  Adj u v := M.undirected.Adj u v ∨ M.directed.Adj u v

/-- Adjacency in `M.toDigraph` is the disjunction of undirected and directed adjacency. -/
theorem MixedGraphParts.toDigraph_adj (M : MixedGraphParts V) {u v : V} :
    M.toDigraph.Adj u v ↔ M.undirected.Adj u v ∨ M.directed.Adj u v :=
  Iff.rfl

/-- The combined digraph of a `MixedGraphParts` is a simple mixed graph. -/
theorem MixedGraphParts.isSimpleMixedGraph_toDigraph (M : MixedGraphParts V) :
    IsSimpleMixedGraph M.toDigraph := by
  intro v hv
  rcases hv with h | h
  · exact M.undirected.loopless.irrefl v h
  · exact M.loopless v h

/-- Extract the canonical `MixedGraphParts` decomposition of a simple mixed graph. -/
def toMixedGraphParts (G : Digraph V) (hG : IsSimpleMixedGraph G) : MixedGraphParts V where
  undirected :=
    { Adj := IsUndirectedEdge G
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun v h ↦ hG v h.1⟩ }
  directed := ⟨IsDirectedArc G⟩
  loopless := fun v h ↦ hG v h.1
  asymmetric := fun _ _ h h' ↦ h.2 h'.1
  disjoint := fun _ _ h h' ↦ h'.2 h.2

/-- Exact bijection between explicit mixed-graph decompositions `(undirected, directed)` and
loopless digraphs (`{G : Digraph V // IsSimpleMixedGraph G}`). -/
def mixedGraphPartsEquiv : MixedGraphParts V ≃ {G : Digraph V // IsSimpleMixedGraph G} where
  toFun M := ⟨M.toDigraph, M.isSimpleMixedGraph_toDigraph⟩
  invFun G := toMixedGraphParts G.1 G.2
  left_inv M := by
    ext u v
    · constructor
      · rintro ⟨hu | hd, hu' | hd'⟩
        · exact hu
        · exact hu
        · exact hu'.symm
        · exact False.elim (M.asymmetric hd hd')
      · intro hu
        exact ⟨Or.inl hu, Or.inl hu.symm⟩
    · constructor
      · rintro ⟨hu | hd, hnot⟩
        · exact False.elim (hnot (Or.inl hu.symm))
        · exact hd
      · intro hd
        refine ⟨Or.inr hd, ?_⟩
        rintro (hu | hd')
        · exact M.disjoint hu.symm hd
        · exact M.asymmetric hd hd'
  right_inv G := by
    apply Subtype.ext
    ext u v
    exact (adj_iff_isUndirectedEdge_or_isDirectedArc (G := G.1)).symm

/-- The `0`-`1` adjacency matrix `A` of a mixed graph `G` (§2, Table 1, `paper.md:58`). -/
def adjMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℕ :=
  Matrix.of fun i j ↦ if G.Adj i j then 1 else 0

/-- Entry evaluation of the `0`-`1` adjacency matrix. -/
theorem adjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    adjMatrix G i j = if G.Adj i j then 1 else 0 := by
  rfl

/-- An adjacency matrix entry equals `1` iff `i` is adjacent to `j`. -/
@[simp]
theorem adjMatrix_eq_one_iff (G : Digraph V) [DecidableRel G.Adj] {i j : V} :
    adjMatrix G i j = 1 ↔ G.Adj i j := by
  simp [adjMatrix_apply]

/-- An adjacency matrix entry equals `0` iff `i` is not adjacent to `j`. -/
@[simp]
theorem adjMatrix_eq_zero_iff (G : Digraph V) [DecidableRel G.Adj] {i j : V} :
    adjMatrix G i j = 0 ↔ ¬ G.Adj i j := by
  simp [adjMatrix_apply]

/-- A simple mixed graph has zero diagonal in its adjacency matrix. -/
theorem adjMatrix_diag_eq_zero {G : Digraph V} [DecidableRel G.Adj]
    (hG : IsSimpleMixedGraph G) (v : V) : adjMatrix G v v = 0 :=
  (adjMatrix_eq_zero_iff G).mpr (hG v)

/-- Directed arc condition in terms of the adjacency matrix: `a_{ij} = 1` and `a_{ji} = 0`
(§2, `paper.md:58`). -/
theorem isDirectedArc_iff_adjMatrix (G : Digraph V) [DecidableRel G.Adj] {u v : V} :
    IsDirectedArc G u v ↔ adjMatrix G u v = 1 ∧ adjMatrix G v u = 0 := by
  simp [IsDirectedArc]

/-- Undirected edge condition in terms of the adjacency matrix: `a_{ij} = a_{ji} = 1`
(§2, `paper.md:58`). -/
theorem isUndirectedEdge_iff_adjMatrix (G : Digraph V) [DecidableRel G.Adj] {u v : V} :
    IsUndirectedEdge G u v ↔ adjMatrix G u v = 1 ∧ adjMatrix G v u = 1 := by
  simp [IsUndirectedEdge]

end MixedGraphs

section MetricAndPaths

variable {V : Type*}

/-- Extended unweighted directed distance from `u` to `v` in `G` (`⊤` if `v` is unreachable from
`u`), defined as the infimum of lengths of `TauCeti.ArrowWalk`s along `G.AdjHom`. -/
noncomputable def edist (G : Digraph V) (u v : V) : ℕ∞ :=
  ⨅ p : TauCeti.ArrowWalk G.AdjHom u v, (p.length : ℕ∞)

/-- Characterization of `edist` as an infimum over directed walks. -/
theorem edist_eq_iInf (G : Digraph V) (u v : V) :
    edist G u v = ⨅ p : TauCeti.ArrowWalk G.AdjHom u v, (p.length : ℕ∞) := by
  rfl

/-- Finite unweighted directed distance from `u` to `v` in `G` (defaults to `0` if unreachable;
always pair with reachability or use `edist`). -/
noncomputable def dist (G : Digraph V) (u v : V) : ℕ :=
  (edist G u v).toNat

/-- Characterization of `dist` via `edist`. -/
theorem dist_eq_toNat_edist (G : Digraph V) (u v : V) :
    dist G u v = (edist G u v).toNat := by
  rfl

/-- Every vertex of `G` is reachable from `u` along a directed walk. -/
def OutReachableAll (G : Digraph V) (u : V) : Prop :=
  ∀ v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom u v)

/-- Characterization of `OutReachableAll`. -/
theorem outReachableAll_iff {G : Digraph V} {u : V} :
    OutReachableAll G u ↔ ∀ v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom u v) :=
  Iff.rfl

/-- Every vertex of `G` can reach `u` along a directed walk. -/
def InReachableAll (G : Digraph V) (u : V) : Prop :=
  ∀ v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom v u)

/-- Characterization of `InReachableAll`. -/
theorem inReachableAll_iff {G : Digraph V} {u : V} :
    InReachableAll G u ↔ ∀ v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom v u) :=
  Iff.rfl

/-- Strong connectivity: every ordered pair of vertices is joined by a directed walk. -/
def IsStronglyConnected (G : Digraph V) : Prop :=
  ∀ u v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom u v)

/-- Characterization of `IsStronglyConnected`. -/
theorem isStronglyConnected_iff {G : Digraph V} :
    IsStronglyConnected G ↔ ∀ u v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom u v) :=
  Iff.rfl

/-- Out-reachability from a vertex in a strongly connected digraph. -/
theorem IsStronglyConnected.outReachableAll {G : Digraph V} (hG : IsStronglyConnected G)
    (u : V) : OutReachableAll G u :=
  hG u

/-- In-reachability to a vertex in a strongly connected digraph. -/
theorem IsStronglyConnected.inReachableAll {G : Digraph V} (hG : IsStronglyConnected G)
    (u : V) : InReachableAll G u :=
  fun v ↦ hG v u

/-- Extended out-eccentricity $\varepsilon(u) = \sup_{v \in V} d(u, v)$ (§2, `paper.md:75`). -/
noncomputable def outEccentricity (G : Digraph V) (u : V) : ℕ∞ :=
  ⨆ v : V, edist G u v

/-- Characterization of `outEccentricity`. -/
theorem outEccentricity_eq_iSup (G : Digraph V) (u : V) :
    outEccentricity G u = ⨆ v : V, edist G u v := by
  rfl

/-- Finite out-eccentricity $\varepsilon(u)$ (valid when `outEccentricity G u ≠ ⊤`). -/
noncomputable def eccentricity (G : Digraph V) (u : V) : ℕ :=
  (outEccentricity G u).toNat

/-- Characterization of `eccentricity`. -/
theorem eccentricity_eq_toNat (G : Digraph V) (u : V) :
    eccentricity G u = (outEccentricity G u).toNat := by
  rfl

/-- Extended inverse eccentricity $\bar{\varepsilon}(u) = \sup_{v \in V} d(v, u)$
(§2, `paper.md:110`). -/
noncomputable def inEccentricity (G : Digraph V) (u : V) : ℕ∞ :=
  ⨆ v : V, edist G v u

/-- Characterization of `inEccentricity`. -/
theorem inEccentricity_eq_iSup (G : Digraph V) (u : V) :
    inEccentricity G u = ⨆ v : V, edist G v u := by
  rfl

/-- Finite inverse eccentricity $\bar{\varepsilon}(u)$ (valid when `inEccentricity G u ≠ ⊤`). -/
noncomputable def invEccentricity (G : Digraph V) (u : V) : ℕ :=
  (inEccentricity G u).toNat

/-- Characterization of `invEccentricity`. -/
theorem invEccentricity_eq_toNat (G : Digraph V) (u : V) :
    invEccentricity G u = (inEccentricity G u).toNat := by
  rfl

/-- Extended diameter $D(G) = \sup_{u \in V} \varepsilon(u)$ (§4, `paper.md:210`). -/
noncomputable def ediameter (G : Digraph V) : ℕ∞ :=
  ⨆ u : V, outEccentricity G u

/-- Characterization of `ediameter`. -/
theorem ediameter_eq_iSup (G : Digraph V) :
    ediameter G = ⨆ u : V, outEccentricity G u := by
  rfl

/-- Finite diameter $D(G)$ (valid when `ediameter G ≠ ⊤`). -/
noncomputable def diameter (G : Digraph V) : ℕ :=
  (ediameter G).toNat

/-- Characterization of `diameter`. -/
theorem diameter_eq_toNat (G : Digraph V) :
    diameter G = (ediameter G).toNat := by
  rfl

/-- Extended inverse diameter $\bar{D}(G) = \sup_{u \in V} \bar{\varepsilon}(u)$
(§2, footnote 3, `paper.md:128`). -/
noncomputable def inEdiameter (G : Digraph V) : ℕ∞ :=
  ⨆ u : V, inEccentricity G u

/-- Characterization of `inEdiameter`. -/
theorem inEdiameter_eq_iSup (G : Digraph V) :
    inEdiameter G = ⨆ u : V, inEccentricity G u := by
  rfl

/-- A simple directed path from `u` to `v` in `G`, represented as its vertex list with pairwise
distinct vertices (§2, `paper.md:71,127`). -/
def IsSimplePath (G : Digraph V) (u v : V) (l : List V) : Prop :=
  l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain G.Adj ∧ l.Nodup

/-- Characterization of `IsSimplePath`. -/
theorem isSimplePath_iff {G : Digraph V} {u v : V} {l : List V} :
    IsSimplePath G u v l ↔
      l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain G.Adj ∧ l.Nodup :=
  Iff.rfl

/-- A simple path is nonempty. -/
theorem IsSimplePath.ne_nil {G : Digraph V} {u v : V} {l : List V} (h : IsSimplePath G u v l) :
    l ≠ [] := by
  intro hnil
  have := h.1
  simp [hnil] at this

/-- A simple path starts at `u`. -/
theorem IsSimplePath.head_eq {G : Digraph V} {u v : V} {l : List V} (h : IsSimplePath G u v l) :
    l.head? = some u :=
  h.1

/-- A simple path ends at `v`. -/
theorem IsSimplePath.getLast_eq {G : Digraph V} {u v : V} {l : List V} (h : IsSimplePath G u v l) :
    l.getLast? = some v :=
  h.2.1

/-- A shortest simple path from `u` to `v` in `G`: a simple path whose edge length `l.length - 1`
attains `edist G u v`. -/
def IsShortestPath (G : Digraph V) (u v : V) (l : List V) : Prop :=
  IsSimplePath G u v l ∧ ((l.length - 1 : ℕ) : ℕ∞) = edist G u v

/-- Characterization of `IsShortestPath`. -/
theorem isShortestPath_iff {G : Digraph V} {u v : V} {l : List V} :
    IsShortestPath G u v l ↔
      IsSimplePath G u v l ∧ ((l.length - 1 : ℕ) : ℕ∞) = edist G u v :=
  Iff.rfl

/-- Underlying simple path of a shortest path. -/
theorem IsShortestPath.isSimplePath {G : Digraph V} {u v : V} {l : List V}
    (h : IsShortestPath G u v l) : IsSimplePath G u v l :=
  h.1

/-- Length equality of a shortest path. -/
theorem IsShortestPath.edist_eq {G : Digraph V} {u v : V} {l : List V}
    (h : IsShortestPath G u v l) : ((l.length - 1 : ℕ) : ℕ∞) = edist G u v :=
  h.2

end MetricAndPaths

section Projections

variable {V : Type*}

/-- The `k`-th level of the projection `P(u)` of `G` from angle vertex `u`: level `0` holds the
singleton `[u]`, and level `k + 1` extends each level-`k` path `p` ending at `x` by every
out-neighbor `y ∈ N(x) \ p` not already appearing on `p` (§2, `paper.md:60-64`). -/
def projLevelSet (G : Digraph V) (u : V) : ℕ → Set (List V)
  | 0 => {[u]}
  | k + 1 =>
    {q | ∃ p ∈ projLevelSet G u k, ∃ x y,
      p.getLast? = some x ∧ G.Adj x y ∧ y ∉ p ∧ q = p ++ [y]}

@[simp]
theorem projLevelSet_zero (G : Digraph V) (u : V) :
    projLevelSet G u 0 = {[u]} := by
  rfl

theorem mem_projLevelSet_succ {G : Digraph V} {u : V} {k : ℕ} {q : List V} :
    q ∈ projLevelSet G u (k + 1) ↔
      ∃ p ∈ projLevelSet G u k, ∃ x y,
        p.getLast? = some x ∧ G.Adj x y ∧ y ∉ p ∧ q = p ++ [y] :=
  Iff.rfl

/-- The `k`-level projection $P_k(u)$, collecting all levels `0, 1, ..., k` (§2, `paper.md:60`). -/
def projUpTo (G : Digraph V) (u : V) (k : ℕ) : Set (List V) :=
  ⋃ i ≤ k, projLevelSet G u i

theorem mem_projUpTo_iff {G : Digraph V} {u : V} {k : ℕ} {p : List V} :
    p ∈ projUpTo G u k ↔ ∃ i ≤ k, p ∈ projLevelSet G u i := by
  simp [projUpTo]

/-- The `k`-th level of the inverse projection $\bar{P}(u)$, defined as the projection of the
reversed digraph `G.reverse` from `u` (§2, `paper.md:110`). -/
def invProjLevelSet (G : Digraph V) (u : V) (k : ℕ) : Set (List V) :=
  projLevelSet G.reverse u k

/-- The `k`-level inverse projection $\bar{P}_k(u)$ (§2, `paper.md:110`). -/
def invProjUpTo (G : Digraph V) (u : V) (k : ℕ) : Set (List V) :=
  projUpTo G.reverse u k

theorem mem_invProjLevelSet_iff {G : Digraph V} {u : V} {k : ℕ} {p : List V} :
    p ∈ invProjLevelSet G u k ↔ p ∈ projLevelSet G.reverse u k :=
  Iff.rfl

theorem mem_invProjUpTo_iff {G : Digraph V} {u : V} {k : ℕ} {p : List V} :
    p ∈ invProjUpTo G u k ↔ p ∈ projUpTo G.reverse u k :=
  Iff.rfl

/-- Vertex `v` occurs at level `k` of projection `P(u)`. -/
def OccursAtLevel (G : Digraph V) (u v : V) (k : ℕ) : Prop :=
  ∃ p ∈ projLevelSet G u k, p.getLast? = some v

theorem occursAtLevel_iff {G : Digraph V} {u v : V} {k : ℕ} :
    OccursAtLevel G u v k ↔ ∃ p ∈ projLevelSet G u k, p.getLast? = some v :=
  Iff.rfl

/-- The `k`-level projection `P_k(u)` is vertex-complete if every vertex `v : V` occurs at some
level `≤ k` (§2, `paper.md:75`). -/
def IsVertexComplete (G : Digraph V) (u : V) (k : ℕ) : Prop :=
  ∀ v : V, ∃ p ∈ projUpTo G u k, p.getLast? = some v

theorem isVertexComplete_iff {G : Digraph V} {u : V} {k : ℕ} :
    IsVertexComplete G u k ↔ ∀ v : V, ∃ p ∈ projUpTo G u k, p.getLast? = some v :=
  Iff.rfl

/-- The `k`-level inverse projection $\bar{P}_k(u)$ is vertex-complete (§2, `paper.md:110`). -/
def IsInvVertexComplete (G : Digraph V) (u : V) (k : ℕ) : Prop :=
  IsVertexComplete G.reverse u k

theorem isInvVertexComplete_iff {G : Digraph V} {u : V} {k : ℕ} :
    IsInvVertexComplete G u k ↔ IsVertexComplete G.reverse u k :=
  Iff.rfl

/-- Vertex `v` has a replica in `P_k(u)` if `v` appears at least twice (as two distinct path
instances) in `P_k(u)` (§2, `paper.md:73`). -/
def HasReplica (G : Digraph V) (u : V) (k : ℕ) (v : V) : Prop :=
  ∃ p₁ ∈ projUpTo G u k, ∃ p₂ ∈ projUpTo G u k,
    p₁ ≠ p₂ ∧ p₁.getLast? = some v ∧ p₂.getLast? = some v

theorem hasReplica_iff {G : Digraph V} {u : V} {k : ℕ} {v : V} :
    HasReplica G u k v ↔
      ∃ p₁ ∈ projUpTo G u k, ∃ p₂ ∈ projUpTo G u k,
        p₁ ≠ p₂ ∧ p₁.getLast? = some v ∧ p₂.getLast? = some v :=
  Iff.rfl

/-- The `k`-th level of the refined projection `P'(u)`: paths in `projLevelSet G u k` for which
every vertex along the path lies at its minimum projection level `edist G u p[i] = i`
(§3, Lemma 1 & `paper.md:135-148`). -/
def refinedProjLevelSet (G : Digraph V) (u : V) (k : ℕ) : Set (List V) :=
  {p ∈ projLevelSet G u k | ∀ (i : ℕ) (hi : i < p.length), edist G u p[i] = i}

theorem mem_refinedProjLevelSet_iff {G : Digraph V} {u : V} {k : ℕ} {p : List V} :
    p ∈ refinedProjLevelSet G u k ↔
      p ∈ projLevelSet G u k ∧ ∀ (i : ℕ) (hi : i < p.length), edist G u p[i] = i :=
  Iff.rfl

/-- The `k`-level refined projection $P'_k(u)$, collecting refined levels `0, ..., k`
(§3, `paper.md:148`). -/
def refinedProjUpTo (G : Digraph V) (u : V) (k : ℕ) : Set (List V) :=
  ⋃ i ≤ k, refinedProjLevelSet G u i

theorem mem_refinedProjUpTo_iff {G : Digraph V} {u : V} {k : ℕ} {p : List V} :
    p ∈ refinedProjUpTo G u k ↔ ∃ i ≤ k, p ∈ refinedProjLevelSet G u i := by
  simp [refinedProjUpTo]

end Projections

section RefinedAlgorithm

variable {V : Type*}

/-- Out-neighborhood $N(x) = A(x)$ of vertex `x` in a finite mixed graph `G`
(§3.1, `paper.md:155`). -/
@[expose]
def outNeighbors (G : Digraph V) [Fintype V] [DecidableRel G.Adj] (x : V) : Finset V :=
  Finset.univ.filter (G.Adj x)

@[simp]
theorem mem_outNeighbors {G : Digraph V} [Fintype V] [DecidableRel G.Adj] {x y : V} :
    y ∈ outNeighbors G x ↔ G.Adj x y := by
  simp [outNeighbors]

/-- State of the §3.1 level-by-level refined projection builder:
`frontier` is the current level vertex set $V_k$, `visited` is the set of blocked columns $V_A$,
and `predRow` is the one-row predecessor table $B(u)$ (§3.1, `paper.md:154-162`). -/
@[ext]
structure RefineState (V : Type*) where
  /-- Current level frontier $V_k$. -/
  frontier : Finset V
  /-- Vertices whose shortest paths have been discovered (blocked columns $V_A$). -/
  visited : Finset V
  /-- One-row predecessor table $B(u)$ mapping each vertex `y` to its shortest-path predecessors. -/
  predRow : V → Finset V

/-- Initial state (level `0`) of the §3.1 refined projection construction from base vertex `u`. -/
@[expose, simps]
def refineInit (u : V) : RefineState V where
  frontier := {u}
  visited := {u}
  predRow := fun _ ↦ ∅

/-- One level expansion step of the §3.1 algorithm: computes the next frontier
`V_k = ⋃_{x ∈ V_{k-1}} (N(x) \ V_A)`, updates blocked columns `V_A := V_A ∪ V_k`, and records for
each newly discovered vertex `y ∈ V_k` all predecessors `x ∈ V_{k-1}` adjacent to `y`
(§3.1, `paper.md:161-162`). -/
@[expose, simps]
def refineStep (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (s : RefineState V) : RefineState V :=
  let nextFrontier := s.frontier.biUnion fun x ↦ outNeighbors G x \ s.visited
  { frontier := nextFrontier
    visited := s.visited ∪ nextFrontier
    predRow := fun y ↦
      if y ∈ nextFrontier then s.frontier.filter fun x ↦ G.Adj x y else s.predRow y }

/-- State of the §3.1 algorithm after `k` level steps from angle vertex `u`. -/
@[expose]
def refineIter (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u : V) (k : ℕ) : RefineState V :=
  (refineStep G)^[k] (refineInit u)

@[simp]
theorem refineIter_zero (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (u : V) :
    refineIter G u 0 = refineInit u :=
  rfl

@[simp]
theorem refineIter_succ (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u : V) (k : ℕ) :
    refineIter G u (k + 1) = refineStep G (refineIter G u k) :=
  Function.iterate_succ_apply' (refineStep G) k (refineInit u)

/-- Final refined one-row predecessor table $B(u)$ obtained by running `|V| - 1` steps of the
§3.1 algorithm (§3.1, Table 4, `paper.md:154-168`). -/
@[expose]
def refinedPredRow (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u : V) : V → Finset V :=
  (refineIter G u (Fintype.card V - 1)).predRow

/-- The Shortest Path Matrix (SPM) collecting the refined projection row $B(u)$ for every source
vertex `u : V` (§3.1, Table 5, `paper.md:180-197`). -/
@[expose]
def shortestPathMatrix (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u : V) : V → Finset V :=
  refinedPredRow G u

theorem shortestPathMatrix_eq_refinedPredRow (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u : V) :
    shortestPathMatrix G u = refinedPredRow G u :=
  rfl

/-- A vertex list `l` is reconstructed from predecessor row `B` between `u` and `v` if `l` starts
at `u`, ends at `v`, and every consecutive pair `(x, y)` satisfies `x ∈ B y`
(§3.2, `paper.md:201`). -/
def IsReconstructedPath (B : V → Finset V) (u v : V) (l : List V) : Prop :=
  l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain fun x y ↦ x ∈ B y

theorem isReconstructedPath_iff {B : V → Finset V} {u v : V} {l : List V} :
    IsReconstructedPath B u v l ↔
      l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain fun x y ↦ x ∈ B y :=
  Iff.rfl

/-- A deterministic single-predecessor selector `pred : V → Option V` consistent with row `B`:
maps the source `u` to `none`, maps every vertex with nonempty `B v` to one element of `B v`,
and maps vertices with empty `B v` to `none` (§3.2 & §4, single shortest path sampling). -/
def IsSinglePredSelector (B : V → Finset V) (u : V) (pred : V → Option V) : Prop :=
  pred u = none ∧
    ∀ v : V,
      ((B v).Nonempty → ∃ x, pred v = some x ∧ x ∈ B v) ∧
      (B v = ∅ → pred v = none)

theorem isSinglePredSelector_iff {B : V → Finset V} {u : V} {pred : V → Option V} :
    IsSinglePredSelector B u pred ↔
      pred u = none ∧
        ∀ v : V,
          ((B v).Nonempty → ∃ x, pred v = some x ∧ x ∈ B v) ∧
          (B v = ∅ → pred v = none) :=
  Iff.rfl

/-- Fuel-bounded backward shortest-path sampler following a single-predecessor table `pred`
starting from the target vertex `v` (§3.2, `paper.md:201`). -/
@[expose]
def extractPathAux (pred : V → Option V) : ℕ → V → List V
  | 0, v => [v]
  | fuel + 1, v =>
    match pred v with
    | none => [v]
    | some p => extractPathAux pred fuel p ++ [v]

@[simp]
theorem extractPathAux_zero (pred : V → Option V) (v : V) :
    extractPathAux pred 0 v = [v] :=
  rfl

theorem extractPathAux_succ_none {pred : V → Option V} {fuel : ℕ} {v : V} (h : pred v = none) :
    extractPathAux pred (fuel + 1) v = [v] := by
  simp [extractPathAux, h]

theorem extractPathAux_succ_some {pred : V → Option V} {fuel : ℕ} {v p : V}
    (h : pred v = some p) :
    extractPathAux pred (fuel + 1) v = extractPathAux pred fuel p ++ [v] := by
  simp [extractPathAux, h]

/-- Number of predecessor-lookup steps performed by `extractPathAux` (§4, Stage 2 time $T_2$). -/
@[expose]
def extractPathSteps (pred : V → Option V) : ℕ → V → ℕ
  | 0, _ => 0
  | fuel + 1, v =>
    match pred v with
    | none => 0
    | some p => extractPathSteps pred fuel p + 1

@[simp]
theorem extractPathSteps_zero (pred : V → Option V) (v : V) :
    extractPathSteps pred 0 v = 0 :=
  rfl

theorem extractPathSteps_succ_none {pred : V → Option V} {fuel : ℕ} {v : V} (h : pred v = none) :
    extractPathSteps pred (fuel + 1) v = 0 := by
  simp [extractPathSteps, h]

theorem extractPathSteps_succ_some {pred : V → Option V} {fuel : ℕ} {v p : V}
    (h : pred v = some p) :
    extractPathSteps pred (fuel + 1) v = extractPathSteps pred fuel p + 1 := by
  simp [extractPathSteps, h]

/-- Stage-2 deterministic single shortest-path extraction from `u` to `v` with fuel `|V|`. -/
@[expose]
def extractShortestPath [Fintype V] (pred : V → Option V) (v : V) : List V :=
  extractPathAux pred (Fintype.card V) v

/-- Stage-2 step count for extracting one shortest path from `u` to `v`. -/
@[expose]
def extractShortestPathSteps [Fintype V] (pred : V → Option V) (v : V) : ℕ :=
  extractPathSteps pred (Fintype.card V) v

/-- Every path extracted by `extractPathAux` has length equal to `extractPathSteps + 1`. -/
theorem extractPathAux_length (pred : V → Option V) (fuel : ℕ) (v : V) :
    (extractPathAux pred fuel v).length = extractPathSteps pred fuel v + 1 := by
  induction fuel generalizing v with
  | zero => simp
  | succ fuel ih =>
    cases hp : pred v with
    | none => simp [extractPathAux_succ_none hp, extractPathSteps_succ_none hp]
    | some p => simp [extractPathAux_succ_some hp, extractPathSteps_succ_some hp, ih p]

end RefinedAlgorithm

end Papers.arxiv_2410_18772
