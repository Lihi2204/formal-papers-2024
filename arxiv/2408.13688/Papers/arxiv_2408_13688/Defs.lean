module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Chou, "Finding the Center and
   Centroid of a Graph with Multiple Sources", arXiv:2408.13688,
   https://arxiv.org/abs/2408.13688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.ListInstance
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ENat.Basic

/-!
# Weighted Directed Graphs, Multi-Source Center, and Multi-Source Centroid

This module defines the graph-theoretic carriers and optimization objectives of Matthew Chou,
*"Finding the Center and Centroid of a Graph with Multiple Sources"* (`arXiv:2408.13688`),
Sections 2.1, 4.1, and 4.2.

We build directly on `Cslib.Algorithms.Dijkstra.Instance` and
`Cslib.Algorithms.Dijkstra.ListInstance` from `CslibFrontier` and connect the unweighted
all-source specialization to `SimpleGraph.eccent`, `SimpleGraph.radius`, and `SimpleGraph.center`
from `Mathlib`.

## Main definitions

* `Papers.arxiv_2408_13688.WeightedDigraph`: a finite weighted directed graph on `Fin n` with
  nonnegative integer edge weights (`Option ℕ`).
* `Papers.arxiv_2408_13688.WeightedDigraph.dist`: shortest-path distance in `ℕ∞`, inherited from
  `Cslib.Algorithms.Dijkstra.Instance.dist`.
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceEccent`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceRadius`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceCenter`: the `S`-source eccentricity, radius,
  and center (Eq. (1), `main.tex:173`).
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceDistSum`,
  `Papers.arxiv_2408_13688.WeightedDigraph.minSourceDistSum`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceCentroid`: the `S`-source distance sum,
  minimum distance sum, and centroid (Eq. (2), `main.tex:351`).
* `Papers.arxiv_2408_13688.WeightedDigraph.indexedEccent`,
  `Papers.arxiv_2408_13688.WeightedDigraph.indexedDistSum`: indexed-source counterparts for
  `sources : Fin k → Fin n`.

## Main results

* `Papers.arxiv_2408_13688.WeightedDigraph.dist_symm`: symmetry of shortest-path distance on
  undirected (symmetric) weighted graphs.
* `Papers.arxiv_2408_13688.WeightedDigraph.dist_reverse`: shortest-path distance in the
  reversed digraph equals reversed shortest-path distance.
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceCenter_ofSimpleGraph_univ`: when `S = univ`
  on a unit-weight undirected graph, `sourceCenter` agrees with Mathlib's `SimpleGraph.center`.
* `Papers.arxiv_2408_13688.WeightedDigraph.sourceCenter_nonempty`,
  `Papers.arxiv_2408_13688.WeightedDigraph.sourceCentroid_nonempty`: existence of optimal
  centers and centroids on any nonempty finite graph.
-/

public section

namespace Papers.arxiv_2408_13688

open Cslib.Algorithms.Dijkstra

/-- A finite weighted directed graph on `Fin n` with nonnegative integer edge weights.
An entry `weight u v = some c` represents a directed edge `u → v` of weight `c`, and `none`
represents the absence of an edge. -/
@[ext]
structure WeightedDigraph (n : ℕ) where
  /-- The edge-weight matrix (`some c` for an edge of weight `c`, `none` for no edge). -/
  weight : Fin n → Fin n → Option ℕ

namespace WeightedDigraph

variable {n : ℕ}

/-- Convert a `WeightedDigraph n` with a chosen source `s` into a
`Cslib.Algorithms.Dijkstra.Instance`. -/
@[expose] def toDijkstraInstance (G : WeightedDigraph n) (s : Fin n) : Instance where
  n := n
  weight := G.weight
  source := s

@[simp] theorem toDijkstraInstance_n (G : WeightedDigraph n) (s : Fin n) :
    (G.toDijkstraInstance s).n = n := rfl

@[simp] theorem toDijkstraInstance_weight (G : WeightedDigraph n) (s : Fin n) (u v : Fin n) :
    (G.toDijkstraInstance s).weight u v = G.weight u v := rfl

@[simp] theorem toDijkstraInstance_source (G : WeightedDigraph n) (s : Fin n) :
    (G.toDijkstraInstance s).source = s := rfl

theorem toDijkstraInstance_relax (G : WeightedDigraph n) (s : Fin n)
    (f : Fin n → ℕ∞) (u v : Fin n) :
    (G.toDijkstraInstance s).relax f u v =
      match G.weight u v with
      | none => f v
      | some c => min (f v) (f u + (c : ℕ∞)) := by
  rfl

/-- Build a `WeightedDigraph G.n` from a `Cslib.Algorithms.Dijkstra.ListInstance` by keeping the
lightest edge between every ordered pair of vertices. -/
@[expose] def ofListInstance (G : ListInstance) : WeightedDigraph G.n where
  weight := G.lightest

/-- Build a unit-weight symmetric `WeightedDigraph n` from a `SimpleGraph (Fin n)`. -/
@[expose] def ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    WeightedDigraph n where
  weight u v := if G.Adj u v then some 1 else none

/-- The reversed (transpose) weighted digraph obtained by reversing every directed edge. -/
@[expose] def reverse (G : WeightedDigraph n) : WeightedDigraph n where
  weight u v := G.weight v u

/-- A weighted digraph is symmetric (represents an undirected graph) if every edge `u → v` has the
same weight as `v → u`. -/
def IsSymmetric (G : WeightedDigraph n) : Prop :=
  ∀ u v : Fin n, G.weight u v = G.weight v u

/-- Characterization of `IsSymmetric`. -/
theorem isSymmetric_iff (G : WeightedDigraph n) :
    G.IsSymmetric ↔ ∀ u v : Fin n, G.weight u v = G.weight v u :=
  Iff.rfl

/-- A weighted digraph has strictly positive edge weights (the standing assumption of
`main.tex:167`). -/
def HasPosWeights (G : WeightedDigraph n) : Prop :=
  ∀ u v : Fin n, ∀ c : ℕ, G.weight u v = some c → 0 < c

/-- Characterization of `HasPosWeights`. -/
theorem hasPosWeights_iff (G : WeightedDigraph n) :
    G.HasPosWeights ↔ ∀ u v : Fin n, ∀ c : ℕ, G.weight u v = some c → 0 < c :=
  Iff.rfl

/-- The shortest-path distance from `u` to `v` in `G`, defined via
`Cslib.Algorithms.Dijkstra.Instance.dist`. -/
noncomputable def dist (G : WeightedDigraph n) (u v : Fin n) : ℕ∞ :=
  (G.toDijkstraInstance u).dist u v

/-- The distance of `G.toDijkstraInstance s` is independent of the source `s` and equals
`G.dist`. -/
theorem dist_toDijkstraInstance (G : WeightedDigraph n) (s u v : Fin n) :
    (G.toDijkstraInstance s).dist u v = G.dist u v := by
  rfl

/-- The distance of `ofListInstance G` coincides with `ListInstance.dist`. -/
theorem dist_ofListInstance (G : ListInstance) (u v : Fin G.n) :
    (ofListInstance G).dist u v = G.dist u v := by
  rfl

/-- Every vertex has distance `0` to itself. -/
@[simp]
theorem dist_self (G : WeightedDigraph n) (u : Fin n) : G.dist u u = 0 :=
  (G.toDijkstraInstance u).dist_self u

/-- An edge `u → v` of weight `c` bounds the distance `G.dist s v` via `G.dist s u + c`. -/
theorem dist_le_add_edge (G : WeightedDigraph n) {s u v : Fin n} {c : ℕ}
    (he : G.weight u v = some c) :
    G.dist s v ≤ G.dist s u + c :=
  (G.toDijkstraInstance s).dist_le_edge he

/-- An edge `u → v` of weight `c` bounds `G.dist u v ≤ c`. -/
theorem dist_le_of_weight (G : WeightedDigraph n) {u v : Fin n} {c : ℕ}
    (he : G.weight u v = some c) :
    G.dist u v ≤ c := by
  simpa using G.dist_le_add_edge (s := u) he

/-- Triangle inequality for shortest-path distances in a weighted directed graph. -/
theorem dist_triangle (G : WeightedDigraph n) (u v w : Fin n) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  change (G.toDijkstraInstance u).dist u w ≤
    (G.toDijkstraInstance u).dist u v + (G.toDijkstraInstance u).dist v w
  unfold Instance.dist
  rw [ENat.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun q ↦ ?_
  calc
    ⨅ r : Quiver.Path (V := (G.toDijkstraInstance u).Vertex) u w,
        r.addWeight (G.toDijkstraInstance u).arrowWeight
      ≤ (p.comp q).addWeight (G.toDijkstraInstance u).arrowWeight := iInf_le _ (p.comp q)
    _ = p.addWeight (G.toDijkstraInstance u).arrowWeight +
        q.addWeight (G.toDijkstraInstance u).arrowWeight :=
      Quiver.Path.addWeight_comp (V := (G.toDijkstraInstance u).Vertex) _ p q

private def toFin (G : WeightedDigraph n) (s : Fin n) (x : (G.toDijkstraInstance s).Vertex) :
    Fin n := x

private def ofFin (G : WeightedDigraph n) (s : Fin n) (x : Fin n) :
    (G.toDijkstraInstance s).Vertex := x

/-- Helper: map a quiver path in `G` to the reversed path in `G.reverse` with identical weight. -/
private def reversePath (G : WeightedDigraph n) (s : Fin n) :
    ∀ {u v : (G.toDijkstraInstance s).Vertex},
      Quiver.Path u v →
        Quiver.Path (V := (G.reverse.toDijkstraInstance s).Vertex)
          (ofFin G.reverse s (toFin G s v))
          (ofFin G.reverse s (toFin G s u))
  | _, _, .nil => .nil
  | _, _, .cons p e =>
    let e' : ofFin G.reverse s (toFin G s _) ⟶ ofFin G.reverse s (toFin G s _) := ⟨e.1, e.2⟩
    Quiver.Path.comp (.cons .nil e') (reversePath G s p)

private theorem reversePath_addWeight (G : WeightedDigraph n) (s : Fin n) :
    ∀ {u v : (G.toDijkstraInstance s).Vertex} (p : Quiver.Path u v),
      (reversePath G s p).addWeight (G.reverse.toDijkstraInstance s).arrowWeight =
        p.addWeight (G.toDijkstraInstance s).arrowWeight
  | _, _, .nil => by
    rw [reversePath, Quiver.Path.addWeight_nil (V := (G.reverse.toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_nil (V := (G.toDijkstraInstance s).Vertex)]
  | _, _, .cons p e => by
    have ih := reversePath_addWeight G s p
    rw [reversePath,
      Quiver.Path.addWeight_comp (V := (G.reverse.toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_cons (V := (G.reverse.toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_nil (V := (G.reverse.toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_cons (V := (G.toDijkstraInstance s).Vertex),
      zero_add, ih, add_comm]
    rfl

/-- Shortest-path distance in the reversed digraph equals the reversed shortest-path distance:
`G.reverse.dist u v = G.dist v u`. This bridges `d(s, v)` (outward Dijkstra from `s`) and
`d(v, s)` (inward distance to `s`) on directed graphs. -/
theorem dist_reverse (G : WeightedDigraph n) (u v : Fin n) :
    G.reverse.dist u v = G.dist v u := by
  have hle : ∀ (H : WeightedDigraph n) (a b : Fin n), H.reverse.dist a b ≤ H.dist b a := by
    intro H a b
    change (H.reverse.toDijkstraInstance a).dist a b ≤ (H.toDijkstraInstance a).dist b a
    unfold Instance.dist
    refine le_iInf fun p ↦ ?_
    exact (iInf_le _ (reversePath H a p)).trans_eq (reversePath_addWeight H a p)
  exact le_antisymm (hle G u v) (hle G.reverse v u)

/-- On a symmetric (undirected) weighted graph, shortest-path distance is symmetric. -/
theorem dist_symm {G : WeightedDigraph n} (hG : G.IsSymmetric) (u v : Fin n) :
    G.dist u v = G.dist v u := by
  have hrev : G.reverse = G := WeightedDigraph.ext (funext fun a ↦ funext fun b ↦ hG b a)
  rw [← G.dist_reverse u v, hrev]

/-- Helper connecting `Quiver.Path` on `ofSimpleGraph G` to `SimpleGraph.Walk`. -/
private def walkOfPath (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ {u v : ((ofSimpleGraph G).toDijkstraInstance s).Vertex},
      Quiver.Path u v → G.Walk (toFin (ofSimpleGraph G) s u) (toFin (ofSimpleGraph G) s v)
  | _, _, .nil => .nil
  | _, _, .cons p e =>
    (walkOfPath G s p).concat (by
      have h := e.2
      change (if G.Adj _ _ then some 1 else none) = some e.1 at h
      split_ifs at h with hadj
      exact hadj)

private theorem walkOfPath_length (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin n) :
    ∀ {u v : ((ofSimpleGraph G).toDijkstraInstance s).Vertex} (p : Quiver.Path u v),
      ((walkOfPath G s p).length : ℕ∞) =
        p.addWeight ((ofSimpleGraph G).toDijkstraInstance s).arrowWeight
  | _, _, .nil => by
    rw [walkOfPath, SimpleGraph.Walk.length_nil,
      Quiver.Path.addWeight_nil (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex)]
    rfl
  | _, _, .cons p e => by
    have hc : e.1 = 1 := by
      have h := e.2
      change (if G.Adj _ _ then some 1 else none) = some e.1 at h
      split_ifs at h with hadj
      exact (Option.some.inj h).symm
    have ih := walkOfPath_length G s p
    rw [walkOfPath, SimpleGraph.Walk.length_concat, Nat.cast_add, Nat.cast_one, ih,
      Quiver.Path.addWeight_cons (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex)]
    change _ + (1 : ℕ∞) = _ + (e.1 : ℕ∞)
    rw [hc, Nat.cast_one]

private def pathOfWalk (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin n) :
    ∀ {u v : Fin n}, G.Walk u v →
      Quiver.Path (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex)
        (ofFin (ofSimpleGraph G) s u) (ofFin (ofSimpleGraph G) s v)
  | _, _, .nil => .nil
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ h p =>
    let e : ofFin (ofSimpleGraph G) s u ⟶ ofFin (ofSimpleGraph G) s v :=
      ⟨1, by change (if G.Adj u v then some 1 else none) = some 1; simp [h]⟩
    Quiver.Path.comp (.cons .nil e) (pathOfWalk G s p)

private theorem pathOfWalk_addWeight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin n) :
    ∀ {u v : Fin n} (p : G.Walk u v),
      (pathOfWalk G s p).addWeight ((ofSimpleGraph G).toDijkstraInstance s).arrowWeight =
        (p.length : ℕ∞)
  | _, _, .nil => by
    rw [pathOfWalk,
      Quiver.Path.addWeight_nil (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      SimpleGraph.Walk.length_nil]
    rfl
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ h p => by
    have ih := pathOfWalk_addWeight G s p
    rw [pathOfWalk,
      Quiver.Path.addWeight_comp (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_cons (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      Quiver.Path.addWeight_nil (V := ((ofSimpleGraph G).toDijkstraInstance s).Vertex),
      zero_add, ih, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    rfl

/-- Shortest-path distance in `ofSimpleGraph G` coincides with Mathlib's `SimpleGraph.edist`. -/
theorem dist_ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (ofSimpleGraph G).dist u v = G.edist u v := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    change ((ofSimpleGraph G).toDijkstraInstance u).dist u v ≤ (p.length : ℕ∞)
    unfold Instance.dist
    exact (iInf_le _ (pathOfWalk G u p)).trans_eq (pathOfWalk_addWeight G u p)
  · change G.edist u v ≤ ((ofSimpleGraph G).toDijkstraInstance u).dist u v
    unfold Instance.dist
    refine le_iInf fun p ↦ ?_
    rw [← walkOfPath_length G u p]
    exact G.edist_le (walkOfPath G u p)

/-! ### `S`-Source Eccentricity, Radius, and Center (Section 2.1, Eq. (1)) -/

/-- The `S`-source eccentricity of a vertex `v` in `G`: `max_{s ∈ S} d(s, v)` (with value `0`
when `S` is empty, and `⊤` if some source cannot reach `v`). -/
noncomputable def sourceEccent (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) : ℕ∞ :=
  S.sup fun s ↦ G.dist s v

/-- The distance from any source `s ∈ S` to `v` is at most the `S`-source eccentricity of `v`. -/
theorem dist_le_sourceEccent (G : WeightedDigraph n) {S : Finset (Fin n)} {s : Fin n}
    (hs : s ∈ S) (v : Fin n) :
    G.dist s v ≤ G.sourceEccent S v :=
  Finset.le_sup (f := fun s ↦ G.dist s v) hs

/-- Characterization of upper bounds on `sourceEccent`. -/
theorem sourceEccent_le_iff (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) (d : ℕ∞) :
    G.sourceEccent S v ≤ d ↔ ∀ s ∈ S, G.dist s v ≤ d :=
  Finset.sup_le_iff

/-- For a nonempty source set `S`, the `S`-source eccentricity of `v` is attained at some source
`s ∈ S`. -/
theorem exists_dist_eq_sourceEccent (G : WeightedDigraph n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (v : Fin n) :
    ∃ s ∈ S, G.dist s v = G.sourceEccent S v := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S (fun s ↦ G.dist s v) hS
  refine ⟨s, hs, le_antisymm (G.dist_le_sourceEccent hs v) ?_⟩
  exact (G.sourceEccent_le_iff S v (G.dist s v)).2 hmax

/-- The `S`-source radius of `G`: `min_{v ∈ V} max_{s ∈ S} d(s, v)`. -/
noncomputable def sourceRadius (G : WeightedDigraph n) (S : Finset (Fin n)) : ℕ∞ :=
  ⨅ v : Fin n, G.sourceEccent S v

/-- The `S`-source radius is at most the `S`-source eccentricity of every vertex. -/
theorem sourceRadius_le_sourceEccent (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) :
    G.sourceRadius S ≤ G.sourceEccent S v :=
  iInf_le _ v

/-- A lower bound on every vertex's `S`-source eccentricity bounds `sourceRadius`. -/
theorem le_sourceRadius_iff (G : WeightedDigraph n) (S : Finset (Fin n)) (d : ℕ∞) :
    d ≤ G.sourceRadius S ↔ ∀ v : Fin n, d ≤ G.sourceEccent S v :=
  le_iInf_iff

/-- The set of `S`-source centers of `G`: vertices minimizing `sourceEccent S` (Eq. (1),
`main.tex:173`). -/
def sourceCenter (G : WeightedDigraph n) (S : Finset (Fin n)) : Set (Fin n) :=
  {v | G.sourceEccent S v = G.sourceRadius S}

/-- Membership in `sourceCenter` means having eccentricity equal to `sourceRadius`. -/
theorem mem_sourceCenter_iff (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ G.sourceCenter S ↔ G.sourceEccent S v = G.sourceRadius S :=
  Iff.rfl

/-- Equivalent `argmin` characterization of `sourceCenter` matching Eq. (1) (`main.tex:173`). -/
theorem mem_sourceCenter_iff_forall_le (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ G.sourceCenter S ↔ ∀ u : Fin n, G.sourceEccent S v ≤ G.sourceEccent S u := by
  constructor
  · intro hv u
    rw [hv]
    exact G.sourceRadius_le_sourceEccent S u
  · intro hmin
    exact le_antisymm (le_iInf hmin) (G.sourceRadius_le_sourceEccent S v)

/-- Every nonempty finite weighted graph has at least one `S`-source center. -/
theorem sourceCenter_nonempty (G : WeightedDigraph n) [NeZero n] (S : Finset (Fin n)) :
    (G.sourceCenter S).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  exact ENat.exists_eq_iInf (G.sourceEccent S)

/-- When `S = Finset.univ` on a unit-weight simple graph, `sourceEccent` agrees with Mathlib's
`SimpleGraph.eccent`. -/
theorem sourceEccent_ofSimpleGraph_univ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    (ofSimpleGraph G).sourceEccent Finset.univ v = G.eccent v := by
  rw [sourceEccent, SimpleGraph.eccent]
  apply le_antisymm
  · refine Finset.sup_le fun s _ ↦ ?_
    rw [dist_ofSimpleGraph, G.edist_comm]
    exact le_iSup (fun w ↦ G.edist v w) s
  · refine iSup_le fun s ↦ ?_
    rw [G.edist_comm, ← dist_ofSimpleGraph]
    exact Finset.le_sup (f := fun s ↦ (ofSimpleGraph G).dist s v) (Finset.mem_univ s)

/-- When `S = Finset.univ` on a unit-weight simple graph, `sourceRadius` agrees with Mathlib's
`SimpleGraph.radius`. -/
theorem sourceRadius_ofSimpleGraph_univ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ofSimpleGraph G).sourceRadius Finset.univ = G.radius := by
  simp only [sourceRadius, SimpleGraph.radius, sourceEccent_ofSimpleGraph_univ]

/-- When `S = Finset.univ` on a unit-weight simple graph, `sourceCenter` agrees with Mathlib's
Jordan center `SimpleGraph.center` (`main.tex:115, 132, 162`). -/
theorem sourceCenter_ofSimpleGraph_univ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ofSimpleGraph G).sourceCenter Finset.univ = G.center := by
  ext v
  simp only [mem_sourceCenter_iff, SimpleGraph.mem_center_iff, sourceEccent_ofSimpleGraph_univ,
    sourceRadius_ofSimpleGraph_univ]

/-! ### `S`-Source Distance Sum and Centroid (Section 2.1, Eq. (2)) -/

/-- The sum of shortest-path distances from all sources in `S` to vertex `v`:
`∑_{s ∈ S} d(s, v)`. -/
noncomputable def sourceDistSum (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) : ℕ∞ :=
  ∑ s ∈ S, G.dist s v

/-- The minimum `S`-source distance sum over all vertices of `G`. -/
noncomputable def minSourceDistSum (G : WeightedDigraph n) (S : Finset (Fin n)) : ℕ∞ :=
  ⨅ v : Fin n, G.sourceDistSum S v

/-- `minSourceDistSum` is at most the `S`-source distance sum of every vertex. -/
theorem minSourceDistSum_le_sourceDistSum (G : WeightedDigraph n) (S : Finset (Fin n))
    (v : Fin n) :
    G.minSourceDistSum S ≤ G.sourceDistSum S v :=
  iInf_le _ v

/-- A lower bound on every vertex's `S`-source distance sum bounds `minSourceDistSum`. -/
theorem le_minSourceDistSum_iff (G : WeightedDigraph n) (S : Finset (Fin n)) (d : ℕ∞) :
    d ≤ G.minSourceDistSum S ↔ ∀ v : Fin n, d ≤ G.sourceDistSum S v :=
  le_iInf_iff

/-- The set of `S`-source centroids of `G`: vertices minimizing `sourceDistSum S` (Eq. (2),
`main.tex:351`). -/
def sourceCentroid (G : WeightedDigraph n) (S : Finset (Fin n)) : Set (Fin n) :=
  {v | G.sourceDistSum S v = G.minSourceDistSum S}

/-- Membership in `sourceCentroid` means having distance sum equal to `minSourceDistSum`. -/
theorem mem_sourceCentroid_iff (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ G.sourceCentroid S ↔ G.sourceDistSum S v = G.minSourceDistSum S :=
  Iff.rfl

/-- Equivalent `argmin` characterization of `sourceCentroid` matching Eq. (2) (`main.tex:351`). -/
theorem mem_sourceCentroid_iff_forall_le (G : WeightedDigraph n) (S : Finset (Fin n))
    (v : Fin n) :
    v ∈ G.sourceCentroid S ↔ ∀ u : Fin n, G.sourceDistSum S v ≤ G.sourceDistSum S u := by
  constructor
  · intro hv u
    rw [hv]
    exact G.minSourceDistSum_le_sourceDistSum S u
  · intro hmin
    exact le_antisymm (le_iInf hmin) (G.minSourceDistSum_le_sourceDistSum S v)

/-- Every nonempty finite weighted graph has at least one `S`-source centroid. -/
theorem sourceCentroid_nonempty (G : WeightedDigraph n) [NeZero n] (S : Finset (Fin n)) :
    (G.sourceCentroid S).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  exact ENat.exists_eq_iInf (G.sourceDistSum S)

/-- Every source's distance to `v` is at most the sum of distances to `v`. -/
theorem dist_le_sourceDistSum (G : WeightedDigraph n) {S : Finset (Fin n)} {s : Fin n}
    (hs : s ∈ S) (v : Fin n) :
    G.dist s v ≤ G.sourceDistSum S v :=
  Finset.single_le_sum (f := fun s ↦ G.dist s v) (fun _ _ ↦ zero_le) hs

/-- The `S`-source eccentricity never exceeds the `S`-source distance sum. -/
theorem sourceEccent_le_sourceDistSum (G : WeightedDigraph n) (S : Finset (Fin n)) (v : Fin n) :
    G.sourceEccent S v ≤ G.sourceDistSum S v :=
  (G.sourceEccent_le_iff S v _).2 fun _ hs ↦ G.dist_le_sourceDistSum hs v

/-- The `S`-source distance sum is at most `|S|` times the `S`-source eccentricity. -/
theorem sourceDistSum_le_card_mul_sourceEccent (G : WeightedDigraph n) (S : Finset (Fin n))
    (v : Fin n) :
    G.sourceDistSum S v ≤ S.card * G.sourceEccent S v := by
  calc
    G.sourceDistSum S v = ∑ s ∈ S, G.dist s v := rfl
    _ ≤ ∑ _s ∈ S, G.sourceEccent S v :=
      Finset.sum_le_sum fun s hs ↦ G.dist_le_sourceEccent hs v
    _ = S.card * G.sourceEccent S v := by simp

/-! ### Indexed-Source Formulations -/

/-- The indexed `S`-source eccentricity of `v` for a family `sources : Fin k → Fin n`. -/
noncomputable def indexedEccent {k : ℕ} (G : WeightedDigraph n) (sources : Fin k → Fin n)
    (v : Fin n) : ℕ∞ :=
  Finset.univ.sup fun i ↦ G.dist (sources i) v

/-- Distance from any indexed source `sources i` to `v` is at most `indexedEccent`. -/
theorem dist_le_indexedEccent {k : ℕ} (G : WeightedDigraph n) (sources : Fin k → Fin n)
    (i : Fin k) (v : Fin n) :
    G.dist (sources i) v ≤ G.indexedEccent sources v :=
  Finset.le_sup (f := fun j ↦ G.dist (sources j) v) (Finset.mem_univ i)

/-- Characterization of upper bounds on `indexedEccent`. -/
theorem indexedEccent_le_iff {k : ℕ} (G : WeightedDigraph n) (sources : Fin k → Fin n)
    (v : Fin n) (d : ℕ∞) :
    G.indexedEccent sources v ≤ d ↔ ∀ i : Fin k, G.dist (sources i) v ≤ d := by
  simp [indexedEccent]

/-- Equality between a finite supremum and `indexedEccent` when `f i = G.dist (sources i) v`. -/
theorem sup_eq_indexedEccent {k : ℕ} (G : WeightedDigraph n) (sources : Fin k → Fin n)
    {v : Fin n} {f : Fin k → ℕ∞} (hf : ∀ i : Fin k, f i = G.dist (sources i) v) :
    Finset.univ.sup f = G.indexedEccent sources v :=
  Finset.sup_congr rfl fun i _ ↦ hf i

/-- Indexed eccentricity equals `sourceEccent` on the image finset `Finset.univ.image sources`. -/
theorem indexedEccent_eq_sourceEccent {k : ℕ} (G : WeightedDigraph n) (sources : Fin k → Fin n)
    (v : Fin n) :
    G.indexedEccent sources v = G.sourceEccent (Finset.univ.image sources) v := by
  simp only [indexedEccent, sourceEccent, Finset.sup_image]
  rfl

/-- The indexed `S`-source distance sum of `v` for a family `sources : Fin k → Fin n`. -/
noncomputable def indexedDistSum {k : ℕ} (G : WeightedDigraph n) (sources : Fin k → Fin n)
    (v : Fin n) : ℕ∞ :=
  ∑ i : Fin k, G.dist (sources i) v

/-- Equality between a finite sum and `indexedDistSum` when `f i = G.dist (sources i) v`. -/
theorem sum_eq_indexedDistSum {k : ℕ} (G : WeightedDigraph n) (sources : Fin k → Fin n)
    {v : Fin n} {f : Fin k → ℕ∞} (hf : ∀ i : Fin k, f i = G.dist (sources i) v) :
    (∑ i : Fin k, f i) = G.indexedDistSum sources v :=
  Finset.sum_congr rfl fun i _ ↦ hf i

/-- For distinct sources (`Function.Injective sources`), the indexed distance sum equals
`sourceDistSum` on `Finset.univ.image sources`. -/
theorem indexedDistSum_eq_sourceDistSum {k : ℕ} (G : WeightedDigraph n) {sources : Fin k → Fin n}
    (hinj : Function.Injective sources) (v : Fin n) :
    G.indexedDistSum sources v = G.sourceDistSum (Finset.univ.image sources) v := by
  rw [sourceDistSum, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  rfl

end WeightedDigraph

end Papers.arxiv_2408_13688
