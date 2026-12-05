module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TemporalReachability
public import Mathlib.Data.List.Sublists
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Fintype.Card

/-!
# Preliminaries, Encoded Problems, and Polynomial-Time Reachability (`arXiv:2406.19514`, §2)

Under standard Lean axioms, this module formalizes Section 2 of Arnaud Casteigts, Nils Morawietz,
and Petra Wolf, *"Distance to Transitivity: New Parameters for Taming Reachability in Temporal
Graphs"* (`arXiv:2406.19514`), together with the concrete multi-tape Turing-machine encodings and
polynomial-time reachability-digraph construction shared across Sections 3–5:

1. **Section 2 structural observations and lemmas**:
   * `trans_closed_delete` (Observation 1): deleting a vertex from a transitive digraph preserves
     transitivity.
   * `tvd_le_two_mul_tae` (Section 2 inequality
     $\delta_{\mathrm{vd}} \le 2 \cdot \delta_{\mathrm{am}}$):
     vertex-deletion distance to transitivity is at most twice arc-modification distance.
   * `openTCC_iff_isBidirectionalClique` and `dir_openTCC_iff_isBidirectionalClique`
     (Lemma 2): open temporal connected components coincide with bidirectional cliques in the
     reachability digraph $G_R$.
   * `isBidirectionalClique_iff_mutuallyReachable` (Lemma 3): on a transitive digraph,
     bidirectional cliques coincide with mutually reachable sets.
   * `isSCC_iff_maximal_isBidirectionalClique` (Corollary 4): on a transitive digraph, strongly
     connected components coincide with maximal bidirectional cliques.
   * Semantic characterization bridges `timeRel_iff_ite`, `undir_reaches_iff`,
     `undir_reachabilityDigraph_eq`, `undir_isOpenTCC_iff`, and `undir_isClosedTCC_iff`.
2. **Encoded temporal graphs, parameters, and decision problems**:
   * `TemporalGraphData`, `encTemporalGraphData`, `TCCInstance`, `encTCCInstance`.
   * Canonical interpretations `toTemporalGraph` (`PaperLib.TemporalGraph`) and
     `toDirTemporalGraph` (`PaperLib.DirectedTemporalGraph`), underlying static graph
     `underlyingGraphObj` (`Cslib.Complexity.Graph`) with vertex cover number `vc`, and distance
     parameters `tvd`, `dirTvd`, `tae`, `dirTae`, `taa`, `dirTaa`.
   * The four `Open-TCC` languages (`OpenTCC true`, `OpenTCC false`, `DirOpenTCC true`,
     `DirOpenTCC false`) and four `Closed-TCC` languages (`ClosedTCC true`, `ClosedTCC false`,
     `DirClosedTCC true`, `DirClosedTCC false`).
3. **Polynomial-time reachability digraph construction**:
   * `dirReachList`, `dirReachBool`, `reachList`, `reachBool`, certified computable in polynomial
     time (`ComputableInPolyTime`) on native multi-tape Turing machines and proved equivalent to
     semantic temporal reachability on `toDirTemporalGraph` and `toTemporalGraph`.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Section 2: Basic Observations on Transitive Digraphs and Open TCCs -/

/-- **Observation (`\label{lem:trans-closed-delete}`, `Main-Transitivity.tex:397`)**:
if `G` is a transitive directed graph, then for every `v : V`, `G[V \ {v}]` is transitive. -/
theorem trans_closed_delete {V : Type*} {G : Digraph V} (hG : Digraph.IsTransitive G) (v : V) :
    Digraph.IsTransitive (Digraph.deleteVerts G {v}) :=
  hG.deleteSingleton v

/-- **Distance inequality (`Main-Transitivity.tex:423`)**: on any finite digraph `G`,
`δ_vd(G) ≤ 2 · δ_am(G)`. -/
theorem tvd_le_two_mul_tae {V : Type*} [Finite V] (G : Digraph V) :
    Digraph.transitivityVertexDeletionDist G ≤ 2 * Digraph.transitivityArcModDist G :=
  Digraph.transitivityVertexDeletionDist_le_two_mul_arcModDist G

/-- **Lemma (`\label{lem:tcc-are-cliques}`, undirected, `Main-Transitivity.tex:429`)**:
in an undirected temporal graph `𝒢`, a vertex set `S` is an open TCC if and only if `S` is a
bidirectional clique in the reachability digraph `G_R`. -/
theorem openTCC_iff_isBidirectionalClique {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool)
    (S : Set V) :
    𝒢.IsOpenTCC strict S ↔ Digraph.IsBidirectionalClique (𝒢.reachabilityDigraph strict) S :=
  𝒢.isOpenTCC_iff_isBidirectionalClique strict S

/-- **Lemma (`\label{lem:tcc-are-cliques}`, directed, `Main-Transitivity.tex:429`)**:
in a directed temporal graph `𝒢`, a vertex set `S` is an open TCC if and only if `S` is a
bidirectional clique in the reachability digraph `G_R`. -/
theorem dir_openTCC_iff_isBidirectionalClique {V : Type*} (𝒢 : DirectedTemporalGraph V)
    (strict : Bool) (S : Set V) :
    𝒢.IsOpenTCC strict S ↔ Digraph.IsBidirectionalClique (𝒢.reachabilityDigraph strict) S :=
  𝒢.isOpenTCC_iff_isBidirectionalClique strict S

/-- **Lemma (`\label{lem:scc-are-cliques-old}`, `Main-Transitivity.tex:440`)**:
in a transitive directed graph `G`, a vertex set `S` is a bidirectional clique if and only if every
pair of vertices in `S` can reach each other. -/
theorem isBidirectionalClique_iff_mutuallyReachable {V : Type*} {G : Digraph V}
    (hG : Digraph.IsTransitive G) (S : Set V) :
    Digraph.IsBidirectionalClique G S ↔ Digraph.IsMutuallyReachable G S :=
  Digraph.isBidirectionalClique_iff_isMutuallyReachable hG S

/-- **Corollary (`\label{lem:scc-are-cliques}`, `Main-Transitivity.tex:454`)**:
in a transitive directed graph `G`, every strongly connected component is an inclusion-maximal
bidirectional clique and vice versa. -/
theorem isSCC_iff_maximal_isBidirectionalClique {V : Type*} {G : Digraph V}
    (hG : Digraph.IsTransitive G) (S : Set V) :
    Digraph.IsSCC G S ↔ Maximal (Digraph.IsBidirectionalClique G) S :=
  Digraph.isSCC_iff_maximal_isBidirectionalClique hG S

/-! ### Semantic Characterization Lemmas for Temporal Reachability -/

@[simp]
theorem timeRel_true {L : ℕ} (t₁ t₂ : Fin L) :
    DirectedTemporalGraph.TimeRel true t₁ t₂ ↔ t₁ < t₂ :=
  Iff.rfl

@[simp]
theorem timeRel_false {L : ℕ} (t₁ t₂ : Fin L) :
    DirectedTemporalGraph.TimeRel false t₁ t₂ ↔ t₁ ≤ t₂ :=
  Iff.rfl

theorem timeRel_iff_ite {L : ℕ} (strict : Bool) (t₁ t₂ : Fin L) :
    DirectedTemporalGraph.TimeRel strict t₁ t₂ ↔ (if strict then t₁ < t₂ else t₁ ≤ t₂) :=
  Iff.rfl

theorem undir_reaches_iff {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool) (u v : V) :
    𝒢.Reaches strict u v ↔ 𝒢.toDirected.Reaches strict u v :=
  Iff.rfl

theorem undir_reachabilityDigraph_eq {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool) :
    𝒢.reachabilityDigraph strict = 𝒢.toDirected.reachabilityDigraph strict :=
  rfl

theorem undir_isOpenTCC_iff {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool) (C : Set V) :
    𝒢.IsOpenTCC strict C ↔ 𝒢.toDirected.IsOpenTCC strict C :=
  Iff.rfl

theorem undir_isClosedTCC_iff {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool) (C : Set V) :
    𝒢.IsClosedTCC strict C ↔ 𝒢.toDirected.IsClosedTCC strict C :=
  Iff.rfl

/-! ### Encoded Temporal Graphs, Parameters, and TCC Decision Problems -/

/-- Encoded temporal graph over natural-number vertex labels: a list `vertices` of declared vertices
and a sequence `snapshots` of edge/arc lists, one per discrete time step. -/
@[ext]
structure TemporalGraphData where
  /-- Declared vertices of the temporal graph. -/
  vertices : List ℕ
  /-- Sequence of snapshot edge/arc lists `E_0, ..., E_{L-1}`. -/
  snapshots : List (List (ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `TemporalGraphData` as framed lists of binary vertex labels and snapshot
edge/arc pairs. -/
enc_structure encTemporalGraphData : TemporalGraphData where
  vertices : (encList encNat),
  snapshots : (encList (encList (encPair encNat encNat)))

/-- Encoded instance `(tgraph, k)` of `Open-TCC` or `Closed-TCC`. -/
@[ext]
structure TCCInstance where
  /-- Input temporal graph. -/
  tgraph : TemporalGraphData
  /-- Target component size `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `TCCInstance`. -/
enc_structure encTCCInstance : TCCInstance where
  tgraph : encTemporalGraphData,
  k : encNat

namespace TemporalGraphData

/-- Declared vertices without repetitions, in order of first occurrence. -/
@[expose] def distinctVerts (𝒢 : TemporalGraphData) : List ℕ :=
  Graph.distinctVertices ⟨𝒢.vertices, []⟩

theorem mem_distinctVerts {𝒢 : TemporalGraphData} {v : ℕ} :
    v ∈ 𝒢.distinctVerts ↔ v ∈ 𝒢.vertices :=
  Graph.mem_distinctVertices

theorem nodup_distinctVerts (𝒢 : TemporalGraphData) : 𝒢.distinctVerts.Nodup :=
  Graph.nodup_distinctVertices _

theorem length_distinctVerts (𝒢 : TemporalGraphData) :
    𝒢.distinctVerts.length = 𝒢.vertices.toFinset.card :=
  Graph.length_distinctVertices _

theorem length_distinctVerts_le_enc (𝒢 : TemporalGraphData) :
    𝒢.distinctVerts.length ≤ (encTemporalGraphData 𝒢).length := by
  rw [length_distinctVerts]
  calc 𝒢.vertices.toFinset.card
      ≤ 𝒢.vertices.length := 𝒢.vertices.toFinset_card_le
    _ ≤ (encList encNat 𝒢.vertices).length := length_le_length_encList encNat 𝒢.vertices
    _ ≤ (encTemporalGraphData 𝒢).length := encTemporalGraphData_vertices_length_le 𝒢

@[scoped fun_prop]
theorem computableInPolyTime_distinctVerts :
    ComputableInPolyTime distinctVerts encTemporalGraphData (encList encNat) := by
  unfold distinctVerts
  exact Graph.computableInPolyTime_distinctVertices.comp
    (encGraph_mk_polyTime (by fun_prop) (const []))

/-- Canonical undirected `PaperLib.TemporalGraph` on `{v // v ∈ 𝒢.vertices}`. -/
@[expose] def toTemporalGraph (𝒢 : TemporalGraphData) : TemporalGraph {v // v ∈ 𝒢.vertices} where
  lifetime := 𝒢.snapshots.length
  snapshot t := (Graph.mk 𝒢.vertices (𝒢.snapshots[t.1]'t.2)).induced

@[simp]
theorem toTemporalGraph_lifetime (𝒢 : TemporalGraphData) :
    𝒢.toTemporalGraph.lifetime = 𝒢.snapshots.length := by
  rfl

@[simp]
theorem toTemporalGraph_snapshot_adj (𝒢 : TemporalGraphData) (t : Fin 𝒢.snapshots.length)
    (u v : {v // v ∈ 𝒢.vertices}) :
    (𝒢.toTemporalGraph.snapshot t).Adj u v ↔
      u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ 𝒢.snapshots[t.1] ∨ (v.1, u.1) ∈ 𝒢.snapshots[t.1]) := by
  change (Graph.mk 𝒢.vertices (𝒢.snapshots[t.1]'t.2)).toSimpleGraph.Adj u.1 v.1 ↔ _
  rw [Graph.toSimpleGraph_adj]

/-- Canonical directed `PaperLib.DirectedTemporalGraph` on `{v // v ∈ 𝒢.vertices}` (irreflexive
simple snapshot digraphs). -/
@[expose] def toDirTemporalGraph (𝒢 : TemporalGraphData) :
    DirectedTemporalGraph {v // v ∈ 𝒢.vertices} where
  lifetime := 𝒢.snapshots.length
  snapshot t := ⟨fun u v ↦ u.1 ≠ v.1 ∧ (u.1, v.1) ∈ 𝒢.snapshots[t.1]'t.2⟩

@[simp]
theorem toDirTemporalGraph_lifetime (𝒢 : TemporalGraphData) :
    𝒢.toDirTemporalGraph.lifetime = 𝒢.snapshots.length := by
  rfl

@[simp]
theorem toDirTemporalGraph_snapshot_adj (𝒢 : TemporalGraphData) (t : Fin 𝒢.snapshots.length)
    (u v : {v // v ∈ 𝒢.vertices}) :
    (𝒢.toDirTemporalGraph.snapshot t).Adj u v ↔ u.1 ≠ v.1 ∧ (u.1, v.1) ∈ 𝒢.snapshots[t.1] := by
  rfl

/-- Symmetrizing each snapshot edge list embeds undirected `TemporalGraphData` into directed
`TemporalGraphData` with identical temporal paths and reachability digraph. -/
@[expose] def symmetrizeSnapshots (𝒢 : TemporalGraphData) : TemporalGraphData where
  vertices := 𝒢.vertices
  snapshots := 𝒢.snapshots.map fun es ↦ es ++ es.map fun e ↦ (e.2, e.1)

@[simp]
theorem symmetrizeSnapshots_vertices (𝒢 : TemporalGraphData) :
    𝒢.symmetrizeSnapshots.vertices = 𝒢.vertices := by
  rfl

@[simp]
theorem symmetrizeSnapshots_snapshots (𝒢 : TemporalGraphData) :
    𝒢.symmetrizeSnapshots.snapshots =
      𝒢.snapshots.map fun es ↦ es ++ es.map fun e ↦ (e.2, e.1) := by
  rfl

theorem computableInPolyTime_symmetrizeSnapshots :
    ComputableInPolyTime symmetrizeSnapshots encTemporalGraphData encTemporalGraphData := by
  unfold symmetrizeSnapshots
  exact encTemporalGraphData_mk_polyTime (by fun_prop) (by fun_prop)

@[scoped fun_prop]
theorem computableInPolyTime_symmetrizeSnapshots_comp {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → TemporalGraphData} (hg : ComputableInPolyTime g encIn encTemporalGraphData) :
    ComputableInPolyTime (fun c ↦ (g c).symmetrizeSnapshots) encIn encTemporalGraphData :=
  computableInPolyTime_symmetrizeSnapshots.comp hg

private theorem heq_fin_fun {L₁ L₂ : ℕ} {α : Type*} {f : Fin L₁ → α} {g : Fin L₂ → α}
    (hL : L₁ = L₂) (h : ∀ (i : ℕ) (h₁ : i < L₁) (h₂ : i < L₂), f ⟨i, h₁⟩ = g ⟨i, h₂⟩) :
    HEq f g := by
  subst hL
  exact heq_of_eq (funext fun ⟨i, hi⟩ ↦ h i hi hi)

/-- The directed interpretation of `𝒢.symmetrizeSnapshots` equals `𝒢.toTemporalGraph.toDirected`. -/
theorem toDirTemporalGraph_symmetrizeSnapshots (𝒢 : TemporalGraphData) :
    𝒢.symmetrizeSnapshots.toDirTemporalGraph = 𝒢.toTemporalGraph.toDirected := by
  refine DirectedTemporalGraph.ext (List.length_map _)
    (heq_fin_fun (List.length_map _) fun i h₁ h₂ ↦ ?_)
  dsimp only [symmetrizeSnapshots, toDirTemporalGraph] at h₁ ⊢
  ext u v
  change (u.1 ≠ v.1 ∧
    (u.1, v.1) ∈ (𝒢.snapshots.map fun es ↦ es ++ es.map fun e ↦ (e.2, e.1))[i]'h₁) ↔
    (𝒢.toTemporalGraph.snapshot ⟨i, h₂⟩).Adj u v
  dsimp only [toTemporalGraph]
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  simp only [List.getElem_map, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, huv | ⟨a, b, hab, rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl huv⟩
    · exact ⟨hne, Or.inr hab⟩
  · rintro ⟨hne, huv | hvu⟩
    · exact ⟨hne, Or.inl huv⟩
    · exact ⟨hne, Or.inr ⟨v.1, u.1, hvu, rfl, rfl⟩⟩

/-- Underlying static `Cslib.Complexity.Graph` of `𝒢` (union of all snapshot edge lists). -/
@[expose] def underlyingGraphObj (𝒢 : TemporalGraphData) : Graph where
  vertices := 𝒢.vertices
  edges := 𝒢.snapshots.flatten

@[simp]
theorem underlyingGraphObj_vertices (𝒢 : TemporalGraphData) :
    𝒢.underlyingGraphObj.vertices = 𝒢.vertices := by
  rfl

@[simp]
theorem underlyingGraphObj_edges (𝒢 : TemporalGraphData) :
    𝒢.underlyingGraphObj.edges = 𝒢.snapshots.flatten := by
  rfl

/-- `𝒢.underlyingGraphObj.induced` agrees with `𝒢.toTemporalGraph.underlyingGraph`. -/
theorem underlyingGraphObj_induced_eq (𝒢 : TemporalGraphData) :
    𝒢.underlyingGraphObj.induced = 𝒢.toTemporalGraph.underlyingGraph := by
  dsimp only [underlyingGraphObj]
  ext u v
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, TemporalGraph.underlyingGraph_adj]
  dsimp only
  simp only [List.mem_flatten, Fin.exists_iff]
  constructor
  · rintro ⟨hne, ⟨es, hes, huv⟩ | ⟨es, hes, hvu⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hes
      exact ⟨i, hi, hne, Or.inl huv⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hes
      exact ⟨i, hi, hne, Or.inr hvu⟩
  · rintro ⟨i, hi, hne, huv | hvu⟩
    · exact ⟨hne, Or.inl ⟨𝒢.snapshots[i], List.getElem_mem hi, huv⟩⟩
    · exact ⟨hne, Or.inr ⟨𝒢.snapshots[i], List.getElem_mem hi, hvu⟩⟩

/-- Vertex cover number `vc` of the underlying graph of `𝒢`. -/
@[expose] noncomputable def vc (𝒢 : TemporalGraphData) : ℕ :=
  𝒢.underlyingGraphObj.vertexCoverNum

/-- Vertex-deletion distance to transitivity `δ_vd` of undirected `𝒢`. -/
@[expose] noncomputable def tvd (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  Digraph.transitivityVertexDeletionDist (𝒢.toTemporalGraph.reachabilityDigraph strict)

/-- Vertex-deletion distance to transitivity `δ_vd` of directed `𝒢`. -/
@[expose] noncomputable def dirTvd (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  Digraph.transitivityVertexDeletionDist (𝒢.toDirTemporalGraph.reachabilityDigraph strict)

/-- Arc-modification distance to transitivity `δ_am` of undirected `𝒢`. -/
@[expose] noncomputable def tae (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  Digraph.transitivityArcModDist (𝒢.toTemporalGraph.reachabilityDigraph strict)

/-- Arc-modification distance to transitivity `δ_am` of directed `𝒢`. -/
@[expose] noncomputable def dirTae (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  Digraph.transitivityArcModDist (𝒢.toDirTemporalGraph.reachabilityDigraph strict)

/-- Arc-addition distance to transitivity `δ_aa` of undirected `𝒢`. -/
@[expose] noncomputable def taa (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  Digraph.transitivityArcAddDist (𝒢.toTemporalGraph.reachabilityDigraph strict)

/-- Arc-addition distance to transitivity `δ_aa` of directed `𝒢`. -/
@[expose] noncomputable def dirTaa (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  Digraph.transitivityArcAddDist (𝒢.toDirTemporalGraph.reachabilityDigraph strict)

theorem tvd_eq (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.tvd strict =
      Digraph.transitivityVertexDeletionDist (𝒢.toTemporalGraph.reachabilityDigraph strict) :=
  rfl

theorem dirTvd_eq (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.dirTvd strict =
      Digraph.transitivityVertexDeletionDist (𝒢.toDirTemporalGraph.reachabilityDigraph strict) :=
  rfl

theorem tae_eq (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.tae strict =
      Digraph.transitivityArcModDist (𝒢.toTemporalGraph.reachabilityDigraph strict) :=
  rfl

theorem dirTae_eq (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.dirTae strict =
      Digraph.transitivityArcModDist (𝒢.toDirTemporalGraph.reachabilityDigraph strict) :=
  rfl

theorem tvd_eq_dirTvd_symmetrizeSnapshots (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.tvd strict = 𝒢.symmetrizeSnapshots.dirTvd strict := by
  unfold tvd dirTvd
  rw [undir_reachabilityDigraph_eq, toDirTemporalGraph_symmetrizeSnapshots]
  rfl

theorem tae_eq_dirTae_symmetrizeSnapshots (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.tae strict = 𝒢.symmetrizeSnapshots.dirTae strict := by
  unfold tae dirTae
  rw [undir_reachabilityDigraph_eq, toDirTemporalGraph_symmetrizeSnapshots]
  rfl

theorem taa_eq_dirTaa_symmetrizeSnapshots (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.taa strict = 𝒢.symmetrizeSnapshots.dirTaa strict := by
  unfold taa dirTaa
  rw [undir_reachabilityDigraph_eq, toDirTemporalGraph_symmetrizeSnapshots]
  rfl

end TemporalGraphData

/-- **Undirected `Open-TCC` (`strict = true` or `strict = false`, `Main-Transitivity.tex:404`)**:
does `I.tgraph` admit an open temporal connected component of cardinality at least `I.k`? -/
@[expose] def OpenTCC (strict : Bool) : Set TCCInstance :=
  {I | ∃ C : Finset {v // v ∈ I.tgraph.vertices},
    I.k ≤ C.card ∧
      I.tgraph.toTemporalGraph.IsOpenTCC strict (C : Set {v // v ∈ I.tgraph.vertices})}

/-- **Directed `Open-TCC` (`strict = true` or `strict = false`, `Main-Transitivity.tex:407`)**:
does `I.tgraph` admit an open temporal connected component of cardinality at least `I.k`? -/
@[expose] def DirOpenTCC (strict : Bool) : Set TCCInstance :=
  {I | ∃ C : Finset {v // v ∈ I.tgraph.vertices},
    I.k ≤ C.card ∧
      I.tgraph.toDirTemporalGraph.IsOpenTCC strict (C : Set {v // v ∈ I.tgraph.vertices})}

/-- **Undirected `Closed-TCC` (`strict = true` or `strict = false`, `Main-Transitivity.tex:408`)**:
does `I.tgraph` admit a closed temporal connected component of cardinality at least `I.k`? -/
@[expose] def ClosedTCC (strict : Bool) : Set TCCInstance :=
  {I | ∃ C : Finset {v // v ∈ I.tgraph.vertices},
    I.k ≤ C.card ∧
      I.tgraph.toTemporalGraph.IsClosedTCC strict (C : Set {v // v ∈ I.tgraph.vertices})}

/-- **Directed `Closed-TCC` (`strict = true` or `strict = false`, `Main-Transitivity.tex:408`)**:
does `I.tgraph` admit a closed temporal connected component of cardinality at least `I.k`? -/
@[expose] def DirClosedTCC (strict : Bool) : Set TCCInstance :=
  {I | ∃ C : Finset {v // v ∈ I.tgraph.vertices},
    I.k ≤ C.card ∧
      I.tgraph.toDirTemporalGraph.IsClosedTCC strict (C : Set {v // v ∈ I.tgraph.vertices})}

theorem mem_OpenTCC_iff {strict : Bool} {I : TCCInstance} :
    I ∈ OpenTCC strict ↔
      ∃ C : Finset {v // v ∈ I.tgraph.vertices},
        I.k ≤ C.card ∧
          I.tgraph.toTemporalGraph.IsOpenTCC strict (C : Set {v // v ∈ I.tgraph.vertices}) :=
  Iff.rfl

theorem mem_DirOpenTCC_iff {strict : Bool} {I : TCCInstance} :
    I ∈ DirOpenTCC strict ↔
      ∃ C : Finset {v // v ∈ I.tgraph.vertices},
        I.k ≤ C.card ∧
          I.tgraph.toDirTemporalGraph.IsOpenTCC strict (C : Set {v // v ∈ I.tgraph.vertices}) :=
  Iff.rfl

theorem mem_ClosedTCC_iff {strict : Bool} {I : TCCInstance} :
    I ∈ ClosedTCC strict ↔
      ∃ C : Finset {v // v ∈ I.tgraph.vertices},
        I.k ≤ C.card ∧
          I.tgraph.toTemporalGraph.IsClosedTCC strict (C : Set {v // v ∈ I.tgraph.vertices}) :=
  Iff.rfl

theorem mem_DirClosedTCC_iff {strict : Bool} {I : TCCInstance} :
    I ∈ DirClosedTCC strict ↔
      ∃ C : Finset {v // v ∈ I.tgraph.vertices},
        I.k ≤ C.card ∧
          I.tgraph.toDirTemporalGraph.IsClosedTCC strict (C : Set {v // v ∈ I.tgraph.vertices}) :=
  Iff.rfl

theorem mem_OpenTCC_iff_symmetrizeSnapshots {strict : Bool} {I : TCCInstance} :
    I ∈ OpenTCC strict ↔ ⟨I.tgraph.symmetrizeSnapshots, I.k⟩ ∈ DirOpenTCC strict := by
  simp only [OpenTCC, DirOpenTCC, Set.mem_ofPred_eq, undir_isOpenTCC_iff]
  rw [TemporalGraphData.toDirTemporalGraph_symmetrizeSnapshots]
  rfl

theorem mem_ClosedTCC_iff_symmetrizeSnapshots {strict : Bool} {I : TCCInstance} :
    I ∈ ClosedTCC strict ↔ ⟨I.tgraph.symmetrizeSnapshots, I.k⟩ ∈ DirClosedTCC strict := by
  simp only [ClosedTCC, DirClosedTCC, Set.mem_ofPred_eq, undir_isClosedTCC_iff]
  rw [TemporalGraphData.toDirTemporalGraph_symmetrizeSnapshots]
  rfl

/-! ### Polynomial-Time Computation of Reachability Digraphs -/

/-- Executable arc test in a single directed snapshot list `es`. -/
def snapArcBool (es : List (ℕ × ℕ)) (x w : ℕ) : Bool :=
  decide (x ≠ w) && es.any fun e ↦ decide (e = (x, w))

@[simp]
theorem snapArcBool_eq_true_iff (es : List (ℕ × ℕ)) (x w : ℕ) :
    snapArcBool es x w = true ↔ x ≠ w ∧ (x, w) ∈ es := by
  simp [snapArcBool]

@[local fun_prop]
private theorem computableInPolyTime_snapArcBool :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ snapArcBool p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) encBool := by
  unfold snapArcBool
  fun_prop

/-- One strict reachability expansion step over `V` across snapshot `es`. -/
def stepStrict (V : List ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) : List ℕ :=
  V.filter fun w ↦ decide (w ∈ R) || R.any fun x ↦ snapArcBool es x w

theorem mem_stepStrict_iff {V : List ℕ} {es : List (ℕ × ℕ)} {R : List ℕ} {w : ℕ} :
    w ∈ stepStrict V es R ↔ w ∈ V ∧ (w ∈ R ∨ ∃ x ∈ R, x ≠ w ∧ (x, w) ∈ es) := by
  simp [stepStrict]

private theorem length_encList_stepStrict_le (V : List ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) :
    (encList encNat (stepStrict V es R)).length ≤ (encList encNat V).length :=
  length_encList_sublist encNat List.filter_sublist

@[local fun_prop]
private theorem computableInPolyTime_stepStrict :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ stepStrict p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  unfold stepStrict
  apply filterWithInput (by fun_prop)
  apply bool_or' (by fun_prop)
  apply anyWithInput (by fun_prop)
  have harg : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ ↦ ((q.1.1.1.2, q.2), q.1.2))
      (encPair
        (encPair (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
          (encList encNat)) encNat) encNat)
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) := by
    fun_prop
  exact computableInPolyTime_snapArcBool.comp harg

/-- Non-strict reachability expansion across snapshot `es`: iterate `stepStrict V es` `|V|` times
and filter through `V`. -/
def stepNonStrict (V : List ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) : List ℕ :=
  V.filter fun w ↦ decide (w ∈ (stepStrict V es)^[V.length] R)

private theorem length_encList_stepNonStrict_le (V : List ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) :
    (encList encNat (stepNonStrict V es R)).length ≤ (encList encNat V).length :=
  length_encList_sublist encNat List.filter_sublist

@[local fun_prop]
private theorem computableInPolyTime_stepNonStrict :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ stepNonStrict p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  let encVE := encPair (encList encNat) (encList (encPair encNat encNat))
  let encIn := encPair encVE (encList encNat)
  have hiter : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ (stepStrict p.1.1 p.1.2)^[p.1.1.length] p.2)
      encIn (encList encNat) := by
    refine iterateWith (encPar := encVE) (encState := encList encNat)
      (par := fun p ↦ p.1) (count := fun p ↦ p.1.1.length) (init := fun p ↦ p.2)
      (step := fun ve R ↦ stepStrict ve.1 ve.2 R)
      (by fun_prop) ((length_list encNat).comp (by fun_prop)) (by fun_prop)
      computableInPolyTime_stepStrict
      (bound := fun p ↦ (encIn p).length) .self ?_
    intro p i _
    cases i with
    | zero =>
      simpa only [Function.iterate_zero, id_eq] using
        length_le_encPair_right encVE (encList encNat) p
    | succ j =>
      rw [Function.iterate_succ_apply']
      calc (encList encNat (stepStrict p.1.1 p.1.2 _)).length
          ≤ (encList encNat p.1.1).length := length_encList_stepStrict_le _ _ _
        _ ≤ (encVE p.1).length :=
            length_le_encPair_left (encList encNat) (encList (encPair encNat encNat)) p.1
        _ ≤ (encIn p).length := length_le_encPair_left encVE (encList encNat) p
  unfold stepNonStrict
  apply filterWithInput (by fun_prop)
  exact decide_mem (hiter.comp (fst _ _)) (snd _ _)

/-- Unified single-snapshot reachability update for strict (`strict = true`) or non-strict
(`strict = false`) temporal paths. -/
def stepSnap (strict : Bool) (V : List ℕ) (R : List ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  if strict then stepStrict V es R else stepNonStrict V es R

private theorem length_encList_stepSnap_le (strict : Bool) (V : List ℕ) (R : List ℕ)
    (es : List (ℕ × ℕ)) :
    (encList encNat (stepSnap strict V R es)).length ≤ (encList encNat V).length := by
  unfold stepSnap
  split_ifs
  · exact length_encList_stepStrict_le V es R
  · exact length_encList_stepNonStrict_le V es R

private theorem length_encList_foldl_stepSnap_le (strict : Bool) (V : List ℕ)
    (s : List (List (ℕ × ℕ))) :
    ∀ (R : List ℕ), (encList encNat R).length ≤ (encList encNat V).length →
      (encList encNat (s.foldl (stepSnap strict V) R)).length ≤ (encList encNat V).length := by
  induction s with
  | nil => intro R hR; exact hR
  | cons es s ih => intro R _; exact ih _ (length_encList_stepSnap_le strict V R es)

private theorem computableInPolyTime_stepSnap (strict : Bool) :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List (ℕ × ℕ) ↦ stepSnap strict p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat)))
      (encList encNat) := by
  have hreord : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List (ℕ × ℕ) ↦ ((p.1.1, p.2), p.1.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat)))
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat)) := by
    fun_prop
  cases strict
  · dsimp only [stepSnap]
    exact (computableInPolyTime_stepNonStrict.comp hreord).of_enc_eq fun _ ↦ rfl
  · dsimp only [stepSnap]
    exact (computableInPolyTime_stepStrict.comp hreord).of_enc_eq fun _ ↦ rfl

/-- List of vertices in `𝒢.distinctVerts` reachable from `u` in `𝒢.toDirTemporalGraph`. -/
def dirReachList (strict : Bool) (𝒢 : TemporalGraphData) (u : ℕ) : List ℕ :=
  𝒢.snapshots.foldl (stepSnap strict 𝒢.distinctVerts)
    (𝒢.distinctVerts.filter fun w ↦ decide (w = u))

/-- Polynomial-time computability of `dirReachList`. -/
@[scoped fun_prop]
theorem computableInPolyTime_dirReachList (strict : Bool) :
    ComputableInPolyTime (fun p : TemporalGraphData × ℕ ↦ dirReachList strict p.1 p.2)
      (encPair encTemporalGraphData encNat) (encList encNat) := by
  have hdv : ComputableInPolyTime (fun p : TemporalGraphData × ℕ ↦ p.1.distinctVerts)
      (encPair encTemporalGraphData encNat) (encList encNat) :=
    TemporalGraphData.computableInPolyTime_distinctVerts.comp (fst _ _)
  have hsnaps : ComputableInPolyTime (fun p : TemporalGraphData × ℕ ↦ p.1.snapshots)
      (encPair encTemporalGraphData encNat) (encList (encList (encPair encNat encNat))) := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : TemporalGraphData × ℕ ↦ p.1.distinctVerts.filter fun w ↦ decide (w = p.2))
      (encPair encTemporalGraphData encNat) (encList encNat) := by
    apply filterWithInput hdv
    fun_prop
  refine foldlWith hdv hsnaps hinit (computableInPolyTime_stepSnap strict)
    (B := fun p ↦ (encList encNat p.1.distinctVerts).length)
    hdv.polyBounded_length ?_
  intro p i _
  exact length_encList_foldl_stepSnap_le strict p.1.distinctVerts (p.1.snapshots.take i) _
    (length_encList_sublist encNat List.filter_sublist)

/-- Executable Boolean reachability predicate on `𝒢.toDirTemporalGraph`. -/
def dirReachBool (strict : Bool) (𝒢 : TemporalGraphData) (u w : ℕ) : Bool :=
  decide (w ∈ dirReachList strict 𝒢 u)

@[scoped fun_prop]
theorem computableInPolyTime_dirReachBool (strict : Bool) :
    ComputableInPolyTime
      (fun p : (TemporalGraphData × ℕ) × ℕ ↦ dirReachBool strict p.1.1 p.1.2 p.2)
      (encPair (encPair encTemporalGraphData encNat) encNat) encBool := by
  unfold dirReachBool
  exact decide_mem ((computableInPolyTime_dirReachList strict).comp (fst _ _)) (snd _ _)

/-- Executable Boolean reachability predicate on undirected `𝒢.toTemporalGraph`. -/
def reachBool (strict : Bool) (𝒢 : TemporalGraphData) (u w : ℕ) : Bool :=
  dirReachBool strict 𝒢.symmetrizeSnapshots u w

@[scoped fun_prop]
theorem computableInPolyTime_reachBool (strict : Bool) :
    ComputableInPolyTime
      (fun p : (TemporalGraphData × ℕ) × ℕ ↦ reachBool strict p.1.1 p.1.2 p.2)
      (encPair (encPair encTemporalGraphData encNat) encNat) encBool := by
  unfold reachBool
  let encP1 := encPair encTemporalGraphData encNat
  have hsym := TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp
    ((fst encTemporalGraphData encNat).comp (fst encP1 encNat))
  have harg : ComputableInPolyTime
      (fun p : (TemporalGraphData × ℕ) × ℕ ↦ ((p.1.1.symmetrizeSnapshots, p.1.2), p.2))
      (encPair encP1 encNat) (encPair encP1 encNat) :=
    (hsym.prod ((snd encTemporalGraphData encNat).comp (fst encP1 encNat))).prod (snd encP1 encNat)
  exact (computableInPolyTime_dirReachBool strict).comp harg

/-! ### Correctness of `dirReachList`, `dirReachBool`, and `reachBool` -/

section ReachCorrectness

private abbrev prefixDir (V : List ℕ) (snaps : List (List (ℕ × ℕ))) :
    DirectedTemporalGraph {v // v ∈ V} where
  lifetime := snaps.length
  snapshot t := ⟨fun u v ↦ u.1 ≠ v.1 ∧ (u.1, v.1) ∈ snaps[t.1]'t.2⟩

private def liftPrefixPath {V : List ℕ} {snaps : List (List (ℕ × ℕ))}
    (es : List (ℕ × ℕ)) {strict : Bool} {u w : {v // v ∈ V}}
    (p : (prefixDir V snaps).TemporalPath strict u w) :
    (prefixDir V (snaps ++ [es])).TemporalPath strict u w where
  verts := p.verts
  verts_ne_nil := p.verts_ne_nil
  head_eq := p.head_eq
  getLast_eq := p.getLast_eq
  times := p.times.map fun t ↦
    (⟨t.1, by dsimp [prefixDir]; rw [List.length_append]; omega⟩ :
      Fin (prefixDir V (snaps ++ [es])).lifetime)
  length_verts := by simpa using p.length_verts
  adj_step i hi := by
    simp only [List.length_map] at hi
    have ht : (p.times[i]'hi).1 < snaps.length := (p.times[i]'hi).2
    have hstep := p.adj_step i hi
    dsimp only [prefixDir] at hstep ⊢
    simp only [List.getElem_map]
    rw [List.getElem_append_left ht]
    exact hstep
  time_chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    have hch := List.isChain_iff_getElem.mp p.time_chain i hi
    simp only [List.getElem_map, timeRel_iff_ite] at hch ⊢
    split_ifs at hch ⊢ <;> exact hch

private theorem mem_stepStrict_mono {V : List ℕ} {es : List (ℕ × ℕ)} {R : List ℕ}
    (hRV : ∀ x ∈ R, x ∈ V) : ∀ x ∈ R, x ∈ stepStrict V es R :=
  fun x hx ↦ mem_stepStrict_iff.mpr ⟨hRV x hx, Or.inl hx⟩

private theorem stepStrict_subset_V {V : List ℕ} {es : List (ℕ × ℕ)} {R : List ℕ} :
    ∀ x ∈ stepStrict V es R, x ∈ V :=
  fun _ hx ↦ (mem_stepStrict_iff.mp hx).1

private theorem iterate_stepStrict_subset_V {V : List ℕ} {es : List (ℕ × ℕ)} {R : List ℕ}
    (hRV : ∀ x ∈ R, x ∈ V) (k : ℕ) : ∀ x ∈ (stepStrict V es)^[k] R, x ∈ V := by
  induction k with
  | zero => exact hRV
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact stepStrict_subset_V

private theorem iterate_stepStrict_mono {V : List ℕ} {es : List (ℕ × ℕ)} {R : List ℕ}
    (hRV : ∀ x ∈ R, x ∈ V) {a b : ℕ} (hab : a ≤ b) :
    ∀ x ∈ (stepStrict V es)^[a] R, x ∈ (stepStrict V es)^[b] R := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact fun _ hx ↦ hx
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact fun _ hx ↦ hx
    · intro x hx
      rw [Function.iterate_succ_apply']
      exact mem_stepStrict_mono (iterate_stepStrict_subset_V hRV m) x
        (ih (Nat.lt_succ_iff.mp hlt) x hx)

private theorem reaches_snoc_of_mem_iterate_stepStrict {V : List ℕ}
    {snaps : List (List (ℕ × ℕ))} {es : List (ℕ × ℕ)} {R : List ℕ} {u : {v // v ∈ V}}
    (hR : ∀ w (hw : w ∈ V), w ∈ R → (prefixDir V snaps).Reaches false u ⟨w, hw⟩)
    (hRV : ∀ x ∈ R, x ∈ V) :
    ∀ (j : ℕ) (w : ℕ) (hw : w ∈ V), w ∈ (stepStrict V es)^[j] R →
      (prefixDir V (snaps ++ [es])).Reaches false u ⟨w, hw⟩ := by
  intro j
  induction j with
  | zero =>
    intro w hw hmem
    obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp (hR w hw hmem)
    exact (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr ⟨liftPrefixPath es p⟩
  | succ j ih =>
    intro w hw hmem
    rw [Function.iterate_succ_apply', mem_stepStrict_iff] at hmem
    rcases hmem.2 with hprev | ⟨x, hx, hne, hadj⟩
    · exact ih w hw hprev
    · have hxV : x ∈ V := iterate_stepStrict_subset_V hRV j x hx
      obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp (ih x hxV hx)
      let t_last : Fin (prefixDir V (snaps ++ [es])).lifetime :=
        ⟨snaps.length, by simp⟩
      have hstep : ((prefixDir V (snaps ++ [es])).snapshot t_last).Adj ⟨x, hxV⟩ ⟨w, hw⟩ := by
        simp [t_last, hne, hadj]
      refine (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr
        ⟨p.append (DirectedTemporalGraph.TemporalPath.single false t_last hstep) ?_⟩
      intro htp _
      simp only [DirectedTemporalGraph.TemporalPath.single_times, List.head_cons,
        timeRel_false, Fin.le_def, t_last]
      have hlt : (p.times.getLast htp).1 < snaps.length + 1 := by
        simpa using (p.times.getLast htp).2
      omega

private theorem dropLast_temporalPath_strict {V : List ℕ} {snaps : List (List (ℕ × ℕ))}
    {es : List (ℕ × ℕ)} {u w : {v // v ∈ V}}
    (p : (prefixDir V (snaps ++ [es])).TemporalPath true u w)
    (hlen : 0 < p.times.length)
    (hlast : (p.times.getLast (List.ne_nil_of_length_pos hlen)).1 = snaps.length) :
    ∃ x : {v // v ∈ V}, (prefixDir V snaps).Reaches true u x ∧ x.1 ≠ w.1 ∧ (x.1, w.1) ∈ es := by
  have hpv := p.length_verts
  let r := p.times.length - 1
  let x : {v // v ∈ V} := p.verts[r]'(by omega)
  have hvr : p.verts[r + 1]'(by omega) = w := by
    have hl := List.getLast_eq_getElem p.verts_ne_nil
    rw [p.getLast_eq] at hl
    have hidx : r + 1 = p.verts.length - 1 := by omega
    simpa [hidx] using hl.symm
  have htr : p.times[r]'(by omega) = p.times.getLast (List.ne_nil_of_length_pos hlen) := by
    rw [List.getLast_eq_getElem]
  have hadj_last := p.adj_step r (by omega)
  rw [hvr] at hadj_last
  have hlt_snaps : ∀ i (hi : i < r), (p.times[i]'(by omega)).1 < snaps.length := by
    intro i hi
    have hrel : (p.times[i]'(by omega)) < (p.times[r]'(by omega)) :=
      p.timeRel_of_lt hi (by omega)
    rw [htr] at hrel
    exact lt_of_lt_of_eq hrel hlast
  let q : (prefixDir V snaps).TemporalPath true u x :=
    { verts := p.verts.take (r + 1)
      verts_ne_nil := by simp [List.take_eq_nil_iff, p.verts_ne_nil]
      head_eq := by
        have hne : p.verts.take (r + 1) ≠ [] := by simp [List.take_eq_nil_iff, p.verts_ne_nil]
        rw [List.head_eq_getElem_zero hne, List.getElem_take,
          ← List.head_eq_getElem_zero p.verts_ne_nil, p.head_eq]
      getLast_eq := by
        have hne : p.verts.take (r + 1) ≠ [] := by simp [List.take_eq_nil_iff, p.verts_ne_nil]
        rw [List.getLast_eq_getElem hne, List.getElem_take]
        congr 1
        rw [List.length_take]
        omega
      times := List.ofFn fun i : Fin r ↦ ⟨(p.times[i.1]'(by omega)).1, hlt_snaps i.1 i.2⟩
      length_verts := by
        simp only [List.length_take, List.length_ofFn]
        omega
      adj_step i hi := by
        simp only [List.length_ofFn] at hi
        have hts : (p.times[i]'(by omega)).1 < snaps.length := hlt_snaps i hi
        have hstep := p.adj_step i (by omega)
        simp only [List.getElem_ofFn, List.getElem_take]
        change (p.verts[i]'(by omega)).1 ≠ (p.verts[i + 1]'(by omega)).1 ∧
          ((p.verts[i]'(by omega)).1, (p.verts[i + 1]'(by omega)).1) ∈
            snaps[(p.times[i]'(by omega)).1]'hts
        change _ ∧ _ ∈ (snaps ++ [es])[(p.times[i]'(by omega)).1]'_ at hstep
        rwa [List.getElem_append_left hts] at hstep
      time_chain := by
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_ofFn] at hi
        have hch := List.isChain_iff_getElem.mp p.time_chain i (by omega)
        simpa [List.getElem_ofFn, timeRel_true] using hch }
  have hsnap_eq : (p.times[r]'(by omega)).1 = snaps.length := by rw [htr, hlast]
  change x.1 ≠ w.1 ∧ (x.1, w.1) ∈ (snaps ++ [es])[(p.times[r]'(by omega)).1]'_ at hadj_last
  have hget : (snaps ++ [es])[(p.times[r]'(by omega)).1]'(p.times[r]'(by omega)).2 = es := by
    simp [hsnap_eq]
  rw [hget] at hadj_last
  exact ⟨x, (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr ⟨q⟩, hadj_last.1, hadj_last.2⟩

private theorem restrict_temporalPath_lt {V : List ℕ} {snaps : List (List (ℕ × ℕ))}
    {es : List (ℕ × ℕ)} {strict : Bool} {u w : {v // v ∈ V}}
    (p : (prefixDir V (snaps ++ [es])).TemporalPath strict u w)
    (hlt : ∀ t ∈ p.times, t.1 < snaps.length) :
    (prefixDir V snaps).Reaches strict u w := by
  have hpv := p.length_verts
  refine (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr ⟨{
    verts := p.verts
    verts_ne_nil := p.verts_ne_nil
    head_eq := p.head_eq
    getLast_eq := p.getLast_eq
    times := List.ofFn fun i : Fin p.times.length ↦
      ⟨(p.times[i.1]'i.2).1, hlt _ (List.getElem_mem i.2)⟩
    length_verts := by simp [hpv]
    adj_step i hi := by
      simp only [List.length_ofFn] at hi
      have hts : (p.times[i]'hi).1 < snaps.length := hlt _ (List.getElem_mem hi)
      have hstep := p.adj_step i hi
      simp only [List.getElem_ofFn]
      change (p.verts[i]'(by omega)).1 ≠ (p.verts[i + 1]'(by omega)).1 ∧
        ((p.verts[i]'(by omega)).1, (p.verts[i + 1]'(by omega)).1) ∈ snaps[(p.times[i]'hi).1]'hts
      change _ ∧ _ ∈ (snaps ++ [es])[(p.times[i]'hi).1]'_ at hstep
      rwa [List.getElem_append_left hts] at hstep
    time_chain := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_ofFn] at hi
      have hch := List.isChain_iff_getElem.mp p.time_chain i hi
      simpa [List.getElem_ofFn, timeRel_iff_ite] using hch
  }⟩

private theorem prefix_temporalPath_lt {V : List ℕ} {snaps : List (List (ℕ × ℕ))}
    {es : List (ℕ × ℕ)} {strict : Bool} {u w : {v // v ∈ V}}
    (q : (prefixDir V (snaps ++ [es])).TemporalPath strict u w)
    (m : ℕ) (hm : m ≤ q.times.length)
    (hlt : ∀ i (hi : i < m), (q.times[i]'(by omega)).1 < snaps.length) :
    (prefixDir V snaps).Reaches strict u (q.verts[m]'(by have := q.length_verts; omega)) := by
  have hqv := q.length_verts
  refine (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr ⟨{
    verts := q.verts.take (m + 1)
    verts_ne_nil := by simp [List.take_eq_nil_iff, q.verts_ne_nil]
    head_eq := by
      have hne : q.verts.take (m + 1) ≠ [] := by simp [List.take_eq_nil_iff, q.verts_ne_nil]
      rw [List.head_eq_getElem_zero hne, List.getElem_take,
        ← List.head_eq_getElem_zero q.verts_ne_nil, q.head_eq]
    getLast_eq := by
      have hne : q.verts.take (m + 1) ≠ [] := by simp [List.take_eq_nil_iff, q.verts_ne_nil]
      rw [List.getLast_eq_getElem hne, List.getElem_take]
      congr 1
      rw [List.length_take]
      omega
    times := List.ofFn fun i : Fin m ↦ ⟨(q.times[i.1]'(by omega)).1, hlt i.1 i.2⟩
    length_verts := by
      simp only [List.length_take, List.length_ofFn]
      omega
    adj_step i hi := by
      simp only [List.length_ofFn] at hi
      have hts : (q.times[i]'(by omega)).1 < snaps.length := hlt i hi
      have hstep := q.adj_step i (by omega)
      simp only [List.getElem_ofFn, List.getElem_take]
      change (q.verts[i]'(by omega)).1 ≠ (q.verts[i + 1]'(by omega)).1 ∧
        ((q.verts[i]'(by omega)).1, (q.verts[i + 1]'(by omega)).1) ∈
          snaps[(q.times[i]'(by omega)).1]'hts
      change _ ∧ _ ∈ (snaps ++ [es])[(q.times[i]'(by omega)).1]'_ at hstep
      rwa [List.getElem_append_left hts] at hstep
    time_chain := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_ofFn] at hi
      have hch := List.isChain_iff_getElem.mp q.time_chain i (by omega)
      simpa [List.getElem_ofFn, timeRel_iff_ite] using hch
  }⟩

private theorem split_nonStrict_temporalPath {V : List ℕ} (hndV : V.Nodup)
    {snaps : List (List (ℕ × ℕ))} {es : List (ℕ × ℕ)} {R : List ℕ} {u w : {v // v ∈ V}}
    (hR_iff : ∀ z (hz : z ∈ V), z ∈ R ↔ (prefixDir V snaps).Reaches false u ⟨z, hz⟩)
    (hRV : ∀ z ∈ R, z ∈ V)
    (p : (prefixDir V (snaps ++ [es])).TemporalPath false u w) :
    w.1 ∈ (stepStrict V es)^[V.length] R := by
  obtain ⟨q, hqnd, _⟩ := p.exists_nodup
  have hqv := q.length_verts
  have hqlen_le : q.verts.length ≤ V.length := by
    have hmap_nd : (q.verts.map Subtype.val).Nodup := hqnd.map Subtype.val_injective
    calc q.verts.length
        = (q.verts.map Subtype.val).length := (List.length_map _).symm
      _ ≤ V.length := (hmap_nd.subperm fun z hz ↦ by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz; exact v.2).length_le
  have _ := hndV
  have hstep_inv : ∀ m (hm : m ≤ q.times.length),
      (q.verts[m]'(by omega)).1 ∈ (stepStrict V es)^[m] R := by
    intro m
    induction m with
    | zero =>
      intro _
      have hv0 : q.verts[0]'(by omega) = u := by
        simpa [List.head_eq_getElem_zero q.verts_ne_nil] using q.head_eq
      rw [hv0]
      exact (hR_iff u.1 u.2).mpr (DirectedTemporalGraph.reaches_refl _ false u)
    | succ m ih =>
      intro hm
      have htm_bound : (q.times[m]'(by omega)).1 < snaps.length + 1 := by
        simpa using (q.times[m]'(by omega)).2
      by_cases htm_lt : (q.times[m]'(by omega)).1 < snaps.length
      · have hall_lt : ∀ i (hi : i < m + 1), (q.times[i]'(by omega)).1 < snaps.length := by
          intro i hi
          have hle : (q.times[i]'(by omega)).1 ≤ (q.times[m]'(by omega)).1 :=
            q.time_le_of_le (by omega) (by omega)
          omega
        have hreach := prefix_temporalPath_lt q (m + 1) hm hall_lt
        have hinR : (q.verts[m + 1]'(by omega)).1 ∈ R :=
          (hR_iff _ (q.verts[m + 1]'(by omega)).2).mpr hreach
        exact iterate_stepStrict_mono hRV (Nat.zero_le _) _ hinR
      · have htm_eq : (q.times[m]'(by omega)).1 = snaps.length := by omega
        have hprev := ih (by omega)
        have hadj := q.adj_step m (by omega)
        change _ ∧ _ ∈ (snaps ++ [es])[(q.times[m]'(by omega)).1]'_ at hadj
        have hget : (snaps ++ [es])[(q.times[m]'(by omega)).1]'(q.times[m]'(by omega)).2 = es := by
          simp [htm_eq]
        rw [hget] at hadj
        rw [Function.iterate_succ_apply', mem_stepStrict_iff]
        exact ⟨(q.verts[m + 1]'(by omega)).2,
          Or.inr ⟨(q.verts[m]'(by omega)).1, hprev, hadj.1, hadj.2⟩⟩
  have hlast_mem := hstep_inv q.times.length le_rfl
  have hvr : q.verts[q.times.length]'(by omega) = w := by
    have hl := List.getLast_eq_getElem q.verts_ne_nil
    rw [q.getLast_eq] at hl
    simpa [hqv] using hl.symm
  rw [hvr] at hlast_mem
  exact iterate_stepStrict_mono hRV (by omega) w.1 hlast_mem

private theorem foldl_stepSnap_iff {V : List ℕ} (hndV : V.Nodup) (strict : Bool)
    (snaps : List (List (ℕ × ℕ))) {u : {v // v ∈ V}} :
    (∀ z ∈ snaps.foldl (stepSnap strict V) (V.filter fun w ↦ decide (w = u.1)), z ∈ V) ∧
      ∀ w (hw : w ∈ V),
        w ∈ snaps.foldl (stepSnap strict V) (V.filter fun z ↦ decide (z = u.1)) ↔
          (prefixDir V snaps).Reaches strict u ⟨w, hw⟩ := by
  induction snaps using List.reverseRecOn with
  | nil =>
    refine ⟨fun z hz ↦ (List.mem_filter.mp hz).1, fun w hw ↦ ?_⟩
    simp only [List.foldl_nil, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hwu⟩
      have heq : (⟨w, hw⟩ : {v // v ∈ V}) = u := Subtype.ext hwu
      rw [heq]
      exact DirectedTemporalGraph.reaches_refl _ strict u
    · intro hr
      obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp hr
      have hpv := p.length_verts
      have ht0 : p.times.length = 0 := by
        by_contra hpos
        have hfin := (p.times[0]'(by omega)).2
        simp at hfin
      have hv0 := p.head_eq
      have hvr := p.getLast_eq
      rw [List.head_eq_getElem_zero p.verts_ne_nil] at hv0
      rw [List.getLast_eq_getElem p.verts_ne_nil] at hvr
      have hvlen : p.verts.length - 1 = 0 := by omega
      simp only [hvlen] at hvr
      have heq : u = ⟨w, hw⟩ := hv0.symm.trans hvr
      exact ⟨hw, (congrArg Subtype.val heq).symm⟩
  | append_singleton snaps es ih =>
    rcases ih with ⟨hRV, hR_iff⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set R := snaps.foldl (stepSnap strict V) (V.filter fun z ↦ decide (z = u.1))
    have hsub : ∀ z ∈ stepSnap strict V R es, z ∈ V := by
      intro z hz
      unfold stepSnap at hz
      split_ifs at hz
      · exact stepStrict_subset_V z hz
      · exact (List.mem_filter.mp hz).1
    refine ⟨hsub, fun w hw ↦ ?_⟩
    cases strict
    · -- `strict = false`
      simp only [stepSnap, Bool.false_eq_true, ↓reduceIte, stepNonStrict, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨_, hmem⟩
        exact reaches_snoc_of_mem_iterate_stepStrict (fun z hz h ↦ (hR_iff z hz).mp h)
          hRV V.length w hw hmem
      · intro hr
        obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp hr
        exact ⟨hw, split_nonStrict_temporalPath hndV hR_iff hRV p⟩
    · -- `strict = true`
      simp only [stepSnap, ↓reduceIte, mem_stepStrict_iff]
      constructor
      · rintro ⟨_, hmem | ⟨x, hxR, hne, hadj⟩⟩
        · obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp ((hR_iff w hw).mp hmem)
          exact (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr ⟨liftPrefixPath es p⟩
        · have hxV : x ∈ V := hRV x hxR
          obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp ((hR_iff x hxV).mp hxR)
          let p' := liftPrefixPath es p
          let t_last : Fin (prefixDir V (snaps ++ [es])).lifetime :=
            ⟨snaps.length, by simp⟩
          have hstep : ((prefixDir V (snaps ++ [es])).snapshot t_last).Adj ⟨x, hxV⟩ ⟨w, hw⟩ := by
            simp [t_last, hne, hadj]
          refine (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr
            ⟨p'.append (DirectedTemporalGraph.TemporalPath.single true t_last hstep) ?_⟩
          intro htp _
          simp only [DirectedTemporalGraph.TemporalPath.single_times, List.head_cons,
            timeRel_true, Fin.lt_def, t_last]
          have hmem_map : p'.times.getLast htp ∈
              p.times.map (fun t ↦ (⟨t.1, by dsimp [prefixDir]; rw [List.length_append]; omega⟩ :
                Fin (prefixDir V (snaps ++ [es])).lifetime)) :=
            List.getLast_mem htp
          obtain ⟨t₀, _, ht₀_eq⟩ := List.mem_map.mp hmem_map
          rw [← congrArg Fin.val ht₀_eq]
          exact t₀.2
      · intro hr
        obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp hr
        refine ⟨hw, ?_⟩
        by_cases hlen : p.times.length = 0
        · have hpv := p.length_verts
          have hv0 := p.head_eq
          have hvr := p.getLast_eq
          rw [List.head_eq_getElem_zero p.verts_ne_nil] at hv0
          rw [List.getLast_eq_getElem p.verts_ne_nil] at hvr
          have hvlen : p.verts.length - 1 = 0 := by omega
          simp only [hvlen] at hvr
          have heq : w = u.1 := (congrArg Subtype.val (hv0.symm.trans hvr)).symm
          rw [heq]
          exact Or.inl ((hR_iff u.1 u.2).mpr (DirectedTemporalGraph.reaches_refl _ true u))
        · have hpos : 0 < p.times.length := Nat.pos_of_ne_zero hlen
          let t_last := p.times.getLast (List.ne_nil_of_length_pos hpos)
          have hbound : t_last.1 < snaps.length + 1 := by simpa using t_last.2
          by_cases hlt_last : t_last.1 < snaps.length
          · refine Or.inl ((hR_iff w hw).mpr (restrict_temporalPath_lt p fun t ht ↦ ?_))
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
            have hle : (p.times[i]'hi).1 ≤ (p.times[p.times.length - 1]'(by omega)).1 :=
              p.time_le_of_le (by omega) (by omega)
            have hgl : p.times[p.times.length - 1]'(by omega) = t_last :=
              (List.getLast_eq_getElem _).symm
            rw [hgl] at hle
            omega
          · have heq_last : t_last.1 = snaps.length := by omega
            obtain ⟨x, hx_reach, hne, hadj⟩ := dropLast_temporalPath_strict p hpos heq_last
            exact Or.inr ⟨x.1, (hR_iff x.1 x.2).mpr hx_reach, hne, hadj⟩

/-- Equivalence of `prefixDir 𝒢.distinctVerts 𝒢.snapshots` and `𝒢.toDirTemporalGraph` via the
bijection `{v // v ∈ 𝒢.distinctVerts} ≃ {v // v ∈ 𝒢.vertices}`. -/
private theorem prefixDir_distinctVerts_reaches_iff (𝒢 : TemporalGraphData) (strict : Bool)
    {u w : ℕ} (hu : u ∈ 𝒢.vertices) (hw : w ∈ 𝒢.vertices) :
    (prefixDir 𝒢.distinctVerts 𝒢.snapshots).Reaches strict
      ⟨u, TemporalGraphData.mem_distinctVerts.mpr hu⟩
      ⟨w, TemporalGraphData.mem_distinctVerts.mpr hw⟩ ↔
      𝒢.toDirTemporalGraph.Reaches strict ⟨u, hu⟩ ⟨w, hw⟩ := by
  rw [DirectedTemporalGraph.reaches_iff, DirectedTemporalGraph.reaches_iff]
  constructor
  · rintro ⟨p⟩
    refine ⟨{
      verts := p.verts.map fun v ↦ ⟨v.1, TemporalGraphData.mem_distinctVerts.mp v.2⟩
      verts_ne_nil := by simp [p.verts_ne_nil]
      head_eq := by
        rw [List.head_map, p.head_eq]
      getLast_eq := by
        rw [List.getLast_map, p.getLast_eq]
      times := p.times
      length_verts := by rw [List.length_map]; exact p.length_verts
      adj_step i hi := by
        simpa [TemporalGraphData.toDirTemporalGraph] using p.adj_step i hi
      time_chain := p.time_chain
    }⟩
  · rintro ⟨p⟩
    refine ⟨{
      verts := p.verts.map fun v ↦ ⟨v.1, TemporalGraphData.mem_distinctVerts.mpr v.2⟩
      verts_ne_nil := by simp [p.verts_ne_nil]
      head_eq := by
        rw [List.head_map, p.head_eq]
      getLast_eq := by
        rw [List.getLast_map, p.getLast_eq]
      times := p.times
      length_verts := by rw [List.length_map]; exact p.length_verts
      adj_step i hi := by
        simpa [TemporalGraphData.toDirTemporalGraph] using p.adj_step i hi
      time_chain := p.time_chain
    }⟩

/-- Every element of `dirReachList strict 𝒢 u` is a distinct declared vertex of `𝒢`. -/
theorem dirReachList_subset_distinctVerts (strict : Bool) (𝒢 : TemporalGraphData) {u : ℕ}
    (hu : u ∈ 𝒢.vertices) :
    ∀ w ∈ dirReachList strict 𝒢 u, w ∈ 𝒢.distinctVerts :=
  (foldl_stepSnap_iff 𝒢.nodup_distinctVerts strict 𝒢.snapshots
    (u := ⟨u, TemporalGraphData.mem_distinctVerts.mpr hu⟩)).1

/-- **Correctness of `dirReachList`**: for declared vertices `u, w ∈ 𝒢.vertices`, `w` lies in
`dirReachList strict 𝒢 u` if and only if `⟨u, hu⟩` reaches `⟨w, hw⟩` in `𝒢.toDirTemporalGraph`. -/
theorem mem_dirReachList_iff (strict : Bool) (𝒢 : TemporalGraphData) {u w : ℕ}
    (hu : u ∈ 𝒢.vertices) (hw : w ∈ 𝒢.vertices) :
    w ∈ dirReachList strict 𝒢 u ↔ 𝒢.toDirTemporalGraph.Reaches strict ⟨u, hu⟩ ⟨w, hw⟩ := by
  exact ((foldl_stepSnap_iff 𝒢.nodup_distinctVerts strict 𝒢.snapshots
    (u := ⟨u, TemporalGraphData.mem_distinctVerts.mpr hu⟩)).2 w
    (TemporalGraphData.mem_distinctVerts.mpr hw)).trans
    (prefixDir_distinctVerts_reaches_iff 𝒢 strict hu hw)

/-- **Correctness of `dirReachBool`**: `dirReachBool strict 𝒢 u w = true` decides arc membership in
`𝒢.toDirTemporalGraph.reachabilityDigraph strict` on declared vertices. -/
theorem dirReachBool_eq_true_iff (strict : Bool) (𝒢 : TemporalGraphData) {u w : ℕ}
    (hu : u ∈ 𝒢.vertices) (hw : w ∈ 𝒢.vertices) :
    dirReachBool strict 𝒢 u w = true ↔
      (𝒢.toDirTemporalGraph.reachabilityDigraph strict).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
  simp only [dirReachBool, decide_eq_true_eq, DirectedTemporalGraph.reachabilityDigraph_adj]
  exact mem_dirReachList_iff strict 𝒢 hu hw

/-- **Correctness of `reachBool`**: `reachBool strict 𝒢 u w = true` decides arc membership in
`𝒢.toTemporalGraph.reachabilityDigraph strict` on declared vertices. -/
theorem reachBool_eq_true_iff (strict : Bool) (𝒢 : TemporalGraphData) {u w : ℕ}
    (hu : u ∈ 𝒢.vertices) (hw : w ∈ 𝒢.vertices) :
    reachBool strict 𝒢 u w = true ↔
      (𝒢.toTemporalGraph.reachabilityDigraph strict).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
  unfold reachBool
  rw [dirReachBool_eq_true_iff strict 𝒢.symmetrizeSnapshots hu hw]
  simp only [DirectedTemporalGraph.reachabilityDigraph_adj, TemporalGraph.reachabilityDigraph_adj,
    undir_reaches_iff]
  rw [TemporalGraphData.toDirTemporalGraph_symmetrizeSnapshots]
  rfl

end ReachCorrectness

end Papers.arxiv_2406_19514
