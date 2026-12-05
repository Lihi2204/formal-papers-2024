module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.WeisfeilerLeman
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Encoded Vertex-Colored Graphs, Modular Encodings, and Inclusion-Exclusion Queries

This module bridges the combinatorial definitions of `Defs` and `GraphPoly` with the multi-tape
Turing machine encodings of `CslibFrontier`:

* `EncColoredGraph` and its binary encoding `encColoredGraph`, placing `coloredVertices` before
  `edges` so graphs sharing a vertex-color list share a linear-length encoding prefix.
* Executable polynomial-time preprocessing (`EncColoredGraph.restrictToH`, Fact A.1) and
  color/edge-color deletions (`EncColoredGraph.deleteColorsAndColorEdges`), proven isomorphic to
  `ColoredGraph.deleteColors` for Lemma A.3 (`sub_monotonicity`).
* Canonical graph encoding `encGraphOfFin` of `SimpleGraph (Fin k)` into `Cslib.Complexity.Graph`.
* Binary encoding `encZMod p` for `ZMod p` with polynomial-time field operations.
* `ComputableGraphInvariantRat` and `ComputableGraphInvariantZMod`: genuine multi-tape Turing
  machine computability predicates for graph invariants over `ℚ` and `ZMod p`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Encoded Vertex-Colored Graphs -/

section EncColoredGraphSection

/-- An encoded vertex-colored graph: a list of `(vertex, color)` declarations (first occurrence
determines a vertex's color) followed by an undirected edge list. -/
@[ext]
structure EncColoredGraph where
  /-- Declared `(vertex, color)` pairs. -/
  coloredVertices : List (ℕ × ℕ)
  /-- Declared undirected edges as pairs of vertex labels. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncColoredGraph`, framing `coloredVertices` before `edges`. -/
def encColoredGraph : EncColoredGraph ↪ List Bool :=
  ⟨fun G =>
      encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))
        (G.coloredVertices, G.edges),
   fun G₁ G₂ h => by
     have hp := (encPair _ _).injective h
     exact EncColoredGraph.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

theorem encColoredGraph_apply (G : EncColoredGraph) :
    encColoredGraph G =
      encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))
        (G.coloredVertices, G.edges) := by
  rfl

private theorem encColoredGraph_toProd_polyTime :
    ComputableInPolyTime (fun G : EncColoredGraph => (G.coloredVertices, G.edges))
      encColoredGraph
      (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))) := by
  obtain ⟨t, s, ht, hs, hm⟩ := ComputableInPolyTime.id' (encIn := encColoredGraph)
  exact ⟨t, s, ht, hs, hm⟩

@[fun_prop]
theorem encColoredGraph_coloredVertices_polyTime :
    ComputableInPolyTime EncColoredGraph.coloredVertices encColoredGraph
      (encList (encPair encNat encNat)) :=
  (ComputableInPolyTime.fst (encList (encPair encNat encNat))
    (encList (encPair encNat encNat))).comp encColoredGraph_toProd_polyTime

@[fun_prop]
theorem encColoredGraph_edges_polyTime :
    ComputableInPolyTime EncColoredGraph.edges encColoredGraph
      (encList (encPair encNat encNat)) :=
  (ComputableInPolyTime.snd (encList (encPair encNat encNat))
    (encList (encPair encNat encNat))).comp encColoredGraph_toProd_polyTime

@[fun_prop]
theorem encColoredGraph_mk_polyTime :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => EncColoredGraph.mk p.1 p.2)
      (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
      encColoredGraph := by
  obtain ⟨t, s, ht, hs, hm⟩ := ComputableInPolyTime.id'
    (encIn := encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
  exact ⟨t, s, ht, hs, hm⟩

namespace EncColoredGraph

/-- Underlying uncolored `Cslib.Complexity.Graph`. -/
def toGraph (G : EncColoredGraph) : Cslib.Complexity.Graph :=
  ⟨G.coloredVertices.map Prod.fst, G.edges⟩

@[simp] theorem toGraph_vertices (G : EncColoredGraph) :
    G.toGraph.vertices = G.coloredVertices.map Prod.fst := by
  rfl

@[simp] theorem toGraph_edges (G : EncColoredGraph) :
    G.toGraph.edges = G.edges := by
  rfl

@[fun_prop]
theorem computableInPolyTime_toGraph :
    ComputableInPolyTime toGraph encColoredGraph encGraph := by
  unfold toGraph
  fun_prop

/-- Color assigned to vertex `v` by its first declaration in `G.coloredVertices` (`0` if absent). -/
def colorOf (G : EncColoredGraph) (v : ℕ) : ℕ :=
  ((G.coloredVertices.find? fun p => decide (p.1 = v)).map Prod.snd).getD 0

@[fun_prop]
theorem computableInPolyTime_colorOf :
    ComputableInPolyTime (fun p : EncColoredGraph × ℕ => p.1.colorOf p.2)
      (encPair encColoredGraph encNat) encNat := by
  unfold colorOf
  fun_prop

@[fun_prop]
theorem computableInPolyTime_colorOf_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → EncColoredGraph} {v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encColoredGraph)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => (G x).colorOf (v x)) enc encNat :=
  computableInPolyTime_colorOf.comp (hG.prod hv)

private theorem eq_of_nodup_map_fst {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {u d c : ℕ} (h1 : (u, d) ∈ l) (h2 : (u, c) ∈ l) : d = c := by
  induction l with
  | nil => simp at h1
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · cases h2'; rfl
    · exact (hnd.1 ⟨u, c, h2', rfl⟩).elim
    · rcases h2' with rfl
      exact (hnd.1 ⟨u, d, h1', rfl⟩).elim
    · exact ih hnd.2 h1' h2'

/-- If `(v, c)` is the unique pair with first coordinate `v` in `G.coloredVertices`, then
`G.colorOf v = c`. -/
theorem colorOf_eq_of_nodup {G : EncColoredGraph} (hnd : (G.coloredVertices.map Prod.fst).Nodup)
    {v c : ℕ} (hmem : (v, c) ∈ G.coloredVertices) : G.colorOf v = c := by
  unfold colorOf
  cases hfind : G.coloredVertices.find? (fun p => decide (p.1 = v)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind (v, c) hmem
    simp at hfalse
  | some p =>
    have hpmem : p ∈ G.coloredVertices := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = v := by simpa using List.find?_some hfind
    rcases p with ⟨u, d⟩
    dsimp only at hp1
    subst hp1
    simp [eq_of_nodup_map_fst hnd hpmem hmem]

/-- The `Fin k`-colored simple graph obtained from `G` by restricting to declared vertices whose
color is strictly below `k`. -/
def toColoredGraphFin (G : EncColoredGraph) (k : ℕ) :
    ColoredGraph (Fin k) {v : ℕ // v ∈ G.toGraph.vertices ∧ G.colorOf v < k} where
  graph := G.toGraph.toSimpleGraph.induce {v : ℕ | v ∈ G.toGraph.vertices ∧ G.colorOf v < k}
  color v := ⟨G.colorOf v.1, v.2.2⟩

@[simp] theorem toColoredGraphFin_adj (G : EncColoredGraph) (k : ℕ)
    (u v : {v : ℕ // v ∈ G.toGraph.vertices ∧ G.colorOf v < k}) :
    (G.toColoredGraphFin k).graph.Adj u v ↔ G.toGraph.toSimpleGraph.Adj u.1 v.1 := by
  rfl

@[simp] theorem toColoredGraphFin_color (G : EncColoredGraph) (k : ℕ)
    (v : {v : ℕ // v ∈ G.toGraph.vertices ∧ G.colorOf v < k}) :
    ((G.toColoredGraphFin k).color v).1 = G.colorOf v.1 := by
  rfl

/-- Number of distinct declared vertices of `G`. -/
def numVertices (G : EncColoredGraph) : ℕ :=
  G.toGraph.distinctVertices.length

theorem numVertices_eq (G : EncColoredGraph) :
    G.numVertices = G.toGraph.distinctVertices.length := by
  rfl

theorem numVertices_le_encColoredGraph (G : EncColoredGraph) :
    G.numVertices ≤ (encColoredGraph G).length := by
  have h1 : G.numVertices ≤ G.toGraph.vertices.length := by
    rw [numVertices, Cslib.Complexity.Graph.length_distinctVertices]
    exact List.toFinset_card_le _
  have h2 : G.coloredVertices.length ≤
      (encList (encPair encNat encNat) G.coloredVertices).length :=
    length_le_length_encList _ _
  have h3 : (encList (encPair encNat encNat) G.coloredVertices).length ≤
      (encColoredGraph G).length := by
    rw [encColoredGraph_apply, length_encPair]
    dsimp only
    omega
  simp only [toGraph_vertices, List.length_map] at h1
  omega

/-- Two encoded colored graphs with identical `coloredVertices` agree on a prefix of length at
least `2 * G₁.coloredVertices.length` in `encColoredGraph`. -/
theorem take_encColoredGraph_eq_of_coloredVertices_eq {G₁ G₂ : EncColoredGraph}
    (h : G₁.coloredVertices = G₂.coloredVertices) {m : ℕ}
    (hm : m ≤ 2 * G₁.coloredVertices.length) :
    (encColoredGraph G₁).take m = (encColoredGraph G₂).take m := by
  rw [encColoredGraph_apply, encColoredGraph_apply, encPair_apply, encPair_apply]
  dsimp only
  rw [h]
  have hlen : 2 * G₂.coloredVertices.length ≤
      (frame (encList (encPair encNat encNat) G₂.coloredVertices)).length := by
    rw [length_frame]
    have h1 := length_le_length_encList (encPair encNat encNat) G₂.coloredVertices
    omega
  rw [h] at hm
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

/-- Colorful subgraph count `#Sub(H^{can} → G)` on an encoded colored graph `G`. -/
noncomputable def encColSubCount {k : ℕ} (H : SimpleGraph (Fin k)) (G : EncColoredGraph) : ℕ :=
  ColoredGraph.colSubCount (ColoredGraph.canonColor H) (G.toColoredGraphFin k)

/-- Colorful subgraph decision problem `DecColSub(H)` (`#Sub(H^{can} → G) > 0`). -/
def encDecColSub {k : ℕ} (H : SimpleGraph (Fin k)) : Set EncColoredGraph :=
  {G | 0 < encColSubCount H G}

theorem mem_encDecColSub_iff {k : ℕ} (H : SimpleGraph (Fin k)) (G : EncColoredGraph) :
    G ∈ encDecColSub H ↔ 0 < encColSubCount H G := by
  rfl

/-- Exact color-preserving homomorphism characterization of `encColSubCount`. -/
theorem encColSubCount_eq_card_hom {k : ℕ} (H : SimpleGraph (Fin k)) (G : EncColoredGraph) :
    encColSubCount H G =
      Nat.card {φ : Fin k → ℕ //
        (∀ i, φ i ∈ G.toGraph.vertices) ∧
        (∀ i, G.colorOf (φ i) = i.1) ∧
        ∀ i j, H.Adj i j → G.toGraph.toSimpleGraph.Adj (φ i) (φ j)} := by
  rw [encColSubCount, ColoredGraph.colSubCount_eq_card_colorPreservingHom]
  refine Nat.card_congr
    { toFun := fun ⟨φ, hφc, hφadj⟩ =>
        ⟨fun i => (φ i).1,
         fun i => (φ i).2.1,
         fun i => by
           have := congrArg Fin.val (hφc i)
           simpa using this,
         fun i j hij => hφadj i j hij⟩
      invFun := fun ⟨φ, hφv, hφc, hφadj⟩ =>
        ⟨fun i => ⟨φ i, hφv i, by rw [hφc i]; exact i.2⟩,
         fun i => Fin.ext (hφc i),
         fun i j hij => hφadj i j hij⟩
      left_inv := fun ⟨φ, _, _⟩ => Subtype.ext (funext fun i => Subtype.ext rfl)
      right_inv := fun ⟨φ, _, _, _⟩ => Subtype.ext rfl }

/-- Executable undirected pair membership test in a list of `ℕ × ℕ` edges. -/
def memEdgeList (edges : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a ≠ b) &&
    (edges.any (fun e => decide (e = (a, b))) || edges.any (fun e => decide (e = (b, a))))

theorem memEdgeList_eq_true_iff (edges : List (ℕ × ℕ)) (a b : ℕ) :
    memEdgeList edges a b = true ↔ a ≠ b ∧ ((a, b) ∈ edges ∨ (b, a) ∈ edges) := by
  simp [memEdgeList]

@[fun_prop]
theorem computableInPolyTime_memEdgeList :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => memEdgeList p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) encBool := by
  unfold memEdgeList
  fun_prop

@[fun_prop]
theorem computableInPolyTime_memEdgeList_comp {γ : Type} {enc : γ ↪ List Bool}
    {es : γ → List (ℕ × ℕ)} {a b : γ → ℕ}
    (hes : ComputableInPolyTime es enc (encList (encPair encNat encNat)))
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => memEdgeList (es x) (a x) (b x)) enc encBool :=
  computableInPolyTime_memEdgeList.comp ((hes.prod ha).prod hb)

/-- Executable preprocessing `G_{\setminus \emptyset, \overline{E(H)}}` (Fact A.1): retains
distinct declared vertices of color `< k` and edges whose endpoint colors are adjacent in
`Hedges`. -/
def restrictToH (k : ℕ) (Hedges : List (ℕ × ℕ)) (G : EncColoredGraph) : EncColoredGraph :=
  ⟨(G.toGraph.distinctVertices.filter fun v => decide (G.colorOf v < k)).map
      fun v => (v, G.colorOf v),
   G.edges.filter fun e =>
     decide (G.colorOf e.1 < k) && decide (G.colorOf e.2 < k) &&
       memEdgeList Hedges (G.colorOf e.1) (G.colorOf e.2)⟩

theorem restrictToH_coloredVertices (k : ℕ) (Hedges : List (ℕ × ℕ)) (G : EncColoredGraph) :
    (G.restrictToH k Hedges).coloredVertices =
      (G.toGraph.distinctVertices.filter fun v => decide (G.colorOf v < k)).map
        fun v => (v, G.colorOf v) := by rfl

theorem restrictToH_edges (k : ℕ) (Hedges : List (ℕ × ℕ)) (G : EncColoredGraph) :
    (G.restrictToH k Hedges).edges =
      G.edges.filter fun e =>
        decide (G.colorOf e.1 < k) && decide (G.colorOf e.2 < k) &&
          memEdgeList Hedges (G.colorOf e.1) (G.colorOf e.2) := by rfl

@[fun_prop]
theorem computableInPolyTime_lt_comp {γ : Type} {enc : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => decide (a x < b x)) enc encBool :=
  ComputableInPolyTime.binary_lt' ha hb

private theorem restrictToH_cvs_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × EncColoredGraph =>
        (p.2.toGraph.distinctVertices.filter fun v => decide (p.2.colorOf v < p.1.1)).map
          fun v => (v, p.2.colorOf v))
      (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph)
      (encList (encPair encNat encNat)) := by
  have hpred1 : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × EncColoredGraph) × ℕ =>
        decide (q.1.2.colorOf q.2 < q.1.1.1))
      (encPair (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph)
        encNat) encBool := by
    fun_prop
  have hvs : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × EncColoredGraph =>
        p.2.toGraph.distinctVertices.filter fun v => decide (p.2.colorOf v < p.1.1))
      (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph)
      (encList encNat) :=
    ComputableInPolyTime.filterWith hpred1 .id' (by fun_prop)
  have hmap : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × EncColoredGraph) × ℕ => (q.2, q.1.2.colorOf q.2))
      (encPair (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph)
        encNat) (encPair encNat encNat) := by
    fun_prop
  exact ComputableInPolyTime.mapWith hmap .id' hvs

private theorem restrictToH_edges_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × EncColoredGraph =>
        p.2.edges.filter fun e =>
          decide (p.2.colorOf e.1 < p.1.1) && decide (p.2.colorOf e.2 < p.1.1) &&
            memEdgeList p.1.2 (p.2.colorOf e.1) (p.2.colorOf e.2))
      (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph)
      (encList (encPair encNat encNat)) := by
  have hpred2 : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × EncColoredGraph) × (ℕ × ℕ) =>
        decide (q.1.2.colorOf q.2.1 < q.1.1.1) && decide (q.1.2.colorOf q.2.2 < q.1.1.1) &&
          memEdgeList q.1.1.2 (q.1.2.colorOf q.2.1) (q.1.2.colorOf q.2.2))
      (encPair (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph)
        (encPair encNat encNat)) encBool := by
    fun_prop
  exact ComputableInPolyTime.filterWith hpred2 .id' (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_restrictToH :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × EncColoredGraph => p.2.restrictToH p.1.1 p.1.2)
      (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph)
      encColoredGraph :=
  (encColoredGraph_mk_polyTime.comp
    (restrictToH_cvs_polyTime.prod restrictToH_edges_polyTime)).of_enc_eq fun _ => rfl

/-- Executable vertex-color and edge-color deletion `G_{\setminus X, Y}^\circ` returning an
uncolored `Cslib.Complexity.Graph`. -/
def deleteColorsAndColorEdges (G : EncColoredGraph) (X : List ℕ) (Y : List (ℕ × ℕ)) :
    Cslib.Complexity.Graph :=
  ⟨(G.coloredVertices.map Prod.fst).filter fun v => decide (G.colorOf v ∉ X),
   G.edges.filter fun e =>
     decide (G.colorOf e.1 ∉ X) && decide (G.colorOf e.2 ∉ X) &&
       !(memEdgeList Y (G.colorOf e.1) (G.colorOf e.2))⟩

@[fun_prop]
theorem computableInPolyTime_deleteColorsAndColorEdges :
    ComputableInPolyTime
      (fun p : (EncColoredGraph × List ℕ) × List (ℕ × ℕ) =>
        p.1.1.deleteColorsAndColorEdges p.1.2 p.2)
      (encPair (encPair encColoredGraph (encList encNat)) (encList (encPair encNat encNat)))
      encGraph := by
  have hpred1 : ComputableInPolyTime
      (fun q : ((EncColoredGraph × List ℕ) × List (ℕ × ℕ)) × ℕ =>
        decide (q.1.1.1.colorOf q.2 ∉ q.1.1.2))
      (encPair
        (encPair (encPair encColoredGraph (encList encNat)) (encList (encPair encNat encNat)))
        encNat) encBool := by
    fun_prop
  have hvs : ComputableInPolyTime
      (fun p : (EncColoredGraph × List ℕ) × List (ℕ × ℕ) =>
        (p.1.1.coloredVertices.map Prod.fst).filter fun v => decide (p.1.1.colorOf v ∉ p.1.2))
      (encPair (encPair encColoredGraph (encList encNat)) (encList (encPair encNat encNat)))
      (encList encNat) :=
    ComputableInPolyTime.filterWith hpred1 .id' (by fun_prop)
  have hpred2 : ComputableInPolyTime
      (fun q : ((EncColoredGraph × List ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.1.1.1.colorOf q.2.1 ∉ q.1.1.2) && decide (q.1.1.1.colorOf q.2.2 ∉ q.1.1.2) &&
          !(memEdgeList q.1.2 (q.1.1.1.colorOf q.2.1) (q.1.1.1.colorOf q.2.2)))
      (encPair
        (encPair (encPair encColoredGraph (encList encNat)) (encList (encPair encNat encNat)))
        (encPair encNat encNat)) encBool := by
    fun_prop
  have hes : ComputableInPolyTime
      (fun p : (EncColoredGraph × List ℕ) × List (ℕ × ℕ) =>
        p.1.1.edges.filter fun e =>
          decide (p.1.1.colorOf e.1 ∉ p.1.2) && decide (p.1.1.colorOf e.2 ∉ p.1.2) &&
            !(memEdgeList p.2 (p.1.1.colorOf e.1) (p.1.1.colorOf e.2)))
      (encPair (encPair encColoredGraph (encList encNat)) (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.filterWith hpred2 .id' (by fun_prop)
  exact encGraph_mk_polyTime hvs hes

end EncColoredGraph

/-! ### Canonical Encoding of `SimpleGraph (Fin k)` -/

/-- Canonical edge list of `H : SimpleGraph (Fin k)` (pairs `(i.1, j.1)` with `i < j` and
`H.Adj i j`). -/
def encEdgesOfFin {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    ((List.range k).filter fun j =>
      if h : i < k ∧ j < k then decide (i < j ∧ H.Adj ⟨i, h.1⟩ ⟨j, h.2⟩) else false).map
      fun j => (i, j)

theorem mem_encEdgesOfFin_iff {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {a b : ℕ} :
    (a, b) ∈ encEdgesOfFin H ↔
      ∃ (ha : a < k) (hb : b < k), a < b ∧ H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [encEdgesOfFin, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hcond⟩, rfl, rfl⟩
    rw [dite_eq_left ⟨hi, hj⟩, decide_eq_true_eq] at hcond
    exact ⟨hi, hj, hcond.1, hcond.2⟩
  · rintro ⟨ha, hb, hab, hadj⟩
    refine ⟨a, ha, b, ⟨hb, ?_⟩, rfl, rfl⟩
    rw [dite_eq_left ⟨ha, hb⟩, decide_eq_true_eq]
    exact ⟨hab, hadj⟩

theorem memEdgeList_encEdgesOfFin_iff {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (i j : Fin k) :
    EncColoredGraph.memEdgeList (encEdgesOfFin H) i.1 j.1 = true ↔ H.Adj i j := by
  simp only [EncColoredGraph.memEdgeList, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Prod.exists, mem_encEdgesOfFin_iff]
  constructor
  · rintro ⟨_, (⟨a, b, ⟨ha, hb, _, hadj⟩, hEq⟩ | ⟨a, b, ⟨ha, hb, _, hadj⟩, hEq⟩)⟩
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hadj
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hadj.symm
  · intro hadj
    refine ⟨Fin.val_ne_of_ne hadj.ne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with hlt | hgt
    · exact Or.inl ⟨i.1, j.1, ⟨i.2, j.2, hlt, hadj⟩, rfl⟩
    · exact Or.inr ⟨j.1, i.1, ⟨j.2, i.2, hgt, hadj.symm⟩, rfl⟩

/-- Canonical `Cslib.Complexity.Graph` representation of `H : SimpleGraph (Fin k)` on vertices
`0, ..., k - 1`. -/
def encGraphOfFin {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    Cslib.Complexity.Graph :=
  ⟨List.range k, encEdgesOfFin H⟩

/-- The induced simple graph of `encGraphOfFin H` is canonically isomorphic to `H`. -/
def encGraphOfFin_induced_iso {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    (encGraphOfFin H).induced ≃g H where
  toFun v := ⟨v.1, List.mem_range.mp v.2⟩
  invFun i := ⟨i.1, List.mem_range.mpr i.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u < k := List.mem_range.mp hu
    have hv' : v < k := List.mem_range.mp hv
    change H.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ ↔
      (encGraphOfFin H).toSimpleGraph.Adj u v
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
    simp only [encGraphOfFin, mem_encEdgesOfFin_iff]
    constructor
    · intro hadj
      refine ⟨Fin.val_ne_of_ne hadj.ne, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with hlt | hgt
      · exact Or.inl ⟨hu', hv', hlt, hadj⟩
      · exact Or.inr ⟨hv', hu', hgt, hadj.symm⟩
    · rintro ⟨_, ⟨_, _, _, hadj⟩ | ⟨_, _, _, hadj⟩⟩
      · exact hadj
      · exact hadj.symm

/-- Preprocessing `G.restrictToH k (encEdgesOfFin H)` produces a graph whose deleted versions
`deleteColorsAndColorEdges` are isomorphic to `(restrictToHColors H (G.toColoredGraphFin k)
|>.deleteColors Xset Yset).graph`, while preserving `encColSubCount`. -/
theorem EncColoredGraph.restrictToH_props {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (G : EncColoredGraph) :
    let G' := G.restrictToH k (encEdgesOfFin H)
    (∀ v ∈ G'.toGraph.vertices, G'.colorOf v < k) ∧
    (∀ v ∈ G'.toGraph.vertices, G'.colorOf v = G.colorOf v) ∧
    (G'.toColoredGraphFin k).IsHColored H ∧
    encColSubCount H G' = encColSubCount H G := by
  intro G'
  have hnd : (G'.coloredVertices.map Prod.fst).Nodup := by
    have : G'.coloredVertices.map Prod.fst =
        G.toGraph.distinctVertices.filter fun v => decide (G.colorOf v < k) := by
      simp [G', EncColoredGraph.restrictToH, List.map_map, Function.comp_def]
    rw [this]
    exact G.toGraph.nodup_distinctVertices.filter _
  have hmem_v (v : ℕ) : v ∈ G'.toGraph.vertices ↔ v ∈ G.toGraph.vertices ∧ G.colorOf v < k := by
    simp [G', EncColoredGraph.restrictToH, List.map_map, Function.comp_def,
      Cslib.Complexity.Graph.mem_distinctVertices]
  have hcol (v : ℕ) (hv : v ∈ G'.toGraph.vertices) : G'.colorOf v = G.colorOf v := by
    have hv' := (hmem_v v).mp hv
    have hpair : (v, G.colorOf v) ∈ G'.coloredVertices := by
      simp only [G', EncColoredGraph.restrictToH, List.mem_map, List.mem_filter,
        Cslib.Complexity.Graph.mem_distinctVertices, decide_eq_true_eq]
      exact ⟨v, hv', rfl⟩
    exact EncColoredGraph.colorOf_eq_of_nodup hnd hpair
  have hcol_lt (v : ℕ) (hv : v ∈ G'.toGraph.vertices) : G'.colorOf v < k := by
    rw [hcol v hv]; exact ((hmem_v v).mp hv).2
  have hadj_iff (u v : ℕ) (hu : u ∈ G'.toGraph.vertices) (hv : v ∈ G'.toGraph.vertices) :
      G'.toGraph.toSimpleGraph.Adj u v ↔
        G.toGraph.toSimpleGraph.Adj u v ∧
        H.Adj ⟨G.colorOf u, ((hmem_v u).mp hu).2⟩ ⟨G.colorOf v, ((hmem_v v).mp hv).2⟩ := by
    have hu_lt := ((hmem_v u).mp hu).2
    have hv_lt := ((hmem_v v).mp hv).2
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    simp only [G', EncColoredGraph.restrictToH, EncColoredGraph.toGraph_edges, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq]
    have hm1 : EncColoredGraph.memEdgeList (encEdgesOfFin H) (G.colorOf u) (G.colorOf v) = true ↔
        H.Adj ⟨G.colorOf u, hu_lt⟩ ⟨G.colorOf v, hv_lt⟩ :=
      memEdgeList_encEdgesOfFin_iff H ⟨G.colorOf u, hu_lt⟩ ⟨G.colorOf v, hv_lt⟩
    have hm2 : EncColoredGraph.memEdgeList (encEdgesOfFin H) (G.colorOf v) (G.colorOf u) = true ↔
        H.Adj ⟨G.colorOf u, hu_lt⟩ ⟨G.colorOf v, hv_lt⟩ := by
      rw [memEdgeList_encEdgesOfFin_iff H ⟨G.colorOf v, hv_lt⟩ ⟨G.colorOf u, hu_lt⟩]
      exact H.adj_comm _ _
    constructor
    · rintro ⟨hne, (⟨he, ⟨_, _⟩, hm⟩ | ⟨he, ⟨_, _⟩, hm⟩)⟩
      · exact ⟨⟨hne, Or.inl he⟩, hm1.mp hm⟩
      · exact ⟨⟨hne, Or.inr he⟩, hm2.mp hm⟩
    · rintro ⟨⟨hne, he | he⟩, hadj⟩
      · exact ⟨hne, Or.inl ⟨he, ⟨hu_lt, hv_lt⟩, hm1.mpr hadj⟩⟩
      · exact ⟨hne, Or.inr ⟨he, ⟨hv_lt, hu_lt⟩, hm2.mpr hadj⟩⟩
  refine ⟨hcol_lt, hcol, ?_, ?_⟩
  · rw [ColoredGraph.isHColored_iff]
    intro u v huv
    rw [EncColoredGraph.toColoredGraphFin_adj] at huv
    have hH := ((hadj_iff u.1 v.1 u.2.1 v.2.1).mp huv).2
    have hu_eq : (G'.toColoredGraphFin k).color u = ⟨G.colorOf u.1, ((hmem_v u.1).mp u.2.1).2⟩ :=
      Fin.ext (hcol u.1 u.2.1)
    have hv_eq : (G'.toColoredGraphFin k).color v = ⟨G.colorOf v.1, ((hmem_v v.1).mp v.2.1).2⟩ :=
      Fin.ext (hcol v.1 v.2.1)
    rwa [hu_eq, hv_eq]
  · rw [EncColoredGraph.encColSubCount_eq_card_hom, EncColoredGraph.encColSubCount_eq_card_hom]
    refine Nat.card_congr
      { toFun := fun ⟨φ, hφv, hφc, hφadj⟩ =>
          ⟨φ,
           fun i => ((hmem_v (φ i)).mp (hφv i)).1,
           fun i => (hcol (φ i) (hφv i)).symm.trans (hφc i),
           fun i j hij => ((hadj_iff (φ i) (φ j) (hφv i) (hφv j)).mp (hφadj i j hij)).1⟩
        invFun := fun ⟨φ, hφv, hφc, hφadj⟩ =>
          ⟨φ,
           fun i => (hmem_v (φ i)).mpr ⟨hφv i, by rw [hφc i]; exact i.2⟩,
           fun i => (hcol (φ i) ((hmem_v (φ i)).mpr ⟨hφv i, by rw [hφc i]; exact i.2⟩)).trans
             (hφc i),
           fun i j hij =>
             have hu : φ i ∈ G'.toGraph.vertices :=
               (hmem_v (φ i)).mpr ⟨hφv i, by rw [hφc i]; exact i.2⟩
             have hv : φ j ∈ G'.toGraph.vertices :=
               (hmem_v (φ j)).mpr ⟨hφv j, by rw [hφc j]; exact j.2⟩
             (hadj_iff (φ i) (φ j) hu hv).mpr ⟨hφadj i j hij, by
               have hi : (⟨G.colorOf (φ i), ((hmem_v (φ i)).mp hu).2⟩ : Fin k) = i :=
                 Fin.ext (hφc i)
               have hj : (⟨G.colorOf (φ j), ((hmem_v (φ j)).mp hv).2⟩ : Fin k) = j :=
                 Fin.ext (hφc j)
               rwa [hi, hj]⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }

/-- When all declared vertices of `G` have color `< k`, `G.deleteColorsAndColorEdges X Y` has
induced graph isomorphic to `(G.toColoredGraphFin k |>.deleteColors X' Y').graph`. -/
def EncColoredGraph.deleteColorsAndColorEdges_iso {k : ℕ} (G : EncColoredGraph)
    (hcol_lt : ∀ v ∈ G.toGraph.vertices, G.colorOf v < k)
    (X : List ℕ) (Y : List (ℕ × ℕ))
    (Xset : Set (Fin k)) (Yset : Set (Sym2 (Fin k)))
    (hX : ∀ c : Fin k, c ∈ Xset ↔ c.1 ∈ X)
    (hY : ∀ a b : Fin k, s(a, b) ∈ Yset ↔ EncColoredGraph.memEdgeList Y a.1 b.1 = true) :
    (G.deleteColorsAndColorEdges X Y).induced ≃g
      ((G.toColoredGraphFin k).deleteColors Xset Yset).graph where
  toFun v :=
    have hv_mem : v.1 ∈ G.toGraph.vertices ∧ G.colorOf v.1 ∉ X := by
      simpa [EncColoredGraph.deleteColorsAndColorEdges, EncColoredGraph.toGraph] using v.2
    ⟨⟨v.1, hv_mem.1, hcol_lt v.1 hv_mem.1⟩, fun hc => hv_mem.2 ((hX _).mp hc)⟩
  invFun v :=
    ⟨v.1.1, by
      simp only [EncColoredGraph.deleteColorsAndColorEdges, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨v.1.2.1, fun hc => v.2 ((hX _).mpr hc)⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := by
    intro u v
    have hu : u.1 ∈ G.toGraph.vertices ∧ G.colorOf u.1 ∉ X := by
      simpa [EncColoredGraph.deleteColorsAndColorEdges, EncColoredGraph.toGraph] using u.2
    have hv : v.1 ∈ G.toGraph.vertices ∧ G.colorOf v.1 ∉ X := by
      simpa [EncColoredGraph.deleteColorsAndColorEdges, EncColoredGraph.toGraph] using v.2
    rw [ColoredGraph.deleteColors_adj, Cslib.Complexity.Graph.induced_adj]
    simp only [Equiv.coe_fn_mk, EncColoredGraph.toColoredGraphFin_adj,
      EncColoredGraph.toColoredGraphFin_color, hY, Cslib.Complexity.Graph.toSimpleGraph_adj]
    simp only [EncColoredGraph.deleteColorsAndColorEdges, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    have hsym : EncColoredGraph.memEdgeList Y (G.colorOf u.1) (G.colorOf v.1) =
        EncColoredGraph.memEdgeList Y (G.colorOf v.1) (G.colorOf u.1) := by
      simp only [EncColoredGraph.memEdgeList, ne_comm, Bool.or_comm]
    constructor
    · rintro ⟨⟨hne, he | he⟩, hnotY⟩
      · have hf : EncColoredGraph.memEdgeList Y (G.colorOf u.1) (G.colorOf v.1) = false :=
          Bool.eq_false_iff.mpr hnotY
        exact ⟨hne, Or.inl ⟨he, ⟨hu.2, hv.2⟩, hf⟩⟩
      · have hf : EncColoredGraph.memEdgeList Y (G.colorOf v.1) (G.colorOf u.1) = false :=
          Bool.eq_false_iff.mpr (hsym ▸ hnotY)
        exact ⟨hne, Or.inr ⟨he, ⟨hv.2, hu.2⟩, hf⟩⟩
    · rintro ⟨hne, ⟨he, _, hf⟩ | ⟨he, _, hf⟩⟩
      · exact ⟨⟨hne, Or.inl he⟩, by simp [hf]⟩
      · exact ⟨⟨hne, Or.inr he⟩, by rw [hsym]; simp [hf]⟩

/-! ### Inclusion-Exclusion Identity for `#IndSub(Φ → ⋆)` and `#Sub(H → G)` -/

/-- Combined Corollary 3.5 (`cor:phi=sub`) + Lemma A.3 (`lem:sub-monotonicity`) + Fact A.5:
for any `k`-vertex graph invariant `Φ` over a commutative ring `R`, any `H : SimpleGraph (Fin k)`,
and any `H`-colored finite graph `G`:
`Φ↓(H) · #Sub(H^{can} → G) = ∑_{X ⊆ Fin k, Y ⊆ E(H)} (-1)^{|X|+|Y|} · #IndSub(Φ →
  G_{\setminus X, Y}°)`. -/
theorem altEnum_mul_colSubCount_eq_sum_indSubCount {R : Type*} [CommRing R] {V : Type*} [Fintype V]
    {k : ℕ} {Φ : GraphInvariant R} (hΦ : Φ.IsKVertex k)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (G : ColoredGraph (Fin k) V) (hG : G.IsHColored H) :
    Φ.altEnum H * (ColoredGraph.colSubCount (ColoredGraph.canonColor H) G : R) =
      ∑ X : Finset (Fin k), ∑ Y ∈ H.edgeFinset.powerset,
        (-1 : R) ^ (X.card + Y.card) *
          Φ.indSubCount (G.deleteColors (X : Set (Fin k)) (Y : Set (Sym2 (Fin k)))).graph := by
  have hsub := sub_monotonicity (Φ.altEnumInvariant.onUnlabeled k) H G hG
  rw [GraphInvariant.onUnlabeled_mk, ← GraphInvariant.eval_fin,
    GraphInvariant.altEnumInvariant_eval] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  congr 1
  exact (indSubCount_eq_sum_altEnum_mul_copyCount hΦ
    (G.deleteColors (X : Set (Fin k)) (Y : Set (Sym2 (Fin k)))).graph).symm

/-! ### Binary Encoding and Polynomial-Time Arithmetic for `ZMod p` -/

/-- Binary encoding of `ZMod p` via canonical residues `0, ..., p - 1` under `encNat`. -/
def encZMod (p : ℕ) [NeZero p] : ZMod p ↪ List Bool :=
  ⟨fun x => encNat x.val, fun _ _ h => ZMod.val_injective p (encNat.injective h)⟩

theorem encZMod_apply (p : ℕ) [NeZero p] (x : ZMod p) :
    encZMod p x = encNat x.val := by
  rfl

@[fun_prop]
theorem computableInPolyTime_zmod_val (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun x : ZMod p => x.val) (encZMod p) encNat := by
  obtain ⟨t, s, ht, hs, hm⟩ := ComputableInPolyTime.id' (encIn := encZMod p)
  exact ⟨t, s, ht, hs, hm⟩

@[fun_prop]
theorem computableInPolyTime_zmod_natCast (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun n : ℕ => (n : ZMod p)) encNat (encZMod p) := by
  have h : ComputableInPolyTime (fun n : ℕ => n % p) encNat encNat :=
    ComputableInPolyTime.binary_mod' .id' (.const p)
  exact h.of_enc_eq fun n => by
    rw [encZMod_apply, ZMod.val_natCast]

@[fun_prop]
theorem computableInPolyTime_zmod_add (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun x : ZMod p × ZMod p => x.1 + x.2)
      (encPair (encZMod p) (encZMod p)) (encZMod p) := by
  have h : ComputableInPolyTime (fun x : ZMod p × ZMod p => (x.1.val + x.2.val) % p)
      (encPair (encZMod p) (encZMod p)) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (.const p)
  exact h.of_enc_eq fun ⟨a, b⟩ => by
    rw [encZMod_apply, ZMod.val_add]

@[fun_prop]
theorem computableInPolyTime_zmod_sub (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun x : ZMod p × ZMod p => x.1 - x.2)
      (encPair (encZMod p) (encZMod p)) (encZMod p) := by
  have h : ComputableInPolyTime (fun x : ZMod p × ZMod p => (x.1.val + (p - x.2.val)) % p)
      (encPair (encZMod p) (encZMod p)) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' (by fun_prop)
        (ComputableInPolyTime.binary_sub' (.const p) (by fun_prop))) (.const p)
  exact h.of_enc_eq fun ⟨a, b⟩ => by
    rw [encZMod_apply]
    congr 1
    have hlt : b.val < p := b.val_lt
    have hsub : ((a - b : ZMod p).val) = (a.val + (p - b.val)) % p := by
      have hcast : ((a.val + (p - b.val) : ℕ) : ZMod p) = a - b := by
        rw [Nat.cast_add, Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, zero_sub, sub_eq_add_neg]
      rw [← hcast, ZMod.val_natCast]
    exact hsub

@[fun_prop]
theorem computableInPolyTime_zmod_mul (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun x : ZMod p × ZMod p => x.1 * x.2)
      (encPair (encZMod p) (encZMod p)) (encZMod p) := by
  have h : ComputableInPolyTime (fun x : ZMod p × ZMod p => (x.1.val * x.2.val) % p)
      (encPair (encZMod p) (encZMod p)) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (.const p)
  exact h.of_enc_eq fun ⟨a, b⟩ => by
    rw [encZMod_apply, ZMod.val_mul]

@[fun_prop]
theorem computableInPolyTime_zmod_neg (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun x : ZMod p => -x) (encZMod p) (encZMod p) := by
  have h : ComputableInPolyTime (fun x : ZMod p => (0 : ZMod p) - x) (encZMod p) (encZMod p) :=
    (computableInPolyTime_zmod_sub p).comp ((ComputableInPolyTime.const (0 : ZMod p)).prod .id')
  exact h.of_enc_eq fun x => by simp

@[fun_prop]
theorem computableInPolyTime_zmod_isZero (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun x : ZMod p => decide (x = 0)) (encZMod p) encBool := by
  have h : ComputableInPolyTime (fun x : ZMod p => decide (x.val = 0)) (encZMod p) encBool := by
    fun_prop
  exact h.of_enc_eq fun x => by
    congr 1
    simp [ZMod.val_eq_zero]

/-! ### Multi-Tape Turing Machine Computability of Graph Invariants -/

/-- A graph invariant `Φ : GraphInvariant ℚ` is *computable* if some multi-tape Turing machine
computes `G ↦ Φ.eval G.induced` on encoded graphs (`Cslib.Complexity.encGraph` to `encRat`). -/
def ComputableGraphInvariantRat (Φ : GraphInvariant ℚ) : Prop :=
  ∃ t s : Cslib.Complexity.Graph → ℕ,
    ComputableInTimeAndSpace (fun G : Cslib.Complexity.Graph => Φ.eval G.induced)
      encGraph encRat t s

theorem ComputableGraphInvariantRat.exists_bounds {Φ : GraphInvariant ℚ}
    (h : ComputableGraphInvariantRat Φ) :
    ∃ t s : Cslib.Complexity.Graph → ℕ,
      ComputableInTimeAndSpace (fun G : Cslib.Complexity.Graph => Φ.eval G.induced)
        encGraph encRat t s := h

/-- A graph invariant `Φ : GraphInvariant (ZMod p)` is *computable* if some multi-tape Turing
machine computes `G ↦ Φ.eval G.induced` on encoded graphs (`encGraph` to `encZMod p`). -/
def ComputableGraphInvariantZMod (p : ℕ) [NeZero p] (Φ : GraphInvariant (ZMod p)) : Prop :=
  ∃ t s : Cslib.Complexity.Graph → ℕ,
    ComputableInTimeAndSpace (fun G : Cslib.Complexity.Graph => Φ.eval G.induced)
      encGraph (encZMod p) t s

theorem ComputableGraphInvariantZMod.exists_bounds {p : ℕ} [NeZero p]
    {Φ : GraphInvariant (ZMod p)} (h : ComputableGraphInvariantZMod p Φ) :
    ∃ t s : Cslib.Complexity.Graph → ℕ,
      ComputableInTimeAndSpace (fun G : Cslib.Complexity.Graph => Φ.eval G.induced)
        encGraph (encZMod p) t s := h

/-- The all-even property `allEvenProp ℚ` is computable in polynomial time (hence computable). -/
theorem computableInPolyTime_allEvenProp_rat :
    ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (GraphInvariant.allEvenProp ℚ).eval G.induced)
      encGraph encRat := by
  have hpred : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.adjBool q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by fun_prop
  have hdv : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.filter fun v => p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) :=
    ComputableInPolyTime.filterWith hpred .id' hdv
  have hlen : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (p.1.distinctVertices.filter fun v => p.1.adjBool p.2 v).length)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hfilt)
  have hmod : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (p.1.distinctVertices.filter fun v => p.1.adjBool p.2 v).length % 2)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.binary_mod' hlen (.const 2)
  have heven : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        decide ((p.1.distinctVertices.filter fun v => p.1.adjBool p.2 v).length % 2 = 0))
      (encPair encGraph encNat) encBool :=
    (show ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 = q.2))
      (encPair encNat encNat) encBool by fun_prop).comp (hmod.prod (.const 0))
  have hall : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.all fun u =>
          decide ((G.distinctVertices.filter fun v => G.adjBool u v).length % 2 = 0))
      encGraph encBool :=
    ComputableInPolyTime.allWith heven .id' (by fun_prop)
  have hdeg : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        if G.distinctVertices.all (fun u =>
            decide ((G.distinctVertices.filter fun v => G.adjBool u v).length % 2 = 0))
        then (1 : ℚ) else 0) encGraph encRat :=
    hall.ite (.const (1 : ℚ)) (.const (0 : ℚ))
  refine hdeg.of_enc_eq fun G => ?_
  congr 1
  rw [GraphInvariant.allEvenProp_eval]
  refine if_congr ?_ rfl rfl
  simp only [List.all_eq_true, decide_eq_true_eq]
  have hcard (u : ℕ) (hu : u ∈ G.vertices) :
      G.induced.degree ⟨u, hu⟩ =
        (G.distinctVertices.filter fun v => G.adjBool u v).length := by
    rw [SimpleGraph.degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    have hnd : (G.distinctVertices.filter fun v => G.adjBool u v).Nodup :=
      G.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
      List.mem_toFinset, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices,
      Cslib.Complexity.Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, hadj⟩
    · rintro ⟨hv, hadj⟩
      exact ⟨⟨v, hv⟩, hadj, rfl⟩
  constructor
  · intro h u hu
    have hu' : u ∈ G.vertices := Cslib.Complexity.Graph.mem_distinctVertices.mp hu
    have hev := h ⟨u, hu'⟩
    rw [hcard u hu', Nat.even_iff] at hev
    exact hev
  · intro h ⟨u, hu⟩
    have hu' : u ∈ G.distinctVertices := Cslib.Complexity.Graph.mem_distinctVertices.mpr hu
    rw [hcard u hu, Nat.even_iff]
    exact h u hu'

theorem computableGraphInvariantRat_allEvenProp :
    ComputableGraphInvariantRat (GraphInvariant.allEvenProp ℚ) := by
  obtain ⟨t, s, _, _, h⟩ := computableInPolyTime_allEvenProp_rat
  exact ⟨fun G => t (encGraph G).length, fun G => s (encGraph G).length, h⟩

end EncColoredGraphSection

end Papers.arxiv_2407_07051
