module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, Kun-Mao Chao, César
   Massri, Gabriel Taubin, "Lower Bounds for the Minimum Spanning Tree Cycle Intersection
   Problem", arXiv:2404.17428, https://arxiv.org/abs/2404.17428. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for the Minimum Spanning Tree Cycle Intersection Problem

This module defines the fundamental graph-theoretic objects of Dubinsky, Chao, Massri, and Taubin,
*Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem* (`arXiv:2404.17428v1`),
on Mathlib's `SimpleGraph` carrier under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2404_17428.cyclomaticNumber`: the cyclomatic number $\nu = |E| - (|V| - 1)$
  of a finite connected graph.
* `Papers.arxiv_2404_17428.treePath`: the unique path $uTv$ between vertices $u, v$ in a tree $T$.
* `Papers.arxiv_2404_17428.treeCycleEdges`: the edge set of the fundamental tree-cycle induced
  by a cycle-edge $f$ in $T \cup \{f\}$.
* `Papers.arxiv_2404_17428.capGraph`: the intersection number $\cap_G(T)$ with respect to a
  spanning tree $T$ (the number of unordered pairs of distinct cycle-edges whose tree-cycles
  share at least one edge).
* `Papers.arxiv_2404_17428.intersectionNumber`: the MSTCI intersection number $\cap(G)$,
  minimizing $\cap_G(T)$ over all spanning trees $T$ of $G$.
* `Papers.arxiv_2404_17428.bond` and `Papers.arxiv_2404_17428.IsNonRedundantBondSet`:
  fundamental bonds $b_e$ (Definition 1, Section 2.2, `main.tex:238-245`) and non-redundant bond
  sets $\hat B_T$ (Definition 5, Section 2.2, `main.tex:294-302`).
* `Papers.arxiv_2404_17428.graphLowerBound` and
  `Papers.arxiv_2404_17428.conjecturedLowerBound`: the proved lower bound $l_{n,m}$ and
  conjectured tight lower bound $\hat l_{n,m}$.
* `Papers.arxiv_2404_17428.IsNuRegular`, `Papers.arxiv_2404_17428.IsNuRegularCount`, and
  `Papers.arxiv_2404_17428.NuRegularConjecture`: $\nu$-regular graphs (Definitions 14–15) and
  Conjecture 17 (`conj:mu_equidistributed`, `main.tex:583-687`).
-/

public section

namespace Papers.arxiv_2404_17428

open SimpleGraph

section CoreDefs

variable {V : Type*}

/-- The cyclomatic number $\nu = |E(G)| - (|V| - 1)$ of a finite connected graph `G`
(`main.tex:200`). -/
noncomputable def cyclomaticNumber (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard - (Nat.card V - 1)

/-- Formula for `cyclomaticNumber G`. -/
theorem cyclomaticNumber_eq (G : SimpleGraph V) :
    cyclomaticNumber G = G.edgeSet.ncard - (Nat.card V - 1) := by
  rfl

/-- The unique simple path `u T v` between vertices `u` and `v` in a tree `T`
(`main.tex:201-202`). -/
noncomputable def treePath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

/-- `treePath hT u v` is a simple path. -/
theorem treePath_isPath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

/-- Any simple path between `u` and `v` in a tree `T` equals `treePath hT u v`. -/
theorem treePath_eq_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

/-- Reversing `treePath hT u v` yields `treePath hT v u`. -/
theorem treePath_reverse {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  treePath_eq_of_isPath hT (treePath_isPath hT u v).reverse

/-- Edge membership in `treePath hT u v` is symmetric in `u` and `v`. -/
theorem mem_edges_treePath_comm {T : SimpleGraph V} (hT : T.IsTree) (u v : V) (e : Sym2 V) :
    e ∈ (treePath hT u v).edges ↔ e ∈ (treePath hT v u).edges := by
  rw [← treePath_reverse hT u v, Walk.edges_reverse, List.mem_reverse]

/-- The unique tree path from a vertex to itself is `Walk.nil`. -/
theorem treePath_self {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    treePath hT u u = Walk.nil :=
  (treePath_eq_of_isPath hT Walk.IsPath.nil).symm

/-- If `T.Adj u v`, the unique tree path from `u` to `v` is the single-edge walk. -/
theorem treePath_of_adj {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (h : T.Adj u v) :
    treePath hT u v = Walk.cons h Walk.nil := by
  refine (treePath_eq_of_isPath hT ?_).symm
  simp [h.ne]

/-- Every edge of `treePath hT u v` belongs to `T.edgeSet`. -/
theorem mem_edgeSet_of_mem_treePath_edges {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {e : Sym2 V} (he : e ∈ (treePath hT u v).edges) : e ∈ T.edgeSet :=
  Walk.edges_subset_edgeSet (treePath hT u v) he

/-- The edge set of the tree-cycle induced by an edge `f = s(v, w)` and spanning tree `T`,
namely `{f} ∪ edges(v T w)` (`main.tex:210-211`). -/
noncomputable def treeCycleEdges {T : SimpleGraph V} (hT : T.IsTree) (f : Sym2 V) :
    Set (Sym2 V) :=
  f.lift ⟨fun v w ↦ insert s(v, w) {e | e ∈ (treePath hT v w).edges}, fun v w ↦ by
    ext e
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Sym2.eq_swap,
      mem_edges_treePath_comm hT v w e]⟩

/-- Evaluation of `treeCycleEdges` on `s(v, w)`. -/
theorem treeCycleEdges_mk {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    treeCycleEdges hT s(v, w) = insert s(v, w) {e | e ∈ (treePath hT v w).edges} := by
  rw [treeCycleEdges, Sym2.lift_mk]

/-- Every edge `f` belongs to its own `treeCycleEdges hT f`. -/
theorem self_mem_treeCycleEdges {T : SimpleGraph V} (hT : T.IsTree) (f : Sym2 V) :
    f ∈ treeCycleEdges hT f := by
  induction f using Sym2.ind with
  | _ v w =>
    rw [treeCycleEdges_mk]
    exact Set.mem_insert s(v, w) _

/-- Every edge of `treeCycleEdges hT f` is either `f` or an edge of `T`. -/
theorem treeCycleEdges_subset_insert_edgeSet {T : SimpleGraph V} (hT : T.IsTree) (f : Sym2 V) :
    treeCycleEdges hT f ⊆ insert f T.edgeSet := by
  induction f using Sym2.ind with
  | _ v w =>
    intro e he
    rw [treeCycleEdges_mk] at he
    rcases he with rfl | he
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (mem_edgeSet_of_mem_treePath_edges hT he)

/-- For an edge `e ∈ T.edgeSet` and a non-tree edge `s(v, w) ∉ T.edgeSet`, `e` lies in
`treeCycleEdges hT s(v, w)` iff `e` lies on `treePath hT v w`. -/
theorem mem_treeCycleEdges_iff_mem_treePath_edges {T : SimpleGraph V} (hT : T.IsTree)
    {v w : V} {e : Sym2 V} (he : e ∈ T.edgeSet) (hf : s(v, w) ∉ T.edgeSet) :
    e ∈ treeCycleEdges hT s(v, w) ↔ e ∈ (treePath hT v w).edges := by
  rw [treeCycleEdges_mk, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | h)
    · exact (hf he).elim
    · exact h
  · exact Or.inr

/-- Two tree-cycles intersect if their edge sets have nonempty intersection (`main.tex:61,212`). -/
def treeCyclesIntersect {T : SimpleGraph V} (hT : T.IsTree) (f₁ f₂ : Sym2 V) : Prop :=
  (treeCycleEdges hT f₁ ∩ treeCycleEdges hT f₂).Nonempty

/-- Characterization of `treeCyclesIntersect`. -/
theorem treeCyclesIntersect_iff {T : SimpleGraph V} (hT : T.IsTree) (f₁ f₂ : Sym2 V) :
    treeCyclesIntersect hT f₁ f₂ ↔ ∃ e, e ∈ treeCycleEdges hT f₁ ∧ e ∈ treeCycleEdges hT f₂ :=
  Iff.rfl

/-- Symmetry of `treeCyclesIntersect`. -/
theorem treeCyclesIntersect_symm {T : SimpleGraph V} (hT : T.IsTree) {f₁ f₂ : Sym2 V}
    (h : treeCyclesIntersect hT f₁ f₂) : treeCyclesIntersect hT f₂ f₁ := by
  rcases h with ⟨e, h1, h2⟩
  exact ⟨e, h2, h1⟩

/-- Two distinct cycle-edges have intersecting tree-cycles iff they share a tree-edge of `T`. -/
theorem treeCyclesIntersect_iff_exists_treeEdge {T : SimpleGraph V} (hT : T.IsTree)
    {f₁ f₂ : Sym2 V} (hne : f₁ ≠ f₂) (hf₁ : f₁ ∉ T.edgeSet) :
    treeCyclesIntersect hT f₁ f₂ ↔
      ∃ e ∈ T.edgeSet, e ∈ treeCycleEdges hT f₁ ∧ e ∈ treeCycleEdges hT f₂ := by
  constructor
  · rintro ⟨e, he1, he2⟩
    have h1 := treeCycleEdges_subset_insert_edgeSet hT f₁ he1
    have h2 := treeCycleEdges_subset_insert_edgeSet hT f₂ he2
    rcases h1 with rfl | heT
    · rcases h2 with h12 | heT
      · exact (hne h12).elim
      · exact (hf₁ heT).elim
    · exact ⟨e, heT, he1, he2⟩
  · rintro ⟨e, _, he1, he2⟩
    exact ⟨e, he1, he2⟩

/-- The set of unordered pairs of distinct cycle-edges of `G` with respect to spanning tree `T`
whose tree-cycles intersect (`main.tex:212-214`). -/
def intersectingCyclePairs (G T : SimpleGraph V) (hT : T.IsTree) : Set (Sym2 (Sym2 V)) :=
  {p | ∃ f₁ ∈ G.edgeSet \ T.edgeSet, ∃ f₂ ∈ G.edgeSet \ T.edgeSet,
    f₁ ≠ f₂ ∧ treeCyclesIntersect hT f₁ f₂ ∧ p = s(f₁, f₂)}

/-- Membership characterization for `intersectingCyclePairs`. -/
theorem mem_intersectingCyclePairs {G T : SimpleGraph V} (hT : T.IsTree) {p : Sym2 (Sym2 V)} :
    p ∈ intersectingCyclePairs G T hT ↔
      ∃ f₁ ∈ G.edgeSet \ T.edgeSet, ∃ f₂ ∈ G.edgeSet \ T.edgeSet,
        f₁ ≠ f₂ ∧ treeCyclesIntersect hT f₁ f₂ ∧ p = s(f₁, f₂) :=
  Iff.rfl

/-- Membership characterization for `intersectingCyclePairs` on a pair `s(f₁, f₂)`. -/
theorem mem_intersectingCyclePairs_mk {G T : SimpleGraph V} (hT : T.IsTree) {f₁ f₂ : Sym2 V} :
    s(f₁, f₂) ∈ intersectingCyclePairs G T hT ↔
      f₁ ∈ G.edgeSet \ T.edgeSet ∧ f₂ ∈ G.edgeSet \ T.edgeSet ∧
        f₁ ≠ f₂ ∧ treeCyclesIntersect hT f₁ f₂ := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, hint, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab, hint⟩
    · exact ⟨hb, ha, hab.symm, treeCyclesIntersect_symm hT hint⟩
  · rintro ⟨h1, h2, hne, hint⟩
    exact ⟨f₁, h1, f₂, h2, hne, hint, rfl⟩

/-- The intersection number $\cap_G(T)$ of a graph `G` with respect to a spanning tree `T`
(`main.tex:170,212-214`). -/
noncomputable def capGraph (G T : SimpleGraph V) (hT : T.IsTree) : ℕ :=
  (intersectingCyclePairs G T hT).ncard

/-- `capGraph G T hT` equals the cardinality of `intersectingCyclePairs G T hT`. -/
theorem capGraph_eq_ncard (G T : SimpleGraph V) (hT : T.IsTree) :
    capGraph G T hT = (intersectingCyclePairs G T hT).ncard := by
  rfl

/-- `T` is a solution of the Minimum Spanning Tree Cycle Intersection (MSTCI) problem for `G`
if `T` is a spanning tree of `G` minimizing `capGraph G T hT` (`main.tex:161,215-217`). -/
structure IsMSTCISolution (G T : SimpleGraph V) (hT : T.IsTree) : Prop where
  /-- `T` is a spanning subgraph of `G`. -/
  le : T ≤ G
  /-- `T` minimizes `capGraph G` over all spanning trees of `G`. -/
  le_capGraph : ∀ {T' : SimpleGraph V} (hT' : T'.IsTree), T' ≤ G →
    capGraph G T hT ≤ capGraph G T' hT'

/-- The intersection number $\cap(G)$ of a graph `G`: the minimum of $\cap_G(T)$ over all
spanning trees `T` of `G` (`main.tex:61,170,214-217`). -/
noncomputable def intersectionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ (T : SimpleGraph V) (hT : T.IsTree), T ≤ G ∧ k = capGraph G T hT}

/-- The fundamental bond $b_e$ of a tree-edge $e$ of $T$ in $G$: all edges of $G$ whose
endpoints lie in different connected components of $T - \{e\}$ (Definition 1,
`main.tex:238-245`). -/
def bond (G T : SimpleGraph V) (e : Sym2 V) : Set (Sym2 V) :=
  {f ∈ G.edgeSet |
    f.lift ⟨fun v w ↦ (T.deleteEdges {e}).connectedComponentMk v ≠
      (T.deleteEdges {e}).connectedComponentMk w, fun _ _ ↦ propext ne_comm⟩}

/-- Every element of `bond G T e` is an edge of `G`. -/
theorem bond_subset_edgeSet {G T : SimpleGraph V} {e : Sym2 V} : bond G T e ⊆ G.edgeSet :=
  fun _ hf ↦ hf.1

/-- Membership in `bond G T e` for `s(v, w)`. -/
theorem mem_bond_mk {G T : SimpleGraph V} {e : Sym2 V} {v w : V} :
    s(v, w) ∈ bond G T e ↔ G.Adj v w ∧ ¬(T.deleteEdges {e}).Reachable v w := by
  simp only [bond, Set.mem_ofPred_eq, mem_edgeSet, Sym2.lift_mk, ne_eq,
    ConnectedComponent.eq]

/-- A non-redundant bond set $\hat B_T = \{\hat b_e\}_{e \in E'}$ with respect to a spanning
tree `T` of `G`: $\hat b_e \subseteq b_e$ for every tree-edge $e \in E(T)$, and every edge
$f \in E(G)$ belongs to a unique $\hat b_e$ (Definition 5, `main.tex:294-302`). -/
structure IsNonRedundantBondSet (G T : SimpleGraph V) (bHat : Sym2 V → Set (Sym2 V)) : Prop where
  /-- Each non-redundant bond is contained in the corresponding fundamental bond. -/
  subset_bond : ∀ e ∈ T.edgeSet, bHat e ⊆ bond G T e
  /-- Every edge of `G` belongs to a unique non-redundant bond. -/
  existsUnique : ∀ f ∈ G.edgeSet, ∃! e, e ∈ T.edgeSet ∧ f ∈ bHat e

/-- The proved lower bound $l_{n,m} = \frac{1}{2}\left(\frac{\nu^2}{n-1} - \nu\right)$
(`main.tex:464`). -/
noncomputable def graphLowerBound (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) *
    (((cyclomaticNumber G : ℝ) ^ 2) / ((Nat.card V - 1 : ℕ) : ℝ) - (cyclomaticNumber G : ℝ))

/-- Formula for `graphLowerBound G`. -/
theorem graphLowerBound_eq (G : SimpleGraph V) :
    graphLowerBound G =
      (1 / 2 : ℝ) *
        (((cyclomaticNumber G : ℝ) ^ 2) / ((Nat.card V - 1 : ℕ) : ℝ) -
          (cyclomaticNumber G : ℝ)) := by
  rfl

/-- The conjectured tight lower bound $\hat l_{n,m} = (n - 1)\binom{q}{2} + q r$, where
$2\nu = q(n - 1) + r$ (`main.tex:698`). -/
def conjecturedLowerBound (n ν : ℕ) : ℕ :=
  (n - 1) * ((2 * ν) / (n - 1)).choose 2 + ((2 * ν) / (n - 1)) * ((2 * ν) % (n - 1))

/-- Formula for `conjecturedLowerBound n ν`. -/
theorem conjecturedLowerBound_eq_formula (n ν : ℕ) :
    conjecturedLowerBound n ν =
      (n - 1) * ((2 * ν) / (n - 1)).choose 2 + ((2 * ν) / (n - 1)) * ((2 * ν) % (n - 1)) := by
  rfl

/-- First definition of a $\nu$-regular graph (Definition 14, `main.tex:583-589`): `G` has at least
two vertices and a universal vertex `u` such that every vertex $v \in V \setminus \{u\}$ has
degree $q + 1$ or $q + 2$, where $q = \lfloor 2\nu / (n - 1) \rfloor$. -/
def IsNuRegular (G : SimpleGraph V) : Prop :=
  1 < Nat.card V ∧ ∃ u : V, G.IsUniversal u ∧
    ∀ v : V, v ≠ u →
      (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 1 ∨
      (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 2

/-- Characterization of `IsNuRegular`. -/
theorem isNuRegular_iff (G : SimpleGraph V) :
    IsNuRegular G ↔
      1 < Nat.card V ∧ ∃ u : V, G.IsUniversal u ∧
        ∀ v : V, v ≠ u →
          (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 1 ∨
          (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 2 :=
  Iff.rfl

/-- Second (counting) definition of a $\nu$-regular graph (Definition 15, `main.tex:591-597`):
`G` has at least two vertices and a universal vertex `u` such that $V \setminus \{u\}$ has
exactly $n - 1 - r$ vertices of degree $q + 1$ and $r$ vertices of degree $q + 2$, where
$2\nu = q(n - 1) + r$ with $0 \le r < n - 1$. -/
def IsNuRegularCount (G : SimpleGraph V) : Prop :=
  1 < Nat.card V ∧ ∃ u : V, G.IsUniversal u ∧
    {v : V | v ≠ u ∧
      (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 1}.ncard =
        Nat.card V - 1 - (2 * cyclomaticNumber G) % (Nat.card V - 1) ∧
    {v : V | v ≠ u ∧
      (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 2}.ncard =
        (2 * cyclomaticNumber G) % (Nat.card V - 1)

/-- Characterization of `IsNuRegularCount`. -/
theorem isNuRegularCount_iff (G : SimpleGraph V) :
    IsNuRegularCount G ↔
      1 < Nat.card V ∧ ∃ u : V, G.IsUniversal u ∧
        {v : V | v ≠ u ∧
          (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 1}.ncard =
            Nat.card V - 1 - (2 * cyclomaticNumber G) % (Nat.card V - 1) ∧
        {v : V | v ≠ u ∧
          (G.neighborSet v).ncard = (2 * cyclomaticNumber G) / (Nat.card V - 1) + 2}.ncard =
            (2 * cyclomaticNumber G) % (Nat.card V - 1) :=
  Iff.rfl

/-- Conjecture 17 (`conj:mu_equidistributed`, `main.tex:682-687`): among all connected graphs with
a given number of vertices and edges, $\nu$-regular graphs minimize the intersection number
$\cap(G)$. Stated on canonical `Fin n` vertex types (equivalent to arbitrary finite vertex
types by isomorphism invariance). -/
def NuRegularConjecture : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    IsNuRegular G → H.Connected → G.edgeSet.ncard = H.edgeSet.ncard →
    intersectionNumber G ≤ intersectionNumber H

/-- Characterization of `NuRegularConjecture`. -/
theorem nuRegularConjecture_iff :
    NuRegularConjecture ↔
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
        IsNuRegular G → H.Connected → G.edgeSet.ncard = H.edgeSet.ncard →
        intersectionNumber G ≤ intersectionNumber H :=
  Iff.rfl

end CoreDefs

section BasicAPI

variable {V W : Type*}

/-- For any spanning tree `T` of a finite graph `G`, `cyclomaticNumber G` equals the number of
cycle-edges `|E(G) \ E(T)|`. -/
theorem cyclomaticNumber_eq_ncard_sdiff [Finite V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) :
    cyclomaticNumber G = (G.edgeSet \ T.edgeSet).ncard := by
  have hsub : T.edgeSet ⊆ G.edgeSet := edgeSet_mono hTG
  have hTcard : T.edgeSet.ncard = Nat.card V - 1 := by
    have := hT.ncard_edgeSet_add_one
    omega
  rw [cyclomaticNumber, ← hTcard, Set.ncard_sdiff hsub]

/-- For a finite connected graph `G`, `cyclomaticNumber G + (Nat.card V - 1) = G.edgeSet.ncard`. -/
theorem cyclomaticNumber_add_card_sub_one [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    cyclomaticNumber G + (Nat.card V - 1) = G.edgeSet.ncard := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hsub : T.edgeSet ⊆ G.edgeSet := edgeSet_mono hTG
  have hle : T.edgeSet.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub
  have hTcard : T.edgeSet.ncard + 1 = Nat.card V := hT.ncard_edgeSet_add_one
  rw [cyclomaticNumber]
  omega

/-- `intersectionNumber G` is at most `capGraph G T hT` for every spanning tree `T` of `G`. -/
theorem intersectionNumber_le_capGraph {G T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G) :
    intersectionNumber G ≤ capGraph G T hT :=
  Nat.sInf_le ⟨T, hT, hTG, rfl⟩

/-- Every connected graph admits an MSTCI solution. -/
theorem exists_isMSTCISolution {G : SimpleGraph V} (hG : G.Connected) :
    ∃ (T : SimpleGraph V) (hT : T.IsTree), IsMSTCISolution G T hT := by
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_isTree_le
  have hne : {k : ℕ | ∃ (T : SimpleGraph V) (hT : T.IsTree),
      T ≤ G ∧ k = capGraph G T hT}.Nonempty :=
    ⟨capGraph G T₀ hT₀, T₀, hT₀, hT₀G, rfl⟩
  obtain ⟨T, hT, hTG, hEq⟩ := Nat.sInf_mem hne
  refine ⟨T, hT, hTG, fun {T'} hT' hT'G ↦ ?_⟩
  rw [← hEq]
  exact Nat.sInf_le ⟨T', hT', hT'G, rfl⟩

/-- If `T` is an MSTCI solution for `G`, then `intersectionNumber G = capGraph G T hT`. -/
theorem IsMSTCISolution.intersectionNumber_eq {G T : SimpleGraph V} {hT : T.IsTree}
    (h : IsMSTCISolution G T hT) : intersectionNumber G = capGraph G T hT := by
  apply le_antisymm
  · exact intersectionNumber_le_capGraph hT h.le
  · have hne : {k : ℕ | ∃ (T' : SimpleGraph V) (hT' : T'.IsTree),
        T' ≤ G ∧ k = capGraph G T' hT'}.Nonempty :=
      ⟨capGraph G T hT, T, hT, h.le, rfl⟩
    refine le_csInf hne ?_
    rintro k ⟨T', hT', hT'G, rfl⟩
    exact h.le_capGraph hT' hT'G

/-- The cardinality of the set of unordered pairs of distinct elements from a finite set `s`
equals `s.ncard.choose 2`. -/
theorem ncard_unorderedPairs_eq_choose_two {α : Type*} {s : Set α} (hs : s.Finite) :
    {p : Sym2 α | ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ p = s(a, b)}.ncard = s.ncard.choose 2 := by
  classical
  let sf : Finset α := hs.toFinset
  let P : Set (Sym2 α) := {p : Sym2 α | ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ p = s(a, b)}
  have hPfin : P.Finite := by
    refine ((sf ×ˢ sf).image (fun x ↦ s(x.1, x.2))).finite_toSet.subset ?_
    rintro p ⟨a, ha, b, hb, _, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, sf,
      Set.Finite.mem_toFinset]
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  let Pf : Finset (Sym2 α) := hPfin.toFinset
  have hbij : Pf.image Sym2.toFinset = sf.powersetCard 2 := by
    ext t
    simp only [Finset.mem_image, Pf, Set.Finite.mem_toFinset, Finset.mem_powersetCard, sf]
    constructor
    · rintro ⟨p, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> exact hs.mem_toFinset.mpr ‹_›
      · rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
    · rintro ⟨htsub, htcard⟩
      rcases Finset.card_eq_two.mp htcard with ⟨a, b, hab, rfl⟩
      have ha : a ∈ s := hs.mem_toFinset.mp (htsub (by simp))
      have hb : b ∈ s := hs.mem_toFinset.mp (htsub (by simp))
      exact ⟨s(a, b), ⟨a, ha, b, hb, hab, rfl⟩, Sym2.toFinset_mk_eq⟩
  have hinj : Set.InjOn Sym2.toFinset (Pf : Set (Sym2 α)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases (hPfin.mem_toFinset).mp hp₁ with ⟨a₁, _, b₁, _, _, rfl⟩
    rcases (hPfin.mem_toFinset).mp hp₂ with ⟨a₂, _, b₂, _, _, rfl⟩
    simp only [Sym2.toFinset_mk_eq] at heq
    have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by
      have : a₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ Finset.mem_insert_self a₁ {b₁}
      simpa using this
    have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by
      have : b₁ ∈ ({a₂, b₂} : Finset α) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
      simpa using this
    have ha₂ : a₂ = a₁ ∨ a₂ = b₁ := by
      have : a₂ ∈ ({a₁, b₁} : Finset α) := heq.symm ▸ Finset.mem_insert_self a₂ {b₂}
      simpa using this
    have hb₂ : b₂ = a₁ ∨ b₂ = b₁ := by
      have : b₂ ∈ ({a₁, b₁} : Finset α) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
      simpa using this
    rw [Sym2.eq_iff]
    rcases ha₁ with rfl | rfl
    · rcases hb₁ with rfl | rfl
      · rcases hb₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hb₁ with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases ha₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
  rw [Set.ncard_eq_toFinset_card P hPfin, ← Finset.card_image_of_injOn hinj, hbij,
    Finset.card_powersetCard, Set.ncard_eq_toFinset_card s hs]

/-- In a tree `T`, deleting a tree-edge `e` separates two vertices `v, w` iff `e` lies on the
unique tree path `treePath hT v w`. -/
theorem not_reachable_deleteEdges_iff_mem_treePath_edges {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (v w : V) :
    ¬(T.deleteEdges {e}).Reachable v w ↔ e ∈ (treePath hT v w).edges := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [reachable_deleteEdges_iff_exists_walk]
    push Not
    constructor
    · intro h
      exact h (treePath hT v w)
    · intro hmem p
      classical
      have hpath : p.toPath.1 = treePath hT v w := treePath_eq_of_isPath hT p.toPath.2
      have hsub : p.toPath.1.edges ⊆ p.edges := Walk.edges_toPath_subset_edges p
      rw [hpath] at hsub
      exact hsub hmem

/-- For any tree-edge `e ∈ T.edgeSet`, an edge `s(v, w)` belongs to `bond G T e` iff `G.Adj v w`
and `e` lies on the unique path `treePath hT v w`. -/
theorem mem_bond_iff_mem_treePath_edges {G T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} {v w : V} :
    s(v, w) ∈ bond G T e ↔ G.Adj v w ∧ e ∈ (treePath hT v w).edges := by
  rw [mem_bond_mk, not_reachable_deleteEdges_iff_mem_treePath_edges hT]

/-- For `hT : T.IsTree`, `e ∈ T.edgeSet`, and `f ∈ G.edgeSet`, we have
`f ∈ bond G T e ↔ e ∈ treeCycleEdges hT f`. -/
theorem mem_bond_iff_mem_treeCycleEdges {G T : SimpleGraph V} (hT : T.IsTree)
    {e f : Sym2 V} (he : e ∈ T.edgeSet) (hf : f ∈ G.edgeSet) :
    f ∈ bond G T e ↔ e ∈ treeCycleEdges hT f := by
  induction f using Sym2.ind with
  | _ v w =>
    rw [mem_bond_iff_mem_treePath_edges hT, treeCycleEdges_mk, Set.mem_insert_iff,
      Set.mem_ofPred_eq]
    have hadj : G.Adj v w := hf
    constructor
    · rintro ⟨_, hmem⟩
      exact Or.inr hmem
    · rintro (rfl | hmem)
      · have he' : T.Adj v w := he
        refine ⟨hadj, ?_⟩
        rw [treePath_of_adj hT he']
        simp
      · exact ⟨hadj, hmem⟩

/-- Every tree-edge `e` belongs to its own bond `bond G T e`. -/
theorem self_mem_bond {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) : e ∈ bond G T e := by
  rw [mem_bond_iff_mem_treeCycleEdges hT he (edgeSet_mono hTG he)]
  exact self_mem_treeCycleEdges hT e

/-- The only tree-edge in `bond G T e` is `e` itself. -/
theorem mem_bond_of_mem_treeEdgeSet_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e f : Sym2 V} (hf : f ∈ T.edgeSet) :
    f ∈ bond G T e ↔ f = e := by
  induction f using Sym2.ind with
  | _ v w =>
    have hf' : T.Adj v w := hf
    rw [mem_bond_iff_mem_treePath_edges hT, treePath_of_adj hT hf']
    constructor
    · rintro ⟨_, hmem⟩
      have heq : e = s(v, w) := by simpa using hmem
      exact heq.symm
    · rintro rfl
      exact ⟨hTG hf', by simp⟩

/-- Deleting an edge `s(a, b)` from a tree `T` partitions the vertex set into exactly two
connected components: vertices reachable from `a` and vertices reachable from `b`. -/
theorem deleteEdges_two_components {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    (hab : T.Adj a b) :
    ¬(T.deleteEdges {s(a, b)}).Reachable a b ∧
      ∀ u : V, (T.deleteEdges {s(a, b)}).Reachable a u ∨
        (T.deleteEdges {s(a, b)}).Reachable b u := by
  refine ⟨?_, ?_⟩
  · rw [← isBridge_iff]
    exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hab
  · intro u
    by_cases hmem : s(a, b) ∈ (treePath hT a u).edges
    · right
      have hp : (treePath hT a u).IsPath := treePath_isPath hT a u
      have hb_supp : b ∈ (treePath hT a u).support :=
        Walk.snd_mem_support_of_mem_edges _ hmem
      generalize treePath hT a u = p at hmem hp hb_supp
      cases p with
      | nil => simp at hmem
      | @cons _ c _ hac p' =>
        have hc : b = c := by simpa using hT.isAcyclic.eq_snd_of_adj_start hp hab hb_supp
        subst hc
        have hnotmem : s(a, b) ∉ p'.edges := by
          have hnodup := hp.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnodup
          exact hnodup.1
        rw [reachable_deleteEdges_iff_exists_walk]
        exact ⟨p', hnotmem⟩
    · left
      rw [reachable_deleteEdges_iff_exists_walk]
      exact ⟨treePath hT a u, hmem⟩

/-- Transporting `treePath` edges across a graph isomorphism. -/
theorem mem_edges_treePath_iso {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (hT : T.IsTree) (hT' : T'.IsTree) (u v : V) (e : Sym2 V) :
    e ∈ (treePath hT u v).edges ↔ Sym2.map φ e ∈ (treePath hT' (φ u) (φ v)).edges := by
  have hmap_isPath : ((treePath hT u v).map φ.toHom).IsPath :=
    (treePath_isPath hT u v).map φ.injective
  have hmap_eq : (treePath hT u v).map φ.toHom = treePath hT' (φ u) (φ v) :=
    treePath_eq_of_isPath hT' hmap_isPath
  rw [← hmap_eq, Walk.edges_map, List.mem_map]
  constructor
  · intro he
    exact ⟨e, he, rfl⟩
  · rintro ⟨e', he', heq⟩
    have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
    rw [← hinj heq]
    exact he'

/-- Transporting `treeCycleEdges` across a graph isomorphism. -/
theorem mem_treeCycleEdges_iso {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (hT : T.IsTree) (hT' : T'.IsTree) (f e : Sym2 V) :
    e ∈ treeCycleEdges hT f ↔ Sym2.map φ e ∈ treeCycleEdges hT' (Sym2.map φ f) := by
  induction f using Sym2.ind with
  | _ v w =>
    change e ∈ treeCycleEdges hT s(v, w) ↔
      Sym2.map φ e ∈ treeCycleEdges hT' s(φ v, φ w)
    rw [treeCycleEdges_mk, treeCycleEdges_mk]
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
    have hpair : s(φ v, φ w) = Sym2.map φ s(v, w) := rfl
    rw [hpair, hinj.eq_iff, mem_edges_treePath_iso φ hT hT' v w e]

private lemma sym2_map_surjective {α β : Type*} {f : α → β} (hf : Function.Surjective f) :
    Function.Surjective (Sym2.map f) := by
  intro p
  induction p using Sym2.ind with
  | _ x y =>
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    exact ⟨s(a, b), rfl⟩

/-- `capGraph` is invariant under graph isomorphism. -/
theorem capGraph_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {T : SimpleGraph V} (hT : T.IsTree) :
    let T' := T.comap φ.symm
    ∀ (hT' : T'.IsTree), capGraph G T hT = capGraph G' T' hT' := by
  intro T' hT'
  let ψ : T ≃g T' := {
    toEquiv := φ.toEquiv
    map_rel_iff' := by
      intro a b
      simp [T']
  }
  have hmap_edge : ∀ e : Sym2 V,
      e ∈ G.edgeSet \ T.edgeSet ↔ Sym2.map φ e ∈ G'.edgeSet \ T'.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      change (G.Adj a b ∧ ¬T.Adj a b) ↔ (G'.Adj (φ a) (φ b) ∧ ¬T'.Adj (φ a) (φ b))
      simp [T', φ.map_rel_iff]
  have hinter : ∀ f₁ f₂ : Sym2 V,
      treeCyclesIntersect hT f₁ f₂ ↔
        treeCyclesIntersect hT' (Sym2.map φ f₁) (Sym2.map φ f₂) := by
    intro f₁ f₂
    constructor
    · rintro ⟨e, he1, he2⟩
      exact ⟨Sym2.map φ e, (mem_treeCycleEdges_iso ψ hT hT' f₁ e).mp he1,
        (mem_treeCycleEdges_iso ψ hT hT' f₂ e).mp he2⟩
    · rintro ⟨e', he1, he2⟩
      obtain ⟨e, rfl⟩ := sym2_map_surjective φ.surjective e'
      exact ⟨e, (mem_treeCycleEdges_iso ψ hT hT' f₁ e).mpr he1,
        (mem_treeCycleEdges_iso ψ hT hT' f₂ e).mpr he2⟩
  let F : Sym2 (Sym2 V) → Sym2 (Sym2 W) := Sym2.map (Sym2.map φ)
  have hFinj : Function.Injective F :=
    Sym2.map.injective (Sym2.map.injective φ.injective)
  have himage : F '' intersectingCyclePairs G T hT = intersectingCyclePairs G' T' hT' := by
    ext p'
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hp with ⟨f₁, hf₁, f₂, hf₂, hne, hint, rfl⟩
      refine ⟨Sym2.map φ f₁, (hmap_edge f₁).mp hf₁, Sym2.map φ f₂, (hmap_edge f₂).mp hf₂, ?_,
        (hinter f₁ f₂).mp hint, rfl⟩
      intro heq
      exact hne (Sym2.map.injective φ.injective heq)
    · rintro ⟨g₁, hg₁, g₂, hg₂, hne, hint, rfl⟩
      obtain ⟨f₁, rfl⟩ := sym2_map_surjective φ.surjective g₁
      obtain ⟨f₂, rfl⟩ := sym2_map_surjective φ.surjective g₂
      refine ⟨s(f₁, f₂), ?_, rfl⟩
      refine ⟨f₁, (hmap_edge f₁).mpr hg₁, f₂, (hmap_edge f₂).mpr hg₂, ?_,
        (hinter f₁ f₂).mpr hint, rfl⟩
      rintro rfl
      exact hne rfl
  rw [capGraph, capGraph, ← himage, Set.ncard_image_of_injective _ hFinj]

/-- `intersectionNumber` is invariant under graph isomorphism. -/
theorem intersectionNumber_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    intersectionNumber G = intersectionNumber G' := by
  have hset :
      {k : ℕ | ∃ (T : SimpleGraph V) (hT : T.IsTree), T ≤ G ∧ k = capGraph G T hT} =
        {k : ℕ | ∃ (T' : SimpleGraph W) (hT' : T'.IsTree), T' ≤ G' ∧ k = capGraph G' T' hT'} := by
    ext k
    constructor
    · rintro ⟨T, hT, hTG, rfl⟩
      let T' := T.comap φ.symm
      let ψ : T ≃g T' := {
        toEquiv := φ.toEquiv
        map_rel_iff' := by
          intro a b
          simp [T']
      }
      have hT' : T'.IsTree := ψ.isTree_iff.mp hT
      have hT'G' : T' ≤ G' := by
        intro x y hxy
        have hGxy : G.Adj (φ.symm x) (φ.symm y) := hTG hxy
        simpa using φ.map_rel_iff.mpr hGxy
      exact ⟨T', hT', hT'G', capGraph_iso φ hT hT'⟩
    · rintro ⟨T', hT', hT'G', rfl⟩
      let T := T'.comap φ
      let ψ : T' ≃g T := {
        toEquiv := φ.symm.toEquiv
        map_rel_iff' := by
          intro a b
          simp [T]
      }
      have hT : T.IsTree := ψ.isTree_iff.mp hT'
      have hTG : T ≤ G := by
        intro x y hxy
        exact φ.map_rel_iff.mp (hT'G' hxy)
      exact ⟨T, hT, hTG, capGraph_iso φ.symm hT' hT⟩
  rw [intersectionNumber, intersectionNumber, hset]

/-- `cyclomaticNumber` is invariant under graph isomorphism. -/
theorem cyclomaticNumber_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    cyclomaticNumber G = cyclomaticNumber G' := by
  have hcardV : Nat.card V = Nat.card W := Nat.card_congr φ.toEquiv
  have hcardE : G.edgeSet.ncard = G'.edgeSet.ncard := by
    have himg : Sym2.map φ '' G.edgeSet = G'.edgeSet := by
      ext e'
      constructor
      · rintro ⟨e, he, rfl⟩
        induction e using Sym2.ind with
        | _ a b => exact φ.map_rel_iff.mpr he
      · intro he'
        obtain ⟨e, rfl⟩ := sym2_map_surjective φ.surjective e'
        refine ⟨e, ?_, rfl⟩
        induction e using Sym2.ind with
        | _ a b => exact φ.map_rel_iff.mp he'
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]
  rw [cyclomaticNumber, cyclomaticNumber, hcardV, hcardE]

/-- `IsNuRegular` is invariant under graph isomorphism. -/
theorem isNuRegular_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    IsNuRegular G ↔ IsNuRegular G' := by
  have hcardV : Nat.card V = Nat.card W := Nat.card_congr φ.toEquiv
  have hcyc : cyclomaticNumber G = cyclomaticNumber G' := cyclomaticNumber_iso φ
  have hdeg : ∀ v : V, (G.neighborSet v).ncard = (G'.neighborSet (φ v)).ncard := by
    intro v
    have himg : φ '' G.neighborSet v = G'.neighborSet (φ v) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact φ.map_rel_iff.mpr hx
      · intro hw
        refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
        exact φ.map_rel_iff.mp (by simpa using hw)
    rw [← himg, Set.ncard_image_of_injective _ φ.injective]
  have huniv : ∀ u : V, G.IsUniversal u ↔ G'.IsUniversal (φ u) := by
    intro u
    constructor
    · intro hu w hne
      have hne' : u ≠ φ.symm w := fun h ↦ hne (by rw [h, φ.apply_symm_apply])
      simpa using φ.map_rel_iff.mpr (hu hne')
    · intro hu v hne
      exact φ.map_rel_iff.mp (hu (fun h ↦ hne (φ.injective h)))
  constructor
  · rintro ⟨hgt, u, hu, hreg⟩
    refine ⟨hcardV ▸ hgt, φ u, (huniv u).mp hu, ?_⟩
    intro w hw
    have hne : φ.symm w ≠ u := fun h ↦ hw (by rw [← h, φ.apply_symm_apply])
    have hdegw : (G.neighborSet (φ.symm w)).ncard = (G'.neighborSet w).ncard := by
      simpa using hdeg (φ.symm w)
    rw [← hcardV, ← hcyc, ← hdegw]
    exact hreg (φ.symm w) hne
  · rintro ⟨hgt, u', hu', hreg⟩
    refine ⟨hcardV.symm ▸ hgt, φ.symm u', (huniv (φ.symm u')).mpr (by simpa using hu'), ?_⟩
    intro v hv
    have hne : φ v ≠ u' := fun h ↦ hv (by rw [← h, φ.symm_apply_apply])
    rw [hcardV, hcyc, hdeg v]
    exact hreg (φ v) hne

end BasicAPI

end Papers.arxiv_2404_17428

end
