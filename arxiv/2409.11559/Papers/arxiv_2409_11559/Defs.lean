module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2.Card

import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Decorated Trees: Core Definitions, Invariants, and Rooted Trees

This module formalizes the foundational definitions and core invariants of decorated trees under
standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

A decorated tree $\mathcal{T} = (\mathcal{V}, \mathcal{A}, \mathcal{E}, f, q)$ consists of finite
disjoint sets of vertices $\mathcal{V}$ and arrows $\mathcal{A}$ whose disjoint union carries a
tree structure (allowing the empty graph when $\mathcal{V} = \mathcal{A} = \varnothing$), such that
every arrow has valency $1$, together with an integer arrow decoration
$f : \mathcal{A} \to \mathbb{Z}$ and pairwise-coprime integer edge-endpoint decorations
$q(e, x) \in \mathbb{Z}$ satisfying $q(e, \alpha) = 1$ near arrows.

## Main declarations

* `Papers.arxiv_2409_11559.isTrail_iff_isPath_of_isAcyclic`,
  `Papers.arxiv_2409_11559.existsUnique_isTrail_iff_existsUnique_isPath`,
  `Papers.arxiv_2409_11559.existsUnique_isTrail_iff_preconnected_and_isAcyclic`:
  equivalence between unique edge-simple paths, unique vertex-simple paths, and preconnected
  acyclicity (matching `SimpleGraph.IsTree` when nonempty).
* `Papers.arxiv_2409_11559.DecoratedTree`: decorated trees on `SimpleGraph (V ⊕ A)`, with
  constructor `DecoratedTree.ofAdjDec`, valency `DecoratedTree.valency`, unique path
  `DecoratedTree.uniquePath`, zero arrows `DecoratedTree.zeroArrows`, zero cells
  `DecoratedTree.zeroCells`, and dead ends `DecoratedTree.IsDeadEnd`.
* `Papers.arxiv_2409_11559.DecoratedTree.bigQ`, `DecoratedTree.edgeDet`,
  `Papers.arxiv_2409_11559.DecoratedTree.xVal`, `DecoratedTree.xHatVal`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult`, `DecoratedTree.M`,
  `Papers.arxiv_2409_11559.DecoratedTree.arrowDir`, `DecoratedTree.pVal`,
  `Papers.arxiv_2409_11559.DecoratedTree.pStarVal`, `DecoratedTree.arrowF`,
  `Papers.arxiv_2409_11559.DecoratedTree.F`: complementary edge decorations $Q(e, x)$, edge
  determinants $\det(e)$, path-multiplicity weights $x_{v,\alpha}$ and $\hat{x}_{v,\alpha}$,
  cell multiplicities $N_v$, global multiplicity $M(\mathcal{T})$, directional sums $p(u, e)$
  and $p^*(u, e)$, and GCD invariants $F(\alpha)$ and $F(\mathcal{T})$.
* `Papers.arxiv_2409_11559.DecoratedTree.IsPseudoRoot`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsRoot`, `PseudoRootedTree`, `RootedTree`:
  pseudo-rooted and rooted decorated trees.
* `Papers.arxiv_2409_11559.emptyDecoratedTree`: the empty decorated tree.

## Source correspondence

* Graph-theoretic tree characterizations — `isTrail_iff_isPath_of_isAcyclic`,
  `existsUnique_isTrail_iff_existsUnique_isPath`,
  `existsUnique_isTrail_iff_preconnected_and_isAcyclic`, `isTree_iff_existsUnique_isTrail`
* Decorated trees, valencies, zero arrows, and dead ends — `DecoratedTree`,
  `DecoratedTree.ofAdjDec`, `DecoratedTree.valency`, `DecoratedTree.uniquePath`,
  `DecoratedTree.zeroArrows`, `DecoratedTree.IsDeadEnd`, `emptyDecoratedTree`
* Complementary edge decorations — `DecoratedTree.bigQ`, `DecoratedTree.adjBigQ`
* Edge determinants — `DecoratedTree.edgeDet`, `DecoratedTree.adjDet`
* Path incidence, weights, multiplicities, directional sums, and GCD invariants —
  `DecoratedTree.IsIncidentToPath`, `DecoratedTree.pathIncidenceDec`, `DecoratedTree.xVal`,
  `DecoratedTree.xHatVal`, `DecoratedTree.mult`, `DecoratedTree.M`, `DecoratedTree.arrowDir`,
  `DecoratedTree.pVal`, `DecoratedTree.pStarVal`, `DecoratedTree.arrowF`, `DecoratedTree.F`
* Pseudo-roots and roots — `DecoratedTree.IsPseudoRoot`, `DecoratedTree.IsRoot`,
  `PseudoRootedTree`, `RootedTree`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11559

universe u

/-! ### Edge-simple paths, vertex-simple paths, and potentially empty trees -/

section TreeEquivalences

variable {X : Type*} {G : SimpleGraph X}

/-- In an acyclic simple graph, a walk has no repeated edges (`IsTrail`) if and only if it has no
repeated vertices (`IsPath`). -/
theorem isTrail_iff_isPath_of_isAcyclic (hG : G.IsAcyclic) {x y : X} (p : G.Walk x y) :
    p.IsTrail ↔ p.IsPath :=
  ⟨fun hp ↦ (hG.isPath_iff_isChain p).mpr hp.edges_nodup.isChain,
    SimpleGraph.Walk.IsPath.isTrail⟩

/-- Existence and uniqueness of vertex-simple paths between all pairs of `0`-cells is equivalent to
preconnectedness and acyclicity (allowing the empty graph when `X` is empty). -/
theorem existsUnique_isPath_iff_preconnected_and_isAcyclic (G : SimpleGraph X) :
    (∀ x y : X, ∃! p : G.Walk x y, p.IsPath) ↔ G.Preconnected ∧ G.IsAcyclic := by
  classical
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, SimpleGraph.isAcyclic_iff_subsingleton_path.mpr fun x y ↦ ⟨?_⟩⟩
    · obtain ⟨p, _⟩ := h x y
      exact p.reachable
    · intro p q
      exact Subtype.ext ((h x y).unique p.2 q.2)
  · rintro ⟨hconn, hacyc⟩ x y
    obtain ⟨w⟩ := hconn x y
    refine ⟨w.toPath.1, w.toPath.2, fun p hp ↦ ?_⟩
    exact Subtype.ext_iff.mp ((SimpleGraph.isAcyclic_iff_subsingleton_path.mp hacyc x y).elim
      ⟨p, hp⟩ w.toPath)

/-- Existence and uniqueness of edge-simple paths (`IsTrail`) between all pairs of `0`-cells is
equivalent to preconnectedness and acyclicity. -/
theorem existsUnique_isTrail_iff_preconnected_and_isAcyclic (G : SimpleGraph X) :
    (∀ x y : X, ∃! p : G.Walk x y, p.IsTrail) ↔ G.Preconnected ∧ G.IsAcyclic := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, fun v c hc ↦ ?_⟩
    · obtain ⟨p, _⟩ := h x y
      exact p.reachable
    · have hnil : c = .nil := (h v v).unique hc.isTrail SimpleGraph.Walk.IsTrail.nil
      exact hc.ne_nil hnil
  · rintro ⟨hconn, hacyc⟩
    have hpath := (existsUnique_isPath_iff_preconnected_and_isAcyclic G).mpr ⟨hconn, hacyc⟩
    intro x y
    simpa only [isTrail_iff_isPath_of_isAcyclic hacyc] using hpath x y

/-- A simple graph has a unique edge-simple walk between every pair of `0`-cells if and only if it
has a unique vertex-simple walk between every pair of `0`-cells. -/
theorem existsUnique_isTrail_iff_existsUnique_isPath (G : SimpleGraph X) :
    (∀ x y : X, ∃! p : G.Walk x y, p.IsTrail) ↔ (∀ x y : X, ∃! p : G.Walk x y, p.IsPath) :=
  (existsUnique_isTrail_iff_preconnected_and_isAcyclic G).trans
    (existsUnique_isPath_iff_preconnected_and_isAcyclic G).symm

/-- On a nonempty `0`-cell type, unique edge-simple paths between all pairs of `0`-cells is
equivalent to `SimpleGraph.IsTree`. -/
theorem isTree_iff_existsUnique_isTrail [Nonempty X] (G : SimpleGraph X) :
    G.IsTree ↔ ∀ x y : X, ∃! p : G.Walk x y, p.IsTrail := by
  rw [SimpleGraph.isTree_iff_existsUnique_path, existsUnique_isTrail_iff_existsUnique_isPath,
    and_iff_right ‹Nonempty X›]

end TreeEquivalences

/-! ### Decorated trees, valencies, unique paths, and zero cells -/

/-- A decorated tree $\mathcal{T} = (\mathcal{V}, \mathcal{A}, \mathcal{E}, f, q)$ on finite vertex
type `V` and finite arrow type `A`. The underlying `0`-cell type `V ⊕ A` may be empty. -/
structure DecoratedTree (V A : Type u) [Fintype V] [Fintype A] where
  /-- The underlying simple graph on `0`-cells `V ⊕ A`. -/
  graph : SimpleGraph (V ⊕ A)
  /-- Every pair of `0`-cells is joined by a unique vertex-simple path. -/
  is_tree : ∀ x y : V ⊕ A, ∃! p : graph.Walk x y, p.IsPath
  /-- Every arrow has valency `1` in the underlying tree. -/
  arrow_valency_one : ∀ α : A, Set.ncard (graph.incidenceSet (.inr α)) = 1
  /-- The integer decoration on arrows. -/
  f : A → ℤ
  /-- The integer decoration `q(e, x)` on incident edge-cell pairs `(e, x)` with `x ∈ e`. -/
  q : { p : Sym2 (V ⊕ A) × (V ⊕ A) // p.1 ∈ graph.edgeSet ∧ p.2 ∈ p.1 } → ℤ
  /-- Every edge incident to an arrow has decoration `1` near that arrow. -/
  q_arrow : ∀ (e : Sym2 (V ⊕ A)) (α : A) (he : e ∈ graph.edgeSet) (hα : Sum.inr α ∈ e),
    q ⟨(e, .inr α), he, hα⟩ = 1
  /-- Distinct edges incident to a common vertex have coprime decorations near that vertex. -/
  q_coprime : ∀ (v : V) (e e' : Sym2 (V ⊕ A)) (he : e ∈ graph.edgeSet)
    (he' : e' ∈ graph.edgeSet) (hv : Sum.inl v ∈ e) (hv' : Sum.inl v ∈ e'),
    e ≠ e' → Int.gcd (q ⟨(e, .inl v), he, hv⟩) (q ⟨(e', .inl v), he', hv'⟩) = 1

namespace DecoratedTree

section Basic

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Edge decoration `q(e, x)` near an endpoint `x` of an edge `e`. -/
def incDec (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} {x : V ⊕ A}
    (he : e ∈ T.graph.edgeSet) (hx : x ∈ e) : ℤ :=
  T.q ⟨(e, x), he, hx⟩

theorem incDec_def (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} {x : V ⊕ A}
    (he : e ∈ T.graph.edgeSet) (hx : x ∈ e) :
    T.incDec he hx = T.q ⟨(e, x), he, hx⟩ :=
  rfl

/-- Edge decoration `q({x, y}, x)` near `x` along an adjacency `h : T.graph.Adj x y`. -/
def adjDec (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) : ℤ :=
  T.incDec (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left x y)

theorem adjDec_def (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.adjDec h = T.incDec (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left x y) :=
  rfl

@[ext (iff := false)]
theorem ext {T₁ T₂ : DecoratedTree V A} (hgraph : T₁.graph = T₂.graph) (hf : T₁.f = T₂.f)
    (hq : ∀ (x y : V ⊕ A) (h₁ : T₁.graph.Adj x y) (h₂ : T₂.graph.Adj x y),
      T₁.adjDec h₁ = T₂.adjDec h₂) :
    T₁ = T₂ := by
  cases T₁ with
  | mk g₁ ht₁ ha₁ f₁ q₁ hqa₁ hqc₁ =>
    cases T₂ with
    | mk g₂ ht₂ ha₂ f₂ q₂ hqa₂ hqc₂ =>
      dsimp only at hgraph hf
      subst hgraph hf
      congr
      funext ⟨⟨e, x⟩, he, hx⟩
      have hadj : g₁.Adj x (Sym2.Mem.other hx) :=
        g₁.mem_edgeSet.mp ((Sym2.other_spec hx).symm ▸ he)
      have heq := hq x (Sym2.Mem.other hx) hadj hadj
      simp only [adjDec, incDec] at heq
      have hsub : (⟨(s(x, Sym2.Mem.other hx), x), g₁.mem_edgeSet.mpr hadj,
          Sym2.mem_mk_left x _⟩ :
          { p : Sym2 (V ⊕ A) × (V ⊕ A) // p.1 ∈ g₁.edgeSet ∧ p.2 ∈ p.1 }) =
          ⟨(e, x), he, hx⟩ :=
        Subtype.ext (Prod.ext (Sym2.other_spec hx) rfl)
      exact hsub ▸ heq

@[simp, grind =]
theorem incDec_mk (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.incDec (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left x y) = T.adjDec h :=
  rfl

theorem incDec_mk_right (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.incDec (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_right x y) = T.adjDec h.symm := by
  simp only [incDec, adjDec]
  congr 1
  exact Subtype.ext (Prod.ext Sym2.eq_swap rfl)

theorem incDec_eq_adjDec_other (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} {x : V ⊕ A}
    (he : e ∈ T.graph.edgeSet) (hx : x ∈ e) :
    T.incDec he hx = T.adjDec (T.graph.mem_edgeSet.mp ((Sym2.other_spec hx).symm ▸ he)) := by
  simp only [incDec, adjDec]
  congr 1
  exact Subtype.ext (Prod.ext (Sym2.other_spec hx).symm rfl)

@[simp, grind =]
theorem incDec_inr (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} (α : A)
    (he : e ∈ T.graph.edgeSet) (hα : Sum.inr α ∈ e) :
    T.incDec he hα = 1 :=
  T.q_arrow e α he hα

@[simp, grind =]
theorem adjDec_inr (T : DecoratedTree V A) {α : A} {y : V ⊕ A} (h : T.graph.Adj (.inr α) y) :
    T.adjDec h = 1 :=
  T.incDec_inr α (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left (.inr α) y)

/-- Distinct edges incident to a vertex `v` have coprime decorations near `v`. -/
theorem gcd_incDec_eq_one (T : DecoratedTree V A) {v : V} {e e' : Sym2 (V ⊕ A)}
    (he : e ∈ T.graph.edgeSet) (he' : e' ∈ T.graph.edgeSet)
    (hv : Sum.inl v ∈ e) (hv' : Sum.inl v ∈ e') (hne : e ≠ e') :
    Int.gcd (T.incDec he hv) (T.incDec he' hv') = 1 :=
  T.q_coprime v e e' he he' hv hv' hne

/-- Distinct neighbors of a vertex `v` yield coprime edge decorations near `v`. -/
theorem gcd_adjDec_eq_one (T : DecoratedTree V A) {v : V} {y z : V ⊕ A}
    (hy : T.graph.Adj (.inl v) y) (hz : T.graph.Adj (.inl v) z) (hne : y ≠ z) :
    Int.gcd (T.adjDec hy) (T.adjDec hz) = 1 := by
  apply T.gcd_incDec_eq_one (T.graph.mem_edgeSet.mpr hy) (T.graph.mem_edgeSet.mpr hz)
    (Sym2.mem_mk_left (.inl v) y) (Sym2.mem_mk_left (.inl v) z)
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hvz, _⟩
  · exact hne rfl
  · exact hz.ne hvz

/-- Construct a `DecoratedTree` from adjacency-indexed decorations `d x y : graph.Adj x y → ℤ`. -/
noncomputable def ofAdjDec (graph : SimpleGraph (V ⊕ A))
    (is_tree : ∀ x y : V ⊕ A, ∃! p : graph.Walk x y, p.IsPath)
    (arrow_valency_one : ∀ α : A, Set.ncard (graph.incidenceSet (.inr α)) = 1)
    (f : A → ℤ)
    (d : ∀ x y : V ⊕ A, graph.Adj x y → ℤ)
    (d_arrow : ∀ (α : A) (y : V ⊕ A) (h : graph.Adj (.inr α) y), d (.inr α) y h = 1)
    (d_coprime : ∀ (v : V) (y z : V ⊕ A) (hy : graph.Adj (.inl v) y)
      (hz : graph.Adj (.inl v) z), y ≠ z → Int.gcd (d (.inl v) y hy) (d (.inl v) z hz) = 1) :
    DecoratedTree V A where
  graph := graph
  is_tree := is_tree
  arrow_valency_one := arrow_valency_one
  f := f
  q p := d p.1.2 (Sym2.Mem.other p.2.2)
    (graph.mem_edgeSet.mp ((Sym2.other_spec p.2.2).symm ▸ p.2.1))
  q_arrow _ α _ hα := d_arrow α (Sym2.Mem.other hα) _
  q_coprime v e e' _ _ hv hv' hne := by
    apply d_coprime v (Sym2.Mem.other hv) (Sym2.Mem.other hv')
    intro hother
    apply hne
    rw [← Sym2.other_spec hv, ← Sym2.other_spec hv', hother]

@[simp, grind =]
theorem ofAdjDec_graph (graph : SimpleGraph (V ⊕ A))
    (is_tree : ∀ x y : V ⊕ A, ∃! p : graph.Walk x y, p.IsPath)
    (arrow_valency_one : ∀ α : A, Set.ncard (graph.incidenceSet (.inr α)) = 1)
    (f : A → ℤ) (d : ∀ x y : V ⊕ A, graph.Adj x y → ℤ)
    (d_arrow : ∀ (α : A) (y : V ⊕ A) (h : graph.Adj (.inr α) y), d (.inr α) y h = 1)
    (d_coprime : ∀ (v : V) (y z : V ⊕ A) (hy : graph.Adj (.inl v) y)
      (hz : graph.Adj (.inl v) z), y ≠ z → Int.gcd (d (.inl v) y hy) (d (.inl v) z hz) = 1) :
    (ofAdjDec graph is_tree arrow_valency_one f d d_arrow d_coprime).graph = graph :=
  rfl

@[simp, grind =]
theorem ofAdjDec_f (graph : SimpleGraph (V ⊕ A))
    (is_tree : ∀ x y : V ⊕ A, ∃! p : graph.Walk x y, p.IsPath)
    (arrow_valency_one : ∀ α : A, Set.ncard (graph.incidenceSet (.inr α)) = 1)
    (f : A → ℤ) (d : ∀ x y : V ⊕ A, graph.Adj x y → ℤ)
    (d_arrow : ∀ (α : A) (y : V ⊕ A) (h : graph.Adj (.inr α) y), d (.inr α) y h = 1)
    (d_coprime : ∀ (v : V) (y z : V ⊕ A) (hy : graph.Adj (.inl v) y)
      (hz : graph.Adj (.inl v) z), y ≠ z → Int.gcd (d (.inl v) y hy) (d (.inl v) z hz) = 1) :
    (ofAdjDec graph is_tree arrow_valency_one f d d_arrow d_coprime).f = f :=
  rfl

@[simp, grind =]
theorem ofAdjDec_adjDec (graph : SimpleGraph (V ⊕ A))
    (is_tree : ∀ x y : V ⊕ A, ∃! p : graph.Walk x y, p.IsPath)
    (arrow_valency_one : ∀ α : A, Set.ncard (graph.incidenceSet (.inr α)) = 1)
    (f : A → ℤ) (d : ∀ x y : V ⊕ A, graph.Adj x y → ℤ)
    (d_arrow : ∀ (α : A) (y : V ⊕ A) (h : graph.Adj (.inr α) y), d (.inr α) y h = 1)
    (d_coprime : ∀ (v : V) (y z : V ⊕ A) (hy : graph.Adj (.inl v) y)
      (hz : graph.Adj (.inl v) z), y ≠ z → Int.gcd (d (.inl v) y hy) (d (.inl v) z hz) = 1)
    {x y : V ⊕ A} (h : graph.Adj x y) :
    (ofAdjDec graph is_tree arrow_valency_one f d d_arrow d_coprime).adjDec h = d x y h := by
  have hy : Sym2.Mem.other (Sym2.mem_mk_left x y) = y := by
    have hspec := Sym2.other_spec (Sym2.mem_mk_left x y)
    rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hgen : ∀ (z : V ⊕ A) (hz : graph.Adj x z), z = y → d x z hz = d x y h := by
    rintro z hz rfl
    rfl
  exact hgen _ _ hy

/-- The underlying graph of a decorated tree is preconnected. -/
theorem preconnected (T : DecoratedTree V A) : T.graph.Preconnected :=
  ((existsUnique_isPath_iff_preconnected_and_isAcyclic T.graph).mp T.is_tree).1

/-- The underlying graph of a decorated tree is acyclic. -/
theorem isAcyclic (T : DecoratedTree V A) : T.graph.IsAcyclic :=
  ((existsUnique_isPath_iff_preconnected_and_isAcyclic T.graph).mp T.is_tree).2

/-- When `V ⊕ A` is nonempty, the underlying graph of a decorated tree satisfies
`SimpleGraph.IsTree`. -/
theorem isTree_of_nonempty (T : DecoratedTree V A) (hne : Nonempty (V ⊕ A)) : T.graph.IsTree :=
  SimpleGraph.isTree_iff_existsUnique_path.mpr ⟨hne, T.is_tree⟩

/-- The valency $\delta_x$ of a `0`-cell `x` in `T`, defined as the number of incident edges. -/
noncomputable def valency (T : DecoratedTree V A) (x : V ⊕ A) : ℕ :=
  Set.ncard (T.graph.incidenceSet x)

theorem valency_def (T : DecoratedTree V A) (x : V ⊕ A) :
    T.valency x = Set.ncard (T.graph.incidenceSet x) :=
  rfl

/-- The valency of `x` equals the cardinality of its neighbor set. -/
theorem valency_eq_ncard_neighborSet (T : DecoratedTree V A) (x : V ⊕ A) :
    T.valency x = Set.ncard (T.graph.neighborSet x) := by
  classical
  exact Set.ncard_congr' (T.graph.incidenceSetEquivNeighborSet x)

@[simp, grind =]
theorem valency_inr (T : DecoratedTree V A) (α : A) : T.valency (.inr α) = 1 :=
  T.arrow_valency_one α

/-- Every arrow `α` is adjacent to a unique `0`-cell in `T`. -/
theorem existsUnique_adj_inr (T : DecoratedTree V A) (α : A) :
    ∃! x : V ⊕ A, T.graph.Adj (.inr α) x := by
  have hcard : Set.ncard (T.graph.neighborSet (.inr α)) = 1 := by
    rw [← T.valency_eq_ncard_neighborSet, T.valency_inr]
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard
  refine ⟨x, ?_, fun y hy ↦ ?_⟩
  · have hmem : x ∈ T.graph.neighborSet (.inr α) := by simp [hx]
    exact hmem
  · have hmem : y ∈ T.graph.neighborSet (.inr α) := hy
    simpa [hx] using hmem

/-- The unique `0`-cell adjacent to an arrow `α`. -/
noncomputable def arrowNeighbor (T : DecoratedTree V A) (α : A) : V ⊕ A :=
  (T.existsUnique_adj_inr α).choose

theorem arrowNeighbor_adj (T : DecoratedTree V A) (α : A) :
    T.graph.Adj (.inr α) (T.arrowNeighbor α) :=
  (T.existsUnique_adj_inr α).choose_spec.1

theorem arrowNeighbor_spec (T : DecoratedTree V A) (α : A) :
    T.graph.Adj (.inr α) (T.arrowNeighbor α) ∧
      ∀ x : V ⊕ A, T.graph.Adj (.inr α) x → x = T.arrowNeighbor α :=
  (T.existsUnique_adj_inr α).choose_spec

theorem adj_inr_iff (T : DecoratedTree V A) {α : A} {x : V ⊕ A} :
    T.graph.Adj (.inr α) x ↔ x = T.arrowNeighbor α :=
  ⟨(T.arrowNeighbor_spec α).2 x, fun h ↦ h ▸ T.arrowNeighbor_adj α⟩

/-- The unique edge $e_\alpha$ incident to an arrow `α`. -/
noncomputable def arrowEdge (T : DecoratedTree V A) (α : A) : Sym2 (V ⊕ A) :=
  s(.inr α, T.arrowNeighbor α)

theorem arrowEdge_def (T : DecoratedTree V A) (α : A) :
    T.arrowEdge α = s(.inr α, T.arrowNeighbor α) :=
  rfl

@[simp]
theorem arrowEdge_mem_edgeSet (T : DecoratedTree V A) (α : A) :
    T.arrowEdge α ∈ T.graph.edgeSet :=
  T.graph.mem_edgeSet.mpr (T.arrowNeighbor_adj α)

@[simp]
theorem inr_mem_arrowEdge (T : DecoratedTree V A) (α : A) :
    Sum.inr α ∈ T.arrowEdge α :=
  Sym2.mem_mk_left (.inr α) (T.arrowNeighbor α)

@[simp]
theorem arrowNeighbor_mem_arrowEdge (T : DecoratedTree V A) (α : A) :
    T.arrowNeighbor α ∈ T.arrowEdge α :=
  Sym2.mem_mk_right (Sum.inr α) (T.arrowNeighbor α)

/-- `arrowEdge α` is the unique edge in the incidence set of `Sum.inr α`. -/
theorem arrowEdge_spec (T : DecoratedTree V A) (α : A) :
    T.arrowEdge α ∈ T.graph.incidenceSet (.inr α) ∧
      ∀ e ∈ T.graph.incidenceSet (.inr α), e = T.arrowEdge α := by
  refine ⟨⟨T.arrowEdge_mem_edgeSet α, T.inr_mem_arrowEdge α⟩, fun e ⟨he, hα⟩ ↦ ?_⟩
  have hadj : T.graph.Adj (.inr α) (Sym2.Mem.other hα) :=
    T.graph.mem_edgeSet.mp ((Sym2.other_spec hα).symm ▸ he)
  rw [← Sym2.other_spec hα, (T.adj_inr_iff.mp hadj)]
  rfl

theorem mem_incidenceSet_inr_iff (T : DecoratedTree V A) {α : A} {e : Sym2 (V ⊕ A)} :
    e ∈ T.graph.incidenceSet (.inr α) ↔ e = T.arrowEdge α :=
  ⟨(T.arrowEdge_spec α).2 e, fun h ↦ h ▸ (T.arrowEdge_spec α).1⟩

/-- The unique path $\gamma_{x, y}$ from `x` to `y` in `T`. -/
noncomputable def uniquePath (T : DecoratedTree V A) (x y : V ⊕ A) : T.graph.Walk x y :=
  (T.is_tree x y).choose

theorem uniquePath_isPath (T : DecoratedTree V A) (x y : V ⊕ A) :
    (T.uniquePath x y).IsPath :=
  (T.is_tree x y).choose_spec.1

theorem uniquePath_eq_of_isPath (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) :
    T.uniquePath x y = p :=
  ((T.is_tree x y).choose_spec.2 p hp).symm

@[simp, grind =]
theorem uniquePath_self (T : DecoratedTree V A) (x : V ⊕ A) :
    T.uniquePath x x = .nil :=
  T.uniquePath_eq_of_isPath SimpleGraph.Walk.IsPath.nil

theorem uniquePath_adj (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.uniquePath x y = .cons h .nil :=
  T.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
    (by simp [h.ne]))

theorem uniquePath_reverse (T : DecoratedTree V A) (x y : V ⊕ A) :
    (T.uniquePath x y).reverse = T.uniquePath y x :=
  (T.uniquePath_eq_of_isPath (T.uniquePath_isPath x y).reverse).symm

theorem uniquePath_append_of_mem_support (T : DecoratedTree V A) {x y z : V ⊕ A}
    (hy : y ∈ (T.uniquePath x z).support) :
    (T.uniquePath x y).append (T.uniquePath y z) = T.uniquePath x z := by
  classical
  obtain ⟨p₁, p₂, hp₁, hp₂, heq⟩ :=
    (T.uniquePath_isPath x z).mem_support_iff_exists_append.mp hy
  rw [T.uniquePath_eq_of_isPath hp₁, T.uniquePath_eq_of_isPath hp₂, heq]

/-- Along any edge `{x, y}` and target `0`-cell `z`, either `uniquePath x z` starts with `{x, y}`
followed by `uniquePath y z`, or `uniquePath y z` starts with `{y, x}` followed by
`uniquePath x z`. -/
theorem adj_uniquePath_dichotomy (T : DecoratedTree V A) {x y : V ⊕ A}
    (h : T.graph.Adj x y) (z : V ⊕ A) :
    (T.uniquePath x z = .cons h (T.uniquePath y z) ∧
      x ∉ (T.uniquePath y z).support ∧
      s(x, y) ∈ (T.uniquePath x z).edges ∧
      s(x, y) ∉ (T.uniquePath y z).edges) ∨
    (T.uniquePath y z = .cons h.symm (T.uniquePath x z) ∧
      y ∉ (T.uniquePath x z).support ∧
      s(x, y) ∉ (T.uniquePath x z).edges ∧
      s(x, y) ∈ (T.uniquePath y z).edges) := by
  by_cases hx : x ∈ (T.uniquePath y z).support
  · right
    have happ := (T.uniquePath_append_of_mem_support hx).symm
    rw [T.uniquePath_adj h.symm, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] at happ
    have hy_not : y ∉ (T.uniquePath x z).support :=
      ((SimpleGraph.Walk.cons_isPath_iff h.symm (T.uniquePath x z)).mp
        (happ ▸ T.uniquePath_isPath y z)).2
    refine ⟨happ, hy_not, ?_, ?_⟩
    · intro hmem
      exact hy_not ((T.uniquePath x z).snd_mem_support_of_mem_edges hmem)
    · rw [happ, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
      exact List.mem_cons_self
  · left
    have hcons : (SimpleGraph.Walk.cons h (T.uniquePath y z)).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff h (T.uniquePath y z)).mpr
        ⟨T.uniquePath_isPath y z, hx⟩
    have heq := T.uniquePath_eq_of_isPath hcons
    refine ⟨heq, hx, ?_, ?_⟩
    · rw [heq, SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self
    · intro hmem
      exact hx ((T.uniquePath y z).fst_mem_support_of_mem_edges hmem)

/-- Because every arrow has valency `1`, an arrow appearing in the support of a vertex-simple path
must be one of its two endpoints. -/
theorem eq_endpoints_of_inr_mem_support (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) {α : A} (hα : Sum.inr α ∈ p.support) :
    Sum.inr α = x ∨ Sum.inr α = y := by
  classical
  by_contra! hne
  obtain ⟨p₁, p₂, hp₁, hp₂, rfl⟩ := hp.mem_support_iff_exists_append.mp hα
  have hnil₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne hne.1.symm
  have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne hne.2
  have hadj₁ : T.graph.Adj (.inr α) p₁.penultimate := (p₁.adj_penultimate hnil₁).symm
  have hadj₂ : T.graph.Adj (.inr α) p₂.snd := p₂.adj_snd hnil₂
  have heq : p₁.penultimate = p₂.snd :=
    (T.adj_inr_iff.mp hadj₁).trans (T.adj_inr_iff.mp hadj₂).symm
  have hmem₁ : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
  have hmem₂ : p₁.penultimate ∈ p₂.support.tail := heq ▸ p₂.snd_mem_tail_support hnil₂
  have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
    rw [← SimpleGraph.Walk.support_append]
    exact hp.support_nodup
  exact (List.disjoint_of_nodup_append hnodup) hmem₁ hmem₂

/-- Every interior `0`-cell of a path in `T` is a vertex in `V`. -/
theorem exists_inl_getVert_of_isPath (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) {i : ℕ} (hi₀ : 0 < i) (hi : i < p.length) :
    ∃ v : V, p.getVert i = .inl v := by
  rcases h : p.getVert i with v | α
  · exact ⟨v, rfl⟩
  · exfalso
    have hmem : Sum.inr α ∈ p.support := h ▸ p.getVert_mem_support i
    rcases T.eq_endpoints_of_inr_mem_support hp hmem with hstart | hend
    · have h0 : p.getVert i = p.getVert 0 := by simp [h, hstart]
      have hinj := List.Nodup.getElem_inj_iff hp.support_nodup
        (i := i) (j := 0) (hi := by rw [p.length_support]; omega)
        (hj := by rw [p.length_support]; omega)
      rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
      exact hi₀.ne' (hinj.mp h0)
    · have hn : p.getVert i = p.getVert p.length := by simp [h, hend]
      have hinj := List.Nodup.getElem_inj_iff hp.support_nodup
        (i := i) (j := p.length) (hi := by rw [p.length_support]; omega)
        (hj := by rw [p.length_support]; omega)
      rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
      exact hi.ne (hinj.mp hn)

/-- The finite set $\mathcal{A}_0 = \{\alpha \in \mathcal{A} \mid f(\alpha) = 0\}$ of arrows
decorated by `0`. -/
noncomputable def zeroArrows (T : DecoratedTree V A) : Finset A :=
  (Set.toFinite {α : A | T.f α = 0}).toFinset

@[simp, grind =]
theorem mem_zeroArrows {T : DecoratedTree V A} {α : A} :
    α ∈ T.zeroArrows ↔ T.f α = 0 := by
  simp [zeroArrows]

/-- The finite set $\mathcal{A} \setminus \mathcal{A}_0 = \{\alpha \in \mathcal{A} \mid
f(\alpha) \neq 0\}$ of arrows with nonzero decoration. -/
noncomputable def nonZeroArrows (T : DecoratedTree V A) : Finset A :=
  (Set.toFinite {α : A | T.f α ≠ 0}).toFinset

@[simp, grind =]
theorem mem_nonZeroArrows {T : DecoratedTree V A} {α : A} :
    α ∈ T.nonZeroArrows ↔ T.f α ≠ 0 := by
  simp [nonZeroArrows]

theorem mem_nonZeroArrows_iff_notMem_zeroArrows {T : DecoratedTree V A} {α : A} :
    α ∈ T.nonZeroArrows ↔ α ∉ T.zeroArrows := by
  simp

/-- Predicate for `0`-cells belonging to $\mathcal{V} \cup \mathcal{A}_0$. -/
def IsZeroCell (T : DecoratedTree V A) (x : V ⊕ A) : Prop :=
  match x with
  | .inl _ => True
  | .inr α => T.f α = 0

@[simp]
theorem isZeroCell_inl (T : DecoratedTree V A) (v : V) : T.IsZeroCell (.inl v) :=
  trivial

@[simp, grind =]
theorem isZeroCell_inr {T : DecoratedTree V A} {α : A} :
    T.IsZeroCell (.inr α) ↔ α ∈ T.zeroArrows := by
  simp [IsZeroCell]

theorem isZeroCell_iff {T : DecoratedTree V A} {x : V ⊕ A} :
    T.IsZeroCell x ↔ (∃ v : V, x = .inl v) ∨ ∃ α ∈ T.zeroArrows, x = .inr α := by
  cases x <;> simp

theorem ne_inr_of_isZeroCell_of_mem_nonZeroArrows {T : DecoratedTree V A} {x : V ⊕ A} {α : A}
    (hx : T.IsZeroCell x) (hα : α ∈ T.nonZeroArrows) :
    x ≠ .inr α := by
  rintro rfl
  exact T.mem_nonZeroArrows.mp hα hx

/-- The finite set $\mathcal{V} \cup \mathcal{A}_0$ of vertices and zero-decorated arrows. -/
noncomputable def zeroCells (T : DecoratedTree V A) : Finset (V ⊕ A) :=
  (Set.toFinite {x : V ⊕ A | T.IsZeroCell x}).toFinset

@[simp, grind =]
theorem mem_zeroCells {T : DecoratedTree V A} {x : V ⊕ A} :
    x ∈ T.zeroCells ↔ T.IsZeroCell x := by
  simp [zeroCells]

/-- An edge `e` of `T` is a dead end if it is incident to some arrow $\alpha \in \mathcal{A}_0$. -/
def IsDeadEnd (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : Prop :=
  e ∈ T.graph.edgeSet ∧ ∃ α ∈ T.zeroArrows, Sum.inr α ∈ e

@[simp, grind =]
theorem isDeadEnd_iff {T : DecoratedTree V A} {e : Sym2 (V ⊕ A)} :
    T.IsDeadEnd e ↔ e ∈ T.graph.edgeSet ∧ ∃ α ∈ T.zeroArrows, Sum.inr α ∈ e :=
  Iff.rfl

/-! ### Complementary edge decorations $Q(e, x)$ and edge determinants $\det(e)$ -/

/-- The complementary edge decoration $Q(e, x) = \prod_{e' \in E_x \setminus \{e\}} q(e', x)$. -/
noncomputable def bigQ (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} {x : V ⊕ A}
    (_he : e ∈ T.graph.edgeSet) (_hx : x ∈ e) : ℤ :=
  ∏ e' ∈ (Set.toFinite { e' : { e' : Sym2 (V ⊕ A) // e' ∈ T.graph.edgeSet ∧ x ∈ e' } |
    e'.1 ≠ e }).toFinset, T.incDec e'.2.1 e'.2.2

theorem bigQ_def (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} {x : V ⊕ A}
    (he : e ∈ T.graph.edgeSet) (hx : x ∈ e) :
    T.bigQ he hx =
      ∏ e' ∈ (Set.toFinite { e' : { e' : Sym2 (V ⊕ A) // e' ∈ T.graph.edgeSet ∧ x ∈ e' } |
        e'.1 ≠ e }).toFinset, T.incDec e'.2.1 e'.2.2 :=
  rfl

/-- Adjacency-indexed complementary decoration $Q(\{x, y\}, x)$ along `h : T.graph.Adj x y`. -/
noncomputable def adjBigQ (T : DecoratedTree V A) {x y : V ⊕ A} (_h : T.graph.Adj x y) : ℤ :=
  ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj x z } | z.1 ≠ y }).toFinset,
    T.adjDec z.2

theorem adjBigQ_def (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.adjBigQ h =
      ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj x z } | z.1 ≠ y }).toFinset,
        T.adjDec z.2 :=
  rfl

/-- Equivalence between `bigQ` on incident edges and `adjBigQ` on neighbors. -/
@[simp, grind =]
theorem bigQ_mk (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.bigQ (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left x y) = T.adjBigQ h := by
  simp only [bigQ, adjBigQ]
  refine Finset.prod_bij
    (fun (e' : { e' : Sym2 (V ⊕ A) // e' ∈ T.graph.edgeSet ∧ x ∈ e' }) _ ↦
      (⟨Sym2.Mem.other e'.2.2,
        T.graph.mem_edgeSet.mp ((Sym2.other_spec e'.2.2).symm ▸ e'.2.1)⟩ :
        { z : V ⊕ A // T.graph.Adj x z }))
    (fun e' he' ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_) (fun z hz ↦ ?_) (fun e' _ ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at he' ⊢
    rintro rfl
    exact he' (Sym2.other_spec e'.2.2).symm
  · apply Subtype.ext
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    rw [← Sym2.other_spec e₁.2.2, ← Sym2.other_spec e₂.2.2, hval]
  · rw [Set.Finite.mem_toFinset] at hz
    refine ⟨⟨s(x, z.1), T.graph.mem_edgeSet.mpr z.2, Sym2.mem_mk_left x z.1⟩, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hzy⟩ | ⟨hxy, _⟩
      · exact hz hzy
      · exact h.ne hxy
    · apply Subtype.ext
      dsimp only
      have hspec := Sym2.other_spec (Sym2.mem_mk_left x z.1)
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  · exact T.incDec_eq_adjDec_other e'.2.1 e'.2.2

theorem bigQ_mk_right (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.bigQ (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_right x y) = T.adjBigQ h.symm := by
  have heq : T.bigQ (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_right x y) =
      T.bigQ (T.graph.mem_edgeSet.mpr h.symm) (Sym2.mem_mk_left y x) := by
    simp only [bigQ]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext e'
    simp [Sym2.eq_swap]
  rw [heq, T.bigQ_mk]

theorem bigQ_eq_adjBigQ_other (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} {x : V ⊕ A}
    (he : e ∈ T.graph.edgeSet) (hx : x ∈ e) :
    T.bigQ he hx = T.adjBigQ (T.graph.mem_edgeSet.mp ((Sym2.other_spec hx).symm ▸ he)) := by
  have hadj : T.graph.Adj x (Sym2.Mem.other hx) :=
    T.graph.mem_edgeSet.mp ((Sym2.other_spec hx).symm ▸ he)
  rw [← T.bigQ_mk hadj]
  simp only [bigQ]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext e'
  simp [Sym2.other_spec hx]

/-- When a `0`-cell `x` has valency `1`, the complementary product $Q(e, x)$ is empty and equals
`1`. -/
theorem bigQ_eq_one_of_valency_eq_one (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} {x : V ⊕ A}
    (he : e ∈ T.graph.edgeSet) (hx : x ∈ e) (hval : T.valency x = 1) :
    T.bigQ he hx = 1 := by
  simp only [bigQ]
  apply Finset.prod_eq_one
  intro e' he'
  exfalso
  rw [Set.Finite.mem_toFinset] at he'
  obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp hval
  have h1 : e ∈ T.graph.incidenceSet x := ⟨he, hx⟩
  have h2 : e'.1 ∈ T.graph.incidenceSet x := e'.2
  rw [he₀, Set.mem_singleton_iff] at h1 h2
  exact he' (h2.trans h1.symm)

@[simp, grind =]
theorem bigQ_inr (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)} (α : A)
    (he : e ∈ T.graph.edgeSet) (hα : Sum.inr α ∈ e) :
    T.bigQ he hα = 1 :=
  T.bigQ_eq_one_of_valency_eq_one he hα (T.valency_inr α)

@[simp, grind =]
theorem adjBigQ_inr (T : DecoratedTree V A) {α : A} {y : V ⊕ A} (h : T.graph.Adj (.inr α) y) :
    T.adjBigQ h = 1 := by
  rw [← T.bigQ_mk h, T.bigQ_inr]

/-- Near any vertex $v \in \mathcal{V}$, $q(e, v)$ and $Q(e, v)$ are coprime. -/
theorem gcd_incDec_bigQ (T : DecoratedTree V A) {v : V} {e : Sym2 (V ⊕ A)}
    (he : e ∈ T.graph.edgeSet) (hv : Sum.inl v ∈ e) :
    Int.gcd (T.incDec he hv) (T.bigQ he hv) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one, bigQ]
  apply IsCoprime.prod_right
  intro e' he'
  rw [Set.Finite.mem_toFinset] at he'
  exact Int.isCoprime_iff_gcd_eq_one.mpr (T.gcd_incDec_eq_one he e'.2.1 hv e'.2.2 (Ne.symm he'))

theorem gcd_adjDec_adjBigQ (T : DecoratedTree V A) {v : V} {y : V ⊕ A}
    (h : T.graph.Adj (.inl v) y) :
    Int.gcd (T.adjDec h) (T.adjBigQ h) = 1 := by
  rw [← T.incDec_mk h, ← T.bigQ_mk h]
  exact T.gcd_incDec_bigQ (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left (.inl v) y)

/-- The determinant $\det(e) = q(e, x) q(e, y) - Q(e, x) Q(e, y)$ along an adjacency `h`. -/
noncomputable def adjDet (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) : ℤ :=
  T.adjDec h * T.adjDec h.symm - T.adjBigQ h * T.adjBigQ h.symm

theorem adjDet_def (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.adjDet h = T.adjDec h * T.adjDec h.symm - T.adjBigQ h * T.adjBigQ h.symm :=
  rfl

theorem adjDet_symm (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.adjDet h.symm = T.adjDet h := by
  have hd : T.adjDec h.symm.symm = T.adjDec h := rfl
  have hQ : T.adjBigQ h.symm.symm = T.adjBigQ h := rfl
  rw [adjDet, adjDet, hd, hQ, mul_comm (T.adjDec h.symm), mul_comm (T.adjBigQ h.symm)]

/-- The determinant $\det(e)$ of an edge $e \in \mathcal{E}$. -/
noncomputable def edgeDet (T : DecoratedTree V A) {e : Sym2 (V ⊕ A)}
    (he : e ∈ T.graph.edgeSet) : ℤ :=
  have hx : e.out.1 ∈ e := Sym2.out_fst_mem e
  T.adjDet (T.graph.mem_edgeSet.mp ((Sym2.other_spec hx).symm ▸ he))

@[simp, grind =]
theorem edgeDet_mk (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.edgeDet (T.graph.mem_edgeSet.mpr h) = T.adjDet h := by
  simp only [edgeDet]
  have hx : s(x, y).out.1 ∈ s(x, y) := Sym2.out_fst_mem s(x, y)
  have hspec := Sym2.other_spec hx
  have hadj : T.graph.Adj s(x, y).out.1 (Sym2.Mem.other hx) :=
    T.graph.mem_edgeSet.mp (hspec.symm ▸ T.graph.mem_edgeSet.mpr h)
  rcases Sym2.eq_iff.mp hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hgen : ∀ (a b : V ⊕ A) (hab : T.graph.Adj a b), a = x → b = y →
        T.adjDet hab = T.adjDet h := by
      rintro a b hab rfl rfl
      rfl
    exact hgen _ _ hadj h1 h2
  · have hgen : ∀ (a b : V ⊕ A) (hab : T.graph.Adj a b), a = y → b = x →
        T.adjDet hab = T.adjDet h.symm := by
      rintro a b hab rfl rfl
      rfl
    exact (hgen _ _ hadj h1 h2).trans (T.adjDet_symm h)

theorem edgeDet_eq_incDec_mul_sub_bigQ_mul (T : DecoratedTree V A) {x y : V ⊕ A}
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet) (heq : e = s(x, y)) :
    T.edgeDet he =
      T.incDec he (heq ▸ Sym2.mem_mk_left x y) * T.incDec he (heq ▸ Sym2.mem_mk_right x y) -
      T.bigQ he (heq ▸ Sym2.mem_mk_left x y) * T.bigQ he (heq ▸ Sym2.mem_mk_right x y) := by
  subst heq
  have h : T.graph.Adj x y := T.graph.mem_edgeSet.mp he
  rw [T.edgeDet_mk h, adjDet, T.incDec_mk h, T.incDec_mk_right h, T.bigQ_mk h, T.bigQ_mk_right h]

/-! ### Path incidence, weights $x_{v,\alpha}$ and $\hat{x}_{v,\alpha}$, multiplicities, and $F$ -/

/-- An edge `ε` of `T` is incident to a walk `p` if `ε ∉ p.edges` and `ε` contains some `0`-cell
in `p.support`. -/
def IsIncidentToPath (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y)
    (ε : Sym2 (V ⊕ A)) : Prop :=
  ε ∈ T.graph.edgeSet ∧ ε ∉ p.edges ∧ ∃ u ∈ p.support, u ∈ ε

@[simp, grind =]
theorem isIncidentToPath_iff (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y)
    (ε : Sym2 (V ⊕ A)) :
    T.IsIncidentToPath p ε ↔ ε ∈ T.graph.edgeSet ∧ ε ∉ p.edges ∧ ∃ u ∈ p.support, u ∈ ε :=
  Iff.rfl

/-- An edge incident to a path in a decorated tree meets the support of that path in a unique
`0`-cell. -/
theorem existsUnique_mem_support_of_isIncidentToPath (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) {ε : Sym2 (V ⊕ A)} (hε : T.IsIncidentToPath p ε) :
    ∃! u : V ⊕ A, u ∈ p.support ∧ u ∈ ε := by
  classical
  obtain ⟨he, hnot_edges, u, hu_supp, hu_mem⟩ := hε
  refine ⟨u, ⟨hu_supp, hu_mem⟩, fun w ⟨hw_supp, hw_mem⟩ ↦ ?_⟩
  by_contra hwu
  have hε_eq : ε = s(u, w) := by
    rw [← Sym2.other_spec hu_mem]
    have hw_other : w = Sym2.Mem.other hu_mem := by
      have hspec := Sym2.other_spec hu_mem
      rw [← hspec] at hw_mem
      rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
      · exact (hwu rfl).elim
      · rfl
    rw [hw_other]
  have hadj : T.graph.Adj u w := T.graph.mem_edgeSet.mp (hε_eq ▸ he)
  obtain ⟨p₁, p₂, hp₁, hp₂, rfl⟩ := hp.mem_support_iff_exists_append.mp hu_supp
  have hw_union : w ∈ p₁.support ∨ w ∈ p₂.support := by
    rw [SimpleGraph.Walk.support_append] at hw_supp
    rcases List.mem_append.mp hw_supp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hw_union with hw₁ | hw₂
  · have hpen : w = p₁.penultimate := T.isAcyclic.eq_penultimate_of_adj_end hp₁ hadj hw₁
    have hnil₁ : ¬p₁.Nil := by
      rintro ⟨⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw₁
      exact hwu hw₁
    have hmem_e : s(p₁.penultimate, u) ∈ p₁.edges := p₁.edge_lastDart hnil₁ ▸
      List.mem_map_of_mem (p₁.lastDart_mem_darts hnil₁)
    rw [← hpen, Sym2.eq_swap, ← hε_eq] at hmem_e
    exact hnot_edges (SimpleGraph.Walk.edges_append p₁ p₂ ▸ List.mem_append_left _ hmem_e)
  · have hsnd : w = p₂.snd := T.isAcyclic.eq_snd_of_adj_start hp₂ hadj hw₂
    have hnil₂ : ¬p₂.Nil := by
      rintro ⟨⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw₂
      exact hwu hw₂
    have hmem_e : s(u, p₂.snd) ∈ p₂.edges := p₂.edge_firstDart hnil₂ ▸
      List.mem_map_of_mem (p₂.firstDart_mem_darts hnil₂)
    rw [← hsnd, ← hε_eq] at hmem_e
    exact hnot_edges (SimpleGraph.Walk.edges_append p₁ p₂ ▸ List.mem_append_right _ hmem_e)

/-- When a path `p` in `T` has positive length, the unique `0`-cell where an incident edge `ε`
meets `p` is necessarily a vertex in `V` (since arrows have valency `1`). -/
theorem exists_inl_of_isIncidentToPath_of_not_nil (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {ε : Sym2 (V ⊕ A)}
    (hε : T.IsIncidentToPath p ε) {u : V ⊕ A} (hu_supp : u ∈ p.support) (hu_mem : u ∈ ε) :
    ∃ v : V, u = .inl v := by
  rcases u with v | α
  · exact ⟨v, rfl⟩
  · exfalso
    have hε_eq : ε = T.arrowEdge α :=
      T.mem_incidenceSet_inr_iff.mp ⟨hε.1, hu_mem⟩
    rcases T.eq_endpoints_of_inr_mem_support hp hu_supp with hstart | hend
    · subst hstart
      have hadj : T.graph.Adj (.inr α) p.snd := p.adj_snd hnil
      have he_mem : s(Sum.inr α, p.snd) ∈ p.edges :=
        p.edge_firstDart hnil ▸ List.mem_map_of_mem (p.firstDart_mem_darts hnil)
      have he_eq : s(Sum.inr α, p.snd) = T.arrowEdge α :=
        T.mem_incidenceSet_inr_iff.mp ⟨T.graph.mem_edgeSet.mpr hadj, Sym2.mem_mk_left _ _⟩
      exact hε.2.1 (hε_eq.trans he_eq.symm ▸ he_mem)
    · subst hend
      have hadj : T.graph.Adj p.penultimate (.inr α) := p.adj_penultimate hnil
      have he_mem : s(p.penultimate, Sum.inr α) ∈ p.edges :=
        p.edge_lastDart hnil ▸ List.mem_map_of_mem (p.lastDart_mem_darts hnil)
      have he_eq : s(p.penultimate, Sum.inr α) = T.arrowEdge α :=
        T.mem_incidenceSet_inr_iff.mp ⟨T.graph.mem_edgeSet.mpr hadj, Sym2.mem_mk_right _ _⟩
      exact hε.2.1 (hε_eq.trans he_eq.symm ▸ he_mem)

/-- Decoration $q(\epsilon, \gamma) = q(\epsilon, u)$ of an edge $\epsilon$ incident to a path
$\gamma$, where $u$ is the unique `0`-cell of $\gamma$ belonging to $\epsilon$. -/
noncomputable def pathIncidenceDec (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) {ε : Sym2 (V ⊕ A)} (hε : T.IsIncidentToPath p ε) : ℤ :=
  T.incDec hε.1 (T.existsUnique_mem_support_of_isIncidentToPath hp hε).choose_spec.1.2

theorem pathIncidenceDec_eq_of_mem_support (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) {ε : Sym2 (V ⊕ A)} (hε : T.IsIncidentToPath p ε)
    {u : V ⊕ A} (hu_supp : u ∈ p.support) (hu_mem : u ∈ ε) :
    T.pathIncidenceDec hp hε = T.incDec hε.1 hu_mem := by
  have heq : u = (T.existsUnique_mem_support_of_isIncidentToPath hp hε).choose :=
    (T.existsUnique_mem_support_of_isIncidentToPath hp hε).choose_spec.2 u ⟨hu_supp, hu_mem⟩
  subst heq
  rfl

/-- Path-multiplicity weight $x_{v, \alpha} = f(\alpha) \prod_{\epsilon \in E}
q(\epsilon, \gamma_{v,\alpha})$ for $v \neq \alpha$. -/
noncomputable def xVal (T : DecoratedTree V A) (v : V ⊕ A) (α : A)
    (_hne : v ≠ .inr α) : ℤ :=
  T.f α * ∏ ε ∈ (Set.toFinite
    (Set.univ : Set { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath (T.uniquePath v (.inr α)) ε }
      )).toFinset,
    T.pathIncidenceDec (T.uniquePath_isPath v (.inr α)) ε.2

theorem xVal_def (T : DecoratedTree V A) (v : V ⊕ A) (α : A) (hne : v ≠ .inr α) :
    T.xVal v α hne =
      T.f α * ∏ ε ∈ (Set.toFinite
        (Set.univ : Set { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath (T.uniquePath v (.inr α)) ε }
          )).toFinset,
        T.pathIncidenceDec (T.uniquePath_isPath v (.inr α)) ε.2 :=
  rfl

/-- Reduced path-multiplicity weight $\hat{x}_{v, \alpha} = f(\alpha) \prod_{\epsilon \in \hat{E}}
q(\epsilon, \gamma_{v,\alpha})$ for $v \neq \alpha$, excluding edges incident to `v`. -/
noncomputable def xHatVal (T : DecoratedTree V A) (v : V ⊕ A) (α : A)
    (_hne : v ≠ .inr α) : ℤ :=
  T.f α * ∏ ε ∈ (Set.toFinite
    { ε : { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath (T.uniquePath v (.inr α)) ε } |
      v ∉ ε.1 }).toFinset,
    T.pathIncidenceDec (T.uniquePath_isPath v (.inr α)) ε.2

theorem xHatVal_def (T : DecoratedTree V A) (v : V ⊕ A) (α : A) (hne : v ≠ .inr α) :
    T.xHatVal v α hne =
      T.f α * ∏ ε ∈ (Set.toFinite
        { ε : { ε : Sym2 (V ⊕ A) // T.IsIncidentToPath (T.uniquePath v (.inr α)) ε } |
          v ∉ ε.1 }).toFinset,
        T.pathIncidenceDec (T.uniquePath_isPath v (.inr α)) ε.2 :=
  rfl

@[simp, grind =]
theorem xVal_eq_zero_of_mem_zeroArrows (T : DecoratedTree V A) (v : V ⊕ A) {α : A}
    (hα : α ∈ T.zeroArrows) (hne : v ≠ .inr α) :
    T.xVal v α hne = 0 := by
  simp [xVal, T.mem_zeroArrows.mp hα]

@[simp, grind =]
theorem xHatVal_eq_zero_of_mem_zeroArrows (T : DecoratedTree V A) (v : V ⊕ A) {α : A}
    (hα : α ∈ T.zeroArrows) (hne : v ≠ .inr α) :
    T.xHatVal v α hne = 0 := by
  simp [xHatVal, T.mem_zeroArrows.mp hα]

/-- Multiplicity $N_v$ of a `0`-cell $v \in \mathcal{V} \cup \mathcal{A}$: sum of $x_{v, \alpha}$
over all $\alpha \in \mathcal{A} \setminus \mathcal{A}_0$ with $v \neq \alpha$. -/
noncomputable def mult (T : DecoratedTree V A) (v : V ⊕ A) : ℤ :=
  ∑ α ∈ (Set.toFinite { α : { α : A // v ≠ .inr α } | α.1 ∈ T.nonZeroArrows }).toFinset,
    T.xVal v α.1 α.2

theorem mult_def (T : DecoratedTree V A) (v : V ⊕ A) :
    T.mult v =
      ∑ α ∈ (Set.toFinite { α : { α : A // v ≠ .inr α } | α.1 ∈ T.nonZeroArrows }).toFinset,
        T.xVal v α.1 α.2 :=
  rfl

/-- For $v \in \mathcal{V} \cup \mathcal{A}_0$, $N_v = \sum_{\alpha \in \mathcal{A} \setminus
\mathcal{A}_0} x_{v, \alpha}$. -/
theorem mult_eq_sum_nonZeroArrows (T : DecoratedTree V A) {v : V ⊕ A} (hv : T.IsZeroCell v) :
    T.mult v =
      ∑ α ∈ T.nonZeroArrows.attach,
        T.xVal v α.1 (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hv α.2) := by
  classical
  simp only [mult]
  refine Finset.sum_bij
    (fun (α : { α : A // v ≠ .inr α }) (hα : α ∈ (Set.toFinite
      { α : { α : A // v ≠ .inr α } | α.1 ∈ T.nonZeroArrows }).toFinset) ↦
      ⟨α.1, by rw [Set.Finite.mem_toFinset] at hα; exact hα⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun α₁ h₁ α₂ h₂ heq ↦ by
      have hv : (⟨α₁.1, by rw [Set.Finite.mem_toFinset] at h₁; exact h₁⟩ :
          { a // a ∈ T.nonZeroArrows }).1 =
          (⟨α₂.1, by rw [Set.Finite.mem_toFinset] at h₂; exact h₂⟩ :
          { a // a ∈ T.nonZeroArrows }).1 := congrArg Subtype.val heq
      exact Subtype.ext hv)
    (fun α _ ↦ ⟨⟨α.1, T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hv α.2⟩,
      by rw [Set.Finite.mem_toFinset]; exact α.2, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For $v \in \mathcal{V} \cup \mathcal{A}_0$, $N_v = \sum_{\alpha \in \mathcal{A} \setminus
\{v\}} x_{v, \alpha}$. -/
theorem mult_eq_sum_all_arrows_ne (T : DecoratedTree V A) (v : V ⊕ A) :
    T.mult v =
      ∑ α ∈ (Set.toFinite (Set.univ : Set { α : A // v ≠ .inr α })).toFinset,
        T.xVal v α.1 α.2 := by
  classical
  simp only [mult]
  apply Finset.sum_subset
  · intro α _
    rw [Set.Finite.mem_toFinset]
    trivial
  · intro α _ hnot
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_nonZeroArrows_iff_notMem_zeroArrows,
      not_not] at hnot
    exact T.xVal_eq_zero_of_mem_zeroArrows v hnot α.2

/-- The multiplicity $M(\mathcal{T}) = -\sum_{v \in \mathcal{V} \cup \mathcal{A}_0}
N_v (\delta_v - 2)$ of a decorated tree $\mathcal{T}$. -/
noncomputable def M (T : DecoratedTree V A) : ℤ :=
  -∑ v ∈ T.zeroCells, T.mult v * ((T.valency v : ℤ) - 2)

theorem M_def (T : DecoratedTree V A) :
    T.M = -∑ v ∈ T.zeroCells, T.mult v * ((T.valency v : ℤ) - 2) :=
  rfl

/-- Directional arrow set $\mathcal{A}(u, e) = \{\alpha \in \mathcal{A} \setminus \mathcal{A}_0
\mid e \in \gamma_{u, \alpha}.\mathrm{edges}\}$. -/
noncomputable def arrowDir (T : DecoratedTree V A) (u : V ⊕ A) (e : Sym2 (V ⊕ A)) : Finset A :=
  (Set.toFinite { α : A | α ∈ T.nonZeroArrows ∧
    e ∈ (T.uniquePath u (.inr α)).edges }).toFinset

@[simp, grind =]
theorem mem_arrowDir {T : DecoratedTree V A} {u : V ⊕ A} {e : Sym2 (V ⊕ A)} {α : A} :
    α ∈ T.arrowDir u e ↔ α ∈ T.nonZeroArrows ∧ e ∈ (T.uniquePath u (.inr α)).edges := by
  simp [arrowDir]

theorem ne_inr_of_mem_arrowDir {T : DecoratedTree V A} {u : V ⊕ A} {e : Sym2 (V ⊕ A)} {α : A}
    (hα : α ∈ T.arrowDir u e) : u ≠ .inr α := by
  rintro rfl
  have hmem := (T.mem_arrowDir.mp hα).2
  rw [T.uniquePath_self] at hmem
  exact List.not_mem_nil hmem

/-- Complementary directional arrow set $\mathcal{A}^*(u, e) = (\mathcal{A} \setminus \mathcal{A}_0)
\setminus \mathcal{A}(u, e)$. -/
noncomputable def arrowDirCompl (T : DecoratedTree V A) (u : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    Finset A :=
  (Set.toFinite { α : A | α ∈ T.nonZeroArrows ∧
    e ∉ (T.uniquePath u (.inr α)).edges }).toFinset

@[simp, grind =]
theorem mem_arrowDirCompl {T : DecoratedTree V A} {u : V ⊕ A} {e : Sym2 (V ⊕ A)} {α : A} :
    α ∈ T.arrowDirCompl u e ↔ α ∈ T.nonZeroArrows ∧ e ∉ (T.uniquePath u (.inr α)).edges := by
  simp [arrowDirCompl]

/-- Along an edge $e = \{u, v\}$, $\mathcal{A}^*(u, e) = \mathcal{A}(v, e)$. -/
theorem arrowDirCompl_eq_arrowDir (T : DecoratedTree V A) {u v : V ⊕ A}
    (h : T.graph.Adj u v) :
    T.arrowDirCompl u s(u, v) = T.arrowDir v s(u, v) := by
  ext α
  simp only [mem_arrowDirCompl, mem_arrowDir]
  refine and_congr_right fun _ ↦ ?_
  rcases T.adj_uniquePath_dichotomy h (.inr α) with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
  · exact ⟨fun hnot ↦ (hnot h1).elim, fun hv ↦ (h2 hv).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

/-- Directional sum $p(u, e) = \sum_{\alpha \in \mathcal{A}(u, e)} \hat{x}_{u, \alpha}$ for an
edge $e$ incident to $u$. -/
noncomputable def pVal (T : DecoratedTree V A) (u : V ⊕ A) (e : Sym2 (V ⊕ A)) : ℤ :=
  ∑ α ∈ (T.arrowDir u e).attach, T.xHatVal u α.1 (T.ne_inr_of_mem_arrowDir α.2)

theorem pVal_def (T : DecoratedTree V A) (u : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    T.pVal u e =
      ∑ α ∈ (T.arrowDir u e).attach, T.xHatVal u α.1 (T.ne_inr_of_mem_arrowDir α.2) :=
  rfl

/-- Adjacency-indexed directional sum $p(u, \{u, v\})$. -/
noncomputable def adjPVal (T : DecoratedTree V A) {u v : V ⊕ A} (_h : T.graph.Adj u v) : ℤ :=
  T.pVal u s(u, v)

@[simp, grind =]
theorem pVal_mk (T : DecoratedTree V A) {u v : V ⊕ A} (h : T.graph.Adj u v) :
    T.pVal u s(u, v) = T.adjPVal h :=
  rfl

/-- Complementary directional sum $p^*(u, e) = \sum_{\alpha \in \mathcal{A}^*(u, e)}
\hat{x}_{v, \alpha}$ where $e = \{u, v\}$. -/
noncomputable def pStarVal (T : DecoratedTree V A) {u : V ⊕ A} {e : Sym2 (V ⊕ A)}
    (_he : e ∈ T.graph.edgeSet) (hu : u ∈ e) : ℤ :=
  T.pVal (Sym2.Mem.other hu) e

theorem pStarVal_def (T : DecoratedTree V A) {u : V ⊕ A} {e : Sym2 (V ⊕ A)}
    (he : e ∈ T.graph.edgeSet) (hu : u ∈ e) :
    T.pStarVal he hu = T.pVal (Sym2.Mem.other hu) e :=
  rfl

/-- Along an edge $e = \{u, v\}$, $p^*(u, e) = p(v, e)$. -/
theorem pStarVal_mk_eq_pVal (T : DecoratedTree V A) {u v : V ⊕ A} (h : T.graph.Adj u v) :
    T.pStarVal (T.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left u v) = T.pVal v s(u, v) := by
  simp only [pStarVal]
  have hy : Sym2.Mem.other (Sym2.mem_mk_left u v) = v := by
    have hspec := Sym2.other_spec (Sym2.mem_mk_left u v)
    rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  rw [hy]

theorem ne_inr_of_mem_arrowDirCompl {T : DecoratedTree V A} {u v : V ⊕ A}
    (h : T.graph.Adj u v) {α : A} (hα : α ∈ T.arrowDirCompl u s(u, v)) :
    v ≠ .inr α :=
  T.ne_inr_of_mem_arrowDir ((T.arrowDirCompl_eq_arrowDir h).symm ▸ hα)

theorem pVal_symm_eq_sum_arrowDirCompl (T : DecoratedTree V A) {u v : V ⊕ A}
    (h : T.graph.Adj u v) :
    T.pVal v s(u, v) =
      ∑ α ∈ (T.arrowDirCompl u s(u, v)).attach,
        T.xHatVal v α.1 (T.ne_inr_of_mem_arrowDirCompl h α.2) := by
  have hgen : ∀ (S₁ S₂ : Finset A) (h1 : ∀ α ∈ S₁, v ≠ .inr α)
      (h2 : ∀ α ∈ S₂, v ≠ .inr α), S₁ = S₂ →
      (∑ α ∈ S₁.attach, T.xHatVal v α.1 (h1 α.1 α.2)) =
        ∑ α ∈ S₂.attach, T.xHatVal v α.1 (h2 α.1 α.2) := by
    rintro S _ h1 h2 rfl
    rfl
  rw [pVal]
  exact hgen (T.arrowDir v s(u, v)) (T.arrowDirCompl u s(u, v))
    (fun α hα ↦ T.ne_inr_of_mem_arrowDir hα)
    (fun α hα ↦ T.ne_inr_of_mem_arrowDirCompl h hα)
    (T.arrowDirCompl_eq_arrowDir h).symm

/-- Arrow GCD invariant $F(\alpha) = \gcd(f(\alpha), p(\alpha, e_\alpha))$. -/
noncomputable def arrowF (T : DecoratedTree V A) (α : A) : ℕ :=
  Int.gcd (T.f α) (T.pVal (.inr α) (T.arrowEdge α))

theorem arrowF_def (T : DecoratedTree V A) (α : A) :
    T.arrowF α = Int.gcd (T.f α) (T.pVal (.inr α) (T.arrowEdge α)) :=
  rfl

/-- Global GCD invariant $F(\mathcal{T}) = \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0}
F(\alpha)$ of a decorated tree $\mathcal{T}$. -/
noncomputable def F (T : DecoratedTree V A) : ℤ :=
  ∑ α ∈ T.nonZeroArrows, (T.arrowF α : ℤ)

theorem F_def (T : DecoratedTree V A) :
    T.F = ∑ α ∈ T.nonZeroArrows, (T.arrowF α : ℤ) :=
  rfl

/-! ### Pseudo-roots and roots -/

/-- A vertex $v_0 \in \mathcal{V}$ is a *pseudo-root* of $\mathcal{T}$ if (i) $q(e, v_0) = 1$
for all edges $e$ incident to $v_0$, and (ii) for every $v \in \mathcal{V} \setminus \{v_0\}$,
at most one edge $e$ incident to $v$ and not in $\gamma_{v_0, v}$ satisfies $q(e, v) \neq 1$. -/
def IsPseudoRoot (T : DecoratedTree V A) (v₀ : V) : Prop :=
  (∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hv₀ : Sum.inl v₀ ∈ e),
    T.incDec he hv₀ = 1) ∧
  ∀ (v : V), v ≠ v₀ →
    ∀ (e₁ e₂ : Sym2 (V ⊕ A)) (he₁ : e₁ ∈ T.graph.edgeSet) (he₂ : e₂ ∈ T.graph.edgeSet)
      (hv₁ : Sum.inl v ∈ e₁) (hv₂ : Sum.inl v ∈ e₂),
      e₁ ∉ (T.uniquePath (.inl v₀) (.inl v)).edges →
      e₂ ∉ (T.uniquePath (.inl v₀) (.inl v)).edges →
      T.incDec he₁ hv₁ ≠ 1 → T.incDec he₂ hv₂ ≠ 1 → e₁ = e₂

theorem isPseudoRoot_iff (T : DecoratedTree V A) (v₀ : V) :
    T.IsPseudoRoot v₀ ↔
      (∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hv₀ : Sum.inl v₀ ∈ e),
        T.incDec he hv₀ = 1) ∧
      ∀ (v : V), v ≠ v₀ →
        ∀ (e₁ e₂ : Sym2 (V ⊕ A)) (he₁ : e₁ ∈ T.graph.edgeSet) (he₂ : e₂ ∈ T.graph.edgeSet)
          (hv₁ : Sum.inl v ∈ e₁) (hv₂ : Sum.inl v ∈ e₂),
          e₁ ∉ (T.uniquePath (.inl v₀) (.inl v)).edges →
          e₂ ∉ (T.uniquePath (.inl v₀) (.inl v)).edges →
          T.incDec he₁ hv₁ ≠ 1 → T.incDec he₂ hv₂ ≠ 1 → e₁ = e₂ :=
  Iff.rfl

/-- A vertex $v_0 \in \mathcal{V}$ is a *root* of $\mathcal{T}$ if it is a pseudo-root and
(iii) for every $v \in \mathcal{V} \setminus \{v_0\}$, all edges $e$ incident to $v$ and not in
$\gamma_{v_0, v}$ satisfy $q(e, v) \ge 1$. -/
def IsRoot (T : DecoratedTree V A) (v₀ : V) : Prop :=
  T.IsPseudoRoot v₀ ∧
  ∀ (v : V), v ≠ v₀ →
    ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hv : Sum.inl v ∈ e),
      e ∉ (T.uniquePath (.inl v₀) (.inl v)).edges → 1 ≤ T.incDec he hv

theorem isRoot_iff (T : DecoratedTree V A) (v₀ : V) :
    T.IsRoot v₀ ↔
      T.IsPseudoRoot v₀ ∧
      ∀ (v : V), v ≠ v₀ →
        ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hv : Sum.inl v ∈ e),
          e ∉ (T.uniquePath (.inl v₀) (.inl v)).edges → 1 ≤ T.incDec he hv :=
  Iff.rfl

theorem IsRoot.isPseudoRoot {T : DecoratedTree V A} {v₀ : V} (h : T.IsRoot v₀) :
    T.IsPseudoRoot v₀ :=
  h.1

end Basic

end DecoratedTree

/-- A decorated pseudo-rooted tree $(\mathcal{T}, v_0) \in \mathbf{DT}_{\mathrm{pr}}$. -/
structure PseudoRootedTree (V A : Type u) [Fintype V] [Fintype A] where
  /-- The underlying decorated tree. -/
  tree : DecoratedTree V A
  /-- The designated pseudo-root vertex. -/
  root : V
  /-- Proof that `root` is a pseudo-root of `tree`. -/
  is_pseudoRoot : tree.IsPseudoRoot root

/-- A decorated rooted tree $(\mathcal{T}, v_0) \in \mathbf{DT}_{\mathrm{r}}$. -/
structure RootedTree (V A : Type u) [Fintype V] [Fintype A] where
  /-- The underlying decorated tree. -/
  tree : DecoratedTree V A
  /-- The designated root vertex. -/
  root : V
  /-- Proof that `root` is a root of `tree`. -/
  is_root : tree.IsRoot root

/-- Every decorated rooted tree gives a decorated pseudo-rooted tree. -/
def RootedTree.toPseudoRootedTree {V A : Type u} [Fintype V] [Fintype A]
    (T : RootedTree V A) : PseudoRootedTree V A where
  tree := T.tree
  root := T.root
  is_pseudoRoot := T.is_root.isPseudoRoot

@[simp]
theorem RootedTree.toPseudoRootedTree_tree {V A : Type u} [Fintype V] [Fintype A]
    (T : RootedTree V A) : T.toPseudoRootedTree.tree = T.tree :=
  rfl

@[simp]
theorem RootedTree.toPseudoRootedTree_root {V A : Type u} [Fintype V] [Fintype A]
    (T : RootedTree V A) : T.toPseudoRootedTree.root = T.root :=
  rfl

/-! ### Empty decorated tree -/

/-- The empty decorated tree with $\mathcal{V} = \varnothing$ and $\mathcal{A} = \varnothing$. -/
noncomputable def emptyDecoratedTree : DecoratedTree Empty Empty :=
  DecoratedTree.ofAdjDec ⊥
    (fun x ↦ by cases x with | inl v => exact v.elim | inr α => exact α.elim)
    (fun α ↦ α.elim)
    (fun α ↦ α.elim)
    (fun x _ _ ↦ by cases x with | inl v => exact v.elim | inr α => exact α.elim)
    (fun α ↦ α.elim)
    (fun v ↦ v.elim)

@[simp]
theorem emptyDecoratedTree_M : emptyDecoratedTree.M = 0 := by
  rw [DecoratedTree.M]
  have hemp : emptyDecoratedTree.zeroCells = ∅ := by
    ext x
    cases x with
    | inl v => exact v.elim
    | inr α => exact α.elim
  simp [hemp]

@[simp]
theorem emptyDecoratedTree_F : emptyDecoratedTree.F = 0 := by
  rw [DecoratedTree.F]
  have hemp : emptyDecoratedTree.nonZeroArrows = ∅ := by
    ext α
    exact α.elim
  simp [hemp]

end Papers.arxiv_2409_11559
