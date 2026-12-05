module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Hui Lei,
   Anders Yeo, Yacong Zhou, "Number of Subgraphs and Their Converses in Tournaments and New
   Digraph Polynomials", arXiv:2407.17051, https://arxiv.org/abs/2407.17051v1, DOI:
   https://doi.org/10.1002/jgt.23257. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Tree, Cycle, Branching, and Diameter-Bounded Tree Infrastructure

This module develops pure graph-theoretic and digraph-theoretic structural infrastructure for
`arXiv:2407.17051v1`, building on `Digraph.OutForest`, `Digraph.Tournament`,
`SimpleGraph.TreeGluing`, `SimpleGraph.TreeSplitting`,
`TauCeti.Combinatorics.SimpleGraph.PathGraph`, and `Mathlib.Combinatorics.SimpleGraph.Girth`:

1. **Out-branchings and in-branchings**: `IsOutBranching`, `IsInBranching`, out-forest and
   orientation compatibility (`IsOutBranching.isOrientationOf`, `IsOutBranching.isOutForest`),
   degree and source/sink identities, existence of a rooted out-branching on any finite tree
   (`isTree_exists_isOutBranching_of_root`), and the 3-leaf lower bound for finite trees with
   `3 ≤ G.maxDegree` (`isTree_three_le_card_leaves_of_three_le_maxDegree`).
2. **Shortest induced cycles and strong tournaments**: extraction of a chordless shortest cycle of
   length `g < Fintype.card V` in any finite cyclic graph with `3 ≤ G.maxDegree`
   (`exists_shortest_isCycle_equiv`), and the explicit strongly connected tournament on `Fin g`
   (`strongTournamentFin`).
3. **Diameter-bounded tree structure**: finiteness of tree diameter (`isTree_ediam_ne_top`,
   `isTree_natCast_diam_eq_ediam`), star characterization for `G.diam ≤ 2`
   (`isTree_exists_eq_starGraph_of_diam_le_two`, `isTree_not_isPath_of_diam_le_two_imp_star`), and
   double-star decomposition and maximum-degree lower bound for `G.diam = 3`
   (`isTree_exists_doubleStar_decomposition_of_diam_eq_three`,
   `isTree_three_le_max_degree_of_diam_eq_three_not_isPath`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17051`:

- `IsOutBranching`, `isOutBranching_def`, `isOutBranching_iff`
- `IsInBranching`, `isInBranching_def`, `isInBranching_iff`, `isOutBranching_reverse_iff`,
  `isInBranching_reverse_iff`
- `IsOutBranching.isOriented`, `IsOutBranching.isTree`, `IsOutBranching.inDegree_root`,
  `IsOutBranching.inDegree_eq_one`, `IsOutBranching.isOrientationOf`, `IsOutBranching.isOutForest`,
  `IsOutBranching.outDegree_eq_degree_of_ne`, `IsOutBranching.outDegree_root_eq`,
  `IsOutBranching.isSource_iff`, `IsOutBranching.isSink_iff_degree_eq_one`
- `isTree_exists_isOutBranching_of_root`, `isTree_three_le_card_leaves_of_three_le_maxDegree`
- `exists_shortest_isCycle_equiv`
- `strongTournamentFin`, `strongTournamentFin_def`, `instDecidableRelStrongTournamentFinAdj`,
  `strongTournamentFin_adj`, `isTournament_strongTournamentFin`, `strongTournamentFin_adj_succ`,
  `strongTournamentFin_adj_of_succ`, `strongTournamentFin_adj_last_zero`,
  `strongTournamentFin_adj_of_last_zero`, `isStronglyConnected_strongTournamentFin`
- `isTree_ediam_ne_top`, `isTree_natCast_diam_eq_ediam`,
  `isTree_exists_eq_starGraph_of_diam_le_two`, `isTree_not_isPath_of_diam_le_two_imp_star`,
  `isTree_exists_doubleStar_decomposition_of_diam_eq_three`,
  `isTree_three_le_max_degree_of_diam_eq_three_not_isPath`
- Non-vacuity and sharpness witnesses: `isOutBranching_outStarFinThree`,
  `not_isOutBranching_outStarFinThree_one`, `isInBranching_reverse_outStarFinThree`,
  `three_le_card_leaves_clawGraph_three`, `exists_shortest_isCycle_equiv_complete_four`,
  `isStronglyConnected_strongTournamentFin_three`,
  `not_isStronglyConnected_strongTournamentFin_two`, `not_isPath_clawGraph_three`,
  `diam_quartetTree_eq_three`

## Source correspondence

- `main.tex` (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`):
  - Section 3, proof of `\label{Thm:1}` (lines 307-314): tree leaf lower bound, rooted
    out-branching from a leaf, shortest induced cycle of length `< n`, and strong tournament `T_0`.
  - Section 4, `\label{star}` and `\label{doublestar}` (lines 316-388): star/path dichotomy for
    trees of diameter `≤ 2` and central-edge double-star decomposition for trees of diameter `3`.
  - Section 5, out-branching / in-branching definitions (lines 401-402): `IsOutBranching`
    and `IsInBranching`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17051

section Branchings

open Digraph

variable {V : Type*}

/-- An *out-branching* rooted at `r` on a finite vertex type `V` is an oriented digraph whose
inclusive underlying simple graph is a tree, in which `r` has in-degree `0` and every other vertex
has in-degree `1`. -/
def IsOutBranching [Fintype V] (D : Digraph V) (r : V) : Prop :=
  D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree ∧ D.inDegree r = 0 ∧
    ∀ v : V, v ≠ r → D.inDegree v = 1

/-- Definitional unfolding of `IsOutBranching`. -/
lemma isOutBranching_def [Fintype V] (D : Digraph V) (r : V) :
    IsOutBranching D r = (D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree ∧ D.inDegree r = 0 ∧
      ∀ v : V, v ≠ r → D.inDegree v = 1) :=
  rfl

/-- Characterization of `IsOutBranching`. -/
@[simp, grind =]
theorem isOutBranching_iff [Fintype V] {D : Digraph V} {r : V} :
    IsOutBranching D r ↔ D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree ∧ D.inDegree r = 0 ∧
      ∀ v : V, v ≠ r → D.inDegree v = 1 :=
  .rfl

/-- An *in-branching* rooted at `r` is a digraph whose converse `D.reverse` is an out-branching
rooted at `r`. -/
def IsInBranching [Fintype V] (D : Digraph V) (r : V) : Prop :=
  IsOutBranching D.reverse r

/-- Definitional unfolding of `IsInBranching`. -/
lemma isInBranching_def [Fintype V] (D : Digraph V) (r : V) :
    IsInBranching D r = IsOutBranching D.reverse r :=
  rfl

/-- `D.reverse` is an out-branching rooted at `r` if and only if `D` is an in-branching rooted at
`r`. -/
theorem isOutBranching_reverse_iff [Fintype V] {D : Digraph V} {r : V} :
    IsOutBranching D.reverse r ↔ IsInBranching D r :=
  .rfl

/-- `D.reverse` is an in-branching rooted at `r` if and only if `D` is an out-branching rooted at
`r`. -/
theorem isInBranching_reverse_iff [Fintype V] {D : Digraph V} {r : V} :
    IsInBranching D.reverse r ↔ IsOutBranching D r := by
  rw [isInBranching_def, reverse_reverse]

/-- Characterization of `IsInBranching` via out-degrees. -/
@[simp, grind =]
theorem isInBranching_iff [Fintype V] {D : Digraph V} {r : V} :
    IsInBranching D r ↔ D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree ∧ D.outDegree r = 0 ∧
      ∀ v : V, v ≠ r → D.outDegree v = 1 := by
  rw [isInBranching_def, isOutBranching_iff, isOriented_reverse_iff,
    toSimpleGraphInclusive_reverse, inDegree_reverse]
  simp only [inDegree_reverse]

/-- Every out-branching is an oriented (asymmetric) digraph. -/
theorem IsOutBranching.isOriented [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) : D.IsOriented :=
  h.1

/-- The inclusive underlying simple graph of an out-branching is a tree. -/
theorem IsOutBranching.isTree [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) : D.toSimpleGraphInclusive.IsTree :=
  h.2.1

/-- The root of an out-branching has in-degree `0`. -/
theorem IsOutBranching.inDegree_root [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) : D.inDegree r = 0 :=
  h.2.2.1

/-- Every non-root vertex of an out-branching has in-degree `1`. -/
theorem IsOutBranching.inDegree_eq_one [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) {v : V} (hv : v ≠ r) : D.inDegree v = 1 :=
  h.2.2.2 v hv

/-- Every out-branching is an orientation of its inclusive underlying simple graph. -/
theorem IsOutBranching.isOrientationOf [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) : D.IsOrientationOf D.toSimpleGraphInclusive :=
  isOrientationOf_iff.mpr ⟨h.1, rfl⟩

private lemma adj_toSimpleGraphInclusive_of_adj {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {u w : V} (h : D.Adj u w) : D.toSimpleGraphInclusive.Adj u w := by
  rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨hloop.ne_of_adj h, .inl h⟩

private def arrowWalkToSimpleWalk {V : Type*} {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk D.AdjHom x y → D.toSimpleGraphInclusive.Walk x y
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleWalk hloop p).concat (adj_toSimpleGraphInclusive_of_adj hloop e.down)

private lemma arrowWalkToSimpleWalk_support {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToSimpleWalk hloop p).support = TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p := by
  intro y p
  induction p with
  | nil => rfl
  | @cons u w p e ih =>
    have hcons : (arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e)).support =
        ((arrowWalkToSimpleWalk hloop p).concat
          (adj_toSimpleGraphInclusive_of_adj hloop e.down)).support := rfl
    rw [hcons, SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma arrowWalkToSimpleWalk_length {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToSimpleWalk hloop p).length = TauCeti.ArrowWalk.length (Q := D.AdjHom) p := by
  intro y p
  induction p with
  | nil => rfl
  | @cons u w p e ih =>
    have hcons : (arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e)).length =
        ((arrowWalkToSimpleWalk hloop p).concat
          (adj_toSimpleGraphInclusive_of_adj hloop e.down)).length := rfl
    rw [hcons, SimpleGraph.Walk.length_concat, ih]
    rfl

private lemma isAcyclic_of_isOriented_and_isAcyclic_toSimpleGraphInclusive {V : Type*}
    {D : Digraph V} (hor : D.IsOriented) (hacyc : D.toSimpleGraphInclusive.IsAcyclic) :
    D.IsAcyclic := by
  rw [isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  have hc_pos : 0 < c.length := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
  have hc_nodup : c.vertices.tail.Nodup := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.2
  have hloop : D.IsLoopless := hor.isLoopless
  let w : D.toSimpleGraphInclusive.Walk v v := arrowWalkToSimpleWalk hloop c
  have hw_supp : w.support = c.vertices := arrowWalkToSimpleWalk_support hloop c
  have hw_len : w.length = c.length := arrowWalkToSimpleWalk_length hloop c
  have hw_ne_nil : ¬ w.Nil := by rw [← SimpleGraph.Walk.length_eq_zero_iff, hw_len]; omega
  have hw_tail_nodup : w.support.tail.Nodup := hw_supp ▸ hc_nodup
  have hw_three_le : 3 ≤ w.length := by
    rw [hw_len]
    cases c with
    | nil => exact (Nat.lt_irrefl 0 hc_pos).elim
    | @cons u _ p e =>
      cases p with
      | nil => exact (hloop v e.down).elim
      | @cons x _ q f =>
        cases q with
        | nil => exact (hor f.down e.down).elim
        | @cons y _ r g =>
          have h3 : TauCeti.ArrowWalk.length (Q := D.AdjHom)
              (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons r g) f) e) =
              TauCeti.ArrowWalk.length (Q := D.AdjHom) r + 1 + 1 + 1 := rfl
          change 3 ≤ TauCeti.ArrowWalk.length (Q := D.AdjHom)
            (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons r g) f) e)
          omega
  have hw_tail_path : w.tail.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by rwa [w.support_tail_of_not_nil hw_ne_nil])
  exact hacyc w (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨hw_tail_path, hw_three_le⟩)

/-- Every finite out-branching is an out-forest (`Digraph.IsOutForest`). -/
theorem IsOutBranching.isOutForest [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) : D.IsOutForest := by
  refine isOutForest_iff_isAcyclic_and_inDegree_le_one.mpr ⟨?_, fun v ↦ ?_⟩
  · exact isAcyclic_of_isOriented_and_isAcyclic_toSimpleGraphInclusive h.1 h.2.1.isAcyclic
  · by_cases hv : v = r
    · subst hv; rw [h.inDegree_root]; exact Nat.zero_le 1
    · rw [h.inDegree_eq_one hv]

/-- At any non-root vertex `v ≠ r` of an out-branching orienting `G`, `D.outDegree v + 1 =
G.degree v`. -/
theorem IsOutBranching.outDegree_eq_degree_of_ne [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : D.IsOrientationOf G) {v : V} (hv : v ≠ r) :
    D.outDegree v + 1 = G.degree v := by
  have hsum := hG.outDegree_add_inDegree v
  rw [h.inDegree_eq_one hv] at hsum
  exact hsum

/-- At the root `r` of an out-branching orienting `G`, `D.outDegree r = G.degree r`. -/
theorem IsOutBranching.outDegree_root_eq [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : D.IsOrientationOf G) :
    D.outDegree r = G.degree r := by
  have hsum := hG.outDegree_add_inDegree r
  rw [h.inDegree_root, add_zero] at hsum
  exact hsum

/-- In an out-branching rooted at `r`, `r` is the unique source. -/
theorem IsOutBranching.isSource_iff [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) {v : V} :
    D.IsSource v ↔ v = r := by
  rw [isSource_iff_inDegree_eq_zero]
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ h.inDegree_root⟩
  by_contra hne
  have h1 := h.inDegree_eq_one hne
  omega

/-- A non-root vertex `v ≠ r` in an out-branching orienting `G` is a sink if and only if
`G.degree v = 1`. -/
theorem IsOutBranching.isSink_iff_degree_eq_one [Fintype V] {D : Digraph V} {r : V}
    (h : IsOutBranching D r) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : D.IsOrientationOf G) {v : V} (hv : v ≠ r) :
    D.IsSink v ↔ G.degree v = 1 := by
  rw [isSink_iff_outDegree_eq_zero]
  have hdeg := h.outDegree_eq_degree_of_ne hG hv
  omega

end Branchings

section TreeOutBranchingAndLeaves

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite tree `G` admits an orientation `D` that is an out-branching rooted at any chosen
vertex `r : V`. -/
theorem isTree_exists_isOutBranching_of_root [Fintype V] (hT : G.IsTree) (r : V) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ IsOutBranching D r := by
  classical
  let D : Digraph V := ⟨fun x y ↦ G.Adj x y ∧ G.dist r x < G.dist r y⟩
  have horiented : D.IsOriented := fun x y ⟨_, hxy⟩ ⟨_, hyx⟩ ↦ lt_asymm hxy hyx
  have hgraph : D.toSimpleGraphInclusive = G := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun hadj ↦ ?_⟩
    refine ⟨hadj.ne, ?_⟩
    rcases hT.dist_eq_dist_add_one_of_adj r hadj with h1 | h2
    · exact .inr ⟨hadj.symm, by omega⟩
    · exact .inl ⟨hadj, by omega⟩
  have horient : D.IsOrientationOf G := Digraph.isOrientationOf_iff.mpr ⟨horiented, hgraph⟩
  have hroot : D.inDegree r = 0 := by
    rw [Digraph.inDegree_eq_zero_iff]
    intro u ⟨_, hlt⟩
    rw [dist_self] at hlt
    exact Nat.not_lt_zero _ hlt
  have hnonroot : ∀ v : V, v ≠ r → D.inDegree v = 1 := by
    intro v hv
    obtain ⟨w, hw, huniq⟩ := hT.existsUnique_parent r hv
    have hin : D.inNeighborSet v = {w} := by
      ext u
      rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨huv, hlt⟩ ↦ huniq u ?_, fun hu ↦ ?_⟩
      · dsimp only
        rw [hT.isChild_iff_adj_and_dist_eq]
        refine ⟨huv, ?_⟩
        rcases hT.dist_eq_dist_add_one_of_adj r huv with h1 | h2 <;> omega
      · subst hu
        obtain ⟨hadj, hdist⟩ := (hT.isChild_iff_adj_and_dist_eq).mp hw
        exact ⟨hadj, by omega⟩
    rw [Digraph.inDegree_def, hin, Set.ncard_singleton]
  refine ⟨D, horient, isOutBranching_iff.mpr ⟨horiented, ?_, hroot, hnonroot⟩⟩
  rwa [hgraph]

private lemma mem_bridgeReachSet_of_adj_of_ne (hT : G.IsTree) {c y x z : V}
    (hcy : G.Adj c y) (hx : x ∈ G.bridgeReachSet y c) (hxy : x ≠ y) (hxz : G.Adj x z) :
    z ∈ G.bridgeReachSet y c := by
  have hbr : G.IsBridge s(c, y) := hT.isBridge_of_adj hcy
  have hxc : x ≠ c := fun h ↦ hbr.notMem_bridgeReachSet_swap (h ▸ hx)
  have hne : s(x, z) ≠ s(y, c) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hxc h1
  exact (hxz.mem_bridgeReachSet_iff hne).mp hx

private lemma degree_induce_bridgeReachSet_eq [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) {c y x : V} (hcy : G.Adj c y) (hx : x ∈ G.bridgeReachSet y c) (hxy : x ≠ y)
    [Fintype (G.bridgeReachSet y c)] [DecidableRel (G.induce (G.bridgeReachSet y c)).Adj] :
    (G.induce (G.bridgeReachSet y c)).degree ⟨x, hx⟩ = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ ↦ z.1)
    (fun z hz ↦ (mem_neighborFinset G x z.1).mpr
      ((mem_neighborFinset (G.induce (G.bridgeReachSet y c)) ⟨x, hx⟩ z).mp hz))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  have hxw : G.Adj x w := (mem_neighborFinset _ _ _).mp hw
  have hwS : w ∈ G.bridgeReachSet y c := mem_bridgeReachSet_of_adj_of_ne hT hcy hx hxy hxw
  exact ⟨⟨w, hwS⟩, (mem_neighborFinset _ _ _).mpr hxw, rfl⟩

/-- Every finite tree with maximum degree at least `3` has at least `3` leaves. -/
theorem isTree_three_le_card_leaves_of_three_le_maxDegree [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (hΔ : 3 ≤ G.maxDegree) :
    3 ≤ G.leaves.card := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨c, hc⟩ := G.exists_maximal_degree_vertex
  have hdegc : 3 ≤ (G.neighborFinset c).card := by
    rw [card_neighborFinset_eq_degree, ← hc]
    exact hΔ
  have hleaf_in_branch : ∀ y ∈ G.neighborFinset c, ∃ l ∈ G.leaves, l ∈ G.bridgeReachSet y c := by
    intro y hy
    have hcy : G.Adj c y := (mem_neighborFinset G c y).mp hy
    let S : Set V := G.bridgeReachSet y c
    let _ : Fintype S := Fintype.ofFinite S
    by_cases hcard : Fintype.card S ≤ 1
    · refine ⟨y, mem_leaves_iff.mpr (degree_eq_one_iff_existsUnique_adj.mpr ?_),
        G.self_mem_bridgeReachSet y c⟩
      refine ⟨c, hcy.symm, fun z hyz ↦ ?_⟩
      by_contra hzc
      have hne : s(y, z) ≠ s(y, c) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hzc h2
        · exact hcy.ne h1.symm
      have hzS : z ∈ S := (hyz.mem_bridgeReachSet_iff hne).mp (G.self_mem_bridgeReachSet y c)
      have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard
      have heq : (⟨z, hzS⟩ : S) = ⟨y, G.self_mem_bridgeReachSet y c⟩ := Subsingleton.elim _ _
      exact hyz.ne (Subtype.ext_iff.mp heq).symm
    · have h2 : 2 ≤ Fintype.card S := by omega
      have hTS : (G.induce S).IsTree := hT.isTree_induce_bridgeReachSet y c
      have h2leaves : 2 ≤ (G.induce S).leaves.card := hTS.two_le_card_leaves h2
      have hex : ∃ l ∈ (G.induce S).leaves, l ≠ ⟨y, G.self_mem_bridgeReachSet y c⟩ := by
        by_contra hno
        push Not at hno
        have hsub : (G.induce S).leaves ⊆ ({⟨y, G.self_mem_bridgeReachSet y c⟩} : Finset S) :=
          fun l hl ↦ Finset.mem_singleton.mpr (hno l hl)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      obtain ⟨l, hl_mem, hl_ne⟩ := hex
      have hl_ne_val : l.1 ≠ y := fun h ↦ hl_ne (Subtype.ext h)
      have hdeg_eq : (G.induce S).degree l = G.degree l.1 := by
        simpa using degree_induce_bridgeReachSet_eq hT hcy l.2 hl_ne_val
      refine ⟨l.1, mem_leaves_iff.mpr ?_, l.2⟩
      rw [← hdeg_eq]
      exact mem_leaves_iff.mp hl_mem
  let pick : V → V := fun y ↦
    if hy : y ∈ G.neighborFinset c then (hleaf_in_branch y hy).choose else y
  have hpick_leaf : ∀ y ∈ G.neighborFinset c, pick y ∈ G.leaves := by
    intro y hy
    simp only [pick, hy, ↓reduceDIte]
    exact (hleaf_in_branch y hy).choose_spec.1
  have hpick_mem : ∀ y ∈ G.neighborFinset c, pick y ∈ G.bridgeReachSet y c := by
    intro y hy
    simp only [pick, hy, ↓reduceDIte]
    exact (hleaf_in_branch y hy).choose_spec.2
  have hpick_inj : Set.InjOn pick (G.neighborFinset c : Set V) := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet c
      (i := ⟨y₁, (mem_neighborFinset G c y₁).mp (Finset.mem_coe.mp hy₁)⟩)
      (j := ⟨y₂, (mem_neighborFinset G c y₂).mp (Finset.mem_coe.mp hy₂)⟩)
      (fun h ↦ hne (congrArg Subtype.val h))
    exact Set.disjoint_left.mp hdisj
      (hpick_mem y₁ (Finset.mem_coe.mp hy₁)) (heq ▸ hpick_mem y₂ (Finset.mem_coe.mp hy₂))
  exact hdegc.trans (Finset.card_le_card_of_injOn pick hpick_leaf hpick_inj)

end TreeOutBranchingAndLeaves

section ShortestCycle

open SimpleGraph

variable {V : Type*}

private lemma girthCycle_adj_iff {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (hglen : G.girth = c.length) (i j : Fin G.girth) :
    G.Adj (c.getVert i.val) (c.getVert j.val) ↔
      (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
        (i.val = 0 ∧ j.val = G.girth - 1) ∨ (j.val = 0 ∧ i.val = G.girth - 1)) := by
  have hclen : c.length = G.girth := hglen.symm
  constructor
  · intro hadj
    have hij_ne : i.val ≠ j.val := fun heq ↦ hadj.ne (congrArg (fun k : Fin G.girth ↦
      c.getVert k.val) (Fin.ext heq))
    wlog hij : i.val < j.val generalizing i j
    · have hji : j.val < i.val := by omega
      rcases this j i hadj.symm hij_ne.symm hji with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr ⟨h3, h4⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))
    by_cases hsucc : j.val = i.val + 1
    · exact Or.inl hsucc
    by_cases hwrap : i.val = 0 ∧ j.val = G.girth - 1
    · exact Or.inr (Or.inr (Or.inl hwrap))
    exfalso
    have hj_lt : j.val < c.length := by omega
    have h2 : 2 ≤ j.val - i.val := by omega
    have hlt_g : j.val - i.val + 1 < G.girth := by omega
    have htake_path : (c.take j.val).IsPath := hc.isPath_take hj_lt
    have hdrop_path : ((c.take j.val).drop i.val).IsPath := htake_path.drop i.val
    have hstart : (c.take j.val).getVert i.val = c.getVert i.val := by
      simp [Walk.take_getVert, Nat.min_eq_right hij.le]
    let p : G.Walk (c.getVert i.val) (c.getVert j.val) :=
      ((c.take j.val).drop i.val).copy hstart rfl
    have hp : p.IsPath := by simpa [p] using hdrop_path
    have hp_len : p.length = j.val - i.val := by
      simp [p, Walk.length_copy, Walk.drop_length, Walk.take_length,
        Nat.min_eq_left hj_lt.le]
    have hnot_mem : s(c.getVert j.val, c.getVert i.val) ∉ p.edges := by
      intro hmem
      rw [Sym2.eq_swap] at hmem
      have hlen1 := hp.length_eq_one_of_mem_edges hmem
      omega
    have hcyc' : (Walk.cons hadj.symm p).IsCycle :=
      Path.cons_isCycle ⟨p, hp⟩ hadj.symm hnot_mem
    have hgle := hcyc'.girth_le_length
    have hclen' : (Walk.cons hadj.symm p).length = j.val - i.val + 1 := by
      rw [Walk.length_cons, hp_len]
    omega
  · rintro (h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    · have hilt : i.val < c.length := by omega
      have hadj := c.adj_getVert_succ hilt
      simpa [h1] using hadj
    · have hjlt : j.val < c.length := by omega
      have hadj := c.adj_getVert_succ hjlt
      exact (by simpa [h2] using hadj : G.Adj (c.getVert j.val) (c.getVert i.val)).symm
    · have h0 : c.getVert i.val = v := by simp [h3]
      have hlast : c.getVert j.val = c.penultimate := by simp [h4, hclen, Walk.penultimate]
      rw [h0, hlast]
      exact (c.adj_penultimate hc.not_nil).symm
    · have h0 : c.getVert j.val = v := by simp [h3]
      have hlast : c.getVert i.val = c.penultimate := by simp [h4, hclen, Walk.penultimate]
      rw [h0, hlast]
      exact c.adj_penultimate hc.not_nil

private lemma exists_notMem_range_of_three_le_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {g : ℕ} (hg : 3 ≤ g) (hΔ : 3 ≤ G.maxDegree) (f : Fin g → V)
    (hf_adj : ∀ i j : Fin g, G.Adj (f i) (f j) ↔
      (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
        (i.val = 0 ∧ j.val = g - 1) ∨ (j.val = 0 ∧ i.val = g - 1))) :
    ∃ w : V, w ∉ Set.range f := by
  classical
  have : Nonempty V := ⟨f ⟨0, by omega⟩⟩
  obtain ⟨u, hu_max⟩ := G.exists_maximal_degree_vertex
  have hdegu : 3 ≤ (G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree, ← hu_max]
    exact hΔ
  by_cases hu_mem : u ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hu_mem
    let S : Finset (Fin g) := Finset.univ.filter fun j ↦ G.Adj (f i) (f j)
    have hS_le : S.card ≤ 2 := by
      let j1 : Fin g := ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩
      let j2 : Fin g := ⟨(i.val + g - 1) % g, Nat.mod_lt _ (by omega)⟩
      have hsub : S ⊆ {j1, j2} := by
        intro j hj
        have hadj : G.Adj (f i) (f j) := (Finset.mem_filter.mp hj).2
        rcases (hf_adj i j).mp hadj with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine Finset.mem_insert.mpr (.inl (Fin.ext ?_))
          dsimp only [j1]
          rw [h1, Nat.mod_eq_of_lt (h1 ▸ j.isLt)]
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_))
          dsimp only [j2]
          have hadd : i.val + g - 1 = j.val + g := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_))
          dsimp only [j2]
          have hsub0 : i.val + g - 1 = g - 1 := by omega
          rw [hsub0, Nat.mod_eq_of_lt (by omega), h4]
        · refine Finset.mem_insert.mpr (.inl (Fin.ext ?_))
          dsimp only [j1]
          have hadd0 : i.val + 1 = g := by omega
          rw [hadd0, Nat.mod_self, h3]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    by_contra hno
    push Not at hno
    have hnb_sub : G.neighborFinset (f i) ⊆ S.image f := by
      intro w hw
      obtain ⟨j, rfl⟩ := hno w
      exact Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_neighborFinset G _ _).mp hw⟩)
    have hle_card : (G.neighborFinset (f i)).card ≤ 2 :=
      (Finset.card_le_card hnb_sub).trans (Finset.card_image_le.trans hS_le)
    omega
  · exact ⟨u, hu_mem⟩

private noncomputable def extendFinEquivOfInjective [Fintype V] [DecidableEq V] {g : ℕ}
    (hle : g ≤ Fintype.card V) (f : Fin g → V) (hf_inj : Function.Injective f) :
    Fin (Fintype.card V) ≃ V :=
  let img : Finset V := Finset.univ.image f
  let rest : Finset V := Finset.univ \ img
  have himg_card : img.card = g := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hrest_card : rest.card = Fintype.card V - g := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, himg_card]
  let eRest : Fin (Fintype.card V - g) ≃ rest :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let toFun : Fin (Fintype.card V) → V := fun k ↦
    if hk : k.val < g then f ⟨k.val, hk⟩ else (eRest ⟨k.val - g, by omega⟩).1
  have hinj : Function.Injective toFun := by
    intro k₁ k₂ heq
    by_cases h1 : k₁.val < g <;> by_cases h2 : k₂.val < g
    · simp only [toFun, h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (Fin.mk.inj (hf_inj heq))
    · simp only [toFun, h1, h2, ↓reduceDIte] at heq
      have hmem1 : f ⟨k₁.val, h1⟩ ∈ img := Finset.mem_image_of_mem f (Finset.mem_univ _)
      have hmem2 : (eRest ⟨k₂.val - g, by omega⟩).1 ∈ rest := (eRest _).2
      rw [← heq] at hmem2
      exact ((Finset.mem_sdiff.mp hmem2).2 hmem1).elim
    · simp only [toFun, h1, h2, ↓reduceDIte] at heq
      have hmem2 : f ⟨k₂.val, h2⟩ ∈ img := Finset.mem_image_of_mem f (Finset.mem_univ _)
      have hmem1 : (eRest ⟨k₁.val - g, by omega⟩).1 ∈ rest := (eRest _).2
      rw [heq] at hmem1
      exact ((Finset.mem_sdiff.mp hmem1).2 hmem2).elim
    · simp only [toFun, h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (eRest.injective (Subtype.ext heq))
      dsimp at hval
      exact Fin.ext (by omega)
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
    ⟨hinj, Fintype.card_fin _⟩)

private lemma extendFinEquivOfInjective_castLE [Fintype V] [DecidableEq V] {g : ℕ}
    (hle : g ≤ Fintype.card V) (f : Fin g → V) (hf_inj : Function.Injective f) (x : Fin g) :
    extendFinEquivOfInjective hle f hf_inj (Fin.castLE hle x) = f x := by
  simp [extendFinEquivOfInjective, x.isLt]

/-- Every finite cyclic simple graph with `3 ≤ G.maxDegree` contains a chordless cycle of length
`g < Fintype.card V` (its girth), realized on the first `g` coordinates of a vertex equivalence
`Fin (Fintype.card V) ≃ V`. -/
theorem exists_shortest_isCycle_equiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcyc : ¬ G.IsAcyclic) (hΔ : 3 ≤ G.maxDegree) :
    ∃ (g : ℕ) (_ : 3 ≤ g) (hlt : g < Fintype.card V) (e : Fin (Fintype.card V) ≃ V),
      ∀ (i j : Fin g),
        G.Adj (e (Fin.castLE hlt.le i)) (e (Fin.castLE hlt.le j)) ↔
          (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
            (i.val = 0 ∧ j.val = g - 1) ∨ (j.val = 0 ∧ i.val = g - 1)) := by
  classical
  obtain ⟨v, c, hc, hglen⟩ := exists_girth_eq_length.mpr hcyc
  set g := G.girth
  have hg : 3 ≤ g := three_le_girth hcyc
  let f : Fin g → V := fun i ↦ c.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : i.val ≤ c.length - 1 := by omega
    have hj : j.val ≤ c.length - 1 := by omega
    exact Fin.ext (hc.getVert_injOn' hi hj hij)
  have hf_adj := fun i j ↦ girthCycle_adj_iff hc hglen i j
  obtain ⟨w, hw_out⟩ := exists_notMem_range_of_three_le_maxDegree hg hΔ f hf_adj
  have hlt : g < Fintype.card V := by
    have himg_card : (Finset.univ.image f).card = g := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hw_not_img : w ∉ Finset.univ.image f := by
      intro hw
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hw
      exact hw_out ⟨i, hi⟩
    rw [← himg_card, ← Finset.card_univ]
    exact Finset.card_lt_card
      (Finset.ssubset_univ_iff.mpr fun h ↦ hw_not_img (h ▸ Finset.mem_univ w))
  refine ⟨g, hg, hlt, extendFinEquivOfInjective hlt.le f hf_inj, fun i j ↦ ?_⟩
  rw [extendFinEquivOfInjective_castLE, extendFinEquivOfInjective_castLE]
  exact hf_adj i j

end ShortestCycle

section StrongTournamentFin

open Digraph

/-- The canonical tournament on `Fin g` in which `i → j` iff `j = i + 1` or `j + 1 < i` (which
includes the wraparound arc `(g - 1) → 0` when `3 ≤ g`, making the tournament strongly connected).
-/
def strongTournamentFin (g : ℕ) : Digraph (Fin g) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 < i.val

/-- Definitional unfolding of `strongTournamentFin`. -/
lemma strongTournamentFin_def (g : ℕ) :
    strongTournamentFin g = ⟨fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 < i.val⟩ :=
  rfl

/-- Decidability of adjacency in `strongTournamentFin g`. -/
instance instDecidableRelStrongTournamentFinAdj (g : ℕ) :
    DecidableRel (strongTournamentFin g).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 < i.val))

/-- Adjacency characterization for `strongTournamentFin g`. -/
@[simp, grind =]
theorem strongTournamentFin_adj (g : ℕ) (i j : Fin g) :
    (strongTournamentFin g).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 < i.val :=
  .rfl

/-- For every `g : ℕ`, `strongTournamentFin g` is a tournament on `Fin g`. -/
theorem isTournament_strongTournamentFin (g : ℕ) : (strongTournamentFin g).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun i ↦ ?_, fun i j hne ↦ ?_⟩
  · simp only [strongTournamentFin_adj]; omega
  · have hval : i.val ≠ j.val := Fin.val_ne_of_ne hne
    simp only [strongTournamentFin_adj]
    omega

/-- Forward cycle arc `i → i + 1` in `strongTournamentFin g`. -/
theorem strongTournamentFin_adj_succ {g : ℕ} {i : Fin g} (hi : i.val + 1 < g) :
    (strongTournamentFin g).Adj i ⟨i.val + 1, hi⟩ :=
  Or.inl rfl

/-- Forward cycle arc `i → j` whenever `i.val + 1 = j.val`. -/
theorem strongTournamentFin_adj_of_succ {g : ℕ} {i j : Fin g} (h : i.val + 1 = j.val) :
    (strongTournamentFin g).Adj i j :=
  Or.inl h

/-- Wraparound cycle arc `(g - 1) → 0` in `strongTournamentFin g` for `3 ≤ g`. -/
theorem strongTournamentFin_adj_last_zero {g : ℕ} (hg : 3 ≤ g) :
    (strongTournamentFin g).Adj ⟨g - 1, by omega⟩ ⟨0, by omega⟩ :=
  Or.inr (by dsimp; omega)

/-- Wraparound cycle arc `i → j` when `i.val = g - 1` and `j.val = 0` for `3 ≤ g`. -/
theorem strongTournamentFin_adj_of_last_zero {g : ℕ} (hg : 3 ≤ g) {i j : Fin g}
    (hi : i.val = g - 1) (hj : j.val = 0) :
    (strongTournamentFin g).Adj i j :=
  Or.inr (by omega)

/-- For `3 ≤ g`, `strongTournamentFin g` is strongly connected via the directed Hamiltonian
cycle `0 → 1 → ... → g - 1 → 0`. -/
theorem isStronglyConnected_strongTournamentFin {g : ℕ} (hg : 3 ≤ g) :
    (strongTournamentFin g).IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  have hchain : ∀ d : ℕ, ∀ a b : Fin g, b.val = a.val + d →
      Relation.ReflTransGen (strongTournamentFin g).Adj a b := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have hab : a = b := Fin.ext (by omega)
      subst hab
      exact .refl
    | succ d ih =>
      intro a b h
      have ha1 : a.val + 1 < g := by omega
      let a' : Fin g := ⟨a.val + 1, ha1⟩
      exact Relation.ReflTransGen.head (strongTournamentFin_adj_succ ha1)
        (ih a' b (by dsimp [a']; omega))
  intro u v
  by_cases huv : u.val ≤ v.val
  · exact hchain (v.val - u.val) u v (by omega)
  · have h1 : Relation.ReflTransGen (strongTournamentFin g).Adj u ⟨g - 1, by omega⟩ :=
      hchain (g - 1 - u.val) u ⟨g - 1, by omega⟩ (by dsimp; omega)
    have h2 : Relation.ReflTransGen (strongTournamentFin g).Adj
        ⟨g - 1, by omega⟩ ⟨0, by omega⟩ :=
      .single (strongTournamentFin_adj_last_zero hg)
    have h3 : Relation.ReflTransGen (strongTournamentFin g).Adj ⟨0, by omega⟩ v :=
      hchain v.val ⟨0, by omega⟩ v (by dsimp; omega)
    exact h1.trans (h2.trans h3)

end StrongTournamentFin

section DiameterBoundedTrees

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite tree has finite extended diameter (`G.ediam ≠ ⊤`). -/
theorem isTree_ediam_ne_top [Finite V] (hT : G.IsTree) : G.ediam ≠ ⊤ := by
  have : Nonempty V := hT.connected.nonempty
  exact connected_iff_ediam_ne_top.mp hT.connected

/-- For every finite tree, casting `G.diam` to `ℕ∞` equals `G.ediam`. -/
theorem isTree_natCast_diam_eq_ediam [Finite V] (hT : G.IsTree) : (G.diam : ℕ∞) = G.ediam :=
  natCast_diam_eq_ediam_iff.mpr (isTree_ediam_ne_top hT)

/-- Every finite tree of diameter at most `2` is a star graph `SimpleGraph.starGraph c`. -/
theorem isTree_exists_eq_starGraph_of_diam_le_two [Finite V] (hT : G.IsTree)
    (hdiam : G.diam ≤ 2) :
    ∃ c : V, G = SimpleGraph.starGraph c := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine isClawTree_iff_exists_eq_starGraph.mp (hT.isClawTree_iff_no_internalEdge.mpr ?_)
  intro u v huv
  rw [isInternalEdge_def] at huv
  rcases huv with ⟨hadj, hdu, hdv⟩
  have hcu : 1 < (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree]; omega
  have hcv : 1 < (G.neighborFinset v).card := by rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_ne hcu v
  obtain ⟨y, hy, hyu⟩ := Finset.exists_mem_ne hcv u
  have hxu : G.Adj x u := ((mem_neighborFinset G u x).mp hx).symm
  have hvy : G.Adj v y := (mem_neighborFinset G v y).mp hy
  have hxy : x ≠ y := by
    rintro rfl
    have hcyc : (Walk.cons hxu (Walk.cons hadj (Walk.cons hvy .nil))).IsCycle := by
      refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, by simp⟩
      rw [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons, Walk.support_cons,
        Walk.support_cons, Walk.support_nil, List.tail_cons]
      simp [hadj.ne, hxv.symm, hxu.ne.symm]
    exact hT.isAcyclic _ hcyc
  let p : G.Walk x y := Walk.cons hxu (Walk.cons hadj (Walk.cons hvy .nil))
  have hp : p.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [p, hxu.ne, hxv, hxy, hadj.ne, hyu.symm, hvy.ne]
  have hdist3 : G.dist x y = 3 := by
    rw [← hT.uniquePath_length_eq_dist x y, ← hT.uniquePath_eq_of_isPath hp]
    rfl
  have hdist_le : G.dist x y ≤ G.diam := dist_le_diam (isTree_ediam_ne_top hT)
  omega

/-- Every finite tree of diameter at most `2` that is not isomorphic to `pathGraph (Fintype.card V)`
is a star `starGraph c` (isomorphic to `clawGraph d`) with `3 ≤ d` leaves and
`Fintype.card V = d + 1`. -/
theorem isTree_not_isPath_of_diam_le_two_imp_star [Fintype V] (hT : G.IsTree)
    (hdiam : G.diam ≤ 2) (hnpath : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    ∃ (c : V) (d : ℕ), 3 ≤ d ∧ G = SimpleGraph.starGraph c ∧ Fintype.card V = d + 1 ∧
      Nonempty (G ≃g SimpleGraph.clawGraph d) := by
  classical
  obtain ⟨c, hG⟩ := isTree_exists_eq_starGraph_of_diam_le_two hT hdiam
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  let d := Fintype.card V - 1
  have hcard : Fintype.card V = d + 1 := by omega
  have hd : 3 ≤ d := by
    by_contra hlt
    have hdeg_le : ∀ v : V, G.degree v ≤ 2 := by
      intro v
      have hv := G.degree_lt_card_verts v
      omega
    exact hnpath (hT.nonempty_iso_pathGraph_of_degree_le_two hdeg_le)
  obtain ⟨n, ⟨e⟩⟩ := isClawTree_iff_exists_eq_starGraph.mpr ⟨c, hG⟩
  have hc := Fintype.card_congr e.toEquiv
  rw [Fintype.card_option, Fintype.card_fin] at hc
  obtain rfl : n = d := by omega
  exact ⟨c, d, hd, hG, hcard, ⟨e⟩⟩

private lemma doubleStar_side_adj [Finite V] (hT : G.IsTree) (hdiam : G.diam = 3) {u v x : V}
    (huv : G.Adj u v) (hvx : G.Adj v x) (hux : u ≠ x) {w : V}
    (hw : w ∈ G.bridgeReachSet u v) (hwu : w ≠ u) : G.Adj w u := by
  have hbr : G.IsBridge s(u, v) := hT.isBridge_of_adj huv
  have hx_mem : x ∈ G.bridgeReachSet v u := by
    have hne : s(v, x) ≠ s(v, u) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hux h2.symm
      · exact huv.ne.symm h1
    exact (hvx.mem_bridgeReachSet_iff hne).mp (G.self_mem_bridgeReachSet v u)
  have hd := hbr.dist_eq_add_one_add_of_adj huv hw hx_mem
  have hle : G.dist w x ≤ 3 := hdiam ▸ dist_le_diam (isTree_ediam_ne_top hT)
  have hd_vx : G.dist v x = 1 := dist_eq_one_iff_adj.mpr hvx
  have hpos : 0 < G.dist w u := hT.connected.pos_dist_of_ne hwu
  have hd1 : G.dist w u = 1 := by omega
  exact dist_eq_one_iff_adj.mp hd1

private lemma doubleStar_side_degree_one [Fintype V] [DecidableRel G.Adj] (hT : G.IsTree) {u w : V}
    (hleft : ∀ {z : V}, z ∈ G.bridgeReachSet u w → z ≠ u → G.Adj z u) :
    ∀ {z : V}, z ∈ G.bridgeReachSet u w → z ≠ u → G.degree z = 1 := by
  intro z hz hzu
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨u, hleft hz hzu, fun y hy ↦ ?_⟩
  by_contra hyu
  have hyL : y ∈ G.bridgeReachSet u w := by
    by_contra hy_not
    exact hzu (left_eq_of_mem_bridgeReachSet_of_notMem_of_adj hz hy_not hy)
  have hdy : G.dist u y = 1 := by rw [dist_comm]; exact dist_eq_one_iff_adj.mpr (hleft hyL hyu)
  have hdz : G.dist u z = 1 := by rw [dist_comm]; exact dist_eq_one_iff_adj.mpr (hleft hz hzu)
  exact hT.dist_ne_of_adj u hy.symm (hdy.trans hdz.symm)

/-- **Double-star decomposition**: every finite tree `G` of diameter `3` has an adjacent central
pair `u ~ v` with `2 ≤ G.degree u` and `2 ≤ G.degree v` such that every vertex `w ∉ {u, v}` is a
leaf (`G.degree w = 1`) adjacent to exactly one of `u` or `v`. -/
theorem isTree_exists_doubleStar_decomposition_of_diam_eq_three [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (hdiam : G.diam = 3) :
    ∃ u v : V, G.Adj u v ∧ 2 ≤ G.degree u ∧ 2 ≤ G.degree v ∧
      (∀ w : V, w ≠ u → w ≠ v →
        G.degree w = 1 ∧ (G.Adj w u ↔ ¬ G.Adj w v) ∧ (G.Adj w u ∨ G.Adj w v)) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab_dist⟩ := G.exists_dist_eq_diam
  rw [hdiam] at hab_dist
  let p := hT.uniquePath a b
  have hp : p.IsPath := hT.uniquePath_isPath a b
  have hplen : p.length = 3 := (hT.uniquePath_length_eq_dist a b).trans hab_dist
  let x₀ := p.getVert 0
  let u := p.getVert 1
  let v := p.getVert 2
  let x₃ := p.getVert 3
  have hx₀u : G.Adj x₀ u := p.adj_getVert_succ (by omega)
  have huv : G.Adj u v := p.adj_getVert_succ (by omega)
  have hvx₃ : G.Adj v x₃ := p.adj_getVert_succ (by omega)
  have hinj := hp.getVert_injOn
  have hx₀v : x₀ ≠ v := fun h ↦ by
    have h02 := hinj (by change 0 ≤ p.length; omega) (by change 2 ≤ p.length; omega) h; omega
  have hux₃ : u ≠ x₃ := fun h ↦ by
    have h13 := hinj (by change 1 ≤ p.length; omega) (by change 3 ≤ p.length; omega) h; omega
  have hdu : 2 ≤ G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_pair hx₀v).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (mem_neighborFinset G u x₀).mpr hx₀u.symm
    · rw [Finset.mem_singleton.mp hz]; exact (mem_neighborFinset G u v).mpr huv
  have hdv : 2 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_pair hux₃).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (mem_neighborFinset G v u).mpr huv.symm
    · rw [Finset.mem_singleton.mp hz]; exact (mem_neighborFinset G v x₃).mpr hvx₃
  have hleft : ∀ {w : V}, w ∈ G.bridgeReachSet u v → w ≠ u → G.Adj w u :=
    fun hw hwu ↦ doubleStar_side_adj hT hdiam huv hvx₃ hux₃ hw hwu
  have hright : ∀ {w : V}, w ∈ G.bridgeReachSet v u → w ≠ v → G.Adj w v :=
    fun hw hwv ↦ doubleStar_side_adj hT hdiam huv.symm hx₀u.symm hx₀v.symm hw hwv
  refine ⟨u, v, huv, hdu, hdv, fun w hwu hwv ↦ ?_⟩
  have hnot_both : ¬ (G.Adj w u ∧ G.Adj w v) := by
    rintro ⟨hwu_adj, hwv_adj⟩
    exact hT.dist_ne_of_adj w huv
      ((dist_eq_one_iff_adj.mpr hwu_adj).trans (dist_eq_one_iff_adj.mpr hwv_adj).symm)
  have hor : G.Adj w u ∨ G.Adj w v := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u v w with hwL | hwR
    · exact .inl (hleft hwL hwu)
    · exact .inr (hright hwR hwv)
  have hiff : G.Adj w u ↔ ¬ G.Adj w v :=
    ⟨fun h1 h2 ↦ hnot_both ⟨h1, h2⟩, fun hnv ↦ hor.resolve_right hnv⟩
  have hdeg : G.degree w = 1 := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u v w with hwL | hwR
    · exact doubleStar_side_degree_one hT hleft hwL hwu
    · exact doubleStar_side_degree_one hT hright hwR hwv
  exact ⟨hdeg, hiff, hor⟩

/-- If a finite tree `G` is not isomorphic to `pathGraph (Fintype.card V)` and every vertex
outside `{u, v}` has degree `1`, then `3 ≤ max (G.degree u) (G.degree v)`. -/
theorem isTree_three_le_max_degree_of_diam_eq_three_not_isPath [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (hnpath : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)))
    {u v : V} (hleaf : ∀ w : V, w ≠ u → w ≠ v → G.degree w = 1) :
    3 ≤ max (G.degree u) (G.degree v) := by
  by_contra hlt
  have hdeg_le : ∀ w : V, G.degree w ≤ 2 := by
    intro w
    by_cases hwu : w = u
    · subst hwu; omega
    · by_cases hwv : w = v
      · subst hwv; omega
      · have hw1 := hleaf w hwu hwv
        omega
  exact hnpath (hT.nonempty_iso_pathGraph_of_degree_le_two hdeg_le)

end DiameterBoundedTrees

section DigraphWitnesses

open Digraph

/-- Positive witness: `outStarFinThree` on `Fin 3` is an out-branching rooted at `0`. -/
theorem isOutBranching_outStarFinThree : IsOutBranching outStarFinThree 0 := by
  refine isOutBranching_iff.mpr ⟨isOutForest_outStarFinThree.isOriented, ?_, ?_, ?_⟩
  · have hgraph : outStarFinThree.toSimpleGraphInclusive = SimpleGraph.starGraph (0 : Fin 3) := by
      ext u v
      simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, outStarFinThree_adj,
        SimpleGraph.starGraph_adj]
      fin_cases u <;> fin_cases v <;> decide
    rw [hgraph]
    exact SimpleGraph.isTree_starGraph 0
  · rw [inDegree_eq_zero_iff]
    intro u hu
    simp at hu
  · intro v hv
    have hin : outStarFinThree.inNeighborSet v = {0} := by
      ext u
      rw [mem_inNeighborSet_iff, Set.mem_singleton_iff, outStarFinThree_adj]
      fin_cases v
      · exact (hv rfl).elim
      · fin_cases u <;> decide
      · fin_cases u <;> decide
    rw [inDegree_def, hin, Set.ncard_singleton]

/-- Negative witness: `outStarFinThree` is not an out-branching rooted at `1` (`inDegree 1 = 1`).
-/
theorem not_isOutBranching_outStarFinThree_one : ¬ IsOutBranching outStarFinThree 1 := by
  intro h
  have h01 : outStarFinThree.Adj 0 1 := by simp
  have hpos : 0 < outStarFinThree.inDegree 1 := inDegree_pos_iff.mpr ⟨0, h01⟩
  have hzero := h.inDegree_root
  omega

/-- Positive witness: `outStarFinThree.reverse` is an in-branching rooted at `0`. -/
theorem isInBranching_reverse_outStarFinThree : IsInBranching outStarFinThree.reverse 0 := by
  rw [← isOutBranching_reverse_iff, reverse_reverse]
  exact isOutBranching_outStarFinThree

/-- Positive witness: `strongTournamentFin 3` is a strongly connected tournament. -/
theorem isStronglyConnected_strongTournamentFin_three :
    (strongTournamentFin 3).IsTournament ∧ (strongTournamentFin 3).IsStronglyConnected :=
  ⟨isTournament_strongTournamentFin 3, isStronglyConnected_strongTournamentFin (by omega)⟩

/-- Sharpness witness: `strongTournamentFin 2` is a tournament that is not strongly connected
(showing `3 ≤ g` is tight). -/
theorem not_isStronglyConnected_strongTournamentFin_two :
    (strongTournamentFin 2).IsTournament ∧ ¬ (strongTournamentFin 2).IsStronglyConnected := by
  refine ⟨isTournament_strongTournamentFin 2, fun h ↦ ?_⟩
  have h10 := (isStronglyConnected_iff_forall_reflTransGen.mp h) 1 0
  cases h10 with
  | tail _ hadj =>
    simp only [strongTournamentFin_adj] at hadj
    omega

end DigraphWitnesses

section SimpleGraphWitnesses

open SimpleGraph

/-- Joint non-vacuity witness on `clawGraph 3`: `maxDegree = 3`, `3 ≤ leaves.card`, `diam ≤ 2`,
and not isomorphic to `pathGraph 4`. -/
theorem three_le_card_leaves_clawGraph_three :
    3 ≤ (clawGraph 3).leaves.card := by
  have hΔ : 3 ≤ (clawGraph 3).maxDegree := by
    have hdeg := degree_clawGraph_none 3
    have hle := (clawGraph 3).degree_le_maxDegree none
    omega
  exact isTree_three_le_card_leaves_of_three_le_maxDegree (isTree_clawGraph 3) hΔ

private lemma degree_pathGraph_le_two {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (pathGraph n).degree i ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : (pathGraph n).neighborFinset i ⊆
      ({⟨min (i.val + 1) (n - 1), by omega⟩, ⟨i.val - 1, by omega⟩} : Finset (Fin n)) := by
    intro j hj
    rw [mem_neighborFinset, pathGraph_adj] at hj
    rcases hj with h | h
    · refine Finset.mem_insert.mpr (.inl (Fin.ext ?_))
      dsimp; omega
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_))
      dsimp; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Joint non-vacuity witness for `isTree_not_isPath_of_diam_le_two_imp_star` on `clawGraph 3`. -/
theorem not_isPath_clawGraph_three :
    (clawGraph 3).diam ≤ 2 ∧ ¬ Nonempty (clawGraph 3 ≃g pathGraph 4) := by
  refine ⟨?_, ?_⟩
  · have hT := isTree_clawGraph 3
    have hediam : (clawGraph 3).ediam ≤ 2 := by
      refine ediam_le_of_edist_le fun u v ↦ ?_
      rcases u with _ | i <;> rcases v with _ | j
      · simp
      · have hadj : (clawGraph 3).Adj none (some j) := by simp
        exact hadj.toWalk.edist_le.trans (by simp)
      · have hadj : (clawGraph 3).Adj (some i) none := by simp
        exact hadj.toWalk.edist_le.trans (by simp)
      · by_cases hij : i = j
        · subst hij; simp
        · let hw : (clawGraph 3).Walk (some i) (some j) :=
            Walk.cons (by simp : (clawGraph 3).Adj (some i) none)
              (Walk.cons (by simp : (clawGraph 3).Adj none (some j)) .nil)
          exact hw.edist_le.trans (by simp [hw])
    rw [← Nat.cast_le (α := ℕ∞), isTree_natCast_diam_eq_ediam hT]
    exact hediam
  · rintro ⟨e⟩
    have hdeg3 : (pathGraph 4).degree (e none) = 3 := by
      rw [e.degree_eq, degree_clawGraph_none]
    have hle2 := degree_pathGraph_le_two (n := 4) (by omega) (e none)
    omega

/-- Joint non-vacuity witness for `exists_shortest_isCycle_equiv` on `⊤ : SimpleGraph (Fin 4)`. -/
theorem exists_shortest_isCycle_equiv_complete_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsAcyclic ∧ 3 ≤ (⊤ : SimpleGraph (Fin 4)).maxDegree := by
  refine ⟨?_, ?_⟩
  · have h3 : 3 ≤ ENat.card (Fin 4) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    intro hacyc
    have htop := girth_top h3
    rw [hacyc.girth_eq_zero] at htop
    omega
  · simp

private lemma quartetTree_reach_center (x : Fin 6) :
    (∃ w : quartetTree.Walk x 0, w.length ≤ 1) ∨
      (∃ w : quartetTree.Walk x 1, w.length ≤ 1) := by
  fin_cases x
  · exact .inl ⟨Walk.nil, by simp⟩
  · exact .inr ⟨Walk.nil, by simp⟩
  · exact .inl ⟨Walk.cons (by decide : quartetTree.Adj 2 0) .nil, by simp⟩
  · exact .inl ⟨Walk.cons (by decide : quartetTree.Adj 3 0) .nil, by simp⟩
  · exact .inr ⟨Walk.cons (by decide : quartetTree.Adj 4 1) .nil, by simp⟩
  · exact .inr ⟨Walk.cons (by decide : quartetTree.Adj 5 1) .nil, by simp⟩

/-- Joint non-vacuity witness on `quartetTree`: `diam = 3` and not isomorphic to `pathGraph 6`. -/
theorem diam_quartetTree_eq_three :
    quartetTree.diam = 3 ∧ ¬ Nonempty (quartetTree ≃g pathGraph 6) := by
  have hT := isTree_quartetTree
  have h24 : quartetTree.dist 2 4 = 3 := by
    let p : quartetTree.Walk 2 4 :=
      Walk.cons (by decide : quartetTree.Adj 2 0)
        (Walk.cons (by decide : quartetTree.Adj 0 1)
          (Walk.cons (by decide : quartetTree.Adj 1 4) .nil))
    have hp : p.IsPath := by rw [Walk.isPath_def]; decide
    rw [← hT.uniquePath_length_eq_dist 2 4, ← hT.uniquePath_eq_of_isPath hp]
    rfl
  have h01 : quartetTree.Adj 0 1 := by decide
  have hle3 : quartetTree.ediam ≤ 3 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hex : ∃ w : quartetTree.Walk u v, w.length ≤ 3 := by
      rcases quartetTree_reach_center u with ⟨wu, hwu⟩ | ⟨wu, hwu⟩ <;>
        rcases quartetTree_reach_center v with ⟨wv, hwv⟩ | ⟨wv, hwv⟩
      · exact ⟨wu.append wv.reverse, by simp; omega⟩
      · exact ⟨(wu.concat h01).append wv.reverse, by simp; omega⟩
      · exact ⟨(wu.concat h01.symm).append wv.reverse, by simp; omega⟩
      · exact ⟨wu.append wv.reverse, by simp; omega⟩
    obtain ⟨w, hw⟩ := hex
    exact w.edist_le.trans (by exact_mod_cast hw)
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [← Nat.cast_le (α := ℕ∞), isTree_natCast_diam_eq_ediam hT]
    exact hle3
  · rw [← h24]
    exact dist_le_diam (isTree_ediam_ne_top hT)
  · rintro ⟨e⟩
    have hdeg3 : (pathGraph 6).degree (e 0) = 3 := by rw [e.degree_eq]; decide
    have hle2 := degree_pathGraph_le_two (n := 6) (by omega) (e 0)
    omega

end SimpleGraphWitnesses

end Papers.arxiv_2407_17051

