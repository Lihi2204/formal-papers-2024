module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangli Liu, "An efficient implementation
   for solving the all pairs minimax path problem in an undirected dense graph",
   arXiv:2407.07058, https://arxiv.org/abs/2407.07058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2407_07058.Defs
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Minimum Spanning Trees, Hu's Minimax-Path Theorem, MBST Separation, and Prim's Algorithm

Formalizes the spanning-tree foundations used in Gangli Liu, *An efficient implementation for
solving the all pairs minimax path problem in an undirected dense graph* (`arXiv:2407.07058`):

## Main definitions

* `Papers.arxiv_2407_07058.treePath`: the unique simple path between two vertices in a tree.
* `Papers.arxiv_2407_07058.PrimState`, `primInit`, `primStep`, `primRun`, `primTree`,
  `primOps`: executable `O(n²)` implementation of Prim's algorithm on finite dense graphs
  (`main.tex:201`).

## Main results

* `Papers.arxiv_2407_07058.tree_deleteEdge_reachable_or`,
  `Papers.arxiv_2407_07058.mem_edges_treePath_iff_not_reachable_deleteEdge`: deleting any edge
  from a tree partitions the vertex set into two disjoint connected subtrees.
* `Papers.arxiv_2407_07058.isMST_edge_le_of_not_reachable_deleteEdge`: cut optimality of every
  MST edge (valid without assuming distinct edge weights).
* `Papers.arxiv_2407_07058.walkMaxWeight_treePath_eq_minimaxDist`: **Hu (1961)** — the unique
  path between any two vertices in an MST is a minimax path (`main.tex:135, 211, 229`).
* `Papers.arxiv_2407_07058.walkMinWeight_maxSTPath_eq_widestPathDist`: dual theorem for widest
  paths in a maximum spanning tree (`main.tex:222`).
* `Papers.arxiv_2407_07058.isMBST_of_isMST` and
  `Papers.arxiv_2407_07058.exists_isMBST_not_isMST_and_inaccurate_appd`: every MST is an MBST,
  but an MBST need not be an MST and can give inaccurate minimax path distances (`main.tex:140`).
* `Papers.arxiv_2407_07058.primTree_isMST` and `primOps_le_two_sq`:
  correctness and `O(n²)` operation bound of Prim's MST algorithm (`main.tex:201`).
-/

public section

namespace Papers.arxiv_2407_07058

open SimpleGraph

/-! ### Unique tree paths and single-edge bridge cuts -/

section TreeCuts

variable {V : Type*} {T : SimpleGraph V}

/-- The unique simple path from `u` to `v` in a tree `T`, reusing
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`'s `SimpleGraph.IsTree.pathTo`. -/
noncomputable abbrev treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  hT.pathTo v u

/-- `treePath hT u v` is a simple path. -/
theorem isPath_treePath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  hT.isPath_pathTo v u

/-- Any simple path from `u` to `v` in a tree `T` equals `treePath hT u v`. -/
theorem eq_treePath (hT : T.IsTree) {u v : V} {q : T.Walk u v} (hq : q.IsPath) :
    q = treePath hT u v :=
  hT.eq_pathTo v hq

/-- Reversing `treePath hT u v` gives `treePath hT v u`. -/
theorem treePath_reverse (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  eq_treePath hT (isPath_treePath hT u v).reverse

/-- Deleting an edge `s(x, y)` of a tree `T` disconnects `x` and `y`. -/
theorem tree_deleteEdge_not_reachable (hT : T.IsTree) {x y : V} (hadj : T.Adj x y) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable x y :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj)

/-- Deleting an edge `s(x, y)` of a tree `T` partitions all vertices into the component of `x`
and the component of `y` (which are disjoint). -/
theorem tree_deleteEdge_reachable_or (hT : T.IsTree) {x y : V} (hadj : T.Adj x y) (z : V) :
    (T.deleteEdges {s(x, y)}).Reachable x z ∨ (T.deleteEdges {s(x, y)}).Reachable y z := by
  let T' := T.deleteEdges {s(x, y)}
  let p := treePath hT x z
  have hp : p.IsPath := isPath_treePath hT x z
  by_cases hmem : s(x, y) ∈ p.edges
  · right
    cases hpeq : p with
    | nil =>
      rw [hpeq] at hmem
      simp at hmem
    | @cons _ v _ h' q =>
      rw [hpeq] at hp hmem
      have hnd : (x :: q.support).Nodup := by
        simpa [Walk.support_cons] using hp.support_nodup
      have hx_not_q : x ∉ q.support := (List.nodup_cons.mp hnd).1
      have hxy_not_q : s(x, y) ∉ q.edges := fun hmq =>
        hx_not_q (q.fst_mem_support_of_mem_edges hmq)
      have heq_edge : s(x, y) = s(x, v) := by
        rw [Walk.edges_cons, List.mem_cons] at hmem
        exact hmem.resolve_right hxy_not_q
      have hvy : v = y := by
        rcases Sym2.eq_iff.mp heq_edge with ⟨_, rfl⟩ | ⟨_, hyx⟩
        · rfl
        · exact absurd hyx.symm hadj.ne
      subst hvy
      have hq_edges : ∀ e ∈ q.edges, e ∈ T'.edgeSet := by
        intro e he
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨q.edges_subset_edgeSet he, fun h => ?_⟩
        exact hxy_not_q (h ▸ he)
      exact ⟨q.transfer T' hq_edges⟩
  · left
    have hp_edges : ∀ e ∈ p.edges, e ∈ T'.edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨p.edges_subset_edgeSet he, fun h => ?_⟩
      exact hmem (h ▸ he)
    exact ⟨p.transfer T' hp_edges⟩

/-- An edge `s(x, y)` of a tree `T` lies on the unique `u`–`v` path in `T` iff deleting `s(x, y)`
disconnects `u` and `v`. -/
theorem mem_edges_treePath_iff_not_reachable_deleteEdge (hT : T.IsTree) {x y : V} (u v : V) :
    s(x, y) ∈ (treePath hT u v).edges ↔ ¬ (T.deleteEdges {s(x, y)}).Reachable u v := by
  let T' := T.deleteEdges {s(x, y)}
  constructor
  · intro hmem hreach
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    let qT : T.Walk u v := q.mapLe (deleteEdges_le _)
    have hqT_path : qT.IsPath := hq.mapLe (deleteEdges_le _)
    have hqT_eq : qT = treePath hT u v := eq_treePath hT hqT_path
    rw [← hqT_eq] at hmem
    have hmem_q : s(x, y) ∈ q.edges := by
      simpa [qT, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id] using hmem
    have hsub := q.edges_subset_edgeSet hmem_q
    rw [edgeSet_deleteEdges] at hsub
    exact hsub.2 rfl
  · intro hnot
    by_contra hnotMem
    have hp_edges : ∀ e ∈ (treePath hT u v).edges, e ∈ T'.edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨(treePath hT u v).edges_subset_edgeSet he, fun h => hnotMem (h ▸ he)⟩
    exact hnot ⟨(treePath hT u v).transfer T' hp_edges⟩

/-- `u` and `v` are disconnected in `T.deleteEdges {s(x, y)}` iff one lies in `x`'s component
and the other in `y`'s component. -/
theorem not_reachable_deleteEdge_iff_split (hT : T.IsTree) {x y : V} (hadj : T.Adj x y)
    (u v : V) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable u v ↔
      ((T.deleteEdges {s(x, y)}).Reachable x u ∧ (T.deleteEdges {s(x, y)}).Reachable y v) ∨
      ((T.deleteEdges {s(x, y)}).Reachable y u ∧ (T.deleteEdges {s(x, y)}).Reachable x v) := by
  let T' := T.deleteEdges {s(x, y)}
  have hxy : ¬ T'.Reachable x y := tree_deleteEdge_not_reachable hT hadj
  constructor
  · intro hnot
    rcases tree_deleteEdge_reachable_or hT hadj u with hxu | hyu <;>
    rcases tree_deleteEdge_reachable_or hT hadj v with hxv | hyv
    · exact absurd (hxu.symm.trans hxv) hnot
    · exact .inl ⟨hxu, hyv⟩
    · exact .inr ⟨hyu, hxv⟩
    · exact absurd (hyu.symm.trans hyv) hnot
  · rintro (⟨hxu, hyv⟩ | ⟨hyu, hxv⟩) huv
    · exact hxy (hxu.trans (huv.trans hyv.symm))
    · exact hxy (hxv.trans (huv.symm.trans hyu.symm))

end TreeCuts

/-! ### MST cut optimality and Hu's minimax-path theorem (`main.tex:135, 211, 222, 229`) -/

section HuTheorem

variable {V W : Type*} [Finite V] [AddCancelCommMonoid W] [LinearOrder W]
  [IsOrderedCancelAddMonoid W]

/-- **Fundamental cut-optimality of MST edges**: for any MST `T` of `(G, w)` (without assuming
distinct edge weights), every edge `s(x, y)` of `T` has weight at most that of any edge `s(a, b)`
of `G` crossing the cut formed by removing `s(x, y)` from `T`. -/
theorem isMST_edge_le_of_not_reachable_deleteEdge {G T : SimpleGraph V} {w : Sym2 V → W}
    (hT : G.IsMST w T) {x y a b : V} (hadjT : T.Adj x y) (hadjG : G.Adj a b)
    (hcut : ¬ (T.deleteEdges {s(x, y)}).Reachable a b) :
    w s(x, y) ≤ w s(a, b) := by
  have := Fintype.ofFinite V
  classical
  by_cases heq : s(a, b) = s(x, y)
  · rw [heq]
  · let T' := T.deleteEdges {s(x, y)}
    have hnotT : s(a, b) ∉ T.edgeSet := by
      intro hmem
      have hadjT' : T'.Adj a b := (deleteEdges_adj ..).mpr ⟨T.mem_edgeSet.mp hmem, heq⟩
      exact hcut hadjT'.reachable
    let S : Finset V := Finset.univ.filter fun z => T'.Reachable x z
    have hswap : ∀ p q : V, p ∈ S → q ∉ S → G.Adj p q → s(p, q) = s(a, b) →
        w s(x, y) ≤ w s(a, b) := by
      intro p q hp hq hadj_pq hpq_eq
      have hnot_pq : s(p, q) ∉ T.edgeSet := hpq_eq ▸ hnotT
      obtain ⟨e', hout, _, hST'', hsum⟩ := hT.1.swap_edge hp hq hadj_pq hnot_pq w
      have he'_eq : e' = s(x, y) := by
        obtain ⟨he'T, u', hu', v', hv', rfl⟩ := hout
        by_contra hne
        have hadj' : T'.Adj u' v' := (deleteEdges_adj ..).mpr ⟨T.mem_edgeSet.mp he'T, hne⟩
        have hxu' : T'.Reachable x u' := (Finset.mem_filter.mp hu').2
        exact hv' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu'.trans hadj'.reachable⟩)
      rw [he'_eq] at hST'' hsum
      rw [hpq_eq] at hsum
      have hle_sum : edgeWeightSum T w ≤ edgeWeightSum ((T ⊔ edge p q).deleteEdges {s(x, y)}) w :=
        hT.2 _ hST''
      have hle_add : edgeWeightSum T w + w s(x, y) ≤ edgeWeightSum T w + w s(a, b) := by
        rw [← hsum]
        exact add_le_add hle_sum le_rfl
      exact le_of_add_le_add_left hle_add
    have hsplit := (not_reachable_deleteEdge_iff_split hT.1.2 hadjT a b).mp hcut
    have hxy : ¬ T'.Reachable x y := tree_deleteEdge_not_reachable hT.1.2 hadjT
    rcases hsplit with ⟨hxa, hyb⟩ | ⟨hya, hxb⟩
    · have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩
      have hbS : b ∉ S := fun hb => hxy ((Finset.mem_filter.mp hb).2.trans hyb.symm)
      exact hswap a b haS hbS hadjG rfl
    · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
      have haS : a ∉ S := fun ha => hxy ((Finset.mem_filter.mp ha).2.trans hya.symm)
      exact hswap b a hbS haS hadjG.symm Sym2.eq_swap

/-- **Hu's MST Minimax-Path Theorem (1961)** (`main.tex:135, 211, 229`): in any finite connected
weighted undirected graph `(G, w)`, the unique path between `u` and `v` in any minimum spanning
tree `T` is a minimax path, i.e., its maximum edge weight equals `minimaxDist G hG w u v`. -/
theorem walkMaxWeight_treePath_eq_minimaxDist {G T : SimpleGraph V} {w : Sym2 V → W}
    (hT : G.IsMST w T) (u v : V) :
    walkMaxWeight w (treePath hT.1.2 u v) =
      minimaxDist G (hT.1.2.connected.mono hT.1.1) w u v := by
  symm
  refine minimaxDist_eq_of_walk_of_le
    ⟨(treePath hT.1.2 u v).mapLe hT.1.1, walkMaxWeight_mapLe hT.1.1 w (treePath hT.1.2 u v)⟩ ?_
  intro q
  rw [walkMaxWeight_le_iff]
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hadjT : T.Adj x y := T.mem_edgeSet.mp ((treePath hT.1.2 u v).edges_subset_edgeSet he)
    have hcut_uv : ¬ (T.deleteEdges {s(x, y)}).Reachable u v :=
      (mem_edges_treePath_iff_not_reachable_deleteEdge hT.1.2 u v).mp he
    let S : Set V := { z | (T.deleteEdges {s(x, y)}).Reachable u z }
    have huS : u ∈ S := Reachable.refl u
    have hvS : v ∉ S := hcut_uv
    obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ := q.exists_boundary_dart S huS hvS
    have hcut_d : ¬ (T.deleteEdges {s(x, y)}).Reachable d.fst d.snd := fun hreach =>
      hd_snd (hd_fst.trans hreach)
    have hle : w s(x, y) ≤ w d.edge :=
      isMST_edge_le_of_not_reachable_deleteEdge hT hadjT d.adj hcut_d
    exact (WithBot.coe_le_coe.mpr hle).trans
      (le_walkMaxWeight_of_mem_edges (List.mem_map_of_mem hd_mem))

/-- **MST-to-MBST inclusion (`main.tex:140`)**: every minimum spanning tree of `(G, w)` is
necessarily a minimum bottleneck spanning tree (MBST) of `(G, w)`. -/
theorem isMBST_of_isMST {G T : SimpleGraph V} {w : Sym2 V → W} (hT : G.IsMST w T) :
    IsMBST G w T := by
  refine ⟨hT.1, fun T' hT' => ?_⟩
  rw [graphBottleneckWeight_le_iff]
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hadjT : T.Adj x y := T.mem_edgeSet.mp he
    have hxy : ¬ (T.deleteEdges {s(x, y)}).Reachable x y :=
      tree_deleteEdge_not_reachable hT.1.2 hadjT
    let S : Set V := { z | (T.deleteEdges {s(x, y)}).Reachable x z }
    obtain ⟨q⟩ := hT'.2.connected x y
    obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ := q.exists_boundary_dart S (Reachable.refl x) hxy
    have hcut_d : ¬ (T.deleteEdges {s(x, y)}).Reachable d.fst d.snd := fun hreach =>
      hd_snd (hd_fst.trans hreach)
    have hle : w s(x, y) ≤ w d.edge :=
      isMST_edge_le_of_not_reachable_deleteEdge hT hadjT (hT'.1 d.adj) hcut_d
    exact (WithBot.coe_le_coe.mpr hle).trans
      (le_graphBottleneckWeight_of_mem_edgeSet (T'.mem_edgeSet.mpr d.adj))

end HuTheorem

/-- **Dual Hu theorem for widest paths (`main.tex:222`)**: in any finite connected weighted graph
over an ordered additive group, the unique path between `u` and `v` in any maximum spanning tree
`T` is a widest path. -/
theorem walkMinWeight_maxSTPath_eq_widestPathDist {V W : Type*} [Finite V] [AddCommGroup W]
    [LinearOrder W] [IsOrderedAddMonoid W] {G T : SimpleGraph V} {w : Sym2 V → W}
    (hT : IsMaxST G w T) (u v : V) :
    walkMinWeight w (treePath hT.1.2 u v) =
      widestPathDist G (hT.1.2.connected.mono hT.1.1) w u v := by
  have hMST : G.IsMST (-w) T := (isMaxST_iff_isMST_neg G w T).mp hT
  rw [widestPathDist_eq_neg_minimaxDist, walkMinWeight_eq_neg_walkMaxWeight,
    walkMaxWeight_treePath_eq_minimaxDist hMST u v]

/-! ### MBST is not necessarily an MST and can give inaccurate APPD (`main.tex:140`) -/

section MBSTSeparation

private def mbstPairWeight : Fin 4 → Fin 4 → ℕ
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 2 => 2
  | 2, 1 => 2
  | 0, 2 => 3
  | 2, 0 => 3
  | 2, 3 => 4
  | 3, 2 => 4
  | 0, 3 => 5
  | 3, 0 => 5
  | 1, 3 => 6
  | 3, 1 => 6
  | _, _ => 0

private theorem mbstPairWeight_symm (a b : Fin 4) : mbstPairWeight a b = mbstPairWeight b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Symmetric strictly distinct positive edge weights on `K₄` witnessing `MBST ≠ MST`
(`main.tex:140`). -/
def mbstCounterexampleWeight : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨mbstPairWeight, mbstPairWeight_symm⟩

@[simp]
theorem mbstCounterexampleWeight_01 : mbstCounterexampleWeight s(0, 1) = 1 := by rfl

@[simp]
theorem mbstCounterexampleWeight_12 : mbstCounterexampleWeight s(1, 2) = 2 := by rfl

@[simp]
theorem mbstCounterexampleWeight_02 : mbstCounterexampleWeight s(0, 2) = 3 := by rfl

@[simp]
theorem mbstCounterexampleWeight_23 : mbstCounterexampleWeight s(2, 3) = 4 := by rfl

@[simp]
theorem mbstCounterexampleWeight_03 : mbstCounterexampleWeight s(0, 3) = 5 := by rfl

@[simp]
theorem mbstCounterexampleWeight_13 : mbstCounterexampleWeight s(1, 3) = 6 := by rfl

/-- Spanning tree `{(0, 1), (0, 2), (2, 3)}` of `K₄`: an MBST (bottleneck `4`) that is not an MST
(total weight `8 > 7`) and gives the wrong minimax distance `3 > 2` between `1` and `2`. -/
def mbstCounterexampleTree : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s((0 : Fin 4), 2), s((2 : Fin 4), 3)}

private def mstWitnessTree : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)}

private theorem mbstCounterexampleTree_adj_01 : mbstCounterexampleTree.Adj 0 1 := by
  rw [mbstCounterexampleTree, fromEdgeSet_adj]
  exact ⟨by simp, by decide⟩

private theorem mbstCounterexampleTree_adj_02 : mbstCounterexampleTree.Adj 0 2 := by
  rw [mbstCounterexampleTree, fromEdgeSet_adj]
  exact ⟨by simp, by decide⟩

private theorem mbstCounterexampleTree_adj_23 : mbstCounterexampleTree.Adj 2 3 := by
  rw [mbstCounterexampleTree, fromEdgeSet_adj]
  exact ⟨by simp, by decide⟩

private theorem mbstCounterexampleTree_edgeSet :
    mbstCounterexampleTree.edgeSet =
      ({s((0 : Fin 4), 1), s((0 : Fin 4), 2), s((2 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) := by
  ext e
  rw [mbstCounterexampleTree, edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
    Finset.coe_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inl rfl, by decide⟩
    · exact ⟨.inr (.inl rfl), by decide⟩
    · exact ⟨.inr (.inr rfl), by decide⟩

private theorem mstWitnessTree_edgeSet :
    mstWitnessTree.edgeSet =
      ({s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) := by
  ext e
  rw [mstWitnessTree, edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
    Finset.coe_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inl rfl, by decide⟩
    · exact ⟨.inr (.inl rfl), by decide⟩
    · exact ⟨.inr (.inr rfl), by decide⟩

private theorem mbstCounterexampleTree_isTree : mbstCounterexampleTree.IsTree := by
  classical
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  constructor
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    fin_cases v
    · exact Reachable.refl 0
    · exact mbstCounterexampleTree_adj_01.reachable
    · exact mbstCounterexampleTree_adj_02.reachable
    · exact mbstCounterexampleTree_adj_02.reachable.trans mbstCounterexampleTree_adj_23.reachable
  · have hfin : mbstCounterexampleTree.edgeFinset =
        {s((0 : Fin 4), 1), s((0 : Fin 4), 2), s((2 : Fin 4), 3)} := by
      apply Finset.coe_injective
      rw [coe_edgeFinset, mbstCounterexampleTree_edgeSet]
    rw [hfin]
    decide

private theorem mstWitnessTree_isTree : mstWitnessTree.IsTree := by
  classical
  have h01 : mstWitnessTree.Adj 0 1 := by
    rw [mstWitnessTree, fromEdgeSet_adj]; exact ⟨by simp, by decide⟩
  have h12 : mstWitnessTree.Adj 1 2 := by
    rw [mstWitnessTree, fromEdgeSet_adj]; exact ⟨by simp, by decide⟩
  have h23 : mstWitnessTree.Adj 2 3 := by
    rw [mstWitnessTree, fromEdgeSet_adj]; exact ⟨by simp, by decide⟩
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  constructor
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · have hfin : mstWitnessTree.edgeFinset =
        {s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)} := by
      apply Finset.coe_injective
      rw [coe_edgeFinset, mstWitnessTree_edgeSet]
    rw [hfin]
    decide

/-- **MBST separation and inaccurate APPD (`main.tex:140`)**: on the complete undirected graph `K₄`
with strictly distinct positive edge weights, `mbstCounterexampleTree` is an MBST that is not an
MST, and its unique `1`–`2` path has maximum edge weight strictly greater than the true minimax
path distance `minimaxDist`. -/
theorem exists_isMBST_not_isMST_and_inaccurate_appd :
    let G : SimpleGraph (Fin 4) := ⊤
    let w := mbstCounterexampleWeight
    let T := mbstCounterexampleTree
    Set.InjOn w G.edgeSet ∧
      IsMBST G w T ∧
      ¬ G.IsMST w T ∧
      ∃ hT : T.IsTree,
        minimaxDist G connected_top w 1 2 < walkMaxWeight w (treePath hT 1 2) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, mbstCounterexampleTree_isTree, ?_⟩
  · intro e₁ he₁ e₂ he₂ hw
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := by simpa using he₁
        have hcd : c ≠ d := by simpa using he₂
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          simp_all [mbstCounterexampleWeight, mbstPairWeight]
  · refine ⟨⟨le_top, mbstCounterexampleTree_isTree⟩, fun T' hT' => ?_⟩
    have hT_le : graphBottleneckWeight mbstCounterexampleTree mbstCounterexampleWeight ≤
        (4 : WithBot ℕ) := by
      rw [graphBottleneckWeight_le_iff]
      intro e he
      rw [mbstCounterexampleTree, edgeSet_fromEdgeSet] at he
      rcases he.1 with rfl | rfl | rfl <;> decide
    have h4_le : (4 : WithBot ℕ) ≤ graphBottleneckWeight T' mbstCounterexampleWeight := by
      obtain ⟨p⟩ := hT'.2.connected 3 0
      cases p with
      | @cons _ v _ hadj _ =>
        have h3v : (3 : Fin 4) ≠ v := hadj.ne
        have hw4 : (4 : ℕ) ≤ mbstCounterexampleWeight s(3, v) := by
          fin_cases v
          · decide
          · decide
          · decide
          · exact absurd rfl h3v
        exact (WithBot.coe_le_coe.mpr hw4).trans
          (le_graphBottleneckWeight_of_mem_edgeSet (T'.mem_edgeSet.mpr hadj))
    exact hT_le.trans h4_le
  · intro hMST
    have hle := hMST.2 mstWitnessTree ⟨le_top, mstWitnessTree_isTree⟩
    have hfin1 : mbstCounterexampleTree.edgeFinset =
        {s((0 : Fin 4), 1), s((0 : Fin 4), 2), s((2 : Fin 4), 3)} :=
      Finset.coe_injective (by rw [coe_edgeFinset, mbstCounterexampleTree_edgeSet])
    have hfin2 : mstWitnessTree.edgeFinset =
        {s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)} :=
      Finset.coe_injective (by rw [coe_edgeFinset, mstWitnessTree_edgeSet])
    rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, hfin1, hfin2] at hle
    have hsum1 : ∑ e ∈ ({s((0 : Fin 4), 1), s((0 : Fin 4), 2), s((2 : Fin 4), 3)} :
        Finset (Sym2 (Fin 4))), mbstCounterexampleWeight e = 8 := by decide
    have hsum2 : ∑ e ∈ ({s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)} :
        Finset (Sym2 (Fin 4))), mbstCounterexampleWeight e = 7 := by decide
    omega
  · have hpath : treePath mbstCounterexampleTree_isTree 1 2 =
        Walk.cons mbstCounterexampleTree_adj_01.symm
          (Walk.cons mbstCounterexampleTree_adj_02 Walk.nil) := by
      symm
      apply eq_treePath mbstCounterexampleTree_isTree
      rw [Walk.isPath_def]
      decide
    rw [hpath]
    have hval : walkMaxWeight mbstCounterexampleWeight
        (Walk.cons mbstCounterexampleTree_adj_01.symm
          (Walk.cons mbstCounterexampleTree_adj_02 Walk.nil)) = (3 : WithBot ℕ) := by
      simp only [walkMaxWeight_cons, walkMaxWeight_nil]
      decide
    rw [hval]
    have h12 : minimaxDist (⊤ : SimpleGraph (Fin 4)) connected_top mbstCounterexampleWeight 1 2 ≤
        (2 : WithBot ℕ) := by
      have hadj12 : (⊤ : SimpleGraph (Fin 4)).Adj 1 2 := by decide
      simpa [mbstCounterexampleWeight, mbstPairWeight] using
        minimaxDist_le_edge (⊤ : SimpleGraph (Fin 4)) connected_top mbstCounterexampleWeight hadj12
    exact lt_of_le_of_lt h12 (WithBot.coe_lt_coe.mpr (by decide : (2 : ℕ) < 3))

end MBSTSeparation

/-! ### Prim's `O(n²)` MST algorithm on dense graphs (`main.tex:201`) -/

section PrimAlgorithm

variable {n : ℕ} {W : Type*} [LinearOrder W]

/-- State of dense-graph Prim's algorithm on `Fin n` (`main.tex:201`). -/
structure PrimState (n : ℕ) (W : Type*) where
  /-- Vertices already added to the growing MST fragment. -/
  visited : Finset (Fin n)
  /-- Minimum weight of an edge connecting each vertex to `visited` (`⊤` if none yet). -/
  key : Fin n → WithTop W
  /-- Endpoint in `visited` realizing `key v` (when `key v ≠ ⊤`). -/
  parent : Fin n → Fin n
  /-- Oriented edges `(parent v, v)` selected so far. -/
  orientedEdges : List (Fin n × Fin n)

/-- Convert an oriented edge `(u, v)` to the unordered edge `s(u, v)`. -/
def edgePairToSym2 {V : Type*} (e : V × V) : Sym2 V :=
  s(e.1, e.2)

@[simp]
theorem edgePairToSym2_mk {V : Type*} (u v : V) : edgePairToSym2 (u, v) = s(u, v) := by
  rfl

/-- `edgePairToSym2 e` equals `s(e.1, e.2)`. -/
theorem edgePairToSym2_eq {V : Type*} (e : V × V) : edgePairToSym2 e = s(e.1, e.2) := by
  rfl

omit [LinearOrder W] in
/-- Unordered edges selected so far by Prim's algorithm. -/
def PrimState.edges (st : PrimState n W) : List (Sym2 (Fin n)) :=
  st.orientedEdges.map edgePairToSym2

omit [LinearOrder W] in
/-- Initialize Prim's algorithm from root vertex `⟨0, hn⟩`. -/
def primInit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) : PrimState n W :=
  let r : Fin n := ⟨0, hn⟩
  { visited := {r}
    key := fun v => if G.Adj r v then (w s(r, v) : WithTop W) else ⊤
    parent := fun _ => r
    orientedEdges := [] }

/-- Linear scan over `List.finRange n` selecting an unvisited vertex of minimum `key` value. -/
def primPickMin (st : PrimState n W) : Option (Fin n) :=
  (List.finRange n).foldl
    (fun acc v =>
      if v ∈ st.visited then acc
      else match acc with
        | none => some v
        | some best => if st.key v < st.key best then some v else some best)
    none

private theorem primPickMin_foldl_spec (st : PrimState n W) (l : List (Fin n))
    (init : Option (Fin n))
    (hinit : ∀ b, init = some b → b ∉ st.visited) :
    let res := l.foldl
      (fun acc v =>
        if v ∈ st.visited then acc
        else match acc with
          | none => some v
          | some best => if st.key v < st.key best then some v else some best)
      init
    (∀ b, res = some b → b ∉ st.visited ∧
      (∀ v ∈ l, v ∉ st.visited → st.key b ≤ st.key v) ∧
      (∀ b₀, init = some b₀ → st.key b ≤ st.key b₀)) ∧
    (res = none → init = none ∧ ∀ v ∈ l, v ∈ st.visited) := by
  induction l generalizing init with
  | nil =>
    refine ⟨fun b hb => ⟨hinit b hb, (fun _ h => by cases h), (fun b₀ h0 => by
      simp only [List.foldl_nil] at hb
      rw [hb] at h0
      cases h0
      exact le_rfl)⟩, fun h => ⟨h, fun _ hm => by cases hm⟩⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    by_cases hx : x ∈ st.visited
    · simp only [hx, ↓reduceIte]
      obtain ⟨hsome, hnone⟩ := ih init hinit
      refine ⟨fun b hb => ?_, fun h => ?_⟩
      · obtain ⟨hbnot, hxs, h0⟩ := hsome b hb
        refine ⟨hbnot, fun v hv hvnot => ?_, h0⟩
        rcases List.mem_cons.mp hv with rfl | hvxs
        · exact absurd hx hvnot
        · exact hxs v hvxs hvnot
      · obtain ⟨h0, hxs⟩ := hnone h
        refine ⟨h0, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hvxs
        · exact hx
        · exact hxs v hvxs
    · simp only [hx, ↓reduceIte]
      cases hinit_eq : init with
      | none =>
        have hinit' : ∀ b, some x = some b → b ∉ st.visited := by
          intro b hb; cases hb; exact hx
        obtain ⟨hsome, hnone⟩ := ih (some x) hinit'
        refine ⟨fun b hb => ?_, fun h => by
          obtain ⟨h0, _⟩ := hnone h; cases h0⟩
        obtain ⟨hbnot, hxs, hxle⟩ := hsome b hb
        refine ⟨hbnot, fun v hv hvnot => ?_, fun _ h0 => by cases h0⟩
        rcases List.mem_cons.mp hv with rfl | hvxs
        · exact hxle v rfl
        · exact hxs v hvxs hvnot
      | some b₀ =>
        have hb₀not : b₀ ∉ st.visited := hinit b₀ hinit_eq
        by_cases hlt : st.key x < st.key b₀
        · simp only [hlt, ↓reduceIte]
          have hinit' : ∀ b, some x = some b → b ∉ st.visited := by
            intro b hb; cases hb; exact hx
          obtain ⟨hsome, hnone⟩ := ih (some x) hinit'
          refine ⟨fun b hb => ?_, fun h => by obtain ⟨h0, _⟩ := hnone h; cases h0⟩
          obtain ⟨hbnot, hxs, hxle⟩ := hsome b hb
          refine ⟨hbnot, fun v hv hvnot => ?_, fun b₁ hb₁ => ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hvxs
            · exact hxle v rfl
            · exact hxs v hvxs hvnot
          · cases hb₁
            exact (hxle x rfl).trans (le_of_lt hlt)
        · simp only [hlt, ↓reduceIte]
          have hinit' : ∀ b, some b₀ = some b → b ∉ st.visited := by
            intro b hb; cases hb; exact hb₀not
          obtain ⟨hsome, hnone⟩ := ih (some b₀) hinit'
          refine ⟨fun b hb => ?_, fun h => by obtain ⟨h0, _⟩ := hnone h; cases h0⟩
          obtain ⟨hbnot, hxs, hb₀le⟩ := hsome b hb
          refine ⟨hbnot, fun v hv hvnot => ?_, fun b₁ hb₁ => ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hvxs
            · exact (hb₀le b₀ rfl).trans (not_lt.mp hlt)
            · exact hxs v hvxs hvnot
          · cases hb₁
            exact hb₀le b₀ rfl

/-- When `st.visited ≠ Finset.univ`, `primPickMin st` returns an unvisited vertex minimizing
`st.key`. -/
theorem primPickMin_spec {st : PrimState n W} (hproper : st.visited ≠ Finset.univ) :
    ∃ v, primPickMin st = some v ∧ v ∉ st.visited ∧
      ∀ u, u ∉ st.visited → st.key v ≤ st.key u := by
  obtain ⟨hsome, hnone⟩ := primPickMin_foldl_spec st (List.finRange n) none (fun _ h => by cases h)
  cases hres : primPickMin st with
  | none =>
    have hall := (hnone hres).2
    exact absurd (Finset.eq_univ_of_forall fun v => hall v (List.mem_finRange v)) hproper
  | some v =>
    obtain ⟨hvnot, hmin, _⟩ := hsome v hres
    exact ⟨v, rfl, hvnot, fun u hu => hmin u (List.mem_finRange u) hu⟩

/-- One step of dense-graph Prim's algorithm: pick the unvisited vertex `v*` of minimum `key`,
add edge `s(parent v*, v*)`, and relax `key` for all remaining vertices (`2n` operations). -/
def primStep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (st : PrimState n W) : PrimState n W :=
  match primPickMin st with
  | none => st
  | some v =>
    let visited' := insert v st.visited
    let key' : Fin n → WithTop W := fun x =>
      if x ∉ visited' ∧ G.Adj v x ∧ (w s(v, x) : WithTop W) < st.key x then
        (w s(v, x) : WithTop W)
      else st.key x
    let parent' : Fin n → Fin n := fun x =>
      if x ∉ visited' ∧ G.Adj v x ∧ (w s(v, x) : WithTop W) < st.key x then
        v
      else st.parent x
    { visited := visited'
      key := key'
      parent := parent'
      orientedEdges := (st.parent v, v) :: st.orientedEdges }

/-- Run dense-graph Prim's algorithm for `n - 1` steps on `(G, w)`. -/
def primRun (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) : PrimState n W :=
  (primStep G w)^[n - 1] (primInit G w hn)

/-- The oriented edge list returned by Prim's algorithm on `(G, w)`. -/
def primOrientedEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) : List (Fin n × Fin n) :=
  (primRun G w hn).orientedEdges

/-- The unordered edge list returned by Prim's algorithm on `(G, w)`. -/
def primEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) : List (Sym2 (Fin n)) :=
  (primRun G w hn).edges

/-- `primEdges` is the image of `primOrientedEdges` under `edgePairToSym2`. -/
theorem primEdges_eq_map (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) :
    primEdges G w hn = (primOrientedEdges G w hn).map edgePairToSym2 := by
  rfl

/-- The spanning tree graph constructed by Prim's algorithm on `(G, w)` (`main.tex:201`). -/
def primTree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet { e | e ∈ primEdges G w hn }

/-- Computable decidable adjacency for `primTree G w hn`. -/
instance instDecidableRelPrimTree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (hn : 0 < n) : DecidableRel (primTree G w hn).Adj := fun a b =>
  decidable_of_iff (s(a, b) ∈ primEdges G w hn ∧ a ≠ b) (by
    rw [primTree, fromEdgeSet_adj]
    rfl)

/-- Exact elementary operation count of dense-graph Prim's algorithm on `n` vertices:
`n` key initializations plus `n - 1` iterations each scanning `n` vertices to select the minimum
key and `n` vertices to relax keys (`main.tex:201`). -/
def primOps (n : ℕ) : ℕ :=
  n + (n - 1) * (2 * n)

/-- Dense-graph Prim's algorithm performs at most `2 * n²` elementary operations
(`main.tex:201`). -/
theorem primOps_le_two_sq (n : ℕ) : primOps n ≤ 2 * n ^ 2 := by
  unfold primOps
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- Loop invariant for Prim's algorithm after `k` steps. -/
private structure PrimInv [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → W) (hn : 0 < n)
    (st : PrimState n W) (k : ℕ) : Prop where
  card_visited : st.visited.card = k + 1
  root_mem : (⟨0, hn⟩ : Fin n) ∈ st.visited
  edges_nodup : st.edges.Nodup
  edges_length : st.edges.length = k
  edges_non_diag : ∀ e ∈ st.edges, ¬ e.IsDiag
  frag_subset : ∀ ⦃x y : Fin n⦄,
    (SimpleGraph.fromEdgeSet { e | e ∈ st.edges }).Adj x y → x ∈ st.visited ∧ y ∈ st.visited
  frag_reachable : ∀ v ∈ st.visited,
    (SimpleGraph.fromEdgeSet { e | e ∈ st.edges }).Reachable ⟨0, hn⟩ v
  extends_to_mst : ∃ T, G.IsMST w T ∧ SimpleGraph.fromEdgeSet { e | e ∈ st.edges } ≤ T
  key_top : ∀ v ∉ st.visited, st.key v = ⊤ → ∀ u ∈ st.visited, ¬ G.Adj u v
  key_coe : ∀ v ∉ st.visited, ∀ a : W, st.key v = (a : WithTop W) →
    st.parent v ∈ st.visited ∧ G.Adj (st.parent v) v ∧ w s(st.parent v, v) = a
  key_le : ∀ v ∉ st.visited, ∀ u ∈ st.visited, G.Adj u v → st.key v ≤ (w s(u, v) : WithTop W)

private theorem primInv_init [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    PrimInv G w hn (primInit G w hn) 0 := by
  obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST hconn w
  refine
    { card_visited := by simp [primInit]
      root_mem := by simp [primInit]
      edges_nodup := by simp [primInit, PrimState.edges]
      edges_length := by simp [primInit, PrimState.edges]
      edges_non_diag := by simp [primInit, PrimState.edges]
      frag_subset := by intro x y h; simp [primInit, PrimState.edges] at h
      frag_reachable := by
        intro v hv
        simp only [primInit, Finset.mem_singleton] at hv
        subst hv
        exact Reachable.refl _
      extends_to_mst := ⟨T, hT, by
        intro x y h
        simp [primInit, PrimState.edges] at h⟩
      key_top := by
        intro v _ htop u hu
        simp only [primInit, Finset.mem_singleton] at hu htop
        subst hu
        intro hadj
        simp [hadj] at htop
      key_coe := by
        intro v _ a ha
        simp only [primInit] at ha ⊢
        split_ifs at ha with hadj
        · cases ha
          exact ⟨Finset.mem_singleton_self _, hadj, rfl⟩
        · cases ha
      key_le := by
        intro v _ u hu hadj
        simp only [primInit, Finset.mem_singleton] at hu ⊢
        subst hu
        simp [hadj] }

private theorem primInv_step [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) {st : PrimState n W} {k : ℕ}
    (hinv : PrimInv G w hn st k) (hk : k + 1 < n) :
    PrimInv G w hn (primStep G w st) (k + 1) := by
  have hproper : st.visited ≠ Finset.univ := by
    intro huniv
    have hc : st.visited.card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hc2 := hinv.card_visited
    omega
  obtain ⟨v, hv_pick, hv_not, hv_min⟩ := primPickMin_spec hproper
  have hkey_ne_top : st.key v ≠ ⊤ := by
    intro htop
    obtain ⟨e, he_out⟩ := SimpleGraph.exists_isOutgoingEdge hconn ⟨⟨0, hn⟩, hinv.root_mem⟩ hproper
    obtain ⟨heG, u₀, hu₀, v₀, hv₀, rfl⟩ := he_out
    have hle : st.key v ≤ (w s(u₀, v₀) : WithTop W) :=
      (hv_min v₀ hv₀).trans (hinv.key_le v₀ hv₀ u₀ hu₀ (G.mem_edgeSet.mp heG))
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hkey_ne_top
  obtain ⟨hp_mem, hp_adj, hp_w⟩ := hinv.key_coe v hv_not a ha.symm
  have hmoe : SimpleGraph.IsMOE G w st.visited s(st.parent v, v) := by
    refine ⟨SimpleGraph.isOutgoingEdge_mk.mpr ⟨hp_adj, .inl ⟨hp_mem, hv_not⟩⟩, fun e' he' => ?_⟩
    obtain ⟨he'G, u', hu', v', hv', rfl⟩ := he'
    have hle : (a : WithTop W) ≤ (w s(u', v') : WithTop W) := by
      rw [ha]
      exact (hv_min v' hv').trans (hinv.key_le v' hv' u' hu' (G.mem_edgeSet.mp he'G))
    rw [hp_w]
    exact WithTop.coe_le_coe.mp hle
  obtain ⟨T₀, hT₀, hH_le_T₀⟩ := hinv.extends_to_mst
  obtain ⟨T₁, hT₁, hsup_le_T₁⟩ :=
    hT₀.exists_sup_edge_of_isMOE hH_le_T₀ hinv.frag_subset hmoe
  have hstep_eq : primStep G w st =
      { visited := insert v st.visited
        key := fun x =>
          if x ∉ insert v st.visited ∧ G.Adj v x ∧ (w s(v, x) : WithTop W) < st.key x then
            (w s(v, x) : WithTop W)
          else st.key x
        parent := fun x =>
          if x ∉ insert v st.visited ∧ G.Adj v x ∧ (w s(v, x) : WithTop W) < st.key x then
            v
          else st.parent x
        orientedEdges := (st.parent v, v) :: st.orientedEdges } := by
    simp [primStep, hv_pick]
  have hnew_not_mem : s(st.parent v, v) ∉ st.edges := by
    intro hmem
    have hadjH : (SimpleGraph.fromEdgeSet { e | e ∈ st.edges }).Adj (st.parent v) v :=
      (fromEdgeSet_adj ..).mpr ⟨hmem, hp_adj.ne⟩
    exact hv_not (hinv.frag_subset hadjH).2
  have hedges_cons :
      ({ visited := insert v st.visited
         key := fun x =>
           if x ∉ insert v st.visited ∧ G.Adj v x ∧ (w s(v, x) : WithTop W) < st.key x then
             (w s(v, x) : WithTop W)
           else st.key x
         parent := fun x =>
           if x ∉ insert v st.visited ∧ G.Adj v x ∧ (w s(v, x) : WithTop W) < st.key x then
             v
           else st.parent x
         orientedEdges := (st.parent v, v) :: st.orientedEdges } : PrimState n W).edges =
      s(st.parent v, v) :: st.edges := by
    rfl
  have hfrom_eq :
      SimpleGraph.fromEdgeSet { e | e ∈ s(st.parent v, v) :: st.edges } =
      SimpleGraph.fromEdgeSet { e | e ∈ st.edges } ⊔ SimpleGraph.edge (st.parent v) v := by
    ext x y
    simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, List.mem_cons, sup_adj, edge_adj, Sym2.eq_iff]
    tauto
  rw [hstep_eq]
  refine
    { card_visited := by rw [Finset.card_insert_of_notMem hv_not, hinv.card_visited]
      root_mem := Finset.mem_insert_of_mem hinv.root_mem
      edges_nodup := by rw [hedges_cons]; exact List.nodup_cons.mpr ⟨hnew_not_mem, hinv.edges_nodup⟩
      edges_length := by rw [hedges_cons]; simp [hinv.edges_length]
      edges_non_diag := by
        rw [hedges_cons]
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · simpa using hp_adj.ne
        · exact hinv.edges_non_diag e he'
      frag_subset := by
        rw [hedges_cons, hfrom_eq]
        intro x y hxy
        rw [sup_adj] at hxy
        rcases hxy with hold | hnew
        · obtain ⟨hx, hy⟩ := hinv.frag_subset hold
          exact ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hy⟩
        · rw [edge_adj] at hnew
          rcases hnew.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]
            exact ⟨Finset.mem_insert_of_mem hp_mem, Finset.mem_insert_self v _⟩
          · rw [hx, hy]
            exact ⟨Finset.mem_insert_self v _, Finset.mem_insert_of_mem hp_mem⟩
      frag_reachable := by
        rw [hedges_cons, hfrom_eq]
        intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hx_old
        · rw [hxv]
          have hreach_p : (SimpleGraph.fromEdgeSet { e | e ∈ st.edges } ⊔
              SimpleGraph.edge (st.parent v) v).Reachable ⟨0, hn⟩ (st.parent v) :=
            (hinv.frag_reachable (st.parent v) hp_mem).mono le_sup_left
          have hadj_pv : (SimpleGraph.fromEdgeSet { e | e ∈ st.edges } ⊔
              SimpleGraph.edge (st.parent v) v).Adj (st.parent v) v :=
            (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hp_adj.ne⟩))
          exact hreach_p.trans hadj_pv.reachable
        · exact (hinv.frag_reachable x hx_old).mono le_sup_left
      extends_to_mst := ⟨T₁, hT₁, by rw [hedges_cons, hfrom_eq]; exact hsup_le_T₁⟩
      key_top := by
        intro x hx htop u hu
        have hx_not : x ∉ st.visited := fun h => hx (Finset.mem_insert_of_mem h)
        dsimp only at htop
        split_ifs at htop with hcond
        · cases htop
        · rcases Finset.mem_insert.mp hu with rfl | hu_old
          · intro hadj_vx
            apply hcond
            refine ⟨hx, hadj_vx, ?_⟩
            rw [htop]
            exact WithTop.coe_lt_top _
          · exact hinv.key_top x hx_not htop u hu_old
      key_coe := by
        intro x hx b hb
        have hx_not : x ∉ st.visited := fun h => hx (Finset.mem_insert_of_mem h)
        dsimp only at hb ⊢
        split_ifs at hb ⊢ with hcond
        · cases hb
          exact ⟨Finset.mem_insert_self v _, hcond.2.1, rfl⟩
        · obtain ⟨hpm, hpa, hpw⟩ := hinv.key_coe x hx_not b hb
          exact ⟨Finset.mem_insert_of_mem hpm, hpa, hpw⟩
      key_le := by
        intro x hx u hu hadj_ux
        have hx_not : x ∉ st.visited := fun h => hx (Finset.mem_insert_of_mem h)
        dsimp only
        split_ifs with hcond
        · rcases Finset.mem_insert.mp hu with rfl | hu_old
          · exact le_rfl
          · exact (le_of_lt hcond.2.2).trans (hinv.key_le x hx_not u hu_old hadj_ux)
        · rcases Finset.mem_insert.mp hu with rfl | hu_old
          · by_contra hgt
            exact hcond ⟨hx, hadj_ux, not_le.mp hgt⟩
          · exact hinv.key_le x hx_not u hu_old hadj_ux }

private theorem primInv_iterate [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    ∀ k ≤ n - 1, PrimInv G w hn ((primStep G w)^[k] (primInit G w hn)) k := by
  intro k hk
  induction k with
  | zero => exact primInv_init hconn w hn
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact primInv_step hconn w hn (ih (by omega)) (by omega)

/-- **Correctness of dense-graph Prim's algorithm (`main.tex:201`)**: for any finite connected
undirected graph `G` on `Fin n` (`0 < n`) and any weight function `w` into an ordered cancellative
commutative monoid (possibly with tied edge weights), `primTree G w hn` is a minimum spanning tree
of `(G, w)`, and `primEdges G w hn` is a duplicate-free list of its `n - 1` edges. -/
theorem primTree_isMST [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    G.IsMST w (primTree G w hn) ∧
      (primEdges G w hn).Nodup ∧
      (primEdges G w hn).length = n - 1 ∧
      ∀ e, e ∈ primEdges G w hn ↔ e ∈ (primTree G w hn).edgeSet := by
  classical
  have hinv := primInv_iterate hconn w hn (n - 1) le_rfl
  have hcard_univ : (primRun G w hn).visited = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hcard : (primRun G w hn).visited.card = n - 1 + 1 := hinv.card_visited
    rw [hcard, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hH_le_T⟩ := hinv.extends_to_mst
  have hH_conn : (primTree G w hn).Connected := by
    rw [connected_iff_exists_forall_reachable]
    exact ⟨⟨0, hn⟩, fun v => hinv.frag_reachable v (hcard_univ ▸ Finset.mem_univ v)⟩
  have hH_tree : (primTree G w hn).IsTree :=
    ⟨hH_conn, hT.1.2.isAcyclic.anti hH_le_T⟩
  have hH_eq_T : primTree G w hn = T := by
    have hsub : (primTree G w hn).edgeFinset ⊆ T.edgeFinset := edgeFinset_mono hH_le_T
    have hcard : (primTree G w hn).edgeFinset.card = T.edgeFinset.card := by
      have h1 := hH_tree.card_edgeFinset
      have h2 := hT.1.2.card_edgeFinset
      omega
    have hfin := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [← SimpleGraph.edgeSet_inj, ← (primTree G w hn).coe_edgeFinset, ← T.coe_edgeFinset, hfin]
  refine ⟨hH_eq_T ▸ hT, hinv.edges_nodup, hinv.edges_length, fun e => ?_⟩
  rw [primTree, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h, hinv.edges_non_diag e h⟩, fun h => h.1⟩

end PrimAlgorithm

end Papers.arxiv_2407_07058
