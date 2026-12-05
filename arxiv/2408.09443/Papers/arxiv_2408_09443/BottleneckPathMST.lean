module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill V. Kaymakov, Dmitry S. Malyshev,
   "Efficient Online Sensitivity Analysis For The Injective Bottleneck Path Problem",
   arXiv:2408.09443, https://arxiv.org/abs/2408.09443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Papers.arxiv_2408_09443.CombinatorialTolerances
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bottleneck Paths, Maximum Spanning Trees, Statement 2, and MSTP Sensitivity

Formalization of the Bottleneck Path Problem (BPP), maximum spanning trees (MSTP), Statement 2
(`main.tex:145-171`), and Tarjan's MSTP tolerance and replacement-edge characterizations
(`main.tex:203-218`) from `arXiv:2408.09443`.

Upstream carriers and theorems reused directly from `CslibFrontier`:
* `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`,
  `SimpleGraph.exists_isMST`, `SimpleGraph.IsMST.eq_of_injOn`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`),
* `SimpleGraph.edgeSide`, `SimpleGraph.mem_edgeSide`, `SimpleGraph.mem_edgeSide_swap`,
  `SimpleGraph.mem_edgeSide_of_mem_darts`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide`),
* `SimpleGraph.IsTree.pathTo`, `SimpleGraph.IsTree.isPath_pathTo`, `SimpleGraph.IsTree.eq_pathTo`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`).

## Main definitions

* `IsMaxST`: maximum-weight spanning tree of `(G, c)`, defined as `G.IsMST (-c) T`.
* `graphEdgeFinset`: finite edge set of a graph on a `[Finite V]` vertex type.
* `treePath`, `treePathEdgeSet`: unique path `T(u, v)` in a tree `T` and its undirected edge set.
* `stPathEdges`, `pathBottleneck`, `bottleneckValue`: BPP feasible paths, path bottleneck capacity,
  and max-min bottleneck value `b_G(s, t)`.
* `mstFeasible`, `mstUpperTolerance`, `mstLowerTolerance`: MSTP as an additive maximization
  problem and its upper/lower tolerances.
* `IsUpperReplacement`, `IsLowerReplacement`: MSTP replacement edges (`main.tex:214-217`).

## Main results

* `statement2_mst_bottleneck`: Statement 2 (`main.tex:167-170`) — for any maximum spanning tree `T`
  and `s ≠ t`, the minimum capacity on `T(s, t)` equals `b_G(s, t)`.
* `swap_upperReplacement_isMaxST_with`, `swap_lowerReplacement_isMaxST_without`: optimality of
  swapped trees `(T \ {e'}) ∪ {e}` and `(T \ {e}) ∪ {e'}` (`main.tex:217`).
* `mstUpperTolerance_of_mem`, `mstLowerTolerance_of_notMem`, `mstUpperTolerance_of_replacement`,
  `mstLowerTolerance_of_bridge`, `mstLowerTolerance_of_replacement`: Tarjan's MSTP tolerance
  formulas (`main.tex:208-210`, with `l_T(xy) = +∞` repaired from the `-∞` sign typo at
  `main.tex:208`).
* `mstLowerTolerance_notMem_counterexample`: `K_3` counterexample to the literal `l_T(xy) = -∞`
  formula at `main.tex:208`.
-/

public section

namespace Papers.arxiv_2408_09443

open SimpleGraph

section MaxSpanningTree

variable {V : Type*}

/-- `T` is a maximum-weight spanning tree of `(G, c)` iff `T` is a minimum-weight spanning tree
for the negated weight function `-c` (`main.tex:162`). -/
def IsMaxST (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  G.IsMST (fun e ↦ -c e) T

theorem isMaxST_iff_isMST_neg {G T : SimpleGraph V} {c : Sym2 V → ℝ} :
    IsMaxST G c T ↔ G.IsMST (fun e ↦ -c e) T := by
  unfold IsMaxST; rfl

theorem IsMaxST.isSpanningTree {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) : G.IsSpanningTree T :=
  hT.1

theorem IsMaxST.le {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) : T ≤ G :=
  hT.1.1

theorem IsMaxST.isTree {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) : T.IsTree :=
  hT.1.2

/-- The edge set of `H : SimpleGraph V` as a `Finset (Sym2 V)` on any `[Finite V]`, without
requiring decidable adjacency. -/
noncomputable def graphEdgeFinset [Finite V] (H : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite H.edgeSet).toFinset

@[simp]
theorem mem_graphEdgeFinset [Finite V] {H : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdgeFinset H ↔ e ∈ H.edgeSet :=
  Set.Finite.mem_toFinset _

theorem graphEdgeFinset_inj [Finite V] {H₁ H₂ : SimpleGraph V} :
    graphEdgeFinset H₁ = graphEdgeFinset H₂ ↔ H₁ = H₂ := by
  rw [← SimpleGraph.edgeSet_inj, Finset.ext_iff, Set.ext_iff]
  simp only [mem_graphEdgeFinset]

theorem sumObj_graphEdgeFinset [Finite V] (H : SimpleGraph V) (c : Sym2 V → ℝ) :
    sumObj c (graphEdgeFinset H) = SimpleGraph.edgeWeightSum H c := by
  have := Fintype.ofFinite V
  classical
  have hEq : graphEdgeFinset H = H.edgeFinset := by
    ext e
    simp [mem_graphEdgeFinset, mem_edgeFinset]
  rw [sumObj_eq_sum, hEq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]

theorem edgeWeightSum_neg [Finite V] (H : SimpleGraph V) (c : Sym2 V → ℝ) :
    SimpleGraph.edgeWeightSum H (fun e ↦ -c e) = -SimpleGraph.edgeWeightSum H c := by
  have := Fintype.ofFinite V
  classical
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
    Finset.sum_neg_distrib]

theorem isMaxST_iff [Finite V] {G T : SimpleGraph V} {c : Sym2 V → ℝ} :
    IsMaxST G c T ↔
      G.IsSpanningTree T ∧
        ∀ T', G.IsSpanningTree T' →
          SimpleGraph.edgeWeightSum T' c ≤ SimpleGraph.edgeWeightSum T c := by
  unfold IsMaxST SimpleGraph.IsMST
  constructor
  · rintro ⟨hST, hmin⟩
    refine ⟨hST, fun T' hT' ↦ ?_⟩
    have h := hmin T' hT'
    rw [edgeWeightSum_neg, edgeWeightSum_neg] at h
    linarith
  · rintro ⟨hST, hmax⟩
    refine ⟨hST, fun T' hT' ↦ ?_⟩
    rw [edgeWeightSum_neg, edgeWeightSum_neg]
    linarith [hmax T' hT']

/-- Every finite connected simple graph admits a maximum-weight spanning tree. -/
theorem exists_isMaxST [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (c : Sym2 V → ℝ) :
    ∃ T, IsMaxST G c T :=
  SimpleGraph.exists_isMST hconn (fun e ↦ -c e)

/-- Under injective edge capacities on `G.edgeSet`, the maximum spanning tree is unique. -/
theorem IsMaxST.eq_of_injOn [Finite V] {G T₁ T₂ : SimpleGraph V} {c : Sym2 V → ℝ}
    (hinj : Set.InjOn c G.edgeSet) (h₁ : IsMaxST G c T₁) (h₂ : IsMaxST G c T₂) :
    T₁ = T₂ := by
  have hneg : Set.InjOn (fun e ↦ -c e) G.edgeSet := fun e₁ he₁ e₂ he₂ heq ↦
    hinj he₁ he₂ (neg_inj.mp heq)
  exact SimpleGraph.IsMST.eq_of_injOn hneg h₁ h₂

end MaxSpanningTree

section TreePathsAndSwaps

variable {V : Type*}

/-- The unique simple path `T(u, v)` from `u` to `v` in a tree `T` (`main.tex:179`). -/
noncomputable def treePath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  hT.pathTo v u

theorem treePath_isPath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).IsPath :=
  hT.isPath_pathTo v u

theorem eq_treePath {T : SimpleGraph V} (hT : T.IsTree) {u v : V} {q : T.Walk u v}
    (hq : q.IsPath) : q = treePath hT u v :=
  hT.eq_pathTo v hq

theorem treePath_reverse {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  eq_treePath hT (treePath_isPath hT u v).reverse

theorem treePath_edges_toFinset_symm [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) :
    (treePath hT u v).edges.toFinset = (treePath hT v u).edges.toFinset := by
  rw [← treePath_reverse hT u v, Walk.edges_reverse, List.toFinset_reverse]

/-- The edge set `E_{T(x, y)}` of the unique tree path between the endpoints of `e = s(x, y)`. -/
noncomputable def treePathEdgeSet [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) :
    Sym2 V → Finset (Sym2 V) :=
  Sym2.lift ⟨fun u v ↦ (treePath hT u v).edges.toFinset,
    fun u v ↦ treePath_edges_toFinset_symm hT u v⟩

@[simp]
theorem treePathEdgeSet_mk [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    treePathEdgeSet hT s(u, v) = (treePath hT u v).edges.toFinset := by
  unfold treePathEdgeSet
  rfl

theorem mem_treePathEdgeSet_mk [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {e : Sym2 V} :
    e ∈ treePathEdgeSet hT s(u, v) ↔ e ∈ (treePath hT u v).edges := by
  simp [treePathEdgeSet_mk]

theorem treePathEdgeSet_nonempty_of_not_isDiag [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {e : Sym2 V} (hnd : ¬e.IsDiag) :
    (treePathEdgeSet hT e).Nonempty := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [treePathEdgeSet_mk]
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    cases hp : treePath hT u v with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj rest =>
      exact ⟨s(u, w), List.mem_toFinset.mpr (by simp)⟩

/-- Fundamental cut characterization of tree paths: an edge `s(a, b)` of `T` lies on `T(u, v)`
iff `u` and `v` lie on opposite sides of `T - s(a, b)` (`main.tex:182-183`). -/
theorem mem_treePath_edges_iff_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (hab : T.Adj a b) (u v : V) :
    s(a, b) ∈ (treePath hT u v).edges ↔
      (u ∈ T.edgeSide a b ↔ v ∉ T.edgeSide a b) := by
  constructor
  · intro hmem
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp hmem
    obtain ⟨hdu, hdv⟩ := SimpleGraph.mem_edgeSide_of_mem_darts hT.isAcyclic
      (treePath_isPath hT u v) hd
    rcases Sym2.eq_iff.mp hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hdu hdv
      exact ⟨fun _ ↦ hdv, fun _ ↦ hdu⟩
    · rw [h1, h2] at hdu hdv
      have hu' : u ∉ T.edgeSide a b := (SimpleGraph.mem_edgeSide_swap hT hab u).mp hdu
      have hv' : v ∈ T.edgeSide a b := by
        by_contra hnot
        exact hdv ((SimpleGraph.mem_edgeSide_swap hT hab v).mpr hnot)
      exact ⟨fun hu ↦ absurd hu hu', fun hv ↦ absurd hv' hv⟩
  · intro hsep
    by_contra hnot
    have hreach : (T.deleteEdges {s(a, b)}).Reachable u v :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨treePath hT u v, hnot⟩
    have hiff : u ∈ T.edgeSide a b ↔ v ∈ T.edgeSide a b := by
      rw [SimpleGraph.mem_edgeSide, SimpleGraph.mem_edgeSide]
      exact ⟨fun hu ↦ hu.trans hreach, fun hv ↦ hv.trans hreach.symm⟩
    tauto

/-- Triangle property for tree paths: every edge on `T(u, w)` lies on `T(u, v)` or `T(v, w)`. -/
theorem mem_treePath_edges_of_trans [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} {e : Sym2 V} (he : e ∈ (treePath hT u w).edges) :
    e ∈ (treePath hT u v).edges ∨ e ∈ (treePath hT v w).edges := by
  have := Fintype.ofFinite V
  have heT : e ∈ T.edgeSet := (treePath hT u w).edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := T.mem_edgeSet.mp heT
    rw [mem_treePath_edges_iff_edgeSide hT hab] at he ⊢
    rw [mem_treePath_edges_iff_edgeSide hT hab]
    by_cases hv : v ∈ T.edgeSide a b <;> tauto

/-- Fundamental cycle-exchange on a tree: adding a non-tree edge `s(u, v)` (`u ≠ v`) and deleting
any edge `e'` on `T(u, v)` yields a tree with the exact swapped edge-weight sum. -/
theorem swap_edge_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) (hnotMem : s(u, v) ∉ T.edgeSet)
    {e' : Sym2 V} (he' : e' ∈ (treePath hT u v).edges) (c : Sym2 V → ℝ) :
    let T' := (T ⊔ SimpleGraph.edge u v).deleteEdges {e'}
    T'.IsTree ∧ e' ∈ T.edgeSet ∧ e' ≠ s(u, v) ∧
      SimpleGraph.edgeWeightSum T' c + c e' = SimpleGraph.edgeWeightSum T c + c s(u, v) := by
  have := Fintype.ofFinite V
  classical
  intro T'
  have he'T : e' ∈ T.edgeSet := (treePath hT u v).edges_subset_edgeSet he'
  have hne : e' ≠ s(u, v) := fun h ↦ hnotMem (h ▸ he'T)
  have hadj_vu : (T ⊔ SimpleGraph.edge u v).Adj v u :=
    (SimpleGraph.sup_adj T (SimpleGraph.edge u v) v u).mpr
      (.inr ((SimpleGraph.edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, huv.symm⟩))
  let p_sup : (T ⊔ SimpleGraph.edge u v).Walk u v := (treePath hT u v).mapLe le_sup_left
  have hp_sup : p_sup.IsPath := (treePath_isPath hT u v).mapLe le_sup_left
  have hnot_p : s(v, u) ∉ p_sup.edges := by
    rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq, Sym2.eq_swap]
    exact fun hm ↦ hnotMem ((treePath hT u v).edges_subset_edgeSet hm)
  have hcyc : (Walk.cons hadj_vu p_sup).IsCycle :=
    Path.cons_isCycle ⟨p_sup, hp_sup⟩ hadj_vu hnot_p
  have he'_cyc : e' ∈ (Walk.cons hadj_vu p_sup).edges := by
    rw [Walk.edges_cons]
    exact List.mem_cons_of_mem _ (by simpa [p_sup] using he')
  have hnot_bridge : ¬(T ⊔ SimpleGraph.edge u v).IsBridge e' := fun hb ↦
    hb.notMem_edges_of_isCycle hcyc he'_cyc
  have hconn_sup : (T ⊔ SimpleGraph.edge u v).Connected := hT.connected.mono le_sup_left
  have hconn' : T'.Connected :=
    hconn_sup.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
  have hedge_fin : T'.edgeFinset = (insert s(u, v) T.edgeFinset).erase e' := by
    ext z
    have hdiag : z = s(u, v) → z ∉ Sym2.diagSet := by rintro rfl; simpa using huv
    simp only [T', mem_edgeFinset, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge, Set.mem_sdiff,
      Set.mem_union, Set.mem_singleton_iff, Finset.mem_erase, Finset.mem_insert]
    tauto
  have he'_ins : e' ∈ insert s(u, v) T.edgeFinset :=
    Finset.mem_insert_of_mem (mem_edgeFinset.mpr he'T)
  have hnot_fin : s(u, v) ∉ T.edgeFinset := mem_edgeFinset.not.mpr hnotMem
  have hcard' : T'.edgeFinset.card + 1 = Fintype.card V := by
    rw [hedge_fin, Finset.card_erase_of_mem he'_ins, Finset.card_insert_of_notMem hnot_fin,
      Nat.add_sub_cancel, hT.card_edgeFinset]
  have htree' : T'.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card]
    exact ⟨hconn', hcard'⟩
  have hsum : SimpleGraph.edgeWeightSum T' c + c e' =
      SimpleGraph.edgeWeightSum T c + c s(u, v) := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      hedge_fin, Finset.sum_erase_add _ _ he'_ins, Finset.sum_insert hnot_fin,
      add_comm (c s(u, v))]
  exact ⟨htree', he'T, hne, hsum⟩

/-- Cycle property of a maximum spanning tree: every edge `e'` on the tree path between the
endpoints of a non-tree edge `e ∈ E_G \ E_T` has capacity at least `c e`. -/
theorem IsMaxST.le_of_mem_treePath [Finite V] {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {u v : V} (hadj : G.Adj u v) (hnotMem : s(u, v) ∉ T.edgeSet)
    {e' : Sym2 V} (he' : e' ∈ (treePath hT.isTree u v).edges) :
    c s(u, v) ≤ c e' := by
  obtain ⟨htree', _, _, hsum⟩ := swap_edge_isTree hT.isTree hadj.ne hnotMem he' c
  have hleG : (T ⊔ SimpleGraph.edge u v).deleteEdges {e'} ≤ G :=
    (deleteEdges_le _).trans (sup_le hT.le ((edge_le_iff _).2 (.inr hadj)))
  have hmax := (isMaxST_iff.mp hT).2 _ ⟨hleG, htree'⟩
  linarith

/-- Strict cycle property when capacities are injective on `G.edgeSet`. -/
theorem IsMaxST.lt_of_mem_treePath_of_injOn [Finite V] {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) (hinj : Set.InjOn c G.edgeSet)
    {u v : V} (hadj : G.Adj u v) (hnotMem : s(u, v) ∉ T.edgeSet)
    {e' : Sym2 V} (he' : e' ∈ (treePath hT.isTree u v).edges) :
    c s(u, v) < c e' := by
  have hle := hT.le_of_mem_treePath hadj hnotMem he'
  have he'T : e' ∈ T.edgeSet := (treePath hT.isTree u v).edges_subset_edgeSet he'
  have hne : s(u, v) ≠ e' := fun h ↦ hnotMem (h ▸ he'T)
  exact lt_of_le_of_ne hle fun heq ↦
    hne (hinj (G.mem_edgeSet.mpr hadj) (edgeSet_mono hT.le he'T) heq)

/-- Cut property of a maximum spanning tree: for any tree edge `e = s(a, b) ∈ T` and any edge
`e'` of `G` crossing the fundamental cut `(edgeSide T a b, (edgeSide T a b)ᶜ)`, `c e' ≤ c e`. -/
theorem IsMaxST.le_of_crosses_edgeSide [Fintype V] {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {a b : V} (hab : T.Adj a b)
    {x y : V} (hxy : G.Adj x y) (hx : x ∈ T.edgeSide a b) (hy : y ∉ T.edgeSide a b) :
    c s(x, y) ≤ c s(a, b) := by
  by_cases hmem : s(x, y) ∈ T.edgeSet
  · have hTxy : T.Adj x y := T.mem_edgeSet.mp hmem
    have heq : s(x, y) = s(a, b) := by
      by_contra hne
      have hreach : (T.deleteEdges {s(a, b)}).Reachable x y :=
        SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨hTxy, hne⟩)
      exact hy (SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hx).trans hreach))
    rw [heq]
  · have hab_on : s(a, b) ∈ (treePath hT.isTree x y).edges :=
      (mem_treePath_edges_iff_edgeSide hT.isTree hab x y).mpr ⟨fun _ ↦ hy, fun _ ↦ hx⟩
    exact hT.le_of_mem_treePath hxy hmem hab_on

end TreePathsAndSwaps

section BottleneckPathAndStatement2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasible `s`-`t` simple-path edge sets `𝒫_{st}` in `G` (`main.tex:145-146`). -/
noncomputable def stPathEdges (G : SimpleGraph V) (s t : V) : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun S ↦ ∃ p : G.Path s t, p.1.edges.toFinset = S

theorem mem_stPathEdges {G : SimpleGraph V} {s t : V} {S : Finset (Sym2 V)} :
    S ∈ stPathEdges G s t ↔ ∃ p : G.Path s t, p.1.edges.toFinset = S := by
  unfold stPathEdges
  simp

theorem stPathEdges_nonempty_mem {G : SimpleGraph V} {s t : V} (hst : s ≠ t)
    {S : Finset (Sym2 V)} (hS : S ∈ stPathEdges G s t) : S.Nonempty := by
  obtain ⟨⟨p, _⟩, rfl⟩ := mem_stPathEdges.mp hS
  cases p with
  | nil => exact absurd rfl hst
  | @cons _ w _ hadj rest => exact ⟨s(s, w), List.mem_toFinset.mpr (by simp)⟩

/-- Minimum edge capacity along a walk `p` in `EReal` (`main.tex:145`). -/
noncomputable def pathBottleneck {G : SimpleGraph V} (c : Sym2 V → ℝ) {s t : V}
    (p : G.Walk s t) : EReal :=
  minObj c p.edges.toFinset

omit [Fintype V] in
theorem pathBottleneck_eq {G : SimpleGraph V} (c : Sym2 V → ℝ) {s t : V} (p : G.Walk s t) :
    pathBottleneck c p = minObj c p.edges.toFinset := by
  unfold pathBottleneck; rfl

/-- Bottleneck value `b_G(s, t) = max_{P ∈ 𝒫_{st}} min_{e ∈ P} c(e)` (`main.tex:145`). -/
noncomputable def bottleneckValue (G : SimpleGraph V) (c : Sym2 V → ℝ) (s t : V) : EReal :=
  maxVal minObj (stPathEdges G s t) c

theorem bottleneckValue_eq (G : SimpleGraph V) (c : Sym2 V → ℝ) (s t : V) :
    bottleneckValue G c s t = maxVal minObj (stPathEdges G s t) c := by
  unfold bottleneckValue; rfl

/-- **Statement 2** (`main.tex:167-170`): let `T` be an arbitrary maximum spanning tree of
`(G, c)`. Then for any distinct vertices `s, t ∈ V`, the unique path `T(s, t)` is a max-min
`s`-`t` path of `(G, c)` and its minimum edge capacity equals `b_G(s, t)`. -/
theorem statement2_mst_isMaxOpt {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) :
    IsMaxOpt minObj (stPathEdges G s t) c (treePath hT.isTree s t).edges.toFinset := by
  let pT : G.Path s t := ⟨(treePath hT.isTree s t).mapLe hT.le,
    (treePath_isPath hT.isTree s t).mapLe hT.le⟩
  have hpT_edges : pT.1.edges.toFinset = (treePath hT.isTree s t).edges.toFinset := by
    simp [pT]
  rw [isMaxOpt_iff]
  refine ⟨mem_stPathEdges.mpr ⟨pT, hpT_edges⟩, fun S hS ↦ ?_⟩
  obtain ⟨⟨q, _⟩, rfl⟩ := mem_stPathEdges.mp hS
  have hTne : (treePath hT.isTree s t).edges.toFinset.Nonempty :=
    stPathEdges_nonempty_mem hst (mem_stPathEdges.mpr ⟨pT, hpT_edges⟩)
  obtain ⟨e_min, he_min_mem, he_min_eq⟩ := Finset.exists_mem_eq_inf' hTne c
  have he_min_edges : e_min ∈ (treePath hT.isTree s t).edges := List.mem_toFinset.mp he_min_mem
  have he_min_T : e_min ∈ T.edgeSet := (treePath hT.isTree s t).edges_subset_edgeSet he_min_edges
  have hTval : minObj c (treePath hT.isTree s t).edges.toFinset = (c e_min : EReal) := by
    rw [minObj_eq_inf' hTne, he_min_eq]
  rw [hTval]
  induction e_min using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := T.mem_edgeSet.mp he_min_T
    have hsep := (mem_treePath_edges_iff_edgeSide hT.isTree hab s t).mp he_min_edges
    have hcross : ∃ e_q ∈ q.edges, c e_q ≤ c s(a, b) := by
      by_cases hs : s ∈ T.edgeSide a b
      · have ht : t ∉ T.edgeSide a b := hsep.mp hs
        obtain ⟨d, hd, hdfst, hdsnd⟩ :=
          q.exists_boundary_dart (T.edgeSide a b : Set V)
            (Finset.mem_coe.mpr hs) (Finset.mem_coe.not.mpr ht)
        exact ⟨d.edge, List.mem_map_of_mem hd,
          hT.le_of_crosses_edgeSide hab d.adj (Finset.mem_coe.mp hdfst)
            (Finset.mem_coe.not.mp hdsnd)⟩
      · have ht : t ∈ T.edgeSide a b := by
          by_contra hnot
          exact hs (hsep.mpr hnot)
        obtain ⟨d, hd, hdfst, hdsnd⟩ :=
          q.reverse.exists_boundary_dart (T.edgeSide a b : Set V)
            (Finset.mem_coe.mpr ht) (Finset.mem_coe.not.mpr hs)
        have hd_mem : d.edge ∈ q.edges := by
          have hrev : d.edge ∈ q.reverse.edges := List.mem_map_of_mem hd
          rwa [Walk.edges_reverse, List.mem_reverse] at hrev
        exact ⟨d.edge, hd_mem,
          hT.le_of_crosses_edgeSide hab d.adj (Finset.mem_coe.mp hdfst)
            (Finset.mem_coe.not.mp hdsnd)⟩
    obtain ⟨e_q, heq_mem, hle⟩ := hcross
    exact (minObj_le_of_mem (List.mem_toFinset.mpr heq_mem)).trans
      (EReal.coe_le_coe_iff.mpr hle)

/-- **Statement 2 (value form)** (`main.tex:167-170`): the minimum edge capacity on `T(s, t)` in
any maximum spanning tree `T` equals `b_G(s, t)`. -/
theorem statement2_mst_bottleneck {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) :
    pathBottleneck c (treePath hT.isTree s t) = bottleneckValue G c s t := by
  unfold pathBottleneck bottleneckValue
  exact (maxVal_eq_of_isMaxOpt (statement2_mst_isMaxOpt hT hst)).symm

end BottleneckPathAndStatement2

section MSTPReplacements

variable {V : Type*} [DecidableEq V]

/-- `e'` is an MSTP upper-tolerance replacement edge for `e ∈ E_G \ E_T` (`main.tex:214, 217`):
`e'` minimizes `c` over the tree path `T(x, y)` where `e = s(x, y)`. -/
def IsUpperReplacement (G : SimpleGraph V) (c : Sym2 V → ℝ) {T : SimpleGraph V}
    (hT : T.IsTree) (e e' : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∉ T.edgeSet ∧
    e' ∈ treePathEdgeSet hT e ∧ ∀ e'' ∈ treePathEdgeSet hT e, c e' ≤ c e''

/-- Characterization of `IsUpperReplacement`. -/
theorem isUpperReplacement_iff {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} :
    IsUpperReplacement G c hT e e' ↔
      e ∈ G.edgeSet ∧ e ∉ T.edgeSet ∧
        e' ∈ treePathEdgeSet hT e ∧ ∀ e'' ∈ treePathEdgeSet hT e, c e' ≤ c e'' := by
  unfold IsUpperReplacement; rfl

theorem IsUpperReplacement.mem_graph {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsUpperReplacement G c hT e e') :
    e ∈ G.edgeSet := h.1

theorem IsUpperReplacement.notMem_tree {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsUpperReplacement G c hT e e') :
    e ∉ T.edgeSet := h.2.1

theorem IsUpperReplacement.mem_treePathEdgeSet {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsUpperReplacement G c hT e e') :
    e' ∈ treePathEdgeSet hT e := h.2.2.1

theorem IsUpperReplacement.le_of_mem_treePathEdgeSet {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsUpperReplacement G c hT e e')
    {e'' : Sym2 V} (he'' : e'' ∈ treePathEdgeSet hT e) :
    c e' ≤ c e'' := h.2.2.2 e'' he''

/-- `e'` is an MSTP lower-tolerance replacement edge for `e ∈ E_T` (`main.tex:215, 217`):
`e'` maximizes `c` over all non-tree edges `e'' ∈ E_G \ E_T` with `e ∈ T(e'')`. -/
def IsLowerReplacement (G : SimpleGraph V) (c : Sym2 V → ℝ) {T : SimpleGraph V}
    (hT : T.IsTree) (e e' : Sym2 V) : Prop :=
  e ∈ T.edgeSet ∧ e' ∈ G.edgeSet ∧ e' ∉ T.edgeSet ∧ e ∈ treePathEdgeSet hT e' ∧
    ∀ e'' ∈ G.edgeSet, e'' ∉ T.edgeSet → e ∈ treePathEdgeSet hT e'' → c e'' ≤ c e'

/-- Characterization of `IsLowerReplacement`. -/
theorem isLowerReplacement_iff {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} :
    IsLowerReplacement G c hT e e' ↔
      e ∈ T.edgeSet ∧ e' ∈ G.edgeSet ∧ e' ∉ T.edgeSet ∧ e ∈ treePathEdgeSet hT e' ∧
        ∀ e'' ∈ G.edgeSet, e'' ∉ T.edgeSet → e ∈ treePathEdgeSet hT e'' → c e'' ≤ c e' := by
  unfold IsLowerReplacement; rfl

theorem IsLowerReplacement.mem_tree {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsLowerReplacement G c hT e e') :
    e ∈ T.edgeSet := h.1

theorem IsLowerReplacement.mem_graph {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsLowerReplacement G c hT e e') :
    e' ∈ G.edgeSet := h.2.1

theorem IsLowerReplacement.notMem_tree {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsLowerReplacement G c hT e e') :
    e' ∉ T.edgeSet := h.2.2.1

theorem IsLowerReplacement.mem_treePathEdgeSet {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsLowerReplacement G c hT e e') :
    e ∈ treePathEdgeSet hT e' := h.2.2.2.1

theorem IsLowerReplacement.ge_of_mem_treePathEdgeSet {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsLowerReplacement G c hT e e')
    {e'' : Sym2 V} (he''G : e'' ∈ G.edgeSet) (he''T : e'' ∉ T.edgeSet)
    (he''in : e ∈ treePathEdgeSet hT e'') :
    c e'' ≤ c e' := h.2.2.2.2 e'' he''G he''T he''in

theorem IsUpperReplacement.mem_tree {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} {e e' : Sym2 V} (h : IsUpperReplacement G c hT e e') :
    e' ∈ T.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    exact (treePath hT u v).edges_subset_edgeSet ((mem_treePathEdgeSet_mk hT).mp h.2.2.1)

theorem IsUpperReplacement.unique_of_injOn {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} (hTG : T ≤ G) (hinj : Set.InjOn c G.edgeSet) {e e₁ e₂ : Sym2 V}
    (h₁ : IsUpperReplacement G c hT e e₁) (h₂ : IsUpperReplacement G c hT e e₂) :
    e₁ = e₂ :=
  hinj (edgeSet_mono hTG h₁.mem_tree) (edgeSet_mono hTG h₂.mem_tree)
    (le_antisymm (h₁.2.2.2 e₂ h₂.2.2.1) (h₂.2.2.2 e₁ h₁.2.2.1))

theorem IsLowerReplacement.unique_of_injOn {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    {hT : T.IsTree} (hinj : Set.InjOn c G.edgeSet) {e e₁ e₂ : Sym2 V}
    (h₁ : IsLowerReplacement G c hT e e₁) (h₂ : IsLowerReplacement G c hT e e₂) :
    e₁ = e₂ :=
  hinj h₁.2.1 h₂.2.1
    (le_antisymm (h₂.2.2.2.2 e₁ h₁.2.1 h₁.2.2.1 h₁.2.2.2.1)
      (h₁.2.2.2.2 e₂ h₂.2.1 h₂.2.2.1 h₂.2.2.2.1))

/-- Every non-tree edge `e ∈ E_G \ E_T` admits an upper-tolerance replacement edge. -/
theorem exists_isUpperReplacement {G T : SimpleGraph V} (c : Sym2 V → ℝ)
    {hT : T.IsTree} {e : Sym2 V} (heG : e ∈ G.edgeSet) (heT : e ∉ T.edgeSet) :
    ∃ e', IsUpperReplacement G c hT e e' := by
  have hnd : ¬e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
  have hne : (treePathEdgeSet hT e).Nonempty := treePathEdgeSet_nonempty_of_not_isDiag hT hnd
  obtain ⟨e', he', hmin⟩ := Finset.exists_min_image (treePathEdgeSet hT e) c hne
  exact ⟨e', heG, heT, he', hmin⟩

/-- Every tree edge `e ∈ E_T` that is covered by at least one non-tree edge admits a
lower-tolerance replacement edge. -/
theorem exists_isLowerReplacement [Finite V] {G T : SimpleGraph V} (c : Sym2 V → ℝ)
    {hT : T.IsTree} {e : Sym2 V} (heT : e ∈ T.edgeSet)
    (hcov : ∃ e' ∈ G.edgeSet, e' ∉ T.edgeSet ∧ e ∈ treePathEdgeSet hT e') :
    ∃ e', IsLowerReplacement G c hT e e' := by
  classical
  let S : Finset (Sym2 V) :=
    (graphEdgeFinset G).filter fun e' ↦ e' ∉ graphEdgeFinset T ∧ e ∈ treePathEdgeSet hT e'
  obtain ⟨e₀, he₀G, he₀T, he₀in⟩ := hcov
  have hne : S.Nonempty := ⟨e₀, Finset.mem_filter.mpr
    ⟨mem_graphEdgeFinset.mpr he₀G, mem_graphEdgeFinset.not.mpr he₀T, he₀in⟩⟩
  obtain ⟨e', he'S, hmax⟩ := Finset.exists_max_image S c hne
  obtain ⟨he'G, he'T, he'in⟩ := Finset.mem_filter.mp he'S
  refine ⟨e', heT, mem_graphEdgeFinset.mp he'G, mem_graphEdgeFinset.not.mp he'T, he'in,
    fun e'' he''G he''T he''in ↦ hmax e'' ?_⟩
  exact Finset.mem_filter.mpr
    ⟨mem_graphEdgeFinset.mpr he''G, mem_graphEdgeFinset.not.mpr he''T, he''in⟩

end MSTPReplacements

section MSTPSwaps

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Optimality of the upper-replacement swap tree (`main.tex:217`): for `e = s(x, y) ∈ E_G \ E_T`
with upper replacement edge `e'`, `T' = (T \ {e'}) ∪ {e}` is a spanning tree containing `e` that
achieves the maximum weight over all spanning trees containing `e`, and is a maximum spanning tree
of `(G, c_{e, α})` for all `α ≥ c e' - c e`. -/
theorem swap_upperReplacement_isMaxST_with {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {x y : V} {e' : Sym2 V}
    (hrep : IsUpperReplacement G c hT.isTree s(x, y) e') :
    let T' := (T ⊔ SimpleGraph.edge x y).deleteEdges {e'}
    G.IsSpanningTree T' ∧ s(x, y) ∈ T'.edgeSet ∧
      SimpleGraph.edgeWeightSum T' c = SimpleGraph.edgeWeightSum T c + c s(x, y) - c e' ∧
      (∀ S : SimpleGraph V, G.IsSpanningTree S → s(x, y) ∈ S.edgeSet →
        SimpleGraph.edgeWeightSum S c ≤ SimpleGraph.edgeWeightSum T' c) ∧
      (∀ α : ℝ, c e' - c s(x, y) ≤ α → IsMaxST G (perturbCost c s(x, y) α) T') := by
  have := Fintype.ofFinite V
  intro T'
  have hadj : G.Adj x y := G.mem_edgeSet.mp hrep.1
  have he'_edges : e' ∈ (treePath hT.isTree x y).edges :=
    (mem_treePathEdgeSet_mk hT.isTree).mp hrep.2.2.1
  obtain ⟨htree', _, hne', hsum⟩ := swap_edge_isTree hT.isTree hadj.ne hrep.2.1 he'_edges c
  have hleG : T' ≤ G :=
    (deleteEdges_le _).trans (sup_le hT.le ((edge_le_iff _).2 (.inr hadj)))
  have hST' : G.IsSpanningTree T' := ⟨hleG, htree'⟩
  have hxy_mem : s(x, y) ∈ T'.edgeSet := by
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨edgeSet_mono le_sup_right ?_, hne'.symm⟩
    rw [mem_edgeSet, edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩
  have hweight : SimpleGraph.edgeWeightSum T' c =
      SimpleGraph.edgeWeightSum T c + c s(x, y) - c e' := by linarith
  have hmax_with : ∀ S : SimpleGraph V, G.IsSpanningTree S → s(x, y) ∈ S.edgeSet →
      SimpleGraph.edgeWeightSum S c ≤ SimpleGraph.edgeWeightSum T' c := by
    intro S hS hxyS
    have hSxy : S.Adj x y := S.mem_edgeSet.mp hxyS
    have hx_side : x ∈ S.edgeSide x y := SimpleGraph.mem_edgeSide_self x y
    have hy_side : y ∉ S.edgeSide x y :=
      SimpleGraph.notMem_edgeSide_of_isAcyclic hS.2.isAcyclic hSxy
    obtain ⟨d, hd, hdfst, hdsnd⟩ :=
      (treePath hT.isTree x y).exists_boundary_dart (S.edgeSide x y : Set V)
        (Finset.mem_coe.mpr hx_side) (Finset.mem_coe.not.mpr hy_side)
    have hd_edges : d.edge ∈ (treePath hT.isTree x y).edges := List.mem_map_of_mem hd
    have hd_G : G.Adj d.fst d.snd := hT.le d.adj
    have hd_notS : d.edge ∉ S.edgeSet := by
      intro hmem
      have hSd : S.Adj d.fst d.snd := S.mem_edgeSet.mp hmem
      have hne_d : d.edge ≠ s(x, y) := fun h ↦
        hrep.2.1 (h ▸ (treePath hT.isTree x y).edges_subset_edgeSet hd_edges)
      have hreach : (S.deleteEdges {s(x, y)}).Reachable d.fst d.snd :=
        SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨hSd, hne_d⟩)
      exact (Finset.mem_coe.not.mp hdsnd)
        (SimpleGraph.mem_edgeSide.mpr
          ((SimpleGraph.mem_edgeSide.mp (Finset.mem_coe.mp hdfst)).trans hreach))
    have hxy_on_S : s(x, y) ∈ (treePath hS.2 d.fst d.snd).edges :=
      (mem_treePath_edges_iff_edgeSide hS.2 hSxy d.fst d.snd).mpr
        ⟨fun _ ↦ Finset.mem_coe.not.mp hdsnd, fun _ ↦ Finset.mem_coe.mp hdfst⟩
    obtain ⟨hStree', _, _, hSsum⟩ := swap_edge_isTree hS.2 hd_G.ne hd_notS hxy_on_S c
    have hSleG : (S ⊔ SimpleGraph.edge d.fst d.snd).deleteEdges {s(x, y)} ≤ G :=
      (deleteEdges_le _).trans (sup_le hS.1 ((edge_le_iff _).2 (.inr hd_G)))
    have hleT : SimpleGraph.edgeWeightSum
        ((S ⊔ SimpleGraph.edge d.fst d.snd).deleteEdges {s(x, y)}) c ≤
        SimpleGraph.edgeWeightSum T c := (isMaxST_iff.mp hT).2 _ ⟨hSleG, hStree'⟩
    have hce' : c e' ≤ c s(d.fst, d.snd) :=
      hrep.2.2.2 d.edge ((mem_treePathEdgeSet_mk hT.isTree).mpr hd_edges)
    linarith
  have hperturb : ∀ α : ℝ, c e' - c s(x, y) ≤ α → IsMaxST G (perturbCost c s(x, y) α) T' := by
    intro α hα
    rw [isMaxST_iff]
    refine ⟨hST', fun S hS ↦ ?_⟩
    rw [← sumObj_graphEdgeFinset S, ← sumObj_graphEdgeFinset T']
    rw [sumObj_perturbCost_of_mem c (mem_graphEdgeFinset.mpr hxy_mem), sumObj_graphEdgeFinset T']
    by_cases hxyS : s(x, y) ∈ S.edgeSet
    · rw [sumObj_perturbCost_of_mem c (mem_graphEdgeFinset.mpr hxyS), sumObj_graphEdgeFinset S]
      linarith [hmax_with S hS hxyS]
    · rw [sumObj_perturbCost_of_notMem c (mem_graphEdgeFinset.not.mpr hxyS),
        sumObj_graphEdgeFinset S]
      have hleT := (isMaxST_iff.mp hT).2 S hS
      linarith
  exact ⟨hST', hxy_mem, hweight, hmax_with, hperturb⟩

/-- Optimality of the lower-replacement swap tree (`main.tex:217`): for `e ∈ E_T` with lower
replacement edge `e' = s(x', y') ∈ E_G \ E_T`, `T' = (T \ {e}) ∪ {e'}` is a spanning tree of
`G \ {e}` that achieves the maximum weight over all spanning trees not containing `e` (hence is a
maximum spanning tree of `G.deleteEdges {e}`). -/
theorem swap_lowerReplacement_isMaxST_without {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {e : Sym2 V} {x' y' : V}
    (hrep : IsLowerReplacement G c hT.isTree e s(x', y')) :
    let T' := (T ⊔ SimpleGraph.edge x' y').deleteEdges {e}
    G.IsSpanningTree T' ∧ e ∉ T'.edgeSet ∧
      SimpleGraph.edgeWeightSum T' c = SimpleGraph.edgeWeightSum T c + c s(x', y') - c e ∧
      (∀ S : SimpleGraph V, G.IsSpanningTree S → e ∉ S.edgeSet →
        SimpleGraph.edgeWeightSum S c ≤ SimpleGraph.edgeWeightSum T' c) ∧
      IsMaxST (G.deleteEdges {e}) c T' := by
  have := Fintype.ofFinite V
  intro T'
  have hadj' : G.Adj x' y' := G.mem_edgeSet.mp hrep.2.1
  have he_edges : e ∈ (treePath hT.isTree x' y').edges :=
    (mem_treePathEdgeSet_mk hT.isTree).mp hrep.2.2.2.1
  obtain ⟨htree', _, _, hsum⟩ := swap_edge_isTree hT.isTree hadj'.ne hrep.2.2.1 he_edges c
  have hleG : T' ≤ G :=
    (deleteEdges_le _).trans (sup_le hT.le ((edge_le_iff _).2 (.inr hadj')))
  have hleDel : T' ≤ G.deleteEdges {e} := by
    intro u v huv
    rw [deleteEdges_adj] at huv ⊢
    exact ⟨hleG (deleteEdges_adj.mpr huv), huv.2⟩
  have hST' : G.IsSpanningTree T' := ⟨hleG, htree'⟩
  have he_notMem : e ∉ T'.edgeSet := by
    simp [T', edgeSet_deleteEdges]
  have hweight : SimpleGraph.edgeWeightSum T' c =
      SimpleGraph.edgeWeightSum T c + c s(x', y') - c e := by linarith
  have hmax_without : ∀ S : SimpleGraph V, G.IsSpanningTree S → e ∉ S.edgeSet →
      SimpleGraph.edgeWeightSum S c ≤ SimpleGraph.edgeWeightSum T' c := by
    intro S hS heS
    have heT : e ∈ T.edgeSet := hrep.1
    induction e using Sym2.ind with
    | _ a b =>
      have hab : T.Adj a b := T.mem_edgeSet.mp heT
      have ha_side : a ∈ T.edgeSide a b := SimpleGraph.mem_edgeSide_self a b
      have hb_side : b ∉ T.edgeSide a b :=
        SimpleGraph.notMem_edgeSide_of_isAcyclic hT.isTree.isAcyclic hab
      obtain ⟨d, hd, hdfst, hdsnd⟩ :=
        (treePath hS.2 a b).exists_boundary_dart (T.edgeSide a b : Set V)
          (Finset.mem_coe.mpr ha_side) (Finset.mem_coe.not.mpr hb_side)
      have hd_edges : d.edge ∈ (treePath hS.2 a b).edges := List.mem_map_of_mem hd
      have hd_S : d.edge ∈ S.edgeSet := (treePath hS.2 a b).edges_subset_edgeSet hd_edges
      have hd_G : d.edge ∈ G.edgeSet := edgeSet_mono hS.1 hd_S
      have hd_ne : d.edge ≠ s(a, b) := fun h ↦ heS (h ▸ hd_S)
      have hd_notT : d.edge ∉ T.edgeSet := by
        intro hmem
        have hTd : T.Adj d.fst d.snd := T.mem_edgeSet.mp hmem
        have hreach : (T.deleteEdges {s(a, b)}).Reachable d.fst d.snd :=
          SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨hTd, hd_ne⟩)
        exact (Finset.mem_coe.not.mp hdsnd)
          (SimpleGraph.mem_edgeSide.mpr
            ((SimpleGraph.mem_edgeSide.mp (Finset.mem_coe.mp hdfst)).trans hreach))
      have hab_on_Td : s(a, b) ∈ treePathEdgeSet hT.isTree d.edge := by
        change s(a, b) ∈ treePathEdgeSet hT.isTree s(d.fst, d.snd)
        rw [mem_treePathEdgeSet_mk, mem_treePath_edges_iff_edgeSide hT.isTree hab]
        exact ⟨fun _ ↦ Finset.mem_coe.not.mp hdsnd, fun _ ↦ Finset.mem_coe.mp hdfst⟩
      have hcd_le : c d.edge ≤ c s(x', y') := hrep.2.2.2.2 d.edge hd_G hd_notT hab_on_Td
      obtain ⟨hStree', _, _, hSsum⟩ := swap_edge_isTree hS.2 hab.ne heS hd_edges c
      have hSleG : (S ⊔ SimpleGraph.edge a b).deleteEdges {d.edge} ≤ G :=
        (deleteEdges_le _).trans (sup_le hS.1 ((edge_le_iff _).2 (.inr (hT.le hab))))
      have hleT : SimpleGraph.edgeWeightSum
          ((S ⊔ SimpleGraph.edge a b).deleteEdges {d.edge}) c ≤
          SimpleGraph.edgeWeightSum T c := (isMaxST_iff.mp hT).2 _ ⟨hSleG, hStree'⟩
      linarith
  have hMaxDel : IsMaxST (G.deleteEdges {e}) c T' := by
    rw [isMaxST_iff]
    refine ⟨⟨hleDel, htree'⟩, fun S hS ↦ hmax_without S ⟨hS.1.trans (deleteEdges_le _), hS.2⟩ ?_⟩
    intro heS
    have := edgeSet_mono hS.1 heS
    simp [edgeSet_deleteEdges] at this
  exact ⟨hST', he_notMem, hweight, hmax_without, hMaxDel⟩

end MSTPSwaps

section MSTPSensitivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasible solutions of the Maximum Spanning Tree Problem (MSTP) on `G`: the edge sets of all
spanning trees of `G` (`main.tex:162, 206`). -/
noncomputable def mstFeasible (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun S ↦ ∃ T : SimpleGraph V, G.IsSpanningTree T ∧ graphEdgeFinset T = S

theorem mem_mstFeasible {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    S ∈ mstFeasible G ↔ ∃ T : SimpleGraph V, G.IsSpanningTree T ∧ graphEdgeFinset T = S := by
  unfold mstFeasible
  simp

theorem isMaxST_iff_isMaxOpt {G T : SimpleGraph V} {c : Sym2 V → ℝ} :
    IsMaxST G c T ↔ IsMaxOpt sumObjEReal (mstFeasible G) c (graphEdgeFinset T) := by
  rw [isMaxST_iff, isMaxOpt_iff]
  constructor
  · rintro ⟨hST, hmax⟩
    refine ⟨mem_mstFeasible.mpr ⟨T, hST, rfl⟩, fun S hS ↦ ?_⟩
    obtain ⟨T', hT', rfl⟩ := mem_mstFeasible.mp hS
    simp only [sumObjEReal_eq, sumObj_graphEdgeFinset]
    exact EReal.coe_le_coe_iff.mpr (hmax T' hT')
  · rintro ⟨hmem, hmax⟩
    obtain ⟨T₀, hT₀, hEq⟩ := mem_mstFeasible.mp hmem
    have hTT₀ : T = T₀ := graphEdgeFinset_inj.mp hEq.symm
    subst hTT₀
    refine ⟨hT₀, fun T' hT' ↦ ?_⟩
    have h := hmax (graphEdgeFinset T') (mem_mstFeasible.mpr ⟨T', hT', rfl⟩)
    simp only [sumObjEReal_eq, sumObj_graphEdgeFinset] at h
    exact EReal.coe_le_coe_iff.mp h

/-- Upper tolerance `u_T(e)` of an edge `e` in the MSTP (`main.tex:208-209`). -/
noncomputable def mstUpperTolerance (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : SimpleGraph V)
    (e : Sym2 V) : EReal :=
  upperToleranceMax sumObjEReal (mstFeasible G) c (graphEdgeFinset T) e

/-- Lower tolerance `l_T(e)` of an edge `e` in the MSTP (`main.tex:208, 210`). -/
noncomputable def mstLowerTolerance (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : SimpleGraph V)
    (e : Sym2 V) : EReal :=
  lowerToleranceMax sumObjEReal (mstFeasible G) c (graphEdgeFinset T) e

/-- **Tarjan's MSTP upper tolerance for tree edges** (`main.tex:208`):
`u_T(e) = +∞` for every `e ∈ E_T`. -/
theorem mstUpperTolerance_of_mem {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    mstUpperTolerance G c T e = ⊤ := by
  unfold mstUpperTolerance
  rw [upperToleranceMax_sum (isMaxST_iff_isMaxOpt.mp hT)]
  split_ifs with h
  · rfl
  · exact absurd (mem_graphEdgeFinset.mpr he) h

/-- **Tarjan's MSTP lower tolerance for non-tree edges** (repaired from the `-∞` sign typo at
`main.tex:208`): `l_T(e) = +∞` for every `e ∉ E_T`. -/
theorem mstLowerTolerance_of_notMem {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {e : Sym2 V} (he : e ∉ T.edgeSet) :
    mstLowerTolerance G c T e = ⊤ := by
  unfold mstLowerTolerance
  rw [lowerToleranceMax_sum (isMaxST_iff_isMaxOpt.mp hT)]
  split_ifs with h
  · exact absurd (mem_graphEdgeFinset.mp h) he
  · rfl

/-- **Tarjan's MSTP upper tolerance for non-tree edges** (`main.tex:209`):
if `e' = argmin_{T(x, y)} c` is an upper replacement edge for `e = s(x, y) ∈ E_G \ E_T`,
then `u_T(e) = c(e') - c(e)`. -/
theorem mstUpperTolerance_of_replacement {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {e e' : Sym2 V} (hrep : IsUpperReplacement G c hT.isTree e e') :
    mstUpperTolerance G c T e = (c e' : EReal) - (c e : EReal) := by
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hST', hxy', hweight, hmax_with, _⟩ := swap_upperReplacement_isMaxST_with hT hrep
    unfold mstUpperTolerance
    rw [upperToleranceMax_sum (isMaxST_iff_isMaxOpt.mp hT)]
    split_ifs with h
    · exact absurd (mem_graphEdgeFinset.mp h) hrep.2.1
    · rw [maxVal_eq_of_isMaxOpt (isMaxST_iff_isMaxOpt.mp hT)]
      have hmax_fe : maxVal sumObjEReal (feasibleWith (mstFeasible G) s(x, y)) c =
          sumObjEReal c (graphEdgeFinset ((T ⊔ SimpleGraph.edge x y).deleteEdges {e'})) := by
        apply maxVal_eq_of_isMaxOpt
        rw [isMaxOpt_iff]
        refine ⟨mem_feasibleWith.mpr
          ⟨mem_mstFeasible.mpr ⟨_, hST', rfl⟩, mem_graphEdgeFinset.mpr hxy'⟩, fun S hS ↦ ?_⟩
        obtain ⟨hS_mst, hxyS⟩ := mem_feasibleWith.mp hS
        obtain ⟨S', hS', rfl⟩ := mem_mstFeasible.mp hS_mst
        simp only [sumObjEReal_eq, sumObj_graphEdgeFinset]
        exact EReal.coe_le_coe_iff.mpr (hmax_with S' hS' (mem_graphEdgeFinset.mp hxyS))
      rw [hmax_fe]
      simp only [sumObjEReal_eq, sumObj_graphEdgeFinset, hweight]
      rw [← EReal.coe_sub, ← EReal.coe_sub]
      congr 1
      ring

/-- **Tarjan's MSTP lower tolerance for bridge tree edges** (`main.tex:210, 316`):
if `e ∈ E_T` has no crossing non-tree edge in `G`, then `l_T(e) = +∞`. -/
theorem mstLowerTolerance_of_bridge {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {e : Sym2 V} (he : e ∈ T.edgeSet)
    (hbridge : ∀ e' ∈ G.edgeSet, e' ∉ T.edgeSet → e ∉ treePathEdgeSet hT.isTree e') :
    mstLowerTolerance G c T e = ⊤ := by
  unfold mstLowerTolerance
  rw [lowerToleranceMax_sum (isMaxST_iff_isMaxOpt.mp hT)]
  split_ifs with h
  · rw [maxVal_eq_of_isMaxOpt (isMaxST_iff_isMaxOpt.mp hT)]
    have hempty : feasibleWithout (mstFeasible G) e = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨hS_mst, heS⟩ := mem_feasibleWithout.mp hS
      obtain ⟨S', hS', rfl⟩ := mem_mstFeasible.mp hS_mst
      induction e using Sym2.ind with
      | _ a b =>
        have hab : T.Adj a b := T.mem_edgeSet.mp he
        obtain ⟨d, hd, hdfst, hdsnd⟩ :=
          (treePath hS'.2 a b).exists_boundary_dart (T.edgeSide a b : Set V)
            (Finset.mem_coe.mpr (SimpleGraph.mem_edgeSide_self a b))
            (Finset.mem_coe.not.mpr
              (SimpleGraph.notMem_edgeSide_of_isAcyclic hT.isTree.isAcyclic hab))
        have hd_S : d.edge ∈ S'.edgeSet :=
          (treePath hS'.2 a b).edges_subset_edgeSet (List.mem_map_of_mem hd)
        have hd_ne : d.edge ≠ s(a, b) := fun h' ↦ (mem_graphEdgeFinset.not.mp heS) (h' ▸ hd_S)
        have hd_notT : d.edge ∉ T.edgeSet := by
          intro hmem
          have hreach : (T.deleteEdges {s(a, b)}).Reachable d.fst d.snd :=
            SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨T.mem_edgeSet.mp hmem, hd_ne⟩)
          exact (Finset.mem_coe.not.mp hdsnd)
            (SimpleGraph.mem_edgeSide.mpr
              ((SimpleGraph.mem_edgeSide.mp (Finset.mem_coe.mp hdfst)).trans hreach))
        have hab_on : s(a, b) ∈ treePathEdgeSet hT.isTree d.edge := by
          change s(a, b) ∈ treePathEdgeSet hT.isTree s(d.fst, d.snd)
          rw [mem_treePathEdgeSet_mk, mem_treePath_edges_iff_edgeSide hT.isTree hab]
          exact ⟨fun _ ↦ Finset.mem_coe.not.mp hdsnd, fun _ ↦ Finset.mem_coe.mp hdfst⟩
        exact hbridge d.edge (edgeSet_mono hS'.1 hd_S) hd_notT hab_on
    rw [hempty, maxVal_empty, sumObjEReal_eq, EReal.coe_sub_bot]
  · exact absurd (mem_graphEdgeFinset.mpr he) h

/-- **Tarjan's MSTP lower tolerance for non-bridge tree edges** (`main.tex:210`):
if `e'` is a lower replacement edge for `e ∈ E_T`, then `l_T(e) = c(e) - c(e')`. -/
theorem mstLowerTolerance_of_replacement {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {e e' : Sym2 V} (hrep : IsLowerReplacement G c hT.isTree e e') :
    mstLowerTolerance G c T e = (c e : EReal) - (c e' : EReal) := by
  induction e' using Sym2.ind with
  | _ x' y' =>
    obtain ⟨hST', he_not, hweight, hmax_without, _⟩ :=
      swap_lowerReplacement_isMaxST_without hT hrep
    unfold mstLowerTolerance
    rw [lowerToleranceMax_sum (isMaxST_iff_isMaxOpt.mp hT)]
    split_ifs with h
    · rw [maxVal_eq_of_isMaxOpt (isMaxST_iff_isMaxOpt.mp hT)]
      have hmax_fe : maxVal sumObjEReal (feasibleWithout (mstFeasible G) e) c =
          sumObjEReal c (graphEdgeFinset ((T ⊔ SimpleGraph.edge x' y').deleteEdges {e})) := by
        apply maxVal_eq_of_isMaxOpt
        rw [isMaxOpt_iff]
        refine ⟨mem_feasibleWithout.mpr
          ⟨mem_mstFeasible.mpr ⟨_, hST', rfl⟩, mem_graphEdgeFinset.not.mpr he_not⟩, fun S hS ↦ ?_⟩
        obtain ⟨hS_mst, heS⟩ := mem_feasibleWithout.mp hS
        obtain ⟨S', hS', rfl⟩ := mem_mstFeasible.mp hS_mst
        simp only [sumObjEReal_eq, sumObj_graphEdgeFinset]
        exact EReal.coe_le_coe_iff.mpr (hmax_without S' hS' (mem_graphEdgeFinset.not.mp heS))
      rw [hmax_fe]
      simp only [sumObjEReal_eq, sumObj_graphEdgeFinset, hweight]
      rw [← EReal.coe_sub, ← EReal.coe_sub]
      congr 1
      ring
    · exact absurd (mem_graphEdgeFinset.mpr hrep.1) h

/-- Counterexample to the literal `l_T(xy) = -∞` sign typo at `main.tex:208`: on the triangle
`K_3` with injective edge weights `c(0,1)=3, c(1,2)=2, c(0,2)=1`, the unique maximum spanning
tree `T` excludes `s(0, 2)`, and `l_T(s(0, 2)) = +∞ ≠ -∞`. -/
theorem mstLowerTolerance_notMem_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let c : Sym2 (Fin 3) → ℝ := fun e ↦
      if e = s(0, 1) then 3 else if e = s(1, 2) then 2 else 1
    ∃ T : SimpleGraph (Fin 3),
      G.Connected ∧ Set.InjOn c G.edgeSet ∧ IsMaxST G c T ∧
        s((0 : Fin 3), (2 : Fin 3)) ∈ G.edgeSet ∧
        s((0 : Fin 3), (2 : Fin 3)) ∉ T.edgeSet ∧
        mstLowerTolerance G c T s((0 : Fin 3), (2 : Fin 3)) = ⊤ ∧
        mstLowerTolerance G c T s((0 : Fin 3), (2 : Fin 3)) ≠ ⊥ := by
  classical
  intro G c
  have hconn : G.Connected := SimpleGraph.connected_top
  have hinj : Set.InjOn c G.edgeSet := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ u v =>
        have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he₁)
        have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he₂)
        fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
          simp [c] at hab huv heq ⊢
  obtain ⟨T, hT⟩ := exists_isMaxST hconn c
  have hcard : (graphEdgeFinset T).card = 2 := by
    have hEq : graphEdgeFinset T = T.edgeFinset := by
      ext e; simp [mem_graphEdgeFinset, mem_edgeFinset]
    rw [hEq]
    have := hT.isTree.card_edgeFinset
    simp at this
    omega
  have hnotMem : s((0 : Fin 3), (2 : Fin 3)) ∉ T.edgeSet := by
    intro hmem
    have hne01_or_12 : s((0 : Fin 3), (1 : Fin 3)) ∉ T.edgeSet ∨
        s((1 : Fin 3), (2 : Fin 3)) ∉ T.edgeSet := by
      by_contra hboth
      push Not at hboth
      have hsub : ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) ⊆ graphEdgeFinset T := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact mem_graphEdgeFinset.mpr hboth.1
        · exact mem_graphEdgeFinset.mpr hboth.2
        · exact mem_graphEdgeFinset.mpr hmem
      have h3 : ({s((0 : Fin 3), (1 : Fin 3)), s(1, 2), s(0, 2)} :
          Finset (Sym2 (Fin 3))).card = 3 := by decide
      have hle := Finset.card_le_card hsub
      omega
    rcases hne01_or_12 with h01 | h12
    · have hadj : G.Adj (0 : Fin 3) 1 := by decide
      have hne_p : (treePath hT.isTree 0 1).edges ≠ [] := by
        intro hemp
        have hlen : (treePath hT.isTree 0 1).length = 0 := by
          simpa [Walk.length_edges] using congrArg List.length hemp
        exact absurd (Walk.eq_of_length_eq_zero hlen) (by decide)
      obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ hne_p
      have hlt := hT.lt_of_mem_treePath_of_injOn hinj hadj h01 he'
      have hle3 : c e' ≤ 3 := by
        simp only [c]
        split_ifs <;> norm_num
      have hc01 : c s((0 : Fin 3), (1 : Fin 3)) = 3 := by simp [c]
      linarith
    · have hadj : G.Adj (1 : Fin 3) 2 := by decide
      have h02_on : s((0 : Fin 3), (2 : Fin 3)) ∈ (treePath hT.isTree 1 2).edges := by
        have h01_mem : s((0 : Fin 3), (1 : Fin 3)) ∈ T.edgeSet := by
          by_contra h01
          have hsub : graphEdgeFinset T ⊆ {s((0 : Fin 3), (2 : Fin 3))} := by
            intro e he
            have heG : e ∈ G.edgeSet := edgeSet_mono hT.le (mem_graphEdgeFinset.mp he)
            have heT : e ∈ T.edgeSet := mem_graphEdgeFinset.mp he
            induction e using Sym2.ind with
            | _ u v =>
              have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp heG)
              fin_cases u <;> fin_cases v
              · exact absurd rfl huv
              · exact absurd heT h01
              · simp
              · exact absurd (by rwa [Sym2.eq_swap] at heT) h01
              · exact absurd rfl huv
              · exact absurd heT h12
              · simp [Sym2.eq_swap]
              · exact absurd (by rwa [Sym2.eq_swap] at heT) h12
              · exact absurd rfl huv
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        let q : T.Walk (1 : Fin 3) 2 :=
          Walk.cons (T.mem_edgeSet.mp h01_mem).symm
            (Walk.cons (T.mem_edgeSet.mp hmem) Walk.nil)
        have hq : q.IsPath := by
          rw [Walk.isPath_def]
          simp only [q, Walk.support_cons, Walk.support_nil]
          decide
        rw [← eq_treePath hT.isTree hq]
        simp [q]
      have hlt := hT.lt_of_mem_treePath_of_injOn hinj hadj h12 h02_on
      have hc12 : c s((1 : Fin 3), (2 : Fin 3)) = 2 := by simp [c]
      have hc02 : c s((0 : Fin 3), (2 : Fin 3)) = 1 := by simp [c]
      linarith
  have htol : mstLowerTolerance G c T s((0 : Fin 3), (2 : Fin 3)) = ⊤ :=
    mstLowerTolerance_of_notMem hT hnotMem
  exact ⟨T, hconn, hinj, hT, by simp [G], hnotMem, htol, by rw [htol]; exact top_ne_bot⟩

end MSTPSensitivity

end Papers.arxiv_2408_09443
