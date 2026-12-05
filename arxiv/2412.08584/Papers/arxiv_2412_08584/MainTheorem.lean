module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Kaymakov, D. S. Malyshev, "Efficient
   search of a minimum tree on points in a space with the $l_1$-norm", arXiv:2412.08584,
   https://arxiv.org/abs/2412.08584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08584.Defs
public import Papers.arxiv_2412_08584.ConeCover
public import Papers.arxiv_2412_08584.MergeSortTime
public import Papers.arxiv_2412_08584.Sweep
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.Algorithms.Lean.Kruskal.Basic
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: $O(n \log^{d-1} n)$ $l_1$-Minimum Spanning Tree Algorithm (`arXiv:2412.08584`)

This module combines the Yao simplicial cone cover (`ConeCover`), the sweeping-hyperplane
dominance-tree sparse-graph construction (`Sweep`), and Kruskal's algorithm backed by
`CslibFrontier`'s union-find implementation to prove **Theorem 1** (`\label{t1}`,
`main.tex:110–113`): for every fixed dimension $d \ge 2$, a minimum spanning tree of any finite set
of $n \ge 1$ points in $(\mathbb{R}^d, \|\cdot\|_1)$ can be computed in time
$O(n \cdot \log^{d-1} n)$.

## Main definitions

* `sparseMSTTime`: Step 2 of the algorithm (`main.tex:250`), sorting the sparse edge list via
  `mergeSortTime` and running Kruskal's cycle-filtering pass over `UnionFind.run`.
* `reindexPoint`: zero-cost coordinate reindexing `Point d → Point ((d - 2) + 2)` for `2 ≤ d`.
* `l1MSTAlgorithm`: complete Kaymakov–Malyshev $l_1$-MST algorithm (`main.tex:218–251`) in
  `TimeM ℕ (SimpleGraph (Fin n))`.

## Main results

* `isMST_top_of_bottleneck_walk`: any spanning subgraph with bottleneck walks for every vertex pair
  is connected and every MST of the subgraph is an MST of the complete weighted graph.
* `yao_supergraph_contains_isMST`: Yao's MST supergraph theorem (`main.tex:130`, citing [Y82]
  Theorem 3.2) for any family of strict-proximity cones covering $\mathbb{R}^d$.
* `sparseMSTTime_isMST`, `sparseMSTTime_time_le`: correctness and $O(m \log m + m \log n + n)$
  time bound for Step 2.
* `theorem_1_l1_mst`: non-asymptotic **Theorem 1** (`\label{t1}`, `main.tex:110–113`) —
  `(⊤ : SimpleGraph (Fin n)).IsMST (l1Weight P) (l1MSTAlgorithm d hd n P).ret` and
  `(l1MSTAlgorithm d hd n P).time ≤ C * n * (Nat.clog 2 n + 1) ^ (d - 1)` for all $n \ge 1$.
* `theorem_1_l1_mst_isBigO`: asymptotic `Asymptotics.IsBigO` formulation of **Theorem 1** showing
  worst-case running time $O(n \cdot \log^{d-1} n)$ as $n \to \infty$.
* Non-degenerate concrete witnesses for Theorem 1, Lemma 3.1, and necessity of orthant subdivision.
-/

public section

namespace Papers.arxiv_2412_08584

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Kruskal
open Cslib.DataStructure.DisjointSet

/-! ### Bottleneck-walk MST supergraph theorem -/

private theorem exists_spanningTree_le_weight_of_bottleneck_walk
    {V : Type*} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hwalk : ∀ u v : V, ∃ p : G.Walk u v, ∀ e ∈ p.edges, w e ≤ w s(u, v)) :
    ∀ T' : SimpleGraph V, T'.IsTree →
      ∃ T₀ : SimpleGraph V, G.IsSpanningTree T₀ ∧
        SimpleGraph.edgeWeightSum T₀ w ≤ SimpleGraph.edgeWeightSum T' w := by
  have := Fintype.ofFinite V
  classical
  suffices h : ∀ m : ℕ, ∀ T' : SimpleGraph V, T'.IsTree →
      (T'.edgeFinset \ G.edgeFinset).card = m →
      ∃ T₀ : SimpleGraph V, G.IsSpanningTree T₀ ∧
        SimpleGraph.edgeWeightSum T₀ w ≤ SimpleGraph.edgeWeightSum T' w by
    intro T' hT'
    exact h (T'.edgeFinset \ G.edgeFinset).card T' hT' rfl
  intro m
  induction m with
  | zero =>
    intro T' hT' hcard
    have hsub : T'.edgeFinset ⊆ G.edgeFinset :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have hle : T' ≤ G := by
      intro x y hxy
      have hmem : s(x, y) ∈ G.edgeFinset := hsub (SimpleGraph.mem_edgeFinset.mpr hxy)
      exact SimpleGraph.mem_edgeFinset.mp hmem
    exact ⟨T', ⟨hle, hT'⟩, le_rfl⟩
  | succ k ih =>
    intro T' hT' hcard
    have hne_out : (T'.edgeFinset \ G.edgeFinset).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e, he_out⟩ := hne_out
    induction e using Sym2.ind with
    | _ u v =>
      have heT' : T'.Adj u v :=
        SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he_out).1
      have heG : ¬ G.Adj u v := fun hadj =>
        (Finset.mem_sdiff.mp he_out).2 (SimpleGraph.mem_edgeFinset.mpr hadj)
      let H : SimpleGraph V := T'.deleteEdges {s(u, v)}
      let S : Finset V := Finset.univ.filter (fun x => H.Reachable u x)
      have huS : u ∈ S := by
        simp [S, SimpleGraph.Reachable.rfl]
      have hbridge : T'.IsBridge s(u, v) :=
        (SimpleGraph.isBridge_iff_forall_cycle_notMem heT').mpr
          fun _ p hp => absurd hp (hT'.isAcyclic p)
      have hnot_reach : ¬ H.Reachable u v := SimpleGraph.isBridge_iff.mp hbridge
      have hvS : v ∉ S := by
        simp [S, hnot_reach]
      have hout_unique : ∀ {e' : Sym2 V}, SimpleGraph.IsOutgoingEdge T' S e' → e' = s(u, v) := by
        intro e' ⟨he'T, x, hxS, y, hyS, heq⟩
        subst heq
        by_contra hne_uv
        have hadjH : H.Adj x y :=
          SimpleGraph.deleteEdges_adj.mpr ⟨he'T, by simpa using hne_uv⟩
        have hux : H.Reachable u x := (Finset.mem_filter.mp hxS).2
        have huy : H.Reachable u y := hux.trans hadjH.reachable
        exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy⟩)
      obtain ⟨p, hp⟩ := hwalk u v
      obtain ⟨d, hd, hda, hdb⟩ :=
        p.exists_boundary_dart (S : Set V) (Finset.mem_coe.mpr huS) (Finset.mem_coe.not.mpr hvS)
      set a : V := d.fst
      set b : V := d.snd
      have haS : a ∈ S := Finset.mem_coe.mp hda
      have hbS : b ∉ S := Finset.mem_coe.not.mpr hdb
      have habG : G.Adj a b := d.adj
      have hw_le : w s(a, b) ≤ w s(u, v) := hp d.edge (List.mem_map_of_mem hd)
      have hnotMem : s(a, b) ∉ T'.edgeSet := by
        intro hmem
        have hout_ab : SimpleGraph.IsOutgoingEdge T' S s(a, b) :=
          ⟨hmem, a, haS, b, hbS, rfl⟩
        have heq_ab : s(a, b) = s(u, v) := hout_unique hout_ab
        have hab_mem : s(a, b) ∈ G.edgeSet := habG
        have huv_mem : s(u, v) ∈ G.edgeSet := heq_ab ▸ hab_mem
        exact heG huv_mem
      obtain ⟨e', he'_out, _, hT''_st, hsum⟩ :=
        SimpleGraph.IsSpanningTree.swap_edge (G := ⊤) ⟨le_top, hT'⟩ haS hbS habG.ne hnotMem w
      have he'_eq : e' = s(u, v) := hout_unique he'_out
      subst he'_eq
      set T'' : SimpleGraph V := (T' ⊔ SimpleGraph.edge a b).deleteEdges {s(u, v)}
      have hweight_le : SimpleGraph.edgeWeightSum T'' w ≤ SimpleGraph.edgeWeightSum T' w := by
        linarith
      have hout_eq : T''.edgeFinset \ G.edgeFinset =
          (T'.edgeFinset \ G.edgeFinset).erase s(u, v) := by
        ext z
        simp only [T'', Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
          SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge,
          Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hunion, hne⟩, hnotG⟩
          refine ⟨hne, ?_, hnotG⟩
          rcases hunion with hT'z | hfz
          · exact hT'z
          · exfalso
            have hab_mem : s(a, b) ∈ G.edgeSet := habG
            exact hnotG (hfz.1 ▸ hab_mem)
        · rintro ⟨hne, hT'z, hnotG⟩
          exact ⟨⟨Or.inl hT'z, hne⟩, hnotG⟩
      have hcard'' : (T''.edgeFinset \ G.edgeFinset).card = k := by
        rw [hout_eq, Finset.card_erase_of_mem he_out, hcard]
        omega
      obtain ⟨T₀, hT₀, hw₀⟩ := ih T'' hT''_st.2 (by convert hcard'')
      exact ⟨T₀, hT₀, hw₀.trans hweight_le⟩

/-- **Bottleneck-walk MST supergraph theorem**: if a subgraph `G` on a finite nonempty vertex set
contains, for every pair `(u, v)`, a walk whose every edge has weight at most `w s(u, v)`, then
`G` is connected and every minimum spanning tree of `(G, w)` is a minimum spanning tree of the
complete graph `(⊤, w)`. -/
theorem isMST_top_of_bottleneck_walk {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hwalk : ∀ u v : V, ∃ p : G.Walk u v, ∀ e ∈ p.edges, w e ≤ w s(u, v)) :
    G.Connected ∧ ∀ T : SimpleGraph V, G.IsMST w T → (⊤ : SimpleGraph V).IsMST w T := by
  refine ⟨⟨fun u v => let ⟨p, _⟩ := hwalk u v; ⟨p⟩⟩, fun T hT => ?_⟩
  refine ⟨⟨le_top, hT.1.2⟩, fun T' hT' => ?_⟩
  obtain ⟨T₀, hT₀, hle⟩ := exists_spanningTree_le_weight_of_bottleneck_walk hwalk T' hT'.2
  exact (hT.2 T₀ hT₀).trans hle

/-! ### Yao's MST supergraph theorem (Section 2, `main.tex:125–133`) -/

/-- **Yao's MST supergraph theorem** (`main.tex:130`, citing [Y82] Theorem 3.2): let
`{R i s}_{i ∈ I}` be any cone covering of $\mathbb{R}^d$ satisfying strict $l_1$-proximity
relative to `s`. If a graph `G` on an injective point set `P : Fin n → Point d` (`1 ≤ n`) connects
each vertex `s` to a nearest neighbor in every nonempty cone `R i (P s) ∩ (P \ {P s})`, then `G`
is connected and every MST of `(G, l1Weight P)` is an MST of `(⊤, l1Weight P)`. -/
theorem yao_supergraph_contains_isMST {d n : ℕ} {I : Type*} (hn : 1 ≤ n)
    {P : Fin n → Point d} (hinj : Function.Injective P)
    (R : I → Point d → Set (Point d))
    (hcover : ∀ s x : Point d, ∃ i : I, x ∈ R i s)
    (hprox : ∀ (i : I) (s : Point d), HasStrictProximity s (R i s))
    {G : SimpleGraph (Fin n)}
    (hnn : ∀ (s : Fin n) (i : I),
      (∃ t : Fin n, t ≠ s ∧ P t ∈ R i (P s)) →
      ∃ q : Fin n, q ≠ s ∧ P q ∈ R i (P s) ∧ G.Adj s q ∧
        ∀ t : Fin n, t ≠ s → P t ∈ R i (P s) → dist (P s) (P q) ≤ dist (P s) (P t)) :
    G.Connected ∧ ∀ T : SimpleGraph (Fin n),
      G.IsMST (l1Weight P) T → (⊤ : SimpleGraph (Fin n)).IsMST (l1Weight P) T := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine isMST_top_of_bottleneck_walk ?_
  let rank : Fin n × Fin n → ℕ := fun q =>
    (Finset.univ.filter (fun r : Fin n × Fin n =>
      dist (P r.1) (P r.2) < dist (P q.1) (P q.2))).card
  have hrank_lt : ∀ {a b c d : Fin n},
      dist (P a) (P b) < dist (P c) (P d) → rank (a, b) < rank (c, d) := by
    intro a b c d hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact lt_trans hr hlt
    · intro heq
      have hmem : (a, b) ∈ Finset.univ.filter
          (fun r : Fin n × Fin n => dist (P r.1) (P r.2) < dist (P c) (P d)) := by
        simp [hlt]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact lt_irrefl _ hmem
  have hmain : ∀ m : ℕ, ∀ u v : Fin n, rank (u, v) = m →
      ∃ p : G.Walk u v, ∀ e ∈ p.edges, l1Weight P e ≤ l1Weight P s(u, v) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u v hrm
      by_cases huv : u = v
      · subst huv
        exact ⟨SimpleGraph.Walk.nil, fun _ he => by simp at he⟩
      · obtain ⟨i, hi⟩ := hcover (P u) (P v)
        obtain ⟨q, hqu, hq_mem, hadj_uq, hmin⟩ := hnn u i ⟨v, Ne.symm huv, hi⟩
        have hdist_uq : dist (P u) (P q) ≤ dist (P u) (P v) := hmin v (Ne.symm huv) hi
        by_cases hqv : q = v
        · subst hqv
          refine ⟨SimpleGraph.Walk.cons hadj_uq SimpleGraph.Walk.nil, fun e he => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_singleton] at he
          subst he
          exact le_rfl
        · have hlt_qv : dist (P q) (P v) < dist (P u) (P v) := by
            have h1 := (hprox i (P u)).2 (P q) hq_mem (P v) hi
              (fun h => hqu (hinj h)) (fun h => huv (hinj h).symm)
            rwa [max_eq_right hdist_uq] at h1
          have hr_lt : rank (q, v) < m := hrm ▸ hrank_lt hlt_qv
          obtain ⟨p', hp'⟩ := ih (rank (q, v)) hr_lt q v rfl
          refine ⟨SimpleGraph.Walk.cons hadj_uq p', fun e he => ?_⟩
          rw [SimpleGraph.Walk.edges_cons] at he
          rcases List.mem_cons.mp he with rfl | he'
          · rw [l1Weight_mk, l1Weight_mk]
            exact hdist_uq
          · exact (hp' e he').trans (by rw [l1Weight_mk, l1Weight_mk]; exact hlt_qv.le)
  intro u v
  exact hmain (rank (u, v)) u v rfl

/-! ### Step 2: Kruskal's algorithm on the sparse edge list (`main.tex:250`) -/

/-- Step 2 of the Kaymakov–Malyshev algorithm (`main.tex:250`): sort the sparse edge list `es`
in nondecreasing weight order via `mergeSortTime` and run Kruskal's disjoint-set scan via
`CslibFrontier`'s concrete `UnionFind.run`, charging the exact union-find step trace plus linear
initialization and graph-construction overhead. -/
noncomputable def sparseMSTTime {n : ℕ} (es : List (WeightedEdge n ℝ)) :
    TimeM ℕ (SimpleGraph (Fin n)) := do
  let sorted ← mergeSortTime (fun a b => realLeBool a.weight b.weight) es
  let ufRes := UnionFind.run (UnionFind.init n) (kruskalClient sorted)
  let ufCost := n + es.length + Cslib.DataStructure.total id ufRes.traces + 1
  TimeM.tick ufCost
  pure (toSimpleGraph ufRes.value)

/-- Correctness of Step 2: whenever `toSimpleGraph es` is connected and every edge in `es` is a
non-loop weighted by `w e.sym2`, `(sparseMSTTime es).ret` is a minimum spanning tree of
`(toSimpleGraph es, w)`. -/
theorem sparseMSTTime_isMST {n : ℕ} (es : List (WeightedEdge n ℝ)) (w : Sym2 (Fin n) → ℝ)
    (hvalid : ∀ e ∈ es, e.u ≠ e.v ∧ e.weight = w e.sym2)
    (hconn : (toSimpleGraph es).Connected) :
    (toSimpleGraph es).IsMST w (sparseMSTTime es).ret := by
  classical
  set leW : WeightedEdge n ℝ → WeightedEdge n ℝ → Bool :=
    fun a b => realLeBool a.weight b.weight
  set sorted := (mergeSortTime leW es).ret
  have hperm : sorted.Perm es := mergeSortTime_perm leW es
  have hsorted : sorted.Pairwise (fun a b => a.weight ≤ b.weight) := by
    have hp := mergeSortTime_sorted (le := leW)
      (fun a b c hab hbc => (realLeBool_eq_true _ _).mpr
        (((realLeBool_eq_true _ _).mp hab).trans ((realLeBool_eq_true _ _).mp hbc)))
      (fun a b => by
        rcases le_total a.weight b.weight with h | h
        · exact Or.inl ((realLeBool_eq_true _ _).mpr h)
        · exact Or.inr ((realLeBool_eq_true _ _).mpr h)) es
    exact hp.imp fun h => (realLeBool_eq_true _ _).mp h
  have hrun := UnionFind.run_correct (kruskalClient sorted) (UnionFind.rep_init n)
  rw [runClient_kruskalClient] at hrun
  set F := kruskalScan (Partition.discrete n) sorted
  have hret : (sparseMSTTime es).ret = toSimpleGraph F := by
    simp only [sparseMSTTime, TimeM.ret_bind, TimeM.ret_pure]
    exact congrArg toSimpleGraph hrun.1
  rw [hret]
  have hSF_sorted : IsSpanningForestFrom (Partition.discrete n) sorted F :=
    kruskalScan_isSpanningForestFrom (Partition.discrete n) sorted
  have hSF_es : IsSpanningForest es F :=
    ⟨hSF_sorted.1.trans hperm.subperm, hSF_sorted.2.1,
      hSF_sorted.2.2.trans (Perm.edgePartition_eq hperm)⟩
  have hmax : Maximal (fun H => H ≤ toSimpleGraph es ∧ H.IsAcyclic) (toSimpleGraph F) :=
    hSF_es.toSimpleGraph_maximal_isAcyclic
  have htree : (toSimpleGraph F).IsTree :=
    (hconn.maximal_le_isAcyclic_iff_isTree hmax.prop.1).mp hmax
  refine ⟨⟨hmax.prop.1, htree⟩, ?_⟩
  rintro T' ⟨hT'le, hT'tree⟩
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hsumF : (∑ z ∈ (toSimpleGraph F).edgeFinset, w z) = totalWeight F :=
    hSF_es.2.1.sum_edgeFinset_toSimpleGraph w fun e he => (hvalid e (hSF_es.1.subset he)).2
  rw [hsumF]
  -- Lift `T'` to an acyclic sub-multiset `F'` of `es` with `toSimpleGraph F' = T'`.
  have hpick_ex : ∀ z ∈ T'.edgeFinset, ∃ e ∈ es, e.sym2 = z := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      have hadj : (toSimpleGraph es).Adj x y := hT'le (SimpleGraph.mem_edgeFinset.mp hz)
      exact List.mem_map.mp ((toSimpleGraph_adj es x y).mp hadj).1
  let v₀ : Fin n := hconn.nonempty.some
  let pick : Sym2 (Fin n) → WeightedEdge n ℝ := fun z =>
    if hz : z ∈ T'.edgeFinset then Classical.choose (hpick_ex z hz)
    else ⟨v₀, v₀, 0⟩
  have hpick_mem : ∀ z ∈ T'.edgeFinset, pick z ∈ es := fun z hz => by
    simp only [pick, hz, ↓reduceDIte]
    exact (Classical.choose_spec (hpick_ex z hz)).1
  have hpick_sym2 : ∀ z ∈ T'.edgeFinset, (pick z).sym2 = z := fun z hz => by
    simp only [pick, hz, ↓reduceDIte]
    exact (Classical.choose_spec (hpick_ex z hz)).2
  let F' : List (WeightedEdge n ℝ) := T'.edgeFinset.toList.map pick
  have hmap_sym2 : F'.map WeightedEdge.sym2 = T'.edgeFinset.toList := by
    simp only [F', List.map_map]
    rw [List.map_congr_left (g := id)]
    · simp
    · intro z hz
      exact hpick_sym2 z (Finset.mem_toList.mp hz)
  have hnodup_sym2 : (F'.map WeightedEdge.sym2).Nodup := by
    rw [hmap_sym2]
    exact Finset.nodup_toList T'.edgeFinset
  have hnodup_F' : F'.Nodup := List.Nodup.of_map WeightedEdge.sym2 hnodup_sym2
  have hF'_sub_es : ∀ e ∈ F', e ∈ es := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    exact hpick_mem z (Finset.mem_toList.mp hz)
  have hF'_subperm : F'.Subperm es := List.subperm_of_subset hnodup_F' hF'_sub_es
  have hgraph_F' : toSimpleGraph F' = T' := by
    ext x y
    rw [toSimpleGraph_adj, hmap_sym2]
    simp only [Finset.mem_toList, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, T'.ne_of_adj h⟩⟩
  have hF'_acyc : IsAcyclic F' := by
    rw [isAcyclic_iff_toSimpleGraph, hgraph_F']
    exact ⟨hT'tree.isAcyclic, hnodup_sym2, fun e he => (hvalid e (hF'_sub_es e he)).1⟩
  have hF'_part : edgePartition F' = edgePartition es := by
    rw [edgePartition_eq_iff_reachable_eq, hgraph_F']
    ext x y
    exact ⟨fun _ => hconn x y, fun _ => hT'tree.connected x y⟩
  have hSF'_sorted : IsSpanningForestFrom (Partition.discrete n) sorted F' :=
    ⟨hF'_subperm.trans hperm.symm.subperm, hF'_acyc,
      hF'_part.trans (Perm.edgePartition_eq hperm).symm⟩
  have hopt : totalWeight F ≤ totalWeight F' :=
    totalWeight_kruskalScan_le (Partition.discrete n) hsorted hSF'_sorted
  have hsumF' : (∑ z ∈ T'.edgeFinset, w z) = totalWeight F' := by
    rw [← hgraph_F']
    convert hF'_acyc.sum_edgeFinset_toSimpleGraph w fun e he => (hvalid e (hF'_sub_es e he)).2
  rw [hsumF']
  exact hopt

/-! ### Arithmetic helpers for `Nat.clog` and `Real.log` -/

private theorem nat_clog2_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2), Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) a) (Nat.le_pow_clog (by omega) b)

private theorem nat_log2_le_clog2 (n : ℕ) : Nat.log 2 n ≤ Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (h1.trans h2)

/-- Step 2 time bound: when `es.length ≤ T * n` and `1 ≤ n`,
`(sparseMSTTime es).time ≤ (4 * T * (Nat.clog 2 T + 1) + 4 * T + 3) * n * (Nat.clog 2 n + 1)`. -/
theorem sparseMSTTime_time_le {n T : ℕ} (hn : 1 ≤ n) {es : List (WeightedEdge n ℝ)}
    (hlen : es.length ≤ T * n) :
    (sparseMSTTime es).time ≤
      (4 * T * (Nat.clog 2 T + 1) + 4 * T + 3) * n * (Nat.clog 2 n + 1) := by
  set leW : WeightedEdge n ℝ → WeightedEdge n ℝ → Bool :=
    fun a b => realLeBool a.weight b.weight
  set sorted := (mergeSortTime leW es).ret
  have hrun := UnionFind.run_correct (kruskalClient sorted) (UnionFind.rep_init n)
  rw [runClient_kruskalClient] at hrun
  have huf : Cslib.DataStructure.total id
      (UnionFind.run (UnionFind.init n) (kruskalClient sorted)).traces ≤
      es.length * (2 * Nat.log 2 n + 3) := by
    have h1 := hrun.2.2.2
    rw [List.length_map, mergeSortTime_length] at h1
    exact h1
  have hsort : (mergeSortTime leW es).time ≤
      4 * es.length * (Nat.clog 2 es.length + 1) + 1 :=
    mergeSortTime_time_le leW es
  have hclog_es : Nat.clog 2 es.length + 1 ≤ (Nat.clog 2 T + 1) * (Nat.clog 2 n + 1) := by
    have h1 : Nat.clog 2 es.length ≤ Nat.clog 2 (T * n) := Nat.clog_mono_right 2 hlen
    have h2 : Nat.clog 2 (T * n) ≤ Nat.clog 2 T + Nat.clog 2 n := nat_clog2_mul_le T n
    have h3 : Nat.clog 2 T ≤ Nat.clog 2 T * (Nat.clog 2 n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h4 : (Nat.clog 2 T + 1) * (Nat.clog 2 n + 1) =
        Nat.clog 2 T * (Nat.clog 2 n + 1) + (Nat.clog 2 n + 1) := by ring
    omega
  have hsort' : 4 * es.length * (Nat.clog 2 es.length + 1) ≤
      4 * T * (Nat.clog 2 T + 1) * n * (Nat.clog 2 n + 1) := by
    calc
      4 * es.length * (Nat.clog 2 es.length + 1)
          ≤ 4 * (T * n) * ((Nat.clog 2 T + 1) * (Nat.clog 2 n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hlen) hclog_es
      _ = 4 * T * (Nat.clog 2 T + 1) * n * (Nat.clog 2 n + 1) := by ring
  have hlog : Nat.log 2 n ≤ Nat.clog 2 n := nat_log2_le_clog2 n
  have huf' : es.length + es.length * (2 * Nat.log 2 n + 3) ≤
      4 * T * n * (Nat.clog 2 n + 1) := by
    calc
      es.length + es.length * (2 * Nat.log 2 n + 3)
          = es.length * (2 * Nat.log 2 n + 4) := by ring
      _ ≤ (T * n) * (4 * (Nat.clog 2 n + 1)) :=
        Nat.mul_le_mul hlen (by omega)
      _ = 4 * T * n * (Nat.clog 2 n + 1) := by ring
  have hlin : n + 2 ≤ 3 * n * (Nat.clog 2 n + 1) := by
    have h1 : n ≤ n * (Nat.clog 2 n + 1) := Nat.le_mul_of_pos_right n (by omega)
    have h2 : 1 ≤ n * (Nat.clog 2 n + 1) := Nat.mul_pos hn (by omega)
    have h3 : 3 * n * (Nat.clog 2 n + 1) =
        n * (Nat.clog 2 n + 1) + 2 * (n * (Nat.clog 2 n + 1)) := by ring
    omega
  have htime : (sparseMSTTime es).time =
      (mergeSortTime leW es).time +
      (n + es.length + Cslib.DataStructure.total id
        (UnionFind.run (UnionFind.init n) (kruskalClient sorted)).traces + 1) := by
    simp only [sparseMSTTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    rfl
  have hexp : (4 * T * (Nat.clog 2 T + 1) + 4 * T + 3) * n * (Nat.clog 2 n + 1) =
      4 * T * (Nat.clog 2 T + 1) * n * (Nat.clog 2 n + 1) +
      4 * T * n * (Nat.clog 2 n + 1) + 3 * n * (Nat.clog 2 n + 1) := by ring
  omega

/-! ### Complete $l_1$-MST algorithm and Theorem 1 (`\label{t1}`, `main.tex:110–113`) -/

/-- Zero-cost coordinate reindexing `Point d → Point ((d - 2) + 2)` for `2 ≤ d`. -/
def reindexPoint (d : ℕ) (hd : 2 ≤ d) (x : Point d) : Point ((d - 2) + 2) :=
  mkPoint (fun i : Fin ((d - 2) + 2) => x (Fin.cast (by omega) i))

private theorem dist_reindexPoint (d : ℕ) (hd : 2 ≤ d) (x y : Point d) :
    dist (reindexPoint d hd x) (reindexPoint d hd y) = dist x y := by
  rw [point_dist_eq_sum_abs, point_dist_eq_sum_abs]
  let e : Fin ((d - 2) + 2) ≃ Fin d := finCongr (by omega)
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp [reindexPoint, e]

private theorem l1Weight_reindexPoint (d : ℕ) (hd : 2 ≤ d) {n : ℕ} (P : Fin n → Point d) :
    l1Weight (fun i => reindexPoint d hd (P i)) = l1Weight P := by
  ext z
  induction z using Sym2.ind with
  | _ u v =>
    rw [l1Weight_mk, l1Weight_mk, dist_reindexPoint]

private theorem injective_reindexPoint (d : ℕ) (hd : 2 ≤ d) {n : ℕ} {P : Fin n → Point d}
    (hinj : Function.Injective P) :
    Function.Injective (fun i => reindexPoint d hd (P i)) := by
  intro i j hij
  dsimp only at hij
  apply hinj
  rw [← dist_eq_zero, ← dist_reindexPoint d hd, hij, dist_self]

/-- Complete Kaymakov–Malyshev $l_1$-MST algorithm (`main.tex:218–251`):
runs Step 0 + Step 1 (`sweepAllConesTime`) to produce a sparse MST supergraph of size
$O_d(n)$ in time $O_d(n \log^{d-1} n)$, followed by Step 2 (`sparseMSTTime`) to extract a
minimum spanning tree in time $O_d(n \log n)$. -/
noncomputable def l1MSTAlgorithm (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (P : Fin n → Point d) :
    TimeM ℕ (SimpleGraph (Fin n)) := do
  let P' : Fin n → Point ((d - 2) + 2) := fun i => reindexPoint d hd (P i)
  let es ← sweepAllConesTime (d - 2) P'
  sparseMSTTime es

/-- **Theorem 1** (`\label{t1}`, `main.tex:110–113`, non-asymptotic form):
for every fixed dimension `d ≥ 2`, there exists a constant `C` depending only on `d` such that
for every finite set of `n ≥ 1` distinct points `P : Fin n → Point d`, the algorithm
`l1MSTAlgorithm d hd n P` returns a minimum spanning tree of the complete $l_1$-weighted graph on
`P` and runs in at most `C * n * (Nat.clog 2 n + 1) ^ (d - 1)` elementary operations. -/
theorem theorem_1_l1_mst (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (P : Fin n → Point d), Function.Injective P →
      (⊤ : SimpleGraph (Fin n)).IsMST (l1Weight P) (l1MSTAlgorithm d hd n P).ret ∧
        (l1MSTAlgorithm d hd n P).time ≤ C * n * (Nat.clog 2 n + 1) ^ (d - 1) := by
  let k : ℕ := d - 2
  have hk_add : k + 1 = d - 1 := by omega
  let T : ℕ := totalConeCount (k + 2)
  let C₂ : ℕ := 4 * T * (Nat.clog 2 T + 1) + 4 * T + 3
  refine ⟨2 * sweepAllConesConst k + C₂, fun n hn P hinj => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let P' : Fin n → Point (k + 2) := fun i => reindexPoint d hd (P i)
  have hinj' : Function.Injective P' := injective_reindexPoint d hd hinj
  set es := (sweepAllConesTime k P').ret
  have hwalk := sweepAllCones_bottleneck_walk k hinj'
  have hwalk' : ∀ u v : Fin n,
      ∃ p : (toSimpleGraph es).Walk u v, ∀ e ∈ p.edges, l1Weight P' e ≤ l1Weight P' s(u, v) := by
    intro u v
    obtain ⟨p, hp⟩ := hwalk u v
    exact ⟨p, fun e he => by rw [l1Weight_mk]; exact hp e he⟩
  obtain ⟨hconn, hsuper⟩ := isMST_top_of_bottleneck_walk hwalk'
  have hvalid : ∀ e ∈ es, e.u ≠ e.v ∧ e.weight = l1Weight P' e.sym2 := by
    intro e he
    obtain ⟨hne, hw⟩ := sweepAllCones_edges_valid k P' e he
    exact ⟨hne, by rw [WeightedEdge.sym2_eq, l1Weight_mk]; exact hw⟩
  have hmst_es : (toSimpleGraph es).IsMST (l1Weight P') (sparseMSTTime es).ret :=
    sparseMSTTime_isMST es (l1Weight P') hvalid hconn
  have hmst_top : (⊤ : SimpleGraph (Fin n)).IsMST (l1Weight P) (l1MSTAlgorithm d hd n P).ret := by
    have h1 : (⊤ : SimpleGraph (Fin n)).IsMST (l1Weight P') (sparseMSTTime es).ret :=
      hsuper _ hmst_es
    rw [l1Weight_reindexPoint d hd P] at h1
    simpa [l1MSTAlgorithm, TimeM.ret_bind, es, P', k] using h1
  refine ⟨hmst_top, ?_⟩
  have htime_eq : (l1MSTAlgorithm d hd n P).time =
      (sweepAllConesTime k P').time + (sparseMSTTime es).time := by
    simp [l1MSTAlgorithm, TimeM.time_bind, es, P', k]
  rw [htime_eq, ← hk_add]
  have h1 := sweepAllCones_time_le k P'
  have h2 : (sparseMSTTime es).time ≤ C₂ * n * (Nat.clog 2 n + 1) :=
    sparseMSTTime_time_le hn (sweepAllCones_length_le k P')
  set Ppow := (Nat.clog 2 n + 1) ^ (k + 1)
  have hpow_ge1 : 1 ≤ Ppow := Nat.one_le_pow (k + 1) (Nat.clog 2 n + 1) (by omega)
  have hpow_ge : Nat.clog 2 n + 1 ≤ Ppow := Nat.le_self_pow (by omega) (Nat.clog 2 n + 1)
  have hconst_le : sweepAllConesConst k ≤ sweepAllConesConst k * n * Ppow := by
    have hnp : 1 ≤ n * Ppow := Nat.mul_pos hn hpow_ge1
    calc
      sweepAllConesConst k = sweepAllConesConst k * 1 := (Nat.mul_one _).symm
      _ ≤ sweepAllConesConst k * (n * Ppow) := Nat.mul_le_mul_left _ hnp
      _ = sweepAllConesConst k * n * Ppow := by ring
  have h2' : C₂ * n * (Nat.clog 2 n + 1) ≤ C₂ * n * Ppow :=
    Nat.mul_le_mul_left (C₂ * n) hpow_ge
  have hexp : (2 * sweepAllConesConst k + C₂) * n * Ppow =
      sweepAllConesConst k * n * Ppow + sweepAllConesConst k * n * Ppow + C₂ * n * Ppow := by ring
  omega

private theorem clog2_add_one_le_real_log {n : ℕ} (hn : 4 ≤ n) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ (3 / Real.log 2) * Real.log (n : ℝ) := by
  have hclog_ge2 : 2 ≤ Nat.clog 2 n := by
    by_contra hlt
    have hle1 : Nat.clog 2 n ≤ 1 := by omega
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    have hpow1 : 2 ^ Nat.clog 2 n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
    omega
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hge
    have hge' : n ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
    have hle := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hge'
    omega
  have hpow_le_real : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ (n : ℝ) := by
    exact_mod_cast hpow_lt.le
  have hlog_le : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow_le_real
  rw [Real.log_pow] at hlog_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat_bound : Nat.clog 2 n + 1 ≤ 3 * (Nat.clog 2 n - 1) := by omega
  have hreal_bound : ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 3 * ((Nat.clog 2 n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  have hmul : ((Nat.clog 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 3 * Real.log (n : ℝ) := by
    calc
      ((Nat.clog 2 n + 1 : ℕ) : ℝ) * Real.log 2
          ≤ (3 * ((Nat.clog 2 n - 1 : ℕ) : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hreal_bound hlog2_pos.le
      _ = 3 * (((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2) := by ring
      _ ≤ 3 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  exact hmul

/-- **Theorem 1** (`\label{t1}`, `main.tex:110–113`, asymptotic `IsBigO` form):
for every fixed dimension `d ≥ 2`, there is a worst-case time bound
`f =O[Filter.atTop] fun n => (n : ℝ) * (Real.log (n : ℝ)) ^ (d - 1)` such that for every
injective set of `n ≥ 1` points `P : Fin n → Point d`, `l1MSTAlgorithm d hd n P` computes a
minimum spanning tree of `(⊤, l1Weight P)` in time at most `f n`. -/
theorem theorem_1_l1_mst_isBigO (d : ℕ) (hd : 2 ≤ d) :
    ∃ f : ℕ → ℝ,
      (∀ (n : ℕ), 1 ≤ n → ∀ (P : Fin n → Point d), Function.Injective P →
        (⊤ : SimpleGraph (Fin n)).IsMST (l1Weight P) (l1MSTAlgorithm d hd n P).ret ∧
          ((l1MSTAlgorithm d hd n P).time : ℝ) ≤ f n) ∧
      f =O[Filter.atTop] fun n : ℕ => (n : ℝ) * (Real.log (n : ℝ)) ^ (d - 1) := by
  obtain ⟨C, hC⟩ := theorem_1_l1_mst d hd
  let f : ℕ → ℝ := fun n => (C : ℝ) * (n : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) ^ (d - 1)
  refine ⟨f, fun n hn P hinj => ?_, ?_⟩
  · obtain ⟨hmst, htime⟩ := hC n hn P hinj
    refine ⟨hmst, ?_⟩
    have hcast : ((l1MSTAlgorithm d hd n P).time : ℝ) ≤
        ((C * n * (Nat.clog 2 n + 1) ^ (d - 1) : ℕ) : ℝ) := Nat.cast_le.mpr htime
    simpa [f] using hcast
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ) * (3 / Real.log 2) ^ (d - 1), Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hf_nonneg : 0 ≤ f n := by positivity
    have hg_nonneg : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (d - 1) := by positivity
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg]
    have hbase := clog2_add_one_le_real_log hn
    have hpow : ((Nat.clog 2 n + 1 : ℕ) : ℝ) ^ (d - 1) ≤
        ((3 / Real.log 2) * Real.log (n : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) hbase (d - 1)
    rw [mul_pow] at hpow
    calc
      f n = (C : ℝ) * (n : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) ^ (d - 1) := rfl
      _ ≤ (C : ℝ) * (n : ℝ) * ((3 / Real.log 2) ^ (d - 1) * (Real.log (n : ℝ)) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C : ℝ) * (3 / Real.log 2) ^ (d - 1) * ((n : ℝ) * (Real.log (n : ℝ)) ^ (d - 1)) := by
        ring

/-! ### Non-degenerate concrete witnesses and sharpness checks -/

/-- Non-degenerate 4-point configuration in $\mathbb{R}^2$: `(0, 0), (1, 0), (0, 2), (2, 1)`. -/
def samplePoints2D : Fin 4 → Point 2
  | ⟨0, _⟩ => mkPoint ![0, 0]
  | ⟨1, _⟩ => mkPoint ![1, 0]
  | ⟨2, _⟩ => mkPoint ![0, 2]
  | ⟨3, _⟩ => mkPoint ![2, 1]

/-- Joint non-vacuity witness for **Theorem 1** (`theorem_1_l1_mst`) on 4 non-collinear points in
$\mathbb{R}^2$. -/
theorem witness_theorem_1_samplePoints2D :
    Function.Injective samplePoints2D ∧
      (⊤ : SimpleGraph (Fin 4)).IsMST (l1Weight samplePoints2D)
        (l1MSTAlgorithm 2 (by omega) 4 samplePoints2D).ret := by
  have hinj : Function.Injective samplePoints2D := by
    intro i j hij
    have h0 : samplePoints2D i 0 = samplePoints2D j 0 := congrArg (fun p : Point 2 => p 0) hij
    have h1 : samplePoints2D i 1 = samplePoints2D j 1 := congrArg (fun p : Point 2 => p 1) hij
    fin_cases i <;> fin_cases j <;> simp [samplePoints2D] at h0 h1 ⊢
  obtain ⟨_, hC⟩ := theorem_1_l1_mst 2 (by omega)
  exact ⟨hinj, (hC 4 (by omega) samplePoints2D hinj).1⟩

/-- Concrete non-degenerate witness for **Lemma 3.1** (`l1_dist_le_of_mem_orthant_of_alphaLE`):
with `s = (0, 0)`, `x = (1, 2)`, `y = (2, 3)` in the positive quadrant, `x ⪯ y` and
`dist x s ≤ dist y s`. -/
theorem witness_lemma_3_1_positive_quadrant :
    let α : Fin 2 → Sign := fun _ => Sign.pos
    let s : Point 2 := mkPoint ![0, 0]
    let x : Point 2 := mkPoint ![1, 2]
    let y : Point 2 := mkPoint ![2, 3]
    x ∈ orthant α s ∧ y ∈ orthant α s ∧ alphaLE α x y ∧ dist x s ≤ dist y s := by
  intro α s x y
  have hx : x ∈ orthant α s := by
    intro i
    fin_cases i <;> simp [α, s, x]
  have hy : y ∈ orthant α s := by
    intro i
    fin_cases i <;> simp [α, s, y]
  have hle : alphaLE α x y := by
    change (∑ i : Fin 2, (α i).toReal * x i) ≤ ∑ i : Fin 2, (α i).toReal * y i
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [α, x, y, Sign.toReal_pos, mkPoint_apply]
    norm_num
  exact ⟨hx, hy, hle, l1_dist_le_of_mem_orthant_of_alphaLE α hx hy hle⟩

/-- Sharpness witness showing that an unsubdivided orthant in $\mathbb{R}^2$ does **not** have the
$l_1$-proximity property: `(1, 0)` and `(0, 1)` lie in `orthant (+1, +1) (0, 0)` at $l_1$-distance
`2 > 1 = max (dist 0 (1, 0)) (dist 0 (0, 1))`, demonstrating the necessity of the Yao cone
subdivision (`ConeCover`). -/
theorem witness_orthant_not_hasProximity :
    ¬ HasProximity (mkPoint ![0, 0]) (orthant (fun _ : Fin 2 => Sign.pos) (mkPoint ![0, 0])) := by
  intro hprox
  let s : Point 2 := mkPoint ![0, 0]
  let p : Point 2 := mkPoint ![1, 0]
  let q : Point 2 := mkPoint ![0, 1]
  have hp : p ∈ orthant (fun _ : Fin 2 => Sign.pos) s := by
    intro i; fin_cases i <;> simp [s, p]
  have hq : q ∈ orthant (fun _ : Fin 2 => Sign.pos) s := by
    intro i; fin_cases i <;> simp [s, q]
  have hle := hprox.2 p hp q hq
  have hpq : dist p q = 2 := by
    rw [point_dist_eq_sum_abs, Fin.sum_univ_two]
    simp only [p, q, mkPoint_apply]
    norm_num
  have hsp : dist s p = 1 := by
    rw [point_dist_eq_sum_abs, Fin.sum_univ_two]
    simp only [s, p, mkPoint_apply]
    norm_num
  have hsq : dist s q = 1 := by
    rw [point_dist_eq_sum_abs, Fin.sum_univ_two]
    simp only [s, q, mkPoint_apply]
    norm_num
  rw [hpq, hsp, hsq] at hle
  norm_num at hle

end Papers.arxiv_2412_08584
