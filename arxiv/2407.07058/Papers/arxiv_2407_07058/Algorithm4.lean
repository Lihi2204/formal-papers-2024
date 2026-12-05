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

public import Papers.arxiv_2407_07058.Defs
public import Papers.arxiv_2407_07058.MSTMinimax
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-!
# Algorithm 4 (Calculation and Copy), Section 5 Proof, and Algorithmic Variants

Formalizes the main algorithm, its Section 5 correctness proof, and all algorithmic variants
from Gangli Liu, *An efficient implementation for solving the all pairs minimax path problem in an
undirected dense graph* (`arXiv:2407.07058`).

## Main definitions

* `Papers.arxiv_2407_07058.forestAfter`: forest obtained by deleting the first `k` edges of `L`
  from a spanning tree `T`.
* `Papers.arxiv_2407_07058.IsDescending`, `IsAscending`: descending / ascending edge-weight
  orderings.
* `Papers.arxiv_2407_07058.SeparatesAt`: predicate stating that step `k` disconnects `(p, q)`.
* `Papers.arxiv_2407_07058.bfsComp`: computable connected-component traversal on `Fin n`.
* `Papers.arxiv_2407_07058.algo4FromMST`, `algo4`: computable Algorithm 4 (descending edge
  removal from Prim's MST, `main.tex:195-202`).
* `Papers.arxiv_2407_07058.algo4Widest`: widest-path adaptation via maximum spanning tree and
  ascending edge removal (`main.tex:92, 221-222`).
* `Papers.arxiv_2407_07058.algo4Ascending`: ascending edge-addition variant starting from the
  empty graph (`main.tex:203`).
* `Papers.arxiv_2407_07058.algo13Tree1`, `algo13Tree2`, `algo13Cells`, `algo13ApplyOrder`:
  parallel Algorithm 13 where processor `k` directly deletes the `k + 1` largest edges
  (`main.tex:239-242`).

## Main results

* `Papers.arxiv_2407_07058.forest_deleteEdge_split`: removing an edge `e` from a forest splits
  its connected sub-tree `S_t` into two disjoint nonempty connected sub-trees `tree1` and `tree2`
  (allowing 1-vertex sub-trees, `main.tex:227-229`).
* `Papers.arxiv_2407_07058.section5_edge_is_largest_in_subtree` and
  `Papers.arxiv_2407_07058.section5_minimaxDist_eq_removed_edge`: Section 5 correctness proof
  (`main.tex:224-232`).
* `Papers.arxiv_2407_07058.existsUnique_separatesAt`: every pair of distinct vertices is
  separated at a unique step (independent of edge weights or ordering).
* `Papers.arxiv_2407_07058.algo4_correct`: full correctness of Algorithm 4 (`main.tex:231`).
* `Papers.arxiv_2407_07058.algo4Widest_correct`: correctness of widest-path Algorithm 4
  (`main.tex:222`).
* `Papers.arxiv_2407_07058.algo4Ascending_correct`: correctness of the ascending edge-addition
  variant (`main.tex:203`).
* `Papers.arxiv_2407_07058.algo13Cells_disjoint`, `algo13Cells_biUnion_eq_offDiag`, and
  `Papers.arxiv_2407_07058.algo13ApplyOrder_correct`: race-freedom and exactness of parallel
  Algorithm 13 under arbitrary processor schedules (`main.tex:239-242`).
-/

public section

namespace Papers.arxiv_2407_07058

open SimpleGraph

/-! ### Abstract forest splitting and Section 5 proof (`main.tex:224-232`) -/

section ForestSplitting

variable {V W : Type*}

/-- Forest obtained from `T` by deleting the first `k` edges in `L`. -/
def forestAfter (T : SimpleGraph V) (L : List (Sym2 V)) (k : ℕ) : SimpleGraph V :=
  T.deleteEdges { e | e ∈ L.take k }

/-- Edge list `L` is sorted in descending (non-increasing) order of weights `w`. -/
def IsDescending [LE W] (w : Sym2 V → W) (L : List (Sym2 V)) : Prop :=
  L.Pairwise fun e₁ e₂ => w e₂ ≤ w e₁

/-- Edge list `L` is sorted in ascending (non-decreasing) order of weights `w`. -/
def IsAscending [LE W] (w : Sym2 V → W) (L : List (Sym2 V)) : Prop :=
  L.Pairwise fun e₁ e₂ => w e₁ ≤ w e₂

@[simp]
theorem forestAfter_zero (T : SimpleGraph V) (L : List (Sym2 V)) :
    forestAfter T L 0 = T := by
  simp [forestAfter]

/-- Deleting one more edge `L[k]` advances `forestAfter T L k` to `forestAfter T L (k + 1)`. -/
theorem forestAfter_succ (T : SimpleGraph V) (L : List (Sym2 V)) {k : ℕ} (hk : k < L.length) :
    forestAfter T L (k + 1) = (forestAfter T L k).deleteEdges {L[k]} := by
  rw [forestAfter, forestAfter, deleteEdges_deleteEdges]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]

/-- `forestAfter T L` is antitone in the step index `k`. -/
theorem forestAfter_anti (T : SimpleGraph V) (L : List (Sym2 V)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    forestAfter T L k₂ ≤ forestAfter T L k₁ := by
  apply deleteEdges_anti
  intro e he
  exact List.take_subset_take_left L h he

/-- Once all edges of `T` appear in `L`, `forestAfter T L L.length = ⊥`. -/
theorem forestAfter_length {T : SimpleGraph V} {L : List (Sym2 V)}
    (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet) :
    forestAfter T L L.length = ⊥ := by
  rw [forestAfter, deleteEdges_eq_bot]
  intro e he
  simpa using (hL_mem e).mpr he

/-- Every intermediate forest `forestAfter T L k` of a tree `T` is acyclic. -/
theorem forestAfter_isAcyclic {T : SimpleGraph V} (hT : T.IsTree) (L : List (Sym2 V)) (k : ℕ) :
    (forestAfter T L k).IsAcyclic :=
  hT.isAcyclic.anti (deleteEdges_le _)

/-- When `L` enumerates `T.edgeSet` without duplicates, `L[k]` is still present in
`forestAfter T L k`. -/
theorem getElem_mem_forestAfter_edgeSet {T : SimpleGraph V} {L : List (Sym2 V)}
    (hL_nodup : L.Nodup) (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet) {k : ℕ} (hk : k < L.length) :
    L[k] ∈ (forestAfter T L k).edgeSet := by
  rw [forestAfter, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨(hL_mem L[k]).mp (List.getElem_mem hk), ?_⟩
  intro hmem
  have hmem' : L[k] ∈ L.take k := hmem
  rw [List.mem_iff_getElem] at hmem'
  obtain ⟨i, hi, heq⟩ := hmem'
  have hik : i < k := by
    have := List.length_take_le k L
    omega
  have hiL : i < L.length := lt_trans hik hk
  rw [List.getElem_take] at heq
  have hne : i ≠ k := Nat.ne_of_lt hik
  exact hne ((List.Nodup.getElem_inj_iff hL_nodup (i := i) (j := k)).mp heq)

/-- **Forest bridge-split lemma (`main.tex:227-229`)**: removing an edge `s(u, v)` from an acyclic
graph `F` splits the connected sub-tree `S_t = { z | F.Reachable u z }` into two disjoint
nonempty connected sub-trees `tree1 = { z | F'.Reachable u z }` and
`tree2 = { z | F'.Reachable v z }` whose induced subgraphs are trees (including 1-node
sub-trees). -/
theorem forest_deleteEdge_split {F : SimpleGraph V} (hF : F.IsAcyclic) {u v : V}
    (hadj : F.Adj u v) :
    let F' := F.deleteEdges {s(u, v)}
    let S := { z : V | F.Reachable u z }
    let tree1 := { z : V | F'.Reachable u z }
    let tree2 := { z : V | F'.Reachable v z }
    ¬ F'.Reachable u v ∧
      u ∈ tree1 ∧ v ∈ tree2 ∧
      Disjoint tree1 tree2 ∧
      tree1 ∪ tree2 = S ∧
      (F'.induce tree1).IsTree ∧
      (F'.induce tree2).IsTree := by
  classical
  intro F' S tree1 tree2
  have huv_not : ¬ F'.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hF hadj)
  have hdisj : Disjoint tree1 tree2 := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact huv_not (hzu.trans hzv.symm)
  have hunion : tree1 ∪ tree2 = S := by
    ext z
    constructor
    · rintro (hzu | hzv)
      · exact hzu.mono (deleteEdges_le _)
      · exact hadj.reachable.trans (hzv.mono (deleteEdges_le _))
    · intro hreach
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      by_cases hmem : s(u, v) ∈ p.edges
      · right
        cases hpeq : p with
        | nil =>
          rw [hpeq] at hmem
          simp at hmem
        | @cons _ w _ h' q =>
          rw [hpeq] at hp hmem
          have hnd : (u :: q.support).Nodup := by
            simpa [Walk.support_cons] using hp.support_nodup
          have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hnd).1
          have huv_not_q : s(u, v) ∉ q.edges := fun hmq =>
            hu_not_q (q.fst_mem_support_of_mem_edges hmq)
          have heq_edge : s(u, v) = s(u, w) := by
            rw [Walk.edges_cons, List.mem_cons] at hmem
            exact hmem.resolve_right huv_not_q
          have hwv : w = v := by
            rcases Sym2.eq_iff.mp heq_edge with ⟨_, rfl⟩ | ⟨_, hvu⟩
            · rfl
            · exact absurd hvu.symm hadj.ne
          subst hwv
          have hq_edges : ∀ e ∈ q.edges, e ∈ F'.edgeSet := by
            intro e he
            rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨q.edges_subset_edgeSet he, fun h => huv_not_q (h ▸ he)⟩
          exact ⟨q.transfer F' hq_edges⟩
      · left
        have hp_edges : ∀ e ∈ p.edges, e ∈ F'.edgeSet := by
          intro e he
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨p.edges_subset_edgeSet he, fun h => hmem (h ▸ he)⟩
        exact ⟨p.transfer F' hp_edges⟩
  have hinduce_tree : ∀ r : V, (F'.induce { z : V | F'.Reachable r z }).IsTree := by
    intro r
    have hF' : F'.IsAcyclic := hF.anti (deleteEdges_le _)
    have hconn : (F'.induce { z : V | F'.Reachable r z }).Connected := by
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨r, Reachable.refl r⟩, fun ⟨z, hz⟩ => ?_⟩
      obtain ⟨p⟩ := hz
      have hsupp : ∀ x ∈ p.support, x ∈ { y : V | F'.Reachable r y } := by
        intro x hx
        exact ⟨p.takeUntil x hx⟩
      exact ⟨p.induce { y : V | F'.Reachable r y } hsupp⟩
    have hacyc : (F'.induce { z : V | F'.Reachable r z }).IsAcyclic := by
      intro x c hc
      exact hF' (c.map (Embedding.induce (G := F') { y : V | F'.Reachable r y }).toHom)
        (hc.map (Embedding.induce (G := F') { y : V | F'.Reachable r y }).injective)
    exact ⟨hconn, hacyc⟩
  exact ⟨huv_not, Reachable.refl u, Reachable.refl v, hdisj, hunion,
    hinduce_tree u, hinduce_tree v⟩

/-- **Section 5, Step 1 (`main.tex:227`)**: when the MST edges `L` are sorted in descending weight
order, the edge `L[k]` about to be removed is a maximum-weight edge in `forestAfter T L k` (and
therefore in the connected sub-tree `S_t` containing `L[k]`), even in the presence of ties. -/
theorem section5_edge_is_largest_in_subtree [LinearOrder W] {T : SimpleGraph V}
    {w : Sym2 V → W} {L : List (Sym2 V)}
    (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet) (hdesc : IsDescending w L)
    {k : ℕ} (hk : k < L.length) {e' : Sym2 V} (he' : e' ∈ (forestAfter T L k).edgeSet) :
    w e' ≤ w L[k] := by
  rw [forestAfter, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq] at he'
  have he'L : e' ∈ L := (hL_mem e').mpr he'.1
  rw [List.mem_iff_getElem] at he'L
  obtain ⟨j, hj, rfl⟩ := he'L
  have hkj : k ≤ j := by
    by_contra hlt
    have hjk : j < k := Nat.lt_of_not_ge hlt
    apply he'.2
    change L[j] ∈ L.take k
    rw [List.mem_iff_getElem]
    have hjtake : j < (L.take k).length := by
      rw [List.length_take]
      exact lt_min hjk hj
    exact ⟨j, hjtake, by rw [List.getElem_take]⟩
  rcases eq_or_lt_of_le hkj with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hdesc) k j hk hj hlt

/-- **Section 5, Steps 2–3 (`main.tex:229-231`)**: for any pair `(p, q)` with `p ∈ tree1` and
`q ∈ tree2` after removing edge `L[k] = s(u, v)` from an MST `T` in descending weight order, the
unique MST path between `p` and `q` lies wholly inside `forestAfter T L k`, passes through `L[k]`,
has maximum edge weight `w L[k]`, and equals `minimaxDist G hG w p q` (accommodating ties). -/
theorem section5_minimaxDist_eq_removed_edge [Finite V] [AddCancelCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G T : SimpleGraph V} {w : Sym2 V → W} (hT : G.IsMST w T)
    {L : List (Sym2 V)} (hL_nodup : L.Nodup) (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet)
    (hdesc : IsDescending w L) {k : ℕ} (hk : k < L.length) {u v : V} (huv : L[k] = s(u, v))
    {p q : V} (hp : (forestAfter T L (k + 1)).Reachable u p)
    (hq : (forestAfter T L (k + 1)).Reachable v q) :
    (∀ e ∈ (treePath hT.1.2 p q).edges, e ∈ (forestAfter T L k).edgeSet) ∧
      L[k] ∈ (treePath hT.1.2 p q).edges ∧
      walkMaxWeight w (treePath hT.1.2 p q) = (w L[k] : WithBot W) ∧
      minimaxDist G (hT.1.2.connected.mono hT.1.1) w p q = (w L[k] : WithBot W) := by
  have he_mem : s(u, v) ∈ (forestAfter T L k).edgeSet := by
    rw [← huv]
    exact getElem_mem_forestAfter_edgeSet hL_nodup hL_mem hk
  have hadj_Fk : (forestAfter T L k).Adj u v := (forestAfter T L k).mem_edgeSet.mp he_mem
  have hle_T : forestAfter T L k ≤ T := deleteEdges_le _
  have hadj_T : T.Adj u v := hle_T hadj_Fk
  have hle_succ : forestAfter T L (k + 1) ≤ forestAfter T L k :=
    forestAfter_anti T L (Nat.le_succ k)
  have hreach_Fk : (forestAfter T L k).Reachable p q :=
    (hp.mono hle_succ).symm.trans (hadj_Fk.reachable.trans (hq.mono hle_succ))
  obtain ⟨γ, hγ⟩ := hreach_Fk.exists_isPath
  have hγ_eq : γ.mapLe hle_T = treePath hT.1.2 p q :=
    eq_treePath hT.1.2 (hγ.mapLe hle_T)
  have hpath_in_Fk : ∀ e ∈ (treePath hT.1.2 p q).edges, e ∈ (forestAfter T L k).edgeSet := by
    intro e he
    rw [← hγ_eq, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq]
      at he
    exact γ.edges_subset_edgeSet he
  have hle_del_uv : forestAfter T L (k + 1) ≤ T.deleteEdges {s(u, v)} := by
    rw [forestAfter_succ T L hk, huv, forestAfter, deleteEdges_deleteEdges]
    exact deleteEdges_anti Set.subset_union_right
  have hp_del : (T.deleteEdges {s(u, v)}).Reachable u p := hp.mono hle_del_uv
  have hq_del : (T.deleteEdges {s(u, v)}).Reachable v q := hq.mono hle_del_uv
  have hnot_pq : ¬ (T.deleteEdges {s(u, v)}).Reachable p q :=
    (not_reachable_deleteEdge_iff_split hT.1.2 hadj_T p q).mpr (.inl ⟨hp_del, hq_del⟩)
  have he_on_path : L[k] ∈ (treePath hT.1.2 p q).edges := by
    rw [huv]
    exact (mem_edges_treePath_iff_not_reachable_deleteEdge hT.1.2 p q).mpr hnot_pq
  have hmax_le : walkMaxWeight w (treePath hT.1.2 p q) ≤ (w L[k] : WithBot W) := by
    rw [walkMaxWeight_le_iff]
    intro e he
    exact WithBot.coe_le_coe.mpr
      (section5_edge_is_largest_in_subtree hL_mem hdesc hk (hpath_in_Fk e he))
  have hmax_ge : (w L[k] : WithBot W) ≤ walkMaxWeight w (treePath hT.1.2 p q) :=
    le_walkMaxWeight_of_mem_edges he_on_path
  have hmax_eq : walkMaxWeight w (treePath hT.1.2 p q) = (w L[k] : WithBot W) :=
    le_antisymm hmax_le hmax_ge
  have hdist_eq : minimaxDist G (hT.1.2.connected.mono hT.1.1) w p q = (w L[k] : WithBot W) := by
    rw [← walkMaxWeight_treePath_eq_minimaxDist hT p q, hmax_eq]
  exact ⟨hpath_in_Fk, he_on_path, hmax_eq, hdist_eq⟩

/-! ### Unique separation step for every pair of distinct vertices -/

/-- Any antitone predicate `P : ℕ → Prop` with `P 0` and `¬ P m` drops from true to false at a
unique index `k < m`. -/
theorem existsUnique_antitone_drop {P : ℕ → Prop} (hanti : ∀ ⦃a b : ℕ⦄, a ≤ b → P b → P a)
    {m : ℕ} (h0 : P 0) (hm : ¬ P m) :
    ∃! k : Fin m, P k.1 ∧ ¬ P (k.1 + 1) := by
  have hex : ∃ k : Fin m, P k.1 ∧ ¬ P (k.1 + 1) := by
    induction m with
    | zero => exact absurd h0 hm
    | succ r ih =>
      by_cases hr : P r
      · exact ⟨⟨r, Nat.lt_succ_self r⟩, hr, hm⟩
      · obtain ⟨⟨k, hk⟩, hpk, hnp⟩ := ih hr
        exact ⟨⟨k, Nat.lt_succ_of_lt hk⟩, hpk, hnp⟩
  obtain ⟨k, hk_prop⟩ := hex
  refine ⟨k, hk_prop, fun j hj_prop => ?_⟩
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj_prop.2 (hanti hlt hk_prop.1)
  · exact hk_prop.2 (hanti hgt hj_prop.1)

/-- Step `k` separates vertices `p` and `q` if they are connected before deleting `L[k]` and
disconnected immediately after deleting `L[k]`. -/
@[expose] def SeparatesAt (T : SimpleGraph V) (L : List (Sym2 V)) (k : ℕ) (p q : V) : Prop :=
  k < L.length ∧ (forestAfter T L k).Reachable p q ∧ ¬ (forestAfter T L (k + 1)).Reachable p q

/-- `SeparatesAt T L k p q` holds iff `p` and `q` lie on opposite sides of the bridge cut
created by deleting `L[k] = s(u, v)` from `forestAfter T L k`. -/
theorem separatesAt_iff_splitTrees {T : SimpleGraph V} (hT : T.IsTree) {L : List (Sym2 V)}
    (hL_nodup : L.Nodup) (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet) {k : ℕ} (hk : k < L.length)
    {u v : V} (huv : L[k] = s(u, v)) (p q : V) :
    SeparatesAt T L k p q ↔
      ((forestAfter T L (k + 1)).Reachable u p ∧ (forestAfter T L (k + 1)).Reachable v q) ∨
      ((forestAfter T L (k + 1)).Reachable v p ∧ (forestAfter T L (k + 1)).Reachable u q) := by
  classical
  have he_mem : s(u, v) ∈ (forestAfter T L k).edgeSet := by
    rw [← huv]
    exact getElem_mem_forestAfter_edgeSet hL_nodup hL_mem hk
  have hadj : (forestAfter T L k).Adj u v := (forestAfter T L k).mem_edgeSet.mp he_mem
  have hsucc : forestAfter T L (k + 1) = (forestAfter T L k).deleteEdges {s(u, v)} := by
    rw [forestAfter_succ T L hk, huv]
  obtain ⟨huv_not, _, _, _, hunion, _, _⟩ :=
    forest_deleteEdge_split (forestAfter_isAcyclic hT L k) hadj
  have hle : forestAfter T L (k + 1) ≤ forestAfter T L k :=
    forestAfter_anti T L (Nat.le_succ k)
  constructor
  · rintro ⟨_, hpq_before, hpq_after⟩
    have hsplit_p : (forestAfter T L (k + 1)).Reachable u p ∨
        (forestAfter T L (k + 1)).Reachable v p := by
      have hp_mem : p ∈ { z | (forestAfter T L k).Reachable u z } := by
        obtain ⟨γ, _⟩ := hpq_before.exists_isPath
        have hmem_e : s(u, v) ∈ γ.edges := by
          by_contra hnot
          have hγ_sub : ∀ e ∈ γ.edges, e ∈ (forestAfter T L (k + 1)).edgeSet := by
            intro e he
            rw [hsucc, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨γ.edges_subset_edgeSet he, fun h => hnot (h ▸ he)⟩
          exact hpq_after ⟨γ.transfer (forestAfter T L (k + 1)) hγ_sub⟩
        have hu_supp : u ∈ γ.support := γ.fst_mem_support_of_mem_edges hmem_e
        exact ⟨(γ.takeUntil u hu_supp).reverse⟩
      have hmem_union : p ∈ { z | ((forestAfter T L k).deleteEdges {s(u, v)}).Reachable u z } ∪
          { z | ((forestAfter T L k).deleteEdges {s(u, v)}).Reachable v z } := by
        rw [hunion]
        exact hp_mem
      rw [← hsucc] at hmem_union
      exact hmem_union
    have hsplit_q : (forestAfter T L (k + 1)).Reachable u q ∨
        (forestAfter T L (k + 1)).Reachable v q := by
      have hq_mem : q ∈ { z | (forestAfter T L k).Reachable u z } := by
        rcases hsplit_p with hup | hvp
        · exact (hup.mono hle).trans hpq_before
        · exact hadj.reachable.trans ((hvp.mono hle).trans hpq_before)
      have hmem_union : q ∈ { z | ((forestAfter T L k).deleteEdges {s(u, v)}).Reachable u z } ∪
          { z | ((forestAfter T L k).deleteEdges {s(u, v)}).Reachable v z } := by
        rw [hunion]
        exact hq_mem
      rw [← hsucc] at hmem_union
      exact hmem_union
    rcases hsplit_p with hup | hvp <;> rcases hsplit_q with huq | hvq
    · exact absurd (hup.symm.trans huq) hpq_after
    · exact .inl ⟨hup, hvq⟩
    · exact .inr ⟨hvp, huq⟩
    · exact absurd (hvp.symm.trans hvq) hpq_after
  · rintro (⟨hup, hvq⟩ | ⟨hvp, huq⟩)
    · refine ⟨hk, (hup.mono hle).symm.trans (hadj.reachable.trans (hvq.mono hle)), fun hpq => ?_⟩
      rw [hsucc] at hup hvq hpq
      exact huv_not (hup.trans (hpq.trans hvq.symm))
    · refine ⟨hk, (hvp.mono hle).symm.trans (hadj.symm.reachable.trans (huq.mono hle)),
        fun hpq => ?_⟩
      rw [hsucc] at hvp huq hpq
      exact huv_not (huq.trans (hpq.symm.trans hvp.symm))

/-- **Unique separation step (`main.tex:199`)**: for ANY tree `T` and ANY ordering `L` of its
edges, every pair of distinct vertices `p ≠ q` is separated at a unique step `k < L.length`. -/
theorem existsUnique_separatesAt {T : SimpleGraph V} (hT : T.IsTree) {L : List (Sym2 V)}
    (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet) {p q : V} (hpq : p ≠ q) :
    ∃! k : Fin L.length, SeparatesAt T L k.1 p q := by
  have hanti : ∀ ⦃a b : ℕ⦄, a ≤ b →
      (forestAfter T L b).Reachable p q → (forestAfter T L a).Reachable p q :=
    fun _ _ hab h => h.mono (forestAfter_anti T L hab)
  have h0 : (forestAfter T L 0).Reachable p q := by
    rw [forestAfter_zero]
    exact hT.connected p q
  have hm : ¬ (forestAfter T L L.length).Reachable p q := by
    rw [forestAfter_length hL_mem, reachable_bot]
    exact hpq
  obtain ⟨k, hk, huniq⟩ := existsUnique_antitone_drop hanti h0 hm
  exact ⟨k, ⟨k.2, hk.1, hk.2⟩, fun j hj => huniq j ⟨hj.2.1, hj.2.2⟩⟩

/-- Equal vertices are never separated at any step. -/
theorem not_separatesAt_self (T : SimpleGraph V) (L : List (Sym2 V)) (k : ℕ) (p : V) :
    ¬ SeparatesAt T L k p p :=
  fun h => h.2.2 (Reachable.refl p)

end ForestSplitting

/-! ### Computable BFS connected-component traversal on `Fin n` -/

section ComputableBFS

/-- One BFS expansion step adding all neighbors of `S` in `F`. -/
def bfsStep {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (S : Finset (Fin n)) :
    Finset (Fin n) :=
  S ∪ Finset.univ.filter fun y => ∃ x ∈ S, F.Adj x y

/-- Computable connected component of vertex `u` in a finite graph `F` on `Fin n`. -/
def bfsComp {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (u : Fin n) :
    Finset (Fin n) :=
  (bfsStep F)^[n] {u}

private theorem mem_bfsStep_iterate_iff {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (u z : Fin n) (k : ℕ) :
    z ∈ (bfsStep F)^[k] {u} ↔ ∃ p : F.Walk u z, p.length ≤ k := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ m ih =>
    rw [Function.iterate_succ_apply', bfsStep, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hz | ⟨_, x, hx, hadj⟩)
      · obtain ⟨p, hp⟩ := (ih z).mp hz
        exact ⟨p, Nat.le_succ_of_le hp⟩
      · obtain ⟨p, hp⟩ := (ih x).mp hx
        exact ⟨p.append (Walk.cons hadj Walk.nil), by simp; omega⟩
    · rintro ⟨p, hp⟩
      rcases Nat.lt_or_eq_of_le hp with hlt | heq
      · left
        exact (ih z).mpr ⟨p, Nat.lt_succ_iff.mp hlt⟩
      · right
        cases hrev : p.reverse with
        | nil =>
          have hlen : p.length = 0 := by
            have := congrArg Walk.length hrev
            simpa using this
          omega
        | @cons _ x _ hadj q =>
          have hq_len : q.reverse.length ≤ m := by
            have h1 := congrArg Walk.length hrev
            simp only [Walk.length_reverse, Walk.length_cons] at h1
            rw [Walk.length_reverse]
            omega
          exact ⟨Finset.mem_univ z, x, (ih x).mpr ⟨q.reverse, hq_len⟩, hadj.symm⟩

/-- `bfsComp F u` computes the exact connected component `{ z | F.Reachable u z }`. -/
theorem mem_bfsComp_iff_reachable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (u z : Fin n) :
    z ∈ bfsComp F u ↔ F.Reachable u z := by
  rw [bfsComp, mem_bfsStep_iterate_iff]
  constructor
  · rintro ⟨p, _⟩
    exact ⟨p⟩
  · intro hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    have hlen : p.length ≤ n := by
      have hcard : p.support.length ≤ n := by
        have hsub : p.support.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hp.support_nodup, Fintype.card_fin] at hsub
        exact hsub
      rw [Walk.length_support] at hcard
      omega
    exact ⟨p, hlen⟩

end ComputableBFS

/-! ### Computable Algorithm 4 (Descending Edge Removal, `main.tex:195-202, 224-232`) -/

section ExecutableAlgo4

variable {n : ℕ} {W : Type*} [LinearOrder W]

/-- Sort oriented edges in descending (non-increasing) order of weight `w`. -/
def sortOrientedEdgesDesc (w : Sym2 (Fin n) → W) (es : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  es.mergeSort fun e₁ e₂ => decide (w (edgePairToSym2 e₂) ≤ w (edgePairToSym2 e₁))

/-- Sort oriented edges in ascending (non-decreasing) order of weight `w`. -/
def sortOrientedEdgesAsc (w : Sym2 (Fin n) → W) (es : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  es.mergeSort fun e₁ e₂ => decide (w (edgePairToSym2 e₁) ≤ w (edgePairToSym2 e₂))

theorem sortOrientedEdgesDesc_perm (w : Sym2 (Fin n) → W) (es : List (Fin n × Fin n)) :
    (sortOrientedEdgesDesc w es).Perm es :=
  List.mergeSort_perm es _

theorem sortOrientedEdgesAsc_perm (w : Sym2 (Fin n) → W) (es : List (Fin n × Fin n)) :
    (sortOrientedEdgesAsc w es).Perm es :=
  List.mergeSort_perm es _

theorem sortOrientedEdgesDesc_isDescending (w : Sym2 (Fin n) → W) (es : List (Fin n × Fin n)) :
    IsDescending w ((sortOrientedEdgesDesc w es).map edgePairToSym2) := by
  rw [IsDescending, List.pairwise_map]
  simpa only [sortOrientedEdgesDesc, decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun e₁ e₂ : Fin n × Fin n => decide (w (edgePairToSym2 e₂) ≤ w (edgePairToSym2 e₁)))
    (fun _ _ _ hab hbc =>
      decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b => by
      rcases le_total (w (edgePairToSym2 b)) (w (edgePairToSym2 a)) with h | h <;> simp [h])
    es

theorem sortOrientedEdgesAsc_isAscending (w : Sym2 (Fin n) → W) (es : List (Fin n × Fin n)) :
    IsAscending w ((sortOrientedEdgesAsc w es).map edgePairToSym2) := by
  rw [IsAscending, List.pairwise_map]
  simpa only [sortOrientedEdgesAsc, decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun e₁ e₂ : Fin n × Fin n => decide (w (edgePairToSym2 e₁) ≤ w (edgePairToSym2 e₂)))
    (fun _ _ _ hab hbc =>
      decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases le_total (w (edgePairToSym2 a)) (w (edgePairToSym2 b)) with h | h <;> simp [h])
    es

/-- Fill the symmetric off-diagonal block `(A × B) ∪ (B × A)` of matrix `M` with value `val`
(the two inner loops of Algorithm 4, `main.tex:198-201`). -/
def fillMatrixBlock {α : Type*} (M : Matrix (Fin n) (Fin n) α)
    (A B : Finset (Fin n)) (val : α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun p q =>
    if (p ∈ A ∧ q ∈ B) ∨ (p ∈ B ∧ q ∈ A) then val else M p q

omit [LinearOrder W] in
/-- Core loop of Algorithm 4 (Calculation and Copy, `main.tex:195-202`): remove each edge `(u, v)`
in `es` one by one from the current forest `F`, traverse the two sub-trees `tree1` and `tree2`,
and fill `M[p, q] = M[q, p] = w s(u, v)` for all `p ∈ tree1, q ∈ tree2`. -/
def algo4Loop (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (w : Sym2 (Fin n) → W) :
    List (Fin n × Fin n) → Matrix (Fin n) (Fin n) (WithBot W) →
      Matrix (Fin n) (Fin n) (WithBot W)
  | [], M => M
  | (u, v) :: rest, M =>
    let F' := F.deleteEdges {s(u, v)}
    let tree1 := bfsComp F' u
    let tree2 := bfsComp F' v
    let M' := fillMatrixBlock M tree1 tree2 (w s(u, v) : WithBot W)
    algo4Loop F' w rest M'

/-- Algorithm 4 applied to a given MST `T` and its oriented edge list `es`. -/
def algo4FromMST (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (w : Sym2 (Fin n) → W)
    (es : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) (WithBot W) :=
  algo4Loop T w (sortOrientedEdgesDesc w es) (Matrix.of fun _ _ => ⊥)

/-- Complete executable **Algorithm 4 (MMJ distance by Calculation and Copy)** (`main.tex:195-202`):
construct an MST via dense-graph Prim's algorithm, sort its `n - 1` edges in descending order,
and remove edges one by one to populate the APPD matrix. -/
def algo4 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    Matrix (Fin n) (Fin n) (WithBot W) :=
  algo4FromMST (primTree G w hn) w (primOrientedEdges G w hn)

omit [LinearOrder W] in
private theorem algo4Loop_drop_apply {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (w : Sym2 (Fin n) → W) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    ∀ (k : ℕ) (_ : k ≤ es.length)
      [DecidableRel (forestAfter T (es.map edgePairToSym2) k).Adj]
      (M : Matrix (Fin n) (Fin n) (WithBot W)) (p q : Fin n),
      (∀ (j : ℕ) (_ : k ≤ j) (hsep : SeparatesAt T (es.map edgePairToSym2) j p q),
        algo4Loop (forestAfter T (es.map edgePairToSym2) k) w (es.drop k) M p q =
          (w ((es.map edgePairToSym2)[j]'hsep.1) : WithBot W)) ∧
      ((∀ j, k ≤ j → ¬ SeparatesAt T (es.map edgePairToSym2) j p q) →
        algo4Loop (forestAfter T (es.map edgePairToSym2) k) w (es.drop k) M p q = M p q) := by
  let L := es.map edgePairToSym2
  intro k hk
  have hrem : ∃ r, es.length - k = r := ⟨es.length - k, rfl⟩
  obtain ⟨r, hr⟩ := hrem
  induction r generalizing k with
  | zero =>
    have hkeq : k = es.length := by omega
    subst hkeq
    intro _ M p q
    simp only [List.drop_length, algo4Loop]
    refine ⟨fun j hjk hsep => ?_, fun _ => trivial⟩
    have hlt : j < es.length := by simpa [L] using hsep.1
    omega
  | succ r ih =>
    have hk_lt : k < es.length := by omega
    have hL_lt : k < L.length := by simpa [L] using hk_lt
    intro _ M p q
    have hdrop : es.drop k = es[k] :: es.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [hdrop]
    rcases heq_pair : es[k] with ⟨u, v⟩
    have hLk : L[k] = s(u, v) := by
      simp [L, heq_pair]
    have hsucc : (forestAfter T L k).deleteEdges {s(u, v)} = forestAfter T L (k + 1) := by
      rw [forestAfter_succ T L hL_lt, hLk]
    dsimp only [algo4Loop]
    have hcong : ∀ {F₁ F₂ : SimpleGraph (Fin n)} [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
        (hF : F₁ = F₂) (l : List (Fin n × Fin n)) (N : Matrix (Fin n) (Fin n) (WithBot W)),
        algo4Loop F₁ w l N = algo4Loop F₂ w l N := by
      intro F₁ F₂ d₁ d₂ hF
      subst hF
      have : d₁ = d₂ := Subsingleton.elim _ _
      subst this
      intro _ _
      rfl
    let _instSucc : DecidableRel (forestAfter T L (k + 1)).Adj := by
      rw [← hsucc]
      exact inferInstance
    rw [hcong hsucc (es.drop (k + 1)) _]
    have hsep_k : SeparatesAt T L k p q ↔
        (p ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) u ∧
          q ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) v) ∨
        (p ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) v ∧
          q ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) u) := by
      rw [separatesAt_iff_splitTrees hT hL_nodup hL_mem hL_lt hLk p q]
      simp only [mem_bfsComp_iff_reachable, hsucc]
      rfl
    obtain ⟨ih_some, ih_none⟩ := ih (k + 1) (by omega) (by omega)
      (fillMatrixBlock M
        (bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) u)
        (bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) v)
        (w s(u, v) : WithBot W)) p q
    refine ⟨fun j hjk hsep => ?_, fun hnone => ?_⟩
    · rcases eq_or_lt_of_le hjk with rfl | hgt
      · have hno_later : ∀ j', k + 1 ≤ j' → ¬ SeparatesAt T L j' p q := by
          intro j' hj' hsep'
          have hne : p ≠ q := fun heq => not_separatesAt_self T L k q (heq ▸ hsep)
          obtain ⟨_, _, huniq⟩ := existsUnique_separatesAt hT hL_mem hne
          have h1 := huniq ⟨k, hL_lt⟩ hsep
          have h2 := huniq ⟨j', hsep'.1⟩ hsep'
          have : k = j' := congrArg Fin.val (h1.trans h2.symm)
          omega
        rw [ih_none hno_later, fillMatrixBlock, Matrix.of_apply]
        have hcond := hsep_k.mp hsep
        simp only [hcond, ↓reduceIte]
        exact congrArg (fun e => (w e : WithBot W)) hLk.symm
      · exact ih_some j hgt hsep
    · rw [ih_none (fun j hj => hnone j (Nat.le_of_succ_le hj)), fillMatrixBlock, Matrix.of_apply]
      have hnotk : ¬ ((p ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) u ∧
            q ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) v) ∨
          (p ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) v ∧
            q ∈ bfsComp ((forestAfter T L k).deleteEdges {s(u, v)}) u)) :=
        fun hc => hnone k le_rfl (hsep_k.mpr hc)
      simp [hnotk]

/-- **Correctness of Algorithm 4 from any MST (`main.tex:224-232`)**: given any MST `T` of
`(G, w)` and any duplicate-free oriented edge list `es` enumerating `T.edgeSet`, `algo4FromMST`
computes the exact APPD matrix `appdMatrix G hconn w`. -/
theorem algo4FromMST_correct [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G T : SimpleGraph (Fin n)} [DecidableRel T.Adj] {w : Sym2 (Fin n) → W} (hT : G.IsMST w T)
    {es : List (Fin n × Fin n)} (hnodup : (es.map edgePairToSym2).Nodup)
    (hmem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    algo4FromMST T w es = appdMatrix G (hT.1.2.connected.mono hT.1.1) w := by
  let es' := sortOrientedEdgesDesc w es
  let L := es'.map edgePairToSym2
  have hperm : es'.Perm es := sortOrientedEdgesDesc_perm w es
  have hL_perm : L.Perm (es.map edgePairToSym2) := hperm.map edgePairToSym2
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr hnodup
  have hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet := fun e => (hL_perm.mem_iff).trans (hmem e)
  have hdesc : IsDescending w L := sortOrientedEdgesDesc_isDescending w es
  ext p q
  rw [appdMatrix_apply, algo4FromMST]
  let _instZero : DecidableRel (forestAfter T L 0).Adj := by
    rw [forestAfter_zero]
    exact inferInstance
  have h0 : algo4Loop T w es' (Matrix.of fun _ _ => ⊥) =
      algo4Loop (forestAfter T L 0) w (es'.drop 0) (Matrix.of fun _ _ => ⊥) := by
    have hcong : ∀ {F₁ F₂ : SimpleGraph (Fin n)} [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
        (_ : F₁ = F₂), algo4Loop F₁ w es' (Matrix.of fun _ _ => ⊥) =
          algo4Loop F₂ w es' (Matrix.of fun _ _ => ⊥) := by
      intro F₁ F₂ d₁ d₂ hF
      subst hF
      have : d₁ = d₂ := Subsingleton.elim _ _
      subst this
      rfl
    simpa using hcong (forestAfter_zero T L).symm
  rw [h0]
  obtain ⟨hsome, hnone⟩ := algo4Loop_drop_apply hT.1.2 w hL_nodup hL_mem 0 (Nat.zero_le _)
    (Matrix.of fun _ _ => ⊥) p q
  by_cases hpq : p = q
  · subst hpq
    rw [minimaxDist_self, hnone (fun j _ => not_separatesAt_self T L j p)]
    rfl
  · obtain ⟨⟨k, hk⟩, hsep, _⟩ := existsUnique_separatesAt hT.1.2 hL_mem hpq
    rw [hsome k (Nat.zero_le k) hsep]
    have hk_es : k < es'.length := by simpa [L] using hk
    rcases heq_pair : es'[k] with ⟨u, v⟩
    have hLk : L[k] = s(u, v) := by simp [L, heq_pair]
    have hsplit := (separatesAt_iff_splitTrees hT.1.2 hL_nodup hL_mem hk hLk p q).mp hsep
    rcases hsplit with ⟨hup, hvq⟩ | ⟨hvp, huq⟩
    · exact (section5_minimaxDist_eq_removed_edge hT hL_nodup hL_mem hdesc hk hLk hup
        hvq).2.2.2.symm
    · have hcomm := minimaxDist_comm G (hT.1.2.connected.mono hT.1.1) w p q
      rw [hcomm]
      exact (section5_minimaxDist_eq_removed_edge hT hL_nodup hL_mem hdesc hk hLk huq
        hvp).2.2.2.symm

/-- **Main Correctness Theorem for Algorithm 4 (`main.tex:195-202, 224-232`)**: for any finite
connected undirected weighted graph `G` on `Fin n` (`0 < n`), `algo4 G w hn` (Prim's MST followed
by descending edge removal and subtree fill) computes the exact all-pairs minimax path distance
matrix `appdMatrix G hconn w`. -/
theorem algo4_correct [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    algo4 G w hn = appdMatrix G hconn w := by
  obtain ⟨hMST, hnodup, _, hmem⟩ := primTree_isMST hconn w hn
  rw [primEdges_eq_map] at hnodup hmem
  exact algo4FromMST_correct hMST hnodup hmem

end ExecutableAlgo4

/-! ### Widest path adaptation of Algorithm 4 (`main.tex:92, 221-222`) -/

section WidestAlgo4

/-- Core loop of widest-path Algorithm 4 (`main.tex:221-222`): remove edges of a maximum spanning
tree in ascending order of weight `w` and fill `M[p, q] = M[q, p] = w s(u, v)` in `WithTop W`. -/
def algo4WidestLoop {n : ℕ} {W : Type*} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (w : Sym2 (Fin n) → W) :
    List (Fin n × Fin n) → Matrix (Fin n) (Fin n) (WithTop W) →
      Matrix (Fin n) (Fin n) (WithTop W)
  | [], M => M
  | (u, v) :: rest, M =>
    let F' := F.deleteEdges {s(u, v)}
    let tree1 := bfsComp F' u
    let tree2 := bfsComp F' v
    let M' := fillMatrixBlock M tree1 tree2 (w s(u, v) : WithTop W)
    algo4WidestLoop F' w rest M'

private theorem algo4WidestLoop_eq_map_neg {n : ℕ} {W : Type*} [AddCommGroup W]
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (w : Sym2 (Fin n) → W)
    (es : List (Fin n × Fin n)) (M : Matrix (Fin n) (Fin n) (WithBot W)) :
    algo4WidestLoop F w es (M.map negWithBotToWithTop) =
      (algo4Loop F (-w) es M).map negWithBotToWithTop := by
  induction es generalizing F M with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [algo4WidestLoop, algo4Loop]
    have hblock : fillMatrixBlock (M.map negWithBotToWithTop)
        (bfsComp (F.deleteEdges {s(u, v)}) u)
        (bfsComp (F.deleteEdges {s(u, v)}) v)
        (w s(u, v) : WithTop W) =
      (fillMatrixBlock M
        (bfsComp (F.deleteEdges {s(u, v)}) u)
        (bfsComp (F.deleteEdges {s(u, v)}) v)
        (((-w) s(u, v) : W) : WithBot W)).map negWithBotToWithTop := by
      ext p q
      simp only [fillMatrixBlock, Matrix.map_apply, Matrix.of_apply]
      split_ifs
      · rw [negWithBotToWithTop_coe]
        simp
      · rfl
    rw [hblock]
    exact ih (F.deleteEdges {s(u, v)}) _

variable {n : ℕ} {W : Type*} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

/-- Widest-path adaptation of Algorithm 4 (`main.tex:221-222`): construct a maximum spanning tree
(via Prim on `-w`), sort its edges in ascending order of `w`, and remove edges from smallest to
largest. -/
def algo4Widest (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) : Matrix (Fin n) (Fin n) (WithTop W) :=
  algo4WidestLoop (primTree G (-w) hn) w
    (sortOrientedEdgesAsc w (primOrientedEdges G (-w) hn)) (Matrix.of fun _ _ => ⊤)

/-- **Correctness of widest-path Algorithm 4 (`main.tex:92, 221-222`)**: constructing a maximum
spanning tree and removing its edges in ascending weight order computes the exact all-pairs widest
path distance matrix `widestAppdMatrix G hconn w`. -/
theorem algo4Widest_correct {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    algo4Widest G w hn = widestAppdMatrix G hconn w := by
  have hsort : sortOrientedEdgesAsc w (primOrientedEdges G (-w) hn) =
      sortOrientedEdgesDesc (-w) (primOrientedEdges G (-w) hn) := by
    unfold sortOrientedEdgesAsc sortOrientedEdgesDesc
    congr 1
    funext e₁ e₂
    simp
  have hinit : (Matrix.of fun _ _ : Fin n => (⊤ : WithTop W)) =
      (Matrix.of fun _ _ : Fin n => (⊥ : WithBot W)).map negWithBotToWithTop := by
    ext p q
    simp [negWithBotToWithTop_bot]
  unfold algo4Widest
  rw [hsort, hinit, algo4WidestLoop_eq_map_neg]
  have halgo : algo4 G (-w) hn = appdMatrix G hconn (-w) := algo4_correct hconn (-w) hn
  change (algo4 G (-w) hn).map negWithBotToWithTop = widestAppdMatrix G hconn w
  rw [halgo]
  ext p q
  simp only [Matrix.map_apply, appdMatrix_apply, widestAppdMatrix_apply,
    widestPathDist_eq_neg_minimaxDist]

end WidestAlgo4

/-! ### Ascending edge-addition variant (`main.tex:203`) -/

section AscendingAlgo4

variable {n : ℕ} {W : Type*} [LinearOrder W]

/-- Forest built from the first `k` edges of `L`. -/
def graphBeforeAdd {V : Type*} (L : List (Sym2 V)) (k : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet { e | e ∈ L.take k }

/-- Adjacency characterization of `graphBeforeAdd L k`. -/
theorem graphBeforeAdd_adj {V : Type*} (L : List (Sym2 V)) (k : ℕ) (a b : V) :
    (graphBeforeAdd L k).Adj a b ↔ s(a, b) ∈ L.take k ∧ a ≠ b := by
  rw [graphBeforeAdd, fromEdgeSet_adj]
  rfl

@[simp]
theorem graphBeforeAdd_zero {V : Type*} (L : List (Sym2 V)) :
    graphBeforeAdd L 0 = ⊥ := by
  ext x y
  simp [graphBeforeAdd]

theorem graphBeforeAdd_mono {V : Type*} (L : List (Sym2 V)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    graphBeforeAdd L k₁ ≤ graphBeforeAdd L k₂ := by
  intro x y hxy
  rw [graphBeforeAdd, fromEdgeSet_adj] at hxy ⊢
  exact ⟨List.take_subset_take_left L h hxy.1, hxy.2⟩

theorem graphBeforeAdd_succ {V : Type*} (L : List (Sym2 V)) {k : ℕ} (hk : k < L.length)
    {u v : V} (huv : L[k] = s(u, v)) :
    graphBeforeAdd L (k + 1) = graphBeforeAdd L k ⊔ SimpleGraph.edge u v := by
  ext x y
  simp only [graphBeforeAdd, fromEdgeSet_adj, Set.mem_ofPred_eq,
    List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton, huv, sup_adj,
    edge_adj, Sym2.eq_iff]
  tauto

theorem graphBeforeAdd_length {V : Type*} {T : SimpleGraph V} {L : List (Sym2 V)}
    (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet) :
    graphBeforeAdd L L.length = T := by
  ext x y
  simp only [graphBeforeAdd, fromEdgeSet_adj, Set.mem_ofPred_eq, List.take_length, hL_mem,
    mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩

/-- Predicate stating that adding edge `L[k]` connects previously disconnected vertices `p` and
`q`. -/
@[expose] def ConnectsAt {V : Type*} (L : List (Sym2 V)) (k : ℕ) (p q : V) : Prop :=
  k < L.length ∧ ¬ (graphBeforeAdd L k).Reachable p q ∧ (graphBeforeAdd L (k + 1)).Reachable p q

/-- Adding an edge `s(u, v)` to a forest connects `p` and `q` iff they lie in the components of
`u` and `v` before the addition. -/
theorem connectsAt_iff_components {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {L : List (Sym2 V)} (hL_nodup : L.Nodup) (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet)
    {k : ℕ} (hk : k < L.length) {u v : V} (huv : L[k] = s(u, v)) (p q : V) :
    ConnectsAt L k p q ↔
      ((graphBeforeAdd L k).Reachable u p ∧ (graphBeforeAdd L k).Reachable v q) ∨
      ((graphBeforeAdd L k).Reachable v p ∧ (graphBeforeAdd L k).Reachable u q) := by
  classical
  have hle_T : graphBeforeAdd L (k + 1) ≤ T := by
    intro x y hxy
    rw [graphBeforeAdd, fromEdgeSet_adj] at hxy
    exact T.mem_edgeSet.mp ((hL_mem s(x, y)).mp (List.mem_of_mem_take hxy.1))
  have hacyc : (graphBeforeAdd L (k + 1)).IsAcyclic := hT.isAcyclic.anti hle_T
  have hsucc : graphBeforeAdd L (k + 1) = graphBeforeAdd L k ⊔ SimpleGraph.edge u v :=
    graphBeforeAdd_succ L hk huv
  have huv_ne : u ≠ v := by
    have hmemT : s(u, v) ∈ T.edgeSet := (hL_mem s(u, v)).mp (huv ▸ List.getElem_mem hk)
    exact (T.mem_edgeSet.mp hmemT).ne
  have hadj_succ : (graphBeforeAdd L (k + 1)).Adj u v := by
    rw [hsucc, sup_adj, edge_adj]
    exact .inr ⟨.inl ⟨rfl, rfl⟩, huv_ne⟩
  have hnot_before : s(u, v) ∉ L.take k := by
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    have hik : i < k := by have := List.length_take_le k L; omega
    have hiL : i < L.length := lt_trans hik hk
    rw [List.getElem_take, ← huv] at heq
    exact (Nat.ne_of_lt hik) ((List.Nodup.getElem_inj_iff hL_nodup (i := i) (j := k)).mp heq)
  have hdel_eq : (graphBeforeAdd L (k + 1)).deleteEdges {s(u, v)} = graphBeforeAdd L k := by
    ext x y
    simp only [deleteEdges_adj, hsucc, sup_adj, edge_adj, Sym2.eq_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | ⟨heq, _⟩, hne⟩
      · exact h
      · exact absurd heq hne
    · intro hxy
      refine ⟨.inl hxy, fun heq => ?_⟩
      rw [graphBeforeAdd, fromEdgeSet_adj] at hxy
      have : s(x, y) = s(u, v) := Sym2.eq_iff.mpr heq
      exact hnot_before (this ▸ hxy.1)
  obtain ⟨huv_not, _, _, _, hunion, _, _⟩ := forest_deleteEdge_split hacyc hadj_succ
  rw [hdel_eq] at huv_not hunion
  constructor
  · rintro ⟨_, hnot_pq, hreach_pq⟩
    have hsplit_p : (graphBeforeAdd L k).Reachable u p ∨ (graphBeforeAdd L k).Reachable v p := by
      have hp_mem : p ∈ { z | (graphBeforeAdd L (k + 1)).Reachable u z } := by
        obtain ⟨γ, _⟩ := hreach_pq.exists_isPath
        have hmem_e : s(u, v) ∈ γ.edges := by
          by_contra hnot
          have hγ_sub : ∀ e ∈ γ.edges, e ∈ (graphBeforeAdd L k).edgeSet := by
            intro e he
            rw [← hdel_eq, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨γ.edges_subset_edgeSet he, fun h => hnot (h ▸ he)⟩
          exact hnot_pq ⟨γ.transfer (graphBeforeAdd L k) hγ_sub⟩
        exact ⟨(γ.takeUntil u (γ.fst_mem_support_of_mem_edges hmem_e)).reverse⟩
      rw [← hunion] at hp_mem
      exact hp_mem
    have hsplit_q : (graphBeforeAdd L k).Reachable u q ∨ (graphBeforeAdd L k).Reachable v q := by
      have hq_mem : q ∈ { z | (graphBeforeAdd L (k + 1)).Reachable u z } := by
        rcases hsplit_p with hup | hvp
        · exact (hup.mono (graphBeforeAdd_mono L (Nat.le_succ k))).trans hreach_pq
        · exact hadj_succ.reachable.trans
            ((hvp.mono (graphBeforeAdd_mono L (Nat.le_succ k))).trans hreach_pq)
      rw [← hunion] at hq_mem
      exact hq_mem
    rcases hsplit_p with hup | hvp <;> rcases hsplit_q with huq | hvq
    · exact absurd (hup.symm.trans huq) hnot_pq
    · exact .inl ⟨hup, hvq⟩
    · exact .inr ⟨hvp, huq⟩
    · exact absurd (hvp.symm.trans hvq) hnot_pq
  · rintro (⟨hup, hvq⟩ | ⟨hvp, huq⟩)
    · refine ⟨hk, fun hpq => huv_not (hup.trans (hpq.trans hvq.symm)), ?_⟩
      exact (hup.mono (graphBeforeAdd_mono L (Nat.le_succ k))).symm.trans
        (hadj_succ.reachable.trans (hvq.mono (graphBeforeAdd_mono L (Nat.le_succ k))))
    · refine ⟨hk, fun hpq => huv_not (huq.trans (hpq.symm.trans hvp.symm)), ?_⟩
      exact (hvp.mono (graphBeforeAdd_mono L (Nat.le_succ k))).symm.trans
        (hadj_succ.symm.reachable.trans (huq.mono (graphBeforeAdd_mono L (Nat.le_succ k))))

/-- Every pair of distinct vertices becomes connected at a unique step in the ascending
edge-addition process (`main.tex:203`). -/
theorem existsUnique_connectsAt {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {L : List (Sym2 V)} (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet) {p q : V} (hpq : p ≠ q) :
    ∃! k : Fin L.length, ConnectsAt L k.1 p q := by
  have hanti : ∀ ⦃a b : ℕ⦄, a ≤ b →
      ¬ (graphBeforeAdd L b).Reachable p q → ¬ (graphBeforeAdd L a).Reachable p q :=
    fun _ _ hab hnb ha => hnb (ha.mono (graphBeforeAdd_mono L hab))
  have h0 : ¬ (graphBeforeAdd L 0).Reachable p q := by
    rw [graphBeforeAdd_zero, reachable_bot]
    exact hpq
  have hm : ¬ ¬ (graphBeforeAdd L L.length).Reachable p q := by
    rw [not_not, graphBeforeAdd_length hL_mem]
    exact hT.connected p q
  obtain ⟨k, hk, huniq⟩ := existsUnique_antitone_drop hanti h0 hm
  exact ⟨k, ⟨k.2, hk.1, not_not.mp hk.2⟩, fun j hj => huniq j ⟨hj.2.1, not_not.mpr hj.2.2⟩⟩

/-- When `L` is sorted in ascending order and adding `L[k]` connects `p` and `q`, the minimax
path distance between `p` and `q` equals `w L[k]` (`main.tex:203`). -/
theorem ascending_minimaxDist_eq_added_edge {V : Type*} [Finite V]
    [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G T : SimpleGraph V} {w : Sym2 V → W} (hT : G.IsMST w T)
    {L : List (Sym2 V)} (hL_mem : ∀ e, e ∈ L ↔ e ∈ T.edgeSet)
    (hasc : IsAscending w L) {k : ℕ} {p q : V} (hconn : ConnectsAt L k p q) :
    minimaxDist G (hT.1.2.connected.mono hT.1.1) w p q = (w (L[k]'hconn.1) : WithBot W) := by
  have hle_T : graphBeforeAdd L (k + 1) ≤ T := by
    intro x y hxy
    rw [graphBeforeAdd, fromEdgeSet_adj] at hxy
    exact T.mem_edgeSet.mp ((hL_mem s(x, y)).mp (List.mem_of_mem_take hxy.1))
  obtain ⟨γ, hγ⟩ := hconn.2.2.exists_isPath
  have hγ_eq : γ.mapLe hle_T = treePath hT.1.2 p q := eq_treePath hT.1.2 (hγ.mapLe hle_T)
  have hmax_le : walkMaxWeight w (treePath hT.1.2 p q) ≤ (w (L[k]'hconn.1) : WithBot W) := by
    rw [walkMaxWeight_le_iff]
    intro e he
    rw [← hγ_eq, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq]
      at he
    have he_set := γ.edges_subset_edgeSet he
    rw [graphBeforeAdd, edgeSet_fromEdgeSet] at he_set
    have he_take : e ∈ L.take (k + 1) := he_set.1
    rw [List.mem_iff_getElem] at he_take
    obtain ⟨j, hj, rfl⟩ := he_take
    have hjk : j ≤ k := by have := List.length_take_le (k + 1) L; omega
    have hjL : j < L.length := lt_of_le_of_lt hjk hconn.1
    rw [List.getElem_take]
    apply WithBot.coe_le_coe.mpr
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hasc) j k hjL hconn.1 hlt
  have he_on_path : L[k]'hconn.1 ∈ (treePath hT.1.2 p q).edges := by
    by_contra hnot
    have hsub : ∀ e ∈ (treePath hT.1.2 p q).edges, e ∈ (graphBeforeAdd L k).edgeSet := by
      intro e he
      have he_γ : e ∈ γ.edges := by
        rwa [← hγ_eq, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun,
          id_eq] at he
      have he_set := γ.edges_subset_edgeSet he_γ
      rw [graphBeforeAdd, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
        List.take_succ_eq_append_getElem hconn.1, List.mem_append, List.mem_singleton] at he_set
      rw [graphBeforeAdd, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨he_set.1.resolve_right (fun heq => hnot (heq ▸ he)), he_set.2⟩
    exact hconn.2.1 ⟨(treePath hT.1.2 p q).transfer (graphBeforeAdd L k) hsub⟩
  rw [← walkMaxWeight_treePath_eq_minimaxDist hT p q]
  exact le_antisymm hmax_le (le_walkMaxWeight_of_mem_edges he_on_path)

omit [LinearOrder W] in
/-- Core loop of the ascending edge-addition variant (`main.tex:203`): starting from the empty
graph, add MST edges in ascending order and fill the cross-component block `C₁ × C₂`. -/
def algo4AscLoop (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (w : Sym2 (Fin n) → W) :
    List (Fin n × Fin n) → Matrix (Fin n) (Fin n) (WithBot W) →
      Matrix (Fin n) (Fin n) (WithBot W)
  | [], M => M
  | (u, v) :: rest, M =>
    let C₁ := bfsComp H u
    let C₂ := bfsComp H v
    let M' := fillMatrixBlock M C₁ C₂ (w s(u, v) : WithBot W)
    let H' := H ⊔ SimpleGraph.edge u v
    algo4AscLoop H' w rest M'

/-- Executable ascending edge-addition variant of Algorithm 4 (`main.tex:203`). -/
def algo4Ascending (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → W)
    (hn : 0 < n) : Matrix (Fin n) (Fin n) (WithBot W) :=
  let es := sortOrientedEdgesAsc w (primOrientedEdges G w hn)
  algo4AscLoop ⊥ w es (Matrix.of fun _ _ => ⊥)

omit [LinearOrder W] in
private theorem algo4AscLoop_drop_apply {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (w : Sym2 (Fin n) → W) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    ∀ (k : ℕ) (_ : k ≤ es.length)
      [DecidableRel (graphBeforeAdd (es.map edgePairToSym2) k).Adj]
      (M : Matrix (Fin n) (Fin n) (WithBot W)) (p q : Fin n),
      (∀ (j : ℕ) (_ : k ≤ j) (hconn : ConnectsAt (es.map edgePairToSym2) j p q),
        algo4AscLoop (graphBeforeAdd (es.map edgePairToSym2) k) w (es.drop k) M p q =
          (w ((es.map edgePairToSym2)[j]'hconn.1) : WithBot W)) ∧
      ((∀ j, k ≤ j → ¬ ConnectsAt (es.map edgePairToSym2) j p q) →
        algo4AscLoop (graphBeforeAdd (es.map edgePairToSym2) k) w (es.drop k) M p q = M p q) := by
  let L := es.map edgePairToSym2
  intro k hk
  have hrem : ∃ r, es.length - k = r := ⟨es.length - k, rfl⟩
  obtain ⟨r, hr⟩ := hrem
  induction r generalizing k with
  | zero =>
    have hkeq : k = es.length := by omega
    subst hkeq
    intro _ M p q
    simp only [List.drop_length, algo4AscLoop]
    refine ⟨fun j hjk hconn => ?_, fun _ => trivial⟩
    have hlt : j < es.length := by simpa [L] using hconn.1
    omega
  | succ r ih =>
    have hk_lt : k < es.length := by omega
    have hL_lt : k < L.length := by simpa [L] using hk_lt
    intro _ M p q
    have hdrop : es.drop k = es[k] :: es.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [hdrop]
    rcases heq_pair : es[k] with ⟨u, v⟩
    have hLk : L[k] = s(u, v) := by simp [L, heq_pair]
    have hsucc : graphBeforeAdd L k ⊔ SimpleGraph.edge u v = graphBeforeAdd L (k + 1) :=
      (graphBeforeAdd_succ L hL_lt hLk).symm
    dsimp only [algo4AscLoop]
    have hcong : ∀ {H₁ H₂ : SimpleGraph (Fin n)} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
        (hH : H₁ = H₂) (l : List (Fin n × Fin n)) (N : Matrix (Fin n) (Fin n) (WithBot W)),
        algo4AscLoop H₁ w l N = algo4AscLoop H₂ w l N := by
      intro H₁ H₂ d₁ d₂ hH
      subst hH
      have : d₁ = d₂ := Subsingleton.elim _ _
      subst this
      intro _ _
      rfl
    let _instSucc : DecidableRel (graphBeforeAdd L (k + 1)).Adj := by
      rw [← hsucc]
      exact inferInstance
    rw [hcong hsucc (es.drop (k + 1)) _]
    have hconn_k : ConnectsAt L k p q ↔
        (p ∈ bfsComp (graphBeforeAdd L k) u ∧ q ∈ bfsComp (graphBeforeAdd L k) v) ∨
        (p ∈ bfsComp (graphBeforeAdd L k) v ∧ q ∈ bfsComp (graphBeforeAdd L k) u) := by
      rw [connectsAt_iff_components hT hL_nodup hL_mem hL_lt hLk p q]
      simp only [mem_bfsComp_iff_reachable]
      rfl
    obtain ⟨ih_some, ih_none⟩ := ih (k + 1) (by omega) (by omega)
      (fillMatrixBlock M (bfsComp (graphBeforeAdd L k) u) (bfsComp (graphBeforeAdd L k) v)
        (w s(u, v) : WithBot W)) p q
    refine ⟨fun j hjk hconn => ?_, fun hnone => ?_⟩
    · rcases eq_or_lt_of_le hjk with rfl | hgt
      · have hno_later : ∀ j', k + 1 ≤ j' → ¬ ConnectsAt L j' p q := by
          intro j' hj' hconn'
          have hne : p ≠ q := fun heq => hconn.2.1 (heq ▸ Reachable.refl p)
          obtain ⟨_, _, huniq⟩ := existsUnique_connectsAt hT hL_mem hne
          have h1 := huniq ⟨k, hL_lt⟩ hconn
          have h2 := huniq ⟨j', hconn'.1⟩ hconn'
          have : k = j' := congrArg Fin.val (h1.trans h2.symm)
          omega
        rw [ih_none hno_later, fillMatrixBlock, Matrix.of_apply]
        have hcond := hconn_k.mp hconn
        simp only [hcond, ↓reduceIte]
        exact congrArg (fun e => (w e : WithBot W)) hLk.symm
      · exact ih_some j hgt hconn
    · rw [ih_none (fun j hj => hnone j (Nat.le_of_succ_le hj)), fillMatrixBlock, Matrix.of_apply]
      have hnotk : ¬ ((p ∈ bfsComp (graphBeforeAdd L k) u ∧ q ∈ bfsComp (graphBeforeAdd L k) v) ∨
          (p ∈ bfsComp (graphBeforeAdd L k) v ∧ q ∈ bfsComp (graphBeforeAdd L k) u)) :=
        fun hc => hnone k le_rfl (hconn_k.mpr hc)
      simp [hnotk]

/-- **Correctness of the ascending edge-addition variant (`main.tex:203`)**: sorting the MST
edges in ascending order and adding them one by one to an empty graph computes the exact APPD
matrix `appdMatrix G hconn w`. -/
theorem algo4Ascending_correct [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    algo4Ascending G w hn = appdMatrix G hconn w := by
  obtain ⟨hMST, hnodup, _, hmem⟩ := primTree_isMST hconn w hn
  rw [primEdges_eq_map] at hnodup hmem
  let es' := sortOrientedEdgesAsc w (primOrientedEdges G w hn)
  let L := es'.map edgePairToSym2
  have hperm : es'.Perm (primOrientedEdges G w hn) := sortOrientedEdgesAsc_perm w _
  have hL_perm : L.Perm ((primOrientedEdges G w hn).map edgePairToSym2) :=
    hperm.map edgePairToSym2
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr hnodup
  have hL_mem : ∀ e, e ∈ L ↔ e ∈ (primTree G w hn).edgeSet :=
    fun e => (hL_perm.mem_iff).trans (hmem e)
  have hasc : IsAscending w L := sortOrientedEdgesAsc_isAscending w _
  ext p q
  rw [appdMatrix_apply, algo4Ascending]
  let _instZero : DecidableRel (graphBeforeAdd L 0).Adj := by
    rw [graphBeforeAdd_zero]
    exact inferInstance
  have h0 : algo4AscLoop ⊥ w es' (Matrix.of fun _ _ => ⊥) =
      algo4AscLoop (graphBeforeAdd L 0) w (es'.drop 0) (Matrix.of fun _ _ => ⊥) := by
    have hcong : ∀ {H₁ H₂ : SimpleGraph (Fin n)} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
        (_ : H₁ = H₂), algo4AscLoop H₁ w es' (Matrix.of fun _ _ => ⊥) =
          algo4AscLoop H₂ w es' (Matrix.of fun _ _ => ⊥) := by
      intro H₁ H₂ d₁ d₂ hH
      subst hH
      have : d₁ = d₂ := Subsingleton.elim _ _
      subst this
      rfl
    simpa using hcong (graphBeforeAdd_zero L).symm
  rw [h0]
  obtain ⟨hsome, hnone⟩ := algo4AscLoop_drop_apply hMST.1.2 w hL_nodup hL_mem 0 (Nat.zero_le _)
    (Matrix.of fun _ _ => ⊥) p q
  by_cases hpq : p = q
  · subst hpq
    rw [minimaxDist_self, hnone (fun j _ hc => hc.2.1 (Reachable.refl p))]
    rfl
  · obtain ⟨⟨k, hk⟩, hcon, _⟩ := existsUnique_connectsAt hMST.1.2 hL_mem hpq
    rw [hsome k (Nat.zero_le k) hcon]
    exact (ascending_minimaxDist_eq_added_edge hMST hL_mem hasc hcon).symm

/-- The ascending edge-addition variant and the descending Algorithm 4 produce the exact same
APPD matrix (`main.tex:203`). -/
theorem algo4Ascending_eq_algo4 [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (w : Sym2 (Fin n) → W) (hn : 0 < n) :
    algo4Ascending G w hn = algo4 G w hn := by
  rw [algo4Ascending_correct hconn w hn, algo4_correct hconn w hn]

end AscendingAlgo4

/-! ### Parallel variant: Algorithm 13 (`main.tex:239-242`) -/

section ParallelAlgo13

variable {n : ℕ} {W : Type*} [LinearOrder W]

/-- Decidable adjacency on `forestAfter T L k` when `T.Adj` is decidable. -/
local instance instDecidableRelForestAfter (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (L : List (Sym2 (Fin n))) (k : ℕ) : DecidableRel (forestAfter T L k).Adj := fun a b =>
  decidable_of_iff (T.Adj a b ∧ s(a, b) ∉ L.take k) (by
    rw [forestAfter, deleteEdges_adj]
    rfl)

/-- `tree1` computed independently by processor `k` of parallel Algorithm 13 by deleting the
`k + 1` largest edges from a copy of the MST (`main.tex:239-242`). -/
def algo13Tree1 (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (es : List (Fin n × Fin n))
    (k : Fin es.length) : Finset (Fin n) :=
  bfsComp (forestAfter T (es.map edgePairToSym2) (k.1 + 1)) es[k].1

/-- `tree2` computed independently by processor `k` of parallel Algorithm 13
(`main.tex:239-242`). -/
def algo13Tree2 (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (es : List (Fin n × Fin n))
    (k : Fin es.length) : Finset (Fin n) :=
  bfsComp (forestAfter T (es.map edgePairToSym2) (k.1 + 1)) es[k].2

/-- The set of matrix cells `(p, q)` written by processor `k` of Algorithm 13
(`main.tex:239-242`). -/
def algo13Cells (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (es : List (Fin n × Fin n))
    (k : Fin es.length) : Finset (Fin n × Fin n) :=
  (algo13Tree1 T es k ×ˢ algo13Tree2 T es k) ∪ (algo13Tree2 T es k ×ˢ algo13Tree1 T es k)

/-- Membership in `algo13Tree1 T es k` is reachability from `es[k].1` in `forestAfter`. -/
theorem mem_algo13Tree1_iff {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {es : List (Fin n × Fin n)} (k : Fin es.length) (z : Fin n) :
    z ∈ algo13Tree1 T es k ↔
      (forestAfter T (es.map edgePairToSym2) (k.1 + 1)).Reachable es[k].1 z :=
  mem_bfsComp_iff_reachable _ _ _

/-- Membership in `algo13Tree2 T es k` is reachability from `es[k].2` in `forestAfter`. -/
theorem mem_algo13Tree2_iff {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {es : List (Fin n × Fin n)} (k : Fin es.length) (z : Fin n) :
    z ∈ algo13Tree2 T es k ↔
      (forestAfter T (es.map edgePairToSym2) (k.1 + 1)).Reachable es[k].2 z :=
  mem_bfsComp_iff_reachable _ _ _

/-- `algo13Cells T es k` is the symmetric product union of `algo13Tree1` and `algo13Tree2`. -/
theorem algo13Cells_eq_union (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (es : List (Fin n × Fin n)) (k : Fin es.length) :
    algo13Cells T es k =
      (algo13Tree1 T es k ×ˢ algo13Tree2 T es k) ∪ (algo13Tree2 T es k ×ˢ algo13Tree1 T es k) := by
  rfl

/-- Membership in `algo13Cells T es k` is equivalent to `SeparatesAt` at step `k`. -/
theorem mem_algo13Cells_iff_separatesAt {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {es : List (Fin n × Fin n)}
    (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet)
    (k : Fin es.length) (p q : Fin n) :
    (p, q) ∈ algo13Cells T es k ↔ SeparatesAt T (es.map edgePairToSym2) k.1 p q := by
  have hk_L : k.1 < (es.map edgePairToSym2).length := by simp
  have hLk : (es.map edgePairToSym2)[k.1]'hk_L = s(es[k].1, es[k].2) := by
    simp [edgePairToSym2_eq]
  rw [separatesAt_iff_splitTrees hT hL_nodup hL_mem hk_L hLk p q]
  simp only [algo13Cells, algo13Tree1, algo13Tree2, Finset.mem_union, Finset.mem_product,
    mem_bfsComp_iff_reachable]

/-- **Race-freedom of parallel Algorithm 13 (`main.tex:239-242`)**: distinct processors `k₁ ≠ k₂`
write to pairwise disjoint sets of matrix cells. -/
theorem algo13Cells_disjoint {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsTree)
    {es : List (Fin n × Fin n)} (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet)
    {k₁ k₂ : Fin es.length} (hne : k₁ ≠ k₂) :
    Disjoint (algo13Cells T es k₁) (algo13Cells T es k₂) := by
  rw [Finset.disjoint_left]
  intro ⟨p, q⟩ h1 h2
  have hs1 := (mem_algo13Cells_iff_separatesAt hT hL_nodup hL_mem k₁ p q).mp h1
  have hs2 := (mem_algo13Cells_iff_separatesAt hT hL_nodup hL_mem k₂ p q).mp h2
  have hpq : p ≠ q := fun heq => not_separatesAt_self T _ k₁.1 q (heq ▸ hs1)
  obtain ⟨_, _, huniq⟩ := existsUnique_separatesAt hT hL_mem hpq
  have h1' := huniq ⟨k₁.1, by simp⟩ hs1
  have h2' := huniq ⟨k₂.1, by simp⟩ hs2
  exact hne (Fin.ext (by simpa using congrArg Fin.val (h1'.trans h2'.symm)))

/-- **Exact off-diagonal partition of Algorithm 13 (`main.tex:199, 239-242`)**: the union of all
processor cell write-sets equals the entire off-diagonal set `{(p, q) | p ≠ q}`. -/
theorem algo13Cells_biUnion_eq_offDiag {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {es : List (Fin n × Fin n)} (hL_nodup : (es.map edgePairToSym2).Nodup)
    (hL_mem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet) :
    Finset.univ.biUnion (algo13Cells T es) = Finset.offDiag (Finset.univ : Finset (Fin n)) := by
  ext ⟨p, q⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_offDiag]
  constructor
  · rintro ⟨k, hk⟩
    have hs := (mem_algo13Cells_iff_separatesAt hT hL_nodup hL_mem k p q).mp hk
    exact fun heq => not_separatesAt_self T _ k.1 q (heq ▸ hs)
  · intro hpq
    obtain ⟨⟨k, hk⟩, hsep, _⟩ := existsUnique_separatesAt hT hL_mem hpq
    have hk' : k < es.length := by simpa using hk
    exact ⟨⟨k, hk'⟩, (mem_algo13Cells_iff_separatesAt hT hL_nodup hL_mem ⟨k, hk'⟩ p q).mpr hsep⟩

omit [LinearOrder W] in
/-- Apply the independent processor writes of Algorithm 13 in an arbitrary schedule `order`. -/
def algo13ApplyOrder (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (w : Sym2 (Fin n) → W)
    (es : List (Fin n × Fin n)) (order : List (Fin es.length)) :
    Matrix (Fin n) (Fin n) (WithBot W) :=
  order.foldl
    (fun M k => fillMatrixBlock M (algo13Tree1 T es k) (algo13Tree2 T es k)
      (w (edgePairToSym2 es[k]) : WithBot W))
    (Matrix.of fun _ _ => ⊥)

omit [LinearOrder W] in
private theorem algo13ApplyOrder_foldl_apply (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (w : Sym2 (Fin n) → W) (es : List (Fin n × Fin n))
    (order : List (Fin es.length)) (M : Matrix (Fin n) (Fin n) (WithBot W)) (p q : Fin n) :
    (∀ k ∈ order, (p, q) ∈ algo13Cells T es k →
      (∀ k' ∈ order, (p, q) ∈ algo13Cells T es k' → k' = k) →
      order.foldl
        (fun N j => fillMatrixBlock N (algo13Tree1 T es j) (algo13Tree2 T es j)
          (w (edgePairToSym2 es[j]) : WithBot W))
        M p q = (w (edgePairToSym2 es[k]) : WithBot W)) ∧
    ((∀ k ∈ order, (p, q) ∉ algo13Cells T es k) →
      order.foldl
        (fun N j => fillMatrixBlock N (algo13Tree1 T es j) (algo13Tree2 T es j)
          (w (edgePairToSym2 es[j]) : WithBot W))
        M p q = M p q) := by
  induction order generalizing M with
  | nil =>
    exact ⟨(fun _ hk => by cases hk), fun _ => rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    let M₁ := fillMatrixBlock M (algo13Tree1 T es a) (algo13Tree2 T es a)
      (w (edgePairToSym2 es[a]) : WithBot W)
    obtain ⟨ih_some, ih_none⟩ := ih M₁
    have ha_cell : (p, q) ∈ algo13Cells T es a ↔
        (p ∈ algo13Tree1 T es a ∧ q ∈ algo13Tree2 T es a) ∨
        (p ∈ algo13Tree2 T es a ∧ q ∈ algo13Tree1 T es a) := by
      simp [algo13Cells]
    refine ⟨fun k hk hmem huniq => ?_, fun hnone => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk_rest
      · by_cases ha_rest : k ∈ rest
        · exact ih_some k ha_rest hmem
            (fun k' hk' hm' => huniq k' (List.mem_cons_of_mem _ hk') hm')
        · rw [ih_none (fun k' hk' hm' => ha_rest (huniq k' (List.mem_cons_of_mem _ hk') hm' ▸ hk'))]
          simp [M₁, fillMatrixBlock, ha_cell.mp hmem]
      · exact ih_some k hk_rest hmem (fun k' hk' hm' => huniq k' (List.mem_cons_of_mem _ hk') hm')
    · rw [ih_none (fun k hk => hnone k (List.mem_cons_of_mem _ hk))]
      have hna : ¬ ((p ∈ algo13Tree1 T es a ∧ q ∈ algo13Tree2 T es a) ∨
          (p ∈ algo13Tree2 T es a ∧ q ∈ algo13Tree1 T es a)) :=
        fun hc => hnone a List.mem_cons_self (ha_cell.mpr hc)
      simp [M₁, fillMatrixBlock, hna]

/-- **Correctness of parallel Algorithm 13 under arbitrary schedules (`main.tex:239-242`)**:
for any MST `T` with descending-sorted edges `es`, applying all `n - 1` parallel processor writes
in any permutation `order` of `List.finRange es.length` yields the exact APPD matrix
`appdMatrix G hconn w` (matching sequential Algorithm 4). -/
theorem algo13ApplyOrder_correct [AddCancelCommMonoid W] [IsOrderedCancelAddMonoid W]
    {G T : SimpleGraph (Fin n)} [DecidableRel T.Adj] {w : Sym2 (Fin n) → W} (hT : G.IsMST w T)
    {es : List (Fin n × Fin n)} (hnodup : (es.map edgePairToSym2).Nodup)
    (hmem : ∀ e, e ∈ es.map edgePairToSym2 ↔ e ∈ T.edgeSet)
    (hdesc : IsDescending w (es.map edgePairToSym2))
    {order : List (Fin es.length)} (hperm : order.Perm (List.finRange es.length)) :
    algo13ApplyOrder T w es order = appdMatrix G (hT.1.2.connected.mono hT.1.1) w := by
  ext p q
  rw [appdMatrix_apply, algo13ApplyOrder]
  obtain ⟨hsome, hnone⟩ := algo13ApplyOrder_foldl_apply T w es order (Matrix.of fun _ _ => ⊥) p q
  by_cases hpq : p = q
  · subst hpq
    rw [minimaxDist_self, hnone]
    · rfl
    · intro k _ hcell
      have hs := (mem_algo13Cells_iff_separatesAt hT.1.2 hnodup hmem k p p).mp hcell
      exact not_separatesAt_self T _ k.1 p hs
  · obtain ⟨⟨k, hk⟩, hsep, _⟩ := existsUnique_separatesAt hT.1.2 hmem hpq
    have hk' : k < es.length := by simpa using hk
    let kf : Fin es.length := ⟨k, hk'⟩
    have hkf_mem : kf ∈ order := hperm.mem_iff.mpr (List.mem_finRange kf)
    have hcell : (p, q) ∈ algo13Cells T es kf :=
      (mem_algo13Cells_iff_separatesAt hT.1.2 hnodup hmem kf p q).mpr hsep
    have huniq : ∀ k' ∈ order, (p, q) ∈ algo13Cells T es k' → k' = kf := by
      intro k' _ hc'
      by_contra hne
      exact Finset.disjoint_left.mp (algo13Cells_disjoint hT.1.2 hnodup hmem hne) hc' hcell
    rw [hsome kf hkf_mem hcell huniq]
    rcases heq_pair : es[k] with ⟨u, v⟩
    have hLk : (es.map edgePairToSym2)[k]'hk = s(u, v) := by simp [heq_pair]
    have hsplit := (separatesAt_iff_splitTrees hT.1.2 hnodup hmem hk hLk p q).mp hsep
    have hkf_val : edgePairToSym2 (u, v) = (es.map edgePairToSym2)[k]'hk := by
      rw [hLk, edgePairToSym2_mk]
    rw [hkf_val]
    rcases hsplit with ⟨hup, hvq⟩ | ⟨hvp, huq⟩
    · exact (section5_minimaxDist_eq_removed_edge hT hnodup hmem hdesc hk hLk hup hvq).2.2.2.symm
    · rw [minimaxDist_comm]
      exact (section5_minimaxDist_eq_removed_edge hT hnodup hmem hdesc hk hLk huq hvp).2.2.2.symm

end ParallelAlgo13

end Papers.arxiv_2407_07058
