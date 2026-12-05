module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08440.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Tree Subgraph Hulls, Degree-2 Suppression, and Phylogenetic Restrictions

This module establishes the structural tree lemmas underlying Sections 2–5 of `arXiv:2409.08440`:

* Sector and unique-path decomposition (`isTree_mem_uniquePath_of_disjoint_sectors`,
  `BinaryPhyloTree.exists_leaf_in_sector`), induced-subgraph, vertex, and edge characterizations
  of `T.subtree Y`, and `T.subtree Set.univ = ⊤`.
* Degree-`2` suppression on finite trees: unique maximal degree-`2` chains
  (`existsUnique_degTwo_chain`), tree preservation (`isTree_suppressDegTwo`), exact degree
  preservation (`ncard_neighborSet_suppressDegTwo`), and exact support preservation of unique
  paths (`mem_support_uniquePath_suppressDegTwo_iff`).
* Construction of the restricted binary phylogenetic tree `T.restrictPhylo Y hY` for any
  `Y ⊆ X` with `2 ≤ Y.ncard`, and the identification `T₁.RestrictIso T₂ Set.univ ↔ T₁.IsIso T₂`.
-/

public section

namespace Papers.arxiv_2409_08440

open SimpleGraph

universe u

/-! ### 1. General Tree Sector and Path Helpers -/

section GeneralTree

variable {V : Type*} {G : SimpleGraph V}

/-- If `z ≠ v` lies on the unique path from `v` to `x` and `x ∈ sector v u` for a neighbor `u`
of `v`, then `z ∈ sector v u`. -/
theorem isTree_mem_sector_of_mem_uniquePath (hG : G.IsTree) {v u x z : V} (hvu : G.Adj v u)
    (hx : x ∈ hG.sector v u) (hz : z ∈ (hG.uniquePath v x).support) (hzv : z ≠ v) :
    z ∈ hG.sector v u := by
  have happ := hG.uniquePath_append_of_mem_support hx
  rw [← happ, Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · have hstep : hG.uniquePath v u = Walk.cons hvu Walk.nil :=
      (hG.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvu.ne]))).symm
    rw [hstep] at hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hzv' | hzu'
    · exact (hzv hzv').elim
    · rw [hzu']; exact hG.self_mem_sector v u
  · have h1d := hG.dist_add_dist_eq_of_mem_uniquePath_support hz
    have h2d := hG.isAncestor_iff_dist_add_dist_eq.mp hx
    have hzm : z ∈ (hG.uniquePath v x).support := by
      rw [← happ, Walk.mem_support_append_iff]
      exact Or.inr hz
    have h3d := hG.dist_add_dist_eq_of_mem_uniquePath_support hzm
    exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

/-- If `u₁, u₂` are distinct neighbors of `v` in a tree `G` and `x₁ ∈ sector v u₁`,
`x₂ ∈ sector v u₂`, then the concatenation of `uniquePath x₁ v` and `uniquePath v x₂` is
`uniquePath x₁ x₂`; in particular `v` lies on `uniquePath x₁ x₂` and the two halves meet only
at `v`. -/
theorem isTree_uniquePath_append_of_disjoint_sectors (hG : G.IsTree) {v u₁ u₂ x₁ x₂ : V}
    (ha1 : G.Adj v u₁) (ha2 : G.Adj v u₂) (h12 : u₁ ≠ u₂)
    (hx₁ : x₁ ∈ hG.sector v u₁) (hx₂ : x₂ ∈ hG.sector v u₂) :
    (hG.uniquePath x₁ v).append (hG.uniquePath v x₂) = hG.uniquePath x₁ x₂ := by
  have hc1 : hG.IsChild v v u₁ := ⟨ha1, hG.isAncestor_root v u₁⟩
  have hc2 : hG.IsChild v v u₂ := ⟨ha2, hG.isAncestor_root v u₂⟩
  have hdisj := hG.disjoint_sector_of_isChild_ne hc1 hc2 h12
  apply hG.uniquePath_eq_of_isPath
  rw [Walk.isPath_def, Walk.support_append]
  have hp1 := (hG.uniquePath_isPath x₁ v).support_nodup
  have hp2 := (hG.uniquePath_isPath v x₂).support_nodup
  refine List.nodup_append.mpr ⟨hp1, hp2.tail, fun z hz1 w hw hzw ↦ ?_⟩
  subst hzw
  have hz2' : z ∈ (hG.uniquePath v x₂).support := List.mem_of_mem_tail hw
  have hzv : z ≠ v := by
    intro h
    subst h
    have hhead : (hG.uniquePath z x₂).support = z :: (hG.uniquePath z x₂).support.tail := by
      cases hq : hG.uniquePath z x₂ <;> simp
    rw [hhead, List.nodup_cons] at hp2
    exact hp2.1 hw
  rw [← hG.uniquePath_reverse v x₁, Walk.support_reverse, List.mem_reverse] at hz1
  exact Set.disjoint_left.mp hdisj
    (isTree_mem_sector_of_mem_uniquePath hG ha1 hx₁ hz1 hzv)
    (isTree_mem_sector_of_mem_uniquePath hG ha2 hx₂ hz2' hzv)

/-- If `u₁, u₂` are distinct neighbors of `v` in a tree `G` and `x₁ ∈ sector v u₁`,
`x₂ ∈ sector v u₂`, then `v ∈ (uniquePath x₁ x₂).support`. -/
theorem isTree_mem_uniquePath_of_disjoint_sectors (hG : G.IsTree) {v u₁ u₂ x₁ x₂ : V}
    (ha1 : G.Adj v u₁) (ha2 : G.Adj v u₂) (h12 : u₁ ≠ u₂)
    (hx₁ : x₁ ∈ hG.sector v u₁) (hx₂ : x₂ ∈ hG.sector v u₂) :
    v ∈ (hG.uniquePath x₁ x₂).support := by
  rw [← isTree_uniquePath_append_of_disjoint_sectors hG ha1 ha2 h12 hx₁ hx₂,
    Walk.mem_support_append_iff]
  exact Or.inl (Walk.end_mem_support _)

/-- The second vertex `p.snd` of a nontrivial unique path `hG.uniquePath u v` (`u ≠ v`) is the
unique neighbor `w` of `u` such that `v ∈ hG.sector u w`. -/
theorem isTree_mem_sector_snd_uniquePath (hG : G.IsTree) {u v : V} (huv : u ≠ v) :
    G.Adj u (hG.uniquePath u v).snd ∧ v ∈ hG.sector u (hG.uniquePath u v).snd := by
  set p := hG.uniquePath u v
  have hnotnil : ¬p.Nil := Walk.not_nil_of_ne huv
  have hadj : G.Adj u p.snd := p.adj_snd hnotnil
  have hmem : p.snd ∈ p.support := p.getVert_mem_support 1
  have hdist := hG.dist_add_dist_eq_of_mem_uniquePath_support hmem
  exact ⟨hadj, hG.isAncestor_iff_dist_add_dist_eq.mpr hdist⟩

/-- If `G.Adj u w` and `v ∈ hG.sector u w`, then `(hG.uniquePath u v).snd = w`. -/
theorem isTree_snd_uniquePath_eq_of_mem_sector (hG : G.IsTree) {u v w : V} (huw : G.Adj u w)
    (hv : v ∈ hG.sector u w) :
    (hG.uniquePath u v).snd = w := by
  have huv : u ≠ v := by
    intro h
    subst h
    exact huw.ne (hG.isAncestor_root_iff.mp hv).symm
  obtain ⟨hadj, hsec⟩ := isTree_mem_sector_snd_uniquePath hG huv
  by_contra hne
  have hc1 : hG.IsChild u u (hG.uniquePath u v).snd := ⟨hadj, hG.isAncestor_root u _⟩
  have hc2 : hG.IsChild u u w := ⟨huw, hG.isAncestor_root u w⟩
  exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc1 hc2 hne) hsec hv

/-- In a tree, a nonempty closed walk cannot avoid immediate backtracking. -/
theorem isTree_exists_backtrack_of_closed_walk (hG : G.IsTree) {u : V} (p : G.Walk u u)
    (hlen : 0 < p.length) :
    ∃ k : ℕ, k + 2 ≤ p.length ∧ p.getVert k = p.getVert (k + 2) := by
  have hS : (Finset.range (p.length + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm, hmax⟩ := (Finset.range (p.length + 1)).exists_max_image
    (fun i ↦ G.dist u (p.getVert i)) hS
  have hml : m ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1mem : 1 ∈ Finset.range (p.length + 1) := Finset.mem_range.mpr (by omega)
  have hdist1 : 0 < G.dist u (p.getVert 1) := by
    have hadj : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    rw [Walk.getVert_zero] at hadj
    exact hG.connected.pos_dist_of_ne hadj.ne
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hle := hmax 1 h1mem
    rw [hm0, Walk.getVert_zero, dist_self] at hle
    omega
  have hmlt : m < p.length := by
    by_contra hge
    have hmeq : m = p.length := by omega
    have hle := hmax 1 h1mem
    rw [hmeq, Walk.getVert_length, dist_self] at hle
    omega
  have hne : p.getVert m ≠ u := by
    intro heq
    have hle := hmax 1 h1mem
    rw [heq, dist_self] at hle
    omega
  have hadjL : G.Adj (p.getVert (m - 1)) (p.getVert m) := by
    have := p.adj_getVert_succ (i := m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at this
  have hadjR : G.Adj (p.getVert m) (p.getVert (m + 1)) := p.adj_getVert_succ hmlt
  have hleL : G.dist u (p.getVert (m - 1)) ≤ G.dist u (p.getVert m) :=
    hmax (m - 1) (Finset.mem_range.mpr (by omega))
  have hleR : G.dist u (p.getVert (m + 1)) ≤ G.dist u (p.getVert m) :=
    hmax (m + 1) (Finset.mem_range.mpr (by omega))
  have hchildL : hG.IsChild u (p.getVert (m - 1)) (p.getVert m) := by
    rcases (hG.adj_iff_isChild_or_isChild (o := u)).mp hadjL with h | h
    · exact h
    · have := (hG.isChild_iff_adj_and_dist_eq.mp h).2; omega
  have hchildR : hG.IsChild u (p.getVert (m + 1)) (p.getVert m) := by
    rcases (hG.adj_iff_isChild_or_isChild (o := u)).mp hadjR.symm with h | h
    · exact h
    · have := (hG.isChild_iff_adj_and_dist_eq.mp h).2; omega
  refine ⟨m - 1, by omega, ?_⟩
  rw [show m - 1 + 2 = m + 1 by omega]
  exact hchildL.unique_parent hchildR

end GeneralTree

/-! ### 2. Minimal Subtrees and `T.subtree Set.univ = ⊤` -/

section SubtreeLemmas

variable {X : Type u}

/-- Any two vertices in `T.subtree Y` that are adjacent in `T.graph` are adjacent in `T.subtree Y`
(minimal subtrees of trees are induced subgraphs). -/
theorem BinaryPhyloTree.subtree_adj_iff (T : BinaryPhyloTree X) {Y : Set X} (hY : Y.Nonempty)
    {u v : T.V} :
    (T.subtree Y).Adj u v ↔
      u ∈ (T.subtree Y).verts ∧ v ∈ (T.subtree Y).verts ∧ T.graph.Adj u v := by
  refine ⟨fun h ↦ ⟨(T.subtree Y).edge_vert h, (T.subtree Y).edge_vert h.symm,
    (T.subtree Y).adj_sub h⟩, ?_⟩
  rintro ⟨hu, hv, huv⟩
  have hle := T.isTree.pathSubgraph_le_of_isSubtree (T.isSubtree_subtree hY) hu hv
  have hpath : T.isTree.uniquePath u v = Walk.cons huv Walk.nil :=
    (T.isTree.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]))).symm
  have hadj : (T.isTree.pathSubgraph u v).Adj u v := by
    rw [IsTree.pathSubgraph_def, hpath]
    simp [Walk.toSubgraph]
  exact hle.2 hadj

/-- Every vertex of a minimal subtree `T.subtree Y` lies on the unique path between two leaves
in `Y`. -/
theorem BinaryPhyloTree.mem_subtree_verts_iff (T : BinaryPhyloTree X) {Y : Set X}
    (hY : Y.Nonempty) {v : T.V} :
    v ∈ (T.subtree Y).verts ↔
      ∃ a ∈ Y, ∃ b ∈ Y, v ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).support := by
  constructor
  · intro hv
    by_cases hnt : Y.Nontrivial
    · obtain ⟨a, ha⟩ := hY
      have himg : (T.leaf '' Y).Nontrivial := hnt.image T.leaf.injective
      have hverts := T.isTree.verts_subtreeHull_eq_biUnion_diff himg ⟨a, ha, rfl⟩
      rw [T.subtree_eq_subtreeHull Y, hverts, Set.mem_iUnion₂] at hv
      obtain ⟨w, hw, hvw⟩ := hv
      obtain ⟨⟨b, hb, rfl⟩, -⟩ := hw
      exact ⟨a, ha, b, hb, (T.isTree.mem_verts_pathSubgraph_iff).mp hvw⟩
    · obtain ⟨a, ha⟩ := hY
      have hYeq : Y = {a} := by
        ext x
        simp only [Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
        by_contra hne
        exact hnt ⟨x, hx, a, ha, hne⟩
      rw [hYeq, T.subtree_eq_subtreeHull {a}, Set.image_singleton, verts_subtreeHull_singleton,
        Set.mem_singleton_iff] at hv
      subst hv
      exact ⟨a, ha, a, ha, by simp⟩
  · rintro ⟨a, ha, b, hb, hv⟩
    have hle := T.isTree.pathSubgraph_le_of_isSubtree (T.isSubtree_subtree hY)
      (T.leaf_mem_subtree_verts ha) (T.leaf_mem_subtree_verts hb)
    exact hle.1 ((T.isTree.mem_verts_pathSubgraph_iff).mpr hv)

/-- An edge lies in `(T.subtree Y).edgeSet` iff it lies on `T[{a, b}]` for some `a, b ∈ Y`. -/
theorem BinaryPhyloTree.mem_subtree_edgeSet_iff (T : BinaryPhyloTree X) {Y : Set X}
    (hY : Y.Nonempty) {e : Sym2 T.V} :
    e ∈ (T.subtree Y).edgeSet ↔ ∃ a ∈ Y, ∃ b ∈ Y, e ∈ T.pathEdgeSet a b := by
  constructor
  · intro he
    by_cases hnt : Y.Nontrivial
    · obtain ⟨a, ha⟩ := hY
      have himg : (T.leaf '' Y).Nontrivial := hnt.image T.leaf.injective
      have hsup := T.isTree.subtreeHull_eq_biSup_diff_pathSubgraph himg ⟨a, ha, rfl⟩
      rw [T.subtree_eq_subtreeHull Y, hsup] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Subgraph.mem_edgeSet, Subgraph.iSup_adj] at he
        obtain ⟨w, hw, huv⟩ := he
        obtain ⟨⟨b, hb, rfl⟩, -⟩ := hw
        refine ⟨a, ha, b, hb, ?_⟩
        rw [T.pathEdgeSet_eq_edgeSet a b, T.subtree_pair_eq_pathSubgraph]
        exact huv
    · obtain ⟨a, ha⟩ := hY
      have hYeq : Y = {a} := by
        ext x
        simp only [Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
        by_contra hne
        exact hnt ⟨x, hx, a, ha, hne⟩
      rw [hYeq, T.subtree_eq_subtreeHull {a}, Set.image_singleton, subtreeHull_singleton] at he
      simp at he
  · rintro ⟨a, ha, b, hb, he⟩
    rw [T.pathEdgeSet_eq_edgeSet a b] at he
    have hsub : T.subtree {a, b} ≤ T.subtree Y := T.subtree_mono (Set.pair_subset ha hb)
    exact Subgraph.edgeSet_mono hsub he

/-- Every rooted sector `T.isTree.sector r u` away from any root `r` with `u ≠ r` contains a leaf
of `T`. -/
theorem BinaryPhyloTree.exists_leaf_in_sector (T : BinaryPhyloTree X) {r u : T.V} (hur : u ≠ r) :
    ∃ x : X, T.leaf x ∈ T.isTree.sector r u := by
  classical
  have := T.finite_V
  let _ : Fintype T.V := Fintype.ofFinite T.V
  let S : Finset T.V := Finset.univ.filter (fun w ↦ T.isTree.IsAncestor r u w)
  have hS : S.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, T.isTree.isAncestor_refl r u⟩⟩
  obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image (fun v ↦ T.graph.dist r v) hS
  have hwu : T.isTree.IsAncestor r u w := (Finset.mem_filter.mp hwS).2
  have hwr : w ≠ r := by
    intro h
    subst h
    exact hur (T.isTree.isAncestor_root_iff.mp hwu)
  rcases T.isTernary.ncard_neighborSet w with h1 | h3
  · obtain ⟨x, hx⟩ := T.mem_range_leaf_iff.mpr h1
    exact ⟨x, hx.symm ▸ hwu⟩
  · exfalso
    obtain ⟨v₁, v₂, -, h12, -, -, ha1, ha2, -, -⟩ := T.isTernary.exists_three_adj h3
    have hp := T.isTree.isChild_treeParent (o := r) hwr
    have hchild : ∀ {c : T.V}, T.graph.Adj w c → c ≠ T.isTree.treeParent r w →
        T.isTree.IsChild r w c := by
      intro c hwc hcp
      rcases (T.isTree.adj_iff_isChild_or_isChild (o := r)).mp hwc with hc | hpc
      · exact hc
      · exact (hcp (hpc.unique_parent hp)).elim
    have hch : ∃ c : T.V, T.isTree.IsChild r w c := by
      by_cases h1p : v₁ = T.isTree.treeParent r w
      · exact ⟨v₂, hchild ha2 (by rw [← h1p]; exact h12.symm)⟩
      · exact ⟨v₁, hchild ha1 h1p⟩
    obtain ⟨c, hc⟩ := hch
    have hcS : c ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, T.isTree.isAncestor_trans hwu hc.isAncestor⟩
    have hle := hwmax c hcS
    have hdist := (T.isTree.isChild_iff_adj_and_dist_eq.mp hc).2
    omega

/-- Every vertex of `T` lies in `(T.subtree Set.univ).verts`. -/
theorem BinaryPhyloTree.mem_subtree_univ_verts (T : BinaryPhyloTree X) (v : T.V) :
    v ∈ (T.subtree Set.univ).verts := by
  have hne : (Set.univ : Set X).Nonempty := ⟨T.nonempty_X.some, trivial⟩
  rcases T.isTernary.ncard_neighborSet v with h1 | h3
  · obtain ⟨x, hx⟩ := T.mem_range_leaf_iff.mpr h1
    rw [← hx]
    exact T.leaf_mem_subtree_verts (Set.mem_univ x)
  · obtain ⟨u₁, u₂, -, h12, -, -, ha1, ha2, -, -⟩ := T.isTernary.exists_three_adj h3
    obtain ⟨x₁, hx₁⟩ := T.exists_leaf_in_sector (r := v) ha1.ne'
    obtain ⟨x₂, hx₂⟩ := T.exists_leaf_in_sector (r := v) ha2.ne'
    exact (T.mem_subtree_verts_iff hne).mpr
      ⟨x₁, trivial, x₂, trivial,
        isTree_mem_uniquePath_of_disjoint_sectors T.isTree ha1 ha2 h12 hx₁ hx₂⟩

/-- The minimal subtree spanning all leaves of `T` is all of `T.graph`. -/
theorem BinaryPhyloTree.subtree_univ_eq_top (T : BinaryPhyloTree X) :
    T.subtree Set.univ = ⊤ := by
  have hne : (Set.univ : Set X).Nonempty := ⟨T.nonempty_X.some, trivial⟩
  apply le_antisymm le_top
  refine ⟨fun v _ ↦ T.mem_subtree_univ_verts v,
    fun u v huv ↦ (T.subtree_adj_iff hne).mpr
      ⟨T.mem_subtree_univ_verts u, T.mem_subtree_univ_verts v, huv⟩⟩

/-- For any nonempty `Y ⊆ X` and any `v ∈ (T.subtree Y).verts` not in `T.leaf '' Y`, the degree
of `v` inside `(T.subtree Y).coe` is `2` or `3`. -/
theorem BinaryPhyloTree.ncard_neighborSet_subtree_of_notMem_leaf (T : BinaryPhyloTree X)
    {Y : Set X} (hY : Y.Nonempty) {v : T.V} (hv : v ∈ (T.subtree Y).verts)
    (hnot : v ∉ T.leaf '' Y) :
    ((T.subtree Y).coe.neighborSet ⟨v, hv⟩).ncard = 2 ∨
      ((T.subtree Y).coe.neighborSet ⟨v, hv⟩).ncard = 3 := by
  have := T.finite_V
  have hsub : Subtype.val '' (T.subtree Y).coe.neighborSet ⟨v, hv⟩ ⊆ T.graph.neighborSet v := by
    rintro _ ⟨w, hw, rfl⟩
    exact (T.subtree Y).adj_sub hw
  have hle : ((T.subtree Y).coe.neighborSet ⟨v, hv⟩).ncard ≤ (T.graph.neighborSet v).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdeg3 : (T.graph.neighborSet v).ncard = 3 := by
    rcases T.isTernary.ncard_neighborSet v with h1 | h3
    · exfalso
      obtain ⟨a, ha, b, hb, hvp⟩ := (T.mem_subtree_verts_iff hY).mp hv
      have hne_a : v ≠ T.leaf a := fun h ↦ hnot ⟨a, ha, h.symm⟩
      have hne_b : v ≠ T.leaf b := fun h ↦ hnot ⟨b, hb, h.symm⟩
      obtain ⟨k, hkl, hkv⟩ := List.getElem_of_mem hvp
      let p := T.isTree.uniquePath (T.leaf a) (T.leaf b)
      have hkp : k < p.length + 1 := by simpa [Walk.length_support] using hkl
      have hkv' : p.getVert k = v := by
        rw [← Walk.getVert_eq_support_getElem p (by omega)] at hkv
        exact hkv
      have hkpos : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        rw [Walk.getVert_zero] at hkv'
        exact hne_a hkv'.symm
      have hklt : k < p.length := by
        by_contra hge
        have : k = p.length := by omega
        subst this
        rw [Walk.getVert_length] at hkv'
        exact hne_b hkv'.symm
      have haL : T.graph.Adj (p.getVert (k - 1)) v := by
        rw [← hkv']
        have := p.adj_getVert_succ (i := k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
      have haR : T.graph.Adj v (p.getVert (k + 1)) := by
        rw [← hkv']
        exact p.adj_getVert_succ hklt
      have hneLR : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
        intro heq
        have hnd := (T.isTree.uniquePath_isPath (T.leaf a) (T.leaf b)).support_nodup
        have h1e : p.support[k - 1]'(by rw [Walk.length_support]; omega) = p.getVert (k - 1) :=
          (Walk.getVert_eq_support_getElem p (by omega)).symm
        have h2e : p.support[k + 1]'(by rw [Walk.length_support]; omega) = p.getVert (k + 1) :=
          (Walk.getVert_eq_support_getElem p (by omega)).symm
        have := (List.Nodup.getElem_inj_iff hnd).mp (h1e.trans (heq.trans h2e.symm))
        omega
      have h2le : 2 ≤ (T.graph.neighborSet v).ncard := by
        have hpair : ({p.getVert (k - 1), p.getVert (k + 1)} : Set T.V) ⊆
            T.graph.neighborSet v := by
          intro z hz
          rcases hz with rfl | rfl
          · exact haL.symm
          · exact haR
        have := Set.ncard_le_ncard hpair (Set.toFinite _)
        rwa [Set.ncard_pair hneLR] at this
      omega
    · exact h3
  have hge2 : 2 ≤ ((T.subtree Y).coe.neighborSet ⟨v, hv⟩).ncard := by
    obtain ⟨a, ha, b, hb, hvp⟩ := (T.mem_subtree_verts_iff hY).mp hv
    have hne_a : v ≠ T.leaf a := fun h ↦ hnot ⟨a, ha, h.symm⟩
    have hne_b : v ≠ T.leaf b := fun h ↦ hnot ⟨b, hb, h.symm⟩
    let p := T.isTree.uniquePath (T.leaf a) (T.leaf b)
    obtain ⟨k, hkl, hkv⟩ := List.getElem_of_mem hvp
    have hkp : k < p.length + 1 := by simpa [Walk.length_support] using hkl
    have hkv' : p.getVert k = v := by
      rw [← Walk.getVert_eq_support_getElem p (by omega)] at hkv
      exact hkv
    have hkpos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      rw [Walk.getVert_zero] at hkv'
      exact hne_a hkv'.symm
    have hklt : k < p.length := by
      by_contra hge
      have : k = p.length := by omega
      subst this
      rw [Walk.getVert_length] at hkv'
      exact hne_b hkv'.symm
    have hmemL : p.getVert (k - 1) ∈ (T.subtree Y).verts :=
      (T.mem_subtree_verts_iff hY).mpr ⟨a, ha, b, hb, p.getVert_mem_support (k - 1)⟩
    have hmemR : p.getVert (k + 1) ∈ (T.subtree Y).verts :=
      (T.mem_subtree_verts_iff hY).mpr ⟨a, ha, b, hb, p.getVert_mem_support (k + 1)⟩
    have haL : (T.subtree Y).Adj v (p.getVert (k - 1)) := by
      refine (T.subtree_adj_iff hY).mpr ⟨hv, hmemL, ?_⟩
      rw [← hkv']
      have := p.adj_getVert_succ (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      exact this.symm
    have haR : (T.subtree Y).Adj v (p.getVert (k + 1)) := by
      refine (T.subtree_adj_iff hY).mpr ⟨hv, hmemR, ?_⟩
      rw [← hkv']
      exact p.adj_getVert_succ hklt
    have hneLR : (⟨p.getVert (k - 1), hmemL⟩ : (T.subtree Y).verts) ≠
        ⟨p.getVert (k + 1), hmemR⟩ := by
      intro heq
      have hval : p.getVert (k - 1) = p.getVert (k + 1) := congrArg Subtype.val heq
      have hnd := (T.isTree.uniquePath_isPath (T.leaf a) (T.leaf b)).support_nodup
      have h1e : p.support[k - 1]'(by rw [Walk.length_support]; omega) = p.getVert (k - 1) :=
        (Walk.getVert_eq_support_getElem p (by omega)).symm
      have h2e : p.support[k + 1]'(by rw [Walk.length_support]; omega) = p.getVert (k + 1) :=
        (Walk.getVert_eq_support_getElem p (by omega)).symm
      have := (List.Nodup.getElem_inj_iff hnd).mp (h1e.trans (hval.trans h2e.symm))
      omega
    have hpair : ({⟨p.getVert (k - 1), hmemL⟩, ⟨p.getVert (k + 1), hmemR⟩} :
        Set (T.subtree Y).verts) ⊆ (T.subtree Y).coe.neighborSet ⟨v, hv⟩ := by
      intro z hz
      rcases hz with rfl | rfl
      · exact haL
      · exact haR
    have := Set.ncard_le_ncard hpair (Set.toFinite _)
    rwa [Set.ncard_pair hneLR] at this
  omega

/-- If `Y ⊆ X` has at least two elements, then every leaf `x ∈ Y` has degree `1` in
`(T.subtree Y).coe`. -/
theorem BinaryPhyloTree.ncard_neighborSet_subtree_leaf (T : BinaryPhyloTree X) {Y : Set X}
    (hY : Y.Nontrivial) {x : X} (hx : x ∈ Y) :
    ((T.subtree Y).coe.neighborSet ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩).ncard = 1 := by
  have := T.finite_V
  have hsub : Subtype.val '' (T.subtree Y).coe.neighborSet
      ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩ ⊆ T.graph.neighborSet (T.leaf x) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (T.subtree Y).adj_sub hw
  have hle : ((T.subtree Y).coe.neighborSet ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩).ncard ≤ 1 := by
    rw [← T.ncard_neighborSet_leaf x, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨y, hy, hxy⟩ := hY.exists_ne x
  have hTr := (T.isSubtree_subtree ⟨x, hx⟩).isTree
  let p := hTr.uniquePath ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩
    ⟨T.leaf y, T.leaf_mem_subtree_verts hy⟩
  have hne : (⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩ : (T.subtree Y).verts) ≠
      ⟨T.leaf y, T.leaf_mem_subtree_verts hy⟩ := fun h ↦
    hxy (T.leaf.injective (congrArg Subtype.val h)).symm
  have hadj : (T.subtree Y).coe.Adj ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩ p.snd :=
    p.adj_snd (Walk.not_nil_of_ne hne)
  have hpos : 0 < ((T.subtree Y).coe.neighborSet ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩).ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr ⟨p.snd, hadj⟩
  omega

end SubtreeLemmas

/-! ### 3. Degree-2 Suppression on Finite Trees -/

section SuppressDegTwo

variable {W : Type*} {G : SimpleGraph W}

/-- If `p₁ : G.Walk a b₁` and `p₂ : G.Walk a b₂` are paths starting with the same first step `w`
and all strictly internal vertices of `p₁` have degree `2`, then `p₁` and `p₂` agree up to
`min p₁.length p₂.length`. -/
private theorem getVert_eq_of_degTwo_chain {a b₁ b₂ w : W} {p₁ : G.Walk a b₁} {p₂ : G.Walk a b₂}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hs1 : p₁.getVert 1 = w) (hs2 : p₂.getVert 1 = w)
    (hdeg : ∀ z ∈ p₁.support, z ≠ a → z ≠ b₁ → (G.neighborSet z).ncard = 2) :
    ∀ k, k ≤ p₁.length → k ≤ p₂.length → p₁.getVert k = p₂.getVert k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hk2
    match k with
    | 0 => simp
    | 1 => exact hs1.trans hs2.symm
    | m + 2 =>
      have heq_m : p₁.getVert m = p₂.getVert m := ih m (by omega) (by omega) (by omega)
      have heq_s : p₁.getVert (m + 1) = p₂.getVert (m + 1) :=
        ih (m + 1) (by omega) (by omega) (by omega)
      have hne_a : p₁.getVert (m + 1) ≠ a := by
        intro h
        have hnd := hp₁.support_nodup
        have h0 : p₁.support[0]'(by rw [Walk.length_support]; omega) = a := by simp
        have h1' : p₁.support[m + 1]'(by rw [Walk.length_support]; omega) = p₁.getVert (m + 1) :=
          (Walk.getVert_eq_support_getElem p₁ (by omega)).symm
        have := (List.Nodup.getElem_inj_iff hnd).mp (h1'.trans (h.trans h0.symm))
        omega
      have hne_b : p₁.getVert (m + 1) ≠ b₁ := by
        intro h
        have hnd := hp₁.support_nodup
        have h0 : p₁.support[p₁.length]'(by rw [Walk.length_support]; omega) = b₁ := by
          rw [← Walk.getVert_eq_support_getElem p₁ le_rfl, Walk.getVert_length]
        have h1' : p₁.support[m + 1]'(by rw [Walk.length_support]; omega) = p₁.getVert (m + 1) :=
          (Walk.getVert_eq_support_getElem p₁ (by omega)).symm
        have := (List.Nodup.getElem_inj_iff hnd).mp (h1'.trans (h.trans h0.symm))
        omega
      have h2deg : (G.neighborSet (p₁.getVert (m + 1))).ncard = 2 :=
        hdeg _ (p₁.getVert_mem_support (m + 1)) hne_a hne_b
      obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp h2deg
      have hadj_prev : p₁.getVert m ∈ G.neighborSet (p₁.getVert (m + 1)) :=
        (p₁.adj_getVert_succ (by omega)).symm
      have hadj_next1 : p₁.getVert (m + 2) ∈ G.neighborSet (p₁.getVert (m + 1)) :=
        p₁.adj_getVert_succ (by omega)
      have hadj_next2 : p₂.getVert (m + 2) ∈ G.neighborSet (p₁.getVert (m + 1)) := by
        rw [heq_s]
        exact p₂.adj_getVert_succ (by omega)
      have hne1 : p₁.getVert m ≠ p₁.getVert (m + 2) := by
        intro h
        have hnd := hp₁.support_nodup
        have e1 : p₁.support[m]'(by rw [Walk.length_support]; omega) = p₁.getVert m :=
          (Walk.getVert_eq_support_getElem p₁ (by omega)).symm
        have e2 : p₁.support[m + 2]'(by rw [Walk.length_support]; omega) = p₁.getVert (m + 2) :=
          (Walk.getVert_eq_support_getElem p₁ (by omega)).symm
        have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (h.trans e2.symm))
        omega
      have hne2 : p₁.getVert m ≠ p₂.getVert (m + 2) := by
        rw [heq_m]
        intro h
        have hnd := hp₂.support_nodup
        have e1 : p₂.support[m]'(by rw [Walk.length_support]; omega) = p₂.getVert m :=
          (Walk.getVert_eq_support_getElem p₂ (by omega)).symm
        have e2 : p₂.support[m + 2]'(by rw [Walk.length_support]; omega) = p₂.getVert (m + 2) :=
          (Walk.getVert_eq_support_getElem p₂ (by omega)).symm
        have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (h.trans e2.symm))
        omega
      rw [hset] at hadj_prev hadj_next1 hadj_next2
      rcases hadj_prev with h | h <;> rcases hadj_next1 with h1' | h1' <;>
        rcases hadj_next2 with h2' | h2'
      · exact (hne1 (h.trans h1'.symm)).elim
      · exact (hne1 (h.trans h1'.symm)).elim
      · exact (hne2 (h.trans h2'.symm)).elim
      · exact h1'.trans h2'.symm
      · exact h1'.trans h2'.symm
      · exact (hne2 (h.trans h2'.symm)).elim
      · exact (hne1 (h.trans h1'.symm)).elim
      · exact (hne1 (h.trans h1'.symm)).elim

/-- In a finite tree `G`, given a vertex `a` of degree `≠ 2` and a neighbor `w` of `a`, there is a
unique vertex `b` of degree `≠ 2` adjacent to `a` in `suppressDegTwo G` whose unique path from `a`
starts with `w`. -/
theorem existsUnique_degTwo_chain [Finite W] (hG : G.IsTree)
    (a : {v : W | (G.neighborSet v).ncard ≠ 2}) {w : W} (haw : G.Adj a.1 w) :
    ∃! b : {v : W | (G.neighborSet v).ncard ≠ 2},
      (suppressDegTwo G).Adj a b ∧ (hG.uniquePath a.1 b.1).snd = w := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  -- First show `sector a.1 w` contains a vertex of degree `≠ 2` (a furthest vertex is a leaf).
  let Sec : Finset W := Finset.univ.filter (fun z ↦ z ∈ hG.sector a.1 w)
  have hSec : Sec.Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hG.self_mem_sector a.1 w⟩⟩
  obtain ⟨m, hmSec, hmmax⟩ := Sec.exists_max_image (fun z ↦ G.dist a.1 z) hSec
  have hmw : m ∈ hG.sector a.1 w := (Finset.mem_filter.mp hmSec).2
  have hma : m ≠ a.1 := fun h ↦ haw.ne (hG.isAncestor_root_iff.mp (h ▸ hmw)).symm
  have hmdeg : (G.neighborSet m).ncard = 1 := by
    have hset : G.neighborSet m = {hG.treeParent a.1 m} := by
      ext z
      simp only [mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · intro hmz
        rcases (hG.adj_iff_isChild_or_isChild (o := a.1)).mp hmz with hch | hpar
        · exfalso
          have hzSec : z ∈ Sec :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hG.isAncestor_trans hmw hch.isAncestor⟩
          have hle := hmmax z hzSec
          have hd := (hG.isChild_iff_adj_and_dist_eq.mp hch).2
          omega
        · exact (hG.treeParent_eq_iff hma).mpr hpar |>.symm
      · rintro rfl
        exact (hG.adj_treeParent hma).symm
    rw [hset, Set.ncard_singleton]
  -- Pick `b ∈ sector a.1 w` with `deg b ≠ 2` of minimum distance from `a.1`.
  let Cand : Finset W := Sec.filter (fun z ↦ (G.neighborSet z).ncard ≠ 2)
  have hCand : Cand.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmSec, by omega⟩⟩
  obtain ⟨b, hbCand, hbmin⟩ := Cand.exists_min_image (fun z ↦ G.dist a.1 z) hCand
  have hbSec : b ∈ Sec := (Finset.mem_filter.mp hbCand).1
  have hbw : b ∈ hG.sector a.1 w := (Finset.mem_filter.mp hbSec).2
  have hbdeg : (G.neighborSet b).ncard ≠ 2 := (Finset.mem_filter.mp hbCand).2
  have hba : (⟨b, hbdeg⟩ : {v : W | (G.neighborSet v).ncard ≠ 2}) ≠ a := by
    intro h
    have heq : b = a.1 := congrArg Subtype.val h
    exact haw.ne (hG.isAncestor_root_iff.mp (heq ▸ hbw)).symm
  have hadj : (suppressDegTwo G).Adj a ⟨b, hbdeg⟩ := by
    rw [suppressDegTwo_adj]
    refine ⟨hba.symm, hG.uniquePath a.1 b, hG.uniquePath_isPath a.1 b, fun z hz hza hzb ↦ ?_⟩
    by_contra hz2
    have hzw : z ∈ hG.sector a.1 w := isTree_mem_sector_of_mem_uniquePath hG haw hbw hz hza
    have hzCand : z ∈ Cand := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzw⟩, hz2⟩
    have hle := hbmin z hzCand
    have hlt := hG.vertexLength_lt_of_isAncestor_ne (o := a.1) hz hzb
    rw [vertexLength_def, vertexLength_def] at hlt
    dsimp only at hlt
    omega
  have hsnd : (hG.uniquePath a.1 b).snd = w := isTree_snd_uniquePath_eq_of_mem_sector hG haw hbw
  refine ⟨⟨b, hbdeg⟩, ⟨hadj, hsnd⟩, ?_⟩
  rintro c ⟨hac', hcsnd⟩
  obtain ⟨hac, p, hp, hdeg⟩ := suppressDegTwo_adj.mp hac'
  have hpeq : p = hG.uniquePath a.1 c.1 := hG.uniquePath_eq_of_isPath hp
  subst hpeq
  have hget := getVert_eq_of_degTwo_chain (hG.uniquePath_isPath a.1 c.1)
    (hG.uniquePath_isPath a.1 b) hcsnd hsnd hdeg
  obtain ⟨-, pb, hpb, hdegb⟩ := suppressDegTwo_adj.mp hadj
  have hpbeq : pb = hG.uniquePath a.1 b := hG.uniquePath_eq_of_isPath hpb
  subst hpbeq
  have hlen_eq : (hG.uniquePath a.1 c.1).length = (hG.uniquePath a.1 b).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcb : c.1 = (hG.uniquePath a.1 b).getVert (hG.uniquePath a.1 c.1).length := by
        have h := hget (hG.uniquePath a.1 c.1).length le_rfl hlt.le
        rwa [Walk.getVert_length] at h
      have hne_a : c.1 ≠ a.1 := fun h ↦ hac (Subtype.ext h.symm)
      have hne_b : c.1 ≠ b := by
        intro h
        have hnd := (hG.uniquePath_isPath a.1 b).support_nodup
        have e1 : (hG.uniquePath a.1 b).support[(hG.uniquePath a.1 c.1).length]'(by
            rw [Walk.length_support]; omega) = c.1 :=
          (Walk.getVert_eq_support_getElem _ hlt.le).symm.trans hcb.symm
        have e2 : (hG.uniquePath a.1 b).support[(hG.uniquePath a.1 b).length]'(by
            rw [Walk.length_support]; omega) = b := by
          rw [← Walk.getVert_eq_support_getElem _ le_rfl, Walk.getVert_length]
        have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (h.trans e2.symm))
        omega
      have hc2 : (G.neighborSet c.1).ncard = 2 :=
        hdegb c.1 (hcb ▸ Walk.getVert_mem_support _ _) hne_a hne_b
      exact c.2 hc2
    · have hbc : b = (hG.uniquePath a.1 c.1).getVert (hG.uniquePath a.1 b).length := by
        have h := (hget (hG.uniquePath a.1 b).length hgt.le le_rfl).symm
        rwa [Walk.getVert_length] at h
      have hne_a : b ≠ a.1 := fun h ↦ hba (Subtype.ext h)
      have hne_c : b ≠ c.1 := by
        intro h
        have hnd := (hG.uniquePath_isPath a.1 c.1).support_nodup
        have e1 : (hG.uniquePath a.1 c.1).support[(hG.uniquePath a.1 b).length]'(by
            rw [Walk.length_support]; omega) = b :=
          (Walk.getVert_eq_support_getElem _ hgt.le).symm.trans hbc.symm
        have e2 : (hG.uniquePath a.1 c.1).support[(hG.uniquePath a.1 c.1).length]'(by
            rw [Walk.length_support]; omega) = c.1 := by
          rw [← Walk.getVert_eq_support_getElem _ le_rfl, Walk.getVert_length]
        have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (h.trans e2.symm))
        omega
      have hb2 : (G.neighborSet b).ncard = 2 :=
        hdeg b (hbc ▸ Walk.getVert_mem_support _ _) hne_a hne_c
      exact hbdeg hb2
  apply Subtype.ext
  have := hget (hG.uniquePath a.1 c.1).length le_rfl hlen_eq.le
  rw [Walk.getVert_length, hlen_eq, Walk.getVert_length] at this
  exact this

/-- If `a, c` are adjacent in `suppressDegTwo G` and `b` lies in the same branch from `a`
(`(uniquePath a.1 b.1).snd = (uniquePath a.1 c.1).snd`), then `c.1` lies on `uniquePath a.1 b.1`. -/
private theorem mem_uniquePath_of_suppressDegTwo_adj (hG : G.IsTree)
    {a b c : {v : W | (G.neighborSet v).ncard ≠ 2}} (hab : a ≠ b)
    (hac : (suppressDegTwo G).Adj a c)
    (hsnd : (hG.uniquePath a.1 c.1).snd = (hG.uniquePath a.1 b.1).snd) :
    c.1 ∈ (hG.uniquePath a.1 b.1).support := by
  obtain ⟨-, p, hp, hdeg⟩ := suppressDegTwo_adj.mp hac
  have hpeq : p = hG.uniquePath a.1 c.1 := hG.uniquePath_eq_of_isPath hp
  subst hpeq
  have hget := getVert_eq_of_degTwo_chain (hG.uniquePath_isPath a.1 c.1)
    (hG.uniquePath_isPath a.1 b.1) rfl hsnd.symm hdeg
  have hle : (hG.uniquePath a.1 c.1).length ≤ (hG.uniquePath a.1 b.1).length := by
    by_contra hgt
    push Not at hgt
    have hbc : b.1 = (hG.uniquePath a.1 c.1).getVert (hG.uniquePath a.1 b.1).length := by
      have h := (hget (hG.uniquePath a.1 b.1).length hgt.le le_rfl).symm
      rwa [Walk.getVert_length] at h
    have hne_a : b.1 ≠ a.1 := fun h ↦ hab (Subtype.ext h.symm)
    have hne_c : b.1 ≠ c.1 := by
      intro h
      have hnd := (hG.uniquePath_isPath a.1 c.1).support_nodup
      have e1 : (hG.uniquePath a.1 c.1).support[(hG.uniquePath a.1 b.1).length]'(by
          rw [Walk.length_support]; omega) = b.1 :=
        (Walk.getVert_eq_support_getElem _ hgt.le).symm.trans hbc.symm
      have e2 : (hG.uniquePath a.1 c.1).support[(hG.uniquePath a.1 c.1).length]'(by
          rw [Walk.length_support]; omega) = c.1 := by
        rw [← Walk.getVert_eq_support_getElem _ le_rfl, Walk.getVert_length]
      have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (h.trans e2.symm))
      omega
    exact b.2 (hdeg b.1 (hbc ▸ Walk.getVert_mem_support _ _) hne_a hne_c)
  have heq := hget (hG.uniquePath a.1 c.1).length le_rfl hle
  rw [Walk.getVert_length] at heq
  rw [heq]
  exact Walk.getVert_mem_support _ _

/-- Every surviving vertex in `suppressDegTwo G` keeps its exact neighbor-set cardinality. -/
theorem ncard_neighborSet_suppressDegTwo [Finite W] (hG : G.IsTree)
    (a : {v : W | (G.neighborSet v).ncard ≠ 2}) :
    ((suppressDegTwo G).neighborSet a).ncard = (G.neighborSet a.1).ncard := by
  let f : (suppressDegTwo G).neighborSet a → G.neighborSet a.1 := fun b ↦
    ⟨(hG.uniquePath a.1 b.1.1).snd, by
      have hne : a.1 ≠ b.1.1 := fun h ↦ b.2.ne (Subtype.ext h)
      exact (isTree_mem_sector_snd_uniquePath hG hne).1⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h
      have hsnd : (hG.uniquePath a.1 b₁.1.1).snd = (hG.uniquePath a.1 b₂.1.1).snd :=
        congrArg Subtype.val h
      have hw : G.Adj a.1 (hG.uniquePath a.1 b₁.1.1).snd :=
        (isTree_mem_sector_snd_uniquePath hG (fun h' ↦ b₁.2.ne (Subtype.ext h'))).1
      obtain ⟨c, -, huniq⟩ := existsUnique_degTwo_chain hG a hw
      have h1 := huniq b₁.1 ⟨b₁.2, rfl⟩
      have h2 := huniq b₂.1 ⟨b₂.2, hsnd.symm⟩
      exact Subtype.ext (h1.trans h2.symm)
    · intro w
      obtain ⟨b, ⟨hadj, hsnd⟩, -⟩ := existsUnique_degTwo_chain hG a w.2
      exact ⟨⟨b, hadj⟩, Subtype.ext hsnd⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
  rwa [Set.ncard_def, Set.ncard_def]

/-- Expanding a walk in `suppressDegTwo G` into the underlying walk in `G`. -/
private noncomputable def expandSuppressWalk (hG : G.IsTree) :
    ∀ {a b : {v : W | (G.neighborSet v).ncard ≠ 2}},
      (suppressDegTwo G).Walk a b → G.Walk a.1 b.1
  | _, _, Walk.nil => Walk.nil
  | a, _, Walk.cons (v := c) _ rest => (hG.uniquePath a.1 c.1).append (expandSuppressWalk hG rest)

/-- Length of an expanded walk is strictly positive when the compressed walk is nonempty. -/
private theorem length_expandSuppressWalk_pos (hG : G.IsTree)
    {a b : {v : W | (G.neighborSet v).ncard ≠ 2}} (q : (suppressDegTwo G).Walk a b)
    (hq : 0 < q.length) :
    0 < (expandSuppressWalk hG q).length := by
  cases q with
  | nil => simp at hq
  | cons hadj rest =>
    dsimp only [expandSuppressWalk]
    rw [Walk.length_append, hG.uniquePath_length_eq_dist]
    have hpos : 0 < G.dist a.1 _ :=
      hG.connected.pos_dist_of_ne (fun h ↦ hadj.ne (Subtype.ext h))
    omega

/-- Helper: if `p` is a path of length `≥ 1` and `q` is a walk starting at `p`'s end with no
immediate backtracking inside `p`, inside `q`, or at the junction, then `p.append q` has no
immediate backtracking. -/
private theorem no_backtrack_append {a b c : W} (p : G.Walk a b) (q : G.Walk b c)
    (hp : p.IsPath) (hplen : 1 ≤ p.length)
    (hq : ∀ k, k + 2 ≤ q.length → q.getVert k ≠ q.getVert (k + 2))
    (hjunc : 1 ≤ q.length → p.getVert (p.length - 1) ≠ q.getVert 1) :
    ∀ k, k + 2 ≤ (p.append q).length → (p.append q).getVert k ≠ (p.append q).getVert (k + 2) := by
  intro k hk
  rw [Walk.length_append] at hk
  by_cases h1 : k + 2 ≤ p.length
  · have hl : (p.append q).getVert k = p.getVert k := by
      rw [Walk.getVert_append, ite_eq_left_iff]
      intro h; omega
    have hr : (p.append q).getVert (k + 2) = p.getVert (k + 2) := by
      rw [Walk.getVert_append]
      split_ifs with hlt
      · rfl
      · have heq : k + 2 = p.length := by omega
        rw [heq, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]
    rw [hl, hr]
    intro heq
    have hnd := hp.support_nodup
    have e1 : p.support[k]'(by rw [Walk.length_support]; omega) = p.getVert k :=
      (Walk.getVert_eq_support_getElem p (by omega)).symm
    have e2 : p.support[k + 2]'(by rw [Walk.length_support]; omega) = p.getVert (k + 2) :=
      (Walk.getVert_eq_support_getElem p h1).symm
    have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (heq.trans e2.symm))
    omega
  · by_cases h2 : p.length ≤ k
    · have hl : (p.append q).getVert k = q.getVert (k - p.length) := by
        rw [Walk.getVert_append]
        split_ifs with hlt
        · omega
        · rfl
      have hr : (p.append q).getVert (k + 2) = q.getVert (k + 2 - p.length) := by
        rw [Walk.getVert_append]
        split_ifs with hlt
        · omega
        · rfl
      rw [hl, hr, show k + 2 - p.length = (k - p.length) + 2 by omega]
      exact hq (k - p.length) (by omega)
    · have hkeq : k = p.length - 1 := by omega
      subst hkeq
      have hl : (p.append q).getVert (p.length - 1) = p.getVert (p.length - 1) := by
        rw [Walk.getVert_append]
        split_ifs with hlt
        · rfl
        · omega
      have hr : (p.append q).getVert (p.length - 1 + 2) = q.getVert 1 := by
        rw [Walk.getVert_append]
        split_ifs with hlt
        · omega
        · rw [show p.length - 1 + 2 - p.length = 1 by omega]
      rw [hl, hr]
      exact hjunc (by omega)

/-- The first step of `expandSuppressWalk hG (Walk.cons h rest)` is
`(hG.uniquePath a.1 c.1).snd`. -/
private theorem getVert_one_expandSuppressWalk (hG : G.IsTree)
    {a c b : {v : W | (G.neighborSet v).ncard ≠ 2}} (h : (suppressDegTwo G).Adj a c)
    (rest : (suppressDegTwo G).Walk c b) :
    (expandSuppressWalk hG (Walk.cons h rest)).getVert 1 = (hG.uniquePath a.1 c.1).snd := by
  dsimp only [expandSuppressWalk]
  have h1 : 1 ≤ (hG.uniquePath a.1 c.1).length := by
    rw [hG.uniquePath_length_eq_dist]
    exact hG.connected.pos_dist_of_ne (fun heq ↦ h.ne (Subtype.ext heq))
  rw [Walk.getVert_append]
  split_ifs with hlt
  · rfl
  · have hlen1 : (hG.uniquePath a.1 c.1).length = 1 := by omega
    rw [show 1 - (hG.uniquePath a.1 c.1).length = 0 by omega, Walk.getVert_zero]
    have hsnd : (hG.uniquePath a.1 c.1).snd =
        (hG.uniquePath a.1 c.1).getVert (hG.uniquePath a.1 c.1).length := by
      rw [hlen1]
    rw [hsnd, Walk.getVert_length]

/-- Expanding a walk in `suppressDegTwo G` without immediate backtracking yields a walk in `G`
without immediate backtracking. -/
private theorem no_backtrack_expandSuppressWalk [Finite W] (hG : G.IsTree)
    {a b : {v : W | (G.neighborSet v).ncard ≠ 2}} (q : (suppressDegTwo G).Walk a b)
    (hq : ∀ k, k + 2 ≤ q.length → q.getVert k ≠ q.getVert (k + 2)) :
    ∀ k, k + 2 ≤ (expandSuppressWalk hG q).length →
      (expandSuppressWalk hG q).getVert k ≠ (expandSuppressWalk hG q).getVert (k + 2) := by
  induction q with
  | nil => intro k hk; simp [expandSuppressWalk] at hk
  | @cons a c b h rest ih =>
    dsimp only [expandSuppressWalk]
    have hrest : ∀ k, k + 2 ≤ rest.length → rest.getVert k ≠ rest.getVert (k + 2) := by
      intro k hk
      exact hq (k + 1) (by simp only [Walk.length_cons]; omega)
    have h1 : 1 ≤ (hG.uniquePath a.1 c.1).length := by
      rw [hG.uniquePath_length_eq_dist]
      exact hG.connected.pos_dist_of_ne (fun heq ↦ h.ne (Subtype.ext heq))
    refine no_backtrack_append (hG.uniquePath a.1 c.1) (expandSuppressWalk hG rest)
      (hG.uniquePath_isPath a.1 c.1) h1 (ih hrest) ?_
    intro hlen
    cases rest with
    | nil => simp [expandSuppressWalk] at hlen
    | @cons _ d _ hcd rest' =>
      rw [getVert_one_expandSuppressWalk hG hcd rest']
      have hne_ad : a ≠ d := by
        simpa using hq 0 (by simp)
      have hpenult : (hG.uniquePath a.1 c.1).getVert ((hG.uniquePath a.1 c.1).length - 1) =
          (hG.uniquePath c.1 a.1).snd := by
        rw [← hG.uniquePath_reverse a.1 c.1]
        have := Walk.getVert_reverse (hG.uniquePath a.1 c.1) 1
        simp [Walk.snd]
      rw [hpenult]
      intro hsnd_eq
      have hwa : G.Adj c.1 (hG.uniquePath c.1 a.1).snd :=
        (isTree_mem_sector_snd_uniquePath hG (fun heq ↦ h.ne (Subtype.ext heq.symm))).1
      obtain ⟨e, -, huniq⟩ := existsUnique_degTwo_chain hG c hwa
      have hae := huniq a ⟨h.symm, rfl⟩
      have hde := huniq d ⟨hcd, hsnd_eq.symm⟩
      exact hne_ad (hae.trans hde.symm)

/-- Constructing a path in `suppressDegTwo G` between any two surviving vertices `a, b` whose
support is precisely `{v | v.1 ∈ (hG.uniquePath a.1 b.1).support}`. -/
private theorem exists_path_suppressDegTwo [Finite W] (hG : G.IsTree)
    (a b : {v : W | (G.neighborSet v).ncard ≠ 2}) :
    ∃ q : (suppressDegTwo G).Walk a b, q.IsPath ∧
      ∀ v, v ∈ q.support ↔ v.1 ∈ (hG.uniquePath a.1 b.1).support := by
  suffices h : ∀ d : ℕ, ∀ a b : {v : W | (G.neighborSet v).ncard ≠ 2},
      G.dist a.1 b.1 = d →
      ∃ q : (suppressDegTwo G).Walk a b, q.IsPath ∧
        ∀ v, v ∈ q.support ↔ v.1 ∈ (hG.uniquePath a.1 b.1).support from
    h (G.dist a.1 b.1) a b rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hdist
    by_cases hab : a = b
    · subst hab
      refine ⟨Walk.nil, Walk.IsPath.nil, fun v ↦ ?_⟩
      simp [Subtype.ext_iff]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      obtain ⟨hadj, -⟩ := isTree_mem_sector_snd_uniquePath hG hne
      obtain ⟨c, ⟨hac, hcsnd⟩, -⟩ := existsUnique_degTwo_chain hG a hadj
      have hcmem : c.1 ∈ (hG.uniquePath a.1 b.1).support :=
        mem_uniquePath_of_suppressDegTwo_adj hG hab hac hcsnd
      have hdist_add := hG.dist_add_dist_eq_of_mem_uniquePath_support hcmem
      have hpos_ac : 0 < G.dist a.1 c.1 :=
        hG.connected.pos_dist_of_ne (fun h ↦ hac.ne (Subtype.ext h))
      obtain ⟨q', hq'path, hq'supp⟩ := ih (G.dist c.1 b.1) (by omega) c b rfl
      have hanot : a ∉ q'.support := by
        intro hamem
        have hma : a.1 ∈ (hG.uniquePath c.1 b.1).support := (hq'supp a).mp hamem
        have hda := hG.dist_add_dist_eq_of_mem_uniquePath_support hma
        rw [SimpleGraph.dist_comm (u := c.1) (v := a.1)] at hda
        omega
      refine ⟨Walk.cons hac q', Walk.IsPath.cons hq'path hanot, fun v ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons, hq'supp v]
      have happ := hG.uniquePath_append_of_mem_support hcmem
      rw [← happ, Walk.mem_support_append_iff]
      constructor
      · rintro (rfl | hv)
        · exact Or.inl (Walk.start_mem_support _)
        · exact Or.inr hv
      · rintro (hv | hv)
        · obtain ⟨-, p, hp, hdeg⟩ := suppressDegTwo_adj.mp hac
          have hpeq : p = hG.uniquePath a.1 c.1 := hG.uniquePath_eq_of_isPath hp
          subst hpeq
          by_cases hva : v.1 = a.1
          · exact Or.inl (Subtype.ext hva)
          · by_cases hvc : v.1 = c.1
            · exact Or.inr (hvc ▸ Walk.start_mem_support _)
            · exact (v.2 (hdeg v.1 hv hva hvc)).elim
        · exact Or.inr hv

/-- Suppressing all degree-`2` vertices of a finite tree produces a tree. -/
theorem isTree_suppressDegTwo [Finite W] (hG : G.IsTree) : (suppressDegTwo G).IsTree := by
  have hne : Nonempty {v : W | (G.neighborSet v).ncard ≠ 2} := by
    classical
    let _ : Fintype W := Fintype.ofFinite W
    obtain ⟨r⟩ := hG.connected.nonempty
    obtain ⟨m, -, hmax⟩ := Finset.univ.exists_max_image (fun z ↦ G.dist r z)
      ⟨r, Finset.mem_univ r⟩
    by_cases hmr : m = r
    · have hcard : (G.neighborSet r).ncard = 0 := by
        have hset : G.neighborSet r = ∅ := by
          ext z
          simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          intro hrz
          have hle := hmax z (Finset.mem_univ z)
          rw [hmr, dist_self] at hle
          have hpos := hG.connected.pos_dist_of_ne hrz.ne
          omega
        rw [hset, Set.ncard_empty]
      exact ⟨⟨r, by rw [Set.mem_ofPred_eq, hcard]; omega⟩⟩
    · have hmdeg : (G.neighborSet m).ncard = 1 := by
        have hset : G.neighborSet m = {hG.treeParent r m} := by
          ext z
          simp only [mem_neighborSet, Set.mem_singleton_iff]
          constructor
          · intro hmz
            rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hmz with hch | hpar
            · exfalso
              have hle := hmax z (Finset.mem_univ z)
              have hd := (hG.isChild_iff_adj_and_dist_eq.mp hch).2
              omega
            · exact (hG.treeParent_eq_iff hmr).mpr hpar |>.symm
          · rintro rfl
            exact (hG.adj_treeParent hmr).symm
        rw [hset, Set.ncard_singleton]
      exact ⟨⟨m, by rw [Set.mem_ofPred_eq, hmdeg]; omega⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun u p hp ↦ ?_⟩
  · obtain ⟨q, -, -⟩ := exists_path_suppressDegTwo hG a b
    exact ⟨q⟩
  · have hnb : ∀ k, k + 2 ≤ p.length → p.getVert k ≠ p.getVert (k + 2) := by
      intro k hk heq
      have htail : p.support.tail.Nodup := hp.support_nodup
      have hlen3 : 3 ≤ p.length := hp.three_le_length
      have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
      by_cases hlast : k + 2 = p.length
      · have h0 : p.getVert 0 = p.getVert (k + 2) := by
          rw [Walk.getVert_zero, hlast, Walk.getVert_length]
        have heq0 : p.getVert k = u := (heq.trans h0.symm).trans (Walk.getVert_zero p)
        have h1 : p.support.tail[k - 1]'(by rw [List.length_tail, hlen_supp]; omega) =
            p.getVert k := by
          rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega),
            show k - 1 + 1 = k by omega]
        have h2 : p.support.tail[p.length - 1]'(by rw [List.length_tail, hlen_supp]; omega) =
            u := by
          rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega),
            show p.length - 1 + 1 = p.length by omega, Walk.getVert_length]
        have := (List.Nodup.getElem_inj_iff htail).mp (h1.trans (heq0.trans h2.symm))
        omega
      · by_cases hk0 : k = 0
        · subst hk0
          have h1 : p.support.tail[1]'(by rw [List.length_tail, hlen_supp]; omega) =
              p.getVert 2 := by
            rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega)]
          have h2 : p.support.tail[p.length - 1]'(by rw [List.length_tail, hlen_supp]; omega) =
              p.getVert 0 := by
            rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega),
              show p.length - 1 + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
          have := (List.Nodup.getElem_inj_iff htail).mp (h1.trans (heq.symm.trans h2.symm))
          omega
        · have h1 : p.support.tail[k - 1]'(by rw [List.length_tail, hlen_supp]; omega) =
              p.getVert k := by
            rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega),
              show k - 1 + 1 = k by omega]
          have h2 : p.support.tail[k + 1]'(by rw [List.length_tail, hlen_supp]; omega) =
              p.getVert (k + 2) := by
            rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega),
              show k + 1 + 1 = k + 2 by omega]
          have := (List.Nodup.getElem_inj_iff htail).mp (h1.trans (heq.trans h2.symm))
          omega
    have hpos := length_expandSuppressWalk_pos hG p (by have := hp.three_le_length; omega)
    obtain ⟨k, hk, hbt⟩ := isTree_exists_backtrack_of_closed_walk hG (expandSuppressWalk hG p) hpos
    exact no_backtrack_expandSuppressWalk hG p hnb k hk hbt

/-- The unique path between `a` and `b` in `suppressDegTwo G` visits precisely the surviving
vertices of the unique path between `a.1` and `b.1` in `G`. -/
theorem mem_support_uniquePath_suppressDegTwo_iff [Finite W] (hG : G.IsTree)
    (a b v : {v : W | (G.neighborSet v).ncard ≠ 2}) :
    v ∈ ((isTree_suppressDegTwo hG).uniquePath a b).support ↔
      v.1 ∈ (hG.uniquePath a.1 b.1).support := by
  obtain ⟨q, hqpath, hqsupp⟩ := exists_path_suppressDegTwo hG a b
  have hqeq : q = (isTree_suppressDegTwo hG).uniquePath a b :=
    (isTree_suppressDegTwo hG).uniquePath_eq_of_isPath hqpath
  rw [← hqeq]
  exact hqsupp v

end SuppressDegTwo

/-! ### 4. Restricted Phylogenetic Trees and Full-Leaf Isomorphism -/

section RestrictionPhylo

variable {X : Type u}

/-- When `Y ⊆ X` has at least two taxa, the restriction `T.restrict Y` is itself a
`BinaryPhyloTree Y`. -/
@[expose]
noncomputable def BinaryPhyloTree.restrictPhylo (T : BinaryPhyloTree X) (Y : Set X)
    (hY : Y.Nontrivial) : BinaryPhyloTree Y where
  V := {v : (T.subtree Y).verts | ((T.subtree Y).coe.neighborSet v).ncard ≠ 2}
  graph := T.restrict Y
  isTernary := by
    have := T.finite_V
    have hTr := (T.isSubtree_subtree hY.nonempty).isTree
    rw [T.restrict_eq_suppressDegTwo Y, isTernaryTree_iff]
    refine ⟨inferInstance, isTree_suppressDegTwo hTr, fun v ↦ ?_⟩
    rw [ncard_neighborSet_suppressDegTwo hTr v]
    by_cases hmem : v.1.1 ∈ T.leaf '' Y
    · obtain ⟨x, hx, hxv⟩ := hmem
      have hv_eq : v.1 = ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩ := Subtype.ext hxv.symm
      rw [hv_eq]
      exact Or.inl (T.ncard_neighborSet_subtree_leaf hY hx)
    · rcases T.ncard_neighborSet_subtree_of_notMem_leaf hY.nonempty v.1.2 hmem with h2 | h3
      · exact (v.2 h2).elim
      · exact Or.inr h3
  leaf :=
    ⟨fun x ↦ T.restrictLeaf Y x.1 x.2, fun x y h ↦ by
      have hval : (T.restrictLeaf Y x.1 x.2).1.1 = (T.restrictLeaf Y y.1 y.2).1.1 :=
        congrArg (fun z ↦ z.1.1) h
      rw [BinaryPhyloTree.restrictLeaf_val, BinaryPhyloTree.restrictLeaf_val] at hval
      exact Subtype.ext (T.leaf.injective hval)⟩
  range_leaf := by
    have := T.finite_V
    have hTr := (T.isSubtree_subtree hY.nonempty).isTree
    ext v
    change v ∈ Set.range (fun x : Y ↦ T.restrictLeaf Y x.1 x.2) ↔
      ((T.restrict Y).neighborSet v).ncard = 1
    rw [T.restrict_eq_suppressDegTwo Y, ncard_neighborSet_suppressDegTwo hTr v]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hv_eq : (T.restrictLeaf Y x hx).1 = ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩ :=
        Subtype.ext (T.restrictLeaf_val Y x hx)
      rw [hv_eq]
      exact T.ncard_neighborSet_subtree_leaf hY hx
    · intro h1
      by_cases hmem : v.1.1 ∈ T.leaf '' Y
      · obtain ⟨x, hx, hxv⟩ := hmem
        refine ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext ?_)⟩
        rw [BinaryPhyloTree.restrictLeaf_val]
        exact hxv
      · rcases T.ncard_neighborSet_subtree_of_notMem_leaf hY.nonempty v.1.2 hmem with h2 | h3
        · exact absurd (h1.symm.trans h2) (by decide)
        · exact absurd (h1.symm.trans h3) (by decide)

/-- For `Y.Nontrivial`, two trees satisfy `T₁.RestrictIso T₂ Y` iff their restricted
`BinaryPhyloTree Y` objects are isomorphic. -/
theorem BinaryPhyloTree.restrictIso_iff_isIso_restrictPhylo (T₁ T₂ : BinaryPhyloTree X)
    {Y : Set X} (hY : Y.Nontrivial) :
    T₁.RestrictIso T₂ Y ↔ (T₁.restrictPhylo Y hY).IsIso (T₂.restrictPhylo Y hY) := by
  rw [BinaryPhyloTree.restrictIso_iff, BinaryPhyloTree.isIso_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, fun x ↦ hφ x.1 x.2⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, fun x hx ↦ hφ ⟨x, hx⟩⟩

/-- Canonical graph isomorphism `T.restrict Set.univ ≃g T.graph` sending each restricted leaf
to `T.leaf x`. -/
noncomputable def BinaryPhyloTree.restrictUnivIso (T : BinaryPhyloTree X) :
    T.restrict Set.univ ≃g T.graph := by
  have hdeg : ∀ v : (T.subtree Set.univ).verts,
      ((T.subtree Set.univ).coe.neighborSet v).ncard = (T.graph.neighborSet v.1).ncard := by
    intro v
    have hbij : Function.Bijective (fun w : (T.subtree Set.univ).coe.neighborSet v ↦
        (⟨w.1.1, (T.subtree Set.univ).adj_sub w.2⟩ : T.graph.neighborSet v.1)) := by
      refine ⟨fun a b h ↦ ?_, fun w ↦ ?_⟩
      · have hval : a.1.1 = b.1.1 := congrArg (fun z : T.graph.neighborSet v.1 ↦ z.1) h
        exact Subtype.ext (Subtype.ext hval)
      · have hw : w.1 ∈ (T.subtree Set.univ).verts := T.mem_subtree_univ_verts w.1
        have hadj : (T.subtree Set.univ).Adj v.1 w.1 :=
          (T.subtree_adj_iff ⟨T.nonempty_X.some, Set.mem_univ _⟩).mpr ⟨v.2, hw, w.2⟩
        exact ⟨⟨⟨w.1, hw⟩, hadj⟩, rfl⟩
    have := Nat.card_congr (Equiv.ofBijective _ hbij)
    rwa [Set.ncard_def, Set.ncard_def]
  have hno2 : ∀ v : (T.subtree Set.univ).verts,
      ((T.subtree Set.univ).coe.neighborSet v).ncard ≠ 2 := by
    intro v
    rw [hdeg v]
    rcases T.isTernary.ncard_neighborSet v.1 with h1 | h3 <;> omega
  refine
    { toFun := fun v ↦ v.1.1
      invFun := fun v ↦ ⟨⟨v, T.mem_subtree_univ_verts v⟩, hno2 _⟩
      left_inv := fun v ↦ rfl
      right_inv := fun v ↦ rfl
      map_rel_iff' := ?_ }
  have hneU : (Set.univ : Set X).Nonempty := ⟨T.nonempty_X.some, Set.mem_univ _⟩
  intro a b
  simp only [Equiv.coe_fn_mk, T.restrict_eq_suppressDegTwo Set.univ, suppressDegTwo_adj]
  constructor
  · intro hab
    have hne : a.1 ≠ b.1 := fun h ↦ hab.ne (congrArg Subtype.val h)
    have hadj : (T.subtree Set.univ).coe.Adj a.1 b.1 :=
      (T.subtree_adj_iff hneU).mpr ⟨a.1.2, b.1.2, hab⟩
    refine ⟨fun h ↦ hne (congrArg Subtype.val h),
      Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hne]), ?_⟩
    intro w hw hwa hwb
    rw [Walk.support_cons, Walk.support_nil] at hw
    rcases List.mem_cons.mp hw with hwa' | hw'
    · exact (hwa hwa').elim
    · rcases List.mem_cons.mp hw' with hwb' | hnil
      · exact (hwb hwb').elim
      · exact absurd hnil (List.not_mem_nil)
  · rintro ⟨hne, p, hp, hw⟩
    generalize ha : a.1 = a' at p hp hw
    generalize hb : b.1 = b' at p hp hw
    cases p with
    | nil => exact (hne (Subtype.ext (ha.trans hb.symm))).elim
    | @cons _ c _ hac rest =>
      cases rest with
      | nil => exact (T.subtree Set.univ).adj_sub hac
      | @cons _ d _ hcd rest' =>
        exfalso
        have hca : c ≠ a' := hac.ne'
        have hcb : c ≠ b' := by
          intro h
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.2.1 (h ▸ Walk.end_mem_support rest')
        exact hno2 c (hw c (by simp) hca hcb)

/-- Two binary phylogenetic trees have isomorphic restrictions on `Set.univ` iff they are
isomorphic. -/
theorem BinaryPhyloTree.restrictIso_univ_iff (T₁ T₂ : BinaryPhyloTree X) :
    T₁.RestrictIso T₂ Set.univ ↔ T₁.IsIso T₂ := by
  rw [BinaryPhyloTree.restrictIso_iff, BinaryPhyloTree.isIso_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨T₁.restrictUnivIso.symm.trans (φ.trans T₂.restrictUnivIso), fun x ↦ ?_⟩
    have h1 : T₁.restrictUnivIso.symm (T₁.leaf x) =
        T₁.restrictLeaf Set.univ x (Set.mem_univ x) := by
      apply Subtype.ext; apply Subtype.ext
      change T₁.leaf x = (T₁.restrictLeaf Set.univ x (Set.mem_univ x)).1.1
      rw [BinaryPhyloTree.restrictLeaf_val]
    have h2 : T₂.restrictUnivIso (T₂.restrictLeaf Set.univ x (Set.mem_univ x)) = T₂.leaf x := by
      change (T₂.restrictLeaf Set.univ x (Set.mem_univ x)).1.1 = T₂.leaf x
      rw [BinaryPhyloTree.restrictLeaf_val]
    simp only [RelIso.trans_apply, h1, hφ x (Set.mem_univ x), h2]
  · rintro ⟨φ, hφ⟩
    refine ⟨T₁.restrictUnivIso.trans (φ.trans T₂.restrictUnivIso.symm), fun x hx ↦ ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change φ (T₁.restrictUnivIso (T₁.restrictLeaf Set.univ x hx)) =
      (T₂.restrictLeaf Set.univ x hx).1.1
    have h1 : T₁.restrictUnivIso (T₁.restrictLeaf Set.univ x hx) = T₁.leaf x := by
      change (T₁.restrictLeaf Set.univ x hx).1.1 = T₁.leaf x
      rw [BinaryPhyloTree.restrictLeaf_val]
    rw [h1, BinaryPhyloTree.restrictLeaf_val]
    exact hφ x

end RestrictionPhylo

end Papers.arxiv_2409_08440
