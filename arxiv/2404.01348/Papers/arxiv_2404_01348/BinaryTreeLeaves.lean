module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David J. Aldous and Shi Feng,
"Markov chains and mappings of distributions on compact spaces", arXiv:2404.01348 (v1),
https://arxiv.org/abs/2404.01348v1. Original paper copyright (c) 2024 David J. Aldous and Shi Feng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2404_01348.CaseKEqTwo
public import Papers.arxiv_2404_01348.Stationarity

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Non-Existence of Non-Omnipresent Invariant Distributions on Binary Tree Leaves

This module formalizes Section 6 of David J. Aldous and Shi Feng, *Markov
chains and mappings of distributions on compact spaces* (`arXiv:2404.01348v1`), establishing that
on a finite binary tree leaf (BTL) metric space with at least three leaves and pairwise distinct
leaf distances, there is no probability distribution invariant under $K^{\theta, 1, 2}$
($\pi_{1,2}$) having full support, and hence no invariant distribution other than the omnipresent
one-point and uniform two-point distributions.

## Main declarations

- `Papers.arxiv_2404_01348.treePathDist`: weighted geodesic path distance between vertices of a
  tree `G` with positive symmetric edge weights `w`.
- `Papers.arxiv_2404_01348.treeMetricSpace`: the induced `MetricSpace V` structure on a tree
  with positive symmetric edge weights.
- `Papers.arxiv_2404_01348.TreeLeaf`: the subtype `{v : V // G.degree v = 1}` of degree-1 leaves.
- `Papers.arxiv_2404_01348.IsBinaryTree`: predicate stating that every vertex of `G` has degree
  `1` or `3`.
- `Papers.arxiv_2404_01348.HasDistinctLeafDistances`: condition `\eqref{distinct}` requiring
  distinct unordered pairs of leaves to have distinct path distances.
- `Papers.arxiv_2404_01348.exists_leaf_gt_half_or_centroid_of_fullSupport`: the centroid lemma
  (Section 6), asserting that for any full-support probability distribution `θ` on `TreeLeaf G`
  (`3 ≤ Fintype.card (TreeLeaf G)`), either some single leaf has `θ`-mass `> 1 / 2` or some
  branchpoint partitions `TreeLeaf G` into three leaf sectors each of mass in `(0, 1 / 2]`.
- `Papers.arxiv_2404_01348.no_fullSupport_finTwo_zero_invariant_of_btl`: Theorem `\ref{Conj}`,
  ruling out full-support $\pi_{1,2}$-invariant probability measures on BTL spaces with
  `3 ≤ Fintype.card (TreeLeaf G)` and distinct leaf distances.
- `Papers.arxiv_2404_01348.btlThreeStar_exists`: non-vacuity witness constructing an explicit
  3-leaf binary tree with edge weights `1, 2, 3` satisfying `IsBinaryTree` and
  `HasDistinctLeafDistances`.

## Source correspondence

`main.tex` (Section 6):
- Lines 607–615 (, Eq. `\eqref{distinct}`): BTL space and distinct leaf distances.
- Lines 616–622: characterization of invariant distributions as omnipresent ones.
- Lines 623–627: Theorem asserting non-existence of full-support invariant
  distributions for $k = 2$.
- Lines 641–646: inline centroid Lemma (repaired to require full support so every sector has
  strictly positive mass).
- Lines 647–713: proof of Theorem `\ref{Conj}` via Case (i) (`θ(s₀) > 1/2`) and Case (ii)
  (centroid branchpoint and 12-case distance comparison).

## Formalization Notes

None (the inline centroid Lemma at `main.tex:641–646` tacitly requires full support so each
sector satisfies `0 < θ(Aᵢ)` as used in Case (ii) at `main.tex:704–712`; this is made explicit in
`exists_leaf_gt_half_or_centroid_of_fullSupport`).
-/

public section

open MeasureTheory Set Filter ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_01348

/-! ### Weighted Tree Path Metric and Binary Tree Leaves -/

section TreeMetric

variable {V : Type*} {G : SimpleGraph V}

/-- The weighted geodesic path distance between `u` and `v` in a tree `G` with edge weights `w`,
defined as the sum of `w d.fst d.snd` along the darts of `hG.uniquePath u v`. -/
@[expose] noncomputable def treePathDist (hG : G.IsTree) (w : V → V → ℝ) (u v : V) : ℝ :=
  (((hG.uniquePath u v).darts).map fun d ↦ w d.fst d.snd).sum

/-- Definitional unfolding of `treePathDist`. -/
theorem treePathDist_def (hG : G.IsTree) (w : V → V → ℝ) (u v : V) :
    treePathDist hG w u v = (((hG.uniquePath u v).darts).map fun d ↦ w d.fst d.snd).sum := rfl

@[simp]
theorem treePathDist_self (hG : G.IsTree) (w : V → V → ℝ) (u : V) :
    treePathDist hG w u u = 0 := by
  simp [treePathDist]

theorem treePathDist_comm (hG : G.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u) (u v : V) :
    treePathDist hG w u v = treePathDist hG w v u := by
  rw [treePathDist_def, treePathDist_def, ← hG.uniquePath_reverse u v, Walk.darts_reverse,
    List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ ↦ ?_
  exact hw_symm d.fst d.snd

theorem treePathDist_nonneg (hG : G.IsTree) (w : V → V → ℝ)
    (hw_pos : ∀ u v, G.Adj u v → 0 < w u v) (u v : V) :
    0 ≤ treePathDist hG w u v := by
  rw [treePathDist_def]
  refine List.sum_nonneg fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
  exact (hw_pos d.fst d.snd d.adj).le

theorem eq_of_treePathDist_eq_zero (hG : G.IsTree) (w : V → V → ℝ)
    (hw_pos : ∀ u v, G.Adj u v → 0 < w u v) {u v : V}
    (h : treePathDist hG w u v = 0) : u = v := by
  by_contra hne
  have hpos : 0 < treePathDist hG w u v := by
    rw [treePathDist_def]
    generalize hp : hG.uniquePath u v = p
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj q =>
      simp only [Walk.darts_cons, List.map_cons, List.sum_cons]
      have h1 : 0 < w _ _ := hw_pos _ _ hadj
      have h2 : 0 ≤ (q.darts.map fun d ↦ w d.fst d.snd).sum := by
        refine List.sum_nonneg fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
        exact (hw_pos d.fst d.snd d.adj).le
      linarith
  linarith

theorem treePathDist_add_of_mem_support (hG : G.IsTree) (w : V → V → ℝ) {u v z : V}
    (hv : v ∈ (hG.uniquePath u z).support) :
    treePathDist hG w u v + treePathDist hG w v z = treePathDist hG w u z := by
  rw [treePathDist_def, treePathDist_def, treePathDist_def,
    ← hG.uniquePath_append_of_mem_support hv, Walk.darts_append, List.map_append, List.sum_append]

theorem treePathDist_triangle (hG : G.IsTree) (w : V → V → ℝ)
    (hw_pos : ∀ u v, G.Adj u v → 0 < w u v) (u v z : V) :
    treePathDist hG w u z ≤ treePathDist hG w u v + treePathDist hG w v z := by
  classical
  let q : G.Walk u z := (hG.uniquePath u v).append (hG.uniquePath v z)
  have hpath : hG.uniquePath u z = q.bypass :=
    (hG.uniquePath_eq_of_isPath q.bypass_isPath).symm
  have hsub : q.bypass.darts.Sublist q.darts := q.darts_bypass_sublist_darts
  have hsub_map : (q.bypass.darts.map fun d ↦ w d.fst d.snd).Sublist
      (q.darts.map fun d ↦ w d.fst d.snd) :=
    hsub.map _
  have hnonneg : ∀ x ∈ (q.darts.map fun d ↦ w d.fst d.snd), 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    exact (hw_pos d.fst d.snd d.adj).le
  have hsum_le := hsub_map.sum_le_sum hnonneg
  rw [treePathDist_def, hpath]
  refine hsum_le.trans_eq ?_
  simp [q, treePathDist_def, Walk.darts_append]

/-- The `MetricSpace V` structure induced by positive symmetric edge weights `w` on a tree `G`. -/
@[instance_reducible] noncomputable def treeMetricSpace (hG : G.IsTree) (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v) : MetricSpace V where
  dist := treePathDist hG w
  dist_self := treePathDist_self hG w
  dist_comm := treePathDist_comm hG w hw_symm
  dist_triangle := treePathDist_triangle hG w hw_pos
  eq_of_dist_eq_zero := eq_of_treePathDist_eq_zero hG w hw_pos

/-- The subtype of degree-`1` leaves of a finite simple graph `G`. -/
abbrev TreeLeaf (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Type _ :=
  {v : V // G.degree v = 1}

/-- A finite simple graph `G` is a binary tree (Section 6, Figure `\ref{Fig:BTL}`) if every vertex
has degree `1` (a leaf) or `3` (a branchpoint). -/
def IsBinaryTree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 1 ∨ G.degree v = 3

/-- Equation `\eqref{distinct}` (Section 6): distinct unordered pairs of leaves have distinct
geodesic path distances. -/
def HasDistinctLeafDistances (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsTree) (w : V → V → ℝ) : Prop :=
  ∀ (s₁ s₂ t₁ t₂ : TreeLeaf G), s₁ ≠ s₂ → t₁ ≠ t₂ →
    treePathDist hG w s₁.1 s₂.1 = treePathDist hG w t₁.1 t₂.1 →
    ({s₁, s₂} : Set (TreeLeaf G)) = {t₁, t₂}

end TreeMetric

/-! ### Branchpoints, Sectors, and the Centroid Lemma -/

section Centroid

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma exists_branchpoint (hG : G.IsTree) (hbin : IsBinaryTree G)
    (hcard : 3 ≤ Fintype.card (TreeLeaf G)) :
    ∃ v : V, G.degree v = 3 := by
  by_contra hno
  push Not at hno
  have hall1 : ∀ v : V, G.degree v = 1 := fun v ↦ (hbin v).resolve_right (hno v)
  have hsum_deg : ∑ v : V, G.degree v = Fintype.card V := by
    simp [hall1]
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hedge := hG.card_edgeFinset
  have hcardV_eq : Fintype.card V = Fintype.card (TreeLeaf G) := by
    rw [Fintype.card_subtype]
    simp [hall1]
  omega

private lemma sector_contains_leaf (hG : G.IsTree) {v c : V} (hadj : G.Adj v c) :
    ∃ s : TreeLeaf G, s.1 ∈ hG.sector v c := by
  classical
  let S_c : Finset V := Finset.univ.filter fun u ↦ u ∈ hG.sector v c
  have hc_mem : c ∈ S_c := by
    simp [S_c]
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image S_c (fun x ↦ G.dist v x) ⟨c, hc_mem⟩
  have hu_sec : u ∈ hG.sector v c := (Finset.mem_filter.mp hu_mem).2
  have huv_ne : u ≠ v := by
    intro h
    subst h
    exact hG.notMem_sector_of_isChild (o := u) (u := u) (v := c)
      ⟨hadj, hG.isAncestor_root u c⟩ hu_sec
  let p := hG.treeParent v u
  have hp_child : hG.IsChild v p u := hG.isChild_treeParent huv_ne
  have hdeg : G.degree u = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset u ⊆ {p} := by
      intro w hw
      rw [Finset.mem_singleton]
      have hadj_uw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp hadj_uw with hchild_w | hchild_u
      · exfalso
        have hw_sec : w ∈ hG.sector v c := hG.isAncestor_trans hu_sec hchild_w.isAncestor
        have hw_mem : w ∈ S_c := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_sec⟩
        have hle := hu_max w hw_mem
        have hdist_w := (hG.isChild_iff_adj_and_dist_eq.mp hchild_w).2
        omega
      · exact hchild_u.unique_parent hp_child
    have hp_mem : p ∈ G.neighborFinset u := (G.mem_neighborFinset u p).mpr hp_child.adj.symm
    have hcard_le := Finset.card_le_card hsub
    have hcard_pos := Finset.card_pos.mpr ⟨p, hp_mem⟩
    simp only [Finset.card_singleton] at hcard_le
    omega
  exact ⟨⟨u, hdeg⟩, hu_sec⟩

private lemma sector_leaf_eq_singleton_of_deg_one (hG : G.IsTree) {v c : V} (hadj : G.Adj v c)
    (hc1 : G.degree c = 1) :
    {s : TreeLeaf G | s.1 ∈ hG.sector v c} = {⟨c, hc1⟩} := by
  classical
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
  constructor
  · intro hs
    by_contra hne
    obtain ⟨d, ⟨hcd, _⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := v) (u := c) (v := s.1)).mp ⟨hs, hne⟩
    have hvc : hG.IsChild v v c := ⟨hadj, hG.isAncestor_root v c⟩
    have hdv_ne : d ≠ v := fun h ↦ hG.notMem_sector_of_isChild hvc (h ▸ hcd.isAncestor)
    have hsub : ({v, d} : Finset V) ⊆ G.neighborFinset c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hadj.symm
      · exact hcd.adj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hdv_ne.symm, SimpleGraph.card_neighborFinset_eq_degree, hc1] at hcard
    omega
  · rintro rfl
    exact hG.self_mem_sector v s.1

omit [Fintype V] [DecidableRel G.Adj] in
private lemma sector_step_eq (hG : G.IsTree) {v c d : V} (hvc : G.Adj v c) (hcd : G.Adj c d)
    (hdv : d ≠ v) :
    hG.sector c d = hG.sector v d := by
  have hchild_vc : hG.IsChild v v c := ⟨hvc, hG.isAncestor_root v c⟩
  have hchild_cd : hG.IsChild v c d := by
    rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp hcd with h1 | h2
    · exact h1
    · exact absurd (h2.unique_parent hchild_vc) hdv
  ext x
  simp only [IsTree.mem_sector_iff, IsTree.isAncestor_def]
  constructor
  · intro hdx
    have hv_not_mem : v ∉ (hG.uniquePath c x).support := by
      intro hv
      have hchild_cv : hG.IsChild c c v := ⟨hvc.symm, hG.isAncestor_root c v⟩
      have hchild_cd' : hG.IsChild c c d := ⟨hcd, hG.isAncestor_root c d⟩
      exact Set.disjoint_left.mp
        (hG.disjoint_sector_of_isChild_ne hchild_cv hchild_cd' hdv.symm) hv hdx
    have hpath : (Walk.cons hvc (hG.uniquePath c x)).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hvc (hG.uniquePath c x)).mpr
        ⟨hG.uniquePath_isPath c x, hv_not_mem⟩
    rw [← hG.uniquePath_eq_of_isPath hpath, Walk.support_cons]
    exact List.mem_cons_of_mem v hdx
  · intro hdx
    have hcx : c ∈ (hG.uniquePath v x).support :=
      hG.isAncestor_trans hchild_cd.isAncestor hdx
    have h_app : (hG.uniquePath v c).append (hG.uniquePath c x) = hG.uniquePath v x :=
      hG.uniquePath_append_of_mem_support hcx
    have h_d_app : d ∈ ((hG.uniquePath v c).append (hG.uniquePath c x)).support := by
      rw [h_app]; exact hdx
    rcases (Walk.mem_support_append_iff _ _).mp h_d_app with hd_vc | hd_cx
    · have hvc_path : hG.uniquePath v c = Walk.cons hvc Walk.nil :=
        (hG.uniquePath_eq_of_isPath ((SimpleGraph.Walk.cons_isPath_iff hvc Walk.nil).mpr
          ⟨Walk.IsPath.nil, by simp [hvc.ne]⟩)).symm
      rw [hvc_path, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hd_vc
      rcases hd_vc with rfl | rfl
      · exact absurd rfl hdv
      · exact absurd rfl hcd.ne.symm
    · exact hd_cx

private lemma sector_step_compl [DecidableEq V] (hG : G.IsTree) {v c d₁ d₂ : V}
    (hvc : G.Adj v c) (hd₁ : G.Adj c d₁) (hd₂ : G.Adj c d₂)
    (h12 : d₁ ≠ d₂) (h1v : d₁ ≠ v) (h2v : d₂ ≠ v)
    (hneigh : G.neighborFinset c = {v, d₁, d₂}) :
    hG.sector c v = (hG.sector v c)ᶜ := by
  classical
  have hchild_cv : hG.IsChild c c v := ⟨hvc.symm, hG.isAncestor_root c v⟩
  have hchild_cd1 : hG.IsChild c c d₁ := ⟨hd₁, hG.isAncestor_root c d₁⟩
  have hchild_cd2 : hG.IsChild c c d₂ := ⟨hd₂, hG.isAncestor_root c d₂⟩
  have huniv : insert c (hG.sector c v ∪ hG.sector c d₁ ∪ hG.sector c d₂) = Set.univ := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hxc : x = c
    · exact Or.inl hxc
    · right
      obtain ⟨u, ⟨hcu, hxu⟩, -⟩ :=
        (hG.mem_sector_ne_iff_existsUnique_child (o := c) (u := c) (v := x)).mp
          ⟨hG.isAncestor_root c x, hxc⟩
      have hu_mem : u ∈ G.neighborFinset c := (G.mem_neighborFinset c u).mpr hcu.adj
      rw [hneigh, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl | rfl
      · exact Or.inl (Or.inl hxu)
      · exact Or.inl (Or.inr hxu)
      · exact Or.inr hxu
  have hdisj1 : Disjoint (hG.sector c v) (hG.sector c d₁) :=
    hG.disjoint_sector_of_isChild_ne hchild_cv hchild_cd1 h1v.symm
  have hdisj2 : Disjoint (hG.sector c v) (hG.sector c d₂) :=
    hG.disjoint_sector_of_isChild_ne hchild_cv hchild_cd2 h2v.symm
  have hdisj12 : Disjoint (hG.sector c d₁) (hG.sector c d₂) :=
    hG.disjoint_sector_of_isChild_ne hchild_cd1 hchild_cd2 h12
  have hsec_vc : hG.sector v c = insert c (hG.sector c d₁ ∪ hG.sector c d₂) := by
    rw [hG.sector_eq_insert_biUnion_children v c]
    congr 1
    ext x
    simp only [Set.mem_iUnion, IsTree.mem_children_iff, Set.mem_union]
    constructor
    · rintro ⟨u, hcu, hxu⟩
      have hu_mem : u ∈ G.neighborFinset c := (G.mem_neighborFinset c u).mpr hcu.adj
      rw [hneigh, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl | rfl
      · exfalso
        have hchild_vv : hG.IsChild u u c := ⟨hvc, hG.isAncestor_root u c⟩
        exact hG.notMem_sector_of_isChild hchild_vv hcu.isAncestor
      · rw [sector_step_eq hG hvc hd₁ h1v]
        exact Or.inl hxu
      · rw [sector_step_eq hG hvc hd₂ h2v]
        exact Or.inr hxu
    · rintro (hx1 | hx2)
      · rw [sector_step_eq hG hvc hd₁ h1v] at hx1
        have hchild_vd1 : hG.IsChild v c d₁ := by
          rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp hd₁ with h1 | h2
          · exact h1
          · exact absurd (h2.unique_parent ⟨hvc, hG.isAncestor_root v c⟩) h1v
        exact ⟨d₁, hchild_vd1, hx1⟩
      · rw [sector_step_eq hG hvc hd₂ h2v] at hx2
        have hchild_vd2 : hG.IsChild v c d₂ := by
          rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp hd₂ with h1 | h2
          · exact h1
          · exact absurd (h2.unique_parent ⟨hvc, hG.isAncestor_root v c⟩) h2v
        exact ⟨d₂, hchild_vd2, hx2⟩
  ext x
  simp only [Set.mem_compl_iff, hsec_vc, Set.mem_insert_iff, Set.mem_union, not_or]
  constructor
  · intro hxv
    refine ⟨?_, fun hx1 ↦ Set.disjoint_left.mp hdisj1 hxv hx1,
      fun hx2 ↦ Set.disjoint_left.mp hdisj2 hxv hx2⟩
    rintro rfl
    exact hG.notMem_sector_of_isChild hchild_cv hxv
  · rintro ⟨hxc, hx1, hx2⟩
    have hx_all : x ∈ insert c (hG.sector c v ∪ hG.sector c d₁ ∪ hG.sector c d₂) := by
      rw [huniv]; trivial
    simp only [Set.mem_insert_iff, Set.mem_union] at hx_all
    rcases hx_all with rfl | (h | h) | h
    · exact absurd rfl hxc
    · exact h
    · exact absurd h hx1
    · exact absurd h hx2

private lemma neighborFinset_eq_three_of_deg_three [DecidableEq V] (v : V) (hv : G.degree v = 3) :
    ∃ c₁ c₂ c₃ : V, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
      G.Adj v c₁ ∧ G.Adj v c₂ ∧ G.Adj v c₃ ∧
      G.neighborFinset v = {c₁, c₂, c₃} := by
  classical
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
  obtain ⟨c₁, c₂, c₃, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp hcard
  refine ⟨c₁, c₂, c₃, h12, h13, h23, ?_, ?_, ?_, heq⟩ <;>
    rw [← G.mem_neighborFinset, heq] <;> simp

private lemma branchpoint_leaf_partition [DecidableEq V]
    (hG : G.IsTree) (v : V) (hv : G.degree v = 3)
    {c₁ c₂ c₃ : V} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (ha₁ : G.Adj v c₁) (ha₂ : G.Adj v c₂) (ha₃ : G.Adj v c₃)
    (hneigh : G.neighborFinset v = {c₁, c₂, c₃}) :
    let A₁ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₁}
    let A₂ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₂}
    let A₃ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₃}
    A₁ ∪ A₂ ∪ A₃ = Set.univ ∧ Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ := by
  classical
  dsimp only
  have hc1 : hG.IsChild v v c₁ := ⟨ha₁, hG.isAncestor_root v c₁⟩
  have hc2 : hG.IsChild v v c₂ := ⟨ha₂, hG.isAncestor_root v c₂⟩
  have hc3 : hG.IsChild v v c₃ := ⟨ha₃, hG.isAncestor_root v c₃⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hsv_ne : s.1 ≠ v := fun h ↦ by
      have hs1 := s.2
      rw [h, hv] at hs1
      omega
    obtain ⟨c, ⟨hvc, hsc⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := v) (u := v) (v := s.1)).mp
        ⟨hG.isAncestor_root v s.1, hsv_ne⟩
    have hc_mem : c ∈ G.neighborFinset v := (G.mem_neighborFinset v c).mpr hvc.adj
    rw [hneigh, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc_mem
    rcases hc_mem with rfl | rfl | rfl
    · exact Or.inl (Or.inl hsc)
    · exact Or.inl (Or.inr hsc)
    · exact Or.inr hsc
  · rw [Set.disjoint_left]
    intro s hs1 hs2
    exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc1 hc2 h12) hs1 hs2
  · rw [Set.disjoint_left]
    intro s hs1 hs3
    exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc1 hc3 h13) hs1 hs3
  · rw [Set.disjoint_left]
    intro s hs2 hs3
    exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc2 hc3 h23) hs2 hs3

private lemma sum_three_partition_measureReal
    {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (θ : Measure α) [IsProbabilityMeasure θ] {A₁ A₂ A₃ : Set α}
    (hu : A₁ ∪ A₂ ∪ A₃ = Set.univ)
    (hd12 : Disjoint A₁ A₂) (hd13 : Disjoint A₁ A₃) (hd23 : Disjoint A₂ A₃) :
    θ.real A₁ + θ.real A₂ + θ.real A₃ = 1 := by
  have hm1 : MeasurableSet A₁ := (Set.toFinite A₁).measurableSet
  have hm2 : MeasurableSet A₂ := (Set.toFinite A₂).measurableSet
  have hm3 : MeasurableSet A₃ := (Set.toFinite A₃).measurableSet
  have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := Disjoint.union_left hd13 hd23
  have h12 : θ.real (A₁ ∪ A₂) = θ.real A₁ + θ.real A₂ :=
    measureReal_union hd12 hm2
  have h123 : θ.real (A₁ ∪ A₂ ∪ A₃) = θ.real (A₁ ∪ A₂) + θ.real A₃ :=
    measureReal_union hd12_3 hm3
  rw [hu, probReal_univ] at h123
  linarith

private lemma leaf_sector_pos_of_fullSupport (hG : G.IsTree)
    [MeasurableSpace (TreeLeaf G)]
    (θ : Measure (TreeLeaf G)) [IsProbabilityMeasure θ]
    (hsupp : ∀ s : TreeLeaf G, 0 < θ {s}) {v c : V} (hadj : G.Adj v c) :
    0 < θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v c} := by
  obtain ⟨s₀, hs₀⟩ := sector_contains_leaf hG hadj
  have hpos : 0 < θ.real {s₀} :=
    ENNReal.toReal_pos (hsupp s₀).ne' (measure_ne_top θ {s₀})
  refine hpos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hs₀) ?_)
  exact measure_ne_top θ _

/-- **Centroid Lemma (Section 6, `main.tex:641–646`)**: for any probability measure `θ` with full
support on the leaf space `TreeLeaf G` of a finite binary tree `G` with at least `3` leaves,
either some single leaf has `θ`-mass strictly greater than `1 / 2`, or there exists a
branchpoint `v` (`G.degree v = 3`) whose three incident sectors partition `TreeLeaf G` into three
sets `A₁, A₂, A₃` each having `0 < θ.real Aᵢ ≤ 1 / 2`. -/
theorem exists_leaf_gt_half_or_centroid_of_fullSupport
    [MeasurableSpace (TreeLeaf G)] [MeasurableSingletonClass (TreeLeaf G)]
    (hG : G.IsTree) (hbin : IsBinaryTree G) (hcard : 3 ≤ Fintype.card (TreeLeaf G))
    (θ : Measure (TreeLeaf G)) [IsProbabilityMeasure θ]
    (hsupp : ∀ s : TreeLeaf G, 0 < θ {s}) :
    (∃ s₀ : TreeLeaf G, 1 / 2 < θ.real {s₀}) ∨
      ∃ (v c₁ c₂ c₃ : V), G.degree v = 3 ∧
        c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
        G.Adj v c₁ ∧ G.Adj v c₂ ∧ G.Adj v c₃ ∧
        let A₁ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₁}
        let A₂ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₂}
        let A₃ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₃}
        A₁ ∪ A₂ ∪ A₃ = Set.univ ∧ Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
        0 < θ.real A₁ ∧ θ.real A₁ ≤ 1 / 2 ∧
        0 < θ.real A₂ ∧ θ.real A₂ ≤ 1 / 2 ∧
        0 < θ.real A₃ ∧ θ.real A₃ ≤ 1 / 2 := by
  classical
  by_cases hcase1 : ∃ s₀ : TreeLeaf G, 1 / 2 < θ.real {s₀}
  · exact Or.inl hcase1
  · right
    push Not at hcase1
    have hind : ∀ (n : ℕ) (v c : V), G.Adj v c →
        1 / 2 < θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v c} →
        ({s : TreeLeaf G | s.1 ∈ hG.sector v c}).toFinset.card ≤ n →
        ∃ (u c₁ c₂ c₃ : V), G.degree u = 3 ∧
          c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
          G.Adj u c₁ ∧ G.Adj u c₂ ∧ G.Adj u c₃ ∧
          let A₁ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector u c₁}
          let A₂ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector u c₂}
          let A₃ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector u c₃}
          A₁ ∪ A₂ ∪ A₃ = Set.univ ∧ Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
          0 < θ.real A₁ ∧ θ.real A₁ ≤ 1 / 2 ∧
          0 < θ.real A₂ ∧ θ.real A₂ ≤ 1 / 2 ∧
          0 < θ.real A₃ ∧ θ.real A₃ ≤ 1 / 2 := by
      intro n
      induction n with
      | zero =>
        intro v c hadj hgt hcard0
        obtain ⟨s₀, hs₀⟩ := sector_contains_leaf hG hadj
        have hmem : s₀ ∈ ({s : TreeLeaf G | s.1 ∈ hG.sector v c}).toFinset :=
          Set.mem_toFinset.mpr hs₀
        have hpos := Finset.card_pos.mpr ⟨s₀, hmem⟩
        omega
      | succ n ih =>
        intro v c hadj hgt hcard_le
        have hc_deg3 : G.degree c = 3 := by
          rcases hbin c with hc1 | hc3
          · exfalso
            have hsing := sector_leaf_eq_singleton_of_deg_one hG hadj hc1
            rw [hsing] at hgt
            linarith [hcase1 ⟨c, hc1⟩]
          · exact hc3
        obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hax1, hax2, hax3, hneigh_c⟩ :=
          neighborFinset_eq_three_of_deg_three c hc_deg3
        have hv_mem : v ∈ G.neighborFinset c := (G.mem_neighborFinset c v).mpr hadj.symm
        rw [hneigh_c] at hv_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        have hex_d : ∃ d₁ d₂ : V, d₁ ≠ d₂ ∧ d₁ ≠ v ∧ d₂ ≠ v ∧
            G.Adj c d₁ ∧ G.Adj c d₂ ∧ G.neighborFinset c = {v, d₁, d₂} := by
          rcases hv_mem with rfl | rfl | rfl
          · exact ⟨x₂, x₃, hx23, hx12.symm, hx13.symm, hax2, hax3, hneigh_c⟩
          · refine ⟨x₁, x₃, hx13, hx12, hx23.symm, hax1, hax3, ?_⟩
            rw [hneigh_c]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · refine ⟨x₁, x₂, hx12, hx13, hx23, hax1, hax2, ?_⟩
            rw [hneigh_c]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨d₁, d₂, hd12, hd1v, hd2v, had1, had2, hneigh_c'⟩ := hex_d
        have hpart := branchpoint_leaf_partition hG c hc_deg3
          hd1v.symm hd2v.symm hd12 hadj.symm had1 had2 hneigh_c'
        dsimp only at hpart
        rcases hpart with ⟨hu, hp12, hp13, hp23⟩
        have hcompl : {s : TreeLeaf G | s.1 ∈ hG.sector c v} =
            ({s : TreeLeaf G | s.1 ∈ hG.sector v c})ᶜ := by
          ext s
          simp [sector_step_compl hG hadj had1 had2 hd12 hd1v hd2v hneigh_c']
        have hsum_one := sum_three_partition_measureReal θ hu hp12 hp13 hp23
        have hmv : θ.real {s : TreeLeaf G | s.1 ∈ hG.sector c v} ≤ 1 / 2 := by
          rw [hcompl, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
          linarith
        by_cases hd1_le : θ.real {s : TreeLeaf G | s.1 ∈ hG.sector c d₁} ≤ 1 / 2
        · by_cases hd2_le : θ.real {s : TreeLeaf G | s.1 ∈ hG.sector c d₂} ≤ 1 / 2
          · exact ⟨c, v, d₁, d₂, hc_deg3, hd1v.symm, hd2v.symm, hd12, hadj.symm, had1, had2,
              hu, hp12, hp13, hp23,
              leaf_sector_pos_of_fullSupport hG θ hsupp hadj.symm, hmv,
              leaf_sector_pos_of_fullSupport hG θ hsupp had1, hd1_le,
              leaf_sector_pos_of_fullSupport hG θ hsupp had2, hd2_le⟩
          · push Not at hd2_le
            have hsub : ({s : TreeLeaf G | s.1 ∈ hG.sector c d₂}).toFinset ⊂
                ({s : TreeLeaf G | s.1 ∈ hG.sector v c}).toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro s hs
                simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hs ⊢
                rw [sector_step_eq hG hadj had2 hd2v] at hs
                have hchild_cd2 : hG.IsChild v c d₂ := by
                  rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp had2 with h1 | h2
                  · exact h1
                  · exact absurd (h2.unique_parent ⟨hadj, hG.isAncestor_root v c⟩) hd2v
                exact hG.isAncestor_trans hchild_cd2.isAncestor hs
              · intro heq
                obtain ⟨s₁, hs₁⟩ := sector_contains_leaf hG had1
                have hs₁_in : s₁ ∈ ({s : TreeLeaf G | s.1 ∈ hG.sector v c}).toFinset := by
                  simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
                  rw [sector_step_eq hG hadj had1 hd1v] at hs₁
                  have hchild_cd1 : hG.IsChild v c d₁ := by
                    rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp had1 with h1 | h2
                    · exact h1
                    · exact absurd (h2.unique_parent ⟨hadj, hG.isAncestor_root v c⟩) hd1v
                  exact hG.isAncestor_trans hchild_cd1.isAncestor hs₁
                rw [← heq, Set.mem_toFinset, Set.mem_ofPred_eq] at hs₁_in
                exact Set.disjoint_left.mp hp23 hs₁ hs₁_in
            have hlt_card := Finset.card_lt_card hsub
            exact ih c d₂ had2 hd2_le (by omega)
        · push Not at hd1_le
          have hsub : ({s : TreeLeaf G | s.1 ∈ hG.sector c d₁}).toFinset ⊂
              ({s : TreeLeaf G | s.1 ∈ hG.sector v c}).toFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro s hs
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hs ⊢
              rw [sector_step_eq hG hadj had1 hd1v] at hs
              have hchild_cd1 : hG.IsChild v c d₁ := by
                rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp had1 with h1 | h2
                · exact h1
                · exact absurd (h2.unique_parent ⟨hadj, hG.isAncestor_root v c⟩) hd1v
              exact hG.isAncestor_trans hchild_cd1.isAncestor hs
            · intro heq
              obtain ⟨s₂, hs₂⟩ := sector_contains_leaf hG had2
              have hs₂_in : s₂ ∈ ({s : TreeLeaf G | s.1 ∈ hG.sector v c}).toFinset := by
                simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
                rw [sector_step_eq hG hadj had2 hd2v] at hs₂
                have hchild_cd2 : hG.IsChild v c d₂ := by
                  rcases (hG.adj_iff_isChild_or_isChild (o := v)).mp had2 with h1 | h2
                  · exact h1
                  · exact absurd (h2.unique_parent ⟨hadj, hG.isAncestor_root v c⟩) hd2v
                exact hG.isAncestor_trans hchild_cd2.isAncestor hs₂
              rw [← heq, Set.mem_toFinset, Set.mem_ofPred_eq] at hs₂_in
              exact Set.disjoint_left.mp hp23 hs₂_in hs₂
          have hlt_card := Finset.card_lt_card hsub
          exact ih c d₁ had1 hd1_le (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_branchpoint hG hbin hcard
    obtain ⟨c₁, c₂, c₃, h12, h13, h23, ha₁, ha₂, ha₃, hneigh⟩ :=
      neighborFinset_eq_three_of_deg_three v₀ hv₀
    have hpart := branchpoint_leaf_partition hG v₀ hv₀ h12 h13 h23 ha₁ ha₂ ha₃ hneigh
    dsimp only at hpart
    rcases hpart with ⟨hu, hp12, hp13, hp23⟩
    by_cases h1_le : θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v₀ c₁} ≤ 1 / 2
    · by_cases h2_le : θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v₀ c₂} ≤ 1 / 2
      · by_cases h3_le : θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v₀ c₃} ≤ 1 / 2
        · exact ⟨v₀, c₁, c₂, c₃, hv₀, h12, h13, h23, ha₁, ha₂, ha₃,
            hu, hp12, hp13, hp23,
            leaf_sector_pos_of_fullSupport hG θ hsupp ha₁, h1_le,
            leaf_sector_pos_of_fullSupport hG θ hsupp ha₂, h2_le,
            leaf_sector_pos_of_fullSupport hG θ hsupp ha₃, h3_le⟩
        · push Not at h3_le
          exact hind _ v₀ c₃ ha₃ h3_le le_rfl
      · push Not at h2_le
        exact hind _ v₀ c₂ ha₂ h2_le le_rfl
    · push Not at h1_le
      exact hind _ v₀ c₁ ha₁ h1_le le_rfl

end Centroid

/-! ### Geodesic Separation at a Centroid and Finite-Space Kernel Expansion -/

section CentroidDistance

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma mem_uniquePath_of_diff_sector (hG : G.IsTree) {v c₁ c₂ u₁ u₂ : V}
    (ha₁ : G.Adj v c₁) (ha₂ : G.Adj v c₂) (h12 : c₁ ≠ c₂)
    (hu₁ : u₁ ∈ hG.sector v c₁) (hu₂ : u₂ ∈ hG.sector v c₂) :
    v ∈ (hG.uniquePath u₁ u₂).support := by
  have hc1 : hG.IsChild v v c₁ := ⟨ha₁, hG.isAncestor_root v c₁⟩
  have hc2 : hG.IsChild v v c₂ := ⟨ha₂, hG.isAncestor_root v c₂⟩
  have hdisj : Disjoint (hG.sector v c₁) (hG.sector v c₂) :=
    hG.disjoint_sector_of_isChild_ne hc1 hc2 h12
  have hp1 : (hG.uniquePath u₁ v).IsPath := hG.uniquePath_isPath u₁ v
  have hp2 : (hG.uniquePath v u₂).IsPath := hG.uniquePath_isPath v u₂
  have happ : ((hG.uniquePath u₁ v).append (hG.uniquePath v u₂)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp1.support_nodup, hp2.support_nodup.tail, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    have hx2 : x ∈ (hG.uniquePath v u₂).support := List.mem_of_mem_tail hy2
    have hxv : x ≠ v := by
      intro h
      subst h
      have hnodup := hp2.support_nodup
      cases hq : hG.uniquePath x u₂ with
      | nil => simp at hy2
      | cons _ r =>
        rw [hq, Walk.support_cons, List.nodup_cons] at hnodup
        rw [hq, Walk.support_cons, List.tail_cons] at hy2
        exact hnodup.1 hy2
    have hx_vu1 : x ∈ (hG.uniquePath v u₁).support := by
      rw [← hG.uniquePath_reverse u₁ v, Walk.support_reverse, List.mem_reverse]
      exact hx1
    obtain ⟨d₁, ⟨hvd₁, hxd₁⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := v) (u := v) (v := x)).mp
        ⟨hG.isAncestor_root v x, hxv⟩
    obtain ⟨d₂, ⟨hvd₂, hxd₂⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := v) (u := v) (v := x)).mp
        ⟨hG.isAncestor_root v x, hxv⟩
    have hu1_d1 : u₁ ∈ hG.sector v d₁ :=
      (hG.mem_sector_iff).mpr (hG.isAncestor_trans hxd₁ hx_vu1)
    have hu2_d2 : u₂ ∈ hG.sector v d₂ :=
      (hG.mem_sector_iff).mpr (hG.isAncestor_trans hxd₂ hx2)
    have hd1_eq : d₁ = c₁ := by
      by_contra hne
      exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hvd₁ hc1 hne) hu1_d1 hu₁
    have hd2_eq : d₂ = c₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hvd₂ hc2 hne) hu2_d2 hu₂
    subst hd1_eq hd2_eq
    exact Set.disjoint_left.mp hdisj hxd₁ hxd₂
  rw [← hG.uniquePath_eq_of_isPath happ]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hG.uniquePath u₁ v).end_mem_support)

private lemma treePathDist_closest_leaf_lt (hG : G.IsTree) (w : V → V → ℝ)
    (hdist : HasDistinctLeafDistances G hG w)
    {v c₁ c₂ c₃ : V} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (ha₁ : G.Adj v c₁) (ha₂ : G.Adj v c₂) (ha₃ : G.Adj v c₃)
    {s₁ : TreeLeaf G} (hs₁_mem : s₁.1 ∈ hG.sector v c₁)
    (hs₁_min : ∀ s : TreeLeaf G, treePathDist hG w v s₁.1 ≤ treePathDist hG w v s.1)
    {s' : TreeLeaf G} (hs'_ne : s' ≠ s₁) :
    treePathDist hG w v s₁.1 < treePathDist hG w v s'.1 := by
  classical
  have hc1 : hG.IsChild v v c₁ := ⟨ha₁, hG.isAncestor_root v c₁⟩
  have hc2 : hG.IsChild v v c₂ := ⟨ha₂, hG.isAncestor_root v c₂⟩
  have hc3 : hG.IsChild v v c₃ := ⟨ha₃, hG.isAncestor_root v c₃⟩
  have hle := hs₁_min s'
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hex_third : ∃ u : TreeLeaf G,
      v ∈ (hG.uniquePath u.1 s₁.1).support ∧ v ∈ (hG.uniquePath u.1 s'.1).support ∧
      u ≠ s₁ ∧ u ≠ s' := by
    by_cases hs'_c2 : s'.1 ∈ hG.sector v c₂
    · obtain ⟨u, hu⟩ := sector_contains_leaf hG ha₃
      refine ⟨u,
        mem_uniquePath_of_diff_sector hG ha₃ ha₁ h13.symm hu hs₁_mem,
        mem_uniquePath_of_diff_sector hG ha₃ ha₂ h23.symm hu hs'_c2, ?_, ?_⟩
      · intro h; subst h
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc3 hc1 h13.symm) hu hs₁_mem
      · intro h; subst h
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc3 hc2 h23.symm) hu hs'_c2
    · obtain ⟨u, hu⟩ := sector_contains_leaf hG ha₂
      refine ⟨u,
        mem_uniquePath_of_diff_sector hG ha₂ ha₁ h12.symm hu hs₁_mem, ?_, ?_, ?_⟩
      · by_cases hs'_c1 : s'.1 ∈ hG.sector v c₁
        · exact mem_uniquePath_of_diff_sector hG ha₂ ha₁ h12.symm hu hs'_c1
        · have hs'_ne_v : s'.1 ≠ v := fun h ↦ by
            have := s'.2; rw [h] at this
            have hsub : ({c₁, c₂} : Finset V) ⊆ G.neighborFinset v := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [G.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair h12, SimpleGraph.card_neighborFinset_eq_degree, this] at hc; omega
          obtain ⟨c', ⟨hvc', hsc'⟩, -⟩ :=
            (hG.mem_sector_ne_iff_existsUnique_child (o := v) (u := v) (v := s'.1)).mp
              ⟨hG.isAncestor_root v s'.1, hs'_ne_v⟩
          have hc'_ne2 : c₂ ≠ c' := fun h ↦ hs'_c2 (h ▸ hsc')
          exact mem_uniquePath_of_diff_sector hG ha₂ hvc'.adj hc'_ne2 hu hsc'
      · intro h; subst h
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc2 hc1 h12.symm) hu hs₁_mem
      · intro h; subst h
        exact hs'_c2 hu
  obtain ⟨u, hvu1, hvu2, hus1, hus'⟩ := hex_third
  have hd1 : treePathDist hG w u.1 s₁.1 = treePathDist hG w u.1 v + treePathDist hG w v s₁.1 :=
    (treePathDist_add_of_mem_support hG w hvu1).symm
  have hd2 : treePathDist hG w u.1 s'.1 = treePathDist hG w u.1 v + treePathDist hG w v s'.1 :=
    (treePathDist_add_of_mem_support hG w hvu2).symm
  have hdeq : treePathDist hG w u.1 s₁.1 = treePathDist hG w u.1 s'.1 := by
    rw [hd1, hd2, heq]
  have hset := hdist u s₁ u s' hus1 hus' hdeq
  have hs1_in : s₁ ∈ ({u, s'} : Set (TreeLeaf G)) := by
    rw [← hset]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs1_in
  rcases hs1_in with rfl | rfl
  · exact hus1 rfl
  · exact hs'_ne rfl

private lemma comp_nearestOrderKernel_finTwo_zero_singleton
    {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (θ : Measure S) [IsProbabilityMeasure θ] (s : S) :
    (nearestOrderKernel θ (0 : Fin 2) ∘ₘ θ).real {s} =
      ∑ y₀ : S, ∑ y₁ : S, ∑ y₂ : S,
        if nthNearest (0 : Fin 2) y₀ ![y₁, y₂] = s then
          θ.real {y₀} * (θ.real {y₁} * θ.real {y₂})
        else 0 := by
  have hm_s : MeasurableSet ({s} : Set S) := measurableSet_singleton s
  rw [measureReal_def, comp_nearestOrderKernel_apply θ θ (0 : Fin 2) hm_s,
    lintegral_fintype, ENNReal.toReal_sum (fun y₀ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  have hpi_eval : (Measure.pi fun _ : Fin 2 ↦ θ)
      {y : Fin 2 → S | nthNearest (0 : Fin 2) y₀ y ∈ ({s} : Set S)} =
      ∑ y₁ : S, ∑ y₂ : S,
        if nthNearest (0 : Fin 2) y₀ ![y₁, y₂] = s then θ {y₁} * θ {y₂} else 0 := by
    let e : (Fin 2 → S) ≃ᵐ S × S := MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ θ) (θ.prod θ) :=
      measurePreserving_finTwoArrow θ
    let A : Set (S × S) := {p : S × S | nthNearest (0 : Fin 2) y₀ ![p.1, p.2] = s}
    have hA : MeasurableSet A := (Set.toFinite A).measurableSet
    have hpre : e ⁻¹' A = {y : Fin 2 → S | nthNearest (0 : Fin 2) y₀ y ∈ ({s} : Set S)} := by
      ext y
      simp only [Set.mem_preimage, e, MeasurableEquiv.finTwoArrow_apply, A, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      have hy_eq : ![y 0, y 1] = y := by
        ext i; fin_cases i <;> rfl
      rw [hy_eq]
    rw [← hpre, hmp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA,
      lintegral_fintype]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    have hsec : θ (Prod.mk y₁ ⁻¹' A) =
        ∑ y₂ : S, if nthNearest (0 : Fin 2) y₀ ![y₁, y₂] = s then θ {y₂} else 0 := by
      have hbi : Prod.mk y₁ ⁻¹' A =
          ⋃ y₂ ∈ Finset.univ.filter (fun y₂ : S ↦ nthNearest (0 : Fin 2) y₀ ![y₁, y₂] = s),
            ({y₂} : Set S) := by
        ext y₂; simp [A]
      rw [hbi, measure_biUnion_finset]
      · simp [Finset.sum_filter]
      · intro x _ y _ hxy; exact disjoint_singleton.mpr hxy
      · intro x _; exact measurableSet_singleton x
    rw [hsec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  rw [hpi_eval, ENNReal.toReal_mul, ENNReal.toReal_sum (fun y₁ _ ↦
      ENNReal.sum_ne_top.mpr fun y₂ _ ↦ by
        split_ifs
        · exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        · exact ENNReal.zero_ne_top),
    mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [ENNReal.toReal_sum (fun y₂ _ ↦ by
    split_ifs
    · exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    · exact ENNReal.zero_ne_top), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  split_ifs
  · simp [measureReal_def]
  · simp

end CentroidDistance

/-! ### Main Impossibility Theorem (`\ref{Conj}`) and Non-Vacuity Witness -/

section MainTheorem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_measureReal_univ {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : Measure S) [IsProbabilityMeasure θ] :
    ∑ s : S, θ.real {s} = 1 := by
  have h : (⋃ s ∈ (Finset.univ : Finset S), ({s} : Set S)) = Set.univ := by
    ext s; simp
  have hmeas := measureReal_biUnion_finset (μ := θ) (s := (Finset.univ : Finset S))
    (f := fun s : S ↦ ({s} : Set S))
    (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)
  rw [h, probReal_univ] at hmeas
  exact hmeas.symm

private lemma case_one_contradiction
    {S : Type*} [Fintype S] [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (hcard : 3 ≤ Fintype.card S) (θ : Measure S) [IsProbabilityMeasure θ]
    (hsupp : ∀ s : S, 0 < θ {s})
    (hinv : (nearestOrderKernel θ (0 : Fin 2)).Invariant θ)
    {s₀ : S} (hgt : 1 / 2 < θ.real {s₀}) : False := by
  classical
  set x : ℝ := θ.real {s₀}
  have hx_pos : 0 < x := ENNReal.toReal_pos (hsupp s₀).ne' (measure_ne_top _ _)
  have hx_lt_one : x < 1 := by
    have hex_ne : ∃ s₁ : S, s₁ ≠ s₀ := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card S ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨s₁, hs₁⟩ := hex_ne
    have hs₁_pos : 0 < θ.real {s₁} := ENNReal.toReal_pos (hsupp s₁).ne' (measure_ne_top _ _)
    have hdisj : Disjoint ({s₀} : Set S) {s₁} := disjoint_singleton.mpr hs₁.symm
    have hle1 : θ.real ({s₀} ∪ {s₁}) ≤ 1 := by
      rw [← probReal_univ (μ := θ)]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
    rw [measureReal_union hdisj (measurableSet_singleton s₁)] at hle1
    linarith
  have hsum_all := sum_measureReal_univ θ
  have hsum_compl : ∑ s ∈ Finset.univ.erase s₀, θ.real {s} = 1 - x := by
    have := Finset.add_sum_erase Finset.univ (fun s : S ↦ θ.real {s}) (Finset.mem_univ s₀)
    linarith
  have heq_pi : (nearestOrderKernel θ (0 : Fin 2) ∘ₘ θ).real {s₀} = x := by
    rw [hinv.def]
  rw [comp_nearestOrderKernel_finTwo_zero_singleton] at heq_pi
  let U := Finset.univ (α := S)
  let E : Finset (S × S × S) :=
    (U ×ˢ (U ×ˢ U)).filter fun t ↦
      (t.1 ≠ s₀ ∧ t.2.1 = s₀ ∧ t.2.2 = s₀) ∨ (t.1 = s₀ ∧ (t.2.1 = s₀ ∨ t.2.2 = s₀))
  have hprod_rhs : (∑ y₀ : S, ∑ y₁ : S, ∑ y₂ : S,
      if nthNearest (0 : Fin 2) y₀ ![y₁, y₂] = s₀ then
        θ.real {y₀} * (θ.real {y₁} * θ.real {y₂})
      else 0) =
      ∑ t ∈ U ×ˢ (U ×ˢ U),
        if nthNearest (0 : Fin 2) t.1 ![t.2.1, t.2.2] = s₀ then
          θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2})
        else 0 := by
    simp only [U, Finset.sum_product]
  have hE_ok : ∀ t ∈ E, nthNearest (0 : Fin 2) t.1 ![t.2.1, t.2.2] = s₀ := by
    intro ⟨a, b, c⟩ ht
    simp only [E, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    rw [nthNearest_finTwo_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases ht with ⟨_, hb, hc⟩ | ⟨ha, hb | hc⟩
    · rw [hb, hc]; simp
    · rw [ha, hb]; simp
    · rw [ha, hc]
      split_ifs with hle
      · exact (eq_of_dist_eq_zero (le_antisymm (by simpa using hle) dist_nonneg)).symm
      · rfl
  have hE_sum_eq : ∑ t ∈ E,
      (if nthNearest (0 : Fin 2) t.1 ![t.2.1, t.2.2] = s₀ then
        θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2})
      else 0) =
      ∑ t ∈ E, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) :=
    Finset.sum_congr rfl fun t ht ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (hE_ok t ht) hne
  have hE_sub : E ⊆ U ×ˢ (U ×ˢ U) := Finset.filter_subset _ _
  have hE_ge : ∑ t ∈ E, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) ≤
      ∑ y₀ : S, ∑ y₁ : S, ∑ y₂ : S,
        if nthNearest (0 : Fin 2) y₀ ![y₁, y₂] = s₀ then
          θ.real {y₀} * (θ.real {y₁} * θ.real {y₂})
        else 0 := by
    rw [← hE_sum_eq, hprod_rhs]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun t : S × S × S ↦
        if nthNearest (0 : Fin 2) t.1 ![t.2.1, t.2.2] = s₀ then
          θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2})
        else 0)
      hE_sub fun t _ _ ↦ ?_
    split_ifs <;> positivity
  have hE_eval : ∑ t ∈ E, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
      (1 - x) * x ^ 2 + x * (2 * x - x ^ 2) := by
    have hsplit : E =
        ((U.erase s₀) ×ˢ ({s₀} ×ˢ {s₀})) ∪
        (({s₀} ×ˢ ({s₀} ×ˢ U)) ∪ ({s₀} ×ˢ ((U.erase s₀) ×ˢ {s₀}))) := by
      ext ⟨a, b, c⟩
      simp only [E, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      tauto
    have hd_all : Disjoint ((U.erase s₀) ×ˢ ({s₀} ×ˢ {s₀}))
        (({s₀} ×ˢ ({s₀} ×ˢ U)) ∪ ({s₀} ×ˢ ((U.erase s₀) ×ˢ {s₀}))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b, c⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton] at h1 h2
      rcases h2 with h2 | h2 <;> exact h1.1.1 h2.1
    have hd_23 : Disjoint ({s₀} ×ˢ ({s₀} ×ˢ U)) ({s₀} ×ˢ ((U.erase s₀) ×ˢ {s₀})) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b, c⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
      exact h2.2.1.1 h1.2.1
    rw [hsplit, Finset.sum_union hd_all, Finset.sum_union hd_23]
    simp only [Finset.sum_product, Finset.sum_singleton, ← Finset.mul_sum, ← Finset.sum_mul,
      U, sum_measureReal_univ, hsum_compl]
    ring
  have hcub : (1 - x) * x ^ 2 + x * (2 * x - x ^ 2) = x + (2 * x - 1) * x * (1 - x) := by ring
  have hpos : 0 < (2 * x - 1) * x * (1 - x) :=
    mul_pos (mul_pos (by linarith) hx_pos) (by linarith)
  linarith

/-- **Theorem `\ref{Conj}` (Section 6)**: on a finite binary tree leaf space `TreeLeaf G` with at
least three leaves (`3 ≤ Fintype.card (TreeLeaf G)`) and pairwise distinct leaf distances
(`HasDistinctLeafDistances G hG w`), there is no probability measure `θ` invariant under
`nearestOrderKernel θ (0 : Fin 2)` ($\pi_{1,2}$) having full support (`∀ s, 0 < θ {s}`). -/
theorem no_fullSupport_finTwo_zero_invariant_of_btl
    (hG : G.IsTree) (hbin : IsBinaryTree G)
    (w : V → V → ℝ) (hw_symm : ∀ u v, w u v = w v u) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hdist : HasDistinctLeafDistances G hG w)
    (hcard : 3 ≤ Fintype.card (TreeLeaf G)) :
    let : MetricSpace V := treeMetricSpace hG w hw_symm hw_pos
    ∀ [MeasurableSpace (TreeLeaf G)] [BorelSpace (TreeLeaf G)]
      (θ : Measure (TreeLeaf G)) [IsProbabilityMeasure θ],
      (∀ s : TreeLeaf G, 0 < θ {s}) →
      ¬ (nearestOrderKernel θ (0 : Fin 2)).Invariant θ := by
  classical
  intro instM _ _ θ _ hsupp hinv
  rcases exists_leaf_gt_half_or_centroid_of_fullSupport hG hbin hcard θ hsupp with
    ⟨s₀, hgt⟩ | ⟨v, c₁, c₂, c₃, _, h12, h13, h23, ha₁, ha₂, ha₃,
      hu, hp12, hp13, hp23, ha1_pos, ha1_le, ha2_pos, ha2_le, ha3_pos, ha3_le⟩
  · exact case_one_contradiction hcard θ hsupp hinv hgt
  · have hne_leaf : Nonempty (TreeLeaf G) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s_min, _, hs_min⟩ := Finset.exists_min_image
      (Finset.univ : Finset (TreeLeaf G)) (fun s ↦ treePathDist hG w v s.1) Finset.univ_nonempty
    have hs_min_all : ∀ s : TreeLeaf G, treePathDist hG w v s_min.1 ≤ treePathDist hG w v s.1 :=
      fun s ↦ hs_min s (Finset.mem_univ s)
    have hperm : ∃ d₁ d₂ d₃ : V, d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧
        G.Adj v d₁ ∧ G.Adj v d₂ ∧ G.Adj v d₃ ∧
        s_min.1 ∈ hG.sector v d₁ ∧
        let B₁ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v d₁}
        let B₂ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v d₂}
        let B₃ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v d₃}
        B₁ ∪ B₂ ∪ B₃ = Set.univ ∧ Disjoint B₁ B₂ ∧ Disjoint B₁ B₃ ∧ Disjoint B₂ B₃ ∧
        0 < θ.real B₁ ∧ θ.real B₁ ≤ 1 / 2 ∧
        0 < θ.real B₂ ∧ θ.real B₂ ≤ 1 / 2 ∧
        0 < θ.real B₃ ∧ θ.real B₃ ≤ 1 / 2 := by
      have hmem_u : s_min ∈ ({s : TreeLeaf G | s.1 ∈ hG.sector v c₁} ∪
          {s : TreeLeaf G | s.1 ∈ hG.sector v c₂} ∪
          {s : TreeLeaf G | s.1 ∈ hG.sector v c₃}) := by
        rw [hu]; trivial
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hmem_u
      rcases hmem_u with (h1 | h2) | h3
      · exact ⟨c₁, c₂, c₃, h12, h13, h23, ha₁, ha₂, ha₃, h1,
          hu, hp12, hp13, hp23, ha1_pos, ha1_le, ha2_pos, ha2_le, ha3_pos, ha3_le⟩
      · refine ⟨c₂, c₁, c₃, h12.symm, h23, h13, ha₂, ha₁, ha₃, h2, ?_, hp12.symm, hp23, hp13,
          ha2_pos, ha2_le, ha1_pos, ha1_le, ha3_pos, ha3_le⟩
        rw [Set.union_comm {s : TreeLeaf G | s.1 ∈ hG.sector v c₂}
          {s : TreeLeaf G | s.1 ∈ hG.sector v c₁}]
        exact hu
      · refine ⟨c₃, c₁, c₂, h13.symm, h23.symm, h12, ha₃, ha₁, ha₂, h3, ?_, hp13.symm, hp23.symm,
          hp12, ha3_pos, ha3_le, ha1_pos, ha1_le, ha2_pos, ha2_le⟩
        ext s
        have : s ∈ ({s | s.1 ∈ hG.sector v c₁} ∪ {s | s.1 ∈ hG.sector v c₂} ∪
            {s | s.1 ∈ hG.sector v c₃}) := by rw [hu]; trivial
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true] at this ⊢
        tauto
    obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23, had₁, had₂, had₃, hs1_mem,
      hu', hq12, hq13, hq23, hb1_pos, hb1_le, hb2_pos, hb2_le, hb3_pos, hb3_le⟩ := hperm
    let F₁ : Finset (TreeLeaf G) := ({s : TreeLeaf G | s.1 ∈ hG.sector v d₁}).toFinset
    let F₂ : Finset (TreeLeaf G) := ({s : TreeLeaf G | s.1 ∈ hG.sector v d₂}).toFinset
    let F₃ : Finset (TreeLeaf G) := ({s : TreeLeaf G | s.1 ∈ hG.sector v d₃}).toFinset
    let F₁' : Finset (TreeLeaf G) := F₁.erase s_min
    have hs1_F1 : s_min ∈ F₁ := Set.mem_toFinset.mpr hs1_mem
    have hF1_sum : ∑ s ∈ F₁, θ.real {s} = θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v d₁} := by
      rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)]
      congr 1; ext s; simp [F₁]
    have hF2_sum : ∑ s ∈ F₂, θ.real {s} = θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v d₂} := by
      rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)]
      congr 1; ext s; simp [F₂]
    have hF3_sum : ∑ s ∈ F₃, θ.real {s} = θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v d₃} := by
      rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)]
      congr 1; ext s; simp [F₃]
    set a₁ : ℝ := θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v d₁}
    set a₂ : ℝ := θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v d₂}
    set a₃ : ℝ := θ.real {s : TreeLeaf G | s.1 ∈ hG.sector v d₃}
    set p₁ : ℝ := θ.real {s_min}
    have hp1_pos : 0 < p₁ := ENNReal.toReal_pos (hsupp s_min).ne' (measure_ne_top _ _)
    have hp1_le_a1 : p₁ ≤ a₁ :=
      measureReal_mono (Set.singleton_subset_iff.mpr hs1_mem) (measure_ne_top _ _)
    have hF1'_sum : ∑ s ∈ F₁', θ.real {s} = a₁ - p₁ := by
      have := Finset.add_sum_erase F₁ (fun s : TreeLeaf G ↦ θ.real {s}) hs1_F1
      linarith
    have ha_sum : a₁ + a₂ + a₃ = 1 :=
      sum_three_partition_measureReal θ hu' hq12 hq13 hq23
    have hdist_diff : ∀ {y₀ s' : TreeLeaf G}, s' ≠ s_min →
        ((y₀ ∈ F₁ ∧ s' ∈ F₂) ∨ (y₀ ∈ F₂ ∧ s' ∈ F₁) ∨
         (y₀ ∈ F₁ ∧ s' ∈ F₃) ∨ (y₀ ∈ F₃ ∧ s' ∈ F₁) ∨
         (y₀ ∈ F₂ ∧ s' ∈ F₃) ∨ (y₀ ∈ F₃ ∧ s' ∈ F₂)) →
        dist y₀ s_min < dist y₀ s' := by
      intro y₀ s' hs'_ne hcomp
      have hv_on : v ∈ (hG.uniquePath y₀.1 s'.1).support := by
        simp only [F₁, F₂, F₃, Set.mem_toFinset, Set.mem_ofPred_eq] at hcomp
        rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uniquePath_of_diff_sector hG had₁ had₂ hd12 h1 h2
        · exact mem_uniquePath_of_diff_sector hG had₂ had₁ hd12.symm h1 h2
        · exact mem_uniquePath_of_diff_sector hG had₁ had₃ hd13 h1 h2
        · exact mem_uniquePath_of_diff_sector hG had₃ had₁ hd13.symm h1 h2
        · exact mem_uniquePath_of_diff_sector hG had₂ had₃ hd23 h1 h2
        · exact mem_uniquePath_of_diff_sector hG had₃ had₂ hd23.symm h1 h2
      have htri : treePathDist hG w y₀.1 s_min.1 ≤
          treePathDist hG w y₀.1 v + treePathDist hG w v s_min.1 :=
        treePathDist_triangle hG w hw_pos y₀.1 v s_min.1
      have hlt_v : treePathDist hG w v s_min.1 < treePathDist hG w v s'.1 :=
        treePathDist_closest_leaf_lt hG w hdist hd12 hd13 hd23 had₁ had₂ had₃
          hs1_mem hs_min_all hs'_ne
      have heq_s' : treePathDist hG w y₀.1 v + treePathDist hG w v s'.1 =
          treePathDist hG w y₀.1 s'.1 :=
        treePathDist_add_of_mem_support hG w hv_on
      change treePathDist hG w y₀.1 s_min.1 < treePathDist hG w y₀.1 s'.1
      linarith
    let U := Finset.univ (α := TreeLeaf G)
    let B0 := U ×ˢ ({s_min} ×ˢ {s_min})
    let B1 := (F₁ ×ˢ ({s_min} ×ˢ (F₂ ∪ F₃))) ∪ (F₁ ×ˢ ((F₂ ∪ F₃) ×ˢ {s_min}))
    let B2 := (F₂ ×ˢ ({s_min} ×ˢ (F₁' ∪ F₃))) ∪ (F₂ ×ˢ ((F₁' ∪ F₃) ×ˢ {s_min}))
    let B3 := (F₃ ×ˢ ({s_min} ×ˢ (F₁' ∪ F₂))) ∪ (F₃ ×ˢ ((F₁' ∪ F₂) ×ˢ {s_min}))
    let E_all := B0 ∪ B1 ∪ B2 ∪ B3
    have hd_F12 : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]; intro s h1 h2
      exact Set.disjoint_left.mp hq12 (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h2)
    have hd_F13 : Disjoint F₁ F₃ := by
      rw [Finset.disjoint_left]; intro s h1 h3
      exact Set.disjoint_left.mp hq13 (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h3)
    have hd_F23 : Disjoint F₂ F₃ := by
      rw [Finset.disjoint_left]; intro s h2 h3
      exact Set.disjoint_left.mp hq23 (Set.mem_toFinset.mp h2) (Set.mem_toFinset.mp h3)
    have hd_F1'2 : Disjoint F₁' F₂ := hd_F12.mono_left (Finset.erase_subset _ _)
    have hd_F1'3 : Disjoint F₁' F₃ := hd_F13.mono_left (Finset.erase_subset _ _)
    have hs1_not_F1' : s_min ∉ F₁' := Finset.notMem_erase _ _
    have hs1_not_F2 : s_min ∉ F₂ := fun h ↦ Finset.disjoint_left.mp hd_F12 hs1_F1 h
    have hs1_not_F3 : s_min ∉ F₃ := fun h ↦ Finset.disjoint_left.mp hd_F13 hs1_F1 h
    have hE_ok : ∀ t ∈ E_all, nthNearest (0 : Fin 2) t.1 ![t.2.1, t.2.2] = s_min := by
      intro ⟨y₀, y₁, y₂⟩ ht
      rw [nthNearest_finTwo_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfirst : ∀ s' : TreeLeaf G, dist y₀ s_min < dist y₀ s' →
          (if dist y₀ s_min ≤ dist y₀ s' then s_min else s') = s_min :=
        fun s' h ↦ ite_eq_left_iff.mpr fun hle ↦ absurd h.le hle
      have hsecond : ∀ s' : TreeLeaf G, dist y₀ s_min < dist y₀ s' →
          (if dist y₀ s' ≤ dist y₀ s_min then s' else s_min) = s_min :=
        fun s' h ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle h.not_ge
      simp only [E_all, B0, B1, B2, B3, Finset.mem_union, Finset.mem_product,
        Finset.mem_singleton] at ht
      rcases ht with ((⟨_, rfl, rfl⟩ | (⟨h0, rfl, h2 | h2⟩ | ⟨h0, h1 | h1, rfl⟩)) |
        (⟨h0, rfl, h2 | h2⟩ | ⟨h0, h1 | h1, rfl⟩)) |
        (⟨h0, rfl, h2 | h2⟩ | ⟨h0, h1 | h1, rfl⟩)
      · simp
      · exact hfirst y₂ (hdist_diff (fun h ↦ hs1_not_F2 (h ▸ h2)) (Or.inl ⟨h0, h2⟩))
      · exact hfirst y₂ (hdist_diff (fun h ↦ hs1_not_F3 (h ▸ h2))
          (Or.inr (Or.inr (Or.inl ⟨h0, h2⟩))))
      · exact hsecond y₁ (hdist_diff (fun h ↦ hs1_not_F2 (h ▸ h1)) (Or.inl ⟨h0, h1⟩))
      · exact hsecond y₁ (hdist_diff (fun h ↦ hs1_not_F3 (h ▸ h1))
          (Or.inr (Or.inr (Or.inl ⟨h0, h1⟩))))
      · exact hfirst y₂ (hdist_diff (fun h ↦ hs1_not_F1' (h ▸ h2))
          (Or.inr (Or.inl ⟨h0, Finset.mem_of_mem_erase h2⟩)))
      · exact hfirst y₂ (hdist_diff (fun h ↦ hs1_not_F3 (h ▸ h2))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h2⟩))))))
      · exact hsecond y₁ (hdist_diff (fun h ↦ hs1_not_F1' (h ▸ h1))
          (Or.inr (Or.inl ⟨h0, Finset.mem_of_mem_erase h1⟩)))
      · exact hsecond y₁ (hdist_diff (fun h ↦ hs1_not_F3 (h ▸ h1))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1⟩))))))
      · exact hfirst y₂ (hdist_diff (fun h ↦ hs1_not_F1' (h ▸ h2))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, Finset.mem_of_mem_erase h2⟩)))))
      · exact hfirst y₂ (hdist_diff (fun h ↦ hs1_not_F2 (h ▸ h2))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h2⟩))))))
      · exact hsecond y₁ (hdist_diff (fun h ↦ hs1_not_F1' (h ▸ h1))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, Finset.mem_of_mem_erase h1⟩)))))
      · exact hsecond y₁ (hdist_diff (fun h ↦ hs1_not_F2 (h ▸ h1))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1⟩))))))
    have heq_pi : (nearestOrderKernel θ (0 : Fin 2) ∘ₘ θ).real {s_min} = p₁ := by
      rw [hinv.def]
    rw [comp_nearestOrderKernel_finTwo_zero_singleton] at heq_pi
    have hE_le : ∑ t ∈ E_all, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) ≤ p₁ := by
      have hprod_rhs : (∑ y₀ : TreeLeaf G, ∑ y₁ : TreeLeaf G, ∑ y₂ : TreeLeaf G,
          if nthNearest (0 : Fin 2) y₀ ![y₁, y₂] = s_min then
            θ.real {y₀} * (θ.real {y₁} * θ.real {y₂})
          else 0) =
          ∑ t ∈ U ×ˢ (U ×ˢ U),
            if nthNearest (0 : Fin 2) t.1 ![t.2.1, t.2.2] = s_min then
              θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2})
            else 0 := by
        simp only [U, Finset.sum_product]
      rw [← heq_pi, hprod_rhs]
      have hcongr : ∑ t ∈ E_all, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
          ∑ t ∈ E_all, if nthNearest (0 : Fin 2) t.1 ![t.2.1, t.2.2] = s_min then
            θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) else 0 :=
        Finset.sum_congr rfl fun t ht ↦
          (ite_eq_left_iff.mpr fun hne ↦ absurd (hE_ok t ht) hne).symm
      rw [hcongr]
      refine Finset.sum_le_sum_of_subset_of_nonneg (N := ℝ) (fun _ _ ↦ Finset.mem_univ _)
        fun t _ _ ↦ ?_
      split_ifs <;> positivity
    have hdisj_prod : ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Finset (TreeLeaf G)},
        (Disjoint A₁ A₂ ∨ Disjoint B₁ B₂ ∨ Disjoint C₁ C₂) →
        Disjoint (A₁ ×ˢ (B₁ ×ˢ C₁)) (A₂ ×ˢ (B₂ ×ˢ C₂)) := by
      intro A₁ B₁ C₁ A₂ B₂ C₂ hd
      rw [Finset.disjoint_left]
      intro ⟨a, b, c⟩ h1 h2
      simp only [Finset.mem_product] at h1 h2
      rcases hd with h | h | h
      · exact Finset.disjoint_left.mp h h1.1 h2.1
      · exact Finset.disjoint_left.mp h h1.2.1 h2.2.1
      · exact Finset.disjoint_left.mp h h1.2.2 h2.2.2
    have hprod_eval : ∀ (A B C : Finset (TreeLeaf G)),
        ∑ t ∈ A ×ˢ (B ×ˢ C), θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
          (∑ x ∈ A, θ.real {x}) * ((∑ y ∈ B, θ.real {y}) * (∑ z ∈ C, θ.real {z})) := by
      intro A B C
      simp [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hE_sum_val : ∑ t ∈ E_all, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
        p₁ * (4 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) - 2 * p₁ * (a₂ + a₃) + p₁) := by
      have hd_23u : Disjoint ({s_min} : Finset (TreeLeaf G)) (F₂ ∪ F₃) :=
        Finset.disjoint_singleton_left.mpr (by simp [hs1_not_F2, hs1_not_F3])
      have hd_13u : Disjoint ({s_min} : Finset (TreeLeaf G)) (F₁' ∪ F₃) :=
        Finset.disjoint_singleton_left.mpr (by simp [hs1_not_F1', hs1_not_F3])
      have hd_12u : Disjoint ({s_min} : Finset (TreeLeaf G)) (F₁' ∪ F₂) :=
        Finset.disjoint_singleton_left.mpr (by simp [hs1_not_F1', hs1_not_F2])
      have hd_B01 : Disjoint B0 B1 := Finset.disjoint_union_right.mpr
        ⟨hdisj_prod (Or.inr (Or.inr hd_23u)), hdisj_prod (Or.inr (Or.inl hd_23u))⟩
      have hd_B02 : Disjoint B0 B2 := Finset.disjoint_union_right.mpr
        ⟨hdisj_prod (Or.inr (Or.inr hd_13u)), hdisj_prod (Or.inr (Or.inl hd_13u))⟩
      have hd_B03 : Disjoint B0 B3 := Finset.disjoint_union_right.mpr
        ⟨hdisj_prod (Or.inr (Or.inr hd_12u)), hdisj_prod (Or.inr (Or.inl hd_12u))⟩
      have hd_B12 : Disjoint B1 B2 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
            ⟨hdisj_prod (Or.inl hd_F12), hdisj_prod (Or.inl hd_F12)⟩,
          Finset.disjoint_union_right.mpr
            ⟨hdisj_prod (Or.inl hd_F12), hdisj_prod (Or.inl hd_F12)⟩⟩
      have hd_B13 : Disjoint B1 B3 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
            ⟨hdisj_prod (Or.inl hd_F13), hdisj_prod (Or.inl hd_F13)⟩,
          Finset.disjoint_union_right.mpr
            ⟨hdisj_prod (Or.inl hd_F13), hdisj_prod (Or.inl hd_F13)⟩⟩
      have hd_B23 : Disjoint B2 B3 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
            ⟨hdisj_prod (Or.inl hd_F23), hdisj_prod (Or.inl hd_F23)⟩,
          Finset.disjoint_union_right.mpr
            ⟨hdisj_prod (Or.inl hd_F23), hdisj_prod (Or.inl hd_F23)⟩⟩
      have hB1 : ∑ t ∈ B1, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
          a₁ * (p₁ * (a₂ + a₃)) + a₁ * ((a₂ + a₃) * p₁) := by
        rw [Finset.sum_union (hdisj_prod (Or.inr (Or.inl hd_23u))), hprod_eval, hprod_eval,
          Finset.sum_union hd_F23, Finset.sum_singleton, hF1_sum, hF2_sum, hF3_sum]
      have hB2 : ∑ t ∈ B2, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
          a₂ * (p₁ * ((a₁ - p₁) + a₃)) + a₂ * (((a₁ - p₁) + a₃) * p₁) := by
        rw [Finset.sum_union (hdisj_prod (Or.inr (Or.inl hd_13u))), hprod_eval, hprod_eval,
          Finset.sum_union hd_F1'3, Finset.sum_singleton, hF2_sum, hF1'_sum, hF3_sum]
      have hB3 : ∑ t ∈ B3, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
          a₃ * (p₁ * ((a₁ - p₁) + a₂)) + a₃ * (((a₁ - p₁) + a₂) * p₁) := by
        rw [Finset.sum_union (hdisj_prod (Or.inr (Or.inl hd_12u))), hprod_eval, hprod_eval,
          Finset.sum_union hd_F1'2, Finset.sum_singleton, hF3_sum, hF1'_sum, hF2_sum]
      have hB0 : ∑ t ∈ B0, θ.real {t.1} * (θ.real {t.2.1} * θ.real {t.2.2}) =
          1 * (p₁ * p₁) := by
        rw [hprod_eval, sum_measureReal_univ, Finset.sum_singleton]
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hd_B03, hd_B13⟩, hd_B23⟩),
          Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_B02, hd_B12⟩),
          Finset.sum_union hd_B01, hB0, hB1, hB2, hB3]
      ring
    rw [hE_sum_val] at hE_le
    have hcancel : 4 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) - 2 * p₁ * (a₂ + a₃) + p₁ ≤ 1 := by
      nlinarith only [hE_le, hp1_pos]
    have ha1_lt_half : a₁ < 1 / 2 := by
      by_contra hge
      push Not at hge
      have ha1_eq : a₁ = 1 / 2 := le_antisymm hb1_le hge
      have ha23_eq : a₂ + a₃ = 1 / 2 := by linarith
      have hpos23 : 0 < 4 * a₂ * a₃ := by positivity
      have hval : 4 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) - 2 * p₁ * (a₂ + a₃) + p₁ =
          1 + 4 * a₂ * a₃ := by
        linear_combination (4 * (a₂ + a₃)) * ha1_eq + (2 - 2 * p₁) * ha23_eq
      linarith
    have hpair_id : 2 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) = 1 - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
      linear_combination (a₁ + a₂ + a₃ + 1) * ha_sum
    have hp1_mul : a₁ * (2 * a₁ - 1) ≤ p₁ * (2 * a₁ - 1) :=
      mul_le_mul_of_nonpos_right hp1_le_a1 (by linarith)
    have hrew : 4 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) - 2 * p₁ * (a₂ + a₃) + p₁ =
        2 * (1 - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) + p₁ * (2 * a₁ - 1) := by
      linear_combination 2 * hpair_id - 2 * p₁ * ha_sum
    have hC_ge : 1 / 2 ≤ a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₁ * (1 / 2 - a₁) := by
      linarith
    have h23_bound : a₂ ^ 2 + a₃ ^ 2 ≤ (1 / 2) ^ 2 + (1 / 2 - a₁) ^ 2 := by
      have hprod_nonneg : 0 ≤ (1 / 2 - a₂) * (1 / 2 - a₃) :=
        mul_nonneg (by linarith) (by linarith)
      have hid23 : 2 * ((1 / 2 - a₂) * (1 / 2 - a₃)) =
          (1 / 2) ^ 2 + (1 / 2 - a₁) ^ 2 - (a₂ ^ 2 + a₃ ^ 2) := by
        linear_combination (a₂ + a₃ - a₁) * ha_sum
      linarith
    have hmid_pos : 0 < a₁ * (1 / 2 - a₁) := mul_pos hb1_pos (by linarith)
    have hC_lt : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₁ * (1 / 2 - a₁) < 1 / 2 := by
      linarith
    linarith

/-- **Corollary to Theorem `\ref{Conj}` and Theorem `\ref{P:k=2}` (Section 6)**: on a finite binary
tree leaf space `TreeLeaf G` with `3 ≤ Fintype.card (TreeLeaf G)` and pairwise distinct leaf
distances (`HasDistinctLeafDistances G hG w`), there is no probability measure `θ` invariant under
`nearestOrderKernel θ (1 : Fin 2)` ($\pi_{2,2}$) having full support (`∀ s, 0 < θ {s}`). -/
theorem no_fullSupport_finTwo_one_invariant_of_btl
    (hG : G.IsTree) (hbin : IsBinaryTree G)
    (w : V → V → ℝ) (hw_symm : ∀ u v, w u v = w v u) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hdist : HasDistinctLeafDistances G hG w)
    (hcard : 3 ≤ Fintype.card (TreeLeaf G)) :
    let : MetricSpace V := treeMetricSpace hG w hw_symm hw_pos
    ∀ [MeasurableSpace (TreeLeaf G)] [BorelSpace (TreeLeaf G)]
      (θ : Measure (TreeLeaf G)) [IsProbabilityMeasure θ],
      (∀ s : TreeLeaf G, 0 < θ {s}) →
      ¬ (nearestOrderKernel θ (1 : Fin 2)).Invariant θ := by
  intro instM _ _ θ _ hsupp hinv
  have h0 : (nearestOrderKernel θ (0 : Fin 2)).Invariant θ :=
    (nearestOrderKernel_finTwo_zero_invariant_iff_one θ).mpr hinv
  exact no_fullSupport_finTwo_zero_invariant_of_btl hG hbin w hw_symm hw_pos hdist hcard θ hsupp h0

/-! ### Non-Vacuity Witness: 3-Leaf Star Binary Tree -/
private def threeStarGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩
private instance instDecidableRelThreeStarGraphAdj : DecidableRel threeStarGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))
private lemma threeStarGraph_isTree : threeStarGraph.IsTree := by
  have hconn : threeStarGraph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 4, threeStarGraph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
      · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
      · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
    exact (h0 u).symm.trans (h0 v)
  have hacyc : threeStarGraph.IsAcyclic := by
    intro v p hp
    have hadj_imp : ∀ a b : Fin 4, threeStarGraph.Adj a b → a = 0 ∨ b = 0 := by
      intro a b h
      rcases h with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact Or.inl ha
      · exact Or.inr hb
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | @cons _ u _ hadj q =>
      cases q with
      | nil => exact threeStarGraph.loopless.irrefl v hadj
      | @cons _ z _ hadj2 r =>
        cases r with
        | nil =>
          have hlen := hp.three_le_length
          simp at hlen
        | @cons _ y _ hadj3 s =>
          have hsupp := hp.support_nodup
          dsimp [Walk.support] at hsupp
          rw [List.nodup_cons, List.nodup_cons] at hsupp
          rcases hsupp with ⟨hv_mem, hu_mem, _⟩
          have hv_end : v ∈ s.support := Walk.end_mem_support s
          have hvu : v ≠ u := fun h ↦ hv_mem (List.mem_cons_of_mem z (h ▸ hv_end))
          have hvz : v ≠ z := fun h ↦ hu_mem (h ▸ hv_end)
          rcases hadj_imp v u hadj with hv0 | hu0
          · subst hv0
            have hz0 : z = 0 := (hadj_imp u z hadj2).resolve_left (Ne.symm hvu)
            exact hvz hz0.symm
          · subst hu0
            have hz_ne : z ≠ 0 := fun hz0 ↦ threeStarGraph.loopless.irrefl 0 (hz0 ▸ hadj2)
            have hy0 : y = 0 := (hadj_imp z y hadj3).resolve_left hz_ne
            exact hv_mem (List.mem_cons_of_mem z (hy0.symm ▸ Walk.start_mem_support s))
  exact ⟨hconn, hacyc⟩
private lemma threeStarGraph_degree_zero : threeStarGraph.degree 0 = 3 := by
  rw [← threeStarGraph.card_neighborFinset_eq_degree]
  have hset : threeStarGraph.neighborFinset 0 = {1, 2, 3} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]
    fin_cases x <;> decide
  rw [hset]; decide
private lemma threeStarGraph_degree_ne_zero {x : Fin 4} (hx : x ≠ 0) :
    threeStarGraph.degree x = 1 := by
  rw [← threeStarGraph.card_neighborFinset_eq_degree]
  have hset : threeStarGraph.neighborFinset x = {0} := by
    ext y; rw [SimpleGraph.mem_neighborFinset]
    fin_cases x <;> fin_cases y <;> simp_all [threeStarGraph]
  rw [hset, Finset.card_singleton]
private lemma threeStarGraph_isBinaryTree : IsBinaryTree threeStarGraph := by
  intro v
  by_cases hv : v = 0
  · subst hv; exact Or.inr threeStarGraph_degree_zero
  · exact Or.inl (threeStarGraph_degree_ne_zero hv)

private lemma threeStarGraph_three_le_card_leaf :
    3 ≤ Fintype.card (TreeLeaf threeStarGraph) := by
  have heq : Fintype.card (TreeLeaf threeStarGraph) =
      Fintype.card {x : Fin 4 // x ≠ 0} := by
    refine Fintype.card_congr ⟨fun s ↦ ⟨s.1, fun h ↦ by
        have := s.2; rw [h, threeStarGraph_degree_zero] at this; omega⟩,
      fun x ↦ ⟨x.1, threeStarGraph_degree_ne_zero x.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [heq]; decide

/-- **Non-vacuity sanity check**: there exists an explicit finite binary tree (`Fin 4` with one
degree-`3` center and `3` degree-`1` leaves) equipped with positive symmetric edge weights
(`1, 2, 3`) such that `IsBinaryTree`, `3 ≤ Fintype.card (TreeLeaf G)`, and
`HasDistinctLeafDistances` all hold simultaneously. -/
theorem btlThreeStar_exists :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (hG : G.IsTree)
      (w : Fin 4 → Fin 4 → ℝ),
      (∀ u v, w u v = w v u) ∧
      (∀ u v, G.Adj u v → 0 < w u v) ∧
      IsBinaryTree G ∧
      3 ≤ Fintype.card (TreeLeaf G) ∧
      HasDistinctLeafDistances G hG w := by
  let hG := threeStarGraph_isTree
  let w : Fin 4 → Fin 4 → ℝ := fun u v ↦
    if u = 0 then (v.1 : ℝ) else if v = 0 then (u.1 : ℝ) else 1
  have hw_symm : ∀ u v, w u v = w v u := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [w]
  have hw_pos : ∀ u v, threeStarGraph.Adj u v → 0 < w u v := by
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [threeStarGraph, w]
  have hd_pair : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → x ≠ y →
      treePathDist hG w x y = (x.1 : ℝ) + (y.1 : ℝ) := by
    intro x y hx hy hxy
    have hadx : threeStarGraph.Adj x 0 := Or.inr ⟨rfl, hx⟩
    have hady : threeStarGraph.Adj 0 y := Or.inl ⟨rfl, hy⟩
    have hpath : hG.uniquePath x y = Walk.cons hadx (Walk.cons hady Walk.nil) := by
      refine (hG.uniquePath_eq_of_isPath ?_).symm
      exact (Walk.IsPath.nil.cons (by simp [hy.symm])).cons (by simp [hx, hxy])
    simp [treePathDist_def, hpath, w, hx]
  have hsum_char : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
      ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ↔ (a.1 : ℝ) + (b.1 : ℝ) = 3) ∧
      ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ↔ (a.1 : ℝ) + (b.1 : ℝ) = 4) ∧
      ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ↔ (a.1 : ℝ) + (b.1 : ℝ) = 5) ∧
      ((a.1 : ℝ) + (b.1 : ℝ) = 3 ∨ (a.1 : ℝ) + (b.1 : ℝ) = 4 ∨ (a.1 : ℝ) + (b.1 : ℝ) = 5) := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b <;> simp at ha hb hab <;> norm_num
  have hdist : HasDistinctLeafDistances threeStarGraph hG w := by
    intro s₁ s₂ t₁ t₂ hs12 ht12 hdeq
    have hne0 : ∀ s : TreeLeaf threeStarGraph, s.1 ≠ 0 := by
      intro ⟨v, hv⟩ hv0; subst hv0; rw [threeStarGraph_degree_zero] at hv; omega
    have hs_ne : s₁.1 ≠ s₂.1 := Subtype.coe_ne_coe.mpr hs12
    have ht_ne : t₁.1 ≠ t₂.1 := Subtype.coe_ne_coe.mpr ht12
    rw [hd_pair s₁.1 s₂.1 (hne0 s₁) (hne0 s₂) hs_ne,
      hd_pair t₁.1 t₂.1 (hne0 t₁) (hne0 t₂) ht_ne] at hdeq
    obtain ⟨hs3, hs4, hs5, hvals⟩ := hsum_char s₁.1 s₂.1 (hne0 s₁) (hne0 s₂) hs_ne
    obtain ⟨ht3, ht4, ht5, _⟩ := hsum_char t₁.1 t₂.1 (hne0 t₁) (hne0 t₂) ht_ne
    have hpair_eq : ({s₁.1, s₂.1} : Set (Fin 4)) = {t₁.1, t₂.1} := by
      rcases hvals with h3 | h4 | h5
      · rcases hs3.mpr h3 with ⟨h_s1, h_s2⟩ | ⟨h_s1, h_s2⟩ <;>
        rcases ht3.mpr (hdeq.symm.trans h3) with ⟨h_t1, h_t2⟩ | ⟨h_t1, h_t2⟩ <;>
        rw [h_s1, h_s2, h_t1, h_t2] <;> simp [Set.pair_comm]
      · rcases hs4.mpr h4 with ⟨h_s1, h_s2⟩ | ⟨h_s1, h_s2⟩ <;>
        rcases ht4.mpr (hdeq.symm.trans h4) with ⟨h_t1, h_t2⟩ | ⟨h_t1, h_t2⟩ <;>
        rw [h_s1, h_s2, h_t1, h_t2] <;> simp [Set.pair_comm]
      · rcases hs5.mpr h5 with ⟨h_s1, h_s2⟩ | ⟨h_s1, h_s2⟩ <;>
        rcases ht5.mpr (hdeq.symm.trans h5) with ⟨h_t1, h_t2⟩ | ⟨h_t1, h_t2⟩ <;>
        rw [h_s1, h_s2, h_t1, h_t2] <;> simp [Set.pair_comm]
    ext x
    have hx := Set.ext_iff.mp hpair_eq x.1
    simpa [Subtype.ext_iff] using hx
  exact ⟨threeStarGraph, instDecidableRelThreeStarGraphAdj, hG, w, hw_symm, hw_pos,
    threeStarGraph_isBinaryTree, threeStarGraph_three_le_card_leaf, hdist⟩

/-- **Counterexample to the unguarded centroid lemma (`main.tex:641–646`) without full support**:
on the 3-leaf binary star tree `threeStarGraph` (`|S| = 3`), the uniform two-point probability
distribution `θ = ½(δ₁ + δ₂)` assigns mass `1/2` to two leaves and `0` to the third, so neither
case (i) (`∃ s₀, 1/2 < θ(s₀)`) nor case (ii) (a branchpoint with three sectors of strictly positive
mass `0 < θ(Aᵢ) ≤ 1/2`) holds. -/
theorem not_exists_leaf_gt_half_or_centroid_of_nonFullSupport :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (hG : G.IsTree),
      IsBinaryTree G ∧ 3 ≤ Fintype.card (TreeLeaf G) ∧
      ∃ (θ : Measure (TreeLeaf G)), IsProbabilityMeasure θ ∧
        ¬ ((∃ s₀ : TreeLeaf G, 1 / 2 < θ.real {s₀}) ∨
          ∃ (v c₁ c₂ c₃ : Fin 4), G.degree v = 3 ∧
            c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
            G.Adj v c₁ ∧ G.Adj v c₂ ∧ G.Adj v c₃ ∧
            let A₁ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₁}
            let A₂ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₂}
            let A₃ : Set (TreeLeaf G) := {s | s.1 ∈ hG.sector v c₃}
            A₁ ∪ A₂ ∪ A₃ = Set.univ ∧ Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
            0 < θ.real A₁ ∧ θ.real A₁ ≤ 1 / 2 ∧
            0 < θ.real A₂ ∧ θ.real A₂ ≤ 1 / 2 ∧
            0 < θ.real A₃ ∧ θ.real A₃ ≤ 1 / 2) := by
  let hG := threeStarGraph_isTree
  let s₁ : TreeLeaf threeStarGraph := ⟨1, threeStarGraph_degree_ne_zero (by decide)⟩
  let s₂ : TreeLeaf threeStarGraph := ⟨2, threeStarGraph_degree_ne_zero (by decide)⟩
  let s₃ : TreeLeaf threeStarGraph := ⟨3, threeStarGraph_degree_ne_zero (by decide)⟩
  let θ : Measure (TreeLeaf threeStarGraph) := twoPointMeasure s₁ s₂
  have hs12 : s₁ ≠ s₂ := by
    intro h
    have := congrArg Subtype.val h
    simp [s₁, s₂] at this
  refine ⟨threeStarGraph, instDecidableRelThreeStarGraphAdj, hG,
    threeStarGraph_isBinaryTree, threeStarGraph_three_le_card_leaf, θ, inferInstance, ?_⟩
  rintro (⟨s₀, hs₀⟩ | ⟨v, c₁, c₂, c₃, hv, _, _, _, ha₁, ha₂, ha₃,
    _, _, _, _, _, _, _, _, ha3_pos, _⟩)
  · have hle : θ.real {s₀} ≤ 1 / 2 := by
      rw [measureReal_def]
      simp only [θ, twoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton s₀)]
      by_cases h1 : s₀ = s₁ <;> by_cases h2 : s₀ = s₂
      · exact absurd (h1.symm.trans h2) hs12
      · simp [h1, hs12]
      · simp [h2, hs12.symm]
      · simp [h1, h2]
    linarith
  · have hv0 : v = 0 := by
      by_contra hv_ne
      have := threeStarGraph_degree_ne_zero hv_ne
      omega
    subst hv0
    have hc_ne0 : ∀ c : Fin 4, threeStarGraph.Adj 0 c → c ≠ 0 :=
      fun c hc ↦ (threeStarGraph.ne_of_adj hc).symm
    have h3_eq : c₁ = 3 ∨ c₂ = 3 ∨ c₃ = 3 := by
      have hn1 := hc_ne0 c₁ ha₁
      have hn2 := hc_ne0 c₂ ha₂
      have hn3 := hc_ne0 c₃ ha₃
      fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> simp_all
    have hsec3_zero : ∀ c : Fin 4, c = 3 →
        θ.real {s : TreeLeaf threeStarGraph | s.1 ∈ hG.sector 0 c} = 0 := by
      intro c hc; subst hc
      have hnot_mem : ∀ x : Fin 4, x ≠ 0 → x ≠ 3 → x ∉ hG.sector 0 3 := by
        intro x hx0 hx3 hxsec
        have h0x : threeStarGraph.Adj 0 x := Or.inl ⟨rfl, hx0⟩
        have h03 : threeStarGraph.Adj 0 3 := Or.inl ⟨rfl, by decide⟩
        have hcx : hG.IsChild 0 0 x := (hG.isChild_iff_adj_and_dist_eq).mpr
          ⟨h0x, by simp [threeStarGraph.dist_eq_one_iff_adj.mpr h0x]⟩
        have hc3 : hG.IsChild 0 0 3 := (hG.isChild_iff_adj_and_dist_eq).mpr
          ⟨h03, by simp [threeStarGraph.dist_eq_one_iff_adj.mpr h03]⟩
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hcx hc3 hx3)
          (hG.isAncestor_refl 0 x) hxsec
      have hsub : {s : TreeLeaf threeStarGraph | s.1 ∈ hG.sector 0 3} ⊆ {s₃} := by
        intro s hs
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hs ⊢
        rcases s with ⟨sv, hsv⟩
        fin_cases sv
        · exfalso; dsimp at hsv; rw [threeStarGraph_degree_zero] at hsv; omega
        · exact absurd hs (hnot_mem 1 (by decide) (by decide))
        · exact absurd hs (hnot_mem 2 (by decide) (by decide))
        · rfl
      have hθ3 : θ {s₃} = 0 := by
        simp [θ, twoPointMeasure_def, s₁, s₂, s₃]
      have hzero : θ {s : TreeLeaf threeStarGraph | s.1 ∈ hG.sector 0 3} = 0 :=
        measure_mono_null hsub hθ3
      rw [measureReal_def, hzero]
      simp
    rcases h3_eq with h3 | h3 | h3
    · linarith [hsec3_zero c₁ h3]
    · linarith [hsec3_zero c₂ h3]
    · linarith [hsec3_zero c₃ h3]

end MainTheorem

end Papers.arxiv_2404_01348
