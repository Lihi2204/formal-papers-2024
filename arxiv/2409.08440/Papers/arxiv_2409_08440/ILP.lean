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

public import Papers.arxiv_2409_08440.QuartetIso

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# ILP Characterization of Agreement Forests (Theorem 3.1 and Corollary 3.2)

This module formalizes Section 3 of Dempsey, van Iersel, Jones, and Zeh (`arXiv:2409.08440`):

* `finpartition_exists_mem`, `finpartition_nonempty`: basic membership and nonemptiness helpers for
  `Finpartition (Set.univ : Set X)` used across agreement-forest proofs.
* `BinaryPhyloTree.disjoint_pathEdgeSet_iff_reachable_deleteEdges`: equivalence between
  `T[{a, b}] ∩ E = ∅` and reachability of `T.leaf a` and `T.leaf b` in `T.graph.deleteEdges E`.
* `BinaryPhyloTree.card_partitionOfEdges_le`: deleting `|E|` edges of a tree yields at most
  `|E| + 1` components in `ℱ_E`.
* `BinaryPhyloTree.exists_edges_of_vertex_disjoint_partition`: every partition `F` whose induced
  subtrees in `T` are pairwise vertex-disjoint arises as `ℱ_E` for some `E ⊆ E(T)` with
  `|E| + 1 = |F|`.
* **Theorem 3.1** (`ilp_feasible_iff_agreementForest`, `thm:ilp`, `main.tex:290-294`):
  `E ⊆ E(T₁)` is feasible for ILP (1) iff `ℱ_E` is an agreement forest of `𝒯`.
* **Corollary 3.2** (`ilp_optimal_iff_maf`, `cor:main`, `main.tex:344-349`):
  `E ⊆ E(T₁)` is optimal for ILP (1) iff `ℱ_E` is a maximum agreement forest of `𝒯` and
  `|E| = |ℱ_E| - 1`.
-/

public section

namespace Papers.arxiv_2409_08440

open SimpleGraph

universe u

section EdgeCutComponents

variable {V : Type u} {X : Type u}

/-- Every element of `X` belongs to some part of a `Finpartition (Set.univ : Set X)`. -/
theorem finpartition_exists_mem (F : Finpartition (Set.univ : Set X)) (a : X) :
    ∃ Y ∈ F.parts, a ∈ Y := by
  have h : a ∈ F.parts.sup id := by rw [F.sup_parts]; exact Set.mem_univ a
  rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at h
  simpa only [Finset.mem_coe] using h

/-- Every part of a `Finpartition (Set.univ : Set X)` is nonempty. -/
theorem finpartition_nonempty (F : Finpartition (Set.univ : Set X)) {Y : Set X} (hY : Y ∈ F.parts) :
    Y.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ F.bot_notMem (by rwa [Set.bot_eq_empty, ← h])

/-- Lift a walk in `G` avoiding all edges in `S` to a walk in `G.deleteEdges S`. -/
private def walkLiftDeleteEdges {G : SimpleGraph V} {S : Set (Sym2 V)} {x y : V}
    (p : G.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ S) : (G.deleteEdges S).Walk x y :=
  match p with
  | .nil => .nil
  | .cons h rest =>
    .cons (deleteEdges_adj.mpr ⟨h, hp _ (by simp)⟩)
      (walkLiftDeleteEdges rest fun e he ↦ hp e (by simp [he]))

/-- Forget edge deletions along a walk in `G.deleteEdges S`, keeping the avoidance certificate. -/
private theorem exists_walk_avoiding_of_deleteEdges {G : SimpleGraph V} {S : Set (Sym2 V)}
    {x y : V} (q : (G.deleteEdges S).Walk x y) :
    ∃ p : G.Walk x y, ∀ e ∈ p.edges, e ∉ S := by
  induction q with
  | nil => exact ⟨.nil, by simp⟩
  | cons h rest ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp h
    refine ⟨.cons hadj p, fun e he ↦ ?_⟩
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact hnot
    · exact hp e he'

/-- Any vertex incident to an edge in `p.edges` belongs to `p.support`. -/
private theorem mem_support_of_mem_edges {G : SimpleGraph V} {x y z : V} {e : Sym2 V}
    (p : G.Walk x y) (he : e ∈ p.edges) (hz : z ∈ e) : z ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons a b c hab rest ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rw [Walk.support_cons, List.mem_cons]
    rcases he with rfl | he'
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Walk.start_mem_support rest)
    · exact Or.inr (ih he')

/-- The edge `s(p.getVert k, p.getVert (k + 1))` belongs to `p.edges` for every `k < p.length`. -/
private theorem getVert_pair_mem_edges {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    {k : ℕ} (hk : k < p.length) : s(p.getVert k, p.getVert (k + 1)) ∈ p.edges := by
  induction p generalizing k with
  | nil => simp at hk
  | cons hab rest ih =>
    cases k with
    | zero => simp [Walk.getVert]
    | succ k' =>
      simp only [Walk.length_cons] at hk
      simp only [Walk.edges_cons, List.mem_cons, Walk.getVert_cons_succ]
      exact Or.inr (ih (by omega))

/-- Splitting a path in `H` across a single deleted edge `e = s(u, v)` yields reachability to the
endpoints `{u, v}` inside `H.deleteEdges {e}`. -/
private theorem reachable_endpoints_of_path_mem_edge {H : SimpleGraph V} {u v x y : V}
    (p : H.Walk x y) (hp : p.IsPath) (he : s(u, v) ∈ p.edges) :
    ((H.deleteEdges {s(u, v)}).Reachable x u ∧ (H.deleteEdges {s(u, v)}).Reachable y v) ∨
    ((H.deleteEdges {s(u, v)}).Reachable x v ∧ (H.deleteEdges {s(u, v)}).Reachable y u) := by
  induction p with
  | nil => simp at he
  | @cons a b c hab rest ih =>
    have hrest_path : rest.IsPath := hp.of_cons
    have ha_not_rest : a ∉ rest.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · have hrest_avoid : ∀ e' ∈ rest.edges, e' ∉ ({s(u, v)} : Set (Sym2 V)) := by
        intro e' he' hmem'
        rw [Set.mem_singleton_iff] at hmem'
        have ha_in : a ∈ e' := by rw [hmem', heq]; exact Sym2.mem_mk_left a b
        exact ha_not_rest (mem_support_of_mem_edges rest he' ha_in)
      have hbc : (H.deleteEdges {s(u, v)}).Reachable b c :=
        ⟨walkLiftDeleteEdges rest hrest_avoid⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Reachable.refl _, hbc.symm⟩
      · exact Or.inr ⟨Reachable.refl _, hbc.symm⟩
    · by_cases heq : s(a, b) = s(u, v)
      · exfalso
        have ha_in : a ∈ s(u, v) := by rw [← heq]; exact Sym2.mem_mk_left a b
        exact ha_not_rest (mem_support_of_mem_edges rest hmem ha_in)
      · have hab' : (H.deleteEdges {s(u, v)}).Adj a b :=
          deleteEdges_adj.mpr ⟨hab, heq⟩
        rcases ih hrest_path hmem with ⟨hbu, hcv⟩ | ⟨hbv, hcu⟩
        · exact Or.inl ⟨hab'.reachable.trans hbu, hcv⟩
        · exact Or.inr ⟨hab'.reachable.trans hbv, hcu⟩

/-- Two taxa `a, b ∈ X` satisfy `E(T[{a, b}]) ∩ E = ∅` iff `T.leaf a` and `T.leaf b` are reachable
from each other in `T.graph.deleteEdges E`. -/
theorem BinaryPhyloTree.disjoint_pathEdgeSet_iff_reachable_deleteEdges (T : BinaryPhyloTree X)
    (E : Finset (Sym2 T.V)) (a b : X) :
    Disjoint (T.pathEdgeSet a b) (E : Set (Sym2 T.V)) ↔
      (T.graph.deleteEdges (E : Set (Sym2 T.V))).Reachable (T.leaf a) (T.leaf b) := by
  classical
  constructor
  · intro hcomp
    let p := T.isTree.uniquePath (T.leaf a) (T.leaf b)
    have hp : ∀ e ∈ p.edges, e ∉ (E : Set (Sym2 T.V)) := by
      intro e he hE
      have he_sub : e ∈ T.pathEdgeSet a b := by
        rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
          IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
        exact he
      exact Set.disjoint_left.mp hcomp he_sub hE
    exact ⟨walkLiftDeleteEdges p hp⟩
  · rintro ⟨q⟩
    obtain ⟨p, hp⟩ := exists_walk_avoiding_of_deleteEdges q
    have hpath_eq : p.toPath.1 = T.isTree.uniquePath (T.leaf a) (T.leaf b) :=
      T.isTree.uniquePath_eq_of_isPath p.toPath.2
    rw [Set.disjoint_left]
    intro e he hE
    rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
      IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, ← hpath_eq] at he
    exact hp e (Walk.edges_toPath_subset_edges p he) hE

/-- Deleting a subset `E` of edges from a finite tree `G` produces exactly `E.card + 1`
connected components. -/
theorem card_connectedComponent_deleteEdges {G : SimpleGraph V} [Finite V]
    (hG : G.IsTree) {E : Finset (Sym2 V)} (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    Nat.card (G.deleteEdges (E : Set (Sym2 V))).ConnectedComponent = E.card + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, deleteEdges_empty, Finset.card_empty, zero_add]
    have _ : Nonempty V := hG.connected.nonempty
    have _ : Unique G.ConnectedComponent :=
      { default := G.connectedComponentMk (Classical.arbitrary V)
        uniq := fun c ↦ by
          obtain ⟨v, rfl⟩ := c.exists_rep
          exact ConnectedComponent.eq.mpr (hG.connected v _) }
    exact Nat.card_unique
  | @insert e E henot ih =>
    have hsub : (E : Set (Sym2 V)) ⊆ G.edgeSet := fun f hf ↦ hE (by simp [hf])
    have heG : e ∈ G.edgeSet := hE (by simp)
    have hih := ih hsub
    set H := G.deleteEdges (E : Set (Sym2 V))
    set H' := G.deleteEdges ((insert e E : Finset (Sym2 V)) : Set (Sym2 V))
    have hH'_eq : H' = H.deleteEdges {e} := by
      ext x y
      simp only [H', H, deleteEdges_adj, Finset.coe_insert, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      tauto
    obtain ⟨u, v⟩ := e
    have huvG : G.Adj u v := heG
    have huvH : H.Adj u v := deleteEdges_adj.mpr ⟨huvG, henot⟩
    have hnot_reach : ¬ H'.Reachable u v := by
      intro ⟨q⟩
      obtain ⟨p, hp⟩ := exists_walk_avoiding_of_deleteEdges q
      have h1 : p.toPath.1 = hG.uniquePath u v := hG.uniquePath_eq_of_isPath p.toPath.2
      have h2 : Walk.cons huvG Walk.nil = hG.uniquePath u v :=
        hG.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [huvG.ne]))
      have hmem : s(u, v) ∈ p.toPath.1.edges := by rw [h1, ← h2]; simp
      exact hp s(u, v) (Walk.edges_toPath_subset_edges p hmem) (by simp)
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype H'.ConnectedComponent := Fintype.ofFinite _
    have hle : H' ≤ H := by
      intro x y hxy
      rw [hH'_eq] at hxy
      exact (deleteEdges_adj.mp hxy).1
    let f : H'.ConnectedComponent → H.ConnectedComponent :=
      ConnectedComponent.map (Hom.ofLE hle)
    let cu : H'.ConnectedComponent := H'.connectedComponentMk u
    let cv : H'.ConnectedComponent := H'.connectedComponentMk v
    have hcuv : cu ≠ cv := fun h ↦ hnot_reach (ConnectedComponent.eq.mp h)
    have hf_uv : f cu = f cv := by
      change H.connectedComponentMk u = H.connectedComponentMk v
      exact ConnectedComponent.eq.mpr huvH.reachable
    let S : Finset H'.ConnectedComponent := Finset.univ.erase cv
    have hS_inj : Set.InjOn f (S : Set H'.ConnectedComponent) := by
      intro c₁ hc₁ c₂ hc₂ hfeq
      have hc₁' : c₁ ≠ cv := (Finset.mem_erase.mp hc₁).1
      have hc₂' : c₂ ≠ cv := (Finset.mem_erase.mp hc₂).1
      obtain ⟨x, rfl⟩ := c₁.exists_rep
      obtain ⟨y, rfl⟩ := c₂.exists_rep
      have hxyH : H.Reachable x y := ConnectedComponent.eq.mp hfeq
      obtain ⟨p⟩ := hxyH
      let q := p.toPath
      by_cases hmem : s(u, v) ∈ q.1.edges
      · exfalso
        rcases reachable_endpoints_of_path_mem_edge q.1 q.2 hmem with
          ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
        · rw [← hH'_eq] at hyv
          exact hc₂' (ConnectedComponent.eq.mpr hyv)
        · rw [← hH'_eq] at hxv
          exact hc₁' (ConnectedComponent.eq.mpr hxv)
      · have hxyH' : H'.Reachable x y := by
          rw [hH'_eq]
          exact ⟨walkLiftDeleteEdges q.1 fun e' he' h' ↦
            hmem (by rwa [Set.mem_singleton_iff.mp h'] at he')⟩
        exact ConnectedComponent.eq.mpr hxyH'
    have hS_img : S.image f = Finset.univ := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := c.exists_rep
      by_cases hx : H'.connectedComponentMk x = cv
      · refine ⟨cu, Finset.mem_erase.mpr ⟨hcuv, Finset.mem_univ _⟩, ?_⟩
        rw [hf_uv, ← hx]
        rfl
      · exact ⟨H'.connectedComponentMk x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
    have hcard_eq : (Finset.univ : Finset H.ConnectedComponent).card = S.card := by
      rw [← hS_img, Finset.card_image_of_injOn hS_inj]
    have hScard : S.card + 1 = (Finset.univ : Finset H'.ConnectedComponent).card :=
      Finset.card_erase_add_one (Finset.mem_univ cv)
    rw [Nat.card_eq_fintype_card, Finset.card_insert_of_notMem henot]
    rw [Nat.card_eq_fintype_card] at hih
    change (Finset.univ : Finset H'.ConnectedComponent).card = E.card + 1 + 1
    change (Finset.univ : Finset H.ConnectedComponent).card = E.card + 1 at hih
    omega

/-- Deleting `|E|` edges from a binary phylogenetic tree `T` produces a partition `ℱ_E` of `X`
with at most `|E| + 1` components. -/
theorem BinaryPhyloTree.card_partitionOfEdges_le (T : BinaryPhyloTree X)
    {E : Finset (Sym2 T.V)} (hE : E ⊆ T.edges) :
    (T.partitionOfEdges E).parts.card ≤ E.card + 1 := by
  classical
  have := T.finite_V
  let H := T.graph.deleteEdges (E : Set (Sym2 T.V))
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsub : (E : Set (Sym2 T.V)) ⊆ T.graph.edgeSet := fun e he ↦ (T.mem_edges_iff).mp (hE he)
  have hcomp_card : Fintype.card H.ConnectedComponent = E.card + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_connectedComponent_deleteEdges T.isTree hsub
  let rep : Set X → H.ConnectedComponent := fun Y ↦
    if h : Y.Nonempty then H.connectedComponentMk (T.leaf h.some)
    else H.connectedComponentMk (T.leaf T.nonempty_X.some)
  have hinj : Set.InjOn rep ((T.partitionOfEdges E).parts : Set (Set X)) := by
    intro Y₁ hY₁ Y₂ hY₂ hreq
    have h1 : Y₁.Nonempty := finpartition_nonempty (T.partitionOfEdges E) hY₁
    have h2 : Y₂.Nonempty := finpartition_nonempty (T.partitionOfEdges E) hY₂
    simp only [rep, h1, h2, ↓reduceDIte] at hreq
    have hreach : H.Reachable (T.leaf h1.some) (T.leaf h2.some) :=
      ConnectedComponent.eq.mp hreq
    have hsame : Disjoint (T.pathEdgeSet h1.some h2.some) (E : Set (Sym2 T.V)) :=
      (T.disjoint_pathEdgeSet_iff_reachable_deleteEdges E _ _).mpr hreach
    obtain ⟨W, hW, hm1W, hm2W⟩ := (T.same_part_partitionOfEdges_iff E _ _).mpr hsame
    have hW1 : W = Y₁ := by
      by_contra hne
      exact Set.disjoint_left.mp ((T.partitionOfEdges E).disjoint hW hY₁ hne) hm1W h1.some_mem
    have hW2 : W = Y₂ := by
      by_contra hne
      exact Set.disjoint_left.mp ((T.partitionOfEdges E).disjoint hW hY₂ hne) hm2W h2.some_mem
    exact hW1.symm.trans hW2
  have hle : ((T.partitionOfEdges E).parts.image rep).card ≤ Fintype.card H.ConnectedComponent :=
    Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hinj, hcomp_card] at hle
  exact hle

/-- Every partition `T.partitionOfEdges E` has at least one component (since `X` is nonempty). -/
theorem BinaryPhyloTree.card_partitionOfEdges_pos (T : BinaryPhyloTree X)
    (E : Finset (Sym2 T.V)) :
    0 < (T.partitionOfEdges E).parts.card := by
  obtain ⟨x⟩ := T.nonempty_X
  refine Finset.card_pos.mpr ⟨{y : X | Disjoint (T.pathEdgeSet x y) (E : Set (Sym2 T.V))}, ?_⟩
  exact (T.mem_partitionOfEdges_parts_iff E).mpr ⟨x, rfl⟩

/-- Every partition `F` of `X` whose induced subtrees `(T.subtree Y)` (`Y ∈ F.parts`) are pairwise
vertex-disjoint arises as `T.partitionOfEdges E` for some `E ⊆ T.edges` of size
`E.card + 1 = F.parts.card`. -/
theorem BinaryPhyloTree.exists_edges_of_vertex_disjoint_partition (T : BinaryPhyloTree X)
    (F : Finpartition (Set.univ : Set X))
    (hdisj : ∀ Y₁ ∈ F.parts, ∀ Y₂ ∈ F.parts, Y₁ ≠ Y₂ →
      Disjoint (T.subtree Y₁).verts (T.subtree Y₂).verts) :
    ∃ E : Finset (Sym2 T.V), E ⊆ T.edges ∧ T.partitionOfEdges E = F ∧
      E.card + 1 = F.parts.card := by
  classical
  have := T.finite_V
  -- Step 1: Exhibit `E₀ ⊆ T.edges` inducing `F`, namely all edges outside every `T[Y]`.
  let E₀ : Finset (Sym2 T.V) := T.edges.filter fun e ↦ ∀ Y ∈ F.parts, e ∉ (T.subtree Y).edgeSet
  have hE₀_sub : E₀ ⊆ T.edges := Finset.filter_subset _ _
  have hE₀_part : T.partitionOfEdges E₀ = F := by
    apply Finpartition.ext
    have hsame_iff : ∀ a b : X,
        Disjoint (T.pathEdgeSet a b) (E₀ : Set (Sym2 T.V)) ↔ ∃ Y ∈ F.parts, a ∈ Y ∧ b ∈ Y := by
      intro a b
      constructor
      · intro hcomp
        obtain ⟨Y₁, hY₁, haY₁⟩ := finpartition_exists_mem F a
        obtain ⟨Y₂, hY₂, hbY₂⟩ := finpartition_exists_mem F b
        by_cases h12 : Y₁ = Y₂
        · exact ⟨Y₁, hY₁, haY₁, h12 ▸ hbY₂⟩
        · exfalso
          let p := T.isTree.uniquePath (T.leaf a) (T.leaf b)
          have h0 : p.getVert 0 ∈ (T.subtree Y₁).verts := by
            rw [Walk.getVert_zero]; exact T.leaf_mem_subtree_verts haY₁
          have hlast : p.getVert p.length ∉ (T.subtree Y₁).verts := by
            rw [Walk.getVert_length]
            exact Set.disjoint_right.mp (hdisj Y₁ hY₁ Y₂ hY₂ h12)
              (T.leaf_mem_subtree_verts hbY₂)
          let idxs : Finset ℕ := (Finset.range (p.length + 1)).filter fun k ↦
            p.getVert k ∈ (T.subtree Y₁).verts
          have hne : idxs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, h0⟩⟩
          let k := idxs.max' hne
          have hk_mem := Finset.max'_mem idxs hne
          have hk_lt_succ : k < p.length + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
          have hk_in : p.getVert k ∈ (T.subtree Y₁).verts := (Finset.mem_filter.mp hk_mem).2
          have hk_lt : k < p.length := by
            by_contra hge
            have hkeq : k = p.length := by omega
            exact hlast (hkeq ▸ hk_in)
          have hk1_out : p.getVert (k + 1) ∉ (T.subtree Y₁).verts := by
            intro hmem
            have hmem' : k + 1 ∈ idxs :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
            have hle := Finset.le_max' idxs (k + 1) hmem'
            omega
          let e : Sym2 T.V := s(p.getVert k, p.getVert (k + 1))
          have he_adj : T.graph.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk_lt
          have he_E₀ : e ∈ E₀ := by
            rw [Finset.mem_filter, T.mem_edges_iff]
            refine ⟨he_adj, fun Y hY heY ↦ ?_⟩
            by_cases hYY₁ : Y = Y₁
            · subst hYY₁
              exact hk1_out ((T.subtree Y).edge_vert heY.symm)
            · exact Set.disjoint_left.mp (hdisj Y₁ hY₁ Y hY (Ne.symm hYY₁)) hk_in
                ((T.subtree Y).edge_vert heY)
          have he_path : e ∈ T.pathEdgeSet a b := by
            rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
              IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
            exact getVert_pair_mem_edges p hk_lt
          exact Set.disjoint_left.mp hcomp he_path he_E₀
      · rintro ⟨Y, hY, haY, hbY⟩
        rw [Set.disjoint_left]
        intro e he hE₀'
        rw [T.pathEdgeSet_eq_edgeSet] at he
        have hsub_le : T.subtree {a, b} ≤ T.subtree Y :=
          T.subtree_mono (by intro x hx; rcases hx with rfl | rfl <;> assumption)
        have heY : e ∈ (T.subtree Y).edgeSet := Subgraph.edgeSet_mono hsub_le he
        exact (Finset.mem_filter.mp hE₀').2 Y hY heY
    ext Y
    simp only [T.mem_partitionOfEdges_parts_iff E₀]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨Z, hZ, hxZ⟩ := finpartition_exists_mem F x
      have heq : {y : X | Disjoint (T.pathEdgeSet x y) (E₀ : Set (Sym2 T.V))} = Z := by
        ext y
        simp only [Set.mem_ofPred_eq, hsame_iff]
        refine ⟨fun ⟨W, hW, hxW, hyW⟩ ↦ ?_, fun hyZ ↦ ⟨Z, hZ, hxZ, hyZ⟩⟩
        have hWZ : W = Z := by
          by_contra hne
          exact Set.disjoint_left.mp (F.disjoint hW hZ hne) hxW hxZ
        exact hWZ ▸ hyW
      rwa [heq]
    · intro hY
      obtain ⟨x, hx⟩ := finpartition_nonempty F hY
      refine ⟨x, ?_⟩
      ext y
      simp only [Set.mem_ofPred_eq, hsame_iff]
      refine ⟨fun hy ↦ ⟨Y, hY, hx, hy⟩, fun ⟨W, hW, hxW, hyW⟩ ↦ ?_⟩
      have hWY : W = Y := by
        by_contra hne
        exact Set.disjoint_left.mp (F.disjoint hW hY hne) hxW hx
      exact hWY ▸ hyW
  -- Step 2: Minimize `E.card` among all `E ⊆ T.edges` with `T.partitionOfEdges E = F`.
  let Cands : Finset (Finset (Sym2 T.V)) :=
    T.edges.powerset.filter fun E ↦ T.partitionOfEdges E = F
  have hCne : Cands.Nonempty :=
    ⟨E₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE₀_sub, hE₀_part⟩⟩
  obtain ⟨E, hEC, hEmin⟩ := Cands.exists_min_image Finset.card hCne
  have hE_sub : E ⊆ T.edges := Finset.mem_powerset.mp (Finset.mem_filter.mp hEC).1
  have hE_part : T.partitionOfEdges E = F := (Finset.mem_filter.mp hEC).2
  refine ⟨E, hE_sub, hE_part, ?_⟩
  have hle : F.parts.card ≤ E.card + 1 := by
    rw [← hE_part]; exact T.card_partitionOfEdges_le hE_sub
  by_contra hne
  have hlt : F.parts.card < E.card + 1 := by omega
  set H := T.graph.deleteEdges (E : Set (Sym2 T.V))
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcomp_card : Fintype.card H.ConnectedComponent = E.card + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_connectedComponent_deleteEdges T.isTree fun e he ↦ (T.mem_edges_iff).mp (hE_sub he)
  let leafComps : Finset H.ConnectedComponent :=
    (Set.toFinite (Set.range fun x : X ↦ H.connectedComponentMk (T.leaf x))).toFinset
  have hleafComps_le : leafComps.card ≤ F.parts.card := by
    let rep : Set X → H.ConnectedComponent := fun Y ↦
      if h : Y.Nonempty then H.connectedComponentMk (T.leaf h.some)
      else H.connectedComponentMk (T.leaf T.nonempty_X.some)
    have hsub : leafComps ⊆ F.parts.image rep := by
      intro c hc
      rw [Set.Finite.mem_toFinset] at hc
      obtain ⟨x, rfl⟩ := hc
      obtain ⟨Y, hY, hxY⟩ := finpartition_exists_mem F x
      refine Finset.mem_image.mpr ⟨Y, hY, ?_⟩
      have hYne := finpartition_nonempty F hY
      simp only [rep, hYne, ↓reduceDIte]
      have hsame : Disjoint (T.pathEdgeSet hYne.some x) (E : Set (Sym2 T.V)) := by
        rw [← hE_part] at hY
        exact (T.same_part_partitionOfEdges_iff E hYne.some x).mp ⟨Y, hY, hYne.some_mem, hxY⟩
      exact ConnectedComponent.eq.mpr
        ((T.disjoint_pathEdgeSet_iff_reachable_deleteEdges E _ _).mp hsame)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hnot_univ : leafComps ≠ Finset.univ := by
    intro heq
    have := Finset.card_univ (α := H.ConnectedComponent)
    rw [← heq] at this
    omega
  have hex_c0 : ∃ c₀ : H.ConnectedComponent, c₀ ∉ leafComps := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨c₀, hc₀⟩ := hex_c0
  obtain ⟨v₀, hv₀⟩ := c₀.exists_rep
  have hno_leaf : ∀ x : X, ¬ H.Reachable (T.leaf x) v₀ := by
    intro x hr
    apply hc₀
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, (ConnectedComponent.eq.mpr hr).trans hv₀⟩
  obtain ⟨x₀⟩ := T.nonempty_X
  let p := T.isTree.uniquePath v₀ (T.leaf x₀)
  let idxs : Finset ℕ := (Finset.range (p.length + 1)).filter fun k ↦ H.Reachable v₀ (p.getVert k)
  have hne_i : idxs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, by rw [Walk.getVert_zero]⟩⟩
  let k := idxs.max' hne_i
  have hk_mem := Finset.max'_mem idxs hne_i
  have hk_lt_succ : k < p.length + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_reach : H.Reachable v₀ (p.getVert k) := (Finset.mem_filter.mp hk_mem).2
  have hk_lt : k < p.length := by
    by_contra hge
    have hkeq : k = p.length := by omega
    rw [hkeq, Walk.getVert_length] at hk_reach
    exact hno_leaf x₀ hk_reach.symm
  have hk1_not : ¬ H.Reachable v₀ (p.getVert (k + 1)) := by
    intro hr
    have hmem' : k + 1 ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩
    have := Finset.le_max' idxs (k + 1) hmem'
    omega
  let u := p.getVert k
  let w := p.getVert (k + 1)
  have huw : T.graph.Adj u w := p.adj_getVert_succ hk_lt
  have he_in_E : s(u, w) ∈ E := by
    by_contra hnot
    have hadjH : H.Adj u w := deleteEdges_adj.mpr ⟨huw, hnot⟩
    exact hk1_not (hk_reach.trans hadjH.reachable)
  let E' := E.erase s(u, w)
  have hE'_sub : E' ⊆ T.edges := (Finset.erase_subset _ _).trans hE_sub
  have hE'_card : E'.card < E.card := Finset.card_erase_lt_of_mem he_in_E
  have hE'_part : T.partitionOfEdges E' = T.partitionOfEdges E := by
    have hsame : ∀ a b : X,
        Disjoint (T.pathEdgeSet a b) (E' : Set (Sym2 T.V)) ↔
        Disjoint (T.pathEdgeSet a b) (E : Set (Sym2 T.V)) := by
      intro a b
      rw [T.disjoint_pathEdgeSet_iff_reachable_deleteEdges,
        T.disjoint_pathEdgeSet_iff_reachable_deleteEdges]
      set H' := T.graph.deleteEdges (E' : Set (Sym2 T.V))
      have hH_eq : H = H'.deleteEdges {s(u, w)} := by
        ext y z
        simp only [H, H', E', deleteEdges_adj, Finset.coe_erase, Set.mem_sdiff,
          Set.mem_singleton_iff, not_and, not_not]
        constructor
        · rintro ⟨hyz, hnot⟩
          exact ⟨⟨hyz, fun h ↦ (hnot h).elim⟩, fun heq ↦ hnot (heq ▸ he_in_E)⟩
        · rintro ⟨⟨hyz, h1⟩, h2⟩
          exact ⟨hyz, fun h ↦ h2 (h1 h)⟩
      change H'.Reachable (T.leaf a) (T.leaf b) ↔ H.Reachable (T.leaf a) (T.leaf b)
      constructor
      · intro ⟨q⟩
        let q' := q.toPath
        by_cases hmem : s(u, w) ∈ q'.1.edges
        · exfalso
          rcases reachable_endpoints_of_path_mem_edge q'.1 q'.2 hmem with
            ⟨hau, hbw⟩ | ⟨haw, hbu⟩
          · rw [← hH_eq] at hau
            exact hno_leaf a (hau.trans hk_reach.symm)
          · rw [← hH_eq] at hbu
            exact hno_leaf b (hbu.trans hk_reach.symm)
        · rw [hH_eq]
          exact ⟨walkLiftDeleteEdges q'.1 fun e' he' h' ↦
            hmem (by rwa [Set.mem_singleton_iff.mp h'] at he')⟩
      · intro hr
        have hle' : H ≤ H' := by
          intro y z hyz; rw [hH_eq] at hyz; exact (deleteEdges_adj.mp hyz).1
        exact hr.mono hle'
    apply Finpartition.ext
    ext Y
    simp only [T.mem_partitionOfEdges_parts_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, by ext y; exact hsame x y⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, by ext y; exact (hsame x y).symm⟩
  have hE'_C : E' ∈ Cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE'_sub, hE'_part.trans hE_part⟩
  have hmin := hEmin E' hE'_C
  omega

end EdgeCutComponents

/-! ### Theorem 3.1 and Corollary 3.2 -/

section ILPTheorems

variable {X : Type u} {ι : Type*}

/-- A degree-`1` leaf `T.leaf x` cannot lie on the unique path between `T.leaf a` and `T.leaf b`
when `x ≠ a` and `x ≠ b`. -/
private theorem leaf_notMem_uniquePath_of_ne (T : BinaryPhyloTree X) {x a b : X}
    (hxa : x ≠ a) (hxb : x ≠ b) :
    T.leaf x ∉ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).support := by
  have := T.finite_V
  intro hmem
  obtain ⟨k, hkl, hkv⟩ := List.getElem_of_mem hmem
  let p := T.isTree.uniquePath (T.leaf a) (T.leaf b)
  have hkp : k < p.length + 1 := by simpa [Walk.length_support] using hkl
  have hkv' : p.getVert k = T.leaf x := by
    rw [← Walk.getVert_eq_support_getElem p (by omega)] at hkv; exact hkv
  have hk0 : 0 < k := by
    by_contra h0; have hk_eq : k = 0 := by omega
    rw [hk_eq, Walk.getVert_zero] at hkv'; exact hxa (T.leaf.injective hkv'.symm)
  have hkl' : k < p.length := by
    by_contra hge; have hk_eq : k = p.length := by omega
    rw [hk_eq, Walk.getVert_length] at hkv'; exact hxb (T.leaf.injective hkv'.symm)
  have haL : T.graph.Adj (T.leaf x) (p.getVert (k - 1)) := by
    rw [← hkv']; have := p.adj_getVert_succ (i := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this; exact this.symm
  have haR : T.graph.Adj (T.leaf x) (p.getVert (k + 1)) := by
    rw [← hkv']; exact p.adj_getVert_succ hkl'
  have hneLR : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
    intro heq
    have hnd := (T.isTree.uniquePath_isPath (T.leaf a) (T.leaf b)).support_nodup
    have e1 : p.support[k - 1]'(by rw [Walk.length_support]; omega) = p.getVert (k - 1) :=
      (Walk.getVert_eq_support_getElem p (by omega)).symm
    have e2 : p.support[k + 1]'(by rw [Walk.length_support]; omega) = p.getVert (k + 1) :=
      (Walk.getVert_eq_support_getElem p (by omega)).symm
    have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (heq.trans e2.symm)); omega
  have hsub : ({p.getVert (k - 1), p.getVert (k + 1)} : Set T.V) ⊆
      T.graph.neighborSet (T.leaf x) := by
    intro t ht; rcases ht with rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hneLR, T.ncard_neighborSet_leaf x] at this
  omega

/-- If two paths `T[{a, b}]` and `T[{c, d}]` in `T` share a vertex `w`, then
`E(T[{a, c}]) ⊆ E(T[{a, b}]) ∪ E(T[{c, d}])`. -/
private theorem pathEdgeSet_subset_of_inter_verts (T : BinaryPhyloTree X) {a b c d : X} {w : T.V}
    (hw1 : w ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).support)
    (hw2 : w ∈ (T.isTree.uniquePath (T.leaf c) (T.leaf d)).support) :
    T.pathEdgeSet a c ⊆ T.pathEdgeSet a b ∪ T.pathEdgeSet c d := by
  classical
  have h1 := T.isTree.uniquePath_append_of_mem_support hw1
  have h2 := T.isTree.uniquePath_append_of_mem_support hw2
  let q := (T.isTree.uniquePath (T.leaf a) w).append (T.isTree.uniquePath w (T.leaf c))
  have hq : q.toPath.1 = T.isTree.uniquePath (T.leaf a) (T.leaf c) :=
    T.isTree.uniquePath_eq_of_isPath q.toPath.2
  intro e he
  rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
    IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, ← hq] at he
  have hsub := Walk.edges_toPath_subset_edges q he
  rw [Walk.edges_append, List.mem_append] at hsub
  rcases hsub with he1 | he2
  · left
    rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
      IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, ← h1,
      Walk.edges_append, List.mem_append]
    exact Or.inl he1
  · right
    rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
      IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, ← h2,
      Walk.edges_append, List.mem_append]
    left
    have hrev : (T.isTree.uniquePath w (T.leaf c)).reverse =
        T.isTree.uniquePath (T.leaf c) w :=
      T.isTree.uniquePath_reverse w (T.leaf c)
    rw [← hrev, Walk.edges_reverse, List.mem_reverse]
    exact he2

/-- **Theorem 3.1** (`thm:ilp`, `main.tex:290-294`): A subset `E ⊆ E(T i₀)` is a feasible solution
of ILP (1) if and only if `ℱ_E = (T i₀).partitionOfEdges E` is an agreement forest of `T`. -/
theorem ilp_feasible_iff_agreementForest (T : ι → BinaryPhyloTree X) (i₀ : ι)
    {E : Finset (Sym2 (T i₀).V)} (hE : E ⊆ (T i₀).edges) :
    IsILPFeasible T i₀ E ↔ IsAgreementForest T ((T i₀).partitionOfEdges E) := by
  let T₁ := T i₀
  let F := T₁.partitionOfEdges E
  constructor
  · intro hfeas
    obtain ⟨-, hfeas_Q⟩ := isILPFeasible_iff.mp hfeas
    rw [isAgreementForest_iff]
    constructor
    · have h_ref : ∀ i : ι, ∀ Y ∈ F.parts, T₁.RestrictIso (T i) Y := by
        intro i Y hY
        rw [restrictIso_iff_no_incompatible_quartets T₁ (T i) (finpartition_nonempty F hY)]
        intro Q hQY hinc
        obtain ⟨e, heE, heQ⟩ := hfeas_Q Q (mem_incompatibleQuartets_iff.mpr ⟨i, hinc⟩)
        obtain ⟨a, b, c, d, hQeq, hsp, he⟩ := T₁.mem_quartetEdges_iff.mp heQ
        have haY : a ∈ Y := hQY (by rw [hQeq]; simp)
        have hbY : b ∈ Y := hQY (by rw [hQeq]; simp)
        have hcY : c ∈ Y := hQY (by rw [hQeq]; simp)
        have hdY : d ∈ Y := hQY (by rw [hQeq]; simp)
        have hab_disj : Disjoint (T₁.pathEdgeSet a b) (E : Set (Sym2 T₁.V)) :=
          (T₁.same_part_partitionOfEdges_iff E a b).mp ⟨Y, hY, haY, hbY⟩
        have hcd_disj : Disjoint (T₁.pathEdgeSet c d) (E : Set (Sym2 T₁.V)) :=
          (T₁.same_part_partitionOfEdges_iff E c d).mp ⟨Y, hY, hcY, hdY⟩
        rcases he with heab | hecd
        · exact Set.disjoint_left.mp hab_disj ((T₁.pathEdgeSet_eq_edgeSet a b).symm ▸ heab) heE
        · exact Set.disjoint_left.mp hcd_disj ((T₁.pathEdgeSet_eq_edgeSet c d).symm ▸ hecd) heE
      intro i j Y hY
      exact (h_ref i Y hY).symm.trans (h_ref j Y hY)
    · intro i Y₁ hY₁ Y₂ hY₂ hne
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨a, haY₁, b, hbY₁, hv_ab⟩ :=
        ((T i).mem_subtree_verts_iff (finpartition_nonempty F hY₁)).mp hv₁
      obtain ⟨c, hcY₂, d, hdY₂, hv_cd⟩ :=
        ((T i).mem_subtree_verts_iff (finpartition_nonempty F hY₂)).mp hv₂
      have hdisjY : Disjoint Y₁ Y₂ := F.disjoint hY₁ hY₂ hne
      have hac : a ≠ c := fun h ↦ Set.disjoint_left.mp hdisjY haY₁ (h ▸ hcY₂)
      have had : a ≠ d := fun h ↦ Set.disjoint_left.mp hdisjY haY₁ (h ▸ hdY₂)
      have hbc : b ≠ c := fun h ↦ Set.disjoint_left.mp hdisjY hbY₁ (h ▸ hcY₂)
      have hbd : b ≠ d := fun h ↦ Set.disjoint_left.mp hdisjY hbY₁ (h ▸ hdY₂)
      have hab : a ≠ b := by
        intro h; subst h
        have hv_eq : v = (T i).leaf a := by
          rw [(T i).isTree.uniquePath_self, Walk.support_nil, List.mem_singleton] at hv_ab
          exact hv_ab
        exact leaf_notMem_uniquePath_of_ne (T i) hac had (hv_eq ▸ hv_cd)
      have hcd : c ≠ d := by
        intro h; subst h
        have hv_eq : v = (T i).leaf c := by
          rw [(T i).isTree.uniquePath_self, Walk.support_nil, List.mem_singleton] at hv_cd
          exact hv_cd
        exact leaf_notMem_uniquePath_of_ne (T i) hac.symm hbc.symm (hv_eq ▸ hv_ab)
      have hnot_Ti : ¬ (T i).HasQuartetSplit a b c d := by
        rw [(T i).hasQuartetSplit_iff_pathsDisjoint hab hac had hbc hbd hcd, pathsDisjoint_iff]
        intro hpd
        exact Set.disjoint_left.mp hpd ((T i).isTree.mem_verts_pathSubgraph_iff.mpr hv_ab)
          ((T i).isTree.mem_verts_pathSubgraph_iff.mpr hv_cd)
      have hab_E : Disjoint (T₁.pathEdgeSet a b) (E : Set (Sym2 T₁.V)) :=
        (T₁.same_part_partitionOfEdges_iff E a b).mp ⟨Y₁, hY₁, haY₁, hbY₁⟩
      have hcd_E : Disjoint (T₁.pathEdgeSet c d) (E : Set (Sym2 T₁.V)) :=
        (T₁.same_part_partitionOfEdges_iff E c d).mp ⟨Y₂, hY₂, hcY₂, hdY₂⟩
      have hpd_T1 : PathsDisjoint T₁ a b c d := by
        rw [pathsDisjoint_iff, Set.disjoint_left]
        intro w hw1 hw2
        rw [T₁.isTree.mem_verts_pathSubgraph_iff] at hw1 hw2
        have hac_E : Disjoint (T₁.pathEdgeSet a c) (E : Set (Sym2 T₁.V)) :=
          (hab_E.union_left hcd_E).mono_left (pathEdgeSet_subset_of_inter_verts T₁ hw1 hw2)
        obtain ⟨W, hW, haW, hcW⟩ := (T₁.same_part_partitionOfEdges_iff E a c).mpr hac_E
        have hWY₁ : W = Y₁ := by
          by_contra h'
          exact Set.disjoint_left.mp (F.disjoint hW hY₁ h') haW haY₁
        exact Set.disjoint_left.mp hdisjY (hWY₁ ▸ hcW) hcY₂
      have hsp_T1 : T₁.HasQuartetSplit a b c d :=
        (T₁.hasQuartetSplit_iff_pathsDisjoint hab hac had hbc hbd hcd).mpr hpd_T1
      have hQ_inc : {a, b, c, d} ∈ incompatibleQuartets T i₀ := by
        rw [mem_incompatibleQuartets_iff]
        refine ⟨i, isIncompatibleQuartet_iff.mpr ⟨?_, fun hiso ↦ ?_⟩⟩
        · exact ncard_eq_four_iff.mpr ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
        · exact hnot_Ti
            (((T₁.restrictIso_quartet_iff (T i) hab hac had hbc hbd hcd).mp hiso).1.mp hsp_T1)
      obtain ⟨e, heE, heQ⟩ := hfeas_Q {a, b, c, d} hQ_inc
      rw [T₁.quartetEdges_eq_of_hasQuartetSplit hsp_T1, Set.mem_union] at heQ
      rcases heQ with heab | hecd
      · exact Set.disjoint_left.mp hab_E heab heE
      · exact Set.disjoint_left.mp hcd_E hecd heE
  · intro haf
    obtain ⟨haf_iso, haf_disj⟩ := isAgreementForest_iff.mp haf
    rw [isILPFeasible_iff]
    refine ⟨hE, fun Q hQ ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    obtain ⟨i, hinc⟩ := mem_incompatibleQuartets_iff.mp hQ
    obtain ⟨hcard4, hnotIso⟩ := isIncompatibleQuartet_iff.mp hinc
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := ncard_eq_four_iff.mp hcard4
    have hcontra_split : ∀ {p q r s : X},
        ({p, q, r, s} : Set X) = {a, b, c, d} → T₁.HasQuartetSplit p q r s → False := by
      intro p q r s hset hsp1
      obtain ⟨hpq, hpr, hps, hqr, hqs, hrs, -⟩ := T₁.hasQuartetSplit_iff.mp hsp1
      have hL_eq : T₁.quartetEdges {a, b, c, d} = T₁.pathEdgeSet p q ∪ T₁.pathEdgeSet r s := by
        rw [← hset, T₁.quartetEdges_eq_of_hasQuartetSplit hsp1]
      have hpq_E : Disjoint (T₁.pathEdgeSet p q) (E : Set (Sym2 T₁.V)) := by
        rw [Set.disjoint_left]
        intro e he heE
        exact hnone e heE (by rw [hL_eq]; exact Or.inl he)
      have hrs_E : Disjoint (T₁.pathEdgeSet r s) (E : Set (Sym2 T₁.V)) := by
        rw [Set.disjoint_left]
        intro e he heE
        exact hnone e heE (by rw [hL_eq]; exact Or.inr he)
      obtain ⟨Y₁, hY₁, hpY₁, hqY₁⟩ := (T₁.same_part_partitionOfEdges_iff E p q).mpr hpq_E
      obtain ⟨Y₂, hY₂, hrY₂, hsY₂⟩ := (T₁.same_part_partitionOfEdges_iff E r s).mpr hrs_E
      by_cases h12 : Y₁ = Y₂
      · subst h12
        have hQsub : ({a, b, c, d} : Set X) ⊆ Y₁ := by
          rw [← hset]; intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hisoY := haf_iso i₀ i Y₁ hY₁
        exact ((restrictIso_iff_no_incompatible_quartets T₁ (T i)
          (finpartition_nonempty F hY₁)).mp hisoY) {a, b, c, d} hQsub hinc
      · have hsub_disj := haf_disj i Y₁ hY₁ Y₂ hY₂ h12
        have hpd_i : PathsDisjoint (T i) p q r s := by
          rw [pathsDisjoint_iff]
          have hle1 : (T i).isTree.pathSubgraph ((T i).leaf p) ((T i).leaf q) ≤
              (T i).subtree Y₁ := by
            rw [← (T i).subtree_pair_eq_pathSubgraph]
            exact (T i).subtree_mono (by intro x hx; rcases hx with rfl | rfl <;> assumption)
          have hle2 : (T i).isTree.pathSubgraph ((T i).leaf r) ((T i).leaf s) ≤
              (T i).subtree Y₂ := by
            rw [← (T i).subtree_pair_eq_pathSubgraph]
            exact (T i).subtree_mono (by intro x hx; rcases hx with rfl | rfl <;> assumption)
          exact hsub_disj.mono (Subgraph.verts_mono hle1) (Subgraph.verts_mono hle2)
        have hsp_i : (T i).HasQuartetSplit p q r s :=
          ((T i).hasQuartetSplit_iff_pathsDisjoint hpq hpr hps hqr hqs hrs).mpr hpd_i
        have hiso_Q : T₁.RestrictIso (T i) {p, q, r, s} := by
          rw [T₁.restrictIso_quartet_iff (T i) hpq hpr hps hqr hqs hrs]
          have hn1 := T₁.not_hasQuartetSplit_swap hsp1
          have hni := (T i).not_hasQuartetSplit_swap hsp_i
          exact ⟨⟨fun _ ↦ hsp_i, fun _ ↦ hsp1⟩,
            ⟨fun h ↦ (hn1.1 h).elim, fun h ↦ (hni.1 h).elim⟩,
            ⟨fun h ↦ (hn1.2 h).elim, fun h ↦ (hni.2 h).elim⟩⟩
        rw [hset] at hiso_Q
        exact hnotIso hiso_Q
    rcases T₁.exists_quartetSplit hab hac had hbc hbd hcd with hs | hs | hs
    · exact hcontra_split rfl hs
    · exact hcontra_split (by ext x; simp; tauto) hs
    · exact hcontra_split (by ext x; simp; tauto) hs

/-- **Corollary 3.2** (`cor:main`, `main.tex:344-349`): A subset `E ⊆ E(T i₀)` is an optimal
solution of ILP (1) if and only if `ℱ_E = (T i₀).partitionOfEdges E` is a maximum agreement
forest of `T` and `|E| = |ℱ_E| - 1`. -/
theorem ilp_optimal_iff_maf (T : ι → BinaryPhyloTree X) (i₀ : ι)
    {E : Finset (Sym2 (T i₀).V)} (hE : E ⊆ (T i₀).edges) :
    IsILPOptimal T i₀ E ↔
      IsMaxAgreementForest T ((T i₀).partitionOfEdges E) ∧
        E.card = ((T i₀).partitionOfEdges E).parts.card - 1 := by
  have hpos : 0 < ((T i₀).partitionOfEdges E).parts.card := (T i₀).card_partitionOfEdges_pos E
  rw [isILPOptimal_iff, isMaxAgreementForest_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have haf : IsAgreementForest T ((T i₀).partitionOfEdges E) :=
      (ilp_feasible_iff_agreementForest T i₀ hE).mp hfeas
    have hle_parts : ((T i₀).partitionOfEdges E).parts.card ≤ E.card + 1 :=
      (T i₀).card_partitionOfEdges_le hE
    obtain ⟨E', hE'_sub, hE'_part, hE'_card⟩ :=
      (T i₀).exists_edges_of_vertex_disjoint_partition ((T i₀).partitionOfEdges E)
        ((isAgreementForest_iff.mp haf).2 i₀)
    have hE'_feas : IsILPFeasible T i₀ E' := by
      rw [ilp_feasible_iff_agreementForest T i₀ hE'_sub, hE'_part]
      exact haf
    have hE_le_E' : E.card ≤ E'.card := hmin E' hE'_feas
    have hcard_eq : E.card + 1 = ((T i₀).partitionOfEdges E).parts.card := by omega
    refine ⟨⟨haf, fun F' hF' ↦ ?_⟩, by omega⟩
    obtain ⟨EF', hEF'_sub, hEF'_part, hEF'_card⟩ :=
      (T i₀).exists_edges_of_vertex_disjoint_partition F' ((isAgreementForest_iff.mp hF').2 i₀)
    have hEF'_feas : IsILPFeasible T i₀ EF' := by
      rw [ilp_feasible_iff_agreementForest T i₀ hEF'_sub, hEF'_part]
      exact hF'
    have hE_le := hmin EF' hEF'_feas
    omega
  · rintro ⟨⟨haf, hmaf⟩, hcard⟩
    have hfeas : IsILPFeasible T i₀ E :=
      (ilp_feasible_iff_agreementForest T i₀ hE).mpr haf
    refine ⟨hfeas, fun E' hE' ↦ ?_⟩
    have hE'_sub : E' ⊆ (T i₀).edges := (isILPFeasible_iff.mp hE').1
    have hE'_af : IsAgreementForest T ((T i₀).partitionOfEdges E') :=
      (ilp_feasible_iff_agreementForest T i₀ hE'_sub).mp hE'
    have hle1 : ((T i₀).partitionOfEdges E).parts.card ≤
        ((T i₀).partitionOfEdges E').parts.card :=
      hmaf ((T i₀).partitionOfEdges E') hE'_af
    have hle2 : ((T i₀).partitionOfEdges E').parts.card ≤ E'.card + 1 :=
      (T i₀).card_partitionOfEdges_le hE'_sub
    omega

/-- Every family of binary phylogenetic trees admits an optimal ILP solution (and hence a MAF). -/
theorem exists_ilpOptimal (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    ∃ E : Finset (Sym2 (T i₀).V), IsILPOptimal T i₀ E := by
  classical
  let Feas : Finset (Finset (Sym2 (T i₀).V)) :=
    (T i₀).edges.powerset.filter fun E ↦ IsILPFeasible T i₀ E
  have hfull : (T i₀).edges ∈ Feas := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rw [isILPFeasible_iff]
    refine ⟨Finset.Subset.rfl, fun Q hQ ↦ ?_⟩
    obtain ⟨i, hinc⟩ := mem_incompatibleQuartets_iff.mp hQ
    obtain ⟨h4, -⟩ := isIncompatibleQuartet_iff.mp hinc
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := ncard_eq_four_iff.mp h4
    have hex_edge : ∀ {p q r s : X}, ({p, q, r, s} : Set X) = {a, b, c, d} →
        (T i₀).HasQuartetSplit p q r s →
        ∃ e ∈ (T i₀).edges, e ∈ (T i₀).quartetEdges {a, b, c, d} := by
      intro p q r s hset hsp
      obtain ⟨hpq, -⟩ := (T i₀).hasQuartetSplit_iff.mp hsp
      let path := (T i₀).isTree.uniquePath ((T i₀).leaf p) ((T i₀).leaf q)
      have hne : (T i₀).leaf p ≠ (T i₀).leaf q := fun h ↦ hpq ((T i₀).leaf.injective h)
      have hlen : 0 < path.length := by
        rw [(T i₀).isTree.uniquePath_length_eq_dist]
        exact (T i₀).isTree.connected.pos_dist_of_ne hne
      let e := s(path.getVert 0, path.getVert 1)
      have he_mem : e ∈ path.edges := getVert_pair_mem_edges path hlen
      have he_path : e ∈ (T i₀).pathEdgeSet p q := by
        rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, (T i₀).subtree_pair_eq_pathSubgraph,
          IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
        exact he_mem
      have he_Q : e ∈ (T i₀).quartetEdges {a, b, c, d} := by
        rw [← hset, (T i₀).quartetEdges_eq_of_hasQuartetSplit hsp]
        exact Or.inl he_path
      exact ⟨e, ((T i₀).mem_edges_iff).mpr ((T i₀).quartetEdges_subset_edgeSet _ he_Q), he_Q⟩
    rcases (T i₀).exists_quartetSplit hab hac had hbc hbd hcd with hs | hs | hs
    · exact hex_edge rfl hs
    · exact hex_edge (by ext x; simp; tauto) hs
    · exact hex_edge (by ext x; simp; tauto) hs
  obtain ⟨E, hEF, hEmin⟩ := Feas.exists_min_image Finset.card ⟨(T i₀).edges, hfull⟩
  refine ⟨E, isILPOptimal_iff.mpr ⟨(Finset.mem_filter.mp hEF).2, fun E' hE' ↦ hEmin E' ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (isILPFeasible_iff.mp hE').1, hE'⟩

end ILPTheorems

end Papers.arxiv_2409_08440
