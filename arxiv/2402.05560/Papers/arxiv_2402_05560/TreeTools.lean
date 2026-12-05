module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Tight Approximation Bounds
   on a Simple Algorithm for Minimum Average Search Time in Trees", arXiv:2402.05560,
   https://arxiv.org/abs/2402.05560. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Partition Tools, Centroids, and Balanced Edges

This module develops foundational properties of edge cuts, connected subtrees, vertex-weighted
balance, and tree centroids on finite `SimpleGraph.IsTree` graphs, together with formal proofs
of Claim 1 (`cl:centroid1`) and Claim 2 (`cl:centroid2`) from `arXiv:2402.05560`
(`main.tex:142-149`).

## Main definitions

* `Papers.arxiv_2402_05560.compSide`: the side of an edge `s(u, v)` containing `u` after
  deleting `s(u, v)` from `G`.
* `Papers.arxiv_2402_05560.IsEdgeIn`: predicate that `e` is an edge of `G` with both endpoints
  in `S`.
* `Papers.arxiv_2402_05560.setWeight`: total vertex weight of a vertex subset `S`.
* `Papers.arxiv_2402_05560.edgeMaxWeight`: maximum component weight produced by removing edge `e`
  from the induced subtree on `S`.
* `Papers.arxiv_2402_05560.IsBalancedEdgeOn`, `IsBalancedEdge`, `IsUnweightedBalancedEdge`:
  weighted and unweighted balanced edges of a tree.
* `Papers.arxiv_2402_05560.IsCentroid`: centroid vertex of a finite tree.

## Main results

* `Papers.arxiv_2402_05560.exists_isCentroid`: every finite tree contains a centroid.
* `Papers.arxiv_2402_05560.balancedEdge_incident_centroid`: Claim 1 (`cl:centroid1`).
* `Papers.arxiv_2402_05560.endpoint_isCentroid_of_balancedEdge`: Claim 2 (`cl:centroid2`).
-/

public section

namespace Papers.arxiv_2402_05560

open SimpleGraph

section TreeSides

variable {V : Type*}

/-- Predicate that `e` is an edge of the induced subgraph `G[S]`. -/
def IsEdgeIn (G : SimpleGraph V) (S : Set V) (e : Sym2 V) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∈ S ∧ G.Adj u v

/-- Explicit characterization of `IsEdgeIn`. -/
theorem isEdgeIn_iff {G : SimpleGraph V} {S : Set V} {e : Sym2 V} :
    IsEdgeIn G S e ↔ ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∈ S ∧ G.Adj u v := Iff.rfl

theorem isEdgeIn_mk_iff {G : SimpleGraph V} {S : Set V} {u v : V} :
    IsEdgeIn G S s(u, v) ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  constructor
  · rintro ⟨a, b, heq, ha, hb, hab⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, rfl, hu, hv, huv⟩

theorem isEdgeIn_univ_iff {G : SimpleGraph V} {e : Sym2 V} :
    IsEdgeIn G Set.univ e ↔ e ∈ G.edgeSet := by
  induction e with
  | h u v => simp [isEdgeIn_mk_iff]

/-- The vertex set of the connected component of `G \ {s(u, v)}` containing `u`. -/
def compSide (G : SimpleGraph V) (u v : V) : Set V :=
  {x : V | (G.deleteEdges {s(u, v)}).Reachable u x}

/-- Membership characterization of `compSide`. -/
theorem mem_compSide_iff {G : SimpleGraph V} {u v x : V} :
    x ∈ compSide G u v ↔ (G.deleteEdges {s(u, v)}).Reachable u x := Iff.rfl

/-- An endpoint `u` always lies in `compSide G u v`. -/
@[simp]
theorem mem_compSide_self {G : SimpleGraph V} {u v : V} : u ∈ compSide G u v :=
  Reachable.refl u

/-- In a tree, the other endpoint `v` of an edge `s(u, v)` does not lie in `compSide G u v`. -/
theorem not_mem_compSide_other {G : SimpleGraph V} (hG : G.IsTree) {u v : V} (hadj : G.Adj u v) :
    v ∉ compSide G u v := by
  have hbridge : G.IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj
  exact SimpleGraph.isBridge_iff.mp hbridge

/-- In a tree, `compSide G u v` and `compSide G v u` are disjoint for every edge `s(u, v)`. -/
theorem disjoint_compSide {G : SimpleGraph V} (hG : G.IsTree) {u v : V} (hadj : G.Adj u v) :
    Disjoint (compSide G u v) (compSide G v u) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  have hvu : (G.deleteEdges {s(u, v)}).Reachable u v := by
    rw [mem_compSide_iff, Sym2.eq_swap] at hxv
    exact hxu.trans hxv.symm
  exact not_mem_compSide_other hG hadj hvu

/-- Every vertex of a tree is reachable from `u` or from `v` after deleting an edge `s(u, v)`. -/
theorem mem_compSide_or_swap {G : SimpleGraph V} (hG : G.IsTree) {u v : V} (hadj : G.Adj u v)
    (x : V) : x ∈ compSide G u v ∨ x ∈ compSide G v u := by
  classical
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath u x
  by_cases he : s(u, v) ∈ p.edges
  · right
    have hv : v ∈ p.support := p.snd_mem_support_of_mem_edges he
    have hdrop_ne : s(u, v) ∉ (p.dropUntil v hv).edges := by
      intro hmem
      have htake_ne : s(u, v) ∈ (p.takeUntil v hv).edges := by
        have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := not_mem_compSide_other hG hadj
        exact (p.takeUntil v hv).mem_edges_of_not_reachable_deleteEdges hnot
      exact hp.isTrail.disjoint_edges_takeUntil_dropUntil hv htake_ne hmem
    rw [mem_compSide_iff, Sym2.eq_swap, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    exact ⟨p.dropUntil v hv, hdrop_ne⟩
  · left
    rw [mem_compSide_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    exact ⟨p, he⟩

/-- In a tree, `compSide G u v` and `compSide G v u` partition `Set.univ`. -/
theorem union_compSide {G : SimpleGraph V} (hG : G.IsTree) {u v : V} (hadj : G.Adj u v) :
    compSide G u v ∪ compSide G v u = Set.univ := by
  ext x
  simp [mem_compSide_or_swap hG hadj x]

/-- In a tree, the complement of `compSide G u v` is `compSide G v u`. -/
theorem compSide_compl {G : SimpleGraph V} (hG : G.IsTree) {u v : V} (hadj : G.Adj u v) :
    (compSide G u v)ᶜ = compSide G v u := by
  ext x
  constructor
  · intro hx
    rcases mem_compSide_or_swap hG hadj x with h | h
    · exact absurd h hx
    · exact h
  · intro hx hxu
    exact Set.disjoint_left.mp (disjoint_compSide hG hadj) hxu hx

/-- A vertex `x` lies in `compSide G u v` iff the unique path from `u` to `x` avoids `s(u, v)`. -/
theorem mem_compSide_iff_not_mem_path_edges {G : SimpleGraph V} (hG : G.IsTree) {u v x : V}
    {p : G.Walk u x} (hp : p.IsPath) :
    x ∈ compSide G u v ↔ s(u, v) ∉ p.edges := by
  classical
  rw [mem_compSide_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  constructor
  · rintro ⟨q, hq⟩
    have hq_path : q.toPath.1 = p :=
      congrArg Subtype.val ((hG.isAcyclic.subsingleton_path u x).elim q.toPath ⟨p, hp⟩)
    rw [← hq_path]
    intro hmem
    exact hq (SimpleGraph.Walk.edges_toPath_subset_edges q hmem)
  · intro h
    exact ⟨p, h⟩

/-- Any connected induced subgraph of a tree is itself a tree. -/
theorem isTree_induce_of_connected {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    (hS : (G.induce S).Connected) : (G.induce S).IsTree :=
  ⟨hS, hG.isAcyclic.induce S⟩

private lemma mem_of_mem_support_map_induce {G : SimpleGraph V} {S : Set V} {x y : ↑S}
    (w : (G.induce S).Walk x y) {z : V}
    (hz : z ∈ (w.map (SimpleGraph.Embedding.induce S).toHom).support) : z ∈ S := by
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨⟨u, hu⟩, _, rfl⟩ := List.mem_map.mp hz
  exact hu

/-- In a tree, the unique path between two vertices of a connected induced subgraph stays inside
that subgraph. -/
theorem mem_of_mem_support_of_connected {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    (hS : (G.induce S).Connected) {x y : V} (hx : x ∈ S) (hy : y ∈ S) {p : G.Walk x y}
    (hp : p.IsPath) {z : V} (hz : z ∈ p.support) : z ∈ S := by
  obtain ⟨q, hq⟩ := hS.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  have hqG : (q.map f.toHom).IsPath := hq.map f.injective
  have heq : q.map f.toHom = p :=
    congrArg Subtype.val ((hG.isAcyclic.subsingleton_path x y).elim ⟨q.map f.toHom, hqG⟩ ⟨p, hp⟩)
  rw [← heq] at hz
  exact mem_of_mem_support_map_induce q hz

/-- In a tree, reachability in `(G \ {e})[S]` coincides with reachability in `G \ {e}` for vertices
of any connected subset `S`. -/
theorem reachable_deleteEdges_induce_iff {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    (hS : (G.induce S).Connected) {e : Sym2 V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ((G.deleteEdges {e}).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ↔
      (G.deleteEdges {e}).Reachable x y := by
  classical
  constructor
  · intro h
    exact h.map (SimpleGraph.Embedding.induce S).toHom
  · rintro ⟨w⟩
    let wG : G.Walk x y := w.map (Hom.ofLE (SimpleGraph.deleteEdges_le {e}))
    have he_not : e ∉ wG.edges := by
      dsimp only [wG]
      rw [SimpleGraph.Walk.edges_map]
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      have : e' = e := by simpa using heq
      subst this
      have hset := w.edges_subset_edgeSet he'
      rw [SimpleGraph.edgeSet_deleteEdges] at hset
      exact hset.2 rfl
    have hp_not : e ∉ wG.toPath.1.edges := fun hmem ↦
      he_not (SimpleGraph.Walk.edges_toPath_subset_edges wG hmem)
    have hp_S : ∀ z ∈ wG.toPath.1.support, z ∈ S := fun z hz ↦
      mem_of_mem_support_of_connected hG hS hx hy wG.toPath.2 hz
    let pDel : (G.deleteEdges {e}).Walk x y :=
      wG.toPath.1.transfer (G.deleteEdges {e}) fun e' he' ↦ by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨wG.toPath.1.edges_subset_edgeSet he', fun hEq ↦ hp_not (hEq ▸ he')⟩
    have hpDel_S : ∀ z ∈ pDel.support, z ∈ S := by
      intro z hz
      dsimp only [pDel] at hz
      rw [SimpleGraph.Walk.support_transfer] at hz
      exact hp_S z hz
    exact ⟨pDel.induce S hpDel_S⟩

/-- If an edge `s(u, v)` crosses from `compSide G u v` to a vertex `y` via an edge `s(x, y)`
different from `s(u, v)`, then `y` stays on the same side. -/
theorem mem_compSide_of_adj {G : SimpleGraph V} {u v x y : V} (hx : x ∈ compSide G u v)
    (hadj : G.Adj x y) (hne : s(x, y) ≠ s(u, v)) : y ∈ compSide G u v := by
  rw [mem_compSide_iff] at hx ⊢
  exact hx.trans (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩).reachable

/-- If `x ∈ compSide G u v` and `y ∈ compSide G v u` are adjacent in a tree `G`, then
`s(x, y) = s(u, v)`. -/
theorem edge_eq_of_adj_compSide {G : SimpleGraph V} (hG : G.IsTree) {u v x y : V}
    (hadj : G.Adj u v) (hxy : G.Adj x y) (hx : x ∈ compSide G u v) (hy : y ∈ compSide G v u) :
    s(x, y) = s(u, v) := by
  by_contra hne
  have hy' : y ∈ compSide G u v := mem_compSide_of_adj hx hxy hne
  exact Set.disjoint_left.mp (disjoint_compSide hG hadj) hy' hy

/-- Cutting a connected subtree `S` along an internal edge `s(u, v)` yields a connected subtree
`S ∩ compSide G u v`. -/
theorem connected_induce_inter_compSide {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    (hS : (G.induce S).Connected) {u v : V} (hu : u ∈ S) :
    (G.induce (S ∩ compSide G u v)).Connected := by
  have hne : Nonempty ↑(S ∩ compSide G u v) := ⟨⟨u, hu, mem_compSide_self⟩⟩
  refine ⟨fun ⟨x, hxS, hxu⟩ ⟨y, hyS, hyu⟩ ↦ ?_⟩
  have hreach_del : (G.deleteEdges {s(u, v)}).Reachable x y := hxu.symm.trans hyu
  have hreach_ind : ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ :=
    (reachable_deleteEdges_induce_iff hG hS hxS hyS).mpr hreach_del
  obtain ⟨w⟩ := hreach_ind
  let wDel := w.map (SimpleGraph.Embedding.induce S).toHom
  let wG := wDel.map (Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))
  have hwG_S : ∀ z ∈ wG.support, z ∈ S := by
    intro z hz
    have hz' : z ∈ wDel.support := by
      rw [SimpleGraph.Walk.support_map] at hz
      simpa using hz
    exact mem_of_mem_support_map_induce w hz'
  have hwG_side : ∀ z ∈ wG.support, z ∈ compSide G u v := by
    intro z hz
    have hz' : z ∈ wDel.support := by
      rw [SimpleGraph.Walk.support_map] at hz
      simpa using hz
    rw [SimpleGraph.Walk.support_map] at hz'
    obtain ⟨z', hz'', rfl⟩ := List.mem_map.mp hz'
    have h1 : ((G.deleteEdges {s(u, v)}).induce S).Reachable ⟨x, hxS⟩ z' :=
      w.reachable_of_mem_support (SimpleGraph.Walk.start_mem_support w) hz''
    exact hxu.trans (h1.map (SimpleGraph.Embedding.induce S).toHom)
  exact ⟨wG.induce (S ∩ compSide G u v) fun z hz ↦ ⟨hwG_S z hz, hwG_side z hz⟩⟩

/-- Each side `compSide G u v` of an edge in a tree induces a connected subtree. -/
theorem connected_induce_compSide {G : SimpleGraph V} (hG : G.IsTree) {u v : V} :
    (G.induce (compSide G u v)).Connected := by
  have hneU : Nonempty ↑(Set.univ : Set V) := ⟨⟨u, Set.mem_univ u⟩⟩
  have hU : (G.induce (Set.univ : Set V)).Connected := by
    refine ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ ?_⟩
    obtain ⟨w⟩ := hG.connected x y
    exact ⟨w.induce Set.univ fun _ _ ↦ trivial⟩
  have h := connected_induce_inter_compSide hG hU (v := v) (Set.mem_univ u)
  rwa [Set.univ_inter] at h

/-- A connected subset `S` of a tree that does not contain both endpoints of an edge `s(u, v)`
lies wholly on one side of `s(u, v)`. -/
theorem subset_compSide_of_not_both_mem {G : SimpleGraph V} (hG : G.IsTree) {S : Set V}
    (hS : (G.induce S).Connected) {u v : V} (hadj : G.Adj u v) (huv : ¬ (u ∈ S ∧ v ∈ S)) :
    S ⊆ compSide G u v ∨ S ⊆ compSide G v u := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hS.nonempty
  rcases mem_compSide_or_swap hG hadj x₀ with hx₀u | hx₀v
  · left
    intro y hy
    by_contra hy_not
    have hyv : y ∈ compSide G v u := by
      rw [← compSide_compl hG hadj]; exact hy_not
    obtain ⟨w⟩ := hS ⟨x₀, hx₀⟩ ⟨y, hy⟩
    let wG := w.map (SimpleGraph.Embedding.induce S).toHom
    have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable x₀ y := by
      intro hxy
      exact not_mem_compSide_other hG hadj
        ((hx₀u.trans hxy).trans (by rw [mem_compSide_iff, Sym2.eq_swap] at hyv; exact hyv.symm))
    have he : s(u, v) ∈ wG.edges := wG.mem_edges_of_not_reachable_deleteEdges hnot
    have hu_supp : u ∈ wG.support := wG.fst_mem_support_of_mem_edges he
    have hv_supp : v ∈ wG.support := wG.snd_mem_support_of_mem_edges he
    exact huv ⟨mem_of_mem_support_map_induce w hu_supp, mem_of_mem_support_map_induce w hv_supp⟩
  · right
    intro y hy
    by_contra hy_not
    have hyu : y ∈ compSide G u v := by
      rcases mem_compSide_or_swap hG hadj y with h | h
      · exact h
      · exact absurd h hy_not
    obtain ⟨w⟩ := hS ⟨x₀, hx₀⟩ ⟨y, hy⟩
    let wG := w.map (SimpleGraph.Embedding.induce S).toHom
    have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable x₀ y := by
      intro hxy
      have hx₀v' : (G.deleteEdges {s(u, v)}).Reachable v x₀ := by
        rw [mem_compSide_iff, Sym2.eq_swap] at hx₀v; exact hx₀v
      exact not_mem_compSide_other hG hadj ((hyu.trans hxy.symm).trans hx₀v'.symm)
    have he : s(u, v) ∈ wG.edges := wG.mem_edges_of_not_reachable_deleteEdges hnot
    have hu_supp : u ∈ wG.support := wG.fst_mem_support_of_mem_edges he
    have hv_supp : v ∈ wG.support := wG.snd_mem_support_of_mem_edges he
    exact huv ⟨mem_of_mem_support_map_induce w hu_supp, mem_of_mem_support_map_induce w hv_supp⟩

/-- If `S₁` and `S₂` are disjoint connected subsets of a tree joined by an edge `s(u, v)` with
`u ∈ S₁` and `v ∈ S₂`, then `S₁ ⊆ compSide G u v` and `S₂ ⊆ compSide G v u`. -/
theorem subset_compSide_of_disjoint_adj {G : SimpleGraph V} (hG : G.IsTree) {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected) (hdisj : Disjoint S₁ S₂)
    {u v : V} (hadj : G.Adj u v) (hu : u ∈ S₁) (hv : v ∈ S₂) :
    S₁ ⊆ compSide G u v ∧ S₂ ⊆ compSide G v u := by
  have hv_not₁ : v ∉ S₁ := fun hv1 ↦ Set.disjoint_left.mp hdisj hv1 hv
  have hu_not₂ : u ∉ S₂ := fun hu2 ↦ Set.disjoint_left.mp hdisj hu hu2
  constructor
  · rcases subset_compSide_of_not_both_mem hG h₁ hadj (fun h ↦ hv_not₁ h.2) with h | h
    · exact h
    · exact absurd (h hu) (not_mem_compSide_other hG hadj.symm)
  · rcases subset_compSide_of_not_both_mem hG h₂ hadj (fun h ↦ hu_not₂ h.1) with h | h
    · exact absurd (h hv) (not_mem_compSide_other hG hadj)
    · exact h

/-- The union of two connected subsets joined by an edge is connected. -/
theorem connected_induce_union_of_adj {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    {u v : V} (hadj : G.Adj u v) (hu : u ∈ S₁) (hv : v ∈ S₂) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  have hne : Nonempty ↑(S₁ ∪ S₂) := ⟨⟨u, Or.inl hu⟩⟩
  let incl₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) :=
    ⟨Set.inclusion Set.subset_union_left, fun h ↦ h⟩
  let incl₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) :=
    ⟨Set.inclusion Set.subset_union_right, fun h ↦ h⟩
  have lift₁ : ∀ x (hx : x ∈ S₁), (G.induce (S₁ ∪ S₂)).Reachable ⟨x, Or.inl hx⟩ ⟨u, Or.inl hu⟩ := by
    intro x hx
    exact (h₁ ⟨x, hx⟩ ⟨u, hu⟩).map incl₁
  have lift₂ : ∀ y (hy : y ∈ S₂), (G.induce (S₁ ∪ S₂)).Reachable ⟨y, Or.inr hy⟩ ⟨v, Or.inr hv⟩ := by
    intro y hy
    exact (h₂ ⟨y, hy⟩ ⟨v, hv⟩).map incl₂
  have huv : (G.induce (S₁ ∪ S₂)).Reachable ⟨u, Or.inl hu⟩ ⟨v, Or.inr hv⟩ :=
    SimpleGraph.Adj.reachable hadj
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
  · exact (lift₁ x hx₁).trans (lift₁ y hy₁).symm
  · exact ((lift₁ x hx₁).trans huv).trans (lift₂ y hy₂).symm
  · exact ((lift₂ x hx₂).trans huv.symm).trans (lift₁ y hy₁).symm
  · exact (lift₂ x hx₂).trans (lift₂ y hy₂).symm

/-- If an edge `s(x, y)` lies strictly inside `compSide G u c`, then one of `compSide G x y` or
`compSide G y x` is a strict subset of `compSide G u c`. -/
theorem compSide_ssubset_of_mem_compSide {G : SimpleGraph V} (hG : G.IsTree) {c u x y : V}
    (hcu : G.Adj c u) (hxy : G.Adj x y) (hx : x ∈ compSide G u c) (hy : y ∈ compSide G u c) :
    compSide G x y ⊂ compSide G u c ∨ compSide G y x ⊂ compSide G u c := by
  have hconn_cu : (G.induce (compSide G c u)).Connected := connected_induce_compSide hG
  have hnot_x : x ∉ compSide G c u :=
    fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hcu) h hx
  rcases subset_compSide_of_not_both_mem hG hconn_cu hxy (fun h ↦ hnot_x h.1) with hsub | hsub
  · right
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      rw [← compSide_compl hG hcu]
      intro hzc
      exact Set.disjoint_left.mp (disjoint_compSide hG hxy) (hsub hzc) hz
    · intro heq
      have hx_in : x ∈ compSide G y x := by rw [heq]; exact hx
      exact not_mem_compSide_other hG hxy.symm hx_in
  · left
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      rw [← compSide_compl hG hcu]
      intro hzc
      exact Set.disjoint_left.mp (disjoint_compSide hG hxy) hz (hsub hzc)
    · intro heq
      have hy_in : y ∈ compSide G x y := by rw [heq]; exact hy
      exact not_mem_compSide_other hG hxy hy_in

/-- Removing vertex `c` from a tree `G` splits `G \ {c}` into components `compSide G u c` for
neighbors `u` of `c`. -/
theorem reachable_induce_compl_iff_compSide {G : SimpleGraph V} (hG : G.IsTree) {c u x : V}
    (hcu : G.Adj c u) (hx : x ≠ c) :
    (G.induce {c}ᶜ).Reachable ⟨u, hcu.ne.symm⟩ ⟨x, hx⟩ ↔ x ∈ compSide G u c := by
  classical
  constructor
  · rintro ⟨w⟩
    let wG := w.map (SimpleGraph.Embedding.induce ({c}ᶜ : Set V)).toHom
    have hc_not : c ∉ wG.support := fun hc ↦ mem_of_mem_support_map_induce w hc rfl
    have he_not : s(u, c) ∉ wG.edges := fun he ↦ hc_not (wG.snd_mem_support_of_mem_edges he)
    rw [mem_compSide_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    exact ⟨wG, he_not⟩
  · intro hxu
    obtain ⟨w, hw⟩ :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp (mem_compSide_iff.mp hxu)
    have hp_not : s(u, c) ∉ w.toPath.1.edges := fun hmem ↦
      hw (SimpleGraph.Walk.edges_toPath_subset_edges w hmem)
    have hc_not : c ∉ w.toPath.1.support := by
      intro hc_mem
      have hcu_path : (Walk.cons hcu.symm Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hcu.ne.symm])
      have htake_eq : w.toPath.1.takeUntil c hc_mem = Walk.cons hcu.symm Walk.nil := by
        have h1 := w.toPath.2.takeUntil hc_mem
        exact congrArg Subtype.val ((hG.isAcyclic.subsingleton_path u c).elim ⟨_, h1⟩ ⟨_, hcu_path⟩)
      have he_take : s(u, c) ∈ (w.toPath.1.takeUntil c hc_mem).edges := by
        rw [htake_eq]; simp
      exact hp_not (w.toPath.1.edges_takeUntil_subset_edges hc_mem he_take)
    exact ⟨w.toPath.1.induce {c}ᶜ fun z hz hzc ↦ hc_not (hzc ▸ hz)⟩

/-- Every vertex `x ≠ c` of a tree `G` lies in `compSide G u c` for some neighbor `u` of `c`. -/
theorem exists_adj_mem_compSide {G : SimpleGraph V} (hG : G.IsTree) {c x : V} (hx : x ≠ c) :
    ∃ u : V, G.Adj c u ∧ x ∈ compSide G u c := by
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath c x
  cases p with
  | nil => exact absurd rfl hx
  | @cons _ u _ hcu p' =>
    refine ⟨u, hcu, ?_⟩
    have hnot : s(u, c) ∉ p'.edges := by
      have htrail := hp.isTrail
      rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htrail
      rw [Sym2.eq_swap]
      exact htrail.1
    rw [mem_compSide_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    exact ⟨p', hnot⟩

end TreeSides

section WeightsAndBalance

variable {V : Type*} [Fintype V]

/-- Total weight of a subset `S : Set V` with respect to vertex weights `w : V → ℝ`. -/
noncomputable def setWeight (w : V → ℝ) (S : Set V) : ℝ := by
  classical exact ∑ x : V, S.indicator w x

@[simp]
theorem setWeight_empty (w : V → ℝ) : setWeight w ∅ = 0 := by
  classical
  simp [setWeight]

@[simp]
theorem setWeight_univ (w : V → ℝ) : setWeight w Set.univ = ∑ x : V, w x := by
  classical
  simp [setWeight]

@[simp]
theorem setWeight_singleton (w : V → ℝ) (v : V) : setWeight w {v} = w v := by
  classical
  simp [setWeight, Set.indicator_singleton]

theorem setWeight_union_of_disjoint (w : V → ℝ) {S₁ S₂ : Set V} (h : Disjoint S₁ S₂) :
    setWeight w (S₁ ∪ S₂) = setWeight w S₁ + setWeight w S₂ := by
  classical
  simp only [setWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact congrFun (Set.indicator_union_of_disjoint h w) x

theorem setWeight_nonneg {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Set V) :
    0 ≤ setWeight w S := by
  classical
  refine Finset.sum_nonneg fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simpa [Set.indicator_of_mem hx] using hw x
  · simp [Set.indicator_of_notMem hx]

theorem setWeight_pos_of_nonempty {w : V → ℝ} (hw : ∀ x, 0 < w x) {S : Set V}
    (hS : S.Nonempty) : 0 < setWeight w S := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · by_cases hx : x ∈ S
    · simpa [Set.indicator_of_mem hx] using (hw x).le
    · simp [Set.indicator_of_notMem hx]
  · rw [Set.indicator_of_mem hx₀]
    exact hw x₀

theorem setWeight_mono {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    setWeight w S₁ ≤ setWeight w S₂ := by
  classical
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx₁ : x ∈ S₁
  · simp [Set.indicator_of_mem hx₁, Set.indicator_of_mem (h hx₁)]
  · by_cases hx₂ : x ∈ S₂
    · simpa [Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂] using hw x
    · simp [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₂]

theorem setWeight_strict_mono {w : V → ℝ} (hw : ∀ x, 0 < w x) {S₁ S₂ : Set V} (h : S₁ ⊂ S₂) :
    setWeight w S₁ < setWeight w S₂ := by
  classical
  obtain ⟨x₀, hx₀₂, hx₀₁⟩ := Set.exists_of_ssubset h
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · by_cases hx₁ : x ∈ S₁
    · simp [Set.indicator_of_mem hx₁, Set.indicator_of_mem (h.1 hx₁)]
    · by_cases hx₂ : x ∈ S₂
      · simpa [Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂] using (hw x).le
      · simp [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₂]
  · rw [Set.indicator_of_notMem hx₀₁, Set.indicator_of_mem hx₀₂]
    exact hw x₀

theorem setWeight_ones (S : Set V) : setWeight (fun _ : V ↦ (1 : ℝ)) S = (S.ncard : ℝ) := by
  classical
  rw [setWeight, Set.ncard_eq_toFinset_card']
  have hsum : (∑ x : V, S.indicator (fun _ ↦ (1 : ℝ)) x) = ∑ x ∈ S.toFinset, (1 : ℝ) := by
    have hf : S.toFinset = Finset.univ.filter (fun x : V ↦ x ∈ S) := by
      ext x; simp
    rw [hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Shifting vertex weights by a constant `ε` shifts `setWeight` by `ε * |S|`. -/
theorem setWeight_add_const (w : V → ℝ) (ε : ℝ) (S : Set V) :
    setWeight (fun x ↦ w x + ε) S = setWeight w S + ε * (S.ncard : ℝ) := by
  classical
  have hones := setWeight_ones S
  simp only [setWeight] at hones ⊢
  have hsum : ∀ x : V, S.indicator (fun x ↦ w x + ε) x =
      S.indicator w x + ε * S.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, hones]

/-- Total weight of `S` splits additively across any edge `s(u, v)` of a tree `G`. -/
theorem setWeight_inter_compSide_add {G : SimpleGraph V} (hG : G.IsTree) (w : V → ℝ) (S : Set V)
    {u v : V} (hadj : G.Adj u v) :
    setWeight w (S ∩ compSide G u v) + setWeight w (S ∩ compSide G v u) = setWeight w S := by
  have hdisj : Disjoint (S ∩ compSide G u v) (S ∩ compSide G v u) :=
    (disjoint_compSide hG hadj).mono Set.inter_subset_right Set.inter_subset_right
  rw [← setWeight_union_of_disjoint w hdisj, ← Set.inter_union_distrib_left,
    union_compSide hG hadj, Set.inter_univ]

/-- Maximum component weight produced by removing edge `e` from the induced subtree on `S`. -/
noncomputable def edgeMaxWeight (G : SimpleGraph V) (w : V → ℝ) (S : Set V) (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v ↦ max (setWeight w (S ∩ compSide G u v)) (setWeight w (S ∩ compSide G v u)),
      fun _ _ ↦ max_comm _ _⟩ e

@[simp]
theorem edgeMaxWeight_mk (G : SimpleGraph V) (w : V → ℝ) (S : Set V) (u v : V) :
    edgeMaxWeight G w S s(u, v) =
      max (setWeight w (S ∩ compSide G u v)) (setWeight w (S ∩ compSide G v u)) := by
  simp [edgeMaxWeight]

/-- An edge `e` of `G[S]` is balanced (for vertex weights `w`) if it minimizes the weight of the
largest component of `G[S] \ {e}` among all edges of `G[S]`. -/
def IsBalancedEdgeOn (G : SimpleGraph V) (w : V → ℝ) (S : Set V) (e : Sym2 V) : Prop :=
  IsEdgeIn G S e ∧ ∀ e', IsEdgeIn G S e' → edgeMaxWeight G w S e ≤ edgeMaxWeight G w S e'

/-- Explicit characterization of `IsBalancedEdgeOn`. -/
theorem isBalancedEdgeOn_iff {G : SimpleGraph V} {w : V → ℝ} {S : Set V} {e : Sym2 V} :
    IsBalancedEdgeOn G w S e ↔
      IsEdgeIn G S e ∧ ∀ e', IsEdgeIn G S e' → edgeMaxWeight G w S e ≤ edgeMaxWeight G w S e' :=
  Iff.rfl

/-- A balanced edge of `G` with respect to vertex weights `w`. -/
def IsBalancedEdge (G : SimpleGraph V) (w : V → ℝ) (e : Sym2 V) : Prop :=
  IsBalancedEdgeOn G w Set.univ e

/-- An unweighted balanced edge of `G` (vertex weights all `1`). -/
def IsUnweightedBalancedEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  IsBalancedEdge G (fun _ ↦ 1) e

/-- Every finite tree with at least two vertices has a balanced edge for any vertex weights `w`. -/
theorem exists_isBalancedEdgeOn {G : SimpleGraph V} {w : V → ℝ} {S : Set V}
    (he : ∃ e, IsEdgeIn G S e) : ∃ e, IsBalancedEdgeOn G w S e := by
  classical
  let E : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ IsEdgeIn G S e)
  have hE : E.Nonempty := by
    obtain ⟨e, heS⟩ := he
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, heS⟩⟩
  obtain ⟨e, heE, hmin⟩ := Finset.exists_min_image E (edgeMaxWeight G w S) hE
  refine ⟨e, (Finset.mem_filter.mp heE).2, fun e' he' ↦ ?_⟩
  exact hmin e' (Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'⟩)

/-- Key balance comparison lemma (used throughout Section 3): if `e` is a balanced edge of `G[S]`
under positive weights `w`, and another edge `e' = s(a, b)` of `G[S]` has one side `U` strictly
contained in one side `X` of `e`, then `w(U) ≤ w(S \ X)`. -/
theorem setWeight_le_of_balancedEdgeOn {G : SimpleGraph V} (hG : G.IsTree) {w : V → ℝ}
    (hw : ∀ x, 0 < w x) {S : Set V} {u v a b : V} (huv : G.Adj u v) (hab : G.Adj a b)
    (he : IsBalancedEdgeOn G w S s(u, v)) (he' : IsEdgeIn G S s(a, b))
    (hssub : S ∩ compSide G a b ⊂ S ∩ compSide G u v) :
    setWeight w (S ∩ compSide G a b) ≤ setWeight w (S ∩ compSide G v u) := by
  have hbal := he.2 s(a, b) he'
  rw [edgeMaxWeight_mk, edgeMaxWeight_mk] at hbal
  have hlt : setWeight w (S ∩ compSide G a b) < setWeight w (S ∩ compSide G u v) :=
    setWeight_strict_mono hw hssub
  have hsum_uv := setWeight_inter_compSide_add hG w S huv
  have hsum_ab := setWeight_inter_compSide_add hG w S hab
  have hle_max : setWeight w (S ∩ compSide G u v) ≤
      max (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) :=
    (le_max_left _ _).trans hbal
  rcases max_cases (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) with
    ⟨hmax, _⟩ | ⟨hmax, _⟩
  · linarith
  · linarith

/-- Key balance strict-side lemma (line 251 of `main.tex`): if `e` is a balanced edge of `G[S]`
lying strictly inside one side `S₁ = S ∩ compSide G a b` of another edge `s(a, b)` of `G[S]`, then
under positive weights `w`, the other side `S₂ = S ∩ compSide G b a` is strictly lighter than `S₁`.
-/
theorem setWeight_other_side_lt_of_balancedEdgeOn {G : SimpleGraph V} (hG : G.IsTree) {w : V → ℝ}
    (hw : ∀ x, 0 < w x) {S : Set V} (hS : (G.induce S).Connected) {u v a b : V}
    (huv : G.Adj u v) (hab : G.Adj a b) (haS : a ∈ S) (hbS : b ∈ S)
    (he : IsBalancedEdgeOn G w S s(u, v))
    (hu_in : u ∈ S ∩ compSide G a b) (hv_in : v ∈ S ∩ compSide G a b) :
    setWeight w (S ∩ compSide G b a) < setWeight w (S ∩ compSide G a b) := by
  have hbal := he.2 s(a, b) (isEdgeIn_mk_iff.mpr ⟨haS, hbS, hab⟩)
  rw [edgeMaxWeight_mk, edgeMaxWeight_mk] at hbal
  have hba_conn : (G.induce (S ∩ compSide G b a)).Connected :=
    connected_induce_inter_compSide hG hS hbS
  have hnot_u : u ∉ S ∩ compSide G b a :=
    fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) hu_in.2 h.2
  rcases subset_compSide_of_not_both_mem hG hba_conn huv (fun h ↦ hnot_u h.1) with hsub | hsub
  · have hss : S ∩ compSide G b a ⊂ S ∩ compSide G u v := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ⟨hx.1, hsub hx⟩, fun heq ↦ ?_⟩
      have : u ∈ S ∩ compSide G b a := heq ▸ ⟨hu_in.1, mem_compSide_self⟩
      exact hnot_u this
    have hlt := setWeight_strict_mono hw hss
    have : setWeight w (S ∩ compSide G u v) ≤
        max (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) :=
      (le_max_left _ _).trans hbal
    rcases max_cases (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) with
      ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · have hss : S ∩ compSide G b a ⊂ S ∩ compSide G v u := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ⟨hx.1, hsub hx⟩, fun heq ↦ ?_⟩
      have hv_not : v ∉ S ∩ compSide G b a :=
        fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) hv_in.2 h.2
      have : v ∈ S ∩ compSide G b a := heq ▸ ⟨hv_in.1, mem_compSide_self⟩
      exact hv_not this
    have hlt := setWeight_strict_mono hw hss
    have : setWeight w (S ∩ compSide G v u) ≤
        max (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) :=
      (le_max_right _ _).trans hbal
    rcases max_cases (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) with
      ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

end WeightsAndBalance

section Centroids

variable {V : Type*} [Fintype V]

/-- A vertex `c` is a *centroid* of a finite graph `G` if every connected component of `G \ {c}`
has at most `|V| / 2` vertices. -/
def IsCentroid (G : SimpleGraph V) (c : V) : Prop :=
  ∀ C : (G.induce {c}ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Fintype.card V

/-- Characterization of centroids of a tree in terms of incident edges `s(c, u)`. -/
theorem isCentroid_iff_forall_adj {G : SimpleGraph V} (hG : G.IsTree) {c : V} :
    IsCentroid G c ↔ ∀ u, G.Adj c u → 2 * (compSide G u c).ncard ≤ Fintype.card V := by
  constructor
  · intro hc u hcu
    let C : (G.induce {c}ᶜ).ConnectedComponent :=
      (G.induce {c}ᶜ).connectedComponentMk ⟨u, hcu.ne.symm⟩
    have hcard : C.supp.ncard = (compSide G u c).ncard := by
      have himg : Subtype.val '' C.supp = compSide G u c := by
        ext x
        constructor
        · rintro ⟨⟨y, hy⟩, hyC, rfl⟩
          have hreach : (G.induce {c}ᶜ).Reachable ⟨u, hcu.ne.symm⟩ ⟨y, hy⟩ :=
            ConnectedComponent.exact (ConnectedComponent.mem_supp_iff C ⟨y, hy⟩ |>.mp hyC).symm
          exact (reachable_induce_compl_iff_compSide hG hcu hy).mp hreach
        · intro hx
          have hxc : x ≠ c := fun h ↦ not_mem_compSide_other hG hcu.symm (h ▸ hx)
          refine ⟨⟨x, hxc⟩, ?_, rfl⟩
          rw [ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.sound
            ((reachable_induce_compl_iff_compSide hG hcu hxc).mpr hx).symm
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    simpa [hcard] using hc C
  · intro h C
    obtain ⟨⟨x, hx⟩, hxC⟩ := C.nonempty_supp
    obtain ⟨u, hcu, hxu⟩ := exists_adj_mem_compSide hG hx
    have hCeq : C = (G.induce {c}ᶜ).connectedComponentMk ⟨u, hcu.ne.symm⟩ := by
      have h1 : (G.induce {c}ᶜ).connectedComponentMk ⟨x, hx⟩ = C :=
        (ConnectedComponent.mem_supp_iff C ⟨x, hx⟩).mp hxC
      have h2 : (G.induce {c}ᶜ).Reachable ⟨u, hcu.ne.symm⟩ ⟨x, hx⟩ :=
        (reachable_induce_compl_iff_compSide hG hcu hx).mpr hxu
      rw [← h1]
      exact (ConnectedComponent.sound h2).symm
    have hcard : C.supp.ncard = (compSide G u c).ncard := by
      have himg : Subtype.val '' C.supp = compSide G u c := by
        ext y
        constructor
        · rintro ⟨⟨z, hz⟩, hzC, rfl⟩
          rw [hCeq, ConnectedComponent.mem_supp_iff] at hzC
          exact (reachable_induce_compl_iff_compSide hG hcu hz).mp
            (ConnectedComponent.exact hzC.symm)
        · intro hy
          have hyc : y ≠ c := fun h0 ↦ not_mem_compSide_other hG hcu.symm (h0 ▸ hy)
          refine ⟨⟨y, hyc⟩, ?_, rfl⟩
          rw [hCeq, ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.sound
            ((reachable_induce_compl_iff_compSide hG hcu hyc).mpr hy).symm
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [hcard]
    exact h u hcu

/-- Sum of cardinalities of `compSide G u v` and `compSide G v u` equals `Fintype.card V`. -/
theorem ncard_compSide_add {G : SimpleGraph V} (hG : G.IsTree) {u v : V} (hadj : G.Adj u v) :
    (compSide G u v).ncard + (compSide G v u).ncard = Fintype.card V := by
  have h1 := setWeight_inter_compSide_add hG (fun _ : V ↦ (1 : ℝ)) Set.univ hadj
  simp only [Set.univ_inter, setWeight_ones, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  exact_mod_cast h1

/-- Every finite tree contains a centroid vertex. -/
theorem exists_isCentroid {G : SimpleGraph V} (hG : G.IsTree) : ∃ c : V, IsCentroid G c := by
  classical
  let maxComp : V → ℕ := fun v ↦
    (Finset.univ.filter (fun u ↦ G.Adj v u)).sup (fun u ↦ (compSide G u v).ncard)
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  obtain ⟨c, _, hcmin⟩ := Finset.exists_min_image Finset.univ maxComp hne
  refine ⟨c, (isCentroid_iff_forall_adj hG).mpr fun u hcu ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hcu_le : (compSide G u c).ncard ≤ maxComp c := by
    exact Finset.le_sup (f := fun x ↦ (compSide G x c).ncard)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩)
  have hu_lt : maxComp u < (compSide G u c).ncard := by
    rw [Finset.sup_lt_iff (by omega : 0 < (compSide G u c).ncard)]
    intro w hw
    have huw : G.Adj u w := (Finset.mem_filter.mp hw).2
    by_cases hwc : w = c
    · subst hwc
      have hsum := ncard_compSide_add hG hcu
      omega
    · have hc_in_uw : c ∈ compSide G u w :=
        mem_compSide_of_adj mem_compSide_self hcu.symm (by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hwc h2.symm
          · exact hcu.ne h2)
      have hsub_cu : compSide G c u ⊆ compSide G u w := by
        have hconn_cu : (G.induce (compSide G c u)).Connected := connected_induce_compSide hG
        have hu_not : u ∉ compSide G c u := not_mem_compSide_other hG hcu
        rcases subset_compSide_of_not_both_mem hG hconn_cu huw (fun h ↦ hu_not h.1) with h1 | h1
        · exact h1
        · exfalso
          exact Set.disjoint_left.mp (disjoint_compSide hG huw) hc_in_uw (h1 mem_compSide_self)
      have hss : compSide G w u ⊂ compSide G u c := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · rw [← compSide_compl hG hcu]
          intro hzc
          exact Set.disjoint_left.mp (disjoint_compSide hG huw) (hsub_cu hzc) hz
        · have hu_in : u ∈ compSide G w u := heq ▸ mem_compSide_self
          exact not_mem_compSide_other hG huw.symm hu_in
      exact Set.ncard_lt_ncard hss (Set.toFinite _)
  have hle_c := hcmin u (Finset.mem_univ u)
  omega

/-- **Claim 1** (`cl:centroid1`, `main.tex:142-144`):
Let `G` be a finite tree and `c` be a centroid of `G`. Then every unweighted balanced edge `e`
in `G` is incident on `c`. -/
theorem balancedEdge_incident_centroid {G : SimpleGraph V} (hG : G.IsTree) {c : V}
    (hc : IsCentroid G c) {e : Sym2 V} (he : IsUnweightedBalancedEdge G e) :
    c ∈ e := by
  obtain ⟨x, y, rfl, -, -, hxy⟩ := he.1
  by_contra hnot
  have hxc : x ≠ c := fun h ↦ hnot (h ▸ Sym2.mem_mk_left x y)
  have hyc : y ≠ c := fun h ↦ hnot (h ▸ Sym2.mem_mk_right x y)
  obtain ⟨u, hcu, hxu⟩ := exists_adj_mem_compSide hG hxc
  have hyu : y ∈ compSide G u c :=
    mem_compSide_of_adj hxu hxy (by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hyc rfl
      · exact hxc rfl)
  have hcu_card : 2 * (compSide G u c).ncard ≤ Fintype.card V :=
    (isCentroid_iff_forall_adj hG).mp hc u hcu
  have hsum_cu := ncard_compSide_add hG hcu
  have hsum_xy := ncard_compSide_add hG hxy
  have hbal := he.2 s(c, u) (isEdgeIn_mk_iff.mpr ⟨Set.mem_univ c, Set.mem_univ u, hcu⟩)
  rw [edgeMaxWeight_mk, edgeMaxWeight_mk] at hbal
  simp only [Set.univ_inter, setWeight_ones] at hbal
  rcases compSide_ssubset_of_mem_compSide hG hcu hxy hxu hyu with hss | hss
  · have hlt : (compSide G x y).ncard < (compSide G u c).ncard :=
      Set.ncard_lt_ncard hss (Set.toFinite _)
    have h1 : ((compSide G y x).ncard : ℝ) ≤
        max ((compSide G c u).ncard : ℝ) ((compSide G u c).ncard : ℝ) :=
      (le_max_right _ _).trans hbal
    have hmax : max ((compSide G c u).ncard : ℝ) ((compSide G u c).ncard : ℝ) =
        ((compSide G c u).ncard : ℝ) := by
      apply max_eq_left
      exact_mod_cast (by omega : (compSide G u c).ncard ≤ (compSide G c u).ncard)
    rw [hmax] at h1
    have h1n : (compSide G y x).ncard ≤ (compSide G c u).ncard := by exact_mod_cast h1
    omega
  · have hlt : (compSide G y x).ncard < (compSide G u c).ncard :=
      Set.ncard_lt_ncard hss (Set.toFinite _)
    have h1 : ((compSide G x y).ncard : ℝ) ≤
        max ((compSide G c u).ncard : ℝ) ((compSide G u c).ncard : ℝ) :=
      (le_max_left _ _).trans hbal
    have hmax : max ((compSide G c u).ncard : ℝ) ((compSide G u c).ncard : ℝ) =
        ((compSide G c u).ncard : ℝ) := by
      apply max_eq_left
      exact_mod_cast (by omega : (compSide G u c).ncard ≤ (compSide G c u).ncard)
    rw [hmax] at h1
    have h1n : (compSide G x y).ncard ≤ (compSide G c u).ncard := by exact_mod_cast h1
    omega

/-- **Claim 2** (`cl:centroid2`, `main.tex:147-149`):
Let `G` be a finite tree, `e = s(c, d)` be an unweighted balanced edge in `G`, and
`C = compSide G c d` be the component of `G \ e` containing `c`. If `|V(C)| ≥ 2|V(G)| / 3`, then
`c` is a centroid in the induced subtree `G[C]`. -/
theorem endpoint_isCentroid_of_balancedEdge {G : SimpleGraph V} (hG : G.IsTree) {c d : V}
    (hcd : G.Adj c d) (he : IsUnweightedBalancedEdge G s(c, d))
    (h23 : 2 * Fintype.card V ≤ 3 * (compSide G c d).ncard) :
    let _ : Fintype ↑(compSide G c d) := Fintype.ofFinite _
    IsCentroid (G.induce (compSide G c d)) ⟨c, mem_compSide_self⟩ := by
  classical
  let _ : Fintype ↑(compSide G c d) := Fintype.ofFinite _
  obtain ⟨c₀, hc₀⟩ := exists_isCentroid hG
  have hc₀_mem : c₀ ∈ s(c, d) := balancedEdge_incident_centroid hG hc₀ he
  have hsum_cd := ncard_compSide_add hG hcd
  have hc_centroid : IsCentroid G c := by
    rcases Sym2.mem_iff.mp hc₀_mem with rfl | rfl
    · exact hc₀
    · have hle := (isCentroid_iff_forall_adj hG).mp hc₀ c hcd.symm
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
      omega
  have hC_tree : (G.induce (compSide G c d)).IsTree :=
    isTree_induce_of_connected hG (connected_induce_compSide hG)
  rw [isCentroid_iff_forall_adj hC_tree]
  rintro ⟨u, huC⟩ hcu_ind
  have hcu : G.Adj c u := hcu_ind
  have himg : Subtype.val '' compSide (G.induce (compSide G c d)) ⟨u, huC⟩ ⟨c, mem_compSide_self⟩ =
      compSide G u c := by
    ext x
    constructor
    · rintro ⟨⟨y, hyC⟩, hy, rfl⟩
      have hsub : (G.induce (compSide G c d)).deleteEdges {s(⟨u, huC⟩, ⟨c, mem_compSide_self⟩)} ≤
          (G.deleteEdges {s(u, c)}).induce (compSide G c d) := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        change ((G.deleteEdges {s(u, c)}).Adj a.1 b.1)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hab.1, fun hmem ↦ hab.2 ?_⟩
        rw [Set.mem_singleton_iff] at hmem ⊢
        rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
      have hy' :
          ((G.deleteEdges {s(u, c)}).induce (compSide G c d)).Reachable ⟨u, huC⟩ ⟨y, hyC⟩ :=
        (mem_compSide_iff.mp hy).mono hsub
      exact (reachable_deleteEdges_induce_iff hG (connected_induce_compSide hG) huC hyC).mp hy'
    · intro hxu
      have hsub_uc : compSide G u c ⊆ compSide G c d := by
        have hconn_uc : (G.induce (compSide G u c)).Connected :=
          connected_induce_compSide hG
        have hc_not : c ∉ compSide G u c := not_mem_compSide_other hG hcu.symm
        rcases subset_compSide_of_not_both_mem hG hconn_uc hcd (fun h ↦ hc_not h.1) with h1 | h1
        · exact h1
        · exfalso
          exact Set.disjoint_left.mp (disjoint_compSide hG hcd) huC (h1 mem_compSide_self)
      have hxC : x ∈ compSide G c d := hsub_uc hxu
      refine ⟨⟨x, hxC⟩, ?_, rfl⟩
      have hreach_ind :
          ((G.deleteEdges {s(u, c)}).induce (compSide G c d)).Reachable ⟨u, huC⟩ ⟨x, hxC⟩ :=
        (reachable_deleteEdges_induce_iff hG (connected_induce_compSide hG) huC hxC).mpr hxu
      have hsub2 : (G.deleteEdges {s(u, c)}).induce (compSide G c d) ≤
          (G.induce (compSide G c d)).deleteEdges {s(⟨u, huC⟩, ⟨c, mem_compSide_self⟩)} := by
        intro a b hab
        change (G.deleteEdges {s(u, c)}).Adj a.1 b.1 at hab
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        refine ⟨hab.1, fun hmem ↦ hab.2 ?_⟩
        rw [Set.mem_singleton_iff] at hmem ⊢
        rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      exact hreach_ind.mono hsub2
  have hcard_side :
      (compSide (G.induce (compSide G c d)) ⟨u, huC⟩ ⟨c, mem_compSide_self⟩).ncard =
        (compSide G u c).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcard_C : Fintype.card ↑(compSide G c d) = (compSide G c d).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have huc_le_half := (isCentroid_iff_forall_adj hG).mp hc_centroid u hcu
  have hsum_cu := ncard_compSide_add hG hcu
  have hbal := he.2 s(c, u) (isEdgeIn_mk_iff.mpr ⟨Set.mem_univ c, Set.mem_univ u, hcu⟩)
  rw [edgeMaxWeight_mk, edgeMaxWeight_mk] at hbal
  simp only [Set.univ_inter, setWeight_ones] at hbal
  have hcd_le_cu : (compSide G c d).ncard ≤ (compSide G c u).ncard := by
    have h1 : ((compSide G c d).ncard : ℝ) ≤
        max ((compSide G c u).ncard : ℝ) ((compSide G u c).ncard : ℝ) :=
      (le_max_left _ _).trans hbal
    have hmax : max ((compSide G c u).ncard : ℝ) ((compSide G u c).ncard : ℝ) =
        ((compSide G c u).ncard : ℝ) := by
      apply max_eq_left
      exact_mod_cast (by omega : (compSide G u c).ncard ≤ (compSide G c u).ncard)
    rw [hmax] at h1
    exact_mod_cast h1
  rw [hcard_side, hcard_C]
  omega

end Centroids

end Papers.arxiv_2402_05560
