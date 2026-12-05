module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.Planarisation
public import Papers.arxiv_2409_16279.Territory

import PaperLib.Topology.Path.Arc
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal

/-!
# Geometric Embeddings in $\hat{\mathcal{G}}$

Reconstructs 1-planar drawings without $\times$-crossings from edge subsets of planarised 1-plane
graphs for Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali, *On 1-Planar
Graphs with Bounded Cop-Number* (`arXiv:2409.16279`), formalized under standard Lean axioms.

## Main declarations

- Geometric reconstruction in $\hat{\mathcal{G}}$:
  `graphOfEdgesPos`, `graphOfEdgesArc`, `isOnePlanarDrawing_graphOfEdges`,
  `inGHat_graphOfEdges_of_hasNoXCrossingIn`, `InGHat.induce`, `obs_robberTerritory_inGHat`,
  `obs_robberTerritory_induce_inGHat`, `obs_add_vertex_orig_inGHat`, `robberUnionBoundary`,
  `obs_add_vertex_active_inGHat`, `obs_add_vertex_inGHat`.

## Source correspondence

- `main.tex`, `\label{obs: R is 1-plane without x-crossings}`
  (lines 267–273): `obs_robberTerritory_inGHat`, `obs_robberTerritory_induce_inGHat`.
- `main.tex`,
  `\label{obs: adding a vertex to a 1-plane graph with no x-crossings}` (lines 285–291):
  `obs_add_vertex_orig_inGHat`, `obs_add_vertex_active_inGHat`, `obs_add_vertex_inGHat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph
open scoped unitInterval

universe u

/-! ### 1. Geometric Reconstruction of 1-Planar Drawings from `PlanarizedOnePlane` -/

section GeometricReconstruction

variable {V : Type u} {G : SimpleGraph V}

/-- Original-vertex placement in `ℂ` inherited from a planarisation `P : PlanarizedOnePlane G`. -/
@[expose]
def graphOfEdgesPos (P : PlanarizedOnePlane G) (v : V) : ℂ :=
  P.ν (.inl v)

theorem graphOfEdgesPos_def (P : PlanarizedOnePlane G) (v : V) :
    graphOfEdgesPos P v = P.ν (.inl v) := rfl

@[simp]
theorem graphOfEdgesPos_apply (P : PlanarizedOnePlane G) (v : V) :
    graphOfEdgesPos P v = P.ν (.inl v) := rfl

private def HasUncrossedKiteEdgeIn (P : PlanarizedOnePlane G) (E : Set (KiteEdge P))
    (u v : V) : Prop :=
  ∃ h : P.pGraph.Adj (.inl u) (.inl v),
    KiteEdge.uncrossed u v h ∈ E ∨ KiteEdge.uncrossed v u h.symm ∈ E

private lemma hasUncrossedKiteEdgeIn_symm {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)}
    {u v : V} (h : HasUncrossedKiteEdgeIn P E u v) :
    HasUncrossedKiteEdgeIn P E v u := by
  obtain ⟨hab, hmem⟩ := h
  exact ⟨hab.symm, hmem.symm⟩

private lemma exists_crossed_of_adj_of_not_uncrossed {P : PlanarizedOnePlane G}
    {E : Set (KiteEdge P)} {u v : V} (hadj : (graphOfEdges P E).Adj u v)
    (hnot : ¬ HasUncrossedKiteEdgeIn P E u v) :
    ∃ c : P.C, (P.quad c).IsOpposite u v ∧
      ((s(u, v) = s((P.quad c).u₁, (P.quad c).v₁) ∧ KiteEdge.crossedOne c ∈ E) ∨
       (s(u, v) = s((P.quad c).u₂, (P.quad c).v₂) ∧ KiteEdge.crossedTwo c ∈ E)) := by
  obtain ⟨e, heE, hp⟩ := hadj
  cases e with
  | uncrossed a b hab =>
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hnot ⟨hab, Or.inl heE⟩).elim
    · exact (hnot ⟨hab.symm, Or.inr heE⟩).elim
  | crossedOne c =>
    exact ⟨c, ((P.quad c).isOpposite_iff_mk_eq u v).mpr (Or.inl hp.symm), Or.inl ⟨hp.symm, heE⟩⟩
  | crossedTwo c =>
    exact ⟨c, ((P.quad c).isOpposite_iff_mk_eq u v).mpr (Or.inr hp.symm), Or.inr ⟨hp.symm, heE⟩⟩

private noncomputable def crossedEdgeArc (P : PlanarizedOnePlane G) (c : P.C) {u v : V}
    (hopp : (P.quad c).IsOpposite u v) :
    _root_.Path (graphOfEdgesPos P u) (graphOfEdgesPos P v) :=
  ((P.γ ((P.dummy_adj_iff c u).mpr hopp.left_mem_endpoints)).symm).trans
    (P.γ ((P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints))

/-- Edge-arc family in `ℂ` for `graphOfEdges P E`, drawing any edge present as an uncrossed kite
edge via its uncrossed planarisation arc and drawing any remaining crossed edge as the two-half
concatenation through its unique dummy crossing vertex. -/
noncomputable def graphOfEdgesArc (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) :
    ∀ ⦃u v : V⦄, (graphOfEdges P E).Adj u v →
      _root_.Path (graphOfEdgesPos P u) (graphOfEdgesPos P v) :=
  fun u v hadj ↦
    @dite _ (HasUncrossedKiteEdgeIn P E u v) (Classical.propDecidable _)
      (fun hunc ↦ P.γ hunc.choose)
      (fun hnot ↦
        let hex := exists_crossed_of_adj_of_not_uncrossed hadj hnot
        crossedEdgeArc P hex.choose hex.choose_spec.1)

private lemma crossedEdgeArc_range (P : PlanarizedOnePlane G) (c : P.C) {u v : V}
    (hopp : (P.quad c).IsOpposite u v) :
    range (crossedEdgeArc P c hopp) =
      range (P.γ ((P.dummy_adj_iff c u).mpr hopp.left_mem_endpoints)) ∪
        range (P.γ ((P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints)) := by
  change range (((P.γ ((P.dummy_adj_iff c u).mpr hopp.left_mem_endpoints)).symm).trans
    (P.γ ((P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints))) = _
  rw [_root_.Path.trans_range, _root_.Path.symm_range]

private lemma crossedEdgeArc_injective (P : PlanarizedOnePlane G) (c : P.C) {u v : V}
    (hopp : (P.quad c).IsOpposite u v) :
    Injective (crossedEdgeArc P c hopp) := by
  let e_cu := (P.dummy_adj_iff c u).mpr hopp.left_mem_endpoints
  let e_cv := (P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints
  have hne : (.inl u : V ⊕ P.C) ≠ .inl v := Sum.inl_injective.ne hopp.ne
  refine TauCeti.injective_path_trans_of_inter_singleton
    ((_root_.Path.injective_symm_iff _).mpr (P.isPlanar.injective_arc e_cu))
    (P.isPlanar.injective_arc e_cv) ?_
  rw [_root_.Path.symm_range, ← P.isPlanar.range_symm e_cu]
  exact P.isPlanar.range_inter_eq_singleton e_cu.symm e_cv hne

private lemma range_eq_image_Ioo_union_endpoints {W : Type*} {H : SimpleGraph W} {ν : W → ℂ}
    {γ : ∀ ⦃x y : W⦄, H.Adj x y → _root_.Path (ν x) (ν y)} (hD : H.IsPlanarDrawing ν γ)
    {x y : W} (h : H.Adj x y) :
    range (γ h) = γ h '' Ioo (0 : I) 1 ∪ {ν x, ν y} := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h)]
  ext z
  simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ by tauto, ?_⟩
  rintro (⟨hz, _⟩ | rfl | rfl)
  · exact hz
  · exact (γ h).source_mem_range
  · exact (γ h).target_mem_range

private lemma crossedEdgeArc_image_Ioo (P : PlanarizedOnePlane G) (c : P.C) {u v : V}
    (hopp : (P.quad c).IsOpposite u v) :
    crossedEdgeArc P c hopp '' Ioo (0 : I) 1 =
      (P.γ ((P.dummy_adj_iff c u).mpr hopp.left_mem_endpoints) '' Ioo (0 : I) 1) ∪
        {P.ν (.inr c)} ∪
        (P.γ ((P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints) '' Ioo (0 : I) 1) := by
  let e_cu := (P.dummy_adj_iff c u).mpr hopp.left_mem_endpoints
  let e_cv := (P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (crossedEdgeArc_injective P c hopp),
    crossedEdgeArc_range, range_eq_image_Ioo_union_endpoints P.isPlanar e_cu,
    range_eq_image_Ioo_union_endpoints P.isPlanar e_cv]
  have hnu_cu : P.ν (.inl u) ∉ P.γ e_cu '' Ioo (0 : I) 1 :=
    P.isPlanar.vertex_notMem_image_Ioo e_cu (.inl u)
  have hnv_cu : P.ν (.inl v) ∉ P.γ e_cu '' Ioo (0 : I) 1 :=
    P.isPlanar.vertex_notMem_image_Ioo e_cu (.inl v)
  have hnu_cv : P.ν (.inl u) ∉ P.γ e_cv '' Ioo (0 : I) 1 :=
    P.isPlanar.vertex_notMem_image_Ioo e_cv (.inl u)
  have hnv_cv : P.ν (.inl v) ∉ P.γ e_cv '' Ioo (0 : I) 1 :=
    P.isPlanar.vertex_notMem_image_Ioo e_cv (.inl v)
  have hcu : P.ν (.inr c) ≠ P.ν (.inl u) := P.isPlanar.injective_vertex.ne (by simp)
  have hcv : P.ν (.inr c) ≠ P.ν (.inl v) := P.isPlanar.injective_vertex.ne (by simp)
  ext z
  simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨(h1 | rfl | rfl) | (h2 | rfl | rfl), hzu, hzv⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr rfl)
    · exact (hzu rfl).elim
    · exact Or.inr h2
    · exact Or.inl (Or.inr rfl)
    · exact (hzv rfl).elim
  · rintro ((h1 | rfl) | h2)
    · exact ⟨Or.inl (Or.inl h1),
        fun h ↦ hnu_cu (by rw [graphOfEdgesPos_def] at h; exact h ▸ h1),
        fun h ↦ hnv_cu (by rw [graphOfEdgesPos_def] at h; exact h ▸ h1)⟩
    · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hcu, hcv⟩
    · exact ⟨Or.inr (Or.inl h2),
        fun h ↦ hnu_cv (by rw [graphOfEdgesPos_def] at h; exact h ▸ h2),
        fun h ↦ hnv_cv (by rw [graphOfEdgesPos_def] at h; exact h ▸ h2)⟩

private lemma graphOfEdgesArc_cases {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)}
    {u v : V} (hadj : (graphOfEdges P E).Adj u v) :
    (∃ h : P.pGraph.Adj (.inl u) (.inl v),
      HasUncrossedKiteEdgeIn P E u v ∧ graphOfEdgesArc P E hadj = P.γ h) ∨
    (∃ (c : P.C) (hopp : (P.quad c).IsOpposite u v),
      ¬ HasUncrossedKiteEdgeIn P E u v ∧
      ((s(u, v) = s((P.quad c).u₁, (P.quad c).v₁) ∧ KiteEdge.crossedOne c ∈ E) ∨
       (s(u, v) = s((P.quad c).u₂, (P.quad c).v₂) ∧ KiteEdge.crossedTwo c ∈ E)) ∧
      graphOfEdgesArc P E hadj = crossedEdgeArc P c hopp) := by
  by_cases hunc : HasUncrossedKiteEdgeIn P E u v
  · exact Or.inl ⟨hunc.choose, hunc, by simp [graphOfEdgesArc, hunc]⟩
  · let hex := exists_crossed_of_adj_of_not_uncrossed hadj hunc
    refine Or.inr ⟨hex.choose, hex.choose_spec.1, hunc, hex.choose_spec.2, ?_⟩
    simp only [graphOfEdgesArc, hunc, ↓reduceDIte]

private lemma disjoint_uncrossed_crossedEdgeArc (P : PlanarizedOnePlane G)
    {u₁ v₁ u₂ v₂ : V} (h₁ : P.pGraph.Adj (.inl u₁) (.inl v₁)) (c : P.C)
    (hopp : (P.quad c).IsOpposite u₂ v₂) :
    Disjoint (P.γ h₁ '' Ioo (0 : I) 1) (crossedEdgeArc P c hopp '' Ioo (0 : I) 1) := by
  let e_cu := (P.dummy_adj_iff c u₂).mpr hopp.left_mem_endpoints
  let e_cv := (P.dummy_adj_iff c v₂).mpr hopp.right_mem_endpoints
  rw [crossedEdgeArc_image_Ioo]
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · exact P.isPlanar.disjoint_image_Ioo h₁ e_cu (by simp)
  · rw [Set.disjoint_singleton_right]
    exact P.isPlanar.vertex_notMem_image_Ioo h₁ (.inr c)
  · exact P.isPlanar.disjoint_image_Ioo h₁ e_cv (by simp)

private lemma disjoint_crossedEdgeArc_of_ne (P : PlanarizedOnePlane G) {c₁ c₂ : P.C}
    (hne_c : c₁ ≠ c₂) {u₁ v₁ u₂ v₂ : V}
    (hopp₁ : (P.quad c₁).IsOpposite u₁ v₁) (hopp₂ : (P.quad c₂).IsOpposite u₂ v₂) :
    Disjoint (crossedEdgeArc P c₁ hopp₁ '' Ioo (0 : I) 1)
      (crossedEdgeArc P c₂ hopp₂ '' Ioo (0 : I) 1) := by
  let e₁u := (P.dummy_adj_iff c₁ u₁).mpr hopp₁.left_mem_endpoints
  let e₁v := (P.dummy_adj_iff c₁ v₁).mpr hopp₁.right_mem_endpoints
  let e₂u := (P.dummy_adj_iff c₂ u₂).mpr hopp₂.left_mem_endpoints
  let e₂v := (P.dummy_adj_iff c₂ v₂).mpr hopp₂.right_mem_endpoints
  have hne_pair : ∀ (a b : V), s((.inr c₁ : V ⊕ P.C), .inl a) ≠ s(.inr c₂, .inl b) := by
    intro a b heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hne_c (Sum.inr.inj h)
    · cases h
  rw [crossedEdgeArc_image_Ioo, crossedEdgeArc_image_Ioo]
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  rcases hz₁ with (h1 | rfl) | h1 <;> rcases hz₂ with (h2 | h2) | h2
  · exact Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁u e₂u (hne_pair u₁ u₂)) h1 h2
  · exact P.isPlanar.vertex_notMem_image_Ioo e₁u (.inr c₂) (mem_singleton_iff.mp h2 ▸ h1)
  · exact Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁u e₂v (hne_pair u₁ v₂)) h1 h2
  · exact P.isPlanar.vertex_notMem_image_Ioo e₂u (.inr c₁) h2
  · exact hne_c (Sum.inr.inj (P.isPlanar.injective_vertex (mem_singleton_iff.mp h2)))
  · exact P.isPlanar.vertex_notMem_image_Ioo e₂v (.inr c₁) h2
  · exact Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁v e₂u (hne_pair v₁ u₂)) h1 h2
  · exact P.isPlanar.vertex_notMem_image_Ioo e₁v (.inr c₂) (mem_singleton_iff.mp h2 ▸ h1)
  · exact Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁v e₂v (hne_pair v₁ v₂)) h1 h2

private lemma inter_crossedEdgeArc_same_eq_singleton (P : PlanarizedOnePlane G) (c : P.C)
    {u₁ v₁ u₂ v₂ : V} (hopp₁ : (P.quad c).IsOpposite u₁ v₁)
    (hopp₂ : (P.quad c).IsOpposite u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    (crossedEdgeArc P c hopp₁ '' Ioo (0 : I) 1) ∩
      (crossedEdgeArc P c hopp₂ '' Ioo (0 : I) 1) = {P.ν (.inr c)} := by
  let e₁u := (P.dummy_adj_iff c u₁).mpr hopp₁.left_mem_endpoints
  let e₁v := (P.dummy_adj_iff c v₁).mpr hopp₁.right_mem_endpoints
  let e₂u := (P.dummy_adj_iff c u₂).mpr hopp₂.left_mem_endpoints
  let e₂v := (P.dummy_adj_iff c v₂).mpr hopp₂.right_mem_endpoints
  have hdisj_ep : ∀ x ∈ ({u₁, v₁} : Set V), ∀ y ∈ ({u₂, v₂} : Set V), x ≠ y := by
    have := (P.quad c).ne_u₁_u₂; have := (P.quad c).ne_u₁_v₂
    have := (P.quad c).ne_v₁_u₂; have := (P.quad c).ne_v₁_v₂
    intro x hx y hy
    rcases hopp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hopp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact (hne rfl).elim
      | exact (hne Sym2.eq_swap).elim
      | (simp only [mem_insert_iff, mem_singleton_iff] at hx hy;
         rcases hx with rfl | rfl <;> rcases hy with h | h <;> grind)
  have hne_half : ∀ a ∈ ({u₁, v₁} : Set V), ∀ b ∈ ({u₂, v₂} : Set V),
      s((.inr c : V ⊕ P.C), .inl a) ≠ s(.inr c, .inl b) := by
    intro a ha b hb heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hdisj_ep a ha b hb (Sum.inl.inj h)
    · cases h
  rw [crossedEdgeArc_image_Ioo, crossedEdgeArc_image_Ioo]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl)⟩)
  rintro z ⟨(h1 | hz₁) | h1, (h2 | hz₂) | h2⟩
  · exact (Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁u e₂u
      (hne_half u₁ (by simp) u₂ (by simp))) h1 h2).elim
  · exact hz₂
  · exact (Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁u e₂v
      (hne_half u₁ (by simp) v₂ (by simp))) h1 h2).elim
  · exact hz₁
  · exact hz₁
  · exact hz₁
  · exact (Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁v e₂u
      (hne_half v₁ (by simp) u₂ (by simp))) h1 h2).elim
  · exact hz₂
  · exact (Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo e₁v e₂v
      (hne_half v₁ (by simp) v₂ (by simp))) h1 h2).elim

private lemma graphOfEdges_crossing_iff {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)}
    {u₁ v₁ u₂ v₂ : V} (h₁ : (graphOfEdges P E).Adj u₁ v₁) (h₂ : (graphOfEdges P E).Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) {z : ℂ}
    (hz : z ∈ (graphOfEdgesArc P E h₁ '' Ioo (0 : I) 1) ∩
      (graphOfEdgesArc P E h₂ '' Ioo (0 : I) 1)) :
    ∃ (c : P.C) (hopp₁ : (P.quad c).IsOpposite u₁ v₁) (hopp₂ : (P.quad c).IsOpposite u₂ v₂),
      z = P.ν (.inr c) ∧
      s(s(u₁, v₁), s(u₂, v₂)) = (P.quad c).edgePair ∧
      KiteEdge.crossedOne c ∈ E ∧ KiteEdge.crossedTwo c ∈ E ∧
      graphOfEdgesArc P E h₁ = crossedEdgeArc P c hopp₁ ∧
      graphOfEdgesArc P E h₂ = crossedEdgeArc P c hopp₂ := by
  rcases graphOfEdgesArc_cases h₁ with ⟨hab₁, -, heq₁⟩ | ⟨c₁, hopp₁, -, hmem₁, heq₁⟩ <;>
    rcases graphOfEdgesArc_cases h₂ with ⟨hab₂, -, heq₂⟩ | ⟨c₂, hopp₂, -, hmem₂, heq₂⟩
  · rw [heq₁, heq₂] at hz
    have hne_inl : s((.inl u₁ : V ⊕ P.C), .inl v₁) ≠ s(.inl u₂, .inl v₂) := fun h ↦ hne <| by
      rcases Sym2.eq_iff.mp h with ⟨h', h''⟩ | ⟨h', h''⟩
      · rw [Sum.inl.inj h', Sum.inl.inj h'']
      · rw [Sum.inl.inj h', Sum.inl.inj h'', Sym2.eq_swap]
    exact (Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo hab₁ hab₂ hne_inl) hz.1 hz.2).elim
  · rw [heq₁, heq₂] at hz
    exact (Set.disjoint_left.mp (disjoint_uncrossed_crossedEdgeArc P hab₁ c₂ hopp₂)
      hz.1 hz.2).elim
  · rw [heq₁, heq₂] at hz
    exact (Set.disjoint_left.mp (disjoint_uncrossed_crossedEdgeArc P hab₂ c₁ hopp₁)
      hz.2 hz.1).elim
  · by_cases hcc : c₁ = c₂
    · subst hcc
      rw [heq₁, heq₂, inter_crossedEdgeArc_same_eq_singleton P c₁ hopp₁ hopp₂ hne,
        mem_singleton_iff] at hz
      rcases hmem₁ with ⟨hs₁, hc1⟩ | ⟨hs₁, hc2⟩ <;>
        rcases hmem₂ with ⟨hs₂, hc1'⟩ | ⟨hs₂, hc2'⟩
      · exact (hne (hs₁.trans hs₂.symm)).elim
      · refine ⟨c₁, hopp₁, hopp₂, hz, ?_, hc1, hc2', heq₁, heq₂⟩
        rw [hs₁, hs₂, CrossingQuad.edgePair_def]
      · refine ⟨c₁, hopp₁, hopp₂, hz, ?_, hc1', hc2, heq₁, heq₂⟩
        rw [hs₁, hs₂, CrossingQuad.edgePair_def, Sym2.eq_swap]
      · exact (hne (hs₁.trans hs₂.symm)).elim
    · rw [heq₁, heq₂] at hz
      exact (Set.disjoint_left.mp (disjoint_crossedEdgeArc_of_ne P hcc hopp₁ hopp₂)
        hz.1 hz.2).elim

private lemma isGoodDrawing_graphOfEdges (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) :
    (graphOfEdges P E).IsGoodDrawing (graphOfEdgesPos P) (graphOfEdgesArc P E) := by
  refine SimpleGraph.isGoodDrawing_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact P.isPlanar.injective_vertex.comp Sum.inl_injective
  · intro u v h
    rcases graphOfEdgesArc_cases h with ⟨hab, -, heq⟩ | ⟨c, hopp, -, -, heq⟩
    · rw [heq]; exact P.isPlanar.injective_arc hab
    · rw [heq]; exact crossedEdgeArc_injective P c hopp
  · intro u v h
    rcases graphOfEdgesArc_cases h with ⟨hab, hunc, heq⟩ | ⟨c, hopp, hnot, -, heq⟩
    · have hunc' := hasUncrossedKiteEdgeIn_symm hunc
      have heq' : graphOfEdgesArc P E h.symm = P.γ hab.symm := by simp [graphOfEdgesArc, hunc']
      rw [heq, heq']
      exact P.isPlanar.range_symm hab
    · have hnot' : ¬ HasUncrossedKiteEdgeIn P E v u :=
        fun h' ↦ hnot (hasUncrossedKiteEdgeIn_symm h')
      rcases graphOfEdgesArc_cases h.symm with ⟨_, hunc', -⟩ | ⟨c', hopp', -, -, heq'⟩
      · exact (hnot' hunc').elim
      · have hcc : c' = c := P.crossed_edge_unique hopp' hopp.symm
        subst hcc
        rw [heq, heq', crossedEdgeArc_range, crossedEdgeArc_range, Set.union_comm]
  · intro u v h w hw
    rcases graphOfEdgesArc_cases h with ⟨hab, -, heq⟩ | ⟨c, hopp, -, -, heq⟩
    · rw [heq] at hw
      exact P.isPlanar.vertex_notMem_image_Ioo hab (.inl w) hw
    · rw [heq, crossedEdgeArc_image_Ioo] at hw
      rcases hw with (h1 | h1) | h1
      · exact P.isPlanar.vertex_notMem_image_Ioo _ (.inl w) h1
      · exact (Sum.inl_ne_inr (P.isPlanar.injective_vertex (mem_singleton_iff.mp h1))).elim
      · exact P.isPlanar.vertex_notMem_image_Ioo _ (.inl w) h1
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨w, hw₁, hw₂⟩
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨c, _, _, -, hpair, -, -, -, -⟩ :=
      graphOfEdges_crossing_iff h₁ h₂ hne ⟨hz₁, hz₂⟩
    have := (P.quad c).ne_u₁_u₂; have := (P.quad c).ne_u₁_v₂
    have := (P.quad c).ne_v₁_u₂; have := (P.quad c).ne_v₁_v₂
    simp only [Sym2.mem_iff] at hw₁ hw₂
    rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hw₁ with h_w1 | h_w1 <;> rcases hw₂ with h_w2 | h_w2 <;> grind

private lemma crossedEdgeArc_ball_props {z₀ x y : ℂ} {ε : ℝ} {α : _root_.Path z₀ x}
    {β : _root_.Path z₀ y} {t_u t_v : I}
    (hex_u : ExitsBallAt z₀ ε α t_u) (hex_v : ExitsBallAt z₀ ε β t_v) :
    ∃ (t₀ s_l s_r : I),
      0 < s_l ∧ s_l < t₀ ∧ t₀ < s_r ∧ s_r < 1 ∧
      (α.symm.trans β) t₀ = z₀ ∧
      (α.symm.trans β) s_l = α t_u ∧
      (α.symm.trans β) s_r = β t_v ∧
      (∀ t : I, t ∈ Ioo s_l s_r ↔ (α.symm.trans β) t ∈ Metric.ball z₀ ε) ∧
      (∀ t : I, t ∉ Icc s_l s_r → (α.symm.trans β) t ∉ Metric.closedBall z₀ ε) := by
  have htu0 : (0 : ℝ) < t_u := hex_u.1.1
  have htu1 : (t_u : ℝ) < 1 := hex_u.1.2
  have htv0 : (0 : ℝ) < t_v := hex_v.1.1
  have htv1 : (t_v : ℝ) < 1 := hex_v.1.2
  let t₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let s_l : I := ⟨(1 - (t_u : ℝ)) / 2, by linarith, by linarith⟩
  let s_r : I := ⟨(1 + (t_v : ℝ)) / 2, by linarith, by linarith⟩
  have h_left : ∀ (t : I) (ht : (t : ℝ) ≤ 1 / 2),
      (α.symm.trans β) t = α ⟨1 - 2 * (t : ℝ), by linarith [t.2.1], by linarith [t.2.1]⟩ := by
    intro t ht
    rw [_root_.Path.trans_apply, dite_eq_left_of_eq_true (eq_true ht), _root_.Path.symm_apply]
    congr 1
  have h_right : ∀ (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2),
      (α.symm.trans β) t = β ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩ := by
    intro t ht
    rw [_root_.Path.trans_apply, dite_eq_right_of_eq_false (eq_false ht)]
  refine ⟨t₀, s_l, s_r,
    Subtype.mk_lt_mk.mpr (by linarith),
    Subtype.mk_lt_mk.mpr (by linarith),
    Subtype.mk_lt_mk.mpr (by linarith),
    Subtype.mk_lt_mk.mpr (by linarith),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_left t₀ (by dsimp [t₀]; norm_num)]
    have h0 :
        (⟨1 - 2 * (t₀ : ℝ), by dsimp [t₀]; norm_num, by dsimp [t₀]; norm_num⟩ : I) = 0 := by
      apply Subtype.ext; dsimp [t₀]; norm_num
    rw [h0, α.source]
  · rw [h_left s_l (by change (1 - (t_u : ℝ)) / 2 ≤ 1 / 2; linarith)]
    congr 1; apply Subtype.ext; dsimp [s_l]; ring
  · rw [h_right s_r (by change ¬ (1 + (t_v : ℝ)) / 2 ≤ 1 / 2; linarith)]
    congr 1; apply Subtype.ext; dsimp [s_r]; ring
  · intro t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [h_left t ht, hex_u.mem_ball_iff]
      change ((1 - (t_u : ℝ)) / 2 < t ∧ (t : ℝ) < (1 + t_v) / 2) ↔
        (1 - 2 * (t : ℝ) < t_u)
      exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h1 ↦ ⟨by linarith, by linarith⟩⟩
    · rw [h_right t ht, hex_v.mem_ball_iff]
      change ((1 - (t_u : ℝ)) / 2 < t ∧ (t : ℝ) < (1 + t_v) / 2) ↔
        (2 * (t : ℝ) - 1 < t_v)
      exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun h2 ↦ ⟨by linarith, by linarith⟩⟩
  · intro t ht
    by_cases hhalf : (t : ℝ) ≤ 1 / 2
    · rw [h_left t hhalf, hex_u.mem_closedBall_iff]
      have hnot : (t : ℝ) < (1 - t_u) / 2 := by
        by_contra hge
        exact ht ⟨Subtype.mk_le_mk.mpr (not_lt.mp hge),
          Subtype.mk_le_mk.mpr (by change (t : ℝ) ≤ (1 + t_v) / 2; linarith)⟩
      change ¬ (1 - 2 * (t : ℝ) ≤ t_u); linarith
    · rw [h_right t hhalf, hex_v.mem_closedBall_iff]
      have hnot : (1 + (t_v : ℝ)) / 2 < t := by
        by_contra hle
        exact ht ⟨Subtype.mk_le_mk.mpr (by change (1 - (t_u : ℝ)) / 2 ≤ t; linarith),
          Subtype.mk_le_mk.mpr (not_lt.mp hle)⟩
      change ¬ (2 * (t : ℝ) - 1 ≤ t_v); linarith

private lemma orient_crossed_arc {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)} {c : P.C}
    {a b x y : V} (hab : (graphOfEdges P E).Adj a b) (heq : s(a, b) = s(x, y))
    (hopp' : (P.quad c).IsOpposite a b)
    (heq_arc : graphOfEdgesArc P E hab = crossedEdgeArc P c hopp') :
    ∃ hxy : (graphOfEdges P E).Adj x y,
      ∀ (hopp : (P.quad c).IsOpposite x y),
        graphOfEdgesArc P E hxy = crossedEdgeArc P c hopp := by
  have hxy : (graphOfEdges P E).Adj x y := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]
  refine ⟨hxy, fun hopp ↦ ?_⟩
  have hnot_ab : ¬ HasUncrossedKiteEdgeIn P E a b := by
    rcases graphOfEdgesArc_cases hab with ⟨hab_p, _, heq_p⟩ | ⟨_, _, hnot, -, -⟩
    · exfalso
      have hmem_c : P.ν (.inr c) ∈ graphOfEdgesArc P E hab '' Ioo (0 : I) 1 := by
        rw [heq_arc, crossedEdgeArc_image_Ioo]
        exact Or.inl (Or.inr rfl)
      rw [heq_p] at hmem_c
      exact P.isPlanar.vertex_notMem_image_Ioo hab_p (.inr c) hmem_c
    · exact hnot
  have hnot_xy : ¬ HasUncrossedKiteEdgeIn P E x y := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_ab
    · exact fun h' ↦ hnot_ab (hasUncrossedKiteEdgeIn_symm h')
  rcases graphOfEdgesArc_cases hxy with ⟨_, hunc, -⟩ | ⟨c', hopp'', -, -, heq''⟩
  · exact (hnot_xy hunc).elim
  · have hcc : c' = c := P.crossed_edge_unique hopp'' hopp
    subst hcc
    exact heq''

/-- Every edge-induced subgraph `graphOfEdges P E` of a planarised 1-plane graph `P` admits a
canonical 1-planar topological drawing `(graphOfEdgesPos P, graphOfEdgesArc P E)`. -/
theorem isOnePlanarDrawing_graphOfEdges (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) :
    IsOnePlanarDrawing (graphOfEdges P E) (graphOfEdgesPos P) (graphOfEdgesArc P E) := by
  have hGood := isGoodDrawing_graphOfEdges P E
  refine ⟨hGood, ?_, ?_⟩
  · intro u v u₁ v₁ u₂ v₂ h h₁ h₂ z₁ z₂ hne₁ hne₂ hz₁ hz₂
    obtain ⟨c, hopp, _, rfl, hpair₁, -, -, -, -⟩ :=
      graphOfEdges_crossing_iff h h₁ hne₁ hz₁
    obtain ⟨c', hopp', _, hz₂_eq, hpair₂, -, -, -, -⟩ :=
      graphOfEdges_crossing_iff h h₂ hne₂ hz₂
    have hcc : c' = c := P.crossed_edge_unique hopp' hopp
    subst hcc
    refine ⟨?_, hz₂_eq.symm⟩
    rcases Sym2.eq_iff.mp (hpair₁.trans hpair₂.symm) with ⟨_, hb⟩ | ⟨ha, hb⟩
    · exact hb
    · exact (hne₂ ha).elim
  · intro u₁ v₁ u₂ v₂ h₁ h₂ z hne hz
    obtain ⟨c, hopp₁, hopp₂, rfl, hpair, -, -, heq₁, heq₂⟩ :=
      graphOfEdges_crossing_iff h₁ h₂ hne hz
    let q := P.quad c
    have hcanon : ∀ (ha : (graphOfEdges P E).Adj q.u₁ q.v₁)
        (hb : (graphOfEdges P E).Adj q.u₂ q.v₂)
        (hoppa : q.IsOpposite q.u₁ q.v₁) (hoppb : q.IsOpposite q.u₂ q.v₂),
        graphOfEdgesArc P E ha = crossedEdgeArc P c hoppa →
        graphOfEdgesArc P E hb = crossedEdgeArc P c hoppb →
        HasTransverseCrossingAt (graphOfEdges P E) (graphOfEdgesPos P) (graphOfEdgesArc P E)
          ha hb (P.ν (.inr c)) := by
      intro ha hb hoppa hoppb heqa heqb
      have hfa : ∀ t : I, graphOfEdgesArc P E ha t =
          ((P.γ ((P.dummy_adj_iff c q.u₁).mpr hoppa.left_mem_endpoints)).symm.trans
            (P.γ ((P.dummy_adj_iff c q.v₁).mpr hoppa.right_mem_endpoints))) t :=
        fun t ↦ by rw [heqa]; rfl
      have hfb : ∀ t : I, graphOfEdgesArc P E hb t =
          ((P.γ ((P.dummy_adj_iff c q.u₂).mpr hoppb.left_mem_endpoints)).symm.trans
            (P.γ ((P.dummy_adj_iff c q.v₂).mpr hoppb.right_mem_endpoints))) t :=
        fun t ↦ by rw [heqb]; rfl
      obtain ⟨ε, t_u₁, t_v₁, t_u₂, t_v₂, hε, hvert, hdisj, hex_u₁, hex_v₁, hex_u₂, hex_v₂,
        hsep⟩ := P.transverse_at c
      obtain ⟨t₁, s₁l, s₁r, hs₁₀, hs₁l, hs₁r, hs₁₁, ht₁, hev₁l, hev₁r, hball₁, hout₁⟩ :=
        crossedEdgeArc_ball_props hex_u₁ hex_v₁
      obtain ⟨t₂, s₂l, s₂r, hs₂₀, hs₂l, hs₂r, hs₂₁, ht₂, hev₂l, hev₂r, hball₂, hout₂⟩ :=
        crossedEdgeArc_ball_props hex_u₂ hex_v₂
      refine ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r,
        hs₂₁, by rw [hfa]; exact ht₁, by rw [hfb]; exact ht₂,
        fun t ↦ by rw [hfa]; exact hball₁ t,
        by rw [hfa, hev₁l]; exact hex_u₁.2.1,
        by rw [hfa, hev₁r]; exact hex_v₁.2.1,
        fun t ht ↦ by rw [hfa]; exact hout₁ t ht,
        fun t ↦ by rw [hfb]; exact hball₂ t,
        by rw [hfb, hev₂l]; exact hex_u₂.2.1,
        by rw [hfb, hev₂r]; exact hex_v₂.2.1,
        fun t ht ↦ by rw [hfb]; exact hout₂ t ht,
        fun (w : V) ↦ hvert (.inl w) (by simp), ?_,
        by simp only [hfa, hfb, hev₁l, hev₁r, hev₂l, hev₂r]; exact hsep⟩
      intro u' v' h' hne_a hne_b
      rcases graphOfEdgesArc_cases h' with ⟨hab', -, heq'⟩ | ⟨c', hopp', -, -, heq'⟩
      · rw [heq']
        exact hdisj hab' (by simp) (by simp)
      · have hcc' : c' ≠ c := fun hEq ↦ by
          subst hEq
          rcases (q.isOpposite_iff_mk_eq u' v').mp hopp' with hEq1 | hEq2
          · exact hne_a hEq1
          · exact hne_b hEq2
        rw [heq', crossedEdgeArc_range]
        exact (hdisj _ (by simp [hcc']) (by simp)).union_left
          (hdisj _ (by simp [hcc']) (by simp))
    have hoppa : q.IsOpposite q.u₁ q.v₁ := Or.inl ⟨rfl, rfl⟩
    have hoppb : q.IsOpposite q.u₂ q.v₂ := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases Sym2.eq_iff.mp hpair with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
    · obtain ⟨ha, hga⟩ := orient_crossed_arc h₁ hp₁ hopp₁ heq₁
      obtain ⟨hb, hgb⟩ := orient_crossed_arc h₂ hp₂ hopp₂ heq₂
      have htr := hcanon ha hb hoppa hoppb (hga hoppa) (hgb hoppb)
      rcases Sym2.eq_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood
          (IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood htr)
    · obtain ⟨hb, hgb⟩ := orient_crossed_arc h₁ hp₁ hopp₁ heq₁
      obtain ⟨ha, hga⟩ := orient_crossed_arc h₂ hp₂ hopp₂ heq₂
      have htr := (hcanon ha hb hoppa hoppb (hga hoppa) (hgb hoppb)).swap
      rcases Sym2.eq_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood
          (IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood htr)

/-- If a set of kite edges `E` has no $\times$-crossing in `P`, then `graphOfEdges P E` belongs to
$\hat{\mathcal{G}}$. -/
theorem inGHat_graphOfEdges_of_hasNoXCrossingIn {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)}
    (hno : HasNoXCrossingIn P E) :
    InGHat (graphOfEdges P E) := by
  refine ⟨graphOfEdgesPos P, graphOfEdgesArc P E, isOnePlanarDrawing_graphOfEdges P E, ?_⟩
  rintro p ⟨⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, z, hz⟩, hnot_cons⟩
  obtain ⟨c, -, -, -, hpair, hc1, hc2, -, -⟩ := graphOfEdges_crossing_iff h₁ h₂ hne hz
  obtain ⟨a, b, hcons, hab⟩ := hno c hc1 hc2
  exact hnot_cons (by
    rw [hpair]
    exact ((P.quad c).hasConsecutiveEdge_iff (graphOfEdges P E)).mpr ⟨a, b, hcons, hab⟩)

/-- The class $\hat{\mathcal{G}}$ is hereditary under induced subgraphs. -/
theorem InGHat.induce {W : Type*} {H : SimpleGraph W} (hH : InGHat H) (s : Set W) :
    InGHat (H.induce s) := by
  obtain ⟨ν, γ, hD, hnoX⟩ := hH
  refine ⟨ν ∘ Subtype.val, fun _ _ h ↦ γ h, hD.induce s, ?_⟩
  rintro p ⟨⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hint⟩, hnot_cons⟩
  have hne_val : s(u₁.1, v₁.1) ≠ s(u₂.1, v₂.1) := fun heq ↦ hne <| by
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Subtype.ext ha, Subtype.ext hb]
    · rw [Subtype.ext ha, Subtype.ext hb, Sym2.eq_swap]
  have hcross : H.EdgePairCrosses ν γ s(s(u₁.1, v₁.1), s(u₂.1, v₂.1)) :=
    ⟨u₁.1, v₁.1, u₂.1, v₂.1, h₁, h₂, rfl, hne_val, hint⟩
  have hcons : HasConsecutiveEdge H s(s(u₁.1, v₁.1), s(u₂.1, v₂.1)) :=
    by_contra fun hnc ↦ hnoX _ ⟨hcross, hnc⟩
  exact hnot_cons ((hasConsecutiveEdge_mk_iff (H.induce s) u₁ v₁ u₂ v₂).mpr
    ((hasConsecutiveEdge_mk_iff H u₁.1 v₁.1 u₂.1 v₂.1).mp hcons))

private lemma inGHat_of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (h₂ : InGHat H₂) :
    InGHat H₁ := by
  obtain ⟨ν, γ, hD, hnoX⟩ := h₂
  let f : Copy H₁ H₂ := ⟨e.toHom, e.injective⟩
  refine ⟨ν ∘ f, fun _ _ h ↦ γ (f.toHom.map_adj h), hD.comap_copy f, ?_⟩
  rintro p ⟨⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hint⟩, hnot_cons⟩
  have hne_e : s(e u₁, e v₁) ≠ s(e u₂, e v₂) := fun heq ↦ hne <| by
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [e.injective ha, e.injective hb]
    · rw [e.injective ha, e.injective hb, Sym2.eq_swap]
  have hcross : H₂.EdgePairCrosses ν γ s(s(e u₁, e v₁), s(e u₂, e v₂)) :=
    ⟨e u₁, e v₁, e u₂, e v₂, e.map_adj_iff.mpr h₁, e.map_adj_iff.mpr h₂, rfl, hne_e, hint⟩
  have hcons : HasConsecutiveEdge H₂ s(s(e u₁, e v₁), s(e u₂, e v₂)) :=
    by_contra fun hnc ↦ hnoX _ ⟨hcross, hnc⟩
  rcases (hasConsecutiveEdge_mk_iff H₂ (e u₁) (e v₁) (e u₂) (e v₂)).mp hcons with
    h | h | h | h
  · exact hnot_cons ((hasConsecutiveEdge_mk_iff H₁ u₁ v₁ u₂ v₂).mpr
      (Or.inl (e.map_adj_iff.mp h)))
  · exact hnot_cons ((hasConsecutiveEdge_mk_iff H₁ u₁ v₁ u₂ v₂).mpr
      (Or.inr (Or.inl (e.map_adj_iff.mp h))))
  · exact hnot_cons ((hasConsecutiveEdge_mk_iff H₁ u₁ v₁ u₂ v₂).mpr
      (Or.inr (Or.inr (Or.inl (e.map_adj_iff.mp h)))))
  · exact hnot_cons ((hasConsecutiveEdge_mk_iff H₁ u₁ v₁ u₂ v₂).mpr
      (Or.inr (Or.inr (Or.inr (e.map_adj_iff.mp h)))))

/-- In any planarised 1-plane graph with all kite edges, the robber territory of any set `H`
avoiding `.inl r` belongs to $\hat{\mathcal{G}}$. -/
theorem obs_robberTerritory_inGHat (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) :
    InGHat (robberTerritory P H r) :=
  inGHat_graphOfEdges_of_hasNoXCrossingIn (robberTerritory_hasNoXCrossing P hK H hr)

/-- The induced robber territory on `robberTerritoryVerts P H r` belongs to $\hat{\mathcal{G}}$. -/
theorem obs_robberTerritory_induce_inGHat (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) :
    InGHat ((robberTerritory P H r).induce (robberTerritoryVerts P H r)) :=
  (obs_robberTerritory_inGHat P hK H hr).induce (robberTerritoryVerts P H r)

/-- Adding an original boundary vertex `v` with `.inl v ∈ H` and its incident boundary edges
`adjEdgesOrig P H r v` to the robber territory yields a graph in $\hat{\mathcal{G}}$. -/
theorem obs_add_vertex_orig_inGHat (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) {v : V} (hv : .inl v ∈ H) :
    InGHat (graphOfEdges P (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v)) :=
  inGHat_graphOfEdges_of_hasNoXCrossingIn (add_vertex_hasNoXCrossing P hK H hr hv)

/-- General graph $\mathcal{R}(H) \cup S_H(x)$ on `V ⊕ P.C` formed by uniting the robber territory
with the boundary edges incident to an arbitrary vertex `x ∈ H` (either an original vertex
`.inl v` or a dummy crossing vertex `.inr c`). -/
def robberUnionBoundary (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V)
    (x : V ⊕ P.C) : SimpleGraph (V ⊕ P.C) where
  Adj y₁ y₂ :=
    match x with
    | .inl v =>
      ∃ u₁ u₂ : V, y₁ = .inl u₁ ∧ y₂ = .inl u₂ ∧
        (graphOfEdges P (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v)).Adj u₁ u₂
    | .inr c =>
      (∃ u₁ u₂ : V, y₁ = .inl u₁ ∧ y₂ = .inl u₂ ∧ (robberTerritory P H r).Adj u₁ u₂) ∨
      (y₁ = .inr c ∧ ∃ w ∈ adjVertsDummy P H r c, y₂ = .inl w) ∨
      (y₂ = .inr c ∧ ∃ w ∈ adjVertsDummy P H r c, y₁ = .inl w)
  symm := ⟨fun y₁ y₂ h ↦ by
    cases x with
    | inl v =>
      obtain ⟨u₁, u₂, h1, h2, hadj⟩ := h
      exact ⟨u₂, u₁, h2, h1, hadj.symm⟩
    | inr c =>
      rcases h with ⟨u₁, u₂, h1, h2, hadj⟩ | ⟨h1, w, hw, h2⟩ | ⟨h2, w, hw, h1⟩
      · exact Or.inl ⟨u₂, u₁, h2, h1, hadj.symm⟩
      · exact Or.inr (Or.inr ⟨h1, w, hw, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, w, hw, h1⟩)⟩
  loopless := ⟨fun y hy ↦ by
    cases x with
    | inl v =>
      obtain ⟨u₁, u₂, h1, h2, hadj⟩ := hy
      exact hadj.ne (Sum.inl.inj (h1.symm.trans h2))
    | inr c =>
      rcases hy with ⟨u₁, u₂, h1, h2, hadj⟩ | ⟨h1, _, _, h2⟩ | ⟨h2, _, _, h1⟩
      · exact hadj.ne (Sum.inl.inj (h1.symm.trans h2))
      · exact Sum.inl_ne_inr (h2.symm.trans h1)
      · exact Sum.inl_ne_inr (h1.symm.trans h2)⟩

theorem robberUnionBoundary_adj_inl_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r v : V)
    (y₁ y₂ : V ⊕ P.C) :
    (robberUnionBoundary P H r (.inl v)).Adj y₁ y₂ =
      (∃ u₁ u₂ : V, y₁ = .inl u₁ ∧ y₂ = .inl u₂ ∧
        (graphOfEdges P (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v)).Adj u₁ u₂) := by
  rfl

@[simp]
theorem robberUnionBoundary_adj_inl_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r v : V)
    {y₁ y₂ : V ⊕ P.C} :
    (robberUnionBoundary P H r (.inl v)).Adj y₁ y₂ ↔
      ∃ u₁ u₂ : V, y₁ = .inl u₁ ∧ y₂ = .inl u₂ ∧
        (graphOfEdges P (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v)).Adj u₁ u₂ := by
  rfl

theorem robberUnionBoundary_adj_inr_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V)
    (c : P.C) (y₁ y₂ : V ⊕ P.C) :
    (robberUnionBoundary P H r (.inr c)).Adj y₁ y₂ =
      ((∃ u₁ u₂ : V, y₁ = .inl u₁ ∧ y₂ = .inl u₂ ∧ (robberTerritory P H r).Adj u₁ u₂) ∨
       (y₁ = .inr c ∧ ∃ w ∈ adjVertsDummy P H r c, y₂ = .inl w) ∨
       (y₂ = .inr c ∧ ∃ w ∈ adjVertsDummy P H r c, y₁ = .inl w)) := by
  rfl

@[simp]
theorem robberUnionBoundary_adj_inr_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V)
    (c : P.C) {y₁ y₂ : V ⊕ P.C} :
    (robberUnionBoundary P H r (.inr c)).Adj y₁ y₂ ↔
      (∃ u₁ u₂ : V, y₁ = .inl u₁ ∧ y₂ = .inl u₂ ∧ (robberTerritory P H r).Adj u₁ u₂) ∨
      (y₁ = .inr c ∧ ∃ w ∈ adjVertsDummy P H r c, y₂ = .inl w) ∨
      (y₂ = .inr c ∧ ∃ w ∈ adjVertsDummy P H r c, y₁ = .inl w) := by
  rfl

private def dummyBoundaryGraph (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V)
    (c : P.C) : SimpleGraph (V ⊕ Unit) where
  Adj a b :=
    match a, b with
    | .inl u₁, .inl u₂ => (robberTerritory P H r).Adj u₁ u₂
    | .inr (), .inl w => w ∈ adjVertsDummy P H r c
    | .inl w, .inr () => w ∈ adjVertsDummy P H r c
    | .inr (), .inr () => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u => exact (robberTerritory P H r).loopless.irrefl u h
    | inr _ => exact h⟩

private def dummyBoundaryPos (P : PlanarizedOnePlane G) (c : P.C) : V ⊕ Unit → ℂ
  | .inl u => graphOfEdgesPos P u
  | .inr () => P.ν (.inr c)

private noncomputable def dummyBoundaryArc (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C))
    (r : V) (c : P.C) :
    ∀ ⦃a b : V ⊕ Unit⦄, (dummyBoundaryGraph P H r c).Adj a b →
      _root_.Path (dummyBoundaryPos P c a) (dummyBoundaryPos P c b)
  | .inl _, .inl _, h => graphOfEdgesArc P (robberTerritoryEdges P H r) h
  | .inr (), .inl _, h => P.γ h.2
  | .inl _, .inr (), h => P.γ h.2.symm
  | .inr (), .inr (), h => h.elim

private lemma dummy_not_crossed_in_robberTerritory {P : PlanarizedOnePlane G}
    {H : Set (V ⊕ P.C)} {r : V} {c : P.C} (hc : .inr c ∈ H) {u₁ u₂ : V}
    (hadj : (robberTerritory P H r).Adj u₁ u₂) {d : P.C}
    (hopp : (P.quad d).IsOpposite u₁ u₂)
    (hnot : ¬ HasUncrossedKiteEdgeIn P (robberTerritoryEdges P H r) u₁ u₂) :
    d ≠ c := by
  intro hEq
  subst hEq
  let hex := exists_crossed_of_adj_of_not_uncrossed hadj hnot
  have hcd : hex.choose = d := P.crossed_edge_unique hex.choose_spec.1 hopp
  rcases hex.choose_spec.2 with ⟨_, hmemE⟩ | ⟨_, hmemE⟩
  · rw [hcd] at hmemE
    exact Set.disjoint_left.mp hmemE.1 (by simp) hc
  · rw [hcd] at hmemE
    exact Set.disjoint_left.mp hmemE.1 (by simp) hc

private lemma inGHat_dummyBoundaryGraph (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) {c : P.C} (hc : .inr c ∈ H) :
    InGHat (dummyBoundaryGraph P H r c) := by
  let E_R := robberTerritoryEdges P H r
  let R₀ := robberTerritory P H r
  let J := dummyBoundaryGraph P H r c
  have hD_R := isOnePlanarDrawing_graphOfEdges P E_R
  have hno_R := robberTerritory_hasNoXCrossing P hK H hr
  have hdisj_c_R : ∀ {w u₁ u₂ : V} (hcw : P.pGraph.Adj (.inr c) (.inl w)) (hR : R₀.Adj u₁ u₂),
      Disjoint (P.γ hcw '' Ioo (0 : I) 1) (graphOfEdgesArc P E_R hR '' Ioo (0 : I) 1) := by
    intro w u₁ u₂ hcw hR
    rcases graphOfEdgesArc_cases hR with ⟨hab, -, heq⟩ | ⟨d, hopp, hnot, -, heq⟩
    · rw [heq]
      exact P.isPlanar.disjoint_image_Ioo hcw hab (by simp)
    · have hdc : d ≠ c := dummy_not_crossed_in_robberTerritory hc hR hopp hnot
      rw [heq, crossedEdgeArc_image_Ioo]
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact P.isPlanar.disjoint_image_Ioo hcw _ (by simp [hdc.symm])
      · rw [Set.disjoint_singleton_right]
        exact P.isPlanar.vertex_notMem_image_Ioo hcw (.inr d)
      · exact P.isPlanar.disjoint_image_Ioo hcw _ (by simp [hdc.symm])
  have hγ_cases : ∀ {a b : V ⊕ Unit} (h : J.Adj a b),
      (∃ (u₁ u₂ : V) (hR : R₀.Adj u₁ u₂),
        a = .inl u₁ ∧ b = .inl u₂ ∧
        dummyBoundaryArc P H r c h '' Ioo (0 : I) 1 =
          graphOfEdgesArc P E_R hR '' Ioo (0 : I) 1) ∨
      (∃ (w : V) (hcw : P.pGraph.Adj (.inr c) (.inl w)),
        s(a, b) = s(.inr (), .inl w) ∧
        dummyBoundaryArc P H r c h '' Ioo (0 : I) 1 = P.γ hcw '' Ioo (0 : I) 1 ∧
        range (dummyBoundaryArc P H r c h) = range (P.γ hcw)) := by
    intro a b h
    rcases a with u₁ | ⟨⟩ <;> rcases b with u₂ | ⟨⟩
    · exact Or.inl ⟨u₁, u₂, h, rfl, rfl, rfl⟩
    · exact Or.inr ⟨u₁, h.2, Sym2.eq_swap, P.isPlanar.image_Ioo_symm h.2,
        P.isPlanar.range_symm h.2⟩
    · exact Or.inr ⟨u₂, h.2, rfl, rfl, rfl⟩
    · exact h.elim
  have hGood_J : J.IsGoodDrawing (dummyBoundaryPos P c) (dummyBoundaryArc P H r c) := by
    refine SimpleGraph.isGoodDrawing_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b heq
      rcases a with u₁ | ⟨⟩ <;> rcases b with u₂ | ⟨⟩
      · exact congrArg Sum.inl (Sum.inl.inj (P.isPlanar.injective_vertex heq))
      · exact (Sum.inl_ne_inr (P.isPlanar.injective_vertex heq)).elim
      · exact (Sum.inl_ne_inr (P.isPlanar.injective_vertex heq.symm)).elim
      · rfl
    · intro a b h
      rcases a with u₁ | ⟨⟩ <;> rcases b with u₂ | ⟨⟩
      · exact hD_R.isGoodDrawing.injective_arc h
      · exact P.isPlanar.injective_arc h.2.symm
      · exact P.isPlanar.injective_arc h.2
      · exact h.elim
    · intro a b h
      rcases a with u₁ | ⟨⟩ <;> rcases b with u₂ | ⟨⟩
      · exact hD_R.isGoodDrawing.range_symm h
      · exact P.isPlanar.range_symm h.2.symm
      · exact P.isPlanar.range_symm h.2
      · exact h.elim
    · intro a b h y hmem
      rcases hγ_cases h with ⟨u₁, u₂, hR, -, -, heq⟩ | ⟨w, hcw, -, heq, -⟩
      · rw [heq] at hmem
        rcases y with u | ⟨⟩
        · exact hD_R.isGoodDrawing.vertex_notMem_image_Ioo hR u hmem
        · rcases graphOfEdgesArc_cases hR with ⟨hab, -, heq'⟩ | ⟨d, hopp, hnot, -, heq'⟩
          · rw [heq'] at hmem
            exact P.isPlanar.vertex_notMem_image_Ioo hab (.inr c) hmem
          · have hdc : d ≠ c := dummy_not_crossed_in_robberTerritory hc hR hopp hnot
            rw [heq', crossedEdgeArc_image_Ioo] at hmem
            rcases hmem with (h1 | h1) | h1
            · exact P.isPlanar.vertex_notMem_image_Ioo _ (.inr c) h1
            · exact hdc (Sum.inr.inj (P.isPlanar.injective_vertex (mem_singleton_iff.mp h1).symm))
            · exact P.isPlanar.vertex_notMem_image_Ioo _ (.inr c) h1
      · rw [heq] at hmem
        rcases y with u | ⟨⟩
        · exact P.isPlanar.vertex_notMem_image_Ioo hcw (.inl u) hmem
        · exact P.isPlanar.vertex_notMem_image_Ioo hcw (.inr c) hmem
    · intro a₁ b₁ a₂ b₂ h₁ h₂ hne ⟨y, hy₁, hy₂⟩
      rcases hγ_cases h₁ with ⟨u₁, v₁, hR₁, rfl, rfl, heq₁⟩ | ⟨w₁, hcw₁, hs₁, heq₁, -⟩ <;>
        rcases hγ_cases h₂ with ⟨u₂, v₂, hR₂, rfl, rfl, heq₂⟩ | ⟨w₂, hcw₂, hs₂, heq₂, -⟩
      · rw [heq₁, heq₂]
        have hne_R : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦ hne <| by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [rfl, Sym2.eq_swap]
        have hinc_R : ∃ u : V, u ∈ s(u₁, v₁) ∧ u ∈ s(u₂, v₂) := by
          simp only [Sym2.mem_iff] at hy₁ hy₂ ⊢
          rcases hy₁ with rfl | rfl <;> rcases hy₂ with h | h
          · exact ⟨u₁, Or.inl rfl, Or.inl (Sum.inl.inj h)⟩
          · exact ⟨u₁, Or.inl rfl, Or.inr (Sum.inl.inj h)⟩
          · exact ⟨v₁, Or.inr rfl, Or.inl (Sum.inl.inj h)⟩
          · exact ⟨v₁, Or.inr rfl, Or.inr (Sum.inl.inj h)⟩
        exact hD_R.isGoodDrawing.disjoint_image_Ioo_of_incident hR₁ hR₂ hne_R hinc_R
      · rw [heq₁, heq₂]; exact (hdisj_c_R hcw₂ hR₁).symm
      · rw [heq₁, heq₂]; exact hdisj_c_R hcw₁ hR₂
      · rw [heq₁, heq₂]
        have hne_cw : s((.inr c : V ⊕ P.C), .inl w₁) ≠ s(.inr c, .inl w₂) := fun heq ↦ hne <| by
          rw [hs₁, hs₂]
          rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨hw, _⟩
          · rw [Sum.inl.inj hw]
          · cases hw
        exact P.isPlanar.disjoint_image_Ioo hcw₁ hcw₂ hne_cw
  have hBothR : ∀ {a₁ b₁ a₂ b₂ : V ⊕ Unit} (h₁ : J.Adj a₁ b₁) (h₂ : J.Adj a₂ b₂) {z : ℂ},
      s(a₁, b₁) ≠ s(a₂, b₂) →
      z ∈ (dummyBoundaryArc P H r c h₁ '' Ioo (0 : I) 1) ∩
        (dummyBoundaryArc P H r c h₂ '' Ioo (0 : I) 1) →
      ∃ (u₁ v₁ u₂ v₂ : V) (hR₁ : R₀.Adj u₁ v₁) (hR₂ : R₀.Adj u₂ v₂),
        a₁ = .inl u₁ ∧ b₁ = .inl v₁ ∧ a₂ = .inl u₂ ∧ b₂ = .inl v₂ ∧
        s(u₁, v₁) ≠ s(u₂, v₂) := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ z hne hz
    rcases hγ_cases h₁ with ⟨u₁, v₁, hR₁, rfl, rfl, heq₁⟩ | ⟨w₁, hcw₁, hs₁, heq₁, -⟩ <;>
      rcases hγ_cases h₂ with ⟨u₂, v₂, hR₂, rfl, rfl, heq₂⟩ | ⟨w₂, hcw₂, hs₂, heq₂, -⟩
    · refine ⟨u₁, v₁, u₂, v₂, hR₁, hR₂, rfl, rfl, rfl, rfl, fun heq ↦ hne ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap]
    · rw [heq₁, heq₂] at hz
      exact (Set.disjoint_left.mp (hdisj_c_R hcw₂ hR₁) hz.2 hz.1).elim
    · rw [heq₁, heq₂] at hz
      exact (Set.disjoint_left.mp (hdisj_c_R hcw₁ hR₂) hz.1 hz.2).elim
    · rw [heq₁, heq₂] at hz
      have hne_cw : s((.inr c : V ⊕ P.C), .inl w₁) ≠ s(.inr c, .inl w₂) := fun heq ↦ hne <| by
        rw [hs₁, hs₂]
        rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨hw, _⟩
        · rw [Sum.inl.inj hw]
        · cases hw
      exact (Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo hcw₁ hcw₂ hne_cw)
        hz.1 hz.2).elim
  refine ⟨dummyBoundaryPos P c, dummyBoundaryArc P H r c, ⟨hGood_J, ?_, ?_⟩, ?_⟩
  · intro a b a₁ b₁ a₂ b₂ h h₁ h₂ z₁ z₂ hne₁ hne₂ hz₁ hz₂
    obtain ⟨u, v, u₁, v₁, hR, hR₁, rfl, rfl, rfl, rfl, hneR₁⟩ := hBothR h h₁ hne₁ hz₁
    obtain ⟨u', v', u₂, v₂, hR', hR₂, hu', hv', rfl, rfl, hneR₂⟩ := hBothR h h₂ hne₂ hz₂
    cases hu'; cases hv'
    obtain ⟨heq_s, rfl⟩ := hD_R.unique_crossing hR hR₁ hR₂ hneR₁ hneR₂ hz₁ hz₂
    refine ⟨?_, rfl⟩
    rcases Sym2.eq_iff.mp heq_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Sym2.eq_swap]
  · intro a₁ b₁ a₂ b₂ h₁ h₂ z hne hz
    obtain ⟨u₁, v₁, u₂, v₂, hR₁, hR₂, rfl, rfl, rfl, rfl, hneR⟩ := hBothR h₁ h₂ hne hz
    obtain ⟨d, hopp₁, hopp₂, rfl, hpair, -, -, heq₁, heq₂⟩ :=
      graphOfEdges_crossing_iff hR₁ hR₂ hneR hz
    have hnot₁ : ¬ HasUncrossedKiteEdgeIn P E_R u₁ v₁ := by
      rcases graphOfEdgesArc_cases hR₁ with ⟨hab, _, heq⟩ | ⟨_, _, hnot, -, -⟩
      · exfalso
        have hm : P.ν (.inr d) ∈ graphOfEdgesArc P E_R hR₁ '' Ioo (0 : I) 1 := by
          rw [heq₁, crossedEdgeArc_image_Ioo]; exact Or.inl (Or.inr rfl)
        rw [heq] at hm
        exact P.isPlanar.vertex_notMem_image_Ioo hab (.inr d) hm
      · exact hnot
    have hdc : d ≠ c := dummy_not_crossed_in_robberTerritory hc hR₁ hopp₁ hnot₁
    let q := P.quad d
    have hcanon : ∀ (ha : R₀.Adj q.u₁ q.v₁) (hb : R₀.Adj q.u₂ q.v₂)
        (hoppa : q.IsOpposite q.u₁ q.v₁) (hoppb : q.IsOpposite q.u₂ q.v₂),
        graphOfEdgesArc P E_R ha = crossedEdgeArc P d hoppa →
        graphOfEdgesArc P E_R hb = crossedEdgeArc P d hoppb →
        HasTransverseCrossingAt J (dummyBoundaryPos P c) (dummyBoundaryArc P H r c)
          (show J.Adj (.inl q.u₁) (.inl q.v₁) from ha)
          (show J.Adj (.inl q.u₂) (.inl q.v₂) from hb) (P.ν (.inr d)) := by
      intro ha hb hoppa hoppb heqa heqb
      have hfa : ∀ t : I, graphOfEdgesArc P E_R ha t =
          ((P.γ ((P.dummy_adj_iff d q.u₁).mpr hoppa.left_mem_endpoints)).symm.trans
            (P.γ ((P.dummy_adj_iff d q.v₁).mpr hoppa.right_mem_endpoints))) t :=
        fun t ↦ by rw [heqa]; rfl
      have hfb : ∀ t : I, graphOfEdgesArc P E_R hb t =
          ((P.γ ((P.dummy_adj_iff d q.u₂).mpr hoppb.left_mem_endpoints)).symm.trans
            (P.γ ((P.dummy_adj_iff d q.v₂).mpr hoppb.right_mem_endpoints))) t :=
        fun t ↦ by rw [heqb]; rfl
      obtain ⟨ε, t_u₁, t_v₁, t_u₂, t_v₂, hε, hvert, hdisj, hex_u₁, hex_v₁, hex_u₂, hex_v₂,
        hsep⟩ := P.transverse_at d
      obtain ⟨t₁, s₁l, s₁r, hs₁₀, hs₁l, hs₁r, hs₁₁, ht₁, hev₁l, hev₁r, hball₁, hout₁⟩ :=
        crossedEdgeArc_ball_props hex_u₁ hex_v₁
      obtain ⟨t₂, s₂l, s₂r, hs₂₀, hs₂l, hs₂r, hs₂₁, ht₂, hev₂l, hev₂r, hball₂, hout₂⟩ :=
        crossedEdgeArc_ball_props hex_u₂ hex_v₂
      refine ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r,
        hs₂₁, by change graphOfEdgesArc P E_R ha t₁ = _; rw [hfa]; exact ht₁,
        by change graphOfEdgesArc P E_R hb t₂ = _; rw [hfb]; exact ht₂,
        fun t ↦ by change _ ↔ graphOfEdgesArc P E_R ha t ∈ _; rw [hfa]; exact hball₁ t,
        by change graphOfEdgesArc P E_R ha s₁l ∈ _; rw [hfa, hev₁l]; exact hex_u₁.2.1,
        by change graphOfEdgesArc P E_R ha s₁r ∈ _; rw [hfa, hev₁r]; exact hex_v₁.2.1,
        fun t ht ↦ by change graphOfEdgesArc P E_R ha t ∉ _; rw [hfa]; exact hout₁ t ht,
        fun t ↦ by change _ ↔ graphOfEdgesArc P E_R hb t ∈ _; rw [hfb]; exact hball₂ t,
        by change graphOfEdgesArc P E_R hb s₂l ∈ _; rw [hfb, hev₂l]; exact hex_u₂.2.1,
        by change graphOfEdgesArc P E_R hb s₂r ∈ _; rw [hfb, hev₂r]; exact hex_v₂.2.1,
        fun t ht ↦ by change graphOfEdgesArc P E_R hb t ∉ _; rw [hfb]; exact hout₂ t ht,
        fun w ↦ by
          rcases w with (u : V) | ⟨⟩
          · exact hvert (.inl u) (by simp)
          · exact hvert (.inr c) (by simp [hdc.symm]),
        ?_,
        by
          change TauCeti.CurveSeparates _ (graphOfEdgesArc P E_R ha s₁l)
            (graphOfEdgesArc P E_R ha s₁r) (graphOfEdgesArc P E_R hb s₂l)
            (graphOfEdgesArc P E_R hb s₂r)
          simp only [hfa, hfb, hev₁l, hev₁r, hev₂l, hev₂r]; exact hsep⟩
      intro x' y' h' hne_a hne_b
      rcases hγ_cases h' with ⟨u', v', hR', rfl, rfl, -⟩ | ⟨w', hcw', -, -, hrng'⟩
      · change Disjoint (range (graphOfEdgesArc P E_R hR')) _
        rcases graphOfEdgesArc_cases hR' with ⟨hab', -, heq'⟩ | ⟨d', hopp', -, -, heq'⟩
        · rw [heq']; exact hdisj hab' (by simp) (by simp)
        · have hdd' : d' ≠ d := fun hEq ↦ by
            subst hEq
            rcases (q.isOpposite_iff_mk_eq u' v').mp hopp' with hEq1 | hEq2
            · exact hne_a (by
                rcases Sym2.eq_iff.mp hEq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [rfl, Sym2.eq_swap])
            · exact hne_b (by
                rcases Sym2.eq_iff.mp hEq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [rfl, Sym2.eq_swap])
          rw [heq', crossedEdgeArc_range]
          exact (hdisj _ (by simp [hdd']) (by simp)).union_left
            (hdisj _ (by simp [hdd']) (by simp))
      · rw [hrng']
        exact hdisj hcw' (by simp [hdc.symm]) (by simp)
    have hoppa : q.IsOpposite q.u₁ q.v₁ := Or.inl ⟨rfl, rfl⟩
    have hoppb : q.IsOpposite q.u₂ q.v₂ := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases Sym2.eq_iff.mp hpair with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
    · obtain ⟨ha, hga⟩ := orient_crossed_arc hR₁ hp₁ hopp₁ heq₁
      obtain ⟨hb, hgb⟩ := orient_crossed_arc hR₂ hp₂ hopp₂ heq₂
      have htr := hcanon ha hb hoppa hoppb (hga hoppa) (hgb hoppb)
      rcases Sym2.eq_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood_J htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood_J htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood_J
          (IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood_J htr)
    · obtain ⟨hb, hgb⟩ := orient_crossed_arc hR₁ hp₁ hopp₁ heq₁
      obtain ⟨ha, hga⟩ := orient_crossed_arc hR₂ hp₂ hopp₂ heq₂
      have htr := (hcanon ha hb hoppa hoppb (hga hoppa) (hgb hoppb)).swap
      rcases Sym2.eq_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood_J htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood_J htr
      · exact IsGoodDrawing.hasTransverseCrossingAt_symm_right hGood_J
          (IsGoodDrawing.hasTransverseCrossingAt_symm_left hGood_J htr)
  · rintro p ⟨⟨a₁, b₁, a₂, b₂, h₁, h₂, rfl, hne, z, hz⟩, hnot_cons⟩
    obtain ⟨u₁, v₁, u₂, v₂, hR₁, hR₂, rfl, rfl, rfl, rfl, hneR⟩ := hBothR h₁ h₂ hne hz
    obtain ⟨d, -, -, -, hpair, hc1, hc2, -, -⟩ := graphOfEdges_crossing_iff hR₁ hR₂ hneR hz
    obtain ⟨a, b, hcons, hab⟩ := hno_R d hc1 hc2
    have hcons_R : HasConsecutiveEdge R₀ s(s(u₁, v₁), s(u₂, v₂)) := by
      rw [hpair]
      exact ((P.quad d).hasConsecutiveEdge_iff R₀).mpr ⟨a, b, hcons, hab⟩
    rcases (hasConsecutiveEdge_mk_iff R₀ u₁ v₁ u₂ v₂).mp hcons_R with h | h | h | h
    · exact hnot_cons ((hasConsecutiveEdge_mk_iff J _ _ _ _).mpr (Or.inl h))
    · exact hnot_cons ((hasConsecutiveEdge_mk_iff J _ _ _ _).mpr (Or.inr (Or.inl h)))
    · exact hnot_cons ((hasConsecutiveEdge_mk_iff J _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inl h))))
    · exact hnot_cons ((hasConsecutiveEdge_mk_iff J _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr h))))

/-- For any vertex `x ∈ H` (original or dummy), the active subgraph of `robberUnionBoundary P H r x`
on `(Sum.inl '' Set.univ) ∪ {x}` belongs to $\hat{\mathcal{G}}$. -/
theorem obs_add_vertex_active_inGHat (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) {x : V ⊕ P.C} (hx : x ∈ H) :
    InGHat ((robberUnionBoundary P H r x).induce
      {y : V ⊕ P.C | (∃ u : V, y = .inl u) ∨ y = x}) := by
  let S : Set (V ⊕ P.C) := {y | (∃ u : V, y = .inl u) ∨ y = x}
  cases x with
  | inl v =>
    let I₀ := graphOfEdges P (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v)
    let eIso : ((robberUnionBoundary P H r (.inl v)).induce S) ≃g I₀ :=
      { toFun := fun y ↦ (y.2.elim id fun hy ↦ ⟨v, hy⟩).choose
        invFun := fun u ↦ ⟨.inl u, Or.inl ⟨u, rfl⟩⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          apply Subtype.ext
          have hex : ∃ u : V, y = .inl u := hy.elim id fun h ↦ ⟨v, h⟩
          exact hex.choose_spec.symm
        right_inv := fun u ↦
          have hex : ∃ u' : V, (.inl u : V ⊕ P.C) = .inl u' := ⟨u, rfl⟩
          Sum.inl.inj hex.choose_spec.symm
        map_rel_iff' := by
          intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          have hex₁ : ∃ u : V, y₁ = .inl u := hy₁.elim id fun h ↦ ⟨v, h⟩
          have hex₂ : ∃ u : V, y₂ = .inl u := hy₂.elim id fun h ↦ ⟨v, h⟩
          change I₀.Adj hex₁.choose hex₂.choose ↔
            (robberUnionBoundary P H r (.inl v)).Adj y₁ y₂
          rw [robberUnionBoundary_adj_inl_iff]
          constructor
          · exact fun hadj ↦ ⟨hex₁.choose, hex₂.choose, hex₁.choose_spec, hex₂.choose_spec, hadj⟩
          · rintro ⟨u₁, u₂, h1, h2, hadj⟩
            have eq₁ : hex₁.choose = u₁ := Sum.inl.inj (hex₁.choose_spec.symm.trans h1)
            have eq₂ : hex₂.choose = u₂ := Sum.inl.inj (hex₂.choose_spec.symm.trans h2)
            rwa [eq₁, eq₂] }
    exact inGHat_of_iso eIso (obs_add_vertex_orig_inGHat P hK H hr hx)
  | inr c =>
    let eIso : ((robberUnionBoundary P H r (.inr c)).induce S) ≃g dummyBoundaryGraph P H r c :=
      { toFun := fun ⟨y, _⟩ ↦
          match y with
          | .inl u => .inl u
          | .inr _ => .inr ()
        invFun := fun z ↦
          match z with
          | .inl u => ⟨.inl u, Or.inl ⟨u, rfl⟩⟩
          | .inr () => ⟨.inr c, Or.inr rfl⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          apply Subtype.ext
          cases y with
          | inl u => rfl
          | inr d =>
            rcases hy with ⟨_, h⟩ | h
            · cases h
            · exact h.symm
        right_inv := fun z ↦ by cases z <;> rfl
        map_rel_iff' := by
          rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          cases y₁ with
          | inl u₁ =>
            cases y₂ with
            | inl u₂ =>
              change (robberTerritory P H r).Adj u₁ u₂ ↔
                (robberUnionBoundary P H r (.inr c)).Adj (.inl u₁) (.inl u₂)
              rw [robberUnionBoundary_adj_inr_iff]
              constructor
              · exact fun h ↦ Or.inl ⟨u₁, u₂, rfl, rfl, h⟩
              · rintro (⟨u₁', u₂', h1, h2, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
                · cases h1; cases h2; exact h
                · cases h1
                · cases h2
            | inr d₂ =>
              have hd₂ : d₂ = c := by
                rcases hy₂ with ⟨_, h⟩ | h
                · cases h
                · exact Sum.inr.inj h
              rcases hd₂.symm with rfl
              change u₁ ∈ adjVertsDummy P H r c ↔
                (robberUnionBoundary P H r (.inr c)).Adj (.inl u₁) (.inr c)
              rw [robberUnionBoundary_adj_inr_iff]
              constructor
              · exact fun h ↦ Or.inr (Or.inr ⟨rfl, u₁, h, rfl⟩)
              · rintro (⟨_, _, _, h2, _⟩ | ⟨h1, _⟩ | ⟨_, w, hw, h1⟩)
                · cases h2
                · cases h1
                · cases h1; exact hw
          | inr d₁ =>
            have hd₁ : d₁ = c := by
              rcases hy₁ with ⟨_, h⟩ | h
              · cases h
              · exact Sum.inr.inj h
            rcases hd₁.symm with rfl
            cases y₂ with
            | inl u₂ =>
              change u₂ ∈ adjVertsDummy P H r c ↔
                (robberUnionBoundary P H r (.inr c)).Adj (.inr c) (.inl u₂)
              rw [robberUnionBoundary_adj_inr_iff]
              constructor
              · exact fun h ↦ Or.inr (Or.inl ⟨rfl, u₂, h, rfl⟩)
              · rintro (⟨_, _, h1, _⟩ | ⟨_, w, hw, h2⟩ | ⟨h2, _⟩)
                · cases h1
                · cases h2; exact hw
                · cases h2
            | inr d₂ =>
              change False ↔ (robberUnionBoundary P H r (.inr c)).Adj (.inr c) (.inr d₂)
              rw [robberUnionBoundary_adj_inr_iff]
              refine ⟨False.elim, ?_⟩
              rintro (⟨_, _, h1, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h1⟩)
              · cases h1
              · cases h2
              · cases h1 }
    exact inGHat_of_iso eIso (inGHat_dummyBoundaryGraph P hK H hr hx)

private lemma inGHat_of_induce_of_isolated {W : Type*} [Finite W] {J : SimpleGraph W}
    {S : Set W} (hiso : ∀ y₁ y₂ : W, J.Adj y₁ y₂ → y₁ ∈ S ∧ y₂ ∈ S)
    (hS : InGHat (J.induce S)) :
    InGHat J := by
  classical
  obtain ⟨ν_S, γ_S, hD_S, hnoX_S⟩ := hS
  let EdgeS := {q : S × S // (J.induce S).Adj q.1 q.2}
  let D_S : Set ℂ := range ν_S ∪ ⋃ p : EdgeS, range (γ_S p.2)
  have hcomp : IsCompact D_S :=
    (Set.toFinite (range ν_S)).isCompact.union
      (isCompact_iUnion fun p : EdgeS ↦ isCompact_range (γ_S p.2).continuous)
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hcomp.isBounded
  let M : ℝ := max R₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right R₀ 0
  have hM_bound : ∀ z ∈ D_S, ‖z‖ ≤ M := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left R₀ 0)
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let ν_W : W → ℂ := fun y ↦
    if hy : y ∈ S then ν_S ⟨y, hy⟩ else ((3 * M + 1 + (eW y : ℝ) : ℝ) : ℂ)
  have hν_in : ∀ (y : W) (hy : y ∈ S), ν_W y = ν_S ⟨y, hy⟩ := fun y hy ↦ by simp [ν_W, hy]
  have hν_out_norm : ∀ {y : W}, y ∉ S → 3 * M + 1 ≤ ‖ν_W y‖ := by
    intro y hy
    have hpos : 0 ≤ 3 * M + 1 + ((eW y : ℕ) : ℝ) := by positivity
    simp only [ν_W, hy, ↓reduceDIte, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    linarith [show (0 : ℝ) ≤ (eW y : ℕ) by positivity]
  let γ_W : ∀ ⦃y₁ y₂ : W⦄, J.Adj y₁ y₂ → _root_.Path (ν_W y₁) (ν_W y₂) :=
    fun y₁ y₂ h ↦
      (γ_S (show (J.induce S).Adj ⟨y₁, (hiso y₁ y₂ h).1⟩ ⟨y₂, (hiso y₁ y₂ h).2⟩ from h)).cast
        (hν_in y₁ (hiso y₁ y₂ h).1) (hν_in y₂ (hiso y₁ y₂ h).2)
  have hGood_W : J.IsGoodDrawing ν_W γ_W := by
    refine SimpleGraph.isGoodDrawing_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y₁ y₂ heq
      by_cases hy₁ : y₁ ∈ S <;> by_cases hy₂ : y₂ ∈ S
      · rw [hν_in y₁ hy₁, hν_in y₂ hy₂] at heq
        exact congrArg Subtype.val (hD_S.isGoodDrawing.injective_vertex heq)
      · have h1 : ‖ν_W y₁‖ ≤ M := by
          rw [hν_in y₁ hy₁]; exact hM_bound _ (Or.inl (mem_range_self _))
        have h2 := hν_out_norm hy₂
        rw [← heq] at h2; linarith
      · have h2 : ‖ν_W y₂‖ ≤ M := by
          rw [hν_in y₂ hy₂]; exact hM_bound _ (Or.inl (mem_range_self _))
        have h1 := hν_out_norm hy₁
        rw [heq] at h1; linarith
      · simp only [ν_W, hy₁, hy₂, ↓reduceDIte, Complex.ofReal_inj] at heq
        have hnat : (eW y₁ : ℕ) = (eW y₂ : ℕ) := by
          exact_mod_cast (by linarith : ((eW y₁ : ℕ) : ℝ) = (eW y₂ : ℕ))
        exact eW.injective (Fin.ext hnat)
    · intro y₁ y₂ h
      exact hD_S.isGoodDrawing.injective_arc
        (show (J.induce S).Adj ⟨y₁, (hiso y₁ y₂ h).1⟩ ⟨y₂, (hiso y₁ y₂ h).2⟩ from h)
    · intro y₁ y₂ h
      exact hD_S.isGoodDrawing.range_symm
        (show (J.induce S).Adj ⟨y₁, (hiso y₁ y₂ h).1⟩ ⟨y₂, (hiso y₁ y₂ h).2⟩ from h)
    · intro y₁ y₂ h w hmem
      let a : S := ⟨y₁, (hiso y₁ y₂ h).1⟩
      let b : S := ⟨y₂, (hiso y₁ y₂ h).2⟩
      have hS_adj : (J.induce S).Adj a b := h
      by_cases hw : w ∈ S
      · rw [hν_in w hw] at hmem
        exact hD_S.isGoodDrawing.vertex_notMem_image_Ioo hS_adj ⟨w, hw⟩ hmem
      · obtain ⟨t, -, ht⟩ := hmem
        have h1 : ‖γ_S hS_adj t‖ ≤ M :=
          hM_bound _ (Or.inr (mem_iUnion.mpr ⟨⟨(a, b), hS_adj⟩, mem_range_self t⟩))
        have h2 := hν_out_norm hw
        change γ_S hS_adj t = ν_W w at ht
        rw [← ht] at h2; linarith
    · intro y₁ y₂ y₁' y₂' h h' hne ⟨w, hw₁, hw₂⟩
      let a : S := ⟨y₁, (hiso y₁ y₂ h).1⟩
      let b : S := ⟨y₂, (hiso y₁ y₂ h).2⟩
      let a' : S := ⟨y₁', (hiso y₁' y₂' h').1⟩
      let b' : S := ⟨y₂', (hiso y₁' y₂' h').2⟩
      have hne_S : s(a, b) ≠ s(a', b') := fun heq ↦ hne <| by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      have hwS : w ∈ S := by
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
        exacts [a.2, b.2]
      have hinc_S : ∃ w₀ : S, w₀ ∈ s(a, b) ∧ w₀ ∈ s(a', b') := by
        refine ⟨⟨w, hwS⟩, ?_, ?_⟩
        · rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
          exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
        · rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
          exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
      exact hD_S.isGoodDrawing.disjoint_image_Ioo_of_incident
        (show (J.induce S).Adj a b from h) (show (J.induce S).Adj a' b' from h') hne_S hinc_S
  refine ⟨ν_W, γ_W, ⟨hGood_W, ?_, ?_⟩, ?_⟩
  · intro y₀ y₀' y₁ y₁' y₂ y₂' h h₁ h₂ z₁ z₂ hne₁ hne₂ hz₁ hz₂
    let a₀ : S := ⟨y₀, (hiso y₀ y₀' h).1⟩; let b₀ : S := ⟨y₀', (hiso y₀ y₀' h).2⟩
    let a₁ : S := ⟨y₁, (hiso y₁ y₁' h₁).1⟩; let b₁ : S := ⟨y₁', (hiso y₁ y₁' h₁).2⟩
    let a₂ : S := ⟨y₂, (hiso y₂ y₂' h₂).1⟩; let b₂ : S := ⟨y₂', (hiso y₂ y₂' h₂).2⟩
    have hneS₁ : s(a₀, b₀) ≠ s(a₁, b₁) := fun heq ↦ hne₁ <| by
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
    have hneS₂ : s(a₀, b₀) ≠ s(a₂, b₂) := fun heq ↦ hne₂ <| by
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
    obtain ⟨heq_s, rfl⟩ := hD_S.unique_crossing (show (J.induce S).Adj a₀ b₀ from h)
      (show (J.induce S).Adj a₁ b₁ from h₁) (show (J.induce S).Adj a₂ b₂ from h₂)
      hneS₁ hneS₂ hz₁ hz₂
    refine ⟨?_, rfl⟩
    rcases Sym2.eq_iff.mp heq_s with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
  · intro y₁ y₁' y₂ y₂' h₁ h₂ z hne hz
    let a₁ : S := ⟨y₁, (hiso y₁ y₁' h₁).1⟩; let b₁ : S := ⟨y₁', (hiso y₁ y₁' h₁).2⟩
    let a₂ : S := ⟨y₂, (hiso y₂ y₂' h₂).1⟩; let b₂ : S := ⟨y₂', (hiso y₂ y₂' h₂).2⟩
    have hS₁ : (J.induce S).Adj a₁ b₁ := h₁
    have hS₂ : (J.induce S).Adj a₂ b₂ := h₂
    have hneS : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦ hne <| by
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
    obtain ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r,
      hs₂₁, ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, hvert,
      hdisj, hsep⟩ := hD_S.transverse hS₁ hS₂ hneS hz
    refine ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r,
      hs₂₁, ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, ?_, ?_, hsep⟩
    · intro w
      by_cases hw : w ∈ S
      · rw [hν_in w hw]; exact hvert ⟨w, hw⟩
      · intro hmem_ball
        have hz_norm : ‖z‖ ≤ M := by
          rw [← ht₁]
          exact hM_bound _ (Or.inr (mem_iUnion.mpr ⟨⟨(a₁, b₁), hS₁⟩, mem_range_self t₁⟩))
        have hsl_norm : ‖γ_S hS₁ s₁l‖ ≤ M :=
          hM_bound _ (Or.inr (mem_iUnion.mpr ⟨⟨(a₁, b₁), hS₁⟩, mem_range_self s₁l⟩))
        have hε_le : ε ≤ 2 * M := by
          have hsph : ‖γ_S hS₁ s₁l - z‖ = ε := by rwa [Metric.mem_sphere, dist_eq_norm] at hsph₁l
          have htri := norm_sub_le (γ_S hS₁ s₁l) z
          linarith
        have hdist_w : ‖ν_W w - z‖ ≤ ε := by rwa [Metric.mem_closedBall, dist_eq_norm] at hmem_ball
        have hw_le : ‖ν_W w‖ ≤ 3 * M := by
          have htri := norm_le_norm_sub_add (ν_W w) z
          linarith
        linarith [hν_out_norm hw]
    · intro u' v' h' hne_a hne_b
      let a' : S := ⟨u', (hiso u' v' h').1⟩; let b' : S := ⟨v', (hiso u' v' h').2⟩
      have hneS_a : s(a', b') ≠ s(a₁, b₁) := fun heq ↦ hne_a <| by
        rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
      have hneS_b : s(a', b') ≠ s(a₂, b₂) := fun heq ↦ hne_b <| by
        rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
      exact hdisj (show (J.induce S).Adj a' b' from h') hneS_a hneS_b
  · rintro p ⟨⟨y₁, y₁', y₂, y₂', h₁, h₂, rfl, hne, hint⟩, hnot_cons⟩
    let a₁ : S := ⟨y₁, (hiso y₁ y₁' h₁).1⟩; let b₁ : S := ⟨y₁', (hiso y₁ y₁' h₁).2⟩
    let a₂ : S := ⟨y₂, (hiso y₂ y₂' h₂).1⟩; let b₂ : S := ⟨y₂', (hiso y₂ y₂' h₂).2⟩
    have hneS : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦ hne <| by
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩)
    have hcross : (J.induce S).EdgePairCrosses ν_S γ_S s(s(a₁, b₁), s(a₂, b₂)) :=
      ⟨a₁, b₁, a₂, b₂, h₁, h₂, rfl, hneS, hint⟩
    have hcons : HasConsecutiveEdge (J.induce S) s(s(a₁, b₁), s(a₂, b₂)) :=
      by_contra fun hnc ↦ hnoX_S _ ⟨hcross, hnc⟩
    exact hnot_cons ((hasConsecutiveEdge_mk_iff J y₁ y₁' y₂ y₂').mpr
      ((hasConsecutiveEdge_mk_iff (J.induce S) a₁ b₁ a₂ b₂).mp hcons))

/-- For any finite planarised 1-plane graph with all kite edges and any vertex `x ∈ H` (original
or dummy), the union graph `robberUnionBoundary P H r x` on `V ⊕ P.C` belongs to
$\hat{\mathcal{G}}$. -/
theorem obs_add_vertex_inGHat [Finite V] (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) {x : V ⊕ P.C} (hx : x ∈ H) :
    InGHat (robberUnionBoundary P H r x) := by
  have : Finite (V ⊕ P.C) := P.finite_sum
  refine inGHat_of_induce_of_isolated (S := {y : V ⊕ P.C | (∃ u : V, y = .inl u) ∨ y = x})
    (fun y₁ y₂ hadj ↦ ?_) (obs_add_vertex_active_inGHat P hK H hr hx)
  cases x with
  | inl v =>
    obtain ⟨u₁, u₂, rfl, rfl, _⟩ := hadj
    exact ⟨Or.inl ⟨u₁, rfl⟩, Or.inl ⟨u₂, rfl⟩⟩
  | inr c =>
    rcases hadj with ⟨u₁, u₂, rfl, rfl, _⟩ | ⟨rfl, w, _, rfl⟩ | ⟨rfl, w, _, rfl⟩
    · exact ⟨Or.inl ⟨u₁, rfl⟩, Or.inl ⟨u₂, rfl⟩⟩
    · exact ⟨Or.inr rfl, Or.inl ⟨w, rfl⟩⟩
    · exact ⟨Or.inl ⟨w, rfl⟩, Or.inr rfl⟩

end GeometricReconstruction

end Papers.arxiv_2409_16279

end
