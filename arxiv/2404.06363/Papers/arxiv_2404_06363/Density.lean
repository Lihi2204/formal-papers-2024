/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Albin, Joan Lind, Anna Melikyan,
   Pietro Poggi‐Corradini, "Minimizing the Determinant of the Graph Laplacian",
   arXiv:2404.06363, https://arxiv.org/abs/2404.06363v1, DOI: https://doi.org/10.1002/jgt.23275.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06363.Defs
public import Papers.arxiv_2404_06363.Subgraphs

/-!
# Subgraph Restriction, `β`-Density, and Structural Consequences

This module develops the subgraph `u`-restriction property together with `β`-density and
unweighted `1`-density on finite loopless multigraphs (`Graph α β`) from `arXiv:2404.06363`
(`main.tex`), proved unconditionally under standard Lean axioms:

1. **Component tree-swap and the `u`-restriction property**:
   `exists_spanningTree_swap_of_ncard_inter_lt`, `HasRestrictionProperty`, and
   `IsBiconnected.ne_spanningTreeSets_of_hasRestrictionProperty`.
2. **`β`-density, `1`-density, positivity, and biconnectivity**:
   `betaDensity`, `oneDensity`, `IsBetaDense`, `IsStrictlyBetaDense`, `IsDense`,
   `IsStrictlyDense`, `IsStrictlyBetaDense.isPosEdgePMF`, and
   `IsStrictlyBetaDense.isBiconnected`.

## Main declarations

* `exists_spanningTree_swap_of_ncard_inter_lt`:
  component spanning-tree edge exchange when `(γ ∩ E(H)).ncard < V(H).ncard - 1`.
* `HasRestrictionProperty`, `hasRestrictionProperty_iff`,
  `hasRestrictionProperty_iff_mem_spanningTreeSets`,
  `IsBiconnected.ne_spanningTreeSets_of_hasRestrictionProperty`:
  subgraph `u`-restriction property and proper support consequence on biconnected multigraphs.
* `betaDensity`, `betaDensity_def`, `betaDensity_self_of_isEdgePMF`, `oneDensity`,
  `oneDensity_def`, `betaDensity_uniformEdgePMF_eq`:
  weighted `β`-density and unweighted `1`-density of subgraphs.
* `IsBetaDense`, `isBetaDense_iff`, `IsStrictlyBetaDense`, `isStrictlyBetaDense_iff`,
  `IsDense`, `isDense_iff`, `IsStrictlyDense`, `isStrictlyDense_iff`,
  `isDense_iff_oneDensity_le`, `isStrictlyDense_iff_oneDensity_lt`,
  `IsStrictlyBetaDense.isBetaDense`, `IsStrictlyDense.isDense`,
  `IsStrictlyBetaDense.isPosEdgePMF`, `IsStrictlyBetaDense.isBiconnected`:
  `β`-density, `1`-density, and edge-positivity and biconnectivity consequences of strict
  `β`-density.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.06363`):

* `\label{def:u-restriction}`, `\label{lem:u-restriction}` (lines 944--956):
  `exists_spanningTree_swap_of_ncard_inter_lt`, `HasRestrictionProperty`,
  `hasRestrictionProperty_iff`, `hasRestrictionProperty_iff_mem_spanningTreeSets`,
  `IsBiconnected.ne_spanningTreeSets_of_hasRestrictionProperty`.
* `\label{def:beta-dense}` and strict-density positivity/biconnectivity (lines 559--579,
  1081--1088): `betaDensity`, `oneDensity`, `betaDensity_uniformEdgePMF_eq`, `IsBetaDense`,
  `IsStrictlyBetaDense`, `IsDense`, `IsStrictlyDense`, `isDense_iff_oneDensity_le`,
  `isStrictlyDense_iff_oneDensity_lt`, `IsStrictlyBetaDense.isBetaDense`,
  `IsStrictlyDense.isDense`, `IsStrictlyBetaDense.isPosEdgePMF`,
  `IsStrictlyBetaDense.isBiconnected`.

## Formalization Notes

None.
-/

public section

open Graph Matroid Set
open scoped Graph Matroid

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Component Tree-Swap and the `u`-Restriction Property -/

section RestrictionProperty

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- **Component spanning-tree edge exchange**: if `H ∈ edgeInducedSubgraphs G` is closed under
incidence in `G` with edges of `F` and a spanning tree `γ ∈ G.spanningTreeSets` satisfies
`(γ ∩ E(H)).ncard < V(H).ncard - 1`, then there exist `ePos ∈ E(H) \ γ` and `eNeg ∈ γ \ F` such
that `insert ePos (γ \ {eNeg}) ∈ G.spanningTreeSets`. -/
theorem exists_spanningTree_swap_of_ncard_inter_lt [Finite V(G)] [Finite E(G)]
    {F : Set β} (hH : H ∈ edgeInducedSubgraphs G)
    (hclosed : ∀ f ∈ F, ∀ x ∈ V(H), G.Inc f x → f ∈ E(H))
    {γ : Set β} (hγ : γ ∈ G.spanningTreeSets) (hlt : (γ ∩ E(H)).ncard < V(H).ncard - 1) :
    ∃ ePos ∈ E(H) \ γ, ∃ eNeg ∈ γ \ F, insert ePos (γ \ {eNeg}) ∈ G.spanningTreeSets := by
  classical
  obtain ⟨hH_ind, hHconn, -⟩ := mem_edgeInducedSubgraphs_iff.mp hH
  have hHG : H ≤ G := (isEdgeInducedSubgraph_def G H).mp hH_ind |>.1
  have hnot_st : γ ∩ E(H) ∉ H.spanningTreeSets :=
    fun hst ↦ hlt.ne ((ncard_inter_edgeSet_eq_iff_mem_spanningTreeSets hγ hH).mpr hst)
  have hγ_sp : (G.restrict γ).IsSpanningTree G := (mem_spanningTreeSets_iff.mp hγ).2
  have hle_rest : H.restrict (γ ∩ E(H)) ≤ G.restrict γ :=
    ⟨hHG.vertexSet_mono, fun _ _ _ ⟨he, hxy⟩ ↦ ⟨he.1, hxy.mono hHG⟩⟩
  have hfor : (H.restrict (γ ∩ E(H))).IsForest := hγ_sp.isTree.isForest.anti hle_rest
  have hnot_conn : ¬ (H.restrict (γ ∩ E(H))).Connected := fun hconn ↦
    hnot_st (mem_spanningTreeSets_iff.mpr ⟨inter_subset_right, (isSpanningTree_def _ _).mpr
      ⟨H.restrict_isSpanningSubgraph (γ ∩ E(H)), (isTree_def _).mpr ⟨hconn, hfor⟩⟩⟩)
  have hex_unreach : ∃ a ∈ V(H), ∃ b ∈ V(H), ¬ (H.restrict (γ ∩ E(H))).Reachable a b := by
    by_contra! hall
    refine hnot_conn (connected_iff_forall_reachable.mpr ⟨?_, fun a b ha hb ↦ ?_⟩)
    · rw [vertexSet_restrict]; exact hHconn.nonempty
    · rw [vertexSet_restrict] at ha hb; exact hall a ha b hb
  obtain ⟨a, haH, b, hbH, hnreach⟩ := hex_unreach
  obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp (hHconn.reachable haH hbH)
  have hex_pos : ∃ ePos x y, H.IsLink ePos x y ∧ ¬ (H.restrict (γ ∩ E(H))).Reachable x y := by
    clear hbH
    revert haH hnreach
    induction q with
    | @nil u =>
      intro hu hn
      exact (hn (Reachable.refl (by rwa [vertexSet_restrict]))).elim
    | @cons u v w e huv _ ih =>
      intro _ hn
      by_cases hruv : (H.restrict (γ ∩ E(H))).Reachable u v
      · exact ih huv.right_mem (fun hrvw ↦ hn (hruv.trans hrvw))
      · exact ⟨e, u, v, huv, hruv⟩
  obtain ⟨ePos, x, y, hxyH, hnr_xy⟩ := hex_pos
  have hePos_H : ePos ∈ E(H) := hxyH.edge_mem
  have hePos_nγ : ePos ∉ γ := fun heγ ↦
    hnr_xy (IsLink.reachable (e := ePos) ⟨⟨heγ, hePos_H⟩, hxyH⟩)
  have hGconn : G.Connected := by
    by_contra hnc; rw [G.spanningTreeSets_eq_empty_of_not_connected hnc] at hγ; exact hγ
  have hxG : x ∈ V(G.restrict γ) := by
    rw [vertexSet_restrict]; exact hHG.vertexSet_mono hxyH.left_mem
  have hyG : y ∈ V(G.restrict γ) := by
    rw [vertexSet_restrict]; exact hHG.vertexSet_mono hxyH.right_mem
  obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp (hγ_sp.isTree.connected.reachable hyG hxG)
  let p₀ : (G.restrict γ).Walk y x := w.bypass
  let p : G.Walk y x := p₀.mapLe restrict_le
  have hwalk_exit : ∀ {u v : α} (r : (G.restrict γ).Walk u v), u ∈ V(H) →
      (H.restrict (γ ∩ E(H))).Reachable u v ∨
        ∃ eNeg ∈ r.edges, ∃ z ∈ V(H), eNeg ∉ E(H) ∧ G.Inc eNeg z := by
    intro u v r; induction r with
    | nil => exact fun _ ↦ Or.inl (Reachable.refl (by rwa [vertexSet_restrict]))
    | @cons u v' w' f huv' r' ih =>
      intro hu; obtain ⟨hfγ, huvG⟩ : f ∈ γ ∧ G.IsLink f u v' := huv'
      by_cases hfH : f ∈ E(H)
      · have huvH : H.IsLink f u v' := (hHG.isLink_iff hfH).mpr huvG
        have hstep : (H.restrict (γ ∩ E(H))).Reachable u v' :=
          IsLink.reachable (e := f) ⟨⟨hfγ, hfH⟩, huvH⟩
        rcases ih huvH.right_mem with hrv'w | ⟨eNeg, heNeg, z, hz, hnH, hinc⟩
        · exact Or.inl (hstep.trans hrv'w)
        · exact Or.inr
            ⟨eNeg, Walk.edges_cons .. ▸ List.mem_cons_of_mem f heNeg, z, hz, hnH, hinc⟩
      · exact Or.inr ⟨f, Walk.edges_cons .. ▸ List.mem_cons_self, u, hu, hfH, huvG.inc_left⟩
  obtain ⟨eNeg, heNeg_p₀, z, hzH, heNeg_nH, hinc_z⟩ :=
    (hwalk_exit p₀ hxyH.right_mem).resolve_left fun hryx ↦ hnr_xy hryx.symm
  have heNeg_γ : eNeg ∈ γ := (p₀.edges_subset_edgeSet heNeg_p₀).2
  have heNeg_nF : eNeg ∉ F := fun hmF ↦ heNeg_nH (hclosed eNeg hmF z hzH hinc_z)
  have hxyG : G.IsLink ePos x y := hxyH.mono hHG
  have hePos_np : ePos ∉ p.edges := by
    rw [Walk.edges_mapLe_eq_edges]; exact fun hm ↦ hePos_nγ (p₀.edges_subset_edgeSet hm).2
  let c : G.Walk x x := .cons ePos hxyG p
  have hC : G.cycleMatroid.IsCircuit {e | e ∈ c.edges} := cycleMatroid_isCircuit_iff.mpr
    ⟨x, hHG.vertexSet_mono hxyH.left_mem, c,
      (Walk.cons_isCycle_iff ePos hxyG p).mpr
        ⟨(Walk.isPath_mapLe restrict_le p₀).mpr w.bypass_isPath, hePos_np⟩, rfl⟩
  have heNeg_C : eNeg ∈ {e | e ∈ c.edges} := by
    change eNeg ∈ c.edges
    simp only [c, Walk.edges_cons, List.mem_cons, p, Walk.edges_mapLe_eq_edges]
    exact Or.inr heNeg_p₀
  have hsub_cl : {e | e ∈ c.edges} \ {eNeg} ⊆ insert ePos γ \ {eNeg} := by
    rintro f ⟨hfC, hfeNeg⟩; change f ∈ c.edges at hfC
    simp only [c, Walk.edges_cons, List.mem_cons, p, Walk.edges_mapLe_eq_edges] at hfC
    rcases hfC with rfl | hfp₀
    · exact ⟨mem_insert f γ, hfeNeg⟩
    · exact ⟨mem_insert_of_mem ePos (p₀.edges_subset_edgeSet hfp₀).2, hfeNeg⟩
  have hγ'_base : G.cycleMatroid.IsBase (insert ePos γ \ {eNeg}) :=
    (hGconn.mem_spanningTreeSets_iff_isBase.mp hγ).isBase_insert_sdiff_of_mem_closure
      (G.cycleMatroid.closure_subset_closure hsub_cl
        (hC.mem_closure_sdiff_singleton_of_mem heNeg_C))
      (mem_insert_of_mem ePos heNeg_γ)
  have hswap_eq : insert ePos (γ \ {eNeg}) = insert ePos γ \ {eNeg} :=
    insert_sdiff_singleton_comm (fun (h : ePos = eNeg) ↦ hePos_nγ (h ▸ heNeg_γ)) γ
  exact ⟨ePos, ⟨hePos_H, hePos_nγ⟩, eNeg, ⟨heNeg_γ, heNeg_nF⟩,
    hGconn.mem_spanningTreeSets_iff_isBase.mpr (hswap_eq ▸ hγ'_base)⟩

/-- A subgraph `H` has the `u`-restriction property in `G` if every spanning tree `γ` in the
support of `u` intersects `E(H)` in `V(H).ncard - 1` edges. -/
def HasRestrictionProperty (G H : Graph α β) (u : Set β → ℝ) : Prop :=
  ∀ γ ∈ G.spanningTreeSets, u γ ≠ 0 → (γ ∩ E(H)).ncard = V(H).ncard - 1

/-- Definitional expansion of `HasRestrictionProperty`. -/
@[simp, grind =] theorem hasRestrictionProperty_iff (G H : Graph α β) (u : Set β → ℝ) :
    HasRestrictionProperty G H u ↔
      ∀ γ ∈ G.spanningTreeSets, u γ ≠ 0 → (γ ∩ E(H)).ncard = V(H).ncard - 1 := Iff.rfl

/-- For `H ∈ edgeInducedSubgraphs G` on a finite multigraph `G`, `H` has the `u`-restriction
property iff `γ ∩ E(H)` is a spanning tree of `H` for every `γ ∈ G.spanningTreeSets` with
`u γ ≠ 0`. -/
theorem hasRestrictionProperty_iff_mem_spanningTreeSets [Finite V(G)] [Finite E(G)]
    (hH : H ∈ edgeInducedSubgraphs G) (u : Set β → ℝ) :
    HasRestrictionProperty G H u ↔
      ∀ γ ∈ G.spanningTreeSets, u γ ≠ 0 → γ ∩ E(H) ∈ H.spanningTreeSets := by
  rw [hasRestrictionProperty_iff]
  exact forall₂_congr fun γ hγ ↦ imp_congr_right fun _ ↦
    ncard_inter_edgeSet_eq_iff_mem_spanningTreeSets hγ hH

/-- On a finite-edge biconnected loopless multigraph `G`, if a proper subgraph
`H ∈ edgeInducedSubgraphs G` (`H ≠ G`) has the `u`-restriction property, then `u` cannot be
nonzero on every spanning tree of `G`. -/
theorem IsBiconnected.ne_spanningTreeSets_of_hasRestrictionProperty [Finite E(G)]
    [G.Loopless] (hG : IsBiconnected G) {u : Set β → ℝ} (hH : H ∈ edgeInducedSubgraphs G)
    (hHG : H ≠ G) (hrest : HasRestrictionProperty G H u) :
    {γ ∈ G.spanningTreeSets | u γ ≠ 0} ≠ G.spanningTreeSets := by
  intro hEq
  obtain ⟨hH_ind, -, hHE⟩ := mem_edgeInducedSubgraphs_iff.mp hH
  have hEH_sub : E(H) ⊆ E(G) := ((isEdgeInducedSubgraph_def G H).mp hH_ind).1.edgeSet_mono
  have hEH_ne_EG : E(H) ≠ E(G) :=
    mt (eq_self_iff_edgeSet_eq_of_mem_edgeInducedSubgraphs hG.connected hG.edgeSet_nonempty hH).mpr
      hHG
  have hproper : (E(G) \ E(H)).Nonempty :=
    nonempty_iff_ne_empty.mpr fun hempty ↦
      hEH_ne_EG (Subset.antisymm hEH_sub (Set.sdiff_eq_empty.mp hempty))
  obtain ⟨ePos, hePos, eNeg, heNeg_H, γ, hγ, γ', hγ', heNeg_γ, -, rfl⟩ :=
    hG.exists_spanningTree_edge_swap hEH_sub hHE hproper
  have huγ : u γ ≠ 0 := ((Set.ext_iff.mp hEq γ).mpr hγ).2
  have huγ' : u (insert ePos (γ \ {eNeg})) ≠ 0 :=
    ((Set.ext_iff.mp hEq (insert ePos (γ \ {eNeg}))).mpr hγ').2
  have hc₁ := (hasRestrictionProperty_iff G H u).mp hrest γ hγ huγ
  have hc₂ := (hasRestrictionProperty_iff G H u).mp hrest _ hγ' huγ'
  have hinter_eq : insert ePos (γ \ {eNeg}) ∩ E(H) = (γ ∩ E(H)) \ {eNeg} := by
    ext f
    simp only [mem_inter_iff, mem_insert_iff, Set.mem_sdiff]
    refine ⟨fun ⟨h1, hfH⟩ ↦ ?_, fun ⟨⟨hfγ, hfH⟩, hne⟩ ↦ ⟨Or.inr ⟨hfγ, hne⟩, hfH⟩⟩
    rcases h1 with rfl | ⟨hfγ, hne⟩
    · exact (hePos.2 hfH).elim
    · exact ⟨⟨hfγ, hfH⟩, hne⟩
  have hfin_inter : (γ ∩ E(H)).Finite :=
    (Set.toFinite E(G)).subset (inter_subset_right.trans hEH_sub)
  have heNeg_inter : eNeg ∈ γ ∩ E(H) := ⟨heNeg_γ, heNeg_H⟩
  rw [hinter_eq, Set.ncard_sdiff_singleton_of_mem heNeg_inter] at hc₂
  have hpos_inter : 1 ≤ (γ ∩ E(H)).ncard := (Set.ncard_pos hfin_inter).mpr ⟨eNeg, heNeg_inter⟩
  omega

end RestrictionProperty

/-! ### 2. `β`-Density, `1`-Density, Positivity, and Biconnectivity -/

section BetaDensity

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- The `β`-density `θ_β(H) = (∑_{e ∈ E(H)} β(e)) / (|V(H)| - 1)` of a multigraph `H`. -/
noncomputable def betaDensity (_G : Graph α β) (βw : β → ℝ) (H : Graph α β) : ℝ :=
  (∑ᶠ e ∈ E(H), βw e) / ((V(H).ncard : ℝ) - 1)

/-- Definitional expansion of `betaDensity`. -/
theorem betaDensity_def (G : Graph α β) (βw : β → ℝ) (H : Graph α β) :
    betaDensity G βw H = (∑ᶠ e ∈ E(H), βw e) / ((V(H).ncard : ℝ) - 1) := by rfl

/-- When `βw` is an edge PMF on `G`, `betaDensity G βw G = 1 / (|V(G)| - 1)`. -/
theorem betaDensity_self_of_isEdgePMF {βw : β → ℝ} (hβ : IsEdgePMF G βw) :
    betaDensity G βw G = 1 / ((V(G).ncard : ℝ) - 1) := by
  rw [betaDensity_def, (isEdgePMF_iff G βw).mp hβ |>.2]

/-- The unweighted `1`-density `θ(H) = |E(H)| / (|V(H)| - 1)` of a multigraph `H`. -/
noncomputable def oneDensity (H : Graph α β) : ℝ :=
  (E(H).ncard : ℝ) / ((V(H).ncard : ℝ) - 1)

/-- Definitional expansion of `oneDensity`. -/
theorem oneDensity_def (H : Graph α β) :
    oneDensity H = (E(H).ncard : ℝ) / ((V(H).ncard : ℝ) - 1) := by rfl

/-- On a finite-edge multigraph `G`, the `β`-density of any subgraph `H ≤ G` under
`uniformEdgePMF G` equals `|E(G)|⁻¹ * oneDensity H`. -/
theorem betaDensity_uniformEdgePMF_eq [Finite E(G)] (hHG : H ≤ G) :
    betaDensity G (uniformEdgePMF G) H = (E(G).ncard : ℝ)⁻¹ * oneDensity H := by
  have hEHfin : E(H).Finite := (Set.toFinite E(G)).subset hHG.edgeSet_mono
  rw [betaDensity_def, oneDensity_def, finsum_mem_eq_finite_toFinset_sum _ hEHfin]
  simp only [uniformEdgePMF_apply, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card E(H) hEHfin]
  ring

/-- A multigraph `G` is `β`-dense if `βw` is an edge PMF on `G` and every
`H ∈ edgeInducedSubgraphs G` satisfies `betaDensity G βw H ≤ betaDensity G βw G`. -/
def IsBetaDense (G : Graph α β) (βw : β → ℝ) : Prop :=
  IsEdgePMF G βw ∧ ∀ H ∈ edgeInducedSubgraphs G, betaDensity G βw H ≤ betaDensity G βw G

/-- Definitional expansion of `IsBetaDense`. -/
@[simp, grind =] theorem isBetaDense_iff (G : Graph α β) (βw : β → ℝ) :
    IsBetaDense G βw ↔
      IsEdgePMF G βw ∧ ∀ H ∈ edgeInducedSubgraphs G, betaDensity G βw H ≤ betaDensity G βw G :=
  Iff.rfl

/-- A multigraph `G` is strictly `β`-dense if `βw` is an edge PMF on `G` and every proper
subgraph `H ∈ edgeInducedSubgraphs G` (`H ≠ G`) satisfies
`betaDensity G βw H < betaDensity G βw G`. -/
def IsStrictlyBetaDense (G : Graph α β) (βw : β → ℝ) : Prop :=
  IsEdgePMF G βw ∧
    ∀ H ∈ edgeInducedSubgraphs G, H ≠ G → betaDensity G βw H < betaDensity G βw G

/-- Definitional expansion of `IsStrictlyBetaDense`. -/
@[simp, grind =] theorem isStrictlyBetaDense_iff (G : Graph α β) (βw : β → ℝ) :
    IsStrictlyBetaDense G βw ↔ IsEdgePMF G βw ∧
      ∀ H ∈ edgeInducedSubgraphs G, H ≠ G → betaDensity G βw H < betaDensity G βw G :=
  Iff.rfl

/-- Unweighted `1`-density: `G` is `β`-dense with respect to `uniformEdgePMF G`. -/
def IsDense (G : Graph α β) : Prop := IsBetaDense G (uniformEdgePMF G)

/-- Definitional expansion of `IsDense`. -/
@[simp, grind =] theorem isDense_iff (G : Graph α β) :
    IsDense G ↔ IsBetaDense G (uniformEdgePMF G) := Iff.rfl

/-- Unweighted strict `1`-density: `G` is strictly `β`-dense with respect to `uniformEdgePMF G`. -/
def IsStrictlyDense (G : Graph α β) : Prop := IsStrictlyBetaDense G (uniformEdgePMF G)

/-- Definitional expansion of `IsStrictlyDense`. -/
@[simp, grind =] theorem isStrictlyDense_iff (G : Graph α β) :
    IsStrictlyDense G ↔ IsStrictlyBetaDense G (uniformEdgePMF G) := Iff.rfl

/-- On a finite-edge multigraph `G`, `IsDense G` holds iff `E(G)` is nonempty and every
`H ∈ edgeInducedSubgraphs G` satisfies `oneDensity H ≤ oneDensity G`. -/
theorem isDense_iff_oneDensity_le [Finite E(G)] :
    IsDense G ↔ E(G).Nonempty ∧ ∀ H ∈ edgeInducedSubgraphs G, oneDensity H ≤ oneDensity G := by
  rw [isDense_iff, isBetaDense_iff]
  refine ⟨fun ⟨hpmf, hle⟩ ↦ ⟨hpmf.edgeSet_nonempty, fun H hH ↦ ?_⟩, fun ⟨hE, hle⟩ ↦ ?_⟩
  · have hEpos : (0 : ℝ) < (E(G).ncard : ℝ)⁻¹ := inv_pos.mpr
      (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E(G))).mpr hpmf.edgeSet_nonempty))
    have hHG : H ≤ G :=
      ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1
    have h := hle H hH
    rwa [betaDensity_uniformEdgePMF_eq hHG, betaDensity_uniformEdgePMF_eq (G := G) le_rfl,
      mul_le_mul_iff_right₀ hEpos] at h
  · refine ⟨(isPosEdgePMF_uniformEdgePMF (G := G) hE).isEdgePMF, fun H hH ↦ ?_⟩
    have hHG : H ≤ G :=
      ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1
    rw [betaDensity_uniformEdgePMF_eq hHG, betaDensity_uniformEdgePMF_eq (G := G) le_rfl]
    exact mul_le_mul_of_nonneg_left (hle H hH) (by positivity)

/-- On a finite-edge multigraph `G`, `IsStrictlyDense G` holds iff `E(G)` is nonempty and every
proper `H ∈ edgeInducedSubgraphs G` (`H ≠ G`) satisfies `oneDensity H < oneDensity G`. -/
theorem isStrictlyDense_iff_oneDensity_lt [Finite E(G)] :
    IsStrictlyDense G ↔
      E(G).Nonempty ∧ ∀ H ∈ edgeInducedSubgraphs G, H ≠ G → oneDensity H < oneDensity G := by
  rw [isStrictlyDense_iff, isStrictlyBetaDense_iff]
  refine ⟨fun ⟨hpmf, hlt⟩ ↦ ⟨hpmf.edgeSet_nonempty, fun H hH hHG' ↦ ?_⟩, fun ⟨hE, hlt⟩ ↦ ?_⟩
  · have hEpos : (0 : ℝ) < (E(G).ncard : ℝ)⁻¹ := inv_pos.mpr
      (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E(G))).mpr hpmf.edgeSet_nonempty))
    have hHG : H ≤ G :=
      ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1
    have h := hlt H hH hHG'
    rwa [betaDensity_uniformEdgePMF_eq hHG, betaDensity_uniformEdgePMF_eq (G := G) le_rfl,
      mul_lt_mul_iff_right₀ hEpos] at h
  · refine ⟨(isPosEdgePMF_uniformEdgePMF (G := G) hE).isEdgePMF, fun H hH hHG' ↦ ?_⟩
    have hHG : H ≤ G :=
      ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1
    rw [betaDensity_uniformEdgePMF_eq hHG, betaDensity_uniformEdgePMF_eq (G := G) le_rfl]
    have hEpos : (0 : ℝ) < (E(G).ncard : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E(G))).mpr hE))
    exact mul_lt_mul_of_pos_left (hlt H hH hHG') hEpos

/-- Strict `β`-density implies `β`-density. -/
theorem IsStrictlyBetaDense.isBetaDense {βw : β → ℝ} (h : IsStrictlyBetaDense G βw) :
    IsBetaDense G βw := by
  obtain ⟨hβ, hlt⟩ := (isStrictlyBetaDense_iff G βw).mp h
  refine (isBetaDense_iff G βw).mpr ⟨hβ, fun H hH ↦ ?_⟩
  by_cases hHG : H = G
  · subst hHG; exact le_rfl
  · exact (hlt H hH hHG).le

/-- Strict `1`-density implies `1`-density. -/
theorem IsStrictlyDense.isDense (h : IsStrictlyDense G) : IsDense G :=
  (isDense_iff G).mpr ((isStrictlyDense_iff G).mp h).isBetaDense

private lemma edgeSet_subset_of_inter_vertexSet {F : Set β} {H₁ H₂ : Graph α β}
    (hH₁ : H₁ ∈ edgeInducedSubgraphs G) (hH₂ : H₂ ∈ edgeInducedSubgraphs G)
    (hHF₁ : E(H₁) ⊆ F) (hcl₂ : ∀ f ∈ F, ∀ x ∈ V(H₂), G.Inc f x → f ∈ E(H₂))
    {x₀ : α} (hx₁ : x₀ ∈ V(H₁)) (hx₂ : x₀ ∈ V(H₂)) : E(H₁) ⊆ E(H₂) := by
  have hH₁G : H₁ ≤ G :=
    ((isEdgeInducedSubgraph_def G H₁).mp (mem_edgeInducedSubgraphs_iff.mp hH₁).1).1
  have hH₂G : H₂ ≤ G :=
    ((isEdgeInducedSubgraph_def G H₂).mp (mem_edgeInducedSubgraphs_iff.mp hH₂).1).1
  have hH₁conn : H₁.Connected := (mem_edgeInducedSubgraphs_iff.mp hH₁).2.1
  have hVsub : V(H₁) ⊆ V(H₂) := by
    intro y hy₁
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hH₁conn.reachable hx₁ hy₁)
    clear hx₁ hy₁
    revert hx₂
    induction p with
    | nil => exact id
    | @cons a b _ f hab _ ih =>
      intro ha₂
      have hf₂ : f ∈ E(H₂) := hcl₂ f (hHF₁ hab.edge_mem) a ha₂ (hab.mono hH₁G).inc_left
      exact ih (((hH₂G.isLink_iff hf₂).mpr (hab.mono hH₁G)).right_mem)
  intro e he₁
  obtain ⟨u, v, huv⟩ := H₁.exists_isLink_of_mem_edgeSet he₁
  exact hcl₂ e (hHF₁ he₁) u (hVsub huv.left_mem) (huv.mono hH₁G).inc_left

/-- On a finite connected loopless multigraph `G`, strict `β`-density forces `βw` to be strictly
positive on every edge of `G`. -/
theorem IsStrictlyBetaDense.isPosEdgePMF [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (h : IsStrictlyBetaDense G βw) : IsPosEdgePMF G βw := by
  classical
  obtain ⟨hβ, hstrict⟩ := (isStrictlyBetaDense_iff G βw).mp h
  obtain ⟨hβ_nn, hβ_sum⟩ := (isEdgePMF_iff G βw).mp hβ
  refine (isPosEdgePMF_iff G βw).mpr ⟨fun e₀ he₀ ↦ ?_, hβ_sum⟩
  by_contra hnot_pos
  have he₀_zero : βw e₀ = 0 := le_antisymm (not_lt.mp hnot_pos) (hβ_nn e₀ he₀)
  let F : Set β := E(G) \ {e₀}
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hVGfin : V(G).Finite := Set.toFinite V(G)
  have hFfin : F.Finite := hEfin.subset sdiff_subset
  have hF_sum : ∑ᶠ e ∈ F, βw e = 1 := by
    have hsplit : E(G) = insert e₀ F := by
      dsimp only [F]; rw [insert_sdiff_singleton, insert_eq_of_mem he₀]
    have h1 := hβ_sum
    rw [hsplit, finsum_mem_insert _ (by simp [F]) hFfin, he₀_zero, zero_add] at h1
    exact h1
  have hF_ne : F.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, finsum_mem_empty] at hF_sum
    exact zero_ne_one hF_sum
  let 𝒞 : Set (Graph α β) :=
    {H ∈ edgeInducedSubgraphs G | E(H) ⊆ F ∧ ∀ f ∈ F, ∀ x ∈ V(H), G.Inc f x → f ∈ E(H)}
  have h𝒞fin : 𝒞.Finite := (finite_edgeInducedSubgraphs (G := G)).subset fun _ hH ↦ hH.1
  let S : Finset (Graph α β) := h𝒞fin.toFinset
  have hS_mem : ∀ {K : Graph α β}, K ∈ S ↔ K ∈ 𝒞 := fun {_} ↦ h𝒞fin.mem_toFinset
  let Ef : Graph α β → Finset β :=
    fun K ↦ (hEfin.subset (inter_subset_left : E(G) ∩ E(K) ⊆ E(G))).toFinset
  let Vf : Graph α β → Finset α :=
    fun K ↦ (hVGfin.subset (inter_subset_left : V(G) ∩ V(K) ⊆ V(G))).toFinset
  have hEf_coe : ∀ {K : Graph α β}, K ∈ 𝒞 → (Ef K : Set β) = E(K) := fun {K} hK ↦ by
    have hKG : K ≤ G :=
      ((isEdgeInducedSubgraph_def G K).mp (mem_edgeInducedSubgraphs_iff.mp hK.1).1).1
    simp [Ef, inter_eq_right.mpr hKG.edgeSet_mono]
  have hVf_coe : ∀ {K : Graph α β}, K ∈ 𝒞 → (Vf K : Set α) = V(K) := fun {K} hK ↦ by
    have hKG : K ≤ G :=
      ((isEdgeInducedSubgraph_def G K).mp (mem_edgeInducedSubgraphs_iff.mp hK.1).1).1
    simp [Vf, inter_eq_right.mpr hKG.vertexSet_mono]
  have hV_disj : ∀ {K₁ K₂ : Graph α β}, K₁ ∈ 𝒞 → K₂ ∈ 𝒞 → K₁ ≠ K₂ → Disjoint V(K₁) V(K₂) := by
    intro K₁ K₂ hK₁ hK₂ hne
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have hE_eq : E(K₁) = E(K₂) := Subset.antisymm
      (edgeSet_subset_of_inter_vertexSet hK₁.1 hK₂.1 hK₁.2.1 hK₂.2.2 hx₁ hx₂)
      (edgeSet_subset_of_inter_vertexSet hK₂.1 hK₁.1 hK₂.2.1 hK₁.2.2 hx₂ hx₁)
    rw [isEdgeInducedSubgraph_iff_eq_edgeInduce.mp (mem_edgeInducedSubgraphs_iff.mp hK₁.1).1,
      isEdgeInducedSubgraph_iff_eq_edgeInduce.mp (mem_edgeInducedSubgraphs_iff.mp hK₂.1).1,
      hE_eq]
  have hE_disj : (S : Set (Graph α β)).PairwiseDisjoint Ef := by
    intro K₁ hK₁S K₂ hK₂S hne
    change Disjoint (Ef K₁) (Ef K₂)
    rw [← Finset.disjoint_coe, hEf_coe (hS_mem.mp hK₁S), hEf_coe (hS_mem.mp hK₂S)]
    refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    have hK₁ := hS_mem.mp hK₁S; have hK₂ := hS_mem.mp hK₂S
    have hK₁G : K₁ ≤ G :=
      ((isEdgeInducedSubgraph_def G K₁).mp (mem_edgeInducedSubgraphs_iff.mp hK₁.1).1).1
    have hK₂G : K₂ ≤ G :=
      ((isEdgeInducedSubgraph_def G K₂).mp (mem_edgeInducedSubgraphs_iff.mp hK₂.1).1).1
    obtain ⟨u, v, huv⟩ := K₁.exists_isLink_of_mem_edgeSet he₁
    exact disjoint_left.mp (hV_disj hK₁ hK₂ hne)
      huv.left_mem ((hK₂G.isLink_iff he₂).mpr (huv.mono hK₁G)).left_mem
  have hVf_disj : (S : Set (Graph α β)).PairwiseDisjoint Vf := fun K₁ hK₁ K₂ hK₂ hne ↦ by
    change Disjoint (Vf K₁) (Vf K₂)
    rw [← Finset.disjoint_coe, hVf_coe (hS_mem.mp hK₁), hVf_coe (hS_mem.mp hK₂)]
    exact hV_disj (hS_mem.mp hK₁) (hS_mem.mp hK₂) hne
  have hF_biUnion : hFfin.toFinset = S.biUnion Ef := by
    ext e; simp only [Finite.mem_toFinset, Finset.mem_biUnion, hS_mem]
    refine ⟨fun heF ↦ ?_,
      fun ⟨K, hK, heK⟩ ↦ hK.2.1 (by rwa [← Finset.mem_coe, hEf_coe hK] at heK)⟩
    obtain ⟨K, hKS, heK, hKF, hcl⟩ := exists_mem_edgeInducedSubgraphs_of_mem sdiff_subset heF
    exact ⟨K, ⟨hKS, hKF, hcl⟩, by rwa [← Finset.mem_coe, hEf_coe ⟨hKS, hKF, hcl⟩]⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨e₁, he₁⟩ := hF_ne
    obtain ⟨K, hKS, -⟩ := Finset.mem_biUnion.mp (hF_biUnion ▸ hFfin.mem_toFinset.mpr he₁)
    exact ⟨K, hKS⟩
  have hsum_split : ∑ K ∈ S, (∑ᶠ e ∈ E(K), βw e) = 1 := by
    have h1 := hF_sum
    rw [finsum_mem_eq_finite_toFinset_sum _ hFfin, hF_biUnion, Finset.sum_biUnion hE_disj] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun K hKS ↦ ?_
    have hK := hS_mem.mp hKS
    rw [finsum_mem_eq_finite_toFinset_sum _ (hFfin.subset hK.2.1)]
    congr 1; rw [← Finset.coe_inj, Finite.coe_toFinset, hEf_coe hK]
  have hV_sum_le : ∑ K ∈ S, V(K).ncard ≤ V(G).ncard := by
    have hsub : S.biUnion Vf ⊆ hVGfin.toFinset := fun x hx ↦ by
      obtain ⟨K, hKS, hxK⟩ := Finset.mem_biUnion.mp hx
      rw [← Finset.mem_coe, hVf_coe (hS_mem.mp hKS)] at hxK
      have hKG : K ≤ G := ((isEdgeInducedSubgraph_def G K).mp
        (mem_edgeInducedSubgraphs_iff.mp (hS_mem.mp hKS).1).1).1
      exact hVGfin.mem_toFinset.mpr (hKG.vertexSet_mono hxK)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hVf_disj, ← Set.ncard_eq_toFinset_card V(G) hVGfin] at hle
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun K hKS ↦ ?_)) hle
    rw [← ncard_coe_finset, hVf_coe (hS_mem.mp hKS)]
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ.ncard_vertexSet_sub_one_pos hG
  have hterm_lt : ∀ K ∈ S,
      ∑ᶠ e ∈ E(K), βw e < ((V(K).ncard : ℝ) - 1) / ((V(G).ncard : ℝ) - 1) := fun K hKS ↦ by
    have hK := hS_mem.mp hKS
    have hKne : K ≠ G := by
      rw [ne_eq, eq_self_iff_edgeSet_eq_of_mem_edgeInducedSubgraphs hG hβ.edgeSet_nonempty hK.1]
      exact fun hEq ↦ (hK.2.1 (hEq.symm ▸ he₀)).2 rfl
    have hltK := hstrict K hK.1 hKne
    rw [betaDensity_def, betaDensity_self_of_isEdgePMF hβ] at hltK
    have h2 : (2 : ℝ) ≤ (V(K).ncard : ℝ) :=
      Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hK.1)
    have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < (V(K).ncard : ℝ) - 1)).mp hltK
    rwa [one_div_mul_eq_div] at hmul
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_ne hterm_lt
  rw [hsum_split, ← Finset.sum_div, lt_div_iff₀ hVG_pos, one_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hsum_lt
  have hV_cast : ((∑ K ∈ S, V(K).ncard : ℕ) : ℝ) ≤ (V(G).ncard : ℝ) := Nat.cast_le.mpr hV_sum_le
  have hS_card : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hS_ne.card_pos
  linarith

/-- Every finite connected loopless strictly `β`-dense multigraph is biconnected. -/
theorem IsStrictlyBetaDense.isBiconnected [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (h : IsStrictlyBetaDense G βw) : IsBiconnected G := by
  by_contra hnbi
  obtain ⟨hβ, hstrict⟩ := (isStrictlyBetaDense_iff G βw).mp h
  have hV : V(G).Nontrivial :=
    (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hβ.edgeSet_nonempty
  obtain ⟨H₁, hH₁S, H₂, hH₂S, hH₁ne, hH₂ne, hEunion, hEdisj, -, hVsum⟩ :=
    exists_articulation_decomp_of_not_isBiconnected hG hV hnbi
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hEH₁_fin : E(H₁).Finite := hEfin.subset
    (((isEdgeInducedSubgraph_def G H₁).mp
      (mem_edgeInducedSubgraphs_iff.mp hH₁S).1).1.edgeSet_mono)
  have hEH₂_fin : E(H₂).Finite := hEfin.subset
    (((isEdgeInducedSubgraph_def G H₂).mp
      (mem_edgeInducedSubgraphs_iff.mp hH₂S).1).1.edgeSet_mono)
  have hsum_E : (∑ᶠ e ∈ E(H₁), βw e) + (∑ᶠ e ∈ E(H₂), βw e) = 1 := by
    rw [← finsum_mem_union hEdisj hEH₁_fin hEH₂_fin, hEunion, (isEdgePMF_iff G βw).mp hβ |>.2]
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ.ncard_vertexSet_sub_one_pos hG
  have h2_1 : (2 : ℝ) ≤ (V(H₁).ncard : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH₁S)
  have h2_2 : (2 : ℝ) ≤ (V(H₂).ncard : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH₂S)
  have hlt₁ := hstrict H₁ hH₁S hH₁ne
  have hlt₂ := hstrict H₂ hH₂S hH₂ne
  rw [betaDensity_def, betaDensity_self_of_isEdgePMF hβ,
    div_lt_iff₀ (by linarith : (0 : ℝ) < (V(H₁).ncard : ℝ) - 1), one_div_mul_eq_div] at hlt₁
  rw [betaDensity_def, betaDensity_self_of_isEdgePMF hβ,
    div_lt_iff₀ (by linarith : (0 : ℝ) < (V(H₂).ncard : ℝ) - 1), one_div_mul_eq_div] at hlt₂
  have hadd_lt := add_lt_add hlt₁ hlt₂
  rw [hsum_E, ← add_div, lt_div_iff₀ hVG_pos, one_mul] at hadd_lt
  have hVsum_cast : (V(H₁).ncard : ℝ) + (V(H₂).ncard : ℝ) = (V(G).ncard : ℝ) + 1 := by
    exact_mod_cast hVsum
  linarith

end BetaDensity

end Papers.arxiv_2404_06363

end
