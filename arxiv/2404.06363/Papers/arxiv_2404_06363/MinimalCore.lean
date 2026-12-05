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

public import Papers.arxiv_2404_06363.Modulus

/-!
# Minimal Cores, Shrunk-Graph Deflation, and Strict-Denseness Dichotomy

This module formalizes minimal cores solving the strict denseness problem, optimal edge usage and
fair-tree restriction on minimal cores, shrunk-graph and coupled spanning-tree PMF optimality
(including the serial rule for Minimum Expected Overlap), the biconnected minimal-core deflation
dichotomy, and the relative-primality criterion for strict denseness on finite biconnected loopless
multigraphs (`Graph α β`) from `arXiv:2404.06363` (`main.tex`),
proved unconditionally under standard Lean axioms.

## Main declarations

* `IsMinimalCore`, `isMinimalCore_iff`, `IsMinimalCore.isBiconnected`,
  `IsMinimalCore.isHomogeneous`, `IsMinimalCore.induce_vertexSet_eq`,
  `mem_edgeInducedSubgraphs_trans`, `ncard_edgeSet_lt_of_mem_edgeInducedSubgraphs_ne`,
  `exists_isMinimalCore`, `exists_proper_isMinimalCore_of_not_isStrictlyDense`:
  minimal cores solving the strict denseness problem and their structural properties.
* `IsMinimalCore.edgeUsage_eq_inv_oneDensity_and_hasRestrictionProperty`,
  `IsMinimalCore.inter_mem_spanningTreeSets_of_mem_meoFairTrees`,
  `shrinkPMF`, `shrinkPMF_def`, `couplePMF`, `couplePMF_def`,
  `IsMinimalCore.isMEOOptimal_shrinkPMF`, `IsMinimalCore.isMEOOptimal_couplePMF`,
  `IsMinimalCore.meoInf_eq_add_shrinkSubgraph`,
  `IsMinimalCore.sdiff_mem_meoFairTrees_shrinkSubgraph`,
  `IsMinimalCore.union_mem_meoFairTrees`,
  `IsBiconnected.isStrictlyDense_or_exists_isMinimalCore`,
  `IsBiconnected.isStrictlyDense_of_isHomogeneous_of_coprime`:
  minimal-core deflation properties, serial rule, biconnected deflation dichotomy, and coprimality
  criterion for strict denseness.
* `exists_triangle_coprime_strictlyDense_witness`,
  `exists_doubledTriangle_minimalCore_deflation_witness`:
  intended-domain non-vacuity and sharpness witnesses on `K_3` and `K_3` with a doubled edge.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.06363`):

* Strict denseness and minimal cores (lines 311--312, 1179--1183, 1207): `IsMinimalCore`,
  `IsMinimalCore.isBiconnected`, `IsMinimalCore.isHomogeneous`,
  `IsMinimalCore.induce_vertexSet_eq`, `exists_isMinimalCore`,
  `exists_proper_isMinimalCore_of_not_isStrictlyDense`.
* `\label{thm:mincore}` and serial rule (lines 1184--1195, 1204--1214):
  `IsMinimalCore.edgeUsage_eq_inv_oneDensity_and_hasRestrictionProperty`,
  `IsMinimalCore.inter_mem_spanningTreeSets_of_mem_meoFairTrees`,
  `shrinkPMF`, `couplePMF`, `IsMinimalCore.isMEOOptimal_shrinkPMF`,
  `IsMinimalCore.isMEOOptimal_couplePMF`,
  `IsMinimalCore.sdiff_mem_meoFairTrees_shrinkSubgraph`,
  `IsMinimalCore.union_mem_meoFairTrees`,
  `IsMinimalCore.meoInf_eq_add_shrinkSubgraph`,
  `IsBiconnected.isStrictlyDense_or_exists_isMinimalCore`.
* `\label{cor:relprime}` (lines 1198--1203):
  `IsBiconnected.isStrictlyDense_of_isHomogeneous_of_coprime`.

## Formalization Notes

None.
-/

public section

open Graph Set
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Strict Denseness Problem and Minimal Cores -/

section MinimalCore
variable {α : Type u} {β : Type v} {G H K : Graph α β}

/-- `H` is a minimal core of `G` (solves the strict denseness problem for `G`): `H ∈ 𝒮(G)` maximizes
`oneDensity` over `edgeInducedSubgraphs G` and is itself strictly dense. -/
def IsMinimalCore (G H : Graph α β) : Prop :=
  H ∈ edgeInducedSubgraphs G ∧
    (∀ H' ∈ edgeInducedSubgraphs G, oneDensity H' ≤ oneDensity H) ∧ IsStrictlyDense H

@[simp, grind =] theorem isMinimalCore_iff (G H : Graph α β) :
    IsMinimalCore G H ↔ H ∈ edgeInducedSubgraphs G ∧
      (∀ H' ∈ edgeInducedSubgraphs G, oneDensity H' ≤ oneDensity H) ∧ IsStrictlyDense H := by rfl

private lemma mem_edgeInducedSubgraphs_props (hH : H ∈ edgeInducedSubgraphs G) :
    H ≤ G ∧ V(H) = H.activeVertexSet ∧ H.Connected ∧ E(H).Nonempty := by
  obtain ⟨h1, h2, h3⟩ := mem_edgeInducedSubgraphs_iff.mp hH
  obtain ⟨hle, hact⟩ := (isEdgeInducedSubgraph_def G H).mp h1
  exact ⟨hle, hact, h2, h3⟩

/-- Every minimal core of a finite loopless multigraph is biconnected. -/
theorem IsMinimalCore.isBiconnected [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hcore : IsMinimalCore G H) : IsBiconnected H := by
  obtain ⟨hHS, -, hsd⟩ := (isMinimalCore_iff G H).mp hcore
  obtain ⟨hHG, -, hHconn, -⟩ := mem_edgeInducedSubgraphs_props hHS
  let _ : Finite V(H) := ((Set.toFinite V(G)).subset hHG.vertexSet_mono).to_subtype
  let _ : Finite E(H) := ((Set.toFinite E(G)).subset hHG.edgeSet_mono).to_subtype
  let _ : H.Loopless := Loopless.anti hHG
  exact ((isStrictlyDense_iff H).mp hsd).isBiconnected hHconn

/-- Every minimal core of a finite loopless multigraph is homogeneous. -/
theorem IsMinimalCore.isHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hcore : IsMinimalCore G H) : IsHomogeneous H := by
  obtain ⟨hHS, -, hsd⟩ := (isMinimalCore_iff G H).mp hcore
  obtain ⟨hHG, -, hHconn, -⟩ := mem_edgeInducedSubgraphs_props hHS
  let _ : Finite V(H) := ((Set.toFinite V(G)).subset hHG.vertexSet_mono).to_subtype
  let _ : Finite E(H) := ((Set.toFinite E(G)).subset hHG.edgeSet_mono).to_subtype
  let _ : H.Loopless := Loopless.anti hHG
  exact (isDense_iff_isHomogeneous hHconn).mp hsd.isDense

/-- Every minimal core `H` of a finite loopless multigraph `G` is vertex-induced:
`G.induce V(H) = H`. -/
theorem IsMinimalCore.induce_vertexSet_eq [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hcore : IsMinimalCore G H) : G.induce V(H) = H := by
  obtain ⟨hHS, hmax, -⟩ := (isMinimalCore_iff G H).mp hcore
  obtain ⟨hHG, hVH_act, hHconn, hHE⟩ := mem_edgeInducedSubgraphs_props hHS
  let H' : Graph α β := G.induce V(H)
  have hH'G : H' ≤ G := G.induce_le hHG.vertexSet_mono
  have hEH_sub : E(H) ⊆ E(H') := fun e he ↦ by
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
    exact ((G.induce_isLink V(H) e x y).mpr ⟨hxy.mono hHG, hxy.left_mem, hxy.right_mem⟩).edge_mem
  have hHH' : H ≤ H' := (Compatible.of_le_le hHG hH'G).le_iff.mpr ⟨Subset.rfl, hEH_sub⟩
  have hH'conn : H'.Connected := connected_iff_forall_reachable.mpr
    ⟨hHconn.nonempty, fun a b ha hb ↦ (hHconn.reachable ha hb).mono hHH'⟩
  have hVH'_act : V(H') = H'.activeVertexSet := Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨e, y, hxy⟩ := mem_activeVertexSet_iff.mp (hVH_act ▸ hx)
      exact mem_activeVertexSet_iff.mpr ⟨e, y, hxy.mono hHH'⟩)
    H'.activeVertexSet_subset_vertexSet
  have hH'S : H' ∈ edgeInducedSubgraphs G :=
    mem_edgeInducedSubgraphs_iff.mpr ⟨(isEdgeInducedSubgraph_def G H').mpr ⟨hH'G, hVH'_act⟩,
      hH'conn, hHE.mono hEH_sub⟩
  have h2H : (2 : ℝ) ≤ (V(H).ncard : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hHS)
  have hVH_pos : (0 : ℝ) < (V(H).ncard : ℝ) - 1 := by linarith
  have hle_den := hmax H' hH'S
  rw [oneDensity_def, oneDensity_def, vertexSet_induce,
    div_le_div_iff_of_pos_right hVH_pos] at hle_den
  have hE_eq : E(H) = E(H') := Set.eq_of_subset_of_ncard_le hEH_sub (Nat.cast_le.mp hle_den)
    ((Set.toFinite E(G)).subset hH'G.edgeSet_mono)
  exact (Compatible.of_le_le hH'G hHG).ext rfl hE_eq.symm

/-- Transitivity of membership in `edgeInducedSubgraphs`: if `H ∈ 𝒮(G)` and `K ∈ 𝒮(H)`, then
`K ∈ 𝒮(G)`. -/
theorem mem_edgeInducedSubgraphs_trans (hH : H ∈ edgeInducedSubgraphs G)
    (hK : K ∈ edgeInducedSubgraphs H) : K ∈ edgeInducedSubgraphs G := by
  obtain ⟨hHG, -, -, -⟩ := mem_edgeInducedSubgraphs_props hH
  obtain ⟨hKH, hVK, hKconn, hKE⟩ := mem_edgeInducedSubgraphs_props hK
  exact mem_edgeInducedSubgraphs_iff.mpr
    ⟨(isEdgeInducedSubgraph_def G K).mpr ⟨hKH.trans hHG, hVK⟩, hKconn, hKE⟩

/-- Every proper subgraph `K ∈ edgeInducedSubgraphs H` (`K ≠ H`) inside a finite-edge connected
edge-nonempty multigraph `H` has strictly fewer edges than `H`. -/
theorem ncard_edgeSet_lt_of_mem_edgeInducedSubgraphs_ne [Finite E(H)] (hHconn : H.Connected)
    (hHE : E(H).Nonempty) (hK : K ∈ edgeInducedSubgraphs H) (hKH : K ≠ H) :
    E(K).ncard < E(H).ncard := by
  have hEK_sub : E(K) ⊆ E(H) := (mem_edgeInducedSubgraphs_props hK).1.edgeSet_mono
  have hEK_ne : E(K) ≠ E(H) :=
    mt (eq_self_iff_edgeSet_eq_of_mem_edgeInducedSubgraphs hHconn hHE hK).mpr hKH
  exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne hEK_sub hEK_ne) (Set.toFinite E(H))

/-- **Existence of minimal cores**: every finite-edge connected multigraph `G` with at least one
edge admits a minimal core `H₀`. -/
theorem exists_isMinimalCore [Finite E(G)] (hG : G.Connected) (hE : E(G).Nonempty) :
    ∃ H₀, IsMinimalCore G H₀ := by
  classical
  have hSfin := finite_edgeInducedSubgraphs (G := G)
  obtain ⟨θMax, hθMax⟩ := (hSfin.image oneDensity).isCompact.exists_isGreatest
    (Set.Nonempty.image oneDensity ⟨G, self_mem_edgeInducedSubgraphs hG hE⟩)
  let ℳ : Set (Graph α β) := {H ∈ edgeInducedSubgraphs G | oneDensity H = θMax}
  have hℳfin : ℳ.Finite := hSfin.subset fun _ hH ↦ hH.1
  obtain ⟨H₁, hH₁S, hH₁θ⟩ := hθMax.1
  obtain ⟨H₀, hH₀_mem, hH₀_min⟩ := Finset.exists_min_image hℳfin.toFinset (fun H ↦ E(H).ncard)
    ⟨H₁, hℳfin.mem_toFinset.mpr ⟨hH₁S, hH₁θ⟩⟩
  obtain ⟨hH₀S, hH₀θ⟩ := hℳfin.mem_toFinset.mp hH₀_mem
  obtain ⟨hH₀G, -, hH₀conn, hH₀E⟩ := mem_edgeInducedSubgraphs_props hH₀S
  let _ : Finite E(H₀) := ((Set.toFinite E(G)).subset hH₀G.edgeSet_mono).to_subtype
  refine ⟨H₀, (isMinimalCore_iff G H₀).mpr ⟨hH₀S, fun H' hH' ↦ hH₀θ ▸ hθMax.2 ⟨H', hH', rfl⟩, ?_⟩⟩
  refine (isStrictlyDense_iff_oneDensity_lt (G := H₀)).mpr ⟨hH₀E, fun K hK hKH₀ ↦ ?_⟩
  have hKS : K ∈ edgeInducedSubgraphs G := mem_edgeInducedSubgraphs_trans hH₀S hK
  refine lt_of_le_of_ne (hH₀θ ▸ hθMax.2 ⟨K, hKS, rfl⟩) fun hEq ↦ ?_
  have hle_card := hH₀_min K (hℳfin.mem_toFinset.mpr ⟨hKS, hEq.trans hH₀θ⟩)
  have hlt_card := ncard_edgeSet_lt_of_mem_edgeInducedSubgraphs_ne hH₀conn hH₀E hK hKH₀
  omega

/-- If a finite-edge connected edge-nonempty multigraph `G` is not strictly dense, then `G`
admits a proper minimal core `H₀ ≠ G`. -/
theorem exists_proper_isMinimalCore_of_not_isStrictlyDense [Finite E(G)] (hG : G.Connected)
    (hE : E(G).Nonempty) (hnsd : ¬ IsStrictlyDense G) :
    ∃ H₀, IsMinimalCore G H₀ ∧ H₀ ≠ G := by
  obtain ⟨H₀, hcore⟩ := exists_isMinimalCore hG hE
  exact ⟨H₀, hcore, fun hEq ↦ hnsd (hEq ▸ ((isMinimalCore_iff G H₀).mp hcore).2.2)⟩

end MinimalCore

/-! ### 2. Minimal-Core Deflation, Fair-Tree Coupling, and Coprimality Criterion -/

section Deflation
variable {α : Type u} {β : Type v} {G H₀ : Graph α β}

private lemma ite_eq_left {P : Prop} {γ : Sort*} {inst : Decidable P} {a b : γ} (h : P) :
    @ite γ P inst a b = a :=
  (@ite_eq_left_iff γ P inst a b).mpr fun hn ↦ (hn h).elim

private lemma ite_eq_right {P : Prop} {γ : Sort*} {inst : Decidable P} {a b : γ} (h : ¬ P) :
    @ite γ P inst a b = b :=
  (@ite_eq_right_iff γ P inst a b).mpr fun hp ↦ (h hp).elim

private lemma sum_edgeUsage_le_and_eq_iff_hasRestrictionProperty [Finite V(G)] [Finite E(G)]
    [G.Loopless] {μ : Set β → ℝ} (hμ : IsTreePMF G μ) {H : Graph α β}
    (hH : H ∈ edgeInducedSubgraphs G) :
    let hEHfin : E(H).Finite :=
      (Set.toFinite E(G)).subset (mem_edgeInducedSubgraphs_props hH).1.edgeSet_mono
    (∑ e ∈ hEHfin.toFinset, edgeUsage G μ e ≤ (V(H).ncard : ℝ) - 1) ∧
      ((∑ e ∈ hEHfin.toFinset, edgeUsage G μ e = (V(H).ncard : ℝ) - 1) ↔
        HasRestrictionProperty G H μ) := by
  intro hEHfin
  obtain ⟨hHG, -, -, hHE⟩ := mem_edgeInducedSubgraphs_props hH
  have hG : G.Connected := hμ.connected
  let βμ : β → ℝ := fun e ↦ edgeUsage G μ e / ((V(G).ncard : ℝ) - 1)
  have hβμ : IsEdgePMF G βμ := isEdgePMF_edgeUsage_div hG (hHE.mono hHG.edgeSet_mono) hμ
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβμ.ncard_vertexSet_sub_one_pos hG
  have h2H : (2 : ℝ) ≤ (V(H).ncard : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH)
  have hVH_pos : (0 : ℝ) < (V(H).ncard : ℝ) - 1 := by linarith
  have hθH : betaDensity G βμ H = (∑ e ∈ hEHfin.toFinset, edgeUsage G μ e) /
      ((V(G).ncard : ℝ) - 1) / ((V(H).ncard : ℝ) - 1) := by
    rw [betaDensity_def, finsum_mem_eq_finite_toFinset_sum _ hEHfin]
    dsimp only [βμ]; rw [← Finset.sum_div]
  have hθG : betaDensity G βμ G = 1 / ((V(G).ncard : ℝ) - 1) := betaDensity_self_of_isEdgePMF hβμ
  have hle := betaDensity_le_of_isTreePMF hG hβμ hμ (fun _ _ ↦ rfl) hH
  have heq_iff := betaDensity_eq_iff_hasRestrictionProperty hG hβμ hμ (fun _ _ ↦ rfl) hH
  rw [hθH, hθG, div_le_iff₀ hVH_pos, one_div_mul_eq_div, div_le_div_iff_of_pos_right hVG_pos] at hle
  rw [hθH, hθG, div_eq_iff hVH_pos.ne', one_div_mul_eq_div,
    div_eq_div_iff hVG_pos.ne' hVG_pos.ne', mul_left_inj' hVG_pos.ne'] at heq_iff
  exact ⟨hle, heq_iff⟩

/-- **Optimal edge usage and restriction property on a minimal core**: for any minimal core `H₀` of
a finite loopless multigraph `G` and any `MEO`-optimal PMF `μ` on `G`,
`edgeUsage G μ e = (oneDensity H₀)⁻¹` for every `e ∈ E(H₀)` and `HasRestrictionProperty G H₀ μ`. -/
theorem IsMinimalCore.edgeUsage_eq_inv_oneDensity_and_hasRestrictionProperty
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hcore : IsMinimalCore G H₀)
    {μ : Set β → ℝ} (hμ : IsMEOOptimal G μ) :
    (∀ e ∈ E(H₀), edgeUsage G μ e = (oneDensity H₀)⁻¹) ∧ HasRestrictionProperty G H₀ μ := by
  obtain ⟨hH₀S, hmax, -⟩ := (isMinimalCore_iff G H₀).mp hcore
  obtain ⟨hH₀G, -, -, hH₀E⟩ := mem_edgeInducedSubgraphs_props hH₀S
  obtain ⟨hμ_pmf, hge_len⟩ := (isMEOOptimal_iff_forall_treeLength_ge (G := G)).mp hμ
  obtain ⟨hμ_nn, -⟩ := (isTreePMF_iff G μ).mp hμ_pmf
  have hEfin : E(G).Finite := Set.toFinite E(G)
  set η : β → ℝ := edgeUsage G μ
  obtain ⟨m, hm_least⟩ :=
    (hEfin.image η).isCompact.exists_isLeast ((hH₀E.mono hH₀G.edgeSet_mono).image η)
  obtain ⟨e₀, he₀G, hηe₀⟩ := hm_least.1
  obtain ⟨K, hKS, -, hKF, hKclosed⟩ :=
    exists_mem_edgeInducedSubgraphs_of_mem (sep_subset E(G) fun e ↦ η e = m) ⟨he₀G, hηe₀⟩
  have hK_rest : HasRestrictionProperty G K μ :=
    (hasRestrictionProperty_iff G K μ).mpr fun γ hγ hne ↦ by
      have hlen_γ := hμ.treeLength_eq_of_pos hγ (lt_of_le_of_ne (hμ_nn γ hγ) (Ne.symm hne))
      have hle_inter := ncard_inter_edgeSet_le_of_mem_spanningTreeSets hγ hKS
      by_contra hne_card
      obtain ⟨ePos, ⟨hePos_K, hePos_nγ⟩, eNeg, ⟨heNeg_γ, heNeg_nF⟩, hγ'⟩ :=
        exists_spanningTree_swap_of_ncard_inter_lt hKS hKclosed hγ
          (lt_of_le_of_ne hle_inter hne_card)
      have hγ_sub : γ ⊆ E(G) := (mem_spanningTreeSets_iff.mp hγ).1
      have hγ'_sub : insert ePos (γ \ {eNeg}) ⊆ E(G) := (mem_spanningTreeSets_iff.mp hγ').1
      have hsdiff_fin : (γ \ {eNeg}).Finite := (hEfin.subset hγ_sub).subset sdiff_subset
      have hlen_swap : treeLength G η (insert ePos (γ \ {eNeg})) =
          treeLength G η γ + η ePos - η eNeg := by
        rw [treeLength_eq_finsum_mem (G := G) η hγ'_sub, treeLength_eq_finsum_mem (G := G) η hγ_sub,
          finsum_mem_insert _ (by simp [hePos_nγ]) hsdiff_fin]
        conv_rhs =>
          rw [show γ = insert eNeg (γ \ {eNeg}) by
            rw [insert_sdiff_singleton, insert_eq_of_mem heNeg_γ],
            finsum_mem_insert _ (by simp) hsdiff_fin]
        ring
      have hη_pos : η ePos = m := (hKF hePos_K).2
      have heNegG : eNeg ∈ E(G) := hγ_sub heNeg_γ
      have hη_neg_gt : m < η eNeg :=
        lt_of_le_of_ne (hm_least.2 ⟨eNeg, heNegG, rfl⟩) (fun hEq ↦ heNeg_nF ⟨heNegG, hEq.symm⟩)
      linarith [hge_len _ hγ']
  obtain ⟨hKG, -, -, hKE⟩ := mem_edgeInducedSubgraphs_props hKS
  have hEKfin : E(K).Finite := hEfin.subset hKG.edgeSet_mono
  have hEK_pos : (0 : ℝ) < (E(K).ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hEKfin).mpr hKE)
  have h2K : (2 : ℝ) ≤ (V(K).ncard : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hKS)
  have hVK_pos : (0 : ℝ) < (V(K).ncard : ℝ) - 1 := by linarith
  have hsumK := (sum_edgeUsage_le_and_eq_iff_hasRestrictionProperty hμ_pmf hKS).2.mpr hK_rest
  have hsumK_m : ∑ e ∈ hEKfin.toFinset, η e = (E(K).ncard : ℝ) * m := by
    rw [Finset.sum_congr rfl fun e he ↦ (hKF (hEKfin.mem_toFinset.mp he)).2,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card E(K) hEKfin]
  have hm_eq : m = (oneDensity K)⁻¹ := by
    rw [oneDensity_def, inv_div]
    exact (eq_div_iff hEK_pos.ne').mpr (by rw [mul_comm]; linarith)
  have hθK_pos : 0 < oneDensity K := by rw [oneDensity_def]; exact div_pos hEK_pos hVK_pos
  have hinv_le_m : (oneDensity H₀)⁻¹ ≤ m := hm_eq ▸ inv_anti₀ hθK_pos (hmax K hKS)
  have hEH₀fin : E(H₀).Finite := hEfin.subset hH₀G.edgeSet_mono
  have hEH₀_pos : (0 : ℝ) < (E(H₀).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hEH₀fin).mpr hH₀E)
  obtain ⟨hle_H₀, hiff_H₀⟩ := sum_edgeUsage_le_and_eq_iff_hasRestrictionProperty hμ_pmf hH₀S
  have hconst_sum : ∑ _e ∈ hEH₀fin.toFinset, (oneDensity H₀)⁻¹ = (V(H₀).ncard : ℝ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card E(H₀) hEH₀fin,
      oneDensity_def, inv_div, mul_div_cancel₀ _ hEH₀_pos.ne']
  have hlow_H₀ : (V(H₀).ncard : ℝ) - 1 ≤ ∑ e ∈ hEH₀fin.toFinset, η e := by
    rw [← hconst_sum]
    exact Finset.sum_le_sum fun e he ↦
      hinv_le_m.trans (hm_least.2 ⟨e, hH₀G.edgeSet_mono (hEH₀fin.mem_toFinset.mp he), rfl⟩)
  have heq_sum_H₀ : ∑ e ∈ hEH₀fin.toFinset, η e = (V(H₀).ncard : ℝ) - 1 :=
    le_antisymm hle_H₀ hlow_H₀
  refine ⟨fun e he ↦ ?_, hiff_H₀.mp heq_sum_H₀⟩
  have hdiff_zero : ∑ f ∈ hEH₀fin.toFinset, (η f - (oneDensity H₀)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, heq_sum_H₀, hconst_sum, sub_self]
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun f hf ↦ sub_nonneg.mpr
    (hinv_le_m.trans (hm_least.2 ⟨f, hH₀G.edgeSet_mono (hEH₀fin.mem_toFinset.mp hf), rfl⟩))).mp
    hdiff_zero e (hEH₀fin.mem_toFinset.mpr he))

/-- **Deflation property (a) — fair restriction property**: for any minimal core `H₀` of a finite
loopless multigraph `G` and any `MEO`-fair tree `γ ∈ meoFairTrees G`, `γ ∩ E(H₀)` is a spanning tree
of `H₀`. -/
theorem IsMinimalCore.inter_mem_spanningTreeSets_of_mem_meoFairTrees
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hcore : IsMinimalCore G H₀) :
    ∀ γ ∈ meoFairTrees G, γ ∩ E(H₀) ∈ H₀.spanningTreeSets := by
  intro γ hγ_fair
  obtain ⟨hγ, μ, hμ, hpos⟩ := (mem_meoFairTrees_iff G γ).mp hγ_fair
  have hrest := (hcore.edgeUsage_eq_inv_oneDensity_and_hasRestrictionProperty hμ).2
  exact (hasRestrictionProperty_iff_mem_spanningTreeSets
    ((isMinimalCore_iff G H₀).mp hcore).1 μ).mp hrest γ hγ hpos.ne'

/-- Shrunk-graph pushforward PMF `τ ↦ ∑_{γ ∈ Γ(G) : γ \ E(H) = τ} μ(γ)`. -/
noncomputable def shrinkPMF (G H : Graph α β) (μ : Set β → ℝ) (τ : Set β) : ℝ :=
  ∑ᶠ γ ∈ G.spanningTreeSets, @ite ℝ (γ \ E(H) = τ) (Classical.propDecidable _) (μ γ) 0

/-- Definitional expansion of `shrinkPMF`. -/
theorem shrinkPMF_def (G H : Graph α β) (μ : Set β → ℝ) (τ : Set β) :
    shrinkPMF G H μ τ =
      ∑ᶠ γ ∈ G.spanningTreeSets, @ite ℝ (γ \ E(H) = τ) (Classical.propDecidable _) (μ γ) 0 := by rfl

/-- Coupled spanning-tree product PMF placing mass `μ₁(γ ∩ E(H)) * μ₂(γ \ E(H))` on spanning trees
`γ ∈ Γ(G)` with `γ ∩ E(H) ∈ Γ(H)`, and `0` elsewhere. -/
noncomputable def couplePMF (G H : Graph α β) (μ₁ μ₂ : Set β → ℝ) (γ : Set β) : ℝ :=
  @ite ℝ (γ ∈ G.spanningTreeSets ∧ γ ∩ E(H) ∈ H.spanningTreeSets) (Classical.propDecidable _)
    (μ₁ (γ ∩ E(H)) * μ₂ (γ \ E(H))) 0

/-- Definitional expansion of `couplePMF`. -/
theorem couplePMF_def (G H : Graph α β) (μ₁ μ₂ : Set β → ℝ) (γ : Set β) :
    couplePMF G H μ₁ μ₂ γ =
      @ite ℝ (γ ∈ G.spanningTreeSets ∧ γ ∩ E(H) ∈ H.spanningTreeSets) (Classical.propDecidable _)
        (μ₁ (γ ∩ E(H)) * μ₂ (γ \ E(H))) 0 := by rfl

private lemma sum_spanningTreeSets_eq_sum_product [Finite E(G)] [G.Loopless] {H : Graph α β}
    (hHG : H ≤ G) (hHconn : H.Connected) (hind : G.induce V(H) = H) {f : Set β → ℝ}
    (hf : ∀ γ ∈ G.spanningTreeSets, γ ∩ E(H) ∉ H.spanningTreeSets → f γ = 0) :
    let _ : Finite E(H) := ((Set.toFinite E(G)).subset hHG.edgeSet_mono).to_subtype
    ∑ γ ∈ G.finite_spanningTreeSets.toFinset, f γ =
      ∑ γ₁ ∈ H.finite_spanningTreeSets.toFinset,
        ∑ γ₂ ∈ (shrinkSubgraph G H).finite_spanningTreeSets.toFinset, f (γ₁ ∪ γ₂) := by
  classical
  intro _
  have hΓG := G.finite_spanningTreeSets
  have hΓ₁ := H.finite_spanningTreeSets
  have hΓ₂ := (shrinkSubgraph G H).finite_spanningTreeSets
  let P : Set β → Prop := fun γ ↦ γ ∩ E(H) ∈ H.spanningTreeSets
  rw [← Finset.sum_filter_of_ne (p := P) (fun γ hγ hne ↦ by
    by_contra hbad; exact hne (hf γ (hΓG.mem_toFinset.mp hγ) hbad)), ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    (fun γ hγ ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hmem, hinter, -⟩ := union_mem_spanningTreeSets_of_shrinkSubgraph (G := G) hHG hHconn
      hind (hΓ₁.mem_toFinset.mp hp₁) (hΓ₂.mem_toFinset.mp hp₂)
    exact Finset.mem_filter.mpr
      ⟨hΓG.mem_toFinset.mpr hmem, by dsimp only [P]; rw [hinter]; exact hΓ₁.mem_toFinset.mp hp₁⟩
  · obtain ⟨hp₁a, hp₁b⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hp₂a, hp₂b⟩ := Finset.mem_product.mp hp₂
    obtain ⟨-, hi₁, hs₁⟩ := union_mem_spanningTreeSets_of_shrinkSubgraph (G := G) hHG hHconn hind
      (hΓ₁.mem_toFinset.mp hp₁a) (hΓ₂.mem_toFinset.mp hp₁b)
    obtain ⟨-, hi₂, hs₂⟩ := union_mem_spanningTreeSets_of_shrinkSubgraph (G := G) hHG hHconn hind
      (hΓ₁.mem_toFinset.mp hp₂a) (hΓ₂.mem_toFinset.mp hp₂b)
    exact Prod.ext (by rw [← hi₁, hEq, hi₂]) (by rw [← hs₁, hEq, hs₂])
  · obtain ⟨hγG, hγH⟩ := Finset.mem_filter.mp hγ
    have hsdiff : γ \ E(H) ∈ (shrinkSubgraph G H).spanningTreeSets :=
      ((mem_spanningTreeSets_and_inter_iff_shrinkSubgraph (G := G) hHG hHconn hind).mp
        ⟨hΓG.mem_toFinset.mp hγG, hγH⟩).2.2
    exact ⟨(γ ∩ E(H), γ \ E(H)),
      Finset.mem_product.mpr ⟨hΓ₁.mem_toFinset.mpr hγH, hΓ₂.mem_toFinset.mpr hsdiff⟩,
      inter_union_sdiff γ E(H)⟩

private lemma shrinkPMF_isTreePMF_and_expectedOverlap [Finite V(G)] [Finite E(G)] [G.Loopless]
    {H : Graph α β} (hHS : H ∈ edgeInducedSubgraphs G) (hind : G.induce V(H) = H)
    {μ : Set β → ℝ} (hμ : IsTreePMF G μ) (hrest : HasRestrictionProperty G H μ) :
    IsTreePMF (shrinkSubgraph G H) (shrinkPMF G H μ) ∧
      expectedOverlap G μ =
        (∑ᶠ e ∈ E(H), (edgeUsage G μ e) ^ 2) +
          expectedOverlap (shrinkSubgraph G H) (shrinkPMF G H μ) := by
  classical
  obtain ⟨hHG, -, hHconn, -⟩ := mem_edgeInducedSubgraphs_props hHS
  let _ : Finite E(H) := ((Set.toFinite E(G)).subset hHG.edgeSet_mono).to_subtype
  let Q := shrinkSubgraph G H
  have hΓG := G.finite_spanningTreeSets
  have hΓ₁ := H.finite_spanningTreeSets
  have hΓ₂ := Q.finite_spanningTreeSets
  obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp hμ
  have hrest_st := (hasRestrictionProperty_iff_mem_spanningTreeSets hHS μ).mp hrest
  have hzero_bad : ∀ γ ∈ G.spanningTreeSets, γ ∩ E(H) ∉ H.spanningTreeSets → μ γ = 0 :=
    fun γ hγ hnot ↦ by by_contra hne; exact hnot (hrest_st γ hγ hne)
  have hshrink_apply : ∀ τ ∈ hΓ₂.toFinset,
      shrinkPMF G H μ τ = ∑ γ₁ ∈ hΓ₁.toFinset, μ (γ₁ ∪ τ) := fun τ hτ ↦ by
    rw [shrinkPMF_def, finsum_mem_eq_finite_toFinset_sum _ hΓG,
      sum_spanningTreeSets_eq_sum_product (G := G) hHG hHconn hind fun γ hγ hnot ↦ by
        rw [hzero_bad γ hγ hnot]; split_ifs <;> rfl]
    refine Finset.sum_congr rfl fun γ₁ hγ₁ ↦ ?_
    rw [Finset.sum_eq_single τ (fun γ₂ hγ₂ hne ↦ ?_) (fun h ↦ (h hτ).elim)]
    · obtain ⟨-, -, hs⟩ := union_mem_spanningTreeSets_of_shrinkSubgraph (G := G) hHG hHconn hind
        (hΓ₁.mem_toFinset.mp hγ₁) (hΓ₂.mem_toFinset.mp hτ)
      exact ite_eq_left hs
    · obtain ⟨-, -, hs⟩ := union_mem_spanningTreeSets_of_shrinkSubgraph (G := G) hHG hHconn hind
        (hΓ₁.mem_toFinset.mp hγ₁) (hΓ₂.mem_toFinset.mp hγ₂)
      exact ite_eq_right (hs.symm ▸ hne)
  have hQ_pmf : IsTreePMF Q (shrinkPMF G H μ) := (isTreePMF_iff Q _).mpr
    ⟨fun τ _ ↦ by
      rw [shrinkPMF_def]
      exact finsum_nonneg fun γ ↦ finsum_nonneg fun hγ ↦ by
        split_ifs <;> [exact hμ_nn γ hγ; exact le_rfl],
     by
      rw [finsum_mem_eq_finite_toFinset_sum _ hΓ₂, Finset.sum_congr rfl hshrink_apply,
        Finset.sum_comm, ← sum_spanningTreeSets_eq_sum_product (G := G) hHG hHconn hind hzero_bad,
        ← finsum_mem_eq_finite_toFinset_sum _ hΓG, hμ_sum]⟩
  have hEQ : E(Q) = E(G) \ E(H) := edgeSet_shrinkSubgraph_of_induce_eq (G := G) hHG hind
  have heu_Q : ∀ e ∈ E(Q), edgeUsage Q (shrinkPMF G H μ) e = edgeUsage G μ e := fun e heQ ↦ by
    have he_nH : e ∉ E(H) := (hEQ ▸ heQ).2
    rw [edgeUsage_def Q, finsum_mem_eq_finite_toFinset_sum _ hΓ₂,
      Finset.sum_congr rfl fun τ hτ ↦ by rw [hshrink_apply τ hτ, Finset.mul_sum], Finset.sum_comm]
    have hmat : ∀ γ₁ ∈ hΓ₁.toFinset, ∀ τ ∈ hΓ₂.toFinset,
        edgeUsageMatrix Q τ e * μ (γ₁ ∪ τ) = edgeUsageMatrix G (γ₁ ∪ τ) e * μ (γ₁ ∪ τ) :=
      fun γ₁ hγ₁ τ _ ↦ by
        have he_nγ₁ : e ∉ γ₁ :=
          fun h ↦ he_nH ((mem_spanningTreeSets_iff.mp (hΓ₁.mem_toFinset.mp hγ₁)).1 h)
        by_cases heτ : e ∈ τ <;> simp [heτ, he_nγ₁]
    rw [Finset.sum_congr rfl fun γ₁ hγ₁ ↦ Finset.sum_congr rfl (hmat γ₁ hγ₁),
      ← sum_spanningTreeSets_eq_sum_product (G := G) hHG hHconn hind
        (f := fun γ ↦ edgeUsageMatrix G γ e * μ γ)
        (fun γ hγ hnot ↦ by rw [hzero_bad γ hγ hnot, mul_zero]),
      ← finsum_mem_eq_finite_toFinset_sum _ hΓG, ← edgeUsage_def G]
  have hEHfin : E(H).Finite := (Set.toFinite E(G)).subset hHG.edgeSet_mono
  have hdisj : Disjoint E(H) E(Q) := by rw [hEQ]; exact disjoint_sdiff_right
  have hunion : E(H) ∪ E(Q) = E(G) := by
    rw [hEQ]; ext e; by_cases he : e ∈ E(H) <;> [simp [he, hHG.edgeSet_mono he]; simp [he]]
  refine ⟨hQ_pmf, ?_⟩
  rw [expectedOverlap_eq_finsum_sq_edgeUsage (G := G) μ, ← hunion,
    finsum_mem_union hdisj hEHfin (Set.toFinite E(Q)),
    expectedOverlap_eq_finsum_sq_edgeUsage (G := Q)]
  congr 1; exact finsum_mem_congr rfl fun e heQ ↦ by rw [heu_Q e heQ]

private lemma couplePMF_isTreePMF_and_expectedOverlap [Finite E(G)] [G.Loopless]
    {H : Graph α β} (hHG : H ≤ G) (hHconn : H.Connected) (hind : G.induce V(H) = H)
    {μ₁ μ₂ : Set β → ℝ} (hμ₁ : IsTreePMF H μ₁) (hμ₂ : IsTreePMF (shrinkSubgraph G H) μ₂) :
    let _ : Finite E(H) := ((Set.toFinite E(G)).subset hHG.edgeSet_mono).to_subtype
    IsTreePMF G (couplePMF G H μ₁ μ₂) ∧
      expectedOverlap G (couplePMF G H μ₁ μ₂) =
        expectedOverlap H μ₁ + expectedOverlap (shrinkSubgraph G H) μ₂ := by
  classical
  intro _
  let Q := shrinkSubgraph G H
  have hΓG := G.finite_spanningTreeSets
  have hΓ₁ := H.finite_spanningTreeSets
  have hΓ₂ := Q.finite_spanningTreeSets
  obtain ⟨hnn₁, hsum₁⟩ := (isTreePMF_iff H μ₁).mp hμ₁
  obtain ⟨hnn₂, hsum₂⟩ := (isTreePMF_iff Q μ₂).mp hμ₂
  have hcouple_bad : ∀ γ ∈ G.spanningTreeSets, γ ∩ E(H) ∉ H.spanningTreeSets →
      couplePMF G H μ₁ μ₂ γ = 0 := fun γ _ hnot ↦ by
    rw [couplePMF_def, ite_eq_right (fun h ↦ hnot h.2)]
  have hcouple_union : ∀ γ₁ ∈ hΓ₁.toFinset, ∀ γ₂ ∈ hΓ₂.toFinset,
      couplePMF G H μ₁ μ₂ (γ₁ ∪ γ₂) = μ₁ γ₁ * μ₂ γ₂ := fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
    obtain ⟨hmem, hi, hs⟩ := union_mem_spanningTreeSets_of_shrinkSubgraph (G := G) hHG hHconn hind
      (hΓ₁.mem_toFinset.mp hγ₁) (hΓ₂.mem_toFinset.mp hγ₂)
    rw [couplePMF_def, ite_eq_left ⟨hmem, hi.symm ▸ hΓ₁.mem_toFinset.mp hγ₁⟩, hi, hs]
  have hcouple_pmf : IsTreePMF G (couplePMF G H μ₁ μ₂) := (isTreePMF_iff G _).mpr
    ⟨fun γ _ ↦ by
      rw [couplePMF_def]
      by_cases h : γ ∈ G.spanningTreeSets ∧ γ ∩ E(H) ∈ H.spanningTreeSets
      · rw [ite_eq_left h]
        have hsdiff :=
          ((mem_spanningTreeSets_and_inter_iff_shrinkSubgraph (G := G) hHG hHconn hind).mp h).2.2
        exact mul_nonneg (hnn₁ _ h.2) (hnn₂ _ hsdiff)
      · rw [ite_eq_right h],
     by
      rw [finsum_mem_eq_finite_toFinset_sum _ hΓG,
        sum_spanningTreeSets_eq_sum_product (G := G) hHG hHconn hind hcouple_bad,
        Finset.sum_congr rfl fun γ₁ hγ₁ ↦ Finset.sum_congr rfl (hcouple_union γ₁ hγ₁)]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
        ← finsum_mem_eq_finite_toFinset_sum _ hΓ₁, ← finsum_mem_eq_finite_toFinset_sum _ hΓ₂,
        hsum₁, hsum₂, mul_one]⟩
  have hEQ : E(Q) = E(G) \ E(H) := edgeSet_shrinkSubgraph_of_induce_eq (G := G) hHG hind
  have heu_H : ∀ e ∈ E(H), edgeUsage G (couplePMF G H μ₁ μ₂) e = edgeUsage H μ₁ e :=
    fun e heH ↦ by
      rw [edgeUsage_def G, finsum_mem_eq_finite_toFinset_sum _ hΓG,
        sum_spanningTreeSets_eq_sum_product (G := G) hHG hHconn hind
          (fun γ hγ hnot ↦ by rw [hcouple_bad γ hγ hnot, mul_zero])]
      have hinner : ∀ γ₁ ∈ hΓ₁.toFinset, ∀ γ₂ ∈ hΓ₂.toFinset,
          edgeUsageMatrix G (γ₁ ∪ γ₂) e * couplePMF G H μ₁ μ₂ (γ₁ ∪ γ₂) =
            (edgeUsageMatrix H γ₁ e * μ₁ γ₁) * μ₂ γ₂ := fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
        rw [hcouple_union γ₁ hγ₁ γ₂ hγ₂]
        have hγ₂_sub : γ₂ ⊆ E(G) \ E(H) :=
          hEQ ▸ (mem_spanningTreeSets_iff.mp (hΓ₂.mem_toFinset.mp hγ₂)).1
        have he_nγ₂ : e ∉ γ₂ := fun h ↦ (hγ₂_sub h).2 heH
        by_cases heγ₁ : e ∈ γ₁ <;> simp [heγ₁, he_nγ₂]
      rw [Finset.sum_congr rfl fun γ₁ hγ₁ ↦ Finset.sum_congr rfl (hinner γ₁ hγ₁)]
      simp_rw [← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hΓ₂, hsum₂, mul_one,
        ← finsum_mem_eq_finite_toFinset_sum _ hΓ₁, ← edgeUsage_def H]
  have heu_Q : ∀ e ∈ E(Q), edgeUsage G (couplePMF G H μ₁ μ₂) e = edgeUsage Q μ₂ e :=
    fun e heQ ↦ by
      have he_nH : e ∉ E(H) := (hEQ ▸ heQ).2
      rw [edgeUsage_def G, finsum_mem_eq_finite_toFinset_sum _ hΓG,
        sum_spanningTreeSets_eq_sum_product (G := G) hHG hHconn hind
          (fun γ hγ hnot ↦ by rw [hcouple_bad γ hγ hnot, mul_zero])]
      have hinner : ∀ γ₁ ∈ hΓ₁.toFinset, ∀ γ₂ ∈ hΓ₂.toFinset,
          edgeUsageMatrix G (γ₁ ∪ γ₂) e * couplePMF G H μ₁ μ₂ (γ₁ ∪ γ₂) =
            μ₁ γ₁ * (edgeUsageMatrix Q γ₂ e * μ₂ γ₂) := fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
        rw [hcouple_union γ₁ hγ₁ γ₂ hγ₂]
        have he_nγ₁ : e ∉ γ₁ :=
          fun h ↦ he_nH ((mem_spanningTreeSets_iff.mp (hΓ₁.mem_toFinset.mp hγ₁)).1 h)
        by_cases heγ₂ : e ∈ γ₂ <;> simp [heγ₂, he_nγ₁]
      rw [Finset.sum_congr rfl fun γ₁ hγ₁ ↦ Finset.sum_congr rfl (hinner γ₁ hγ₁)]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
        ← finsum_mem_eq_finite_toFinset_sum _ hΓ₁, hsum₁, one_mul,
        ← finsum_mem_eq_finite_toFinset_sum _ hΓ₂, ← edgeUsage_def Q]
  have hEHfin : E(H).Finite := (Set.toFinite E(G)).subset hHG.edgeSet_mono
  have hdisj : Disjoint E(H) E(Q) := by rw [hEQ]; exact disjoint_sdiff_right
  have hunion : E(H) ∪ E(Q) = E(G) := by
    rw [hEQ]; ext e; by_cases he : e ∈ E(H) <;> [simp [he, hHG.edgeSet_mono he]; simp [he]]
  refine ⟨hcouple_pmf, ?_⟩
  rw [expectedOverlap_eq_finsum_sq_edgeUsage (G := G), ← hunion,
    finsum_mem_union hdisj hEHfin (Set.toFinite E(Q)),
    expectedOverlap_eq_finsum_sq_edgeUsage (G := H),
    expectedOverlap_eq_finsum_sq_edgeUsage (G := Q)]
  congr 1
  · exact finsum_mem_congr rfl fun e heH ↦ by rw [heu_H e heH]
  · exact finsum_mem_congr rfl fun e heQ ↦ by rw [heu_Q e heQ]

private lemma IsMinimalCore.shrink_split_of_isMEOOptimal [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hcore : IsMinimalCore G H₀) {μ : Set β → ℝ} (hμ : IsMEOOptimal G μ) :
    IsTreePMF (shrinkSubgraph G H₀) (shrinkPMF G H₀ μ) ∧
      expectedOverlap G μ = (E(H₀).ncard : ℝ) * ((oneDensity H₀)⁻¹) ^ 2 +
        expectedOverlap (shrinkSubgraph G H₀) (shrinkPMF G H₀ μ) := by
  have hH₀S := ((isMinimalCore_iff G H₀).mp hcore).1
  have hEH₀fin : E(H₀).Finite :=
    (Set.toFinite E(G)).subset (mem_edgeInducedSubgraphs_props hH₀S).1.edgeSet_mono
  obtain ⟨heu_H₀, hrest⟩ := hcore.edgeUsage_eq_inv_oneDensity_and_hasRestrictionProperty hμ
  obtain ⟨hQ_pmf, hsplit⟩ := shrinkPMF_isTreePMF_and_expectedOverlap hH₀S
    hcore.induce_vertexSet_eq ((isMEOOptimal_iff G μ).mp hμ).1 hrest
  refine ⟨hQ_pmf, hsplit.trans ?_⟩
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum _ hEH₀fin,
    Finset.sum_congr rfl fun e he ↦ by rw [heu_H₀ e (hEH₀fin.mem_toFinset.mp he)],
    Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card E(H₀) hEH₀fin]

/-- **Shrunk-graph `MEO` optimality**: for any minimal core `H₀` of a finite loopless multigraph `G`
and any `MEO`-optimal PMF `μ` on `G`, the pushforward `shrinkPMF G H₀ μ` is `MEO`-optimal on
`shrinkSubgraph G H₀`. -/
theorem IsMinimalCore.isMEOOptimal_shrinkPMF [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hcore : IsMinimalCore G H₀) {μ : Set β → ℝ} (hμ : IsMEOOptimal G μ) :
    IsMEOOptimal (shrinkSubgraph G H₀) (shrinkPMF G H₀ μ) := by
  obtain ⟨hH₀G, -, hH₀conn, -⟩ :=
    mem_edgeInducedSubgraphs_props ((isMinimalCore_iff G H₀).mp hcore).1
  let _ : Finite V(H₀) := ((Set.toFinite V(G)).subset hH₀G.vertexSet_mono).to_subtype
  let _ : Finite E(H₀) := ((Set.toFinite E(G)).subset hH₀G.edgeSet_mono).to_subtype
  let _ : H₀.Loopless := Loopless.anti hH₀G
  obtain ⟨hQ_pmf, hsplit⟩ := hcore.shrink_split_of_isMEOOptimal hμ
  obtain ⟨μ₁, hμ₁⟩ := exists_isMEOOptimal hH₀conn
  have hμ₁_val := (hcore.isHomogeneous.edgeUsage_eq_inv_oneDensity_of_isMEOOptimal hH₀conn hμ₁).2
  refine (isMEOOptimal_iff _ _).mpr ⟨hQ_pmf, fun ν₂ hν₂ ↦ ?_⟩
  obtain ⟨hc_pmf, hc_val⟩ := couplePMF_isTreePMF_and_expectedOverlap hH₀G hH₀conn
    hcore.induce_vertexSet_eq ((isMEOOptimal_iff H₀ μ₁).mp hμ₁).1 hν₂
  linarith [((isMEOOptimal_iff G μ).mp hμ).2 _ hc_pmf]

/-- **Coupled-PMF `MEO` optimality**: for any minimal core `H₀` of a finite connected loopless
multigraph `G`, any `MEO`-optimal PMF `μ₁` on `H₀`, and any `MEO`-optimal PMF `μ₂` on
`shrinkSubgraph G H₀`, their coupled product `couplePMF G H₀ μ₁ μ₂` is `MEO`-optimal on `G`. -/
theorem IsMinimalCore.isMEOOptimal_couplePMF [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hcore : IsMinimalCore G H₀) {μ₁ μ₂ : Set β → ℝ}
    (hμ₁ : IsMEOOptimal H₀ μ₁) (hμ₂ : IsMEOOptimal (shrinkSubgraph G H₀) μ₂) :
    IsMEOOptimal G (couplePMF G H₀ μ₁ μ₂) := by
  obtain ⟨hH₀G, -, hH₀conn, -⟩ :=
    mem_edgeInducedSubgraphs_props ((isMinimalCore_iff G H₀).mp hcore).1
  let _ : Finite V(H₀) := ((Set.toFinite V(G)).subset hH₀G.vertexSet_mono).to_subtype
  let _ : Finite E(H₀) := ((Set.toFinite E(G)).subset hH₀G.edgeSet_mono).to_subtype
  let _ : H₀.Loopless := Loopless.anti hH₀G
  obtain ⟨hc_pmf, hc_val⟩ := couplePMF_isTreePMF_and_expectedOverlap hH₀G hH₀conn
    hcore.induce_vertexSet_eq ((isMEOOptimal_iff H₀ μ₁).mp hμ₁).1
    ((isMEOOptimal_iff _ μ₂).mp hμ₂).1
  have hμ₁_val := (hcore.isHomogeneous.edgeUsage_eq_inv_oneDensity_of_isMEOOptimal hH₀conn hμ₁).2
  obtain ⟨μStar, hμStar⟩ := exists_isMEOOptimal hG
  obtain ⟨hQ_pmf, hsplit⟩ := hcore.shrink_split_of_isMEOOptimal hμStar
  have hle₂ := ((isMEOOptimal_iff _ μ₂).mp hμ₂).2 _ hQ_pmf
  refine (isMEOOptimal_iff G _).mpr ⟨hc_pmf, fun ν hν ↦ ?_⟩
  linarith [((isMEOOptimal_iff G μStar).mp hμStar).2 ν hν]

/-- **Serial rule for `MEO`**: shrinking any minimal core `H₀` of a finite connected loopless
multigraph `G` splits `meoInf G` additively as `meoInf H₀ + meoInf (shrinkSubgraph G H₀)`. -/
theorem IsMinimalCore.meoInf_eq_add_shrinkSubgraph [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hcore : IsMinimalCore G H₀) :
    meoInf G = meoInf H₀ + meoInf (shrinkSubgraph G H₀) := by
  obtain ⟨hH₀G, -, hH₀conn, -⟩ :=
    mem_edgeInducedSubgraphs_props ((isMinimalCore_iff G H₀).mp hcore).1
  let _ : Finite E(H₀) := ((Set.toFinite E(G)).subset hH₀G.edgeSet_mono).to_subtype
  obtain ⟨μ₁, hμ₁⟩ := exists_isMEOOptimal hH₀conn
  obtain ⟨μ₂, hμ₂⟩ := exists_isMEOOptimal (connected_shrinkSubgraph (H := H₀) hG)
  have hc_opt := hcore.isMEOOptimal_couplePMF hG hμ₁ hμ₂
  obtain ⟨-, hc_val⟩ := couplePMF_isTreePMF_and_expectedOverlap hH₀G hH₀conn
    hcore.induce_vertexSet_eq ((isMEOOptimal_iff H₀ μ₁).mp hμ₁).1
    ((isMEOOptimal_iff _ μ₂).mp hμ₂).1
  rw [← ((isMEOOptimal_iff_eq_meoInf (G := G)).mp hc_opt).2,
    ← ((isMEOOptimal_iff_eq_meoInf (G := H₀)).mp hμ₁).2,
    ← ((isMEOOptimal_iff_eq_meoInf (G := shrinkSubgraph G H₀)).mp hμ₂).2, hc_val]

/-- **Deflation property (b) — shrunk-graph fair-tree projection**: for any minimal core `H₀` of a
finite loopless multigraph `G` and any `MEO`-fair tree `γ ∈ meoFairTrees G`, `γ \ E(H₀)` is an
`MEO`-fair tree of `shrinkSubgraph G H₀`. -/
theorem IsMinimalCore.sdiff_mem_meoFairTrees_shrinkSubgraph
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hcore : IsMinimalCore G H₀) :
    ∀ γ ∈ meoFairTrees G, γ \ E(H₀) ∈ meoFairTrees (shrinkSubgraph G H₀) := by
  intro γ hγ_fair
  have hΓG := G.finite_spanningTreeSets
  obtain ⟨hH₀G, -, hH₀conn, -⟩ :=
    mem_edgeInducedSubgraphs_props ((isMinimalCore_iff G H₀).mp hcore).1
  have hinter := hcore.inter_mem_spanningTreeSets_of_mem_meoFairTrees γ hγ_fair
  obtain ⟨hγ, μ, hμ, hpos⟩ := (mem_meoFairTrees_iff G γ).mp hγ_fair
  obtain ⟨hμ_nn, -⟩ := (isTreePMF_iff G μ).mp ((isMEOOptimal_iff G μ).mp hμ).1
  have hsdiff_st := ((mem_spanningTreeSets_and_inter_iff_shrinkSubgraph (G := G) hH₀G hH₀conn
    hcore.induce_vertexSet_eq).mp ⟨hγ, hinter⟩).2.2
  refine (mem_meoFairTrees_iff (shrinkSubgraph G H₀) (γ \ E(H₀))).mpr
    ⟨hsdiff_st, shrinkPMF G H₀ μ, hcore.isMEOOptimal_shrinkPMF hμ, ?_⟩
  rw [shrinkPMF_def, finsum_mem_eq_finite_toFinset_sum _ hΓG]
  let g : Set β → ℝ := fun γ' ↦
    @ite ℝ (γ' \ E(H₀) = γ \ E(H₀)) (Classical.propDecidable _) (μ γ') 0
  have hg_pos : 0 < g γ := by dsimp only [g]; rw [ite_eq_left rfl]; exact hpos
  exact lt_of_lt_of_le hg_pos (Finset.single_le_sum (f := g) (fun γ' hγ' ↦ by
    dsimp only [g]
    by_cases h : γ' \ E(H₀) = γ \ E(H₀)
    · rw [ite_eq_left h]; exact hμ_nn γ' (hΓG.mem_toFinset.mp hγ')
    · rw [ite_eq_right h]) (hΓG.mem_toFinset.mpr hγ))

/-- **Deflation property (c) — fair-tree coupling**: for any minimal core `H₀` of a finite connected
loopless multigraph `G`, coupling any `γ₁ ∈ meoFairTrees H₀` with any
`γ₂ ∈ meoFairTrees (shrinkSubgraph G H₀)` produces `γ₁ ∪ γ₂ ∈ meoFairTrees G`. -/
theorem IsMinimalCore.union_mem_meoFairTrees [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hcore : IsMinimalCore G H₀) :
    ∀ γ₁ ∈ meoFairTrees H₀, ∀ γ₂ ∈ meoFairTrees (shrinkSubgraph G H₀),
      γ₁ ∪ γ₂ ∈ meoFairTrees G := by
  intro γ₁ hγ₁_fair γ₂ hγ₂_fair
  obtain ⟨hH₀G, -, hH₀conn, -⟩ :=
    mem_edgeInducedSubgraphs_props ((isMinimalCore_iff G H₀).mp hcore).1
  obtain ⟨hγ₁, μ₁, hμ₁, hpos₁⟩ := (mem_meoFairTrees_iff H₀ γ₁).mp hγ₁_fair
  obtain ⟨hγ₂, μ₂, hμ₂, hpos₂⟩ := (mem_meoFairTrees_iff (shrinkSubgraph G H₀) γ₂).mp hγ₂_fair
  obtain ⟨hunion_st, hi, hs⟩ :=
    union_mem_spanningTreeSets_of_shrinkSubgraph (G := G) hH₀G hH₀conn hcore.induce_vertexSet_eq
      hγ₁ hγ₂
  refine (mem_meoFairTrees_iff G (γ₁ ∪ γ₂)).mpr
    ⟨hunion_st, couplePMF G H₀ μ₁ μ₂, hcore.isMEOOptimal_couplePMF hG hμ₁ hμ₂, ?_⟩
  rw [couplePMF_def, ite_eq_left ⟨hunion_st, hi.symm ▸ hγ₁⟩, hi, hs]
  exact mul_pos hpos₁ hpos₂

/-- **Minimal-core deflation dichotomy**: every finite biconnected loopless multigraph `G` is either
strictly dense or admits a proper minimal core `H₀ ≠ G` satisfying the fair restriction property,
shrunk-graph `MEO`-fair projection, and `MEO`-fair spanning-tree coupling. -/
theorem IsBiconnected.isStrictlyDense_or_exists_isMinimalCore
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : IsBiconnected G) :
    IsStrictlyDense G ∨
      ∃ H₀, IsMinimalCore G H₀ ∧ H₀ ≠ G ∧
        (∀ γ ∈ meoFairTrees G, γ ∩ E(H₀) ∈ H₀.spanningTreeSets) ∧
        (∀ γ ∈ meoFairTrees G, γ \ E(H₀) ∈ meoFairTrees (shrinkSubgraph G H₀)) ∧
        (∀ γ₁ ∈ meoFairTrees H₀, ∀ γ₂ ∈ meoFairTrees (shrinkSubgraph G H₀),
          γ₁ ∪ γ₂ ∈ meoFairTrees G) := by
  by_cases hsd : IsStrictlyDense G
  · exact Or.inl hsd
  · obtain ⟨H₀, hcore, hne⟩ :=
      exists_proper_isMinimalCore_of_not_isStrictlyDense hG.connected hG.edgeSet_nonempty hsd
    exact Or.inr ⟨H₀, hcore, hne, hcore.inter_mem_spanningTreeSets_of_mem_meoFairTrees,
      hcore.sdiff_mem_meoFairTrees_shrinkSubgraph, hcore.union_mem_meoFairTrees hG.connected⟩

/-- **Relative-primality criterion for strict denseness**: if a finite biconnected loopless
multigraph `G` is homogeneous and `|E(G)|` and `|V(G)| - 1` are coprime, then `G` is strictly
dense. -/
theorem IsBiconnected.isStrictlyDense_of_isHomogeneous_of_coprime
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : IsBiconnected G) (hhom : IsHomogeneous G)
    (hcop : Nat.Coprime E(G).ncard (V(G).ncard - 1)) : IsStrictlyDense G := by
  rcases hG.isStrictlyDense_or_exists_isMinimalCore with hsd | ⟨H₀, hcore, hne, -, -, -⟩
  · exact hsd
  · obtain ⟨hH₀S, hmax, -⟩ := (isMinimalCore_iff G H₀).mp hcore
    obtain ⟨hH₀G, -, -, hH₀E⟩ := mem_edgeInducedSubgraphs_props hH₀S
    have hdense : IsDense G := (isDense_iff_isHomogeneous hG.connected).mpr hhom
    have hθ_eq : oneDensity H₀ = oneDensity G := le_antisymm
      (((isDense_iff_oneDensity_le (G := G)).mp hdense).2 H₀ hH₀S)
      (hmax G (self_mem_edgeInducedSubgraphs hG.connected hG.edgeSet_nonempty))
    have h2G : 2 ≤ V(G).ncard :=
      two_le_ncard_vertexSet_of_edgeSet_nonempty hG.connected hG.edgeSet_nonempty
    have h2H : 2 ≤ V(H₀).ncard := two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH₀S
    have hvG_pos : (0 : ℝ) < ((V(G).ncard - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hvH_pos : (0 : ℝ) < ((V(H₀).ncard - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [oneDensity_def, oneDensity_def,
      show (V(H₀).ncard : ℝ) - 1 = ((V(H₀).ncard - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one],
      show (V(G).ncard : ℝ) - 1 = ((V(G).ncard - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one],
      div_eq_div_iff hvH_pos.ne' hvG_pos.ne'] at hθ_eq
    have hmul_eq : E(H₀).ncard * (V(G).ncard - 1) = E(G).ncard * (V(H₀).ncard - 1) := by
      exact_mod_cast hθ_eq
    have hdvd : E(G).ncard ∣ E(H₀).ncard :=
      hcop.dvd_of_dvd_mul_right ⟨V(H₀).ncard - 1, hmul_eq⟩
    have hEH₀_pos : 0 < E(H₀).ncard :=
      (Set.ncard_pos ((Set.toFinite E(G)).subset hH₀G.edgeSet_mono)).mpr hH₀E
    have hge : E(G).ncard ≤ E(H₀).ncard := Nat.le_of_dvd hEH₀_pos hdvd
    have hlt : E(H₀).ncard < E(G).ncard :=
      ncard_edgeSet_lt_of_mem_edgeInducedSubgraphs_ne hG.connected hG.edgeSet_nonempty hH₀S hne
    omega

end Deflation

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Intended-domain non-vacuity witness on the triangle graph `K_3`: it is a biconnected, loopless,
homogeneous multigraph with `|E| = 3` and `|V| - 1 = 2` (`Nat.Coprime 3 2`), so
`IsBiconnected.isStrictlyDense_of_isHomogeneous_of_coprime` applies and establishes
`IsStrictlyDense G` and `meoFairTrees G = fairTrees G (uniformEdgePMF G)`. -/
theorem exists_triangle_coprime_strictlyDense_witness :
    ∃ G : Graph (Fin 3) (Sym2 (Fin 3)),
      G.Loopless ∧ IsBiconnected G ∧ IsHomogeneous G ∧
        E(G).ncard = 3 ∧ V(G).ncard - 1 = 2 ∧ Nat.Coprime E(G).ncard (V(G).ncard - 1) ∧
        IsStrictlyDense G ∧ meoFairTrees G = fairTrees G (uniformEdgePMF G) := by
  let S : SimpleGraph (Fin 3) := ⊤
  let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph S
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    rw [← isLink_self_iff, ofSimpleGraph_isLink] at hx
    exact (S.mem_edgeSet.mp (hx.1 ▸ hx.2)).ne rfl⟩
  have hvc2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_ofSimpleGraph_iff]
    refine SimpleGraph.isVertexConnected_iff.mpr
      ⟨by simp only [Nat.cast_ofNat, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, ?_⟩
    intro _ _ ⟨u, _⟩ ⟨v, _⟩
    by_cases huv : u = v <;> [subst huv; skip]
    · exact .rfl
    · exact SimpleGraph.Adj.reachable (by simp [S, huv])
  have hbi : IsBiconnected G := isBiconnected_of_isVertexConnected hvc2
  have hVcard : V(G).ncard = 3 := by
    change (univ : Set (Fin 3)).ncard = 3
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEset : E(G) = (({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) : Set _) := by
    ext e; induction e using Sym2.ind with | _ a b => ?_
    fin_cases a <;> fin_cases b <;> simp [G, S]
  have hEcard : E(G).ncard = 3 := by rw [hEset, ncard_coe_finset]; decide
  have hcop : Nat.Coprime E(G).ncard (V(G).ncard - 1) := by rw [hEcard, hVcard]; decide
  have hd : IsDense G := by
    refine (isDense_iff_oneDensity_le (G := G)).mpr ⟨hbi.edgeSet_nonempty, fun H hH ↦ ?_⟩
    have hHG : H ≤ G := (mem_edgeInducedSubgraphs_props hH).1
    have h2H : 2 ≤ V(H).ncard := two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH
    have hVH_le : V(H).ncard ≤ 3 :=
      (Set.ncard_le_ncard hHG.vertexSet_mono (Set.toFinite _)).trans (le_of_eq hVcard)
    rcases (show V(H).ncard = 2 ∨ V(H).ncard = 3 by omega) with hV2 | hV3
    · obtain ⟨u, v, _, hVH_eq⟩ := Set.ncard_eq_two.mp hV2
      have hEH_sub : E(H) ⊆ {s(u, v)} := fun e he ↦ by
        obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
        have hxyG := hxy.mono hHG
        have hx : x = u ∨ x = v := by simpa [hVH_eq] using hxy.left_mem
        have hy : y = u ∨ y = v := by simpa [hVH_eq] using hxy.right_mem
        have hne : x ≠ y := hxyG.ne
        rw [ofSimpleGraph_isLink] at hxyG
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact mem_singleton_iff.mpr hxyG.1
        · exact mem_singleton_iff.mpr (hxyG.1.trans Sym2.eq_swap)
        · exact (hne rfl).elim
      have hEH_le : E(H).ncard ≤ 1 :=
        (Set.ncard_le_ncard hEH_sub (finite_singleton _)).trans (by rw [ncard_singleton])
      have hEH_cast : (E(H).ncard : ℝ) ≤ 1 := by exact_mod_cast hEH_le
      rw [oneDensity_def, oneDensity_def, hV2, hEcard, hVcard]; linarith
    · have hEH_le : E(H).ncard ≤ 3 :=
        (Set.ncard_le_ncard hHG.edgeSet_mono (Set.toFinite _)).trans (le_of_eq hEcard)
      have hEH_cast : (E(H).ncard : ℝ) ≤ 3 := by exact_mod_cast hEH_le
      rw [oneDensity_def, oneDensity_def, hV3, hEcard, hVcard]; linarith
  have hhom : IsHomogeneous G := (isDense_iff_isHomogeneous hbi.connected).mp hd
  have hsd : IsStrictlyDense G := hbi.isStrictlyDense_of_isHomogeneous_of_coprime hhom hcop
  exact ⟨G, hloop, hbi, hhom, hEcard, by omega, hcop, hsd,
    meoFairTrees_eq_fairTrees_of_isHomogeneous hbi.connected hhom⟩

private def doubledTriangleEnd : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(0, 1)
  | 2 => s(1, 2)
  | 3 => s(0, 2)

private def doubledTriangle : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := x ≠ y ∧ s(x, y) = doubledTriangleEnd e
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap.trans h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.2.trans h₂.2.symm)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ e⟩
    fin_cases e <;> [exact ⟨0, 1, by decide, rfl⟩; exact ⟨0, 1, by decide, rfl⟩;
      exact ⟨1, 2, by decide, rfl⟩; exact ⟨0, 2, by decide, rfl⟩]
  left_mem_of_isLink _ _ _ _ := mem_univ _

private lemma doubledTriangle_isLink_iff {e : Fin 4} {x y : Fin 3} :
    doubledTriangle.IsLink e x y ↔ x ≠ y ∧ s(x, y) = doubledTriangleEnd e := Iff.rfl

private lemma doubledTriangle_filter_card_le_two (u v : Fin 3) :
    (Finset.univ.filter (fun e : Fin 4 ↦ doubledTriangleEnd e = s(u, v))).card ≤ 2 := by
  fin_cases u <;> fin_cases v <;> decide

/-- Intended-domain non-vacuity witness on `K_3` with one doubled edge (`|V| = 3`, `|E| = 4`): it is
a biconnected, loopless, homogeneous multigraph that is **not** strictly dense (showing sharpness of
the coprimality hypothesis in `IsBiconnected.isStrictlyDense_of_isHomogeneous_of_coprime`), and its
2-edge digon `H₀` is a proper minimal core (`IsMinimalCore G H₀ ∧ H₀ ≠ G`) witnessing the deflation
branch of `IsBiconnected.isStrictlyDense_or_exists_isMinimalCore` with nonempty `meoFairTrees` on
`G`, `H₀`, and `shrinkSubgraph G H₀`. -/
theorem exists_doubledTriangle_minimalCore_deflation_witness :
    ∃ (G H₀ : Graph (Fin 3) (Fin 4)),
      G.Loopless ∧ IsBiconnected G ∧ IsHomogeneous G ∧ ¬ IsStrictlyDense G ∧
        IsMinimalCore G H₀ ∧ H₀ ≠ G ∧
        (meoFairTrees G).Nonempty ∧ (meoFairTrees H₀).Nonempty ∧
        (meoFairTrees (shrinkSubgraph G H₀)).Nonempty ∧
        (∀ γ ∈ meoFairTrees G, γ ∩ E(H₀) ∈ H₀.spanningTreeSets) ∧
        (∀ γ ∈ meoFairTrees G, γ \ E(H₀) ∈ meoFairTrees (shrinkSubgraph G H₀)) ∧
        (∀ γ₁ ∈ meoFairTrees H₀, ∀ γ₂ ∈ meoFairTrees (shrinkSubgraph G H₀),
          γ₁ ∪ γ₂ ∈ meoFairTrees G) := by
  let G : Graph (Fin 3) (Fin 4) := doubledTriangle
  have hloop : G.Loopless := ⟨fun e x hx ↦ ((isLink_self_iff.mpr hx).1 rfl).elim⟩
  have hlk0 : G.IsLink 0 0 1 := ⟨by decide, rfl⟩
  have hlk1 : G.IsLink 1 0 1 := ⟨by decide, rfl⟩
  have hlk2 : G.IsLink 2 1 2 := ⟨by decide, rfl⟩
  have hlk3 : G.IsLink 3 0 2 := ⟨by decide, rfl⟩
  have hconn : G.Connected := connected_iff_forall_reachable.mpr
    ⟨⟨1, mem_univ 1⟩, fun x y _ _ ↦ by
      have hr1 : ∀ z : Fin 3, G.Reachable z 1 := fun z ↦ by
        fin_cases z <;> [exact hlk0.reachable; exact Reachable.refl (mem_univ 1);
          exact hlk2.symm.reachable]
      exact (hr1 x).trans (hr1 y).symm⟩
  have hbi : IsBiconnected G := by
    rw [isBiconnected_def]
    refine ⟨hconn, ⟨0, mem_univ 0, 1, mem_univ 1, by decide⟩, fun ⟨v, _⟩ hcut ↦ ?_⟩
    obtain ⟨u, w, huv, hwv, -, hnr⟩ := isCutVertex_def.mp hcut
    apply hnr; clear hcut hnr
    by_cases huw : u = w
    · subst huw; exact Reachable.refl (by rw [vertexSet_deleteVerts]; exact ⟨mem_univ u, huv⟩)
    · fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all only [ne_eq, not_true_eq_false]
      · exact ((G.deleteVerts_isLink {0}).mpr ⟨hlk2, by decide, by decide⟩).reachable
      · exact ((G.deleteVerts_isLink {0}).mpr ⟨hlk2.symm, by decide, by decide⟩).reachable
      · exact ((G.deleteVerts_isLink {1}).mpr ⟨hlk3, by decide, by decide⟩).reachable
      · exact ((G.deleteVerts_isLink {1}).mpr ⟨hlk3.symm, by decide, by decide⟩).reachable
      · exact ((G.deleteVerts_isLink {2}).mpr ⟨hlk0, by decide, by decide⟩).reachable
      · exact ((G.deleteVerts_isLink {2}).mpr ⟨hlk0.symm, by decide, by decide⟩).reachable
  have hVcard : V(G).ncard = 3 := by
    change (univ : Set (Fin 3)).ncard = 3
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEcard : E(G).ncard = 4 := by
    change (univ : Set (Fin 4)).ncard = 4
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hθG : oneDensity G = 2 := by rw [oneDensity_def, hEcard, hVcard]; norm_num
  have hle_two : ∀ H ∈ edgeInducedSubgraphs G, oneDensity H ≤ 2 := fun H hH ↦ by
    have hHG : H ≤ G := (mem_edgeInducedSubgraphs_props hH).1
    have h2H : 2 ≤ V(H).ncard := two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH
    have hVH_le : V(H).ncard ≤ 3 :=
      (Set.ncard_le_ncard hHG.vertexSet_mono (Set.toFinite _)).trans (le_of_eq hVcard)
    rcases (show V(H).ncard = 2 ∨ V(H).ncard = 3 by omega) with hV2 | hV3
    · obtain ⟨u, v, _, hVH_eq⟩ := Set.ncard_eq_two.mp hV2
      let Suv : Finset (Fin 4) := Finset.univ.filter (fun e ↦ doubledTriangleEnd e = s(u, v))
      have hEH_sub : E(H) ⊆ (Suv : Set (Fin 4)) := fun e he ↦ by
        obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
        have hx : x = u ∨ x = v := by simpa [hVH_eq] using hxy.left_mem
        have hy : y = u ∨ y = v := by simpa [hVH_eq] using hxy.right_mem
        obtain ⟨hne, hend⟩ := doubledTriangle_isLink_iff.mp (hxy.mono hHG)
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ e, ?_⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact hend.symm
        · exact hend.symm.trans Sym2.eq_swap
        · exact (hne rfl).elim
      have hEH_le : E(H).ncard ≤ 2 :=
        (Set.ncard_le_ncard hEH_sub (Set.toFinite _)).trans
          (by rw [ncard_coe_finset]; exact doubledTriangle_filter_card_le_two u v)
      have hEH_cast : (E(H).ncard : ℝ) ≤ 2 := by exact_mod_cast hEH_le
      rw [oneDensity_def, hV2]; linarith
    · have hEH_le : E(H).ncard ≤ 4 :=
        (Set.ncard_le_ncard hHG.edgeSet_mono (Set.toFinite _)).trans (le_of_eq hEcard)
      have hEH_cast : (E(H).ncard : ℝ) ≤ 4 := by exact_mod_cast hEH_le
      rw [oneDensity_def, hV3]; linarith
  have hd : IsDense G := (isDense_iff_oneDensity_le (G := G)).mpr
    ⟨hbi.edgeSet_nonempty, fun H hH ↦ hθG ▸ hle_two H hH⟩
  have hhom : IsHomogeneous G := (isDense_iff_isHomogeneous hconn).mp hd
  let V₀ : Set (Fin 3) := {0, 1}
  let H₀ : Graph (Fin 3) (Fin 4) := G.induce V₀
  have hH₀G : H₀ ≤ G := G.induce_le (subset_univ _)
  have hlk0H : H₀.IsLink 0 0 1 := ⟨hlk0, by simp [V₀], by simp [V₀]⟩
  have hlk1H : H₀.IsLink 1 0 1 := ⟨hlk1, by simp [V₀], by simp [V₀]⟩
  have hH₀conn : H₀.Connected := connected_iff_forall_reachable.mpr
    ⟨⟨0, by simp [H₀, V₀]⟩, fun x y hx hy ↦ by
      have hr0 : ∀ z ∈ V₀, H₀.Reachable z 0 := fun z hz ↦ by
        rcases hz with rfl | rfl <;> [exact Reachable.refl (by simp [H₀, V₀]);
          exact hlk0H.symm.reachable]
      exact (hr0 x hx).trans (hr0 y hy).symm⟩
  have hVH₀_act : V(H₀) = H₀.activeVertexSet := Subset.antisymm
    (fun x hx ↦ by
      rcases hx with rfl | rfl <;> [exact mem_activeVertexSet_iff.mpr ⟨0, 1, hlk0H⟩;
        exact mem_activeVertexSet_iff.mpr ⟨0, 0, hlk0H.symm⟩])
    H₀.activeVertexSet_subset_vertexSet
  have hH₀E : E(H₀).Nonempty := ⟨0, hlk0H.edge_mem⟩
  have hH₀S : H₀ ∈ edgeInducedSubgraphs G := mem_edgeInducedSubgraphs_iff.mpr
    ⟨(isEdgeInducedSubgraph_def G H₀).mpr ⟨hH₀G, hVH₀_act⟩, hH₀conn, hH₀E⟩
  have hVH₀_card : V(H₀).ncard = 2 := Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)
  have hEH₀_set : E(H₀) = ({0, 1} : Set (Fin 4)) := by
    ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨x, y, hxy, hx, hy⟩ := he
      obtain ⟨hne, hend⟩ := doubledTriangle_isLink_iff.mp hxy
      have hs01 : doubledTriangleEnd e = s(0, 1) := by
        rcases (by simpa [V₀] using hx : x = 0 ∨ x = 1) with rfl | rfl <;>
          rcases (by simpa [V₀] using hy : y = 0 ∨ y = 1) with rfl | rfl
        · exact (hne rfl).elim
        · exact hend.symm
        · exact hend.symm.trans Sym2.eq_swap
        · exact (hne rfl).elim
      fin_cases e <;> simp_all [doubledTriangleEnd]
    · rcases he with rfl | rfl <;> [exact hlk0H.edge_mem; exact hlk1H.edge_mem]
  have hEH₀_card : E(H₀).ncard = 2 := by rw [hEH₀_set, Set.ncard_pair (by decide)]
  have hθH₀ : oneDensity H₀ = 2 := by rw [oneDensity_def, hEH₀_card, hVH₀_card]; norm_num
  have hH₀_ne : H₀ ≠ G := fun hEq ↦ by
    have h2mem : (2 : Fin 3) ∈ V(H₀) := (congrArg Graph.vertexSet hEq).symm ▸ mem_univ 2
    simp [H₀, V₀] at h2mem
  have hnsd_G : ¬ IsStrictlyDense G := fun hsd ↦ by
    linarith [((isStrictlyDense_iff_oneDensity_lt (G := G)).mp hsd).2 H₀ hH₀S hH₀_ne]
  let _ : Finite E(H₀) := ((Set.toFinite E(G)).subset hH₀G.edgeSet_mono).to_subtype
  have hsd_H₀ : IsStrictlyDense H₀ := (isStrictlyDense_iff_oneDensity_lt (G := H₀)).mpr
    ⟨hH₀E, fun K hK hKH₀ ↦ by
      have hKS : K ∈ edgeInducedSubgraphs G := mem_edgeInducedSubgraphs_trans hH₀S hK
      have hKH₀_le : K ≤ H₀ := (mem_edgeInducedSubgraphs_props hK).1
      have hVK_card : V(K).ncard = 2 := le_antisymm
        ((Set.ncard_le_ncard hKH₀_le.vertexSet_mono (Set.toFinite _)).trans (le_of_eq hVH₀_card))
        (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hKS)
      have hEK_lt : E(K).ncard < 2 :=
        (ncard_edgeSet_lt_of_mem_edgeInducedSubgraphs_ne hH₀conn hH₀E hK hKH₀).trans_eq hEH₀_card
      have hEK_le : (E(K).ncard : ℝ) ≤ 1 := by exact_mod_cast (show E(K).ncard ≤ 1 by omega)
      rw [oneDensity_def, hVK_card, hθH₀]; linarith⟩
  have hcore : IsMinimalCore G H₀ := (isMinimalCore_iff G H₀).mpr
    ⟨hH₀S, fun H' hH' ↦ hθH₀ ▸ hle_two H' hH', hsd_H₀⟩
  exact ⟨G, H₀, hloop, hbi, hhom, hnsd_G, hcore, hH₀_ne,
    meoFairTrees_nonempty hconn, meoFairTrees_nonempty hH₀conn,
    meoFairTrees_nonempty (connected_shrinkSubgraph (H := H₀) hconn),
    hcore.inter_mem_spanningTreeSets_of_mem_meoFairTrees,
    hcore.sdiff_mem_meoFairTrees_shrinkSubgraph,
    hcore.union_mem_meoFairTrees hconn⟩

end NonVacuity

end Papers.arxiv_2404_06363

end
