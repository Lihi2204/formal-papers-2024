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

public import Papers.arxiv_2404_06363.BlockProduct
public import Papers.arxiv_2404_06363.Entropy
public import Papers.arxiv_2404_06363.KLProjection

/-!
# Minimizer Barriers and Homogeneity--Density Characterizations

This module establishes the barriers to minimizer existence, the main `(strict) β`-homogeneity
characterizations, uniqueness of minimizers on biconnected multigraphs, and the `(strict)
β`-density and block-density characterizations of the parameterized minimum Laplacian determinant
problem on finite connected loopless multigraphs (`Graph α β`) from `arXiv:2404.06363`
(`main.tex`). All results in this module are proved under standard
Lean axioms:

1. **Barriers to minimizer existence, main homogeneity theorem, and biconnected uniqueness**:
   proper subgraph `μ*`-restriction when no minimizer exists on a biconnected graph, strict
   inclusion `Γ_β ≠ Γ` of `β`-fair trees (`μ*(γ) = 0` for some `γ ∈ Γ`) on any `β`-homogeneous
   graph without a minimizer, equivalence of positive infimum with `β`-homogeneity and of
   minimizer existence with strict `β`-homogeneity, and uniqueness of minimizing edge weights on
   `E(G)` when `G` is biconnected.
2. **Cone restriction, strict `β`-density vs. strict `β`-homogeneity, and block-density theorem**:
   subgraph `β`-density inequality and `u`-restriction equality case for nonzero `u ∈ 𝒰_β`,
   equivalence of strict `β`-density with strict `β`-homogeneity plus biconnectivity, and
   characterization of positive infimum and minimizer existence via `β`-density and strict
   `β_B`-density of every block subgraph `G_B`.

## Main declarations

- `exists_proper_hasRestrictionProperty_maxEntropyTreePMF_of_not_exists_isMinDetMinimizer`
  (in `IsBiconnected`),
  `fairTrees_ne_spanningTreeSets_of_not_exists_isMinDetMinimizer`,
  `exists_maxEntropyTreePMF_eq_zero_of_not_exists_isMinDetMinimizer`:
  proper `μ*`-restriction barrier and `Γ_β ≠ Γ` when no minimizer exists.
- `IsStrictlyBetaHomogeneous.isPosEdgePMF`,
  `minDetInf_pos_iff_isBetaHomogeneous`,
  `exists_pos_lowerBound_minDetFeasible_iff_isBetaHomogeneous`,
  `exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF`,
  `exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous`,
  `minDet_bounded_and_minimizer_iff_homogeneity`,
  `minDetInf_uniformEdgePMF_pos_iff_isHomogeneous`,
  `exists_isMinDetMinimizer_uniformEdgePMF_iff_isStrictlyHomogeneous`,
  `minDet_uniformEdgePMF_bounded_and_minimizer_iff_homogeneity`,
  `IsBiconnected.eqOn_of_isMinDetMinimizer`:
  main `(strict) β`-homogeneity characterizations and uniqueness on biconnected multigraphs.
- `betaDensity_le_and_eq_iff_of_mem_usageCone`,
  `isStrictlyBetaDense_iff_isStrictlyBetaHomogeneous_and_isBiconnected`,
  `isStrictlyDense_iff_isStrictlyHomogeneous_and_isBiconnected`,
  `minDetInf_pos_iff_isBetaDense`,
  `exists_isMinDetMinimizer_iff_isBetaDense_and_forall_blocks_isStrictlyBetaDense`,
  `minDet_bounded_and_minimizer_iff_density`,
  `isStrictlyBetaDense_blockSubgraph_iff_betaDensity_lt`,
  `minDetInf_uniformEdgePMF_pos_iff_isDense`,
  `exists_isMinDetMinimizer_uniformEdgePMF_iff_isDense_and_forall_blocks_isStrictlyDense`,
  `minDet_uniformEdgePMF_bounded_and_minimizer_iff_density`:
  cone restriction and `(strict) β`-density characterizations.

## Source correspondence

`main.tex` (`arXiv:2404.06363`):
- `\label{sec:barriers}`, `\label{lem:defective-mu}` (887--928, 957--958, 1089--1091):
  `exists_proper_hasRestrictionProperty_maxEntropyTreePMF_of_not_exists_isMinDetMinimizer`
  (in `IsBiconnected`),
  `fairTrees_ne_spanningTreeSets_of_not_exists_isMinDetMinimizer`,
  `exists_maxEntropyTreePMF_eq_zero_of_not_exists_isMinDetMinimizer`.
- `\label{thm:main}` and biconnected minimizer uniqueness (308, 414, 547--550, 962--966):
  `IsStrictlyBetaHomogeneous.isPosEdgePMF`,
  `minDetInf_pos_iff_isBetaHomogeneous`,
  `exists_pos_lowerBound_minDetFeasible_iff_isBetaHomogeneous`,
  `exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF`,
  `exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous`,
  `minDet_bounded_and_minimizer_iff_homogeneity`,
  `minDetInf_uniformEdgePMF_pos_iff_isHomogeneous`,
  `exists_isMinDetMinimizer_uniformEdgePMF_iff_isStrictlyHomogeneous`,
  `minDet_uniformEdgePMF_bounded_and_minimizer_iff_homogeneity`,
  `IsBiconnected.eqOn_of_isMinDetMinimizer`.
- `\label{lem:homog-density}`, `\label{thm:main-dense}`
  (586--593, 1043--1108): `betaDensity_le_and_eq_iff_of_mem_usageCone`,
  `isStrictlyBetaDense_iff_isStrictlyBetaHomogeneous_and_isBiconnected`,
  `isStrictlyDense_iff_isStrictlyHomogeneous_and_isBiconnected`,
  `minDetInf_pos_iff_isBetaDense`,
  `exists_isMinDetMinimizer_iff_isBetaDense_and_forall_blocks_isStrictlyBetaDense`,
  `minDet_bounded_and_minimizer_iff_density`,
  `isStrictlyBetaDense_blockSubgraph_iff_betaDensity_lt`,
  `minDetInf_uniformEdgePMF_pos_iff_isDense`,
  `exists_isMinDetMinimizer_uniformEdgePMF_iff_isDense_and_forall_blocks_isStrictlyDense`,
  `minDet_uniformEdgePMF_bounded_and_minimizer_iff_density`.

## Formalization Notes

None.
-/

public section

open Filter Graph Set Topology
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Barriers to Minimizer Existence, Main Homogeneity Theorem, and Uniqueness -/

section BarriersAndMain
variable {α : Type u} {β : Type v} {G : Graph α β}

namespace IsBiconnected

/-- **Proper subgraph `μ*`-restriction barrier on biconnected multigraphs.** If a finite
biconnected loopless multigraph `G` with a strictly positive edge PMF `βw` is `βw`-homogeneous
and the parameterized minimum determinant problem has no minimizer, then some proper subgraph
`H ∈ edgeInducedSubgraphs G` (`H ≠ G`) has the `maxEntropyTreePMF G βw`-restriction property. -/
theorem exists_proper_hasRestrictionProperty_maxEntropyTreePMF_of_not_exists_isMinDetMinimizer
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : IsBiconnected G) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hhom : IsBetaHomogeneous G βw)
    (hno : ¬ ∃ σ, IsMinDetMinimizer G βw σ) :
    ∃ H ∈ edgeInducedSubgraphs G,
      H ≠ G ∧ HasRestrictionProperty G H (maxEntropyTreePMF G βw) := by
  obtain ⟨σseq, hseq⟩ := exists_isMinDetMinSeq G βw
  obtain ⟨φ, E₀, M, hφ, hE₀_sub, hE₀_ne, hE₀_proper, hM_pos, hE₀_zero, hM_le⟩ :=
    exists_minSeq_degeneration_of_not_exists_minimizer hG.connected hβ hseq hno
  obtain ⟨e₀, he₀⟩ := hE₀_proper
  obtain ⟨H, hHS, -, hHF, hclosed⟩ :=
    exists_mem_edgeInducedSubgraphs_of_mem (sdiff_subset : E(G) \ E₀ ⊆ E(G)) he₀
  have hHne : H ≠ G := by
    rw [ne_eq, eq_self_iff_edgeSet_eq_of_mem_edgeInducedSubgraphs hG.connected
      hG.edgeSet_nonempty hHS]
    intro hEq
    obtain ⟨e₁, he₁⟩ := hE₀_ne
    exact (hHF (hEq.symm ▸ hE₀_sub he₁)).2 he₁
  refine ⟨H, hHS, hHne, (hasRestrictionProperty_iff G H _).mpr fun γ hγ hμ_ne ↦ ?_⟩
  have hle_inter := ncard_inter_edgeSet_le_of_mem_spanningTreeSets hγ hHS
  by_contra hne_card
  obtain ⟨ePos, ⟨hePos_H, hePos_nγ⟩, eNeg, ⟨heNeg_γ, heNeg_nF⟩, hγ'⟩ :=
    exists_spanningTree_swap_of_ncard_inter_lt hHS hclosed hγ (lt_of_le_of_ne hle_inter hne_card)
  have hePos_F : ePos ∈ E(G) \ E₀ := hHF hePos_H
  have heNeg_G : eNeg ∈ E(G) := (mem_spanningTreeSets_iff.mp hγ).1 heNeg_γ
  have heNeg_E₀ : eNeg ∈ E₀ := by
    by_contra hn; exact heNeg_nF ⟨heNeg_G, hn⟩
  have hseq_feas := (isMinDetMinSeq_iff G βw σseq).mp hseq |>.1
  have hσ_pos : ∀ k, IsPosEdgeWeights G (σseq (φ k)) :=
    fun k ↦ ((mem_minDetFeasible_iff G βw _).mp (hseq_feas (φ k))).1
  have hwust_nn : ∀ k, 0 ≤ wustPMF G (σseq (φ k)) γ := fun k ↦
    ((isTreePMF_iff G _).mp (isPosTreePMF_wustPMF hG.connected (hσ_pos k)).isTreePMF).1 γ hγ
  have hwust_le : ∀ k, wustPMF G (σseq (φ k)) γ ≤ σseq (φ k) eNeg / M := fun k ↦
    (wustPMF_swap_eq_and_le hG.connected (hσ_pos k) hγ hγ' heNeg_γ hePos_nγ rfl).2.trans
      (div_le_div_of_nonneg_left ((hσ_pos k).nonneg heNeg_G) hM_pos (hM_le k ePos hePos_F))
  have htend_zero : Tendsto (fun k ↦ wustPMF G (σseq (φ k)) γ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using (hE₀_zero eNeg heNeg_E₀).div_const M) hwust_nn hwust_le
  have htend_mu : Tendsto (fun k ↦ wustPMF G (σseq (φ k)) γ) atTop
      (𝓝 (maxEntropyTreePMF G βw γ)) :=
    (tendsto_pi_nhds.mp (hseq.tendsto_wustPMF hG.connected hβ hhom) γ).comp hφ.tendsto_atTop
  exact hμ_ne (tendsto_nhds_unique htend_mu htend_zero)

end IsBiconnected

private lemma pushforward_mem_usageCone_blockSubgraph [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hhom : IsBetaHomogeneous G βw) {B : Set V(G)}
    (hB : B ∈ blocks G) {u : Set β → ℝ} (hu : u ∈ usageCone G βw) :
    (fun τ ↦ ∑ᶠ γ ∈ G.spanningTreeSets, if γ ∩ E(blockSubgraph G B) = τ then u γ else 0) ∈
      usageCone (blockSubgraph G B) (blockEdgePMF G βw B) := by
  classical
  have hβ := ((isBetaHomogeneous_iff G βw).mp hhom).1
  have hV : V(G).Nontrivial :=
    (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hβ.edgeSet_nonempty
  have hVG_pos := hβ.ncard_vertexSet_sub_one_pos hG
  have h2B : (2 : ℝ) ≤ (V(blockSubgraph G B).ncard : ℝ) := Nat.ofNat_le_cast.mpr
    (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs
      (blockSubgraph_mem_edgeInducedSubgraphs hG hV hB))
  have hVB_pos : (0 : ℝ) < (V(blockSubgraph G B).ncard : ℝ) - 1 := by linarith
  obtain ⟨hu_nn, hu_eq⟩ := (mem_usageCone_iff G βw u).mp hu
  have hΓfin := G.finite_spanningTreeSets
  have hΓBfin := (blockSubgraph G B).finite_spanningTreeSets
  let uB : Set β → ℝ :=
    fun τ ↦ ∑ᶠ γ ∈ G.spanningTreeSets, if γ ∩ E(blockSubgraph G B) = τ then u γ else 0
  have huB_nn : ∀ τ ∈ (blockSubgraph G B).spanningTreeSets, 0 ≤ uB τ :=
    fun _ _ ↦ finsum_nonneg fun γ ↦ finsum_nonneg fun hγ ↦ by
      split_ifs
      · exact hu_nn γ hγ
      · exact le_rfl
  have hsum_eq : ∑ᶠ τ ∈ (blockSubgraph G B).spanningTreeSets, uB τ =
      ∑ᶠ γ ∈ G.spanningTreeSets, u γ := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓBfin, Finset.sum_congr rfl fun τ _ ↦
      finsum_mem_eq_finite_toFinset_sum _ hΓfin, Finset.sum_comm,
      finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hTB := hΓBfin.mem_toFinset.mpr
      (((mem_spanningTreeSets_iff_forall_blocks hG).mp (hΓfin.mem_toFinset.mp hγ)).2 B hB)
    simp only [Finset.sum_ite_eq, hTB, ↓reduceIte]
  refine (mem_usageCone_iff (blockSubgraph G B) _ uB).mpr ⟨huB_nn, fun e he ↦ ?_⟩
  have husage_eq : edgeUsage (blockSubgraph G B) uB e = edgeUsage G u e := by
    rw [edgeUsage_def, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓBfin,
      finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    have hexp : (∑ τ ∈ hΓBfin.toFinset, edgeUsageMatrix (blockSubgraph G B) τ e * uB τ) =
        ∑ τ ∈ hΓBfin.toFinset, ∑ γ ∈ hΓfin.toFinset,
          edgeUsageMatrix (blockSubgraph G B) τ e *
            (if γ ∩ E(blockSubgraph G B) = τ then u γ else 0) :=
      Finset.sum_congr rfl fun τ _ ↦ by
        dsimp only [uB]
        rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin, Finset.mul_sum]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hTB := hΓBfin.mem_toFinset.mpr
      (((mem_spanningTreeSets_iff_forall_blocks hG).mp (hΓfin.mem_toFinset.mp hγ)).2 B hB)
    have hite : ∀ x ∈ hΓBfin.toFinset,
        edgeUsageMatrix (blockSubgraph G B) x e *
          (if γ ∩ E(blockSubgraph G B) = x then u γ else 0) =
          if γ ∩ E(blockSubgraph G B) = x then
            edgeUsageMatrix (blockSubgraph G B) (γ ∩ E(blockSubgraph G B)) e * u γ else 0 :=
      fun x _ ↦ by split_ifs with h <;> [subst h; skip] <;> simp
    rw [Finset.sum_congr rfl hite]
    simp only [Finset.sum_ite_eq, hTB, ↓reduceIte]
    congr 1
    by_cases heγ : e ∈ γ
    · have heγB : e ∈ γ ∩ E(blockSubgraph G B) := ⟨heγ, he⟩
      rw [edgeUsageMatrix_of_mem (blockSubgraph G B) heγB, edgeUsageMatrix_of_mem G heγ]
    · have heγB : e ∉ γ ∩ E(blockSubgraph G B) := fun h ↦ heγ h.1
      rw [edgeUsageMatrix_of_notMem (blockSubgraph G B) heγB, edgeUsageMatrix_of_notMem G heγ]
  have hscale : ((V(blockSubgraph G B).ncard : ℝ) - 1) * blockEdgePMF G βw B e =
      ((V(G).ncard : ℝ) - 1) * βw e := by
    rw [blockEdgePMF_apply, finsum_blockSubgraph_eq_of_isBetaHomogeneous hG hhom hB]
    field_simp [hVG_pos.ne', hVB_pos.ne']
  rw [husage_eq, hu_eq e ((blockSubgraph_le G B).edgeSet_mono he), hsum_eq]
  calc ((V(G).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * βw e
      = (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * (((V(G).ncard : ℝ) - 1) * βw e) := by ring
    _ = (∑ᶠ γ ∈ G.spanningTreeSets, u γ) *
          (((V(blockSubgraph G B).ncard : ℝ) - 1) * blockEdgePMF G βw B e) := by rw [← hscale]
    _ = ((V(blockSubgraph G B).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, u γ) *
          blockEdgePMF G βw B e := by ring

/-- **Defective `β`-fair tree support when no minimizer exists.** On a finite connected loopless
`βw`-homogeneous multigraph `G` with a strictly positive edge PMF `βw`, if the parameterized
minimum determinant problem has no minimizer, then `fairTrees G βw ≠ G.spanningTreeSets`. -/
theorem fairTrees_ne_spanningTreeSets_of_not_exists_isMinDetMinimizer
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hhom : IsBetaHomogeneous G βw)
    (hno : ¬ ∃ σ, IsMinDetMinimizer G βw σ) :
    fairTrees G βw ≠ G.spanningTreeSets := by
  classical
  have hnot_all : ¬ ∀ B ∈ blocks G,
      ∃ σB, IsMinDetMinimizer (blockSubgraph G B) (blockEdgePMF G βw B) σB :=
    mt (exists_isMinDetMinimizer_iff_forall_blocks hG hhom).mpr hno
  push Not at hnot_all
  obtain ⟨B, hB, hnoB⟩ := hnot_all
  let GB := blockSubgraph G B
  let βB := blockEdgePMF G βw B
  have hV : V(G).Nontrivial :=
    (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hβ.isEdgePMF.edgeSet_nonempty
  have hbiB : IsBiconnected GB := isBiconnected_blockSubgraph hG hV hB
  have hβB : IsPosEdgePMF GB βB := isPosEdgePMF_blockEdgePMF hG hβ hB
  have hhomB : IsBetaHomogeneous GB βB := isBetaHomogeneous_blockSubgraph hG hhom hB
  obtain ⟨H, hHS, hHne, hrest⟩ :=
    hbiB.exists_proper_hasRestrictionProperty_maxEntropyTreePMF_of_not_exists_isMinDetMinimizer
      hβB hhomB (fun ⟨σB, hminB⟩ ↦ hnoB σB hminB)
  have hsupp_ne := hbiB.ne_spanningTreeSets_of_hasRestrictionProperty hHS hHne hrest
  rw [← treeSupport_def GB, treeSupport_maxEntropyTreePMF_eq_fairTrees (G := GB) βB] at hsupp_ne
  have hex_not_fairB : ∃ γB ∈ GB.spanningTreeSets, γB ∉ fairTrees GB βB := by
    by_contra! hall
    exact hsupp_ne (Subset.antisymm (fairTrees_subset_spanningTreeSets GB βB) hall)
  obtain ⟨γB, hγB, hγB_not⟩ := hex_not_fairB
  have hst_ne : ∀ B' : blocks G, (blockSubgraph G B'.1).spanningTreeSets.Nonempty := fun B' ↦ by
    have hpos := (connected_blockSubgraph B'.2).spanningTreeCount_pos
    rwa [spanningTreeCount_def, Set.ncard_pos (blockSubgraph G B'.1).finite_spanningTreeSets]
      at hpos
  let τOf : ∀ B' : blocks G, Set β :=
    fun B' ↦ if B'.1 = B then γB else (hst_ne B').choose
  have hτ_mem : ∀ B' : blocks G, τOf B' ∈ (blockSubgraph G B'.1).spanningTreeSets := fun B' ↦ by
    dsimp only [τOf]
    by_cases hEq : B'.1 = B
    · rw [ite_eq_left hEq]; exact hEq ▸ hγB
    · rw [ite_eq_right hEq]; exact (hst_ne B').choose_spec
  let γ₀ : Set β := ⋃ B' : blocks G, τOf B'
  have hγ₀_sub : γ₀ ⊆ E(G) := iUnion_subset fun B' ↦
    (mem_spanningTreeSets_iff.mp (hτ_mem B')).1.trans (blockSubgraph_le G B'.1).edgeSet_mono
  have hinter : ∀ B' : blocks G, γ₀ ∩ E(blockSubgraph G B'.1) = τOf B' := fun B' ↦ by
    refine Subset.antisymm (fun e ⟨heγ₀, heB'⟩ ↦ ?_) (fun e heτ ↦
      ⟨mem_iUnion.mpr ⟨B', heτ⟩, (mem_spanningTreeSets_iff.mp (hτ_mem B')).1 heτ⟩)
    obtain ⟨B'', heB''⟩ := mem_iUnion.mp heγ₀
    have heE'' : e ∈ E(blockSubgraph G B''.1) := (mem_spanningTreeSets_iff.mp (hτ_mem B'')).1 heB''
    have hEqB : B''.1 = B'.1 := by
      by_contra hne
      exact disjoint_left.mp (disjoint_edgeSet_blockSubgraph B''.2 B'.2 hne) heE'' heB'
    have hEqSub : B'' = B' := Subtype.ext hEqB
    exact hEqSub ▸ heB''
  have hγ₀_st : γ₀ ∈ G.spanningTreeSets :=
    (mem_spanningTreeSets_iff_forall_blocks hG).mpr
      ⟨hγ₀_sub, fun B' hB' ↦ by rw [hinter ⟨B', hB'⟩]; exact hτ_mem ⟨B', hB'⟩⟩
  have hγ₀_B : γ₀ ∩ E(GB) = γB := by
    have h := hinter ⟨B, hB⟩
    simpa only [GB, τOf, ↓reduceIte] using h
  intro hEq_fair
  have hγ₀_fair : γ₀ ∈ fairTrees G βw := hEq_fair.symm ▸ hγ₀_st
  obtain ⟨-, u, hu, huγ₀_pos⟩ := (mem_fairTrees_iff G βw γ₀).mp hγ₀_fair
  let uB : Set β → ℝ :=
    fun τ ↦ ∑ᶠ γ ∈ G.spanningTreeSets, if γ ∩ E(GB) = τ then u γ else 0
  have huB_cone : uB ∈ usageCone GB βB :=
    pushforward_mem_usageCone_blockSubgraph hG hhom hB hu
  have hΓfin := G.finite_spanningTreeSets
  have hu_nn := (mem_usageCone_iff G βw u).mp hu |>.1
  have huB_pos : 0 < uB γB := by
    dsimp only [uB]
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    have hpos₀ : 0 < (if γ₀ ∩ E(GB) = γB then u γ₀ else 0) := by
      rw [ite_eq_left hγ₀_B]; exact huγ₀_pos
    refine lt_of_lt_of_le hpos₀
      (Finset.single_le_sum (f := fun γ ↦ if γ ∩ E(GB) = γB then u γ else 0) (fun γ hγ ↦ ?_)
        (hΓfin.mem_toFinset.mpr hγ₀_st))
    split_ifs
    · exact hu_nn γ (hΓfin.mem_toFinset.mp hγ)
    · exact le_rfl
  exact hγB_not ((mem_fairTrees_iff GB βB γB).mpr ⟨hγB, uB, huB_cone, huB_pos⟩)

/-- **Vanishing of `maxEntropyTreePMF` on some spanning tree when no minimizer exists.** On a
finite connected loopless `βw`-homogeneous multigraph `G` with a strictly positive edge PMF `βw`,
if the parameterized minimum determinant problem has no minimizer, then `maxEntropyTreePMF G βw`
assigns zero mass to at least one spanning tree `γ ∈ G.spanningTreeSets`. -/
theorem exists_maxEntropyTreePMF_eq_zero_of_not_exists_isMinDetMinimizer
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hhom : IsBetaHomogeneous G βw)
    (hno : ¬ ∃ σ, IsMinDetMinimizer G βw σ) :
    ∃ γ ∈ G.spanningTreeSets, maxEntropyTreePMF G βw γ = 0 := by
  have hne := fairTrees_ne_spanningTreeSets_of_not_exists_isMinDetMinimizer hG hβ hhom hno
  rw [← treeSupport_maxEntropyTreePMF_eq_fairTrees (G := G) βw] at hne
  by_contra! hall
  refine hne (Subset.antisymm (treeSupport_subset_spanningTreeSets G _) fun γ hγ ↦ ?_)
  exact (mem_treeSupport_iff G _ γ).mpr ⟨hγ, hall γ hγ⟩

/-- On a finite connected loopless multigraph `G`, strict `β`-homogeneity forces `βw` to be a
strictly positive edge PMF. -/
theorem IsStrictlyBetaHomogeneous.isPosEdgePMF [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (h : IsStrictlyBetaHomogeneous G βw) :
    IsPosEdgePMF G βw := by
  obtain ⟨hβ, σ, hσ, hη⟩ := (isStrictlyBetaHomogeneous_iff G βw).mp h
  have hVG_pos := hβ.ncard_vertexSet_sub_one_pos hG
  have hwust_pos := (isPosTreePMF_iff G _).mp (isPosTreePMF_wustPMF hG hσ) |>.1
  have hΓfin := G.finite_spanningTreeSets
  refine (isPosEdgePMF_iff G βw).mpr ⟨fun e he ↦ ?_, ((isEdgePMF_iff G βw).mp hβ).2⟩
  rw [← hη e he]
  obtain ⟨γ₀, hγ₀, heγ₀⟩ := exists_mem_spanningTreeSets_of_mem_edgeSet hG he
  refine div_pos ?_ hVG_pos
  rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
  have hterm_pos : 0 < edgeUsageMatrix G γ₀ e * wustPMF G σ γ₀ := by
    rw [edgeUsageMatrix_of_mem G heγ₀, one_mul]
    exact hwust_pos γ₀ hγ₀
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (fun γ hγ ↦ mul_nonneg (edgeUsageMatrix_nonneg G γ e)
      (hwust_pos γ (hΓfin.mem_toFinset.mp hγ)).le)
    (hΓfin.mem_toFinset.mpr hγ₀))

/-- **Positivity of the minimum determinant infimum iff `β`-homogeneity.** On a finite connected
loopless multigraph `G` with a strictly positive edge PMF `βw`, `0 < minDetInf G βw` holds if and
only if `G` is `βw`-homogeneous. -/
theorem minDetInf_pos_iff_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    0 < minDetInf G βw ↔ IsBetaHomogeneous G βw := by
  refine ⟨fun hpos ↦ ?_, fun hhom ↦ ?_⟩
  · by_contra hnhom
    linarith [minDetInf_eq_zero_of_not_isBetaHomogeneous hG hβ hnhom]
  · rw [minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous hG hβ hhom]
    exact Real.exp_pos _

/-- **Uniform positive lower bound on `treeWeightSum` over `minDetFeasible` iff `β`-homogeneity.**
On a finite connected loopless multigraph `G` with a strictly positive edge PMF `βw`, there exists
`c > 0` bounding `treeWeightSum G σ` from below on `minDetFeasible G βw` if and only if `G` is
`βw`-homogeneous. -/
theorem exists_pos_lowerBound_minDetFeasible_iff_isBetaHomogeneous
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) :
    (∃ c > 0, ∀ σ ∈ minDetFeasible G βw, c ≤ treeWeightSum G σ) ↔
      IsBetaHomogeneous G βw := by
  rw [← minDetInf_pos_iff_isBetaHomogeneous hG hβ]
  refine ⟨fun ⟨c, hc, hle⟩ ↦ lt_of_lt_of_le hc ?_,
    fun hpos ↦ ⟨minDetInf G βw, hpos, fun _ hσ ↦ minDetInf_le_of_mem_minDetFeasible hσ⟩⟩
  rw [minDetInf_def]
  refine le_csInf ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact hle σ hσ

/-- **Minimizer existence iff strict `β`-homogeneity under a positive edge PMF.** On a finite
connected loopless multigraph `G` with a strictly positive edge PMF `βw`, a global minimizer
`σ` for the minimum determinant problem exists if and only if `G` is strictly `βw`-homogeneous
(proved via the `WUST_σ = μ*` characterization and the `Γ_β ≠ Γ` barrier). -/
theorem exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) :
    (∃ σ, IsMinDetMinimizer G βw σ) ↔ IsStrictlyBetaHomogeneous G βw := by
  have hVG_pos := hβ.isEdgePMF.ncard_vertexSet_sub_one_pos hG
  refine ⟨fun ⟨σ, hmin⟩ ↦ ?_, fun hstrict ↦ ?_⟩
  · obtain ⟨hfeas, hwust⟩ := (isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF hG hβ).mp hmin
    have hσ_pos := (mem_minDetFeasible_iff G βw σ).mp hfeas |>.1
    have hwust_pmf := (isPosTreePMF_wustPMF hG hσ_pos).isTreePMF
    have hcone : wustPMF G σ ∈ usageCone G βw := hwust ▸ maxEntropyTreePMF_mem_usageCone G βw
    refine (isStrictlyBetaHomogeneous_iff G βw).mpr ⟨hβ.isEdgePMF, σ, hσ_pos, fun e he ↦ ?_⟩
    rw [((mem_usageCone_iff G βw _).mp hcone).2 e he, ((isTreePMF_iff G _).mp hwust_pmf).2,
      mul_one, mul_div_cancel_left₀ _ hVG_pos.ne']
  · by_contra hno
    have hhom : IsBetaHomogeneous G βw := hstrict.isBetaHomogeneous hG
    have hfair_ne := fairTrees_ne_spanningTreeSets_of_not_exists_isMinDetMinimizer hG hβ hhom hno
    obtain ⟨_, σ, hσ, hη⟩ := (isStrictlyBetaHomogeneous_iff G βw).mp hstrict
    have hwust_pos := (isPosTreePMF_iff G _).mp (isPosTreePMF_wustPMF hG hσ)
    have hcone : wustPMF G σ ∈ usageCone G βw :=
      (mem_usageCone_iff G βw _).mpr ⟨fun γ hγ ↦ (hwust_pos.1 γ hγ).le, fun e he ↦ by
        rw [hwust_pos.2, mul_one, mul_comm]
        exact (div_eq_iff hVG_pos.ne').mp (hη e he)⟩
    refine hfair_ne (Subset.antisymm (fairTrees_subset_spanningTreeSets G βw) fun γ hγ ↦ ?_)
    exact (mem_fairTrees_iff G βw γ).mpr ⟨hγ, wustPMF G σ, hcone, hwust_pos.1 γ hγ⟩

/-- **Minimizer existence iff strict `β`-homogeneity for any edge PMF.** On a finite connected
loopless multigraph `G` with an edge PMF `βw`, a minimizing edge-weight vector exists if and only
if `G` is strictly `βw`-homogeneous. -/
theorem exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsEdgePMF G βw) :
    (∃ σ, IsMinDetMinimizer G βw σ) ↔ IsStrictlyBetaHomogeneous G βw :=
  ⟨fun ⟨_, hmin⟩ ↦ hmin.isStrictlyBetaHomogeneous hG hβ, fun hstrict ↦
    (exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF hG
      (hstrict.isPosEdgePMF hG)).mpr hstrict⟩

/-- **Main homogeneity characterization of the minimum determinant problem.** On a finite connected
loopless multigraph `G` with a strictly positive edge PMF `βw`, the minimum determinant infimum is
strictly positive iff `G` is `βw`-homogeneous, and a minimizing choice of `σ` exists iff `G` is
strictly `βw`-homogeneous. -/
theorem minDet_bounded_and_minimizer_iff_homogeneity [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    (0 < minDetInf G βw ↔ IsBetaHomogeneous G βw) ∧
      ((∃ σ, IsMinDetMinimizer G βw σ) ↔ IsStrictlyBetaHomogeneous G βw) :=
  ⟨minDetInf_pos_iff_isBetaHomogeneous hG hβ,
    exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF hG hβ⟩

/-- **Unweighted positive infimum iff homogeneity.** On a finite connected loopless multigraph `G`
with nonempty edge set, `0 < minDetInf G (uniformEdgePMF G)` holds iff `IsHomogeneous G`. -/
theorem minDetInf_uniformEdgePMF_pos_iff_isHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hE : E(G).Nonempty) :
    0 < minDetInf G (uniformEdgePMF G) ↔ IsHomogeneous G := by
  rw [isHomogeneous_iff]
  exact minDetInf_pos_iff_isBetaHomogeneous hG (isPosEdgePMF_uniformEdgePMF hE)

/-- **Unweighted minimizer existence iff strict homogeneity.** On a finite connected loopless
multigraph `G` with nonempty edge set, a minimizer for `uniformEdgePMF G` exists iff
`IsStrictlyHomogeneous G`. -/
theorem exists_isMinDetMinimizer_uniformEdgePMF_iff_isStrictlyHomogeneous
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty) :
    (∃ σ, IsMinDetMinimizer G (uniformEdgePMF G) σ) ↔ IsStrictlyHomogeneous G := by
  rw [isStrictlyHomogeneous_iff]
  exact exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF hG
    (isPosEdgePMF_uniformEdgePMF hE)

/-- **Unweighted main homogeneity characterization.** On a finite connected loopless multigraph `G`
with nonempty edge set, `0 < minDetInf G (uniformEdgePMF G) ↔ IsHomogeneous G` and
`(∃ σ, IsMinDetMinimizer G (uniformEdgePMF G) σ) ↔ IsStrictlyHomogeneous G`. -/
theorem minDet_uniformEdgePMF_bounded_and_minimizer_iff_homogeneity
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty) :
    (0 < minDetInf G (uniformEdgePMF G) ↔ IsHomogeneous G) ∧
      ((∃ σ, IsMinDetMinimizer G (uniformEdgePMF G) σ) ↔ IsStrictlyHomogeneous G) :=
  ⟨minDetInf_uniformEdgePMF_pos_iff_isHomogeneous hG hE,
    exists_isMinDetMinimizer_uniformEdgePMF_iff_isStrictlyHomogeneous hG hE⟩

namespace IsBiconnected

/-- **Uniqueness of minimizing edge weights on biconnected multigraphs.** On a finite
biconnected loopless multigraph `G` with a strictly positive edge PMF `βw`, any two global
minimizers `σ₁, σ₂` of the minimum determinant problem agree on `E(G)`. -/
theorem eqOn_of_isMinDetMinimizer [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : IsBiconnected G) {βw σ₁ σ₂ : β → ℝ} (hβ : IsPosEdgePMF G βw)
    (hmin₁ : IsMinDetMinimizer G βw σ₁) (hmin₂ : IsMinDetMinimizer G βw σ₂) :
    Set.EqOn σ₁ σ₂ E(G) := by
  obtain ⟨hfeas₁, hwust₁⟩ :=
    (isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF hG.connected hβ).mp hmin₁
  obtain ⟨hfeas₂, hwust₂⟩ :=
    (isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF hG.connected hβ).mp hmin₂
  have hwust_eq : wustPMF G σ₁ = wustPMF G σ₂ := hwust₁.trans hwust₂.symm
  obtain ⟨hσ₁_pos, hσ₁_norm⟩ := (mem_minDetFeasible_iff G βw σ₁).mp hfeas₁
  obtain ⟨hσ₂_pos, hσ₂_norm⟩ := (mem_minDetFeasible_iff G βw σ₂).mp hfeas₂
  have hEfin : E(G).Finite := Set.toFinite E(G)
  let r : β → ℝ := fun e ↦ σ₁ e / σ₂ e
  obtain ⟨M, hM⟩ := (hEfin.image r).isCompact.exists_isGreatest (hG.edgeSet_nonempty.image r)
  obtain ⟨eMax, heMax, hrMax⟩ := hM.1
  have hM_pos : 0 < M :=
    hrMax ▸ div_pos ((isPosEdgeWeights_iff G σ₁).mp hσ₁_pos eMax heMax)
      ((isPosEdgeWeights_iff G σ₂).mp hσ₂_pos eMax heMax)
  have hr_const : ∀ e ∈ E(G), r e = M := by
    intro e₀ he₀
    by_contra hne
    let E₀ : Set β := {e ∈ E(G) | r e ≠ M}
    have hE₀_sub : E₀ ⊆ E(G) := fun _ h ↦ h.1
    have hE₀_ne : E₀.Nonempty := ⟨e₀, he₀, hne⟩
    have hE₀_proper : (E(G) \ E₀).Nonempty := ⟨eMax, heMax, fun h ↦ h.2 hrMax⟩
    obtain ⟨ePos, hePos, eNeg, heNeg, γ, hγ, γ', hγ', heNeg_γ, hePos_nγ, hswap⟩ :=
      hG.exists_spanningTree_edge_swap hE₀_sub hE₀_ne hE₀_proper
    have hr_pos : r ePos = M := by
      by_contra hn; exact hePos.2 ⟨hePos.1, hn⟩
    have hr_neg_lt : r eNeg < M := lt_of_le_of_ne (hM.2 ⟨eNeg, heNeg.1, rfl⟩) heNeg.2
    have h1 := (wustPMF_swap_eq_and_le hG.connected hσ₁_pos hγ hγ' heNeg_γ hePos_nγ hswap).1
    have h2 := (wustPMF_swap_eq_and_le hG.connected hσ₂_pos hγ hγ' heNeg_γ hePos_nγ hswap).1
    rw [hwust_eq] at h1
    have hwust_γ'_pos : 0 < wustPMF G σ₂ γ' :=
      ((isPosTreePMF_iff G _).mp (isPosTreePMF_wustPMF hG.connected hσ₂_pos)).1 γ' hγ'
    have hratio_eq : σ₁ eNeg / σ₁ ePos = σ₂ eNeg / σ₂ ePos :=
      mul_right_cancel₀ hwust_γ'_pos.ne' (h1.symm.trans h2)
    have h1P := (isPosEdgeWeights_iff G σ₁).mp hσ₁_pos ePos hePos.1
    have h2P := (isPosEdgeWeights_iff G σ₂).mp hσ₂_pos ePos hePos.1
    have h2N := (isPosEdgeWeights_iff G σ₂).mp hσ₂_pos eNeg heNeg.1
    have hr_eq : r eNeg = r ePos := by
      dsimp only [r]
      rw [div_eq_div_iff h2N.ne' h2P.ne']
      have hc := (div_eq_div_iff h1P.ne' h2P.ne').mp hratio_eq
      linarith
    linarith
  have hσ₁_eq : ∀ e ∈ E(G), σ₁ e = M * σ₂ e := fun e he ↦ by
    have h2e := (isPosEdgeWeights_iff G σ₂).mp hσ₂_pos e he
    exact (div_eq_iff h2e.ne').mp (hr_const e he)
  have hlog₁ := (isBetaNormalized_iff_finsum_mul_log_eq_zero hσ₁_pos).mp hσ₁_norm
  have hlog₂ := (isBetaNormalized_iff_finsum_mul_log_eq_zero hσ₂_pos).mp hσ₂_norm
  have hlogM : Real.log M = 0 := by
    have hcalc : ∑ᶠ e ∈ E(G), βw e * Real.log (σ₁ e) =
        Real.log M + ∑ᶠ e ∈ E(G), βw e * Real.log (σ₂ e) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin]
      have hterm : ∀ e ∈ hEfin.toFinset, βw e * Real.log (σ₁ e) =
          βw e * Real.log M + βw e * Real.log (σ₂ e) := fun e he ↦ by
        have heG := hEfin.mem_toFinset.mp he
        have h2e := (isPosEdgeWeights_iff G σ₂).mp hσ₂_pos e heG
        rw [hσ₁_eq e heG, Real.log_mul hM_pos.ne' h2e.ne', mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← finsum_mem_eq_finite_toFinset_sum _ hEfin, ((isPosEdgePMF_iff G βw).mp hβ).2, one_mul]
    linarith
  have hM_one : M = 1 := by
    rw [← Real.exp_log hM_pos, hlogM, Real.exp_zero]
  intro e he
  rw [hσ₁_eq e he, hM_one, one_mul]

end IsBiconnected

end BarriersAndMain

/-! ### 2. Cone Restriction, Strict Density--Homogeneity Equivalence, and Block Density -/

section DensityEquivalenceAndMain
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Subgraph `β`-density bound and `u`-restriction equality case on `𝒰_β`.** On a finite
connected loopless `βw`-homogeneous multigraph `G`, for every `u ∈ usageCone G βw` with nonempty
support on `G.spanningTreeSets` and every `H ∈ edgeInducedSubgraphs G`,
`betaDensity G βw H ≤ betaDensity G βw G`, with equality iff `HasRestrictionProperty G H u`. -/
theorem betaDensity_le_and_eq_iff_of_mem_usageCone [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hhom : IsBetaHomogeneous G βw) {u : Set β → ℝ}
    (hu : u ∈ usageCone G βw) (hne : (treeSupport G u).Nonempty) {H : Graph α β}
    (hH : H ∈ edgeInducedSubgraphs G) :
    betaDensity G βw H ≤ betaDensity G βw G ∧
      (betaDensity G βw H = betaDensity G βw G ↔ HasRestrictionProperty G H u) := by
  have hβ := ((isBetaHomogeneous_iff G βw).mp hhom).1
  have hVG_pos := hβ.ncard_vertexSet_sub_one_pos hG
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hu_nn, -⟩ := (mem_usageCone_iff G βw u).mp hu
  obtain ⟨γ₀, hγ₀⟩ := hne
  obtain ⟨hγ₀_st, hγ₀_ne⟩ := (mem_treeSupport_iff G u γ₀).mp hγ₀
  have huγ₀_pos : 0 < u γ₀ := lt_of_le_of_ne (hu_nn γ₀ hγ₀_st) (Ne.symm hγ₀_ne)
  set Z : ℝ := ∑ᶠ γ ∈ G.spanningTreeSets, u γ
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    exact lt_of_lt_of_le huγ₀_pos (Finset.single_le_sum
      (fun γ hγ ↦ hu_nn γ (hΓfin.mem_toFinset.mp hγ)) (hΓfin.mem_toFinset.mpr hγ₀_st))
  let μ : Set β → ℝ := Z⁻¹ • u
  have hμ_cone : μ ∈ usageCone G βw := smul_mem_usageCone (inv_nonneg.mpr hZ_pos.le) hu
  obtain ⟨hμ_nn, hμ_eq⟩ := (mem_usageCone_iff G βw μ).mp hμ_cone
  have hμ_sum : ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 1 := by
    dsimp only [μ]
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      ← finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    exact inv_mul_cancel₀ hZ_pos.ne'
  have hμ : IsTreePMF G μ := (isTreePMF_iff G μ).mpr ⟨hμ_nn, hμ_sum⟩
  have hη : ∀ e ∈ E(G), edgeUsage G μ e / ((V(G).ncard : ℝ) - 1) = βw e := fun e he ↦ by
    rw [hμ_eq e he, hμ_sum, mul_one, mul_div_cancel_left₀ _ hVG_pos.ne']
  have hrest_iff : HasRestrictionProperty G H μ ↔ HasRestrictionProperty G H u := by
    rw [hasRestrictionProperty_iff, hasRestrictionProperty_iff]
    refine forall₂_congr fun γ _ ↦ imp_congr_left ?_
    dsimp only [μ, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero_iff_left (inv_ne_zero hZ_pos.ne')
  exact ⟨betaDensity_le_of_isTreePMF hG hβ hμ hη hH,
    (betaDensity_eq_iff_hasRestrictionProperty hG hβ hμ hη hH).trans hrest_iff⟩

/-- **Equivalence of strict `β`-density and strict `β`-homogeneity with biconnectivity.** On a
finite connected loopless multigraph `G`, `G` is strictly `βw`-dense if and only if `G` is
strictly `βw`-homogeneous and biconnected. -/
theorem isStrictlyBetaDense_iff_isStrictlyBetaHomogeneous_and_isBiconnected
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ} :
    IsStrictlyBetaDense G βw ↔ IsStrictlyBetaHomogeneous G βw ∧ IsBiconnected G := by
  refine ⟨fun hsd ↦ ?_, fun ⟨hshom, hbi⟩ ↦ ?_⟩
  · have hbi : IsBiconnected G := hsd.isBiconnected hG
    have hβ : IsPosEdgePMF G βw := hsd.isPosEdgePMF hG
    have hhom : IsBetaHomogeneous G βw :=
      (isBetaDense_iff_isBetaHomogeneous hG).mp hsd.isBetaDense
    refine ⟨?_, hbi⟩
    by_contra hnshom
    have hno : ¬ ∃ σ, IsMinDetMinimizer G βw σ :=
      mt (exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF hG hβ).mp hnshom
    obtain ⟨H, hH, hHne, hrest⟩ :=
      hbi.exists_proper_hasRestrictionProperty_maxEntropyTreePMF_of_not_exists_isMinDetMinimizer
        hβ hhom hno
    let μStar := maxEntropyTreePMF G βw
    have hnt := (isUsageConeNontrivial_iff_isBetaHomogeneous hG hβ.isEdgePMF).mpr hhom
    have hμStar_pmf := (isTreePMF_iff G μStar).mp (isTreePMF_maxEntropyTreePMF hnt)
    have hΓfin := G.finite_spanningTreeSets
    have hsupp_ne : (treeSupport G μStar).Nonempty := by
      by_contra hemp
      have h0 : ∑ᶠ γ ∈ G.spanningTreeSets, μStar γ = 0 := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        by_contra hne
        exact hemp ⟨γ, (mem_treeSupport_iff G μStar γ).mpr ⟨hΓfin.mem_toFinset.mp hγ, hne⟩⟩
      exact zero_ne_one (h0 ▸ hμStar_pmf.2)
    have heq := (betaDensity_le_and_eq_iff_of_mem_usageCone hG hhom
      (maxEntropyTreePMF_mem_usageCone G βw) hsupp_ne hH).2.mpr hrest
    exact (((isStrictlyBetaDense_iff G βw).mp hsd).2 H hH hHne).ne heq
  · obtain ⟨hβ, σ, hσ, hη⟩ := (isStrictlyBetaHomogeneous_iff G βw).mp hshom
    have hwust_pos := isPosTreePMF_wustPMF hG hσ
    have hwust_pos_iff := (isPosTreePMF_iff G _).mp hwust_pos
    refine (isStrictlyBetaDense_iff G βw).mpr ⟨hβ, fun H hH hHne ↦ ?_⟩
    have hle := betaDensity_le_of_isTreePMF hG hβ hwust_pos.isTreePMF hη hH
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hrest := (betaDensity_eq_iff_hasRestrictionProperty hG hβ hwust_pos.isTreePMF hη hH).mp
      heq
    refine hbi.ne_spanningTreeSets_of_hasRestrictionProperty hH hHne hrest ?_
    ext γ
    exact ⟨fun h ↦ h.1, fun hγ ↦ ⟨hγ, (hwust_pos_iff.1 γ hγ).ne'⟩⟩

/-- **Equivalence of unweighted strict `1`-density and strict homogeneity with biconnectivity.**
On a finite connected loopless multigraph `G`, `IsStrictlyDense G` holds if and only if
`IsStrictlyHomogeneous G ∧ IsBiconnected G`. -/
theorem isStrictlyDense_iff_isStrictlyHomogeneous_and_isBiconnected
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) :
    IsStrictlyDense G ↔ IsStrictlyHomogeneous G ∧ IsBiconnected G := by
  rw [isStrictlyDense_iff, isStrictlyHomogeneous_iff]
  exact isStrictlyBetaDense_iff_isStrictlyBetaHomogeneous_and_isBiconnected hG

/-- **Positivity of the minimum determinant infimum iff `β`-density.** On a finite connected
loopless multigraph `G` with a strictly positive edge PMF `βw`, `0 < minDetInf G βw` holds iff
`G` is `βw`-dense. -/
theorem minDetInf_pos_iff_isBetaDense [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    0 < minDetInf G βw ↔ IsBetaDense G βw :=
  (minDetInf_pos_iff_isBetaHomogeneous hG hβ).trans (isBetaDense_iff_isBetaHomogeneous hG).symm

/-- **Minimizer existence iff `β`-density and blockwise strict `β_B`-density.** On a finite
connected loopless multigraph `G` with a strictly positive edge PMF `βw`, a minimizing choice of
edge weights exists if and only if `G` is `βw`-dense and every block subgraph `blockSubgraph G B`
(`B ∈ blocks G`) is strictly `blockEdgePMF G βw B`-dense. -/
theorem exists_isMinDetMinimizer_iff_isBetaDense_and_forall_blocks_isStrictlyBetaDense
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) :
    (∃ σ, IsMinDetMinimizer G βw σ) ↔ IsBetaDense G βw ∧
      ∀ B ∈ blocks G, IsStrictlyBetaDense (blockSubgraph G B) (blockEdgePMF G βw B) := by
  have hV : V(G).Nontrivial :=
    (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hβ.isEdgePMF.edgeSet_nonempty
  rw [exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF hG hβ,
    isStrictlyBetaHomogeneous_iff_forall_blocks hG, ← isBetaDense_iff_isBetaHomogeneous hG]
  refine and_congr_right fun _ ↦ forall₂_congr fun B hB ↦ ?_
  have hbiB := isBiconnected_blockSubgraph hG hV hB
  rw [isStrictlyBetaDense_iff_isStrictlyBetaHomogeneous_and_isBiconnected hbiB.connected,
    and_iff_left hbiB]

/-- **Main `β`-density characterization of the minimum determinant problem.** On a finite connected
loopless multigraph `G` with a strictly positive edge PMF `βw`, `0 < minDetInf G βw` holds iff
`G` is `βw`-dense, and a minimizing choice of `σ` exists iff `G` is `βw`-dense and every block
subgraph `blockSubgraph G B` (`B ∈ blocks G`) is strictly `blockEdgePMF G βw B`-dense. -/
theorem minDet_bounded_and_minimizer_iff_density [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    (0 < minDetInf G βw ↔ IsBetaDense G βw) ∧
      ((∃ σ, IsMinDetMinimizer G βw σ) ↔ IsBetaDense G βw ∧
        ∀ B ∈ blocks G, IsStrictlyBetaDense (blockSubgraph G B) (blockEdgePMF G βw B)) :=
  ⟨minDetInf_pos_iff_isBetaDense hG hβ,
    exists_isMinDetMinimizer_iff_isBetaDense_and_forall_blocks_isStrictlyBetaDense hG hβ⟩

/-- **Unnormalized block `β`-density equivalence.** Under a strictly positive edge PMF `βw` on a
finite-edge connected loopless multigraph `G`, a block subgraph `blockSubgraph G B` (`B ∈ blocks G`)
is strictly `blockEdgePMF G βw B`-dense if and only if every proper subgraph
`H ∈ edgeInducedSubgraphs (blockSubgraph G B)` satisfies
`betaDensity G βw H < betaDensity G βw (blockSubgraph G B)` with respect to the ambient weights
`βw`. -/
theorem isStrictlyBetaDense_blockSubgraph_iff_betaDensity_lt
    [Finite E(G)] [G.Loopless] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) {B : Set V(G)} (hB : B ∈ blocks G) :
    IsStrictlyBetaDense (blockSubgraph G B) (blockEdgePMF G βw B) ↔
      ∀ H ∈ edgeInducedSubgraphs (blockSubgraph G B), H ≠ blockSubgraph G B →
        betaDensity G βw H < betaDensity G βw (blockSubgraph G B) := by
  let GB := blockSubgraph G B
  have hβB : IsPosEdgePMF GB (blockEdgePMF G βw B) := isPosEdgePMF_blockEdgePMF hG hβ hB
  have hV : V(G).Nontrivial :=
    (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hβ.isEdgePMF.edgeSet_nonempty
  obtain ⟨e₀, he₀⟩ := (isBiconnected_blockSubgraph hG hV hB).edgeSet_nonempty
  have hEBfin : E(GB).Finite := Set.toFinite E(GB)
  set S : ℝ := ∑ᶠ f ∈ E(GB), βw f
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [finsum_mem_eq_finite_toFinset_sum _ hEBfin]
    have hpos₀ : 0 < βw e₀ := ((isPosEdgePMF_iff G βw).mp hβ).1 e₀
      ((blockSubgraph_le G B).edgeSet_mono he₀)
    exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum
      (fun f hf ↦ (((isPosEdgePMF_iff G βw).mp hβ).1 f
        ((blockSubgraph_le G B).edgeSet_mono (hEBfin.mem_toFinset.mp hf))).le)
      (hEBfin.mem_toFinset.mpr he₀))
  have hscale : ∀ {K : Graph α β}, K ≤ GB →
      betaDensity GB (blockEdgePMF G βw B) K = S⁻¹ * betaDensity G βw K := fun {K} hK ↦ by
    have hEKfin : E(K).Finite := hEBfin.subset hK.edgeSet_mono
    rw [betaDensity_def, betaDensity_def, finsum_mem_eq_finite_toFinset_sum _ hEKfin,
      finsum_mem_eq_finite_toFinset_sum _ hEKfin]
    simp_rw [blockEdgePMF_apply]
    rw [← Finset.sum_div]; dsimp only [S]; ring
  rw [isStrictlyBetaDense_iff GB, and_iff_right hβB.isEdgePMF]
  refine forall₂_congr fun H hH ↦ imp_congr_right fun _ ↦ ?_
  have hH_le : H ≤ GB := ((isEdgeInducedSubgraph_def GB H).mp
    (mem_edgeInducedSubgraphs_iff.mp hH).1).1
  rw [hscale hH_le, hscale le_rfl, mul_lt_mul_iff_right₀ (inv_pos.mpr hS_pos)]

private lemma blockEdgePMF_uniformEdgePMF_eq [Finite E(G)] [G.Loopless] (hG : G.Connected)
    (hE : E(G).Nonempty) {B : Set V(G)} (hB : B ∈ blocks G) :
    blockEdgePMF G (uniformEdgePMF G) B = uniformEdgePMF (blockSubgraph G B) := by
  have hEG_pos : (0 : ℝ) < (E(G).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E(G))).mpr hE)
  have hV : V(G).Nontrivial := (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hE
  have hEB_ne : E(blockSubgraph G B).Nonempty :=
    (isBiconnected_blockSubgraph hG hV hB).edgeSet_nonempty
  have hEBfin : E(blockSubgraph G B).Finite := Set.toFinite E(blockSubgraph G B)
  have hEB_pos : (0 : ℝ) < (E(blockSubgraph G B).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hEBfin).mpr hEB_ne)
  funext e
  rw [blockEdgePMF_apply, uniformEdgePMF_apply, uniformEdgePMF_apply,
    finsum_mem_eq_finite_toFinset_sum _ hEBfin]
  simp only [uniformEdgePMF_apply, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hEBfin]
  field_simp [hEG_pos.ne', hEB_pos.ne']

/-- **Unweighted positive infimum iff `1`-density.** On a finite connected loopless multigraph `G`
with nonempty edge set, `0 < minDetInf G (uniformEdgePMF G)` holds iff `IsDense G`. -/
theorem minDetInf_uniformEdgePMF_pos_iff_isDense [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hE : E(G).Nonempty) :
    0 < minDetInf G (uniformEdgePMF G) ↔ IsDense G := by
  rw [isDense_iff]
  exact minDetInf_pos_iff_isBetaDense hG (isPosEdgePMF_uniformEdgePMF hE)

/-- **Unweighted minimizer existence iff `1`-density and blockwise strict `1`-density.** On a
finite connected loopless multigraph `G` with nonempty edge set, a minimizer for
`uniformEdgePMF G` exists iff `IsDense G` and every block subgraph `blockSubgraph G B`
(`B ∈ blocks G`) satisfies `IsStrictlyDense (blockSubgraph G B)`. -/
theorem exists_isMinDetMinimizer_uniformEdgePMF_iff_isDense_and_forall_blocks_isStrictlyDense
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty) :
    (∃ σ, IsMinDetMinimizer G (uniformEdgePMF G) σ) ↔
      IsDense G ∧ ∀ B ∈ blocks G, IsStrictlyDense (blockSubgraph G B) := by
  rw [exists_isMinDetMinimizer_iff_isBetaDense_and_forall_blocks_isStrictlyBetaDense hG
    (isPosEdgePMF_uniformEdgePMF hE), ← isDense_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun B hB ↦ ?_
  rw [blockEdgePMF_uniformEdgePMF_eq hG hE hB, ← isStrictlyDense_iff]

/-- **Unweighted main `1`-density characterization.** On a finite connected loopless multigraph `G`
with nonempty edge set, `0 < minDetInf G (uniformEdgePMF G) ↔ IsDense G` and a minimizer exists iff
`IsDense G` and every block subgraph is strictly `1`-dense. -/
theorem minDet_uniformEdgePMF_bounded_and_minimizer_iff_density
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty) :
    (0 < minDetInf G (uniformEdgePMF G) ↔ IsDense G) ∧
      ((∃ σ, IsMinDetMinimizer G (uniformEdgePMF G) σ) ↔
        IsDense G ∧ ∀ B ∈ blocks G, IsStrictlyDense (blockSubgraph G B)) :=
  ⟨minDetInf_uniformEdgePMF_pos_iff_isDense hG hE,
    exists_isMinDetMinimizer_uniformEdgePMF_iff_isDense_and_forall_blocks_isStrictlyDense hG hE⟩

end DensityEquivalenceAndMain

end Papers.arxiv_2404_06363

end
