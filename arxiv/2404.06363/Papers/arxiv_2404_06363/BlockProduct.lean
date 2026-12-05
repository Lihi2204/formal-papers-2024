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
# Block Decomposition of Weighted Spanning Trees and Minimizing-Sequence Degeneration

This module formalizes the block-subgraph product and additivity theory for weighted spanning
trees, `UST_σ` marginals, `(strict) β`-homogeneity, and parameterized minimum Laplacian determinant
minimizers on finite connected loopless multigraphs (`Graph α β`), together with the explicit
two-vertex minimizer, existence of minimizing sequences, edge-degeneration extraction on
non-minimizable graphs, and the single-edge tree-swap `UST_σ` probability bound from
`arXiv:2404.06363` (`main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

- `finite_vertexSet_blockSubgraph`, `finite_edgeSet_blockSubgraph`,
  `blockEdgePMF`, `isPosEdgePMF_blockEdgePMF`:
  finiteness instances on block subgraphs and normalized block edge PMFs.
- `treeWeight_eq_finprod_blocks`, `treeWeightSum_eq_finprod_blocks`,
  `wustPMF_eq_finprod_blocks`, `edgeUsage_wustPMF_blockSubgraph_eq`:
  multiplicative decomposition of `treeWeight`, `treeWeightSum`, and `wustPMF` across `blocks G`,
  and restriction invariance of `UST_σ` marginal edge usage on block subgraphs.
- `finsum_blockSubgraph_eq_of_isBetaHomogeneous`, `isBetaHomogeneous_blockSubgraph`,
  `scaleInvObj_eq_finsum_blocks_of_isBetaHomogeneous`,
  `isStrictlyBetaHomogeneous_iff_forall_blocks`,
  `exists_isMinDetMinimizer_iff_forall_blocks`:
  block mass identity, preservation of `β`-homogeneity on blocks, block additivity of `g(σ)`, and
  block-wise equivalences for strict `β`-homogeneity and existence of global minimizers.
- `exists_isMinDetMinimizer_of_ncard_vertexSet_eq_two`, `exists_isMinDetMinSeq`,
  `exists_minSeq_degeneration_of_not_exists_minimizer`, `wustPMF_swap_eq_and_le`:
  closed-form two-vertex minimizer `normalizeEdgeWeights G βw βw`, existence of minimizing
  sequences, subsequence partition into vanishing (`→ 0`) and uniformly bounded-away-from-zero
  (`≥ M > 0`) edge sets when no minimizer exists, and the tree-swap `UST_σ` ratio identity and
  upper bound.
- `exists_three_edge_banana_asymmetric_minimizer_witness`:
  intended-domain non-vacuity witness on an asymmetric 3-edge multigraph.

## Source correspondence

`main.tex`:
- `\label{sec:barriers}`,
  `\label{eq:mass-decomposition}` (897--907): `blockEdgePMF`, `isPosEdgePMF_blockEdgePMF`,
  `treeWeight_eq_finprod_blocks`, `treeWeightSum_eq_finprod_blocks`, `wustPMF_eq_finprod_blocks`,
  `edgeUsage_wustPMF_blockSubgraph_eq`, `finsum_blockSubgraph_eq_of_isBetaHomogeneous`,
  `isBetaHomogeneous_blockSubgraph`, `scaleInvObj_eq_finsum_blocks_of_isBetaHomogeneous`,
  `exists_isMinDetMinimizer_iff_forall_blocks`.
- `\label{thm:main-dense}` block strict-homogeneity step (1098--1100):
  `isStrictlyBetaHomogeneous_iff_forall_blocks`.
- `\label{sec:barriers}` two-vertex base case and minimizing-sequence degeneration (908--925):
  `exists_isMinDetMinimizer_of_ncard_vertexSet_eq_two`, `exists_isMinDetMinSeq`,
  `exists_minSeq_degeneration_of_not_exists_minimizer`, `wustPMF_swap_eq_and_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Graph Set Topology
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Block Product Formula for Spanning-Tree Weights, `UST_σ`, and Edge Usage -/

section BlockProduct
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- If `G` has finitely many vertices, so does every block subgraph `blockSubgraph G B`. -/
scoped instance finite_vertexSet_blockSubgraph (G : Graph α β) (B : Set V(G)) [Finite V(G)] :
    Finite V(blockSubgraph G B) :=
  ((Set.toFinite V(G)).subset (blockSubgraph_le G B).vertexSet_mono).to_subtype

/-- If `G` has finitely many edges, so does every block subgraph `blockSubgraph G B`. -/
scoped instance finite_edgeSet_blockSubgraph (G : Graph α β) (B : Set V(G)) [Finite E(G)] :
    Finite E(blockSubgraph G B) :=
  ((Set.toFinite E(G)).subset (blockSubgraph_le G B).edgeSet_mono).to_subtype

/-- Normalized edge-weight restriction `e ↦ βw(e) / ∑_{f ∈ E(G_B)} βw(f)` on `blockSubgraph G B`.
-/
noncomputable def blockEdgePMF (G : Graph α β) (βw : β → ℝ) (B : Set V(G)) : β → ℝ :=
  fun e ↦ βw e / ∑ᶠ f ∈ E(blockSubgraph G B), βw f

/-- Definitional expansion of `blockEdgePMF`. -/
theorem blockEdgePMF_def (G : Graph α β) (βw : β → ℝ) (B : Set V(G)) :
    blockEdgePMF G βw B = fun e ↦ βw e / ∑ᶠ f ∈ E(blockSubgraph G B), βw f := rfl

@[simp, grind =]
theorem blockEdgePMF_apply (G : Graph α β) (βw : β → ℝ) (B : Set V(G)) (e : β) :
    blockEdgePMF G βw B e = βw e / ∑ᶠ f ∈ E(blockSubgraph G B), βw f := rfl

/-- Rescaling a positive edge PMF `βw` on a finite-edge connected loopless multigraph `G` to any
block `B ∈ blocks G` yields a positive edge PMF on `blockSubgraph G B`. -/
theorem isPosEdgePMF_blockEdgePMF [Finite E(G)] [G.Loopless] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) {B : Set V(G)} (hB : B ∈ blocks G) :
    IsPosEdgePMF (blockSubgraph G B) (blockEdgePMF G βw B) := by
  have hV : V(G).Nontrivial :=
    (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hβ.isEdgePMF.edgeSet_nonempty
  have hEB_ne : E(blockSubgraph G B).Nonempty :=
    (isBiconnected_blockSubgraph hG hV hB).edgeSet_nonempty
  have hβB : IsPosEdgeWeights (blockSubgraph G B) βw :=
    fun e he ↦ hβ.isPosEdgeWeights e ((blockSubgraph_le G B).edgeSet_mono he)
  rw [blockEdgePMF_def]
  exact isPosEdgePMF_div_finsum hEB_ne hβB

private lemma toFinset_eq_biUnion_blocks [DecidableEq β] [Finite V(G)]
    [G.Loopless] {γ : Set β} (hγ : γ ⊆ E(G)) (hγfin : γ.Finite) :
    let FB : Finset (Set V(G)) := (finite_blocks (G := G)).toFinset
    let FγB : Set V(G) → Finset β := fun B ↦
      (hγfin.subset (inter_subset_left : γ ∩ E(blockSubgraph G B) ⊆ γ)).toFinset
    hγfin.toFinset = FB.biUnion FγB ∧ (FB : Set (Set V(G))).PairwiseDisjoint FγB := by
  intro FB FγB
  have hBfin : (blocks G).Finite := finite_blocks (G := G)
  refine ⟨?_, ?_⟩
  · ext e
    simp only [Finset.mem_biUnion, Finite.mem_toFinset, mem_inter_iff, FB, FγB]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, heγ, _⟩ ↦ heγ⟩
    have heU : e ∈ ⋃ B ∈ blocks G, E(blockSubgraph G B) :=
      (iUnion_edgeSet_blockSubgraph (G := G)).symm ▸ hγ he
    obtain ⟨B, hB, heB⟩ := mem_iUnion₂.mp heU
    exact ⟨B, hB, he, heB⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint (FγB B₁) (FγB B₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := ((hγfin.subset
      (inter_subset_left : γ ∩ E(blockSubgraph G B₁) ⊆ γ)).mem_toFinset.mp he₁).2
    have h2 := ((hγfin.subset
      (inter_subset_left : γ ∩ E(blockSubgraph G B₂) ⊆ γ)).mem_toFinset.mp he₂).2
    exact disjoint_left.mp
      (disjoint_edgeSet_blockSubgraph (hBfin.mem_toFinset.mp hB₁)
        (hBfin.mem_toFinset.mp hB₂) hne) h1 h2

private lemma finsum_subset_eq_finsum_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    {γ : Set β} (hγ : γ ⊆ E(G)) (f : β → ℝ) :
    (∑ᶠ e ∈ γ, f e) = ∑ᶠ B ∈ blocks G, ∑ᶠ e ∈ γ ∩ E(blockSubgraph G B), f e := by
  classical
  have hγfin : γ.Finite := (Set.toFinite E(G)).subset hγ
  obtain ⟨hpart, hdisj⟩ := toFinset_eq_biUnion_blocks (G := G) hγ hγfin
  rw [finsum_mem_eq_finite_toFinset_sum _ hγfin, hpart, Finset.sum_biUnion hdisj,
    finsum_mem_eq_finite_toFinset_sum _ (finite_blocks (G := G))]
  exact Finset.sum_congr rfl fun B _ ↦ (finsum_mem_eq_finite_toFinset_sum f
    (hγfin.subset (inter_subset_left : γ ∩ E(blockSubgraph G B) ⊆ γ))).symm

private lemma finprod_subset_eq_finprod_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    {γ : Set β} (hγ : γ ⊆ E(G)) (f : β → ℝ) :
    (∏ᶠ e ∈ γ, f e) = ∏ᶠ B ∈ blocks G, ∏ᶠ e ∈ γ ∩ E(blockSubgraph G B), f e := by
  classical
  have hγfin : γ.Finite := (Set.toFinite E(G)).subset hγ
  obtain ⟨hpart, hdisj⟩ := toFinset_eq_biUnion_blocks (G := G) hγ hγfin
  rw [finprod_mem_eq_finite_toFinset_prod _ hγfin, hpart, Finset.prod_biUnion hdisj,
    finprod_mem_eq_finite_toFinset_prod _ (finite_blocks (G := G))]
  exact Finset.prod_congr rfl fun B _ ↦ (finprod_mem_eq_finite_toFinset_prod f
    (hγfin.subset (inter_subset_left : γ ∩ E(blockSubgraph G B) ⊆ γ))).symm

private lemma finsum_spanningTreeSets_finprod_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (φ : Set V(G) → Set β → ℝ) :
    (∑ᶠ γ ∈ G.spanningTreeSets, ∏ᶠ B ∈ blocks G, φ B (γ ∩ E(blockSubgraph G B))) =
      ∏ᶠ B ∈ blocks G, ∑ᶠ γB ∈ (blockSubgraph G B).spanningTreeSets, φ B γB := by
  classical
  have hBfin : (blocks G).Finite := finite_blocks (G := G)
  have hΓfin := G.finite_spanningTreeSets
  let FB : Finset (Set V(G)) := hBfin.toFinset
  let FΓ : Finset (Set β) := hΓfin.toFinset
  let hΓBfin : ∀ B, (blockSubgraph G B).spanningTreeSets.Finite :=
    fun B ↦ (blockSubgraph G B).finite_spanningTreeSets
  let FΓB : Set V(G) → Finset (Set β) := fun B ↦ (hΓBfin B).toFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin, finprod_mem_eq_finite_toFinset_prod _ hBfin,
    Finset.sum_congr rfl fun γ _ ↦ finprod_mem_eq_finite_toFinset_prod _ hBfin,
    Finset.prod_congr rfl fun B _ ↦ finsum_mem_eq_finite_toFinset_sum _ (hΓBfin B),
    Finset.prod_sum]
  refine Finset.sum_bij (fun γ _ B _ ↦ γ ∩ E(blockSubgraph G B)) ?_ ?_ ?_ ?_
  · intro γ hγ
    have hγ_mem := (mem_spanningTreeSets_iff_forall_blocks hG).mp (hΓfin.mem_toFinset.mp hγ)
    exact Finset.mem_pi.mpr fun B hB ↦
      (hΓBfin B).mem_toFinset.mpr (hγ_mem.2 B (hBfin.mem_toFinset.mp hB))
  · intro γ₁ hγ₁ γ₂ hγ₂ hEq
    have hsub₁ : γ₁ ⊆ E(G) := (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ₁)).1
    have hsub₂ : γ₂ ⊆ E(G) := (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ₂)).1
    have hrecover :
        ∀ {γ : Set β}, γ ⊆ E(G) → ⋃ B ∈ blocks G, (γ ∩ E(blockSubgraph G B)) = γ :=
      fun {γ} hsub ↦ by
        rw [← inter_iUnion₂, iUnion_edgeSet_blockSubgraph (G := G), inter_eq_left.mpr hsub]
    rw [← hrecover hsub₁, ← hrecover hsub₂]
    exact iUnion₂_congr fun B hB ↦ congrFun (congrFun hEq B) (hBfin.mem_toFinset.mpr hB)
  · intro p hp
    have hp_mem : ∀ B (hB : B ∈ FB), p B hB ∈ (blockSubgraph G B).spanningTreeSets :=
      fun B hB ↦ (hΓBfin B).mem_toFinset.mp (Finset.mem_pi.mp hp B hB)
    let γ : Set β := ⋃ B : FB, p B.1 B.2
    have hγ_sub : γ ⊆ E(G) := iUnion_subset fun B ↦
      (mem_spanningTreeSets_iff.mp (hp_mem B.1 B.2)).1.trans (blockSubgraph_le G B.1).edgeSet_mono
    have hinter : ∀ B (hB : B ∈ FB), γ ∩ E(blockSubgraph G B) = p B hB := fun B hB ↦ by
      refine Subset.antisymm (fun e ⟨heγ, heB⟩ ↦ ?_) (fun e hep ↦ ?_)
      · obtain ⟨B', heB'⟩ := mem_iUnion.mp heγ
        have heE' : e ∈ E(blockSubgraph G B'.1) :=
          (mem_spanningTreeSets_iff.mp (hp_mem B'.1 B'.2)).1 heB'
        have hEqB : B' = ⟨B, hB⟩ := Subtype.ext (by
          by_contra hne
          exact disjoint_left.mp
            (disjoint_edgeSet_blockSubgraph (hBfin.mem_toFinset.mp B'.2)
              (hBfin.mem_toFinset.mp hB) hne) heE' heB)
        cases hEqB
        exact heB'
      · exact ⟨mem_iUnion.mpr ⟨⟨B, hB⟩, hep⟩, (mem_spanningTreeSets_iff.mp (hp_mem B hB)).1 hep⟩
    have hγ_st : γ ∈ G.spanningTreeSets :=
      (mem_spanningTreeSets_iff_forall_blocks hG).mpr ⟨hγ_sub, fun B hB ↦ by
        rw [hinter B (hBfin.mem_toFinset.mpr hB)]
        exact hp_mem B (hBfin.mem_toFinset.mpr hB)⟩
    exact ⟨γ, hΓfin.mem_toFinset.mpr hγ_st, funext fun B ↦ funext fun hB ↦ hinter B hB⟩
  · intro γ _
    exact (Finset.prod_attach FB fun B ↦ φ B (γ ∩ E(blockSubgraph G B))).symm

/-- For every edge subset `γ ⊆ E(G)` on a finite loopless multigraph `G`, the multiplicative edge
weight `treeWeight G σ γ` factors across the block subgraphs of `G`. -/
theorem treeWeight_eq_finprod_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    {γ : Set β} (hγ : γ ⊆ E(G)) (σ : β → ℝ) :
    treeWeight G σ γ =
      ∏ᶠ B ∈ blocks G, treeWeight (blockSubgraph G B) σ (γ ∩ E(blockSubgraph G B)) := by
  simp_rw [treeWeight_def]
  exact finprod_subset_eq_finprod_blocks (G := G) hγ σ

/-- **Block product decomposition of the weighted spanning-tree sum.** On a finite connected
loopless multigraph `G`, `treeWeightSum G σ` equals the product of
`treeWeightSum (blockSubgraph G B) σ` over all blocks `B ∈ blocks G`. -/
theorem treeWeightSum_eq_finprod_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (σ : β → ℝ) :
    treeWeightSum G σ = ∏ᶠ B ∈ blocks G, treeWeightSum (blockSubgraph G B) σ := by
  have hΓfin := G.finite_spanningTreeSets
  have htw : ∑ᶠ γ ∈ G.spanningTreeSets, treeWeight G σ γ =
      ∑ᶠ γ ∈ G.spanningTreeSets,
        ∏ᶠ B ∈ blocks G, treeWeight (blockSubgraph G B) σ (γ ∩ E(blockSubgraph G B)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    exact Finset.sum_congr rfl fun γ hγ ↦
      treeWeight_eq_finprod_blocks (G := G)
        (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1 σ
  rw [treeWeightSum_def, htw, finsum_spanningTreeSets_finprod_blocks hG]
  simp_rw [← treeWeightSum_def]

/-- **Block product factorization of `UST_σ`.** Under positive edge weights `σ` on a finite
connected loopless multigraph `G`, the `UST_σ` probability of any spanning tree `γ` equals the
product of the block `UST_σ` probabilities of `γ ∩ E(blockSubgraph G B)` over `B ∈ blocks G`. -/
theorem wustPMF_eq_finprod_blocks [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected)
    {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) {γ : Set β} (hγ : γ ∈ G.spanningTreeSets) :
    wustPMF G σ γ =
      ∏ᶠ B ∈ blocks G, wustPMF (blockSubgraph G B) σ (γ ∩ E(blockSubgraph G B)) := by
  have hBfin : (blocks G).Finite := finite_blocks (G := G)
  have hγ_blocks := (mem_spanningTreeSets_iff_forall_blocks hG).mp hγ
  rw [wustPMF_of_mem G σ hγ, div_eq_iff (treeWeightSum_pos hG hσ).ne',
    treeWeight_eq_finprod_blocks (G := G) hγ_blocks.1 σ, treeWeightSum_eq_finprod_blocks hG σ,
    finprod_mem_eq_finite_toFinset_prod _ hBfin, finprod_mem_eq_finite_toFinset_prod _ hBfin,
    finprod_mem_eq_finite_toFinset_prod _ hBfin, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun B hB ↦ ?_
  have hB_mem : B ∈ blocks G := hBfin.mem_toFinset.mp hB
  have hσB : IsPosEdgeWeights (blockSubgraph G B) σ :=
    fun e he ↦ hσ e ((blockSubgraph_le G B).edgeSet_mono he)
  rw [wustPMF_of_mem (blockSubgraph G B) σ (hγ_blocks.2 B hB_mem),
    div_mul_cancel₀ _ (treeWeightSum_pos (connected_blockSubgraph hB_mem) hσB).ne']

/-- **Block restriction invariance of `UST_σ` marginal edge usage.** Under positive edge weights `σ`
on a finite connected loopless multigraph `G`, the marginal inclusion probability of any edge
`e ∈ E(blockSubgraph G B)` (`B ∈ blocks G`) in `wustPMF (blockSubgraph G B) σ` coincides with its
marginal inclusion probability in `wustPMF G σ`. -/
theorem edgeUsage_wustPMF_blockSubgraph_eq [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) {B : Set V(G)}
    (hB : B ∈ blocks G) {e : β} (he : e ∈ E(blockSubgraph G B)) :
    edgeUsage (blockSubgraph G B) (wustPMF (blockSubgraph G B) σ) e =
      edgeUsage G (wustPMF G σ) e := by
  classical
  have hBfin : (blocks G).Finite := finite_blocks (G := G)
  have hΓfin := G.finite_spanningTreeSets
  let φ : Set V(G) → Set β → ℝ := fun B' γB ↦
    (if B' = B then edgeUsageMatrix (blockSubgraph G B) γB e else 1) *
      wustPMF (blockSubgraph G B') σ γB
  have hprod_eq := finsum_spanningTreeSets_finprod_blocks hG φ
  have hlhs : (∑ᶠ γ ∈ G.spanningTreeSets, ∏ᶠ B' ∈ blocks G, φ B' (γ ∩ E(blockSubgraph G B'))) =
      edgeUsage G (wustPMF G σ) e := by
    rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
      finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγ_mem := hΓfin.mem_toFinset.mp hγ
    rw [finprod_mem_eq_finite_toFinset_prod _ hBfin]
    dsimp only [φ]
    have hB_fin : B ∈ hBfin.toFinset := hBfin.mem_toFinset.mpr hB
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' hBfin.toFinset B
        (fun B' ↦ edgeUsageMatrix (blockSubgraph G B) (γ ∩ E(blockSubgraph G B')) e)]
    simp only [hB_fin, ↓reduceIte]
    rw [← finprod_mem_eq_finite_toFinset_prod _ hBfin,
      ← wustPMF_eq_finprod_blocks hG hσ hγ_mem]
    congr 1
    by_cases heγ : e ∈ γ
    · have heγB : e ∈ γ ∩ E(blockSubgraph G B) := ⟨heγ, he⟩
      rw [edgeUsageMatrix_of_mem (blockSubgraph G B) heγB, edgeUsageMatrix_of_mem G heγ]
    · have heγB : e ∉ γ ∩ E(blockSubgraph G B) := fun h ↦ heγ h.1
      rw [edgeUsageMatrix_of_notMem (blockSubgraph G B) heγB, edgeUsageMatrix_of_notMem G heγ]
  have hrhs : (∏ᶠ B' ∈ blocks G, ∑ᶠ γB ∈ (blockSubgraph G B').spanningTreeSets, φ B' γB) =
      edgeUsage (blockSubgraph G B) (wustPMF (blockSubgraph G B) σ) e := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hBfin,
      Finset.prod_eq_single B (fun B' hB' hne ↦ ?_)
        (fun hnot ↦ (hnot (hBfin.mem_toFinset.mpr hB)).elim)]
    · dsimp only [φ]
      simp only [↓reduceIte]
      rw [← edgeUsage_def]
    · have hB'_mem : B' ∈ blocks G := hBfin.mem_toFinset.mp hB'
      have hσB' : IsPosEdgeWeights (blockSubgraph G B') σ :=
        fun f hf ↦ hσ f ((blockSubgraph_le G B').edgeSet_mono hf)
      dsimp only [φ]
      simp only [hne, ↓reduceIte, one_mul]
      exact (isPosTreePMF_wustPMF (connected_blockSubgraph hB'_mem) hσB').2
  rw [← hrhs, ← hlhs, hprod_eq]

end BlockProduct

/-! ### 2. Block Characterization of Homogeneity and Minimizers -/

section BlockHomogeneityAndMinimizers
variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma ncard_vertexSet_blockSubgraph_sub_one_pos [Finite V(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsEdgePMF G βw) {B : Set V(G)} (hB : B ∈ blocks G) :
    (0 : ℝ) < (V(blockSubgraph G B).ncard : ℝ) - 1 := by
  have hV : V(G).Nontrivial :=
    (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hβ.edgeSet_nonempty
  have hmem := blockSubgraph_mem_edgeInducedSubgraphs hG hV hB
  have h2 : (2 : ℝ) ≤ (V(blockSubgraph G B).ncard : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hmem)
  linarith

/-- **Block edge-mass formula under `β`-homogeneity.** If a finite connected loopless multigraph `G`
is `β`-homogeneous, then for every block `B ∈ blocks G` the total `β`-mass on
`E(blockSubgraph G B)` equals `(|V(G_B)| - 1) / (|V(G)| - 1)`. -/
theorem finsum_blockSubgraph_eq_of_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hhom : IsBetaHomogeneous G βw) {B : Set V(G)}
    (hB : B ∈ blocks G) :
    ∑ᶠ e ∈ E(blockSubgraph G B), βw e =
      ((V(blockSubgraph G B).ncard : ℝ) - 1) / ((V(G).ncard : ℝ) - 1) := by
  obtain ⟨_, μ, hμ, hη⟩ := (isBetaHomogeneous_iff G βw).mp hhom
  have hEBfin : E(blockSubgraph G B).Finite := Set.toFinite E(blockSubgraph G B)
  have hΓfin := G.finite_spanningTreeSets
  have hsum_usage : ∑ᶠ e ∈ E(blockSubgraph G B), edgeUsage G μ e =
      (V(blockSubgraph G B).ncard : ℝ) - 1 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hEBfin, Finset.sum_congr rfl fun e _ ↦ by
      rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin], Finset.sum_comm]
    have htree : ∀ γ ∈ hΓfin.toFinset,
        ∑ e ∈ hEBfin.toFinset, edgeUsageMatrix G γ e * μ γ =
          ((V(blockSubgraph G B).ncard : ℝ) - 1) * μ γ := fun γ hγ ↦ by
      rw [← Finset.sum_mul]
      have hγ_mem := hΓfin.mem_toFinset.mp hγ
      have hTB := ((mem_spanningTreeSets_iff_forall_blocks hG).mp hγ_mem).2 B hB
      obtain ⟨_, -, hcard⟩ :=
        (blockSubgraph G B).mem_spanningTreeSets_iff_connected_and_ncard.mp hTB
      have hγBfin : (γ ∩ E(blockSubgraph G B)).Finite := hEBfin.subset inter_subset_right
      rw [← Finset.sum_subset (fun e he ↦ hEBfin.mem_toFinset.mpr (hγBfin.mem_toFinset.mp he).2)
          (fun e heEB henot ↦ by
            have henotγ : e ∉ γ := fun heγ ↦
              henot (hγBfin.mem_toFinset.mpr ⟨heγ, hEBfin.mem_toFinset.mp heEB⟩)
            rw [edgeUsageMatrix_of_notMem G henotγ]),
        Finset.sum_congr rfl (fun e he ↦ edgeUsageMatrix_of_mem G (hγBfin.mem_toFinset.mp he).1),
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hγBfin]
      have hcast : ((γ ∩ E(blockSubgraph G B)).ncard : ℝ) + 1 =
          (V(blockSubgraph G B).ncard : ℝ) := by exact_mod_cast hcard
      congr 1; linarith
    rw [Finset.sum_congr rfl htree, ← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin,
      ((isTreePMF_iff G μ).mp hμ).2, mul_one]
  rw [finsum_mem_eq_finite_toFinset_sum _ hEBfin, Finset.sum_congr rfl fun e he ↦
    (hη e ((blockSubgraph_le G B).edgeSet_mono (hEBfin.mem_toFinset.mp he))).symm,
    ← Finset.sum_div, ← finsum_mem_eq_finite_toFinset_sum _ hEBfin, hsum_usage]

private lemma mul_blockEdgePMF_eq_of_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hhom : IsBetaHomogeneous G βw) {B : Set V(G)}
    (hB : B ∈ blocks G) (e : β) :
    ((V(blockSubgraph G B).ncard : ℝ) - 1) * blockEdgePMF G βw B e =
      ((V(G).ncard : ℝ) - 1) * βw e := by
  have hβ := ((isBetaHomogeneous_iff G βw).mp hhom).1
  have hVG_pos := hβ.ncard_vertexSet_sub_one_pos hG
  have hVB_pos := ncard_vertexSet_blockSubgraph_sub_one_pos hG hβ hB
  rw [blockEdgePMF_apply, finsum_blockSubgraph_eq_of_isBetaHomogeneous hG hhom hB]
  field_simp [hVG_pos.ne', hVB_pos.ne']

/-- **Block inheritance of `β`-homogeneity.** If a finite connected loopless multigraph `G` is
`β`-homogeneous, then every block subgraph `blockSubgraph G B` (`B ∈ blocks G`) is
`β_B`-homogeneous with respect to `blockEdgePMF G βw B`. -/
theorem isBetaHomogeneous_blockSubgraph [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hhom : IsBetaHomogeneous G βw) {B : Set V(G)}
    (hB : B ∈ blocks G) :
    IsBetaHomogeneous (blockSubgraph G B) (blockEdgePMF G βw B) := by
  classical
  obtain ⟨hβ, μ, hμ, hη⟩ := (isBetaHomogeneous_iff G βw).mp hhom
  have hVG_pos := hβ.ncard_vertexSet_sub_one_pos hG
  have hVB_pos := ncard_vertexSet_blockSubgraph_sub_one_pos hG hβ hB
  have hS_eq := finsum_blockSubgraph_eq_of_isBetaHomogeneous hG hhom hB
  have hS_pos : 0 < ∑ᶠ f ∈ E(blockSubgraph G B), βw f :=
    hS_eq ▸ div_pos hVB_pos hVG_pos
  have hEBfin : E(blockSubgraph G B).Finite := Set.toFinite E(blockSubgraph G B)
  have hβB_pmf : IsEdgePMF (blockSubgraph G B) (blockEdgePMF G βw B) := by
    rw [isEdgePMF_iff]
    refine ⟨fun e he ↦ div_nonneg
      (((isEdgePMF_iff G βw).mp hβ).1 e ((blockSubgraph_le G B).edgeSet_mono he)) hS_pos.le, ?_⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hEBfin]
    simp_rw [blockEdgePMF_apply]
    rw [← Finset.sum_div, ← finsum_mem_eq_finite_toFinset_sum _ hEBfin, div_self hS_pos.ne']
  have hΓfin := G.finite_spanningTreeSets
  have hΓBfin := (blockSubgraph G B).finite_spanningTreeSets
  let μB : Set β → ℝ := fun γB ↦
    ∑ᶠ γ ∈ G.spanningTreeSets, if γ ∩ E(blockSubgraph G B) = γB then μ γ else 0
  have hμ_pmf := (isTreePMF_iff G μ).mp hμ
  have hμB_pmf : IsTreePMF (blockSubgraph G B) μB := by
    rw [isTreePMF_iff]
    refine ⟨fun γB _ ↦ finsum_nonneg fun γ ↦ finsum_nonneg fun hγ ↦ ?_, ?_⟩
    · split_ifs
      · exact hμ_pmf.1 γ hγ
      · exact le_rfl
    · rw [finsum_mem_eq_finite_toFinset_sum _ hΓBfin, Finset.sum_congr rfl fun γB _ ↦
        finsum_mem_eq_finite_toFinset_sum _ hΓfin, Finset.sum_comm]
      have hinner : ∀ γ ∈ hΓfin.toFinset,
          (∑ x ∈ hΓBfin.toFinset, if γ ∩ E(blockSubgraph G B) = x then μ γ else 0) = μ γ :=
        fun γ hγ ↦ by
          have hTB_fin := hΓBfin.mem_toFinset.mpr
            (((mem_spanningTreeSets_iff_forall_blocks hG).mp
              (hΓfin.mem_toFinset.mp hγ)).2 B hB)
          simp only [Finset.sum_ite_eq, hTB_fin, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hμ_pmf.2]
  refine (isBetaHomogeneous_iff _ _).mpr ⟨hβB_pmf, μB, hμB_pmf, fun e he ↦ ?_⟩
  have husage_eq : edgeUsage (blockSubgraph G B) μB e = edgeUsage G μ e := by
    rw [edgeUsage_def, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓBfin,
      finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    have hexpand : (∑ γB ∈ hΓBfin.toFinset, edgeUsageMatrix (blockSubgraph G B) γB e * μB γB) =
        ∑ γB ∈ hΓBfin.toFinset, ∑ γ ∈ hΓfin.toFinset,
          edgeUsageMatrix (blockSubgraph G B) γB e *
            (if γ ∩ E(blockSubgraph G B) = γB then μ γ else 0) :=
      Finset.sum_congr rfl fun γB _ ↦ by
        dsimp only [μB]
        rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin, Finset.mul_sum]
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hTB_fin := hΓBfin.mem_toFinset.mpr
      (((mem_spanningTreeSets_iff_forall_blocks hG).mp (hΓfin.mem_toFinset.mp hγ)).2 B hB)
    have hite : ∀ x ∈ hΓBfin.toFinset,
        edgeUsageMatrix (blockSubgraph G B) x e *
          (if γ ∩ E(blockSubgraph G B) = x then μ γ else 0) =
          if γ ∩ E(blockSubgraph G B) = x then
            edgeUsageMatrix (blockSubgraph G B) (γ ∩ E(blockSubgraph G B)) e * μ γ else 0 :=
      fun x _ ↦ by split_ifs with h <;> [subst h; skip] <;> simp
    rw [Finset.sum_congr rfl hite]
    simp only [Finset.sum_ite_eq, hTB_fin, ↓reduceIte]
    congr 1
    by_cases heγ : e ∈ γ
    · have heγB : e ∈ γ ∩ E(blockSubgraph G B) := ⟨heγ, he⟩
      rw [edgeUsageMatrix_of_mem (blockSubgraph G B) heγB, edgeUsageMatrix_of_mem G heγ]
    · have heγB : e ∉ γ ∩ E(blockSubgraph G B) := fun h ↦ heγ h.1
      rw [edgeUsageMatrix_of_notMem (blockSubgraph G B) heγB, edgeUsageMatrix_of_notMem G heγ]
  rw [husage_eq, div_eq_iff hVB_pos.ne', mul_comm,
    mul_blockEdgePMF_eq_of_isBetaHomogeneous hG hhom hB e, mul_comm, ← div_eq_iff hVG_pos.ne']
  exact hη e ((blockSubgraph_le G B).edgeSet_mono he)

/-- **Block additivity of the scale-invariant objective `g(σ)`.** On a finite connected loopless
`β`-homogeneous multigraph `G`, `scaleInvObj G βw σ` decomposes for all positive edge weights `σ`
as the sum of `scaleInvObj (blockSubgraph G B) (blockEdgePMF G βw B) σ` over `B ∈ blocks G`. -/
theorem scaleInvObj_eq_finsum_blocks_of_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw σ : β → ℝ} (hhom : IsBetaHomogeneous G βw)
    (hσ : IsPosEdgeWeights G σ) :
    scaleInvObj G βw σ =
      ∑ᶠ B ∈ blocks G, scaleInvObj (blockSubgraph G B) (blockEdgePMF G βw B) σ := by
  have hBfin : (blocks G).Finite := finite_blocks (G := G)
  have hlog_tw : Real.log (treeWeightSum G σ) =
      ∑ B ∈ hBfin.toFinset, Real.log (treeWeightSum (blockSubgraph G B) σ) := by
    rw [treeWeightSum_eq_finprod_blocks hG σ, finprod_mem_eq_finite_toFinset_prod _ hBfin]
    refine Real.log_prod fun B hB ↦ ?_
    have hB_mem : B ∈ blocks G := hBfin.mem_toFinset.mp hB
    have hσB : IsPosEdgeWeights (blockSubgraph G B) σ :=
      fun e he ↦ hσ e ((blockSubgraph_le G B).edgeSet_mono he)
    exact (treeWeightSum_pos (connected_blockSubgraph hB_mem) hσB).ne'
  have hlin : ((V(G).ncard : ℝ) - 1) * (∑ᶠ e ∈ E(G), βw e * Real.log (σ e)) =
      ∑ B ∈ hBfin.toFinset, ((V(blockSubgraph G B).ncard : ℝ) - 1) *
        ∑ᶠ e ∈ E(blockSubgraph G B), blockEdgePMF G βw B e * Real.log (σ e) := by
    rw [finsum_subset_eq_finsum_blocks (G := G) Subset.rfl (fun e ↦ βw e * Real.log (σ e)),
      finsum_mem_eq_finite_toFinset_sum _ hBfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hB_mem : B ∈ blocks G := hBfin.mem_toFinset.mp hB
    have hEBfin : E(blockSubgraph G B).Finite := Set.toFinite E(blockSubgraph G B)
    rw [inter_eq_right.mpr (blockSubgraph_le G B).edgeSet_mono,
      finsum_mem_eq_finite_toFinset_sum _ hEBfin, finsum_mem_eq_finite_toFinset_sum _ hEBfin,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← mul_assoc, ← mul_blockEdgePMF_eq_of_isBetaHomogeneous hG hhom hB_mem e, mul_assoc]
  rw [scaleInvObj_def, hlog_tw, hlin, ← Finset.sum_sub_distrib,
    finsum_mem_eq_finite_toFinset_sum _ hBfin]
  exact Finset.sum_congr rfl fun B _ ↦ (scaleInvObj_def _ _ _).symm

private lemma wustPMF_congr_on_edgeSet {H : Graph α β} [Finite E(H)] {σ₁ σ₂ : β → ℝ}
    (hEq : ∀ e ∈ E(H), σ₁ e = σ₂ e) : wustPMF H σ₁ = wustPMF H σ₂ := by
  have hEfin : E(H).Finite := Set.toFinite E(H)
  have hΓfin := H.finite_spanningTreeSets
  have htw : ∀ {γ : Set β}, γ ⊆ E(H) → treeWeight H σ₁ γ = treeWeight H σ₂ γ := fun {γ} hγ ↦ by
    have hγfin : γ.Finite := hEfin.subset hγ
    rw [treeWeight_def, treeWeight_def, finprod_mem_eq_finite_toFinset_prod _ hγfin,
      finprod_mem_eq_finite_toFinset_prod _ hγfin]
    exact Finset.prod_congr rfl fun e he ↦ hEq e (hγ (hγfin.mem_toFinset.mp he))
  have hsum : treeWeightSum H σ₁ = treeWeightSum H σ₂ := by
    rw [treeWeightSum_def, treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
      finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    exact Finset.sum_congr rfl fun γ hγ ↦
      htw (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1
  funext γ
  by_cases hγ : γ ∈ H.spanningTreeSets
  · rw [wustPMF_of_mem H σ₁ hγ, wustPMF_of_mem H σ₂ hγ,
      htw (mem_spanningTreeSets_iff.mp hγ).1, hsum]
  · rw [wustPMF_of_notMem H σ₁ hγ, wustPMF_of_notMem H σ₂ hγ]

/-- **Block characterization of strict `β`-homogeneity.** A finite connected loopless multigraph `G`
is strictly `β`-homogeneous if and only if `G` is `β`-homogeneous and every block subgraph
`blockSubgraph G B` (`B ∈ blocks G`) is strictly `β_B`-homogeneous for `blockEdgePMF G βw B`. -/
theorem isStrictlyBetaHomogeneous_iff_forall_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} :
    IsStrictlyBetaHomogeneous G βw ↔ IsBetaHomogeneous G βw ∧
      ∀ B ∈ blocks G, IsStrictlyBetaHomogeneous (blockSubgraph G B) (blockEdgePMF G βw B) := by
  classical
  refine ⟨fun hstrict ↦ ?_, fun ⟨hhom, hall⟩ ↦ ?_⟩
  · have hhom : IsBetaHomogeneous G βw := hstrict.isBetaHomogeneous hG
    obtain ⟨hβ, σ, hσ, hη⟩ := (isStrictlyBetaHomogeneous_iff G βw).mp hstrict
    have hVG_pos := hβ.ncard_vertexSet_sub_one_pos hG
    refine ⟨hhom, fun B hB ↦ ?_⟩
    have hVB_pos := ncard_vertexSet_blockSubgraph_sub_one_pos hG hβ hB
    have hβB := ((isBetaHomogeneous_iff _ _).mp (isBetaHomogeneous_blockSubgraph hG hhom hB)).1
    have hσB : IsPosEdgeWeights (blockSubgraph G B) σ :=
      fun e he ↦ hσ e ((blockSubgraph_le G B).edgeSet_mono he)
    refine (isStrictlyBetaHomogeneous_iff _ _).mpr ⟨hβB, σ, hσB, fun e he ↦ ?_⟩
    rw [edgeUsage_wustPMF_blockSubgraph_eq hG hσ hB he, div_eq_iff hVB_pos.ne', mul_comm,
      mul_blockEdgePMF_eq_of_isBetaHomogeneous hG hhom hB e, mul_comm, ← div_eq_iff hVG_pos.ne']
    exact hη e ((blockSubgraph_le G B).edgeSet_mono he)
  · have hβ := ((isBetaHomogeneous_iff G βw).mp hhom).1
    have hVG_pos := hβ.ncard_vertexSet_sub_one_pos hG
    let σ : β → ℝ := fun e ↦
      if he : ∃ B ∈ blocks G, e ∈ E(blockSubgraph G B) then
        ((isStrictlyBetaHomogeneous_iff _ _).mp (hall he.choose he.choose_spec.1)).2.choose e
      else 1
    have hσ_agree : ∀ B (hB : B ∈ blocks G), ∀ e ∈ E(blockSubgraph G B),
        σ e = ((isStrictlyBetaHomogeneous_iff _ _).mp (hall B hB)).2.choose e := by
      intro B hB e he
      have hex : ∃ B' ∈ blocks G, e ∈ E(blockSubgraph G B') := ⟨B, hB, he⟩
      have hEqB : hex.choose = B := by
        by_contra hne
        exact disjoint_left.mp
          (disjoint_edgeSet_blockSubgraph hex.choose_spec.1 hB hne) hex.choose_spec.2 he
      dsimp only [σ]
      simp only [hex, ↓reduceDIte]
      cases hEqB
      rfl
    have hσ_pos : IsPosEdgeWeights G σ := by
      rw [isPosEdgeWeights_iff]
      intro e he
      have heU : e ∈ ⋃ B ∈ blocks G, E(blockSubgraph G B) :=
        (iUnion_edgeSet_blockSubgraph (G := G)).symm ▸ he
      obtain ⟨B, hB, heB⟩ := mem_iUnion₂.mp heU
      rw [hσ_agree B hB e heB]
      exact ((isStrictlyBetaHomogeneous_iff _ _).mp (hall B hB)).2.choose_spec.1 e heB
    refine (isStrictlyBetaHomogeneous_iff G βw).mpr ⟨hβ, σ, hσ_pos, fun e he ↦ ?_⟩
    have heU : e ∈ ⋃ B ∈ blocks G, E(blockSubgraph G B) :=
      (iUnion_edgeSet_blockSubgraph (G := G)).symm ▸ he
    obtain ⟨B, hB, heB⟩ := mem_iUnion₂.mp heU
    have hVB_pos := ncard_vertexSet_blockSubgraph_sub_one_pos hG hβ hB
    let σB := ((isStrictlyBetaHomogeneous_iff _ _).mp (hall B hB)).2.choose
    have hηB := ((isStrictlyBetaHomogeneous_iff _ _).mp (hall B hB)).2.choose_spec.2 e heB
    have hwust_eq : wustPMF (blockSubgraph G B) σ = wustPMF (blockSubgraph G B) σB :=
      wustPMF_congr_on_edgeSet (hσ_agree B hB)
    rw [← edgeUsage_wustPMF_blockSubgraph_eq hG hσ_pos hB heB, hwust_eq,
      div_eq_iff hVG_pos.ne', mul_comm,
      ← mul_blockEdgePMF_eq_of_isBetaHomogeneous hG hhom hB e, mul_comm, ← div_eq_iff hVB_pos.ne']
    exact hηB

private lemma exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous {H : Graph α β}
    [Finite V(H)] [Finite E(H)] [H.Loopless] (hH : H.Connected) {βw : β → ℝ}
    (hβ : IsEdgePMF H βw) :
    (∃ σ, IsMinDetMinimizer H βw σ) ↔ IsStrictlyBetaHomogeneous H βw := by
  refine ⟨fun ⟨σ, hmin⟩ ↦ hmin.isStrictlyBetaHomogeneous hH hβ, fun hstrict ↦ ?_⟩
  obtain ⟨_, σ, hσ, hη⟩ := (isStrictlyBetaHomogeneous_iff H βw).mp hstrict
  have hVH_pos := hβ.ncard_vertexSet_sub_one_pos hH
  refine ⟨normalizeEdgeWeights H βw σ,
    (isMinOn_scaleInvObj_iff_isMinDetMinimizer_normalizeEdgeWeights hH hβ hσ).mp ?_⟩
  refine (isMinOn_scaleInvObj_iff_edgeUsage_wustPMF hH hσ).mpr fun e he ↦ ?_
  rw [mul_comm, ← div_eq_iff hVH_pos.ne']
  exact hη e he

/-- **Block characterization of global minimizer existence.** On a finite connected loopless
`β`-homogeneous multigraph `G`, the parameterized minimum determinant problem for `βw` admits a
minimizer if and only if each block subgraph `blockSubgraph G B` (`B ∈ blocks G`) admits a
minimizer for `blockEdgePMF G βw B`. -/
theorem exists_isMinDetMinimizer_iff_forall_blocks [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hhom : IsBetaHomogeneous G βw) :
    (∃ σ, IsMinDetMinimizer G βw σ) ↔
      ∀ B ∈ blocks G, ∃ σB, IsMinDetMinimizer (blockSubgraph G B) (blockEdgePMF G βw B) σB := by
  have hβ := ((isBetaHomogeneous_iff G βw).mp hhom).1
  rw [exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous hG hβ,
    isStrictlyBetaHomogeneous_iff_forall_blocks hG, and_iff_right hhom]
  refine forall₂_congr fun B hB ↦ ?_
  have hβB := ((isBetaHomogeneous_iff _ _).mp (isBetaHomogeneous_blockSubgraph hG hhom hB)).1
  exact (exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous
    (connected_blockSubgraph hB) hβB).symm

end BlockHomogeneityAndMinimizers

/-! ### 3. Explicit Two-Vertex Minimizer, Minimizing Sequences, and Degeneration -/

section TwoVertexAndDegeneration
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Closed-form minimizer on two-vertex connected loopless multigraphs.** Whenever `|V(G)| = 2`
and `βw` is a positive edge PMF on a finite connected loopless multigraph `G`, the normalized
weight vector `normalizeEdgeWeights G βw βw` minimizes the minimum determinant problem and `G` is
strictly `βw`-homogeneous. -/
theorem exists_isMinDetMinimizer_of_ncard_vertexSet_eq_two [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hG : G.Connected) (hV : V(G).ncard = 2) {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) :
    IsMinDetMinimizer G βw (normalizeEdgeWeights G βw βw) ∧ IsStrictlyBetaHomogeneous G βw := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hVGfin : V(G).Finite := Set.toFinite V(G)
  have hst_iff : ∀ γ : Set β, γ ∈ G.spanningTreeSets ↔ ∃ e ∈ E(G), γ = {e} := fun γ ↦ by
    rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
    refine ⟨fun ⟨hsub, _, hcard⟩ ↦ ?_, fun ⟨e, he, hEq⟩ ↦ ?_⟩
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : γ.ncard = 1)
      exact ⟨e, hsub (mem_singleton e), rfl⟩
    · subst hEq
      obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
      have hVpair : V(G) = {u, v} := (Set.eq_of_subset_of_ncard_le
        (pair_subset huv.left_mem huv.right_mem) (by rw [hV, Set.ncard_pair huv.ne]) hVGfin).symm
      have hconn_e : (G.restrict {e}).Connected := by
        rw [connected_iff_forall_reachable]
        refine ⟨⟨u, by rw [vertexSet_restrict]; exact huv.left_mem⟩, fun x y hx hy ↦ ?_⟩
        rw [vertexSet_restrict, hVpair] at hx hy
        have hlk : (G.restrict {e}).IsLink e u v :=
          (restrict_isLink G {e} e u v).mpr ⟨mem_singleton e, huv⟩
        have hru : ∀ z ∈ ({u, v} : Set α), (G.restrict {e}).Reachable z u := by
          rintro z (rfl | rfl)
          · exact Reachable.refl (by rw [vertexSet_restrict]; exact huv.left_mem)
          · exact hlk.symm.reachable
        exact (hru x hx).trans (hru y hy).symm
      exact ⟨singleton_subset_iff.mpr he, hconn_e, by rw [Set.ncard_singleton, hV]⟩
  have hΓfin := G.finite_spanningTreeSets
  have hbij : ∀ f : Set β → ℝ,
      ∑ γ ∈ hΓfin.toFinset, f γ = ∑ e ∈ hEfin.toFinset, f {e} := fun f ↦
    (Finset.sum_bij (fun e _ ↦ ({e} : Set β))
      (fun e he ↦ hΓfin.mem_toFinset.mpr ((hst_iff {e}).mpr ⟨e, hEfin.mem_toFinset.mp he, rfl⟩))
      (fun _ _ _ _ h ↦ Set.singleton_injective h)
      (fun γ hγ ↦ by
        obtain ⟨e, he, rfl⟩ := (hst_iff γ).mp (hΓfin.mem_toFinset.mp hγ)
        exact ⟨e, hEfin.mem_toFinset.mpr he, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have htw_sum : treeWeightSum G βw = 1 := by
    rw [treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin, hbij,
      Finset.sum_congr rfl fun e _ ↦ by rw [treeWeight_def, finprod_mem_singleton],
      ← finsum_mem_eq_finite_toFinset_sum _ hEfin]
    exact ((isPosEdgePMF_iff G βw).mp hβ).2
  have hmin : IsMinDetMinimizer G βw (normalizeEdgeWeights G βw βw) := by
    refine (isMinOn_scaleInvObj_iff_isMinDetMinimizer_normalizeEdgeWeights hG
      hβ.isEdgePMF hβ.isPosEdgeWeights).mp ?_
    refine (isMinOn_scaleInvObj_iff_edgeUsage_wustPMF hG hβ.isPosEdgeWeights).mpr fun e₀ he₀ ↦ ?_
    rw [edgeUsage_wustPMF_eq_div (G := G) βw e₀, htw_sum, div_one,
      finsum_mem_eq_finite_toFinset_sum _ hΓfin, hbij]
    have hterm : ∀ e ∈ hEfin.toFinset,
        edgeUsageMatrix G {e} e₀ * treeWeight G βw {e} = if e = e₀ then βw e₀ else 0 :=
      fun e _ ↦ by
        rw [treeWeight_def, finprod_mem_singleton]
        by_cases h : e = e₀
        · subst h; rw [edgeUsageMatrix_of_mem G (mem_singleton e), one_mul]; simp
        · rw [edgeUsageMatrix_of_notMem G (fun hm ↦ h (mem_singleton_iff.mp hm).symm), zero_mul]
          simp [h]
    have he₀_fin := hEfin.mem_toFinset.mpr he₀
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', he₀_fin, ↓reduceIte, hV]
    ring
  exact ⟨hmin, hmin.isStrictlyBetaHomogeneous hG hβ.isEdgePMF⟩

/-- Every multigraph `G` and edge-exponent function `βw` admits a minimizing sequence for the
parameterized minimum determinant problem. -/
theorem exists_isMinDetMinSeq (G : Graph α β) (βw : β → ℝ) :
    ∃ σseq, IsMinDetMinSeq G βw σseq := by
  have hex : ∀ k : ℕ, ∃ σ ∈ minDetFeasible G βw,
      treeWeightSum G σ < minDetInf G βw + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hlt⟩ :=
      Real.lt_sInf_add_pos ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) hpos
    exact ⟨σ, hσ, hlt⟩
  refine ⟨fun k ↦ (hex k).choose, (isMinDetMinSeq_iff G βw _).mpr
    ⟨fun k ↦ (hex k).choose_spec.1, ?_⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k ↦ minDetInf_le_of_mem_minDetFeasible (hex k).choose_spec.1)
    (fun k ↦ (hex k).choose_spec.2.le)
  simpa only [add_zero] using (tendsto_const_nhds (x := minDetInf G βw)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma exists_strictMono_tendsto_zero_of_forall_pos_exists_lt {f : ℕ → ℝ}
    (hf_pos : ∀ k, 0 < f k) (hinf : ∀ M > 0, ∃ k, f k < M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ f (ψ k)) atTop (𝓝 0) := by
  have hstep : ∀ n : ℕ, ∃ k, n < k ∧ f k < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    let δ : ℝ := min (1 / ((n : ℝ) + 1)) ((Finset.range (n + 1)).inf' hne f)
    have hδ_pos : 0 < δ := lt_min (by positivity) ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ hf_pos j)
    obtain ⟨k, hk⟩ := hinf δ hδ_pos
    have hnk : n < k := by
      by_contra hle; have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hge : δ ≤ f k := le_trans (min_le_right _ _) (Finset.inf'_le f hmem); linarith
    exact ⟨k, hnk, lt_of_lt_of_le hk (min_le_left _ _)⟩
  let ψ : ℕ → ℕ := fun n ↦ Nat.recOn n (hstep 0).choose fun _ prev ↦ (hstep prev).choose
  have hψ_lt : ∀ n, ψ n < ψ (n + 1) := fun n ↦ (hstep (ψ n)).choose_spec.1
  refine ⟨ψ, strictMono_nat_of_lt_succ hψ_lt, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ (hf_pos (ψ (n + 1))).le) (fun n ↦ (hstep (ψ n)).choose_spec.2.le)
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (strictMono_nat_of_lt_succ hψ_lt).tendsto_atTop

private lemma exists_subseq_partition_zero_and_lowerBound :
    ∀ (n : ℕ) {S : Set β}, S.Finite → S.ncard = n → ∀ {τ : ℕ → β → ℝ},
      (∀ k, ∀ e ∈ S, 0 < τ k e) → ∃ (φ : ℕ → ℕ) (E₀ : Set β) (M : ℝ),
        StrictMono φ ∧ E₀ ⊆ S ∧ 0 < M ∧ (∀ e ∈ E₀, Tendsto (fun k ↦ τ (φ k) e) atTop (𝓝 0)) ∧
          (∀ k, ∀ e ∈ S \ E₀, M ≤ τ (φ k) e)
  | 0, S, hS, hcard, _, _ => by
    have hS_empty : S = ∅ := (Set.ncard_eq_zero hS).mp hcard; subst hS_empty
    exact ⟨id, ∅, 1, strictMono_id, Subset.rfl, one_pos, fun _ h ↦ h.elim, fun _ _ h ↦ h.1.elim⟩
  | n + 1, S, hS, hcard, τ, hτ => by
    classical
    by_cases hbdd : ∀ e ∈ S, ∃ M > 0, ∀ k, M ≤ τ k e
    · have hSne : hS.toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
        rw [Set.ncard_eq_toFinset_card S hS, hemp, Finset.card_empty] at hcard; omega
      let Mf : β → ℝ := fun e ↦ if he : e ∈ S then (hbdd e he).choose else 1
      let M : ℝ := hS.toFinset.inf' hSne Mf
      have hM_pos : 0 < M := (Finset.lt_inf'_iff hSne).mpr fun e he ↦ by
        have heS := hS.mem_toFinset.mp he; dsimp only [Mf]; simp only [heS, ↓reduceDIte]
        exact (hbdd e heS).choose_spec.1
      refine ⟨id, ∅, M, strictMono_id, empty_subset S, hM_pos, fun _ h ↦ h.elim, fun k e he ↦ ?_⟩
      refine le_trans (Finset.inf'_le Mf (hS.mem_toFinset.mpr he.1)) ?_
      dsimp only [Mf]; simp only [he.1, ↓reduceDIte]; exact (hbdd e he.1).choose_spec.2 k
    · push Not at hbdd; obtain ⟨e₀, he₀S, hinf_e₀⟩ := hbdd
      obtain ⟨ψ, hψ_mono, hψ_zero⟩ :=
        exists_strictMono_tendsto_zero_of_forall_pos_exists_lt (fun k ↦ hτ k e₀ he₀S) hinf_e₀
      have hS'card : (S \ {e₀}).ncard = n := by
        rw [Set.ncard_sdiff_singleton_of_mem he₀S, hcard]; omega
      obtain ⟨φ', E₀', M, hφ'_mono, hE₀'_sub, hM_pos, hE₀'_zero, hM_le⟩ :=
        exists_subseq_partition_zero_and_lowerBound n hS.sdiff hS'card
          (τ := fun k ↦ τ (ψ k)) (fun k e he ↦ hτ (ψ k) e he.1)
      refine ⟨ψ ∘ φ', insert e₀ E₀', M, hψ_mono.comp hφ'_mono,
        insert_subset he₀S (hE₀'_sub.trans sdiff_subset), hM_pos, ?_, ?_⟩
      · rintro e (rfl | he')
        · exact hψ_zero.comp hφ'_mono.tendsto_atTop
        · exact hE₀'_zero e he'
      · intro k e he
        refine hM_le k e ⟨⟨he.1, fun h ↦ ?_⟩, fun h ↦ he.2 (mem_insert_of_mem e₀ h)⟩
        rw [mem_singleton_iff.mp h] at he; exact he.2 (mem_insert e₀ E₀')

private lemma exists_subseq_convergent_on_finite {M U : ℝ} :
    ∀ (F : Finset β) {τ : ℕ → β → ℝ}, (∀ k, ∀ e ∈ F, τ k e ∈ Set.Icc M U) →
      ∃ (ψ : ℕ → ℕ) (σlim : β → ℝ), StrictMono ψ ∧ (∀ e ∈ F, σlim e ∈ Set.Icc M U) ∧
        ∀ e ∈ F, Tendsto (fun k ↦ τ (ψ k) e) atTop (𝓝 (σlim e)) := by
  classical
  intro F; induction F using Finset.induction with
  | empty => exact fun _ ↦ ⟨id, fun _ ↦ 1, strictMono_id,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert e₀ F' he₀ ih =>
    intro τ hτ
    obtain ⟨ψ₁, σ₁, hψ₁_mono, hσ₁_mem, hψ₁_conv⟩ :=
      ih (fun k e he ↦ hτ k e (Finset.mem_insert_of_mem he))
    obtain ⟨x₀, hx₀_mem, ψ₂, hψ₂_mono, hψ₂_conv⟩ :=
      isCompact_Icc.tendsto_subseq (fun k ↦ hτ (ψ₁ k) e₀ (Finset.mem_insert_self e₀ F'))
    refine ⟨ψ₁ ∘ ψ₂, Function.update σ₁ e₀ x₀, hψ₁_mono.comp hψ₂_mono, ?_, ?_⟩
    · intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · simpa only [Function.update_self] using hx₀_mem
      · have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he')
        simpa only [Function.update_of_ne hne] using hσ₁_mem e he'
    · intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · rw [Function.update_self]; exact hψ₂_conv
      · have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he')
        rw [Function.update_of_ne hne]; exact (hψ₁_conv e he').comp hψ₂_mono.tendsto_atTop

/-- **Minimizing-sequence edge degeneration when no minimizer exists.** On a finite-edge connected
multigraph `G` with a positive edge PMF `βw`, if `σseq` is a minimizing sequence for the
parameterized minimum determinant problem and no global minimizer exists, then along a strictly
increasing subsequence `φ : ℕ → ℕ` the edge set partitions into a proper nonempty subset
`E₀ ⊂ E(G)` on which `σseq (φ k) e → 0` and a nonempty complement `E(G) \ E₀` on which
`σseq (φ k) e ≥ M > 0` uniformly for all `k`. -/
theorem exists_minSeq_degeneration_of_not_exists_minimizer [Finite E(G)]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw)
    {σseq : ℕ → β → ℝ} (hseq : IsMinDetMinSeq G βw σseq)
    (hno : ¬ ∃ σ, IsMinDetMinimizer G βw σ) :
    ∃ (φ : ℕ → ℕ) (E₀ : Set β) (M : ℝ),
      StrictMono φ ∧ E₀ ⊆ E(G) ∧ E₀.Nonempty ∧ (E(G) \ E₀).Nonempty ∧ 0 < M ∧
      (∀ e ∈ E₀, Tendsto (fun k ↦ σseq (φ k) e) atTop (𝓝 0)) ∧
      (∀ k, ∀ e ∈ E(G) \ E₀, M ≤ σseq (φ k) e) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  obtain ⟨hseq_feas, hseq_tendsto⟩ := (isMinDetMinSeq_iff G βw σseq).mp hseq
  obtain ⟨hβ_pos, -⟩ := (isPosEdgePMF_iff G βw).mp hβ
  obtain ⟨φ, E₀, M, hφ_mono, hE₀_sub, hM_pos, hE₀_zero, hM_le⟩ :=
    exists_subseq_partition_zero_and_lowerBound E(G).ncard hEfin rfl
      (τ := σseq) (fun k e he ↦ ((mem_minDetFeasible_iff G βw _).mp (hseq_feas k)).1 e he)
  have hE₀_proper : (E(G) \ E₀).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hE₀_eq : E₀ = E(G) := Subset.antisymm hE₀_sub hemp
    obtain ⟨e₁, he₁⟩ := hβ.isEdgePMF.edgeSet_nonempty
    have hprod_zero : Tendsto
        (fun k ↦ ∏ e ∈ hEfin.toFinset, (σseq (φ k) e) ^ (βw e)) atTop (𝓝 0) := by
      have hlim : (0 : ℝ) = ∏ _e ∈ hEfin.toFinset, (0 : ℝ) :=
        (Finset.prod_eq_zero (hEfin.mem_toFinset.mpr he₁) rfl).symm
      rw [hlim]
      refine tendsto_finsetProd hEfin.toFinset fun e he ↦ ?_
      have heG : e ∈ E(G) := hEfin.mem_toFinset.mp he
      have hc := (Real.continuousAt_rpow_const 0 (βw e) (Or.inr (hβ_pos e heG).le)).tendsto
      rw [Real.zero_rpow (hβ_pos e heG).ne'] at hc
      exact hc.comp (hE₀_zero e (hE₀_eq.symm ▸ heG))
    have hprod_one : ∀ k, ∏ e ∈ hEfin.toFinset, (σseq (φ k) e) ^ (βw e) = 1 := fun k ↦ by
      rw [← finprod_mem_eq_finite_toFinset_prod _ hEfin]
      exact (isBetaNormalized_iff G βw _).mp
        ((mem_minDetFeasible_iff G βw _).mp (hseq_feas (φ k))).2
    simp_rw [hprod_one] at hprod_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hprod_zero)
  have hE₀_ne : E₀.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hall_ge : ∀ k, ∀ e ∈ E(G), M ≤ σseq (φ k) e := fun k e he ↦
      hM_le k e ⟨he, hemp ▸ notMem_empty e⟩
    let m : ℝ := min M 1
    have hm_pos : 0 < m := lt_min hM_pos one_pos
    have hm_le_one : m ≤ 1 := min_le_right M 1
    have hEne_fin : hEfin.toFinset.Nonempty :=
      hEfin.toFinset_nonempty.mpr hβ.isEdgePMF.edgeSet_nonempty
    let Uf : β → ℝ := fun e ↦ (m ^ (-(1 : ℝ))) ^ ((βw e)⁻¹)
    let U : ℝ := max M (hEfin.toFinset.sup' hEne_fin Uf)
    have h_icc : ∀ k, ∀ e ∈ hEfin.toFinset, σseq (φ k) e ∈ Set.Icc M U := fun k e heFin ↦ by
      have heG : e ∈ E(G) := hEfin.mem_toFinset.mp heFin
      refine ⟨hall_ge k e heG, le_trans ?_ (le_trans (Finset.le_sup' Uf heFin) (le_max_right M _))⟩
      have hfeas_k := (mem_minDetFeasible_iff G βw _).mp (hseq_feas (φ k))
      have hnorm_k : ∏ f ∈ hEfin.toFinset, (σseq (φ k) f) ^ (βw f) = 1 := by
        rw [← finprod_mem_eq_finite_toFinset_prod _ hEfin]
        exact (isBetaNormalized_iff G βw _).mp hfeas_k.2
      rw [← Finset.mul_prod_erase _ _ heFin] at hnorm_k
      have herase_ge : m ≤ ∏ f ∈ hEfin.toFinset.erase e, (σseq (φ k) f) ^ (βw f) := by
        have hsum_le : ∑ f ∈ hEfin.toFinset.erase e, βw f ≤ 1 := by
          have htot := ((isPosEdgePMF_iff G βw).mp hβ).2
          rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, ← Finset.add_sum_erase _ _ heFin] at htot
          linarith [hβ_pos e heG]
        have hm_pow : m ≤ m ^ (∑ f ∈ hEfin.toFinset.erase e, βw f) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le_one hsum_le
        have hexp_m : m ^ (∑ f ∈ hEfin.toFinset.erase e, βw f) =
            Real.exp (∑ f ∈ hEfin.toFinset.erase e, Real.log m * βw f) := by
          rw [Real.rpow_def_of_pos hm_pos, Finset.mul_sum]
        have hexp_σ : ∏ f ∈ hEfin.toFinset.erase e, (σseq (φ k) f) ^ (βw f) =
            Real.exp (∑ f ∈ hEfin.toFinset.erase e, Real.log (σseq (φ k) f) * βw f) := by
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun f hf ↦ Real.rpow_def_of_pos
            (hfeas_k.1 f (hEfin.mem_toFinset.mp (Finset.mem_of_mem_erase hf))) (βw f)
        refine le_trans hm_pow ?_
        rw [hexp_m, hexp_σ, Real.exp_le_exp]
        refine Finset.sum_le_sum fun f hf ↦ ?_
        have hfG : f ∈ E(G) := hEfin.mem_toFinset.mp (Finset.mem_of_mem_erase hf)
        exact mul_le_mul_of_nonneg_right
          (Real.log_le_log hm_pos (le_trans (min_le_left M 1) (hall_ge k f hfG))) (hβ_pos f hfG).le
      have hσ_pos : 0 < σseq (φ k) e := hfeas_k.1 e heG
      have hrpow_le : (σseq (φ k) e) ^ (βw e) ≤ m ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg hm_pos.le, Real.rpow_one, ← one_div, le_div_iff₀ hm_pos]
        exact (mul_le_mul_of_nonneg_left herase_ge
          (Real.rpow_pos_of_pos hσ_pos (βw e)).le).trans_eq hnorm_k
      have hinv_le := Real.rpow_le_rpow (Real.rpow_pos_of_pos hσ_pos (βw e)).le hrpow_le
        (inv_nonneg.mpr (hβ_pos e heG).le)
      rwa [← Real.rpow_mul hσ_pos.le, mul_inv_cancel₀ (hβ_pos e heG).ne', Real.rpow_one] at hinv_le
    obtain ⟨ψ, σlim, hψ_mono, hσlim_mem, hψ_conv⟩ := exists_subseq_convergent_on_finite
      hEfin.toFinset h_icc
    have hσlim_pos : IsPosEdgeWeights G σlim := by
      rw [isPosEdgeWeights_iff]
      exact fun e he ↦ lt_of_lt_of_le hM_pos (hσlim_mem e (hEfin.mem_toFinset.mpr he)).1
    have hσlim_norm : IsBetaNormalized G βw σlim := by
      rw [isBetaNormalized_iff, finprod_mem_eq_finite_toFinset_prod _ hEfin]
      have hconv_prod : Tendsto
          (fun k ↦ ∏ e ∈ hEfin.toFinset, (σseq (φ (ψ k)) e) ^ (βw e)) atTop
          (𝓝 (∏ e ∈ hEfin.toFinset, (σlim e) ^ (βw e))) :=
        tendsto_finsetProd hEfin.toFinset fun e he ↦
          (Real.continuousAt_rpow_const (σlim e) (βw e)
            (Or.inl (hσlim_pos e (hEfin.mem_toFinset.mp he)).ne')).tendsto.comp (hψ_conv e he)
      have hconst : ∀ k, ∏ e ∈ hEfin.toFinset, (σseq (φ (ψ k)) e) ^ (βw e) = 1 := fun k ↦ by
        rw [← finprod_mem_eq_finite_toFinset_prod _ hEfin]
        exact (isBetaNormalized_iff G βw _).mp
          ((mem_minDetFeasible_iff G βw _).mp (hseq_feas (φ (ψ k)))).2
      simp_rw [hconst] at hconv_prod
      exact tendsto_nhds_unique hconv_prod tendsto_const_nhds
    have hσlim_feas : σlim ∈ minDetFeasible G βw :=
      (mem_minDetFeasible_iff G βw σlim).mpr ⟨hσlim_pos, hσlim_norm⟩
    have hΓfin := G.finite_spanningTreeSets
    have hconv_tw : Tendsto (fun k ↦ treeWeightSum G (σseq (φ (ψ k)))) atTop
        (𝓝 (treeWeightSum G σlim)) := by
      simp_rw [treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
      refine tendsto_finsetSum hΓfin.toFinset fun γ hγ ↦ ?_
      have hsub : γ ⊆ E(G) := (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1
      have hγfin : γ.Finite := hEfin.subset hsub
      simp_rw [treeWeight_def, finprod_mem_eq_finite_toFinset_prod _ hγfin]
      exact tendsto_finsetProd hγfin.toFinset fun e he ↦
        hψ_conv e (hEfin.mem_toFinset.mpr (hsub (hγfin.mem_toFinset.mp he)))
    have hconv_g : Tendsto (fun k ↦ Real.log (treeWeightSum G (σseq (φ (ψ k))))) atTop
        (𝓝 (Real.log (treeWeightSum G σlim))) :=
      (Real.continuousAt_log (treeWeightSum_pos hG hσlim_pos).ne').tendsto.comp hconv_tw
    have hconv_exp : Tendsto
        (fun k ↦ Real.exp (Real.log (treeWeightSum G (σseq (φ (ψ k)))))) atTop
        (𝓝 (Real.exp (Real.log (treeWeightSum G σlim)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hconv_g
    have hexp_eq : ∀ k, Real.exp (Real.log (treeWeightSum G (σseq (φ (ψ k))))) =
        treeWeightSum G (σseq (φ (ψ k))) := fun k ↦
      Real.exp_log (treeWeightSum_pos hG
        ((mem_minDetFeasible_iff G βw _).mp (hseq_feas (φ (ψ k)))).1)
    simp_rw [hexp_eq, Real.exp_log (treeWeightSum_pos hG hσlim_pos)] at hconv_exp
    have hsub_tendsto := hseq_tendsto.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have heq_inf : treeWeightSum G σlim = minDetInf G βw :=
      tendsto_nhds_unique hconv_exp hsub_tendsto
    exact hno ⟨σlim, isMinDetMinimizer_iff_eq_minDetInf.mpr ⟨hσlim_feas, heq_inf⟩⟩
  exact ⟨φ, E₀, M, hφ_mono, hE₀_sub, hE₀_ne, hE₀_proper, hM_pos, hE₀_zero, hM_le⟩

/-- **Single-edge spanning-tree swap `UST_σ` identity and upper bound.** For any positive edge
weights `σ` on a connected finite-edge multigraph `G` and spanning trees `γ, γ'` related by
swapping `eNeg ∈ γ` for `ePos ∉ γ`, `μ_σ(γ) = (σ(eNeg) / σ(ePos)) * μ_σ(γ') ≤ σ(eNeg) / σ(ePos)`.
-/
theorem wustPMF_swap_eq_and_le [Finite E(G)] (hG : G.Connected) {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) {γ γ' : Set β} (hγ : γ ∈ G.spanningTreeSets)
    (hγ' : γ' ∈ G.spanningTreeSets) {ePos eNeg : β} (heNeg : eNeg ∈ γ) (hePos : ePos ∉ γ)
    (hswap : γ' = insert ePos (γ \ {eNeg})) :
    wustPMF G σ γ = (σ eNeg / σ ePos) * wustPMF G σ γ' ∧
      wustPMF G σ γ ≤ σ eNeg / σ ePos := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hγ_sub : γ ⊆ E(G) := (mem_spanningTreeSets_iff.mp hγ).1
  have hγ'_sub : γ' ⊆ E(G) := (mem_spanningTreeSets_iff.mp hγ').1
  have heNeg_E : eNeg ∈ E(G) := hγ_sub heNeg
  have hePos_E : ePos ∈ E(G) := hγ'_sub (hswap ▸ mem_insert ePos _)
  have hσ_pos_ePos : 0 < σ ePos := (isPosEdgeWeights_iff G σ).mp hσ ePos hePos_E
  have hσ_pos_eNeg : 0 < σ eNeg := (isPosEdgeWeights_iff G σ).mp hσ eNeg heNeg_E
  have hSfin : (γ \ {eNeg}).Finite := (hEfin.subset hγ_sub).sdiff
  have hγ_split : γ = insert eNeg (γ \ {eNeg}) := by
    rw [insert_sdiff_singleton, insert_eq_of_mem heNeg]
  have htw_γ : treeWeight G σ γ = σ eNeg * ∏ᶠ e ∈ γ \ {eNeg}, σ e := by
    conv_lhs => rw [treeWeight_def, hγ_split, finprod_mem_insert σ (by simp) hSfin]
  have hePos_not_S : ePos ∉ γ \ {eNeg} := fun h ↦ hePos h.1
  have htw_γ' : treeWeight G σ γ' = σ ePos * ∏ᶠ e ∈ γ \ {eNeg}, σ e := by
    rw [treeWeight_def, hswap, finprod_mem_insert σ hePos_not_S hSfin]
  have hratio : wustPMF G σ γ = (σ eNeg / σ ePos) * wustPMF G σ γ' := by
    rw [wustPMF_of_mem G σ hγ, wustPMF_of_mem G σ hγ', htw_γ, htw_γ']
    field_simp [hσ_pos_ePos.ne']
  refine ⟨hratio, ?_⟩
  have hpmf := ((isTreePMF_iff G _).mp (isPosTreePMF_wustPMF hG hσ).isTreePMF)
  have hΓfin := G.finite_spanningTreeSets
  have hle_one : wustPMF G σ γ' ≤ 1 := by
    rw [← hpmf.2, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    exact Finset.single_le_sum (fun τ hτ ↦ hpmf.1 τ (hΓfin.mem_toFinset.mp hτ))
      (hΓfin.mem_toFinset.mpr hγ')
  calc
    wustPMF G σ γ = (σ eNeg / σ ePos) * wustPMF G σ γ' := hratio
    _ ≤ (σ eNeg / σ ePos) * 1 :=
      mul_le_mul_of_nonneg_left hle_one (div_nonneg hσ_pos_eNeg.le hσ_pos_ePos.le)
    _ = σ eNeg / σ ePos := mul_one _

end TwoVertexAndDegeneration

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Intended-domain non-vacuity witness on the 3-edge connected loopless multigraph
`Graph.banana false true Set.univ` (`|V| = 2`, `|E| = 3`) equipped with the asymmetric positive
edge PMF `(1/2, 1/3, 1/6)`: `normalizeEdgeWeights G βw βw` is a global minimizer, `G` is strictly
`βw`-homogeneous, and a minimizing sequence exists. -/
theorem exists_three_edge_banana_asymmetric_minimizer_witness :
    let G : Graph Bool (Fin 3) := Graph.banana false true Set.univ
    let βw : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    G.Connected ∧ G.Loopless ∧ V(G).ncard = 2 ∧ E(G).ncard = 3 ∧
      IsPosEdgePMF G βw ∧ IsMinDetMinimizer G βw (normalizeEdgeWeights G βw βw) ∧
      IsStrictlyBetaHomogeneous G βw ∧ ∃ σseq, IsMinDetMinSeq G βw σseq := by
  intro G βw
  have hV : V(G) = {false, true} := by ext x; simp [G]
  have hE : E(G) = Set.univ := by ext e; simp [G]
  have hVcard : V(G).ncard = 2 := by rw [hV, Set.ncard_pair Bool.false_ne_true]
  have hEcard : E(G).ncard = 3 := by
    rw [hE, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Fin 3)))
  have hloopless : G.Loopless := ⟨fun e x hloop ↦ by
    rw [← isLink_self_iff] at hloop
    simp only [G, banana_isLink, mem_univ, true_and] at hloop
    rcases hloop with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact Bool.false_ne_true (by simp_all)⟩
  have hβ : IsPosEdgePMF G βw := by
    rw [isPosEdgePMF_iff]; refine ⟨fun i _ ↦ by fin_cases i <;> simp [βw], ?_⟩
    have hEfin : E(G).Finite := Set.toFinite E(G)
    rw [finsum_mem_eq_finite_toFinset_sum _ hEfin,
      show hEfin.toFinset = Finset.univ by ext i; simp [hE], Fin.sum_univ_three]
    simp only [βw]; norm_num
  obtain ⟨hmin, hstrict⟩ := exists_isMinDetMinimizer_of_ncard_vertexSet_eq_two hconn hVcard hβ
  exact ⟨hconn, hloopless, hVcard, hEcard, hβ, hmin, hstrict, exists_isMinDetMinSeq G βw⟩

end Witnesses

end Papers.arxiv_2404_06363

end
