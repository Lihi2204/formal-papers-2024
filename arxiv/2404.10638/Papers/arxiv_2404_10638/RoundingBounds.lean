module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rockel-Wolff, "A Fast
   3-Approximation for the Capacitated Tree Cover Problem with Edge Loads", arXiv:2404.10638
   (v1), https://arxiv.org/abs/2404.10638. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10638.Defs
public import Papers.arxiv_2404_10638.LPAlgorithm
public import Papers.arxiv_2404_10638.LPContraction
public import Papers.arxiv_2404_10638.LPStructure
public import Papers.arxiv_2404_10638.RoundingAnalysis
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated Tree Cover with Edge Loads: Edge Charging and Approximation Bounds

This module formalizes the edge-charging analysis and approximation ratio bounds from Sections
5.3.1--5.3.5 (`TreeCover.tex:419-712`) of Benjamin Rockel-Wolff, *"A Fast 3-Approximation for
the Capacitated Tree Cover Problem with Edge Loads"* (`arXiv:2404.10638v1`).

## Main declarations

* `Papers.arxiv_2404_10638.est`,
  `Papers.arxiv_2404_10638.card_finalForest_le_card_sub_sum_est`: edge contribution `est(e')`
  bounding the final component count by `|V'| - ∑_{e' ∈ E(G'_x)} est(e')`.
* `Papers.arxiv_2404_10638.est_ge_of_isExtensionEdge`,
  `Papers.arxiv_2404_10638.est_ge_of_isSeedEdge`: per-edge lower bounds for extension and seed
  edges across all rounding and filler configurations.
* `Papers.arxiv_2404_10638.card_finalForest_le_of_beta`: master `(2 + β) * (|V| - ∑ x(e))`
  component bound from edge-estimate inequalities.
* `Papers.arxiv_2404_10638.uMax`,
  `Papers.arxiv_2404_10638.finalForest_card_connectedComponent_le_half`: `(2 + 2 * uMax)`
  component bound at `α = 1/2`.
* `Papers.arxiv_2404_10638.finalForest_card_connectedComponent_le_general`,
  `Papers.arxiv_2404_10638.finalForest_card_connectedComponent_le_two_thirds`,
  `Papers.arxiv_2404_10638.finalForest_forestCost_le_three_mul_lpObjX`: general `α = (1+β)/(2+β)`
  component bound and full `3`-approximation relative to `lpObjX` at `α = 2/3`.

## Source correspondence

* Section 5.3 (`TreeCover.tex:419-441`): `est`, `card_finalForest_le_card_sub_sum_est`.
* Section 5.3.1 (`TreeCover.tex:443-520`): `est_ge_of_isExtensionEdge`.
* Section 5.3.2 (`TreeCover.tex:522-639`): `est_ge_of_isSeedEdge`.
* Section 5.3.3 (`TreeCover.tex:641-674`):
  `card_finalForest_le_of_beta`.
* Section 5.3.4 (`TreeCover.tex:675-689`): `uMax`,
  `finalForest_card_connectedComponent_le_half`.
* Section 5.3.5 (`TreeCover.tex:691-712`):
  `finalForest_card_connectedComponent_le_general`,
  `finalForest_card_connectedComponent_le_two_thirds`, `finalForest_forestCost_le_three_mul_lpObjX`.

## Formalization Notes

* Section 5.3 (`TreeCover.tex:436`): filler-edge contributions `2 - 2(b'(v) + b'(w))` and
  `1 - 2 b'(v)` require the factor `2`, matching lines 454, 543, and 547.
* Section 5.3.2 (`TreeCover.tex:544`): for single-endpoint seed filler edges, the split variables
  are `x₁ = (1 - b'(B₁)) / (1 + u'(e'))` and `x₂ = (1 - b'(B₂)) / (1 + u'(e'))`, satisfying
  `x₁ + x₂ = x'(e')` and `1 - x₂ ≤ b'(B₁) + b'(B₂) + u'(e') x'(e')`.
-/

public section

namespace Papers.arxiv_2404_10638

open scoped BigOperators

section EdgeContributionsAndEst

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def compVerts' (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) :
    Finset (ContractedVert I G edgeSeq) :=
  componentVerts (contractedRoundedGraph I G edgeSeq α) T'

private noncomputable def compEdges' (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) :
    Finset (Sym2 (ContractedVert I G edgeSeq)) :=
  inducedEdges (contractedRoundedGraph I G edgeSeq α) (compVerts' I G edgeSeq α T')

private noncomputable def compLoad' (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) : ℝ :=
  contractedTreeLoad I G edgeSeq (compVerts' I G edgeSeq α T') (compEdges' I G edgeSeq α T')

private def IsLargeComp' (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) : Prop :=
  1 < compLoad' I G edgeSeq α T'

private lemma inducedEdges_supportGraph_eq_rounded {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) :
    inducedEdges (contractedSupportGraph I G edgeSeq) (compVerts' I G edgeSeq α T') =
      compEdges' I G edgeSeq α T' := by
  let G' := contractedSupportGraph I G edgeSeq
  let G'_r := contractedRoundedGraph I G edgeSeq α
  refine Finset.Subset.antisymm (fun e' he' ↦ ?_)
    (inducedEdges_mono_left contractedRoundedGraph_le _)
  induction e' using Sym2.inductionOn with | _ B₁ B₂ =>
    rw [mem_inducedEdges_mk_iff] at he'
    obtain ⟨hadjG', hB₁, hB₂⟩ := he'
    rw [compVerts', mem_componentVerts_iff] at hB₁ hB₂
    have hadjr : G'_r.Adj B₁ B₂ := by
      by_contra hnot
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hB₁.trans hB₂.symm)
      let q := p.toPath
      let q' : G'.Walk B₁ B₂ := q.1.map (SimpleGraph.Hom.ofLE contractedRoundedGraph_le)
      have hq'supp : q'.support = q.1.support := by
        simp [q']
      have hq'edges : q'.edges = q.1.edges := by
        simp [q']
      have hnot_mem : s(B₂, B₁) ∉ q'.edges := by
        rw [hq'edges]; intro hm
        have hm' := q.1.edges_subset_edgeSet hm
        rw [Sym2.eq_swap, SimpleGraph.mem_edgeSet] at hm'
        exact hnot hm'
      have hne_nil : SimpleGraph.Walk.cons hadjG'.symm q' ≠ .nil := by simp
      have hedges_nd : (SimpleGraph.Walk.cons hadjG'.symm q').edges.Nodup := by
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
        exact ⟨hnot_mem, hq'edges ▸ q.2.edges_nodup⟩
      have hsupp_nd : (SimpleGraph.Walk.cons hadjG'.symm q').support.tail.Nodup := by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, hq'supp]
        exact q.2.support_nodup
      exact contractedSupportGraph_isAcyclic I G edgeSeq (SimpleGraph.Walk.cons hadjG'.symm q')
        { edges_nodup := hedges_nd, ne_nil := hne_nil, support_nodup := hsupp_nd }
    exact mem_inducedEdges_mk_iff.mpr ⟨hadjr, mem_componentVerts_iff.mpr hB₁,
      mem_componentVerts_iff.mpr hB₂⟩

private lemma compVerts'_induce_isTree {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) :
    ((contractedSupportGraph I G edgeSeq).induce (compVerts' I G edgeSeq α T' : Set _)).IsTree := by
  classical
  let G' := contractedSupportGraph I G edgeSeq
  let G'_r := contractedRoundedGraph I G edgeSeq α
  have heq : G'.induce (compVerts' I G edgeSeq α T' : Set _) =
      G'_r.induce (compVerts' I G edgeSeq α T' : Set _) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj]
    rw [Finset.mem_coe] at ha hb
    exact ⟨fun h ↦ (mem_inducedEdges_mk_iff.mp ((inducedEdges_supportGraph_eq_rounded T') ▸
      mem_inducedEdges_mk_iff.mpr ⟨h, ha, hb⟩)).1, fun h ↦ contractedRoundedGraph_le h⟩
  rw [heq]
  exact isTree_induce_componentVerts G'_r contractedRoundedGraph_isAcyclic T'

private lemma card_compEdges'_add_one {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) :
    (compEdges' I G edgeSeq α T').card + 1 = (compVerts' I G edgeSeq α T').card := by
  classical
  rw [← inducedEdges_supportGraph_eq_rounded T']
  exact card_inducedEdges_add_one_of_isTree _ (compVerts'_induce_isTree T')

private lemma compLoad'_le_one_of_not_nonempty {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    {T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent}
    (hne : ¬ (compEdges' I G edgeSeq α T').Nonempty) : compLoad' I G edgeSeq α T' ≤ 1 := by
  classical
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hc1 : (compVerts' I G edgeSeq α T').card = 1 := by
    have h := card_compEdges'_add_one T'; rw [hne, Finset.card_empty] at h; omega
  obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp hc1
  change (∑ X ∈ compVerts' I G edgeSeq α T', contractedLoad I G edgeSeq X) +
      ∑ e' ∈ compEdges' I G edgeSeq α T', contractedU I G edgeSeq e' ≤ 1
  rw [hBeq, hne, Finset.sum_singleton, Finset.sum_empty, add_zero]
  exact contractedLoad_le_one I G edgeSeq B

private noncomputable def minEdge' (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent)
    (hT : (compEdges' I G edgeSeq α T').Nonempty) : Sym2 (ContractedVert I G edgeSeq) :=
  (Finset.exists_min_image (compEdges' I G edgeSeq α T') (contractedEdgePos I G edgeSeq) hT).choose

private lemma minEdge'_spec {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent)
    (hT : (compEdges' I G edgeSeq α T').Nonempty) :
    minEdge' I G edgeSeq α T' hT ∈ compEdges' I G edgeSeq α T' ∧
      ∀ g' ∈ compEdges' I G edgeSeq α T',
        contractedEdgePos I G edgeSeq (minEdge' I G edgeSeq α T' hT) ≤
          contractedEdgePos I G edgeSeq g' :=
  (Finset.exists_min_image (compEdges' I G edgeSeq α T') (contractedEdgePos I G edgeSeq)
    hT).choose_spec

private lemma isExtensionEdge_of_ne_minEdge' {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent)
    (hT : (compEdges' I G edgeSeq α T').Nonempty)
    {g' : Sym2 (ContractedVert I G edgeSeq)} (hg' : g' ∈ compEdges' I G edgeSeq α T')
    (hne : g' ≠ minEdge' I G edgeSeq α T' hT) : IsExtensionEdge I G edgeSeq g' := by
  classical
  let G' := contractedSupportGraph I G edgeSeq
  let G'_r := contractedRoundedGraph I G edgeSeq α
  have hg'_ind : g' ∈ inducedEdges G' (compVerts' I G edgeSeq α T') :=
    (inducedEdges_supportGraph_eq_rounded T').symm ▸ hg'
  have hg'_set : g' ∈ G'.edgeSet :=
    SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp hg'_ind).1
  refine (isSeedEdge_or_isExtensionEdge hg'_set).resolve_left fun hs ↦ hne ?_
  obtain ⟨B₀, hB₀⟩ := T'.nonempty_supp
  let C_G' := G'.connectedComponentMk B₀
  have hsub : compVerts' I G edgeSeq α T' ⊆ componentVerts G' C_G' := fun B hB ↦ by
    rw [compVerts', mem_componentVerts_iff] at hB
    rw [mem_componentVerts_iff]
    have hreach := (SimpleGraph.ConnectedComponent.eq.mp
      (hB.trans (show T' = G'_r.connectedComponentMk B₀ from hB₀.symm))).mono
      contractedRoundedGraph_le
    exact SimpleGraph.ConnectedComponent.eq.mpr hreach
  have he₀'_spec := minEdge'_spec T' hT
  have he₀'_ind : minEdge' I G edgeSeq α T' hT ∈ inducedEdges G' (compVerts' I G edgeSeq α T') :=
    (inducedEdges_supportGraph_eq_rounded T').symm ▸ he₀'_spec.1
  have he₀'_set : minEdge' I G edgeSeq α T' hT ∈ G'.edgeSet :=
    SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he₀'_ind).1
  have hmin_seed := seedEdge_min_edgePos_of_component I G edgeSeq
    (inducedEdges_mono_right G' hsub hg'_ind) hs (inducedEdges_mono_right G' hsub he₀'_ind)
  exact contractedEdgePos_injOn I G edgeSeq hg'_set he₀'_set
    (le_antisymm hmin_seed (he₀'_spec.2 g' hg'))

private lemma fillerEdge'_exists {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent)
    (hT : (compEdges' I G edgeSeq α T').Nonempty)
    (hns : ¬ IsSeedEdge I G edgeSeq (minEdge' I G edgeSeq α T' hT)) :
    ∃ f' : Sym2 (ContractedVert I G edgeSeq),
      contractedInEdge I G edgeSeq (otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT)) =
          some f' ∧
        f' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset ∧
        f' ∉ (contractedRoundedGraph I G edgeSeq α).edgeFinset ∧
        otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT) ∈ f' := by
  let G' := contractedSupportGraph I G edgeSeq
  let G'_r := contractedRoundedGraph I G edgeSeq α
  have he₀'_spec := minEdge'_spec T' hT
  have he₀'_ind : minEdge' I G edgeSeq α T' hT ∈ inducedEdges G' (compVerts' I G edgeSeq α T') :=
    (inducedEdges_supportGraph_eq_rounded T').symm ▸ he₀'_spec.1
  obtain ⟨f', hf'eq, hf'fin, hBmem, _, hf'not⟩ := fillerEdge_spec_of_min_edgePos I G edgeSeq
    he₀'_ind (fun g' hg' ↦ he₀'_spec.2 g' ((inducedEdges_supportGraph_eq_rounded T') ▸ hg')) hns
  have hf'not_r : f' ∉ G'_r.edgeFinset := by
    intro hf'r
    induction f' using Sym2.inductionOn with | _ A B =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hf'r
      have hB_in : otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT) ∈
          compVerts' I G edgeSeq α T' :=
        (mem_inducedEdges_iff.mp he₀'_spec.1).2 _ (otherEndpoint_mem I G edgeSeq _)
      rw [compVerts', mem_componentVerts_iff] at hB_in
      have hAB : G'_r.connectedComponentMk A = G'_r.connectedComponentMk B :=
        SimpleGraph.ConnectedComponent.eq.mpr hf'r.reachable
      have hmem : A ∈ compVerts' I G edgeSeq α T' ∧ B ∈ compVerts' I G edgeSeq α T' := by
        rw [Sym2.mem_iff] at hBmem; rw [compVerts', mem_componentVerts_iff, mem_componentVerts_iff]
        rcases hBmem with rfl | rfl
        · exact ⟨hB_in, hAB.symm.trans hB_in⟩
        · exact ⟨hAB.trans hB_in, hB_in⟩
      exact hf'not ((inducedEdges_supportGraph_eq_rounded T').symm ▸
        mem_inducedEdges_mk_iff.mpr ⟨hf'r, hmem.1, hmem.2⟩)
  exact ⟨f', hf'eq, hf'fin, hf'not_r, hBmem⟩

private noncomputable def fillerEdge' (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent)
    (hT : (compEdges' I G edgeSeq α T').Nonempty)
    (hns : ¬ IsSeedEdge I G edgeSeq (minEdge' I G edgeSeq α T' hT)) :
    Sym2 (ContractedVert I G edgeSeq) :=
  (fillerEdge'_exists T' hT hns).choose

private lemma fillerEdge'_spec {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (T' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent)
    (hT : (compEdges' I G edgeSeq α T').Nonempty)
    (hns : ¬ IsSeedEdge I G edgeSeq (minEdge' I G edgeSeq α T' hT)) :
    contractedInEdge I G edgeSeq (otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT)) =
        some (fillerEdge' I G edgeSeq α T' hT hns) ∧
      fillerEdge' I G edgeSeq α T' hT hns ∈ (contractedSupportGraph I G edgeSeq).edgeFinset ∧
      fillerEdge' I G edgeSeq α T' hT hns ∉ (contractedRoundedGraph I G edgeSeq α).edgeFinset ∧
      otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT) ∈
        fillerEdge' I G edgeSeq α T' hT hns :=
  (fillerEdge'_exists T' hT hns).choose_spec

private def NeedsFillerVia (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (B : ContractedVert I G edgeSeq) (e' : Sym2 (ContractedVert I G edgeSeq)) : Prop :=
  let T' := (contractedRoundedGraph I G edgeSeq α).connectedComponentMk B
  ∃ hT : (compEdges' I G edgeSeq α T').Nonempty,
    IsLargeComp' I G edgeSeq α T' ∧
      ¬ IsSeedEdge I G edgeSeq (minEdge' I G edgeSeq α T' hT) ∧
      B = otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT) ∧
      contractedInEdge I G edgeSeq B = some e'

private lemma needsFillerVia_iff {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    {B : ContractedVert I G edgeSeq} {e' : Sym2 (ContractedVert I G edgeSeq)} :
    NeedsFillerVia I G edgeSeq α B e' ↔
      let T' := (contractedRoundedGraph I G edgeSeq α).connectedComponentMk B
      ∃ (hT : (compEdges' I G edgeSeq α T').Nonempty),
        ∃ (_ : IsLargeComp' I G edgeSeq α T'),
        ∃ (hns : ¬ IsSeedEdge I G edgeSeq (minEdge' I G edgeSeq α T' hT)),
          B = otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT) ∧
          e' = fillerEdge' I G edgeSeq α T' hT hns := by
  constructor
  · rintro ⟨hT, hL, hns, hBeq, hc⟩
    refine ⟨hT, hL, hns, hBeq, ?_⟩
    have h1 := (fillerEdge'_spec ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk B)
      hT hns).1
    rw [← hBeq] at h1
    exact Option.some.inj (hc.symm.trans h1)
  · rintro ⟨hT, hL, hns, hBeq, rfl⟩
    have h1 := (fillerEdge'_spec ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk B)
      hT hns).1
    rw [← hBeq] at h1
    exact ⟨hT, hL, hns, hBeq, h1⟩

private noncomputable def fillerEst (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (e' : Sym2 (ContractedVert I G edgeSeq)) : ℝ := by
  classical
  exact (if NeedsFillerVia I G edgeSeq α (seedOrExtEndpoint I G edgeSeq e') e' then
      1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') else 0) +
    (if NeedsFillerVia I G edgeSeq α (otherEndpoint I G edgeSeq e') e' then
      1 - 2 * contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') else 0)

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)
  [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]

/-- Edge contribution `est(e')` for `e' : Sym2 (ContractedVert I G edgeSeq)`
(`TreeCover.tex:419-437`). -/
noncomputable def est (e' : Sym2 (ContractedVert I G edgeSeq)) : ℝ := by
  classical
  let G'_r := contractedRoundedGraph I G edgeSeq α
  exact if e' ∈ G'_r.edgeFinset then
    let T' := G'_r.connectedComponentMk (seedOrExtEndpoint I G edgeSeq e')
    if h : ∃ hT : (compEdges' I G edgeSeq α T').Nonempty,
        IsLargeComp' I G edgeSeq α T' ∧ e' = minEdge' I G edgeSeq α T' hT ∧
          IsSeedEdge I G edgeSeq e' then
      2 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
        2 * contractedU I G edgeSeq e' -
        2 * contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e')
    else
      1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
        2 * contractedU I G edgeSeq e'
  else fillerEst I G edgeSeq α e'

end

private lemma est_eq_not_mem {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hn : e' ∉ (contractedRoundedGraph I G edgeSeq α).edgeFinset) :
    est I G edgeSeq α e' = fillerEst I G edgeSeq α e' := by
  unfold est; dsimp only; split_ifs; rfl

private lemma est_eq_mem_pos {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hr : e' ∈ (contractedRoundedGraph I G edgeSeq α).edgeFinset)
    (hcond : ∃ hT : (compEdges' I G edgeSeq α
        ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk
          (seedOrExtEndpoint I G edgeSeq e'))).Nonempty,
      IsLargeComp' I G edgeSeq α
          ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk
            (seedOrExtEndpoint I G edgeSeq e')) ∧
        e' = minEdge' I G edgeSeq α
          ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk
            (seedOrExtEndpoint I G edgeSeq e')) hT ∧
        IsSeedEdge I G edgeSeq e') :
    est I G edgeSeq α e' =
      2 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
        2 * contractedU I G edgeSeq e' -
        2 * contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') := by
  unfold est; dsimp only; split_ifs; rfl

private lemma est_eq_mem_neg {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hr : e' ∈ (contractedRoundedGraph I G edgeSeq α).edgeFinset)
    (hcond : ¬ ∃ hT : (compEdges' I G edgeSeq α
        ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk
          (seedOrExtEndpoint I G edgeSeq e'))).Nonempty,
      IsLargeComp' I G edgeSeq α
          ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk
            (seedOrExtEndpoint I G edgeSeq e')) ∧
        e' = minEdge' I G edgeSeq α
          ((contractedRoundedGraph I G edgeSeq α).connectedComponentMk
            (seedOrExtEndpoint I G edgeSeq e')) hT ∧
        IsSeedEdge I G edgeSeq e') :
    est I G edgeSeq α e' =
      1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
        2 * contractedU I G edgeSeq e' := by
  unfold est; dsimp only; split_ifs; rfl

private lemma fillerEst_eq_sum_univ {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    fillerEst I G edgeSeq α e' =
      ∑ B : ContractedVert I G edgeSeq,
        by classical exact if NeedsFillerVia I G edgeSeq α B e' then
          1 - 2 * contractedLoad I G edgeSeq B else 0 := by
  classical
  let B₁ := seedOrExtEndpoint I G edgeSeq e'
  let B₂ := otherEndpoint I G edgeSeq e'
  have hne : B₁ ≠ B₂ := seedOrExtEndpoint_ne_otherEndpoint he'
  have hsub : ∀ B : ContractedVert I G edgeSeq, B ∉ ({B₁, B₂} : Finset _) →
      (if NeedsFillerVia I G edgeSeq α B e' then
        1 - 2 * contractedLoad I G edgeSeq B else 0) = 0 := by
    intro B hnot; split_ifs with hn
    · exfalso; obtain ⟨_, _, _, _, hc⟩ := hn
      have hmem := (mem_of_contractedInEdge_eq_some hc).2
      rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e', Sym2.mem_iff] at hmem
      exact hnot (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ ({B₁, B₂} : Finset _)) (fun B _ h ↦ hsub B h),
    Finset.sum_pair hne]; rfl

theorem card_finalForest_le_card_sub_sum_est {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    [DecidableRel (roundedGraph I G edgeSeq α).Adj] :
    (Nat.card (finalForest I G edgeSeq α hα0).ConnectedComponent : ℝ) ≤
      (Fintype.card (ContractedVert I G edgeSeq) : ℝ) -
        ∑ e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset, est I G edgeSeq α e' := by
  classical
  let R := roundedGraph I G edgeSeq α
  let G' := contractedSupportGraph I G edgeSeq
  let G'_r := contractedRoundedGraph I G edgeSeq α
  let remFiller (T' : G'_r.ConnectedComponent) : ℝ :=
    if h : ∃ hT : (compEdges' I G edgeSeq α T').Nonempty,
        IsLargeComp' I G edgeSeq α T' ∧
          ¬ IsSeedEdge I G edgeSeq (minEdge' I G edgeSeq α T' hT) then
      1 - 2 * contractedLoad I G edgeSeq
        (otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' h.choose))
    else 0
  have hcomp_bound : ∀ T' : G'_r.ConnectedComponent,
      (Nat.card (compSplitGraph I G edgeSeq α hα0
          ((roundedCompEquiv I G edgeSeq α hα0 hα1).symm T')).ConnectedComponent : ℝ) ≤
        (compVerts' I G edgeSeq α T').card - remFiller T' -
          ∑ e' ∈ compEdges' I G edgeSeq α T', est I G edgeSeq α e' := by
    intro T'
    let C := (roundedCompEquiv I G edgeSeq α hα0 hα1).symm T'
    have hsp := compSplitGraph_spec hα0 C
    have hload : componentLoad I R (componentVerts R C) = compLoad' I G edgeSeq α T' :=
      roundedGraph_componentLoad_eq hα0 hα1 T'
    by_cases hLarge : IsLargeComp' I G edgeSeq α T'
    · have hT : (compEdges' I G edgeSeq α T').Nonempty := by
        by_contra hnot
        exact absurd hLarge (not_lt.mpr (compLoad'_le_one_of_not_nonempty hnot))
      have hcard_lt : (Nat.card (compSplitGraph I G edgeSeq α hα0 C).ConnectedComponent : ℝ) <
          2 * compLoad' I G edgeSeq α T' := hload ▸ hsp.2.1 (hload.symm ▸ hLarge)
      let e₀' := minEdge' I G edgeSeq α T' hT
      have he₀'_spec := minEdge'_spec T' hT
      have he₀'_ind : e₀' ∈ inducedEdges G' (compVerts' I G edgeSeq α T') :=
        (inducedEdges_supportGraph_eq_rounded T').symm ▸ he₀'_spec.1
      have hv_sum := (subtree_verts_eq_insert_otherEndpoint I G edgeSeq
        (compVerts'_induce_isTree T') he₀'_ind
        fun g' hg' ↦ he₀'_spec.2 g' ((inducedEdges_supportGraph_eq_rounded T') ▸ hg')).2.2
      rw [inducedEdges_supportGraph_eq_rounded T'] at hv_sum
      have hVcard : ((compVerts' I G edgeSeq α T').card : ℝ) =
          ((compEdges' I G edgeSeq α T').card : ℝ) + 1 := by
        exact_mod_cast (card_compEdges'_add_one T').symm
      have hload_id : 2 * compLoad' I G edgeSeq α T' =
          ((compVerts' I G edgeSeq α T').card : ℝ) -
            (1 - 2 * contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e₀')) -
            ∑ e' ∈ compEdges' I G edgeSeq α T',
              (1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
                2 * contractedU I G edgeSeq e') := by
        change 2 * ((∑ B ∈ compVerts' I G edgeSeq α T', contractedLoad I G edgeSeq B) +
            ∑ e' ∈ compEdges' I G edgeSeq α T', contractedU I G edgeSeq e') = _
        rw [hv_sum, hVcard]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
        ring
      have hT'_eq : ∀ e' ∈ compEdges' I G edgeSeq α T',
          G'_r.connectedComponentMk (seedOrExtEndpoint I G edgeSeq e') = T' := fun e' he' ↦
        mem_componentVerts_iff.mp ((mem_inducedEdges_iff.mp he').2 _
          (seedOrExtEndpoint_mem I G edgeSeq e'))
      by_cases hs : IsSeedEdge I G edgeSeq e₀'
      · have hrem0 : remFiller T' = 0 := by
          dsimp [remFiller]; split_ifs with h
          · exact absurd hs h.choose_spec.2
          · rfl
        have hsum_est : ∑ e' ∈ compEdges' I G edgeSeq α T', est I G edgeSeq α e' =
            (1 - 2 * contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e₀')) +
              ∑ e' ∈ compEdges' I G edgeSeq α T',
                (1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
                  2 * contractedU I G edgeSeq e') := by
          have he₀'_est : est I G edgeSeq α e₀' =
              2 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e₀') -
                2 * contractedU I G edgeSeq e₀' -
                2 * contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e₀') := by
            have he₀'_r : e₀' ∈ G'_r.edgeFinset := (mem_inducedEdges_iff.mp he₀'_spec.1).1
            have hT0 : G'_r.connectedComponentMk (seedOrExtEndpoint I G edgeSeq e₀') = T' :=
              hT'_eq e₀' he₀'_spec.1
            refine est_eq_mem_pos he₀'_r ?_
            rw [hT0]; exact ⟨hT, hLarge, rfl, hs⟩
          have hrest_est : ∀ e' ∈ (compEdges' I G edgeSeq α T').erase e₀',
              est I G edgeSeq α e' =
                1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
                  2 * contractedU I G edgeSeq e' := by
            intro e' he'
            obtain ⟨hne, he'_in⟩ := Finset.mem_erase.mp he'
            have he'_r : e' ∈ G'_r.edgeFinset := (mem_inducedEdges_iff.mp he'_in).1
            have hTe' : G'_r.connectedComponentMk (seedOrExtEndpoint I G edgeSeq e') = T' :=
              hT'_eq e' he'_in
            refine est_eq_mem_neg he'_r ?_
            rw [hTe']; rintro ⟨_, _, heq, _⟩; exact hne heq
          rw [← Finset.add_sum_erase _ _ he₀'_spec.1, Finset.sum_congr rfl hrest_est, he₀'_est]
          conv_rhs => rw [← Finset.add_sum_erase _ _ he₀'_spec.1]
          ring
        rw [hrem0, hsum_est]; linarith
      · have hrem : remFiller T' =
            1 - 2 * contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e₀') := by
          dsimp [remFiller]; split_ifs with h
          · rfl
          · exact absurd ⟨hT, hLarge, hs⟩ h
        have hsum_est : ∑ e' ∈ compEdges' I G edgeSeq α T', est I G edgeSeq α e' =
            ∑ e' ∈ compEdges' I G edgeSeq α T',
              (1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
                2 * contractedU I G edgeSeq e') := by
          refine Finset.sum_congr rfl fun e' he' ↦ ?_
          have he'_r : e' ∈ G'_r.edgeFinset := (mem_inducedEdges_iff.mp he').1
          have hTe' : G'_r.connectedComponentMk (seedOrExtEndpoint I G edgeSeq e') = T' :=
            hT'_eq e' he'
          refine est_eq_mem_neg he'_r ?_
          rw [hTe']; rintro ⟨_, _, rfl, hs'⟩; exact hs hs'
        rw [hrem, hsum_est]; linarith
    · have hle1 : compLoad' I G edgeSeq α T' ≤ 1 := not_lt.mp hLarge
      have hcard1 : Nat.card (compSplitGraph I G edgeSeq α hα0 C).ConnectedComponent = 1 :=
        hsp.2.2.1 (hload.symm ▸ hle1)
      have hrem0 : remFiller T' = 0 := by
        dsimp [remFiller]; split_ifs with h
        · exact absurd h.choose_spec.1 hLarge
        · rfl
      have hsum_est_le : ∑ e' ∈ compEdges' I G edgeSeq α T', est I G edgeSeq α e' ≤
          ((compEdges' I G edgeSeq α T').card : ℝ) := by
        calc ∑ e' ∈ compEdges' I G edgeSeq α T', est I G edgeSeq α e'
            ≤ ∑ _e' ∈ compEdges' I G edgeSeq α T', (1 : ℝ) := by
              refine Finset.sum_le_sum fun e' he' ↦ ?_
              have he'_r : e' ∈ G'_r.edgeFinset := (mem_inducedEdges_iff.mp he').1
              have hTe' : G'_r.connectedComponentMk (seedOrExtEndpoint I G edgeSeq e') = T' :=
                mem_componentVerts_iff.mp ((mem_inducedEdges_iff.mp he').2 _
                  (seedOrExtEndpoint_mem I G edgeSeq e'))
              have hest : est I G edgeSeq α e' =
                  1 - 2 * contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
                    2 * contractedU I G edgeSeq e' := by
                refine est_eq_mem_neg he'_r ?_
                rw [hTe']; rintro ⟨_, hL', _⟩; exact hLarge hL'
              rw [hest]
              linarith [contractedLoad_nonneg I G edgeSeq (seedOrExtEndpoint I G edgeSeq e'),
                contractedU_nonneg I G edgeSeq e']
          _ = ((compEdges' I G edgeSeq α T').card : ℝ) := by simp
      have hVcard := card_compEdges'_add_one T'
      have hVreal : ((compEdges' I G edgeSeq α T').card : ℝ) + 1 =
          ((compVerts' I G edgeSeq α T').card : ℝ) := by exact_mod_cast hVcard
      rw [hcard1, Nat.cast_one, hrem0]; linarith
  have hpartV : (Finset.univ : Finset (ContractedVert I G edgeSeq)) =
      (compFinset G'_r).biUnion (compVerts' I G edgeSeq α) := by
    ext B; simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    exact ⟨G'_r.connectedComponentMk B, mem_compFinset _, mem_componentVerts_iff.mpr rfl⟩
  have hdisjV : Set.PairwiseDisjoint (compFinset G'_r : Set G'_r.ConnectedComponent)
      (compVerts' I G edgeSeq α) := fun T₁ _ T₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro B h1 h2
    rw [compVerts', mem_componentVerts_iff] at h1 h2; exact hne (h1.symm.trans h2)
  have hsumV : (∑ T' ∈ compFinset G'_r, ((compVerts' I G edgeSeq α T').card : ℝ)) =
      (Fintype.card (ContractedVert I G edgeSeq) : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_biUnion hdisjV, ← hpartV, Finset.card_univ])
  have hpartE : G'_r.edgeFinset = (compFinset G'_r).biUnion (compEdges' I G edgeSeq α) := by
    ext e'; rw [← inducedEdges_univ G'_r]; simp only [Finset.mem_biUnion, compEdges']
    induction e' using Sym2.inductionOn with | _ B₁ B₂ =>
      simp only [mem_inducedEdges_mk_iff, Finset.mem_univ, and_true, compVerts',
        mem_componentVerts_iff]
      exact ⟨fun h ↦ ⟨G'_r.connectedComponentMk B₁, mem_compFinset _, h, rfl,
        (SimpleGraph.ConnectedComponent.eq.mpr h.reachable).symm⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisjE : Set.PairwiseDisjoint (compFinset G'_r : Set G'_r.ConnectedComponent)
      (compEdges' I G edgeSeq α) := fun T₁ _ T₂ _ hne ↦
    disjoint_inducedEdges_of_disjoint G'_r (hdisjV (mem_compFinset T₁) (mem_compFinset T₂) hne)
  have hsumEr : ∑ T' ∈ compFinset G'_r, ∑ e' ∈ compEdges' I G edgeSeq α T', est I G edgeSeq α e' =
      ∑ e' ∈ G'_r.edgeFinset, est I G edgeSeq α e' := by
    conv_rhs => rw [hpartE, Finset.sum_biUnion hdisjE]
  have hsum_fill : ∑ e' ∈ G'.edgeFinset \ G'_r.edgeFinset, est I G edgeSeq α e' =
      ∑ T' ∈ compFinset G'_r, remFiller T' := by
    have h1 : ∀ e' ∈ G'.edgeFinset \ G'_r.edgeFinset,
        est I G edgeSeq α e' = fillerEst I G edgeSeq α e' := fun e' he' ↦
      est_eq_not_mem (Finset.mem_sdiff.mp he').2
    rw [Finset.sum_congr rfl h1]
    have h2 : ∀ e' ∈ G'.edgeFinset \ G'_r.edgeFinset,
        fillerEst I G edgeSeq α e' =
          ∑ B : ContractedVert I G edgeSeq,
            if NeedsFillerVia I G edgeSeq α B e' then
              1 - 2 * contractedLoad I G edgeSeq B else 0 := fun e' he' ↦
      fillerEst_eq_sum_univ (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he').1)
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    conv_lhs => arg 1; rw [hpartV]
    rw [Finset.sum_biUnion hdisjV]
    refine Finset.sum_congr rfl fun T' _ ↦ ?_
    by_cases hcond : ∃ hT : (compEdges' I G edgeSeq α T').Nonempty,
        IsLargeComp' I G edgeSeq α T' ∧ ¬ IsSeedEdge I G edgeSeq (minEdge' I G edgeSeq α T' hT)
    · have hT := hcond.choose
      have hL := hcond.choose_spec.1
      have hns := hcond.choose_spec.2
      let B₀ := otherEndpoint I G edgeSeq (minEdge' I G edgeSeq α T' hT)
      let f₀ := fillerEdge' I G edgeSeq α T' hT hns
      have hB₀_mem : B₀ ∈ compVerts' I G edgeSeq α T' :=
        (mem_inducedEdges_iff.mp (minEdge'_spec T' hT).1).2 _ (otherEndpoint_mem I G edgeSeq _)
      have hf₀_mem : f₀ ∈ G'.edgeFinset \ G'_r.edgeFinset :=
        Finset.mem_sdiff.mpr ⟨(fillerEdge'_spec T' hT hns).2.1, (fillerEdge'_spec T' hT hns).2.2.1⟩
      have hrem_eq : remFiller T' = 1 - 2 * contractedLoad I G edgeSeq B₀ := by
        dsimp [remFiller]; split_ifs; rfl
      have hT₀ : G'_r.connectedComponentMk B₀ = T' := mem_componentVerts_iff.mp hB₀_mem
      have hneeds : NeedsFillerVia I G edgeSeq α B₀ f₀ := by
        rw [needsFillerVia_iff]; dsimp only; rw [hT₀]; exact ⟨hT, hL, hns, rfl, rfl⟩
      rw [hrem_eq]
      rw [Finset.sum_eq_single_of_mem B₀ hB₀_mem]
      · rw [Finset.sum_eq_single_of_mem f₀ hf₀_mem]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hneeds h
        · intro e' _ he'ne
          refine ite_eq_right_iff.mpr fun hn ↦ ?_
          exfalso
          rw [needsFillerVia_iff] at hn; dsimp only at hn; rw [hT₀] at hn
          obtain ⟨_, _, _, _, rfl⟩ := hn
          exact he'ne rfl
      · intro B hBT hBne
        refine Finset.sum_eq_zero fun e' _ ↦ ite_eq_right_iff.mpr fun hn ↦ ?_
        exfalso
        rw [compVerts', mem_componentVerts_iff] at hBT
        rw [needsFillerVia_iff] at hn; dsimp only at hn; rw [hBT] at hn
        obtain ⟨_, _, _, hBeq, _⟩ := hn
        exact hBne hBeq
    · have hrem0 : remFiller T' = 0 := by
        dsimp [remFiller]; split_ifs; rfl
      rw [hrem0]
      refine Finset.sum_eq_zero fun B hBT ↦ Finset.sum_eq_zero fun e' _ ↦ ?_
      refine ite_eq_right_iff.mpr fun hn ↦ ?_
      exfalso
      rw [compVerts', mem_componentVerts_iff] at hBT
      rw [needsFillerVia_iff] at hn; dsimp only at hn; rw [hBT] at hn
      obtain ⟨hT', hL', hns', _⟩ := hn
      exact hcond ⟨hT', hL', hns'⟩
  have hsubE : G'_r.edgeFinset ⊆ G'.edgeFinset :=
    SimpleGraph.edgeFinset_subset_edgeFinset.mpr contractedRoundedGraph_le
  have hsumE : ∑ e' ∈ G'.edgeFinset, est I G edgeSeq α e' =
      (∑ e' ∈ G'_r.edgeFinset, est I G edgeSeq α e') +
        ∑ e' ∈ G'.edgeFinset \ G'_r.edgeFinset, est I G edgeSeq α e' := by
    rw [← Finset.sum_sdiff hsubE, add_comm]
  have hCard_eq : (Nat.card (finalForest I G edgeSeq α hα0).ConnectedComponent : ℝ) =
      ∑ T' ∈ compFinset G'_r,
        (Nat.card (compSplitGraph I G edgeSeq α hα0
          ((roundedCompEquiv I G edgeSeq α hα0 hα1).symm T')).ConnectedComponent : ℝ) := by
    rw [finalForest_card_connectedComponent_eq hα0, Nat.cast_sum]
    symm
    refine Finset.sum_bij (fun T' _ ↦ (roundedCompEquiv I G edgeSeq α hα0 hα1).symm T')
      (fun T' _ ↦ mem_compFinset _) (fun _ _ _ _ h ↦ (Equiv.symm _).injective h) ?_
      fun _ _ ↦ rfl
    intro C _; exact ⟨roundedCompEquiv I G edgeSeq α hα0 hα1 C, mem_compFinset _,
      (Equiv.symm_apply_apply _ C)⟩
  have hsum_all := Finset.sum_le_sum fun T' (_ : T' ∈ compFinset G'_r) ↦ hcomp_bound T'
  simp only [Finset.sum_sub_distrib] at hsum_all
  rw [← hCard_eq, hsumV, ← hsum_fill, hsumEr] at hsum_all
  linarith

end EdgeContributionsAndEst

section EstimateLowerBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lower-bound estimate cases for extension edges (`TreeCover.tex:443-520`). -/
theorem est_ge_of_isExtensionEdge {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    {e' : Sym2 (ContractedVert I G edgeSeq)} (hext : IsExtensionEdge I G edgeSeq e')
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj] :
    2 * contractedX I G edgeSeq e' - 1 ≤ est I G edgeSeq α e' ∨
      (e' ∈ (contractedRoundedGraph I G edgeSeq α).edgeFinset ∧
        2 * contractedX I G edgeSeq e' - 1 -
            2 * contractedU I G edgeSeq e' * (1 - contractedX I G edgeSeq e') ≤
          est I G edgeSeq α e') ∨
      (e' ∉ (contractedRoundedGraph I G edgeSeq α).edgeFinset ∧ 0 ≤ est I G edgeSeq α e') := by
  classical
  let G'_r := contractedRoundedGraph I G edgeSeq α
  let x' := contractedX I G edgeSeq e'
  let u' := contractedU I G edgeSeq e'
  let v_e := seedOrExtEndpoint I G edgeSeq e'
  let w := otherEndpoint I G edgeSeq e'
  have hy_ext := contractedY_of_isExtensionEdge hext
  have hy_mul := contractedY_eq_mul_contractedX I G edgeSeq e'
  have hb_eq : contractedLoad I G edgeSeq v_e = 1 - (1 + u') * x' := by
    change contractedLoad I G edgeSeq v_e = 1 - (1 + contractedU I G edgeSeq e') *
      contractedX I G edgeSeq e'
    linarith
  by_cases hr : e' ∈ G'_r.edgeFinset
  · right; left; refine ⟨hr, ?_⟩
    have hest : est I G edgeSeq α e' = 1 - 2 * contractedLoad I G edgeSeq v_e - 2 * u' := by
      refine est_eq_mem_neg hr ?_
      rintro ⟨_, _, _, hs⟩
      exact not_isSeedEdge_and_isExtensionEdge I G edgeSeq e' ⟨hs, hext⟩
    rw [hest]
    dsimp only [x', u', v_e] at hb_eq ⊢
    rw [hb_eq]
    exact le_of_eq (by ring)
  · have hw_no : ¬ NeedsFillerVia I G edgeSeq α w e' := by
      rintro ⟨_, _, _, _, hc⟩
      have hvw := seedOrExtEndpoint_eq_of_contractedInEdge_extension hc hext
      exact seedOrExtEndpoint_ne_otherEndpoint (isExtensionEdge_mem_edgeSet hext) hvw
    have hest_f : est I G edgeSeq α e' = fillerEst I G edgeSeq α e' := est_eq_not_mem hr
    by_cases hv : NeedsFillerVia I G edgeSeq α v_e e'
    · left
      have hest_v : est I G edgeSeq α e' = 1 - 2 * contractedLoad I G edgeSeq v_e := by
        rw [hest_f]; unfold fillerEst; split_ifs <;> first | contradiction | ring
      rw [hest_v, hb_eq]
      have hux : 0 ≤ x' * u' :=
        mul_nonneg (contractedX_nonneg I G edgeSeq e') (contractedU_nonneg I G edgeSeq e')
      linarith
    · right; right; refine ⟨hr, ?_⟩
      have hest_0 : est I G edgeSeq α e' = 0 := by
        rw [hest_f]; unfold fillerEst; split_ifs <;> first | contradiction | ring
      rw [hest_0]

/-- Lower-bound estimate cases for seed edges (`TreeCover.tex:522-639`). -/
theorem est_ge_of_isSeedEdge {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}
    (hα1 : α ≤ 1)
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    {e' : Sym2 (ContractedVert I G edgeSeq)} (hs : IsSeedEdge I G edgeSeq e') :
    2 * contractedX I G edgeSeq e' - 2 ≤ est I G edgeSeq α e' ∨
      (e' ∈ (contractedRoundedGraph I G edgeSeq α).edgeFinset ∧
        2 * contractedX I G edgeSeq e' - 2 -
            2 * contractedU I G edgeSeq e' * (1 - contractedX I G edgeSeq e') ≤
          est I G edgeSeq α e') ∨
      (e' ∉ (contractedRoundedGraph I G edgeSeq α).edgeFinset ∧
        ∃ x₂ : ℝ, 0 ≤ x₂ ∧ x₂ ≤ contractedX I G edgeSeq e' ∧
          1 - x₂ ≤ contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') +
            contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') +
            contractedU I G edgeSeq e' * contractedX I G edgeSeq e' ∧
          2 * contractedX I G edgeSeq e' - 2 - (2 * x₂ - 1) ≤ est I G edgeSeq α e') := by
  classical
  let G'_r := contractedRoundedGraph I G edgeSeq α
  let x' := contractedX I G edgeSeq e'
  let u' := contractedU I G edgeSeq e'
  let v_e := seedOrExtEndpoint I G edgeSeq e'
  let w := otherEndpoint I G edgeSeq e'
  have hy_seed := contractedY_of_isSeedEdge hs
  have hy_mul := contractedY_eq_mul_contractedX I G edgeSeq e'
  have hb_sum : contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w =
      2 - (1 + u') * x' := by
    change contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w =
      2 - (1 + contractedU I G edgeSeq e') * contractedX I G edgeSeq e'
    linarith
  by_cases hr : e' ∈ G'_r.edgeFinset
  · let T' := G'_r.connectedComponentMk v_e
    by_cases hL : IsLargeComp' I G edgeSeq α T'
    · right; left; refine ⟨hr, ?_⟩
      have hT : (compEdges' I G edgeSeq α T').Nonempty := by
        by_contra hnot
        exact absurd hL (not_lt.mpr (compLoad'_le_one_of_not_nonempty hnot))
      have he'_comp : e' ∈ compEdges' I G edgeSeq α T' := by
        rw [compEdges', mem_inducedEdges_iff]
        refine ⟨hr, fun X hX ↦ ?_⟩
        rw [compVerts', mem_componentVerts_iff]
        have he'_r : G'_r.Adj v_e w := by
          rw [← SimpleGraph.mem_edgeSet, mk_seedOrExtEndpoint_otherEndpoint]
          exact SimpleGraph.mem_edgeFinset.mp hr
        rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e', Sym2.mem_iff] at hX
        rcases hX with rfl | rfl
        · rfl
        · exact (SimpleGraph.ConnectedComponent.eq.mpr he'_r.reachable).symm
      have he'_min : e' = minEdge' I G edgeSeq α T' hT := by
        by_contra hne
        exact not_isSeedEdge_and_isExtensionEdge I G edgeSeq e'
          ⟨hs, isExtensionEdge_of_ne_minEdge' T' hT he'_comp hne⟩
      have hest : est I G edgeSeq α e' =
          2 - 2 * contractedLoad I G edgeSeq v_e - 2 * u' - 2 * contractedLoad I G edgeSeq w :=
        est_eq_mem_pos hr ⟨hT, hL, he'_min, hs⟩
      rw [hest]; linarith
    · left
      have hle1 : compLoad' I G edgeSeq α T' ≤ 1 := not_lt.mp hL
      have hx1 : x' = 1 := by
        refine le_antisymm (contractedX_le_one I G edgeSeq e') ?_
        by_contra hlt
        push Not at hlt
        have hsum_gt := nonTight_seedEdge_load_sum_gt_one hs hlt
        have he'_r : G'_r.Adj v_e w := by
          rw [← SimpleGraph.mem_edgeSet, mk_seedOrExtEndpoint_otherEndpoint]
          exact SimpleGraph.mem_edgeFinset.mp hr
        have hv_in : v_e ∈ compVerts' I G edgeSeq α T' :=
          mem_componentVerts_iff.mpr rfl
        have hw_in : w ∈ compVerts' I G edgeSeq α T' :=
          mem_componentVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr he'_r.reachable).symm
        have he'_in : e' ∈ compEdges' I G edgeSeq α T' :=
          (mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e') ▸
            mem_inducedEdges_mk_iff.mpr ⟨he'_r, hv_in, hw_in⟩
        have hne_vw : v_e ≠ w :=
          seedOrExtEndpoint_ne_otherEndpoint (isSeedEdge_mem_edgeSet hs)
        have hbv_le : contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w ≤
            ∑ B ∈ compVerts' I G edgeSeq α T', contractedLoad I G edgeSeq B := by
          rw [← Finset.sum_pair hne_vw]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.insert_subset hv_in (Finset.singleton_subset_iff.mpr hw_in))
            fun B _ _ ↦ contractedLoad_nonneg I G edgeSeq B
        have hue_le : u' ≤ ∑ g' ∈ compEdges' I G edgeSeq α T', contractedU I G edgeSeq g' :=
          Finset.single_le_sum (fun g' _ ↦ contractedU_nonneg I G edgeSeq g') he'_in
        change (∑ B ∈ compVerts' I G edgeSeq α T', contractedLoad I G edgeSeq B) +
          ∑ g' ∈ compEdges' I G edgeSeq α T', contractedU I G edgeSeq g' ≤ 1 at hle1
        linarith
      obtain ⟨hu0, _, hbv0⟩ := tight_seedEdge_spec hs hx1
      have hest : est I G edgeSeq α e' = 1 - 2 * contractedLoad I G edgeSeq v_e - 2 * u' :=
        est_eq_mem_neg hr fun ⟨_, hL', _⟩ ↦ hL hL'
      rw [hest]
      dsimp only [v_e, u', x'] at hbv0 hx1 ⊢
      rw [hbv0, hu0, hx1]; norm_num
  · have hest_f : est I G edgeSeq α e' = fillerEst I G edgeSeq α e' := est_eq_not_mem hr
    by_cases hv : NeedsFillerVia I G edgeSeq α v_e e' <;>
      by_cases hw : NeedsFillerVia I G edgeSeq α w e'
    · left
      have hest_both : est I G edgeSeq α e' =
          (1 - 2 * contractedLoad I G edgeSeq v_e) + (1 - 2 * contractedLoad I G edgeSeq w) := by
        rw [hest_f]; unfold fillerEst; split_ifs <;> first | contradiction | ring
      have hux : 0 ≤ x' * u' :=
        mul_nonneg (contractedX_nonneg I G edgeSeq e') (contractedU_nonneg I G edgeSeq e')
      linarith
    · right; right; refine ⟨hr, ?_⟩
      have hest_v : est I G edgeSeq α e' = 1 - 2 * contractedLoad I G edgeSeq v_e := by
        rw [hest_f]; unfold fillerEst; split_ifs <;> first | contradiction | ring
      have hpos_u : 0 < 1 + u' := by linarith [contractedU_nonneg I G edgeSeq e']
      let x₁ := (1 - contractedLoad I G edgeSeq v_e) / (1 + u')
      let x₂ := (1 - contractedLoad I G edgeSeq w) / (1 + u')
      have hx₁_nn : 0 ≤ x₁ :=
        div_nonneg (by linarith [contractedLoad_le_one I G edgeSeq v_e]) hpos_u.le
      have hx₂_nn : 0 ≤ x₂ :=
        div_nonneg (by linarith [contractedLoad_le_one I G edgeSeq w]) hpos_u.le
      have hx_sum : x₁ + x₂ = x' := by
        dsimp [x₁, x₂]; rw [← add_div, div_eq_iff hpos_u.ne']; linarith
      have hx_lt_one : x' < 1 := by
        by_contra hge
        have hx1 : x' = 1 := le_antisymm (contractedX_le_one I G edgeSeq e') (not_lt.mp hge)
        have hlt_a : x' < α := by
          by_contra hge_a
          have he'_set : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet :=
            isSeedEdge_mem_edgeSet hs
          have hadj : G'_r.Adj v_e w := (contractedRoundedGraph_adj_iff v_e w).mpr
            ⟨by rwa [← SimpleGraph.mem_edgeSet, mk_seedOrExtEndpoint_otherEndpoint],
              by rw [mk_seedOrExtEndpoint_otherEndpoint]; exact not_lt.mp hge_a⟩
          exact hr (SimpleGraph.mem_edgeFinset.mpr
            (by rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e']; exact hadj))
        linarith
      have hx₁_le1 : x₁ ≤ 1 := by linarith
      have hbv_eq : contractedLoad I G edgeSeq v_e = 1 - x₁ - u' * x₁ := by
        dsimp [x₁]; field_simp [hpos_u.ne']; ring
      have hbw_eq : contractedLoad I G edgeSeq w = 1 - x₂ - u' * x₂ := by
        dsimp [x₂]; field_simp [hpos_u.ne']; ring
      have h1x₂ :
          1 - x₂ ≤ contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w + u' * x' := by
        rw [hbv_eq, hbw_eq, ← hx_sum]; nlinarith
      have hux1 : 0 ≤ u' * x₁ := mul_nonneg (contractedU_nonneg I G edgeSeq e') hx₁_nn
      refine ⟨x₂, hx₂_nn, by linarith, h1x₂, ?_⟩
      rw [hest_v]; dsimp only [v_e, u', x'] at hbv_eq hx_sum ⊢
      rw [hbv_eq, ← hx_sum]; linarith
    · right; right; refine ⟨hr, ?_⟩
      have hest_w : est I G edgeSeq α e' = 1 - 2 * contractedLoad I G edgeSeq w := by
        rw [hest_f]; unfold fillerEst; split_ifs <;> first | contradiction | ring
      have hpos_u : 0 < 1 + u' := by linarith [contractedU_nonneg I G edgeSeq e']
      let x₁ := (1 - contractedLoad I G edgeSeq w) / (1 + u')
      let x₂ := (1 - contractedLoad I G edgeSeq v_e) / (1 + u')
      have hx₁_nn : 0 ≤ x₁ :=
        div_nonneg (by linarith [contractedLoad_le_one I G edgeSeq w]) hpos_u.le
      have hx₂_nn : 0 ≤ x₂ :=
        div_nonneg (by linarith [contractedLoad_le_one I G edgeSeq v_e]) hpos_u.le
      have hx_sum : x₁ + x₂ = x' := by
        dsimp [x₁, x₂]; rw [← add_div, div_eq_iff hpos_u.ne']; linarith
      have hx_lt_one : x' < 1 := by
        by_contra hge
        have hx1 : x' = 1 := le_antisymm (contractedX_le_one I G edgeSeq e') (not_lt.mp hge)
        have hlt_a : x' < α := by
          by_contra hge_a
          have he'_set : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet :=
            isSeedEdge_mem_edgeSet hs
          have hadj : G'_r.Adj v_e w := (contractedRoundedGraph_adj_iff v_e w).mpr
            ⟨by rwa [← SimpleGraph.mem_edgeSet, mk_seedOrExtEndpoint_otherEndpoint],
              by rw [mk_seedOrExtEndpoint_otherEndpoint]; exact not_lt.mp hge_a⟩
          exact hr (SimpleGraph.mem_edgeFinset.mpr
            (by rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e']; exact hadj))
        linarith
      have hbw_eq : contractedLoad I G edgeSeq w = 1 - x₁ - u' * x₁ := by
        dsimp [x₁]; field_simp [hpos_u.ne']; ring
      have hbv_eq : contractedLoad I G edgeSeq v_e = 1 - x₂ - u' * x₂ := by
        dsimp [x₂]; field_simp [hpos_u.ne']; ring
      have h1x₂ :
          1 - x₂ ≤ contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w + u' * x' := by
        rw [hbv_eq, hbw_eq, ← hx_sum]; nlinarith
      have hux1 : 0 ≤ u' * x₁ := mul_nonneg (contractedU_nonneg I G edgeSeq e') hx₁_nn
      refine ⟨x₂, hx₂_nn, by linarith, h1x₂, ?_⟩
      rw [hest_w]; dsimp only [w, u', x'] at hbw_eq hx_sum ⊢
      rw [hbw_eq, ← hx_sum]; linarith
    · left
      have hest_0 : est I G edgeSeq α e' = 0 := by
        rw [hest_f]; unfold fillerEst; split_ifs <;> first | contradiction | ring
      have hx1 := contractedX_le_one I G edgeSeq e'
      rw [hest_0]; linarith

end EstimateLowerBounds

section FirstAndGeneralApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Summary component bound (`TreeCover.tex:641-674`): any `β ≥ 0`
satisfying the per-edge seed/extension `est` bounds yields `(2 + β)(|V| - ∑ x(e))` components. -/
theorem card_finalForest_le_of_beta {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    [DecidableRel (roundedGraph I G edgeSeq α).Adj]
    (hseed : ∀ e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset,
      IsSeedEdge I G edgeSeq e' →
      2 * contractedX I G edgeSeq e' - 2 -
        β * (contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') +
          contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') +
          contractedX I G edgeSeq e' * contractedU I G edgeSeq e') ≤ est I G edgeSeq α e')
    (hext : ∀ e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset,
      IsExtensionEdge I G edgeSeq e' →
      2 * contractedX I G edgeSeq e' - 1 -
        β * (contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') +
          contractedX I G edgeSeq e' * contractedU I G edgeSeq e') ≤ est I G edgeSeq α e') :
    (Nat.card (finalForest I G edgeSeq α hα0).ConnectedComponent : ℝ) ≤
      (2 + β) * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) := by
  classical
  let G' := contractedSupportGraph I G edgeSeq
  let Seed := G'.edgeFinset.filter (IsSeedEdge I G edgeSeq)
  let Ext := G'.edgeFinset.filter (IsExtensionEdge I G edgeSeq)
  have hpart : G'.edgeFinset = Seed ∪ Ext := by
    ext e'; simp only [Seed, Ext, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨fun he ↦ (isSeedEdge_or_isExtensionEdge he).elim (fun h ↦ Or.inl ⟨he, h⟩)
      (fun h ↦ Or.inr ⟨he, h⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint Seed Ext := Finset.disjoint_filter.mpr fun e' _ hs he ↦
    not_isSeedEdge_and_isExtensionEdge I G edgeSeq e' ⟨hs, he⟩
  have hsum_est_ge : ∑ e' ∈ G'.edgeFinset, est I G edgeSeq α e' ≥
      2 * (∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e') -
        ((G'.edgeFinset.card : ℝ) + (Seed.card : ℝ)) -
        β * ((∑ e' ∈ G'.edgeFinset, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e')) +
          (∑ e' ∈ Seed, contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e')) +
          ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := by
    have hSeed_ge : ∑ e' ∈ Seed, est I G edgeSeq α e' ≥
        ∑ e' ∈ Seed, (2 * contractedX I G edgeSeq e' - 2 -
          β * (contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') +
            contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') +
            contractedX I G edgeSeq e' * contractedU I G edgeSeq e')) :=
      Finset.sum_le_sum fun e' he' ↦
        hseed e' (Finset.mem_filter.mp he').1 (Finset.mem_filter.mp he').2
    have hExt_ge : ∑ e' ∈ Ext, est I G edgeSeq α e' ≥
        ∑ e' ∈ Ext, (2 * contractedX I G edgeSeq e' - 1 -
          β * (contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') +
            contractedX I G edgeSeq e' * contractedU I G edgeSeq e')) :=
      Finset.sum_le_sum fun e' he' ↦
        hext e' (Finset.mem_filter.mp he').1 (Finset.mem_filter.mp he').2
    have hsum_est : ∑ e' ∈ G'.edgeFinset, est I G edgeSeq α e' =
        (∑ e' ∈ Seed, est I G edgeSeq α e') + ∑ e' ∈ Ext, est I G edgeSeq α e' := by
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
    have hcard_part : (G'.edgeFinset.card : ℝ) = (Seed.card : ℝ) + (Ext.card : ℝ) := by
      exact_mod_cast (by rw [hpart, Finset.card_union_of_disjoint hdisj])
    have hsum_x : ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' =
        (∑ e' ∈ Seed, contractedX I G edgeSeq e') + ∑ e' ∈ Ext, contractedX I G edgeSeq e' := by
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
    have hsum_v :
        ∑ e' ∈ G'.edgeFinset, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') =
          (∑ e' ∈ Seed, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e')) +
            ∑ e' ∈ Ext, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') := by
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
    have hsum_xu : ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' * contractedU I G edgeSeq e' =
        (∑ e' ∈ Seed, contractedX I G edgeSeq e' * contractedU I G edgeSeq e') +
          ∑ e' ∈ Ext, contractedX I G edgeSeq e' * contractedU I G edgeSeq e' := by
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_two, mul_one] at hSeed_ge hExt_ge
    have hbeta_eq :
        β * (∑ x ∈ Seed, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq x) +
            ∑ x ∈ Seed, contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq x) +
            ∑ x ∈ Seed, contractedX I G edgeSeq x * contractedU I G edgeSeq x) +
          β * (∑ x ∈ Ext, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq x) +
            ∑ x ∈ Ext, contractedX I G edgeSeq x * contractedU I G edgeSeq x) =
          β * (∑ e' ∈ G'.edgeFinset, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') +
            ∑ e' ∈ Seed, contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') +
            ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := by
      rw [hsum_v, hsum_xu]; ring
    linarith
  have hcard_le : (G'.edgeFinset.card : ℝ) + (Seed.card : ℝ) ≤
      (Fintype.card (ContractedVert I G edgeSeq) : ℝ) := by
    exact_mod_cast card_edgeFinset_add_card_seedEdges_le I G edgeSeq
  have hb_le_univ :
      (∑ e' ∈ G'.edgeFinset, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e')) +
        (∑ e' ∈ Seed, contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e')) ≤
        ∑ B : ContractedVert I G edgeSeq, contractedLoad I G edgeSeq B := by
    have hinj1 : Set.InjOn (seedOrExtEndpoint I G edgeSeq) (G'.edgeFinset : Set _) :=
      fun e₁ h₁ e₂ h₂ heq ↦ seedOrExtEndpoint_injective
        (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂) heq
    have hinj2 : Set.InjOn (otherEndpoint I G edgeSeq) (Seed : Set _) :=
      fun e₁ h₁ e₂ h₂ heq ↦ otherEndpoint_injective_of_isSeedEdge
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 heq
    have hdisj_img : Disjoint (G'.edgeFinset.image (seedOrExtEndpoint I G edgeSeq))
        (Seed.image (otherEndpoint I G edgeSeq)) := by
      rw [Finset.disjoint_left]; intro B h1 h2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp h2
      exact otherEndpoint_ne_seedOrExtEndpoint_of_isSeedEdge (Finset.mem_filter.mp he₂).2
        (SimpleGraph.mem_edgeFinset.mp he₁) heq
    rw [← Finset.sum_image hinj1, ← Finset.sum_image hinj2, ← Finset.sum_union hdisj_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun B _ _ ↦ contractedLoad_nonneg I G edgeSeq B
  have hslack_nn : 0 ≤ contractedSlack I G edgeSeq Finset.univ := by
    rw [contractedSlack_eq_slack_biUnion]
    exact slack_nonneg_of_feasible I G (algoY_isLPFeasibleY I G edgeSeq) _
  have hslack_eq : contractedSlack I G edgeSeq Finset.univ =
      (Fintype.card (ContractedVert I G edgeSeq) : ℝ) -
        ((∑ B : ContractedVert I G edgeSeq, contractedLoad I G edgeSeq B) +
          ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' * contractedU I G edgeSeq e') -
        ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' := by
    rw [contractedSlack_def, inducedEdges_univ G', Finset.card_univ]
    have hy : ∑ e' ∈ G'.edgeFinset, contractedY I G edgeSeq e' =
        (∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e') +
          ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' * contractedU I G edgeSeq e' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [contractedY_eq_mul_contractedX]; ring
    rw [hy]; ring
  have hblue_le :
      (∑ e' ∈ G'.edgeFinset, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e')) +
        (∑ e' ∈ Seed, contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e')) +
        ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' * contractedU I G edgeSeq e' ≤
        (Fintype.card (ContractedVert I G edgeSeq) : ℝ) -
          ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' := by linarith
  have hbeta_le :
      β * ((∑ e' ∈ G'.edgeFinset, contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e')) +
          (∑ e' ∈ Seed, contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e')) +
          ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e' * contractedU I G edgeSeq e') ≤
        β * ((Fintype.card (ContractedVert I G edgeSeq) : ℝ) -
          ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e') :=
    mul_le_mul_of_nonneg_left hblue_le hβ
  have hmain := card_finalForest_le_card_sub_sum_est (I := I) (G := G) (edgeSeq := edgeSeq)
    hα0 hα1
  have hpres := card_contractedVert_sub_sum_contractedX_eq I G edgeSeq
  have hbeta_rhs :
      β * ((Fintype.card (ContractedVert I G edgeSeq) : ℝ) -
          ∑ e' ∈ G'.edgeFinset, contractedX I G edgeSeq e') =
        β * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) := by
    dsimp only [G']; rw [hpres]
  have hsplit : (2 + β) * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) =
      2 * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) +
        β * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) :=
    add_mul _ _ _
  dsimp only [G'] at hsum_est_ge hcard_le hbeta_le hbeta_rhs
  linarith

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Maximum edge load `u_max = max_{e ∈ E(G)} u(e)` (`0` when `G` has no edges;
`TreeCover.tex:677`). -/
noncomputable def uMax : ℝ :=
  if h : G.edgeFinset.Nonempty then G.edgeFinset.sup' h I.u else 0

omit [DecidableEq V] in
theorem uMax_nonneg : 0 ≤ uMax I G := by
  unfold uMax; split_ifs with h
  · obtain ⟨e, he⟩ := h; exact (I.u_nonneg e).trans (Finset.le_sup' I.u he)
  · exact le_rfl

omit [DecidableEq V] in
theorem le_uMax_of_mem {e : Sym2 V} (he : e ∈ G.edgeFinset) : I.u e ≤ uMax I G := by
  unfold uMax; split_ifs with h
  · exact Finset.le_sup' I.u he
  · exact absurd ⟨e, he⟩ h

end

private lemma contractedU_le_uMax {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset) :
    contractedU I G edgeSeq e' ≤ uMax I G := by
  have he'_set : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet :=
    SimpleGraph.mem_edgeFinset.mp he'
  rw [contractedU_apply I G edgeSeq he'_set]
  exact le_uMax_of_mem I G
    (mem_uncontractedActiveEdges_iff.mp (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'_set⟩).2).1

/-- First approximation guarantee (`TreeCover.tex:678-680`): at `α = 1/2`, the split forest has
at most `(2 + 2 u_max)(|V| - ∑ x(e))` connected components. -/
theorem finalForest_card_connectedComponent_le_half (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
    [DecidableRel (roundedGraph I G edgeSeq (1 / 2)).Adj] :
    (Nat.card (finalForest I G edgeSeq (1 / 2) (by norm_num)).ConnectedComponent : ℝ) ≤
      (2 + 2 * uMax I G) * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) := by
  classical
  let G'_r := contractedRoundedGraph I G edgeSeq (1 / 2)
  have hu_nn : 0 ≤ 2 * uMax I G := by linarith [uMax_nonneg I G]
  have hlt_half : ∀ {e' : Sym2 (ContractedVert I G edgeSeq)},
      e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset → e' ∉ G'_r.edgeFinset →
      contractedX I G edgeSeq e' < 1 / 2 := fun {e'} he' he'not ↦ by
    by_contra hge
    have he'_set := SimpleGraph.mem_edgeFinset.mp he'
    rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e'] at he'_set he'not
    have hadj : G'_r.Adj (seedOrExtEndpoint I G edgeSeq e') (otherEndpoint I G edgeSeq e') :=
      (contractedRoundedGraph_adj_iff _ _).mpr
        ⟨(SimpleGraph.mem_edgeSet _).mp he'_set,
          by rw [mk_seedOrExtEndpoint_otherEndpoint]; exact not_lt.mp hge⟩
    exact he'not (SimpleGraph.mem_edgeFinset.mpr hadj)
  refine card_finalForest_le_of_beta (α := 1 / 2) (β := 2 * uMax I G)
    (by norm_num) (by norm_num) hu_nn (fun e' he' hs ↦ ?_) (fun e' he' hext ↦ ?_)
  · let v_e := seedOrExtEndpoint I G edgeSeq e'
    let w := otherEndpoint I G edgeSeq e'
    have hub_nn : 0 ≤ contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w +
        contractedX I G edgeSeq e' * contractedU I G edgeSeq e' :=
      add_nonneg (add_nonneg (contractedLoad_nonneg I G edgeSeq v_e)
          (contractedLoad_nonneg I G edgeSeq w))
        (mul_nonneg (contractedX_nonneg I G edgeSeq e') (contractedU_nonneg I G edgeSeq e'))
    have hmul_nn : 0 ≤ 2 * uMax I G *
        (contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w +
          contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := mul_nonneg hu_nn hub_nn
    rcases est_ge_of_isSeedEdge (α := 1 / 2) (by norm_num) hs with
      h | ⟨_, h⟩ | ⟨hnot, x₂, _, hx₂le, _, h⟩
    · linarith
    · have hy_seed := contractedY_of_isSeedEdge hs
      have hy_mul := contractedY_eq_mul_contractedX I G edgeSeq e'
      have h1x : 1 - contractedX I G edgeSeq e' ≤
          contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w +
            contractedX I G edgeSeq e' * contractedU I G edgeSeq e' := by linarith
      have hu_le := contractedU_le_uMax he'
      have hx_le1 := contractedX_le_one I G edgeSeq e'
      have hprod : 2 * contractedU I G edgeSeq e' * (1 - contractedX I G edgeSeq e') ≤
          2 * uMax I G * (contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w +
            contractedX I G edgeSeq e' * contractedU I G edgeSeq e') :=
        calc 2 * contractedU I G edgeSeq e' * (1 - contractedX I G edgeSeq e')
            ≤ 2 * uMax I G * (1 - contractedX I G edgeSeq e') :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ ≤ 2 * uMax I G * (contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w +
                contractedX I G edgeSeq e' * contractedU I G edgeSeq e') :=
              mul_le_mul_of_nonneg_left h1x hu_nn
      linarith
    · have hx₂_lt := hx₂le.trans_lt (hlt_half he' hnot)
      linarith
  · let v_e := seedOrExtEndpoint I G edgeSeq e'
    have hub_nn : 0 ≤ contractedLoad I G edgeSeq v_e +
        contractedX I G edgeSeq e' * contractedU I G edgeSeq e' :=
      add_nonneg (contractedLoad_nonneg I G edgeSeq v_e)
        (mul_nonneg (contractedX_nonneg I G edgeSeq e') (contractedU_nonneg I G edgeSeq e'))
    have hmul_nn : 0 ≤ 2 * uMax I G * (contractedLoad I G edgeSeq v_e +
        contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := mul_nonneg hu_nn hub_nn
    rcases est_ge_of_isExtensionEdge (α := 1 / 2) hext with h | ⟨_, h⟩ | ⟨hnot, h0⟩
    · linarith
    · have hy_ext := contractedY_of_isExtensionEdge hext
      have hy_mul := contractedY_eq_mul_contractedX I G edgeSeq e'
      have h1x : 1 - contractedX I G edgeSeq e' =
          contractedLoad I G edgeSeq v_e +
            contractedX I G edgeSeq e' * contractedU I G edgeSeq e' := by linarith
      have hu_le := contractedU_le_uMax he'
      have hx_le1 := contractedX_le_one I G edgeSeq e'
      have hprod : 2 * contractedU I G edgeSeq e' * (1 - contractedX I G edgeSeq e') ≤
          2 * uMax I G * (contractedLoad I G edgeSeq v_e +
            contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := by
        rw [← h1x]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    · have hx_lt := hlt_half he' hnot
      linarith

private theorem finalForest_card_connectedComponent_le_general_aux {I : TreeCoverInstance V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {α β : ℝ} (hα_eq : α = (1 + β) / (2 + β)) (hβ0 : 0 ≤ β) (hβ_quad : 2 ≤ β * (1 + β))
    [DecidableRel (roundedGraph I G edgeSeq α).Adj] :
    (Nat.card (finalForest I G edgeSeq α
        (hα_eq ▸ div_pos (by linarith) (by linarith))).ConnectedComponent : ℝ) ≤
      (2 + β) * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) := by
  classical
  let G'_r := contractedRoundedGraph I G edgeSeq α
  have hα0 : 0 < α := hα_eq ▸ div_pos (by linarith) (by linarith)
  have hα1 : α ≤ 1 := hα_eq ▸ (div_le_one (by linarith)).mpr (by linarith)
  have hlt_alpha : ∀ {e' : Sym2 (ContractedVert I G edgeSeq)},
      e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset → e' ∉ G'_r.edgeFinset →
      contractedX I G edgeSeq e' < α := fun {e'} he' he'not ↦ by
    by_contra hge
    have he'_set := SimpleGraph.mem_edgeFinset.mp he'
    rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e'] at he'_set he'not
    have hadj : G'_r.Adj (seedOrExtEndpoint I G edgeSeq e') (otherEndpoint I G edgeSeq e') :=
      (contractedRoundedGraph_adj_iff _ _).mpr
        ⟨(SimpleGraph.mem_edgeSet _).mp he'_set,
          by rw [mk_seedOrExtEndpoint_otherEndpoint]; exact not_lt.mp hge⟩
    exact he'not (SimpleGraph.mem_edgeFinset.mpr hadj)
  have hge_alpha : ∀ {e' : Sym2 (ContractedVert I G edgeSeq)},
      e' ∈ G'_r.edgeFinset → α ≤ contractedX I G edgeSeq e' := fun {e'} he' ↦ by
    induction e' using Sym2.inductionOn with | _ B₁ B₂ =>
      exact ((contractedRoundedGraph_adj_iff B₁ B₂).mp (SimpleGraph.mem_edgeFinset.mp he')).2
  have hround_up_est : ∀ {e' : Sym2 (ContractedVert I G edgeSeq)},
      e' ∈ G'_r.edgeFinset →
      2 * contractedU I G edgeSeq e' * (1 - contractedX I G edgeSeq e') ≤
        β * (contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := fun {e'} he' ↦ by
    have hxa : (1 + β) / (2 + β) ≤ contractedX I G edgeSeq e' := hα_eq ▸ hge_alpha he'
    have hmul' : 1 + β ≤ contractedX I G edgeSeq e' * (2 + β) :=
      (div_le_iff₀ (by linarith)).mp hxa
    have hmul : 1 + β ≤ (2 + β) * contractedX I G edgeSeq e' := by linarith
    have h1x : (1 + β) * (1 - contractedX I G edgeSeq e') ≤ contractedX I G edgeSeq e' := by
      linarith
    have h2 : 2 * (1 - contractedX I G edgeSeq e') ≤ β * contractedX I G edgeSeq e' := by
      have h1 : 2 * (1 - contractedX I G edgeSeq e') ≤
          β * (1 + β) * (1 - contractedX I G edgeSeq e') :=
        mul_le_mul_of_nonneg_right hβ_quad (by linarith [contractedX_le_one I G edgeSeq e'])
      have h2' : β * ((1 + β) * (1 - contractedX I G edgeSeq e')) ≤
          β * contractedX I G edgeSeq e' := mul_le_mul_of_nonneg_left h1x hβ0
      linarith
    have := mul_le_mul_of_nonneg_right h2 (contractedU_nonneg I G edgeSeq e')
    linarith
  have hround_down_est : ∀ {x : ℝ}, x ≤ α → -(2 * x - 1) ≥ -β * (1 - x) := fun {x} hx ↦ by
    have hx' : x ≤ (1 + β) / (2 + β) := hα_eq ▸ hx
    have h : x * (2 + β) ≤ 1 + β := (le_div_iff₀ (by linarith : 0 < 2 + β)).mp hx'
    linarith
  refine card_finalForest_le_of_beta hα0 hα1 hβ0 (fun e' he' hs ↦ ?_) (fun e' he' hext ↦ ?_)
  · let v_e := seedOrExtEndpoint I G edgeSeq e'
    let w := otherEndpoint I G edgeSeq e'
    have hub_nn : 0 ≤ contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w +
        contractedX I G edgeSeq e' * contractedU I G edgeSeq e' :=
      add_nonneg (add_nonneg (contractedLoad_nonneg I G edgeSeq v_e)
          (contractedLoad_nonneg I G edgeSeq w))
        (mul_nonneg (contractedX_nonneg I G edgeSeq e') (contractedU_nonneg I G edgeSeq e'))
    have hmul_nn : 0 ≤ β * (contractedLoad I G edgeSeq v_e + contractedLoad I G edgeSeq w +
        contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := mul_nonneg hβ0 hub_nn
    rcases est_ge_of_isSeedEdge hα1 hs with h | ⟨he'r, h⟩ | ⟨_, x₂, _, hx₂le, h1x₂, h⟩
    · linarith
    · have hup := hround_up_est he'r
      have hb_nn := mul_nonneg hβ0 (add_nonneg (contractedLoad_nonneg I G edgeSeq v_e)
        (contractedLoad_nonneg I G edgeSeq w))
      linarith
    · have hx₂_le : x₂ ≤ α := hx₂le.trans (hlt_alpha he' ‹_›).le
      have hdn := hround_down_est hx₂_le
      have hprod := mul_le_mul_of_nonneg_left h1x₂ hβ0
      linarith
  · let v_e := seedOrExtEndpoint I G edgeSeq e'
    have hub_nn : 0 ≤ contractedLoad I G edgeSeq v_e +
        contractedX I G edgeSeq e' * contractedU I G edgeSeq e' :=
      add_nonneg (contractedLoad_nonneg I G edgeSeq v_e)
        (mul_nonneg (contractedX_nonneg I G edgeSeq e') (contractedU_nonneg I G edgeSeq e'))
    have hmul_nn : 0 ≤ β * (contractedLoad I G edgeSeq v_e +
        contractedX I G edgeSeq e' * contractedU I G edgeSeq e') := mul_nonneg hβ0 hub_nn
    rcases est_ge_of_isExtensionEdge (α := α) hext with h | ⟨he'r, h⟩ | ⟨hnot, h0⟩
    · linarith
    · have hup := hround_up_est he'r
      have hb_nn := mul_nonneg hβ0 (contractedLoad_nonneg I G edgeSeq v_e)
      linarith
    · have hx_lt : contractedX I G edgeSeq e' ≤ α := (hlt_alpha he' hnot).le
      have hdn := hround_down_est hx_lt
      have hy_ext := contractedY_of_isExtensionEdge hext
      have hy_mul := contractedY_eq_mul_contractedX I G edgeSeq e'
      have h1x : 1 - contractedX I G edgeSeq e' =
          contractedLoad I G edgeSeq v_e +
            contractedX I G edgeSeq e' * contractedU I G edgeSeq e' := by linarith
      rw [h1x] at hdn
      linarith

/-- General approximation guarantee (`TreeCover.tex:691-711`): for `β ≥ 0` with `2 ≤ β(1 + β)`
and `α = (1 + β)/(2 + β)`, the split forest has at most `(2 + β)(|V| - ∑ x(e))` components. -/
theorem finalForest_card_connectedComponent_le_general {I : TreeCoverInstance V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ_quad : 2 ≤ β * (1 + β))
    [DecidableRel (roundedGraph I G edgeSeq ((1 + β) / (2 + β))).Adj] :
    (Nat.card (finalForest I G edgeSeq ((1 + β) / (2 + β))
        (div_pos (by linarith) (by linarith))).ConnectedComponent : ℝ) ≤
      (2 + β) * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) :=
  finalForest_card_connectedComponent_le_general_aux rfl hβ0 hβ_quad

/-- Specialization `β = 1`, `α = 2 / 3` (`TreeCover.tex:711`): the split forest has at most
`3 * (|V| - ∑ x(e))` connected components. -/
theorem finalForest_card_connectedComponent_le_two_thirds (I : TreeCoverInstance V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
    [DecidableRel (roundedGraph I G edgeSeq (2 / 3)).Adj] :
    (Nat.card (finalForest I G edgeSeq (2 / 3) (by norm_num)).ConnectedComponent : ℝ) ≤
      3 * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e) := by
  have h := finalForest_card_connectedComponent_le_general_aux (I := I) (G := G)
    (edgeSeq := edgeSeq) (α := 2 / 3) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Full `3`-approximation guarantee relative to `lpObjX` at `α = 2 / 3` (`TreeCover.tex:691-712`).
-/
theorem finalForest_forestCost_le_three_mul_lpObjX (I : TreeCoverInstance V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
    [DecidableRel (roundedGraph I G edgeSeq (2 / 3)).Adj] :
    forestCost I (finalForest I G edgeSeq (2 / 3) (by norm_num)) ≤
      3 * lpObjX I G (algoX I G edgeSeq) := by
  classical
  let F := finalForest I G edgeSeq (2 / 3) (by norm_num)
  rw [forestCost_eq_forestCostWith, lpObjX_def]
  change (∑ e ∈ F.edgeFinset, I.c e) + I.gamma * (Nat.card F.ConnectedComponent : ℝ) ≤ _
  have hedge := finalForest_edgeCost_le (I := I) (G := G) (edgeSeq := edgeSeq) (α := 2 / 3)
    (by norm_num)
  have h23 : (2 / (2 / 3 : ℝ)) = 3 := by norm_num
  rw [h23] at hedge
  have hcomp := mul_le_mul_of_nonneg_left
    (finalForest_card_connectedComponent_le_two_thirds (I := I) (G := G) (edgeSeq := edgeSeq))
    I.gamma_nonneg
  linarith

end FirstAndGeneralApprox

end Papers.arxiv_2404_10638

end
