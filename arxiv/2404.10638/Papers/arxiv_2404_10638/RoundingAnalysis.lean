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
public import Papers.arxiv_2404_10638.TreeSplitting
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated Tree Cover with Edge Loads: Rounding and Splitting

This module formalizes the threshold rounding, contracted component lifting, and forest-splitting
steps from Section 5.3 (`TreeCover.tex:403-418`) of Benjamin Rockel-Wolff,
*"A Fast 3-Approximation for the Capacitated Tree Cover Problem with Edge Loads"*
(`arXiv:2404.10638v1`). The edge-charging and approximation-ratio bounds are formalized downstream
in `RoundingBounds.lean`.

## Main declarations

* `Papers.arxiv_2404_10638.roundedGraph`,
  `Papers.arxiv_2404_10638.contractedRoundedGraph`: threshold-rounded subgraphs at `x(e) ≥ α`.
* `Papers.arxiv_2404_10638.roundedCompEquiv`,
  `Papers.arxiv_2404_10638.roundedGraph_componentLoad_eq`: bijection of connected components
  between `roundedGraph` and `contractedRoundedGraph`, preserving vertex sets and total loads.
* `Papers.arxiv_2404_10638.compFinset`, `Papers.arxiv_2404_10638.compSplitGraph`,
  `Papers.arxiv_2404_10638.finalForest`, `Papers.arxiv_2404_10638.finalForest_isFeasibleForest`,
  `Papers.arxiv_2404_10638.finalForest_edgeCost_le`: integral feasible forest produced by
  splitting large (`load > 1`) rounded components, with edge cost `≤ (2 / α) * ∑ c(e) x(e)`.

## Source correspondence

* Section 5.3 (`TreeCover.tex:403-418`): `roundedGraph`, `contractedRoundedGraph`,
  `roundedCompEquiv`, `roundedGraph_componentLoad_eq`, `finalForest`,
  `finalForest_isFeasibleForest`, `finalForest_edgeCost_le`.

## Formalization Notes

* Section 5.1/5.3 (`TreeCover.tex:120, 405`): tree splitting multiplies edge costs by at most `2`
  rather than `1`, so total edge cost after rounding at `α` is at most `(2 / α) * ∑ c(e) x(e)`
  (which still equals `3` when `α = 2/3`).
-/

public section

namespace Papers.arxiv_2404_10638

open scoped BigOperators

section RoundedGraphsAndLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ)

/-- Threshold-rounded subgraph `G_{x ≥ α}` on `V` (`TreeCover.tex:336-342, 405`). -/
def roundedGraph : SimpleGraph V :=
  SimpleGraph.fromEdgeSet { e ∈ G.edgeSet | α ≤ algoX I G edgeSeq e }

/-- Threshold-rounded subgraph `G'_{x ≥ α}` on `ContractedVert` (`TreeCover.tex:407`). -/
def contractedRoundedGraph : SimpleGraph (ContractedVert I G edgeSeq) :=
  SimpleGraph.fromEdgeSet
    { e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet | α ≤ contractedX I G edgeSeq e' }

/-- Total load of a contracted vertex set and edge set in `G'_x`. -/
@[expose] noncomputable def contractedTreeLoad (S' : Finset (ContractedVert I G edgeSeq))
    (E' : Finset (Sym2 (ContractedVert I G edgeSeq))) : ℝ :=
  (∑ B ∈ S', contractedLoad I G edgeSeq B) + ∑ e' ∈ E', contractedU I G edgeSeq e'

end

section
variable {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ}

theorem roundedGraph_adj_iff (u v : V) :
    (roundedGraph I G edgeSeq α).Adj u v ↔ G.Adj u v ∧ α ≤ algoX I G edgeSeq s(u, v) := by
  rw [roundedGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  exact ⟨fun ⟨⟨h, hx⟩, _⟩ ↦ ⟨h, hx⟩, fun ⟨h, hx⟩ ↦ ⟨⟨h, hx⟩, h.ne⟩⟩

theorem contractedRoundedGraph_adj_iff (B₁ B₂ : ContractedVert I G edgeSeq) :
    (contractedRoundedGraph I G edgeSeq α).Adj B₁ B₂ ↔
      (contractedSupportGraph I G edgeSeq).Adj B₁ B₂ ∧ α ≤ contractedX I G edgeSeq s(B₁, B₂) := by
  rw [contractedRoundedGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    SimpleGraph.mem_edgeSet]
  exact ⟨fun ⟨⟨h, hx⟩, _⟩ ↦ ⟨h, hx⟩, fun ⟨h, hx⟩ ↦ ⟨⟨h, hx⟩, h.ne⟩⟩

theorem roundedGraph_le : roundedGraph I G edgeSeq α ≤ G := fun _ _ h ↦
  ((roundedGraph_adj_iff _ _).mp h).1

theorem contractedRoundedGraph_le :
    contractedRoundedGraph I G edgeSeq α ≤ contractedSupportGraph I G edgeSeq := fun _ _ h ↦
  ((contractedRoundedGraph_adj_iff _ _).mp h).1

theorem contractedRoundedGraph_isAcyclic :
    (contractedRoundedGraph I G edgeSeq α).IsAcyclic :=
  (contractedSupportGraph_isAcyclic I G edgeSeq).anti contractedRoundedGraph_le

theorem roundedGraph_le_supportGraph (hα : 0 < α) :
    roundedGraph I G edgeSeq α ≤ supportGraph G (algoX I G edgeSeq) := fun _ _ h ↦
  let ⟨hadj, hx⟩ := (roundedGraph_adj_iff _ _).mp h
  (supportGraph_adj_iff G _ _ _).mpr ⟨hadj, hα.trans_le hx⟩

theorem roundedGraph_isAcyclic (hα : 0 < α) :
    (roundedGraph I G edgeSeq α).IsAcyclic :=
  (supportGraph_algoX_isAcyclic I G edgeSeq).anti (roundedGraph_le_supportGraph hα)

private lemma tightBlock_induce_le_roundedGraph (hα1 : α ≤ 1)
    (B : ContractedVert I G edgeSeq) :
    (supportGraph G (algoX I G edgeSeq)).induce (B.1 : Set V) ≤
      (roundedGraph I G edgeSeq α).induce (B.1 : Set V) := fun ⟨u, hu⟩ ⟨v, hv⟩ hadj ↦ by
  rw [SimpleGraph.induce_adj] at hadj ⊢
  rw [supportGraph_adj_iff] at hadj
  rw [roundedGraph_adj_iff]
  have ht := isTightEdge_of_mem_tightBlocks B.2 (mem_inducedEdges_mk_iff.mpr ⟨hadj.1, hu, hv⟩)
    hadj.2
  rw [isTightEdge_iff_x_eq_one, ← algoX_def] at ht
  exact ⟨hadj.1, ht ▸ hα1⟩

private lemma roundedGraph_reachable_of_mem_block (hα1 : α ≤ 1)
    {B : ContractedVert I G edgeSeq} {u v : V} (hu : u ∈ B.1) (hv : v ∈ B.1) :
    (roundedGraph I G edgeSeq α).Reachable u v := by
  have hconn := (induced_connected_of_mem_algoFamily I G edgeSeq
    (mem_tightBlocks_mem_algoFamily B.2)).mono (tightBlock_induce_le_roundedGraph hα1 B)
  exact (hconn ⟨u, hu⟩ ⟨v, hv⟩).map
    (@SimpleGraph.Embedding.induce _ (roundedGraph I G edgeSeq α) (B.1 : Set V)).toHom

theorem roundedGraph_reachable_iff_contracted (hα0 : 0 < α) (hα1 : α ≤ 1) (u v : V) :
    (roundedGraph I G edgeSeq α).Reachable u v ↔
      (contractedRoundedGraph I G edgeSeq α).Reachable
        (blockOf I G edgeSeq u) (blockOf I G edgeSeq v) := by
  let R := roundedGraph I G edgeSeq α; let G'_r := contractedRoundedGraph I G edgeSeq α
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hab _ ih =>
      by_cases hbe : blockOf I G edgeSeq a = blockOf I G edgeSeq b
      · exact hbe ▸ ih
      · have hab' := (roundedGraph_adj_iff a b).mp hab
        have hpos : 0 < algoX I G edgeSeq s(a, b) := hα0.trans_le hab'.2
        have hun : s(a, b) ∈ uncontractedActiveEdges I G edgeSeq :=
          mem_uncontractedActiveEdges_mk_iff.mpr ⟨hab'.1, hpos, hbe⟩
        have he'_set : s(blockOf I G edgeSeq a, blockOf I G edgeSeq b) ∈
            (contractedSupportGraph I G edgeSeq).edgeSet := by
          rw [SimpleGraph.mem_edgeSet, contractedSupportGraph_adj_iff]
          exact ⟨hbe, a, mem_blockOf_val I G edgeSeq a, b, mem_blockOf_val I G edgeSeq b,
            hab'.1, hpos⟩
        have hx'_eq : contractedX I G edgeSeq
              s(blockOf I G edgeSeq a, blockOf I G edgeSeq b) =
            algoX I G edgeSeq s(a, b) := by
          rw [contractedX_apply I G edgeSeq he'_set]
          have hinv := congrArg Subtype.val ((uncontractedEdgeEquiv I G edgeSeq).apply_symm_apply
            ⟨s(a, b), hun⟩)
          have hs : ((uncontractedEdgeEquiv I G edgeSeq).symm ⟨s(a, b), hun⟩).1 =
              s(blockOf I G edgeSeq a, blockOf I G edgeSeq b) := by
            rw [uncontractedEdgeEquiv_symm_apply, Sym2.map_mk]
          have hsub : (⟨s(blockOf I G edgeSeq a, blockOf I G edgeSeq b), he'_set⟩ :
              ↥(contractedSupportGraph I G edgeSeq).edgeSet) =
              (uncontractedEdgeEquiv I G edgeSeq).symm ⟨s(a, b), hun⟩ :=
            Subtype.ext hs.symm
          rw [hsub, hinv]
        have hadj' : G'_r.Adj (blockOf I G edgeSeq a) (blockOf I G edgeSeq b) :=
          (contractedRoundedGraph_adj_iff _ _).mpr
            ⟨(SimpleGraph.mem_edgeSet _).mp he'_set, hx'_eq ▸ hab'.2⟩
        exact hadj'.reachable.trans ih
  · suffices h : ∀ {B₁ B₂ : ContractedVert I G edgeSeq}, G'_r.Reachable B₁ B₂ →
        ∀ x ∈ B₁.1, ∀ y ∈ B₂.1, R.Reachable x y from
      fun hr ↦ h hr u (mem_blockOf_val I G edgeSeq u) v (mem_blockOf_val I G edgeSeq v)
    intro B₁ B₂ ⟨p'⟩
    induction p' with
    | nil => intro x hx y hy; exact roundedGraph_reachable_of_mem_block hα1 hx hy
    | @cons A B B₂ hAB _ ih =>
      intro x hx y hy
      obtain ⟨hAB_G', hx'⟩ := (contractedRoundedGraph_adj_iff A B).mp hAB
      have he'_set : s(A, B) ∈ (contractedSupportGraph I G edgeSeq).edgeSet := hAB_G'
      let e := (uncontractedEdgeEquiv I G edgeSeq ⟨s(A, B), he'_set⟩).1
      have he_un := (uncontractedEdgeEquiv I G edgeSeq ⟨s(A, B), he'_set⟩).2
      have hmap := map_blockOf_uncontractedEdgeEquiv I G edgeSeq he'_set
      have hxe : α ≤ algoX I G edgeSeq e := by
        rwa [← contractedX_apply I G edgeSeq he'_set]
      induction he_eq : e using Sym2.inductionOn with
      | _ a b =>
        have he_un' : s(a, b) ∈ uncontractedActiveEdges I G edgeSeq := he_eq ▸ he_un
        have hmap' : Sym2.map (blockOf I G edgeSeq) s(a, b) = s(A, B) := he_eq ▸ hmap
        have hxe' : α ≤ algoX I G edgeSeq s(a, b) := he_eq ▸ hxe
        obtain ⟨hab, _, _⟩ := mem_uncontractedActiveEdges_mk_iff.mp he_un'
        have hRab : R.Adj a b := (roundedGraph_adj_iff a b).mpr ⟨hab, hxe'⟩
        rw [Sym2.map_mk, Sym2.eq_iff] at hmap'
        rcases hmap' with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
        · have ha_mem : a ∈ A.1 := blockOf_eq_iff.mp haA
          have hb_mem : b ∈ B.1 := blockOf_eq_iff.mp hbB
          exact (roundedGraph_reachable_of_mem_block hα1 hx ha_mem).trans
            (hRab.reachable.trans (ih b hb_mem y hy))
        · have hb_mem : b ∈ A.1 := blockOf_eq_iff.mp hbA
          have ha_mem : a ∈ B.1 := blockOf_eq_iff.mp haB
          exact (roundedGraph_reachable_of_mem_block hα1 hx hb_mem).trans
            (hRab.symm.reachable.trans (ih a ha_mem y hy))

section
variable (I G edgeSeq α)

/-- Canonical bijection between connected components of `roundedGraph` and
`contractedRoundedGraph` (`TreeCover.tex:407`). -/
noncomputable def roundedCompEquiv (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (roundedGraph I G edgeSeq α).ConnectedComponent ≃
      (contractedRoundedGraph I G edgeSeq α).ConnectedComponent :=
  Equiv.ofBijective
    (Quot.lift (fun v ↦ (contractedRoundedGraph I G edgeSeq α).connectedComponentMk
        (blockOf I G edgeSeq v))
      fun u v hr ↦ SimpleGraph.ConnectedComponent.eq.mpr
        ((roundedGraph_reachable_iff_contracted hα0 hα1 u v).mp hr))
    ⟨fun C₁ C₂ ↦ SimpleGraph.ConnectedComponent.ind (fun u ↦
        SimpleGraph.ConnectedComponent.ind (fun v heq ↦ SimpleGraph.ConnectedComponent.eq.mpr
          ((roundedGraph_reachable_iff_contracted hα0 hα1 u v).mpr
            (SimpleGraph.ConnectedComponent.eq.mp heq))) C₂) C₁,
     fun C' ↦ SimpleGraph.ConnectedComponent.ind (fun B ↦
        let ⟨v, hv⟩ := blockOf_surjective I G edgeSeq B
        ⟨(roundedGraph I G edgeSeq α).connectedComponentMk v, hv ▸ rfl⟩) C'⟩

end

theorem roundedCompEquiv_mk (hα0 : 0 < α) (hα1 : α ≤ 1) (v : V) :
    roundedCompEquiv I G edgeSeq α hα0 hα1 ((roundedGraph I G edgeSeq α).connectedComponentMk v) =
      (contractedRoundedGraph I G edgeSeq α).connectedComponentMk (blockOf I G edgeSeq v) := by
  unfold roundedCompEquiv; rfl

theorem componentVerts_roundedGraph_eq_biUnion (hα0 : 0 < α) (hα1 : α ≤ 1)
    (C' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) :
    componentVerts (roundedGraph I G edgeSeq α)
        ((roundedCompEquiv I G edgeSeq α hα0 hα1).symm C') =
      (componentVerts (contractedRoundedGraph I G edgeSeq α) C').biUnion Subtype.val := by
  ext v
  simp only [mem_componentVerts_iff, Finset.mem_biUnion]
  constructor
  · intro hv
    have heq := congrArg (roundedCompEquiv I G edgeSeq α hα0 hα1) hv
    rw [Equiv.apply_symm_apply, roundedCompEquiv_mk] at heq
    exact ⟨blockOf I G edgeSeq v, heq, mem_blockOf_val I G edgeSeq v⟩
  · rintro ⟨B, hBC', hvB⟩
    apply (roundedCompEquiv I G edgeSeq α hα0 hα1).injective
    rw [Equiv.apply_symm_apply, roundedCompEquiv_mk, blockOf_eq_iff.mpr hvB, hBC']

theorem roundedGraph_componentLoad_eq (hα0 : 0 < α) (hα1 : α ≤ 1)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj]
    [DecidableRel (contractedRoundedGraph I G edgeSeq α).Adj]
    (C' : (contractedRoundedGraph I G edgeSeq α).ConnectedComponent) :
    componentLoad I (roundedGraph I G edgeSeq α)
        (componentVerts (roundedGraph I G edgeSeq α)
          ((roundedCompEquiv I G edgeSeq α hα0 hα1).symm C')) =
      contractedTreeLoad I G edgeSeq
        (componentVerts (contractedRoundedGraph I G edgeSeq α) C')
        (inducedEdges (contractedRoundedGraph I G edgeSeq α)
          (componentVerts (contractedRoundedGraph I G edgeSeq α) C')) := by
  classical
  let R := roundedGraph I G edgeSeq α; let G'_r := contractedRoundedGraph I G edgeSeq α
  let H := supportGraph G (algoX I G edgeSeq)
  let S' := componentVerts G'_r C'
  let S := componentVerts R ((roundedCompEquiv I G edgeSeq α hα0 hα1).symm C')
  have hSeq : S = S'.biUnion Subtype.val := componentVerts_roundedGraph_eq_biUnion hα0 hα1 C'
  have hdisjS : Set.PairwiseDisjoint (S' : Set (ContractedVert I G edgeSeq)) Subtype.val :=
    fun B₁ _ B₂ _ hne ↦ tightBlocks_disjoint B₁.2 B₂.2 fun h ↦ hne (Subtype.ext h)
  have hpartE : inducedEdges R S = (S'.biUnion fun B ↦ inducedEdges H B.1) ∪
      ((inducedEdges R S) \ (S'.biUnion fun B ↦ inducedEdges H B.1)) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨fun he ↦ if hex : ∃ B ∈ S', e ∈ inducedEdges H B.1 then Or.inl hex
        else Or.inr ⟨he, hex⟩,
      fun h ↦ h.elim (fun ⟨B, hBS, heB⟩ ↦ ?_) And.left⟩
    have hRle : inducedEdges H B.1 ⊆ inducedEdges R B.1 := by
      intro f hf; induction f using Sym2.inductionOn with | _ x y =>
        rw [mem_inducedEdges_mk_iff] at hf ⊢
        have hadj : (R.induce (B.1 : Set V)).Adj ⟨x, hf.2.1⟩ ⟨y, hf.2.2⟩ :=
          tightBlock_induce_le_roundedGraph hα1 B (SimpleGraph.induce_adj.mpr hf.1)
        rw [SimpleGraph.induce_adj] at hadj
        exact ⟨hadj, hf.2⟩
    exact inducedEdges_mono_right R (hSeq ▸ Finset.subset_biUnion_of_mem Subtype.val hBS) (hRle heB)
  have hsum_in : ∑ B ∈ S', ∑ e ∈ inducedEdges H B.1, I.u e =
      (∑ B ∈ S', contractedLoad I G edgeSeq B) - ∑ B ∈ S', ∑ v ∈ B.1, I.b v := by
    have h1 : ∀ B ∈ S', ∑ e ∈ inducedEdges H B.1, I.u e =
        contractedLoad I G edgeSeq B - ∑ v ∈ B.1, I.b v := fun B _ ↦ by
      rw [contractedLoad_eq_supportGraph I G edgeSeq B]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hsdiff : ∀ {u v : V},
      s(u, v) ∈ (inducedEdges R S) \ (S'.biUnion fun B ↦ inducedEdges H B.1) →
      G.Adj u v ∧ 0 < algoX I G edgeSeq s(u, v) ∧ α ≤ algoX I G edgeSeq s(u, v) ∧
        ∃ B₁ ∈ S', ∃ B₂ ∈ S', u ∈ B₁.1 ∧ v ∈ B₂.1 ∧ B₁ ≠ B₂ := by
    intro u v he; rw [Finset.mem_sdiff, Finset.mem_biUnion] at he
    rw [mem_inducedEdges_mk_iff, roundedGraph_adj_iff] at he
    obtain ⟨⟨⟨hadj, hx⟩, huS, hvS⟩, hnotB⟩ := he
    rw [hSeq, Finset.mem_biUnion] at huS hvS
    obtain ⟨B₁, hB₁S, huB₁⟩ := huS; obtain ⟨B₂, hB₂S, hvB₂⟩ := hvS
    have hpos : 0 < algoX I G edgeSeq s(u, v) := hα0.trans_le hx
    exact ⟨hadj, hpos, hx, B₁, hB₁S, B₂, hB₂S, huB₁, hvB₂, fun heq ↦
      hnotB ⟨B₁, hB₁S, (mem_inducedEdges_mk_iff (G := H)).mpr
        ⟨(supportGraph_adj_iff G _ u v).mpr ⟨hadj, hpos⟩, huB₁, heq ▸ hvB₂⟩⟩⟩
  have hsum_un : ∑ e ∈ (inducedEdges R S) \ (S'.biUnion fun B ↦ inducedEdges H B.1), I.u e =
      ∑ e' ∈ inducedEdges G'_r S', contractedU I G edgeSeq e' := by
    refine (Finset.sum_bij'
      (fun e' he' ↦ (uncontractedEdgeEquiv I G edgeSeq
        ⟨e', SimpleGraph.edgeSet_mono contractedRoundedGraph_le
          (SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1)⟩).1)
      (fun e _ ↦ Sym2.map (blockOf I G edgeSeq) e) ?_ ?_ ?_ ?_ ?_).symm
    · intro e' he'
      have he'E : e' ∈ G'_r.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1
      have he'G' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet :=
        SimpleGraph.edgeSet_mono contractedRoundedGraph_le he'E
      have hmap := map_blockOf_uncontractedEdgeEquiv I G edgeSeq he'G'
      have hce := mem_uncontractedActiveEdges_iff.mp
        (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'G'⟩).2
      have hxa : α ≤ algoX I G edgeSeq (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'G'⟩).1 := by
        rw [← contractedX_apply I G edgeSeq he'G']
        induction e' using Sym2.inductionOn with | _ B₁ B₂ =>
          exact ((contractedRoundedGraph_adj_iff B₁ B₂).mp he'E).2
      refine Finset.mem_sdiff.mpr ⟨mem_inducedEdges_iff.mpr ⟨?_, fun v hv ↦ ?_⟩, fun hbi ↦ ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        induction he_eq : (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'G'⟩).1 using Sym2.inductionOn
          with | _ u v =>
            rw [SimpleGraph.mem_edgeSet, roundedGraph_adj_iff]
            have hu_adj : G.Adj u v := by
              have hm := SimpleGraph.mem_edgeFinset.mp hce.1
              rwa [he_eq, SimpleGraph.mem_edgeSet] at hm
            exact ⟨hu_adj, he_eq ▸ hxa⟩
      · rw [hSeq, Finset.mem_biUnion]
        exact ⟨blockOf I G edgeSeq v, (mem_inducedEdges_iff.mp he').2 _
          (by rw [← hmap, Sym2.mem_map]; exact ⟨v, hv, rfl⟩), mem_blockOf_val I G edgeSeq v⟩
      · obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hbi
        exact hce.2.2 B.1 B.2 (inducedEdges_mono_left (supportGraph_le G _) B.1 hB)
    · intro e he; induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hadj, hpos, hx, B₁, hB₁S, B₂, hB₂S, huB₁, hvB₂, hne⟩ := hsdiff he
        have he'_set : s(B₁, B₂) ∈ (contractedSupportGraph I G edgeSeq).edgeSet := by
          rw [SimpleGraph.mem_edgeSet, contractedSupportGraph_adj_iff]
          exact ⟨hne, u, huB₁, v, hvB₂, hadj, hpos⟩
        have hun : s(u, v) ∈ uncontractedActiveEdges I G edgeSeq :=
          mem_uncontractedActiveEdges_mk_iff.mpr
            ⟨hadj, hpos, by rw [blockOf_eq_iff.mpr huB₁, blockOf_eq_iff.mpr hvB₂]; exact hne⟩
        have hsymm : ((uncontractedEdgeEquiv I G edgeSeq).symm ⟨s(u, v), hun⟩).1 = s(B₁, B₂) := by
          rw [uncontractedEdgeEquiv_symm_apply, Sym2.map_mk, blockOf_eq_iff.mpr huB₁,
            blockOf_eq_iff.mpr hvB₂]
        have hx' : contractedX I G edgeSeq s(B₁, B₂) = algoX I G edgeSeq s(u, v) := by
          rw [contractedX_apply I G edgeSeq he'_set]
          have hsub : (⟨s(B₁, B₂), he'_set⟩ :
              ↥(contractedSupportGraph I G edgeSeq).edgeSet) =
              (uncontractedEdgeEquiv I G edgeSeq).symm ⟨s(u, v), hun⟩ := Subtype.ext hsymm.symm
          rw [hsub, congrArg Subtype.val ((uncontractedEdgeEquiv I G edgeSeq).apply_symm_apply _)]
        rw [Sym2.map_mk, blockOf_eq_iff.mpr huB₁, blockOf_eq_iff.mpr hvB₂,
          mem_inducedEdges_mk_iff, contractedRoundedGraph_adj_iff]
        exact ⟨⟨(SimpleGraph.mem_edgeSet _).mp he'_set, hx' ▸ hx⟩, hB₁S, hB₂S⟩
    · intro e' he'
      exact map_blockOf_uncontractedEdgeEquiv I G edgeSeq
        (SimpleGraph.edgeSet_mono contractedRoundedGraph_le
          (SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1))
    · intro e he
      have he_un : e ∈ uncontractedActiveEdges I G edgeSeq := by
        induction e using Sym2.inductionOn with
        | _ u v =>
          obtain ⟨hadj, hpos, _, B₁, _, B₂, _, huB₁, hvB₂, hne⟩ := hsdiff he
          exact mem_uncontractedActiveEdges_mk_iff.mpr
            ⟨hadj, hpos, by rw [blockOf_eq_iff.mpr huB₁, blockOf_eq_iff.mpr hvB₂]; exact hne⟩
      have hsub : ((uncontractedEdgeEquiv I G edgeSeq).symm ⟨e, he_un⟩).1 =
          Sym2.map (blockOf I G edgeSeq) e := by rw [uncontractedEdgeEquiv_symm_apply]
      have hsub2 : ∀ p : ↥(contractedSupportGraph I G edgeSeq).edgeSet,
          p.1 = Sym2.map (blockOf I G edgeSeq) e →
          (uncontractedEdgeEquiv I G edgeSeq p).1 = e := fun p hp ↦ by
        have : p = (uncontractedEdgeEquiv I G edgeSeq).symm ⟨e, he_un⟩ :=
          Subtype.ext (hp.trans hsub.symm)
        rw [this, Equiv.apply_symm_apply]
      exact hsub2 _ rfl
    · intro e' he'
      exact contractedU_apply I G edgeSeq
        (SimpleGraph.edgeSet_mono contractedRoundedGraph_le
          (SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1))
  have hSeq' : componentVerts R ((roundedCompEquiv I G edgeSeq α hα0 hα1).symm C') =
      S'.biUnion Subtype.val := hSeq
  rw [componentLoad_def, hpartE, Finset.sum_union disjoint_sdiff_self_right,
    Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
      disjoint_inducedEdges_of_disjoint H (hdisjS hB₁ hB₂ hne),
    hsum_in, hsum_un, hSeq', Finset.sum_biUnion hdisjS, contractedTreeLoad]
  ring

theorem roundedGraph_edgeCost_le (hα : 0 < α)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj] :
    ∑ e ∈ (roundedGraph I G edgeSeq α).edgeFinset, I.c e ≤
      (1 / α) * ∑ e ∈ G.edgeFinset, I.c e * algoX I G edgeSeq e := by
  have hsub : (roundedGraph I G edgeSeq α).edgeFinset ⊆ G.edgeFinset :=
    SimpleGraph.edgeFinset_subset_edgeFinset.mpr roundedGraph_le
  have hsum1 : ∑ e ∈ (roundedGraph I G edgeSeq α).edgeFinset, I.c e ≤
      ∑ e ∈ (roundedGraph I G edgeSeq α).edgeFinset, (1 / α) * (I.c e * algoX I G edgeSeq e) := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.inductionOn with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, roundedGraph_adj_iff] at he
      have hc := I.c_nonneg s(u, v)
      calc I.c s(u, v) = (1 / α) * (I.c s(u, v) * α) := by field_simp [hα.ne']
        _ ≤ (1 / α) * (I.c s(u, v) * algoX I G edgeSeq s(u, v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.2 hc)
              (div_nonneg zero_le_one hα.le)
  have hsum2 :
      ∑ e ∈ (roundedGraph I G edgeSeq α).edgeFinset, (1 / α) * (I.c e * algoX I G edgeSeq e) ≤
        ∑ e ∈ G.edgeFinset, (1 / α) * (I.c e * algoX I G edgeSeq e) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
      mul_nonneg (div_nonneg zero_le_one hα.le)
        (mul_nonneg (I.c_nonneg e) (algoX_nonneg I G edgeSeq e))
  rw [Finset.mul_sum]; exact hsum1.trans hsum2

end

end RoundedGraphsAndLifting

section SplitRoundedForest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finset of all connected components of a graph on a finite vertex type. -/
noncomputable def compFinset {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Finset H.ConnectedComponent := by
  classical
  exact Finset.univ.image H.connectedComponentMk

theorem mem_compFinset {W : Type*} [Fintype W] {H : SimpleGraph W} (C : H.ConnectedComponent) :
    C ∈ compFinset H := by
  classical
  exact C.ind fun v ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v)

/-- Split a connected component `C` of `roundedGraph` when `load > 1`, or keep it intact. -/
noncomputable def compSplitGraph (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ) (hα : 0 < α)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj]
    (C : (roundedGraph I G edgeSeq α).ConnectedComponent) :
    SimpleGraph ↥(componentVerts (roundedGraph I G edgeSeq α) C : Set V) :=
  @ite _ (1 < componentLoad I (roundedGraph I G edgeSeq α)
      (componentVerts (roundedGraph I G edgeSeq α) C))
    (Classical.propDecidable _)
    (splitSubtree I (roundedGraph I G edgeSeq α)
      (componentVerts (roundedGraph I G edgeSeq α) C)
      (isTree_induce_componentVerts (roundedGraph I G edgeSeq α) (roundedGraph_isAcyclic hα) C))
    ((roundedGraph I G edgeSeq α).induce
      (componentVerts (roundedGraph I G edgeSeq α) C : Set V))

theorem compSplitGraph_spec {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ} (hα : 0 < α)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj]
    (C : (roundedGraph I G edgeSeq α).ConnectedComponent) :
    let R := roundedGraph I G edgeSeq α
    let S := componentVerts R C
    let F_C := compSplitGraph I G edgeSeq α hα C
    IsFeasibleForest (restrictInstance I (S : Set V)) F_C ∧
      (1 < componentLoad I R S →
        (Nat.card F_C.ConnectedComponent : ℝ) < 2 * componentLoad I R S) ∧
      (componentLoad I R S ≤ 1 → Nat.card F_C.ConnectedComponent = 1) ∧
      (∀ [DecidableRel F_C.Adj],
        ∑ e ∈ F_C.edgeFinset, I.c (Sym2.map Subtype.val e) ≤
          2 * ∑ e ∈ inducedEdges R S, I.c e) := by
  classical
  let R := roundedGraph I G edgeSeq α; let S := componentVerts R C
  let F_C := compSplitGraph I G edgeSeq α hα C
  have hT : (R.induce (S : Set V)).IsTree :=
    isTree_induce_componentVerts R (roundedGraph_isAcyclic hα) C
  by_cases hgt : 1 < componentLoad I R S
  · have hFC : F_C = splitSubtree I R S hT := by
      dsimp [F_C, compSplitGraph]; split_ifs with h
      · rfl
      · exact absurd hgt h
    have hsp := splitSubtree_spec I R S hT
    have hload : treeLoad I S (inducedEdges R S) = componentLoad I R S := by
      rw [treeLoad_def, componentLoad_def]
    rw [hload] at hsp
    have hfeas : IsFeasibleForest (restrictInstance I (S : Set V)) F_C := hFC.symm ▸ hsp.1
    have hcard_lt : (Nat.card F_C.ConnectedComponent : ℝ) < 2 * componentLoad I R S := by
      rw [hFC]; exact hsp.2.1 hgt
    have hcost : ∀ [DecidableRel F_C.Adj],
        ∑ e ∈ F_C.edgeFinset, I.c (Sym2.map Subtype.val e) ≤
          2 * ∑ e ∈ inducedEdges R S, I.c e := by
      intro _
      have heq : F_C.edgeFinset = (splitSubtree I R S hT).edgeFinset := by
        ext e; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, hFC]
      rw [heq]; exact hsp.2.2.2
    exact ⟨hfeas, fun _ ↦ hcard_lt, fun hle ↦ absurd hgt (not_lt.mpr hle), hcost⟩
  · have hle : componentLoad I R S ≤ 1 := not_lt.mp hgt
    have hFC : F_C = R.induce (S : Set V) := by
      dsimp [F_C, compSplitGraph]; split_ifs with h
      · exact absurd h hgt
      · rfl
    have hcard1 : Nat.card F_C.ConnectedComponent = 1 := by
      obtain ⟨v⟩ := hT.nonempty
      rw [hFC]
      exact Nat.card_eq_one_iff_exists.mpr ⟨(R.induce (S : Set V)).connectedComponentMk v,
        fun D ↦ D.ind fun w ↦ SimpleGraph.ConnectedComponent.eq.mpr (hT.connected w v)⟩
    have hfeas₀ : IsFeasibleForest (restrictInstance I (S : Set V)) (R.induce (S : Set V)) := by
      rw [isFeasibleForest_iff]
      refine ⟨hT.isAcyclic, fun D ↦ ?_⟩
      have huniv : componentVerts (R.induce (S : Set V)) D = Finset.univ := by
        ext ⟨x, hx⟩; simp only [mem_componentVerts_iff, Finset.mem_univ, iff_true]
        refine D.ind (fun ⟨y, hy⟩ ↦ SimpleGraph.ConnectedComponent.eq.mpr
          (hT.connected ⟨x, hx⟩ ⟨y, hy⟩))
      rw [componentLoad_def, huniv, inducedEdges_univ]
      have hbv : ∑ v : ↥(S : Set V), (restrictInstance I (S : Set V)).b v = ∑ v ∈ S, I.b v := by
        change ∑ v : ↥(S : Set V), I.b v.1 = _; exact Finset.sum_coe_sort S I.b
      have hue : ∑ e ∈ (R.induce (S : Set V)).edgeFinset,
            (restrictInstance I (S : Set V)).u e = ∑ e ∈ inducedEdges R S, I.u e := by
        have himg : (R.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) =
            inducedEdges R S := by
          ext e; induction e using Sym2.inductionOn with | _ x y =>
            simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, mem_inducedEdges_mk_iff]
            refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun ⟨hxy, hx, hy⟩ ↦ ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩⟩
            induction e' using Sym2.inductionOn with | _ a b =>
              rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                [exact ⟨he', a.2, b.2⟩; exact ⟨he'.symm, b.2, a.2⟩]
        rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h]
        rfl
      rw [hbv, hue, ← componentLoad_def]; exact hle
    have hfeas : IsFeasibleForest (restrictInstance I (S : Set V)) F_C := hFC.symm ▸ hfeas₀
    have hcost : ∀ [DecidableRel F_C.Adj],
        ∑ e ∈ F_C.edgeFinset, I.c (Sym2.map Subtype.val e) ≤
          2 * ∑ e ∈ inducedEdges R S, I.c e := by
      intro _
      have himg : F_C.edgeFinset.image (Sym2.map Subtype.val) = inducedEdges R S := by
        ext e; induction e using Sym2.inductionOn with | _ x y =>
          simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, mem_inducedEdges_mk_iff]
          refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun ⟨hxy, hx, hy⟩ ↦ ?_⟩
          · induction e' using Sym2.inductionOn with | _ a b =>
              rw [SimpleGraph.mem_edgeSet, hFC, SimpleGraph.induce_adj] at he'
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                [exact ⟨he', a.2, b.2⟩; exact ⟨he'.symm, b.2, a.2⟩]
          · refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeSet, hFC, SimpleGraph.induce_adj]; exact hxy
      rw [← Finset.sum_image (f := I.c) fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h,
        himg]
      have hnn : 0 ≤ ∑ e ∈ inducedEdges R S, I.c e := Finset.sum_nonneg fun _ _ ↦ I.c_nonneg _
      linarith
    exact ⟨hfeas, fun h ↦ absurd h hgt, fun _ ↦ hcard1, hcost⟩

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (α : ℝ) (hα : 0 < α)
  [DecidableRel (roundedGraph I G edgeSeq α).Adj]

/-- Final integral forest obtained by splitting large (`load > 1`) components of `roundedGraph`
(`TreeCover.tex:336-342, 405-418`). -/
noncomputable def finalForest : SimpleGraph V := by
  classical
  let R := roundedGraph I G edgeSeq α
  exact SimpleGraph.fromEdgeSet ((compFinset R).biUnion (fun C : R.ConnectedComponent ↦
    (compSplitGraph I G edgeSeq α hα C).edgeFinset.image (Sym2.map Subtype.val)) : Set (Sym2 V))

end

theorem finalForest_spec {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ} (hα : 0 < α)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj] :
    let R := roundedGraph I G edgeSeq α
    let F := finalForest I G edgeSeq α hα
    IsFeasibleForest I F ∧
      (∀ C : R.ConnectedComponent, ∀ [DecidableRel (compSplitGraph I G edgeSeq α hα C).Adj],
        F.induce (componentVerts R C : Set V) = compSplitGraph I G edgeSeq α hα C) ∧
      Nat.card F.ConnectedComponent =
        ∑ C ∈ compFinset R, Nat.card (compSplitGraph I G edgeSeq α hα C).ConnectedComponent ∧
      (∀ [DecidableRel F.Adj], ∑ e ∈ F.edgeFinset, I.c e ≤ 2 * ∑ e ∈ R.edgeFinset, I.c e) := by
  classical
  let R := roundedGraph I G edgeSeq α; let F := finalForest I G edgeSeq α hα
  let E_comp (C : R.ConnectedComponent) : Finset (Sym2 V) :=
    (compSplitGraph I G edgeSeq α hα C).edgeFinset.image (Sym2.map Subtype.val)
  let E_all : Finset (Sym2 V) := (compFinset R).biUnion E_comp
  have hF_eq : F = SimpleGraph.fromEdgeSet (E_all : Set (Sym2 V)) := by
    unfold F finalForest; rfl
  have hE_prop : ∀ C (e : Sym2 V), e ∈ E_comp C → ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ componentVerts R C := by
    intro C e he; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.inductionOn with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
      refine ⟨fun hd ↦ he'.ne (Subtype.ext (Sym2.mk_isDiag_iff.mp hd)), fun x hx ↦ ?_⟩
      rw [Sym2.map_mk, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact a.2; exact b.2]
  have hE_disj : Set.PairwiseDisjoint (compFinset R : Set R.ConnectedComponent) E_comp := by
    intro C₁ _ C₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
    induction e using Sym2.inductionOn with | _ x _ =>
      have hx₁ := (hE_prop C₁ _ he₁).2 x (by simp)
      have hx₂ := (hE_prop C₂ _ he₂).2 x (by simp)
      rw [mem_componentVerts_iff] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hadj_stay : ∀ {C : R.ConnectedComponent} {a b : V},
      F.Adj a b → a ∈ componentVerts R C → b ∈ componentVerts R C ∧ s(a, b) ∈ E_comp C := by
    intro C a b hab ha; rw [hF_eq, SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨C', _, heC'⟩ := Finset.mem_biUnion.mp hab.1
    have hCa : C' = C := by
      rw [mem_componentVerts_iff] at ha
      have ha' := (hE_prop C' _ heC').2 a (by simp)
      rw [mem_componentVerts_iff] at ha'; exact ha'.symm.trans ha
    rw [hCa] at heC'
    exact ⟨(hE_prop C _ heC').2 b (by simp), heC'⟩
  have hwalk_stay : ∀ {C : R.ConnectedComponent} {a b : V} (q : F.Walk a b),
      a ∈ componentVerts R C → ∀ z ∈ q.support, z ∈ componentVerts R C := by
    intro C a b q ha; induction q with
    | nil =>
      intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    | @cons a b c hab _ ih =>
      intro z hz; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz; exacts [ha, ih (hadj_stay hab ha).1 z hz]
  have hInd : ∀ C : R.ConnectedComponent,
      F.induce (componentVerts R C : Set V) = compSplitGraph I G edgeSeq α hα C := by
    intro C; ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [SimpleGraph.induce_adj, hF_eq, SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨he, hne⟩; obtain ⟨C', _, heC'⟩ := Finset.mem_biUnion.mp he
      have hCa : C' = C := by
        have ha' := (hE_prop C' _ heC').2 a (by simp)
        rw [Finset.mem_coe, mem_componentVerts_iff] at ha
        rw [mem_componentVerts_iff] at ha'
        exact ha'.symm.trans ha
      rw [hCa] at heC'; obtain ⟨e', he', heq⟩ := Finset.mem_image.mp heC'
      induction e' using Sym2.inductionOn with | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hax : (⟨a, ha⟩ : ↥(componentVerts R C : Set V)) = x := Subtype.ext hx.symm
          have hby : (⟨b, hb⟩ : ↥(componentVerts R C : Set V)) = y := Subtype.ext hy.symm
          exact hax ▸ hby ▸ he'
        · have hay : (⟨b, hb⟩ : ↥(componentVerts R C : Set V)) = x := Subtype.ext hx.symm
          have hbx : (⟨a, ha⟩ : ↥(componentVerts R C : Set V)) = y := Subtype.ext hy.symm
          exact hay ▸ hbx ▸ he'.symm
    · intro hab
      refine ⟨Finset.mem_biUnion.mpr ⟨C, mem_compFinset C, Finset.mem_image.mpr
        ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩⟩,
        fun heq ↦ hab.ne (Subtype.ext heq)⟩
  have hAcyc : F.IsAcyclic := by
    intro v c hc; let C := R.connectedComponentMk v
    have hvC : v ∈ componentVerts R C := mem_componentVerts_iff.mpr rfl
    let c₀ := c.induce (componentVerts R C : Set V) (hwalk_stay c hvC)
    have hsp := compSplitGraph_spec hα C
    have hc₀_len : 3 ≤ c₀.length := by
      have : ∀ {a b : V} (q : F.Walk a b) (hq : ∀ z ∈ q.support, z ∈ componentVerts R C),
          (q.induce _ hq).length = q.length := fun q hq ↦ by
        induction q with | nil => rfl | cons _ _ ih => simp [ih]
      rw [this c (hwalk_stay c hvC)]; exact hc.three_le_length
    have hc₀_ne : c₀ ≠ .nil := fun h ↦ by simp [h] at hc₀_len
    have hc₀_edges : c₀.edges.Nodup := by
      have he : ∀ {a b : V} (q : F.Walk a b) (hq : ∀ z ∈ q.support, z ∈ componentVerts R C),
          (q.induce _ hq).edges.map (Sym2.map Subtype.val) = q.edges := fun q hq ↦ by
        induction q with | nil => rfl | cons _ _ ih => simp [ih]
      exact List.Nodup.of_map _ ((he c (hwalk_stay c hvC)) ▸ hc.edges_nodup)
    have hc₀_supp : c₀.support.tail.Nodup := by
      have hs : c₀.support.map Subtype.val = c.support := by
        have : ∀ {a b : V} (q : F.Walk a b) (hq : ∀ z ∈ q.support, z ∈ componentVerts R C),
            (q.induce _ hq).support.map Subtype.val = q.support := fun q hq ↦ by
          induction q with | nil => rfl | cons _ _ ih => simp [ih]
        exact this c (hwalk_stay c hvC)
      have h2 : c₀.support.tail.map Subtype.val = c.support.tail := by rw [List.map_tail, hs]
      exact List.Nodup.of_map _ (h2 ▸ hc.support_nodup)
    have hAcyc_C : (F.induce (componentVerts R C : Set V)).IsAcyclic := by
      rw [hInd C]; exact hsp.1.1
    exact hAcyc_C c₀ { edges_nodup := hc₀_edges, ne_nil := hc₀_ne, support_nodup := hc₀_supp }
  have hReach_iff : ∀ u v : V, F.Reachable u v ↔
      ∃ hC : R.connectedComponentMk u = R.connectedComponentMk v,
        (compSplitGraph I G edgeSeq α hα (R.connectedComponentMk u)).Reachable
          ⟨u, mem_componentVerts_iff.mpr rfl⟩
          ⟨v, mem_componentVerts_iff.mpr hC.symm⟩ := by
    intro u v; let C := R.connectedComponentMk u
    constructor
    · rintro ⟨q⟩
      have hvC : v ∈ componentVerts R C :=
        hwalk_stay q (mem_componentVerts_iff.mpr rfl) v (SimpleGraph.Walk.end_mem_support q)
      have hC : R.connectedComponentMk u = R.connectedComponentMk v :=
        (mem_componentVerts_iff.mp hvC).symm
      refine ⟨hC, ?_⟩; rw [← hInd C]
      exact ⟨q.induce (componentVerts R C : Set V) (hwalk_stay q (mem_componentVerts_iff.mpr rfl))⟩
    · rintro ⟨hC, ⟨q⟩⟩; rw [← hInd C] at q
      exact ⟨q.map (@SimpleGraph.Embedding.induce _ F (componentVerts R C : Set V)).toHom⟩
  let toSig : F.ConnectedComponent → Σ C : R.ConnectedComponent,
      (compSplitGraph I G edgeSeq α hα C).ConnectedComponent :=
    Quot.lift (fun v ↦ ⟨R.connectedComponentMk v,
        (compSplitGraph I G edgeSeq α hα (R.connectedComponentMk v)).connectedComponentMk
          ⟨v, mem_componentVerts_iff.mpr rfl⟩⟩)
      fun u v hr ↦ by
        obtain ⟨hC, hqr⟩ := (hReach_iff u v).mp hr
        have h1 : ∀ {C₁ C₂ : R.ConnectedComponent} (h : C₁ = C₂)
            (x : ↥(componentVerts R C₁ : Set V)) (y : ↥(componentVerts R C₂ : Set V)),
              (compSplitGraph I G edgeSeq α hα C₁).Reachable x ⟨y.1, h ▸ y.2⟩ →
              (⟨C₁, (compSplitGraph I G edgeSeq α hα C₁).connectedComponentMk x⟩ :
                Σ C : R.ConnectedComponent,
                  (compSplitGraph I G edgeSeq α hα C).ConnectedComponent) =
              ⟨C₂, (compSplitGraph I G edgeSeq α hα C₂).connectedComponentMk y⟩ := by
          rintro C₁ _ rfl x y hxy; congr 1
          exact SimpleGraph.ConnectedComponent.eq.mpr hxy
        exact h1 hC _ _ hqr
  have hbij : Function.Bijective toSig := by
    refine ⟨fun D₁ D₂ heq ↦ ?_, fun ⟨C, D₀⟩ ↦ ?_⟩
    · revert heq
      refine D₁.ind fun u ↦ D₂.ind fun v heq ↦ ?_
      have hC : R.connectedComponentMk u = R.connectedComponentMk v :=
        congrArg Sigma.fst heq
      have hqr : (compSplitGraph I G edgeSeq α hα (R.connectedComponentMk u)).Reachable
          ⟨u, mem_componentVerts_iff.mpr rfl⟩ ⟨v, mem_componentVerts_iff.mpr hC.symm⟩ := by
        have h2 : ∀ {C₁ C₂ : R.ConnectedComponent} (h : C₁ = C₂)
            (D₁ : (compSplitGraph I G edgeSeq α hα C₁).ConnectedComponent)
            (D₂ : (compSplitGraph I G edgeSeq α hα C₂).ConnectedComponent),
            (⟨C₁, D₁⟩ : Σ C : R.ConnectedComponent,
              (compSplitGraph I G edgeSeq α hα C).ConnectedComponent) = ⟨C₂, D₂⟩ →
            D₁ = h ▸ D₂ := by rintro C₁ _ rfl D₁ D₂ h; exact eq_of_heq (Sigma.ext_iff.mp h).2
        have hd := h2 hC _ _ heq
        have h3 : ∀ {C₁ C₂ : R.ConnectedComponent} (h : C₁ = C₂)
            (x : ↥(componentVerts R C₁ : Set V)) (y : ↥(componentVerts R C₂ : Set V)),
            (compSplitGraph I G edgeSeq α hα C₁).connectedComponentMk x =
              h ▸ (compSplitGraph I G edgeSeq α hα C₂).connectedComponentMk y →
            (compSplitGraph I G edgeSeq α hα C₁).Reachable x ⟨y.1, h ▸ y.2⟩ := by
          rintro C₁ _ rfl x y he; exact SimpleGraph.ConnectedComponent.eq.mp he
        exact h3 hC _ _ hd
      exact SimpleGraph.ConnectedComponent.eq.mpr ((hReach_iff u v).mpr ⟨hC, hqr⟩)
    · refine D₀.ind fun ⟨v, hv⟩ ↦ ⟨F.connectedComponentMk v, ?_⟩
      have hvC : R.connectedComponentMk v = C := mem_componentVerts_iff.mp hv
      have h1 : ∀ {C₁ C₂ : R.ConnectedComponent} (h : C₁ = C₂) (x : ↥(componentVerts R C₁ : Set V))
          (y : ↥(componentVerts R C₂ : Set V)), x.1 = y.1 →
          (⟨C₁, (compSplitGraph I G edgeSeq α hα C₁).connectedComponentMk x⟩ :
            Σ C : R.ConnectedComponent,
              (compSplitGraph I G edgeSeq α hα C).ConnectedComponent) =
          ⟨C₂, (compSplitGraph I G edgeSeq α hα C₂).connectedComponentMk y⟩ := by
        rintro C₁ _ rfl x y hxy; congr 2; exact Subtype.ext hxy
      exact h1 hvC _ _ rfl
  have hfeas : IsFeasibleForest I F := by
    rw [isFeasibleForest_iff]; refine ⟨hAcyc, fun D ↦ ?_⟩
    refine SimpleGraph.ConnectedComponent.ind (fun v ↦ ?_) D
    let C := R.connectedComponentMk v
    let F_C := compSplitGraph I G edgeSeq α hα C
    let D₀ : F_C.ConnectedComponent := F_C.connectedComponentMk ⟨v, mem_componentVerts_iff.mpr rfl⟩
    have htrans : ∀ {C₁ C₂ : R.ConnectedComponent} (h : C₁ = C₂)
        (x : ↥(componentVerts R C₁ : Set V)) (y : ↥(componentVerts R C₂ : Set V)),
        x.1 = y.1 → ∀ (z₁ : ↥(componentVerts R C₁ : Set V)) (z₂ : ↥(componentVerts R C₂ : Set V)),
        z₁.1 = z₂.1 → (compSplitGraph I G edgeSeq α hα C₂).Reachable y z₂ →
        (compSplitGraph I G edgeSeq α hα C₁).Reachable x z₁ := by
      rintro C₁ _ rfl x y hxy z₁ z₂ hz hreach
      rw [Subtype.ext hxy, Subtype.ext hz]; exact hreach
    have hV_eq : componentVerts F (F.connectedComponentMk v) =
        (componentVerts F_C D₀).image Subtype.val := by
      ext u; simp only [mem_componentVerts_iff, Finset.mem_image]
      constructor
      · intro hu
        obtain ⟨hC, hr⟩ := (hReach_iff u v).mp (SimpleGraph.ConnectedComponent.eq.mp hu)
        have huC : u ∈ componentVerts R C := mem_componentVerts_iff.mpr hC
        exact ⟨⟨u, huC⟩, SimpleGraph.ConnectedComponent.eq.mpr
          (htrans hC.symm _ _ rfl _ _ rfl hr), rfl⟩
      · rintro ⟨⟨u', hu'C⟩, hr', rfl⟩
        have hC : R.connectedComponentMk u' = C := mem_componentVerts_iff.mp hu'C
        exact SimpleGraph.ConnectedComponent.eq.mpr ((hReach_iff u' v).mpr
          ⟨hC, htrans hC _ _ rfl _ _ rfl (SimpleGraph.ConnectedComponent.eq.mp hr')⟩)
    have hE_eq : inducedEdges F (componentVerts F (F.connectedComponentMk v)) =
        (inducedEdges F_C (componentVerts F_C D₀)).image (Sym2.map Subtype.val) := by
      ext e; induction e using Sym2.inductionOn with | _ x y =>
        simp only [mem_inducedEdges_mk_iff, Finset.mem_image]
        constructor
        · rintro ⟨hxy, hx, hy⟩
          have hx' := hx; have hy' := hy
          rw [hV_eq, Finset.mem_image] at hx' hy'
          obtain ⟨⟨x', hx'C⟩, hx'D, rfl⟩ := hx'
          obtain ⟨⟨y', hy'C⟩, hy'D, rfl⟩ := hy'
          refine ⟨s(⟨x', hx'C⟩, ⟨y', hy'C⟩), mem_inducedEdges_mk_iff.mpr ⟨?_, hx'D, hy'D⟩, rfl⟩
          rw [show F_C = F.induce (componentVerts R C : Set V) from (hInd C).symm,
            SimpleGraph.induce_adj]
          exact hxy
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.inductionOn with | _ a b =>
            rw [mem_inducedEdges_mk_iff] at he'
            have hadj : F.Adj a.1 b.1 := by
              change (F.induce (componentVerts R C : Set V)).Adj a b
              rw [hInd C]; exact he'.1
            have haD : a.1 ∈ componentVerts F (F.connectedComponentMk v) :=
              hV_eq ▸ Finset.mem_image.mpr ⟨a, he'.2.1, rfl⟩
            have hbD : b.1 ∈ componentVerts F (F.connectedComponentMk v) :=
              hV_eq ▸ Finset.mem_image.mpr ⟨b, he'.2.2, rfl⟩
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, haD, hbD⟩
            · exact ⟨hadj.symm, hbD, haD⟩
    have hsp := ((isFeasibleForest_iff (restrictInstance I (componentVerts R C : Set V)) F_C).mp
      (compSplitGraph_spec hα C).1).2 D₀
    rw [componentLoad_def, hE_eq, hV_eq,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)]
    rw [componentLoad_def] at hsp
    exact hsp
  have hCard : Nat.card F.ConnectedComponent =
      ∑ C ∈ compFinset R, Nat.card (compSplitGraph I G edgeSeq α hα C).ConnectedComponent := by
    let instR : Fintype R.ConnectedComponent := Fintype.ofFinite _
    let instS : ∀ C : R.ConnectedComponent,
        Fintype (compSplitGraph I G edgeSeq α hα C).ConnectedComponent := fun _ ↦ Fintype.ofFinite _
    have hcf_univ : compFinset R = @Finset.univ _ instR :=
      Finset.eq_univ_iff_forall.mpr mem_compFinset
    rw [Nat.card_congr (Equiv.ofBijective toSig hbij),
      @Nat.card_eq_fintype_card _ (@Sigma.instFintype _ _ instS instR),
      @Fintype.card_sigma _ _ instR instS, hcf_univ]
    exact Finset.sum_congr rfl fun C _ ↦ (@Nat.card_eq_fintype_card _ (instS C)).symm
  have hCost : ∀ [DecidableRel F.Adj],
      ∑ e ∈ F.edgeFinset, I.c e ≤ 2 * ∑ e ∈ R.edgeFinset, I.c e := by
    intro _
    have hFE_eq : F.edgeFinset = E_all := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, hF_eq, SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, ?_⟩⟩
      obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
      exact (hE_prop C e heC).1
    have hsum_F : ∑ e ∈ F.edgeFinset, I.c e =
        ∑ C ∈ compFinset R, ∑ e ∈ (compSplitGraph I G edgeSeq α hα C).edgeFinset,
          I.c (Sym2.map Subtype.val e) := by
      rw [hFE_eq, Finset.sum_biUnion hE_disj]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      exact Finset.sum_image fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h
    have hRE_part : R.edgeFinset =
        (compFinset R).biUnion fun C : R.ConnectedComponent ↦
          inducedEdges R (componentVerts R C) := by
      ext e; simp only [Finset.mem_biUnion]
      rw [← inducedEdges_univ R]
      induction e using Sym2.inductionOn with | _ u v =>
        simp only [mem_inducedEdges_mk_iff, Finset.mem_univ, and_true, mem_componentVerts_iff]
        exact ⟨fun huv ↦ ⟨R.connectedComponentMk u, mem_compFinset _, huv, rfl,
          (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).symm⟩,
          fun ⟨_, _, huv, _⟩ ↦ huv⟩
    have hRE_disj : Set.PairwiseDisjoint (compFinset R : Set R.ConnectedComponent)
        fun C ↦ inducedEdges R (componentVerts R C) := by
      intro C₁ _ C₂ _ hne
      rw [Function.onFun]
      refine disjoint_inducedEdges_of_disjoint R ?_
      rw [Finset.disjoint_left]; intro v hv₁ hv₂
      rw [mem_componentVerts_iff] at hv₁ hv₂; exact hne (hv₁.symm.trans hv₂)
    have hsum_R : ∑ e ∈ R.edgeFinset, I.c e =
        ∑ C ∈ compFinset R, ∑ e ∈ inducedEdges R (componentVerts R C), I.c e := by
      conv_lhs => rw [hRE_part, Finset.sum_biUnion hRE_disj]
    rw [hsum_F, hsum_R, Finset.mul_sum]
    exact Finset.sum_le_sum fun C _ ↦ (compSplitGraph_spec hα C).2.2.2
  refine ⟨hfeas, fun C _ ↦ ?_, hCard, hCost⟩
  exact hInd C

theorem finalForest_isFeasibleForest {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ} (hα : 0 < α)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj] :
    IsFeasibleForest I (finalForest I G edgeSeq α hα) :=
  (finalForest_spec hα).1

theorem finalForest_card_connectedComponent_eq {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ} (hα : 0 < α)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj] :
    Nat.card (finalForest I G edgeSeq α hα).ConnectedComponent =
      ∑ C ∈ compFinset (roundedGraph I G edgeSeq α),
        Nat.card (compSplitGraph I G edgeSeq α hα C).ConnectedComponent :=
  (finalForest_spec hα).2.2.1

theorem finalForest_edgeCost_le {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {α : ℝ} (hα : 0 < α)
    [DecidableRel (roundedGraph I G edgeSeq α).Adj]
    [DecidableRel (finalForest I G edgeSeq α hα).Adj] :
    ∑ e ∈ (finalForest I G edgeSeq α hα).edgeFinset, I.c e ≤
      (2 / α) * ∑ e ∈ G.edgeFinset, I.c e * algoX I G edgeSeq e := by
  have h1 := (finalForest_spec (I := I) (G := G) (edgeSeq := edgeSeq) hα).2.2.2
  have h2 := roundedGraph_edgeCost_le (I := I) (G := G) (edgeSeq := edgeSeq) hα
  have hdiv : (2 : ℝ) * ((1 / α) * ∑ e ∈ G.edgeFinset, I.c e * algoX I G edgeSeq e) =
      (2 / α) * ∑ e ∈ G.edgeFinset, I.c e * algoX I G edgeSeq e := by ring
  linarith

end SplitRoundedForest

end Papers.arxiv_2404_10638

end
