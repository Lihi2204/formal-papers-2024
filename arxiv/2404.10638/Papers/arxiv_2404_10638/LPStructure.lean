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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2404_10638.LPContraction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated Tree Cover with Edge Loads: Contracted LP Structure and Edges

Formalizes the edge classification and component tree structure on the contracted graph from
Section 5.2 (`TreeCover.tex:373-401`) of Benjamin Rockel-Wolff,
*"A Fast 3-Approximation for the Capacitated Tree Cover Problem with Edge Loads"*
(`arXiv:2404.10638v1`): seed vs. extension edges, exact `y`-formulas, the tree and unique
seed-edge observation, and the canonical incoming-edge API `contractedInEdge`.

## Source correspondence

* `TreeCover.tex:373-386`: `IsSeedEdge`, `IsExtensionEdge`, `seedOrExtEndpoint`,
  `otherEndpoint`, `contractedY_of_isSeedEdge`, `contractedY_of_isExtensionEdge`.
* `TreeCover.tex:387-401`: `connectedComponent_induce_isTree`,
  `existsUnique_seedEdge_of_nontrivial_component`, `seedEdge_min_edgePos_of_component`,
  `contractedInEdge`, `fillerEdge_spec_of_min_edgePos`, `isSeedEdge_of_contractedInEdge_eq`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2404_10638

open scoped BigOperators

section SeedAndExtensionEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- Algorithm index `i : Fin m` at which an edge `e' ∈ E(G'_x)` was processed. -/
noncomputable def contractedEdgeIndex (e' : ↥(contractedSupportGraph I G edgeSeq).edgeSet) :
    Fin m :=
  edgeSeq.symm ⟨(uncontractedEdgeEquiv I G edgeSeq e').1,
    (mem_uncontractedActiveEdges_iff.mp (uncontractedEdgeEquiv I G edgeSeq e').2).1⟩

/-- Natural-number algorithm position of `e' : Sym2 ContractedVert` (`m` if `e' ∉ E(G'_x)`). -/
noncomputable def contractedEdgePos (e' : Sym2 (ContractedVert I G edgeSeq)) : ℕ := by
  classical
  exact if h : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet then
    (contractedEdgeIndex I G edgeSeq ⟨e', h⟩).1 else m

theorem contractedEdgePos_apply {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    contractedEdgePos I G edgeSeq e' = (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).1 := by
  classical
  unfold contractedEdgePos; simp [he']

theorem contractedEdgePos_lt_iff {e' : Sym2 (ContractedVert I G edgeSeq)} :
    contractedEdgePos I G edgeSeq e' < m ↔ e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet := by
  classical
  by_cases h : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet
  · rw [contractedEdgePos_apply I G edgeSeq h]
    exact ⟨fun _ ↦ h, fun _ ↦ (contractedEdgeIndex I G edgeSeq ⟨e', h⟩).2⟩
  · unfold contractedEdgePos; simp [h]

theorem contractedEdgePos_injOn {e₁' e₂' : Sym2 (ContractedVert I G edgeSeq)}
    (h₁ : e₁' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    (h₂ : e₂' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    (heq : contractedEdgePos I G edgeSeq e₁' = contractedEdgePos I G edgeSeq e₂') :
    e₁' = e₂' := by
  rw [contractedEdgePos_apply I G edgeSeq h₁, contractedEdgePos_apply I G edgeSeq h₂] at heq
  have hfin : contractedEdgeIndex I G edgeSeq ⟨e₁', h₁⟩ =
      contractedEdgeIndex I G edgeSeq ⟨e₂', h₂⟩ := Fin.ext heq
  have hedge := congrArg (fun k : Fin m ↦ (edgeSeq k).1) hfin
  simp only [contractedEdgeIndex, Equiv.apply_symm_apply] at hedge
  exact congrArg Subtype.val ((uncontractedEdgeEquiv I G edgeSeq).injective (Subtype.ext hedge))

end

private lemma coarsening_subset_of_mem {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {k₁ k₂ : Fin (m + 1)} (hk : k₁ ≤ k₂) {C B : Finset V}
    (hC : C ∈ (algoState I G edgeSeq k₁).part) (hB : B ∈ (algoState I G edgeSeq k₂).part)
    {w : V} (hwC : w ∈ C) (hwB : w ∈ B) : C ⊆ B := by
  obtain ⟨D, hD, hCD⟩ := algoState_part_coarsening I G edgeSeq hk hC
  have hDB : D = B := by_contra fun hne ↦
    Finset.disjoint_left.mp (algoState_part_disjoint hD hB hne) (hCD hwC) hwB
  exact hDB ▸ hCD

private lemma algoHit_contractedEdge_spec {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    let i := contractedEdgeIndex I G edgeSeq ⟨e', he'⟩
    let e := (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1
    (edgeSeq i).1 = e ∧ 0 < algoY I G edgeSeq e ∧
      (algoHit (algoState I G edgeSeq i.castSucc).part e).card = 2 ∧
      (∀ A ∈ algoHit (algoState I G edgeSeq i.castSucc).part e,
        A ∈ tightBlocks I G edgeSeq ∨
          ((¬ ∃ B ∈ tightBlocks I G edgeSeq, A ⊆ B) ∧ IsTightSet I G (algoY I G edgeSeq) A)) ∧
      (∃ A ∈ algoHit (algoState I G edgeSeq i.castSucc).part e,
        A ∈ tightBlocks I G edgeSeq ∧ ¬ IsTightSet I G (algoY I G edgeSeq) A) := by
  intro i e
  have hie : (edgeSeq i).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
  have he_un := (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).2
  have hy_pos : 0 < algoY I G edgeSeq e :=
    (algoX_pos_iff_algoY_pos I G edgeSeq e).mp (mem_uncontractedActiveEdges_iff.mp he_un).2.1
  obtain ⟨hhit, _, hpart, _⟩ := algoStep_merged_of_y_pos
    (by rwa [← algoY_eq_algoState_y_of_lt I G edgeSeq (k := i.succ) (by simp), hie])
  obtain ⟨A₁, hA₁p, A₂, hA₂p, hA₁₂, heq, u, hu, v, hv, huv⟩ := algoHit_card_eq_two_spec hhit
  have hmemU : A₁ ∪ A₂ ∈ (algoState I G edgeSeq i.succ).part := by
    rw [hpart, heq, show ({A₁, A₂} : Finset (Finset V)).biUnion id = A₁ ∪ A₂ by ext w; simp]
    exact Finset.mem_insert_self _ _
  have hno_sub : ∀ {A : Finset V}, A ∈ algoHit (algoState I G edgeSeq i.castSucc).part e →
      ∀ B ∈ tightBlocks I G edgeSeq, A ⊆ B → A = B := by
    intro A hAh B hB hAB; rw [← hie, heq, Finset.mem_insert, Finset.mem_singleton] at hAh
    have hAp : A ∈ (algoState I G edgeSeq i.castSucc).part := by
      rcases hAh with rfl | rfl <;> assumption
    have hsubU : A ⊆ A₁ ∪ A₂ := by
      rcases hAh with rfl | rfl <;>
        [exact Finset.subset_union_left; exact Finset.subset_union_right]
    obtain ⟨k, hBk⟩ := (mem_algoFamily_iff I G edgeSeq).mp (mem_tightBlocks_mem_algoFamily hB)
    obtain ⟨w, hw⟩ := algoState_part_nonempty I G edgeSeq hAp
    rcases le_or_gt k i.castSucc with hki | hik
    · exact Finset.Subset.antisymm hAB (coarsening_subset_of_mem hki hBk hAp (hAB hw) hw)
    · have hUB := coarsening_subset_of_mem hik hmemU hBk (hsubU hw) (hAB hw)
      refine absurd (mem_inducedEdges_iff.mpr ⟨(mem_uncontractedActiveEdges_iff.mp he_un).1,
        fun z hz ↦ ?_⟩) ((mem_uncontractedActiveEdges_iff.mp he_un).2.2 B hB)
      change z ∈ e at hz; rw [← hie, huv, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;>
        [exact hUB (Finset.mem_union_left _ hu); exact hUB (Finset.mem_union_right _ hv)]
  have hclass : ∀ A ∈ algoHit (algoState I G edgeSeq i.castSucc).part e,
      A ∈ tightBlocks I G edgeSeq ∨
        ((¬ ∃ B ∈ tightBlocks I G edgeSeq, A ⊆ B) ∧ IsTightSet I G (algoY I G edgeSeq) A) :=
    fun A hAh ↦ by
      by_cases hex : ∃ B ∈ tightBlocks I G edgeSeq, A ⊆ B
      · obtain ⟨B, hB, hAB⟩ := hex; exact Or.inl ((hno_sub hAh B hB hAB) ▸ hB)
      · exact Or.inr ⟨hex, isTightSet_of_mem_algoFamily_not_subset_tightBlock I G edgeSeq
          ((mem_algoFamily_iff I G edgeSeq).mpr ⟨_, (mem_algoHit_iff.mp hAh).1⟩) hex⟩
  have hne_both_tight : ∃ A ∈ algoHit (algoState I G edgeSeq i.castSucc).part e,
      A ∈ tightBlocks I G edgeSeq ∧ ¬ IsTightSet I G (algoY I G edgeSeq) A := by
    obtain ⟨hmin, _⟩ := algoY_merge_formula hA₁p hA₂p hA₁₂ heq (by rwa [hie])
    have hle := min_le_right (1 + I.u (edgeSeq i).1)
      (slack I G (algoY I G edgeSeq) A₁ + slack I G (algoY I G edgeSeq) A₂)
    rw [← hmin, hie] at hle
    have hex_nt : ¬ IsTightSet I G (algoY I G edgeSeq) A₁ ∨
        ¬ IsTightSet I G (algoY I G edgeSeq) A₂ := by
      by_contra hboth; push Not at hboth; rw [isTightSet_def, isTightSet_def] at hboth; linarith
    have hchk : ∀ {A}, A ∈ algoHit (algoState I G edgeSeq i.castSucc).part e →
        ¬ IsTightSet I G (algoY I G edgeSeq) A →
        ∃ B ∈ algoHit (algoState I G edgeSeq i.castSucc).part e,
          B ∈ tightBlocks I G edgeSeq ∧ ¬ IsTightSet I G (algoY I G edgeSeq) B :=
      fun {A} hAh hnt ↦ by
        rcases hclass A hAh with hB | ⟨_, ht⟩
        · exact ⟨A, hAh, hB, hnt⟩
        · exact absurd ht hnt
    rcases hex_nt with hnt₁ | hnt₂
    · exact hchk (by rw [← hie, heq]; exact Finset.mem_insert_self _ _) hnt₁
    · exact hchk
        (by rw [← hie, heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hnt₂
  exact ⟨hie, hy_pos, by rwa [← hie], hclass, hne_both_tight⟩

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- `e'` is a **seed edge** if both merged parts are single tight-edge blocks
(`TreeCover.tex:375-382`). -/
def IsSeedEdge (e' : Sym2 (ContractedVert I G edgeSeq)) : Prop :=
  ∃ he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet,
    ∀ A ∈ algoHit (algoState I G edgeSeq
        (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
        (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1, A ∈ tightBlocks I G edgeSeq

/-- `e'` is an **extension edge** if one merged part spans multiple blocks
(`TreeCover.tex:375-382`). -/
def IsExtensionEdge (e' : Sym2 (ContractedVert I G edgeSeq)) : Prop :=
  ∃ he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet,
    ∃ A ∈ algoHit (algoState I G edgeSeq
        (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
        (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1, A ∉ tightBlocks I G edgeSeq

theorem isSeedEdge_def (e' : Sym2 (ContractedVert I G edgeSeq)) :
    IsSeedEdge I G edgeSeq e' ↔ ∃ he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet,
      ∀ A ∈ algoHit (algoState I G edgeSeq
          (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
          (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1, A ∈ tightBlocks I G edgeSeq := Iff.rfl

theorem isExtensionEdge_def (e' : Sym2 (ContractedVert I G edgeSeq)) :
    IsExtensionEdge I G edgeSeq e' ↔ ∃ he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet,
      ∃ A ∈ algoHit (algoState I G edgeSeq
          (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
          (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1, A ∉ tightBlocks I G edgeSeq := Iff.rfl

end

section
variable {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}

theorem isSeedEdge_mem_edgeSet {e' : Sym2 (ContractedVert I G edgeSeq)}
    (h : IsSeedEdge I G edgeSeq e') : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet := h.1

theorem isExtensionEdge_mem_edgeSet {e' : Sym2 (ContractedVert I G edgeSeq)}
    (h : IsExtensionEdge I G edgeSeq e') : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet := h.1

theorem isSeedEdge_or_isExtensionEdge {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    IsSeedEdge I G edgeSeq e' ∨ IsExtensionEdge I G edgeSeq e' := by
  by_cases h : ∀ A ∈ algoHit (algoState I G edgeSeq
      (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
      (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1, A ∈ tightBlocks I G edgeSeq
  · exact Or.inl ⟨he', h⟩
  · push Not at h; exact Or.inr ⟨he', h⟩

end

theorem not_isSeedEdge_and_isExtensionEdge (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
    (e' : Sym2 (ContractedVert I G edgeSeq)) :
    ¬ (IsSeedEdge I G edgeSeq e' ∧ IsExtensionEdge I G edgeSeq e') := by
  rintro ⟨⟨_, h1⟩, ⟨_, A, hA, hnot⟩⟩; exact hnot (h1 A hA)

private lemma exists_seedOrExtEndpoint {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    ∃ B ∈ e',
      B.1 ∈ algoHit (algoState I G edgeSeq
        (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
        (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 ∧
      ∀ W ∈ e',
        W.1 ∈ algoHit (algoState I G edgeSeq
          (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
          (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 →
        slack I G (algoY I G edgeSeq) W.1 ≤ slack I G (algoY I G edgeSeq) B.1 := by
  obtain ⟨_, _, _, _, A₀, hA₀h, hA₀B, _⟩ := algoHit_contractedEdge_spec he'
  let B₀ : ContractedVert I G edgeSeq := ⟨A₀, hA₀B⟩
  have hB₀e : B₀ ∈ e' := by
    obtain ⟨_, w, hwe, hwA⟩ := mem_algoHit_iff.mp hA₀h
    rw [← map_blockOf_uncontractedEdgeEquiv I G edgeSeq he', Sym2.mem_map]
    exact ⟨w, hwe, blockOf_eq_iff.mpr hwA⟩
  let B₁ : ContractedVert I G edgeSeq := hB₀e.other
  have heq : s(B₀, B₁) = e' := Sym2.other_spec hB₀e
  by_cases hB₁h : B₁.1 ∈ algoHit (algoState I G edgeSeq
      (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
      (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1
  · by_cases hsl : slack I G (algoY I G edgeSeq) B₁.1 ≤ slack I G (algoY I G edgeSeq) B₀.1
    · refine ⟨B₀, hB₀e, hA₀h, fun W hWe _ ↦ ?_⟩
      rw [← heq, Sym2.mem_iff] at hWe; rcases hWe with rfl | rfl <;> [exact le_rfl; exact hsl]
    · refine ⟨B₁, Sym2.other_mem hB₀e, hB₁h, fun W hWe _ ↦ ?_⟩
      rw [← heq, Sym2.mem_iff] at hWe
      rcases hWe with rfl | rfl <;> [exact (not_le.mp hsl).le; exact le_rfl]
  · refine ⟨B₀, hB₀e, hA₀h, fun W hWe hWh ↦ ?_⟩
    rw [← heq, Sym2.mem_iff] at hWe
    rcases hWe with rfl | rfl <;> [exact le_rfl; exact absurd hWh hB₁h]

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- Canonical endpoint `v_e ∈ e'` in `A_i^1` with maximal slack (`TreeCover.tex:373,382`). -/
noncomputable def seedOrExtEndpoint (e' : Sym2 (ContractedVert I G edgeSeq)) :
    ContractedVert I G edgeSeq := by
  classical
  exact if h : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet then
    (exists_seedOrExtEndpoint h).choose else e'.out.1

theorem seedOrExtEndpoint_mem (e' : Sym2 (ContractedVert I G edgeSeq)) :
    seedOrExtEndpoint I G edgeSeq e' ∈ e' := by
  classical
  unfold seedOrExtEndpoint; split_ifs with h
  · exact (exists_seedOrExtEndpoint h).choose_spec.1
  · exact Sym2.out_fst_mem e'

/-- The companion endpoint `\bar{v} ∈ e'` distinct from `v_e` (`TreeCover.tex:424,523`). -/
noncomputable def otherEndpoint (e' : Sym2 (ContractedVert I G edgeSeq)) :
    ContractedVert I G edgeSeq := (seedOrExtEndpoint_mem I G edgeSeq e').other

theorem otherEndpoint_mem (e' : Sym2 (ContractedVert I G edgeSeq)) :
    otherEndpoint I G edgeSeq e' ∈ e' := Sym2.other_mem (seedOrExtEndpoint_mem I G edgeSeq e')

theorem mk_seedOrExtEndpoint_otherEndpoint (e' : Sym2 (ContractedVert I G edgeSeq)) :
    s(seedOrExtEndpoint I G edgeSeq e', otherEndpoint I G edgeSeq e') = e' :=
  Sym2.other_spec (seedOrExtEndpoint_mem I G edgeSeq e')

end

section
variable {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}

theorem seedOrExtEndpoint_ne_otherEndpoint {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    seedOrExtEndpoint I G edgeSeq e' ≠ otherEndpoint I G edgeSeq e' := fun heq ↦
  (contractedSupportGraph I G edgeSeq).loopless.irrefl _ <| by
    rwa [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e', heq, SimpleGraph.mem_edgeSet] at he'

private lemma seedOrExtEndpoint_spec {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    (seedOrExtEndpoint I G edgeSeq e').1 ∈
        algoHit (algoState I G edgeSeq
          (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
          (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 ∧
      ∀ W ∈ e',
        W.1 ∈ algoHit (algoState I G edgeSeq
          (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
          (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 →
        slack I G (algoY I G edgeSeq) W.1 ≤
          slack I G (algoY I G edgeSeq) (seedOrExtEndpoint I G edgeSeq e').1 := by
  classical
  have heq : seedOrExtEndpoint I G edgeSeq e' = (exists_seedOrExtEndpoint he').choose := by
    unfold seedOrExtEndpoint; simp [he']
  rw [heq]; exact (exists_seedOrExtEndpoint he').choose_spec.2

theorem seedOrExtEndpoint_mem_algoHit {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    (seedOrExtEndpoint I G edgeSeq e').1 ∈
      algoHit (algoState I G edgeSeq (contractedEdgeIndex I G edgeSeq ⟨e', he'⟩).castSucc).part
        (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 := (seedOrExtEndpoint_spec he').1

theorem not_isTightSet_seedOrExtEndpoint {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    ¬ IsTightSet I G (algoY I G edgeSeq) (seedOrExtEndpoint I G edgeSeq e').1 := by
  obtain ⟨_, _, _, _, A₀, hA₀h, hA₀B, hnt⟩ := algoHit_contractedEdge_spec he'
  let B₀ : ContractedVert I G edgeSeq := ⟨A₀, hA₀B⟩
  have hB₀e : B₀ ∈ e' := by
    obtain ⟨_, w, hwe, hwA⟩ := mem_algoHit_iff.mp hA₀h
    rw [← map_blockOf_uncontractedEdgeEquiv I G edgeSeq he', Sym2.mem_map]
    exact ⟨w, hwe, blockOf_eq_iff.mpr hwA⟩
  have hle := (seedOrExtEndpoint_spec he').2 B₀ hB₀e hA₀h
  intro ht; rw [isTightSet_def] at ht
  have hpos : 0 < slack I G (algoY I G edgeSeq) B₀.1 := lt_of_le_of_ne
    (slack_algoY_nonneg_of_mem_algoFamily I G edgeSeq (mem_tightBlocks_mem_algoFamily B₀.2))
    fun h ↦ hnt ((isTightSet_def I G _ _).mpr h.symm)
  linarith

theorem contractedLoad_seedOrExtEndpoint_lt_one {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') < 1 :=
  (not_isTightSet_tightBlock_iff I G edgeSeq _).mp (not_isTightSet_seedOrExtEndpoint he')

private lemma isSeedEdge_hit_spec {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hs : IsSeedEdge I G edgeSeq e') :
    let he' := isSeedEdge_mem_edgeSet hs
    let i := contractedEdgeIndex I G edgeSeq ⟨e', he'⟩
    let e := (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1
    algoHit (algoState I G edgeSeq i.castSucc).part e =
      {(seedOrExtEndpoint I G edgeSeq e').1, (otherEndpoint I G edgeSeq e').1} := by
  intro he' i e
  obtain ⟨hie, _, hcard, _, _⟩ := algoHit_contractedEdge_spec he'
  obtain ⟨_, hall⟩ := (isSeedEdge_def I G edgeSeq e').mp hs
  have hv_mem := seedOrExtEndpoint_mem_algoHit he'
  have hother_mem : (otherEndpoint I G edgeSeq e').1 ∈
      algoHit (algoState I G edgeSeq i.castSucc).part e := by
    obtain ⟨A₁, _, A₂, _, _, heq, u, hu, v, hv, huv⟩ := algoHit_card_eq_two_spec
      (show (algoHit (algoState I G edgeSeq i.castSucc).part (edgeSeq i).1).card = 2 by
        simpa only [i, hie] using hcard)
    rw [hie] at heq huv
    have hA₁h : A₁ ∈ algoHit (algoState I G edgeSeq i.castSucc).part e := by
      rw [heq]; exact Finset.mem_insert_self _ _
    have hA₂h : A₂ ∈ algoHit (algoState I G edgeSeq i.castSucc).part e := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let B₁ : ContractedVert I G edgeSeq := ⟨A₁, hall A₁ hA₁h⟩
    let B₂ : ContractedVert I G edgeSeq := ⟨A₂, hall A₂ hA₂h⟩
    have hmap : e' = s(B₁, B₂) := by
      rw [← map_blockOf_uncontractedEdgeEquiv I G edgeSeq he', huv, Sym2.map_mk,
        blockOf_eq_iff.mpr (show u ∈ B₁.1 from hu), blockOf_eq_iff.mpr (show v ∈ B₂.1 from hv)]
    have hmem12 : ∀ X ∈ e', X = B₁ ∨ X = B₂ := fun X hX ↦ Sym2.mem_iff.mp (hmap ▸ hX)
    rcases hmem12 _ (seedOrExtEndpoint_mem I G edgeSeq e') with h1 | h1 <;>
      rcases hmem12 _ (otherEndpoint_mem I G edgeSeq e') with h2 | h2
    · exact absurd (h1.trans h2.symm) (seedOrExtEndpoint_ne_otherEndpoint he')
    · exact h2 ▸ hA₂h
    · exact h2 ▸ hA₁h
    · exact absurd (h1.trans h2.symm) (seedOrExtEndpoint_ne_otherEndpoint he')
  refine (Finset.eq_of_subset_of_card_le (fun X hX ↦ ?_)
    (by rw [Finset.card_pair fun h ↦ seedOrExtEndpoint_ne_otherEndpoint he' (Subtype.ext h)]
        exact hcard.le)).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl <;> assumption

theorem otherEndpoint_mem_algoHit_of_isSeedEdge {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hs : IsSeedEdge I G edgeSeq e') :
    (otherEndpoint I G edgeSeq e').1 ∈ algoHit (algoState I G edgeSeq
        (contractedEdgeIndex I G edgeSeq ⟨e', isSeedEdge_mem_edgeSet hs⟩).castSucc).part
      (uncontractedEdgeEquiv I G edgeSeq ⟨e', isSeedEdge_mem_edgeSet hs⟩).1 := by
  rw [isSeedEdge_hit_spec hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem contractedLoad_seedOrExt_le_other_of_isSeedEdge {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hs : IsSeedEdge I G edgeSeq e') :
    contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') ≤
      contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') := by
  have hsl := (seedOrExtEndpoint_spec (isSeedEdge_mem_edgeSet hs)).2
    (otherEndpoint I G edgeSeq e') (otherEndpoint_mem I G edgeSeq e')
    (otherEndpoint_mem_algoHit_of_isSeedEdge hs)
  rw [slack_tightBlock_eq, slack_tightBlock_eq] at hsl; linarith

theorem tight_seedEdge_spec {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hs : IsSeedEdge I G edgeSeq e') (hx : contractedX I G edgeSeq e' = 1) :
    contractedU I G edgeSeq e' = 0 ∧
      contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') = 1 ∧
      contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') = 0 := by
  have he' := isSeedEdge_mem_edgeSet hs
  let i := contractedEdgeIndex I G edgeSeq ⟨e', he'⟩
  let e := (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1
  have hie : (edgeSeq i).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
  have hv_p := (mem_algoHit_iff.mp (seedOrExtEndpoint_mem_algoHit he')).1
  have hw_p := (mem_algoHit_iff.mp (otherEndpoint_mem_algoHit_of_isSeedEdge hs)).1
  have hne : (seedOrExtEndpoint I G edgeSeq e').1 ≠ (otherEndpoint I G edgeSeq e').1 :=
    fun h ↦ seedOrExtEndpoint_ne_otherEndpoint he' (Subtype.ext h)
  have hhit_i : algoHit (algoState I G edgeSeq i.castSucc).part (edgeSeq i).1 =
      {(seedOrExtEndpoint I G edgeSeq e').1, (otherEndpoint I G edgeSeq e').1} :=
    hie ▸ isSeedEdge_hit_spec hs
  have htight : IsTightEdge I (algoY I G edgeSeq) (edgeSeq i).1 := by
    rw [hie, isTightEdge_iff_x_eq_one, ← algoX_def, ← contractedX_apply I G edgeSeq he']; exact hx
  rcases isTightEdge_algoY_step_cases I G edgeSeq hv_p hw_p hne hhit_i htight with
    ⟨hnt₁, hnt₂⟩ | ⟨ht₁, _⟩ | ⟨ht₂, _, hu0, hsum0⟩
  · exact absurd (algoStep_union_not_isAllTightSet hv_p hw_p hne hhit_i hnt₁ hnt₂ htight
      (fun B hB ↦ hie.symm ▸ (mem_uncontractedActiveEdges_iff.mp
        (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).2).2.2 B hB)) False.elim
  · exact absurd ht₁ (not_isTightSet_seedOrExtEndpoint he')
  · refine ⟨?_, (isTightSet_tightBlock_iff I G edgeSeq _).mp ht₂, ?_⟩
    · rw [contractedU_apply I G edgeSeq he']; change I.u e = 0; exact hie ▸ hu0
    · rw [contractedLoad_def]; linarith

/-- Exact `y`-formula for seed edges (`TreeCover.tex:386`): `y(e) = 2 - b'(v_e) - b'(\bar{v})`. -/
theorem contractedY_of_isSeedEdge {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hs : IsSeedEdge I G edgeSeq e') :
    contractedY I G edgeSeq e' =
      2 - contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') -
        contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') := by
  have he' := isSeedEdge_mem_edgeSet hs
  let i := contractedEdgeIndex I G edgeSeq ⟨e', he'⟩
  let e := (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1
  have hie : (edgeSeq i).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
  have hy_pos := (algoX_pos_iff_algoY_pos I G edgeSeq e).mp
    (mem_uncontractedActiveEdges_iff.mp (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).2).2.1
  obtain ⟨hmin, _⟩ := algoY_merge_formula (mem_algoHit_iff.mp (seedOrExtEndpoint_mem_algoHit he')).1
    (mem_algoHit_iff.mp (otherEndpoint_mem_algoHit_of_isSeedEdge hs)).1
    (fun h ↦ seedOrExtEndpoint_ne_otherEndpoint he' (Subtype.ext h))
    (by rw [hie]; exact isSeedEdge_hit_spec hs) (by rw [hie]; exact hy_pos)
  rw [hie, slack_tightBlock_eq, slack_tightBlock_eq] at hmin
  rw [contractedY_apply I G edgeSeq he', hmin]
  by_cases hle : 1 + I.u e ≤
      (1 - contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e')) +
        (1 - contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e'))
  · have hx1 : contractedX I G edgeSeq e' = 1 := by
      rw [contractedX_apply I G edgeSeq he', algoX_def, ← isTightEdge_iff_x_eq_one,
        isTightEdge_def, hmin, min_eq_left hle]
    obtain ⟨hu0, hb_other, hb_v⟩ := tight_seedEdge_spec hs hx1
    rw [contractedU_apply I G edgeSeq he'] at hu0
    rw [min_eq_left hle, hu0, hb_other, hb_v]; ring
  · rw [min_eq_right (le_of_not_ge hle)]; ring

theorem nonTight_seedEdge_load_sum_gt_one {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hs : IsSeedEdge I G edgeSeq e') (hx : contractedX I G edgeSeq e' < 1) :
    1 < contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') +
      contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') + contractedU I G edgeSeq e' := by
  have hu_pos : 0 < 1 + contractedU I G edgeSeq e' := by
    linarith [contractedU_nonneg I G edgeSeq e']
  have hy_lt : contractedY I G edgeSeq e' < 1 + contractedU I G edgeSeq e' := by
    rw [contractedY_eq_mul_contractedX]; nlinarith
  rw [contractedY_of_isSeedEdge hs] at hy_lt; linarith

private lemma isExtensionEdge_hit_spec {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hext : IsExtensionEdge I G edgeSeq e') :
    let he' := isExtensionEdge_mem_edgeSet hext
    let i := contractedEdgeIndex I G edgeSeq ⟨e', he'⟩
    let e := (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1
    ∃ A₂ ∈ algoHit (algoState I G edgeSeq i.castSucc).part e,
      algoHit (algoState I G edgeSeq i.castSucc).part e =
          {(seedOrExtEndpoint I G edgeSeq e').1, A₂} ∧
        (seedOrExtEndpoint I G edgeSeq e').1 ≠ A₂ ∧ A₂ ∉ tightBlocks I G edgeSeq ∧
        (¬ ∃ B ∈ tightBlocks I G edgeSeq, A₂ ⊆ B) ∧
        IsTightSet I G (algoY I G edgeSeq) A₂ ∧ (otherEndpoint I G edgeSeq e').1 ⊂ A₂ := by
  intro he' i e
  obtain ⟨_, A₂, hA₂h, hA₂not⟩ := (isExtensionEdge_def I G edgeSeq e').mp hext
  obtain ⟨_, _, hcard, hclass, _⟩ := algoHit_contractedEdge_spec he'
  have hv_h := seedOrExtEndpoint_mem_algoHit he'
  have hv_ne : (seedOrExtEndpoint I G edgeSeq e').1 ≠ A₂ := fun h ↦
    hA₂not (h ▸ (seedOrExtEndpoint I G edgeSeq e').2)
  have hhit_eq : algoHit (algoState I G edgeSeq i.castSucc).part e =
      {(seedOrExtEndpoint I G edgeSeq e').1, A₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun X hX ↦ ?_)
      (by rw [Finset.card_pair hv_ne]; exact hcard.le)).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> assumption
  have hA₂_spec : (¬ ∃ B ∈ tightBlocks I G edgeSeq, A₂ ⊆ B) ∧
      IsTightSet I G (algoY I G edgeSeq) A₂ := by
    rcases hclass A₂ hA₂h with hB | h <;> [exact absurd hB hA₂not; exact h]
  have hother_sub : (otherEndpoint I G edgeSeq e').1 ⊂ A₂ := by
    obtain ⟨w, hwe, hwA₂⟩ := (mem_algoHit_iff.mp hA₂h).2
    have hwb : blockOf I G edgeSeq w ∈ e' := by
      rw [← map_blockOf_uncontractedEdgeEquiv I G edgeSeq he', Sym2.mem_map]; exact ⟨w, hwe, rfl⟩
    rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e', Sym2.mem_iff] at hwb
    have hdisj := algoState_part_disjoint (mem_algoHit_iff.mp hv_h).1
      (mem_algoHit_iff.mp hA₂h).1 hv_ne
    have hw_other : w ∈ (otherEndpoint I G edgeSeq e').1 := blockOf_eq_iff.mp <|
      hwb.resolve_left fun h1 ↦ Finset.disjoint_left.mp hdisj (blockOf_eq_iff.mp h1) hwA₂
    rcases Finset.nestedOrDisjoint_def.mp (algoFamily_laminar I G edgeSeq _
        (mem_tightBlocks_mem_algoFamily (otherEndpoint I G edgeSeq e').2) A₂
        ((mem_algoFamily_iff I G edgeSeq).mpr ⟨_, (mem_algoHit_iff.mp hA₂h).1⟩)) with
      hsub | hsup | hdj
    · exact ⟨hsub, fun hle ↦ hA₂not (Finset.Subset.antisymm hle hsub ▸
        (otherEndpoint I G edgeSeq e').2)⟩
    · exact absurd ⟨_, (otherEndpoint I G edgeSeq e').2, hsup⟩ hA₂_spec.1
    · exact absurd hwA₂ (Finset.disjoint_left.mp hdj hw_other)
  exact ⟨A₂, hA₂h, hhit_eq, hv_ne, hA₂not, hA₂_spec.1, hA₂_spec.2, hother_sub⟩

theorem otherEndpoint_notMem_algoHit_of_isExtensionEdge {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hext : IsExtensionEdge I G edgeSeq e') :
    (otherEndpoint I G edgeSeq e').1 ∉ algoHit (algoState I G edgeSeq
        (contractedEdgeIndex I G edgeSeq ⟨e', isExtensionEdge_mem_edgeSet hext⟩).castSucc).part
      (uncontractedEdgeEquiv I G edgeSeq ⟨e', isExtensionEdge_mem_edgeSet hext⟩).1 := by
  obtain ⟨A₂, _, hhit_eq, _, hA₂not, _, _, _⟩ := isExtensionEdge_hit_spec hext
  rw [hhit_eq, Finset.mem_insert, Finset.mem_singleton]
  rintro (h1 | h2)
  · exact seedOrExtEndpoint_ne_otherEndpoint (isExtensionEdge_mem_edgeSet hext)
      (Subtype.ext h1.symm)
  · exact hA₂not (h2 ▸ (otherEndpoint I G edgeSeq e').2)

/-- Exact `y`-formula for extension edges (`TreeCover.tex:386`): `y(e) = 1 - b'(v_e)`. -/
theorem contractedY_of_isExtensionEdge {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hext : IsExtensionEdge I G edgeSeq e') :
    contractedY I G edgeSeq e' =
      1 - contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') := by
  have he' := isExtensionEdge_mem_edgeSet hext
  let i := contractedEdgeIndex I G edgeSeq ⟨e', he'⟩
  let e := (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1
  have hie : (edgeSeq i).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
  obtain ⟨A₂, hA₂h, hhit_eq, hv_ne, _, _, htA₂, _⟩ := isExtensionEdge_hit_spec hext
  have hy_pos := (algoX_pos_iff_algoY_pos I G edgeSeq e).mp
    (mem_uncontractedActiveEdges_iff.mp (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).2).2.1
  obtain ⟨hmin, _⟩ := algoY_merge_formula (mem_algoHit_iff.mp (seedOrExtEndpoint_mem_algoHit he')).1
    (mem_algoHit_iff.mp hA₂h).1 hv_ne (by rw [hie]; exact hhit_eq) (by rw [hie]; exact hy_pos)
  rw [hie] at hmin; rw [isTightSet_def] at htA₂
  rw [contractedY_apply I G edgeSeq he', hmin, htA₂, add_zero, slack_tightBlock_eq]
  exact min_eq_right (by
    linarith [contractedLoad_nonneg I G edgeSeq (seedOrExtEndpoint I G edgeSeq e'), I.u_nonneg e])

end

end SeedAndExtensionEdges

section ComponentObservationAndInEdge

private lemma mem_edgeSet_ind {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {S : Finset W} {e : Sym2 W}
    (he : e ∈ inducedEdges H S) : e ∈ H.edgeSet :=
  SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he).1

private lemma card_inducedEdges_eq_ncard_induce {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    (H.induce (S : Set W)).edgeSet.ncard = (inducedEdges H S).card := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(S : Set W) → W)) := by
    intro e₁ e₂ heq
    induction e₁ using Sym2.inductionOn; induction e₂ using Sym2.inductionOn
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩;
       exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩]
  have himg : Sym2.map (Subtype.val : ↥(S : Set W) → W) '' (H.induce (S : Set W)).edgeSet =
      (inducedEdges H S : Set (Sym2 W)) := by
    ext e; induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Set.mem_image, Finset.mem_coe, mem_inducedEdges_mk_iff]
      refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun ⟨huv, hu, hv⟩ ↦ ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩⟩
      induction e' using Sym2.inductionOn with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, Sym2.map_mk, Sym2.eq_iff]
          at he' heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact ⟨he', x.2, y.2⟩; exact ⟨he'.symm, y.2, x.2⟩]
  rw [← Set.ncard_image_of_injective (H.induce (S : Set W)).edgeSet hinj, himg,
    Set.ncard_coe_finset]

/-- Every induced tree `S` satisfies `|E(H[S])| + 1 = |S|`. -/
theorem card_inducedEdges_add_one_of_isTree {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {S : Finset W}
    (hS : (H.induce (S : Set W)).IsTree) : (inducedEdges H S).card + 1 = S.card := by
  have hnc := hS.ncard_edgeSet_add_one
  rw [card_inducedEdges_eq_ncard_induce] at hnc; simpa using hnc

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma block_notMem_algoState_part_of_gt {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {i : Fin m} {k : Fin (m + 1)} (hik : i.1 < k.1) {B : ContractedVert I G edgeSeq}
    (hBh : B.1 ∈ algoHit (algoState I G edgeSeq i.castSucc).part (edgeSeq i).1)
    (hy_pos : 0 < algoY I G edgeSeq (edgeSeq i).1) : B.1 ∉ (algoState I G edgeSeq k).part := by
  obtain ⟨hhit, _, hpart, _⟩ := algoStep_merged_of_y_pos
    (by rwa [← algoY_eq_algoState_y_of_lt I G edgeSeq (k := i.succ) (by simp)])
  obtain ⟨A₁, hA₁p, A₂, hA₂p, hA₁₂, heq, _⟩ := algoHit_card_eq_two_spec hhit
  have hmemU : A₁ ∪ A₂ ∈ (algoState I G edgeSeq i.succ).part := by
    rw [hpart, heq, show ({A₁, A₂} : Finset (Finset V)).biUnion id = A₁ ∪ A₂ by ext w; simp]
    exact Finset.mem_insert_self _ _
  intro hBk; rw [heq, Finset.mem_insert, Finset.mem_singleton] at hBh
  obtain ⟨w, hw⟩ := mem_tightBlocks_nonempty B.2
  have hUB := coarsening_subset_of_mem (Nat.succ_le_of_lt hik) hmemU hBk
    (by rcases hBh with h1 | h2 <;>
      [exact h1 ▸ Finset.mem_union_left _ hw; exact h2 ▸ Finset.mem_union_right _ hw]) hw
  rcases hBh with rfl | rfl
  · obtain ⟨x, hx⟩ := algoState_part_nonempty I G edgeSeq hA₂p
    exact Finset.disjoint_left.mp (algoState_part_disjoint hA₁p hA₂p hA₁₂)
      (hUB (Finset.mem_union_right _ hx)) hx
  · obtain ⟨x, hx⟩ := algoState_part_nonempty I G edgeSeq hA₁p
    exact Finset.disjoint_left.mp (algoState_part_disjoint hA₂p hA₁p hA₁₂.symm)
      (hUB (Finset.mem_union_left _ hx)) hx

private lemma contractedEdge_eq_of_shared_algoHit {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {e₁' e₂' : Sym2 (ContractedVert I G edgeSeq)}
    (h₁ : e₁' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    (h₂ : e₂' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    {B₁ B₂ : ContractedVert I G edgeSeq} (hBeq : B₁ = B₂)
    (hm₁ : B₁.1 ∈ algoHit (algoState I G edgeSeq
        (contractedEdgeIndex I G edgeSeq ⟨e₁', h₁⟩).castSucc).part
      (uncontractedEdgeEquiv I G edgeSeq ⟨e₁', h₁⟩).1)
    (hm₂ : B₂.1 ∈ algoHit (algoState I G edgeSeq
        (contractedEdgeIndex I G edgeSeq ⟨e₂', h₂⟩).castSucc).part
      (uncontractedEdgeEquiv I G edgeSeq ⟨e₂', h₂⟩).1) : e₁' = e₂' := by
  let i₁ := contractedEdgeIndex I G edgeSeq ⟨e₁', h₁⟩
  let i₂ := contractedEdgeIndex I G edgeSeq ⟨e₂', h₂⟩
  have hie₁ : (edgeSeq i₁).1 = (uncontractedEdgeEquiv I G edgeSeq ⟨e₁', h₁⟩).1 :=
    congrArg Subtype.val (edgeSeq.apply_symm_apply _)
  have hie₂ : (edgeSeq i₂).1 = (uncontractedEdgeEquiv I G edgeSeq ⟨e₂', h₂⟩).1 :=
    congrArg Subtype.val (edgeSeq.apply_symm_apply _)
  have hy₁ : 0 < algoY I G edgeSeq (edgeSeq i₁).1 := by
    rw [hie₁]; exact (algoX_pos_iff_algoY_pos I G edgeSeq _).mp
      (mem_uncontractedActiveEdges_iff.mp (uncontractedEdgeEquiv I G edgeSeq ⟨e₁', h₁⟩).2).2.1
  have hy₂ : 0 < algoY I G edgeSeq (edgeSeq i₂).1 := by
    rw [hie₂]; exact (algoX_pos_iff_algoY_pos I G edgeSeq _).mp
      (mem_uncontractedActiveEdges_iff.mp (uncontractedEdgeEquiv I G edgeSeq ⟨e₂', h₂⟩).2).2.1
  rcases Nat.lt_trichotomy i₁.1 i₂.1 with hlt | heq_i | hgt
  · exact absurd (hBeq ▸ (mem_algoHit_iff.mp hm₂).1)
      (block_notMem_algoState_part_of_gt (k := i₂.castSucc) hlt (hie₁.symm ▸ hm₁) hy₁)
  · have h12 : (uncontractedEdgeEquiv I G edgeSeq ⟨e₁', h₁⟩).1 =
        (uncontractedEdgeEquiv I G edgeSeq ⟨e₂', h₂⟩).1 := by
      rw [← hie₁, ← hie₂, Fin.ext heq_i]
    exact congrArg Subtype.val ((uncontractedEdgeEquiv I G edgeSeq).injective (Subtype.ext h12))
  · exact absurd (hBeq.symm ▸ (mem_algoHit_iff.mp hm₁).1)
      (block_notMem_algoState_part_of_gt (k := i₁.castSucc) hgt (hie₂.symm ▸ hm₂) hy₂)

section
variable {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}

theorem seedOrExtEndpoint_injective {e₁' e₂' : Sym2 (ContractedVert I G edgeSeq)}
    (h₁ : e₁' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    (h₂ : e₂' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    (heq : seedOrExtEndpoint I G edgeSeq e₁' = seedOrExtEndpoint I G edgeSeq e₂') : e₁' = e₂' :=
  contractedEdge_eq_of_shared_algoHit h₁ h₂ heq
    (seedOrExtEndpoint_mem_algoHit h₁) (seedOrExtEndpoint_mem_algoHit h₂)

theorem otherEndpoint_ne_seedOrExtEndpoint_of_isSeedEdge
    {e₁' e₂' : Sym2 (ContractedVert I G edgeSeq)} (hs : IsSeedEdge I G edgeSeq e₁')
    (h₂ : e₂' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    otherEndpoint I G edgeSeq e₁' ≠ seedOrExtEndpoint I G edgeSeq e₂' := fun heq ↦ by
  have h₁ := isSeedEdge_mem_edgeSet hs
  have he12 := contractedEdge_eq_of_shared_algoHit h₁ h₂ heq
    (otherEndpoint_mem_algoHit_of_isSeedEdge hs) (seedOrExtEndpoint_mem_algoHit h₂)
  subst he12; exact seedOrExtEndpoint_ne_otherEndpoint h₁ heq.symm

theorem otherEndpoint_injective_of_isSeedEdge {e₁' e₂' : Sym2 (ContractedVert I G edgeSeq)}
    (hs₁ : IsSeedEdge I G edgeSeq e₁') (hs₂ : IsSeedEdge I G edgeSeq e₂')
    (heq : otherEndpoint I G edgeSeq e₁' = otherEndpoint I G edgeSeq e₂') : e₁' = e₂' :=
  contractedEdge_eq_of_shared_algoHit (isSeedEdge_mem_edgeSet hs₁) (isSeedEdge_mem_edgeSet hs₂) heq
    (otherEndpoint_mem_algoHit_of_isSeedEdge hs₁) (otherEndpoint_mem_algoHit_of_isSeedEdge hs₂)

end

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- Observation (`TreeCover.tex:388-395`), item 1: every component `T'` of `G'_x` is a tree. -/
theorem connectedComponent_induce_isTree
    (C : (contractedSupportGraph I G edgeSeq).ConnectedComponent) :
    ((contractedSupportGraph I G edgeSeq).induce
      (componentVerts (contractedSupportGraph I G edgeSeq) C : Set _)).IsTree := by
  let G' := contractedSupportGraph I G edgeSeq
  have hne : Nonempty ↥(componentVerts G' C : Set (ContractedVert I G edgeSeq)) :=
    let ⟨B, hB⟩ := C.nonempty_supp; ⟨⟨B, by simpa [mem_componentVerts_iff] using hB⟩⟩
  refine { preconnected := fun ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ ↦ ?_, nonempty := hne,
           isAcyclic := (contractedSupportGraph_isAcyclic I G edgeSeq).induce _ }
  rw [Finset.mem_coe, mem_componentVerts_iff] at hB₁ hB₂
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hB₁.trans hB₂.symm)
  exact ⟨p.induce _ fun z hz ↦ by
    rw [Finset.mem_coe, mem_componentVerts_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr ((p.takeUntil z hz).reachable.symm)).trans hB₁⟩

end

private lemma exists_uncontracted_in_set_lt {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {i : Fin m} {A : Finset V} (hAp : A ∈ (algoState I G edgeSeq i.castSucc).part)
    (hno_sub : ¬ ∃ B ∈ tightBlocks I G edgeSeq, A ⊆ B)
    {B₀ : ContractedVert I G edgeSeq} (hB₀A : B₀.1 ⊆ A) :
    ∃ f' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
        (componentVerts (contractedSupportGraph I G edgeSeq)
          ((contractedSupportGraph I G edgeSeq).connectedComponentMk B₀)),
      contractedEdgePos I G edgeSeq f' < i.1 := by
  let H := supportGraph G (algoX I G edgeSeq); let G' := contractedSupportGraph I G edgeSeq
  obtain ⟨u, huB⟩ := mem_tightBlocks_nonempty B₀.2
  obtain ⟨v, hvA, hvB⟩ := Finset.not_subset.mp fun h ↦ hno_sub ⟨B₀.1, B₀.2, h⟩
  obtain ⟨p⟩ := induced_connected_of_mem_algoFamily I G edgeSeq
    ((mem_algoFamily_iff I G edgeSeq).mpr ⟨_, hAp⟩) ⟨u, hB₀A huB⟩ ⟨v, hvA⟩
  have hstep : ∀ {a b : ↥(A : Set V)} (q : (H.induce (A : Set V)).Walk a b),
      a.1 ∈ B₀.1 → b.1 ∉ B₀.1 →
      ∃ x y : ↥(A : Set V), (H.induce (A : Set V)).Adj x y ∧ x.1 ∈ B₀.1 ∧ y.1 ∉ B₀.1 := by
    intro a b q; induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a b c hab _ ih =>
      intro ha hc; by_cases hb : b.1 ∈ B₀.1 <;> [exact ih hb hc; exact ⟨a, b, hab, ha, hb⟩]
  obtain ⟨⟨x, hxA⟩, ⟨y, hyA⟩, hxy_adj, hxB, hyB⟩ := hstep p huB hvB
  have hxyH : H.Adj x y := hxy_adj
  let B₁ := blockOf I G edgeSeq y
  have hB₀_eq : blockOf I G edgeSeq x = B₀ := blockOf_eq_iff.mpr hxB
  have hne_B : B₀ ≠ B₁ := fun h ↦ hyB ((congrArg Subtype.val h) ▸ mem_blockOf_val I G edgeSeq y)
  have hadj_G' : G'.Adj B₀ B₁ := (contractedSupportGraph_adj_iff I G edgeSeq B₀ B₁).mpr
    ⟨hne_B, x, hxB, y, mem_blockOf_val I G edgeSeq y, ((supportGraph_adj_iff G _ x y).mp hxyH).1,
      ((supportGraph_adj_iff G _ x y).mp hxyH).2⟩
  let f' := s(B₀, B₁); have hf'_set : f' ∈ G'.edgeSet := hadj_G'
  have hce_un : s(x, y) ∈ uncontractedActiveEdges I G edgeSeq := by
    rw [mem_uncontractedActiveEdges_mk_iff, hB₀_eq]
    exact ⟨((supportGraph_adj_iff G _ x y).mp hxyH).1,
      ((supportGraph_adj_iff G _ x y).mp hxyH).2, hne_B⟩
  have hce_eq : (uncontractedEdgeEquiv I G edgeSeq ⟨f', hf'_set⟩).1 = s(x, y) := by
    refine congrArg Subtype.val
      (?_ : uncontractedEdgeEquiv I G edgeSeq ⟨f', hf'_set⟩ = ⟨s(x, y), hce_un⟩)
    apply (uncontractedEdgeEquiv I G edgeSeq).symm.injective; ext1
    rw [Equiv.symm_apply_apply, uncontractedEdgeEquiv_symm_apply]
    simp [f', Sym2.map_mk, hB₀_eq, B₁]
  let j := contractedEdgeIndex I G edgeSeq ⟨f', hf'_set⟩
  have hje : (edgeSeq j).1 = s(x, y) := hce_eq ▸ congrArg Subtype.val (edgeSeq.apply_symm_apply _)
  have hsxy_ind : (edgeSeq j).1 ∈ inducedEdges G A := by
    rw [hje, mem_inducedEdges_mk_iff]; exact ⟨((supportGraph_adj_iff G _ x y).mp hxyH).1, hxA, hyA⟩
  have hj_lt : j.1 < i.1 := by
    by_contra hle
    have hy0 := (algoY_eq_zero_of_mem_inducedEdges_le hAp hsxy_ind (Nat.le_of_not_lt hle)).1
    rw [hje] at hy0
    linarith [(algoX_pos_iff_algoY_pos I G edgeSeq s(x, y)).mp
      ((supportGraph_adj_iff G _ x y).mp hxyH).2]
  exact ⟨f', mem_inducedEdges_mk_iff.mpr ⟨hadj_G', mem_componentVerts_iff.mpr rfl,
    mem_componentVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr hadj_G'.reachable).symm⟩,
    by rwa [contractedEdgePos_apply I G edgeSeq hf'_set]⟩

private lemma exists_min_edgePos_isSeedEdge {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {C : (contractedSupportGraph I G edgeSeq).ConnectedComponent}
    (hcard : 1 < (componentVerts (contractedSupportGraph I G edgeSeq) C).card) :
    ∃ e₀' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
        (componentVerts (contractedSupportGraph I G edgeSeq) C),
      IsSeedEdge I G edgeSeq e₀' ∧
        ∀ e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
            (componentVerts (contractedSupportGraph I G edgeSeq) C),
          contractedEdgePos I G edgeSeq e₀' ≤ contractedEdgePos I G edgeSeq e' := by
  let G' := contractedSupportGraph I G edgeSeq; let E_C := inducedEdges G' (componentVerts G' C)
  have hE_card := card_inducedEdges_add_one_of_isTree G'
    (connectedComponent_induce_isTree I G edgeSeq C)
  obtain ⟨e₀', he₀', hmin⟩ := Finset.exists_min_image E_C (contractedEdgePos I G edgeSeq)
    (Finset.card_pos.mp (by dsimp only [E_C, G'] at *; omega))
  refine ⟨e₀', he₀', ?_, hmin⟩
  have he₀'_set : e₀' ∈ G'.edgeSet := mem_edgeSet_ind he₀'
  rcases isSeedEdge_or_isExtensionEdge he₀'_set with hs | hext
  · exact hs
  · exfalso; obtain ⟨A₂, hA₂h, _, _, _, hA₂_nosub, _, hsub⟩ := isExtensionEdge_hit_spec hext
    have hother_C : G'.connectedComponentMk (otherEndpoint I G edgeSeq e₀') = C := by
      rw [← mem_componentVerts_iff]
      exact (mem_inducedEdges_iff.mp he₀').2 _ (otherEndpoint_mem I G edgeSeq e₀')
    obtain ⟨f', hf'C, hf'lt⟩ := exists_uncontracted_in_set_lt (mem_algoHit_iff.mp hA₂h).1
      hA₂_nosub hsub.1
    rw [hother_C] at hf'C; rw [← contractedEdgePos_apply I G edgeSeq he₀'_set] at hf'lt
    exact absurd hf'lt (not_lt_of_ge (hmin f' hf'C))

private lemma card_add_card_seed_le_union {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    (E' : Finset (Sym2 (ContractedVert I G edgeSeq)))
    (hE' : ∀ e' ∈ E', e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    E'.card + (by classical exact (E'.filter (IsSeedEdge I G edgeSeq)).card) ≤
      (by classical exact (E'.image (seedOrExtEndpoint I G edgeSeq) ∪
        (E'.filter (IsSeedEdge I G edgeSeq)).image (otherEndpoint I G edgeSeq)).card) := by
  classical
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun B h1 h2 ↦
    let ⟨e₁, he₁, heq₁⟩ := Finset.mem_image.mp h1
    let ⟨e₂, he₂, heq₂⟩ := Finset.mem_image.mp h2
    otherEndpoint_ne_seedOrExtEndpoint_of_isSeedEdge
      (Finset.mem_filter.mp he₂).2 (hE' e₁ he₁) (heq₂.trans heq₁.symm)),
    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
      seedOrExtEndpoint_injective (hE' e₁ h₁) (hE' e₂ h₂) heq,
    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦ otherEndpoint_injective_of_isSeedEdge
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 heq]

private lemma component_seedEdge_card_le_one (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    (C : (contractedSupportGraph I G edgeSeq).ConnectedComponent) :
    let E_C := inducedEdges (contractedSupportGraph I G edgeSeq)
      (componentVerts (contractedSupportGraph I G edgeSeq) C)
    (by classical exact (E_C.filter (IsSeedEdge I G edgeSeq)).card) ≤ 1 := by
  classical
  let G' := contractedSupportGraph I G edgeSeq; let V_C := componentVerts G' C
  let E_C := inducedEdges G' V_C
  have hle := card_add_card_seed_le_union E_C fun e' he' ↦ mem_edgeSet_ind he'
  have hVC : (E_C.image (seedOrExtEndpoint I G edgeSeq) ∪
      (E_C.filter (IsSeedEdge I G edgeSeq)).image (otherEndpoint I G edgeSeq)).card ≤ V_C.card :=
    Finset.card_le_card <| Finset.union_subset
      (fun B hB ↦ let ⟨e', he', h⟩ := Finset.mem_image.mp hB
        h ▸ (mem_inducedEdges_iff.mp he').2 _ (seedOrExtEndpoint_mem I G edgeSeq e'))
      (fun B hB ↦ let ⟨e', he', h⟩ := Finset.mem_image.mp hB
        h ▸ (mem_inducedEdges_iff.mp (Finset.mem_filter.mp he').1).2 _
          (otherEndpoint_mem I G edgeSeq e'))
  have htree := card_inducedEdges_add_one_of_isTree G'
    (connectedComponent_induce_isTree I G edgeSeq C)
  dsimp only [G', V_C, E_C] at *; omega

private lemma card_componentVerts_gt_one_of_mem_inducedEdges {I : TreeCoverInstance V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {C : (contractedSupportGraph I G edgeSeq).ConnectedComponent}
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
      (componentVerts (contractedSupportGraph I G edgeSeq) C)) :
    1 < (componentVerts (contractedSupportGraph I G edgeSeq) C).card := by
  have htree := card_inducedEdges_add_one_of_isTree (contractedSupportGraph I G edgeSeq)
    (connectedComponent_induce_isTree I G edgeSeq C)
  have hpos := Finset.card_pos.mpr ⟨e', he'⟩; omega

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
  [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]

/-- Observation (`TreeCover.tex:388-395`), item 2: every nontrivial component `T'` of `G'_x` has a
unique seed edge. -/
theorem existsUnique_seedEdge_of_nontrivial_component
    {C : (contractedSupportGraph I G edgeSeq).ConnectedComponent}
    (hcard : 1 < (componentVerts (contractedSupportGraph I G edgeSeq) C).card) :
    ∃! e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
        (componentVerts (contractedSupportGraph I G edgeSeq) C), IsSeedEdge I G edgeSeq e' := by
  classical
  obtain ⟨e₀', he₀', hs₀, _⟩ := exists_min_edgePos_isSeedEdge hcard
  refine ⟨e₀', ⟨he₀', hs₀⟩, fun e' ⟨he', hs⟩ ↦ by_contra fun hne ↦ ?_⟩
  let E_C := inducedEdges (contractedSupportGraph I G edgeSeq)
    (componentVerts (contractedSupportGraph I G edgeSeq) C)
  have hle := component_seedEdge_card_le_one I G edgeSeq C
  have h2 : 2 ≤ (E_C.filter (IsSeedEdge I G edgeSeq)).card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card (s := {e', e₀'}) fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr (by constructor <;> assumption)
  dsimp only [E_C] at *; omega

/-- Observation (`TreeCover.tex:388-395`), item 3: any seed edge in `T'` has minimum index in
`E(T')`. -/
theorem seedEdge_min_edgePos_of_component
    {C : (contractedSupportGraph I G edgeSeq).ConnectedComponent}
    {e₀' : Sym2 (ContractedVert I G edgeSeq)}
    (he₀' : e₀' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
      (componentVerts (contractedSupportGraph I G edgeSeq) C))
    (hs₀ : IsSeedEdge I G edgeSeq e₀')
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
      (componentVerts (contractedSupportGraph I G edgeSeq) C)) :
    contractedEdgePos I G edgeSeq e₀' ≤ contractedEdgePos I G edgeSeq e' := by
  have hcard := card_componentVerts_gt_one_of_mem_inducedEdges he₀'
  obtain ⟨e₁', he₁', hs₁, hmin⟩ := exists_min_edgePos_isSeedEdge hcard
  exact ((existsUnique_seedEdge_of_nontrivial_component I G edgeSeq hcard).unique
    ⟨he₀', hs₀⟩ ⟨he₁', hs₁⟩) ▸ hmin e' he'

theorem isExtensionEdge_of_ne_seedEdge_in_component
    {C : (contractedSupportGraph I G edgeSeq).ConnectedComponent}
    {e₀' e' : Sym2 (ContractedVert I G edgeSeq)}
    (he₀' : e₀' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
      (componentVerts (contractedSupportGraph I G edgeSeq) C))
    (hs₀ : IsSeedEdge I G edgeSeq e₀')
    (he' : e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
      (componentVerts (contractedSupportGraph I G edgeSeq) C))
    (hne : e' ≠ e₀') : IsExtensionEdge I G edgeSeq e' :=
  (isSeedEdge_or_isExtensionEdge (mem_edgeSet_ind he')).resolve_left fun hs ↦ hne
    ((existsUnique_seedEdge_of_nontrivial_component I G edgeSeq
      (card_componentVerts_gt_one_of_mem_inducedEdges he₀')).unique ⟨he', hs⟩ ⟨he₀', hs₀⟩)

/-- Global seed-edge bound (`TreeCover.tex:656`): `|E(G'_x)| + |Seed(G'_x)| ≤ |V'|`. -/
theorem card_edgeFinset_add_card_seedEdges_le :
    (contractedSupportGraph I G edgeSeq).edgeFinset.card +
        (by classical exact ((contractedSupportGraph I G edgeSeq).edgeFinset.filter
          (IsSeedEdge I G edgeSeq)).card) ≤ Fintype.card (ContractedVert I G edgeSeq) := by
  classical
  exact (card_add_card_seed_le_union (contractedSupportGraph I G edgeSeq).edgeFinset fun _ h ↦
    SimpleGraph.mem_edgeFinset.mp h).trans (Finset.card_le_univ _)

end

private lemma mem_componentVerts_decomp {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {C : (contractedSupportGraph I G edgeSeq).ConnectedComponent}
    (hcard : 1 < (componentVerts (contractedSupportGraph I G edgeSeq) C).card)
    {B : ContractedVert I G edgeSeq}
    (hB : B ∈ componentVerts (contractedSupportGraph I G edgeSeq) C) :
    ∃ e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq)
        (componentVerts (contractedSupportGraph I G edgeSeq) C),
      seedOrExtEndpoint I G edgeSeq e' = B ∨
        (IsSeedEdge I G edgeSeq e' ∧ otherEndpoint I G edgeSeq e' = B) := by
  let G' := contractedSupportGraph I G edgeSeq
  let V_C := componentVerts G' C; let E_C := inducedEdges G' V_C
  obtain ⟨e₀', he₀', hs₀, _⟩ := exists_min_edgePos_isSeedEdge hcard
  let T := insert (otherEndpoint I G edgeSeq e₀') (E_C.image (seedOrExtEndpoint I G edgeSeq))
  have hT_sub : T ⊆ V_C := fun X hX ↦ by
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact (mem_inducedEdges_iff.mp he₀').2 _ (otherEndpoint_mem I G edgeSeq e₀')
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hX'
      exact (mem_inducedEdges_iff.mp he').2 _ (seedOrExtEndpoint_mem I G edgeSeq e')
  have hnot : otherEndpoint I G edgeSeq e₀' ∉ E_C.image (seedOrExtEndpoint I G edgeSeq) := fun hm ↦
    let ⟨e', he', heq⟩ := Finset.mem_image.mp hm
    otherEndpoint_ne_seedOrExtEndpoint_of_isSeedEdge hs₀ (mem_edgeSet_ind he') heq.symm
  have hT_card : T.card = V_C.card := by
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injOn fun (e₁ : Sym2 (ContractedVert I G edgeSeq)) h₁ e₂ h₂ heq ↦
        seedOrExtEndpoint_injective (mem_edgeSet_ind h₁) (mem_edgeSet_ind h₂) heq,
      card_inducedEdges_add_one_of_isTree G' (connectedComponent_induce_isTree I G edgeSeq C)]
  have hTeq : T = V_C := Finset.eq_of_subset_of_card_le hT_sub hT_card.symm.le
  change B ∈ V_C at hB; rw [← hTeq, Finset.mem_insert, Finset.mem_image] at hB
  rcases hB with rfl | ⟨e', he', rfl⟩
  · exact ⟨e₀', he₀', Or.inr ⟨hs₀, rfl⟩⟩
  · exact ⟨e', he', Or.inl rfl⟩

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- Canonical incoming edge `inEdge(B)` for `B` in a nontrivial component of `G'_x` (`none` if
isolated; `TreeCover.tex:388-395,435`). -/
noncomputable def contractedInEdge (B : ContractedVert I G edgeSeq) :
    Option (Sym2 (ContractedVert I G edgeSeq)) := by
  classical
  exact if h : ∃ e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet,
      seedOrExtEndpoint I G edgeSeq e' = B ∨
        (IsSeedEdge I G edgeSeq e' ∧ otherEndpoint I G edgeSeq e' = B) then
    some h.choose else none

end

private lemma hasInEdge_unique {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {B : ContractedVert I G edgeSeq} {e₁' e₂' : Sym2 (ContractedVert I G edgeSeq)}
    (h₁ : e₁' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    (h₂ : e₂' ∈ (contractedSupportGraph I G edgeSeq).edgeSet)
    (hB₁ : seedOrExtEndpoint I G edgeSeq e₁' = B ∨
      (IsSeedEdge I G edgeSeq e₁' ∧ otherEndpoint I G edgeSeq e₁' = B))
    (hB₂ : seedOrExtEndpoint I G edgeSeq e₂' = B ∨
      (IsSeedEdge I G edgeSeq e₂' ∧ otherEndpoint I G edgeSeq e₂' = B)) : e₁' = e₂' := by
  rcases hB₁ with rfl | ⟨hs₁, h1⟩ <;> rcases hB₂ with he2 | ⟨hs₂, he2⟩
  · exact seedOrExtEndpoint_injective h₁ h₂ he2.symm
  · exact absurd he2 (otherEndpoint_ne_seedOrExtEndpoint_of_isSeedEdge hs₂ h₁)
  · exact absurd (h1.trans he2.symm) (otherEndpoint_ne_seedOrExtEndpoint_of_isSeedEdge hs₁ h₂)
  · exact otherEndpoint_injective_of_isSeedEdge hs₁ hs₂ (h1.trans he2.symm)

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

theorem contractedInEdge_eq_some_iff (B : ContractedVert I G edgeSeq)
    (e' : Sym2 (ContractedVert I G edgeSeq)) :
    contractedInEdge I G edgeSeq B = some e' ↔
      e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet ∧
        (seedOrExtEndpoint I G edgeSeq e' = B ∨
          (IsSeedEdge I G edgeSeq e' ∧ otherEndpoint I G edgeSeq e' = B)) := by
  classical
  unfold contractedInEdge; split_ifs with h
  · exact ⟨fun hs ↦ Option.some.inj hs ▸ h.choose_spec,
      fun ⟨he', hc⟩ ↦ congrArg some (hasInEdge_unique h.choose_spec.1 he' h.choose_spec.2 hc)⟩
  · exact ⟨by simp, fun ⟨he', hc⟩ ↦ h ⟨e', he', hc⟩⟩

theorem contractedInEdge_isSome_iff_exists_adj (B : ContractedVert I G edgeSeq) :
    (contractedInEdge I G edgeSeq B).isSome ↔
      ∃ B' : ContractedVert I G edgeSeq, (contractedSupportGraph I G edgeSeq).Adj B B' := by
  classical
  let G' := contractedSupportGraph I G edgeSeq; constructor
  · intro hsome
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨he'm, hcond⟩ := (contractedInEdge_eq_some_iff I G edgeSeq B e').mp he'
    have hBe' : B ∈ e' := by rcases hcond with rfl | ⟨_, rfl⟩ <;>
      [exact seedOrExtEndpoint_mem I G edgeSeq e'; exact otherEndpoint_mem I G edgeSeq e']
    exact ⟨hBe'.other, by rwa [← Sym2.other_spec hBe', SimpleGraph.mem_edgeSet] at he'm⟩
  · rintro ⟨B', hadj⟩
    have he_ind : s(B, B') ∈ inducedEdges G' (componentVerts G' (G'.connectedComponentMk B)) :=
      mem_inducedEdges_mk_iff.mpr ⟨hadj, mem_componentVerts_iff.mpr rfl,
        mem_componentVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm⟩
    obtain ⟨e', he', hcond⟩ := mem_componentVerts_decomp
      (card_componentVerts_gt_one_of_mem_inducedEdges he_ind) (mem_componentVerts_iff.mpr rfl)
    exact Option.isSome_iff_exists.mpr ⟨e', (contractedInEdge_eq_some_iff I G edgeSeq B e').mpr
      ⟨mem_edgeSet_ind he', hcond⟩⟩

theorem contractedInEdge_seedOrExtEndpoint {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    contractedInEdge I G edgeSeq (seedOrExtEndpoint I G edgeSeq e') = some e' :=
  (contractedInEdge_eq_some_iff I G edgeSeq _ e').mpr ⟨he', Or.inl rfl⟩

theorem contractedInEdge_otherEndpoint_of_isSeedEdge {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hs : IsSeedEdge I G edgeSeq e') :
    contractedInEdge I G edgeSeq (otherEndpoint I G edgeSeq e') = some e' :=
  (contractedInEdge_eq_some_iff I G edgeSeq _ e').mpr ⟨isSeedEdge_mem_edgeSet hs, Or.inr ⟨hs, rfl⟩⟩

end

section
variable {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}

theorem mem_of_contractedInEdge_eq_some {B : ContractedVert I G edgeSeq}
    {e' : Sym2 (ContractedVert I G edgeSeq)} (h : contractedInEdge I G edgeSeq B = some e') :
    e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet ∧ B ∈ e' := by
  obtain ⟨he', hcond⟩ := (contractedInEdge_eq_some_iff I G edgeSeq B e').mp h
  exact ⟨he', by rcases hcond with rfl | ⟨_, rfl⟩ <;>
    [exact seedOrExtEndpoint_mem I G edgeSeq e'; exact otherEndpoint_mem I G edgeSeq e']⟩

theorem seedOrExtEndpoint_eq_of_contractedInEdge_extension {B : ContractedVert I G edgeSeq}
    {e' : Sym2 (ContractedVert I G edgeSeq)} (h : contractedInEdge I G edgeSeq B = some e')
    (hext : IsExtensionEdge I G edgeSeq e') : seedOrExtEndpoint I G edgeSeq e' = B := by
  obtain ⟨_, h1 | ⟨hs, _⟩⟩ := (contractedInEdge_eq_some_iff I G edgeSeq B e').mp h
  · exact h1
  · exact absurd ⟨hs, hext⟩ (not_isSeedEdge_and_isExtensionEdge I G edgeSeq e')

/-- Distinct vertices share `contractedInEdge` ONLY when that edge is a seed edge
(`TreeCover.tex:436`). -/
theorem isSeedEdge_of_contractedInEdge_eq {B₁ B₂ : ContractedVert I G edgeSeq}
    {e' : Sym2 (ContractedVert I G edgeSeq)} (hne : B₁ ≠ B₂)
    (h₁ : contractedInEdge I G edgeSeq B₁ = some e')
    (h₂ : contractedInEdge I G edgeSeq B₂ = some e') : IsSeedEdge I G edgeSeq e' := by
  obtain ⟨_, h1⟩ := (contractedInEdge_eq_some_iff I G edgeSeq B₁ e').mp h₁
  obtain ⟨_, h2⟩ := (contractedInEdge_eq_some_iff I G edgeSeq B₂ e').mp h₂
  rcases h1 with rfl | ⟨hs, _⟩ <;> rcases h2 with h2' | ⟨hs, _⟩ <;>
    first | exact absurd h2' hne | exact hs

end

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- For an extension edge `e'`, `contractedInEdge (otherEndpoint e')` exists and has strictly
smaller index than `e'` (`TreeCover.tex:432-435`). -/
theorem contractedInEdge_otherEndpoint_edgePos_lt {e' : Sym2 (ContractedVert I G edgeSeq)}
    (hext : IsExtensionEdge I G edgeSeq e') :
    ∃ f' : Sym2 (ContractedVert I G edgeSeq),
      contractedInEdge I G edgeSeq (otherEndpoint I G edgeSeq e') = some f' ∧
        contractedEdgePos I G edgeSeq f' < contractedEdgePos I G edgeSeq e' := by
  classical
  let G' := contractedSupportGraph I G edgeSeq; let B := otherEndpoint I G edgeSeq e'
  have he' : e' ∈ G'.edgeSet := isExtensionEdge_mem_edgeSet hext
  have hadj : G'.Adj B (seedOrExtEndpoint I G edgeSeq e') := by
    rw [← SimpleGraph.mem_edgeSet, Sym2.eq_swap, mk_seedOrExtEndpoint_otherEndpoint]; exact he'
  obtain ⟨f', hf'eq⟩ := Option.isSome_iff_exists.mp
    ((contractedInEdge_isSome_iff_exists_adj I G edgeSeq B).mpr ⟨_, hadj⟩)
  refine ⟨f', hf'eq, ?_⟩
  obtain ⟨hf'mem, hcond⟩ := (contractedInEdge_eq_some_iff I G edgeSeq B f').mp hf'eq
  have hf'_ne : f' ≠ e' := fun hfe ↦ by
    rw [hfe] at hcond
    rcases hcond with h1 | ⟨hs, _⟩
    · exact seedOrExtEndpoint_ne_otherEndpoint he' h1
    · exact not_isSeedEdge_and_isExtensionEdge I G edgeSeq e' ⟨hs, hext⟩
  rcases isSeedEdge_or_isExtensionEdge hf'mem with hsf' | hextf'
  · let C := G'.connectedComponentMk B
    have he'_C : e' ∈ inducedEdges G' (componentVerts G' C) :=
      mem_inducedEdges_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he', fun X hX ↦ by
        rw [mem_componentVerts_iff]
        rw [← mk_seedOrExtEndpoint_otherEndpoint I G edgeSeq e', Sym2.mem_iff] at hX
        rcases hX with rfl | rfl
        · exact SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
        · rfl⟩
    have hf'_C : f' ∈ inducedEdges G' (componentVerts G' C) :=
      mem_inducedEdges_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hf'mem, fun X hX ↦ by
        rw [mem_componentVerts_iff]
        rcases eq_or_ne X B with rfl | hneXB
        · rfl
        · have hs_f' : f' = s(B, X) :=
            (Sym2.mem_and_mem_iff hneXB.symm).mp ⟨(mem_of_contractedInEdge_eq_some hf'eq).2, hX⟩
          rw [hs_f', SimpleGraph.mem_edgeSet] at hf'mem
          exact SimpleGraph.ConnectedComponent.eq.mpr hf'mem.symm.reachable⟩
    exact lt_of_le_of_ne (seedEdge_min_edgePos_of_component I G edgeSeq hf'_C hsf' he'_C)
      fun h ↦ hf'_ne (contractedEdgePos_injOn I G edgeSeq hf'mem he' h)
  · have hBf' := seedOrExtEndpoint_eq_of_contractedInEdge_extension hf'eq hextf'
    let i := contractedEdgeIndex I G edgeSeq ⟨e', he'⟩
    let j := contractedEdgeIndex I G edgeSeq ⟨f', hf'mem⟩
    obtain ⟨A₂, hA₂h, _, _, _, _, _, hsub⟩ := isExtensionEdge_hit_spec hext
    have hBp : B.1 ∈ (algoState I G edgeSeq j.castSucc).part :=
      hBf' ▸ (mem_algoHit_iff.mp (seedOrExtEndpoint_mem_algoHit hf'mem)).1
    have hj_lt_i : j.1 < i.1 := by
      by_contra hle; obtain ⟨w, hw⟩ := mem_tightBlocks_nonempty B.2
      exact hsub.2 (coarsening_subset_of_mem (show i.castSucc ≤ j.castSucc from
        Nat.le_of_not_lt hle) (mem_algoHit_iff.mp hA₂h).1 hBp (hsub.1 hw) hw)
    rwa [contractedEdgePos_apply I G edgeSeq hf'mem, contractedEdgePos_apply I G edgeSeq he']

/-- Filler-edge specification (`TreeCover.tex:431-436`): if `e'` minimizes `contractedEdgePos`
on `E(G'_x[S'])` and is not a seed edge, `contractedInEdge (otherEndpoint e')` lies outside
`E(G'_x[S'])`. -/
theorem fillerEdge_spec_of_min_edgePos [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {S' : Finset (ContractedVert I G edgeSeq)} {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S')
    (hmin : ∀ g' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S',
      contractedEdgePos I G edgeSeq e' ≤ contractedEdgePos I G edgeSeq g')
    (hnot_seed : ¬ IsSeedEdge I G edgeSeq e') :
    ∃ f' : Sym2 (ContractedVert I G edgeSeq),
      contractedInEdge I G edgeSeq (otherEndpoint I G edgeSeq e') = some f' ∧
        f' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset ∧
        otherEndpoint I G edgeSeq e' ∈ f' ∧
        contractedEdgePos I G edgeSeq f' < contractedEdgePos I G edgeSeq e' ∧
        f' ∉ inducedEdges (contractedSupportGraph I G edgeSeq) S' := by
  obtain ⟨f', hf'eq, hf'lt⟩ := contractedInEdge_otherEndpoint_edgePos_lt I G edgeSeq
    ((isSeedEdge_or_isExtensionEdge (mem_edgeSet_ind he')).resolve_left hnot_seed)
  obtain ⟨hf'mem, hBmem⟩ := mem_of_contractedInEdge_eq_some hf'eq
  exact ⟨f', hf'eq, SimpleGraph.mem_edgeFinset.mpr hf'mem, hBmem, hf'lt,
    fun hf'S ↦ absurd hf'lt (not_lt_of_ge (hmin f' hf'S))⟩

/-- Rounded-subtree vertex decomposition (`TreeCover.tex:427,432`). -/
theorem subtree_verts_eq_insert_otherEndpoint
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {S' : Finset (ContractedVert I G edgeSeq)}
    (hS' : ((contractedSupportGraph I G edgeSeq).induce (S' : Set _)).IsTree)
    {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S')
    (hmin : ∀ g' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S',
      contractedEdgePos I G edgeSeq e' ≤ contractedEdgePos I G edgeSeq g') :
    otherEndpoint I G edgeSeq e' ∉
        (inducedEdges (contractedSupportGraph I G edgeSeq) S').image
          (seedOrExtEndpoint I G edgeSeq) ∧
      S' = insert (otherEndpoint I G edgeSeq e')
        ((inducedEdges (contractedSupportGraph I G edgeSeq) S').image
          (seedOrExtEndpoint I G edgeSeq)) ∧
      ∑ B ∈ S', contractedLoad I G edgeSeq B =
        contractedLoad I G edgeSeq (otherEndpoint I G edgeSeq e') +
          ∑ g' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S',
            contractedLoad I G edgeSeq (seedOrExtEndpoint I G edgeSeq g') := by
  let G' := contractedSupportGraph I G edgeSeq; let E' := inducedEdges G' S'
  have hnot : otherEndpoint I G edgeSeq e' ∉ E'.image (seedOrExtEndpoint I G edgeSeq) := by
    intro hm; obtain ⟨g', hg', heq⟩ := Finset.mem_image.mp hm
    have hg'm := mem_edgeSet_ind hg'
    rcases isSeedEdge_or_isExtensionEdge (mem_edgeSet_ind he') with hs | hext
    · exact otherEndpoint_ne_seedOrExtEndpoint_of_isSeedEdge hs hg'm heq.symm
    · obtain ⟨f', hf'eq, hf'lt⟩ := contractedInEdge_otherEndpoint_edgePos_lt I G edgeSeq hext
      have hg'eq : contractedInEdge I G edgeSeq (otherEndpoint I G edgeSeq e') = some g' :=
        heq ▸ contractedInEdge_seedOrExtEndpoint I G edgeSeq hg'm
      rw [Option.some.inj (hf'eq.symm.trans hg'eq)] at hf'lt
      exact absurd hf'lt (not_lt_of_ge (hmin g' hg'))
  let T := insert (otherEndpoint I G edgeSeq e') (E'.image (seedOrExtEndpoint I G edgeSeq))
  have hT_sub : T ⊆ S' := fun X hX ↦ by
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact (mem_inducedEdges_iff.mp he').2 _ (otherEndpoint_mem I G edgeSeq e')
    · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hX'
      exact (mem_inducedEdges_iff.mp hg').2 _ (seedOrExtEndpoint_mem I G edgeSeq g')
  have hinj : Set.InjOn (seedOrExtEndpoint I G edgeSeq) (E' : Set _) := fun g₁ h₁ g₂ h₂ heq ↦
    seedOrExtEndpoint_injective (mem_edgeSet_ind h₁) (mem_edgeSet_ind h₂) heq
  have hT_card : T.card = S'.card := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
      card_inducedEdges_add_one_of_isTree G' hS']
  have hSeq : S' = T := (Finset.eq_of_subset_of_card_le hT_sub hT_card.symm.le).symm
  refine ⟨hnot, hSeq, ?_⟩; conv_lhs => rw [hSeq]; rw [Finset.sum_insert hnot, Finset.sum_image hinj]

end

end ComponentObservationAndInEdge

end Papers.arxiv_2404_10638

end
