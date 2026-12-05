/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Xiangyu Ren, Suijie Wang,
   "Counting Flows of $b$-compatible Graphs", arXiv:2409.09634,
   https://arxiv.org/abs/2409.09634, DOI: https://doi.org/10.1016/j.aam.2025.102901. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09634.CountingFormula

import PaperLib.Combinatorics.Graph.CycleMatroid
import PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic

/-!
# Generalized Broken Bond Theorem and Group Connectivity (Section 3)

Formalization of Section 3 and Theorem 1.5 of Fu, Ren, and Wang,
*Counting Flows of $b$-compatible Graphs* (`arXiv:2409.09634`):

* `IsBCompatibleSub.of_subset` (**Lemma 3.1**, `Inclusion`): downward inheritance of
  `b`-compatibility under edge-subset inclusion.
* `isBCompatibleSub_insert_of_isBCompatibleBond` (**Lemma 3.2**, `No-Broken-Bond`): adding the
  maximal edge of a `b`-compatible bond whose broken bond lies in `S` preserves `b`-compatibility.
* `compatiblePoly_eq_sum_nbbCount`, `nowhereZeroFlowCountAt_eq_sum_nbbCount` (**Lemma 3.3**,
  `NBB-Theorem0`): signless coefficient expansion via broken-bond pairing involution.
* `assigningPoly_eq_sum_nbbCount`, `assigningCoeff_eq_nbbCount`,
  `isAssigningPoly_coeff_eq_nbbCount` (**Theorem 1.5**, `NBB-Theorem`): combinatorial
  interpretation of `a_i(G, \alpha)` in terms of `b`-compatible broken-bond-free subsets.
* `assigningCoeff_zero_eq_brokenBondFreeCount`, `brokenBondFree_equiv_spanningSubgraph`
  (**Broken Bond Theorem**): specialization `b = 0` to classical flow polynomials.
* `forall_not_isBridge_of_isGroupConnected`, `nbbCount_zero_eq_one_of_bridgeless`,
  `exists_threshold_isGroupConnected_of_connected_bridgeless`,
  `isGroupConnected_of_card_eq` (**Corollary 3.5**, `Group-Connectivity`): 2-edge-connectedness
  and large-group connectivity applications.
-/

public section

namespace Papers.arxiv_2409_09634

open Finset Graph Set
open scoped Graph

universe u v w w'

/-! ### Lemma 3.1 (`Inclusion`) and No-Bond Cyclomatic Rank Formulas -/

section InclusionAndCyclomatic

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Lemma 3.1 (`Inclusion`)**: if `S₁ ⊆ S₂ ⊆ E(G)` and `G - S₂` is `b`-compatible, then
`G - S₁` is also `b`-compatible. -/
theorem IsBCompatibleSub.of_subset [Finite V(G)] {A : Type w} [AddCommMonoid A]
    {b : V(G) → A} {S₁ S₂ : Finset E(G)} (h₁₂ : S₁ ⊆ S₂) (h₂ : IsBCompatibleSub G b S₂) :
    IsBCompatibleSub G b S₁ := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite V(deleteEdgeFinset G S₁)
  let _ := Fintype.ofFinite V(deleteEdgeFinset G S₂)
  classical
  rw [isBCompatibleSub_def] at h₂ ⊢
  exact h₂.of_isSpanningSubgraph ⟨deleteEdgeFinset_anti_right G h₁₂, by simp⟩

theorem not_isBond_subset_of_nbb [Finite V(G)] [LinearOrder E(G)] {A : Type w}
    [AddCommMonoid A] {b : V(G) → A} {S : Finset E(G)} (hS : IsBCompatibleSub G b S)
    (hnbb : ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S) :
    ∀ F : Finset E(G), G.IsBond (toEdgeSet G F) → ¬ F ⊆ S := by
  intro F hF hFS
  have hFcompat : IsBCompatibleBond G b F :=
    (isBCompatibleBond_def b F).mpr ⟨hF, hS.of_subset hFS⟩
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hF.nonempty
    obtain ⟨hxE, hmem⟩ := mem_toEdgeSet_iff.mp hx
    exact ⟨⟨x, hxE⟩, hmem⟩
  let eF : E(G) := F.max' hFne
  have heF_mem : eF ∈ F := F.max'_mem hFne
  have heF_max : ∀ x ∈ F, x ≤ eF := fun x hx ↦ F.le_max' x hx
  have hB : IsBCompatibleBrokenBond G b (F.erase eF) :=
    (isBCompatibleBrokenBond_def b (F.erase eF)).mpr ⟨F, eF, hFcompat, heF_mem, heF_max, rfl⟩
  exact hnbb (F.erase eF) hB ((Finset.erase_subset eF F).trans hFS)

theorem bondMatroid_indep_of_forall_not_isBond [Finite E(G)] {S : Finset E(G)}
    (hnb : ∀ F : Finset E(G), G.IsBond (toEdgeSet G F) → ¬ F ⊆ S) :
    G.bondMatroid.Indep (toEdgeSet G S) := by
  have hsubE : toEdgeSet G S ⊆ G.bondMatroid.E := by
    rw [G.bondMatroid_ground]
    exact toEdgeSet_subset_edgeSet G S
  by_contra hnot
  have hdep : G.bondMatroid.Dep (toEdgeSet G S) := Matroid.dep_iff.mpr ⟨hnot, hsubE⟩
  obtain ⟨⟨B, hBS, hBcir⟩, _⟩ := Matroid.dep_iff_superset_isCircuit'.mp hdep
  have hBbond : G.IsBond B := G.bondMatroid_isCircuit_iff.mp hBcir
  have hBsubE : B ⊆ E(G) := hBbond.subset
  have hFsubS : toEdgeFinset G B ⊆ S := fun e he ↦
    (coe_mem_toEdgeSet_iff (G := G) e).mp (hBS (mem_toEdgeFinset_iff.mp he))
  have hFbond : G.IsBond (toEdgeSet G (toEdgeFinset G B)) := by
    rwa [toEdgeSet_toEdgeFinset hBsubE]
  exact hnb (toEdgeFinset G B) hFbond hFsubS

theorem card_le_cyclomaticNumber_of_bondMatroid_indep [Finite V(G)] [Finite E(G)]
    {S : Finset E(G)} (hind : G.bondMatroid.Indep (toEdgeSet G S)) :
    S.card ≤ G.cyclomaticNumber := by
  rw [← G.bondMatroid_rank_eq, ← ncard_toEdgeSet G S, ← hind.rk_eq_ncard]
  exact G.bondMatroid.rk_le_rank (toEdgeSet G S)

theorem componentCount_deleteEdgeFinset_eq_of_bondMatroid_indep
    {S : Finset E(G)} (hind : G.bondMatroid.Indep (toEdgeSet G S)) :
    (deleteEdgeFinset G S).componentCount = G.componentCount := by
  have hreach := G.bondMatroid_indep_iff.mp hind |>.2
  let f : (deleteEdgeFinset G S).ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.mapOfLE (deleteEdgeFinset_le G S)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro C₁ C₂ hC
      obtain ⟨x₁, hx₁⟩ := C₁.property.nonempty
      obtain ⟨x₂, hx₂⟩ := C₂.property.nonempty
      have hx₁H : x₁ ∈ V(deleteEdgeFinset G S) := C₁.property.le.vertexSet_mono hx₁
      have hx₂H : x₂ ∈ V(deleteEdgeFinset G S) := C₂.property.le.vertexSet_mono hx₂
      have hx₁C : x₁ ∈ V((f C₁).1) := C₁.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G S) hx₁
      have hx₂C : x₂ ∈ V((f C₁).1) := hC ▸ C₂.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G S) hx₂
      have hGreach : G.Reachable x₁ x₂ :=
        ((f C₁).property.connected.reachable hx₁C hx₂C).mono (f C₁).property.le
      have hHreach : (deleteEdgeFinset G S).Reachable x₁ x₂ := by
        rw [deleteEdgeFinset_def]
        exact (hreach (x := x₁) (y := x₂)).mpr hGreach
      rw [C₁.eq_connectedComponentOf hx₁, C₂.eq_connectedComponentOf hx₂,
        (deleteEdgeFinset G S).connectedComponentOf_eq_connectedComponentOf_iff hx₁H hx₂H]
      exact hHreach
    · intro C
      obtain ⟨x, hx⟩ := C.property.nonempty
      have hxG : x ∈ V(G) := C.property.le.vertexSet_mono hx
      have hxH : x ∈ V(deleteEdgeFinset G S) := by rw [vertexSet_deleteEdgeFinset]; exact hxG
      refine ⟨(deleteEdgeFinset G S).connectedComponentOf x hxH, ?_⟩
      dsimp only [f]
      rw [ConnectedComponent.mapOfLE_connectedComponentOf]
      exact (C.eq_connectedComponentOf hx).symm
  rw [componentCount_def, componentCount_def]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

theorem cyclomaticNumber_deleteEdgeFinset_eq_of_bondMatroid_indep [Finite V(G)] [Finite E(G)]
    {S : Finset E(G)} (hind : G.bondMatroid.Indep (toEdgeSet G S)) :
    (deleteEdgeFinset G S).cyclomaticNumber = G.cyclomaticNumber - S.card := by
  have hcomp := componentCount_deleteEdgeFinset_eq_of_bondMatroid_indep hind
  have hle := card_le_cyclomaticNumber_of_bondMatroid_indep hind
  have h1 := (deleteEdgeFinset G S).ncard_vertexSet_add_cyclomaticNumber
  have h2 := G.ncard_vertexSet_add_cyclomaticNumber
  have hE : E(deleteEdgeFinset G S).ncard + S.card = E(G).ncard := by
    rw [edgeSet_deleteEdgeFinset, ← ncard_toEdgeSet G S]
    exact Set.ncard_sdiff_add_ncard_of_subset (toEdgeSet_subset_edgeSet G S) (Set.toFinite _)
  rw [vertexSet_deleteEdgeFinset, hcomp] at h1
  omega

theorem cyclomaticNumber_deleteEdgeFinset_eq_of_nbb [Finite V(G)] [Finite E(G)]
    [LinearOrder E(G)] {A : Type w} [AddCommMonoid A] {b : V(G) → A} {S : Finset E(G)}
    (hS : IsBCompatibleSub G b S) (hnbb : ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S) :
    (deleteEdgeFinset G S).cyclomaticNumber = G.cyclomaticNumber - S.card :=
  cyclomaticNumber_deleteEdgeFinset_eq_of_bondMatroid_indep
    (bondMatroid_indep_of_forall_not_isBond (not_isBond_subset_of_nbb hS hnbb))

end InclusionAndCyclomatic

/-! ### Lemma 3.2 (`No-Broken-Bond`) -/

section NoBrokenBondLemma

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem edgeCut_deleteEdgeFinset_singleton [DecidableEq E(G)] {T : Set α}
    {F S : Finset E(G)} {eF : E(G)} (hT : G.edgeCut T = toEdgeSet G F) (heF : eF ∈ F)
    (hBS : F.erase eF ⊆ S) (heFS : eF ∉ S) :
    (deleteEdgeFinset G S).edgeCut T = {eF.1} := by
  classical
  rw [deleteEdgeFinset_def, edgeCut_deleteEdges, hT]
  ext x
  simp only [Set.mem_sdiff, mem_toEdgeSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hxE, hxF⟩, hxS⟩
    by_contra hne
    have hmem : (⟨x, hxE⟩ : E(G)) ∈ F.erase eF :=
      Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), hxF⟩
    exact hxS ⟨hxE, hBS hmem⟩
  · rintro rfl
    refine ⟨⟨eF.2, heF⟩, ?_⟩
    rintro ⟨_, heS⟩
    exact heFS heS

private theorem isBridge_deleteEdgeFinset_of_isEdgeCut [DecidableEq E(G)] {T : Set α}
    {F S : Finset E(G)} {eF : E(G)} (hT : G.edgeCut T = toEdgeSet G F) (heF : eF ∈ F)
    (hBS : F.erase eF ⊆ S) (heFS : eF ∉ S) : (deleteEdgeFinset G S).IsBridge eF.1 := by
  let H := deleteEdgeFinset G S
  have hHcut : H.edgeCut T = {eF.1} := edgeCut_deleteEdgeFinset_singleton hT heF hBS heFS
  have heH : eF.1 ∈ E(H) := by
    rw [edgeSet_deleteEdgeFinset, Set.mem_sdiff, coe_mem_toEdgeSet_iff]
    exact ⟨eF.2, heFS⟩
  obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet heH
  have hdel : (H.deleteEdges {eF.1}).edgeCut T = ∅ := by
    rw [edgeCut_deleteEdges, hHcut, Set.sdiff_self]
  have heCut : eF.1 ∈ H.edgeCut T := hHcut ▸ Set.mem_singleton eF.1
  rcases huv.mem_edgeCut_iff.mp heCut with ⟨huT, hvT⟩ | ⟨hvT, huT⟩
  · exact huv.isBridge_iff_not_reachable_deleteEdges.mpr
      (fun hr ↦ hvT (hr.mem_of_edgeCut_eq_empty hdel huT))
  · exact huv.symm.isBridge_iff_not_reachable_deleteEdges.mpr
      (fun hr ↦ huT (hr.mem_of_edgeCut_eq_empty hdel hvT))

/-- **Lemma 3.2 (`No-Broken-Bond`)**: if `F` is a `b`-compatible bond of `G`, `eF ∈ F`,
`F \ {eF} ⊆ S`, `eF ∉ S`, and `G - S` is `b`-compatible, then `G - S - eF` is `b`-compatible. -/
theorem isBCompatibleSub_insert_of_isBCompatibleBond [Finite V(G)] [DecidableEq E(G)]
    {A : Type w} [AddCommGroup A] {b : V(G) → A} {F S : Finset E(G)} {eF : E(G)}
    (hF : IsBCompatibleBond G b F) (heF : eF ∈ F) (hBS : F.erase eF ⊆ S)
    (hS : IsBCompatibleSub G b S) (heFS : eF ∉ S) :
    IsBCompatibleSub G b (insert eF S) := by
  let _ := Fintype.ofFinite V(G); classical
  have hF' := (isBCompatibleBond_def b F).mp hF
  obtain ⟨T, hT⟩ := isEdgeCut_iff.mp hF'.1.isEdgeCut
  let H := deleteEdgeFinset G S
  let H' := H.deleteEdges {eF.1}
  have hV_H : Finite V(H) := by rw [vertexSet_deleteEdgeFinset]; infer_instance
  have hV_H' : Finite V(H') := by rw [vertexSet_deleteEdges]; exact hV_H
  let _ := Fintype.ofFinite V(H); let _ := Fintype.ofFinite V(H')
  let _ := Fintype.ofFinite H.ConnectedComponent; let _ := Fintype.ofFinite H'.ConnectedComponent
  have hHcut : H.edgeCut T = {eF.1} := edgeCut_deleteEdgeFinset_singleton hT heF hBS heFS
  have hH'cut : H'.edgeCut T = ∅ := by
    dsimp only [H']; rw [edgeCut_deleteEdges, hHcut, Set.sdiff_self]
  have hbr : H.IsBridge eF.1 := isBridge_deleteEdgeFinset_of_isEdgeCut hT heF hBS heFS
  have heH : eF.1 ∈ E(H) := hbr.mem_edgeSet
  obtain ⟨u₀, v₀, hu₀v₀⟩ := H.exists_isLink_of_mem_edgeSet heH
  have hlink_cut : ∃ u v, H.IsLink eF.1 u v ∧ u ∈ T ∧ v ∉ T := by
    rcases hu₀v₀.mem_edgeCut_iff.mp (hHcut ▸ Set.mem_singleton eF.1) with h | h
    · exact ⟨u₀, v₀, hu₀v₀, h.1, h.2⟩
    · exact ⟨v₀, u₀, hu₀v₀.symm, h.1, h.2⟩
  obtain ⟨u, v, huv, huT, hvT⟩ := hlink_cut
  have huH : u ∈ V(H) := huv.left_mem
  have hvH : v ∈ V(H) := huv.right_mem
  have huH' : u ∈ V(H') := by rw [vertexSet_deleteEdges]; exact huH
  have hvH' : v ∈ V(H') := by rw [vertexSet_deleteEdges]; exact hvH
  let C_H := H.connectedComponentOf u huH
  let D_u := H'.connectedComponentOf u huH'
  let D_v := H'.connectedComponentOf v hvH'
  have hvC_H : v ∈ V(C_H.1) :=
    (H.mem_vertexSet_connectedComponentOf_iff huH).mpr huv.reachable
  have hDu_sub : V(D_u.1) = {x ∈ V(C_H.1) | x ∈ T} := by
    ext x
    simp only [Set.mem_sep_iff]
    rw [H'.mem_vertexSet_connectedComponentOf_iff huH',
      H.mem_vertexSet_connectedComponentOf_iff huH]
    constructor
    · intro hrx
      exact ⟨hrx.mono deleteEdges_le, hrx.mem_of_edgeCut_eq_empty hH'cut huT⟩
    · rintro ⟨hrx, hxT⟩
      rcases huv.reachable_deleteEdges_or_reachable_deleteEdges_or hrx.symm with h | h | hrv
      · exact h.symm
      · exact h.symm
      · have hrv' : H'.Reachable x v := hrv
        exact absurd (hrv'.mem_of_edgeCut_eq_empty hH'cut hxT) hvT
  have hDv_sub : V(D_v.1) = {x ∈ V(C_H.1) | x ∉ T} := by
    ext x
    simp only [Set.mem_sep_iff]
    rw [H'.mem_vertexSet_connectedComponentOf_iff hvH',
      H.mem_vertexSet_connectedComponentOf_iff huH]
    constructor
    · intro hrx
      refine ⟨huv.reachable.trans (hrx.mono deleteEdges_le), fun hxT ↦ ?_⟩
      exact hvT (hrx.symm.mem_of_edgeCut_eq_empty hH'cut hxT)
    · rintro ⟨hrx, hxT⟩
      have hvx : H.Reachable x v := hrx.symm.trans huv.reachable
      rcases huv.symm.reachable_deleteEdges_or_reachable_deleteEdges_or hvx with h | h | hru
      · exact h.symm
      · exact h.symm
      · have hru' : H'.Reachable x u := hru
        exact absurd (hru'.symm.mem_of_edgeCut_eq_empty hH'cut huT) hxT
  have hK_const : ∀ K : H.ConnectedComponent, K ≠ C_H →
      (∀ x ∈ V(K.1), x ∈ T) ∨ (∀ x ∈ V(K.1), x ∉ T) := fun K hK ↦ by
    have hKedge : K.1.edgeCut T = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨a, b, hab, haT, hbT⟩ := mem_edgeCut_iff.mp he
      have habH : H.IsLink e a b := hab.mono K.property.le
      have heCut : e ∈ H.edgeCut T := mem_edgeCut_iff.mpr ⟨a, b, habH, haT, hbT⟩
      have heq : e = eF.1 := Set.mem_singleton_iff.mp (hHcut ▸ heCut)
      rw [heq] at habH
      rcases habH.eq_and_eq_or_eq_and_eq huv with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hK (ConnectedComponent.eq_of_mem_of_mem hab.left_mem
          (H.mem_vertexSet_connectedComponentOf_self huH))
      · exact hK (ConnectedComponent.eq_of_mem_of_mem hab.right_mem
          (H.mem_vertexSet_connectedComponentOf_self huH))
    obtain ⟨k₀, hk₀⟩ := K.property.nonempty
    by_cases hk₀T : k₀ ∈ T
    · exact Or.inl fun y hy ↦
        (K.property.connected.reachable hk₀ hy).mem_of_edgeCut_eq_empty hKedge hk₀T
    · exact Or.inr fun y hy hyT ↦
        hk₀T ((K.property.connected.reachable hy hk₀).mem_of_edgeCut_eq_empty hKedge hyT)
  have hT_sum : (∑ w : V(G) with w.1 ∈ T, b w) = 0 := by
    let HF := deleteEdgeFinset G F
    have hV_HF : Finite V(HF) := by rw [vertexSet_deleteEdgeFinset]; infer_instance
    let _ := Fintype.ofFinite V(HF); let _ := Fintype.ofFinite HF.ConnectedComponent
    have hHFcut : HF.edgeCut T = ∅ := by
      dsimp only [HF]
      rw [deleteEdgeFinset_def, edgeCut_deleteEdges, hT, Set.sdiff_self]
    let compsF := Finset.univ.filter fun C : HF.ConnectedComponent ↦ ∃ w ∈ V(C.1), w ∈ T
    have hsubF : ∀ C ∈ compsF, V(C.1) ⊆ T := fun C hC x hx ↦ by
      obtain ⟨_, y, hyC, hyT⟩ := Finset.mem_filter.mp hC
      exact ((C.property.connected.reachable hyC hx).mono C.property.le).mem_of_edgeCut_eq_empty
        hHFcut hyT
    have hpartF : (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ T) =
        compsF.biUnion fun C ↦ Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(C.1) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, compsF]
      constructor
      · intro hwT
        have hwHF : w.1 ∈ V(HF) := by rw [vertexSet_deleteEdgeFinset]; exact w.2
        exact ⟨HF.connectedComponentOf w.1 hwHF,
          ⟨w.1, HF.mem_vertexSet_connectedComponentOf_self hwHF, hwT⟩,
          HF.mem_vertexSet_connectedComponentOf_self hwHF⟩
      · rintro ⟨C, hC, hwC⟩
        exact hsubF C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩) hwC
    have hdisjF : (compsF : Set HF.ConnectedComponent).PairwiseDisjoint
        fun C ↦ Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(C.1) := by
      intro C₁ _ C₂ _ hne
      exact Finset.disjoint_filter.mpr fun w _ h₁ h₂ ↦
        hne (ConnectedComponent.eq_of_mem_of_mem h₁ h₂)
    rw [hpartF, Finset.sum_biUnion hdisjF]
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    let eVF : V(HF) ≃ V(G) :=
      ⟨fun w ↦ ⟨w.1, (deleteEdgeFinset_le G F).vertexSet_mono w.2⟩,
       fun w ↦ ⟨w.1, by rw [vertexSet_deleteEdgeFinset]; exact w.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsumC : (∑ w : V(G) with w.1 ∈ V(C.1), b w) =
        ∑ w : V(HF) with w.1 ∈ V(C.1),
          b ⟨w.1, (deleteEdgeFinset_le G F).vertexSet_mono w.2⟩ :=
      (Finset.sum_equiv eVF (fun w ↦ by simp [eVF]) (fun _ _ ↦ rfl)).symm
    rw [hsumC]
    exact (HF.isLocallyZeroSum_def _).mp ((isBCompatibleSub_def b F).mp hF'.2) C
  let eVH : V(H) ≃ V(G) :=
    ⟨fun w ↦ ⟨w.1, (deleteEdgeFinset_le G S).vertexSet_mono w.2⟩,
     fun w ↦ ⟨w.1, by rw [vertexSet_deleteEdgeFinset]; exact w.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_H : ∀ K : H.ConnectedComponent, (∑ w : V(G) with w.1 ∈ V(K.1), b w) = 0 := fun K ↦ by
    have hsumK : (∑ w : V(G) with w.1 ∈ V(K.1), b w) =
        ∑ w : V(H) with w.1 ∈ V(K.1),
          b ⟨w.1, (deleteEdgeFinset_le G S).vertexSet_mono w.2⟩ :=
      (Finset.sum_equiv eVH (fun w ↦ by simp [eVH]) (fun _ _ ↦ rfl)).symm
    rw [hsumK]
    exact (H.isLocallyZeroSum_def _).mp ((isBCompatibleSub_def b S).mp hS) K
  let compsT := Finset.univ.filter fun K : H.ConnectedComponent ↦ K ≠ C_H ∧ ∃ x ∈ V(K.1), x ∈ T
  have hpart_T : (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ T) =
      (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(D_u.1)) ∪
        compsT.biUnion fun K ↦ Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(K.1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, compsT]
    constructor
    · intro hwT
      have hwH : w.1 ∈ V(H) := by rw [vertexSet_deleteEdgeFinset]; exact w.2
      let K := H.connectedComponentOf w.1 hwH
      have hwK : w.1 ∈ V(K.1) := H.mem_vertexSet_connectedComponentOf_self hwH
      by_cases hKC : K = C_H
      · exact Or.inl (hDu_sub ▸ ⟨hKC ▸ hwK, hwT⟩)
      · exact Or.inr ⟨K, ⟨hKC, w.1, hwK, hwT⟩, hwK⟩
    · rintro (hwDu | ⟨K, ⟨hKC, x, hxK, hxT⟩, hwK⟩)
      · exact (hDu_sub ▸ hwDu).2
      · rcases hK_const K hKC with hsubT | hdisjT
        · exact hsubT w.1 hwK
        · exact absurd hxT (hdisjT x hxK)
  have hdisj_Du_K : Disjoint (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(D_u.1))
      (compsT.biUnion fun K ↦ Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(K.1)) := by
    rw [Finset.disjoint_biUnion_right]
    intro K hK
    have hKC : K ≠ C_H := (Finset.mem_filter.mp hK).2.1
    exact Finset.disjoint_filter.mpr fun w _ hwDu hwK ↦
      hKC (ConnectedComponent.eq_of_mem_of_mem hwK (hDu_sub ▸ hwDu).1)
  have hdisj_compsT : (compsT : Set H.ConnectedComponent).PairwiseDisjoint
      fun K ↦ Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(K.1) := by
    intro K₁ _ K₂ _ hne
    exact Finset.disjoint_filter.mpr fun w _ h₁ h₂ ↦
      hne (ConnectedComponent.eq_of_mem_of_mem h₁ h₂)
  rw [hpart_T, Finset.sum_union hdisj_Du_K, Finset.sum_biUnion hdisj_compsT] at hT_sum
  have hsum_compsT : (∑ K ∈ compsT, ∑ w : V(G) with w.1 ∈ V(K.1), b w) = 0 :=
    Finset.sum_eq_zero fun K _ ↦ hsum_H K
  rw [hsum_compsT, add_zero] at hT_sum
  have hsum_Dv : (∑ w : V(G) with w.1 ∈ V(D_v.1), b w) = 0 := by
    have hpart_CH : (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(C_H.1)) =
        (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(D_u.1)) ∪
          (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(D_v.1)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [hDu_sub, hDv_sub]
      constructor
      · intro hw; by_cases ht : w.1 ∈ T <;> [exact Or.inl ⟨hw, ht⟩; exact Or.inr ⟨hw, ht⟩]
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj_uv : Disjoint (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(D_u.1))
        (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(D_v.1)) := by
      refine Finset.disjoint_filter.mpr fun w _ hwu hwv ↦ ?_
      exact (hDv_sub ▸ hwv).2 (hDu_sub ▸ hwu).2
    have hsum_CH := hsum_H C_H
    rw [hpart_CH, Finset.sum_union hdisj_uv, hT_sum, zero_add] at hsum_CH
    exact hsum_CH
  have hH'_compat : H'.IsLocallyZeroSum (fun w : V(H') ↦
      b ⟨w.1, (deleteEdges_le.trans (deleteEdgeFinset_le G S)).vertexSet_mono w.2⟩) := by
    rw [H'.isLocallyZeroSum_def]
    intro D'
    let eVH' : V(H') ≃ V(G) :=
      ⟨fun w ↦ ⟨w.1, (deleteEdges_le.trans (deleteEdgeFinset_le G S)).vertexSet_mono w.2⟩,
       fun w ↦ ⟨w.1, by rw [vertexSet_deleteEdges, vertexSet_deleteEdgeFinset]; exact w.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsum_cast : (∑ w : V(H') with w.1 ∈ V(D'.1),
        b ⟨w.1, (deleteEdges_le.trans (deleteEdgeFinset_le G S)).vertexSet_mono w.2⟩) =
        ∑ w : V(G) with w.1 ∈ V(D'.1), b w :=
      Finset.sum_equiv eVH' (fun w ↦ by simp [eVH']) (fun _ _ ↦ rfl)
    rw [hsum_cast]
    let K := ConnectedComponent.mapOfLE (deleteEdges_le (G := H) (F := {eF.1})) D'
    by_cases hKC : K = C_H
    · obtain ⟨z, hzD'⟩ := D'.property.nonempty
      have hzCH : z ∈ V(C_H.1) := hKC ▸ D'.mem_vertexSet_mapOfLE deleteEdges_le hzD'
      by_cases hzT : z ∈ T
      · have hzDu : z ∈ V(D_u.1) := hDu_sub ▸ ⟨hzCH, hzT⟩
        have hD'eq : D' = D_u := ConnectedComponent.eq_of_mem_of_mem hzD' hzDu
        rw [hD'eq]; exact hT_sum
      · have hzDv : z ∈ V(D_v.1) := hDv_sub ▸ ⟨hzCH, hzT⟩
        have hD'eq : D' = D_v := ConnectedComponent.eq_of_mem_of_mem hzD' hzDv
        rw [hD'eq]; exact hsum_Dv
    · have hVD' : V(D'.1) = V(K.1) := by
        apply Set.Subset.antisymm
        · exact fun x hx ↦ D'.mem_vertexSet_mapOfLE deleteEdges_le hx
        · intro x hxK
          obtain ⟨z, hzD'⟩ := D'.property.nonempty
          have hzK : z ∈ V(K.1) := D'.mem_vertexSet_mapOfLE deleteEdges_le hzD'
          have hK_le_H' : K.1 ≤ H' := by
            refine ⟨fun y hy ↦ by rw [vertexSet_deleteEdges]; exact K.property.le.vertexSet_mono hy,
              fun e a b hab ↦ ?_⟩
            rw [deleteEdges_isLink]
            refine ⟨hab.mono K.property.le, fun heq ↦ ?_⟩
            rw [Set.mem_singleton_iff] at heq
            have habH : H.IsLink eF.1 a b := heq ▸ hab.mono K.property.le
            rcases habH.eq_and_eq_or_eq_and_eq huv with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hKC (ConnectedComponent.eq_of_mem_of_mem hab.left_mem
                (H.mem_vertexSet_connectedComponentOf_self huH))
            · exact hKC (ConnectedComponent.eq_of_mem_of_mem hab.right_mem
                (H.mem_vertexSet_connectedComponentOf_self huH))
          have hreach : H'.Reachable z x := (K.property.connected.reachable hzK hxK).mono hK_le_H'
          rw [D'.eq_connectedComponentOf hzD', H'.mem_vertexSet_connectedComponentOf_iff]
          exact hreach
      have hfilt_eq : (Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(D'.1)) =
          Finset.univ.filter fun w : V(G) ↦ w.1 ∈ V(K.1) := by
        ext w; simp [hVD']
      rw [hfilt_eq]
      exact hsum_H K
  have hcast : ∀ (G₁ G₂ : Graph α β) (hG : G₁ = G₂) [Finite V(G₁)] [Finite V(G₂)]
      (f₁ : V(G₁) → A) (f₂ : V(G₂) → A),
      (∀ w : V(G₁), f₁ w = f₂ ⟨w.1, hG ▸ w.2⟩) →
      G₁.IsLocallyZeroSum f₁ → G₂.IsLocallyZeroSum f₂ := by
    rintro G₁ _ rfl inst1 inst2 f₁ f₂ hf h1
    obtain rfl : inst1 = inst2 := Subsingleton.elim _ _
    have hf_eq : f₁ = f₂ := funext hf
    subst hf_eq; exact h1
  rw [isBCompatibleSub_def]
  exact hcast H' (deleteEdgeFinset G (insert eF S)) (deleteEdgeFinset_insert G eF S).symm _ _
    (fun _ ↦ rfl) hH'_compat

end NoBrokenBondLemma

/-! ### Lemma 3.3 (`NBB-Theorem0`), Theorem 1.5 (`NBB-Theorem`), and Broken Bond Corollary -/

section GeneralizedBrokenBond

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma toEdgeSet_singleton (e : E(G)) :
    toEdgeSet G {e} = {e.1} := by
  ext x
  simp only [mem_toEdgeSet_iff, Finset.mem_singleton, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, heq⟩ ↦ heq ▸ rfl, fun heq ↦ ⟨heq ▸ e.2, Subtype.ext heq⟩⟩

private lemma sum_eq_zero_of_involution {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (ιfn : ι → ι)
    (hmem : ∀ x ∈ s, ιfn x ∈ s) (hinv : ∀ x ∈ s, ιfn (ιfn x) = x)
    (hneg : ∀ x ∈ s, f x + f (ιfn x) = 0) :
    (∑ x ∈ s, f x) = 0 := by
  have hswap : (∑ x ∈ s, f (ιfn x)) = ∑ x ∈ s, f x :=
    Finset.sum_bij (fun x _ ↦ ιfn x) hmem
      (fun x₁ hx₁ x₂ hx₂ h ↦ by simpa [hinv x₁ hx₁, hinv x₂ hx₂] using congrArg ιfn h)
      (fun y hy ↦ ⟨ιfn y, hmem y hy, hinv y hy⟩)
      (fun _ _ ↦ rfl)
  have h2 : (∑ x ∈ s, f x) + (∑ x ∈ s, f x) = 0 := by
    nth_rw 2 [← hswap]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hneg
  ext k
  have hk : (∑ x ∈ s, f x).coeff k + (∑ x ∈ s, f x).coeff k = 0 := by
    simpa [Polynomial.coeff_add, Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial ℤ ↦ p.coeff k) h2
  rw [Polynomial.coeff_zero]
  linarith

private theorem compatiblePoly_eq_zero_of_empty_brokenBond [Finite V(G)] [Finite E(G)]
    [LinearOrder E(G)] {A : Type w} [AddCommGroup A] {b : V(G) → A}
    (hempty : IsBCompatibleBrokenBond G b ∅) :
    compatiblePoly G b = 0 ∧ ∀ i : ℕ, nbbCount G b i = 0 := by
  obtain ⟨F, e₀, hF, he₀F, _, hFerase⟩ := (isBCompatibleBrokenBond_def b ∅).mp hempty
  have hFeq : F = {e₀} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hne
      have hx' : x ∈ F.erase e₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
      rw [← hFerase] at hx'
      exact Finset.notMem_empty x hx'
    · rintro rfl; exact he₀F
  let _ := Fintype.ofFinite E(G); classical
  have hnbb0 : ∀ i : ℕ, nbbCount G b i = 0 := fun i ↦ by
    rw [nbbCount_def]
    have : IsEmpty {S : Finset E(G) //
        S.card = i ∧ IsBCompatibleSub G b S ∧ ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S} :=
      ⟨fun S ↦ S.2.2.2 ∅ hempty (Finset.empty_subset _)⟩
    exact Nat.card_of_isEmpty
  refine ⟨?_, hnbb0⟩
  have hF_sing : IsBCompatibleBond G b {e₀} := hFeq ▸ hF
  have hbrG : G.IsBridge e₀.1 := G.isBond_singleton_iff_isBridge.mp (by
    rw [← toEdgeSet_singleton e₀]
    exact ((isBCompatibleBond_def b {e₀}).mp hF_sing).1)
  have hcompat_eq := compatiblePoly_eq_sum (G := G) b
  rw [hcompat_eq]
  let compatSets := (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b)
  let toggle : Finset E(G) → Finset E(G) := fun S ↦
    if e₀ ∈ S then S.erase e₀ else insert e₀ S
  refine sum_eq_zero_of_involution compatSets
    (fun S ↦ (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber)
    toggle ?_ ?_ ?_
  · intro S hS
    have hSc := (Finset.mem_filter.mp hS).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [toggle]
    split_ifs with he
    · exact hSc.of_subset (Finset.erase_subset e₀ S)
    · refine isBCompatibleSub_insert_of_isBCompatibleBond hF_sing (Finset.mem_singleton_self e₀)
        ?_ hSc he
      simp
  · intro S _
    dsimp only [toggle]
    by_cases he : e₀ ∈ S
    · simp [he]
    · simp [he]
  · intro S _
    have hcyc_and_card :
        (deleteEdgeFinset G (toggle S)).cyclomaticNumber = (deleteEdgeFinset G S).cyclomaticNumber ∧
          (-1 : Polynomial ℤ) ^ (toggle S).card = - (-1 : Polynomial ℤ) ^ S.card := by
      dsimp only [toggle]
      by_cases he : e₀ ∈ S
      · simp only [he, ↓reduceIte]
        have he_mem : e₀.1 ∈ E(deleteEdgeFinset G (S.erase e₀)) := by
          rw [edgeSet_deleteEdgeFinset, Set.mem_sdiff, coe_mem_toEdgeSet_iff]
          exact ⟨e₀.2, Finset.notMem_erase e₀ S⟩
        have hbr : (deleteEdgeFinset G (S.erase e₀)).IsBridge e₀.1 :=
          hbrG.anti_of_mem (deleteEdgeFinset_le G (S.erase e₀)) he_mem
        rw [deleteEdgeFinset_erase G he, hbr.cyclomaticNumber_deleteEdges,
          Finset.card_erase_of_mem he]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e₀, he⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, Nat.succ_sub_one, pow_succ]
        constructor <;> ring
      · simp only [he, ↓reduceIte]
        have he_mem : e₀.1 ∈ E(deleteEdgeFinset G S) := by
          rw [edgeSet_deleteEdgeFinset, Set.mem_sdiff, coe_mem_toEdgeSet_iff]
          exact ⟨e₀.2, he⟩
        have hbr : (deleteEdgeFinset G S).IsBridge e₀.1 :=
          hbrG.anti_of_mem (deleteEdgeFinset_le G S) he_mem
        rw [deleteEdgeFinset_insert, hbr.cyclomaticNumber_deleteEdges,
          Finset.card_insert_of_notMem he, pow_succ]
        constructor <;> ring
    rw [hcyc_and_card.1, hcyc_and_card.2]
    ring

private lemma compat_toggle_cyc_and_sign [Finite V(G)] [Finite E(G)] [DecidableEq E(G)]
    {F S : Finset E(G)} {eF : E(G)} (hF : G.IsBond (toEdgeSet G F)) (heF : eF ∈ F)
    (hBS : F.erase eF ⊆ S) :
    let toggleS := if eF ∈ S then S.erase eF else insert eF S
    (deleteEdgeFinset G toggleS).cyclomaticNumber = (deleteEdgeFinset G S).cyclomaticNumber ∧
      (-1 : Polynomial ℤ) ^ toggleS.card = -(-1 : Polynomial ℤ) ^ S.card := by
  intro toggleS
  obtain ⟨T, hT⟩ := isEdgeCut_iff.mp hF.isEdgeCut
  by_cases he : eF ∈ S
  · have hEq : toggleS = S.erase eF := ite_eq_left_iff.mpr fun h ↦ absurd he h
    rw [hEq]
    have hBS' : F.erase eF ⊆ S.erase eF := fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hBS hx⟩
    have heFS' : eF ∉ S.erase eF := Finset.notMem_erase eF S
    have hbr : (deleteEdgeFinset G (S.erase eF)).IsBridge eF.1 :=
      isBridge_deleteEdgeFinset_of_isEdgeCut hT heF hBS' heFS'
    rw [deleteEdgeFinset_erase G he, hbr.cyclomaticNumber_deleteEdges,
      Finset.card_erase_of_mem he]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨eF, he⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, Nat.succ_sub_one, pow_succ]
    constructor <;> ring
  · have hEq : toggleS = insert eF S := ite_eq_right_iff.mpr fun h ↦ absurd h he
    rw [hEq]
    have hbr : (deleteEdgeFinset G S).IsBridge eF.1 :=
      isBridge_deleteEdgeFinset_of_isEdgeCut hT heF hBS he
    rw [deleteEdgeFinset_insert, hbr.cyclomaticNumber_deleteEdges,
      Finset.card_insert_of_notMem he, pow_succ]
    constructor <;> ring

private lemma coeff_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.coeff_add, ih]

private lemma eval_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (x : ℤ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.eval_add, ih]

private noncomputable def pickMinByRank {ι : Type*} (rank : ι → ℕ) (dflt : ι) (s : Finset ι) :
    ι := by
  classical
  exact if h : s.Nonempty then (Finset.exists_min_image s rank h).choose else dflt

private lemma pickMinByRank_mem {ι : Type*} (rank : ι → ℕ) (dflt : ι) {s : Finset ι}
    (h : s.Nonempty) : pickMinByRank rank dflt s ∈ s := by
  classical
  dsimp only [pickMinByRank]
  rw [dite_eq_left h]
  exact (Finset.exists_min_image s rank h).choose_spec.1

private theorem sum_compatBB_eq_zero [Finite V(G)] [Fintype E(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommGroup A] (b : V(G) → A) (hempty : ¬ IsBCompatibleBrokenBond G b ∅)
    [DecidablePred (IsBCompatibleSub G b)]
    [DecidablePred fun S : Finset E(G) ↦ ∃ B, IsBCompatibleBrokenBond G b B ∧ B ⊆ S] :
    (∑ S ∈ ((Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b)).filter
        (fun S ↦ ∃ B, IsBCompatibleBrokenBond G b B ∧ B ⊆ S),
      (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber) =
      0 := by
  let _ := Fintype.ofFinite V(G)
  let compatSets := (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b)
  let compatBB := compatSets.filter fun S ↦ ∃ B, IsBCompatibleBrokenBond G b B ∧ B ⊆ S
  classical
  change (∑ S ∈ compatBB,
    (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber) = 0
  by_cases hcompat_empty : compatBB = ∅
  · rw [hcompat_empty, Finset.sum_empty]
  have hcompat_ne : compatBB.Nonempty := Finset.nonempty_iff_ne_empty.mpr hcompat_empty
  obtain ⟨S₀, hS₀⟩ := hcompat_ne
  obtain ⟨B₀, hB₀, _⟩ := (Finset.mem_filter.mp hS₀).2
  have hB₀ne : B₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hB₀)
  obtain ⟨e₀, _⟩ := hB₀ne
  let brokenBonds := (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleBrokenBond G b)
  have hBne : ∀ B ∈ brokenBonds, B.Nonempty := fun B hB ↦
    Finset.nonempty_iff_ne_empty.mpr fun hBe ↦ hempty (hBe ▸ (Finset.mem_filter.mp hB).2)
  let maxEdge : Finset E(G) → E(G) := fun B ↦ if hB : B.Nonempty then B.max' hB else e₀
  have hmax_mem : ∀ B ∈ brokenBonds, maxEdge B ∈ B := fun B hB ↦ by
    dsimp only [maxEdge]; rw [dite_eq_left (hBne B hB)]; exact Finset.max'_mem B (hBne B hB)
  have hle_max : ∀ B ∈ brokenBonds, ∀ x ∈ B, x ≤ maxEdge B := fun B hB x hx ↦ by
    dsimp only [maxEdge]; rw [dite_eq_left (hBne B hB)]; exact Finset.le_max' B x hx
  let bondOf : Finset E(G) → Finset E(G) := fun B ↦
    if h : IsBCompatibleBrokenBond G b B then ((isBCompatibleBrokenBond_def b B).mp h).choose else ∅
  let topOf : Finset E(G) → E(G) := fun B ↦
    if h : IsBCompatibleBrokenBond G b B then
      ((isBCompatibleBrokenBond_def b B).mp h).choose_spec.choose
    else e₀
  have hbondOf_spec : ∀ B, IsBCompatibleBrokenBond G b B →
      IsBCompatibleBond G b (bondOf B) ∧ topOf B ∈ bondOf B ∧
        (∀ x ∈ bondOf B, x ≤ topOf B) ∧ B = (bondOf B).erase (topOf B) := fun B hB ↦ by
    dsimp only [bondOf, topOf]
    simp_rw [dite_eq_left hB]
    obtain ⟨h1, h2, h3, h4⟩ := ((isBCompatibleBrokenBond_def b B).mp hB).choose_spec.choose_spec
    exact ⟨h1, h2, h3, by convert h4⟩
  have hmax_lt_top : ∀ B ∈ brokenBonds, maxEdge B < topOf B := fun B hB ↦ by
    obtain ⟨_, _, htop_max, hBeq⟩ := hbondOf_spec B (Finset.mem_filter.mp hB).2
    have hmem : maxEdge B ∈ (bondOf B).erase (topOf B) := hBeq ▸ hmax_mem B hB
    obtain ⟨hne, hmemF⟩ := Finset.mem_erase.mp hmem
    exact lt_of_le_of_ne (htop_max _ hmemF) hne
  let rankFn : Finset E(G) → ℕ := fun B ↦ (Fintype.equivFin (Finset E(G)) B).1
  let bbSub : Finset E(G) → Finset (Finset E(G)) := fun S ↦ brokenBonds.filter (· ⊆ S)
  let eMin : Finset E(G) → E(G) := fun S ↦
    if h : (bbSub S).Nonempty then ((bbSub S).image maxEdge).min' (h.image maxEdge) else e₀
  let bbMin : Finset E(G) → Finset (Finset E(G)) := fun S ↦
    (bbSub S).filter fun B ↦ maxEdge B = eMin S
  let chosenBB : Finset E(G) → Finset E(G) := fun S ↦ pickMinByRank rankFn ∅ (bbMin S)
  have heMin_le : ∀ S B, B ∈ bbSub S → eMin S ≤ maxEdge B := fun S B hB ↦ by
    have hne : (bbSub S).Nonempty := ⟨B, hB⟩
    dsimp only [eMin]
    rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem maxEdge hB)
  have hbbMin_ne : ∀ S, (bbSub S).Nonempty → (bbMin S).Nonempty := fun S hne ↦ by
    have him_ne : ((bbSub S).image maxEdge).Nonempty := hne.image maxEdge
    have hmem := Finset.min'_mem ((bbSub S).image maxEdge) him_ne
    obtain ⟨B, hB, hBeq⟩ := Finset.mem_image.mp hmem
    refine ⟨B, Finset.mem_filter.mpr ⟨hB, ?_⟩⟩
    dsimp only [eMin]
    rw [dite_eq_left hne]
    exact hBeq
  have hchosen_mem : ∀ S, (bbSub S).Nonempty → chosenBB S ∈ bbMin S := fun S hne ↦
    pickMinByRank_mem rankFn ∅ (hbbMin_ne S hne)
  let toggleEdge : Finset E(G) → E(G) := fun S ↦ topOf (chosenBB S)
  let ιfn : Finset E(G) → Finset E(G) := fun S ↦
    if toggleEdge S ∈ S then S.erase (toggleEdge S) else insert (toggleEdge S) S
  have hS_bbSub : ∀ S ∈ compatBB, (bbSub S).Nonempty := fun S hS ↦ by
    obtain ⟨B, hB, hBS⟩ := (Finset.mem_filter.mp hS).2
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, hBS⟩⟩
  have hbbMin_toggle : ∀ S ∈ compatBB, bbMin (ιfn S) = bbMin S := fun S hS ↦ by
    have hneS := hS_bbSub S hS
    let Bstar := chosenBB S
    let eStar := toggleEdge S
    have hBstar_min : Bstar ∈ bbMin S := hchosen_mem S hneS
    have hBstar_sub : Bstar ∈ bbSub S := (Finset.mem_filter.mp hBstar_min).1
    have hBstar_bb : Bstar ∈ brokenBonds := (Finset.mem_filter.mp hBstar_sub).1
    have hBstar_max : maxEdge Bstar = eMin S := (Finset.mem_filter.mp hBstar_min).2
    have heStar_gt : eMin S < eStar := hBstar_max ▸ hmax_lt_top Bstar hBstar_bb
    have hnotMem_le : ∀ B ∈ brokenBonds, maxEdge B ≤ eMin S → eStar ∉ B := fun B hB hle hm ↦
      absurd ((hle_max B hB eStar hm).trans hle) (not_le_of_gt heStar_gt)
    have hsub_iff : ∀ B ∈ brokenBonds, maxEdge B ≤ eMin S → (B ⊆ ιfn S ↔ B ⊆ S) := by
      intro B hB hle
      have hne_mem : eStar ∉ B := hnotMem_le B hB hle
      dsimp only [ιfn]
      change (B ⊆ if eStar ∈ S then S.erase eStar else insert eStar S) ↔ B ⊆ S
      split_ifs with heS
      · exact ⟨fun h ↦ h.trans (Finset.erase_subset eStar S),
          fun h x hx ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hne_mem (hEq ▸ hx), h hx⟩⟩
      · exact ⟨fun h x hx ↦ by
          rcases Finset.mem_insert.mp (h hx) with rfl | hxS
          · exact absurd hx hne_mem
          · exact hxS,
          fun h ↦ h.trans (Finset.subset_insert eStar S)⟩
    have hBstar_in_toggle : Bstar ∈ bbSub (ιfn S) := Finset.mem_filter.mpr
      ⟨hBstar_bb, (hsub_iff Bstar hBstar_bb (le_of_eq hBstar_max)).mpr
        (Finset.mem_filter.mp hBstar_sub).2⟩
    have heMin_toggle : eMin (ιfn S) = eMin S := by
      apply le_antisymm
      · exact (heMin_le (ιfn S) Bstar hBstar_in_toggle).trans (le_of_eq hBstar_max)
      · have hneT : (bbSub (ιfn S)).Nonempty := ⟨Bstar, hBstar_in_toggle⟩
        dsimp only [eMin]
        rw [dite_eq_left hneT]
        refine Finset.le_min' _ _ _ ?_
        intro e he
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hBbb, hBT⟩ := Finset.mem_filter.mp hB
        by_contra hlt
        rw [not_le] at hlt
        have hBS := (hsub_iff B hBbb (le_of_lt hlt)).mp hBT
        exact absurd (heMin_le S B (Finset.mem_filter.mpr ⟨hBbb, hBS⟩)) (not_le_of_gt hlt)
    ext B
    simp only [bbMin, bbSub, Finset.mem_filter, heMin_toggle]
    constructor
    · rintro ⟨⟨hBbb, hBT⟩, hmax⟩
      exact ⟨⟨hBbb, (hsub_iff B hBbb (le_of_eq hmax)).mp hBT⟩, hmax⟩
    · rintro ⟨⟨hBbb, hBS⟩, hmax⟩
      exact ⟨⟨hBbb, (hsub_iff B hBbb (le_of_eq hmax)).mpr hBS⟩, hmax⟩
  have htoggle_eq : ∀ S ∈ compatBB, toggleEdge (ιfn S) = toggleEdge S := fun S hS ↦ by
    have hmin : bbMin (ιfn S) = bbMin S := hbbMin_toggle S hS
    have hch : chosenBB (ιfn S) = chosenBB S := congrArg (pickMinByRank rankFn ∅) hmin
    exact congrArg topOf hch
  refine sum_eq_zero_of_involution compatBB
    (fun S ↦ (-1 : Polynomial ℤ) ^ S.card *
      Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber)
    ιfn ?_ ?_ ?_
  · intro S hS
    have hneS := hS_bbSub S hS
    have hS_compat : IsBCompatibleSub G b S :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    let Bstar := chosenBB S
    have hBstar_min : Bstar ∈ bbMin S := hchosen_mem S hneS
    have hBstar_sub : Bstar ∈ bbSub S := (Finset.mem_filter.mp hBstar_min).1
    have hBstar_bb : Bstar ∈ brokenBonds := (Finset.mem_filter.mp hBstar_sub).1
    have hBstar_S : Bstar ⊆ S := (Finset.mem_filter.mp hBstar_sub).2
    have hBstar_prop : IsBCompatibleBrokenBond G b Bstar := (Finset.mem_filter.mp hBstar_bb).2
    obtain ⟨hF_bond, he_mem, _, hBeq⟩ := hbondOf_spec Bstar hBstar_prop
    have hBstar_max : maxEdge Bstar = eMin S := (Finset.mem_filter.mp hBstar_min).2
    have he_not_Bstar : toggleEdge S ∉ Bstar := fun hm ↦
      absurd ((hle_max Bstar hBstar_bb _ hm).trans (le_of_eq hBstar_max))
        (not_le_of_gt (hBstar_max ▸ hmax_lt_top Bstar hBstar_bb))
    have hcompat_t : IsBCompatibleSub G b (ιfn S) := by
      dsimp only [ιfn]
      split_ifs with heS
      · exact hS_compat.of_subset (Finset.erase_subset _ S)
      · exact isBCompatibleSub_insert_of_isBCompatibleBond hF_bond he_mem (hBeq ▸ hBstar_S)
          hS_compat heS
    have hBstar_t : Bstar ⊆ ιfn S := by
      dsimp only [ιfn]
      split_ifs with heS
      · exact Finset.subset_erase.mpr ⟨hBstar_S, he_not_Bstar⟩
      · exact hBstar_S.trans (Finset.subset_insert _ S)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompat_t⟩, ⟨Bstar, hBstar_prop, hBstar_t⟩⟩
  · intro S hS
    have hteq := htoggle_eq S hS
    dsimp only [ιfn]
    rw [hteq]
    by_cases he : toggleEdge S ∈ S
    · simp [he]
    · simp [he]
  · intro S hS
    have hneS := hS_bbSub S hS
    let Bstar := chosenBB S
    have hBstar_min : Bstar ∈ bbMin S := hchosen_mem S hneS
    have hBstar_sub : Bstar ∈ bbSub S := (Finset.mem_filter.mp hBstar_min).1
    have hBstar_bb : Bstar ∈ brokenBonds := (Finset.mem_filter.mp hBstar_sub).1
    have hBstar_S : Bstar ⊆ S := (Finset.mem_filter.mp hBstar_sub).2
    obtain ⟨hF_bond, he_mem, _, hBeq⟩ := hbondOf_spec Bstar (Finset.mem_filter.mp hBstar_bb).2
    have hF_bond' := (isBCompatibleBond_def b (bondOf Bstar)).mp hF_bond
    have hcs := compat_toggle_cyc_and_sign hF_bond'.1 he_mem (hBeq ▸ hBstar_S)
    change ((-1 : Polynomial ℤ) ^ S.card *
        Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber) +
      ((-1 : Polynomial ℤ) ^ (ιfn S).card *
        Polynomial.X ^ (deleteEdgeFinset G (ιfn S)).cyclomaticNumber) = 0
    dsimp only [ιfn]
    rw [hcs.1, hcs.2]
    ring

/-- **Lemma 3.3 (`NBB-Theorem0`, polynomial form)**: for any finite multigraph `G` with a linear
order on `E(G)` and any vertex function `b : V(G) → A`,
`compatiblePoly G b = ∑_{i=0}^{m(G)} (-1)^i a_i(G, b) X^{m(G) - i}`. -/
theorem compatiblePoly_eq_sum_nbbCount [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommGroup A] (b : V(G) → A) :
    compatiblePoly G b =
      ∑ i ∈ Finset.range (G.cyclomaticNumber + 1),
        (-1 : Polynomial ℤ) ^ i * Polynomial.C (nbbCount G b i : ℤ) *
          Polynomial.X ^ (G.cyclomaticNumber - i) := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  by_cases hempty : IsBCompatibleBrokenBond G b ∅
  · obtain ⟨hpoly, hnbb⟩ := compatiblePoly_eq_zero_of_empty_brokenBond hempty
    rw [hpoly]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hnbb i]
  let compatSets := (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b)
  let compatNBB := compatSets.filter fun S ↦ ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S
  let compatBB := compatSets.filter fun S ↦ ∃ B, IsBCompatibleBrokenBond G b B ∧ B ⊆ S
  have hcompat_eq : compatiblePoly G b =
      ∑ S ∈ compatSets,
        (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber :=
    compatiblePoly_eq_sum G b
  have hsplit : (∑ S ∈ compatSets, (-1 : Polynomial ℤ) ^ S.card *
        Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber) =
      (∑ S ∈ compatNBB,
        (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber) +
      (∑ S ∈ compatBB,
        (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber) := by
    simpa [compatNBB, compatBB, not_exists, not_and] using
      (Finset.sum_filter_add_sum_filter_not compatSets
        (fun S ↦ ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S)
        (fun S ↦ (-1 : Polynomial ℤ) ^ S.card *
          Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber)).symm
  have hBB_zero : (∑ S ∈ compatBB, (-1 : Polynomial ℤ) ^ S.card *
      Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber) = 0 :=
    sum_compatBB_eq_zero b hempty
  rw [hcompat_eq, hsplit, hBB_zero, add_zero]
  have hterm_nbb : ∀ S ∈ compatNBB,
      (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber =
        (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (G.cyclomaticNumber - S.card) := by
    intro S hS
    have hS1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    have hS2 := (Finset.mem_filter.mp hS).2
    rw [cyclomaticNumber_deleteEdgeFinset_eq_of_nbb hS1 hS2]
  rw [Finset.sum_congr rfl hterm_nbb]
  have hpart : compatNBB = (Finset.range (G.cyclomaticNumber + 1)).biUnion
      fun i ↦ compatNBB.filter fun S ↦ S.card = i := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hS
      have hS1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
      have hS2 := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ G.cyclomaticNumber := card_le_cyclomaticNumber_of_bondMatroid_indep
        (bondMatroid_indep_of_forall_not_isBond (not_isBond_subset_of_nbb hS1 hS2))
      exact ⟨S.card, Nat.lt_succ_of_le hle, hS, rfl⟩
    · rintro ⟨i, _, hS, _⟩
      exact hS
  have hdisj : ((Finset.range (G.cyclomaticNumber + 1)) : Set ℕ).PairwiseDisjoint
      fun i ↦ compatNBB.filter fun S ↦ S.card = i := by
    intro i _ j _ hij
    exact Finset.disjoint_filter.mpr fun S _ hi hj ↦ hij (hi.symm.trans hj)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcon : (∑ S ∈ compatNBB.filter (fun S ↦ S.card = i),
      (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (G.cyclomaticNumber - S.card)) =
      ∑ _ ∈ compatNBB.filter (fun S ↦ S.card = i),
        (-1 : Polynomial ℤ) ^ i * Polynomial.X ^ (G.cyclomaticNumber - i) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [hcon, Finset.sum_const, nsmul_eq_mul]
  have hcard : (compatNBB.filter fun S ↦ S.card = i).card = nbbCount G b i := by
    rw [nbbCount_eq_card_filter G b i]
    congr 1
    ext S
    simp only [compatNBB, compatSets, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hcard]
  have hcastC : ((nbbCount G b i : ℕ) : Polynomial ℤ) = Polynomial.C (nbbCount G b i : ℤ) := by
    simp
  rw [hcastC]
  ring

/-- **Lemma 3.3 (`NBB-Theorem0`)**: for any finite multigraph `G` with a linear order on `E(G)`
and any `b ∈ Z(G, A)`,
`F*(G, b; A) = ∑_{i=0}^{m(G)} (-1)^i a_i(G, b) |A|^{m(G) - i}`. -/
theorem nowhereZeroFlowCountAt_eq_sum_nbbCount [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommGroup A] [Fintype A] {b : V(G) → A} (hb : IsBCompatible G b) :
    (nowhereZeroFlowCountAt G A b : ℤ) =
      ∑ i ∈ Finset.range (G.cyclomaticNumber + 1),
        (-1 : ℤ) ^ i * (nbbCount G b i : ℤ) * (Fintype.card A : ℤ) ^ (G.cyclomaticNumber - i) := by
  rw [← eval_compatiblePoly hb, compatiblePoly_eq_sum_nbbCount b, eval_poly_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]

/-- **Theorem 1.5 (`NBB-Theorem`, polynomial form)**: for any finite multigraph `G` with a linear
order on `E(G)` and any `b ∈ Z(G, A)`,
`F(G, α_{G,b}; X) = ∑_{i=0}^{m(G)} (-1)^i a_i(G, b) X^{m(G) - i}`. -/
theorem assigningPoly_eq_sum_nbbCount [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommGroup A] [Finite A] {b : V(G) → A} (hb : IsBCompatible G b) :
    assigningPoly G (inducedAssigning G b) =
      ∑ i ∈ Finset.range (G.cyclomaticNumber + 1),
        (-1 : Polynomial ℤ) ^ i * Polynomial.C (nbbCount G b i : ℤ) *
          Polynomial.X ^ (G.cyclomaticNumber - i) := by
  rw [assigningPoly_eq_sum_isBCompatible hb, compatiblePoly_eq_sum_nbbCount b]

/-- **Theorem 1.5 (`NBB-Theorem`, arbitrary assigning-polynomial witness)**: if `P` satisfies
`IsAssigningPoly G α₀ P` and `α₀ = α_{G,b}` for `b ∈ Z(G, A)`, then for every `0 ≤ i ≤ m(G)`,
`(-1)^i coeff(P, m(G) - i) = a_i(G, b)`. -/
theorem isAssigningPoly_coeff_eq_nbbCount [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    {α₀ : Assigning G} {P : Polynomial ℤ} (hP : IsAssigningPoly G α₀ P)
    {A : Type w} [AddCommGroup A] [Finite A] {b : V(G) → A}
    (hb : IsBCompatible G b) (hα : inducedAssigning G b = α₀) {i : ℕ}
    (hi : i ≤ G.cyclomaticNumber) :
    (-1 : ℤ) ^ i * P.coeff (G.cyclomaticNumber - i) = (nbbCount G b i : ℤ) := by
  rw [isAssigningPoly_eq_sum_isBCompatible hP hb hα, compatiblePoly_eq_sum_nbbCount b,
    coeff_poly_sum]
  have hsingle : (∑ j ∈ Finset.range (G.cyclomaticNumber + 1),
      ((-1 : Polynomial ℤ) ^ j * Polynomial.C (nbbCount G b j : ℤ) *
        Polynomial.X ^ (G.cyclomaticNumber - j)).coeff (G.cyclomaticNumber - i)) =
      (-1 : ℤ) ^ i * (nbbCount G b i : ℤ) := by
    rw [Finset.sum_eq_single i]
    · have hC : (-1 : Polynomial ℤ) ^ i * Polynomial.C (nbbCount G b i : ℤ) =
          Polynomial.C ((-1 : ℤ) ^ i * (nbbCount G b i : ℤ)) := by simp
      rw [hC, Polynomial.coeff_C_mul_X_pow]
      simp
    · intro j hj hji
      have hj_le : j ≤ G.cyclomaticNumber := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : G.cyclomaticNumber - i ≠ G.cyclomaticNumber - j := by omega
      have hC : (-1 : Polynomial ℤ) ^ j * Polynomial.C (nbbCount G b j : ℤ) =
          Polynomial.C ((-1 : ℤ) ^ j * (nbbCount G b j : ℤ)) := by simp
      rw [hC, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    · intro hi_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi_mem
  rw [hsingle, ← mul_assoc, ← mul_pow]
  simp

/-- **Theorem 1.5 (`NBB-Theorem`, coefficient form)**: for every `0 ≤ i ≤ m(G)`, the signless
coefficient `a_i(G, α₀)` equals `nbbCount G b i` whenever `α₀ = α_{G,b}` for `b ∈ Z(G, A)`. -/
theorem assigningCoeff_eq_nbbCount [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    {α₀ : Assigning G} {A : Type w} [AddCommGroup A] [Finite A] {b : V(G) → A}
    (hb : IsBCompatible G b) (hα : inducedAssigning G b = α₀) {i : ℕ}
    (hi : i ≤ G.cyclomaticNumber) :
    assigningCoeff G α₀ i = (nbbCount G b i : ℤ) := by
  let _ := Fintype.ofFinite A
  obtain ⟨P, hP, -⟩ := exists_assigning_polynomial.{u, v, w, 0} hb
  have hP' : IsAssigningPoly G α₀ P := hα ▸ hP
  rw [assigningCoeff_def]
  exact isAssigningPoly_coeff_eq_nbbCount (isAssigningPoly_assigningPoly ⟨P, hP'⟩) hb hα hi

end GeneralizedBrokenBond

/-! ### Classical Broken Bond Corollary (`b = 0`) -/

section BrokenBondTheorem

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Broken Bond Theorem** (polynomial specialization at `b = 0`): the classical flow polynomial
`F(G, 0; X) = assigningPoly G 0` expands in terms of broken-bond-free edge subsets. -/
theorem assigningPoly_zero_eq_sum_brokenBondFreeCount [Finite V(G)] [Finite E(G)]
    [LinearOrder E(G)] :
    assigningPoly G 0 =
      ∑ i ∈ Finset.range (G.cyclomaticNumber + 1),
        (-1 : Polynomial ℤ) ^ i * Polynomial.C (brokenBondFreeCount G i : ℤ) *
          Polynomial.X ^ (G.cyclomaticNumber - i) := by
  have h := assigningPoly_eq_sum_nbbCount (G := G) (A := ZMod 2) (isBCompatible_zero G)
  simpa [inducedAssigning_zero, nbbCount_zero] using h

/-- **Broken Bond Theorem** (coefficient form): for `0 ≤ i ≤ m(G)`, `a_i(G, 0)` equals the number
of `i`-edge subsets containing no broken bond with respect to the edge order. -/
theorem assigningCoeff_zero_eq_brokenBondFreeCount [Finite V(G)] [Finite E(G)]
    [LinearOrder E(G)] {i : ℕ} (hi : i ≤ G.cyclomaticNumber) :
    assigningCoeff G 0 i = (brokenBondFreeCount G i : ℤ) := by
  have h := assigningCoeff_eq_nbbCount (G := G) (A := ZMod 2) (α₀ := (0 : Assigning G))
    (isBCompatible_zero G) (inducedAssigning_zero G (ZMod 2)) hi
  simpa [nbbCount_zero] using h

/-- Explicit bijection between `i`-edge broken-bond-free subsets `S ⊆ E(G)` and spanning subgraphs
`H ≤s G` having `i` edges and containing no broken bonds. -/
noncomputable def brokenBondFree_equiv_spanningSubgraph (G : Graph α β) [Finite E(G)]
    [LinearOrder E(G)] (i : ℕ) :
    {S : Finset E(G) // S.card = i ∧ ∀ B, IsBrokenBond G B → ¬ B ⊆ S} ≃
      {H : Graph α β // H ≤s G ∧ E(H).ncard = i ∧
        ∀ B, IsBrokenBond G B → ¬ toEdgeSet G B ⊆ E(H)} where
  toFun S := ⟨G.restrict (toEdgeSet G S.1),
    G.restrict_isSpanningSubgraph (toEdgeSet G S.1),
    by
      rw [edgeSet_restrict, Set.inter_eq_right.mpr (toEdgeSet_subset_edgeSet G S.1),
        ncard_toEdgeSet]
      exact S.2.1,
    fun B hB hsub ↦ S.2.2 B hB <| by
      rw [edgeSet_restrict, Set.inter_eq_right.mpr (toEdgeSet_subset_edgeSet G S.1),
        toEdgeSet_subset_iff] at hsub
      exact hsub⟩
  invFun H := ⟨toEdgeFinset G E(H.1),
    by
      rw [← ncard_toEdgeSet G (toEdgeFinset G E(H.1)),
        toEdgeSet_toEdgeFinset H.2.1.le.edgeSet_mono]
      exact H.2.2.1,
    fun B hB hsub ↦ H.2.2.2 B hB <| by
      rwa [← toEdgeSet_toEdgeFinset (G := G) H.2.1.le.edgeSet_mono, toEdgeSet_subset_iff]⟩
  left_inv S := Subtype.ext <| by
    dsimp only
    rw [edgeSet_restrict, Set.inter_eq_right.mpr (toEdgeSet_subset_edgeSet G S.1),
      toEdgeFinset_toEdgeSet]
  right_inv H := Subtype.ext <| by
    dsimp only
    rw [toEdgeSet_toEdgeFinset H.2.1.le.edgeSet_mono]
    refine Graph.ext H.2.1.vertexSet_eq.symm fun e x y ↦ ?_
    rw [restrict_isLink]
    exact ⟨fun ⟨he, hG⟩ ↦ (H.2.1.le.isLink_iff he).mpr hG,
      fun hH ↦ ⟨hH.edge_mem, hH.mono H.2.1.le⟩⟩

theorem brokenBondFreeCount_eq_card_spanningSubgraph [Finite E(G)] [LinearOrder E(G)] (i : ℕ) :
    brokenBondFreeCount G i = Nat.card {H : Graph α β // H ≤s G ∧ E(H).ncard = i ∧
      ∀ B, IsBrokenBond G B → ¬ toEdgeSet G B ⊆ E(H)} := by
  rw [brokenBondFreeCount_def]
  exact Nat.card_congr (brokenBondFree_equiv_spanningSubgraph G i)

/-- **Broken Bond Theorem** (spanning-subgraph form): `a_i(G, 0)` equals the number of spanning
subgraphs of `G` with `i` edges containing no broken bonds. -/
theorem assigningCoeff_zero_eq_card_spanningSubgraph [Finite V(G)] [Finite E(G)]
    [LinearOrder E(G)] {i : ℕ} (hi : i ≤ G.cyclomaticNumber) :
    assigningCoeff G 0 i =
      (Nat.card {H : Graph α β // H ≤s G ∧ E(H).ncard = i ∧
        ∀ B, IsBrokenBond G B → ¬ toEdgeSet G B ⊆ E(H)} : ℤ) := by
  rw [assigningCoeff_zero_eq_brokenBondFreeCount hi, brokenBondFreeCount_eq_card_spanningSubgraph]

end BrokenBondTheorem

/-! ### Group Connectivity Applications (Section 3 and Corollary 3.5) -/

section GroupConnectivityApplications

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Every `A`-connected finite multigraph `G` has no bridges. -/
theorem forall_not_isBridge_of_isGroupConnected [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommGroup A] (hG : IsGroupConnected G A) : ∀ e, ¬ G.IsBridge e := by
  obtain ⟨o, ho⟩ := (isGroupConnected_def G A).mp hG
  obtain ⟨f, hf_bound, hnz⟩ := ho 0 (by
    let _ := Fintype.ofFinite V(G)
    rw [isZeroSum_def]
    simp)
  have hf_flow : o.IsFlow f := (o.isFlow_def f).mpr fun v ↦ congrFun hf_bound v
  intro e hbr
  exact hnz ⟨e, hbr.mem_edgeSet⟩ (hbr.flow_eq_zero hf_flow)

/-- Any `A`-connected finite multigraph with at least one vertex and `|A| ≥ 2` is connected. -/
theorem connected_of_isGroupConnected [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommGroup A] [Nontrivial A] (hne : V(G).Nonempty) (hG : IsGroupConnected G A) :
    G.Connected := by
  let _ := Fintype.ofFinite V(G); classical
  by_contra hnc
  obtain ⟨u₀, hu₀⟩ := hne
  let C₁ := G.connectedComponentOf u₀ hu₀
  have hex : ∃ v₀ ∈ V(G), v₀ ∉ V(C₁.1) := by
    by_contra hall
    push Not at hall
    refine hnc (connected_iff_forall_reachable.mpr ⟨⟨u₀, hu₀⟩, fun x y hx hy ↦ ?_⟩)
    have h1 := (G.mem_vertexSet_connectedComponentOf_iff hu₀).mp (hall x hx)
    have h2 := (G.mem_vertexSet_connectedComponentOf_iff hu₀).mp (hall y hy)
    exact h1.symm.trans h2
  obtain ⟨v₀, hv₀, hv₀C⟩ := hex
  have huv : u₀ ≠ v₀ := fun h ↦ hv₀C (h ▸ G.mem_vertexSet_connectedComponentOf_self hu₀)
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let b : V(G) → A := fun v ↦ if v.1 = u₀ then a else if v.1 = v₀ then -a else 0
  have hb_zero : IsZeroSum G b := by
    rw [isZeroSum_def]
    have hsplit : (∑ v : V(G), b v) =
        (∑ v : V(G), if v.1 = u₀ then a else 0) +
          (∑ v : V(G), if v.1 = v₀ then -a else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [b]
      by_cases hu : v.1 = u₀
      · simp [hu, huv]
      · by_cases hv : v.1 = v₀ <;> simp [hu, hv, huv.symm]
    have hu_sum : (∑ v : V(G), if v.1 = u₀ then a else 0) = a := by
      rw [Finset.sum_eq_single (⟨u₀, hu₀⟩ : V(G))]
      · simp
      · intro v _ hv
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hv
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv_sum : (∑ v : V(G), if v.1 = v₀ then -a else 0) = -a := by
      rw [Finset.sum_eq_single (⟨v₀, hv₀⟩ : V(G))]
      · simp
      · intro v _ hv
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hv
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, hu_sum, hv_sum, add_neg_cancel]
  obtain ⟨o, ho⟩ := (isGroupConnected_def G A).mp hG
  obtain ⟨f, hf, _⟩ := ho b hb_zero
  have hcomp := hf ▸ o.isLocallyZeroSum_boundary f
  have hC₁ := (G.isLocallyZeroSum_def b).mp hcomp C₁
  have hC₁_sum : (∑ v : V(G) with v.1 ∈ V(C₁.1), b v) = a := by
    rw [Finset.sum_eq_single (⟨u₀, hu₀⟩ : V(G))]
    · simp [b]
    · intro v hv hvu
      have hvC : v.1 ∈ V(C₁.1) := (Finset.mem_filter.mp hv).2
      have hne_u : v.1 ≠ u₀ := fun h ↦ hvu (Subtype.ext h)
      have hne_v : v.1 ≠ v₀ := fun h ↦ hv₀C (h ▸ hvC)
      simp [b, hne_u, hne_v]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨u₀, hu₀⟩ : V(G)),
        G.mem_vertexSet_connectedComponentOf_self hu₀⟩) h
  rw [hC₁_sum] at hC₁
  exact ha hC₁

/-- On a bridgeless graph `G`, `nbbCount G b 0 = 1` for every `b ∈ Z(G, A)`. -/
theorem nbbCount_zero_eq_one_of_bridgeless [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) {A : Type w} [AddCommMonoid A] {b : V(G) → A}
    (hb : IsBCompatible G b) : nbbCount G b 0 = 1 := by
  have hnot_empty : ¬ IsBCompatibleBrokenBond G b ∅ := by
    intro hempty
    obtain ⟨F, e₀, hF, he₀F, _, hFerase⟩ := (isBCompatibleBrokenBond_def b ∅).mp hempty
    have hFeq : F = {e₀} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have hx' : x ∈ F.erase e₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
        rw [← hFerase] at hx'
        exact Finset.notMem_empty x hx'
      · rintro rfl; exact he₀F
    have hF' := (isBCompatibleBond_def b F).mp hF
    have hbr₀ : G.IsBridge e₀.1 := G.isBond_singleton_iff_isBridge.mp (by
      rw [← toEdgeSet_singleton e₀, ← hFeq]
      exact hF'.1)
    exact hbr e₀.1 hbr₀
  let _ := Fintype.ofFinite E(G); classical
  rw [nbbCount_eq_card_filter G b 0]
  have heq : (Finset.univ.filter fun S : Finset E(G) ↦
      S.card = 0 ∧ IsBCompatibleSub G b S ∧ ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S) =
      {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl
      refine ⟨rfl, (isBCompatibleSub_empty b).mpr hb, fun B hB hBsub ↦ ?_⟩
      rw [Finset.subset_empty.mp hBsub] at hB
      exact hnot_empty hB
  rw [heq, Finset.card_singleton]

/-- On a bridgeless graph `G`, the leading signless coefficient `a_0(G, α_{G,b})` is `1` for every
`b ∈ Z(G, A)`. -/
theorem assigningCoeff_zero_eq_one_of_bridgeless [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) {A : Type w} [AddCommGroup A] [Finite A] {b : V(G) → A}
    (hb : IsBCompatible G b) : assigningCoeff G (inducedAssigning G b) 0 = 1 := by
  let _ := Fintype.ofFinite E(G)
  let _ : LinearOrder E(G) :=
    LinearOrder.lift' (Fintype.equivFin E(G)) (Fintype.equivFin E(G)).injective
  rw [assigningCoeff_eq_nbbCount hb rfl (Nat.zero_le _), nbbCount_zero_eq_one_of_bridgeless hbr hb]
  norm_num

/-- **Large-group connectivity via Theorem 1.5**: every connected bridgeless finite multigraph `G`
is `A`-connected for all finite abelian groups `A` of sufficiently large order
`G.cyclomaticNumber * 2 ^ |E(G)| + 2 ≤ |A|`. -/
theorem exists_threshold_isGroupConnected_of_connected_bridgeless [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ N : ℕ, ∀ (A : Type w) [AddCommGroup A] [Fintype A],
      N ≤ Fintype.card A → IsGroupConnected G A := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  let _ : LinearOrder E(G) :=
    LinearOrder.lift' (Fintype.equivFin E(G)) (Fintype.equivFin E(G)).injective
  let N := G.cyclomaticNumber * 2 ^ Fintype.card E(G) + 2
  refine ⟨N, fun A _ _ hcard ↦ ?_⟩
  rw [isGroupConnected_iff_forall_nowhereZeroFlowCountAt_pos]
  intro b hbz
  have hb : IsBCompatible G b := (Connected.isBCompatible_iff_isZeroSum hconn b).mpr hbz
  have hposZ : (0 : ℤ) < (nowhereZeroFlowCountAt G A b : ℤ) := by
    rw [nowhereZeroFlowCountAt_eq_sum_nbbCount hb]
    let m := G.cyclomaticNumber
    let k : ℤ := Fintype.card A
    have hk2 : 2 ≤ k := by dsimp only [k]; omega
    have hnbb_le : ∀ i : ℕ, (nbbCount G b i : ℤ) ≤ (2 ^ Fintype.card E(G) : ℤ) := fun i ↦ by
      rw [nbbCount_eq_card_filter G b i]
      have hcard_sub : (Finset.univ.filter fun S : Finset E(G) ↦
          S.card = i ∧ IsBCompatibleSub G b S ∧
            ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S).card ≤
          (Finset.univ : Finset (Finset E(G))).card := Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_finset] at hcard_sub
      exact_mod_cast hcard_sub
    by_cases hm : m = 0
    · change 0 < ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * (nbbCount G b i : ℤ) * k ^ (m - i)
      rw [hm, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.sub_zero,
        pow_zero, mul_one, nbbCount_zero_eq_one_of_bridgeless hbr hb]
      norm_num
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      change 0 < ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * (nbbCount G b i : ℤ) * k ^ (m - i)
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, nbbCount_zero_eq_one_of_bridgeless hbr hb,
        Nat.cast_one]
      have htail : ∀ j ∈ Finset.range m,
          -((2 ^ Fintype.card E(G) : ℤ) * k ^ (m - 1)) ≤
            (-1 : ℤ) ^ (j + 1) * (nbbCount G b (j + 1) : ℤ) * k ^ (m - (j + 1)) := fun j hj ↦ by
        have hk1 : 1 ≤ k := by omega
        have hk0 : 0 ≤ k := by omega
        have hj_le : m - (j + 1) ≤ m - 1 := by omega
        have hpow_le : k ^ (m - (j + 1)) ≤ k ^ (m - 1) := pow_le_pow_right₀ hk1 hj_le
        have hmul : (nbbCount G b (j + 1) : ℤ) * k ^ (m - (j + 1)) ≤
            (2 ^ Fintype.card E(G) : ℤ) * k ^ (m - 1) :=
          mul_le_mul (hnbb_le (j + 1)) hpow_le (pow_nonneg hk0 _) (by positivity)
        have habs : |(-1 : ℤ) ^ (j + 1) * (nbbCount G b (j + 1) : ℤ) * k ^ (m - (j + 1))| =
            (nbbCount G b (j + 1) : ℤ) * k ^ (m - (j + 1)) := by
          rw [mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg]
          exact mul_nonneg (Int.natCast_nonneg _) (pow_nonneg hk0 _)
        exact (neg_le_of_abs_le (habs ▸ hmul))
      have hsum_tail := Finset.sum_le_sum htail
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_tail
      have hN : (m : ℤ) * (2 ^ Fintype.card E(G) : ℤ) < k := by
        dsimp only [k, m, N] at hcard ⊢
        exact_mod_cast (by omega : G.cyclomaticNumber * 2 ^ Fintype.card E(G) < Fintype.card A)
      have hpow_strict : (m : ℤ) * ((2 ^ Fintype.card E(G) : ℤ) * k ^ (m - 1)) < k ^ m := by
        have h1 : (m : ℤ) * ((2 ^ Fintype.card E(G) : ℤ) * k ^ (m - 1)) =
            ((m : ℤ) * (2 ^ Fintype.card E(G) : ℤ)) * k ^ (m - 1) := by ring
        rw [h1, show k ^ m = k * k ^ (m - 1) from by
          rw [← pow_succ', Nat.sub_add_cancel hm_pos]]
        exact mul_lt_mul_of_pos_right hN (pow_pos (by omega) _)
      linarith
  exact_mod_cast hposZ

/-- On a connected finite multigraph `G`, `G` is `A`-connected if and only if
`F(G, α_{G,b}; |A|) > 0` for every `b ∈ Z(G, A)`. -/
theorem isGroupConnected_iff_forall_eval_assigningPoly_pos [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (A : Type w) [AddCommGroup A] [Fintype A] :
    IsGroupConnected G A ↔
      ∀ b : V(G) → A, IsBCompatible G b →
        0 < (assigningPoly G (inducedAssigning G b)).eval (Fintype.card A : ℤ) := by
  rw [isGroupConnected_iff_forall_nowhereZeroFlowCountAt_pos]
  constructor
  · intro h b hb
    have hbz : IsZeroSum G b := (Connected.isBCompatible_iff_isZeroSum hconn b).mp hb
    have hpos : (0 : ℤ) < (nowhereZeroFlowCountAt G A b : ℤ) := by exact_mod_cast h b hbz
    rwa [assigningPoly_eq_sum_isBCompatible hb, eval_compatiblePoly hb]
  · intro h b hbz
    have hb : IsBCompatible G b := (Connected.isBCompatible_iff_isZeroSum hconn b).mpr hbz
    have hpos := h b hb
    rw [assigningPoly_eq_sum_isBCompatible hb, eval_compatiblePoly hb] at hpos
    exact_mod_cast hpos

/-- **Corollary 3.5 (`Group-Connectivity`)**: if `|A| = |A'|`, `G` is `A'`-connected, and every
`α_{G, b}` with `b ∈ Z(G, A)` equals `α_{G, b'}` for some `b' ∈ Z(G, A')`, then `G` is
`A`-connected. -/
theorem isGroupConnected_of_card_eq [Finite V(G)] [Finite E(G)] {A : Type w} {A' : Type w'}
    [AddCommGroup A] [Fintype A] [AddCommGroup A'] [Fintype A']
    (hcard : Fintype.card A = Fintype.card A') (hG : IsGroupConnected G A')
    (hα : ∀ b : V(G) → A, IsBCompatible G b →
      ∃ b' : V(G) → A', IsBCompatible G b' ∧ inducedAssigning G b = inducedAssigning G b') :
    IsGroupConnected G A := by
  by_cases hV : V(G).Nonempty
  · by_cases hA : Nontrivial A'
    · have hconn : G.Connected := connected_of_isGroupConnected hV hG
      rw [isGroupConnected_iff_forall_eval_assigningPoly_pos hconn A]
      intro b hb
      obtain ⟨b', hb', hα_eq⟩ := hα b hb
      have hpos' : 0 < (assigningPoly G (inducedAssigning G b')).eval (Fintype.card A' : ℤ) :=
        (isGroupConnected_iff_forall_eval_assigningPoly_pos hconn A').mp hG b' hb'
      rwa [hα_eq, hcard]
    · have hsub' : Subsingleton A' := not_nontrivial_iff_subsingleton.mp hA
      have hle1 : Fintype.card A ≤ 1 := by
        rw [hcard]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub'
      have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hle1
      rw [isGroupConnected_iff_forall_nowhereZeroFlowCountAt_pos]
      intro b _
      obtain ⟨o, ho⟩ := (isGroupConnected_def G A').mp hG
      obtain ⟨f', _, hf'nz⟩ := ho 0 (by
        let _ := Fintype.ofFinite V(G)
        rw [isZeroSum_def]; simp)
      refine (nowhereZeroFlowCountAt_pos_iff o A b).mpr
        ⟨0, funext fun v ↦ Subsingleton.elim _ _, ?_⟩
      intro e
      exact absurd (Subsingleton.elim (f' e) 0) (hf'nz e)
  · have hVemp : V(G) = ∅ := Set.not_nonempty_iff_eq_empty.mp hV
    have hEemp : E(G) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨u, _, huv⟩ := G.exists_isLink_of_mem_edgeSet he
      have hu : u ∈ V(G) := huv.left_mem
      rw [hVemp] at hu
      exact hu
    rw [isGroupConnected_def]
    refine ⟨Orientation.ofEdgeEnds G, fun b _ ↦ ⟨0, funext fun v ↦ ?_, fun e ↦ ?_⟩⟩
    · have hv : v.1 ∈ (∅ : Set α) := hVemp ▸ v.2
      exact hv.elim
    · have he : e.1 ∈ (∅ : Set β) := hEemp ▸ e.2
      exact he.elim

end GroupConnectivityApplications

end Papers.arxiv_2409_09634
