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

public import Papers.arxiv_2409_09634.BrokenBond

import PaperLib.Combinatorics.Graph.CycleMatroid
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Comparison of Coefficients and Decomposition Formulas (Section 4)

Formalization of Section 4, Theorem 1.6, Corollary 4.1, and Theorem 4.2 of Fu, Ren, and Wang,
*Counting Flows of $b$-compatible Graphs* (`arXiv:2409.09634`):

* `isBond_edgeCut_of_inLambda`: for any `X ∈ Λ(G)`, `G.edgeCut X` is a bond of `G`.
* `exists_inLambda_pair_of_isBond`: every bond `F` of `G` corresponds to a complementary pair
  `X₁, X₂ ∈ Λ(G)` inside its supporting component partitioning `V(C)` and characterizing the
  components of `G - F`.
* `isBCompatibleBond_of_isBCompatibleBond_of_assigning_le`, `nbbCount_le_of_assigning_le`,
  `assigningCoeff_le_of_assigning_le`, `assigningCoeff_zero_le` (**Theorem 1.6**, `Comparison`):
  monotonicity of signless assigning-polynomial coefficients under `α ≤ α'` on `Λ(G)`.
* `exists_brokenBondFree_card_eq_cyclomaticNumber_of_bridgeless`,
  `brokenBondFreeCount_pos_of_bridgeless`, `assigningCoeff_zero_pos_of_bridgeless`,
  `assigningCoeff_pos_of_bridgeless` (**Corollary 4.1**): every signless coefficient
  `a_i(G, α)` (`0 ≤ i ≤ m(G)`) of a bridgeless finite multigraph is strictly positive.
* `sum_nowhereZeroFlowCountAt`, `sum_flowCountAt` (**Theorem 4.2**, `Decomposition Formula`):
  double-counting decompositions `∑_{b ∈ Z(G,A)} F*(G, b; A) = (|A| - 1)^{|E(G)|}` and
  `∑_{b ∈ Z(G,A)} F(G, b; A) = |A|^{|E(G)|}`.
* Concrete non-vacuity and sharpness witnesses on `B₃` and a single-bridge graph.
-/

public section

namespace Papers.arxiv_2409_09634

open Finset Graph Set
open scoped Graph

universe u v w w'

/-! ### Bonds and Kochol's Domain `\Lambda(G)` -/

section BondsAndLambda

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma deleteVerts_mono_left {H K : Graph α β} (h : H ≤ K) (X : Set α) :
    H.deleteVerts X ≤ K.deleteVerts X := by
  refine ⟨fun x hx ↦ ?_, fun e x y he ↦ ?_⟩
  · rw [vertexSet_deleteVerts] at hx ⊢
    exact ⟨h.vertexSet_mono hx.1, hx.2⟩
  · rw [deleteVerts_isLink] at he ⊢
    exact ⟨he.1.mono h, he.2⟩

private theorem deleteVerts_componentCount_eq_of_connected {C : G.ConnectedComponent}
    {X : Set α} (hXC : X ⊆ V(C.1)) (hconn : (C.1.deleteVerts X).Connected) :
    (G.deleteVerts X).componentCount = G.componentCount := by
  let f : (G.deleteVerts X).ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.mapOfLE deleteVerts_le
  have hf_bij : Function.Bijective f := by
    constructor
    · intro E₁ E₂ hE
      obtain ⟨x₁, hx₁E⟩ := E₁.property.nonempty
      obtain ⟨x₂, hx₂E⟩ := E₂.property.nonempty
      have hx₁V : x₁ ∈ V(G.deleteVerts X) := E₁.property.le.vertexSet_mono hx₁E
      have hx₂V : x₂ ∈ V(G.deleteVerts X) := E₂.property.le.vertexSet_mono hx₂E
      have hx₁X : x₁ ∉ X := (vertexSet_deleteVerts G X ▸ hx₁V).2
      have hx₂X : x₂ ∉ X := (vertexSet_deleteVerts G X ▸ hx₂V).2
      have hx₁C : x₁ ∈ V((f E₁).1) := E₁.mem_vertexSet_mapOfLE deleteVerts_le hx₁E
      have hx₂C : x₂ ∈ V((f E₁).1) := hE ▸ E₂.mem_vertexSet_mapOfLE deleteVerts_le hx₂E
      have hreach : (G.deleteVerts X).Reachable x₁ x₂ := by
        by_cases hC : f E₁ = C
        · rw [hC] at hx₁C hx₂C
          have h1 : x₁ ∈ V(C.1.deleteVerts X) := by rw [vertexSet_deleteVerts]; exact ⟨hx₁C, hx₁X⟩
          have h2 : x₂ ∈ V(C.1.deleteVerts X) := by rw [vertexSet_deleteVerts]; exact ⟨hx₂C, hx₂X⟩
          exact (hconn.reachable h1 h2).mono (deleteVerts_mono_left C.property.le X)
        · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp ((f E₁).property.connected.reachable hx₁C hx₂C)
          have hwalk_reach : ∀ {a b : α}, a ∈ V((f E₁).1) → (f E₁).1.Walk a b →
              (G.deleteVerts X).Reachable a b := by
            intro a b ha q
            induction q with
            | nil =>
              exact Reachable.refl (by
                rw [vertexSet_deleteVerts]
                exact ⟨(f E₁).property.le.vertexSet_mono ha,
                  fun h ↦ hC (ConnectedComponent.eq_of_mem_of_mem ha (hXC h))⟩)
            | @cons u v w e he q ih =>
              have huX : u ∉ X := fun h ↦
                hC (ConnectedComponent.eq_of_mem_of_mem he.left_mem (hXC h))
              have hvX : v ∉ X := fun h ↦
                hC (ConnectedComponent.eq_of_mem_of_mem he.right_mem (hXC h))
              have he' : (G.deleteVerts X).IsLink e u v := by
                rw [deleteVerts_isLink]
                exact ⟨he.mono (f E₁).property.le, huX, hvX⟩
              exact he'.reachable.trans (ih he.right_mem)
          exact hwalk_reach hx₁C p
      have hE₁ : E₁ = (G.deleteVerts X).connectedComponentOf x₁ hx₁V :=
        E₁.eq_connectedComponentOf hx₁E
      have hE₂ : E₂ = (G.deleteVerts X).connectedComponentOf x₂ hx₂V :=
        E₂.eq_connectedComponentOf hx₂E
      rw [hE₁, hE₂, (G.deleteVerts X).connectedComponentOf_eq_connectedComponentOf_iff hx₁V hx₂V]
      exact hreach
    · intro C'
      by_cases hC : C' = C
      · rw [hC]
        obtain ⟨y, hy⟩ := hconn.nonempty
        have hyC : y ∈ V(C.1) := (vertexSet_deleteVerts C.1 X ▸ hy).1
        have hyX : y ∉ X := (vertexSet_deleteVerts C.1 X ▸ hy).2
        have hyG : y ∈ V(G.deleteVerts X) := by
          rw [vertexSet_deleteVerts]; exact ⟨C.property.le.vertexSet_mono hyC, hyX⟩
        refine ⟨(G.deleteVerts X).connectedComponentOf y hyG, ?_⟩
        dsimp only [f]
        rw [ConnectedComponent.mapOfLE_connectedComponentOf]
        exact (C.eq_connectedComponentOf hyC).symm
      · obtain ⟨y, hy⟩ := C'.property.nonempty
        have hyX : y ∉ X := fun hyX ↦ hC (ConnectedComponent.eq_of_mem_of_mem hy (hXC hyX))
        have hyG : y ∈ V(G.deleteVerts X) := by
          rw [vertexSet_deleteVerts]; exact ⟨C'.property.le.vertexSet_mono hy, hyX⟩
        refine ⟨(G.deleteVerts X).connectedComponentOf y hyG, ?_⟩
        dsimp only [f]
        rw [ConnectedComponent.mapOfLE_connectedComponentOf]
        exact (C'.eq_connectedComponentOf hy).symm
  rw [componentCount_def, componentCount_def]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

private lemma induce_eq_induce_of_isClosedSubgraph {H : Graph α β} (hHG : H ≤c G)
    {S : Set α} (hSH : S ⊆ V(H)) : G.induce S = H.induce S := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [induce_isLink]
  constructor
  · rintro ⟨he, hx, hy⟩
    exact ⟨(hHG.isLink_congr (hSH hx)).mpr he, hx, hy⟩
  · rintro ⟨he, hx, hy⟩
    exact ⟨he.mono hHG.le, hx, hy⟩

private lemma deleteVerts_eq_induce_sdiff (H : Graph α β) (X : Set α) :
    H.deleteVerts X = H.induce (V(H) \ X) := by
  refine Graph.ext (by rw [vertexSet_deleteVerts, vertexSet_induce]) fun e x y ↦ ?_
  rw [deleteVerts_isLink, induce_isLink]
  exact ⟨fun ⟨he, hx, hy⟩ ↦ ⟨he, ⟨he.left_mem, hx⟩, ⟨he.right_mem, hy⟩⟩,
    fun ⟨he, ⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ ⟨he, hx, hy⟩⟩

private lemma edgeCut_subset_edgeSet_of_isClosedSubgraph {H : Graph α β} (hHG : H ≤c G)
    {X : Set α} (hXH : X ⊆ V(H)) : G.edgeCut X = H.edgeCut X ∧ G.edgeCut X ⊆ E(H) := by
  have heq : G.edgeCut X = H.edgeCut X := by
    ext e
    simp only [mem_edgeCut_iff]
    constructor
    · rintro ⟨a, b, hab, haX, hbX⟩
      exact ⟨a, b, (hHG.isLink_congr (hXH haX)).mpr hab, haX, hbX⟩
    · rintro ⟨a, b, hab, haX, hbX⟩
      exact ⟨a, b, hab.mono hHG.le, haX, hbX⟩
  refine ⟨heq, fun e he ↦ ?_⟩
  rw [heq] at he
  exact H.edgeCut_subset_edgeSet he

/-- Every `X ∈ Λ(G)` defines a bond `G.edgeCut X` of `G`. -/
theorem isBond_edgeCut_of_inLambda [Finite V(G)] {X : Set α} (hX : InLambda G X) :
    G.IsBond (G.edgeCut X) := by
  obtain ⟨hX_sub, ⟨x₀, hx₀⟩, hX_conn, hcomp⟩ := (inLambda_def G X).mp hX
  let C := G.connectedComponentOf x₀ (hX_sub hx₀)
  have hX_sub_C : X ⊆ V(C.1) := fun y hy ↦ by
    have hreach : (G.induce X).Reachable x₀ y :=
      hX_conn.reachable (by simpa using hx₀) (by simpa using hy)
    exact (G.mem_vertexSet_connectedComponentOf_iff (hX_sub hx₀)).mpr
      (hreach.mono (G.induce_le hX_sub))
  let H := G.deleteVerts X
  have hV_H : Finite V(H) := by
    rw [vertexSet_deleteVerts]; exact (Set.toFinite V(G)).sdiff.to_subtype
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite H.ConnectedComponent
  classical
  let mapC : H.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.mapOfLE deleteVerts_le
  have hfiber_other : ∀ K : G.ConnectedComponent, K ≠ C →
      (Finset.univ.filter fun D : H.ConnectedComponent ↦ mapC D = K).card = 1 := by
    intro K hKC
    have hK_disj : ∀ z ∈ V(K.1), z ∉ X := fun z hzK hzX ↦
      hKC (ConnectedComponent.eq_of_mem_of_mem hzK (hX_sub_C hzX))
    have hK_le_H : K.1 ≤ H := by
      refine ⟨fun z hz ↦ by
          rw [vertexSet_deleteVerts]
          exact ⟨K.property.le.vertexSet_mono hz, hK_disj z hz⟩,
        fun e a b hab ↦ ?_⟩
      rw [deleteVerts_isLink]
      exact ⟨hab.mono K.property.le, hK_disj a hab.left_mem, hK_disj b hab.right_mem⟩
    obtain ⟨y₀, hy₀K⟩ := K.property.nonempty
    let D₀ := H.connectedComponentOf y₀ (hK_le_H.vertexSet_mono hy₀K)
    have hD₀ : mapC D₀ = K := by
      dsimp only [mapC, D₀]
      rw [ConnectedComponent.mapOfLE_connectedComponentOf]
      exact (K.eq_connectedComponentOf hy₀K).symm
    have huniq : (Finset.univ.filter fun D : H.ConnectedComponent ↦ mapC D = K) = {D₀} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hD
        obtain ⟨z, hzD⟩ := D.property.nonempty
        have hzK : z ∈ V(K.1) := hD ▸ D.mem_vertexSet_mapOfLE deleteVerts_le hzD
        have hreach : H.Reachable y₀ z := (K.property.connected.reachable hy₀K hzK).mono hK_le_H
        rw [D.eq_connectedComponentOf hzD]
        exact ((H.connectedComponentOf_eq_connectedComponentOf_iff
          (hK_le_H.vertexSet_mono hy₀K) (D.property.le.vertexSet_mono hzD)).mpr hreach).symm
      · rintro rfl; exact hD₀
    rw [huniq, Finset.card_singleton]
  have hsum_eq := Finset.card_eq_sum_card_fiberwise (f := mapC)
    (s := (Finset.univ : Finset H.ConnectedComponent))
    (t := (Finset.univ : Finset G.ConnectedComponent))
    (fun _ _ ↦ Finset.mem_univ _)
  have hcard_H : (Finset.univ : Finset H.ConnectedComponent).card = H.componentCount := by
    rw [componentCount_def, Nat.card_eq_fintype_card, Finset.card_univ]
  have hcard_G : (Finset.univ : Finset G.ConnectedComponent).card = G.componentCount := by
    rw [componentCount_def, Nat.card_eq_fintype_card, Finset.card_univ]
  rw [hcard_H, hcomp, ← hcard_G] at hsum_eq
  rw [← Finset.add_sum_erase Finset.univ
    (fun K ↦ (Finset.univ.filter fun D : H.ConnectedComponent ↦ mapC D = K).card)
    (Finset.mem_univ C)] at hsum_eq
  have hsum_other : ∑ K ∈ (Finset.univ : Finset G.ConnectedComponent).erase C,
      (Finset.univ.filter fun D : H.ConnectedComponent ↦ mapC D = K).card =
      (Finset.univ : Finset G.ConnectedComponent).card - 1 := by
    have hcon : ∑ K ∈ (Finset.univ : Finset G.ConnectedComponent).erase C,
        (Finset.univ.filter fun D : H.ConnectedComponent ↦ mapC D = K).card =
        ∑ _ ∈ (Finset.univ : Finset G.ConnectedComponent).erase C, 1 :=
      Finset.sum_congr rfl fun K hK ↦
        hfiber_other K (Finset.ne_of_mem_erase hK)
    rw [hcon, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ C)]
  have hpos_C : 0 < (Finset.univ : Finset G.ConnectedComponent).card :=
    Finset.card_pos.mpr ⟨C, Finset.mem_univ C⟩
  rw [hsum_other] at hsum_eq
  have hfiber_C : (Finset.univ.filter fun D : H.ConnectedComponent ↦ mapC D = C).card = 1 := by
    omega
  obtain ⟨D_C, hDC_mem⟩ := Finset.card_pos.mp (by rw [hfiber_C]; exact Nat.zero_lt_one)
  have hDC_map : mapC D_C = C := (Finset.mem_filter.mp hDC_mem).2
  have hDC_sub : V(D_C.1) ⊆ V(C.1) \ X := fun z hz ↦
    ⟨hDC_map ▸ D_C.mem_vertexSet_mapOfLE deleteVerts_le hz,
     (vertexSet_deleteVerts G X ▸ D_C.property.le.vertexSet_mono hz).2⟩
  obtain ⟨y₀, hy₀D⟩ := D_C.property.nonempty
  have hCdel_conn : (C.1.deleteVerts X).Connected := by
    have hy₀V : y₀ ∈ V(C.1.deleteVerts X) := by
      rw [vertexSet_deleteVerts]; exact hDC_sub hy₀D
    refine connected_iff_forall_reachable.mpr ⟨⟨y₀, hy₀V⟩, fun a b ha hb ↦ ?_⟩
    have haH : a ∈ V(H) := by
      rw [vertexSet_deleteVerts]
      exact ⟨C.property.le.vertexSet_mono (vertexSet_deleteVerts C.1 X ▸ ha).1,
        (vertexSet_deleteVerts C.1 X ▸ ha).2⟩
    have hbH : b ∈ V(H) := by
      rw [vertexSet_deleteVerts]
      exact ⟨C.property.le.vertexSet_mono (vertexSet_deleteVerts C.1 X ▸ hb).1,
        (vertexSet_deleteVerts C.1 X ▸ hb).2⟩
    let Da := H.connectedComponentOf a haH
    let Db := H.connectedComponentOf b hbH
    have hDa_map : mapC Da = C := by
      dsimp only [mapC, Da]
      rw [ConnectedComponent.mapOfLE_connectedComponentOf]
      exact (C.eq_connectedComponentOf (vertexSet_deleteVerts C.1 X ▸ ha).1).symm
    have hDb_map : mapC Db = C := by
      dsimp only [mapC, Db]
      rw [ConnectedComponent.mapOfLE_connectedComponentOf]
      exact (C.eq_connectedComponentOf (vertexSet_deleteVerts C.1 X ▸ hb).1).symm
    have hcard_sub := Finset.card_le_one.mp (by rw [hfiber_C])
    have hDaDb : Da = Db := hcard_sub Da
      (Finset.mem_filter.mpr ⟨Finset.mem_univ Da, hDa_map⟩)
      Db (Finset.mem_filter.mpr ⟨Finset.mem_univ Db, hDb_map⟩)
    have hreachH : H.Reachable a b :=
      (H.connectedComponentOf_eq_connectedComponentOf_iff haH hbH).mp hDaDb
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hreachH
    have hwalk : ∀ {u v : α}, u ∈ V(C.1) → u ∈ V(H) → H.Walk u v →
        (C.1.deleteVerts X).Reachable u v := by
      intro u v huC huH q
      induction q with
      | nil =>
        exact Reachable.refl (by
          rw [vertexSet_deleteVerts]
          exact ⟨huC, (vertexSet_deleteVerts G X ▸ huH).2⟩)
      | @cons u₁ u₂ u₃ e he q ih =>
        have heG : G.IsLink e u₁ u₂ := he.mono deleteVerts_le
        have heC : C.1.IsLink e u₁ u₂ := (C.property.isClosedSubgraph.isLink_congr huC).mpr heG
        have he_link := he
        rw [deleteVerts_isLink] at he_link
        have he_del : (C.1.deleteVerts X).IsLink e u₁ u₂ := by
          rw [deleteVerts_isLink]
          exact ⟨heC, he_link.2⟩
        exact he_del.reachable.trans (ih heC.right_mem he.right_mem)
    exact hwalk (vertexSet_deleteVerts C.1 X ▸ ha).1 haH p
  have hCX_conn : (C.1.induce X).Connected := by
    rwa [← induce_eq_induce_of_isClosedSubgraph C.property.isClosedSubgraph hX_sub_C]
  have hCsdiff_conn : (C.1.induce (V(C.1) \ X)).Connected := by
    rwa [← deleteVerts_eq_induce_sdiff C.1 X]
  have hC_bond : C.1.IsBond (C.1.edgeCut X) :=
    (C.property.connected.isBond_edgeCut_iff hX_sub_C).mpr ⟨hCX_conn, hCsdiff_conn⟩
  obtain ⟨hcut_eq, hcut_sub⟩ :=
    edgeCut_subset_edgeSet_of_isClosedSubgraph C.property.isClosedSubgraph hX_sub_C
  rw [hcut_eq]
  exact (C.property.isClosedSubgraph.isBond_iff (hcut_eq ▸ hcut_sub)).mpr hC_bond

private lemma isEdgeCut_mem_iff_of_isClosedSubgraph {H : Graph α β} (hHG : H ≤c G)
    {T : Set α} {F : Set β} (hT : G.edgeCut T = F) (hFH : F ⊆ E(H)) :
    H.edgeCut (V(H) ∩ T) = F := by
  ext e
  simp only [mem_edgeCut_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨a, b, hab, ⟨_, haT⟩, hnb⟩
    rw [← hT, mem_edgeCut_iff]
    exact ⟨a, b, hab.mono hHG.le, haT, fun hbT ↦ hnb ⟨hab.right_mem, hbT⟩⟩
  · intro he
    have heH : e ∈ E(H) := hFH he
    have heT : e ∈ G.edgeCut T := hT ▸ he
    obtain ⟨a, b, habH⟩ := H.exists_isLink_of_mem_edgeSet heH
    rcases (habH.mono hHG.le).mem_edgeCut_iff.mp heT with ⟨haT, hbT⟩ | ⟨hbT, haT⟩
    · exact ⟨a, b, habH, ⟨habH.left_mem, haT⟩, fun h ↦ hbT h.2⟩
    · exact ⟨b, a, habH.symm, ⟨habH.right_mem, hbT⟩, fun h ↦ haT h.2⟩

/-- Every bond `F` of `G` corresponds to a pair `X₁, X₂ ∈ Λ(G)` partitioning its supporting
component `C` such that the components of `G - F` away from `C` match `G` and the components
mapping to `C` have vertex sets `X₁` and `X₂`. -/
theorem exists_inLambda_pair_of_isBond {F : Finset E(G)}
    (hF : G.IsBond (toEdgeSet G F)) :
    ∃ (C : G.ConnectedComponent) (X₁ X₂ : Set α),
      InLambda G X₁ ∧ InLambda G X₂ ∧ Disjoint X₁ X₂ ∧
      (∃ D₁ D₂ : (deleteEdgeFinset G F).ConnectedComponent,
        V(D₁.1) = X₁ ∧ V(D₂.1) = X₂) ∧
      (∀ D : (deleteEdgeFinset G F).ConnectedComponent,
        (ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D ≠ C ∧
          V(D.1) = V((ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D).1)) ∨
        V(D.1) = X₁ ∨ V(D.1) = X₂) := by
  obtain ⟨e₀, he₀F⟩ := hF.nonempty
  have he₀E : e₀ ∈ E(G) := toEdgeSet_subset_edgeSet G F he₀F
  obtain ⟨u₀, v₀, hu₀v₀⟩ := G.exists_isLink_of_mem_edgeSet he₀E
  let C := G.connectedComponentOf u₀ hu₀v₀.left_mem
  have he₀C : e₀ ∈ E(C.1) :=
    ((C.property.isClosedSubgraph.isLink_congr
      (G.mem_vertexSet_connectedComponentOf_self hu₀v₀.left_mem)).mpr hu₀v₀).edge_mem
  have hF_sub_C : toEdgeSet G F ⊆ E(C.1) :=
    hF.subset_edgeSet_of_isClosedSubgraph C.property.isClosedSubgraph he₀F he₀C
  have hFC_bond : C.1.IsBond (toEdgeSet G F) :=
    (C.property.isClosedSubgraph.isBond_iff hF_sub_C).mp hF
  obtain ⟨T, hT⟩ := isEdgeCut_iff.mp hF.isEdgeCut
  let X₁ := V(C.1) ∩ T
  let X₂ := V(C.1) \ T
  have hX₁_sub : X₁ ⊆ V(C.1) := Set.inter_subset_left
  have hX₂_sub : X₂ ⊆ V(C.1) := Set.sdiff_subset
  have hX₂_eq : V(C.1) \ X₁ = X₂ := by ext x; simp [X₁, X₂]
  have hX₁_eq : V(C.1) \ X₂ = X₁ := by ext x; simp [X₁, X₂]
  have hcut : C.1.edgeCut X₁ = toEdgeSet G F :=
    isEdgeCut_mem_iff_of_isClosedSubgraph C.property.isClosedSubgraph hT hF_sub_C
  have hsides := (C.property.connected.isBond_edgeCut_iff hX₁_sub).mp (hcut ▸ hFC_bond)
  rw [hX₂_eq] at hsides
  have hG₁_conn : (G.induce X₁).Connected := by
    rw [induce_eq_induce_of_isClosedSubgraph C.property.isClosedSubgraph hX₁_sub]; exact hsides.1
  have hG₂_conn : (G.induce X₂).Connected := by
    rw [induce_eq_induce_of_isClosedSubgraph C.property.isClosedSubgraph hX₂_sub]; exact hsides.2
  have hCD₁_conn : (C.1.deleteVerts X₁).Connected := by
    rw [deleteVerts_eq_induce_sdiff, hX₂_eq]; exact hsides.2
  have hCD₂_conn : (C.1.deleteVerts X₂).Connected := by
    rw [deleteVerts_eq_induce_sdiff, hX₁_eq]; exact hsides.1
  have hX₁_lam : InLambda G X₁ := (inLambda_def G X₁).mpr
    ⟨hX₁_sub.trans C.property.le.vertexSet_mono,
     by simpa [X₁] using hsides.1.nonempty,
     hG₁_conn, deleteVerts_componentCount_eq_of_connected hX₁_sub hCD₁_conn⟩
  have hX₂_lam : InLambda G X₂ := (inLambda_def G X₂).mpr
    ⟨hX₂_sub.trans C.property.le.vertexSet_mono,
     by simpa [X₂] using hsides.2.nonempty,
     hG₂_conn, deleteVerts_componentCount_eq_of_connected hX₂_sub hCD₂_conn⟩
  have hdisj : Disjoint X₁ X₂ := Set.disjoint_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ hx₂.2 hx₁.2
  let H := deleteEdgeFinset G F
  have hHcut : H.edgeCut T = ∅ := by
    dsimp only [H]
    rw [deleteEdgeFinset_def, edgeCut_deleteEdges, hT, Set.sdiff_self]
  have hX₁_le_H : C.1.induce X₁ ≤ H := by
    refine ⟨fun x hx ↦ by
        rw [vertexSet_deleteEdgeFinset]
        exact C.property.le.vertexSet_mono (hX₁_sub (by simpa using hx)),
      fun e x y hex ↦ ?_⟩
    rw [induce_isLink] at hex
    dsimp only [H]
    rw [deleteEdgeFinset_def, deleteEdges_isLink]
    refine ⟨hex.1.mono C.property.le, fun heF ↦ ?_⟩
    have heT : e ∈ G.edgeCut T := hT ▸ heF
    rcases (hex.1.mono C.property.le).mem_edgeCut_iff.mp heT with ⟨_, hyT⟩ | ⟨_, hxT⟩
    · exact hyT hex.2.2.2
    · exact hxT hex.2.1.2
  have hX₂_le_H : C.1.induce X₂ ≤ H := by
    refine ⟨fun x hx ↦ by
        rw [vertexSet_deleteEdgeFinset]
        exact C.property.le.vertexSet_mono (hX₂_sub (by simpa using hx)),
      fun e x y hex ↦ ?_⟩
    rw [induce_isLink] at hex
    dsimp only [H]
    rw [deleteEdgeFinset_def, deleteEdges_isLink]
    refine ⟨hex.1.mono C.property.le, fun heF ↦ ?_⟩
    have heT : e ∈ G.edgeCut T := hT ▸ heF
    rcases (hex.1.mono C.property.le).mem_edgeCut_iff.mp heT with ⟨hxT, _⟩ | ⟨hyT, _⟩
    · exact hex.2.1.2 hxT
    · exact hex.2.2.2 hyT
  have hcomp_V : ∀ D : H.ConnectedComponent,
      (ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D ≠ C ∧
          V(D.1) = V((ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D).1)) ∨
        V(D.1) = X₁ ∨ V(D.1) = X₂ := fun D ↦ by
    let K := ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D
    by_cases hKC : K = C
    · obtain ⟨z, hzD⟩ := D.property.nonempty
      have hzC : z ∈ V(C.1) := hKC ▸ D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G F) hzD
      by_cases hzT : z ∈ T
      · refine Or.inr (Or.inl (Set.Subset.antisymm ?_ ?_))
        · intro w hwD
          have hwC : w ∈ V(C.1) := hKC ▸ D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G F) hwD
          have hwT : w ∈ T := (D.property.connected.reachable hzD hwD).mono D.property.le
            |>.mem_of_edgeCut_eq_empty hHcut hzT
          exact ⟨hwC, hwT⟩
        · intro w hw
          have hreach : H.Reachable z w :=
            (hsides.1.reachable (by simpa using ⟨hzC, hzT⟩) (by simpa using hw)).mono hX₁_le_H
          rw [D.eq_connectedComponentOf hzD, H.mem_vertexSet_connectedComponentOf_iff]
          exact hreach
      · refine Or.inr (Or.inr (Set.Subset.antisymm ?_ ?_))
        · intro w hwD
          have hwC : w ∈ V(C.1) := hKC ▸ D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G F) hwD
          have hwT : w ∉ T := fun hwT ↦
            hzT ((D.property.connected.reachable hwD hzD).mono D.property.le
              |>.mem_of_edgeCut_eq_empty hHcut hwT)
          exact ⟨hwC, hwT⟩
        · intro w hw
          have hreach : H.Reachable z w :=
            (hsides.2.reachable (by simpa using ⟨hzC, hzT⟩) (by simpa using hw)).mono hX₂_le_H
          rw [D.eq_connectedComponentOf hzD, H.mem_vertexSet_connectedComponentOf_iff]
          exact hreach
    · refine Or.inl ⟨hKC, Set.Subset.antisymm (fun x hx ↦
          D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G F) hx) ?_⟩
      obtain ⟨z, hzD⟩ := D.property.nonempty
      have hzK : z ∈ V(K.1) := D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G F) hzD
      have hK_le_H : K.1 ≤ H := by
        refine ⟨fun x hx ↦ by
            rw [vertexSet_deleteEdgeFinset]; exact K.property.le.vertexSet_mono hx,
          fun e a b hab ↦ ?_⟩
        dsimp only [H]
        rw [deleteEdgeFinset_def, deleteEdges_isLink]
        refine ⟨hab.mono K.property.le, fun heF ↦ ?_⟩
        obtain ⟨x, y, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet (hF_sub_C heF)
        rcases (hab.mono K.property.le).eq_and_eq_or_eq_and_eq (hxy.mono C.property.le) with
          ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hKC (ConnectedComponent.eq_of_mem_of_mem hab.left_mem hxy.left_mem)
        · exact hKC (ConnectedComponent.eq_of_mem_of_mem hab.left_mem hxy.right_mem)
      intro x hxK
      have hreach : H.Reachable z x := (K.property.connected.reachable hzK hxK).mono hK_le_H
      rw [D.eq_connectedComponentOf hzD, H.mem_vertexSet_connectedComponentOf_iff]
      exact hreach
  obtain ⟨x₁, hx₁⟩ := ((inLambda_def G X₁).mp hX₁_lam).2.1
  obtain ⟨x₂, hx₂⟩ := ((inLambda_def G X₂).mp hX₂_lam).2.1
  have hx₁H : x₁ ∈ V(H) := by
    rw [vertexSet_deleteEdgeFinset]; exact ((inLambda_def G X₁).mp hX₁_lam).1 hx₁
  have hx₂H : x₂ ∈ V(H) := by
    rw [vertexSet_deleteEdgeFinset]; exact ((inLambda_def G X₂).mp hX₂_lam).1 hx₂
  let D₁ := H.connectedComponentOf x₁ hx₁H
  let D₂ := H.connectedComponentOf x₂ hx₂H
  have hD₁_map : ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D₁ = C := by
    rw [ConnectedComponent.mapOfLE_connectedComponentOf]
    exact (C.eq_connectedComponentOf (hX₁_sub hx₁)).symm
  have hD₂_map : ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D₂ = C := by
    rw [ConnectedComponent.mapOfLE_connectedComponentOf]
    exact (C.eq_connectedComponentOf (hX₂_sub hx₂)).symm
  have hVD₁ : V(D₁.1) = X₁ := by
    rcases hcomp_V D₁ with ⟨hneq, _⟩ | h | h
    · exact absurd hD₁_map hneq
    · exact h
    · exact absurd (h ▸ H.mem_vertexSet_connectedComponentOf_self hx₁H)
        (Set.disjoint_left.mp hdisj hx₁)
  have hVD₂ : V(D₂.1) = X₂ := by
    rcases hcomp_V D₂ with ⟨hneq, _⟩ | h | h
    · exact absurd hD₂_map hneq
    · exact absurd (h ▸ H.mem_vertexSet_connectedComponentOf_self hx₂H)
        (Set.disjoint_right.mp hdisj hx₂)
    · exact h
  exact ⟨C, X₁, X₂, hX₁_lam, hX₂_lam, hdisj, ⟨D₁, D₂, hVD₁, hVD₂⟩, hcomp_V⟩

private lemma isBCompatibleSub_iff_of_bond_partition [Finite V(G)] {F : Finset E(G)}
    {C : G.ConnectedComponent} {X₁ X₂ : Set α}
    (hcomp_D : ∃ D₁ D₂ : (deleteEdgeFinset G F).ConnectedComponent,
      V(D₁.1) = X₁ ∧ V(D₂.1) = X₂)
    (hcomp_V : ∀ D : (deleteEdgeFinset G F).ConnectedComponent,
      (ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D ≠ C ∧
        V(D.1) = V((ConnectedComponent.mapOfLE (deleteEdgeFinset_le G F) D).1)) ∨
      V(D.1) = X₁ ∨ V(D.1) = X₂)
    {A : Type w} [AddCommMonoid A] (b : V(G) → A) :
    IsBCompatibleSub G b F ↔ IsBCompatible G b ∧ sumOnSub G b X₁ = 0 ∧ sumOnSub G b X₂ = 0 := by
  let _ := Fintype.ofFinite V(G)
  let H := deleteEdgeFinset G F
  have hV_H : Finite V(H) := by rw [vertexSet_deleteEdgeFinset]; infer_instance
  let _ := Fintype.ofFinite V(H); classical
  have hsum_H_G : ∀ (S : Set α) (g : V(G) → A),
      (∑ v : V(H) with v.1 ∈ S, g ⟨v.1, (deleteEdgeFinset_le G F).vertexSet_mono v.2⟩) =
        ∑ v : V(G) with v.1 ∈ S, g v := by
    intro S g
    let eV : V(H) ≃ V(G) :=
      ⟨fun v ↦ ⟨v.1, (deleteEdgeFinset_le G F).vertexSet_mono v.2⟩,
       fun v ↦ ⟨v.1, by rw [vertexSet_deleteEdgeFinset]; exact v.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Finset.sum_equiv eV (fun v ↦ by simp [eV]) (fun _ _ ↦ rfl)
  constructor
  · intro hHS
    have hG : IsBCompatible G b := by
      rw [isBCompatible_def]
      exact ((isBCompatibleSub_def b F).mp hHS).of_isSpanningSubgraph
        (deleteEdgeFinset_isSpanningSubgraph G F)
    obtain ⟨D₁, D₂, hVD₁, hVD₂⟩ := hcomp_D
    have hs₁ : sumOnSub G b X₁ = 0 := by
      rw [sumOnSub_def, ← hVD₁, ← hsum_H_G]
      exact (H.isLocallyZeroSum_def _).mp ((isBCompatibleSub_def b F).mp hHS) D₁
    have hs₂ : sumOnSub G b X₂ = 0 := by
      rw [sumOnSub_def, ← hVD₂, ← hsum_H_G]
      exact (H.isLocallyZeroSum_def _).mp ((isBCompatibleSub_def b F).mp hHS) D₂
    exact ⟨hG, hs₁, hs₂⟩
  · rintro ⟨hG, hs₁, hs₂⟩
    rw [isBCompatibleSub_def, H.isLocallyZeroSum_def]
    intro D
    rw [hsum_H_G]
    rcases hcomp_V D with ⟨_, hVK⟩ | hV₁ | hV₂
    · rw [hVK]
      exact (G.isLocallyZeroSum_def b).mp ((isBCompatible_def G b).mp hG) _
    · rw [hV₁]; simpa only [sumOnSub_def] using hs₁
    · rw [hV₂]; simpa only [sumOnSub_def] using hs₂

end BondsAndLambda

/-! ### Theorem 1.6 (`Comparison`) -/

section ComparisonOfCoefficients

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Every `b'`-compatible bond is a `b`-compatible bond whenever `b` is locally zero-sum and
`α_{G, b} ≤ α_{G, b'}` on `Λ(G)`. -/
theorem isBCompatibleBond_of_isBCompatibleBond_of_assigning_le [Finite V(G)]
    {A : Type w} {A' : Type w'} [AddCommMonoid A] [AddCommMonoid A']
    {b : V(G) → A} {b' : V(G) → A'} (hb : IsBCompatible G b)
    (hle : ∀ X : {X : Set α // InLambda G X},
      inducedAssigning G b X ≤ inducedAssigning G b' X)
    {F : Finset E(G)} (hF : IsBCompatibleBond G b' F) :
    IsBCompatibleBond G b F := by
  have hF' := (isBCompatibleBond_def b' F).mp hF
  obtain ⟨_, X₁, X₂, hX₁, hX₂, _, hcomp_D, hcomp_V⟩ := exists_inLambda_pair_of_isBond hF'.1
  obtain ⟨_, hb'₁, hb'₂⟩ := (isBCompatibleSub_iff_of_bond_partition hcomp_D hcomp_V b').mp hF'.2
  have hle_zero : ∀ X : {X : Set α // InLambda G X},
      sumOnSub G b' X.1 = 0 → sumOnSub G b X.1 = 0 := fun X h0 ↦ by
    have h1 : inducedAssigning G b' X = 0 := (inducedAssigning_apply_eq_zero_iff b' X).mpr h0
    have hleX := hle X
    rw [h1] at hleX
    have h0' : inducedAssigning G b X = 0 := le_antisymm hleX (Fin.zero_le _)
    exact (inducedAssigning_apply_eq_zero_iff b X).mp h0'
  refine (isBCompatibleBond_def b F).mpr
    ⟨hF'.1, (isBCompatibleSub_iff_of_bond_partition hcomp_D hcomp_V b).mpr ⟨hb, ?_, ?_⟩⟩
  · exact hle_zero ⟨X₁, hX₁⟩ hb'₁
  · exact hle_zero ⟨X₂, hX₂⟩ hb'₂

/-- Every `b'`-compatible broken bond is a `b`-compatible broken bond whenever `b` is locally
zero-sum and `α_{G, b} ≤ α_{G, b'}` on `Λ(G)`. -/
theorem isBCompatibleBrokenBond_of_isBCompatibleBrokenBond_of_assigning_le [Finite V(G)]
    [LinearOrder E(G)] {A : Type w} {A' : Type w'} [AddCommMonoid A] [AddCommMonoid A']
    {b : V(G) → A} {b' : V(G) → A'} (hb : IsBCompatible G b)
    (hle : ∀ X : {X : Set α // InLambda G X},
      inducedAssigning G b X ≤ inducedAssigning G b' X)
    {B : Finset E(G)} (hB : IsBCompatibleBrokenBond G b' B) :
    IsBCompatibleBrokenBond G b B := by
  obtain ⟨F, e, hF, heF, hmax, rfl⟩ := (isBCompatibleBrokenBond_def b' B).mp hB
  exact (isBCompatibleBrokenBond_def b (F.erase e)).mpr
    ⟨F, e, isBCompatibleBond_of_isBCompatibleBond_of_assigning_le hb hle hF, heF, hmax, rfl⟩

private theorem isBCompatibleSub_of_bondMatroid_indep [Finite V(G)]
    {A : Type w} [AddCommMonoid A] {b : V(G) → A} (hb : IsBCompatible G b)
    {S : Finset E(G)} (hind : G.bondMatroid.Indep (toEdgeSet G S)) :
    IsBCompatibleSub G b S := by
  let _ := Fintype.ofFinite V(G)
  let H := deleteEdgeFinset G S
  have hV_H : Finite V(H) := by rw [vertexSet_deleteEdgeFinset]; infer_instance
  let _ := Fintype.ofFinite V(H); classical
  have hreach := (G.bondMatroid_indep_iff.mp hind).2
  rw [isBCompatibleSub_def, H.isLocallyZeroSum_def]
  intro D
  let C := ConnectedComponent.mapOfLE (deleteEdgeFinset_le G S) D
  obtain ⟨x₀, hx₀D⟩ := D.property.nonempty
  have hx₀C : x₀ ∈ V(C.1) := D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G S) hx₀D
  have hVD : V(D.1) = V(C.1) := Set.Subset.antisymm
    (fun y hy ↦ D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G S) hy)
    (fun y hy ↦ by
      have hG : G.Reachable x₀ y := (C.property.connected.reachable hx₀C hy).mono C.property.le
      have hH : H.Reachable x₀ y := by
        dsimp only [H]
        rw [deleteEdgeFinset_def]
        exact (hreach (x := x₀) (y := y)).mpr hG
      rw [D.eq_connectedComponentOf hx₀D, H.mem_vertexSet_connectedComponentOf_iff]
      exact hH)
  let eV : V(H) ≃ V(G) :=
    ⟨fun v ↦ ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩,
     fun v ↦ ⟨v.1, by rw [vertexSet_deleteEdgeFinset]; exact v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : (∑ v : V(H) with v.1 ∈ V(D.1),
      b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) =
      ∑ v : V(G) with v.1 ∈ V(C.1), b v := by
    rw [hVD]
    exact Finset.sum_equiv eV (fun v ↦ by simp [eV]) (fun _ _ ↦ rfl)
  rw [hsum]
  exact (G.isLocallyZeroSum_def b).mp ((isBCompatible_def G b).mp hb) C

/-- Combinatorial inclusion `nbbCount G b i ≤ nbbCount G b' i` under `α_{G, b} ≤ α_{G, b'}` on
`Λ(G)`. -/
theorem nbbCount_le_of_assigning_le [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    {A : Type w} {A' : Type w'} [AddCommMonoid A] [AddCommMonoid A']
    {b : V(G) → A} {b' : V(G) → A'} (hb : IsBCompatible G b) (hb' : IsBCompatible G b')
    (hle : ∀ X : {X : Set α // InLambda G X},
      inducedAssigning G b X ≤ inducedAssigning G b' X)
    (i : ℕ) :
    nbbCount G b i ≤ nbbCount G b' i := by
  let _ := Fintype.ofFinite E(G); classical
  rw [nbbCount_eq_card_filter G b i, nbbCount_eq_card_filter G b' i]
  refine Finset.card_le_card fun S hS ↦ ?_
  obtain ⟨hi, hS_compat, hS_nbb⟩ := (Finset.mem_filter.mp hS).2
  have hS_no_bond := not_isBond_subset_of_nbb hS_compat hS_nbb
  have hS_indep : G.bondMatroid.Indep (toEdgeSet G S) :=
    bondMatroid_indep_of_forall_not_isBond hS_no_bond
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi,
    isBCompatibleSub_of_bondMatroid_indep hb' hS_indep, fun B hB ↦ ?_⟩
  exact hS_nbb B (isBCompatibleBrokenBond_of_isBCompatibleBrokenBond_of_assigning_le hb hle hB)

/-- **Theorem 1.6 (`Comparison`)**: if `α = α_{G, b}` and `α' = α_{G, b'}` for locally zero-sum
functions `b ∈ Z(G, A)` and `b' ∈ Z(G, A')` satisfy `α X ≤ α' X` for all `X ∈ Λ(G)`, then the
signless coefficients satisfy `a_i(G, α) ≤ a_i(G, α')` for all `0 ≤ i ≤ m(G)`. -/
theorem assigningCoeff_le_of_assigning_le [Finite V(G)] [Finite E(G)]
    {α₀ α₁ : Assigning G} {A : Type w} {A' : Type w'}
    [AddCommGroup A] [Finite A] [AddCommGroup A'] [Finite A']
    {b : V(G) → A} {b' : V(G) → A'}
    (hb : IsBCompatible G b) (hb' : IsBCompatible G b')
    (hα₀ : inducedAssigning G b = α₀) (hα₁ : inducedAssigning G b' = α₁)
    (hle : ∀ X, α₀ X ≤ α₁ X) {i : ℕ} (hi : i ≤ G.cyclomaticNumber) :
    assigningCoeff G α₀ i ≤ assigningCoeff G α₁ i := by
  let _ := Fintype.ofFinite E(G)
  let _ : LinearOrder E(G) :=
    LinearOrder.lift' (Fintype.equivFin E(G)) (Fintype.equivFin E(G)).injective
  rw [assigningCoeff_eq_nbbCount hb hα₀ hi, assigningCoeff_eq_nbbCount hb' hα₁ hi]
  have hle' : ∀ X, inducedAssigning G b X ≤ inducedAssigning G b' X := fun X ↦ by
    simpa only [hα₀, hα₁] using hle X
  exact_mod_cast nbbCount_le_of_assigning_le hb hb' hle' i

/-- **Theorem 1.6 (`Comparison`, zero-specialization)**: `a_i(G, 0) ≤ a_i(G, α_{G, b})` for every
locally zero-sum `b ∈ Z(G, A)` and `0 ≤ i ≤ m(G)`. -/
theorem assigningCoeff_zero_le [Finite V(G)] [Finite E(G)]
    {A : Type w} [AddCommGroup A] [Finite A] {b : V(G) → A}
    (hb : IsBCompatible G b) {i : ℕ} (hi : i ≤ G.cyclomaticNumber) :
    assigningCoeff G 0 i ≤ assigningCoeff G (inducedAssigning G b) i :=
  assigningCoeff_le_of_assigning_le (A := ZMod 2) (A' := A)
    (isBCompatible_zero G) hb (inducedAssigning_zero G (ZMod 2)) rfl
    (fun _ ↦ Fin.zero_le _) hi

end ComparisonOfCoefficients

/-! ### Corollary 4.1: Positivity of Signless Coefficients for Bridgeless Graphs -/

section BridgelessPositivity

variable {α : Type u} {β : Type v} {G : Graph α β}

private noncomputable def greedyBondStep [DecidableEq E(G)]
    (I : Finset E(G)) (e : E(G)) : Finset E(G) := by
  classical exact if G.bondMatroid.Indep (toEdgeSet G (insert e I)) then insert e I else I

private lemma subset_foldl_greedyBondStep [DecidableEq E(G)]
    (xs : List E(G)) (acc : Finset E(G)) :
    acc ⊆ xs.foldl (greedyBondStep (G := G)) acc := by
  induction xs generalizing acc with
  | nil => exact Finset.Subset.rfl
  | cons a tail ih =>
    refine Finset.Subset.trans ?_ (ih _)
    dsimp only [greedyBondStep]
    split_ifs <;> [exact Finset.subset_insert a acc; exact Finset.Subset.rfl]

private lemma indep_foldl_greedyBondStep [DecidableEq E(G)]
    (xs : List E(G)) (acc : Finset E(G))
    (hacc : G.bondMatroid.Indep (toEdgeSet G acc)) :
    G.bondMatroid.Indep (toEdgeSet G (xs.foldl (greedyBondStep (G := G)) acc)) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a tail ih =>
    refine ih _ ?_
    dsimp only [greedyBondStep]
    split_ifs with h
    · exact h
    · exact hacc

private lemma mem_foldl_greedyBondStep_of_indep [DecidableEq E(G)]
    (xs : List E(G)) (acc : Finset E(G)) {e : E(G)} (he : e ∈ xs)
    (hind : G.bondMatroid.Indep (toEdgeSet G (insert e (xs.foldl (greedyBondStep (G := G)) acc)))) :
    e ∈ xs.foldl (greedyBondStep (G := G)) acc := by
  induction xs generalizing acc with
  | nil => cases he
  | cons a tail ih =>
    rcases List.mem_cons.mp he with rfl | htail
    · have hsub : insert e acc ⊆ insert e (tail.foldl (greedyBondStep (G := G))
          (greedyBondStep (G := G) acc e)) :=
        Finset.insert_subset_insert e (subset_foldl_greedyBondStep (e :: tail) acc)
      have hind_step : G.bondMatroid.Indep (toEdgeSet G (insert e acc)) :=
        hind.subset (toEdgeSet_subset_iff.mpr hsub)
      have he_step : e ∈ greedyBondStep (G := G) acc e := by
        dsimp only [greedyBondStep]
        split_ifs
        exact Finset.mem_insert_self e acc
      exact subset_foldl_greedyBondStep tail _ he_step
    · exact ih (greedyBondStep (G := G) acc a) htail hind

private lemma exists_prefix_not_indep_of_not_mem_foldl [LinearOrder E(G)]
    (xs : List E(G)) (hsort : xs.SortedGT) (acc : Finset E(G))
    (hacc : G.bondMatroid.Indep (toEdgeSet G acc))
    (hacc_gt : ∀ x ∈ acc, ∀ y ∈ xs, y < x) {e : E(G)} (he : e ∈ xs)
    (hnot : e ∉ xs.foldl (greedyBondStep (G := G)) acc) :
    ∃ I₀ ⊆ xs.foldl (greedyBondStep (G := G)) acc,
      G.bondMatroid.Indep (toEdgeSet G I₀) ∧
      (∀ x ∈ I₀, e < x) ∧ ¬ G.bondMatroid.Indep (toEdgeSet G (insert e I₀)) := by
  induction xs generalizing acc with
  | nil => cases he
  | cons a tail ih =>
    have hcons := List.sortedGT_cons.mp hsort
    have ha_gt : ∀ y ∈ tail, y < a := hcons.1
    have htail_sort : tail.SortedGT := hcons.2
    rcases List.mem_cons.mp he with rfl | htail
    · have hnot_step : e ∉ greedyBondStep (G := G) acc e := fun h ↦
        hnot (subset_foldl_greedyBondStep tail _ h)
      have hnot_indep : ¬ G.bondMatroid.Indep (toEdgeSet G (insert e acc)) := fun h ↦ by
        apply hnot_step
        dsimp only [greedyBondStep]
        split_ifs
        exact Finset.mem_insert_self e acc
      exact ⟨acc, subset_foldl_greedyBondStep (e :: tail) acc, hacc,
        fun x hx ↦ hacc_gt x hx e List.mem_cons_self, hnot_indep⟩
    · have hacc'_indep : G.bondMatroid.Indep (toEdgeSet G (greedyBondStep (G := G) acc a)) := by
        dsimp only [greedyBondStep]
        split_ifs with h
        · exact h
        · exact hacc
      have hacc'_gt : ∀ x ∈ greedyBondStep (G := G) acc a, ∀ y ∈ tail, y < x := by
        intro x hx y hy
        dsimp only [greedyBondStep] at hx
        split_ifs at hx with h
        · rcases Finset.mem_insert.mp hx with rfl | hx_acc
          · exact ha_gt y hy
          · exact hacc_gt x hx_acc y (List.mem_cons_of_mem a hy)
        · exact hacc_gt x hx y (List.mem_cons_of_mem a hy)
      exact ih htail_sort (greedyBondStep (G := G) acc a) hacc'_indep hacc'_gt htail hnot

/-- A bridgeless finite multigraph with any linear order on `E(G)` admits a bond-matroid base
(of cardinality `G.cyclomaticNumber`) containing no broken bond. -/
theorem exists_brokenBondFree_card_eq_cyclomaticNumber_of_bridgeless [Finite V(G)] [Finite E(G)]
    [LinearOrder E(G)] (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ I : Finset E(G), I.card = G.cyclomaticNumber ∧ ∀ B, IsBrokenBond G B → ¬ B ⊆ I := by
  let _ := Fintype.ofFinite E(G)
  let L : List E(G) := (Finset.univ : Finset E(G)).sort (· ≥ ·)
  let I := L.foldl (greedyBondStep (G := G)) ∅
  have hL_sort : L.SortedGT := Finset.sortedGT_sort Finset.univ
  have hI_indep : G.bondMatroid.Indep (toEdgeSet G I) :=
    indep_foldl_greedyBondStep L ∅ (by simp)
  have hI_base : G.bondMatroid.IsBase (toEdgeSet G I) := by
    refine hI_indep.isBase_of_maximal fun J hJ hIJ ↦ ?_
    refine Set.Subset.antisymm hIJ fun x hxJ ↦ ?_
    have hxE : x ∈ E(G) := by rw [← G.bondMatroid_ground]; exact hJ.subset_ground hxJ
    let e : E(G) := ⟨x, hxE⟩
    have he_mem : e ∈ L := (Finset.mem_sort (· ≥ ·)).mpr (Finset.mem_univ e)
    have hins_indep : G.bondMatroid.Indep (toEdgeSet G (insert e I)) := by
      refine hJ.subset ?_
      rw [toEdgeSet_insert]
      exact Set.insert_subset hxJ hIJ
    have heI : e ∈ I := mem_foldl_greedyBondStep_of_indep L ∅ he_mem hins_indep
    exact (coe_mem_toEdgeSet_iff (G := G) e).mpr heI
  have hI_card : I.card = G.cyclomaticNumber := by
    rw [← ncard_toEdgeSet G I, hI_base.ncard_eq_rank, G.bondMatroid_rank_eq]
  refine ⟨I, hI_card, fun B hB hBI ↦ ?_⟩
  obtain ⟨F, eF, hF_bond, heF_mem, hF_max, rfl⟩ := (isBrokenBond_def G B).mp hB
  have hF_cir : G.bondMatroid.IsCircuit (toEdgeSet G F) := G.bondMatroid_isCircuit_iff.mpr hF_bond
  have heF_not_I : eF ∉ I := fun heI ↦ by
    have hF_sub_I : toEdgeSet G F ⊆ toEdgeSet G I := by
      rw [toEdgeSet_subset_iff, ← Finset.insert_erase heF_mem]
      exact Finset.insert_subset_iff.mpr ⟨heI, hBI⟩
    exact hF_cir.dep.not_indep (hI_indep.subset hF_sub_I)
  have heF_L : eF ∈ L := (Finset.mem_sort (· ≥ ·)).mpr (Finset.mem_univ eF)
  obtain ⟨I₀, hI₀_sub, hI₀_indep, hI₀_gt, hI₀_dep⟩ :=
    exists_prefix_not_indep_of_not_mem_foldl L hL_sort ∅ (by simp)
      (fun _ hx ↦ (Finset.notMem_empty _ hx).elim) heF_L heF_not_I
  have hdep : G.bondMatroid.Dep (toEdgeSet G (insert eF I₀)) :=
    Matroid.dep_iff.mpr ⟨hI₀_dep, by rw [G.bondMatroid_ground]; exact toEdgeSet_subset_edgeSet G _⟩
  obtain ⟨C, hC_sub, hC_cir⟩ := hdep.exists_isCircuit_subset
  by_cases hCF : C = toEdgeSet G F
  · have hB_sub_I₀ : toEdgeSet G (F.erase eF) ⊆ toEdgeSet G I₀ := by
      rw [toEdgeSet_erase, ← hCF]
      intro x hx
      have hxC := hC_sub hx.1
      rw [toEdgeSet_insert, Set.mem_insert_iff] at hxC
      rcases hxC with rfl | hxI₀
      · exact absurd rfl hx.2
      · exact hxI₀
    have hB_sub_I₀' : F.erase eF ⊆ I₀ := toEdgeSet_subset_iff.mp hB_sub_I₀
    have hB_empty : F.erase eF = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hy_lt : y < eF := lt_of_le_of_ne (hF_max y (Finset.mem_of_mem_erase hy))
        (Finset.ne_of_mem_erase hy)
      have hy_gt : eF < y := hI₀_gt y (hB_sub_I₀' hy)
      exact absurd (hy_lt.trans hy_gt) (lt_irrefl y)
    have hF_sing : F = {eF} := by
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hne
        have hy' : y ∈ F.erase eF := Finset.mem_erase.mpr ⟨hne, hy⟩
        rw [hB_empty] at hy'
        exact Finset.notMem_empty y hy'
      · rintro rfl; exact heF_mem
    have hF_set : toEdgeSet G F = {eF.1} := by
      rw [hF_sing]
      ext x
      simp only [mem_toEdgeSet_iff, Finset.mem_singleton, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, heq⟩ ↦ heq ▸ rfl, fun heq ↦ ⟨heq ▸ eF.2, Subtype.ext heq⟩⟩
    exact hbr eF.1 (G.isBond_singleton_iff_isBridge.mp (hF_set ▸ hF_bond))
  · obtain ⟨C', hC'_sub, hC'_cir⟩ := hC_cir.elimination hF_cir hCF eF.1
    have hC'_sub_I : C' ⊆ toEdgeSet G I := fun x hx ↦ by
      have hxCF := hC'_sub hx
      rw [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff] at hxCF
      rcases hxCF.1 with hxC | hxF
      · have hxins := hC_sub hxC
        rw [toEdgeSet_insert, Set.mem_insert_iff] at hxins
        rcases hxins with rfl | hxI₀
        · exact absurd rfl hxCF.2
        · exact (toEdgeSet_subset_iff.mpr hI₀_sub) hxI₀
      · have hB_eq : toEdgeSet G (F.erase eF) = toEdgeSet G F \ {eF.1} := toEdgeSet_erase G eF F
        have hxB : x ∈ toEdgeSet G (F.erase eF) := by
          rw [hB_eq]; exact ⟨hxF, hxCF.2⟩
        exact (toEdgeSet_subset_iff.mpr hBI) hxB
    exact hC'_cir.dep.not_indep (hI_indep.subset hC'_sub_I)

/-- On a bridgeless finite multigraph, `0 < brokenBondFreeCount G i` for every
`0 ≤ i ≤ G.cyclomaticNumber`. -/
theorem brokenBondFreeCount_pos_of_bridgeless [Finite V(G)] [Finite E(G)] [LinearOrder E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) {i : ℕ} (hi : i ≤ G.cyclomaticNumber) :
    0 < brokenBondFreeCount G i := by
  let _ := Fintype.ofFinite E(G); classical
  obtain ⟨I, hI_card, hI_nbb⟩ := exists_brokenBondFree_card_eq_cyclomaticNumber_of_bridgeless hbr
  obtain ⟨S, hSI, hS_card⟩ := Finset.exists_subset_card_eq (hi.trans_eq hI_card.symm)
  rw [brokenBondFreeCount_def, Nat.card_pos_iff]
  exact ⟨⟨S, hS_card, fun B hB hBS ↦ hI_nbb B hB (hBS.trans hSI)⟩, inferInstance⟩

/-- On a bridgeless finite multigraph, every signless flow-polynomial coefficient `a_i(G, 0)`
(`0 ≤ i ≤ m(G)`) is strictly positive. -/
theorem assigningCoeff_zero_pos_of_bridgeless [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) {i : ℕ} (hi : i ≤ G.cyclomaticNumber) :
    0 < assigningCoeff G 0 i := by
  let _ := Fintype.ofFinite E(G)
  let _ : LinearOrder E(G) :=
    LinearOrder.lift' (Fintype.equivFin E(G)) (Fintype.equivFin E(G)).injective
  rw [assigningCoeff_zero_eq_brokenBondFreeCount hi]
  exact_mod_cast brokenBondFreeCount_pos_of_bridgeless hbr hi

/-- **Corollary 4.1**: on a bridgeless finite multigraph `G`, every signless coefficient
`a_i(G, α)` (`0 ≤ i ≤ m(G)`) of the assigning polynomial `F(G, α; k)` (`α = α_{G, b}` with
`b ∈ Z(G, A)`) is strictly positive. -/
theorem assigningCoeff_pos_of_bridgeless [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) {α₀ : Assigning G} {A : Type w} [AddCommGroup A] [Finite A]
    {b : V(G) → A} (hb : IsBCompatible G b) (hα : inducedAssigning G b = α₀)
    {i : ℕ} (hi : i ≤ G.cyclomaticNumber) :
    0 < assigningCoeff G α₀ i := by
  have hpos := assigningCoeff_zero_pos_of_bridgeless hbr hi
  have hle := assigningCoeff_zero_le hb hi
  rw [hα] at hle
  exact lt_of_lt_of_le hpos hle

end BridgelessPositivity

/-! ### Theorem 4.2 (`Decomposition Formula`) -/

section DecompositionFormula

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Theorem 4.2 (`Decomposition Formula`, nowhere-zero flows)**:
`∑_{b ∈ Z(G, A)} F*(G, b; A) = (|A| - 1)^{|E(G)|}`. -/
theorem sum_nowhereZeroFlowCountAt [Finite V(G)] [Finite E(G)] (A : Type w)
    [AddCommGroup A] [Fintype A] :
    let _ := Fintype.ofFinite V(G)
    let _ := Classical.decEq V(G)
    let _ := Classical.decPred (IsBCompatible G (A := A))
    ∑ b ∈ (Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G),
      nowhereZeroFlowCountAt G A b = (Fintype.card A - 1) ^ E(G).ncard := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G)
  let _ := Classical.decEq V(G); let _ := Classical.decPred (IsBCompatible G (A := A))
  classical
  let o := Orientation.ofEdgeEnds G
  let NZ := E(G) → ({a : A | a ≠ 0} : Set A)
  let univNZ : Finset NZ := Finset.univ
  have hmaps : (univNZ : Set NZ).MapsTo (fun f ↦ o.boundary fun e ↦ (f e).1)
      ↑((Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G)) := by
    intro f _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, isBCompatible_def]
    exact o.isLocallyZeroSum_boundary fun e ↦ (f e).1
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hEcard : Fintype.card E(G) = E(G).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hLHS : univNZ.card = (Fintype.card A - 1) ^ E(G).ncard := by
    rw [Finset.card_univ, Fintype.card_fun, Set.card_ne_eq (0 : A), hEcard]
  have hRHS : (∑ b ∈ (Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G),
      (univNZ.filter fun f ↦ (o.boundary fun e ↦ (f e).1) = b).card) =
      ∑ b ∈ (Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G),
        nowhereZeroFlowCountAt G A b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← nowhereZeroFlowCountAtWith_eq o A b, nowhereZeroFlowCountAtWith_def]
    dsimp only [univNZ]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun f ↦ ⟨fun e ↦ (f.1 e).1, f.2, fun e ↦ (f.1 e).2⟩
        invFun := fun g ↦ ⟨fun e ↦ ⟨g.1 e, g.2.2 e⟩, g.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← hLHS, hsum, hRHS]

/-- **Theorem 4.2 (`Decomposition Formula`, all flows)**:
`∑_{b ∈ Z(G, A)} F(G, b; A) = |A|^{|E(G)|}`. -/
theorem sum_flowCountAt [Finite V(G)] [Finite E(G)] (A : Type w)
    [AddCommGroup A] [Fintype A] :
    let _ := Fintype.ofFinite V(G)
    let _ := Classical.decEq V(G)
    let _ := Classical.decPred (IsBCompatible G (A := A))
    ∑ b ∈ (Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G),
      flowCountAt G A b = Fintype.card A ^ E(G).ncard := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G)
  let _ := Classical.decEq V(G); let _ := Classical.decPred (IsBCompatible G (A := A))
  classical
  let o := Orientation.ofEdgeEnds G
  let univF : Finset (E(G) → A) := Finset.univ
  have hmaps : (univF : Set (E(G) → A)).MapsTo (fun f ↦ o.boundary f)
      ↑((Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G)) := by
    intro f _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, isBCompatible_def]
    exact o.isLocallyZeroSum_boundary f
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hEcard : Fintype.card E(G) = E(G).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hLHS : univF.card = Fintype.card A ^ E(G).ncard := by
    rw [Finset.card_univ, Fintype.card_fun, hEcard]
  have hRHS : (∑ b ∈ (Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G),
      (univF.filter fun f ↦ o.boundary f = b).card) =
      ∑ b ∈ (Finset.univ : Finset (V(G) → A)).filter (IsBCompatible G), flowCountAt G A b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← flowCountAtWith_eq o A b, flowCountAtWith_def]
    dsimp only [univF]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [← hLHS, hsum, hRHS]

end DecompositionFormula

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Theorem 1.6 (`Comparison`), Corollary 4.1, and Theorem 4.2:
on the `3`-edge `Bool`-banana multigraph `B₃` over `ZMod 3`, comparing `b₀ = 0` (`α = 0`) with
`b₁ = (1, -1)` gives `0 < a_i(B₃, 0) ≤ a_i(B₃, α_{B₃, b₁})` with strict inequality
`a₂(B₃, 0) = 2 < 3 = a₂(B₃, α_{B₃, b₁})`, and decomposition sum `8 = (3 - 1)^3`. -/
theorem witness_banana_three_comparison_and_decomposition :
    let B₃ := Graph.banana false true (Set.univ : Set (Fin 3))
    let b₀ : V(B₃) → ZMod 3 := 0
    let b₁ : V(B₃) → ZMod 3 := fun v ↦ if v.1 = false then 1 else -1
    IsBCompatible B₃ b₀ ∧ IsBCompatible B₃ b₁ ∧
      (∀ i ≤ B₃.cyclomaticNumber,
        0 < assigningCoeff B₃ (inducedAssigning B₃ b₀) i ∧
        assigningCoeff B₃ (inducedAssigning B₃ b₀) i ≤
          assigningCoeff B₃ (inducedAssigning B₃ b₁) i) ∧
      (assigningCoeff B₃ (inducedAssigning B₃ b₀) 2 = 2 ∧
        assigningCoeff B₃ (inducedAssigning B₃ b₁) 2 = 3) ∧
      (let _ := Fintype.ofFinite V(B₃)
       let _ := Classical.decEq V(B₃)
       let _ := Classical.decPred (IsBCompatible B₃ (A := ZMod 3))
       ∑ b ∈ (Finset.univ : Finset (V(B₃) → ZMod 3)).filter (IsBCompatible B₃),
         nowhereZeroFlowCountAt B₃ (ZMod 3) b = 8) := by
  dsimp only
  let B₃ := Graph.banana false true (Set.univ : Set (Fin 3))
  let b₀ : V(B₃) → ZMod 3 := 0
  let b₁ : V(B₃) → ZMod 3 := fun v ↦ if v.1 = false then 1 else -1
  let _ := Fintype.ofFinite V(B₃); let _ := Fintype.ofFinite E(B₃)
  classical
  have hconn : B₃.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  have hb₀ : IsBCompatible B₃ b₀ := isBCompatible_zero B₃
  have hb₁ : IsBCompatible B₃ b₁ := (Connected.isBCompatible_iff_isZeroSum hconn b₁).mpr <| by
    rw [isZeroSum_def]
    have huniv : (Finset.univ : Finset V(B₃)) =
        {⟨false, by simp [B₃]⟩, ⟨true, by simp [B₃]⟩} := by
      ext ⟨x, _⟩; cases x <;> simp
    rw [huniv, Finset.sum_pair (by simp)]
    decide
  have hbr : ∀ e, ¬ B₃.IsBridge e := fun e he ↦ by
    by_cases heE : e ∈ E(B₃)
    · obtain ⟨f, hfe⟩ := exists_ne e
      exact Graph.not_isBridge_banana (Set.mem_univ f) hfe he
    · exact heE he.mem_edgeSet
  have hcardV : V(B₃).ncard = 2 := by
    rw [vertexSet_banana]; exact Set.ncard_pair (by decide)
  have hcardE : E(B₃).ncard = 3 := by
    rw [edgeSet_banana]; simp
  have hcyc : B₃.cyclomaticNumber = 2 := by
    rw [cyclomaticNumber_def, componentCount_banana Set.univ_nonempty, hcardV, hcardE]
  have ha_le : ∀ i ≤ B₃.cyclomaticNumber,
      0 < assigningCoeff B₃ (inducedAssigning B₃ b₀) i ∧
      assigningCoeff B₃ (inducedAssigning B₃ b₀) i ≤
        assigningCoeff B₃ (inducedAssigning B₃ b₁) i := fun i hi ↦
    ⟨assigningCoeff_pos_of_bridgeless hbr hb₀ rfl hi,
     by simpa [b₀, inducedAssigning_zero] using assigningCoeff_zero_le hb₁ hi⟩
  have hcardS : ∀ S : Finset E(B₃),
      (deleteEdgeFinset B₃ S).cyclomaticNumber = if S = Finset.univ then 0 else 2 - S.card := by
    intro S
    by_cases hSu : S = Finset.univ
    · subst hSu
      have hE0 : E(deleteEdgeFinset B₃ (Finset.univ : Finset E(B₃))) = ∅ := by
        ext e
        simp only [edgeSet_deleteEdgeFinset, Set.mem_sdiff, mem_toEdgeSet_iff,
          Finset.mem_univ, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro he; exact ⟨he, trivial⟩
      have hcompS : (deleteEdgeFinset B₃ (Finset.univ : Finset E(B₃))).componentCount = 2 := by
        have hno :
            deleteEdgeFinset B₃ (Finset.univ : Finset E(B₃)) = Graph.noEdge V(B₃) (Fin 3) := by
          refine Graph.ext (vertexSet_deleteEdgeFinset B₃ _) fun e x y ↦ ?_
          simp only [noEdge_isLink, iff_false]
          intro h
          have hem := h.edge_mem
          rw [hE0] at hem
          exact hem
        rw [hno, componentCount_noEdge, hcardV]
      rw [cyclomaticNumber_def, hE0, Set.ncard_empty, zero_add, hcompS,
        vertexSet_deleteEdgeFinset, hcardV]
      simp
    · have hne : (E(B₃) \ toEdgeSet B₃ S).Nonempty := by
        have hne_sub : (Finset.univ \ S : Finset E(B₃)).Nonempty :=
          Finset.sdiff_nonempty.mpr fun h ↦
            hSu (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x))
        obtain ⟨e, he⟩ := hne_sub
        exact ⟨e.1, e.2, fun h ↦ (Finset.mem_sdiff.mp he).2 ((coe_mem_toEdgeSet_iff e).mp h)⟩
      have hdel : deleteEdgeFinset B₃ S = Graph.banana false true (E(B₃) \ toEdgeSet B₃ S) := by
        rw [deleteEdgeFinset_def, Graph.banana_deleteEdges]; simp [B₃]
      have hcompS : (deleteEdgeFinset B₃ S).componentCount = 1 := by
        rw [hdel]; exact componentCount_banana hne
      have hVdel : V(deleteEdgeFinset B₃ S).ncard = 2 := by
        rw [vertexSet_deleteEdgeFinset, hcardV]
      have hEdel : E(deleteEdgeFinset B₃ S).ncard + S.card = 3 := by
        have hsum_nc := Set.ncard_sdiff_add_ncard_of_subset
          (toEdgeSet_subset_edgeSet B₃ S) (Set.toFinite _)
        rw [hcardE, ncard_toEdgeSet] at hsum_nc
        rwa [edgeSet_deleteEdgeFinset]
      rw [cyclomaticNumber_def, hcompS, hVdel]
      simp only [hSu, ↓reduceIte]
      omega
  have hcardE3 : Fintype.card E(B₃) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcardE]
  have hcoeff0_term : ∀ S : Finset E(B₃),
      ((-1 : Polynomial ℤ) ^ S.card *
          Polynomial.X ^ (deleteEdgeFinset B₃ S).cyclomaticNumber).coeff 0 =
        if 2 ≤ S.card then (-1 : ℤ) ^ S.card else 0 := fun S ↦ by
    have hneg : (-1 : Polynomial ℤ) ^ S.card = Polynomial.C ((-1 : ℤ) ^ S.card) := by simp
    rw [hneg, Polynomial.coeff_C_mul_X_pow, hcardS S]
    by_cases hSu : S = Finset.univ
    · subst hSu
      have hc : (Finset.univ : Finset E(B₃)).card = 3 := by rw [Finset.card_univ, hcardE3]
      simp [hc]
    · have hS_le : S.card ≤ 3 := by
        have h := Finset.card_le_univ S
        rw [hcardE3] at h
        exact h
      have hne_univ : S.card ≠ 3 := fun hc ↦
        hSu (Finset.eq_univ_of_card S (by rw [hcardE3, hc]))
      by_cases h2 : 2 ≤ S.card
      · have hsub : 2 - S.card = 0 := by omega
        simp [hSu, h2, hsub]
      · have hsub : 0 ≠ 2 - S.card := by omega
        simp [hSu, h2, hsub]
  have hpoly_coeff_sum : ∀ (s : Finset (Finset E(B₃))) (f : Finset E(B₃) → Polynomial ℤ),
      (∑ S ∈ s, f S).coeff 0 = ∑ S ∈ s, (f S).coeff 0 := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert S s hS ih => rw [Finset.sum_insert hS, Finset.sum_insert hS, Polynomial.coeff_add, ih]
  have hsum_ge2 : (∑ S : Finset E(B₃), if 2 ≤ S.card then (-1 : ℤ) ^ S.card else 0) = 2 := by
    have hpow_i : ∀ i : ℕ,
        (Finset.univ.filter fun S : Finset E(B₃) ↦ S.card = i).card = Nat.choose 3 i := by
      intro i
      have hfilt_eq :
          (Finset.univ.filter fun S : Finset E(B₃) ↦ S.card = i) =
            Finset.univ.powersetCard i := by
        ext S; simp
      rw [hfilt_eq, Finset.card_powersetCard, Finset.card_univ, hcardE3]
    have hpart : (Finset.univ : Finset (Finset E(B₃))) =
        (Finset.range 4).biUnion
          fun i ↦ Finset.univ.filter fun S : Finset E(B₃) ↦ S.card = i := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      have hS_le : S.card ≤ 3 := by
        have h := Finset.card_le_univ S
        rw [hcardE3] at h
        exact h
      exact ⟨S.card, Nat.lt_succ_of_le hS_le, rfl⟩
    have hdisj : ((Finset.range 4) : Set ℕ).PairwiseDisjoint
        fun i ↦ (Finset.univ : Finset (Finset E(B₃))).filter fun S ↦ S.card = i := by
      intro i _ j _ hij
      exact Finset.disjoint_filter.mpr fun S _ hi hj ↦ hij (hi.symm.trans hj)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hterm (i : ℕ) :
        ∑ S ∈ (Finset.univ : Finset (Finset E(B₃))).filter (fun S ↦ S.card = i),
          (if 2 ≤ S.card then (-1 : ℤ) ^ S.card else 0) =
          (if 2 ≤ i then (-1 : ℤ) ^ i else 0) * (Nat.choose 3 i : ℤ) := by
      have hcon : ∑ S ∈ (Finset.univ : Finset (Finset E(B₃))).filter (fun S ↦ S.card = i),
            (if 2 ≤ S.card then (-1 : ℤ) ^ S.card else 0) =
          ∑ _ ∈ (Finset.univ : Finset (Finset E(B₃))).filter (fun S ↦ S.card = i),
            (if 2 ≤ i then (-1 : ℤ) ^ i else 0) :=
        Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hpow_i i, mul_comm]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    decide
  have ha₀_2 : assigningCoeff B₃ (inducedAssigning B₃ b₀) 2 = 2 := by
    rw [assigningCoeff_def, hcyc, Nat.sub_self, assigningPoly_eq_sum_isBCompatible hb₀,
      compatiblePoly_eq_sum, hpoly_coeff_sum]
    have heq0 : (Finset.univ : Finset (Finset E(B₃))).filter (IsBCompatibleSub B₃ b₀) =
        Finset.univ := by
      ext S; simp [b₀, isBCompatibleSub_zero]
    rw [heq0, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul]
    rw [Finset.sum_congr rfl fun S _ ↦ hcoeff0_term S, hsum_ge2]
  have ha₁_2 : assigningCoeff B₃ (inducedAssigning B₃ b₁) 2 = 3 := by
    rw [assigningCoeff_def, hcyc, Nat.sub_self, assigningPoly_eq_sum_isBCompatible hb₁,
      compatiblePoly_eq_sum, hpoly_coeff_sum]
    have heq1 : (Finset.univ : Finset (Finset E(B₃))).filter (IsBCompatibleSub B₃ b₁) =
        (Finset.univ : Finset (Finset E(B₃))).erase Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hS hSu
        rw [hSu] at hS
        have hS' := (isBCompatibleSub_def b₁ Finset.univ).mp hS
        have hE0 : E(deleteEdgeFinset B₃ (Finset.univ : Finset E(B₃))) = ∅ := by
          ext e
          simp only [edgeSet_deleteEdgeFinset, Set.mem_sdiff, mem_toEdgeSet_iff,
            Finset.mem_univ, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro he; exact ⟨he, trivial⟩
        let H0 := deleteEdgeFinset B₃ (Finset.univ : Finset E(B₃))
        have hfH0 : false ∈ V(H0) := by rw [vertexSet_deleteEdgeFinset]; simp [B₃]
        let C0 := H0.connectedComponentOf false hfH0
        have hVC0 : V(C0.1) = {false} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨H0.mem_vertexSet_connectedComponentOf_self hfH0, fun w hw ↦ by
            rw [H0.mem_vertexSet_connectedComponentOf_iff hfH0] at hw
            obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hw
            cases p with
            | nil => rfl
            | cons e he _ =>
              have hem := he.edge_mem
              rw [hE0] at hem
              exact absurd hem (Set.notMem_empty e)⟩
        have hC0 := (H0.isLocallyZeroSum_def _).mp hS' C0
        have hfilt : (Finset.univ.filter fun w : V(H0) ↦ w.1 ∈ V(C0.1)) =
            {⟨false, hfH0⟩} := by ext ⟨w, _⟩; cases w <;> simp [hVC0]
        rw [hfilt, Finset.sum_singleton] at hC0
        dsimp only [b₁] at hC0
        simp only [↓reduceIte] at hC0
        exact absurd hC0 (by decide)
      · intro hSne
        have hne : (E(B₃) \ toEdgeSet B₃ S).Nonempty := by
          have hne_sub : (Finset.univ \ S : Finset E(B₃)).Nonempty :=
            Finset.sdiff_nonempty.mpr fun h ↦
              hSne (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x))
          obtain ⟨e, he⟩ := hne_sub
          exact ⟨e.1, e.2, fun h ↦ (Finset.mem_sdiff.mp he).2 ((coe_mem_toEdgeSet_iff e).mp h)⟩
        have hdel : deleteEdgeFinset B₃ S = Graph.banana false true (E(B₃) \ toEdgeSet B₃ S) := by
          rw [deleteEdgeFinset_def, Graph.banana_deleteEdges]; simp [B₃]
        have hconnS : (deleteEdgeFinset B₃ S).Connected := by
          rw [hdel]; exact componentCount_eq_one_iff.mp (componentCount_banana hne)
        have hVdel : Finite V(deleteEdgeFinset B₃ S) := inferInstance
        let _ := Fintype.ofFinite V(deleteEdgeFinset B₃ S)
        rw [isBCompatibleSub_def, hconnS.isLocallyZeroSum_iff]
        let eV : V(deleteEdgeFinset B₃ S) ≃ V(B₃) :=
          ⟨fun v ↦ ⟨v.1, (deleteEdgeFinset_le B₃ S).vertexSet_mono v.2⟩,
           fun v ↦ ⟨v.1, by rw [vertexSet_deleteEdgeFinset]; exact v.2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hsum_eq : (∑ v : V(deleteEdgeFinset B₃ S),
            b₁ ⟨v.1, (deleteEdgeFinset_le B₃ S).vertexSet_mono v.2⟩) = ∑ v : V(B₃), b₁ v :=
          Finset.sum_equiv eV (fun _ ↦ by simp) (fun _ _ ↦ rfl)
        rw [hsum_eq]
        exact (hconn.isLocallyZeroSum_iff b₁).mp ((isBCompatible_def B₃ b₁).mp hb₁)
    rw [heq1, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul]
    rw [Finset.sum_congr rfl fun S _ ↦ hcoeff0_term S]
    have hadd := Finset.sum_erase_add (Finset.univ : Finset (Finset E(B₃)))
      (fun S ↦ if 2 ≤ S.card then (-1 : ℤ) ^ S.card else 0) (Finset.mem_univ Finset.univ)
    have huniv_val : (if 2 ≤ (Finset.univ : Finset E(B₃)).card then
        (-1 : ℤ) ^ (Finset.univ : Finset E(B₃)).card else 0) = -1 := by
      rw [Finset.card_univ, hcardE3]
      decide
    linarith [hadd, hsum_ge2, huniv_val]
  have hsum_decomp := sum_nowhereZeroFlowCountAt (G := B₃) (ZMod 3)
  rw [hcardE, ZMod.card 3] at hsum_decomp
  have hsum_decomp' :
      (let _ := Fintype.ofFinite V(B₃)
       let _ := Classical.decEq V(B₃)
       let _ := Classical.decPred (IsBCompatible B₃ (A := ZMod 3))
       ∑ b ∈ (Finset.univ : Finset (V(B₃) → ZMod 3)).filter (IsBCompatible B₃),
         nowhereZeroFlowCountAt B₃ (ZMod 3) b = 8) := by
    convert hsum_decomp
  exact ⟨hb₀, hb₁, ha_le, ⟨ha₀_2, ha₁_2⟩, hsum_decomp'⟩

/-- Sharpness witness for Corollary 4.1: on a single-bridge graph `T`, `0` is not strictly
positive for the signless coefficient `a_0(T, 0) = 0`. -/
theorem witness_single_bridge_assigningCoeff_zero_eq_zero :
    let T := Graph.banana false true ({()} : Set Unit)
    (∃ e, T.IsBridge e) ∧ T.cyclomaticNumber = 0 ∧ assigningCoeff T 0 0 = 0 := by
  dsimp only
  let T := Graph.banana false true ({()} : Set Unit)
  have hbr : T.IsBridge () := Graph.isBridge_banana_singleton (by decide) ()
  have htree : T.IsTree := Graph.isTree_banana_singleton (by decide) ()
  have hcyc : T.cyclomaticNumber = 0 :=
    T.cyclomaticNumber_eq_zero_iff_isForest.mpr htree.isForest
  let _ := Fintype.ofFinite E(T)
  let lo : LinearOrder E(T) :=
    LinearOrder.lift' (Fintype.equivFin E(T)) (Fintype.equivFin E(T)).injective
  let _ := lo
  have h0 : assigningCoeff T 0 0 = 0 := by
    rw [assigningCoeff_zero_eq_brokenBondFreeCount (Nat.zero_le _)]
    have hbb : IsBrokenBond T ∅ := by
      let e₀ : E(T) := ⟨(), by simp [T]⟩
      refine (isBrokenBond_def T ∅).mpr ⟨{e₀}, e₀, ?_, Finset.mem_singleton_self e₀,
        fun x hx ↦ by rcases Finset.mem_singleton.mp hx with rfl; exact lo.le_refl e₀,
        by simp⟩
      have hset : toEdgeSet T ({e₀} : Finset E(T)) = {()} := by
        ext x; simp [e₀, T]
      rw [hset]
      exact Graph.isBond_banana (by decide) (Set.singleton_nonempty ())
    have hempty : IsEmpty {S : Finset E(T) // S.card = 0 ∧ ∀ B, IsBrokenBond T B → ¬ B ⊆ S} :=
      ⟨fun S ↦ S.2.2 ∅ hbb (Finset.empty_subset _)⟩
    rw [brokenBondFreeCount_def, Nat.card_of_isEmpty]
    rfl
  exact ⟨⟨(), hbr⟩, hcyc, h0⟩

end Witnesses

end Papers.arxiv_2409_09634
