module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09456.CographApex

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Edge-Apex Cograph Minimal Obstructions: Connectedness and Order Bounds

Formalization of Lemma 3.1, Proposition 3.3, and the order bounds `5 ≤ |V(G)| ≤ 8` of
Theorem 1.3 of Jagdeep Singh and Vaidy Sivaraman, *Edge-apexing in hereditary classes of graphs*
(`arXiv:2403.09456`), under standard Lean axioms.

## Main declarations

- **Automatic finiteness**: `finite_of_isForbiddenInducedSubgraph_edgeApexCograph`.
- **Disconnectedness dichotomy (Lemma `\ref{connected}`)**:
  `disjoint_p4_and_natCard_eq_eight_of_not_preconnected_or_compl`,
  `disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl`,
  `exists_disjoint_induce_p4_and_natCard_eq_eight_of_not_connected_or_compl`.
- **Multiple induced `P₄`s (Proposition `\ref{10_vtx_cographs}`)**:
  `exists_distinct_p4_of_isForbiddenInducedSubgraph_edgeApexCograph`,
  `one_lt_ncard_p4_sets_of_isForbiddenInducedSubgraph_edgeApexCograph`.
- **Sharp vertex-order bounds (Theorem `\ref{cograph_extension}`)**:
  `five_le_natCard_of_isForbiddenInducedSubgraph_edgeApexCograph`,
  `natCard_le_eight_of_isForbiddenInducedSubgraph_edgeApexCograph`,
  `natCard_mem_Icc_five_eight_of_isForbiddenInducedSubgraph_edgeApexCograph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09456`):
- `\label{connected}` (Section 3, lines 202–213):
  `disjoint_p4_and_natCard_eq_eight_of_not_preconnected_or_compl`,
  `disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl`,
  `exists_disjoint_induce_p4_and_natCard_eq_eight_of_not_connected_or_compl`.
- `\label{10_vtx_cographs}` (Section 3, lines 222–231):
  `exists_distinct_p4_of_isForbiddenInducedSubgraph_edgeApexCograph`,
  `one_lt_ncard_p4_sets_of_isForbiddenInducedSubgraph_edgeApexCograph`.
- `\label{cograph_extension}` order bounds (Section 1, lines 134–137; Section 3, lines 237–248):
  `five_le_natCard_of_isForbiddenInducedSubgraph_edgeApexCograph`,
  `natCard_le_eight_of_isForbiddenInducedSubgraph_edgeApexCograph`,
  `natCard_mem_Icc_five_eight_of_isForbiddenInducedSubgraph_edgeApexCograph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. Basic Helpers for Minimal Edge-Apex Cograph Obstructions -/

section Helpers

private lemma not_isEdgeApexCograph_of_forb {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) : ¬ IsEdgeApexCograph G :=
  fun h ↦ hG.not_mem ((edgeApexClass_cographClass_iff G).mpr h)

private lemma not_isCograph_of_forb {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) : ¬ G.IsCograph :=
  fun hc ↦ not_isEdgeApexCograph_of_forb hG (isEdgeApexCograph_of_isCograph hc)

private lemma isEdgeApexCograph_induce_of_ne_univ {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {U : Set V}
    (hU : U ≠ Set.univ) : IsEdgeApexCograph (G.induce U) :=
  (edgeApexClass_cographClass_iff (G.induce U)).mp (hG.induce_of_ne_univ hU)

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by ext ⟨u, _⟩ ⟨v, _⟩; simp

private def p4OfCompl {V : Type*} {G : SimpleGraph V} (f : pathGraph 4 ↪g Gᶜ) :
    pathGraph 4 ↪g G :=
  { toEmbedding := (complPathGraphFourEmbedding f).toEmbedding
    map_rel_iff' := fun {i j} ↦ by
      have h : Gᶜᶜ.Adj (complPathGraphFourEmbedding f i) (complPathGraphFourEmbedding f j) ↔
          (pathGraph 4).Adj i j := (complPathGraphFourEmbedding f).map_adj_iff
      simpa [compl_compl] using h }

private lemma range_p4OfCompl {V : Type*} {G : SimpleGraph V} (f : pathGraph 4 ↪g Gᶜ) :
    Set.range (p4OfCompl f) = Set.range f := range_complPathGraphFourEmbedding f

private def p4OfIsoInduce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (e : G.induce S ≃g pathGraph 4) : pathGraph 4 ↪g G :=
  (Embedding.induce S).comp e.symm.toEmbedding

private lemma range_p4OfIsoInduce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (e : G.induce S ≃g pathGraph 4) : Set.range (p4OfIsoInduce e) = S := by
  ext v; refine ⟨?_, fun hv ↦ ⟨e ⟨v, hv⟩, ?_⟩⟩
  · rintro ⟨i, rfl⟩; exact (e.symm i).2
  · change (e.symm (e ⟨v, hv⟩)).1 = v; simp

private def p4LiftOfNotMemEdge {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (k : pathGraph 4 ↪g G.deleteEdges {e}) (he : e ∉ G.inducedEdges (Set.range k)) :
    pathGraph 4 ↪g G :=
  { toEmbedding := k.toEmbedding
    map_rel_iff' := fun {i j} ↦ by
      have hadj : (G.deleteEdges {e}).Adj (k i) (k j) ↔ (pathGraph 4).Adj i j := k.map_adj_iff
      simp only [RelEmbedding.coe_toEmbedding, ← hadj, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨h, fun hne ↦ by
        have hmem := (G.mk_mem_inducedEdges_iff (Set.range k) (k i) (k j)).mpr
          ⟨h, Set.mem_range_self i, Set.mem_range_self j⟩
        rw [hne] at hmem
        exact he hmem⟩, And.left⟩ }

private def p4RestrictToDeleteEdge {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (q : pathGraph 4 ↪g G) (he : e ∉ G.inducedEdges (Set.range q)) :
    pathGraph 4 ↪g G.deleteEdges {e} :=
  { toEmbedding := q.toEmbedding
    map_rel_iff' := fun {i j} ↦ by
      have hadj : G.Adj (q i) (q j) ↔ (pathGraph 4).Adj i j := q.map_adj_iff
      simp only [RelEmbedding.coe_toEmbedding, ← hadj, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨And.left, fun h ↦ ⟨h, fun hne ↦ he (by
        rw [← hne]
        exact (G.mk_mem_inducedEdges_iff (Set.range q) (q i) (q j)).mpr
          ⟨h, Set.mem_range_self i, Set.mem_range_self j⟩)⟩⟩ }

private def p4EmbeddingDeleteEdgesInduceOfSubset {V : Type*} {G : SimpleGraph V}
    {U F : Set V} {eU : Sym2 U} {e : Sym2 V} (he : Sym2.map (Subtype.val : U → V) eU = e)
    (hFU : F ⊆ U) (f : pathGraph 4 ↪g G.deleteEdges {e}) (hFr : Set.range f = F) :
    pathGraph 4 ↪g (G.induce U).deleteEdges {eU} :=
  { toFun := fun i ↦ ⟨f i, hFU (hFr ▸ Set.mem_range_self i)⟩
    inj' := fun i j hij ↦ f.injective (congrArg Subtype.val hij)
    map_rel_iff' := fun {i j} ↦ by
      have hadj : (G.deleteEdges {e}).Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := f.map_adj_iff
      simp only [deleteEdges_adj, comap_adj, Function.Embedding.coe_subtype,
        Set.mem_singleton_iff, ← hadj]
      refine and_congr_right' (not_congr ?_)
      have he_inj : Function.Injective (Sym2.map (Subtype.val : U → V)) :=
        Sym2.map.injective Subtype.val_injective
      rw [← he_inj.eq_iff, he]
      rfl }

private def p4EmbeddingDeleteEdgesInduceOfNotMem {V : Type*} {G : SimpleGraph V}
    {U S : Set V} (hSU : S ⊆ U) (p : pathGraph 4 ↪g G) (hSr : Set.range p = S)
    {eU : Sym2 U} (heS : Sym2.map (Subtype.val : U → V) eU ∉ G.inducedEdges S) :
    pathGraph 4 ↪g (G.induce U).deleteEdges {eU} :=
  p4EmbeddingDeleteEdgesInduceOfSubset rfl hSU (p4RestrictToDeleteEdge p (hSr.symm ▸ heS)) hSr

private lemma iso_ncard_edgeSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext z; induction z using Sym2.ind with | _ a b =>
      refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦
        ⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hz, by simp⟩⟩
      induction w using Sym2.ind with | _ u v =>
        simpa [← hwz] using (e.map_rel_iff.mpr hw : H.Adj (e u) (e v))
  rw [← himg, Set.ncard_image_of_injective G.edgeSet (Sym2.map.injective e.injective)]

private lemma ncard_range_p4 {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    (Set.range p).ncard = 4 := by rw [Set.ncard_range_of_injective p.injective, Nat.card_fin]

private lemma ncard_eq_four_of_induce_iso_p4 {V : Type*} {G : SimpleGraph V}
    {S : Set V} (e : G.induce S ≃g pathGraph 4) : S.ncard = 4 := by
  rw [← range_p4OfIsoInduce e, ncard_range_p4]

private def p4Rev {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) : pathGraph 4 ↪g G :=
  pathGraphFourEmbedding
    (p.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 3 2))
    (p.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 2 1))
    (p.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 0))
    (mt p.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 3 1))
    (mt p.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 3 0))
    (mt p.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 2 0))

private lemma range_p4Rev {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    Set.range (p4Rev p) = Set.range p := by
  ext x; simp only [Set.mem_range]; refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i; exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
  · rintro ⟨i, rfl⟩; fin_cases i; exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]

end Helpers

/-! ### 2. Automatic Finiteness of Minimal Edge-Apex Cograph Obstructions -/

section Finiteness

/-- Every minimal forbidden induced subgraph for `EdgeApexClass CographClass` has a finite vertex
type. -/
theorem finite_of_isForbiddenInducedSubgraph_edgeApexCograph {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) : Finite V := by
  classical
  obtain ⟨p⟩ := not_isCograph_iff.mp (not_isCograph_of_forb hG)
  let S : Set V := Set.range p; let E₀ : Set (Sym2 V) := G.inducedEdges S
  have hdel_not : ∀ e ∈ E₀, ¬ (G.deleteEdges {e}).IsCograph := fun e he hc ↦
    not_isEdgeApexCograph_of_forb hG (Or.inr ⟨e, G.inducedEdges_subset_edgeSet S he, hc⟩)
  let fc : ∀ e : E₀, pathGraph 4 ↪g G.deleteEdges {e.1} := fun e ↦
    Classical.choice (not_isCograph_iff.mp (hdel_not e.1 e.2))
  have huniv : S ∪ ⋃ e : E₀, Set.range (fc e) = Set.univ := by
    by_contra hU
    rcases isEdgeApexCograph_induce_of_ne_univ hG hU with hCU | ⟨eU, _, hdelU⟩
    · have hpU : pathGraph 4 ↪g G.induce (S ∪ ⋃ e : E₀, Set.range (fc e)) :=
        { toFun := fun i ↦ ⟨p i, Set.subset_union_left (Set.mem_range_self i)⟩
          inj' := fun i j hij ↦ p.injective (congrArg Subtype.val hij)
          map_rel_iff' := p.map_adj_iff }
      exact (isCograph_iff.mp hCU).false hpU
    · let e₀ : Sym2 V := Sym2.map (Subtype.val : ↑(S ∪ ⋃ e : E₀, Set.range (fc e)) → V) eU
      by_cases he₀ : e₀ ∈ E₀
      · let idx : E₀ := ⟨e₀, he₀⟩
        exact (isCograph_iff.mp hdelU).false (p4EmbeddingDeleteEdgesInduceOfSubset rfl
          ((Set.subset_iUnion (fun e : E₀ ↦ Set.range (fc e)) idx).trans Set.subset_union_right)
          (fc idx) rfl)
      · exact (isCograph_iff.mp hdelU).false
          (p4EmbeddingDeleteEdgesInduceOfNotMem Set.subset_union_left p rfl he₀)
  have hE₀_fin : E₀.Finite := by
    change (G.inducedEdges (Set.range p)).Finite
    rw [inducedEdges_range_pathGraph_four]; exact (Set.finite_singleton _).insert _ |>.insert _
  have _ : Finite E₀ := hE₀_fin.to_subtype
  exact Set.finite_univ_iff.mp (huniv ▸ (Set.finite_range p).union
    (Set.finite_iUnion fun e ↦ Set.finite_range (fc e)))

end Finiteness

/-! ### 3. Disconnectedness Dichotomy -/

section Disconnectedness

private lemma exists_clopen_of_not_preconnected {V : Type*} {G : SimpleGraph V}
    (h : ¬ G.Preconnected) :
    ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v := by
  simp only [Preconnected, not_forall] at h
  obtain ⟨u₀, v₀, hnr⟩ := h
  exact ⟨{w | G.Reachable u₀ w}, ⟨u₀, Reachable.rfl⟩, ⟨v₀, hnr⟩,
    fun _ _ hu hv hadj ↦ hv (hu.trans hadj.reachable)⟩

private lemma not_isCograph_induce_of_clopen {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {A : Set V}
    (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty)
    (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v) :
    ¬ (G.induce A).IsCograph ∧ ¬ (G.induce Aᶜ).IsCograph := by
  have hA_ne_univ : A ≠ Set.univ := fun h ↦ by
    obtain ⟨v, hv⟩ := hAcne; exact hv (h.symm ▸ Set.mem_univ v)
  have hAc_ne_univ : Aᶜ ≠ Set.univ := fun h ↦ by
    obtain ⟨v, hv⟩ := hAne; exact (h.symm ▸ Set.mem_univ v : v ∈ Aᶜ) hv
  have hnot_sum : ¬ (G.induce A).IsCograph ∨ ¬ (G.induce Aᶜ).IsCograph := by
    by_contra! hboth
    exact not_isCograph_of_forb hG
      ((induceComplSumIso G A hno).isCograph_iff.mp (hboth.1.sum hboth.2))
  have hstep : ∀ (B : Set V), B ≠ Set.univ →
      (∀ ⦃u v : V⦄, u ∈ B → v ∉ B → ¬ G.Adj u v) →
      ¬ (G.induce B).IsCograph → ¬ (G.induce Bᶜ).IsCograph := by
    intro B hB_univ hnoB hB_nc hBc_c
    rcases isEdgeApexCograph_induce_of_ne_univ hG hB_univ with hBc | ⟨eB, heB, hdelB⟩
    · exact hB_nc hBc
    · let e : Sym2 V := Sym2.map (Subtype.val : B → V) eB
      have he_mem : e ∈ G.edgeSet := by
        induction eB using Sym2.ind with | _ u v => exact heB
      have he_not_Bc : e ∉ G.inducedEdges Bᶜ := by
        induction eB using Sym2.ind with | _ u v =>
          intro hmem; exact ((G.mk_mem_inducedEdges_iff Bᶜ u.1 v.1).mp hmem).2.1 u.2
      have hdel_B_c : ((G.deleteEdges {e}).induce B).IsCograph := by
        induction eB using Sym2.ind with | _ u v =>
          dsimp [e]; rw [G.induce_deleteEdges_singleton_of_mem u.2 v.2]; exact hdelB
      have hdel_Bc_c : ((G.deleteEdges {e}).induce Bᶜ).IsCograph := by
        rw [G.induce_deleteEdges_singleton_of_notMem he_not_Bc]; exact hBc_c
      exact not_isEdgeApexCograph_of_forb hG (Or.inr ⟨e, he_mem,
        (induceComplSumIso (G.deleteEdges {e}) B fun u v hu hv h ↦ hnoB hu hv h.1).isCograph_iff.mp
          (hdel_B_c.sum hdel_Bc_c)⟩)
  rcases hnot_sum with h1 | h2
  · exact ⟨h1, hstep A hA_ne_univ hno h1⟩
  · have hno_c : ∀ ⦃u v : V⦄, u ∈ Aᶜ → v ∉ Aᶜ → ¬ G.Adj u v :=
      fun u v hu hv hadj ↦ hno (not_not.mp hv) hu hadj.symm
    have h1 : ¬ (G.induce A).IsCograph := by
      have h2' := hstep Aᶜ hAc_ne_univ hno_c h2; rwa [compl_compl] at h2'
    exact ⟨h1, h2⟩

private lemma not_isCograph_induce_of_compl_clopen {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) {A : Set V}
    (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty)
    (hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ Gᶜ.Adj u v) :
    ¬ (G.induce A).IsCograph ∧ ¬ (G.induce Aᶜ).IsCograph := by
  have hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v := fun u v hu hv ↦ by
    have hne : u ≠ v := fun heq ↦ hv (heq ▸ hu)
    by_contra hna; exact hno hu hv ((G.compl_adj u v).mpr ⟨hne, hna⟩)
  have hA_ne_univ : A ≠ Set.univ := fun h ↦ by
    obtain ⟨v, hv⟩ := hAcne; exact hv (h.symm ▸ Set.mem_univ v)
  have hAc_ne_univ : Aᶜ ≠ Set.univ := fun h ↦ by
    obtain ⟨v, hv⟩ := hAne; exact (h.symm ▸ Set.mem_univ v : v ∈ Aᶜ) hv
  have hnot_join : ¬ (G.induce A).IsCograph ∨ ¬ (G.induce Aᶜ).IsCograph := by
    by_contra! hboth
    exact not_isCograph_of_forb hG
      ((induceComplJoinIso G A hall).isCograph_iff.mp (hboth.1.join hboth.2))
  have hstep : ∀ (B : Set V), B ≠ Set.univ →
      (∀ ⦃u v : V⦄, u ∈ B → v ∉ B → G.Adj u v) →
      ¬ (G.induce B).IsCograph → ¬ (G.induce Bᶜ).IsCograph := by
    intro B hB_univ hallB hB_nc hBc_c
    rcases isEdgeApexCograph_induce_of_ne_univ hG hB_univ with hBc | ⟨eB, heB, hdelB⟩
    · exact hB_nc hBc
    · let e : Sym2 V := Sym2.map (Subtype.val : B → V) eB
      have he_mem : e ∈ G.edgeSet := by
        induction eB using Sym2.ind with | _ u v => exact heB
      have he_not_Bc : e ∉ G.inducedEdges Bᶜ := by
        induction eB using Sym2.ind with | _ u v =>
          intro hmem; exact ((G.mk_mem_inducedEdges_iff Bᶜ u.1 v.1).mp hmem).2.1 u.2
      have hall_del : ∀ ⦃u v : V⦄, u ∈ B → v ∉ B → (G.deleteEdges {e}).Adj u v := fun u v hu hv ↦
        deleteEdges_adj.mpr ⟨hallB hu hv, fun heq ↦ by
          induction eB using Sym2.ind with | _ x y =>
            change s(u, v) = s(x.1, y.1) at heq
            rcases Sym2.eq_iff.mp heq with ⟨_, hvy⟩ | ⟨_, hvx⟩
            · exact hv (hvy ▸ y.2)
            · exact hv (hvx ▸ x.2)⟩
      have hdel_B_c : ((G.deleteEdges {e}).induce B).IsCograph := by
        induction eB using Sym2.ind with | _ u v =>
          dsimp [e]; rw [G.induce_deleteEdges_singleton_of_mem u.2 v.2]; exact hdelB
      have hdel_Bc_c : ((G.deleteEdges {e}).induce Bᶜ).IsCograph := by
        rw [G.induce_deleteEdges_singleton_of_notMem he_not_Bc]; exact hBc_c
      exact not_isEdgeApexCograph_of_forb hG (Or.inr ⟨e, he_mem,
        (induceComplJoinIso (G.deleteEdges {e}) B hall_del).isCograph_iff.mp
          (hdel_B_c.join hdel_Bc_c)⟩)
  rcases hnot_join with h1 | h2
  · exact ⟨h1, hstep A hA_ne_univ hall h1⟩
  · have hall_c : ∀ ⦃u v : V⦄, u ∈ Aᶜ → v ∉ Aᶜ → G.Adj u v :=
      fun u v hu hv ↦ (hall (not_not.mp hv) hu).symm
    have h1 : ¬ (G.induce A).IsCograph := by
      have h2' := hstep Aᶜ hAc_ne_univ hall_c h2; rwa [compl_compl] at h2'
    exact ⟨h1, h2⟩

private lemma disjoint_p4_of_induce_not_isCograph {V : Type} {G : SimpleGraph V} {A : Set V}
    (hA : ¬ (G.induce A).IsCograph) (hAc : ¬ (G.induce Aᶜ).IsCograph) :
    ∃ p q : pathGraph 4 ↪g G, Disjoint (Set.range p) (Set.range q) := by
  obtain ⟨pA⟩ := not_isCograph_iff.mp hA; obtain ⟨pAc⟩ := not_isCograph_iff.mp hAc
  refine ⟨(Embedding.induce A).comp pA, (Embedding.induce Aᶜ).comp pAc, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  change (pAc j).1 = (pA i).1 at hj; exact (pAc j).2 (hj.symm ▸ (pA i).2)

/-- **Lemma `\ref{connected}` (preconnectedness form)**: if `G` is a minimal forbidden induced
subgraph for edge-apex cographs and either `G` or `Gᶜ` is not preconnected, then `G` contains two
vertex-disjoint induced `P₄`s and `Nat.card V = 8`. -/
theorem disjoint_p4_and_natCard_eq_eight_of_not_preconnected_or_compl {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    (hdisc : ¬ G.Preconnected ∨ ¬ Gᶜ.Preconnected) :
    (∃ p q : pathGraph 4 ↪g G, Disjoint (Set.range p) (Set.range q)) ∧ Nat.card V = 8 := by
  have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  have hex : ∃ p q : pathGraph 4 ↪g G, Disjoint (Set.range p) (Set.range q) := by
    rcases hdisc with h1 | h2
    · obtain ⟨A, hAne, hAcne, hno⟩ := exists_clopen_of_not_preconnected h1
      have ⟨hA, hAc⟩ := not_isCograph_induce_of_clopen hG hAne hAcne hno
      exact disjoint_p4_of_induce_not_isCograph hA hAc
    · obtain ⟨A, hAne, hAcne, hno⟩ := exists_clopen_of_not_preconnected h2
      have ⟨hA, hAc⟩ := not_isCograph_induce_of_compl_clopen hG hAne hAcne hno
      exact disjoint_p4_of_induce_not_isCograph hA hAc
  refine ⟨hex, ?_⟩
  obtain ⟨p, q, hdisj⟩ := hex
  have hdisj_e : Disjoint (G.inducedEdges (Set.range p)) (G.inducedEdges (Set.range q)) := by
    rw [Set.disjoint_left]; intro e he_p he_q; induction e using Sym2.ind with | _ u v =>
      exact Set.disjoint_left.mp hdisj
        ((G.mk_mem_inducedEdges_iff (Set.range p) u v).mp he_p).2.1
        ((G.mk_mem_inducedEdges_iff (Set.range q) u v).mp he_q).2.1
  calc Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
    _ = (Set.range p ∪ Set.range q).ncard := by
      rw [range_union_range_eq_univ_of_disjoint_inducedEdges hG hdisj_e]
    _ = (Set.range p).ncard + (Set.range q).ncard :=
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    _ = 8 := by rw [ncard_range_p4, ncard_range_p4]

/-- **Lemma `\ref{connected}`**: if `G` is a minimal forbidden induced subgraph for edge-apex
cographs and either `G` or `Gᶜ` is not connected, then `G` contains two vertex-disjoint induced
`P₄`s and `Nat.card V = 8`. -/
theorem disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    (hdisc : ¬ G.Connected ∨ ¬ Gᶜ.Connected) :
    (∃ p q : pathGraph 4 ↪g G, Disjoint (Set.range p) (Set.range q)) ∧ Nat.card V = 8 := by
  obtain ⟨p₀⟩ := not_isCograph_iff.mp (not_isCograph_of_forb hG)
  have _ : Nonempty V := ⟨p₀ 0⟩
  exact disjoint_p4_and_natCard_eq_eight_of_not_preconnected_or_compl hG
    (hdisc.imp (fun h hp ↦ h ⟨hp⟩) (fun h hp ↦ h ⟨hp⟩))

/-- Subset formulation of Lemma `\ref{connected}`. -/
theorem exists_disjoint_induce_p4_and_natCard_eq_eight_of_not_connected_or_compl {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    (hdisc : ¬ G.Connected ∨ ¬ Gᶜ.Connected) :
    (∃ S T : Set V, Disjoint S T ∧ Nonempty (G.induce S ≃g pathGraph 4) ∧
      Nonempty (G.induce T ≃g pathGraph 4)) ∧ Nat.card V = 8 := by
  obtain ⟨⟨p, q, hdisj⟩, hcard⟩ :=
    disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl hG hdisc
  exact ⟨⟨Set.range p, Set.range q, hdisj, ⟨p.isoInduceRange.symm⟩, ⟨q.isoInduceRange.symm⟩⟩,
    hcard⟩

end Disconnectedness

/-! ### 4. Boundary-Dart Connectivity Helper -/

section BoundaryDart

private lemma exists_adj_not_reachable_of_not_connected_compl_singleton {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) (v₀ : V) (w₀ : ({v₀}ᶜ : Set V))
    (hdisc : ¬ (G.induce ({v₀}ᶜ : Set V)).Connected) :
    ∃ v : ({v₀}ᶜ : Set V), ¬ (G.induce ({v₀}ᶜ : Set V)).Reachable w₀ v ∧ G.Adj v₀ v.1 := by
  let U : Set V := {v₀}ᶜ; let H : SimpleGraph U := G.induce U; have _ : Nonempty U := ⟨w₀⟩
  have hnot_pre : ¬ H.Preconnected := fun hp ↦ hdisc ⟨hp⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : U, ¬ H.Reachable w₀ x₀ := by
    by_contra! hall; exact hnot_pre fun x y ↦ (hall x).symm.trans (hall y)
  let K : Set U := {x : U | ¬ H.Reachable w₀ x}
  obtain ⟨p⟩ := hconn x₀.1 v₀
  have hv₀_not : v₀ ∉ Subtype.val '' K := by rintro ⟨⟨x, hx⟩, -, hxv⟩; exact hx hxv
  obtain ⟨d, -, ⟨v, hvK, hv_eq⟩, hd_snd⟩ :=
    p.exists_boundary_dart (Subtype.val '' K) ⟨x₀, hx₀, rfl⟩ hv₀_not
  by_cases hdv : d.snd = v₀
  · exact ⟨v, hvK, hdv ▸ hv_eq ▸ d.adj.symm⟩
  · have hw_not : (⟨d.snd, hdv⟩ : U) ∉ K := fun hm ↦ hd_snd ⟨⟨d.snd, hdv⟩, hm, rfl⟩
    have hadj_vw : H.Adj v ⟨d.snd, hdv⟩ := by change G.Adj v.1 d.snd; rw [hv_eq]; exact d.adj
    exact (hvK ((not_not.mp hw_not).trans (Adj.reachable hadj_vw).symm)).elim

end BoundaryDart

/-! ### 5. Existence of Distinct `P₄`s -/

section DistinctP4

private lemma leaf_third_in_compl_of_unique_p4 {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    (p : pathGraph 4 ↪g G) (huniq : ∀ q : pathGraph 4 ↪g G, Set.range q = Set.range p)
    (hconn : G.Connected) (hconnC : Gᶜ.Connected) : ∀ w : V, Gᶜ.Adj (p 2) w → w = p 0 := by
  have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  let a := p 0; let b := p 1; let c := p 2; let d := p 3
  have hab : G.Adj a b := p.map_adj_iff.mpr (by decide)
  have hbc : G.Adj b c := p.map_adj_iff.mpr (by decide)
  have hcd : G.Adj c d := p.map_adj_iff.mpr (by decide)
  have hnac : ¬ G.Adj a c := mt p.map_adj_iff.mp (by decide)
  have hnad : ¬ G.Adj a d := mt p.map_adj_iff.mp (by decide)
  have hnbd : ¬ G.Adj b d := mt p.map_adj_iff.mp (by decide)
  have hne_ab : a ≠ b := hab.ne; have hne_ac : a ≠ c := fun h ↦ hnad (h ▸ hcd)
  have hne_ad : a ≠ d := fun h ↦ hnac (h ▸ hcd.symm)
  have hne_bc : b ≠ c := hbc.ne; have hne_bd : b ≠ d := fun h ↦ hnad (h ▸ hab)
  have hne_cd : c ≠ d := hcd.ne
  let U : Set V := {a}ᶜ
  have hUcograph : (G.induce U).IsCograph := by
    rw [isCograph_iff]; refine ⟨fun q ↦ ?_⟩
    have ha_mem : a ∈ Set.range ((Embedding.induce U).comp q) := by rw [huniq _]; exact ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := ha_mem; exact (q i).2 hi
  have hUnontriv : Nontrivial U :=
    ⟨⟨⟨b, hne_ab.symm⟩, ⟨c, hne_ac.symm⟩, mt (congrArg Subtype.val) hne_bc⟩⟩
  rcases hUcograph.not_connected_or_not_connected_compl with hdiscG | hdiscC
  · exfalso
    let b' : U := ⟨b, hne_ab.symm⟩; let c' : U := ⟨c, hne_ac.symm⟩; let d' : U := ⟨d, hne_ad.symm⟩
    obtain ⟨v, hv_nr, hav⟩ :=
      exists_adj_not_reachable_of_not_connected_compl_singleton hconn a b' hdiscG
    have hv_nb : ¬ G.Adj v.1 b := fun hvb ↦
      hv_nr (Adj.reachable (show (G.induce U).Adj b' v from hvb.symm))
    have hv_nc : ¬ G.Adj v.1 c := fun hvc ↦
      hv_nr ((Adj.reachable (show (G.induce U).Adj b' c' from hbc)).trans
        (Adj.reachable (show (G.induce U).Adj c' v from hvc.symm)))
    let q := pathGraphFourEmbedding hav.symm hab hbc hv_nb hv_nc hnac
    have hv_range : v.1 ∈ Set.range q := ⟨0, rfl⟩
    rw [huniq q] at hv_range; obtain ⟨i, hi⟩ := hv_range; fin_cases i
    · exact v.2 hi.symm
    · exact hv_nr ((Subtype.ext hi : b' = v) ▸ Reachable.rfl)
    · exact hv_nr ((Subtype.ext hi : c' = v) ▸
        Adj.reachable (show (G.induce U).Adj b' c' from hbc))
    · exact hv_nr ((Subtype.ext hi : d' = v) ▸
        (Adj.reachable (show (G.induce U).Adj b' c' from hbc)).trans
          (Adj.reachable (show (G.induce U).Adj c' d' from hcd)))
  · rw [compl_induce_eq] at hdiscC
    let H : SimpleGraph U := Gᶜ.induce U
    let b' : U := ⟨b, hne_ab.symm⟩; let d' : U := ⟨d, hne_ad.symm⟩
    have hc_bd : Gᶜ.Adj b d := (G.compl_adj b d).mpr ⟨hne_bd, hnbd⟩
    have hc_da : Gᶜ.Adj d a := (G.compl_adj d a).mpr ⟨hne_ad.symm, mt Adj.symm hnad⟩
    have hc_ac : Gᶜ.Adj a c := (G.compl_adj a c).mpr ⟨hne_ac, hnac⟩
    have hnc_ba : ¬ Gᶜ.Adj b a := fun h ↦ ((G.compl_adj b a).mp h).2 hab.symm
    have hnc_dc : ¬ Gᶜ.Adj d c := fun h ↦ ((G.compl_adj d c).mp h).2 hcd.symm
    have h_only_c : ∀ v : U, ¬ H.Reachable b' v → Gᶜ.Adj a v.1 → v.1 = c := by
      intro v hv_nr havC; by_contra hvc
      have hnv_d : ¬ Gᶜ.Adj v.1 d := fun hvd ↦
        hv_nr ((Adj.reachable (show H.Adj b' d' from hc_bd)).trans
          (Adj.reachable (show H.Adj d' v from hvd.symm)))
      have hnv_b : ¬ Gᶜ.Adj v.1 b := fun hvb ↦
        hv_nr (Adj.reachable (show H.Adj b' v from hvb.symm))
      let qC := pathGraphFourEmbedding havC.symm hc_da.symm hc_bd.symm hnv_d hnv_b
        (fun h ↦ hnc_ba h.symm)
      have hc_mem : c ∈ Set.range (p4OfCompl qC) := by rw [huniq _]; exact ⟨2, rfl⟩
      rw [range_p4OfCompl] at hc_mem; rcases hc_mem with ⟨i, hi⟩
      fin_cases i <;> dsimp [qC] at hi
      · exact hvc hi
      · exact hne_ac hi
      · exact hne_cd hi.symm
      · exact hne_bc hi
    obtain ⟨v₀, hv₀_nr, hav₀C⟩ :=
      exists_adj_not_reachable_of_not_connected_compl_singleton hconnC a b' hdiscC
    have hc'_nr : ¬ H.Reachable b' ⟨c, hne_ac.symm⟩ :=
      (Subtype.ext (h_only_c v₀ hv₀_nr hav₀C) : v₀ = ⟨c, hne_ac.symm⟩) ▸ hv₀_nr
    intro w hcw; by_contra hwa
    let w' : U := ⟨w, hwa⟩
    have hw_nr : ¬ H.Reachable b' w' := fun hr ↦
      hc'_nr (hr.trans (Adj.reachable (show H.Adj w' ⟨c, hne_ac.symm⟩ from hcw.symm)))
    have hnw_a : ¬ Gᶜ.Adj w a := fun hwa' ↦ hcw.ne (h_only_c w' hw_nr hwa'.symm).symm
    have hnw_d : ¬ Gᶜ.Adj w d := fun hwd ↦
      hw_nr ((Adj.reachable (show H.Adj b' d' from hc_bd)).trans
        (Adj.reachable (show H.Adj d' w' from hwd.symm)))
    have hw_ne_b : w ≠ b := fun hwb ↦ hw_nr ((Subtype.ext hwb.symm : b' = w') ▸ Reachable.rfl)
    let qC := pathGraphFourEmbedding hcw.symm hc_ac.symm hc_da.symm hnw_a hnw_d
      (fun h ↦ hnc_dc h.symm)
    have hb_mem : b ∈ Set.range (p4OfCompl qC) := by rw [huniq _]; exact ⟨1, rfl⟩
    rw [range_p4OfCompl] at hb_mem; rcases hb_mem with ⟨i, hi⟩
    fin_cases i <;> dsimp [qC] at hi
    · exact hw_ne_b hi
    · exact hne_bc hi.symm
    · exact hne_ab hi
    · exact hne_bd hi.symm

/-- **Proposition `\ref{10_vtx_cographs}`**: every minimal forbidden induced subgraph for edge-apex
cographs contains at least two distinct `P₄`-inducing vertex subsets. -/
theorem exists_distinct_p4_of_isForbiddenInducedSubgraph_edgeApexCograph {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    ∃ S T : Set V, S ≠ T ∧ Nonempty (G.induce S ≃g pathGraph 4) ∧
      Nonempty (G.induce T ≃g pathGraph 4) := by
  classical
  have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  by_contra hno
  obtain ⟨p⟩ := not_isCograph_iff.mp (not_isCograph_of_forb hG)
  have huniq : ∀ q : pathGraph 4 ↪g G, Set.range q = Set.range p := fun q ↦ by
    by_contra hne
    exact hno ⟨Set.range q, Set.range p, hne, ⟨q.isoInduceRange.symm⟩, ⟨p.isoInduceRange.symm⟩⟩
  have hconnG : G.Connected := by
    by_contra hnc
    obtain ⟨⟨p₁, p₂, hdisj⟩, _⟩ :=
      disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl hG (Or.inl hnc)
    exact Set.disjoint_left.mp hdisj (Set.mem_range_self 0)
      (((huniq p₁).trans (huniq p₂).symm) ▸ Set.mem_range_self 0)
  have hconnC : Gᶜ.Connected := by
    by_contra hnc
    obtain ⟨⟨p₁, p₂, hdisj⟩, _⟩ :=
      disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl hG (Or.inr hnc)
    exact Set.disjoint_left.mp hdisj (Set.mem_range_self 0)
      (((huniq p₁).trans (huniq p₂).symm) ▸ Set.mem_range_self 0)
  let a := p 0; let b := p 1; let c := p 2; let d := p 3
  have hab : G.Adj a b := p.map_adj_iff.mpr (by decide)
  have hcd : G.Adj c d := p.map_adj_iff.mpr (by decide)
  have hnac : ¬ G.Adj a c := mt p.map_adj_iff.mp (by decide)
  have hnad : ¬ G.Adj a d := mt p.map_adj_iff.mp (by decide)
  have hne_ab : a ≠ b := hab.ne; have hne_ac : a ≠ c := fun h ↦ hnad (h ▸ hcd)
  have hc_leaf : ∀ w : V, Gᶜ.Adj c w → w = a :=
    leaf_third_in_compl_of_unique_p4 hG p huniq hconnG hconnC
  let p_rev := p4Rev p
  have huniq_rev : ∀ q : pathGraph 4 ↪g G, Set.range q = Set.range p_rev := fun q ↦ by
    rw [huniq q, range_p4Rev]
  have hb_leaf : ∀ w : V, Gᶜ.Adj b w → w = d := by
    simpa [p_rev, p4Rev] using leaf_third_in_compl_of_unique_p4 hG p_rev huniq_rev hconnG hconnC
  have ha_leaf : ∀ t : V, G.Adj a t → t = b := by
    intro t hat; by_contra htb
    have hta : t ≠ a := hat.ne.symm; have htc : t ≠ c := fun h ↦ hnac (h ▸ hat)
    have hdist_lt : 1 < Gᶜ.dist a t :=
      hconnC.one_lt_dist_of_ne_of_not_adj hta.symm fun h ↦ ((G.compl_adj a t).mp h).2 hat
    obtain ⟨w, hwpath, hwlen⟩ := hconnC.exists_path_of_dist a t
    have hlen_ge : 2 ≤ w.length := by omega
    have hnap2 : ¬ Gᶜ.Adj a (w.getVert 2) := fun hadj ↦ by
      cases w with
      | nil => simp at hlen_ge
      | cons _ w1 => cases w1 with
        | nil => simp at hlen_ge
        | cons _ rest =>
          dsimp only [Walk.getVert] at hadj
          rw [Walk.getVert_zero] at hadj
          have hdist_le : Gᶜ.dist a t ≤ rest.length + 1 := dist_le (Walk.cons hadj rest)
          simp only [Walk.length_cons] at hwlen; omega
    let p₁ := w.getVert 1; let p₂ := w.getVert 2
    have hap1 : Gᶜ.Adj a p₁ := by
      simpa [Walk.getVert_zero] using w.adj_getVert_succ (by omega : 0 < w.length)
    have hp12 : Gᶜ.Adj p₁ p₂ := w.adj_getVert_succ (by omega : 1 < w.length)
    have hap2_ne : a ≠ p₂ := fun heq ↦ by
      have := hwpath.getVert_injOn (show (0 : ℕ) ∈ {i | i ≤ w.length} by simp)
        (show (2 : ℕ) ∈ {i | i ≤ w.length} by simpa using hlen_ge)
        (by simpa [Walk.getVert_zero] using heq)
      omega
    have hc_sub : (Gᶜ.neighborSet c).Subsingleton := fun x hx y hy ↦
      (hc_leaf x hx).trans (hc_leaf y hy).symm
    have hb_sub : (Gᶜ.neighborSet b).Subsingleton := fun x hx y hy ↦
      (hb_leaf x hx).trans (hb_leaf y hy).symm
    have hb_not_supp : b ∉ w.support := hwpath.isTrail.notMem_support_of_subsingleton_neighborSet
      hne_ab.symm (fun h ↦ htb h.symm) hb_sub
    have hbc : G.Adj b c := p.map_adj_iff.mpr (by decide)
    have hc_a : Gᶜ.Adj c a := (G.compl_adj c a).mpr ⟨hne_ac.symm, mt Adj.symm hnac⟩
    let qC := pathGraphFourEmbedding hc_a hap1 hp12 (fun h ↦ hap1.ne (hc_leaf p₁ h).symm)
      (fun h ↦ hap2_ne (hc_leaf p₂ h).symm) hnap2
    have hb_mem : b ∈ Set.range (p4OfCompl qC) := by rw [huniq _]; exact ⟨1, rfl⟩
    rw [range_p4OfCompl] at hb_mem; rcases hb_mem with ⟨i, hi⟩
    fin_cases i <;> dsimp [qC] at hi
    · exact hbc.ne.symm hi
    · exact hne_ab hi
    · exact hb_not_supp (hi ▸ w.getVert_mem_support 1)
    · exact hb_not_supp (hi ▸ w.getVert_mem_support 2)
  have hdel_c : (G.deleteEdges {s(a, b)}).IsCograph := by
    refine isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle hab ?_ ?_
    · intro q; rw [huniq q]
      exact (G.mk_mem_inducedEdges_iff (Set.range p) a b).mpr ⟨hab, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · intro u cyc hcyc he_mem
      have ha_supp : a ∈ cyc.support := cyc.fst_mem_support_of_mem_edges he_mem
      let rot := cyc.rotate a ha_supp
      have hrot_cyc : rot.IsCycle := (Walk.isCycle_rotate ha_supp).mpr hcyc
      have hrot_ne : ¬ rot.Nil := by
        have := hrot_cyc.three_le_length; rw [Walk.not_nil_iff_lt_length]; omega
      exact hrot_cyc.snd_ne_penultimate
        ((ha_leaf rot.snd (rot.adj_snd hrot_ne)).trans
          (ha_leaf rot.penultimate (rot.adj_penultimate hrot_ne).symm).symm)
  exact not_isEdgeApexCograph_of_forb hG (Or.inr ⟨s(a, b), hab, hdel_c⟩)

/-- At least two distinct vertex subsets induce a `P₄` in any minimal forbidden induced subgraph
for edge-apex cographs. -/
theorem one_lt_ncard_p4_sets_of_isForbiddenInducedSubgraph_edgeApexCograph {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    1 < ({S : Set V | Nonempty (G.induce S ≃g pathGraph 4)}).ncard := by
  have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  obtain ⟨S, T, hST, hS, hT⟩ := exists_distinct_p4_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  have hsub : {S, T} ⊆ {U : Set V | Nonempty (G.induce U ≃g pathGraph 4)} := by
    intro U hU; rcases hU with rfl | rfl <;> assumption
  have h2 : 2 ≤ ({U : Set V | Nonempty (G.induce U ≃g pathGraph 4)}).ncard := by
    calc 2 = ({S, T} : Set (Set V)).ncard := (Set.ncard_pair hST).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end DistinctP4

/-! ### 6. Vertex-Order Bounds `5 ≤ |V(G)| ≤ 8` -/

section OrderBounds

private lemma isEdgeApexCograph_pathGraph_four : IsEdgeApexCograph (pathGraph 4) := by decide

/-- **Lower order bound of Theorem `\ref{cograph_extension}`**: every minimal forbidden induced
subgraph for edge-apex cographs has at least `5` vertices. -/
theorem five_le_natCard_of_isForbiddenInducedSubgraph_edgeApexCograph {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    5 ≤ Nat.card V := by
  have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  obtain ⟨p⟩ := not_isCograph_iff.mp (not_isCograph_of_forb hG)
  have _ : Fintype V := Fintype.ofFinite V
  have h4 : 4 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective p p.injective
  by_contra hlt
  have hcard : Nat.card V = 4 := by omega
  have hbij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr
      ⟨p.injective, by simpa [Nat.card_eq_fintype_card] using hcard.symm⟩
  exact not_isEdgeApexCograph_of_forb hG ((isEdgeApexCograph_iso_iff
    ({ toEquiv := Equiv.ofBijective p hbij, map_rel_iff' := p.map_adj_iff } :
      pathGraph 4 ≃g G)).mp isEdgeApexCograph_pathGraph_four)

private lemma le_one_ncard_inducedEdges_of_ncard_eq_two {V : Type*}
    {G : SimpleGraph V} {A : Set V} (hA : A.ncard = 2) : (G.inducedEdges A).ncard ≤ 1 := by
  obtain ⟨u, v, _, rfl⟩ := Set.ncard_eq_two.mp hA
  have hsub : G.inducedEdges {u, v} ⊆ {s(u, v)} := by
    intro e he; induction e using Sym2.ind with | _ x y =>
      obtain ⟨hadj, hx, hy⟩ := (G.mk_mem_inducedEdges_iff {u, v} x y).mp he
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hadj.ne rfl).elim
      · simp
      · simp [Sym2.eq_swap]
      · exact (hadj.ne rfl).elim
  calc (G.inducedEdges {u, v}).ncard ≤ ({s(u, v)} : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

private lemma inducedEdges_eq_empty_of_ncard_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : Set V} (hA : A.ncard ≤ 1) : G.inducedEdges A = ∅ := by
  ext e; simp only [Set.mem_empty_iff_false, iff_false]
  induction e using Sym2.ind with | _ x y =>
    intro h; obtain ⟨hadj, hx, hy⟩ := (G.mk_mem_inducedEdges_iff A x y).mp h
    have h2 : 2 ≤ A.ncard := by
      calc 2 = ({x, y} : Set V).ncard := (Set.ncard_pair hadj.ne).symm
        _ ≤ A.ncard := Set.ncard_le_ncard (fun z hz ↦ hz.elim (· ▸ hx) (· ▸ hy)) (Set.toFinite _)
    omega

private lemma le_two_ncard_inter_inducedEdges_of_distinct_p4 {V : Type*} [Finite V]
    {G : SimpleGraph V} {S T : Set V} (hST : S ≠ T)
    (hS : Nonempty (G.induce S ≃g pathGraph 4))
    (hT : Nonempty (G.induce T ≃g pathGraph 4)) :
    (G.inducedEdges S ∩ G.inducedEdges T).ncard ≤ 2 := by
  obtain ⟨eS⟩ := hS; obtain ⟨eT⟩ := hT
  have hS4 : S.ncard = 4 := ncard_eq_four_of_induce_iso_p4 eS
  have hT4 : T.ncard = 4 := ncard_eq_four_of_induce_iso_p4 eT
  have hES : (G.inducedEdges S).ncard = 3 := by
    rw [G.ncard_inducedEdges S, iso_ncard_edgeSet_eq eS, ncard_edgeSet_pathGraph_four]
  have hle : (G.inducedEdges S ∩ G.inducedEdges T).ncard ≤ 3 :=
    (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans_eq hES
  by_contra hgt
  have hinter_eq : G.inducedEdges S ∩ G.inducedEdges T = G.inducedEdges S :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega) (Set.toFinite _)
  have hsubE : G.inducedEdges S ⊆ G.inducedEdges T := fun e he ↦ (hinter_eq ▸ he).2
  have hsubV : S ⊆ T := by
    intro v hv; let p := p4OfIsoInduce eS
    obtain ⟨i, rfl⟩ : v ∈ Set.range p := (range_p4OfIsoInduce eS).symm ▸ hv
    have hex_adj : ∃ j : Fin 4, (pathGraph 4).Adj i j := by fin_cases i <;> decide
    obtain ⟨j, hij⟩ := hex_adj
    exact ((G.mk_mem_inducedEdges_iff T (p i) (p j)).mp (hsubE
      ((G.mk_mem_inducedEdges_iff S (p i) (p j)).mpr ⟨p.map_adj_iff.mpr hij,
        (range_p4OfIsoInduce eS).symm ▸ Set.mem_range_self i,
        (range_p4OfIsoInduce eS).symm ▸ Set.mem_range_self j⟩))).2.1
  exact hST (Set.eq_of_subset_of_ncard_le hsubV (by omega) (Set.toFinite _))

private lemma reachable_induce_compl_of_cycle {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {w : G.Walk v₀ v₀} (hw : w.IsCycle) :
    (G.induce ({v₀}ᶜ : Set V)).Reachable
      ⟨w.snd, (w.adj_snd (by
        have := hw.three_le_length; rw [Walk.not_nil_iff_lt_length]; omega)).ne.symm⟩
      ⟨w.penultimate, (w.adj_penultimate (by
        have := hw.three_le_length; rw [Walk.not_nil_iff_lt_length]; omega)).ne⟩ := by
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  let U : Set V := {v₀}ᶜ; let H : SimpleGraph U := G.induce U
  have hget_ne : ∀ i : ℕ, 1 ≤ i → i ≤ w.length - 1 → w.getVert i ≠ v₀ := fun i hi1 hi2 heq ↦ by
    have := (hw.getVert_endpoint_iff (by omega)).mp heq; omega
  have hstep : ∀ (k : ℕ) (hk : 1 + k ≤ w.length - 1),
      H.Reachable ⟨w.getVert 1, hget_ne 1 (by omega) (by omega)⟩
        ⟨w.getVert (1 + k), hget_ne (1 + k) (by omega) hk⟩ := by
    intro k hk; induction k with
    | zero => exact Reachable.rfl
    | succ k ih =>
      exact (ih (by omega)).trans (Adj.reachable (show H.Adj _ _ from
        w.adj_getVert_succ (by omega)))
  have hsnd : w.getVert 1 = w.snd := by
    cases w with | nil => simp at hlen3 | cons _ _ => rfl
  have hidx : 1 + (w.length - 2) = w.length - 1 := by omega
  have hpen : w.getVert (1 + (w.length - 2)) = w.penultimate := by rw [hidx]
  have h1 : ⟨w.getVert 1, hget_ne 1 (by omega) (by omega)⟩ =
      (⟨w.snd, (w.adj_snd (by rw [Walk.not_nil_iff_lt_length]; omega)).ne.symm⟩ : U) :=
    Subtype.ext hsnd
  have h2 : ⟨w.getVert (1 + (w.length - 2)), hget_ne (1 + (w.length - 2)) (by omega) (by omega)⟩ =
      (⟨w.penultimate, (w.adj_penultimate (by rw [Walk.not_nil_iff_lt_length]; omega)).ne⟩ : U) :=
    Subtype.ext hpen
  rw [← h1, ← h2]; exact hstep (w.length - 2) (by omega)

private lemma nine_contradiction_of_pair {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    (hcard9 : Nat.card V = 9) (pS : pathGraph 4 ↪g G) (T : Set V)
    (hT : Nonempty (G.induce T ≃g pathGraph 4))
    (hmin : ∀ S' T' : Set V, S' ≠ T' → Nonempty (G.induce S' ≃g pathGraph 4) →
      Nonempty (G.induce T' ≃g pathGraph 4) → 3 ≤ (S' ∩ T').ncard)
    (hinter_eq : Set.range pS ∩ T = {pS 0, pS 1, pS 2}) : False := by
  classical
  let S : Set V := Set.range pS
  let a := pS 0; let b := pS 1; let c := pS 2; let d := pS 3
  have hab : G.Adj a b := pS.map_adj_iff.mpr (by decide)
  have hbc : G.Adj b c := pS.map_adj_iff.mpr (by decide)
  have hcd : G.Adj c d := pS.map_adj_iff.mpr (by decide)
  have hnac : ¬ G.Adj a c := mt pS.map_adj_iff.mp (by decide)
  have hnad : ¬ G.Adj a d := mt pS.map_adj_iff.mp (by decide)
  have hnbd : ¬ G.Adj b d := mt pS.map_adj_iff.mp (by decide)
  have hne_ab : a ≠ b := hab.ne; have hne_ac : a ≠ c := fun h ↦ hnad (h ▸ hcd)
  have hne_ad : a ≠ d := fun h ↦ hnac (h ▸ hcd.symm)
  have hne_bc : b ≠ c := hbc.ne; have hne_bd : b ≠ d := fun h ↦ hnad (h ▸ hab)
  have hne_cd : c ≠ d := hcd.ne
  have hS_nc : S.ncard = 4 := ncard_range_p4 pS
  have hinter_nc : (S ∩ T).ncard = 3 := by
    change (Set.range pS ∩ T).ncard = 3
    rw [hinter_eq, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  have hST_union_nc : (S ∪ T).ncard = 5 := by
    have hT_nc : T.ncard = 4 := ncard_eq_four_of_induce_iso_p4 hT.some
    have := Set.ncard_union_add_ncard_inter S T; omega
  have hdel_ab : ¬ (G.deleteEdges {s(a, b)}).IsCograph := fun hc ↦
    not_isEdgeApexCograph_of_forb hG (Or.inr ⟨s(a, b), hab, hc⟩)
  have hdel_bc : ¬ (G.deleteEdges {s(b, c)}).IsCograph := fun hc ↦
    not_isEdgeApexCograph_of_forb hG (Or.inr ⟨s(b, c), hbc, hc⟩)
  obtain ⟨f₁⟩ := not_isCograph_iff.mp hdel_ab; obtain ⟨f₂⟩ := not_isCograph_iff.mp hdel_bc
  let F₁ : Set V := Set.range f₁; let F₂ : Set V := Set.range f₂
  have hcover_gen : ∀ (K₁ K₂ : Set V),
      (∃ k₁ : pathGraph 4 ↪g G.deleteEdges {s(a, b)}, Set.range k₁ = K₁) →
      (∃ k₂ : pathGraph 4 ↪g G.deleteEdges {s(b, c)}, Set.range k₂ = K₂) →
      (S ∪ T) ∪ K₁ ∪ K₂ = Set.univ := by
    intro K₁ K₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩; by_contra hU
    let U : Set V := (S ∪ T) ∪ K₁ ∪ K₂
    rcases isEdgeApexCograph_induce_of_ne_univ hG hU with hCU | ⟨eU, _, hdelU⟩
    · have hpU : pathGraph 4 ↪g G.induce U :=
        { toFun := fun i ↦ ⟨pS i, Set.subset_union_left
            (Set.subset_union_left (Set.subset_union_left (Set.mem_range_self i)))⟩
          inj' := fun i j hij ↦ pS.injective (congrArg Subtype.val hij)
          map_rel_iff' := pS.map_adj_iff }
      exact (isCograph_iff.mp hCU).false hpU
    · let e₀ : Sym2 V := Sym2.map (Subtype.val : U → V) eU
      by_cases heS : e₀ ∈ G.inducedEdges S
      · by_cases heT : e₀ ∈ G.inducedEdges T
        · have heST : e₀ ∈ G.inducedEdges {a, b, c} := by
            have h' : e₀ ∈ G.inducedEdges (S ∩ T) := G.inducedEdges_inter S T ▸ ⟨heS, heT⟩
            change e₀ ∈ G.inducedEdges (Set.range pS ∩ T) at h'
            rwa [hinter_eq] at h'
          obtain ⟨x, y, hxy_eq⟩ : ∃ x y, e₀ = s(x, y) := by
            induction e₀ using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
          rw [hxy_eq] at heST
          have he_cases : e₀ = s(a, b) ∨ e₀ = s(b, c) := by
            obtain ⟨hadj, hx, hy⟩ := (G.mk_mem_inducedEdges_iff {a, b, c} x y).mp heST
            rw [hxy_eq]
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (hadj.ne rfl).elim
            · exact Or.inl rfl
            · exact (hnac hadj).elim
            · exact Or.inl Sym2.eq_swap
            · exact (hadj.ne rfl).elim
            · exact Or.inr rfl
            · exact (hnac hadj.symm).elim
            · exact Or.inr Sym2.eq_swap
            · exact (hadj.ne rfl).elim
          rcases he_cases with he_ab | he_bc
          · exact (isCograph_iff.mp hdelU).false (p4EmbeddingDeleteEdgesInduceOfSubset
              he_ab (Set.subset_union_right.trans Set.subset_union_left) k₁ hk₁)
          · exact (isCograph_iff.mp hdelU).false (p4EmbeddingDeleteEdgesInduceOfSubset
              he_bc Set.subset_union_right k₂ hk₂)
        · obtain ⟨eT⟩ := hT
          exact (isCograph_iff.mp hdelU).false (p4EmbeddingDeleteEdgesInduceOfNotMem
            (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
            (p4OfIsoInduce eT) (range_p4OfIsoInduce eT) heT)
      · exact (isCograph_iff.mp hdelU).false (p4EmbeddingDeleteEdgesInduceOfNotMem
          (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
          pS rfl heS)
  have hdiff_bound_of_edge : ∀ (x y : V), x ≠ y → x ∈ S ∪ T → y ∈ S ∪ T →
      ∀ (k : pathGraph 4 ↪g G.deleteEdges {s(x, y)}),
        (Set.range k \ (S ∪ T)).ncard ≤ 2 ∧
          (s(x, y) ∉ G.inducedEdges (Set.range k) → s(x, y) ∈ G.inducedEdges S →
            (Set.range k \ (S ∪ T)).ncard ≤ 1) := by
    intro x y hxy hxST hyST k
    let K := Set.range k; have hK4 : K.ncard = 4 := ncard_range_p4 k
    have h_sdiff_eq : K \ (S ∪ T) = K \ (K ∩ (S ∪ T)) := by ext z; simp [Set.mem_sdiff]
    have h_notMem_le1 : s(x, y) ∉ G.inducedEdges K → K ≠ S → (K \ (S ∪ T)).ncard ≤ 1 := by
      intro hnot hKS
      have h3 := hmin K S hKS ⟨(p4LiftOfNotMemEdge k hnot).isoInduceRange.symm⟩
        ⟨pS.isoInduceRange.symm⟩
      have h3' : 3 ≤ (K ∩ (S ∪ T)).ncard := h3.trans (Set.ncard_le_ncard
        (Set.inter_subset_inter_right K Set.subset_union_left) (Set.toFinite _))
      rw [h_sdiff_eq, Set.ncard_sdiff Set.inter_subset_left]; omega
    have h_main : (K \ (S ∪ T)).ncard ≤ 2 := by
      by_cases hmem : s(x, y) ∈ G.inducedEdges K
      · obtain ⟨_, hxK, hyK⟩ := (G.mk_mem_inducedEdges_iff K x y).mp hmem
        have hsub : {x, y} ⊆ K ∩ (S ∪ T) := fun z hz ↦
          hz.elim (fun h ↦ h ▸ ⟨hxK, hxST⟩) (fun h ↦ h ▸ ⟨hyK, hyST⟩)
        have h2 : 2 ≤ (K ∩ (S ∪ T)).ncard :=
          ((Set.ncard_pair hxy).symm.le).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
        rw [h_sdiff_eq, Set.ncard_sdiff Set.inter_subset_left]; omega
      · by_cases hKS : K = S
        · have hSS : K \ (S ∪ T) = ∅ := by
            rw [hKS]; ext z; simp only [Set.mem_sdiff, Set.mem_union,
              Set.mem_empty_iff_false, iff_false, not_and]
            exact fun h1 h2 ↦ h2 (Or.inl h1)
          rw [hSS, Set.ncard_empty]; omega
        · exact (h_notMem_le1 hmem hKS).trans (by omega)
    exact ⟨h_main, fun hnot hS_mem ↦
      h_notMem_le1 hnot (fun heq ↦ hnot (by change s(x, y) ∈ G.inducedEdges K; rwa [heq]))⟩
  have ha_ST : a ∈ S ∪ T := Set.subset_union_left ⟨0, rfl⟩
  have hb_ST : b ∈ S ∪ T := Set.subset_union_left ⟨1, rfl⟩
  have hc_ST : c ∈ S ∪ T := Set.subset_union_left ⟨2, rfl⟩
  have hsab_S : s(a, b) ∈ G.inducedEdges S :=
    (G.mk_mem_inducedEdges_iff S a b).mpr ⟨hab, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hsbc_S : s(b, c) ∈ G.inducedEdges S :=
    (G.mk_mem_inducedEdges_iff S b c).mpr ⟨hbc, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
  have hfalse_of_cov : ∀ A₁ A₂ : Set V, (S ∪ T) ∪ A₁ ∪ A₂ = Set.univ →
      (A₁ \ (S ∪ T)).ncard + (A₂ \ (S ∪ T)).ncard ≤ 3 → False := by
    intro A₁ A₂ hcov hsum
    have hcov_sdiff : (S ∪ T) ∪ (A₁ \ (S ∪ T)) ∪ (A₂ \ (S ∪ T)) = Set.univ := by
      rw [← hcov]; ext z; simp [Set.mem_sdiff]; tauto
    have h9le : Nat.card V ≤ 8 := by
      calc Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
        _ = ((S ∪ T) ∪ (A₁ \ (S ∪ T)) ∪ (A₂ \ (S ∪ T))).ncard := by rw [hcov_sdiff]
        _ ≤ ((S ∪ T) ∪ (A₁ \ (S ∪ T))).ncard + (A₂ \ (S ∪ T)).ncard := Set.ncard_union_le _ _
        _ ≤ (S ∪ T).ncard + (A₁ \ (S ∪ T)).ncard + (A₂ \ (S ∪ T)).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
        _ ≤ 8 := by omega
    omega
  have hF₁_2 : (F₁ \ (S ∪ T)).ncard ≤ 2 := (hdiff_bound_of_edge a b hne_ab ha_ST hb_ST f₁).1
  have hF₂_2 : (F₂ \ (S ∪ T)).ncard ≤ 2 := (hdiff_bound_of_edge b c hne_bc hb_ST hc_ST f₂).1
  have h_all_ab_bc : ∀ q : pathGraph 4 ↪g G,
      s(a, b) ∈ G.inducedEdges (Set.range q) ∧ s(b, c) ∈ G.inducedEdges (Set.range q) := by
    intro q; let K := Set.range q; refine ⟨?_, ?_⟩
    · by_contra hnot
      let k₁ := p4RestrictToDeleteEdge q hnot
      have hK_1 : (K \ (S ∪ T)).ncard ≤ 1 :=
        (hdiff_bound_of_edge a b hne_ab ha_ST hb_ST k₁).2 hnot hsab_S
      exact hfalse_of_cov K F₂ (hcover_gen K F₂ ⟨k₁, rfl⟩ ⟨f₂, rfl⟩) (by omega)
    · by_contra hnot
      let k₂ := p4RestrictToDeleteEdge q hnot
      have hK_1 : (K \ (S ∪ T)).ncard ≤ 1 :=
        (hdiff_bound_of_edge b c hne_bc hb_ST hc_ST k₂).2 hnot hsbc_S
      exact hfalse_of_cov F₁ K (hcover_gen F₁ K ⟨f₁, rfl⟩ ⟨k₂, rfl⟩) (by omega)
  have hconnG : G.Connected := by
    by_contra hnc
    have h8 := (disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl hG (Or.inl hnc)).2
    omega
  have hconnC : Gᶜ.Connected := by
    by_contra hnc
    have h8 := (disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl hG (Or.inr hnc)).2
    omega
  let U : Set V := {b}ᶜ
  have hUcograph : (G.induce U).IsCograph := by
    rw [isCograph_iff]; refine ⟨fun q ↦ ?_⟩
    obtain ⟨i, hi⟩ := ((G.mk_mem_inducedEdges_iff _ a b).mp
      (h_all_ab_bc ((Embedding.induce U).comp q)).1).2.2
    exact (q i).2 hi
  have hUnontriv : Nontrivial U :=
    ⟨⟨⟨a, hne_ab⟩, ⟨c, hne_bc.symm⟩, mt (congrArg Subtype.val) hne_ac⟩⟩
  rcases hUcograph.not_connected_or_not_connected_compl with hdiscG | hdiscC
  · let H : SimpleGraph U := G.induce U
    let a' : U := ⟨a, hne_ab⟩; let c' : U := ⟨c, hne_bc.symm⟩; let d' : U := ⟨d, hne_bd.symm⟩
    have h_only_a : ∀ v : U, ¬ H.Reachable c' v → G.Adj b v.1 → v.1 = a := by
      intro v hv_nr hbv; by_contra hva
      have hnv_c : ¬ G.Adj v.1 c := fun hvc ↦
        hv_nr (Adj.reachable (show H.Adj c' v from hvc.symm))
      have hnv_d : ¬ G.Adj v.1 d := fun hvd ↦
        hv_nr ((Adj.reachable (show H.Adj c' d' from hcd)).trans
          (Adj.reachable (show H.Adj d' v from hvd.symm)))
      let q := pathGraphFourEmbedding hbv.symm hbc hcd hnv_c hnv_d hnbd
      rcases ((G.mk_mem_inducedEdges_iff (Set.range q) a b).mp (h_all_ab_bc q).1).2.1 with
        ⟨i, hi⟩
      fin_cases i <;> dsimp [q] at hi
      · exact hva hi
      · exact hne_ab hi.symm
      · exact hne_ac hi.symm
      · exact hne_ad hi.symm
    have ha'_nr : ¬ H.Reachable c' a' := fun hr ↦ by
      obtain ⟨v, hv_nr, hbv⟩ :=
        exists_adj_not_reachable_of_not_connected_compl_singleton hconnG b c' hdiscG
      exact hv_nr ((Subtype.ext (h_only_a v hv_nr hbv).symm : a' = v) ▸ hr)
    refine hdel_ab (isCograph_deleteEdges_singleton_of_forall_p4_of_not_mem_cycle hab
      (fun q ↦ (h_all_ab_bc q).1) fun u cyc hcyc he_mem ↦ ?_)
    have hb_supp : b ∈ cyc.support := cyc.snd_mem_support_of_mem_edges he_mem
    let rot := cyc.rotate b hb_supp
    have hrot_cyc : rot.IsCycle := (Walk.isCycle_rotate hb_supp).mpr hcyc
    have hrot_ne : ¬ rot.Nil := by
      have := hrot_cyc.three_le_length; rw [Walk.not_nil_iff_lt_length]; omega
    have hrot_mem : s(b, a) ∈ rot.edges := by
      rw [Sym2.eq_swap]; exact (cyc.rotate_edges b hb_supp).mem_iff.mpr he_mem
    have ha_eq := Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
      (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hrot_cyc).1 hrot_mem
    let s₁ : U := ⟨rot.snd, (rot.adj_snd hrot_ne).ne.symm⟩
    let s₂ : U := ⟨rot.penultimate, (rot.adj_penultimate hrot_ne).ne⟩
    have hs12 : H.Reachable s₁ s₂ := reachable_induce_compl_of_cycle hrot_cyc
    have hs1_nr : ¬ H.Reachable c' s₁ := by
      rcases ha_eq with h1 | h2
      · exact fun hr ↦ ha'_nr ((Subtype.ext h1 : a' = s₁) ▸ hr)
      · exact fun hr ↦ ha'_nr ((Subtype.ext h2 : a' = s₂) ▸ hr.trans hs12)
    have hs2_nr : ¬ H.Reachable c' s₂ := fun hr ↦ hs1_nr (hr.trans hs12.symm)
    exact hrot_cyc.snd_ne_penultimate ((h_only_a s₁ hs1_nr (rot.adj_snd hrot_ne)).trans
      (h_only_a s₂ hs2_nr (rot.adj_penultimate hrot_ne).symm).symm)
  · rw [compl_induce_eq] at hdiscC
    let HC : SimpleGraph U := Gᶜ.induce U
    let a' : U := ⟨a, hne_ab⟩; let c' : U := ⟨c, hne_bc.symm⟩; let d' : U := ⟨d, hne_bd.symm⟩
    have hc_ac : Gᶜ.Adj a c := (G.compl_adj a c).mpr ⟨hne_ac, hnac⟩
    have hc_ad : Gᶜ.Adj a d := (G.compl_adj a d).mpr ⟨hne_ad, hnad⟩
    have hc_bd : Gᶜ.Adj b d := (G.compl_adj b d).mpr ⟨hne_bd, hnbd⟩
    have hnc_ba : ¬ Gᶜ.Adj b a := fun h ↦ ((G.compl_adj b a).mp h).2 hab.symm
    obtain ⟨v, hv_nr, hbvC⟩ :=
      exists_adj_not_reachable_of_not_connected_compl_singleton hconnC b a' hdiscC
    have hnv_d : ¬ Gᶜ.Adj v.1 d := fun hvd ↦
      hv_nr ((Adj.reachable (show HC.Adj a' d' from hc_ad)).trans
        (Adj.reachable (show HC.Adj d' v from hvd.symm)))
    have hnv_a : ¬ Gᶜ.Adj v.1 a := fun hva ↦
      hv_nr (Adj.reachable (show HC.Adj a' v from hva.symm))
    let qC := pathGraphFourEmbedding hbvC.symm hc_bd hc_ad.symm hnv_d hnv_a hnc_ba
    have hc_in := ((G.mk_mem_inducedEdges_iff (Set.range (p4OfCompl qC)) b c).mp
      (h_all_ab_bc (p4OfCompl qC)).2).2.2
    rw [range_p4OfCompl] at hc_in; rcases hc_in with ⟨i, hi⟩
    fin_cases i <;> dsimp [qC] at hi
    · exact hv_nr ((Subtype.ext hi : v = c') ▸ Adj.reachable (show HC.Adj a' c' from hc_ac))
    · exact hne_bc hi
    · exact hne_cd hi.symm
    · exact hne_ac hi

/-- **Upper order bound of Theorem `\ref{cograph_extension}`**: every minimal forbidden induced
subgraph for edge-apex cographs has at most `8` vertices. -/
theorem natCard_le_eight_of_isForbiddenInducedSubgraph_edgeApexCograph {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    Nat.card V ≤ 8 := by
  classical
  have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  have h10 : Nat.card V ≤ 10 :=
    natCard_le_ten_of_isForbiddenInducedSubgraph_edgeApexClass_cographClass hG
  let P (q : ℕ) : Prop := ∃ S T : Set V, S ≠ T ∧ Nonempty (G.induce S ≃g pathGraph 4) ∧
    Nonempty (G.induce T ≃g pathGraph 4) ∧ (S ∩ T).ncard = q
  have hexP : ∃ q, P q := by
    obtain ⟨S, T, hST, hS, hT⟩ :=
      exists_distinct_p4_of_isForbiddenInducedSubgraph_edgeApexCograph hG
    exact ⟨(S ∩ T).ncard, S, T, hST, hS, hT, rfl⟩
  let q := Nat.find hexP
  obtain ⟨S, T, hST, hS, hT, hq⟩ := Nat.find_spec hexP
  have hmin : ∀ S' T' : Set V, S' ≠ T' → Nonempty (G.induce S' ≃g pathGraph 4) →
      Nonempty (G.induce T' ≃g pathGraph 4) → q ≤ (S' ∩ T').ncard :=
    fun S' T' hne hS' hT' ↦ Nat.find_min' hexP ⟨S', T', hne, hS', hT', rfl⟩
  have hbound := natCard_le_eight_sub_add_two_mul_of_distinct_p4 hG hST hS hT
  have hk_le : (G.inducedEdges S ∩ G.inducedEdges T).ncard ≤ 2 :=
    le_two_ncard_inter_inducedEdges_of_distinct_p4 hST hS hT
  have hq_le : q ≤ 3 := by
    have hS_forb := (isForbiddenInducedSubgraph_cographClass_iff _).mpr hS
    have hT_forb := (isForbiddenInducedSubgraph_cographClass_iff _).mpr hT
    have hlt := hS_forb.ncard_inter_lt_of_ne isHereditaryGraphClass_cographClass.isGraphClass
      hT_forb hST
    have hS4 : S.ncard = 4 := ncard_eq_four_of_induce_iso_p4 hS.some; omega
  by_cases hq1 : q ≤ 1
  · have hk0 : (G.inducedEdges S ∩ G.inducedEdges T).ncard = 0 := by
      rw [G.inducedEdges_inter S T, inducedEdges_eq_empty_of_ncard_le_one (hq ▸ hq1),
        Set.ncard_empty]
    omega
  · by_cases hq2 : q = 2
    · have hk1 : (G.inducedEdges S ∩ G.inducedEdges T).ncard ≤ 1 := by
        rw [G.inducedEdges_inter S T]; exact le_one_ncard_inducedEdges_of_ncard_eq_two (hq ▸ hq2)
      omega
    · have hq3 : q = 3 := by omega
      by_cases hk1 : (G.inducedEdges S ∩ G.inducedEdges T).ncard ≤ 1
      · omega
      · have hk2 : (G.inducedEdges S ∩ G.inducedEdges T).ncard = 2 := by omega
        by_contra hgt8; have hcard9 : Nat.card V = 9 := by omega
        obtain ⟨eS⟩ := hS; let pS := p4OfIsoInduce eS
        have hpS_range : Set.range pS = S := range_p4OfIsoInduce eS
        have hS4 : S.ncard = 4 := hpS_range ▸ ncard_range_p4 pS
        have hmin3 : ∀ S' T' : Set V, S' ≠ T' → Nonempty (G.induce S' ≃g pathGraph 4) →
            Nonempty (G.induce T' ≃g pathGraph 4) → 3 ≤ (S' ∩ T').ncard := hq3 ▸ hmin
        have h0or3 : pS 3 ∉ T ∨ pS 0 ∉ T := by
          by_contra hboth; rw [not_or, not_not, not_not] at hboth
          have h12 : pS 1 ∉ T ∨ pS 2 ∉ T := by
            by_contra h12_in; rw [not_or, not_not, not_not] at h12_in
            have hsub : S ⊆ T := fun v hv ↦ by
              rw [← hpS_range] at hv; obtain ⟨i, rfl⟩ := hv
              fin_cases i; exacts [hboth.2, h12_in.1, h12_in.2, hboth.1]
            have hT4 : T.ncard = 4 := ncard_eq_four_of_induce_iso_p4 hT.some
            exact hST (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _))
          rcases h12 with h1 | h2
          · have hsub_e : G.inducedEdges S ∩ G.inducedEdges T ⊆ {s(pS 2, pS 3)} := by
              intro e he; have heS : e ∈ G.inducedEdges (Set.range pS) := hpS_range ▸ he.1
              rw [inducedEdges_range_pathGraph_four] at heS; rcases heS with rfl | rfl | rfl
              · exact (h1 ((G.mk_mem_inducedEdges_iff T (pS 0) (pS 1)).mp he.2).2.2).elim
              · exact (h1 ((G.mk_mem_inducedEdges_iff T (pS 1) (pS 2)).mp he.2).2.1).elim
              · exact Set.mem_singleton _
            have hle1 := (Set.ncard_le_ncard hsub_e (Set.finite_singleton _)).trans
              (Set.ncard_singleton _).le
            omega
          · have hsub_e : G.inducedEdges S ∩ G.inducedEdges T ⊆ {s(pS 0, pS 1)} := by
              intro e he; have heS : e ∈ G.inducedEdges (Set.range pS) := hpS_range ▸ he.1
              rw [inducedEdges_range_pathGraph_four] at heS; rcases heS with rfl | rfl | rfl
              · exact Set.mem_singleton _
              · exact (h2 ((G.mk_mem_inducedEdges_iff T (pS 1) (pS 2)).mp he.2).2.2).elim
              · exact (h2 ((G.mk_mem_inducedEdges_iff T (pS 2) (pS 3)).mp he.2).2.1).elim
            have hle1 := (Set.ncard_le_ncard hsub_e (Set.finite_singleton _)).trans
              (Set.ncard_singleton _).le
            omega
        have hinter_of_notMem : ∀ (q_emb : pathGraph 4 ↪g G), Set.range q_emb = S →
            q_emb 3 ∉ T → Set.range q_emb ∩ T = {q_emb 0, q_emb 1, q_emb 2} := by
          intro q_emb hq_r h3
          have hsub : Set.range q_emb ∩ T ⊆ {q_emb 0, q_emb 1, q_emb 2} := by
            intro v ⟨hvq, hvT⟩; obtain ⟨i, rfl⟩ := hvq; fin_cases i
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            · exact (h3 hvT).elim
          refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
          have hle3 : ({q_emb 0, q_emb 1, q_emb 2} : Set V).ncard ≤ 3 :=
            (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
              (Nat.succ_le_succ (Set.ncard_singleton _).le)))
          have h3_eq : (Set.range q_emb ∩ T).ncard = 3 := by rw [hq_r]; exact hq.trans hq3
          omega
        rcases h0or3 with h3 | h0
        · exact nine_contradiction_of_pair hG hcard9 pS T hT hmin3
            (hinter_of_notMem pS hpS_range h3)
        · let pS_rev := p4Rev pS
          have hrev_r : Set.range pS_rev = S := (range_p4Rev pS).trans hpS_range
          exact nine_contradiction_of_pair hG hcard9 pS_rev T hT hmin3
            (hinter_of_notMem pS_rev hrev_r (by simpa [pS_rev, p4Rev] using h0))

/-- **Order bounds of Theorem `\ref{cograph_extension}`**: every minimal forbidden induced subgraph
for edge-apex cographs satisfies `5 ≤ Nat.card V ≤ 8`. -/
theorem natCard_mem_Icc_five_eight_of_isForbiddenInducedSubgraph_edgeApexCograph {V : Type}
    {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    5 ≤ Nat.card V ∧ Nat.card V ≤ 8 :=
  ⟨five_le_natCard_of_isForbiddenInducedSubgraph_edgeApexCograph hG,
    natCard_le_eight_of_isForbiddenInducedSubgraph_edgeApexCograph hG⟩

end OrderBounds

end Papers.arxiv_2403_09456
