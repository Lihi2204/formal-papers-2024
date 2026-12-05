/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Coleman, Gabrielle Fischberg, Charles
   Gong, Joshua Harrington, Tony W. H. Wong, "Paired $(n-1)$-to-$(n-1)$ disjoint path covers in
   bipartite transposition-like graphs", arXiv:2402.11381, https://arxiv.org/abs/2402.11381,
   DOI: https://doi.org/10.1016/j.dam.2025.07.038. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Basic
public import Papers.arxiv_2402_11381.Weld

/-!
# Weld Layer Extension and Bipartition Alignment

This module develops walk and paired path cover lifting between induced subgraphs and ambient
graphs, bipartition alignment on individual weld layers (`IsWeld`), and the layer
extension lemma for bipartite welds of equitable Hamiltonian-laceable layers.

## Main declarations

* `hasPairedPathCover_map_induce`,
  `hasPairedPathCover_of_induce_eq`,
  `hasPairedPathCover_of_induce_eq_univ`,
  `hasPairedPathCover_of_subweld_walks`,
  `IsWeld.induceBiUnionUnivIso`: lifting and transporting paired disjoint path covers
  and walks between `G.induce S`, subwelds `G.induce (⋃ i ∈ J, L i)`, and `G`.
* `isEquitableBipartition_induce_of_preconnected`,
  `isBalancedPairedPathCoverableWith_layer`,
  `isBipartitePairedPathCoverableWith_layer_one`,
  `isBipartitePairedPathCoverableWith_layer`,
  `ncard_layer_inter_bipartition_eq_of_equitable`: aligning an ambient
  bipartition `(V₁, V₂)` with the equitable, balanced, and side-prescribed path coverability
  structures on each layer `G.induce (L i)`.
* `IsWeld.hasPairedPathCover_of_induce_biUnion`,
  `IsWeld.hasPairedPathCover_of_induce_biUnion_of_isBipartitePairedPathCoverable`,
  `IsWeld.hasPairedPathCover_of_layer_walks`: extending a $k$-PDPC (`1 ≤ k`) from a
  subweld over `J : Set ι` to the full bipartite weld `G`.

## Source correspondence

* `main.tex`:
  * Layer-extension lemma for $k$-PDPCs ($k \ge 1$) from a subweld to the full bipartite weld
    (`IsWeld.hasPairedPathCover_of_induce_biUnion`,
    `IsWeld.hasPairedPathCover_of_induce_biUnion_of_isBipartitePairedPathCoverable`,
    `IsWeld.hasPairedPathCover_of_layer_walks`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section InducedWalksAndCovers

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- Lifting a paired disjoint path cover of `G.induce S` to pairwise disjoint simple paths in `G`
whose supports lie in `S` and cover `S`. -/
theorem hasPairedPathCover_map_induce {S : Set V} {k : ℕ} {s t : Fin k → S}
    (h : (G.induce S).HasPairedPathCover s t) :
    (fun i ↦ (s i).1).Injective ∧ (fun i ↦ (t i).1).Injective ∧
      (∀ i j, (s i).1 ≠ (t j).1) ∧
      ∃ P : ∀ i : Fin k, G.Walk (s i).1 (t i).1,
        (∀ i, (P i).IsPath) ∧ Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support) ∧
          (∀ i, ∀ v ∈ (P i).support, v ∈ S) ∧ ∀ v ∈ S, ∃ i, v ∈ (P i).support := by
  rw [hasPairedPathCover_def] at h
  rcases h with ⟨hs, ht, hst, Q, hQ, hdisj, hcov⟩
  have heq : ∀ x : S, (Embedding.induce (G := G) S).toHom x = x.1 := fun x ↦ by simp
  let P : ∀ i : Fin k, G.Walk (s i).1 (t i).1 := fun i ↦
    ((Q i).map (Embedding.induce S).toHom).copy (heq (s i)) (heq (t i))
  have hsupp : ∀ i v, v ∈ (P i).support ↔ ∃ a ∈ (Q i).support, a.1 = v := by
    intro i v
    dsimp only [P]
    rw [Walk.support_copy, Walk.support_map, List.mem_map]
    simp only [heq]
  refine ⟨fun i j hij ↦ hs (Subtype.ext hij), fun i j hij ↦ ht (Subtype.ext hij),
    fun i j hij ↦ hst i j (Subtype.ext hij), P,
    fun i ↦ (Walk.isPath_copy _ (heq (s i)) (heq (t i))).mpr
      ((hQ i).map (Embedding.induce (G := G) S).injective),
    fun i j hij v hv₁ hv₂ ↦ ?_, fun i v hv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (hsupp i v).mp hv₁
    obtain ⟨b, hb, hba⟩ := (hsupp j a.1).mp hv₂
    exact hdisj hij ha ((Subtype.ext hba) ▸ hb)
  · obtain ⟨a, _, rfl⟩ := (hsupp i v).mp hv
    exact a.2
  · obtain ⟨i, hi⟩ := hcov ⟨v, hv⟩
    exact ⟨i, (hsupp i v).mpr ⟨⟨v, hv⟩, hi, rfl⟩⟩

/-- Transporting a paired disjoint path cover between induced subgraphs on equal vertex sets. -/
theorem hasPairedPathCover_of_induce_eq {S T : Set V} (hST : S = T) {k : ℕ} {s t : Fin k → S}
    (h : (G.induce S).HasPairedPathCover s t) :
    (G.induce T).HasPairedPathCover
      (fun i ↦ ⟨(s i).1, hST ▸ (s i).2⟩) (fun i ↦ ⟨(t i).1, hST ▸ (t i).2⟩) := by
  subst hST
  exact h

/-- When `S = Set.univ`, a paired disjoint path cover of `G.induce S` lifts to `G`. -/
theorem hasPairedPathCover_of_induce_eq_univ {S : Set V} {k : ℕ} {s t : Fin k → S}
    (hS : S = Set.univ) (h : (G.induce S).HasPairedPathCover s t) :
    G.HasPairedPathCover (fun i ↦ (s i).1) (fun i ↦ (t i).1) := by
  subst hS
  exact h.map G.induceUnivIso

/-- Canonical isomorphism between the subweld induced on `Set.univ` and the ambient weld `G`. -/
def IsWeld.induceBiUnionUnivIso (hw : IsWeld G L) :
    G.induce (⋃ i ∈ (Set.univ : Set ι), L i) ≃g G :=
  (Iso.refl.induce (by rw [Set.biUnion_univ, hw.iUnion_eq]; exact Set.bijOn_id _)).trans
    G.induceUnivIso

@[simp]
lemma IsWeld.induceBiUnionUnivIso_apply (hw : IsWeld G L)
    (x : ↥(⋃ i ∈ (Set.univ : Set ι), L i)) :
    hw.induceBiUnionUnivIso x = x.1 :=
  rfl

/-- Inducing a family of pairwise disjoint simple walks in `G` whose supports lie inside and cover
a subweld `⋃ i ∈ (J : Set ι), L i` yields a paired disjoint path cover of the subweld. -/
theorem hasPairedPathCover_of_subweld_walks (L : ι → Set V) (J : Finset ι) {k : ℕ}
    {s t : Fin k → V} (hs : s.Injective) (ht : t.Injective) (hst : ∀ i j, s i ≠ t j)
    (hs_mem : ∀ m, s m ∈ ⋃ i ∈ (J : Set ι), L i)
    (ht_mem : ∀ m, t m ∈ ⋃ i ∈ (J : Set ι), L i)
    (P : ∀ m : Fin k, G.Walk (s m) (t m)) (hP : ∀ m, (P m).IsPath)
    (hdisj : Pairwise (fun m n ↦ (P m).support.Disjoint (P n).support))
    (hsub : ∀ m, ∀ v ∈ (P m).support, v ∈ ⋃ i ∈ (J : Set ι), L i)
    (hcov : ∀ v ∈ ⋃ i ∈ (J : Set ι), L i, ∃ m, v ∈ (P m).support) :
    (G.induce (⋃ i ∈ (J : Set ι), L i)).HasPairedPathCover
      (fun m ↦ ⟨s m, hs_mem m⟩) (fun m ↦ ⟨t m, ht_mem m⟩) := by
  rw [hasPairedPathCover_def]
  refine ⟨fun i j hij ↦ hs (congrArg Subtype.val hij),
    fun i j hij ↦ ht (congrArg Subtype.val hij),
    fun i j hij ↦ hst i j (congrArg Subtype.val hij),
    fun m ↦ (P m).induce (⋃ i ∈ (J : Set ι), L i) (hsub m),
    fun m ↦ Walk.IsPath.of_map (f := (Embedding.induce _).toHom) (by
      rw [Walk.map_induce]; exact hP m),
    fun m n hmn x hx₁ hx₂ ↦ ?_, fun v ↦ ?_⟩
  · simp only [Walk.support_induce, List.mem_attachWith] at hx₁ hx₂
    exact hdisj hmn hx₁ hx₂
  · obtain ⟨m, hm⟩ := hcov v.1 v.2
    exact ⟨m, by simp only [Walk.support_induce, List.mem_attachWith]; exact hm⟩

end InducedWalksAndCovers

section BipartitionAlignment

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- On a preconnected layer `G.induce (L i)` admitting an equitable bipartition, the restriction of
any ambient bipartition `(V₁, V₂)` is equitable. -/
theorem isEquitableBipartition_induce_of_preconnected {i : ι}
    {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) (hpre : (G.induce (L i)).Preconnected)
    (heq : ∃ A B, (G.induce (L i)).IsEquitableBipartition A B) :
    (G.induce (L i)).IsEquitableBipartition (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) := by
  obtain ⟨A, B, hAB⟩ := heq
  rcases hAB.isFullBipartition.eq_or_swap_of_preconnected hpre (hbip.induce (L i)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hAB, hAB.symm]

private lemma isBalancedPairedPathCoverableWith_symm {W : Type*} {H : SimpleGraph W}
    {A B : Set W} {k : ℕ} (h : H.IsBalancedPairedPathCoverableWith A B k) :
    H.IsBalancedPairedPathCoverableWith B A k := by
  rw [isBalancedPairedPathCoverableWith_def] at h ⊢
  rcases h with ⟨hfin, hbip, hdiff, hcov⟩
  refine ⟨hfin, hbip.symm, by rw [← Int.natAbs_neg, neg_sub]; exact hdiff,
    fun s t hs ht hst hbal ↦ hcov s t hs ht hst ((isBalancedEndpoints_comm A B s t).mpr hbal)⟩

/-- If an induced layer `G.induce (L i)` is Hamiltonian-laceable, then it is balanced `1`-to-`1`
path coverable with respect to the restriction of any ambient full bipartition `(V₁, V₂)`. -/
theorem isBalancedPairedPathCoverableWith_layer {i : ι}
    {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    (hlace : (G.induce (L i)).IsHamiltonianLaceable) :
    (G.induce (L i)).IsBalancedPairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1 := by
  have hpre : (G.induce (L i)).Preconnected := hlace.preconnected
  rw [isHamiltonianLaceable_def, isBalancedPairedPathCoverable_def] at hlace
  obtain ⟨A, B, hW⟩ := hlace
  rcases hW.isFullBipartition.eq_or_swap_of_preconnected hpre (hbip.induce (L i)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hW, isBalancedPairedPathCoverableWith_symm hW]

/-- If an induced layer `G.induce (L i)` is Hamiltonian-laceable and admits an equitable
bipartition, then it is side-prescribed `1`-to-`1` path coverable with respect to the restricted
ambient bipartition. -/
theorem isBipartitePairedPathCoverableWith_layer_one {i : ι}
    {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    (hlace : (G.induce (L i)).IsHamiltonianLaceable)
    (heq : ∃ A B, (G.induce (L i)).IsEquitableBipartition A B) :
    (G.induce (L i)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1 :=
  (isBipartitePairedPathCoverableWith_one_iff_isBalancedPairedPathCoverableWith
    (isEquitableBipartition_induce_of_preconnected hbip hlace.preconnected heq)).mpr
    (isBalancedPairedPathCoverableWith_layer hbip hlace)

/-- If an induced layer `G.induce (L i)` is side-prescribed `m`-PDPC coverable (`1 ≤ m ≤ A.ncard`)
for some equitable bipartition `(A, B)`, then it is side-prescribed `m`-PDPC coverable with
respect to the restricted ambient bipartition. -/
theorem isBipartitePairedPathCoverableWith_layer {i : ι}
    {V₁ V₂ : Set V} {A B : Set ↥(L i)} {m : ℕ} (hbip : G.IsFullBipartition V₁ V₂)
    (heq : (G.induce (L i)).IsEquitableBipartition A B)
    (hcov : (G.induce (L i)).IsBipartitePairedPathCoverableWith A B m)
    (hm : 1 ≤ m) (hle : m ≤ A.ncard) :
    (G.induce (L i)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) m := by
  have hpre : (G.induce (L i)).Preconnected := hcov.preconnected_of_le hm heq hle
  rcases heq.isFullBipartition.eq_or_swap_of_preconnected hpre (hbip.induce (L i)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hcov, hcov.symm]

/-- If the restriction of `(V₁, V₂)` to layer `L i` is an equitable bipartition, then `L i ∩ V₁`
and `L i ∩ V₂` have equal cardinality and half the size of `L i`. -/
theorem ncard_layer_inter_bipartition_eq_of_equitable {i : ι}
    {V₁ V₂ : Set V}
    (heq : (G.induce (L i)).IsEquitableBipartition (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂)) :
    (L i ∩ V₁).ncard = (L i ∩ V₂).ncard ∧ 2 * (L i ∩ V₁).ncard = (L i).ncard := by
  have himg : ∀ S : Set V, (Subtype.val : ↥(L i) → V) '' (Subtype.val ⁻¹' S) = L i ∩ S := by
    intro S
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_inter_iff, exists_prop]
  have hc1 : (L i ∩ V₁).ncard = (Subtype.val ⁻¹' V₁ : Set ↥(L i)).ncard := by
    rw [← himg V₁, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hc2 : (L i ∩ V₂).ncard = (Subtype.val ⁻¹' V₂ : Set ↥(L i)).ncard := by
    rw [← himg V₂, Set.ncard_image_of_injective _ Subtype.val_injective]
  have htwo := heq.natCard_eq_two_mul
  rw [Nat.card_coe_set_eq] at htwo
  exact ⟨by rw [hc1, hc2, heq.ncard_eq], by rw [hc1, ← htwo]⟩

end BipartitionAlignment

section LayerExtension

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

private lemma disjoint_layer_biUnion {hw : IsWeld G L} {K : Set ι} {r : ι} (hr : r ∉ K) :
    Disjoint (L r) (⋃ i ∈ K, L i) := by
  refine Set.disjoint_iUnion₂_right.mpr fun i hi ↦ ?_
  have hne : r ≠ i := fun hEq ↦ hr (hEq ▸ hi)
  exact hw.pairwise_disjoint hne

private lemma extend_path_across_layer (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {K : Set ι} {r : ι} (hr : r ∉ K)
    (hlace : (G.induce (L r)).IsHamiltonianLaceable)
    (heq : ∃ A B, (G.induce (L r)).IsEquitableBipartition A B)
    {a b : V} (hab : a ≠ b) (p : G.Walk a b) (hp : p.IsPath)
    (hp_sub : ∀ v ∈ p.support, v ∈ ⋃ i ∈ K, L i) :
    ∃ p' : G.Walk a b, p'.IsPath ∧
      (∀ v ∈ p'.support, v ∈ ⋃ i ∈ insert r K, L i) ∧
      (∀ v, v ∈ p'.support ↔ v ∈ p.support ∨ v ∈ L r) := by
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ c _ hadj q =>
    have hq_path : q.IsPath := hp.of_cons
    have ha_not_q : a ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
    have ha_K : a ∈ ⋃ i ∈ K, L i := hp_sub a (Walk.start_mem_support _)
    have hc_K : c ∈ ⋃ i ∈ K, L i :=
      hp_sub c (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    have hdisj_rK : Disjoint (L r) (⋃ i ∈ K, L i) := disjoint_layer_biUnion (hw := hw) hr
    have hr_a : r ≠ hw.layerIndex a := by
      intro hEq
      have ha_r : a ∈ L r := hEq ▸ hw.mem_layerIndex a
      exact Set.disjoint_left.mp hdisj_rK ha_r ha_K
    have hr_c : r ≠ hw.layerIndex c := by
      intro hEq
      have hc_r : c ∈ L r := hEq ▸ hw.mem_layerIndex c
      exact Set.disjoint_left.mp hdisj_rK hc_r hc_K
    let a' : V := hw.layerNeighbor a r
    let c' : V := hw.layerNeighbor c r
    have ha_adj : G.Adj a a' := hw.adj_layerNeighbor hr_a
    have hc_adj : G.Adj c c' := hw.adj_layerNeighbor hr_c
    have ha_r : a' ∈ L r := hw.layerNeighbor_mem a r
    have hc_r : c' ∈ L r := hw.layerNeighbor_mem c r
    have hcov_r := isBipartitePairedPathCoverableWith_layer_one hbip hlace heq
    have hpdpc_r : (G.induce (L r)).HasPairedPathCover
        (fun _ : Fin 1 ↦ ⟨a', ha_r⟩) (fun _ : Fin 1 ↦ ⟨c', hc_r⟩) := by
      rw [isBipartitePairedPathCoverableWith_def] at hcov_r
      rcases hbip.mem_of_adj hadj with ⟨ha1, hc2⟩ | ⟨ha2, hc1⟩
      · have ha'2 : a' ∈ V₂ := hbip.mem_of_mem_adj ha1 ha_adj
        have hc'1 : c' ∈ V₁ := hbip.mem_of_mem_adj' hc2 hc_adj
        exact (hcov_r.2 (fun _ ↦ ⟨c', hc_r⟩) (fun _ ↦ ⟨a', ha_r⟩)
          (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
          (fun _ ↦ hc'1) (fun _ ↦ ha'2)).symm
      · have ha'1 : a' ∈ V₁ := hbip.mem_of_mem_adj' ha2 ha_adj
        have hc'2 : c' ∈ V₂ := hbip.mem_of_mem_adj hc1 hc_adj
        exact hcov_r.2 (fun _ ↦ ⟨a', ha_r⟩) (fun _ ↦ ⟨c', hc_r⟩)
          (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
          (fun _ ↦ ha'1) (fun _ ↦ hc'2)
    obtain ⟨_, _, _, Qs, hQ_path, _, hQ_sub, hQ_cov⟩ := hasPairedPathCover_map_induce hpdpc_r
    let Q : G.Walk a' c' := Qs 0
    have hQq_disj : Q.support.Disjoint q.support := by
      intro v hvQ hvq
      have hv_r : v ∈ L r := hQ_sub 0 v hvQ
      have hv_K : v ∈ ⋃ i ∈ K, L i := hp_sub v (List.mem_cons_of_mem _ hvq)
      exact Set.disjoint_left.mp hdisj_rK hv_r hv_K
    have ha_not_Q : a ∉ Q.support := fun haQ ↦
      Set.disjoint_left.mp hdisj_rK (hQ_sub 0 a haQ) ha_K
    let tailWalk : G.Walk a' b := Q.append (.cons hc_adj.symm q)
    have htail_path : tailWalk.IsPath :=
      Walk.IsPath.append_cons_of_disjoint (hQ_path 0) hq_path hc_adj.symm hQq_disj
    have ha_not_tail : a ∉ tailWalk.support := by
      rw [Walk.mem_support_append_cons_iff]
      exact fun h ↦ h.elim ha_not_Q ha_not_q
    refine ⟨Walk.cons ha_adj tailWalk, htail_path.cons ha_not_tail, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · simp only [tailWalk, Walk.support_cons, List.mem_cons,
        Walk.mem_support_append_cons_iff] at hv
      rcases hv with rfl | hvQ | hvq
      · exact Set.mem_biUnion (Set.mem_insert_of_mem r (Set.mem_iUnion₂.mp ha_K).choose_spec.1)
          (Set.mem_iUnion₂.mp ha_K).choose_spec.2
      · exact Set.mem_biUnion (Set.mem_insert r K) (hQ_sub 0 v hvQ)
      · obtain ⟨i, hiK, hvi⟩ := Set.mem_iUnion₂.mp (hp_sub v (List.mem_cons_of_mem _ hvq))
        exact Set.mem_biUnion (Set.mem_insert_of_mem r hiK) hvi
    · simp only [tailWalk, Walk.support_cons, List.mem_cons, Walk.mem_support_append_cons_iff]
      constructor
      · rintro (rfl | hvQ | hvq)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (hQ_sub 0 v hvQ)
        · exact Or.inl (Or.inr hvq)
      · rintro ((rfl | hvq) | hvr)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hvq)
        · obtain ⟨i, hi⟩ := hQ_cov v hvr
          rw [Subsingleton.elim i 0] at hi
          exact Or.inr (Or.inl hi)

private lemma extend_walks_across_finset (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂)
    (hlace : ∀ i : ι, (G.induce (L i)).IsHamiltonianLaceable)
    (heq : ∀ i : ι, ∃ A B, (G.induce (L i)).IsEquitableBipartition A B)
    {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → V} (hst : ∀ i j, s i ≠ t j)
    (J : Set ι) (T : Finset ι)
    (P : ∀ m : Fin k, G.Walk (s m) (t m)) (hP : ∀ m, (P m).IsPath)
    (hdisj : Pairwise (fun m n ↦ (P m).support.Disjoint (P n).support))
    (hsub : ∀ m, ∀ v ∈ (P m).support, v ∈ ⋃ i ∈ J, L i)
    (hcov : ∀ v ∈ ⋃ i ∈ J, L i, ∃ m, v ∈ (P m).support) :
    ∃ P' : ∀ m : Fin k, G.Walk (s m) (t m),
      (∀ m, (P' m).IsPath) ∧ Pairwise (fun m n ↦ (P' m).support.Disjoint (P' n).support) ∧
        (∀ m, ∀ v ∈ (P' m).support, v ∈ ⋃ i ∈ J ∪ (T : Set ι), L i) ∧
        ∀ v ∈ ⋃ i ∈ J ∪ (T : Set ι), L i, ∃ m, v ∈ (P' m).support := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨P, hP, hdisj, by simpa using hsub, by simpa using hcov⟩
  | @insert r T hrT ih =>
    obtain ⟨P₁, hP₁, hdisj₁, hsub₁, hcov₁⟩ := ih
    let K : Set ι := J ∪ (T : Set ι)
    have hUnion : J ∪ (↑(insert r T) : Set ι) = insert r K := by
      ext x
      simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, K]
      tauto
    rw [hUnion]
    by_cases hrK : r ∈ K
    · rw [Set.insert_eq_of_mem hrK]
      exact ⟨P₁, hP₁, hdisj₁, hsub₁, hcov₁⟩
    · let i₀ : Fin k := ⟨0, hk⟩
      obtain ⟨p', hp', hp'_sub, hp'_supp⟩ := extend_path_across_layer hw hbip hrK (hlace r)
        (heq r) (hst i₀ i₀) (P₁ i₀) (hP₁ i₀) (hsub₁ i₀)
      let P' : ∀ m : Fin k, G.Walk (s m) (t m) := fun m ↦
        if h : m = i₀ then p'.copy (congrArg s h.symm) (congrArg t h.symm) else P₁ m
      have hsupp_i₀ : ∀ m (hm : m = i₀) (v : V), v ∈ (P' m).support ↔ v ∈ p'.support := by
        intro m hm v
        simp only [P', hm, ↓reduceDIte, Walk.support_copy]
      have hsupp_ne : ∀ m (hm : m ≠ i₀) (v : V), v ∈ (P' m).support ↔ v ∈ (P₁ m).support := by
        intro m hm v
        simp only [P', hm, ↓reduceDIte]
      have hdisj_rK : Disjoint (L r) (⋃ i ∈ K, L i) := disjoint_layer_biUnion (hw := hw) hrK
      refine ⟨P', fun m ↦ ?_, fun m n hmn v hvm hvn ↦ ?_, fun m v hv ↦ ?_, fun v hv ↦ ?_⟩
      · by_cases hm : m = i₀
        · simp only [P', hm, ↓reduceDIte, Walk.isPath_copy]
          exact hp'
        · simp only [P', hm, ↓reduceDIte]
          exact hP₁ m
      · by_cases hm : m = i₀ <;> by_cases hn : n = i₀
        · exact absurd (hm.trans hn.symm) hmn
        · rw [hsupp_i₀ m hm v, hp'_supp v] at hvm
          rw [hsupp_ne n hn v] at hvn
          rcases hvm with hvm₁ | hvmr
          · exact hdisj₁ (hm ▸ hmn) hvm₁ hvn
          · exact Set.disjoint_left.mp hdisj_rK hvmr (hsub₁ n v hvn)
        · rw [hsupp_ne m hm v] at hvm
          rw [hsupp_i₀ n hn v, hp'_supp v] at hvn
          rcases hvn with hvn₁ | hvnr
          · exact hdisj₁ (hn ▸ hmn) hvm hvn₁
          · exact Set.disjoint_left.mp hdisj_rK hvnr (hsub₁ m v hvm)
        · rw [hsupp_ne m hm v] at hvm
          rw [hsupp_ne n hn v] at hvn
          exact hdisj₁ hmn hvm hvn
      · by_cases hm : m = i₀
        · rw [hsupp_i₀ m hm v] at hv
          exact hp'_sub v hv
        · rw [hsupp_ne m hm v] at hv
          obtain ⟨i, hiK, hvi⟩ := Set.mem_iUnion₂.mp (hsub₁ m v hv)
          exact Set.mem_biUnion (Set.mem_insert_of_mem r hiK) hvi
      · obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.mp hv
        rcases Set.mem_insert_iff.mp hi with rfl | hiK
        · exact ⟨i₀, (hsupp_i₀ i₀ rfl v).mpr ((hp'_supp v).mpr (Or.inr hvi))⟩
        · obtain ⟨m, hm⟩ := hcov₁ v (Set.mem_biUnion hiK hvi)
          by_cases hm0 : m = i₀
          · rw [hm0] at hm
            exact ⟨i₀, (hsupp_i₀ i₀ rfl v).mpr ((hp'_supp v).mpr (Or.inl hm))⟩
          · exact ⟨m, (hsupp_ne m hm0 v).mpr hm⟩

/-- Layer-extension theorem for bipartite welds: if `G` is a bipartite weld of equitable
Hamiltonian-laceable layers `G.induce (L i)` (with finitely many layers) and a subweld
`G.induce (⋃ i ∈ J, L i)` admits a $k$-PDPC (`1 ≤ k`) with endpoints `s` and `t`, then `G` itself
admits a $k$-PDPC with endpoints `(s ·).1` and `(t ·).1`. -/
theorem IsWeld.hasPairedPathCover_of_induce_biUnion [Finite ι] (hw : IsWeld G L)
    (hbip : G.IsBipartite)
    (hlace : ∀ i : ι, (G.induce (L i)).IsHamiltonianLaceable)
    (heq : ∀ i : ι, ∃ A B, (G.induce (L i)).IsEquitableBipartition A B)
    (J : Set ι) {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ↥(⋃ i ∈ J, L i)}
    (hcov : (G.induce (⋃ i ∈ J, L i)).HasPairedPathCover s t) :
    G.HasPairedPathCover (fun m ↦ (s m).1) (fun m ↦ (t m).1) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨V₁, V₂, hBip⟩ := hbip.exists_isFullBipartition
  obtain ⟨hs, ht, hst, P, hP, hdisj, hP_sub, hP_cov⟩ := hasPairedPathCover_map_induce hcov
  obtain ⟨P', hP', hdisj', _, hP'_cov⟩ := extend_walks_across_finset hw hBip hlace heq hk hst
    J Finset.univ P hP hdisj hP_sub hP_cov
  rw [hasPairedPathCover_def]
  refine ⟨hs, ht, hst, P', hP', hdisj', fun v ↦ ?_⟩
  have hv : v ∈ ⋃ i ∈ J ∪ ((Finset.univ : Finset ι) : Set ι), L i := by
    have hv_all : v ∈ ⋃ i, L i := by rw [hw.iUnion_eq]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv_all
    exact Set.mem_biUnion (Or.inr (Finset.mem_univ i)) hi
  exact hP'_cov v hv

/-- Corollary of `IsWeld.hasPairedPathCover_of_induce_biUnion` when every weld layer is equitable
side-prescribed `1`-to-`1` paired path coverable. -/
theorem IsWeld.hasPairedPathCover_of_induce_biUnion_of_isBipartitePairedPathCoverable
    [Finite ι] (hw : IsWeld G L) (hbip : G.IsBipartite)
    (hbp : ∀ i : ι, (G.induce (L i)).IsBipartitePairedPathCoverable 1)
    (J : Set ι) {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ↥(⋃ i ∈ J, L i)}
    (hcov : (G.induce (⋃ i ∈ J, L i)).HasPairedPathCover s t) :
    G.HasPairedPathCover (fun m ↦ (s m).1) (fun m ↦ (t m).1) := by
  have heq : ∀ i : ι, ∃ A B, (G.induce (L i)).IsEquitableBipartition A B := fun i ↦ by
    obtain ⟨A, B, hEq, _⟩ := (isBipartitePairedPathCoverable_def 1).mp (hbp i)
    exact ⟨A, B, hEq⟩
  have hlace : ∀ i : ι, (G.induce (L i)).IsHamiltonianLaceable := fun i ↦ by
    obtain ⟨A, B, hEq, hCov⟩ := (isBipartitePairedPathCoverable_def 1).mp (hbp i)
    rw [isHamiltonianLaceable_def, isBalancedPairedPathCoverable_def]
    exact ⟨A, B, (isBipartitePairedPathCoverableWith_one_iff_isBalancedPairedPathCoverableWith
      hEq).mp hCov⟩
  exact hw.hasPairedPathCover_of_induce_biUnion hbip hlace heq J hk hcov

/-- Convenience layer-extension theorem: given pairwise disjoint simple walks in `G` covering the
subweld `⋃ i ∈ (J : Set ι), L i` between injective disjoint `k`-tuples `s, t : Fin k → V`
(`1 ≤ k`), extend them to a $k$-PDPC of `G`. -/
theorem IsWeld.hasPairedPathCover_of_layer_walks [Finite ι] (hw : IsWeld G L)
    (hbip : G.IsBipartite)
    (hlace : ∀ i : ι, (G.induce (L i)).IsHamiltonianLaceable)
    (heq : ∀ i : ι, ∃ A B, (G.induce (L i)).IsEquitableBipartition A B)
    (J : Finset ι) {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → V}
    (hs : s.Injective) (ht : t.Injective) (hst : ∀ i j, s i ≠ t j)
    (P : ∀ m : Fin k, G.Walk (s m) (t m)) (hP : ∀ m, (P m).IsPath)
    (hdisj : Pairwise (fun m n ↦ (P m).support.Disjoint (P n).support))
    (hsub : ∀ m, ∀ v ∈ (P m).support, v ∈ ⋃ i ∈ (J : Set ι), L i)
    (hcov : ∀ v ∈ ⋃ i ∈ (J : Set ι), L i, ∃ m, v ∈ (P m).support) :
    G.HasPairedPathCover s t := by
  have hs_mem : ∀ m, s m ∈ ⋃ i ∈ (J : Set ι), L i := fun m ↦
    hsub m (s m) (Walk.start_mem_support (P m))
  have ht_mem : ∀ m, t m ∈ ⋃ i ∈ (J : Set ι), L i := fun m ↦
    hsub m (t m) (Walk.end_mem_support (P m))
  exact hw.hasPairedPathCover_of_induce_biUnion hbip hlace heq (J : Set ι) hk
    (hasPairedPathCover_of_subweld_walks L J hs ht hst hs_mem ht_mem P hP hdisj hsub hcov)

end LayerExtension

end Papers.arxiv_2402_11381
