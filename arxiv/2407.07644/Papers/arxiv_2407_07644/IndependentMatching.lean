module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Micha Christoph, Charlotte Knierim, Anders Martinsson, and Raphael Steiner, "Improved bounds for
zero-sum cycles in Z_p^d", arXiv:2407.07644, https://arxiv.org/abs/2407.07644v1 (published in
Journal of Combinatorial Theory, Series B, 2025, https://doi.org/10.1016/j.jctb.2025.03.001).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Matroid.Rank
public import Papers.arxiv_2407_07644.Defs

/-!
# Matroidal Haxell Independent-Matching Lemmas

This module proves the matroidal generalization of Haxell's hypergraph matching criterion from
Section 3 of Christoph, Knierim, Martinsson, and Steiner (`arXiv:2407.07644`, Lemmas 3.1, 3.2,
and 3.3), together with concrete intended-domain witnesses on `Fin 4` and `Matroid.unif 2 4`. All
declarations live in `namespace Papers.arxiv_2407_07644`:

1. **Connected deletion step** (`exists_connected_delete_maximal_indepMatching`):
   given a maximal independent matching `M` and a hyperedge `e` whose matroid label lies outside
   `ℳ.closure (γ '' M)`, there exist `0 < k ≤ #M` and a connected `(k + 1)`-edge subhypergraph
   `X ⊆ H.edges` such that `deleteVerts H (coveredVerts H X)` retains a maximal independent
   matching of size `#M - k`.
2. **Matroidal Haxell dichotomy** (`exists_indepMatching_or_delete_spanning`):
   for every multi-hypergraph `H` with nonempty edges of size at most `r` and every matroid `ℳ`
   of rank `d ≥ 1`, either `H` admits an independent matching of size `d`, or deleting at most
   `(2 * r - 1) * (k - 1)` vertices (`1 ≤ k ≤ d`) yields an independent matching of size `d - k`
   spanning all remaining hyperedge labels.
3. **Disjoint basis-inducing matchings** (`exists_delete_pairwiseDisjoint_matchings_basis`):
   applying the dichotomy to the `m`-fold direct sum `Matroid.sum' (fun _ : Fin m ↦ ℳ)` yields
   a deleted vertex set `U` of size at most `(2 * r - 1) * (d * m - 1)` and `m` pairwise
   vertex-disjoint independent matchings in `deleteVerts H U`, each forming a basis of
   `ℳ.closure (γ '' (deleteVerts H U).edges)`.

## Main declarations

- `exists_connected_delete_maximal_indepMatching`
- `exists_indepMatching_or_delete_spanning`
- `exists_delete_pairwiseDisjoint_matchings_basis`
- `exists_maximalIndepMatching_and_not_maximal_fin4`

## Source correspondence

- `arXiv:2407.07644`, Section 3:
  - : `exists_connected_delete_maximal_indepMatching`.
  - : `exists_indepMatching_or_delete_spanning`.
  - : `exists_delete_pairwiseDisjoint_matchings_basis`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2407_07644

open MultiHypergraph

section KeyLemma

variable {V E α : Type*}

private lemma indep_notMem_closure_sdiff_singleton {ℳ : Matroid α} {I : Set α} {x : α}
    (hI : ℳ.Indep I) (hx : x ∈ I) : x ∉ ℳ.closure (I \ {x}) := by
  have hsub : ℳ.Indep (I \ {x}) := hI.subset Set.sdiff_subset
  have hnot : x ∉ I \ {x} := fun h ↦ h.2 rfl
  have hins : ℳ.Indep (insert x (I \ {x})) := by
    rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
  exact ((hsub.insert_indep_iff_of_notMem hnot).mp hins).2

private lemma indep_union_of_closure_eq {ℳ : Matroid α} {I₁ I' K : Set α}
    (hI : ℳ.Indep (I₁ ∪ K)) (hdisj : Disjoint I₁ K) (hI₁fin : I₁.Finite) (hKfin : K.Finite)
    (hI' : ℳ.Indep I') (hI'fin : I'.Finite) (hcl : ℳ.closure I' = ℳ.closure I₁) :
    Disjoint I' K ∧ ℳ.Indep (I' ∪ K) ∧ ℳ.closure (I' ∪ K) = ℳ.closure (I₁ ∪ K) := by
  have hcl_union : ℳ.closure (I' ∪ K) = ℳ.closure (I₁ ∪ K) :=
    ℳ.closure_union_congr_left hcl
  have hdisj' : Disjoint I' K := Set.disjoint_left.mpr fun x hxI' hxK ↦ by
    have hx_cl : x ∈ ℳ.closure I₁ := hcl ▸ ℳ.mem_closure_of_mem hxI' hI'.subset_ground
    have hx_notI₁ : x ∉ I₁ := Set.disjoint_right.mp hdisj hxK
    have hsub : I₁ ⊆ (I₁ ∪ K) \ {x} := fun y hy ↦ ⟨Or.inl hy, fun heq ↦ hx_notI₁ (heq ▸ hy)⟩
    exact indep_notMem_closure_sdiff_singleton hI (Or.inr hxK) (ℳ.closure_subset_closure hsub hx_cl)
  have hsubE : I' ∪ K ⊆ ℳ.E :=
    Set.union_subset hI'.subset_ground (Set.subset_union_right.trans hI.subset_ground)
  have hcardI' : I'.ncard = I₁.ncard := by
    rw [← hI'.rk_eq_ncard, ← (hI.subset Set.subset_union_left).rk_eq_ncard, ← ℳ.rk_closure_eq,
      hcl, ℳ.rk_closure_eq]
  have hrk : ℳ.rk (I' ∪ K) = (I' ∪ K).ncard := by
    rw [← ℳ.rk_closure_eq, hcl_union, ℳ.rk_closure_eq, hI.rk_eq_ncard,
      Set.ncard_union_eq hdisj hI₁fin hKfin, Set.ncard_union_eq hdisj' hI'fin hKfin, hcardI']
  have hind : ℳ.Indep (I' ∪ K) := by
    rw [← ℳ.nullity_eq_zero_iff_indep hsubE (hI'fin.union hKfin), Matroid.nullity_def,
      Set.inter_eq_self_of_subset_left hsubE, hrk, Nat.sub_self]
  exact ⟨hdisj', hind, hcl_union⟩

private lemma exists_exchange_mem_of_mem_closure_sdiff [DecidableEq E] {ℳ : Matroid α}
    {I' : Set α} {K : Finset E} {γ : E → α} {x : α}
    (hI : ℳ.Indep (I' ∪ γ '' (K : Set E))) (hdisj : Disjoint I' (γ '' (K : Set E)))
    (hinj : (K : Set E).InjOn γ) (hx_in : x ∈ ℳ.closure (I' ∪ γ '' (K : Set E)))
    (hx_out : x ∉ ℳ.closure I') :
    ∃ e' ∈ K,
      x ∉ ℳ.closure (I' ∪ γ '' ((K.erase e' : Finset E) : Set E)) ∧
      γ e' ∈ ℳ.closure (insert x (I' ∪ γ '' ((K.erase e' : Finset E) : Set E))) := by
  classical
  let ℱ : Finset (Finset E) := K.powerset.filter fun T ↦ x ∈ ℳ.closure (I' ∪ γ '' (T : Set E))
  have hℱne : ℱ.Nonempty :=
    ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl K), hx_in⟩⟩
  obtain ⟨T, hTℱ, hTmin⟩ := Finset.exists_min_image ℱ Finset.card hℱne
  have hTK : T ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp hTℱ).1
  have hxT : x ∈ ℳ.closure (I' ∪ γ '' (T : Set E)) := (Finset.mem_filter.mp hTℱ).2
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hxT
    exact hx_out hxT
  obtain ⟨e', he'T⟩ := hTne
  have he'K : e' ∈ K := hTK he'T
  have hx_not_erase : x ∉ ℳ.closure (I' ∪ γ '' ((T.erase e' : Finset E) : Set E)) := by
    intro hmem
    have herℱ : T.erase e' ∈ ℱ := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e' T).trans hTK), hmem⟩
    have hle := hTmin (T.erase e') herℱ
    have hlt := Finset.card_erase_lt_of_mem he'T
    omega
  have hT_eq : I' ∪ γ '' (T : Set E) =
      insert (γ e') (I' ∪ γ '' ((T.erase e' : Finset E) : Set E)) := by
    conv_lhs => rw [← Finset.insert_erase he'T]
    rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
  rw [hT_eq] at hxT
  have hex := Matroid.closure_exchange ⟨hxT, hx_not_erase⟩
  have hsub_er : I' ∪ γ '' ((T.erase e' : Finset E) : Set E) ⊆
      I' ∪ γ '' ((K.erase e' : Finset E) : Set E) :=
    Set.union_subset_union_right I'
      (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset_erase e' hTK)))
  have hge'_cl : γ e' ∈ ℳ.closure (insert x (I' ∪ γ '' ((K.erase e' : Finset E) : Set E))) :=
    ℳ.closure_subset_closure (Set.insert_subset_insert hsub_er) hex.1
  refine ⟨e', he'K, ?_, hge'_cl⟩
  intro hx_in_K
  have hins_sub : insert x (I' ∪ γ '' ((K.erase e' : Finset E) : Set E)) ⊆
      ℳ.closure (I' ∪ γ '' ((K.erase e' : Finset E) : Set E)) := by
    refine Set.insert_subset hx_in_K (ℳ.subset_closure _ ?_)
    exact (Set.union_subset_union_right I'
      (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset e' K)))).trans hI.subset_ground
  have hge'_in : γ e' ∈ ℳ.closure (I' ∪ γ '' ((K.erase e' : Finset E) : Set E)) :=
    (ℳ.closure_subset_closure_of_subset_closure hins_sub) hge'_cl
  have hsub_diff : I' ∪ γ '' ((K.erase e' : Finset E) : Set E) ⊆
      (I' ∪ γ '' (K : Set E)) \ {γ e'} := by
    rintro y (hyI' | ⟨g, hg, rfl⟩)
    · refine ⟨Or.inl hyI', fun heq ↦ ?_⟩
      exact Set.disjoint_left.mp hdisj hyI' (heq ▸ ⟨e', he'K, rfl⟩)
    · have hg' := Finset.mem_erase.mp hg
      refine ⟨Or.inr ⟨g, hg'.2, rfl⟩, fun heq ↦ hg'.1 (hinj hg'.2 he'K heq)⟩
  exact indep_notMem_closure_sdiff_singleton hI (Or.inr ⟨e', he'K, rfl⟩)
    (ℳ.closure_subset_closure hsub_diff hge'_in)

private lemma isIndepMatching_insert_of_disjoint [DecidableEq E] {H : MultiHypergraph V E}
    {ℳ : Matroid α} {γ : E → α} {M : Finset E} {e : E}
    (hM : IsIndepMatching H ℳ γ M) (he : e ∈ H.edges) (hγe : γ e ∈ ℳ.E)
    (hdisj : ∀ f ∈ M, Disjoint (H.inc e) (H.inc f))
    (hcl : γ e ∉ ℳ.closure (γ '' (M : Set E))) :
    IsIndepMatching H ℳ γ (insert e M) ∧ e ∉ M := by
  have hγe_notMem : γ e ∉ γ '' (M : Set E) := fun h ↦
    hcl (ℳ.mem_closure_of_mem h hM.2.2.2.subset_ground)
  have he_notM : e ∉ M := fun h ↦ hγe_notMem ⟨e, h, rfl⟩
  refine ⟨⟨Finset.insert_subset he hM.1, ?_, ?_, ?_⟩, he_notM⟩
  · rw [Finset.coe_insert]
    refine hM.2.1.insert fun f hf _ ↦ hdisj f hf
  · rw [Finset.coe_insert]
    exact Set.injOn_insert he_notM |>.mpr ⟨hM.2.2.1, fun h ↦ hγe_notMem h⟩
  · rw [Finset.coe_insert, Set.image_insert_eq]
    exact (hM.2.2.2.insert_indep_iff_of_notMem hγe_notMem).mpr ⟨hγe, hcl⟩

/-- **Connected deletion step for maximal independent matchings.** Given a maximal independent
matching `M` in `(H, ℳ, γ)` and a hyperedge `e ∈ H.edges` whose label lies outside
`ℳ.closure (γ '' M)`, there exist `0 < k ≤ #M` and a subset `X ⊆ H.edges` of size `k + 1` whose
induced edge-subhypergraph is connected and such that `H.deleteVerts (H.coveredVerts X)` admits a
maximal independent matching of size `#M - k`. -/
theorem exists_connected_delete_maximal_indepMatching
    {H : MultiHypergraph V E} {ℳ : Matroid α} {γ : E → α}
    (hγ : ∀ e ∈ H.edges, γ e ∈ ℳ.E)
    {M : Finset E} (hM : IsMaximalIndepMatching H ℳ γ M)
    {e : E} (he : e ∈ H.edges) (he_span : γ e ∉ ℳ.closure (γ '' (M : Set E))) :
    ∃ (k : ℕ) (X : Finset E),
      0 < k ∧ k ≤ #M ∧ X ⊆ H.edges ∧ #X = k + 1 ∧
      (edgeSubhypergraph H X).IsConnected ∧
      ∃ M' : Finset E,
        IsMaximalIndepMatching (deleteVerts H (coveredVerts H X)) ℳ γ M' ∧ #M' = #M - k := by
  classical
  let S : Set α := ℳ.closure (γ '' (M : Set E))
  let hit (N : Finset E) : Finset E := N.filter fun f ↦ ¬ Disjoint (H.inc e) (H.inc f)
  let 𝒞 : Finset (Finset E) := H.edges.powerset.filter fun N ↦
    IsIndepMatching H ℳ γ N ∧ ℳ.closure (γ '' (N : Set E)) = S
  have h𝒞ne : 𝒞.Nonempty :=
    ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1.1, hM.1, rfl⟩⟩
  obtain ⟨M₀, hM₀𝒞, hM₀min⟩ := Finset.exists_min_image 𝒞 (fun N ↦ #(hit N)) h𝒞ne
  have hM₀_ind : IsIndepMatching H ℳ γ M₀ := (Finset.mem_filter.mp hM₀𝒞).2.1
  have hM₀_cl : ℳ.closure (γ '' (M₀ : Set E)) = S := (Finset.mem_filter.mp hM₀𝒞).2.2
  have hM₀_max : IsMaximalIndepMatching H ℳ γ M₀ := hM.of_closure_eq hM₀_ind hM₀_cl
  have hM₀_card : #M₀ = #M := hM₀_ind.card_eq_of_closure_eq hM.1 hM₀_cl
  let K : Finset E := hit M₀
  have hKsub : K ⊆ M₀ := Finset.filter_subset _ M₀
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : ∀ f ∈ M₀, Disjoint (H.inc e) (H.inc f) := fun f hf ↦ by
      by_contra hnd
      exact Finset.notMem_empty f (hemp ▸ Finset.mem_filter.mpr ⟨hf, hnd⟩)
    obtain ⟨hins, he_notM₀⟩ := isIndepMatching_insert_of_disjoint hM₀_ind he (hγ e he) hdisj
      (hM₀_cl.symm ▸ he_span)
    exact hM₀_max.isInclMaxIndepMatching.2 (insert e M₀) hins (Finset.ssubset_insert he_notM₀)
  have he_notM₀ : e ∉ M₀ := fun heM₀ ↦ he_span <| by
    change γ e ∈ S
    rw [← hM₀_cl]
    exact ℳ.mem_closure_of_mem ⟨e, heM₀, rfl⟩ hM₀_ind.2.2.2.subset_ground
  have he_notK : e ∉ K := fun h ↦ he_notM₀ (hKsub h)
  let X : Finset E := insert e K
  have hXsub : X ⊆ H.edges := Finset.insert_subset he (hKsub.trans hM₀_ind.1)
  have hXcard : #X = #K + 1 := Finset.card_insert_of_notMem he_notK
  have he_ne : (H.inc e).Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hKne
    obtain ⟨v, hve, _⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf₀).2
    exact ⟨v, hve⟩
  have hXconn : (edgeSubhypergraph H X).IsConnected := by
    refine isConnected_edgeSubhypergraph_of_all_inter hXsub (Finset.mem_insert_self e K) he_ne ?_
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hfK
    · obtain ⟨v, hv⟩ := he_ne; exact ⟨v, hv, hv⟩
    · exact Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hfK).2
  let Mrem : Finset E := M₀ \ K
  have hMrem_sub : Mrem ⊆ M₀ := Finset.sdiff_subset
  have hMrem_card : #Mrem = #M - #K := by
    rw [Finset.card_sdiff_of_subset hKsub, hM₀_card]
  have hMrem_disj : Disjoint (coveredVerts H Mrem) (coveredVerts H X) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨f, hf, hvf⟩ := mem_coveredVerts_iff.mp hv1
    obtain ⟨g, hg, hvg⟩ := mem_coveredVerts_iff.mp hv2
    have hfM₀ : f ∈ M₀ := (Finset.mem_sdiff.mp hf).1
    have hf_notK : f ∉ K := (Finset.mem_sdiff.mp hf).2
    rcases Finset.mem_insert.mp hg with rfl | hgK
    · exact hf_notK (Finset.mem_filter.mpr ⟨hfM₀, Finset.not_disjoint_iff.mpr ⟨v, hvg, hvf⟩⟩)
    · have hfg : f ≠ g := fun heq ↦ hf_notK (heq ▸ hgK)
      exact Finset.disjoint_left.mp (hM₀_ind.2.1 hfM₀ (hKsub hgK) hfg) hvf hvg
  have hMrem_match : IsIndepMatching (deleteVerts H (coveredVerts H X)) ℳ γ Mrem :=
    isIndepMatching_deleteVerts_iff.mpr ⟨hM₀_ind.subset hMrem_sub, hMrem_disj⟩
  refine ⟨#K, X, Finset.card_pos.mpr hKne, (Finset.card_le_card hKsub).trans_eq hM₀_card, hXsub,
    hXcard, hXconn, Mrem, ⟨hMrem_match, ?_⟩, hMrem_card⟩
  intro M' hM' hM'_cl
  refine ⟨hM', fun Mext hMext hss ↦ ?_⟩
  obtain ⟨eStar, heStar_ext, heStar_notM'⟩ := Finset.exists_of_ssubset hss
  have hins_M' : IsIndepMatching (deleteVerts H (coveredVerts H X)) ℳ γ (insert eStar M') :=
    hMext.subset (Finset.insert_subset heStar_ext hss.subset)
  have hM'_H : IsIndepMatching H ℳ γ M' := hM'.of_deleteVerts
  have hM'_disjX : Disjoint (coveredVerts H M') (coveredVerts H X) :=
    (isIndepMatching_deleteVerts_iff.mp hM').2
  have heStar_H : eStar ∈ H.edges := (mem_deleteVerts_edges_iff.mp (hMext.1 heStar_ext)).1
  have heStar_disjX : Disjoint (H.inc eStar) (coveredVerts H X) :=
    (mem_deleteVerts_edges_iff.mp (hMext.1 heStar_ext)).2
  have hM₀_union : Mrem ∪ K = M₀ := Finset.sdiff_union_of_subset hKsub
  have hγ_union : γ '' (Mrem : Set E) ∪ γ '' (K : Set E) = γ '' (M₀ : Set E) := by
    rw [← Set.image_union, ← Finset.coe_union, hM₀_union]
  have hγ_disj_rem : Disjoint (γ '' (Mrem : Set E)) (γ '' (K : Set E)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨f, hf, rfl⟩ ⟨g, hg, hfg⟩
    have heq : f = g := hM₀_ind.2.2.1 (hMrem_sub hf) (hKsub hg) hfg.symm
    exact (Finset.mem_sdiff.mp hf).2 (heq ▸ hg)
  have ⟨hγ_disj_M'K, hγ_ind_M'K, hγ_cl_M'K⟩ := indep_union_of_closure_eq
    (hγ_union.symm ▸ hM₀_ind.2.2.2) hγ_disj_rem (Finset.finite_toSet _ |>.image γ)
    (Finset.finite_toSet _ |>.image γ) hM'_H.2.2.2 (Finset.finite_toSet _ |>.image γ) hM'_cl
  rw [hγ_union, hM₀_cl] at hγ_cl_M'K
  have hdisj_M'K_inc : ∀ f ∈ M', ∀ g ∈ K, Disjoint (H.inc f) (H.inc g) := fun f hf g hg ↦
    Finset.disjoint_left.mpr fun v hvf hvg ↦
      Finset.disjoint_left.mp hM'_disjX (mem_coveredVerts_iff.mpr ⟨f, hf, hvf⟩)
        (mem_coveredVerts_iff.mpr ⟨g, Finset.mem_insert_of_mem hg, hvg⟩)
  let M'' : Finset E := M' ∪ K
  have hM''_img : γ '' (M'' : Set E) = γ '' (M' : Set E) ∪ γ '' (K : Set E) := by
    rw [Finset.coe_union, Set.image_union]
  have hM''_inj : (M'' : Set E).InjOn γ := by
    intro f hf g hg heq
    rcases Finset.mem_union.mp hf with hf' | hfK <;> rcases Finset.mem_union.mp hg with hg' | hgK
    · exact hM'_H.2.2.1 hf' hg' heq
    · exact False.elim (Set.disjoint_left.mp hγ_disj_M'K ⟨f, hf', rfl⟩ ⟨g, hgK, heq.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hγ_disj_M'K ⟨g, hg', rfl⟩ ⟨f, hfK, heq⟩)
    · exact hM₀_ind.2.2.1 (hKsub hfK) (hKsub hgK) heq
  have hM''_pw : (M'' : Set E).PairwiseDisjoint H.inc := by
    intro f hf g hg hne
    rcases Finset.mem_union.mp hf with hf' | hfK <;> rcases Finset.mem_union.mp hg with hg' | hgK
    · exact hM'_H.2.1 hf' hg' hne
    · exact hdisj_M'K_inc f hf' g hgK
    · exact (hdisj_M'K_inc g hg' f hfK).symm
    · exact hM₀_ind.2.1 (hKsub hfK) (hKsub hgK) hne
  have hM''_ind : IsIndepMatching H ℳ γ M'' :=
    ⟨Finset.union_subset hM'_H.1 (hKsub.trans hM₀_ind.1), hM''_pw, hM''_inj,
      hM''_img.symm ▸ hγ_ind_M'K⟩
  have hM''_cl : ℳ.closure (γ '' (M'' : Set E)) = S := hM''_img.symm ▸ hγ_cl_M'K
  have hM''_incl : IsInclMaxIndepMatching H ℳ γ M'' :=
    hM₀_max.2 M'' hM''_ind (hM''_cl.trans hM₀_cl.symm)
  have heStar_disj_M'' : ∀ f ∈ M'', Disjoint (H.inc eStar) (H.inc f) := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf' | hfK
    · have hne : eStar ≠ f := fun heq ↦ heStar_notM' (heq ▸ hf')
      exact (hins_M'.of_deleteVerts).2.1 (Finset.mem_insert_self eStar M')
        (Finset.mem_insert_of_mem hf') hne
    · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        Finset.disjoint_left.mp heStar_disjX hv1
          (mem_coveredVerts_iff.mpr ⟨f, Finset.mem_insert_of_mem hfK, hv2⟩)
  have heStar_inS : γ eStar ∈ S := by
    by_contra hnotS
    obtain ⟨hins'', heStar_notM''⟩ := isIndepMatching_insert_of_disjoint hM''_ind heStar_H
      (hγ eStar heStar_H) heStar_disj_M'' (hM''_cl.symm ▸ hnotS)
    exact hM''_incl.2 (insert eStar M'') hins'' (Finset.ssubset_insert heStar_notM'')
  have heStar_not_clM' : γ eStar ∉ ℳ.closure (γ '' (M' : Set E)) := by
    have hins_H := hins_M'.of_deleteVerts
    have hγeStar_notMem : γ eStar ∉ γ '' (M' : Set E) := by
      rintro ⟨f, hf, hfeq⟩
      exact heStar_notM' (hins_H.2.2.1 (Finset.mem_insert_of_mem hf)
        (Finset.mem_insert_self eStar M') hfeq ▸ hf)
    have hins_ind : ℳ.Indep (insert (γ eStar) (γ '' (M' : Set E))) := by
      simpa [Finset.coe_insert, Set.image_insert_eq] using hins_H.2.2.2
    exact ((hM'_H.2.2.2.insert_indep_iff_of_notMem hγeStar_notMem).mp hins_ind).2
  obtain ⟨e', he'K, heStar_not_er, hge'_in_er⟩ := exists_exchange_mem_of_mem_closure_sdiff
    hγ_ind_M'K hγ_disj_M'K (hM₀_ind.2.2.1.mono (Finset.coe_subset.mpr hKsub))
    (hγ_cl_M'K.symm ▸ heStar_inS) heStar_not_clM'
  have hdisj_M'K_set : Disjoint M' K := by
    rw [Finset.disjoint_left]
    intro f hfM' hfK
    exact Set.disjoint_left.mp hγ_disj_M'K ⟨f, hfM', rfl⟩ ⟨f, hfK, rfl⟩
  let MBase : Finset E := M' ∪ K.erase e'
  have hMBase_sub : MBase ⊆ M'' := Finset.union_subset_union_right (Finset.erase_subset e' K)
  have hMBase_ind : IsIndepMatching H ℳ γ MBase := hM''_ind.subset hMBase_sub
  have hMBase_img :
      γ '' (MBase : Set E) = γ '' (M' : Set E) ∪ γ '' ((K.erase e' : Finset E) : Set E) := by
    rw [Finset.coe_union, Set.image_union]
  obtain ⟨hMStar_ind, _⟩ := isIndepMatching_insert_of_disjoint hMBase_ind heStar_H
    (hγ eStar heStar_H) (fun f hf ↦ heStar_disj_M'' f (hMBase_sub hf))
    (hMBase_img.symm ▸ heStar_not_er)
  let MStar : Finset E := insert eStar MBase
  have hMStar_img : γ '' (MStar : Set E) =
      insert (γ eStar) (γ '' (M' : Set E) ∪ γ '' ((K.erase e' : Finset E) : Set E)) := by
    rw [Finset.coe_insert, Set.image_insert_eq, hMBase_img]
  have hMStar_cl : ℳ.closure (γ '' (MStar : Set E)) = S := by
    apply Set.Subset.antisymm
    · refine ℳ.closure_subset_closure_of_subset_closure ?_
      rw [hMStar_img]
      refine Set.insert_subset heStar_inS ?_
      have hsub : γ '' (M' : Set E) ∪ γ '' ((K.erase e' : Finset E) : Set E) ⊆
          γ '' (M' : Set E) ∪ γ '' (K : Set E) :=
        Set.union_subset_union_right _
          (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset e' K)))
      exact hsub.trans (by
        change γ '' (M' : Set E) ∪ γ '' (K : Set E) ⊆ S
        rw [← hγ_cl_M'K]
        exact ℳ.subset_closure _ hγ_ind_M'K.subset_ground)
    · rw [← hγ_cl_M'K]
      refine ℳ.closure_subset_closure_of_subset_closure ?_
      have hfull : γ '' (M' : Set E) ∪ γ '' (K : Set E) =
          insert (γ e') (γ '' (M' : Set E) ∪ γ '' ((K.erase e' : Finset E) : Set E)) := by
        conv_lhs => rw [← Finset.insert_erase he'K]
        rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
      rw [hfull, hMStar_img]
      refine Set.insert_subset hge'_in_er ?_
      exact (Set.subset_insert _ _).trans
        (ℳ.subset_closure _ (hMStar_img ▸ hMStar_ind.2.2.2.subset_ground))
  have hMStar_mem𝒞 : MStar ∈ 𝒞 :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMStar_ind.1, hMStar_ind, hMStar_cl⟩
  have hhit_sub : hit MStar ⊆ K.erase e' := by
    intro f hf
    have hf' := Finset.mem_filter.mp hf
    rcases Finset.mem_insert.mp hf'.1 with rfl | hfBase
    · exact False.elim (hf'.2 (Finset.disjoint_left.mpr fun v hve hveStar ↦
        Finset.disjoint_left.mp heStar_disjX hveStar
          (mem_coveredVerts_iff.mpr ⟨e, Finset.mem_insert_self e K, hve⟩)))
    · rcases Finset.mem_union.mp hfBase with hfM' | hfKer
      · exact False.elim (hf'.2 (Finset.disjoint_left.mpr fun v hve hvf ↦
          Finset.disjoint_left.mp hM'_disjX (mem_coveredVerts_iff.mpr ⟨f, hfM', hvf⟩)
            (mem_coveredVerts_iff.mpr ⟨e, Finset.mem_insert_self e K, hve⟩)))
      · exact hfKer
  have hle_min : #K ≤ #(hit MStar) := hM₀min MStar hMStar_mem𝒞
  have hlt_hit : #(hit MStar) < #K :=
    (Finset.card_le_card hhit_sub).trans_lt (Finset.card_erase_lt_of_mem he'K)
  omega

end KeyLemma

section MatroidTransversal

variable {V E α : Type*}

private lemma rankFinite_of_rank_pos {ℳ : Matroid α} {d : ℕ} (hd : 1 ≤ d) (hrank : ℳ.rank = d) :
    ℳ.RankFinite := by
  refine ℳ.eRank_ne_top_iff.mp fun htop ↦ ?_
  rw [Matroid.rank_def, htop] at hrank
  simp at hrank
  omega

private lemma exists_delete_spanning_of_isMaximalIndepMatching {r : ℕ} {ℳ : Matroid α} {γ : E → α} :
    ∀ ℓ : ℕ, ∀ (H : MultiHypergraph V E), HasNonemptyEdges H → MaxEdgeSize H r →
      (∀ e ∈ H.edges, γ e ∈ ℳ.E) →
      (∃ M : Finset E, IsMaximalIndepMatching H ℳ γ M ∧ #M = ℓ) →
      ∃ (a : ℕ) (U : Finset V) (M' : Finset E),
        a ≤ ℓ ∧ U ⊆ H.verts ∧ #U ≤ (2 * r - 1) * a ∧
        IsIndepMatching (deleteVerts H U) ℳ γ M' ∧ #M' = ℓ - a ∧
        ℳ.closure (γ '' (M' : Set E)) = ℳ.closure (γ '' ((deleteVerts H U).edges : Set E)) := by
  classical
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    rintro H hH_ne hH_r hγ ⟨M, hM, hMcard⟩
    by_cases hspan : ∀ e ∈ H.edges, γ e ∈ ℳ.closure (γ '' (M : Set E))
    · refine ⟨0, ∅, M, Nat.zero_le ℓ, Finset.empty_subset _, by simp,
        by simpa using hM.1, by simp [hMcard], ?_⟩
      rw [deleteVerts_empty]
      apply Set.Subset.antisymm
      · exact ℳ.closure_subset_closure (Set.image_mono (Finset.coe_subset.mpr hM.1.1))
      · refine ℳ.closure_subset_closure_of_subset_closure ?_
        rintro _ ⟨e, he, rfl⟩
        exact hspan e he
    · push Not at hspan
      obtain ⟨e, he, he_not⟩ := hspan
      obtain ⟨k, X, hk_pos, hk_le, hXsub, hXcard, hXconn, M₁, hM₁, hM₁card⟩ :=
        exists_connected_delete_maximal_indepMatching hγ hM he he_not
      have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      have hr1 : 1 ≤ r := by
        obtain ⟨e₀, he₀⟩ := hXne
        exact (Finset.card_pos.mpr (hH_ne e₀ (hXsub he₀))).trans_le (hH_r e₀ (hXsub he₀))
      have hVX_card : #(coveredVerts H X) ≤ (r - 1) * k + r := by
        have h := card_coveredVerts_le_of_isConnected hH_ne hH_r hr1 hXsub hXne hXconn
        rwa [hXcard, Nat.add_sub_cancel] at h
      let H₁ : MultiHypergraph V E := deleteVerts H (coveredVerts H X)
      have hH₁_γ : ∀ f ∈ H₁.edges, γ f ∈ ℳ.E := fun f hf ↦
        hγ f (mem_deleteVerts_edges_iff.mp hf).1
      obtain ⟨a', U', M', ha'_le, hU'sub, hU'card, hM'_match, hM'card, hM'cl⟩ :=
        ih (ℓ - k) (by omega) H₁ (hH_ne.deleteVerts _) (hH_r.deleteVerts _) hH₁_γ
          ⟨M₁, hM₁, by omega⟩
      have hU_sub : coveredVerts H X ∪ U' ⊆ H.verts :=
        Finset.union_subset (coveredVerts_subset_verts H X)
          (hU'sub.trans (isSubhypergraph_deleteVerts H _).1)
      have hdel_eq : deleteVerts H₁ U' = deleteVerts H (coveredVerts H X ∪ U') :=
        deleteVerts_deleteVerts H (coveredVerts H X) U'
      have hU_card : #(coveredVerts H X ∪ U') ≤ (2 * r - 1) * (k + a') := by
        have h1 : #(coveredVerts H X ∪ U') ≤ #(coveredVerts H X) + #U' :=
          Finset.card_union_le _ _
        have hstep : (r - 1) * k + r ≤ (2 * r - 1) * k := by
          have h1 : (r - 1) * k + r + r * (k - 1) = (2 * r - 1) * k := calc
            (r - 1) * k + r + r * (k - 1) = (r - 1) * k + r * (k - 1 + 1) := by ring
            _ = (r - 1) * k + r * k := by rw [Nat.sub_add_cancel hk_pos]
            _ = (r - 1 + r) * k := by ring
            _ = (2 * r - 1) * k := by congr 1; omega
          omega
        calc #(coveredVerts H X ∪ U')
            ≤ #(coveredVerts H X) + #U' := h1
          _ ≤ ((r - 1) * k + r) + (2 * r - 1) * a' := Nat.add_le_add hVX_card hU'card
          _ ≤ (2 * r - 1) * k + (2 * r - 1) * a' := Nat.add_le_add_right hstep _
          _ = (2 * r - 1) * (k + a') := (Nat.mul_add _ _ _).symm
      rw [hdel_eq] at hM'_match hM'cl
      exact ⟨k + a', coveredVerts H X ∪ U', M', by omega, hU_sub, hU_card, hM'_match,
        by omega, hM'cl⟩

/-- **Matroidal Haxell matching dichotomy.** For any multi-hypergraph `H` with nonempty edges of
size at most `r`, any matroid `ℳ` of rank `d ≥ 1`, and any edge labeling `γ : E → α` into `ℳ.E`,
either `H` contains an independent matching of size `d`, or there exist `1 ≤ k ≤ d`, a subset
`U ⊆ H.verts` of cardinality at most `(2 * r - 1) * (k - 1)`, and an independent matching `M` in
`H.deleteVerts U` of size `d - k` spanning all remaining hyperedge labels. -/
theorem exists_indepMatching_or_delete_spanning
    {H : MultiHypergraph V E} {r : ℕ} (hH_ne : HasNonemptyEdges H) (hH_r : MaxEdgeSize H r)
    {ℳ : Matroid α} {d : ℕ} (hd : 1 ≤ d) (hrank : ℳ.rank = d)
    {γ : E → α} (hγ : ∀ e ∈ H.edges, γ e ∈ ℳ.E) :
    (∃ M : Finset E, IsIndepMatching H ℳ γ M ∧ #M = d) ∨
      (∃ (k : ℕ) (U : Finset V) (M : Finset E),
        1 ≤ k ∧ k ≤ d ∧ U ⊆ H.verts ∧ #U ≤ (2 * r - 1) * (k - 1) ∧
        IsIndepMatching (deleteVerts H U) ℳ γ M ∧ #M = d - k ∧
        ℳ.closure (γ '' (M : Set E)) = ℳ.closure (γ '' ((deleteVerts H U).edges : Set E))) := by
  have hrf : ℳ.RankFinite := rankFinite_of_rank_pos hd hrank
  obtain ⟨M₀, hM₀⟩ := exists_isMaximalIndepMatching H ℳ γ
  have hM₀_le : #M₀ ≤ d := by
    rw [← hM₀.1.ncard_image_eq, ← hM₀.1.2.2.2.rk_eq_ncard, ← hrank]
    exact ℳ.rk_le_rank _
  by_cases hfull : #M₀ = d
  · exact Or.inl ⟨M₀, hM₀.1, hfull⟩
  · have hlt : #M₀ < d := Nat.lt_of_le_of_ne hM₀_le hfull
    obtain ⟨a, U, M', ha_le, hUsub, hUcard, hM'_match, hM'card, hM'cl⟩ :=
      exists_delete_spanning_of_isMaximalIndepMatching #M₀ H hH_ne hH_r hγ ⟨M₀, hM₀, rfl⟩
    refine Or.inr ⟨d - #M₀ + a, U, M', by omega, by omega, hUsub, ?_, hM'_match, by omega, hM'cl⟩
    exact hUcard.trans (Nat.mul_le_mul_left (2 * r - 1) (by omega))

end MatroidTransversal

section DisjointBases

variable {V E α : Type*}

private lemma sum'_const_rank {ℳ : Matroid α} {d m : ℕ} (hrank : ℳ.rank = d) :
    (Matroid.sum' (fun _ : Fin m ↦ ℳ)).rank = d * m := by
  obtain ⟨B, hB⟩ := ℳ.exists_isBase
  have hB' : (Matroid.sum' (fun _ : Fin m ↦ ℳ)).IsBase ((Set.univ : Set (Fin m)) ×ˢ B) := by
    rw [Matroid.sum'_isBase_iff]
    intro i
    have hpre : Prod.mk i ⁻¹' ((Set.univ : Set (Fin m)) ×ˢ B) = B := by ext x; simp
    rwa [hpre]
  rw [← hB'.ncard_eq_rank, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin, hB.ncard_eq_rank, hrank, mul_comm]

private lemma preimage_sum'_closure {ℳ : Matroid α} {m : ℕ} (Y : Set (Fin m × α)) (i : Fin m) :
    Prod.mk i ⁻¹' ((Matroid.sum' (fun _ : Fin m ↦ ℳ)).closure Y) =
      ℳ.closure (Prod.mk i ⁻¹' Y) := by
  let ℳ' := Matroid.sum' (fun _ : Fin m ↦ ℳ)
  obtain ⟨I, hI⟩ := ℳ'.exists_isBasis (Y ∩ ℳ'.E)
  have hclY : ℳ'.closure Y = ℳ'.closure I := by
    rw [← ℳ'.closure_inter_ground Y, hI.closure_eq_closure]
  have hI_i : ℳ.IsBasis (Prod.mk i ⁻¹' I) (Prod.mk i ⁻¹' Y ∩ ℳ.E) := by
    have hbi := (Matroid.sum'_isBasis_iff.mp hI) i
    have hE : Prod.mk i ⁻¹' (Y ∩ ℳ'.E) = Prod.mk i ⁻¹' Y ∩ ℳ.E := by
      ext x; simp [ℳ', Matroid.sum'_ground_eq]
    rwa [hE] at hbi
  have hclY_i : ℳ.closure (Prod.mk i ⁻¹' Y) = ℳ.closure (Prod.mk i ⁻¹' I) := by
    rw [← ℳ.closure_inter_ground (Prod.mk i ⁻¹' Y), hI_i.closure_eq_closure]
  rw [hclY, hclY_i]
  ext x
  simp only [Set.mem_preimage]
  rw [hI.indep.mem_closure_iff', hI_i.indep.mem_closure_iff']
  have hxE : (i, x) ∈ ℳ'.E ↔ x ∈ ℳ.E := by simp [ℳ', Matroid.sum'_ground_eq]
  have hind_iff : ℳ'.Indep (insert (i, x) I) ↔ ℳ.Indep (insert x (Prod.mk i ⁻¹' I)) := by
    rw [Matroid.sum'_indep_iff]
    constructor
    · intro h
      have hi := h i
      have hpre : Prod.mk i ⁻¹' insert (i, x) I = insert x (Prod.mk i ⁻¹' I) := by
        ext y; simp
      rwa [hpre] at hi
    · intro h j
      by_cases hji : j = i
      · subst hji
        have hpre : Prod.mk j ⁻¹' insert (j, x) I = insert x (Prod.mk j ⁻¹' I) := by
          ext y; simp
        rwa [hpre]
      · have hpre : Prod.mk j ⁻¹' insert (i, x) I = Prod.mk j ⁻¹' I := by
          ext y; simp [hji]
        rw [hpre]
        exact Matroid.sum'_indep_iff.mp hI.indep j
  rw [hind_iff, hxE]
  rfl

/-- **Pairwise vertex-disjoint basis-inducing matchings.** For any multi-hypergraph `H` with
nonempty edges of size at most `r`, any matroid `ℳ` of rank `d ≥ 1`, any edge labeling
`γ : E → α` into `ℳ.E`, and any `m ≥ 1`, there exist a vertex subset `U ⊆ H.verts` of size at
most `(2 * r - 1) * (d * m - 1)` and `m` pairwise vertex-disjoint independent matchings
`M : Fin m → Finset E` in `H.deleteVerts U` such that each `γ '' M i` is a basis of
`ℳ.closure (γ '' (H.deleteVerts U).edges)`. -/
theorem exists_delete_pairwiseDisjoint_matchings_basis
    {H : MultiHypergraph V E} {r : ℕ} (hH_ne : HasNonemptyEdges H) (hH_r : MaxEdgeSize H r)
    {ℳ : Matroid α} {d : ℕ} (hd : 1 ≤ d) (hrank : ℳ.rank = d)
    {γ : E → α} (hγ : ∀ e ∈ H.edges, γ e ∈ ℳ.E)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (U : Finset V) (M : Fin m → Finset E),
      U ⊆ H.verts ∧ #U ≤ (2 * r - 1) * (d * m - 1) ∧
      (∀ i : Fin m, IsIndepMatching (deleteVerts H U) ℳ γ (M i)) ∧
      Pairwise (fun i j ↦ Disjoint (coveredVerts H (M i)) (coveredVerts H (M j))) ∧
      (∀ i : Fin m, ℳ.IsBasis (γ '' (M i : Set E))
        (ℳ.closure (γ '' ((deleteVerts H U).edges : Set E)))) := by
  classical
  let H' : MultiHypergraph V (Fin m × E) :=
    { verts := H.verts
      edges := Finset.univ ×ˢ H.edges
      inc := fun p ↦ H.inc p.2
      inc_subset_verts := fun p hp ↦ H.inc_subset_verts (Finset.mem_product.mp hp).2
      inc_eq_empty_of_notMem := fun p hp ↦ H.inc_eq_empty_of_notMem fun h ↦
        hp (Finset.mem_product.mpr ⟨Finset.mem_univ p.1, h⟩) }
  have hH'_ne : HasNonemptyEdges H' := fun p hp ↦ hH_ne p.2 (Finset.mem_product.mp hp).2
  have hH'_r : MaxEdgeSize H' r := fun p hp ↦ hH_r p.2 (Finset.mem_product.mp hp).2
  let ℳ' : Matroid (Fin m × α) := Matroid.sum' (fun _ : Fin m ↦ ℳ)
  let γ' : Fin m × E → Fin m × α := fun p ↦ (p.1, γ p.2)
  have hγ' : ∀ p ∈ H'.edges, γ' p ∈ ℳ'.E := fun p hp ↦ by
    rw [Matroid.sum'_ground_eq]
    exact Set.mem_iUnion.mpr ⟨p.1, γ p.2, hγ p.2 (Finset.mem_product.mp hp).2, rfl⟩
  have hdm : 1 ≤ d * m := Nat.mul_pos hd hm
  have hrank' : ℳ'.rank = d * m := sum'_const_rank hrank
  have hrf' : ℳ'.RankFinite := rankFinite_of_rank_pos hdm hrank'
  have hpair : ∃ (U : Finset V) (Mall : Finset (Fin m × E)),
      U ⊆ H.verts ∧ #U ≤ (2 * r - 1) * (d * m - 1) ∧
      IsIndepMatching (deleteVerts H' U) ℳ' γ' Mall ∧
      ℳ'.closure (γ' '' (Mall : Set (Fin m × E))) =
        ℳ'.closure (γ' '' ((deleteVerts H' U).edges : Set (Fin m × E))) := by
    rcases exists_indepMatching_or_delete_spanning hH'_ne hH'_r hdm hrank' hγ' with
      ⟨Mall, hMall, hcard⟩ | ⟨k, U, Mall, hk1, hk_le, hUsub, hUcard, hMall, _, hcl⟩
    · refine ⟨∅, Mall, Finset.empty_subset _, Nat.zero_le _, by simpa using hMall, ?_⟩
      rw [deleteVerts_empty]
      have hspan : ℳ'.Spanning (γ' '' (Mall : Set (Fin m × E))) := by
        rw [← ℳ'.corank_eq_zero_iff_spanning hMall.2.2.2.subset_ground, Matroid.corank_def,
          hMall.2.2.2.rk_eq_ncard, hMall.ncard_image_eq, hcard, hrank', Nat.sub_self]
      have hcl_full : ℳ'.closure (γ' '' (Mall : Set (Fin m × E))) = ℳ'.E := hspan.closure_eq
      apply Set.Subset.antisymm
      · exact ℳ'.closure_subset_closure (Set.image_mono (Finset.coe_subset.mpr hMall.1))
      · rw [hcl_full]; exact ℳ'.closure_subset_ground _
    · exact ⟨U, Mall, hUsub, hUcard.trans (Nat.mul_le_mul_left (2 * r - 1) (by omega)), hMall, hcl⟩
  obtain ⟨U, Mall, hUsub, hUcard, hMall, hMall_cl⟩ := hpair
  let M : Fin m → Finset E := fun i ↦ (Mall.filter fun p ↦ p.1 = i).image Prod.snd
  have hmem_M : ∀ (i : Fin m) (e : E), e ∈ M i ↔ (i, e) ∈ Mall := fun i e ↦ by
    simp only [M, Finset.mem_image, Finset.mem_filter, Prod.exists]
    exact ⟨fun ⟨j, e', ⟨hmem, hji⟩, hee'⟩ ↦ by subst hji; subst hee'; exact hmem,
      fun h ↦ ⟨i, e, ⟨h, rfl⟩, rfl⟩⟩
  have hdel_edge_iff : ∀ (i : Fin m) (e : E),
      (i, e) ∈ (deleteVerts H' U).edges ↔ e ∈ (deleteVerts H U).edges := fun i e ↦ by
    simp only [mem_deleteVerts_edges_iff, H', Finset.mem_product, Finset.mem_univ, true_and]
  have hpre_Mall : ∀ i : Fin m,
      Prod.mk i ⁻¹' (γ' '' (Mall : Set (Fin m × E))) = γ '' (M i : Set E) := fun i ↦ by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe, Prod.exists, γ', Prod.mk.injEq]
    constructor
    · rintro ⟨j, e, hje, rfl, rfl⟩
      exact ⟨e, (hmem_M j e).mpr hje, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨i, e, (hmem_M i e).mp he, rfl, rfl⟩
  have hpre_edges : ∀ i : Fin m,
      Prod.mk i ⁻¹' (γ' '' ((deleteVerts H' U).edges : Set (Fin m × E))) =
        γ '' ((deleteVerts H U).edges : Set E) := fun i ↦ by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe, Prod.exists, γ', Prod.mk.injEq]
    constructor
    · rintro ⟨j, e, hje, rfl, rfl⟩
      exact ⟨e, (hdel_edge_iff j e).mp hje, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨i, e, (hdel_edge_iff i e).mpr he, rfl, rfl⟩
  have hMi_match : ∀ i : Fin m, IsIndepMatching (deleteVerts H U) ℳ γ (M i) := fun i ↦ by
    have hsub : M i ⊆ (deleteVerts H U).edges := fun e he ↦
      (hdel_edge_iff i e).mp (hMall.1 ((hmem_M i e).mp he))
    refine ⟨hsub, ?_, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne
      have h1 := (hmem_M i e₁).mp he₁
      have h2 := (hmem_M i e₂).mp he₂
      have hpne : (i, e₁) ≠ (i, e₂) := fun h ↦ hne (Prod.mk.injEq .. |>.mp h).2
      have hd := hMall.2.1 h1 h2 hpne
      simpa [Function.onFun, deleteVerts_inc_of_mem (hMall.1 h1),
        deleteVerts_inc_of_mem (hMall.1 h2), deleteVerts_inc_of_mem (hsub he₁),
        deleteVerts_inc_of_mem (hsub he₂), H'] using hd
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := (hmem_M i e₁).mp he₁
      have h2 := (hmem_M i e₂).mp he₂
      have hγeq : γ' (i, e₁) = γ' (i, e₂) := Prod.ext rfl heq
      exact (Prod.mk.injEq .. |>.mp (hMall.2.2.1 h1 h2 hγeq)).2
    · rw [← hpre_Mall i]
      exact Matroid.sum'_indep_iff.mp hMall.2.2.2 i
  have hdisj_pw : Pairwise (fun i j ↦ Disjoint (coveredVerts H (M i)) (coveredVerts H (M j))) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨e₁, he₁, hve₁⟩ := mem_coveredVerts_iff.mp hvi
    obtain ⟨e₂, he₂, hve₂⟩ := mem_coveredVerts_iff.mp hvj
    have h1 := (hmem_M i e₁).mp he₁
    have h2 := (hmem_M j e₂).mp he₂
    have hpne : (i, e₁) ≠ (j, e₂) := fun h ↦ hij (Prod.mk.injEq .. |>.mp h).1
    have hd := hMall.2.1 h1 h2 hpne
    rw [Function.onFun, deleteVerts_inc_of_mem (hMall.1 h1),
      deleteVerts_inc_of_mem (hMall.1 h2)] at hd
    exact Finset.disjoint_left.mp hd hve₁ hve₂
  have hbasis : ∀ i : Fin m, ℳ.IsBasis (γ '' (M i : Set E))
      (ℳ.closure (γ '' ((deleteVerts H U).edges : Set E))) := fun i ↦ by
    have hcl_i : ℳ.closure (γ '' (M i : Set E)) =
        ℳ.closure (γ '' ((deleteVerts H U).edges : Set E)) := by
      rw [← hpre_Mall i, ← hpre_edges i, ← preimage_sum'_closure, ← preimage_sum'_closure, hMall_cl]
    rw [← hcl_i]
    exact (hMi_match i).2.2.2.isBasis_closure
  exact ⟨U, M, hUsub, hUcard, hMi_match, hdisj_pw, hbasis⟩

end DisjointBases

section Witnesses

private def cycleFourHypergraph : MultiHypergraph (Fin 4) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1}
    | 1 => {2, 3}
    | 2 => {0, 2}
    | 3 => {1, 3}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Concrete intended-domain witness on `Fin 4` with the rank-`2` uniform matroid
`Matroid.unif 2 4`: exhibits a `2`-uniform multi-hypergraph `H` admitting both a maximal
independent matching of size `2` and a non-maximal independent matching of size `1`, and verifies
joint satisfiability of the hypotheses and conclusion of
`exists_delete_pairwiseDisjoint_matchings_basis` for `m = 2`. -/
theorem exists_maximalIndepMatching_and_not_maximal_fin4 :
    ∃ (H : MultiHypergraph (Fin 4) (Fin 4)) (M₁ M₂ : Finset (Fin 4)),
      HasNonemptyEdges H ∧ MaxEdgeSize H 2 ∧ (Matroid.unif 2 4).rank = 2 ∧
      IsMaximalIndepMatching H (Matroid.unif 2 4) id M₁ ∧ #M₁ = 2 ∧
      IsIndepMatching H (Matroid.unif 2 4) id M₂ ∧
      ¬ IsMaximalIndepMatching H (Matroid.unif 2 4) id M₂ ∧
      ∃ (U : Finset (Fin 4)) (M : Fin 2 → Finset (Fin 4)),
        U ⊆ H.verts ∧ #U ≤ (2 * 2 - 1) * (2 * 2 - 1) ∧
        (∀ i : Fin 2, IsIndepMatching (deleteVerts H U) (Matroid.unif 2 4) id (M i)) ∧
        Pairwise (fun i j ↦ Disjoint (coveredVerts H (M i)) (coveredVerts H (M j))) ∧
        (∀ i : Fin 2, (Matroid.unif 2 4).IsBasis (id '' (M i : Set (Fin 4)))
          ((Matroid.unif 2 4).closure (id '' ((deleteVerts H U).edges : Set (Fin 4))))) := by
  let H := cycleFourHypergraph
  have hne : HasNonemptyEdges H := fun e _ ↦ by
    fin_cases e <;> simp [H, cycleFourHypergraph]
  have hr : MaxEdgeSize H 2 := fun e _ ↦ by
    fin_cases e <;> decide
  have hrank : (Matroid.unif 2 4).rank = 2 := by simp
  have hγ : ∀ e ∈ H.edges, id e ∈ (Matroid.unif 2 4).E := fun _ _ ↦ Set.mem_univ _
  have hM₁_ind : IsIndepMatching H (Matroid.unif 2 4) id ({0, 1} : Finset (Fin 4)) := by
    refine ⟨Finset.subset_univ _, ?_, Set.injOn_id _, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · decide
      · decide
      · exact (hab rfl).elim
    · rw [Matroid.unif_indep_iff, Set.image_id, Set.encard_coe_eq_coe_finsetCard]
      decide
  have hM₁_max : IsMaximalIndepMatching H (Matroid.unif 2 4) id ({0, 1} : Finset (Fin 4)) := by
    refine ⟨hM₁_ind, fun M' hM' hcl ↦ ⟨hM', fun M'' hM'' hss ↦ ?_⟩⟩
    have hM'card : #M' = 2 := hM'.card_eq_of_closure_eq hM₁_ind hcl
    have hM''_le : #M'' ≤ 2 := by
      have h := hM''.2.2.2
      rw [Matroid.unif_indep_iff, Set.image_id, Set.encard_coe_eq_coe_finsetCard] at h
      exact Nat.cast_le.mp h
    have hlt := Finset.card_lt_card hss
    omega
  have hM₂_ind : IsIndepMatching H (Matroid.unif 2 4) id ({0} : Finset (Fin 4)) :=
    hM₁_ind.subset (by decide)
  have hM₂_not_max : ¬ IsMaximalIndepMatching H (Matroid.unif 2 4) id ({0} : Finset (Fin 4)) := by
    intro hmax
    exact hmax.isInclMaxIndepMatching.2 {0, 1} hM₁_ind (by decide)
  obtain ⟨U, M, hUsub, hUcard, hM_match, hdisj, hbasis⟩ :=
    exists_delete_pairwiseDisjoint_matchings_basis hne hr (by decide : 1 ≤ 2) hrank hγ
      (by decide : 1 ≤ 2)
  exact ⟨H, {0, 1}, {0}, hne, hr, hrank, hM₁_max, by decide, hM₂_ind, hM₂_not_max,
    U, M, hUsub, hUcard, hM_match, hdisj, hbasis⟩

end Witnesses

end Papers.arxiv_2407_07644
