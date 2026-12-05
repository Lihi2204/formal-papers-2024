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
public import Papers.arxiv_2402_11381.LayerExtension
public import Papers.arxiv_2402_11381.PathSplicing
public import Papers.arxiv_2402_11381.InductionCase1

/-!
# Case 6 of Proposition 1.6

This module formalizes Case 6 of Proposition 1.6, where two distinct
layers `L j₁` and `L j₂` both have maximum weight `w_{j₁} = w_{j₂} = n`, while neither `S` nor `T`
is contained in `L j₁`.

## Main declarations

* `Papers.arxiv_2402_11381.induction_case6`: Proposition 1.6, Case 6 (`w_{j₁} = w_{j₂} = n` with
  `j₁ ≠ j₂`, `S ⊈ L j₁`, and `T ⊈ L j₁`).

## Source correspondence

* `main.tex` (`\label{prop:inductionDPC}`, Case 6).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section Case6

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- When two distinct layers `j₁ ≠ j₂` both have full weight `n`, every endpoint pair `(s i, t i)`
splits across `L j₁` and `L j₂`. -/
private theorem two_layer_dichotomy (hw : IsWeld G L) {n : ℕ} {s t : Fin n → V}
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (hw₁ : layerWeight L s t j₁ = n) (hw₂ : layerWeight L s t j₂ = n) :
    ∀ i : Fin n, (s i ∈ L j₁ ∧ t i ∈ L j₂) ∨ (s i ∈ L j₂ ∧ t i ∈ L j₁) := by
  classical
  have hall : ∀ j : Fin ℓ, layerWeight L s t j = n → ∀ i : Fin n, s i ∈ L j ∨ t i ∈ L j := by
    intro j hwj i
    have hcard : (Finset.univ.filter fun r : Fin n ↦ s r ∈ L j ∨ t r ∈ L j).card =
        (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin, ← layerWeight_def]
      exact hwj
    have heq : (Finset.univ.filter fun r : Fin n ↦ s r ∈ L j ∨ t r ∈ L j) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    have hi : i ∈ Finset.univ.filter fun r : Fin n ↦ s r ∈ L j ∨ t r ∈ L j := by
      rw [heq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have h1 := hall j₁ hw₁
  have h2 := hall j₂ hw₂
  intro i
  rcases h1 i with hs1 | ht1
  · exact Or.inl ⟨hs1, (h2 i).resolve_left fun hs2 ↦
      Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs1 hs2⟩
  · exact Or.inr ⟨(h2 i).resolve_right fun ht2 ↦
      Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) ht1 ht2, ht1⟩

/-- Choosing two distinct auxiliary layers `j₃, j₄` outside `{j₁, j₂}` when `4 ≤ ℓ`. -/
private theorem exists_two_aux_layers (hℓ : 4 ≤ ℓ) {j₁ j₂ : Fin ℓ} :
    ∃ j₃ j₄ : Fin ℓ, j₃ ≠ j₁ ∧ j₃ ≠ j₂ ∧ j₄ ≠ j₁ ∧ j₄ ≠ j₂ ∧ j₄ ≠ j₃ := by
  classical
  have h1 : ({j₁, j₂} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    have hc : ({j₁, j₂} : Finset (Fin ℓ)).card ≤ 2 :=
      (Finset.card_insert_le j₁ {j₂}).trans (by simp)
    rw [Fintype.card_fin]; omega
  obtain ⟨j₃, hj₃⟩ := exists_not_mem_finset_of_card_lt h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₃
  have h2 : ({j₁, j₂, j₃} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    have hc : ({j₁, j₂, j₃} : Finset (Fin ℓ)).card ≤ 3 :=
      (Finset.card_insert_le j₁ {j₂, j₃}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le j₂ {j₃}).trans (by simp)) 1)
    rw [Fintype.card_fin]; omega
  obtain ⟨j₄, hj₄⟩ := exists_not_mem_finset_of_card_lt h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₄
  exact ⟨j₃, j₄, hj₃.1, hj₃.2, hj₄.1, hj₄.2.1, hj₄.2.2⟩

/-- Extracting a `2`-PDPC on layer `L j` as two explicit disjoint simple paths covering `L j`. -/
private theorem pair_pdpc_walks {V₁ V₂ : Set V} {j : Fin ℓ}
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    {a₀ a₁ b₀ b₁ : V} (ha_ne : a₀ ≠ a₁) (hb_ne : b₀ ≠ b₁)
    (ha₀ : a₀ ∈ L j) (ha₁ : a₁ ∈ L j) (hb₀ : b₀ ∈ L j) (hb₁ : b₁ ∈ L j)
    (ha₀_V₁ : a₀ ∈ V₁) (ha₁_V₁ : a₁ ∈ V₁) (hb₀_V₂ : b₀ ∈ V₂) (hb₁_V₂ : b₁ ∈ V₂) :
    ∃ (P₀ : G.Walk a₀ b₀) (P₁ : G.Walk a₁ b₁),
      P₀.IsPath ∧ P₁.IsPath ∧ P₀.support.Disjoint P₁.support ∧
      (∀ w ∈ P₀.support, w ∈ L j) ∧ (∀ w ∈ P₁.support, w ∈ L j) ∧
      ∀ w ∈ L j, w ∈ P₀.support ∨ w ∈ P₁.support := by
  let a : Fin 2 → V := fun | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁
  let b : Fin 2 → V := fun | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁
  have ha_inj : a.Injective := by
    rintro ⟨_ | _ | _, hx⟩ ⟨_ | _ | _, hy⟩ hEq <;>
      first | rfl | exact absurd hEq ha_ne | exact absurd hEq.symm ha_ne | omega
  have hb_inj : b.Injective := by
    rintro ⟨_ | _ | _, hx⟩ ⟨_ | _ | _, hy⟩ hEq <;>
      first | rfl | exact absurd hEq hb_ne | exact absurd hEq.symm hb_ne | omega
  have ha_mem : ∀ k, a k ∈ L j := by rintro ⟨_ | _ | _, hk⟩ <;> first | assumption | omega
  have hb_mem : ∀ k, b k ∈ L j := by rintro ⟨_ | _ | _, hk⟩ <;> first | assumption | omega
  have ha_V₁ : ∀ k, a k ∈ V₁ := by rintro ⟨_ | _ | _, hk⟩ <;> first | assumption | omega
  have hb_V₂ : ∀ k, b k ∈ V₂ := by rintro ⟨_ | _ | _, hk⟩ <;> first | assumption | omega
  obtain ⟨Q, hQ_path, hQ_disj, hQ_sub, hQ_cov⟩ :=
    layer_pdpc_walks hcov ha_inj hb_inj ha_mem hb_mem ha_V₁ hb_V₂
  refine ⟨Q 0, Q 1, hQ_path 0, hQ_path 1, hQ_disj (by decide), hQ_sub 0, hQ_sub 1, fun w hw ↦ ?_⟩
  obtain ⟨⟨_ | _ | _, hk⟩, hwk⟩ := hQ_cov w hw
  · exact Or.inl hwk
  · exact Or.inr hwk
  · omega

/-- Tight two-layer greedy matching selection: because every cross-layer pair lies between `L j₁`
and `L j₂`, the neighborhood of previously chosen `u`-vertices coincides with the previously chosen
`v`-vertices, keeping the forbidden white set of size at most `2 * m < 2 * m + 1` in each layer. -/
private theorem exists_two_layer_matching (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ} {s t : Fin (m + 1) → V}
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (h_two : ∀ i : Fin (m + 1), (s i ∈ L j₁ ∧ t i ∈ L j₂) ∨ (s i ∈ L j₂ ∧ t i ∈ L j₁))
    (hs_last : s (Fin.last m) ∈ L j₁) (hs_ex₂ : ∃ r : Fin m, s r.castSucc ∈ L j₂)
    (hcard₁ : 2 * m + 1 ≤ (L j₁ ∩ V₂).ncard) (hcard₂ : 2 * m + 1 ≤ (L j₂ ∩ V₂).ncard) :
    ∃ v u : Fin m → V,
      (∀ r, v r ∈ L (hw.layerIndex (s r.castSucc)) ∧ v r ∈ V₂) ∧
      (∀ r, u r ∈ L (hw.layerIndex (t r.castSucc)) ∧ u r ∈ V₁) ∧
      (∀ r, G.Adj (v r) (u r)) ∧
      (∀ r q, v r ≠ t q) ∧ (∀ r q, u r ≠ s q) ∧ v.Injective ∧ u.Injective := by
  classical
  have h_idx : ∀ q : Fin (m + 1),
      (hw.layerIndex (s q) = j₁ ∧ hw.layerIndex (t q) = j₂) ∨
      (hw.layerIndex (s q) = j₂ ∧ hw.layerIndex (t q) = j₁) := fun q ↦ by
    rcases h_two q with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hw.layerIndex_eq_iff.mpr h1, hw.layerIndex_eq_iff.mpr h2⟩
    · exact Or.inr ⟨hw.layerIndex_eq_iff.mpr h1, hw.layerIndex_eq_iff.mpr h2⟩
  let S₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun q ↦ s q ∈ L j₁
  let S₂ : Finset (Fin (m + 1)) := Finset.univ.filter fun q ↦ s q ∈ L j₂
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun q _ h1 h2 ↦
    Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) h1 h2
  have hS_union : S₁ ∪ S₂ = Finset.univ := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
    exact (h_two q).imp And.left And.left
  have hS_sum : S₁.card + S₂.card = m + 1 := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union, Finset.card_univ, Fintype.card_fin]
  have hlast_S₁ : Fin.last m ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_last⟩
  have hS₁_pos : 0 < S₁.card := Finset.card_pos.mpr ⟨Fin.last m, hlast_S₁⟩
  obtain ⟨r₀, hr₀⟩ := hs_ex₂
  have hS₂_pos : 0 < S₂.card :=
    Finset.card_pos.mpr ⟨r₀.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
  have hT₁_eq : (Finset.univ.filter fun q : Fin (m + 1) ↦ t q ∈ L j₁) = S₂ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂]
    rcases h_two q with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun ht1 ↦ absurd ht1 (Set.disjoint_right.mp (hw.pairwise_disjoint hj₁₂) h2),
        fun hs2 ↦ absurd hs2 (Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) h1)⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
  have hT₂_eq : (Finset.univ.filter fun q : Fin (m + 1) ↦ t q ∈ L j₂) = S₁ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁]
    rcases h_two q with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · exact ⟨fun ht2 ↦ absurd ht2 (Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) h2),
        fun hs1 ↦ absurd hs1 (Set.disjoint_right.mp (hw.pairwise_disjoint hj₁₂) h1)⟩
  have hrec : ∀ K : Finset (Fin m),
      ∃ v u : Fin m → V,
        (∀ r ∈ K, v r ∈ L (hw.layerIndex (s r.castSucc)) ∧ v r ∈ V₂) ∧
        (∀ r ∈ K, u r = hw.layerNeighbor (v r) (hw.layerIndex (t r.castSucc))) ∧
        (∀ r ∈ K, ∀ q : Fin (m + 1), v r ≠ t q) ∧
        (∀ r ∈ K, ∀ q : Fin (m + 1), u r ≠ s q) ∧
        Set.InjOn v K := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      exact ⟨fun r ↦ s r.castSucc, fun r ↦ t r.castSucc,
        by simp, by simp, by simp, by simp, by simp⟩
    | @insert i K hiK ih =>
      obtain ⟨v₀, u₀, hv₀, hu₀, hvt₀, hus₀, hvinj₀⟩ := ih
      set j := hw.layerIndex (s i.castSucc)
      set j' := hw.layerIndex (t i.castSucc)
      let Tj := Finset.univ.filter fun q : Fin (m + 1) ↦ t q ∈ L j
      let Sj' := Finset.univ.filter fun q : Fin (m + 1) ↦ s q ∈ L j'
      let F₁ : Finset V := Tj.image t
      let F₂ : Finset V := (K.filter fun r : Fin m ↦ s r.castSucc ∈ L j).image v₀
      let F₃ : Finset V := Sj'.image fun q ↦ hw.layerNeighbor (s q) j
      let F : Finset V := F₁ ∪ (F₂ ∪ F₃)
      have hF_le : F.card ≤ F₁.card + F₂.card + F₃.card :=
        (Finset.card_union_le F₁ (F₂ ∪ F₃)).trans
          (by have := Finset.card_union_le F₂ F₃; omega)
      have hF_lt : (F : Set V).ncard < (L j ∩ V₂).ncard := by
        rw [Set.ncard_coe_finset]
        have hF₂_img : F₂.card ≤ (K.filter fun r : Fin m ↦ s r.castSucc ∈ L j).card :=
          Finset.card_image_le
        have hcast_card : ((K.filter fun r : Fin m ↦ s r.castSucc ∈ L j).image Fin.castSucc).card =
            (K.filter fun r : Fin m ↦ s r.castSucc ∈ L j).card :=
          Finset.card_image_of_injective _ (Fin.castSucc_injective m)
        rcases h_idx i.castSucc with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
        · change j = j₁ at hj1; change j' = j₂ at hj2
          have hc₁ : F₁.card ≤ S₂.card :=
            Finset.card_image_le.trans (by dsimp only [Tj]; rw [hj1, hT₁_eq])
          have hc₃ : F₃.card ≤ S₂.card :=
            Finset.card_image_le.trans (by dsimp only [Sj']; rw [hj2])
          have hsub : (K.filter fun r : Fin m ↦ s r.castSucc ∈ L j).image Fin.castSucc ⊆
              (S₁.erase (Fin.last m)).erase i.castSucc := by
            intro x hx
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_filter] at hr
            exact Finset.mem_erase.mpr ⟨fun hEq ↦ hiK (Fin.castSucc_injective m hEq ▸ hr.1),
              Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1 ▸ hr.2⟩⟩⟩
          have hi_mem : i.castSucc ∈ S₁.erase (Fin.last m) :=
            Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.layerIndex_eq_iff.mp hj1⟩⟩
          have h1 := Finset.card_erase_add_one hi_mem
          have h2 := Finset.card_erase_add_one hlast_S₁
          have h3 := Finset.card_le_card hsub
          have hcj : 2 * m + 1 ≤ (L j ∩ V₂).ncard := hj1.symm ▸ hcard₁
          omega
        · change j = j₂ at hj1; change j' = j₁ at hj2
          have hc₁ : F₁.card ≤ S₁.card :=
            Finset.card_image_le.trans (by dsimp only [Tj]; rw [hj1, hT₂_eq])
          have hc₃ : F₃.card ≤ S₁.card :=
            Finset.card_image_le.trans (by dsimp only [Sj']; rw [hj2])
          have hsub : (K.filter fun r : Fin m ↦ s r.castSucc ∈ L j).image Fin.castSucc ⊆
              S₂.erase i.castSucc := by
            intro x hx
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_filter] at hr
            exact Finset.mem_erase.mpr ⟨fun hEq ↦ hiK (Fin.castSucc_injective m hEq ▸ hr.1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1 ▸ hr.2⟩⟩
          have hi_mem : i.castSucc ∈ S₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.layerIndex_eq_iff.mp hj1⟩
          have h1 := Finset.card_erase_add_one hi_mem
          have h3 := Finset.card_le_card hsub
          have hcj : 2 * m + 1 ≤ (L j ∩ V₂).ncard := hj1.symm ▸ hcard₂
          omega
      obtain ⟨vi, hvi_mem, hvi_notF⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hF_lt
      have hvi_not : vi ∉ F := by simpa using hvi_notF
      let ui : V := hw.layerNeighbor vi j'
      have hvi_not_t : ∀ q : Fin (m + 1), vi ≠ t q := fun q hEq ↦ by
        by_cases htq : t q ∈ L j
        · exact hvi_not (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, htq⟩, hEq.symm⟩))
        · exact htq (hEq ▸ hvi_mem.1)
      have hui_not_s : ∀ q : Fin (m + 1), ui ≠ s q := fun q hEq ↦ by
        by_cases hsq : s q ∈ L j'
        · apply hvi_not
          refine Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hsq⟩, ?_⟩))
          have hback := congrArg (fun x ↦ hw.layerNeighbor x j) hEq
          dsimp only [ui] at hback
          rw [hw.layerNeighbor_layerNeighbor_of_mem j' hvi_mem.1] at hback
          exact hback.symm
        · exact hsq (hEq ▸ hw.layerNeighbor_mem vi j')
      have hvi_not_v₀ : ∀ r ∈ K, vi ≠ v₀ r := fun r hrK hEq ↦ by
        apply hvi_not
        refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrK, ?_⟩, hEq.symm⟩))
        exact hw.layerIndex_eq_iff.mp (hw.mem_inj (hEq ▸ hvi_mem.1) (hv₀ r hrK).1).symm
      refine ⟨Function.update v₀ i vi, Function.update u₀ i ui, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrK
        · simpa using hvi_mem
        · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
          simpa [hne] using hv₀ r hrK
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrK
        · simp [ui, j']
        · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
          simpa [hne] using hu₀ r hrK
      · intro r hr q
        rcases Finset.mem_insert.mp hr with rfl | hrK
        · simpa using hvi_not_t q
        · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
          simpa [hne] using hvt₀ r hrK q
      · intro r hr q
        rcases Finset.mem_insert.mp hr with rfl | hrK
        · simpa using hui_not_s q
        · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
          simpa [hne] using hus₀ r hrK q
      · intro r₁ hr₁ r₂ hr₂ hEq
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr₁) with hr₁_eq | hr₁K <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr₂) with hr₂_eq | hr₂K
        · exact hr₁_eq.trans hr₂_eq.symm
        · have hne : r₂ ≠ i := fun h ↦ hiK (h ▸ hr₂K)
          rw [hr₁_eq] at hEq
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq (hvi_not_v₀ r₂ hr₂K)
        · have hne : r₁ ≠ i := fun h ↦ hiK (h ▸ hr₁K)
          rw [hr₂_eq] at hEq
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq.symm (hvi_not_v₀ r₁ hr₁K)
        · have hne₁ : r₁ ≠ i := fun h ↦ hiK (h ▸ hr₁K)
          have hne₂ : r₂ ≠ i := fun h ↦ hiK (h ▸ hr₂K)
          simp only [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hEq
          exact hvinj₀ hr₁K hr₂K hEq
  obtain ⟨v, u, hv, hu, hvt, hus, hvinj⟩ := hrec Finset.univ
  have hv_all : ∀ r, v r ∈ L (hw.layerIndex (s r.castSucc)) ∧ v r ∈ V₂ := fun r ↦
    hv r (Finset.mem_univ _)
  have hu_eq : ∀ r, u r = hw.layerNeighbor (v r) (hw.layerIndex (t r.castSucc)) := fun r ↦
    hu r (Finset.mem_univ _)
  have hvu_adj : ∀ r, G.Adj (v r) (u r) := fun r ↦ by
    rw [hu_eq r]
    refine hw.adj_layerNeighbor ?_
    rw [hw.layerIndex_eq_iff.mpr (hv_all r).1]
    rcases h_idx r.castSucc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hj₁₂.symm
    · rw [h1, h2]; exact hj₁₂
  have hv_inj : v.Injective := fun r₁ r₂ hEq ↦ hvinj (Finset.mem_univ r₁) (Finset.mem_univ r₂) hEq
  have hu_inj : u.Injective := by
    intro r₁ r₂ hEq
    have hu1 : u r₁ ∈ L (hw.layerIndex (t r₁.castSucc)) := hu_eq r₁ ▸ hw.layerNeighbor_mem _ _
    have hu2 : u r₂ ∈ L (hw.layerIndex (t r₂.castSucc)) := hu_eq r₂ ▸ hw.layerNeighbor_mem _ _
    have hjt : hw.layerIndex (t r₁.castSucc) = hw.layerIndex (t r₂.castSucc) :=
      hw.mem_inj hu1 (hEq ▸ hu2)
    have hjs : hw.layerIndex (s r₁.castSucc) = hw.layerIndex (s r₂.castSucc) := by
      rcases h_idx r₁.castSucc with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;>
        rcases h_idx r₂.castSucc with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
      · exact hs1.trans hs2.symm
      · exact absurd (ht1.symm.trans (hjt.trans ht2)) hj₁₂.symm
      · exact absurd (ht1.symm.trans (hjt.trans ht2)) hj₁₂
      · exact hs1.trans hs2.symm
    have hnbr : hw.layerNeighbor (v r₁) (hw.layerIndex (t r₁.castSucc)) =
        hw.layerNeighbor (v r₂) (hw.layerIndex (t r₁.castSucc)) := by
      rw [← hu_eq r₁, hjt, ← hu_eq r₂, hEq]
    exact hv_inj ((hw.layerNeighbor_eq_layerNeighbor_iff (hv_all r₁).1
      (hjs ▸ (hv_all r₂).1)).mp hnbr)
  exact ⟨v, u, hv_all,
    fun r ↦ ⟨hu_eq r ▸ hw.layerNeighbor_mem _ _, hbip.mem_of_mem_adj' (hv_all r).2 (hvu_adj r)⟩,
    hvu_adj, fun r ↦ hvt r (Finset.mem_univ _), fun r ↦ hus r (Finset.mem_univ _), hv_inj, hu_inj⟩

/-- Extracting an `m`-PDPC of layer `L j` in a two-layer split `{j, j'}` from cross-layer matching
pairs `(v, u)`. -/
private theorem two_layer_pdpc (hw : IsWeld G L) {V₁ V₂ : Set V}
    {m : ℕ} {j j' : Fin ℓ}
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) m)
    {s t : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    (h_two : ∀ i : Fin (m + 1), (s i ∈ L j ∧ t i ∈ L j') ∨ (s i ∈ L j' ∧ t i ∈ L j))
    {v u : Fin m → V}
    (hv_mem : ∀ r, v r ∈ L (hw.layerIndex (s r.castSucc)) ∧ v r ∈ V₂)
    (hu_mem : ∀ r, u r ∈ L (hw.layerIndex (t r.castSucc)) ∧ u r ∈ V₁)
    (hv_t : ∀ r q, v r ≠ t q) (hu_s : ∀ r q, u r ≠ s q)
    (hv_inj : v.Injective) (hu_inj : u.Injective) :
    ∃ (a b : Fin m → V) (P : ∀ r : Fin m, G.Walk (a r) (b r)),
      (∀ r, s r.castSucc ∈ L j → a r = s r.castSucc) ∧
      (∀ r, s r.castSucc ∉ L j → a r = u r) ∧
      (∀ r, t r.castSucc ∈ L j → b r = t r.castSucc) ∧
      (∀ r, t r.castSucc ∉ L j → b r = v r) ∧
      (∀ r, a r ∈ V₁) ∧ (∀ r, b r ∈ V₂) ∧
      (∀ r, (P r).IsPath) ∧
      (Pairwise fun r r' ↦ (P r).support.Disjoint (P r').support) ∧
      (∀ r, ∀ w ∈ (P r).support, w ∈ L j) ∧
      (∀ w ∈ L j, ∃ r, w ∈ (P r).support) := by
  classical
  let a : Fin m → V := fun r ↦ if s r.castSucc ∈ L j then s r.castSucc else u r
  let b : Fin m → V := fun r ↦ if t r.castSucc ∈ L j then t r.castSucc else v r
  have ha_inj : a.Injective := fun r r' hEq ↦ by
    by_cases h1 : s r.castSucc ∈ L j <;> by_cases h2 : s r'.castSucc ∈ L j <;>
      simp only [a, h1, h2, ↓reduceIte] at hEq
    · exact Fin.castSucc_injective m (hs_inj hEq)
    · exact absurd hEq.symm (hu_s r' r.castSucc)
    · exact absurd hEq (hu_s r r'.castSucc)
    · exact hu_inj hEq
  have hb_inj : b.Injective := fun r r' hEq ↦ by
    by_cases h1 : t r.castSucc ∈ L j <;> by_cases h2 : t r'.castSucc ∈ L j <;>
      simp only [b, h1, h2, ↓reduceIte] at hEq
    · exact Fin.castSucc_injective m (ht_inj hEq)
    · exact absurd hEq.symm (hv_t r' r.castSucc)
    · exact absurd hEq (hv_t r r'.castSucc)
    · exact hv_inj hEq
  have ha_mem : ∀ r, a r ∈ L j := fun r ↦ by
    by_cases hsj : s r.castSucc ∈ L j
    · simp [a, hsj]
    · simp only [a, hsj, ↓reduceIte]
      have htj : t r.castSucc ∈ L j := ((h_two r.castSucc).resolve_left (fun h ↦ hsj h.1)).2
      simpa [hw.layerIndex_eq_iff.mpr htj] using (hu_mem r).1
  have hb_mem : ∀ r, b r ∈ L j := fun r ↦ by
    by_cases htj : t r.castSucc ∈ L j
    · simp [b, htj]
    · simp only [b, htj, ↓reduceIte]
      have hsj : s r.castSucc ∈ L j := ((h_two r.castSucc).resolve_right (fun h ↦ htj h.2)).1
      simpa [hw.layerIndex_eq_iff.mpr hsj] using (hv_mem r).1
  have ha_V₁ : ∀ r, a r ∈ V₁ := fun r ↦ by dsimp [a]; split_ifs; exacts [hs_V₁ _, (hu_mem _).2]
  have hb_V₂ : ∀ r, b r ∈ V₂ := fun r ↦ by dsimp [b]; split_ifs; exacts [ht_V₂ _, (hv_mem _).2]
  obtain ⟨P, hP_path, hP_disj, hP_sub, hP_cov⟩ :=
    layer_pdpc_walks hcov ha_inj hb_inj ha_mem hb_mem ha_V₁ hb_V₂
  exact ⟨a, b, P, fun r h ↦ by simp [a, h], fun r h ↦ by simp [a, h],
    fun r h ↦ by simp [b, h], fun r h ↦ by simp [b, h],
    ha_V₁, hb_V₂, hP_path, hP_disj, hP_sub, hP_cov⟩

/-- Replacing one path `Q r₀` in a layer `L j` cover (split into `C₁`, `mid`, `C₂`) by
`glue3 C₁ H C₂` routed through a disjoint layer `L j'` preserves path disjointness and covers
`(L j \ mid) ∪ H.support`. -/
private theorem splice_layer_family (hw : IsWeld G L) {m : ℕ} {j j' : Fin ℓ} (hjj' : j ≠ j')
    {a b : Fin m → V} (Q : ∀ r : Fin m, G.Walk (a r) (b r))
    (hQ_path : ∀ r, (Q r).IsPath)
    (hQ_disj : Pairwise fun r r' ↦ (Q r).support.Disjoint (Q r').support)
    (hQ_sub : ∀ r, ∀ w ∈ (Q r).support, w ∈ L j)
    (hQ_cov : ∀ w ∈ L j, ∃ r, w ∈ (Q r).support)
    (r₀ : Fin m) {x y x' y' : V} {mid : List V}
    (C₁ : G.Walk (a r₀) x) (C₂ : G.Walk y (b r₀)) (H : G.Walk x' y')
    (hx_adj : G.Adj x x') (hy_adj : G.Adj y' y)
    (hC₁_path : C₁.IsPath) (hC₂_path : C₂.IsPath) (hH_path : H.IsPath)
    (hC₁C₂ : C₁.support.Disjoint C₂.support)
    (hC₁_mid : C₁.support.Disjoint mid) (hC₂_mid : C₂.support.Disjoint mid)
    (hH_sub : ∀ w ∈ H.support, w ∈ L j')
    (hQ_r₀_supp : ∀ w, w ∈ (Q r₀).support ↔ w ∈ C₁.support ∨ w ∈ mid ∨ w ∈ C₂.support) :
    ∃ Seg : ∀ r : Fin m, G.Walk (a r) (b r),
      (∀ r, (Seg r).IsPath) ∧
      (Pairwise fun r r' ↦ (Seg r).support.Disjoint (Seg r').support) ∧
      (∀ r w, w ∈ (Seg r).support → w ∈ (Q r).support ∨ (r = r₀ ∧ w ∈ H.support)) ∧
      (∀ r, (Seg r).support.Disjoint mid) ∧
      (∀ w ∈ L j, w ∈ mid ∨ ∃ r, w ∈ (Seg r).support) ∧
      (∀ w ∈ H.support, w ∈ (Seg r₀).support) := by
  classical
  have hC₁_sub : ∀ w ∈ C₁.support, w ∈ L j := fun w hw ↦
    hQ_sub r₀ w ((hQ_r₀_supp w).mpr (Or.inl hw))
  have hC₂_sub : ∀ w ∈ C₂.support, w ∈ L j := fun w hw ↦
    hQ_sub r₀ w ((hQ_r₀_supp w).mpr (Or.inr (Or.inr hw)))
  let Q_new : G.Walk (a r₀) (b r₀) := glue3 C₁ H C₂ hx_adj hy_adj
  have hQ_new_path : Q_new.IsPath :=
    isPath_glue3 hC₁_path hH_path hC₂_path hx_adj hy_adj
      (hw.disjoint_support_of_layers hjj' hC₁_sub hH_sub)
      hC₁C₂ (hw.disjoint_support_of_layers hjj'.symm hH_sub hC₂_sub)
  let Seg : ∀ r : Fin m, G.Walk (a r) (b r) := fun r ↦
    if h : r = r₀ then Q_new.copy (congrArg a h.symm) (congrArg b h.symm) else Q r
  have hSeg_mem : ∀ r w, w ∈ (Seg r).support → w ∈ (Q r).support ∨ (r = r₀ ∧ w ∈ H.support) := by
    intro r w hwS
    by_cases h : r = r₀
    · simp only [Seg, h, ↓reduceDIte, Walk.support_copy, Q_new, mem_support_glue3] at hwS
      rcases hwS with h1 | hH | h2
      · exact Or.inl (h ▸ (hQ_r₀_supp w).mpr (Or.inl h1))
      · exact Or.inr ⟨h, hH⟩
      · exact Or.inl (h ▸ (hQ_r₀_supp w).mpr (Or.inr (Or.inr h2)))
    · simp only [Seg, h, ↓reduceDIte] at hwS
      exact Or.inl hwS
  refine ⟨Seg, fun r ↦ by by_cases h : r = r₀ <;> simp [Seg, h, hQ_new_path, hQ_path],
    fun r r' hne ↦ List.disjoint_left.mpr fun w hw1 hw2 ↦ ?_, hSeg_mem,
    fun r ↦ List.disjoint_left.mpr fun w hwS hwm ↦ ?_, fun w hwj ↦ ?_,
    fun w hwH ↦ by simp [Seg, Q_new, hwH]⟩
  · rcases hSeg_mem r w hw1 with h1 | ⟨rfl, hH1⟩ <;> rcases hSeg_mem r' w hw2 with h2 | ⟨hr', hH2⟩
    · exact hQ_disj hne h1 h2
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hjj') (hQ_sub r w h1) (hH_sub w hH2)
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hjj'.symm) (hH_sub w hH1) (hQ_sub r' w h2)
    · exact hne hr'.symm
  · by_cases h : r = r₀
    · simp only [Seg, h, ↓reduceDIte, Walk.support_copy, Q_new, mem_support_glue3] at hwS
      rcases hwS with h1 | hH | h2
      · exact List.disjoint_left.mp hC₁_mid h1 hwm
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hjj'.symm) (hH_sub w hH)
          (hQ_sub r₀ w ((hQ_r₀_supp w).mpr (Or.inr (Or.inl hwm))))
      · exact List.disjoint_left.mp hC₂_mid h2 hwm
    · simp only [Seg, h, ↓reduceDIte] at hwS
      exact hQ_disj h hwS ((hQ_r₀_supp w).mpr (Or.inr (Or.inl hwm)))
  · obtain ⟨r, hwr⟩ := hQ_cov w hwj
    by_cases h : r = r₀
    · rcases (hQ_r₀_supp w).mp (h ▸ hwr) with h1 | hm | h2
      · exact Or.inr ⟨r₀, by simp [Seg, Q_new, h1]⟩
      · exact Or.inl hm
      · exact Or.inr ⟨r₀, by simp [Seg, Q_new, h2]⟩
    · exact Or.inr ⟨r, by simp [Seg, h, hwr]⟩

/-- Two-full-layer paired path cover when the `L j₁`-path `Pbar r₁` containing `s (Fin.last m)`
starts at a source vertex `s r₁.castSucc ∈ L j₁`. -/
private theorem induction_case6a (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ} (hm : 2 ≤ m)
    (hcov : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ j₃ j₄ : Fin ℓ}
    (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₁₄ : j₁ ≠ j₄)
    (hj₂₃ : j₂ ≠ j₃) (hj₂₄ : j₂ ≠ j₄) (hj₃₄ : j₃ ≠ j₄)
    (h_two : ∀ i : Fin (m + 1), (s i ∈ L j₁ ∧ t i ∈ L j₂) ∨ (s i ∈ L j₂ ∧ t i ∈ L j₁))
    (hs_last : s (Fin.last m) ∈ L j₁)
    {v u : Fin m → V}
    (hv_mem : ∀ r, v r ∈ L (hw.layerIndex (s r.castSucc)) ∧ v r ∈ V₂)
    (hu_mem : ∀ r, u r ∈ L (hw.layerIndex (t r.castSucc)) ∧ u r ∈ V₁)
    (hvu_adj : ∀ r, G.Adj (v r) (u r))
    (hv_t : ∀ r q, v r ≠ t q) (hu_s : ∀ r q, u r ≠ s q)
    (hv_inj : v.Injective) (hu_inj : u.Injective)
    {a₁ b₁ : Fin m → V}
    (ha₁_in : ∀ r, s r.castSucc ∈ L j₁ → a₁ r = s r.castSucc)
    (ha₁_out : ∀ r, s r.castSucc ∉ L j₁ → a₁ r = u r)
    (hb₁_in : ∀ r, t r.castSucc ∈ L j₁ → b₁ r = t r.castSucc)
    (hb₁_out : ∀ r, t r.castSucc ∉ L j₁ → b₁ r = v r)
    (Pbar : ∀ r : Fin m, G.Walk (a₁ r) (b₁ r))
    (hPbar_path : ∀ r, (Pbar r).IsPath)
    (hPbar_disj : Pairwise fun r r' ↦ (Pbar r).support.Disjoint (Pbar r').support)
    (hPbar_sub : ∀ r, ∀ w ∈ (Pbar r).support, w ∈ L j₁)
    (hPbar_cov : ∀ w ∈ L j₁, ∃ r, w ∈ (Pbar r).support)
    {r₁ : Fin m} (hSn_mem : s (Fin.last m) ∈ (Pbar r₁).support)
    (hs_r₁ : s r₁.castSucc ∈ L j₁) :
    G.HasPairedPathCover s t := by
  classical
  have hst : ∀ i q, s i ≠ t q := fun i q hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ q)
  have ht_last : t (Fin.last m) ∈ L j₂ := ((h_two (Fin.last m)).resolve_right fun h ↦
    Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs_last h.1).2
  have ht_r₁ : t r₁.castSucc ∈ L j₂ := ((h_two r₁.castSucc).resolve_right fun h ↦
    Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs_r₁ h.1).2
  have ht_r₁_not₁ : t r₁.castSucc ∉ L j₁ := Set.disjoint_right.mp (hw.pairwise_disjoint hj₁₂) ht_r₁
  -- Split `Pbar r₁` immediately before `s (Fin.last m)`
  have ha₁_r₁ : a₁ r₁ = s r₁.castSucc := ha₁_in r₁ hs_r₁
  have hb₁_r₁ : b₁ r₁ = v r₁ := hb₁_out r₁ ht_r₁_not₁
  have hSn_ne_a₁ : s (Fin.last m) ≠ a₁ r₁ := by
    rw [ha₁_r₁]; exact fun hEq ↦ Fin.castSucc_ne_last r₁ (hs_inj hEq.symm)
  obtain ⟨w_new, hw_Sn, A₁_raw, Bn_raw, -, hA₁_raw, hBn_raw, hAB_disj, hAB_supp⟩ :=
    (hPbar_path r₁).split_before_mem hSn_mem hSn_ne_a₁
  let A₁ : G.Walk (s r₁.castSucc) w_new := A₁_raw.copy ha₁_r₁ rfl
  let Bn : G.Walk (s (Fin.last m)) (v r₁) := Bn_raw.copy rfl hb₁_r₁
  have hA₁_sub : ∀ w ∈ A₁.support, w ∈ L j₁ := fun w hwA ↦
    hPbar_sub r₁ w ((hAB_supp w).mpr (Or.inl (by simpa [A₁] using hwA)))
  have hBn_sub : ∀ w ∈ Bn.support, w ∈ L j₁ := fun w hwB ↦
    hPbar_sub r₁ w ((hAB_supp w).mpr (Or.inr (by simpa [Bn] using hwB)))
  have hw_new_L1 : w_new ∈ L j₁ := hA₁_sub w_new (Walk.end_mem_support A₁)
  have hw_new_V₂ : w_new ∈ V₂ := hbip.mem_of_mem_adj (hs_V₁ (Fin.last m)) hw_Sn.symm
  -- Extract `m`-PDPC `Phat` on `L j₂` with `b₂ r₁ = t (Fin.last m)`
  let a₂ : Fin m → V := fun r ↦ if s r.castSucc ∈ L j₂ then s r.castSucc else u r
  let b₂ : Fin m → V := fun r ↦
    if r = r₁ then t (Fin.last m) else if t r.castSucc ∈ L j₂ then t r.castSucc else v r
  have ha₂_inj : a₂.Injective := fun r r' hEq ↦ by
    by_cases h1 : s r.castSucc ∈ L j₂ <;> by_cases h2 : s r'.castSucc ∈ L j₂ <;>
      simp only [a₂, h1, h2, ↓reduceIte] at hEq
    · exact Fin.castSucc_injective m (hs_inj hEq)
    · exact absurd hEq.symm (hu_s r' r.castSucc)
    · exact absurd hEq (hu_s r r'.castSucc)
    · exact hu_inj hEq
  have hb₂_inj : b₂.Injective := fun r r' hEq ↦ by
    by_cases hr1 : r = r₁ <;> by_cases hr2 : r' = r₁ <;>
      simp only [b₂, hr1, hr2, ↓reduceIte] at hEq
    · exact hr1.trans hr2.symm
    · split_ifs at hEq
      · exact absurd (ht_inj hEq).symm (Fin.castSucc_ne_last r')
      · exact absurd hEq.symm (hv_t r' (Fin.last m))
    · split_ifs at hEq
      · exact absurd (ht_inj hEq) (Fin.castSucc_ne_last r)
      · exact absurd hEq (hv_t r (Fin.last m))
    · split_ifs at hEq
      · exact Fin.castSucc_injective m (ht_inj hEq)
      · exact absurd hEq.symm (hv_t r' r.castSucc)
      · exact absurd hEq (hv_t r r'.castSucc)
      · exact hv_inj hEq
  have ha₂_mem : ∀ r, a₂ r ∈ L j₂ := fun r ↦ by
    by_cases hs2 : s r.castSucc ∈ L j₂
    · simp [a₂, hs2]
    · simp only [a₂, hs2, ↓reduceIte]
      have ht2 : t r.castSucc ∈ L j₂ := ((h_two r.castSucc).resolve_right (fun h ↦ hs2 h.1)).2
      simpa [hw.layerIndex_eq_iff.mpr ht2] using (hu_mem r).1
  have hb₂_mem : ∀ r, b₂ r ∈ L j₂ := fun r ↦ by
    by_cases hr1 : r = r₁
    · simp [b₂, hr1, ht_last]
    · by_cases ht2 : t r.castSucc ∈ L j₂
      · simp [b₂, hr1, ht2]
      · simp only [b₂, hr1, ht2, ↓reduceIte]
        have hs2 : s r.castSucc ∈ L j₂ := ((h_two r.castSucc).resolve_left (fun h ↦ ht2 h.2)).1
        simpa [hw.layerIndex_eq_iff.mpr hs2] using (hv_mem r).1
  have ha₂_V₁ : ∀ r, a₂ r ∈ V₁ := fun r ↦ by dsimp [a₂]; split_ifs; exacts [hs_V₁ _, (hu_mem _).2]
  have hb₂_V₂ : ∀ r, b₂ r ∈ V₂ := fun r ↦ by
    dsimp [b₂]; split_ifs; exacts [ht_V₂ _, ht_V₂ _, (hv_mem _).2]
  obtain ⟨Phat, hPhat_path, hPhat_disj, hPhat_sub, hPhat_cov⟩ :=
    layer_pdpc_walks (hcov j₂ m (by omega) le_rfl) ha₂_inj hb₂_inj ha₂_mem hb₂_mem ha₂_V₁ hb₂_V₂
  -- Split `Phat r₂` at white interior vertex `t r₁.castSucc` and route via `H₃`, `H₄`
  obtain ⟨r₂, htr1_mem⟩ := hPhat_cov (t r₁.castSucc) ht_r₁
  have htr1_ne_a : t r₁.castSucc ≠ a₂ r₂ := fun hEq ↦
    Set.disjoint_left.mp hbip.disjoint (ha₂_V₁ r₂) (hEq ▸ ht_V₂ r₁.castSucc)
  have htr1_ne_b : t r₁.castSucc ≠ b₂ r₂ := by
    by_cases h21 : r₂ = r₁
    · simp only [b₂, h21, ↓reduceIte]; exact fun hEq ↦ Fin.castSucc_ne_last r₁ (ht_inj hEq)
    · simp only [b₂, h21, ↓reduceIte]; split_ifs
      · exact fun hEq ↦ h21 (Fin.castSucc_injective m (ht_inj hEq)).symm
      · exact (hv_t r₂ r₁.castSucc).symm
  obtain ⟨x₂, u₁, y₂, C₁, C₂, _, htr1_u₁, _, hx₂_V₁, hu₁_V₁, hy₂_V₂, hC₁_path, hC₂_path,
      hC₁C₂, hC₁_tr, hC₂_tr, hPhat_r₂_supp⟩ :=
    split_path_at_white_interior hbip (hb₂_V₂ r₂) (ht_V₂ r₁.castSucc) (hPhat_path r₂)
      htr1_mem htr1_ne_a htr1_ne_b
  have hx₂_L2 : x₂ ∈ L j₂ :=
    hPhat_sub r₂ x₂ ((hPhat_r₂_supp x₂).mpr (Or.inl (Walk.end_mem_support C₁)))
  have hy₂_L2 : y₂ ∈ L j₂ :=
    hPhat_sub r₂ y₂ ((hPhat_r₂_supp y₂).mpr (Or.inr (Or.inr (Walk.start_mem_support C₂))))
  have hu₁_L2 : u₁ ∈ L j₂ := hPhat_sub r₂ u₁ ((hPhat_r₂_supp u₁).mpr (Or.inr (Or.inl (by simp))))
  have hw_new_adj : G.Adj w_new (hw.layerNeighbor w_new j₃) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hw_new_L1]; exact hj₁₃.symm)
  have hu₁_adj : G.Adj u₁ (hw.layerNeighbor u₁ j₃) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hu₁_L2]; exact hj₂₃.symm)
  obtain ⟨H₃, hH₃_path, hH₃_sub, hH₃_cov⟩ :=
    layer_ham_path_of_opp_color (hcov j₃ 1 le_rfl (by omega))
      (hw.layerNeighbor_mem w_new j₃) (hw.layerNeighbor_mem u₁ j₃)
      (Or.inl ⟨hbip.mem_of_mem_adj' hw_new_V₂ hw_new_adj, hbip.mem_of_mem_adj hu₁_V₁ hu₁_adj⟩)
  obtain ⟨H₄, hx₂_adj, hy₂_adj, hH₄_path, hH₄_sub, hH₄_cov⟩ :=
    cross_layer_ham_path hw hbip hj₂₄ (hcov j₄ 1 le_rfl (by omega))
      hx₂_L2 hy₂_L2 (Or.inl ⟨hx₂_V₁, hy₂_V₂⟩)
  obtain ⟨Rseg, hRseg_path, hRseg_disj, hRseg_mem, hRseg_disj_tr, hRseg_cov2, hRseg_cov4⟩ :=
    splice_layer_family hw hj₂₄ Phat hPhat_path hPhat_disj hPhat_sub hPhat_cov r₂ C₁ C₂ H₄
      hx₂_adj hy₂_adj.symm hC₁_path hC₂_path hH₄_path hC₁C₂ hC₁_tr hC₂_tr hH₄_sub hPhat_r₂_supp
  have hRseg_sub : ∀ r, ∀ w ∈ (Rseg r).support, w ∈ L j₂ ∨ w ∈ L j₄ := fun r w hwR ↦
    (hRseg_mem r w hwR).elim (fun h ↦ Or.inl (hPhat_sub r w h)) (fun h ↦ Or.inr (hH₄_sub w h.2))
  have hRseg_disj_L1 : ∀ r {a b : V} {q : G.Walk a b},
      (∀ w ∈ q.support, w ∈ L j₁) → q.support.Disjoint (Rseg r).support := fun r _ _ _ hq ↦
    List.disjoint_left.mpr fun w hwq hwR ↦ (hRseg_sub r w hwR).elim
      (Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hq w hwq))
      (Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₄) (hq w hwq))
  have hRseg_disj_H3 : ∀ r, (Rseg r).support.Disjoint H₃.support := fun r ↦
    List.disjoint_left.mpr fun w hwR h3 ↦ (hRseg_sub r w hwR).elim
      (fun h2 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₃) h2 (hH₃_sub w h3))
      (fun h4 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₄.symm) h4 (hH₃_sub w h3))
  -- Assemble the `(m + 1)` walks `P`
  have ha₂_r₁ : a₂ r₁ = u r₁ := by
    simp [a₂, Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs_r₁]
  have hb₂_r₁ : b₂ r₁ = t (Fin.last m) := by simp [b₂]
  let P_r₁ : G.Walk (s r₁.castSucc) (t r₁.castSucc) :=
    glue3 A₁ H₃ (edgeWalk htr1_u₁.symm) hw_new_adj hu₁_adj.symm
  let P_last : G.Walk (s (Fin.last m)) (t (Fin.last m)) :=
    glue2 Bn ((Rseg r₁).copy ha₂_r₁ hb₂_r₁) (hvu_adj r₁)
  let P_other : ∀ r : Fin m, r ≠ r₁ → G.Walk (s r.castSucc) (t r.castSucc) := fun r hr ↦
    if hsr : s r.castSucc ∈ L j₁ then
      have htr2 : t r.castSucc ∈ L j₂ := ((h_two r.castSucc).resolve_right fun h ↦
        Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hsr h.1).2
      have htr1 : t r.castSucc ∉ L j₁ := Set.disjoint_right.mp (hw.pairwise_disjoint hj₁₂) htr2
      have hsr2 : s r.castSucc ∉ L j₂ := Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hsr
      glue2 ((Pbar r).copy (ha₁_in r hsr) (hb₁_out r htr1))
        ((Rseg r).copy (by simp [a₂, hsr2]) (by simp [b₂, hr, htr2])) (hvu_adj r)
    else
      have hsr2 : s r.castSucc ∈ L j₂ := ((h_two r.castSucc).resolve_left fun h ↦ hsr h.1).1
      have htr1 : t r.castSucc ∈ L j₁ := ((h_two r.castSucc).resolve_left fun h ↦ hsr h.1).2
      have htr2 : t r.castSucc ∉ L j₂ := Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) htr1
      glue2 ((Rseg r).copy (by simp [a₂, hsr2]) (by simp [b₂, hr, htr2]))
        ((Pbar r).copy (ha₁_out r hsr) (hb₁_in r htr1)) (hvu_adj r)
  let P : ∀ i : Fin (m + 1), G.Walk (s i) (t i) := fun i ↦
    Fin.lastCases P_last (fun r ↦
      if hr : r = r₁ then P_r₁.copy (by rw [hr]) (by rw [hr]) else P_other r hr) i
  have hP_last_supp : ∀ w, w ∈ (P (Fin.last m)).support ↔
      w ∈ Bn.support ∨ w ∈ (Rseg r₁).support := fun w ↦ by simp [P, P_last]
  have hP_r₁_supp : ∀ w, w ∈ (P r₁.castSucc).support ↔
      w ∈ A₁.support ∨ w ∈ H₃.support ∨ w ∈ [t r₁.castSucc, u₁] := fun w ↦ by
    simp only [P, Fin.lastCases_castSucc, ↓reduceDIte, Walk.support_copy, P_r₁, mem_support_glue3,
      support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hP_other_supp : ∀ r (hr : r ≠ r₁) w, w ∈ (P r.castSucc).support ↔
      w ∈ (Pbar r).support ∨ w ∈ (Rseg r).support := fun r hr w ↦ by
    simp only [P, Fin.lastCases_castSucc, hr, ↓reduceDIte, P_other]
    split_ifs <;> simp [or_comm]
  have htr_sub : ∀ w ∈ (edgeWalk htr1_u₁.symm).support, w ∈ L j₂ := fun w hw ↦ by
    simp only [support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl; exacts [hu₁_L2, ht_r₁]
  have htr_sub' : ∀ w ∈ [t r₁.castSucc, u₁], w ∈ L j₂ := fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl; exacts [ht_r₁, hu₁_L2]
  have hdisj_last : ∀ r : Fin m, (P (Fin.last m)).support.Disjoint (P r.castSucc).support := by
    intro r
    refine List.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    rw [hP_last_supp] at hw1
    by_cases hr : r = r₁
    · rw [hr, hP_r₁_supp] at hw2
      rcases hw1 with hB | hR <;> rcases hw2 with hA | h3 | htr
      · exact hAB_disj (by simpa [A₁] using hA) (by simpa [Bn] using hB)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₃) (hBn_sub w hB) (hH₃_sub w h3)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hBn_sub w hB) (htr_sub' w htr)
      · exact hRseg_disj_L1 r₁ hA₁_sub hA hR
      · exact List.disjoint_left.mp (hRseg_disj_H3 r₁) hR h3
      · exact List.disjoint_left.mp (hRseg_disj_tr r₁) hR htr
    · rw [hP_other_supp r hr] at hw2
      rcases hw1 with hB | hR <;> rcases hw2 with hPb | hR'
      · exact hPbar_disj (Ne.symm hr) ((hAB_supp w).mpr (Or.inr (by simpa [Bn] using hB))) hPb
      · exact hRseg_disj_L1 r hBn_sub hB hR'
      · exact hRseg_disj_L1 r₁ (hPbar_sub r) hPb hR
      · exact hRseg_disj (Ne.symm hr) hR hR'
  have hdisj_r₁ : ∀ r : Fin m, r ≠ r₁ →
      (P r₁.castSucc).support.Disjoint (P r.castSucc).support := by
    intro r hr
    refine List.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    rw [hP_r₁_supp] at hw1; rw [hP_other_supp r hr] at hw2
    rcases hw1 with hA | h3 | htr <;> rcases hw2 with hPb | hR
    · exact hPbar_disj (Ne.symm hr) ((hAB_supp w).mpr (Or.inl (by simpa [A₁] using hA))) hPb
    · exact hRseg_disj_L1 r hA₁_sub hA hR
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₃.symm) (hH₃_sub w h3) (hPbar_sub r w hPb)
    · exact List.disjoint_left.mp (hRseg_disj_H3 r) hR h3
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm) (htr_sub' w htr)
        (hPbar_sub r w hPb)
    · exact List.disjoint_left.mp (hRseg_disj_tr r) hR htr
  let J : Finset (Fin ℓ) := {j₁, j₂, j₃, j₄}
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex J (by omega)
    hs_inj ht_inj hst P ?_ ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [P, Fin.lastCases_last, P_last]
      exact isPath_glue2 (by simpa [Bn] using hBn_raw) (by simpa using hRseg_path r₁) _
        (by simpa using hRseg_disj_L1 r₁ hBn_sub)
    | cast r =>
      by_cases hr : r = r₁
      · simp only [P, Fin.lastCases_castSucc, hr, ↓reduceDIte, Walk.isPath_copy, P_r₁]
        exact isPath_glue3 (by simpa [A₁] using hA₁_raw) hH₃_path (isPath_edgeWalk _) _ _
          (hw.disjoint_support_of_layers hj₁₃ hA₁_sub hH₃_sub)
          (hw.disjoint_support_of_layers hj₁₂ hA₁_sub htr_sub)
          (hw.disjoint_support_of_layers hj₂₃.symm hH₃_sub htr_sub)
      · simp only [P, Fin.lastCases_castSucc, hr, ↓reduceDIte, P_other]
        split_ifs
        · exact isPath_glue2 (by simpa using hPbar_path r) (by simpa using hRseg_path r) _
            (by simpa using hRseg_disj_L1 r (hPbar_sub r))
        · exact isPath_glue2 (by simpa using hRseg_path r) (by simpa using hPbar_path r) _
            (by simpa using (hRseg_disj_L1 r (hPbar_sub r)).symm)
  · intro i₁ i₂ hne
    cases i₁ using Fin.lastCases with
    | last =>
      cases i₂ using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast r => exact hdisj_last r
    | cast r =>
      cases i₂ using Fin.lastCases with
      | last => exact (hdisj_last r).symm
      | cast r' =>
        have hrr' : r ≠ r' := fun hEq ↦ hne (congrArg Fin.castSucc hEq)
        by_cases hr : r = r₁
        · exact hr ▸ hdisj_r₁ r' (hr ▸ hrr'.symm)
        · by_cases hr' : r' = r₁
          · exact (hr' ▸ hdisj_r₁ r hr).symm
          · refine List.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
            rw [hP_other_supp r hr] at hw1; rw [hP_other_supp r' hr'] at hw2
            rcases hw1 with hPb | hR <;> rcases hw2 with hPb' | hR'
            · exact hPbar_disj hrr' hPb hPb'
            · exact hRseg_disj_L1 r' (hPbar_sub r) hPb hR'
            · exact hRseg_disj_L1 r (hPbar_sub r') hPb' hR
            · exact hRseg_disj hrr' hR hR'
  · intro i w hwP
    have hmemJ : ∀ j ∈ ({j₁, j₂, j₃, j₄} : Finset (Fin ℓ)), w ∈ L j →
        w ∈ ⋃ k ∈ (J : Set (Fin ℓ)), L k := fun j hj h ↦ Set.mem_biUnion hj h
    cases i using Fin.lastCases with
    | last =>
      rcases (hP_last_supp w).mp hwP with hB | hR
      · exact hmemJ j₁ (by simp) (hBn_sub w hB)
      · exact (hRseg_sub r₁ w hR).elim (hmemJ j₂ (by simp)) (hmemJ j₄ (by simp))
    | cast r =>
      by_cases hr : r = r₁
      · rcases (hP_r₁_supp w).mp (hr ▸ hwP) with hA | h3 | htr
        · exact hmemJ j₁ (by simp) (hA₁_sub w hA)
        · exact hmemJ j₃ (by simp) (hH₃_sub w h3)
        · exact hmemJ j₂ (by simp) (htr_sub' w htr)
      · rcases (hP_other_supp r hr w).mp hwP with hPb | hR
        · exact hmemJ j₁ (by simp) (hPbar_sub r w hPb)
        · exact (hRseg_sub r w hR).elim (hmemJ j₂ (by simp)) (hmemJ j₄ (by simp))
  · intro w hwU
    obtain ⟨j, hjJ, hwj⟩ := Set.mem_iUnion₂.mp hwU
    have hRseg_cov_P : ∀ r, w ∈ (Rseg r).support → ∃ i, w ∈ (P i).support := fun r hwR ↦ by
      by_cases hr : r = r₁
      · exact ⟨Fin.last m, (hP_last_supp w).mpr (Or.inr (hr ▸ hwR))⟩
      · exact ⟨r.castSucc, (hP_other_supp r hr w).mpr (Or.inr hwR)⟩
    have hj_cases : j = j₁ ∨ j = j₂ ∨ j = j₃ ∨ j = j₄ := by simpa [J] using hjJ
    rcases hj_cases with rfl | rfl | rfl | rfl
    · obtain ⟨r, hwr⟩ := hPbar_cov w hwj
      by_cases hr : r = r₁
      · rcases (hAB_supp w).mp (hr ▸ hwr) with hA | hB
        · exact ⟨r₁.castSucc, (hP_r₁_supp w).mpr (Or.inl (by simpa [A₁] using hA))⟩
        · exact ⟨Fin.last m, (hP_last_supp w).mpr (Or.inl (by simpa [Bn] using hB))⟩
      · exact ⟨r.castSucc, (hP_other_supp r hr w).mpr (Or.inl hwr)⟩
    · rcases hRseg_cov2 w hwj with htr | ⟨r, hwR⟩
      · exact ⟨r₁.castSucc, (hP_r₁_supp w).mpr (Or.inr (Or.inr htr))⟩
      · exact hRseg_cov_P r hwR
    · exact ⟨r₁.castSucc, (hP_r₁_supp w).mpr (Or.inr (Or.inl (hH₃_cov w hwj)))⟩
    · exact hRseg_cov_P r₂ (hRseg_cov4 w (hH₄_cov w hwj))

/-- Two-full-layer paired path cover when the `L j₁`-path `Pbar r₁` containing `s (Fin.last m)`
starts at a cross-layer matching vertex `u r₁` (`s r₁.castSucc ∉ L j₁`). -/
private theorem induction_case6b (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ} (hm : 2 ≤ m)
    (hcov : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (hcard_V₂ : ∀ j : Fin ℓ, 2 * m + 1 ≤ (L j ∩ V₂).ncard)
    {s t : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ j₃ j₄ : Fin ℓ}
    (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₁₄ : j₁ ≠ j₄)
    (hj₂₃ : j₂ ≠ j₃) (hj₂₄ : j₂ ≠ j₄) (hj₃₄ : j₃ ≠ j₄)
    (h_two : ∀ i : Fin (m + 1), (s i ∈ L j₁ ∧ t i ∈ L j₂) ∨ (s i ∈ L j₂ ∧ t i ∈ L j₁))
    (hs_last : s (Fin.last m) ∈ L j₁)
    {v u : Fin m → V}
    (hv_mem : ∀ r, v r ∈ L (hw.layerIndex (s r.castSucc)) ∧ v r ∈ V₂)
    (hu_mem : ∀ r, u r ∈ L (hw.layerIndex (t r.castSucc)) ∧ u r ∈ V₁)
    (hvu_adj : ∀ r, G.Adj (v r) (u r))
    (hv_t : ∀ r q, v r ≠ t q) (hu_s : ∀ r q, u r ≠ s q)
    (hv_inj : v.Injective) (hu_inj : u.Injective)
    {a₁ b₁ : Fin m → V}
    (ha₁_in : ∀ r, s r.castSucc ∈ L j₁ → a₁ r = s r.castSucc)
    (ha₁_out : ∀ r, s r.castSucc ∉ L j₁ → a₁ r = u r)
    (hb₁_in : ∀ r, t r.castSucc ∈ L j₁ → b₁ r = t r.castSucc)
    (hb₁_out : ∀ r, t r.castSucc ∉ L j₁ → b₁ r = v r)
    (ha₁_V₁ : ∀ r, a₁ r ∈ V₁) (hb₁_V₂ : ∀ r, b₁ r ∈ V₂)
    (Pbar : ∀ r : Fin m, G.Walk (a₁ r) (b₁ r))
    (hPbar_path : ∀ r, (Pbar r).IsPath)
    (hPbar_disj : Pairwise fun r r' ↦ (Pbar r).support.Disjoint (Pbar r').support)
    (hPbar_sub : ∀ r, ∀ w ∈ (Pbar r).support, w ∈ L j₁)
    (hPbar_cov : ∀ w ∈ L j₁, ∃ r, w ∈ (Pbar r).support)
    {r₁ : Fin m} (hSn_mem : s (Fin.last m) ∈ (Pbar r₁).support)
    (hs_r₁_not : s r₁.castSucc ∉ L j₁) :
    G.HasPairedPathCover s t := by
  classical
  have hst : ∀ i q, s i ≠ t q := fun i q hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ q)
  have ht_last : t (Fin.last m) ∈ L j₂ := ((h_two (Fin.last m)).resolve_right fun h ↦
    Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs_last h.1).2
  -- Split `Pbar r₁` at black interior vertex `s (Fin.last m)`
  have hSn_ne_a₁ : s (Fin.last m) ≠ a₁ r₁ := by
    rw [ha₁_out r₁ hs_r₁_not]; exact (hu_s r₁ (Fin.last m)).symm
  have hSn_ne_b₁ : s (Fin.last m) ≠ b₁ r₁ := fun hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ (Fin.last m)) (hEq ▸ hb₁_V₂ r₁)
  obtain ⟨x₀, v_n, y₀, B₁, B₂, _, hvn_Sn, _, hx₀_V₁, hvn_V₂, hy₀_V₂, hB₁_path, hB₂_path,
      hB₁B₂, hB₁_vn, hB₂_vn, hPbar_r₁_supp⟩ :=
    split_path_at_black_interior hbip (ha₁_V₁ r₁) (hs_V₁ (Fin.last m)) (hPbar_path r₁)
      hSn_mem hSn_ne_a₁ hSn_ne_b₁
  have hx₀_L1 : x₀ ∈ L j₁ :=
    hPbar_sub r₁ x₀ ((hPbar_r₁_supp x₀).mpr (Or.inl (Walk.end_mem_support B₁)))
  have hy₀_L1 : y₀ ∈ L j₁ :=
    hPbar_sub r₁ y₀ ((hPbar_r₁_supp y₀).mpr (Or.inr (Or.inr (Walk.start_mem_support B₂))))
  have hvn_L1 : v_n ∈ L j₁ := hPbar_sub r₁ v_n ((hPbar_r₁_supp v_n).mpr (Or.inr (Or.inl (by simp))))
  have hvn_ne_y₀ : v_n ≠ y₀ := fun hEq ↦
    List.disjoint_left.mp hB₂_vn (Walk.start_mem_support B₂) (by simp [hEq])
  -- Extract `m`-PDPC `Phat` on `L j₂` and split `Phat r₂` at `t (Fin.last m)`
  obtain ⟨a₂, b₂, Phat, ha₂_in, ha₂_out, hb₂_in, hb₂_out, ha₂_V₁, hb₂_V₂,
      hPhat_path, hPhat_disj, hPhat_sub, hPhat_cov⟩ :=
    two_layer_pdpc hw (hcov j₂ m (by omega) le_rfl) hs_inj ht_inj hs_V₁ ht_V₂
      (fun i ↦ (h_two i).symm) hv_mem hu_mem hv_t hu_s hv_inj hu_inj
  obtain ⟨r₂, hTn_mem⟩ := hPhat_cov (t (Fin.last m)) ht_last
  have hTn_ne_a₂ : t (Fin.last m) ≠ a₂ r₂ := fun hEq ↦
    Set.disjoint_left.mp hbip.disjoint (ha₂_V₁ r₂) (hEq ▸ ht_V₂ (Fin.last m))
  have hTn_ne_b₂ : t (Fin.last m) ≠ b₂ r₂ := by
    by_cases ht2 : t r₂.castSucc ∈ L j₂
    · rw [hb₂_in r₂ ht2]; exact fun hEq ↦ Fin.castSucc_ne_last r₂ (ht_inj hEq.symm)
    · rw [hb₂_out r₂ ht2]; exact (hv_t r₂ (Fin.last m)).symm
  obtain ⟨x₂, u_n, y₂, C₁, C₂, _, hTn_un, _, hx₂_V₁, hun_V₁, hy₂_V₂, hC₁_path, hC₂_path,
      hC₁C₂, hC₁_Tn, hC₂_Tn, hPhat_r₂_supp⟩ :=
    split_path_at_white_interior hbip (hb₂_V₂ r₂) (ht_V₂ (Fin.last m)) (hPhat_path r₂)
      hTn_mem hTn_ne_a₂ hTn_ne_b₂
  have hx₂_L2 : x₂ ∈ L j₂ :=
    hPhat_sub r₂ x₂ ((hPhat_r₂_supp x₂).mpr (Or.inl (Walk.end_mem_support C₁)))
  have hy₂_L2 : y₂ ∈ L j₂ :=
    hPhat_sub r₂ y₂ ((hPhat_r₂_supp y₂).mpr (Or.inr (Or.inr (Walk.start_mem_support C₂))))
  have hun_L2 : u_n ∈ L j₂ := hPhat_sub r₂ u_n ((hPhat_r₂_supp u_n).mpr (Or.inr (Or.inl (by simp))))
  have hun_ne_x₂ : u_n ≠ x₂ := fun hEq ↦
    List.disjoint_left.mp hC₁_Tn (Walk.end_mem_support C₁) (by simp [hEq])
  -- Choose `y_n ∈ L j₃ ∩ V₂` and `x_n ∈ L j₄ ∩ V₁`, and extract `2`-PDPCs on `L j₃` and `L j₄`
  have hvn_adj : G.Adj v_n (hw.layerNeighbor v_n j₃) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hvn_L1]; exact hj₁₃.symm)
  have hy₀_adj : G.Adj y₀ (hw.layerNeighbor y₀ j₃) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hy₀_L1]; exact hj₁₃.symm)
  have hx₀_adj : G.Adj x₀ (hw.layerNeighbor x₀ j₃) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hx₀_L1]; exact hj₁₃.symm)
  have hun_adj : G.Adj u_n (hw.layerNeighbor u_n j₄) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hun_L2]; exact hj₂₄.symm)
  have hx₂_adj : G.Adj x₂ (hw.layerNeighbor x₂ j₄) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hx₂_L2]; exact hj₂₄.symm)
  have hy₂_adj : G.Adj y₂ (hw.layerNeighbor y₂ j₄) :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hy₂_L2]; exact hj₂₄.symm)
  let Fy : Finset V := {hw.layerNeighbor x₀ j₃, hw.layerNeighbor (hw.layerNeighbor y₂ j₄) j₃}
  have hFy_lt : (Fy : Set V).ncard < (L j₃ ∩ V₂).ncard := by
    rw [Set.ncard_coe_finset]
    have hc : Fy.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hc3 := hcard_V₂ j₃
    omega
  obtain ⟨y_n, hy_n_mem, hy_n_notF⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hFy_lt
  have hy_n_not : y_n ∉ Fy := by simpa using hy_n_notF
  simp only [Fy, Finset.mem_insert, Finset.mem_singleton, not_or] at hy_n_not
  let x_n := hw.layerNeighbor y_n j₄
  have hy_n_adj : G.Adj y_n x_n :=
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hy_n_mem.1]; exact hj₃₄.symm)
  have hx_n_ne_y₂₄ : x_n ≠ hw.layerNeighbor y₂ j₄ := fun hEq ↦ hy_n_not.2 <| by
    have hback := congrArg (fun z ↦ hw.layerNeighbor z j₃) hEq
    dsimp only [x_n] at hback
    rwa [hw.layerNeighbor_layerNeighbor_of_mem j₄ hy_n_mem.1] at hback
  obtain ⟨R₃₀, R₃₁, hR₃₀_path, hR₃₁_path, hR₃_disj, hR₃₀_sub, hR₃₁_sub, hR₃_cov⟩ :=
    pair_pdpc_walks (hcov j₃ 2 (by omega) hm)
      (fun hEq ↦ hvn_ne_y₀ ((hw.layerNeighbor_eq_layerNeighbor_iff hvn_L1 hy₀_L1).mp hEq))
      hy_n_not.1
      (hw.layerNeighbor_mem _ _) (hw.layerNeighbor_mem _ _) hy_n_mem.1 (hw.layerNeighbor_mem _ _)
      (hbip.mem_of_mem_adj' hvn_V₂ hvn_adj) (hbip.mem_of_mem_adj' hy₀_V₂ hy₀_adj)
      hy_n_mem.2 (hbip.mem_of_mem_adj hx₀_V₁ hx₀_adj)
  obtain ⟨R₄₀, R₄₁, hR₄₀_path, hR₄₁_path, hR₄_disj, hR₄₀_sub, hR₄₁_sub, hR₄_cov⟩ :=
    pair_pdpc_walks (hcov j₄ 2 (by omega) hm)
      hx_n_ne_y₂₄
      (fun hEq ↦ hun_ne_x₂ ((hw.layerNeighbor_eq_layerNeighbor_iff hun_L2 hx₂_L2).mp hEq))
      (hw.layerNeighbor_mem _ _) (hw.layerNeighbor_mem _ _)
      (hw.layerNeighbor_mem _ _) (hw.layerNeighbor_mem _ _)
      (hbip.mem_of_mem_adj' hy_n_mem.2 hy_n_adj) (hbip.mem_of_mem_adj' hy₂_V₂ hy₂_adj)
      (hbip.mem_of_mem_adj hun_V₁ hun_adj) (hbip.mem_of_mem_adj hx₂_V₁ hx₂_adj)
  -- Splice `Lseg` in `L j₁ ∪ L j₃` and `Rseg` in `L j₂ ∪ L j₄`
  have hR₃₁_rev_sub : ∀ w ∈ R₃₁.reverse.support, w ∈ L j₃ := fun w hwR ↦
    hR₃₁_sub w (by simpa [Walk.support_reverse] using hwR)
  have hR₄₁_rev_sub : ∀ w ∈ R₄₁.reverse.support, w ∈ L j₄ := fun w hwR ↦
    hR₄₁_sub w (by simpa [Walk.support_reverse] using hwR)
  obtain ⟨Lseg, hLseg_path, hLseg_disj, hLseg_mem, hLseg_disj_vn, hLseg_cov1, hLseg_cov3⟩ :=
    splice_layer_family hw hj₁₃ Pbar hPbar_path hPbar_disj hPbar_sub hPbar_cov r₁ B₁ B₂
      R₃₁.reverse hx₀_adj hy₀_adj.symm hB₁_path hB₂_path hR₃₁_path.reverse
      hB₁B₂ hB₁_vn hB₂_vn hR₃₁_rev_sub hPbar_r₁_supp
  obtain ⟨Rseg, hRseg_path, hRseg_disj, hRseg_mem, hRseg_disj_Tn, hRseg_cov2, hRseg_cov4⟩ :=
    splice_layer_family hw hj₂₄ Phat hPhat_path hPhat_disj hPhat_sub hPhat_cov r₂ C₁ C₂
      R₄₁.reverse hx₂_adj hy₂_adj.symm hC₁_path hC₂_path hR₄₁_path.reverse
      hC₁C₂ hC₁_Tn hC₂_Tn hR₄₁_rev_sub hPhat_r₂_supp
  have hLseg_sub : ∀ r, ∀ w ∈ (Lseg r).support, w ∈ L j₁ ∨ w ∈ L j₃ := fun r w hwL ↦
    (hLseg_mem r w hwL).elim (fun h ↦ Or.inl (hPbar_sub r w h))
      (fun h ↦ Or.inr (hR₃₁_rev_sub w h.2))
  have hRseg_sub : ∀ r, ∀ w ∈ (Rseg r).support, w ∈ L j₂ ∨ w ∈ L j₄ := fun r w hwR ↦
    (hRseg_mem r w hwR).elim (fun h ↦ Or.inl (hPhat_sub r w h))
      (fun h ↦ Or.inr (hR₄₁_rev_sub w h.2))
  have hLR_disj : ∀ a b : Fin m, (Lseg a).support.Disjoint (Rseg b).support := fun a b ↦
    List.disjoint_left.mpr fun w hwL hwR ↦ by
      rcases hLseg_sub a w hwL with h1 | h3 <;> rcases hRseg_sub b w hwR with h2 | h4
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) h1 h2
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₄) h1 h4
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₃.symm) h3 h2
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₄) h3 h4
  -- Assemble `P_last` and uniform `P`
  let P_last : G.Walk (s (Fin.last m)) (t (Fin.last m)) :=
    glue4 (edgeWalk hvn_Sn.symm) R₃₀ R₄₀ (edgeWalk hTn_un.symm) hvn_adj hy_n_adj hun_adj.symm
  have he1_sub : ∀ w ∈ (edgeWalk hvn_Sn.symm).support, w ∈ L j₁ := fun w hw ↦ by
    simp only [support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl; exacts [hs_last, hvn_L1]
  have he4_sub : ∀ w ∈ (edgeWalk hTn_un.symm).support, w ∈ L j₂ := fun w hw ↦ by
    simp only [support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl; exacts [hun_L2, ht_last]
  have hP_last_path : P_last.IsPath :=
    isPath_glue4 (isPath_edgeWalk _) hR₃₀_path hR₄₀_path (isPath_edgeWalk _) _ _ _
      (hw.disjoint_support_of_layers hj₁₃ he1_sub hR₃₀_sub)
      (hw.disjoint_support_of_layers hj₁₄ he1_sub hR₄₀_sub)
      (hw.disjoint_support_of_layers hj₁₂ he1_sub he4_sub)
      (hw.disjoint_support_of_layers hj₃₄ hR₃₀_sub hR₄₀_sub)
      (hw.disjoint_support_of_layers hj₂₃.symm hR₃₀_sub he4_sub)
      (hw.disjoint_support_of_layers hj₂₄.symm hR₄₀_sub he4_sub)
  have hP_last_disj_L : ∀ r, P_last.support.Disjoint (Lseg r).support := fun r ↦
    List.disjoint_left.mpr fun w hwP hwL ↦ by
      simp only [P_last, mem_support_glue4] at hwP
      rcases hwP with h1 | h3 | h4 | h2
      · refine List.disjoint_left.mp (hLseg_disj_vn r) hwL ?_
        simp only [support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢
        exact h1.symm
      · rcases hLseg_mem r w hwL with hPb | ⟨_, h3'⟩
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₃) (hPbar_sub r w hPb) (hR₃₀_sub w h3)
        · exact List.disjoint_left.mp hR₃_disj h3 (by simpa [Walk.support_reverse] using h3')
      · exact (hLseg_sub r w hwL).elim
          (fun h1 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₄) h1 (hR₄₀_sub w h4))
          (fun h3 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₄) h3 (hR₄₀_sub w h4))
      · exact (hLseg_sub r w hwL).elim
          (fun h1 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) h1 (he4_sub w h2))
          (fun h3 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₃) (he4_sub w h2) h3)
  have hP_last_disj_R : ∀ r, P_last.support.Disjoint (Rseg r).support := fun r ↦
    List.disjoint_left.mpr fun w hwP hwR ↦ by
      simp only [P_last, mem_support_glue4] at hwP
      rcases hwP with h1 | h3 | h4 | h2
      · exact (hRseg_sub r w hwR).elim
          (fun h2 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (he1_sub w h1) h2)
          (fun h4 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₄) (he1_sub w h1) h4)
      · exact (hRseg_sub r w hwR).elim
          (fun h2 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₃) h2 (hR₃₀_sub w h3))
          (fun h4 ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₄) (hR₃₀_sub w h3) h4)
      · rcases hRseg_mem r w hwR with hPh | ⟨_, h4'⟩
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₄) (hPhat_sub r w hPh) (hR₄₀_sub w h4)
        · exact List.disjoint_left.mp hR₄_disj h4 (by simpa [Walk.support_reverse] using h4')
      · refine List.disjoint_left.mp (hRseg_disj_Tn r) hwR ?_
        simp only [support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at h2 ⊢
        exact h2.symm
  let P_cast : ∀ r : Fin m, G.Walk (s r.castSucc) (t r.castSucc) := fun r ↦
    if hsr : s r.castSucc ∈ L j₁ then
      have htr2 : t r.castSucc ∈ L j₂ := ((h_two r.castSucc).resolve_right fun h ↦
        Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hsr h.1).2
      have htr1 : t r.castSucc ∉ L j₁ := Set.disjoint_right.mp (hw.pairwise_disjoint hj₁₂) htr2
      have hsr2 : s r.castSucc ∉ L j₂ := Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hsr
      glue2 ((Lseg r).copy (ha₁_in r hsr) (hb₁_out r htr1))
        ((Rseg r).copy (ha₂_out r hsr2) (hb₂_in r htr2)) (hvu_adj r)
    else
      have hsr2 : s r.castSucc ∈ L j₂ := ((h_two r.castSucc).resolve_left fun h ↦ hsr h.1).1
      have htr1 : t r.castSucc ∈ L j₁ := ((h_two r.castSucc).resolve_left fun h ↦ hsr h.1).2
      have htr2 : t r.castSucc ∉ L j₂ := Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) htr1
      glue2 ((Rseg r).copy (ha₂_in r hsr2) (hb₂_out r htr2))
        ((Lseg r).copy (ha₁_out r hsr) (hb₁_in r htr1)) (hvu_adj r)
  let P : ∀ i : Fin (m + 1), G.Walk (s i) (t i) := fun i ↦ Fin.lastCases P_last P_cast i
  have hP_last_supp : ∀ w, w ∈ (P (Fin.last m)).support ↔ w ∈ P_last.support := fun w ↦ by
    simp [P]
  have hP_cast_supp : ∀ r w, w ∈ (P r.castSucc).support ↔
      w ∈ (Lseg r).support ∨ w ∈ (Rseg r).support := fun r w ↦ by
    simp only [P, Fin.lastCases_castSucc, P_cast]
    split_ifs <;> simp [or_comm]
  have hdisj_last : ∀ r : Fin m, (P (Fin.last m)).support.Disjoint (P r.castSucc).support := fun r ↦
    List.disjoint_left.mpr fun w hw1 hw2 ↦ by
      rw [hP_last_supp] at hw1
      rcases (hP_cast_supp r w).mp hw2 with hL | hR
      · exact List.disjoint_left.mp (hP_last_disj_L r) hw1 hL
      · exact List.disjoint_left.mp (hP_last_disj_R r) hw1 hR
  let J : Finset (Fin ℓ) := {j₁, j₂, j₃, j₄}
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex J (by omega)
    hs_inj ht_inj hst P ?_ ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [P] using hP_last_path
    | cast r =>
      simp only [P, Fin.lastCases_castSucc, P_cast]
      split_ifs
      · exact isPath_glue2 (by simpa using hLseg_path r) (by simpa using hRseg_path r) _
          (by simpa using hLR_disj r r)
      · exact isPath_glue2 (by simpa using hRseg_path r) (by simpa using hLseg_path r) _
          (by simpa using (hLR_disj r r).symm)
  · intro i₁ i₂ hne
    cases i₁ using Fin.lastCases with
    | last =>
      cases i₂ using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast r => exact hdisj_last r
    | cast r =>
      cases i₂ using Fin.lastCases with
      | last => exact (hdisj_last r).symm
      | cast r' =>
        have hrr' : r ≠ r' := fun hEq ↦ hne (congrArg Fin.castSucc hEq)
        refine List.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
        rcases (hP_cast_supp r w).mp hw1 with hL | hR <;>
          rcases (hP_cast_supp r' w).mp hw2 with hL' | hR'
        · exact hLseg_disj hrr' hL hL'
        · exact hLR_disj r r' hL hR'
        · exact (hLR_disj r' r).symm hR hL'
        · exact hRseg_disj hrr' hR hR'
  · intro i w hwP
    have hmemJ : ∀ j ∈ ({j₁, j₂, j₃, j₄} : Finset (Fin ℓ)), w ∈ L j →
        w ∈ ⋃ k ∈ (J : Set (Fin ℓ)), L k := fun j hj h ↦ Set.mem_biUnion hj h
    cases i using Fin.lastCases with
    | last =>
      simp only [hP_last_supp, P_last, mem_support_glue4] at hwP
      rcases hwP with h1 | h3 | h4 | h2
      · exact hmemJ j₁ (by simp) (he1_sub w h1)
      · exact hmemJ j₃ (by simp) (hR₃₀_sub w h3)
      · exact hmemJ j₄ (by simp) (hR₄₀_sub w h4)
      · exact hmemJ j₂ (by simp) (he4_sub w h2)
    | cast r =>
      rcases (hP_cast_supp r w).mp hwP with hL | hR
      · exact (hLseg_sub r w hL).elim (hmemJ j₁ (by simp)) (hmemJ j₃ (by simp))
      · exact (hRseg_sub r w hR).elim (hmemJ j₂ (by simp)) (hmemJ j₄ (by simp))
  · intro w hwU
    obtain ⟨j, hjJ, hwj⟩ := Set.mem_iUnion₂.mp hwU
    have hj_cases : j = j₁ ∨ j = j₂ ∨ j = j₃ ∨ j = j₄ := by simpa [J] using hjJ
    rcases hj_cases with rfl | rfl | rfl | rfl
    · rcases hLseg_cov1 w hwj with hvn | ⟨r, hwL⟩
      · refine ⟨Fin.last m, (hP_last_supp w).mpr ?_⟩
        simp only [P_last, mem_support_glue4, support_edgeWalk,
          List.mem_cons, List.not_mem_nil, or_false] at hvn ⊢
        exact Or.inl hvn.symm
      · exact ⟨r.castSucc, (hP_cast_supp r w).mpr (Or.inl hwL)⟩
    · rcases hRseg_cov2 w hwj with hTn | ⟨r, hwR⟩
      · refine ⟨Fin.last m, (hP_last_supp w).mpr ?_⟩
        simp only [P_last, mem_support_glue4, support_edgeWalk,
          List.mem_cons, List.not_mem_nil, or_false] at hTn ⊢
        exact Or.inr (Or.inr (Or.inr hTn.symm))
      · exact ⟨r.castSucc, (hP_cast_supp r w).mpr (Or.inr hwR)⟩
    · rcases hR₃_cov w hwj with h0 | h1
      · exact ⟨Fin.last m, (hP_last_supp w).mpr (by simp [P_last, h0])⟩
      · exact ⟨r₁.castSucc, (hP_cast_supp r₁ w).mpr (Or.inl
          (hLseg_cov3 w (by simpa [Walk.support_reverse] using h1)))⟩
    · rcases hR₄_cov w hwj with h0 | h1
      · exact ⟨Fin.last m, (hP_last_supp w).mpr (by simp [P_last, h0])⟩
      · exact ⟨r₂.castSucc, (hP_cast_supp r₂ w).mpr (Or.inr
          (hRseg_cov4 w (by simpa [Walk.support_reverse] using h1)))⟩

/-- Two-full-layer split-endpoint paired path cover: if two distinct layers `L j₁` and `L j₂`
both have full weight `n` while `S ⊈ L j₁` and `T ⊈ L j₁`, then `G` admits an `n`-PDPC between
`s` and `t`. -/
theorem induction_case6 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : 4 ≤ ℓ)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 4 * n - 2 ≤ (L j).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (hw₁ : layerWeight L s t j₁ = n) (hw₂ : layerWeight L s t j₂ = n)
    (hs_not₁ : ∃ i, s i ∉ L j₁) (ht_not₁ : ∃ i, t i ∉ L j₁) :
    G.HasPairedPathCover s t := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    have h_two := two_layer_dichotomy hw hj₁₂ hw₁ hw₂
    obtain ⟨i_out, hi_out⟩ := ht_not₁
    have hs_out : s i_out ∈ L j₁ := ((h_two i_out).resolve_right (fun h ↦ hi_out h.2)).1
    let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap i_out (Fin.last m)
    refine hasPairedPathCover_of_perm e ?_
    set S : Fin (m + 1) → V := s ∘ e
    set T : Fin (m + 1) → V := t ∘ e
    have hS_inj : S.Injective := hs_inj.comp e.injective
    have hT_inj : T.Injective := ht_inj.comp e.injective
    have hS_V₁ : ∀ i, S i ∈ V₁ := fun i ↦ hs_V₁ (e i)
    have hT_V₂ : ∀ i, T i ∈ V₂ := fun i ↦ ht_V₂ (e i)
    have hST_two : ∀ i, (S i ∈ L j₁ ∧ T i ∈ L j₂) ∨ (S i ∈ L j₂ ∧ T i ∈ L j₁) :=
      fun i ↦ h_two (e i)
    have hS_last : S (Fin.last m) ∈ L j₁ := by simp [S, e, hs_out]
    have hS_ex₂ : ∃ r : Fin m, S r.castSucc ∈ L j₂ := by
      obtain ⟨i₁, hi₁⟩ := hs_not₁
      have hs1_L2 : s i₁ ∈ L j₂ := ((h_two i₁).resolve_left (fun h ↦ hi₁ h.1)).1
      have hne_last : e.symm i₁ ≠ Fin.last m := fun hEq ↦ hi₁ <| by
        have hmem : S (e.symm i₁) ∈ L j₁ := hEq ▸ hS_last
        simpa [S] using hmem
      cases hq : e.symm i₁ using Fin.lastCases with
      | last => exact absurd hq hne_last
      | cast r =>
        refine ⟨r, ?_⟩
        have hEq : e r.castSucc = i₁ := by rw [← hq, Equiv.apply_symm_apply]
        simpa [S, hEq] using hs1_L2
    have hfin : Finite V := hw.finite_of_layers_pdpc hlayers
    have hcard_le : ∀ j : Fin ℓ, 2 * ((m + 1) - 1) ≤ (L j).ncard := fun j ↦ by
      have hc := hcard j; omega
    obtain ⟨_, hcov, hlace, heq_ex, hhalf⟩ :=
      layer_bipartite_data hbip (n := m + 1) (by omega) hlayers hcard_le
    have hcard_V₂ : ∀ j : Fin ℓ, 2 * m + 1 ≤ (L j ∩ V₂).ncard := fun j ↦ by
      have h1 := hcard j; have ⟨h2, h3⟩ := hhalf j; omega
    obtain ⟨v, u, hv_mem, hu_mem, hvu_adj, hv_t, hu_s, hv_inj, hu_inj⟩ :=
      exists_two_layer_matching hw hbip hj₁₂ hST_two hS_last hS_ex₂ (hcard_V₂ j₁) (hcard_V₂ j₂)
    obtain ⟨j₃, j₄, hj₃₁, hj₃₂, hj₄₁, hj₄₂, hj₄₃⟩ := exists_two_aux_layers hℓ (j₁ := j₁) (j₂ := j₂)
    obtain ⟨a₁, b₁, Pbar, ha₁_in, ha₁_out, hb₁_in, hb₁_out, ha₁_V₁, hb₁_V₂,
        hPbar_path, hPbar_disj, hPbar_sub, hPbar_cov⟩ :=
      two_layer_pdpc hw (hcov j₁ m (by omega) le_rfl) hS_inj hT_inj hS_V₁ hT_V₂
        hST_two hv_mem hu_mem hv_t hu_s hv_inj hu_inj
    obtain ⟨r₁, hSn_mem⟩ := hPbar_cov (S (Fin.last m)) hS_last
    by_cases hs_r₁ : S r₁.castSucc ∈ L j₁
    · exact induction_case6a hw hbip (by omega) hcov hlace heq_ex hS_inj hT_inj hS_V₁ hT_V₂
        hj₁₂ hj₃₁.symm hj₄₁.symm hj₃₂.symm hj₄₂.symm hj₄₃.symm hST_two hS_last
        hv_mem hu_mem hvu_adj hv_t hu_s hv_inj hu_inj ha₁_in ha₁_out hb₁_in hb₁_out
        Pbar hPbar_path hPbar_disj hPbar_sub hPbar_cov hSn_mem hs_r₁
    · exact induction_case6b hw hbip (by omega) hcov hlace heq_ex hcard_V₂
        hS_inj hT_inj hS_V₁ hT_V₂ hj₁₂ hj₃₁.symm hj₄₁.symm hj₃₂.symm hj₄₂.symm hj₄₃.symm
        hST_two hS_last hv_mem hu_mem hvu_adj hv_t hu_s hv_inj hu_inj
        ha₁_in ha₁_out hb₁_in hb₁_out ha₁_V₁ hb₁_V₂
        Pbar hPbar_path hPbar_disj hPbar_sub hPbar_cov hSn_mem hs_r₁

end Case6

end Papers.arxiv_2402_11381
