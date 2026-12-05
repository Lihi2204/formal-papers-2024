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
# Case 5 of Proposition 1.6

This module formalizes Case 5 of Proposition 1.6 in
`arXiv:2402.11381`: a single layer `L j₀` has weight `w_{j₀} = n` while neither `S` nor `T` is
contained in `L j₀`, and every other layer `L j` (`j ≠ j₀`) has weight `w_j ≤ n - 1`.

After reducing by color symmetry so that `|T ∩ L j₀| ≥ 2` and reindexing so `s_{n-1} ∈ L j₀`,
`t_{n-1} ∉ L j₀`, the proof constructs a cross-layer matching on the remaining cross-layer pairs,
splits the path containing `s_{n-1}` in an `(n - 1)`-PDPC of `L j₀`, and resolves two subcases:
* Subcase 5a: some layer `L je` has weight `0` (`w_{je} = 0`), used for a `2`-PDPC splice;
* Subcase 5b: every layer has positive weight (`w_j > 0` for all `j`), forcing `w_j = 1` for all
  `j ≠ j₀` and allowing a `2`-PDPC splice across an `S`-only layer `L j₂` and `L (τ(t_{n-1}))`.

## Main declarations

* `Papers.arxiv_2402_11381.induction_case5`: Proposition 1.6, Case 5.

## Source correspondence

* `main.tex` (`\label{prop:inductionDPC}`, Case 5, lines 284–321).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section Helpers

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

private lemma all_mem_of_layerWeight_eq {n : ℕ} {s t : Fin n → V} {j₀ : ι}
    (hw_j₀ : layerWeight L s t j₀ = n) :
    ∀ i : Fin n, s i ∈ L j₀ ∨ t i ∈ L j₀ := by
  classical
  have hcard : (Finset.univ.filter fun i : Fin n ↦ s i ∈ L j₀ ∨ t i ∈ L j₀).card =
      Fintype.card (Fin n) := by
    rw [← layerWeight_def, hw_j₀, Fintype.card_fin]
  have huniv := Finset.eq_univ_of_card _ hcard
  intro i
  have hi : i ∈ Finset.univ.filter fun i : Fin n ↦ s i ∈ L j₀ ∨ t i ∈ L j₀ := by
    rw [huniv]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

private lemma layer_two_pdpc {V₁ V₂ : Set V} {j : ι}
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    {a₀ a₁ b₀ b₁ : V} (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (ha₀_L : a₀ ∈ L j) (ha₁_L : a₁ ∈ L j) (hb₀_L : b₀ ∈ L j) (hb₁_L : b₁ ∈ L j)
    (ha₀_V₁ : a₀ ∈ V₁) (ha₁_V₁ : a₁ ∈ V₁) (hb₀_V₂ : b₀ ∈ V₂) (hb₁_V₂ : b₁ ∈ V₂) :
    ∃ (P₀ : G.Walk a₀ b₀) (P₁ : G.Walk a₁ b₁),
      P₀.IsPath ∧ P₁.IsPath ∧ P₀.support.Disjoint P₁.support ∧
      (∀ w ∈ P₀.support, w ∈ L j) ∧ (∀ w ∈ P₁.support, w ∈ L j) ∧
      ∀ w ∈ L j, w ∈ P₀.support ∨ w ∈ P₁.support := by
  let s' : Fin 2 → V := fun k ↦ if k = 0 then a₀ else a₁
  let t' : Fin 2 → V := fun k ↦ if k = 0 then b₀ else b₁
  have hs'_inj : s'.Injective := fun k₁ k₂ hEq ↦ by
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · exact absurd hEq ha
    · exact absurd hEq.symm ha
    · rfl
  have ht'_inj : t'.Injective := fun k₁ k₂ hEq ↦ by
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · exact absurd hEq hb
    · exact absurd hEq.symm hb
    · rfl
  obtain ⟨P, hP_path, hP_disj, hP_sub, hP_cov⟩ := layer_pdpc_walks hcov hs'_inj ht'_inj
    (fun k ↦ by fin_cases k <;> assumption) (fun k ↦ by fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> assumption) (fun k ↦ by fin_cases k <;> assumption)
  refine ⟨(P 0).copy (by simp [s']) (by simp [t']), (P 1).copy (by simp [s']) (by simp [t']),
    by simpa using hP_path 0, by simpa using hP_path 1,
    by simpa using hP_disj (by decide : (0 : Fin 2) ≠ 1),
    fun w hw ↦ hP_sub 0 w (by simpa using hw), fun w hw ↦ hP_sub 1 w (by simpa using hw),
    fun w hw ↦ ?_⟩
  obtain ⟨k, hk⟩ := hP_cov w hw
  fin_cases k
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by simpa using hk)

private lemma j₀_pieces_disjoint {m : ℕ} {a₀ b₀ : Fin m → V}
    {Pbar : ∀ r : Fin m, G.Walk (a₀ r) (b₀ r)}
    (hPbar_disj : Pairwise fun r₁ r₂ ↦ (Pbar r₁).support.Disjoint (Pbar r₂).support)
    {r₁ : Fin m} {u₀ v_n v₀ z : V} {Q₁ : G.Walk (a₀ r₁) u₀} {Q₂ : G.Walk v₀ (b₀ r₁)}
    (hQ₁_vnz : Q₁.support.Disjoint [v_n, z]) (hQ₂_vnz : Q₂.support.Disjoint [v_n, z])
    (hPbar_r₁_supp : ∀ w, w ∈ (Pbar r₁).support ↔
      w ∈ Q₁.support ∨ w ∈ [v_n, z] ∨ w ∈ Q₂.support)
    {i₁ i₂ : Fin (m + 1)} (hne : i₁ ≠ i₂) {w : V}
    (h1 : (i₁ = Fin.last m ∧ w ∈ [v_n, z]) ∨
      (i₁ = r₁.castSucc ∧ (w ∈ Q₁.support ∨ w ∈ Q₂.support)) ∨
      (∃ r : Fin m, r ≠ r₁ ∧ i₁ = r.castSucc ∧ w ∈ (Pbar r).support))
    (h2 : (i₂ = Fin.last m ∧ w ∈ [v_n, z]) ∨
      (i₂ = r₁.castSucc ∧ (w ∈ Q₁.support ∨ w ∈ Q₂.support)) ∨
      (∃ r : Fin m, r ≠ r₁ ∧ i₂ = r.castSucc ∧ w ∈ (Pbar r).support)) : False := by
  rcases h1 with ⟨e1, hvn1⟩ | ⟨e1, hQ1⟩ | ⟨r, hr, e1, hPb1⟩ <;>
    rcases h2 with ⟨e2, hvn2⟩ | ⟨e2, hQ2⟩ | ⟨r', hr', e2, hPb2⟩
  · exact hne (e1.trans e2.symm)
  · exact hQ2.elim (fun h ↦ hQ₁_vnz h hvn1) (fun h ↦ hQ₂_vnz h hvn1)
  · exact hPbar_disj hr'.symm ((hPbar_r₁_supp w).mpr (Or.inr (Or.inl hvn1))) hPb2
  · exact hQ1.elim (fun h ↦ hQ₁_vnz h hvn2) (fun h ↦ hQ₂_vnz h hvn2)
  · exact hne (e1.trans e2.symm)
  · exact hPbar_disj hr'.symm
      ((hPbar_r₁_supp w).mpr (hQ1.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))) hPb2
  · exact hPbar_disj hr hPb1 ((hPbar_r₁_supp w).mpr (Or.inr (Or.inl hvn2)))
  · exact hPbar_disj hr hPb1
      ((hPbar_r₁_supp w).mpr (hQ2.elim Or.inl (fun h ↦ Or.inr (Or.inr h))))
  · exact hPbar_disj (fun hEq ↦ hne (e1.trans ((congrArg Fin.castSucc hEq).trans e2.symm)))
      hPb1 hPb2

private lemma subcase5b_structure {ℓ m : ℕ} {L : Fin ℓ → Set V} (hw : IsWeld G L)
    {S T : Fin (m + 1) → V} {j₀ : Fin ℓ}
    (h_all_j₀ : ∀ i : Fin (m + 1), S i ∈ L j₀ ∨ T i ∈ L j₀)
    (hℓ : m + 1 + 1 ≤ ℓ) (hall_pos : ∀ j : Fin ℓ, 0 < layerWeight L S T j) :
    (∀ j : Fin ℓ, j ≠ j₀ → ∃! i : Fin (m + 1), S i ∈ L j ∨ T i ∈ L j) ∧
    (∀ i : Fin (m + 1), S i ∈ L j₀ ↔ T i ∉ L j₀) := by
  classical
  let Aj : Fin ℓ → Finset (Fin (m + 1)) := fun j ↦
    Finset.univ.filter fun i : Fin (m + 1) ↦ S i ∈ L j ∨ T i ∈ L j
  have hAj_disj : Set.PairwiseDisjoint (Finset.univ.erase j₀ : Set (Fin ℓ)) Aj := by
    intro j₁ hj₁ j₂ hj₂ hne
    have hj₁_ne : j₁ ≠ j₀ := Finset.ne_of_mem_erase (Finset.mem_coe.mp hj₁)
    have hj₂_ne : j₂ ≠ j₀ := Finset.ne_of_mem_erase (Finset.mem_coe.mp hj₂)
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    rcases h_all_j₀ i with hSi | hTi
    · exact hne (hw.mem_inj (h1.resolve_left fun h ↦ hj₁_ne (hw.mem_inj h hSi))
        (h2.resolve_left fun h ↦ hj₂_ne (hw.mem_inj h hSi)))
    · exact hne (hw.mem_inj (h1.resolve_right fun h ↦ hj₁_ne (hw.mem_inj h hTi))
        (h2.resolve_right fun h ↦ hj₂_ne (hw.mem_inj h hTi)))
  have hcard_biUnion : ((Finset.univ.erase j₀).biUnion Aj).card =
      ∑ j ∈ Finset.univ.erase j₀, (Aj j).card := Finset.card_biUnion hAj_disj
  have hsum_le : ∑ j ∈ Finset.univ.erase j₀, (Aj j).card ≤ m + 1 := by
    rw [← hcard_biUnion]
    exact (Finset.card_le_univ _).trans (by simp)
  have hcard_erase : m + 1 ≤ (Finset.univ.erase j₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hge_one : ∀ j ∈ Finset.univ.erase j₀, 1 ≤ (Aj j).card := fun j _ ↦ hall_pos j
  have hsum_ge : (Finset.univ.erase j₀).card ≤ ∑ j ∈ Finset.univ.erase j₀, (Aj j).card := by
    simpa using Finset.card_nsmul_le_sum (Finset.univ.erase j₀) (fun j ↦ (Aj j).card) 1 hge_one
  have hsum_eq : ∑ j ∈ Finset.univ.erase j₀, (Aj j).card = m + 1 := by omega
  have hcard_erase_eq : (Finset.univ.erase j₀).card = m + 1 := by omega
  have huniq : ∀ j : Fin ℓ, j ≠ j₀ → ∃! i : Fin (m + 1), S i ∈ L j ∨ T i ∈ L j := by
    intro j hj
    have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hsplit : (Aj j).card + ∑ k ∈ (Finset.univ.erase j₀).erase j, (Aj k).card = m + 1 :=
      (Finset.add_sum_erase (Finset.univ.erase j₀) (fun k ↦ (Aj k).card) hj_mem).trans hsum_eq
    have hrest_ge : ((Finset.univ.erase j₀).erase j).card ≤
        ∑ k ∈ (Finset.univ.erase j₀).erase j, (Aj k).card := by
      simpa using Finset.card_nsmul_le_sum ((Finset.univ.erase j₀).erase j)
        (fun k ↦ (Aj k).card) 1 (fun k hk ↦ hge_one k (Finset.mem_of_mem_erase hk))
    have hrest_card : ((Finset.univ.erase j₀).erase j).card = m := by
      rw [Finset.card_erase_of_mem hj_mem, hcard_erase_eq]; omega
    have hpos : 1 ≤ (Aj j).card := hall_pos j
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (Aj j).card = 1 by omega)
    have hi_mem : i ∈ Aj j := by rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi_mem).2, fun k hk ↦ ?_⟩
    have hk_mem : k ∈ Aj j := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    exact Finset.mem_singleton.mp (hi ▸ hk_mem)
  have hbiUnion_univ : (Finset.univ.erase j₀).biUnion Aj = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard_biUnion, hsum_eq, Fintype.card_fin])
  refine ⟨huniq, fun i ↦ ⟨fun hSi hTi ↦ ?_, fun hTi ↦ (h_all_j₀ i).resolve_right hTi⟩⟩
  have hi_mem : i ∈ (Finset.univ.erase j₀).biUnion Aj := by
    rw [hbiUnion_univ]; exact Finset.mem_univ i
  obtain ⟨j, hj_mem, hi_j⟩ := Finset.mem_biUnion.mp hi_mem
  have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj_mem
  rcases (Finset.mem_filter.mp hi_j).2 with hSij | hTij
  · exact hj_ne (hw.mem_inj hSij hSi)
  · exact hj_ne (hw.mem_inj hTij hTi)

private lemma layer_pdpc_other_layer (hw : IsWeld G L) {V₁ V₂ : Set V}
    {j j₀ jn : ι} (hj_ne : j ≠ j₀) {m : ℕ}
    (hcov : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    {S T : Fin (m + 1) → V} (hS_inj : S.Injective) (hT_inj : T.Injective)
    (hS_V₁ : ∀ i, S i ∈ V₁) (hT_V₂ : ∀ i, T i ∈ V₂)
    (h_all_j₀ : ∀ i, S i ∈ L j₀ ∨ T i ∈ L j₀)
    (hSn_mem : S (Fin.last m) ∈ L j₀) (hTn_jn : T (Fin.last m) ∈ L jn)
    (hw_pos : 0 < layerWeight L S T j) (hw_le : layerWeight L S T j ≤ m)
    {I : Finset (Fin (m + 1))}
    (hI_def : ∀ i, i ∈ I ↔ i ≠ Fin.last m ∧ hw.layerIndex (S i) ≠ hw.layerIndex (T i))
    {v u : Fin (m + 1) → V} {u_n : V}
    (hv_mem : ∀ i ∈ I, v i ∈ L (hw.layerIndex (S i)) ∧ v i ∈ V₂)
    (hu_mem : ∀ i ∈ I, u i ∈ L (hw.layerIndex (T i))) (hu_V₁ : ∀ i ∈ I, u i ∈ V₁)
    (hv_T : ∀ i ∈ I, ∀ r, v i ≠ T r) (hu_S : ∀ i ∈ I, ∀ r, u i ≠ S r)
    (hv_inj : Set.InjOn v I) (hu_inj : Set.InjOn u I)
    (hun_L : u_n ∈ L jn) (hun_V₁ : u_n ∈ V₁)
    (hun_ne_S : ∀ i, u_n ≠ S i) (hun_ne_u : ∀ i ∈ I, u_n ≠ u i)
    {A : Finset (Fin (m + 1))} (hA : ∀ i, i ∈ A ↔ S i ∈ L j ∨ T i ∈ L j)
    {a b : Fin (m + 1) → V}
    (ha_S : ∀ i, S i ∈ L j → a i = S i)
    (ha_last : S (Fin.last m) ∉ L j → a (Fin.last m) = u_n)
    (ha_u : ∀ i, S i ∉ L j → i ≠ Fin.last m → a i = u i)
    (hb_T : ∀ i, T i ∈ L j → b i = T i) (hb_v : ∀ i, T i ∉ L j → b i = v i) :
    ∃ Q : ∀ i : Fin (m + 1), i ∈ A → G.Walk (a i) (b i),
      (∀ i (hi : i ∈ A), (Q i hi).IsPath) ∧
      (∀ i₁ (hi₁ : i₁ ∈ A) i₂ (hi₂ : i₂ ∈ A), i₁ ≠ i₂ →
        (Q i₁ hi₁).support.Disjoint (Q i₂ hi₂).support) ∧
      (∀ i (hi : i ∈ A), ∀ w ∈ (Q i hi).support, w ∈ L j) ∧
      (∀ w ∈ L j, ∃ i, ∃ hi : i ∈ A, w ∈ (Q i hi).support) := by
  classical
  have hA_card : A.card = layerWeight L S T j := by
    rw [layerWeight_def]; congr 1; ext i; simp [hA]
  have hI_S : ∀ {i}, i ∈ A → S i ∉ L j → i ≠ Fin.last m → i ∈ I := fun {i} hi hSi hne ↦ by
    have hTi : T i ∈ L j := ((hA i).mp hi).resolve_left hSi
    have hSi₀ : S i ∈ L j₀ := (h_all_j₀ i).resolve_right fun h ↦ hj_ne (hw.mem_inj hTi h)
    exact (hI_def i).mpr ⟨hne, fun hEq ↦ hj_ne ((hw.layerIndex_eq_iff.mpr hTi).symm.trans
      (hEq.symm.trans (hw.layerIndex_eq_iff.mpr hSi₀)))⟩
  have hI_T : ∀ {i}, i ∈ A → T i ∉ L j → i ∈ I := fun {i} hi hTi ↦ by
    have hSi : S i ∈ L j := ((hA i).mp hi).resolve_right hTi
    have hSi_not₀ : S i ∉ L j₀ := fun h ↦ hj_ne (hw.mem_inj hSi h)
    have hTi₀ : T i ∈ L j₀ := (h_all_j₀ i).resolve_left hSi_not₀
    exact (hI_def i).mpr ⟨fun hEq ↦ hSi_not₀ (hEq ▸ hSn_mem), fun hEq ↦
      hj_ne ((hw.layerIndex_eq_iff.mpr hSi).symm.trans (hEq.trans (hw.layerIndex_eq_iff.mpr hTi₀)))⟩
  refine layer_pdpc_on_finset A (hcov A.card (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' : i₁ ∈ A := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ A := Finset.mem_coe.mp hi₂
    by_cases h1 : S i₁ ∈ L j <;> by_cases h2 : S i₂ ∈ L j
    · rw [ha_S _ h1, ha_S _ h2] at hEq; exact hS_inj hEq
    · rw [ha_S _ h1] at hEq
      by_cases hl : i₂ = Fin.last m
      · rw [hl, ha_last (hl ▸ h2)] at hEq; exact absurd hEq.symm (hun_ne_S i₁)
      · rw [ha_u _ h2 hl] at hEq; exact absurd hEq.symm (hu_S i₂ (hI_S hi₂' h2 hl) i₁)
    · rw [ha_S _ h2] at hEq
      by_cases hl : i₁ = Fin.last m
      · rw [hl, ha_last (hl ▸ h1)] at hEq; exact absurd hEq (hun_ne_S i₂)
      · rw [ha_u _ h1 hl] at hEq; exact absurd hEq (hu_S i₁ (hI_S hi₁' h1 hl) i₂)
    · by_cases l1 : i₁ = Fin.last m <;> by_cases l2 : i₂ = Fin.last m
      · exact l1.trans l2.symm
      · rw [l1, ha_last (l1 ▸ h1), ha_u _ h2 l2] at hEq
        exact absurd hEq (hun_ne_u i₂ (hI_S hi₂' h2 l2))
      · rw [ha_u _ h1 l1, l2, ha_last (l2 ▸ h2)] at hEq
        exact absurd hEq.symm (hun_ne_u i₁ (hI_S hi₁' h1 l1))
      · rw [ha_u _ h1 l1, ha_u _ h2 l2] at hEq
        exact hu_inj (hI_S hi₁' h1 l1) (hI_S hi₂' h2 l2) hEq
  · intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' : i₁ ∈ A := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ A := Finset.mem_coe.mp hi₂
    by_cases h1 : T i₁ ∈ L j <;> by_cases h2 : T i₂ ∈ L j
    · rw [hb_T _ h1, hb_T _ h2] at hEq; exact hT_inj hEq
    · rw [hb_T _ h1, hb_v _ h2] at hEq; exact absurd hEq.symm (hv_T i₂ (hI_T hi₂' h2) i₁)
    · rw [hb_v _ h1, hb_T _ h2] at hEq; exact absurd hEq (hv_T i₁ (hI_T hi₁' h1) i₂)
    · rw [hb_v _ h1, hb_v _ h2] at hEq; exact hv_inj (hI_T hi₁' h1) (hI_T hi₂' h2) hEq
  · intro i hi
    by_cases hSi : S i ∈ L j
    · rwa [ha_S _ hSi]
    · have hTi : T i ∈ L j := ((hA i).mp hi).resolve_left hSi
      by_cases hl : i = Fin.last m
      · subst hl; rw [ha_last hSi]; exact (hw.mem_inj hTi hTn_jn).symm ▸ hun_L
      · rw [ha_u _ hSi hl]
        simpa [hw.layerIndex_eq_iff.mpr hTi] using hu_mem i (hI_S hi hSi hl)
  · intro i hi
    by_cases hTi : T i ∈ L j
    · rwa [hb_T _ hTi]
    · rw [hb_v _ hTi]
      have hSi : S i ∈ L j := ((hA i).mp hi).resolve_right hTi
      simpa [hw.layerIndex_eq_iff.mpr hSi] using (hv_mem i (hI_T hi hTi)).1
  · intro i hi
    by_cases hSi : S i ∈ L j
    · rw [ha_S _ hSi]; exact hS_V₁ i
    · by_cases hl : i = Fin.last m
      · subst hl; rw [ha_last hSi]; exact hun_V₁
      · rw [ha_u _ hSi hl]; exact hu_V₁ i (hI_S hi hSi hl)
  · intro i hi
    by_cases hTi : T i ∈ L j
    · rw [hb_T _ hTi]; exact hT_V₂ i
    · rw [hb_v _ hTi]; exact (hv_mem i (hI_T hi hTi)).2

end Helpers

section Case5

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

private theorem induction_case5_dir (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : n + 1 ≤ ℓ)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 4 * n - 2 ≤ (L j).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hw_j₀ : layerWeight L s t j₀ = n)
    (ht_not : ∃ i, t i ∉ L j₀)
    (hT_two : ∃ p₁ p₂ : Fin n, p₁ ≠ p₂ ∧ t p₁ ∈ L j₀ ∧ t p₂ ∈ L j₀)
    (hw_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ n - 1) :
    G.HasPairedPathCover s t := by
  classical
  have hfin : Finite V := hw.finite_of_layers_pdpc hlayers
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨_, hcov, hlace, heq_ex, hhalf⟩ := layer_bipartite_data hbip (by omega) hlayers
    (fun j ↦ by have := hcard j; omega)
  have hV₁_card : ∀ j : Fin ℓ, 2 * m + 1 ≤ (L j ∩ V₁).ncard := fun j ↦ by
    have h1 := (hhalf j).2; have h2 := hcard j; omega
  have hV₂_card : ∀ j : Fin ℓ, 2 * m + 1 ≤ (L j ∩ V₂).ncard := fun j ↦ by
    have h1 := (hhalf j).1; have h2 := hV₁_card j; omega
  obtain ⟨i_out, hi_out⟩ := ht_not
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap i_out (Fin.last m)
  refine hasPairedPathCover_of_perm e ?_
  let S : Fin (m + 1) → V := s ∘ e
  let T : Fin (m + 1) → V := t ∘ e
  have hS_inj : S.Injective := hs_inj.comp e.injective
  have hT_inj : T.Injective := ht_inj.comp e.injective
  have hS_V₁ : ∀ i, S i ∈ V₁ := fun i ↦ hs_V₁ (e i)
  have hT_V₂ : ∀ i, T i ∈ V₂ := fun i ↦ ht_V₂ (e i)
  have hST : ∀ i r, S i ≠ T r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hS_V₁ i) (hEq ▸ hT_V₂ r)
  have hw_eq : ∀ j : Fin ℓ, layerWeight L S T j = layerWeight L s t j :=
    layerWeight_comp_equiv L s t e
  have hw_j₀' : layerWeight L S T j₀ = m + 1 := by rw [hw_eq, hw_j₀]
  have hw_other' : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L S T j ≤ m := fun j hj ↦ by
    rw [hw_eq]; simpa using hw_other j hj
  have h_all_j₀ : ∀ i : Fin (m + 1), S i ∈ L j₀ ∨ T i ∈ L j₀ :=
    all_mem_of_layerWeight_eq hw_j₀'
  have hTn_not : T (Fin.last m) ∉ L j₀ := by simpa [T, e] using hi_out
  have hSn_mem : S (Fin.last m) ∈ L j₀ := (h_all_j₀ (Fin.last m)).resolve_right hTn_not
  have hT_two_cast : ∃ p₁ p₂ : Fin m, p₁ ≠ p₂ ∧ T p₁.castSucc ∈ L j₀ ∧ T p₂.castSucc ∈ L j₀ := by
    obtain ⟨q₁, q₂, hq_ne, hq₁, hq₂⟩ := hT_two
    have hc : ∀ q : Fin (m + 1), t q ∈ L j₀ → ∃ r : Fin m, r.castSucc = e.symm q := fun q hq ↦ by
      cases h : e.symm q using Fin.lastCases with
      | last =>
        have hq' : e (Fin.last m) = q := by rw [← h, Equiv.apply_symm_apply]
        exact absurd (by simpa [T, hq'] using hq) hTn_not
      | cast r => exact ⟨r, rfl⟩
    obtain ⟨p₁, hp₁⟩ := hc q₁ hq₁
    obtain ⟨p₂, hp₂⟩ := hc q₂ hq₂
    refine ⟨p₁, p₂, fun hEq ↦ hq_ne (e.symm.injective (hp₁.symm.trans (hEq ▸ hp₂))), ?_, ?_⟩
    · simpa [T, hp₁] using hq₁
    · simpa [T, hp₂] using hq₂
  let I : Finset (Fin (m + 1)) :=
    (Finset.univ.filter fun i : Fin (m + 1) ↦
      hw.layerIndex (S i) ≠ hw.layerIndex (T i)).erase (Fin.last m)
  have hI_def : ∀ i : Fin (m + 1),
      i ∈ I ↔ i ≠ Fin.last m ∧ hw.layerIndex (S i) ≠ hw.layerIndex (T i) := fun i ↦ by simp [I]
  have hbound : ∀ i ∈ I, layerWeight L S T (hw.layerIndex (S i)) +
      layerWeight L S T (hw.layerIndex (T i)) ≤ (L (hw.layerIndex (S i)) ∩ V₂).ncard + 1 := by
    intro i hi
    have hdiff := ((hI_def i).mp hi).2
    have hV2 := hV₂_card (hw.layerIndex (S i))
    rcases h_all_j₀ i with hSi | hTi
    · have hsj : hw.layerIndex (S i) = j₀ := hw.layerIndex_eq_iff.mpr hSi
      have h1 : layerWeight L S T (hw.layerIndex (S i)) = m + 1 := by rw [hsj, hw_j₀']
      have h2 := hw_other' _ (fun h ↦ hdiff (hsj.trans h.symm))
      omega
    · have htj : hw.layerIndex (T i) = j₀ := hw.layerIndex_eq_iff.mpr hTi
      have h1 := hw_other' _ (fun h ↦ hdiff (h.trans htj.symm))
      have h2 : layerWeight L S T (hw.layerIndex (T i)) = m + 1 := by rw [htj, hw_j₀']
      omega
  obtain ⟨v, u, hv_mem, hu_eq, hv_T, hu_S, hv_inj, hu_inj⟩ :=
    exists_cross_layer_matching hw I (fun i hi ↦ ((hI_def i).mp hi).2) hbound
  have hu_mem : ∀ i ∈ I, u i ∈ L (hw.layerIndex (T i)) := fun i hi ↦ by
    rw [hu_eq i hi]; exact hw.layerNeighbor_mem _ _
  have hadj_vu : ∀ i ∈ I, G.Adj (v i) (u i) := fun i hi ↦ by
    rw [hu_eq i hi]
    exact hw.adj_layerNeighbor
      (by rw [hw.layerIndex_eq_iff.mpr (hv_mem i hi).1]; exact ((hI_def i).mp hi).2.symm)
  have hu_V₁ : ∀ i ∈ I, u i ∈ V₁ := fun i hi ↦ hbip.mem_of_mem_adj' (hv_mem i hi).2 (hadj_vu i hi)
  let a₀ : Fin m → V := fun r ↦ if S r.castSucc ∈ L j₀ then S r.castSucc else u r.castSucc
  let b₀ : Fin m → V := fun r ↦ if T r.castSucc ∈ L j₀ then T r.castSucc else v r.castSucc
  have hI_not_S : ∀ {r : Fin m}, S r.castSucc ∉ L j₀ → r.castSucc ∈ I := fun {r} hSr ↦ by
    have hTr : T r.castSucc ∈ L j₀ := (h_all_j₀ r.castSucc).resolve_left hSr
    exact (hI_def r.castSucc).mpr ⟨Fin.castSucc_ne_last r, fun hEq ↦
      hSr (hw.layerIndex_eq_iff.mp (hEq.trans (hw.layerIndex_eq_iff.mpr hTr)))⟩
  have hI_not_T : ∀ {r : Fin m}, T r.castSucc ∉ L j₀ → r.castSucc ∈ I := fun {r} hTr ↦ by
    have hSr : S r.castSucc ∈ L j₀ := (h_all_j₀ r.castSucc).resolve_right hTr
    exact (hI_def r.castSucc).mpr ⟨Fin.castSucc_ne_last r, fun hEq ↦
      hTr (hw.layerIndex_eq_iff.mp (hEq.symm.trans (hw.layerIndex_eq_iff.mpr hSr)))⟩
  have ha₀_inj : a₀.Injective := fun r₁ r₂ hEq ↦ by
    by_cases h1 : S r₁.castSucc ∈ L j₀ <;> by_cases h2 : S r₂.castSucc ∈ L j₀ <;>
      simp only [a₀, h1, h2, ↓reduceIte] at hEq
    · exact Fin.castSucc_injective m (hS_inj hEq)
    · exact absurd hEq.symm (hu_S r₂.castSucc (hI_not_S h2) r₁.castSucc)
    · exact absurd hEq (hu_S r₁.castSucc (hI_not_S h1) r₂.castSucc)
    · exact Fin.castSucc_injective m (hu_inj (hI_not_S h1) (hI_not_S h2) hEq)
  have hb₀_inj : b₀.Injective := fun r₁ r₂ hEq ↦ by
    by_cases h1 : T r₁.castSucc ∈ L j₀ <;> by_cases h2 : T r₂.castSucc ∈ L j₀ <;>
      simp only [b₀, h1, h2, ↓reduceIte] at hEq
    · exact Fin.castSucc_injective m (hT_inj hEq)
    · exact absurd hEq.symm (hv_T r₂.castSucc (hI_not_T h2) r₁.castSucc)
    · exact absurd hEq (hv_T r₁.castSucc (hI_not_T h1) r₂.castSucc)
    · exact Fin.castSucc_injective m (hv_inj (hI_not_T h1) (hI_not_T h2) hEq)
  have ha₀_mem : ∀ r, a₀ r ∈ L j₀ := fun r ↦ by
    by_cases hSr : S r.castSucc ∈ L j₀
    · simp [a₀, hSr]
    · simp only [a₀, hSr, ↓reduceIte]
      have hTr : T r.castSucc ∈ L j₀ := (h_all_j₀ r.castSucc).resolve_left hSr
      simpa [hw.layerIndex_eq_iff.mpr hTr] using hu_mem r.castSucc (hI_not_S hSr)
  have hb₀_mem : ∀ r, b₀ r ∈ L j₀ := fun r ↦ by
    by_cases hTr : T r.castSucc ∈ L j₀
    · simp [b₀, hTr]
    · simp only [b₀, hTr, ↓reduceIte]
      have hSr : S r.castSucc ∈ L j₀ := (h_all_j₀ r.castSucc).resolve_right hTr
      simpa [hw.layerIndex_eq_iff.mpr hSr] using (hv_mem r.castSucc (hI_not_T hTr)).1
  have ha₀_V₁ : ∀ r, a₀ r ∈ V₁ := fun r ↦ by
    by_cases hSr : S r.castSucc ∈ L j₀
    · simp [a₀, hSr, hS_V₁]
    · simp only [a₀, hSr, ↓reduceIte]; exact hu_V₁ r.castSucc (hI_not_S hSr)
  have hb₀_V₂ : ∀ r, b₀ r ∈ V₂ := fun r ↦ by
    by_cases hTr : T r.castSucc ∈ L j₀
    · simp [b₀, hTr, hT_V₂]
    · simp only [b₀, hTr, ↓reduceIte]; exact (hv_mem r.castSucc (hI_not_T hTr)).2
  obtain ⟨Pbar, hPbar_path, hPbar_disj, hPbar_sub, hPbar_cov⟩ :=
    layer_pdpc_walks (hcov j₀ m (by omega) le_rfl) ha₀_inj hb₀_inj ha₀_mem hb₀_mem ha₀_V₁ hb₀_V₂
  obtain ⟨r₁, hSn_supp⟩ := hPbar_cov (S (Fin.last m)) hSn_mem
  have hSn_ne_a₀ : S (Fin.last m) ≠ a₀ r₁ := by
    by_cases hSr : S r₁.castSucc ∈ L j₀
    · simp only [a₀, hSr, ↓reduceIte]; exact fun hEq ↦ (Fin.castSucc_ne_last r₁) (hS_inj hEq).symm
    · simp only [a₀, hSr, ↓reduceIte]; exact (hu_S r₁.castSucc (hI_not_S hSr) (Fin.last m)).symm
  have hSn_ne_b₀ : S (Fin.last m) ≠ b₀ r₁ := fun hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hS_V₁ (Fin.last m)) (hEq ▸ hb₀_V₂ r₁)
  obtain ⟨u₀, v_n, v₀, Q₁, Q₂, -, hvnSn, -, hu₀_V₁, hvn_V₂, hv₀_V₂, hQ₁_path, hQ₂_path,
      hQ₁Q₂_disj, hQ₁_vnz, hQ₂_vnz, hPbar_r₁_supp⟩ :=
    split_path_at_black_interior hbip (ha₀_V₁ r₁) (hS_V₁ (Fin.last m)) (hPbar_path r₁)
      hSn_supp hSn_ne_a₀ hSn_ne_b₀
  have hQ₁_sub : ∀ w ∈ Q₁.support, w ∈ L j₀ := fun w hw' ↦
    hPbar_sub r₁ w ((hPbar_r₁_supp w).mpr (Or.inl hw'))
  have hQ₂_sub : ∀ w ∈ Q₂.support, w ∈ L j₀ := fun w hw' ↦
    hPbar_sub r₁ w ((hPbar_r₁_supp w).mpr (Or.inr (Or.inr hw')))
  have hu₀_L : u₀ ∈ L j₀ := hQ₁_sub u₀ (Walk.end_mem_support Q₁)
  have hvn_L : v_n ∈ L j₀ :=
    hPbar_sub r₁ v_n ((hPbar_r₁_supp v_n).mpr (Or.inr (Or.inl (by simp))))
  have hv₀_L : v₀ ∈ L j₀ := hQ₂_sub v₀ (Walk.start_mem_support Q₂)
  have hv₀_ne_vn : v₀ ≠ v_n := fun hEq ↦ hQ₂_vnz (Walk.start_mem_support Q₂) (by simp [hEq])
  let E_n : G.Walk (S (Fin.last m)) v_n := edgeWalk hvnSn.symm
  have hE_n_supp : ∀ w, w ∈ E_n.support ↔ w ∈ [v_n, S (Fin.last m)] := fun w ↦ by
    simp [E_n, or_comm]
  have hE_n_sub : ∀ w ∈ E_n.support, w ∈ L j₀ := fun w hwE ↦ by
    rw [hE_n_supp] at hwE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwE
    rcases hwE with rfl | rfl
    exacts [hvn_L, hSn_mem]
  let jn : Fin ℓ := hw.layerIndex (T (Fin.last m))
  have hjn_ne_j₀ : jn ≠ j₀ := fun hEq ↦ hTn_not (hEq ▸ hw.mem_layerIndex (T (Fin.last m)))
  by_cases hzero : ∃ je : Fin ℓ, layerWeight L S T je = 0
  · -- Subcase 5a: some layer `L je` has weight 0.
    obtain ⟨je, hje_zero⟩ := hzero
    have hje_empty : ∀ i : Fin (m + 1), S i ∉ L je ∧ T i ∉ L je := fun i ↦ by
      have hfilt : (Finset.univ.filter fun r : Fin (m + 1) ↦ S r ∈ L je ∨ T r ∈ L je) = ∅ :=
        Finset.card_eq_zero.mp hje_zero
      have hnot : i ∉ Finset.univ.filter fun r : Fin (m + 1) ↦ S r ∈ L je ∨ T r ∈ L je := by
        rw [hfilt]; exact Finset.notMem_empty i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] using hnot
    have hje_ne_j₀ : je ≠ j₀ := fun hEq ↦ (hje_empty (Fin.last m)).1 (hEq ▸ hSn_mem)
    have hjn_ne_je : jn ≠ je := fun hEq ↦
      (hje_empty (Fin.last m)).2 (hEq ▸ hw.mem_layerIndex (T (Fin.last m)))
    let u₀' : V := hw.layerNeighbor u₀ je
    let v₀' : V := hw.layerNeighbor v₀ je
    let v_n' : V := hw.layerNeighbor v_n je
    have hadj_u₀ : G.Adj u₀ u₀' :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hu₀_L]; exact hje_ne_j₀)
    have hadj_v₀ : G.Adj v₀ v₀' :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hv₀_L]; exact hje_ne_j₀)
    have hadj_vn : G.Adj v_n v_n' :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hvn_L]; exact hje_ne_j₀)
    have hv₀'_ne_vn' : v₀' ≠ v_n' := fun hEq ↦
      hv₀_ne_vn ((hw.layerNeighbor_eq_layerNeighbor_iff hv₀_L hvn_L).mp hEq)
    let Aj : Fin ℓ → Finset (Fin (m + 1)) := fun j ↦
      Finset.univ.filter fun i : Fin (m + 1) ↦ S i ∈ L j ∨ T i ∈ L j
    let Sjn_idx : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ S i ∈ L jn
    let Ujn_idx : Finset (Fin (m + 1)) := I.filter fun i ↦ T i ∈ L jn
    let F : Finset V := (Sjn_idx.image S ∪ Ujn_idx.image u) ∪ {hw.layerNeighbor u₀' jn}
    have hlast_Aj : Fin.last m ∈ Aj jn :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hw.mem_layerIndex (T (Fin.last m)))⟩
    have hF_lt : (F : Set V).ncard < (L jn ∩ V₁).ncard := by
      rw [Set.ncard_coe_finset]
      have hdisj_SU : Disjoint Sjn_idx Ujn_idx := Finset.disjoint_left.mpr fun i hiS hiU ↦
        ((hI_def i).mp (Finset.mem_filter.mp hiU).1).2
          ((hw.layerIndex_eq_iff.mpr (Finset.mem_filter.mp hiS).2).trans
            (hw.layerIndex_eq_iff.mpr (Finset.mem_filter.mp hiU).2).symm)
      have hsub_SU : Sjn_idx ∪ Ujn_idx ⊆ (Aj jn).erase (Fin.last m) := fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_filter]
        rcases Finset.mem_union.mp hi with hiS | hiU
        · have hSi := (Finset.mem_filter.mp hiS).2
          exact ⟨fun hEq ↦ hjn_ne_j₀ (hw.mem_inj (hEq ▸ hSi) hSn_mem),
            Finset.mem_univ i, Or.inl hSi⟩
        · exact ⟨((hI_def i).mp (Finset.mem_filter.mp hiU).1).1, Finset.mem_univ i,
            Or.inr (Finset.mem_filter.mp hiU).2⟩
      have hsum_le : Sjn_idx.card + Ujn_idx.card + 1 ≤ m := by
        calc Sjn_idx.card + Ujn_idx.card + 1
            = (Sjn_idx ∪ Ujn_idx).card + 1 := by rw [Finset.card_union_of_disjoint hdisj_SU]
          _ ≤ ((Aj jn).erase (Fin.last m)).card + 1 :=
            Nat.add_le_add_right (Finset.card_le_card hsub_SU) 1
          _ = (Aj jn).card := Finset.card_erase_add_one hlast_Aj
          _ ≤ m := hw_other' jn hjn_ne_j₀
      have hF_card : F.card ≤ Sjn_idx.card + Ujn_idx.card + 1 := by
        calc F.card
            ≤ (Sjn_idx.image S ∪ Ujn_idx.image u).card +
                ({hw.layerNeighbor u₀' jn} : Finset V).card := Finset.card_union_le _ _
          _ ≤ (Sjn_idx.image S).card + (Ujn_idx.image u).card + 1 := by
              rw [Finset.card_singleton]; exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ ≤ Sjn_idx.card + Ujn_idx.card + 1 :=
              Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
      have hcard_jn := hV₁_card jn
      omega
    obtain ⟨u_n, ⟨hun_L, hun_V₁⟩, hun_notF⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hF_lt
    have hun_not : u_n ∉ F := by simpa using hun_notF
    let u_n' : V := hw.layerNeighbor u_n je
    have hadj_un : G.Adj u_n u_n' :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hun_L]; exact hjn_ne_je.symm)
    have hu₀'_ne_un' : u₀' ≠ u_n' := fun hEq ↦ hun_not <| Finset.mem_union_right _ <|
      Finset.mem_singleton.mpr <| by
        have hback := congrArg (fun x ↦ hw.layerNeighbor x jn) hEq
        dsimp only [u_n'] at hback
        rw [hw.layerNeighbor_layerNeighbor_of_mem je hun_L] at hback
        exact hback.symm
    have hun_ne_S : ∀ i : Fin (m + 1), u_n ≠ S i := fun i hEq ↦ hun_not <|
      Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq ▸ hun_L⟩, hEq.symm⟩
    have hun_ne_u : ∀ i ∈ I, u_n ≠ u i := fun i hi hEq ↦ hun_not <|
      Finset.mem_union_left _ <| Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨hi,
          hw.layerIndex_eq_iff.mp (hw.mem_inj (hEq ▸ hun_L) (hu_mem i hi)).symm⟩, hEq.symm⟩
    obtain ⟨Qe₀, Qe₁, hQe₀_path, hQe₁_path, hQe_disj, hQe₀_sub, hQe₁_sub, hQe_cov⟩ :=
      layer_two_pdpc (hcov je 2 (by omega) hm) hv₀'_ne_vn' hu₀'_ne_un'
        (hw.layerNeighbor_mem v₀ je) (hw.layerNeighbor_mem v_n je)
        (hw.layerNeighbor_mem u₀ je) (hw.layerNeighbor_mem u_n je)
        (hbip.mem_of_mem_adj' hv₀_V₂ hadj_v₀) (hbip.mem_of_mem_adj' hvn_V₂ hadj_vn)
        (hbip.mem_of_mem_adj hu₀_V₁ hadj_u₀) (hbip.mem_of_mem_adj hun_V₁ hadj_un)
    let J_other : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ j ≠ j₀ ∧ 0 < (Aj j).card
    have hJ_other_ne_je : ∀ j ∈ J_other, j ≠ je := fun j hj hEq ↦ by
      have hpos : 0 < (Aj j).card := (Finset.mem_filter.mp hj).2.2
      rw [hEq] at hpos; exact Nat.ne_of_gt hpos hje_zero
    let uFull : Fin (m + 1) → V := fun i ↦ if i = Fin.last m then u_n else u i
    let aL : Fin ℓ → Fin (m + 1) → V := fun j i ↦ if S i ∈ L j then S i else uFull i
    let bL : Fin ℓ → Fin (m + 1) → V := fun j i ↦ if T i ∈ L j then T i else v i
    have hlayer_walks : ∀ j : Fin ℓ, j ∈ J_other →
        ∃ Q : ∀ i : Fin (m + 1), i ∈ Aj j → G.Walk (aL j i) (bL j i),
          (∀ i (hi : i ∈ Aj j), (Q i hi).IsPath) ∧
          (∀ i₁ (hi₁ : i₁ ∈ Aj j) i₂ (hi₂ : i₂ ∈ Aj j), i₁ ≠ i₂ →
            (Q i₁ hi₁).support.Disjoint (Q i₂ hi₂).support) ∧
          (∀ i (hi : i ∈ Aj j), ∀ w ∈ (Q i hi).support, w ∈ L j) ∧
          (∀ w ∈ L j, ∃ i, ∃ hi : i ∈ Aj j, w ∈ (Q i hi).support) := fun j hj ↦
      layer_pdpc_other_layer (m := m) hw (Finset.mem_filter.mp hj).2.1
        (fun k hk₁ hk₂ ↦ hcov j k hk₁ (by omega)) hS_inj hT_inj hS_V₁ hT_V₂
        h_all_j₀ hSn_mem (hw.mem_layerIndex (T (Fin.last m)))
        (Finset.mem_filter.mp hj).2.2 (hw_other' j (Finset.mem_filter.mp hj).2.1)
        hI_def hv_mem hu_mem hu_V₁ hv_T hu_S hv_inj hu_inj hun_L hun_V₁ hun_ne_S hun_ne_u
        (fun i ↦ by simp [Aj]) (fun i h ↦ by simp [aL, h]) (fun h ↦ by simp [aL, uFull, h])
        (fun i h hne ↦ by simp [aL, uFull, h, hne]) (fun i h ↦ by simp [bL, h])
        (fun i h ↦ by simp [bL, h])
    choose Q hQ_path hQ_disj hQ_sub hQ_cov using hlayer_walks
    have hjn_J : jn ∈ J_other :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn_ne_j₀, Finset.card_pos.mpr ⟨_, hlast_Aj⟩⟩
    have hSn_not_jn : S (Fin.last m) ∉ L jn := fun h ↦ hjn_ne_j₀ (hw.mem_inj h hSn_mem)
    let Q_last : G.Walk u_n (T (Fin.last m)) :=
      (Q jn hjn_J (Fin.last m) hlast_Aj).copy
        (by simp [aL, uFull, hSn_not_jn]) (by simp [bL, jn, hw.mem_layerIndex (T (Fin.last m))])
    let P_last : G.Walk (S (Fin.last m)) (T (Fin.last m)) :=
      glue3 E_n Qe₁ Q_last hadj_vn hadj_un.symm
    let M : ∀ r : Fin m, G.Walk (a₀ r) (b₀ r) := fun r ↦
      if hr : r = r₁ then
        (glue3 Q₁ Qe₀.reverse Q₂ hadj_u₀ hadj_v₀.symm).copy (by rw [hr]) (by rw [hr])
      else Pbar r
    have hM_path : ∀ r, (M r).IsPath := fun r ↦ by
      by_cases hr : r = r₁
      · simp only [M, hr, ↓reduceDIte, Walk.isPath_copy]
        refine isPath_glue3 hQ₁_path hQe₀_path.reverse hQ₂_path hadj_u₀ hadj_v₀.symm
          (hw.disjoint_support_of_layers hje_ne_j₀.symm hQ₁_sub fun w hw' ↦
            hQe₀_sub w (by simpa [Walk.support_reverse] using hw'))
          hQ₁Q₂_disj
          (hw.disjoint_support_of_layers hje_ne_j₀ (fun w hw' ↦
            hQe₀_sub w (by simpa [Walk.support_reverse] using hw')) hQ₂_sub)
      · simp only [M, hr, ↓reduceDIte]; exact hPbar_path r
    have hM_supp_eq : ∀ w, w ∈ (M r₁).support ↔
        w ∈ Q₁.support ∨ w ∈ Qe₀.support ∨ w ∈ Q₂.support := fun w ↦ by
      simp [M, Walk.support_reverse]
    have hM_supp_ne : ∀ r, r ≠ r₁ → ∀ w, w ∈ (M r).support ↔ w ∈ (Pbar r).support := fun r hr w ↦ by
      simp [M, hr]
    have hM_in_j₀_je : ∀ r w, w ∈ (M r).support → w ∈ L j₀ ∨ w ∈ L je := fun r w hwM ↦ by
      by_cases hr : r = r₁
      · rw [hr] at hwM
        rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3
        · exact Or.inl (hQ₁_sub w h1)
        · exact Or.inr (hQe₀_sub w h2)
        · exact Or.inl (hQ₂_sub w h3)
      · exact Or.inl (hPbar_sub r w ((hM_supp_ne r hr w).mp hwM))
    have hM_disj_other : ∀ r (j : Fin ℓ), j ∈ J_other → ∀ {c d : V} (q : G.Walk c d),
        (∀ w ∈ q.support, w ∈ L j) → (M r).support.Disjoint q.support := fun r j hj _ _ q hq ↦
      List.disjoint_left.mpr fun w hwM hwq ↦ (hM_in_j₀_je r w hwM).elim
        (fun h0 ↦ (Finset.mem_filter.mp hj).2.1 (hw.mem_inj (hq w hwq) h0))
        (fun he ↦ hJ_other_ne_je j hj (hw.mem_inj (hq w hwq) he))
    have ht_Aj : ∀ r : Fin m, r.castSucc ∈ Aj (hw.layerIndex (T r.castSucc)) := fun r ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hw.mem_layerIndex _)⟩
    have hs_Aj : ∀ r : Fin m, r.castSucc ∈ Aj (hw.layerIndex (S r.castSucc)) := fun r ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hw.mem_layerIndex _)⟩
    have ht_J : ∀ r : Fin m, T r.castSucc ∉ L j₀ → hw.layerIndex (T r.castSucc) ∈ J_other :=
      fun r hTr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hEq ↦ hTr (hEq ▸ hw.mem_layerIndex _), Finset.card_pos.mpr ⟨_, ht_Aj r⟩⟩
    have hs_J : ∀ r : Fin m, S r.castSucc ∉ L j₀ → hw.layerIndex (S r.castSucc) ∈ J_other :=
      fun r hSr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hEq ↦ hSr (hEq ▸ hw.mem_layerIndex _), Finset.card_pos.mpr ⟨_, hs_Aj r⟩⟩
    let P_cast : ∀ r : Fin m, G.Walk (S r.castSucc) (T r.castSucc) := fun r ↦
      if hSr : S r.castSucc ∈ L j₀ then
        if hTr : T r.castSucc ∈ L j₀ then
          (M r).copy (by simp [a₀, hSr]) (by simp [b₀, hTr])
        else
          have hSr_not : S r.castSucc ∉ L (hw.layerIndex (T r.castSucc)) := fun h ↦
            hTr (hw.mem_inj hSr h ▸ hw.mem_layerIndex _)
          glue2
            ((M r).copy (by simp [a₀, hSr]) (by simp [b₀, hTr]))
            ((Q _ (ht_J r hTr) r.castSucc (ht_Aj r)).copy
              (by simp [aL, uFull, hSr_not, Fin.castSucc_ne_last r])
              (by simp [bL, hw.mem_layerIndex (T r.castSucc)]))
            (hadj_vu r.castSucc (hI_not_T hTr))
      else
        have hTr_mem : T r.castSucc ∈ L j₀ := (h_all_j₀ r.castSucc).resolve_left hSr
        have hTr_not : T r.castSucc ∉ L (hw.layerIndex (S r.castSucc)) := fun h ↦
          hSr (hw.mem_inj hTr_mem h ▸ hw.mem_layerIndex _)
        glue2
          ((Q _ (hs_J r hSr) r.castSucc (hs_Aj r)).copy
            (by simp [aL, hw.mem_layerIndex (S r.castSucc)]) (by simp [bL, hTr_not]))
          ((M r).copy (by simp [a₀, hSr]) (by simp [b₀, hTr_mem]))
          (hadj_vu r.castSucc (hI_not_S hSr))
    let P : ∀ i : Fin (m + 1), G.Walk (S i) (T i) := fun i ↦ Fin.lastCases P_last P_cast i
    have hP_cast_supp : ∀ r w, w ∈ (P r.castSucc).support ↔
        w ∈ (M r).support ∨ ∃ (j : Fin ℓ) (hj : j ∈ J_other) (hr : r.castSucc ∈ Aj j),
          w ∈ (Q j hj r.castSucc hr).support := by
      intro r w
      simp only [P, Fin.lastCases_castSucc]
      by_cases hSr : S r.castSucc ∈ L j₀
      · by_cases hTr : T r.castSucc ∈ L j₀
        · simp only [P_cast, hSr, hTr, ↓reduceDIte, Walk.support_copy]
          refine ⟨Or.inl, fun h ↦ h.resolve_right ?_⟩
          rintro ⟨j, hj, hr, _⟩
          have hj_ne := (Finset.mem_filter.mp hj).2.1
          rcases (Finset.mem_filter.mp hr).2 with hS | hT
          · exact hj_ne (hw.mem_inj hS hSr)
          · exact hj_ne (hw.mem_inj hT hTr)
        · simp only [P_cast, hSr, hTr, ↓reduceDIte, mem_support_glue2, Walk.support_copy]
          refine ⟨fun h ↦ h.imp_right fun hQ ↦ ⟨_, ht_J r hTr, ht_Aj r, hQ⟩,
            fun h ↦ h.imp_right ?_⟩
          rintro ⟨j, hj, hr, hQ⟩
          have hj_ne := (Finset.mem_filter.mp hj).2.1
          have hTj : T r.castSucc ∈ L j :=
            (Finset.mem_filter.mp hr).2.resolve_left fun hS ↦ hj_ne (hw.mem_inj hS hSr)
          exact mem_support_of_layer_eq Q (hw.layerIndex_eq_iff.mpr hTj).symm hj _ hr _ hQ
      · simp only [P_cast, hSr, ↓reduceDIte, mem_support_glue2, Walk.support_copy]
        have hTr : T r.castSucc ∈ L j₀ := (h_all_j₀ r.castSucc).resolve_left hSr
        refine ⟨fun h ↦ h.elim (fun hQ ↦ Or.inr ⟨_, hs_J r hSr, hs_Aj r, hQ⟩) Or.inl,
          fun h ↦ h.elim Or.inr ?_⟩
        rintro ⟨j, hj, hr, hQ⟩
        have hj_ne := (Finset.mem_filter.mp hj).2.1
        have hSj : S r.castSucc ∈ L j :=
          (Finset.mem_filter.mp hr).2.resolve_right fun hT ↦ hj_ne (hw.mem_inj hT hTr)
        exact Or.inl (mem_support_of_layer_eq Q (hw.layerIndex_eq_iff.mpr hSj).symm hj _ hr _ hQ)
    let J : Finset (Fin ℓ) := insert j₀ (insert je J_other)
    have hP_sub : ∀ i w, w ∈ (P i).support → w ∈ ⋃ j ∈ (J : Set (Fin ℓ)), L j := by
      intro i w hwP
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue3, Q_last,
          Walk.support_copy] at hwP
        rcases hwP with h1 | h2 | h3
        · exact Set.mem_biUnion (by simp [J]) (hE_n_sub w h1)
        · exact Set.mem_biUnion (by simp [J]) (hQe₁_sub w h2)
        · exact Set.mem_biUnion (by simp [J, hjn_J]) (hQ_sub jn hjn_J _ hlast_Aj w h3)
      | cast r =>
        rw [hP_cast_supp] at hwP
        rcases hwP with hwM | ⟨j, hj, hr, hQ⟩
        · exact (hM_in_j₀_je r w hwM).elim (Set.mem_biUnion (by simp [J]))
            (Set.mem_biUnion (by simp [J]))
        · exact Set.mem_biUnion (by simp [J, hj]) (hQ_sub j hj _ hr w hQ)
    have hP_in_j₀ : ∀ i w, w ∈ (P i).support → w ∈ L j₀ →
        (i = Fin.last m ∧ w ∈ [v_n, S (Fin.last m)]) ∨
        (i = r₁.castSucc ∧ (w ∈ Q₁.support ∨ w ∈ Q₂.support)) ∨
        (∃ r : Fin m, r ≠ r₁ ∧ i = r.castSucc ∧ w ∈ (Pbar r).support) := by
      intro i w hwP hw₀
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue3, Q_last,
          Walk.support_copy] at hwP
        rcases hwP with h1 | h2 | h3
        · exact Or.inl ⟨rfl, (hE_n_supp w).mp h1⟩
        · exact absurd (hw.mem_inj (hQe₁_sub w h2) hw₀) hje_ne_j₀
        · exact absurd (hw.mem_inj (hQ_sub jn hjn_J _ hlast_Aj w h3) hw₀) hjn_ne_j₀
      | cast r =>
        rw [hP_cast_supp] at hwP
        have hwM : w ∈ (M r).support := hwP.resolve_right fun ⟨j, hj, hr, hQ⟩ ↦
          (Finset.mem_filter.mp hj).2.1 (hw.mem_inj (hQ_sub j hj _ hr w hQ) hw₀)
        by_cases hr : r = r₁
        · rw [hr] at hwM ⊢
          rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3
          · exact Or.inr (Or.inl ⟨rfl, Or.inl h1⟩)
          · exact absurd (hw.mem_inj (hQe₀_sub w h2) hw₀) hje_ne_j₀
          · exact Or.inr (Or.inl ⟨rfl, Or.inr h3⟩)
        · exact Or.inr (Or.inr ⟨r, hr, rfl, (hM_supp_ne r hr w).mp hwM⟩)
    have hP_in_je : ∀ i w, w ∈ (P i).support → w ∈ L je →
        (i = Fin.last m ∧ w ∈ Qe₁.support) ∨ (i = r₁.castSucc ∧ w ∈ Qe₀.support) := by
      intro i w hwP hwe
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue3, Q_last,
          Walk.support_copy] at hwP
        rcases hwP with h1 | h2 | h3
        · exact absurd (hw.mem_inj (hE_n_sub w h1) hwe) hje_ne_j₀.symm
        · exact Or.inl ⟨rfl, h2⟩
        · exact absurd (hw.mem_inj (hQ_sub jn hjn_J _ hlast_Aj w h3) hwe) hjn_ne_je
      | cast r =>
        rw [hP_cast_supp] at hwP
        have hwM : w ∈ (M r).support := hwP.resolve_right fun ⟨j, hj, hr, hQ⟩ ↦
          hJ_other_ne_je j hj (hw.mem_inj (hQ_sub j hj _ hr w hQ) hwe)
        by_cases hr : r = r₁
        · rw [hr] at hwM ⊢
          rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3
          · exact absurd (hw.mem_inj (hQ₁_sub w h1) hwe) hje_ne_j₀.symm
          · exact Or.inr ⟨rfl, h2⟩
          · exact absurd (hw.mem_inj (hQ₂_sub w h3) hwe) hje_ne_j₀.symm
        · exact absurd (hw.mem_inj (hPbar_sub r w ((hM_supp_ne r hr w).mp hwM)) hwe) hje_ne_j₀.symm
    have hP_in_other : ∀ i w (j : Fin ℓ) (hj : j ∈ J_other),
        w ∈ (P i).support → w ∈ L j → ∃ hi : i ∈ Aj j, w ∈ (Q j hj i hi).support := by
      intro i w j hj hwP hwj
      have hj_ne₀ : j ≠ j₀ := (Finset.mem_filter.mp hj).2.1
      have hj_nee : j ≠ je := hJ_other_ne_je j hj
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue3, Q_last,
          Walk.support_copy] at hwP
        rcases hwP with h1 | h2 | h3
        · exact absurd (hw.mem_inj hwj (hE_n_sub w h1)) hj_ne₀
        · exact absurd (hw.mem_inj hwj (hQe₁_sub w h2)) hj_nee
        · have hjeq : jn = j := hw.mem_inj (hQ_sub jn hjn_J _ hlast_Aj w h3) hwj
          exact ⟨hjeq ▸ hlast_Aj, mem_support_of_layer_eq Q hjeq hjn_J hj hlast_Aj _ h3⟩
      | cast r =>
        rw [hP_cast_supp] at hwP
        obtain ⟨j', hj', hr', hQ⟩ := hwP.resolve_left fun hwM ↦
          (hM_in_j₀_je r w hwM).elim (fun h0 ↦ hj_ne₀ (hw.mem_inj hwj h0))
            (fun he ↦ hj_nee (hw.mem_inj hwj he))
        have hjeq : j' = j := hw.mem_inj (hQ_sub j' hj' _ hr' w hQ) hwj
        exact ⟨hjeq ▸ hr', mem_support_of_layer_eq Q hjeq hj' hj hr' _ hQ⟩
    refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex J (by omega)
      hS_inj hT_inj hST P ?_ ?_ hP_sub ?_
    · intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last]
        exact isPath_glue3 (isPath_edgeWalk hvnSn.symm) hQe₁_path
          (by simpa [Q_last] using hQ_path jn hjn_J (Fin.last m) hlast_Aj) hadj_vn hadj_un.symm
          (hw.disjoint_support_of_layers hje_ne_j₀.symm hE_n_sub hQe₁_sub)
          (hw.disjoint_support_of_layers hjn_ne_j₀.symm hE_n_sub fun w hw' ↦
            hQ_sub jn hjn_J _ hlast_Aj w (by simpa [Q_last] using hw'))
          (hw.disjoint_support_of_layers hjn_ne_je.symm hQe₁_sub fun w hw' ↦
            hQ_sub jn hjn_J _ hlast_Aj w (by simpa [Q_last] using hw'))
      | cast r =>
        by_cases hSr : S r.castSucc ∈ L j₀
        · by_cases hTr : T r.castSucc ∈ L j₀
          · simp only [P, Fin.lastCases_castSucc, P_cast, hSr, hTr, ↓reduceDIte, Walk.isPath_copy]
            exact hM_path r
          · simp only [P, Fin.lastCases_castSucc, P_cast, hSr, hTr, ↓reduceDIte]
            exact isPath_glue2 (by simpa using hM_path r) (by simpa using hQ_path _ _ _ _) _
              (by simpa using hM_disj_other r _ (ht_J r hTr) _ (hQ_sub _ _ _ _))
        · simp only [P, Fin.lastCases_castSucc, P_cast, hSr, ↓reduceDIte]
          exact isPath_glue2 (by simpa using hQ_path _ _ _ _) (by simpa using hM_path r) _
            (by simpa using (hM_disj_other r _ (hs_J r hSr) _ (hQ_sub _ _ _ _)).symm)
    · intro i₁ i₂ hne
      refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      obtain ⟨j, hjJ, hwj⟩ := Set.mem_iUnion₂.mp (hP_sub i₁ w hw₁)
      have hjJ' : j = j₀ ∨ j = je ∨ j ∈ J_other := by simpa [J] using hjJ
      rcases hjJ' with rfl | rfl | hj_other
      · exact j₀_pieces_disjoint hPbar_disj hQ₁_vnz hQ₂_vnz hPbar_r₁_supp hne
          (hP_in_j₀ i₁ w hw₁ hwj) (hP_in_j₀ i₂ w hw₂ hwj)
      · rcases hP_in_je i₁ w hw₁ hwj with ⟨h1, hq1⟩ | ⟨h1, hq0⟩ <;>
          rcases hP_in_je i₂ w hw₂ hwj with ⟨h2, hq1'⟩ | ⟨h2, hq0'⟩
        · exact hne (h1.trans h2.symm)
        · exact hQe_disj hq0' hq1
        · exact hQe_disj hq0 hq1'
        · exact hne (h1.trans h2.symm)
      · obtain ⟨hi₁, hQ1⟩ := hP_in_other i₁ w j hj_other hw₁ hwj
        obtain ⟨hi₂, hQ2⟩ := hP_in_other i₂ w j hj_other hw₂ hwj
        exact List.disjoint_left.mp (hQ_disj j hj_other i₁ hi₁ i₂ hi₂ hne) hQ1 hQ2
    · intro w hwU
      obtain ⟨j, hjJ, hwj⟩ := Set.mem_iUnion₂.mp hwU
      have hjJ' : j = j₀ ∨ j = je ∨ j ∈ J_other := by simpa [J] using hjJ
      rcases hjJ' with rfl | rfl | hj_other
      · obtain ⟨r, hr⟩ := hPbar_cov w hwj
        by_cases hrr₁ : r = r₁
        · rw [hrr₁] at hr
          rcases (hPbar_r₁_supp w).mp hr with h1 | h2 | h3
          · exact ⟨r₁.castSucc, (hP_cast_supp r₁ w).mpr (Or.inl ((hM_supp_eq w).mpr (Or.inl h1)))⟩
          · exact ⟨Fin.last m, by
              simp only [P, Fin.lastCases_last, P_last, mem_support_glue3]
              exact Or.inl ((hE_n_supp w).mpr h2)⟩
          · exact ⟨r₁.castSucc,
              (hP_cast_supp r₁ w).mpr (Or.inl ((hM_supp_eq w).mpr (Or.inr (Or.inr h3))))⟩
        · exact ⟨r.castSucc, (hP_cast_supp r w).mpr (Or.inl ((hM_supp_ne r hrr₁ w).mpr hr))⟩
      · rcases hQe_cov w hwj with h0 | h1
        · exact ⟨r₁.castSucc,
            (hP_cast_supp r₁ w).mpr (Or.inl ((hM_supp_eq w).mpr (Or.inr (Or.inl h0))))⟩
        · exact ⟨Fin.last m, by
            simp only [P, Fin.lastCases_last, P_last, mem_support_glue3]
            exact Or.inr (Or.inl h1)⟩
      · obtain ⟨i, hiAj, hwi⟩ := hQ_cov j hj_other w hwj
        cases i using Fin.lastCases with
        | last =>
          have hj_ne₀ : j ≠ j₀ := (Finset.mem_filter.mp hj_other).2.1
          have hTn_j : T (Fin.last m) ∈ L j :=
            (Finset.mem_filter.mp hiAj).2.resolve_left fun h ↦ hj_ne₀ (hw.mem_inj h hSn_mem)
          refine ⟨Fin.last m, ?_⟩
          simp only [P, Fin.lastCases_last, P_last, mem_support_glue3, Q_last, Walk.support_copy]
          exact Or.inr (Or.inr (mem_support_of_layer_eq Q
            (hw.layerIndex_eq_iff.mpr hTn_j).symm hj_other hjn_J hiAj hlast_Aj hwi))
        | cast r => exact ⟨r.castSucc, (hP_cast_supp r w).mpr (Or.inr ⟨j, hj_other, hiAj, hwi⟩)⟩
  · -- Subcase 5b: every layer has positive weight (`w_j > 0` for all `j`).
    push Not at hzero
    have hall_pos : ∀ j : Fin ℓ, 0 < layerWeight L S T j := fun j ↦ Nat.pos_of_ne_zero (hzero j)
    obtain ⟨huniq, hST_iff⟩ := subcase5b_structure hw h_all_j₀ hℓ hall_pos
    have hr_mem_I : ∀ r : Fin m, r.castSucc ∈ I := fun r ↦ by
      by_cases hSr : S r.castSucc ∈ L j₀
      · exact hI_not_T ((hST_iff r.castSucc).mp hSr)
      · exact hI_not_S hSr
    let outLayer : Fin (m + 1) → Fin ℓ := fun i ↦
      if S i ∈ L j₀ then hw.layerIndex (T i) else hw.layerIndex (S i)
    have houtLayer_ne : ∀ i : Fin (m + 1), outLayer i ≠ j₀ := fun i ↦ by
      by_cases hSi : S i ∈ L j₀
      · simp only [outLayer, hSi, ↓reduceIte]
        exact fun hEq ↦ (hST_iff i).mp hSi (hEq ▸ hw.mem_layerIndex (T i))
      · simp only [outLayer, hSi, ↓reduceIte]
        exact fun hEq ↦ hSi (hEq ▸ hw.mem_layerIndex (S i))
    have houtLayer_mem : ∀ i : Fin (m + 1),
        S i ∈ L (outLayer i) ∨ T i ∈ L (outLayer i) := fun i ↦ by
      by_cases hSi : S i ∈ L j₀
      · simp only [outLayer, hSi, ↓reduceIte]; exact Or.inr (hw.mem_layerIndex (T i))
      · simp only [outLayer, hSi, ↓reduceIte]; exact Or.inl (hw.mem_layerIndex (S i))
    have houtLayer_inj : outLayer.Injective := fun i₁ i₂ hEq ↦ by
      obtain ⟨_, _, honly⟩ := huniq (outLayer i₁) (houtLayer_ne i₁)
      exact (honly i₁ (houtLayer_mem i₁)).trans (honly i₂ (hEq ▸ houtLayer_mem i₂)).symm
    have houtLayer_surj : ∀ j : Fin ℓ, j ≠ j₀ → ∃ i : Fin (m + 1), outLayer i = j := fun j hj ↦ by
      obtain ⟨i, hi, _⟩ := huniq j hj
      refine ⟨i, ?_⟩
      rcases hi with hSi | hTi
      · have hSi_not₀ : S i ∉ L j₀ := fun h ↦ hj (hw.mem_inj hSi h)
        simp only [outLayer, hSi_not₀, ↓reduceIte]; exact hw.layerIndex_eq_iff.mpr hSi
      · have hSi_₀ : S i ∈ L j₀ := (h_all_j₀ i).resolve_right fun h ↦ hj (hw.mem_inj hTi h)
        simp only [outLayer, hSi_₀, ↓reduceIte]; exact hw.layerIndex_eq_iff.mpr hTi
    obtain ⟨p₁, p₂, hp_ne, hp₁, hp₂⟩ := hT_two_cast
    have hex_i₂ : ∃ i₂ : Fin m, i₂ ≠ r₁ ∧ T i₂.castSucc ∈ L j₀ := by
      by_cases h1 : p₁ = r₁
      · exact ⟨p₂, fun hEq ↦ hp_ne (h1.trans hEq.symm), hp₂⟩
      · exact ⟨p₁, h1, hp₁⟩
    obtain ⟨i₂, hi₂_ne_r₁, hTi₂⟩ := hex_i₂
    have hSi₂ : S i₂.castSucc ∉ L j₀ := fun h ↦ (hST_iff i₂.castSucc).mp h hTi₂
    let j₂ : Fin ℓ := hw.layerIndex (S i₂.castSucc)
    have hj₂_eq : outLayer i₂.castSucc = j₂ := by simp [outLayer, hSi₂, j₂]
    have hjn_eq : outLayer (Fin.last m) = jn := by simp [outLayer, hSn_mem, jn]
    have hj₂_ne_j₀ : j₂ ≠ j₀ := hj₂_eq ▸ houtLayer_ne i₂.castSucc
    have hj₂_ne_jn : j₂ ≠ jn := fun hEq ↦
      Fin.castSucc_ne_last i₂ (houtLayer_inj (hj₂_eq.trans (hEq.trans hjn_eq.symm)))
    have hu₀_ne_ui₂ : u₀ ≠ u i₂.castSucc := by
      have ha₀_i₂ : a₀ i₂ = u i₂.castSucc := by simp [a₀, hSi₂]
      exact fun hEq ↦ hPbar_disj hi₂_ne_r₁.symm
        ((hPbar_r₁_supp u₀).mpr (Or.inl (Walk.end_mem_support Q₁)))
        (hEq ▸ ha₀_i₂ ▸ Walk.start_mem_support (Pbar i₂))
    let u₀' : V := hw.layerNeighbor u₀ j₂
    let v₀' : V := hw.layerNeighbor v₀ jn
    let v_n' : V := hw.layerNeighbor v_n jn
    have hadj_u₀ : G.Adj u₀ u₀' :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hu₀_L]; exact hj₂_ne_j₀)
    have hadj_v₀ : G.Adj v₀ v₀' :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hv₀_L]; exact hjn_ne_j₀)
    have hadj_vn : G.Adj v_n v_n' :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hvn_L]; exact hjn_ne_j₀)
    have hv₀'_ne_vn' : v₀' ≠ v_n' := fun hEq ↦
      hv₀_ne_vn ((hw.layerNeighbor_eq_layerNeighbor_iff hv₀_L hvn_L).mp hEq)
    have hvi₂_ne_u₀' : v i₂.castSucc ≠ u₀' := fun hEq ↦ hu₀_ne_ui₂ <| by
      have hback := congrArg (fun x ↦ hw.layerNeighbor x j₀) hEq
      dsimp only [u₀'] at hback
      rw [hw.layerNeighbor_layerNeighbor_of_mem j₂ hu₀_L] at hback
      have hu_i₂ := hu_eq i₂.castSucc (hr_mem_I i₂)
      rw [hw.layerIndex_eq_iff.mpr hTi₂] at hu_i₂
      exact hback.symm.trans hu_i₂.symm
    let F₂ : Finset V := {S i₂.castSucc, hw.layerNeighbor (T (Fin.last m)) j₂}
    have hF₂_lt : (F₂ : Set V).ncard < (L j₂ ∩ V₁).ncard := by
      rw [Set.ncard_coe_finset]
      have h1 : F₂.card ≤ 2 := Finset.card_le_two
      have h2 := hV₁_card j₂
      omega
    obtain ⟨x₀, ⟨hx₀_L, hx₀_V₁⟩, hx₀_notF⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hF₂_lt
    have hx₀_not : x₀ ∉ F₂ := by simpa using hx₀_notF
    have hSi₂_ne_x₀ : S i₂.castSucc ≠ x₀ := fun hEq ↦ hx₀_not (hEq ▸ Finset.mem_insert_self _ _)
    let y₀ : V := hw.layerNeighbor x₀ jn
    have hadj_x₀y₀ : G.Adj x₀ y₀ :=
      hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hx₀_L]; exact hj₂_ne_jn.symm)
    have hy₀_ne_Tn : y₀ ≠ T (Fin.last m) := fun hEq ↦ hx₀_not <| Finset.mem_insert_of_mem <|
      Finset.mem_singleton.mpr <| by
        have hback := congrArg (fun x ↦ hw.layerNeighbor x j₂) hEq
        dsimp only [y₀] at hback
        rwa [hw.layerNeighbor_layerNeighbor_of_mem jn hx₀_L] at hback
    obtain ⟨Q₂_0, Q₂_1, hQ₂0_path, hQ₂1_path, hQ₂_disj, hQ₂0_sub, hQ₂1_sub, hQ₂_cov⟩ :=
      layer_two_pdpc (hcov j₂ 2 (by omega) hm) hSi₂_ne_x₀ hvi₂_ne_u₀'
        (hw.mem_layerIndex (S i₂.castSucc)) hx₀_L
        (hv_mem i₂.castSucc (hr_mem_I i₂)).1 (hw.layerNeighbor_mem u₀ j₂)
        (hS_V₁ i₂.castSucc) hx₀_V₁
        (hv_mem i₂.castSucc (hr_mem_I i₂)).2 (hbip.mem_of_mem_adj hu₀_V₁ hadj_u₀)
    obtain ⟨Qn_0, Qn_1, hQn0_path, hQn1_path, hQn_disj, hQn0_sub, hQn1_sub, hQn_cov⟩ :=
      layer_two_pdpc (hcov jn 2 (by omega) hm) hv₀'_ne_vn' hy₀_ne_Tn
        (hw.layerNeighbor_mem v₀ jn) (hw.layerNeighbor_mem v_n jn)
        (hw.layerNeighbor_mem x₀ jn) (hw.mem_layerIndex (T (Fin.last m)))
        (hbip.mem_of_mem_adj' hv₀_V₂ hadj_v₀) (hbip.mem_of_mem_adj' hvn_V₂ hadj_vn)
        (hbip.mem_of_mem_adj hx₀_V₁ hadj_x₀y₀) (hT_V₂ (Fin.last m))
    let aOut : Fin m → V := fun r ↦ if S r.castSucc ∈ L j₀ then u r.castSucc else S r.castSucc
    let bOut : Fin m → V := fun r ↦ if S r.castSucc ∈ L j₀ then T r.castSucc else v r.castSucc
    have hex_H : ∀ r : Fin m, ∃ H : G.Walk (aOut r) (bOut r),
        H.IsPath ∧ (∀ w ∈ H.support, w ∈ L (outLayer r.castSucc)) ∧
          ∀ w ∈ L (outLayer r.castSucc), w ∈ H.support := fun r ↦ by
      refine layer_ham_path_of_opp_color (hcov (outLayer r.castSucc) 1 (by omega) (by omega))
        ?_ ?_ (Or.inl ⟨?_, ?_⟩) <;>
        by_cases hSr : S r.castSucc ∈ L j₀ <;>
        simp only [aOut, bOut, outLayer, hSr, ↓reduceIte]
      · exact hu_mem r.castSucc (hr_mem_I r)
      · exact hw.mem_layerIndex (S r.castSucc)
      · exact hw.mem_layerIndex (T r.castSucc)
      · exact (hv_mem r.castSucc (hr_mem_I r)).1
      · exact hu_V₁ r.castSucc (hr_mem_I r)
      · exact hS_V₁ r.castSucc
      · exact hT_V₂ r.castSucc
      · exact (hv_mem r.castSucc (hr_mem_I r)).2
    choose H_all hH_path hH_sub hH_cov using hex_H
    let outWalk : ∀ r : Fin m, G.Walk (aOut r) (bOut r) := fun r ↦
      if hr : r = i₂ then
        Q₂_0.copy (by simp [aOut, hr, hSi₂]) (by simp [bOut, hr, hSi₂])
      else H_all r
    have hout_path : ∀ r, (outWalk r).IsPath := fun r ↦ by
      by_cases hr : r = i₂ <;> simp [outWalk, hr, hQ₂0_path, hH_path]
    have hout_sub : ∀ r, ∀ w ∈ (outWalk r).support, w ∈ L (outLayer r.castSucc) := fun r w hw' ↦ by
      by_cases hr : r = i₂
      · subst hr; simp only [outWalk, ↓reduceDIte, Walk.support_copy] at hw'
        rw [hj₂_eq]; exact hQ₂0_sub w hw'
      · simp only [outWalk, hr, ↓reduceDIte] at hw'; exact hH_sub r w hw'
    have hout_supp_i₂ : ∀ w, w ∈ (outWalk i₂).support ↔ w ∈ Q₂_0.support := fun w ↦ by
      simp [outWalk]
    have hout_disj_Q₂1 : ∀ r, (outWalk r).support.Disjoint Q₂_1.support := fun r ↦ by
      by_cases hr : r = i₂
      · subst hr; exact List.disjoint_left.mpr fun w h1 h2 ↦ hQ₂_disj ((hout_supp_i₂ w).mp h1) h2
      · exact hw.disjoint_support_of_layers
          (fun hEq ↦ hr (Fin.castSucc_injective m (houtLayer_inj (hEq.trans hj₂_eq.symm))))
          (hout_sub r) hQ₂1_sub
    let P_last : G.Walk (S (Fin.last m)) (T (Fin.last m)) := glue2 E_n Qn_1 hadj_vn
    let M : ∀ r : Fin m, G.Walk (a₀ r) (b₀ r) := fun r ↦
      if hr : r = r₁ then
        (glue4 Q₁ Q₂_1.reverse Qn_0.reverse Q₂ hadj_u₀ hadj_x₀y₀ hadj_v₀.symm).copy
          (by rw [hr]) (by rw [hr])
      else Pbar r
    have hM_path : ∀ r, (M r).IsPath := fun r ↦ by
      by_cases hr : r = r₁
      · simp only [M, hr, ↓reduceDIte, Walk.isPath_copy]
        refine isPath_glue4 hQ₁_path hQ₂1_path.reverse hQn0_path.reverse hQ₂_path
          hadj_u₀ hadj_x₀y₀ hadj_v₀.symm
          (hw.disjoint_support_of_layers hj₂_ne_j₀.symm hQ₁_sub fun w hw' ↦
            hQ₂1_sub w (by simpa [Walk.support_reverse] using hw'))
          (hw.disjoint_support_of_layers hjn_ne_j₀.symm hQ₁_sub fun w hw' ↦
            hQn0_sub w (by simpa [Walk.support_reverse] using hw'))
          hQ₁Q₂_disj
          (hw.disjoint_support_of_layers hj₂_ne_jn (fun w hw' ↦
            hQ₂1_sub w (by simpa [Walk.support_reverse] using hw')) fun w hw' ↦
            hQn0_sub w (by simpa [Walk.support_reverse] using hw'))
          (hw.disjoint_support_of_layers hj₂_ne_j₀ (fun w hw' ↦
            hQ₂1_sub w (by simpa [Walk.support_reverse] using hw')) hQ₂_sub)
          (hw.disjoint_support_of_layers hjn_ne_j₀ (fun w hw' ↦
            hQn0_sub w (by simpa [Walk.support_reverse] using hw')) hQ₂_sub)
      · simp only [M, hr, ↓reduceDIte]; exact hPbar_path r
    have hM_supp_eq : ∀ w, w ∈ (M r₁).support ↔
        w ∈ Q₁.support ∨ w ∈ Q₂_1.support ∨ w ∈ Qn_0.support ∨ w ∈ Q₂.support := fun w ↦ by
      simp [M, Walk.support_reverse]
    have hM_supp_ne : ∀ r, r ≠ r₁ → ∀ w, w ∈ (M r).support ↔ w ∈ (Pbar r).support := fun r hr w ↦ by
      simp [M, hr]
    have hM_disj_out : ∀ r, (M r).support.Disjoint (outWalk r).support := fun r ↦
      List.disjoint_left.mpr fun w hwM hwo ↦ by
        have hwo_L := hout_sub r w hwo
        by_cases hr : r = r₁
        · rw [hr] at hwM hwo hwo_L
          rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3 | h4
          · exact houtLayer_ne r₁.castSucc (hw.mem_inj hwo_L (hQ₁_sub w h1))
          · exact hout_disj_Q₂1 r₁ hwo h2
          · exact Fin.castSucc_ne_last r₁
              (houtLayer_inj ((hw.mem_inj hwo_L (hQn0_sub w h3)).trans hjn_eq.symm))
          · exact houtLayer_ne r₁.castSucc (hw.mem_inj hwo_L (hQ₂_sub w h4))
        · exact houtLayer_ne r.castSucc
            (hw.mem_inj hwo_L (hPbar_sub r w ((hM_supp_ne r hr w).mp hwM)))
    let P_cast : ∀ r : Fin m, G.Walk (S r.castSucc) (T r.castSucc) := fun r ↦
      if hSr : S r.castSucc ∈ L j₀ then
        glue2
          ((M r).copy (by simp [a₀, hSr]) (by simp [b₀, (hST_iff r.castSucc).mp hSr]))
          ((outWalk r).copy (by simp [aOut, hSr]) (by simp [bOut, hSr]))
          (hadj_vu r.castSucc (hr_mem_I r))
      else
        glue2
          ((outWalk r).copy (by simp [aOut, hSr]) (by simp [bOut, hSr]))
          ((M r).copy (by simp [a₀, hSr]) (by simp [b₀, (h_all_j₀ r.castSucc).resolve_left hSr]))
          (hadj_vu r.castSucc (hr_mem_I r))
    let P : ∀ i : Fin (m + 1), G.Walk (S i) (T i) := fun i ↦ Fin.lastCases P_last P_cast i
    have hP_cast_supp : ∀ r w, w ∈ (P r.castSucc).support ↔
        w ∈ (M r).support ∨ w ∈ (outWalk r).support := fun r w ↦ by
      by_cases hSr : S r.castSucc ∈ L j₀
      · simp only [P, Fin.lastCases_castSucc, P_cast, hSr, ↓reduceDIte, mem_support_glue2,
          Walk.support_copy]
      · simp only [P, Fin.lastCases_castSucc, P_cast, hSr, ↓reduceDIte, mem_support_glue2,
          Walk.support_copy]
        exact or_comm
    have hP_in_j₀ : ∀ i w, w ∈ (P i).support → w ∈ L j₀ →
        (i = Fin.last m ∧ w ∈ [v_n, S (Fin.last m)]) ∨
        (i = r₁.castSucc ∧ (w ∈ Q₁.support ∨ w ∈ Q₂.support)) ∨
        (∃ r : Fin m, r ≠ r₁ ∧ i = r.castSucc ∧ w ∈ (Pbar r).support) := by
      intro i w hwP hw₀
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue2] at hwP
        rcases hwP with h1 | h2
        · exact Or.inl ⟨rfl, (hE_n_supp w).mp h1⟩
        · exact absurd (hw.mem_inj (hQn1_sub w h2) hw₀) hjn_ne_j₀
      | cast r =>
        rw [hP_cast_supp] at hwP
        have hwM : w ∈ (M r).support :=
          hwP.resolve_right fun hwo ↦ houtLayer_ne r.castSucc (hw.mem_inj (hout_sub r w hwo) hw₀)
        by_cases hr : r = r₁
        · rw [hr] at hwM ⊢
          rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3 | h4
          · exact Or.inr (Or.inl ⟨rfl, Or.inl h1⟩)
          · exact absurd (hw.mem_inj (hQ₂1_sub w h2) hw₀) hj₂_ne_j₀
          · exact absurd (hw.mem_inj (hQn0_sub w h3) hw₀) hjn_ne_j₀
          · exact Or.inr (Or.inl ⟨rfl, Or.inr h4⟩)
        · exact Or.inr (Or.inr ⟨r, hr, rfl, (hM_supp_ne r hr w).mp hwM⟩)
    have hP_in_j₂ : ∀ i w, w ∈ (P i).support → w ∈ L j₂ →
        (i = r₁.castSucc ∧ w ∈ Q₂_1.support) ∨ (i = i₂.castSucc ∧ w ∈ Q₂_0.support) := by
      intro i w hwP hw₂
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue2] at hwP
        rcases hwP with h1 | h2
        · exact absurd (hw.mem_inj hw₂ (hE_n_sub w h1)) hj₂_ne_j₀
        · exact absurd (hw.mem_inj hw₂ (hQn1_sub w h2)) hj₂_ne_jn
      | cast r =>
        rw [hP_cast_supp] at hwP
        rcases hwP with hwM | hwo
        · by_cases hr : r = r₁
          · rw [hr] at hwM ⊢
            rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3 | h4
            · exact absurd (hw.mem_inj hw₂ (hQ₁_sub w h1)) hj₂_ne_j₀
            · exact Or.inl ⟨rfl, h2⟩
            · exact absurd (hw.mem_inj hw₂ (hQn0_sub w h3)) hj₂_ne_jn
            · exact absurd (hw.mem_inj hw₂ (hQ₂_sub w h4)) hj₂_ne_j₀
          · exact absurd (hw.mem_inj hw₂ (hPbar_sub r w ((hM_supp_ne r hr w).mp hwM))) hj₂_ne_j₀
        · have hri₂ : r = i₂ := Fin.castSucc_injective m
            (houtLayer_inj ((hw.mem_inj (hout_sub r w hwo) hw₂).trans hj₂_eq.symm))
          rw [hri₂] at hwo ⊢
          exact Or.inr ⟨rfl, (hout_supp_i₂ w).mp hwo⟩
    have hP_in_jn : ∀ i w, w ∈ (P i).support → w ∈ L jn →
        (i = Fin.last m ∧ w ∈ Qn_1.support) ∨ (i = r₁.castSucc ∧ w ∈ Qn_0.support) := by
      intro i w hwP hwn
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue2] at hwP
        rcases hwP with h1 | h2
        · exact absurd (hw.mem_inj hwn (hE_n_sub w h1)) hjn_ne_j₀
        · exact Or.inl ⟨rfl, h2⟩
      | cast r =>
        rw [hP_cast_supp] at hwP
        rcases hwP with hwM | hwo
        · by_cases hr : r = r₁
          · rw [hr] at hwM ⊢
            rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3 | h4
            · exact absurd (hw.mem_inj hwn (hQ₁_sub w h1)) hjn_ne_j₀
            · exact absurd (hw.mem_inj (hQ₂1_sub w h2) hwn) hj₂_ne_jn
            · exact Or.inr ⟨rfl, h3⟩
            · exact absurd (hw.mem_inj hwn (hQ₂_sub w h4)) hjn_ne_j₀
          · exact absurd (hw.mem_inj hwn (hPbar_sub r w ((hM_supp_ne r hr w).mp hwM))) hjn_ne_j₀
        · exact absurd (houtLayer_inj ((hw.mem_inj (hout_sub r w hwo) hwn).trans hjn_eq.symm))
            (Fin.castSucc_ne_last r)
    have hP_in_rest : ∀ i w {j : Fin ℓ}, j ≠ j₀ → j ≠ j₂ → j ≠ jn →
        w ∈ (P i).support → w ∈ L j → outLayer i = j := by
      intro i w j hj₀ hj₂ hjn hwP hwj
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last, mem_support_glue2] at hwP
        rcases hwP with h1 | h2
        · exact absurd (hw.mem_inj hwj (hE_n_sub w h1)) hj₀
        · exact absurd (hw.mem_inj hwj (hQn1_sub w h2)) hjn
      | cast r =>
        rw [hP_cast_supp] at hwP
        rcases hwP with hwM | hwo
        · by_cases hr : r = r₁
          · rw [hr] at hwM
            rcases (hM_supp_eq w).mp hwM with h1 | h2 | h3 | h4
            · exact absurd (hw.mem_inj hwj (hQ₁_sub w h1)) hj₀
            · exact absurd (hw.mem_inj hwj (hQ₂1_sub w h2)) hj₂
            · exact absurd (hw.mem_inj hwj (hQn0_sub w h3)) hjn
            · exact absurd (hw.mem_inj hwj (hQ₂_sub w h4)) hj₀
          · exact absurd (hw.mem_inj hwj (hPbar_sub r w ((hM_supp_ne r hr w).mp hwM))) hj₀
        · exact hw.mem_inj (hout_sub r w hwo) hwj
    rw [hasPairedPathCover_def]
    refine ⟨hS_inj, hT_inj, hST, P, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, P_last]
        exact isPath_glue2 (isPath_edgeWalk hvnSn.symm) hQn1_path hadj_vn
          (hw.disjoint_support_of_layers hjn_ne_j₀.symm hE_n_sub hQn1_sub)
      | cast r =>
        by_cases hSr : S r.castSucc ∈ L j₀
        · simp only [P, Fin.lastCases_castSucc, P_cast, hSr, ↓reduceDIte]
          exact isPath_glue2 (by simpa using hM_path r) (by simpa using hout_path r) _
            (by simpa using hM_disj_out r)
        · simp only [P, Fin.lastCases_castSucc, P_cast, hSr, ↓reduceDIte]
          exact isPath_glue2 (by simpa using hout_path r) (by simpa using hM_path r) _
            (by simpa using (hM_disj_out r).symm)
    · intro i₁ i₂ hne
      refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      let j := hw.layerIndex w
      have hwj : w ∈ L j := hw.mem_layerIndex w
      by_cases hj₀ : j = j₀
      · rw [hj₀] at hwj
        exact j₀_pieces_disjoint hPbar_disj hQ₁_vnz hQ₂_vnz hPbar_r₁_supp hne
          (hP_in_j₀ i₁ w hw₁ hwj) (hP_in_j₀ i₂ w hw₂ hwj)
      · by_cases hj₂ : j = j₂
        · rw [hj₂] at hwj
          rcases hP_in_j₂ i₁ w hw₁ hwj with ⟨h1, hq1⟩ | ⟨h1, hq0⟩ <;>
            rcases hP_in_j₂ i₂ w hw₂ hwj with ⟨h2, hq1'⟩ | ⟨h2, hq0'⟩
          · exact hne (h1.trans h2.symm)
          · exact hQ₂_disj hq0' hq1
          · exact hQ₂_disj hq0 hq1'
          · exact hne (h1.trans h2.symm)
        · by_cases hjn : j = jn
          · rw [hjn] at hwj
            rcases hP_in_jn i₁ w hw₁ hwj with ⟨h1, hq1⟩ | ⟨h1, hq0⟩ <;>
              rcases hP_in_jn i₂ w hw₂ hwj with ⟨h2, hq1'⟩ | ⟨h2, hq0'⟩
            · exact hne (h1.trans h2.symm)
            · exact hQn_disj hq0' hq1
            · exact hQn_disj hq0 hq1'
            · exact hne (h1.trans h2.symm)
          · exact hne (houtLayer_inj ((hP_in_rest i₁ w hj₀ hj₂ hjn hw₁ hwj).trans
              (hP_in_rest i₂ w hj₀ hj₂ hjn hw₂ hwj).symm))
    · intro w
      let j := hw.layerIndex w
      have hwj : w ∈ L j := hw.mem_layerIndex w
      by_cases hj₀ : j = j₀
      · rw [hj₀] at hwj
        obtain ⟨r, hr⟩ := hPbar_cov w hwj
        by_cases hrr₁ : r = r₁
        · rw [hrr₁] at hr
          rcases (hPbar_r₁_supp w).mp hr with h1 | h2 | h3
          · exact ⟨r₁.castSucc, (hP_cast_supp r₁ w).mpr (Or.inl ((hM_supp_eq w).mpr (Or.inl h1)))⟩
          · exact ⟨Fin.last m, by
              simp only [P, Fin.lastCases_last, P_last, mem_support_glue2]
              exact Or.inl ((hE_n_supp w).mpr h2)⟩
          · exact ⟨r₁.castSucc,
              (hP_cast_supp r₁ w).mpr (Or.inl ((hM_supp_eq w).mpr (Or.inr (Or.inr (Or.inr h3)))))⟩
        · exact ⟨r.castSucc, (hP_cast_supp r w).mpr (Or.inl ((hM_supp_ne r hrr₁ w).mpr hr))⟩
      · by_cases hj₂ : j = j₂
        · rw [hj₂] at hwj
          rcases hQ₂_cov w hwj with h0 | h1
          · exact ⟨i₂.castSucc, (hP_cast_supp i₂ w).mpr (Or.inr ((hout_supp_i₂ w).mpr h0))⟩
          · exact ⟨r₁.castSucc,
              (hP_cast_supp r₁ w).mpr (Or.inl ((hM_supp_eq w).mpr (Or.inr (Or.inl h1))))⟩
        · by_cases hjn : j = jn
          · rw [hjn] at hwj
            rcases hQn_cov w hwj with h0 | h1
            · exact ⟨r₁.castSucc,
                (hP_cast_supp r₁ w).mpr (Or.inl ((hM_supp_eq w).mpr (Or.inr (Or.inr (Or.inl h0)))))⟩
            · exact ⟨Fin.last m, by
                simp only [P, Fin.lastCases_last, P_last, mem_support_glue2]; exact Or.inr h1⟩
          · obtain ⟨i, hi⟩ := houtLayer_surj j hj₀
            cases i using Fin.lastCases with
            | last => exact absurd (hi.symm.trans hjn_eq) hjn
            | cast r =>
              have hri₂ : r ≠ i₂ := fun hEq ↦ hj₂ (hi.symm.trans (hEq ▸ hj₂_eq))
              refine ⟨r.castSucc, (hP_cast_supp r w).mpr (Or.inr ?_)⟩
              simp only [outWalk, hri₂, ↓reduceDIte]
              exact hH_cov r w (hi ▸ hwj)

/-- Unique-full-layer split-endpoint paired path cover: if a single layer `L j₀` has weight `n`,
neither `S` nor `T` is contained in `L j₀`, and every other layer `L j` (`j ≠ j₀`) has weight at
most `n - 1`, then `G` admits an `n`-PDPC between `s` and `t`. -/
theorem induction_case5 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : n + 1 ≤ ℓ)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 4 * n - 2 ≤ (L j).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hw_j₀ : layerWeight L s t j₀ = n)
    (hs_not : ∃ i, s i ∉ L j₀) (ht_not : ∃ i, t i ∉ L j₀)
    (hw_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ n - 1) :
    G.HasPairedPathCover s t := by
  classical
  let Sj₀ := Finset.univ.filter fun i : Fin n ↦ s i ∈ L j₀
  let Tj₀ := Finset.univ.filter fun i : Fin n ↦ t i ∈ L j₀
  have hsum : n ≤ Sj₀.card + Tj₀.card := by
    have hunion : Sj₀ ∪ Tj₀ = Finset.univ.filter fun i : Fin n ↦ s i ∈ L j₀ ∨ t i ∈ L j₀ := by
      ext i; simp [Sj₀, Tj₀]
    have hle := Finset.card_union_le Sj₀ Tj₀
    rw [hunion] at hle
    have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ s i ∈ L j₀ ∨ t i ∈ L j₀).card = n :=
      hw_j₀
    omega
  by_cases hT : 2 ≤ Tj₀.card
  · obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Tj₀.card)
    exact induction_case5_dir hw hbip hn hℓ hlayers hcard hs_inj ht_inj hs_V₁ ht_V₂ hw_j₀ ht_not
      ⟨p₁, p₂, hp_ne, (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2⟩ hw_other
  · have hS : 2 ≤ Sj₀.card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Sj₀.card)
    exact (induction_case5_dir hw hbip.symm hn hℓ hlayers hcard ht_inj hs_inj ht_V₂ hs_V₁
      (by rwa [layerWeight_comm]) hs_not
      ⟨p₁, p₂, hp_ne, (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2⟩
      (fun j hj ↦ by rw [layerWeight_comm]; exact hw_other j hj)).symm

end Case5

end Papers.arxiv_2402_11381
