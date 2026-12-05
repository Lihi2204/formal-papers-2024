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
# Case 4 of Proposition 1.6

This module formalizes Case 4 of Proposition 1.6, where one color
class of endpoints (`S` or `T`, but not both) lies entirely inside a single weld layer `L j₀`
and every other layer `L j` (`j ≠ j₀`) has weight `w_j ≤ n - 1`.

## Main declarations

* `Papers.arxiv_2402_11381.induction_case4_left`: one-sided Case 4 (`S ⊆ L j₀`, `T ⊈ L j₀`,
  and `w_j ≤ n - 1` for all `j ≠ j₀`).
* `Papers.arxiv_2402_11381.induction_case4`: symmetric Case 4 (`S ⊆ L j₀` and `T ⊈ L j₀`, or
  `T ⊆ L j₀` and `S ⊈ L j₀`, with `w_j ≤ n - 1` for all `j ≠ j₀`).

## Source correspondence

* `main.tex` (`\label{prop:inductionDPC}`, Case 4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section Case4

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Given a base family of `m + 1` pairwise disjoint simple paths `R i : G.Walk (s i) (v_end i)`
covering a set of base layers `J₀` (containing `j₀` and no targets `t i` outside `L j₀`), with
white endpoints `v_end i ∈ L j₀ ∩ V₂` agreeing with `t i` whenever `t i ∈ L j₀`, complete `R` to
an `(m + 1)`-PDPC of `G` by routing each external target `t i ∉ L j₀` across its own layer. -/
private theorem complete_case4_from_base (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ}
    (hcov : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t v_end : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hw_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ m)
    (J₀ : Finset (Fin ℓ)) (hJ₀_empty : ∀ j ∈ J₀, j ≠ j₀ → ∀ i, t i ∉ L j)
    (hv_mem : ∀ i, v_end i ∈ L j₀) (hv_V₂ : ∀ i, v_end i ∈ V₂)
    (hv_in : ∀ i, t i ∈ L j₀ → v_end i = t i)
    (R : ∀ i : Fin (m + 1), G.Walk (s i) (v_end i))
    (hR_path : ∀ i, (R i).IsPath)
    (hR_disj : Pairwise (fun i₁ i₂ ↦ (R i₁).support.Disjoint (R i₂).support))
    (hR_sub : ∀ i, ∀ w ∈ (R i).support, w ∈ ⋃ j ∈ (J₀ : Set (Fin ℓ)), L j)
    (hR_cov : ∀ w ∈ ⋃ j ∈ (J₀ : Set (Fin ℓ)), L j, ∃ i, w ∈ (R i).support) :
    G.HasPairedPathCover s t := by
  classical
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  have hv_inj : v_end.Injective := fun i₁ i₂ hEq ↦ by
    by_contra hne
    have hmem : v_end i₁ ∈ (R i₂).support := by
      rw [hEq]
      exact Walk.end_mem_support (R i₂)
    exact List.disjoint_left.mp (hR_disj hne) (Walk.end_mem_support (R i₁)) hmem
  let Aj : Fin ℓ → Finset (Fin (m + 1)) := fun j ↦ Finset.univ.filter fun i ↦ t i ∈ L j
  let J_other : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ j ≠ j₀ ∧ 0 < (Aj j).card
  have hJ_disj : Disjoint J₀ J_other := Finset.disjoint_left.mpr fun j hj₀ hjO ↦ by
    obtain ⟨hne, hpos⟩ := (Finset.mem_filter.mp hjO).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact hJ₀_empty j hj₀ hne i (Finset.mem_filter.mp hi).2
  have hdisj_J₀_layer : ∀ j ∈ J_other, Disjoint (⋃ k ∈ (J₀ : Set (Fin ℓ)), L k) (L j) := by
    intro j hjO
    refine Set.disjoint_iUnion₂_left.mpr fun k hk₀ ↦ ?_
    have hkj : k ≠ j := fun hEq ↦ Finset.disjoint_left.mp hJ_disj hk₀ (hEq ▸ hjO)
    exact hw.pairwise_disjoint hkj
  have hlayer : ∀ j : Fin ℓ, j ∈ J_other →
      ∃ Q : ∀ i : Fin (m + 1), i ∈ Aj j → G.Walk (hw.layerNeighbor (v_end i) j) (t i),
        (∀ i hi, (Q i hi).IsPath) ∧
        (∀ i₁ hi₁ i₂ hi₂, i₁ ≠ i₂ → (Q i₁ hi₁).support.Disjoint (Q i₂ hi₂).support) ∧
        (∀ i hi, ∀ w ∈ (Q i hi).support, w ∈ L j) ∧
        (∀ w ∈ L j, ∃ i, ∃ hi : i ∈ Aj j, w ∈ (Q i hi).support) := by
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_filter.mp hj).2.1
    have hpos : 1 ≤ (Aj j).card := (Finset.mem_filter.mp hj).2.2
    have hle : (Aj j).card ≤ m := by
      have hsub : Aj j ⊆ Finset.univ.filter fun i : Fin (m + 1) ↦ s i ∈ L j ∨ t i ∈ L j :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (Finset.mem_filter.mp hi).2⟩
      have hcard_le : (Aj j).card ≤ layerWeight L s t j := by
        rw [layerWeight_def]
        exact Finset.card_le_card hsub
      exact hcard_le.trans (hw_other j hne)
    refine layer_pdpc_on_finset (Aj j) (hcov j (Aj j).card hpos hle) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i₁ _ i₂ _ hEq
      exact hv_inj ((hw.layerNeighbor_eq_layerNeighbor_iff (hv_mem i₁) (hv_mem i₂)).mp hEq)
    · intro i₁ _ i₂ _ hEq
      exact ht_inj hEq
    · intro i _
      exact hw.layerNeighbor_mem (v_end i) j
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i _
      have hdiff : j ≠ hw.layerIndex (v_end i) := by
        rw [hw.layerIndex_eq_iff.mpr (hv_mem i)]
        exact hne
      exact hbip.mem_of_mem_adj' (hv_V₂ i) (hw.adj_layerNeighbor hdiff)
    · intro i _
      exact ht_V₂ i
  choose Q hQ_path hQ_disj hQ_sub hQ_cov using hlayer
  have ht_mem_Aj : ∀ i : Fin (m + 1), i ∈ Aj (hw.layerIndex (t i)) := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw.mem_layerIndex (t i)⟩
  have ht_ne_j₀ : ∀ i : Fin (m + 1), t i ∉ L j₀ → hw.layerIndex (t i) ≠ j₀ := fun i hti hEq ↦
    hti (hEq ▸ hw.mem_layerIndex (t i))
  have ht_mem_J : ∀ i : Fin (m + 1), t i ∉ L j₀ → hw.layerIndex (t i) ∈ J_other := fun i hti ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ne_j₀ i hti, Finset.card_pos.mpr ⟨i, ht_mem_Aj i⟩⟩
  have hadj_v : ∀ i : Fin (m + 1), t i ∉ L j₀ →
      G.Adj (v_end i) (hw.layerNeighbor (v_end i) (hw.layerIndex (t i))) := fun i hti ↦
    hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr (hv_mem i)]; exact ht_ne_j₀ i hti)
  let P : ∀ i : Fin (m + 1), G.Walk (s i) (t i) := fun i ↦
    if hti : t i ∈ L j₀ then
      (R i).copy rfl (hv_in i hti)
    else
      glue2 (R i) (Q (hw.layerIndex (t i)) (ht_mem_J i hti) i (ht_mem_Aj i)) (hadj_v i hti)
  have hP_supp : ∀ i w, w ∈ (P i).support ↔
      w ∈ (R i).support ∨
      ∃ hti : t i ∉ L j₀,
        w ∈ (Q (hw.layerIndex (t i)) (ht_mem_J i hti) i (ht_mem_Aj i)).support := fun i w ↦ by
    by_cases hti : t i ∈ L j₀
    · simp only [P, hti, ↓reduceDIte, Walk.support_copy, not_true_eq_false, IsEmpty.exists_iff,
        or_false]
    · simp only [P, hti, ↓reduceDIte, mem_support_glue2, not_false_eq_true, exists_true_left]
  let J : Finset (Fin ℓ) := J₀ ∪ J_other
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex J (Nat.succ_pos m)
    hs_inj ht_inj hst P ?_ ?_ ?_ ?_
  · intro i
    by_cases hti : t i ∈ L j₀
    · simp only [P, hti, ↓reduceDIte, Walk.isPath_copy]
      exact hR_path i
    · simp only [P, hti, ↓reduceDIte]
      refine isPath_glue2 (hR_path i) (hQ_path _ _ _ _) _ ?_
      exact List.disjoint_left.mpr fun w hwR hwQ ↦
        Set.disjoint_left.mp (hdisj_J₀_layer _ (ht_mem_J i hti))
          (hR_sub i w hwR) (hQ_sub _ _ _ _ w hwQ)
  · intro i₁ i₂ hne
    refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rw [hP_supp] at hw₁ hw₂
    rcases hw₁ with h1R | ⟨hti₁, h1Q⟩ <;> rcases hw₂ with h2R | ⟨hti₂, h2Q⟩
    · exact List.disjoint_left.mp (hR_disj hne) h1R h2R
    · exact Set.disjoint_left.mp (hdisj_J₀_layer _ (ht_mem_J i₂ hti₂))
        (hR_sub i₁ w h1R) (hQ_sub _ _ _ _ w h2Q)
    · exact Set.disjoint_left.mp (hdisj_J₀_layer _ (ht_mem_J i₁ hti₁))
        (hR_sub i₂ w h2R) (hQ_sub _ _ _ _ w h1Q)
    · have hj := hw.mem_inj (hQ_sub _ _ _ _ w h1Q) (hQ_sub _ _ _ _ w h2Q)
      have hi₁_mem : i₁ ∈ Aj (hw.layerIndex (t i₂)) := hj ▸ ht_mem_Aj i₁
      exact List.disjoint_left.mp (hQ_disj _ _ _ hi₁_mem _ (ht_mem_Aj i₂) hne)
        (mem_support_of_layer_eq Q hj _ _ (ht_mem_Aj i₁) hi₁_mem h1Q) h2Q
  · intro i w hwP
    rcases (hP_supp i w).mp hwP with hwR | ⟨hti, hwQ⟩
    · obtain ⟨j, hj₀, hwj⟩ := Set.mem_iUnion₂.mp (hR_sub i w hwR)
      exact Set.mem_biUnion (Finset.mem_union_left J_other hj₀) hwj
    · exact Set.mem_biUnion (Finset.mem_union_right J₀ (ht_mem_J i hti)) (hQ_sub _ _ _ _ w hwQ)
  · intro w hwU
    obtain ⟨j, hjJ, hwj⟩ := Set.mem_iUnion₂.mp hwU
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hjJ) with hj₀ | hjO
    · obtain ⟨i, hiR⟩ := hR_cov w (Set.mem_biUnion hj₀ hwj)
      exact ⟨i, (hP_supp i w).mpr (Or.inl hiR)⟩
    · obtain ⟨i, hiAj, hwi⟩ := hQ_cov j hjO w hwj
      have hj_ne : j ≠ j₀ := (Finset.mem_filter.mp hjO).2.1
      have hti_Lj : t i ∈ L j := (Finset.mem_filter.mp hiAj).2
      have hti_not : t i ∉ L j₀ := Set.disjoint_left.mp (hw.pairwise_disjoint hj_ne) hti_Lj
      have hj_eq : j = hw.layerIndex (t i) := (hw.layerIndex_eq_iff.mpr hti_Lj).symm
      exact ⟨i, (hP_supp i w).mpr (Or.inr ⟨hti_not,
        mem_support_of_layer_eq Q hj_eq hjO (ht_mem_J i hti_not) hiAj (ht_mem_Aj i) hwi⟩)⟩

/-- Subcase 4a: the path `Pbar r₀` containing `s (Fin.last m)` ends at a chosen white vertex
`v_{r₀}` (`t r₀.castSucc ∉ L j₀`). Splitting `Pbar r₀` immediately before `s (Fin.last m)`
exchanges the white endpoints of `r₀.castSucc` and `Fin.last m` on the base layer `J₀ = {j₀}`. -/
private theorem case4_subcase_a (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ}
    (hcov : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (ht_last : t (Fin.last m) ∉ L j₀)
    (hw_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ m)
    {b₀ : Fin m → V} (hb₀_mem : ∀ r, b₀ r ∈ L j₀) (hb₀_V₂ : ∀ r, b₀ r ∈ V₂)
    (hb₀_in : ∀ r : Fin m, t r.castSucc ∈ L j₀ → b₀ r = t r.castSucc)
    (Pbar : ∀ r : Fin m, G.Walk (s r.castSucc) (b₀ r))
    (hPbar_path : ∀ r, (Pbar r).IsPath)
    (hPbar_disj : Pairwise (fun r₁ r₂ ↦ (Pbar r₁).support.Disjoint (Pbar r₂).support))
    (hPbar_sub : ∀ r, ∀ w ∈ (Pbar r).support, w ∈ L j₀)
    (hPbar_cov : ∀ w ∈ L j₀, ∃ r : Fin m, w ∈ (Pbar r).support)
    {r₀ : Fin m} (hs_last_mem : s (Fin.last m) ∈ (Pbar r₀).support)
    (ht_r₀ : t r₀.castSucc ∉ L j₀) :
    G.HasPairedPathCover s t := by
  classical
  have hs_last_ne : s (Fin.last m) ≠ s r₀.castSucc :=
    fun hEq ↦ Fin.castSucc_ne_last r₀ (hs_inj hEq).symm
  obtain ⟨v_mid, hadj_mid, Q₁, Q₂, -, hQ₁_path, hQ₂_path, hQ_disj, hQ_supp⟩ :=
    (hPbar_path r₀).split_before_mem hs_last_mem hs_last_ne
  have hv_mid_L : v_mid ∈ L j₀ :=
    hPbar_sub r₀ v_mid ((hQ_supp v_mid).mpr (Or.inl (Walk.end_mem_support Q₁)))
  have hv_mid_V₂ : v_mid ∈ V₂ :=
    hbip.mem_of_mem_adj (hs_V₁ (Fin.last m)) hadj_mid.symm
  let v_end : Fin (m + 1) → V :=
    Fin.lastCases (b₀ r₀) fun r ↦ if r = r₀ then v_mid else b₀ r
  let R : ∀ i : Fin (m + 1), G.Walk (s i) (v_end i) :=
    Fin.lastCases (motive := fun i ↦ G.Walk (s i) (v_end i))
      (Q₂.copy rfl (by simp [v_end]))
      (fun r ↦
        if hr : r = r₀ then Q₁.copy (by rw [hr]) (by simp [v_end, hr])
        else (Pbar r).copy rfl (by simp [v_end, hr]))
  have hR_last : ∀ w, w ∈ (R (Fin.last m)).support ↔ w ∈ Q₂.support := fun w ↦ by simp [R]
  have hR_r₀ : ∀ w, w ∈ (R r₀.castSucc).support ↔ w ∈ Q₁.support := fun w ↦ by simp [R]
  have hR_ne : ∀ r : Fin m, r ≠ r₀ →
      ∀ w, w ∈ (R r.castSucc).support ↔ w ∈ (Pbar r).support := fun r hr w ↦ by simp [R, hr]
  have hR_last_disj : ∀ r : Fin m, (R (Fin.last m)).support.Disjoint (R r.castSucc).support := by
    intro r
    refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have hwQ₂ : w ∈ Q₂.support := (hR_last w).mp hw₁
    by_cases hr : r = r₀
    · subst r
      exact List.disjoint_left.mp hQ_disj ((hR_r₀ w).mp hw₂) hwQ₂
    · exact List.disjoint_left.mp (hPbar_disj (Ne.symm hr))
        ((hQ_supp w).mpr (Or.inr hwQ₂)) ((hR_ne r hr w).mp hw₂)
  refine complete_case4_from_base hw hbip hcov hlace heq_ex hs_inj ht_inj hs_V₁ ht_V₂ hw_other
    {j₀} (fun j hj hne ↦ absurd (Finset.mem_singleton.mp hj) hne)
    (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa [v_end] using hb₀_mem r₀
      | cast r => by_cases hr : r = r₀ <;> simp [v_end, hr, hv_mid_L, hb₀_mem])
    (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa [v_end] using hb₀_V₂ r₀
      | cast r => by_cases hr : r = r₀ <;> simp [v_end, hr, hv_mid_V₂, hb₀_V₂])
    (fun i hti ↦ by
      cases i using Fin.lastCases with
      | last => exact absurd hti ht_last
      | cast r =>
        have hr : r ≠ r₀ := fun hEq ↦ ht_r₀ (hEq ▸ hti)
        simpa [v_end, hr] using hb₀_in r hti)
    R ?_ ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [R] using hQ₂_path
    | cast r => by_cases hr : r = r₀ <;> simp [R, hr, hQ₁_path, hPbar_path]
  · intro i₁ i₂ hne
    cases i₁ using Fin.lastCases with
    | last =>
      cases i₂ using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast r₂ => exact hR_last_disj r₂
    | cast r₁ =>
      cases i₂ using Fin.lastCases with
      | last => exact (hR_last_disj r₁).symm
      | cast r₂ =>
        have hr_ne : r₁ ≠ r₂ := fun hEq ↦ hne (congrArg Fin.castSucc hEq)
        refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        have hmem : ∀ r : Fin m, w ∈ (R r.castSucc).support → w ∈ (Pbar r).support := fun r h ↦ by
          by_cases hr : r = r₀
          · subst r; exact (hQ_supp w).mpr (Or.inl ((hR_r₀ w).mp h))
          · exact (hR_ne r hr w).mp h
        exact List.disjoint_left.mp (hPbar_disj hr_ne) (hmem r₁ hw₁) (hmem r₂ hw₂)
  · intro i w hw
    refine Set.mem_biUnion (Finset.mem_singleton_self j₀) ?_
    cases i using Fin.lastCases with
    | last => exact hPbar_sub r₀ w ((hQ_supp w).mpr (Or.inr ((hR_last w).mp hw)))
    | cast r =>
      by_cases hr : r = r₀
      · subst r; exact hPbar_sub r₀ w ((hQ_supp w).mpr (Or.inl ((hR_r₀ w).mp hw)))
      · exact hPbar_sub r w ((hR_ne r hr w).mp hw)
  · intro w hwU
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
    rw [Finset.mem_coe, Finset.mem_singleton] at hj
    subst hj
    obtain ⟨r, hr⟩ := hPbar_cov w hwj
    by_cases hrr₀ : r = r₀
    · subst r
      rcases (hQ_supp w).mp hr with hw₁ | hw₂
      · exact ⟨r₀.castSucc, (hR_r₀ w).mpr hw₁⟩
      · exact ⟨Fin.last m, (hR_last w).mpr hw₂⟩
    · exact ⟨r.castSucc, (hR_ne r hrr₀ w).mpr hr⟩

/-- Subcase 4b: the path `Pbar r₀` containing `s (Fin.last m)` connects `s r₀.castSucc` to
`t r₀.castSucc ∈ L j₀`. Splitting `Pbar r₀` at the black interior vertex `s (Fin.last m)` yields
`s r₀.castSucc ~ u₀ — v_n — s (Fin.last m) — v₀ ~ t r₀.castSucc`; an unused layer `L j_empty`
(guaranteed by `m + 2 ≤ ℓ`) bridges `u₀` to `v₀`, forming a base cover of `J₀ = {j_empty, j₀}`. -/
private theorem case4_subcase_b (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ} (hm : 1 ≤ m) (hℓ : m + 2 ≤ ℓ)
    (hcov : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (ht_last : t (Fin.last m) ∉ L j₀)
    (hw_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ m)
    {b₀ : Fin m → V} (hb₀_mem : ∀ r, b₀ r ∈ L j₀) (hb₀_V₂ : ∀ r, b₀ r ∈ V₂)
    (hb₀_in : ∀ r : Fin m, t r.castSucc ∈ L j₀ → b₀ r = t r.castSucc)
    (Pbar : ∀ r : Fin m, G.Walk (s r.castSucc) (b₀ r))
    (hPbar_path : ∀ r, (Pbar r).IsPath)
    (hPbar_disj : Pairwise (fun r₁ r₂ ↦ (Pbar r₁).support.Disjoint (Pbar r₂).support))
    (hPbar_sub : ∀ r, ∀ w ∈ (Pbar r).support, w ∈ L j₀)
    (hPbar_cov : ∀ w ∈ L j₀, ∃ r : Fin m, w ∈ (Pbar r).support)
    {r₀ : Fin m} (hs_last_mem : s (Fin.last m) ∈ (Pbar r₀).support)
    (ht_r₀ : t r₀.castSucc ∈ L j₀) :
    G.HasPairedPathCover s t := by
  classical
  have hs_last_ne_a : s (Fin.last m) ≠ s r₀.castSucc :=
    fun hEq ↦ Fin.castSucc_ne_last r₀ (hs_inj hEq).symm
  have hs_last_ne_b : s (Fin.last m) ≠ b₀ r₀ :=
    fun hEq ↦ Set.disjoint_left.mp hbip.disjoint (hs_V₁ (Fin.last m)) (hEq ▸ hb₀_V₂ r₀)
  obtain ⟨u₀, v_n, v₀, Q₁, Q₂, _, hvn_z, _, hu₀_V₁, hvn_V₂, hv₀_V₂, hQ₁_path, hQ₂_path,
      hQ₁₂_disj, hQ₁_vnz, hQ₂_vnz, hPbar_r₀_supp⟩ :=
    split_path_at_black_interior hbip (hs_V₁ r₀.castSucc) (hs_V₁ (Fin.last m))
      (hPbar_path r₀) hs_last_mem hs_last_ne_a hs_last_ne_b
  have hQ₁_sub : ∀ w ∈ Q₁.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₀ w ((hPbar_r₀_supp w).mpr (Or.inl hw))
  have hQ₂_sub : ∀ w ∈ Q₂.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₀ w ((hPbar_r₀_supp w).mpr (Or.inr (Or.inr hw)))
  have hu₀_L : u₀ ∈ L j₀ := hQ₁_sub u₀ (Walk.end_mem_support Q₁)
  have hv₀_L : v₀ ∈ L j₀ := hQ₂_sub v₀ (Walk.start_mem_support Q₂)
  have hvn_L : v_n ∈ L j₀ :=
    hPbar_sub r₀ v_n ((hPbar_r₀_supp v_n).mpr (Or.inr (Or.inl (by simp))))
  let T_out : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ t i ∉ L j₀
  have hTout_card : T_out.card ≤ m := by
    have hr₀_not : r₀.castSucc ∉ T_out := by simp [T_out, ht_r₀]
    have hsub : T_out ⊆ Finset.univ.erase r₀.castSucc := fun i hi ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ hr₀_not (hEq ▸ hi), Finset.mem_univ i⟩
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  let B : Finset (Fin ℓ) := insert j₀ (T_out.image fun i ↦ hw.layerIndex (t i))
  have hB_lt : B.card < Fintype.card (Fin ℓ) := by
    calc
      B.card ≤ (T_out.image fun i ↦ hw.layerIndex (t i)).card + 1 := Finset.card_insert_le _ _
      _ ≤ T_out.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ < Fintype.card (Fin ℓ) := by rw [Fintype.card_fin]; omega
  obtain ⟨j_empty, hj_empty_notB⟩ := exists_not_mem_finset_of_card_lt hB_lt
  have hj₀_empty : j₀ ≠ j_empty :=
    fun hEq ↦ hj_empty_notB (hEq ▸ Finset.mem_insert_self j₀ _)
  have ht_not_empty : ∀ i : Fin (m + 1), t i ∉ L j_empty := fun i hti ↦ by
    have hti_not_j₀ : t i ∉ L j₀ :=
      Set.disjoint_right.mp (hw.pairwise_disjoint hj₀_empty) hti
    have hi_Tout : i ∈ T_out := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti_not_j₀⟩
    exact hj_empty_notB (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, hi_Tout, hw.layerIndex_eq_iff.mpr hti⟩))
  obtain ⟨H, hadj_u₀, hadj_v₀, hH_path, hH_sub, hH_cov⟩ :=
    cross_layer_ham_path hw hbip hj₀_empty (hcov j_empty 1 le_rfl hm)
      hu₀_L hv₀_L (Or.inl ⟨hu₀_V₁, hv₀_V₂⟩)
  let E_last : G.Walk (s (Fin.last m)) v_n := edgeWalk hvn_z.symm
  have hE_supp : ∀ w, w ∈ E_last.support ↔ w ∈ [v_n, s (Fin.last m)] := fun w ↦ by
    simp [E_last, or_comm]
  let P_r₀ : G.Walk (s r₀.castSucc) (b₀ r₀) := glue3 Q₁ H Q₂ hadj_u₀ hadj_v₀.symm
  have hP_r₀_path : P_r₀.IsPath :=
    isPath_glue3 hQ₁_path hH_path hQ₂_path hadj_u₀ hadj_v₀.symm
      (hw.disjoint_support_of_layers hj₀_empty hQ₁_sub hH_sub) hQ₁₂_disj
      (hw.disjoint_support_of_layers hj₀_empty.symm hH_sub hQ₂_sub)
  let v_end : Fin (m + 1) → V := Fin.lastCases v_n b₀
  let R : ∀ i : Fin (m + 1), G.Walk (s i) (v_end i) :=
    Fin.lastCases (motive := fun i ↦ G.Walk (s i) (v_end i))
      (E_last.copy rfl (by simp [v_end]))
      (fun r ↦
        if hr : r = r₀ then P_r₀.copy (by rw [hr]) (by simp [v_end, hr])
        else (Pbar r).copy rfl (by simp [v_end]))
  have hR_last : ∀ w, w ∈ (R (Fin.last m)).support ↔ w ∈ [v_n, s (Fin.last m)] := fun w ↦ by
    simp [R, hE_supp]
  have hR_r₀ : ∀ w, w ∈ (R r₀.castSucc).support ↔
      w ∈ Q₁.support ∨ w ∈ H.support ∨ w ∈ Q₂.support := fun w ↦ by
    simp [R, P_r₀]
  have hR_ne : ∀ r : Fin m, r ≠ r₀ →
      ∀ w, w ∈ (R r.castSucc).support ↔ w ∈ (Pbar r).support := fun r hr w ↦ by simp [R, hr]
  have hR_last_disj : ∀ r : Fin m, (R (Fin.last m)).support.Disjoint (R r.castSucc).support := by
    intro r
    refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have hw_mid : w ∈ [v_n, s (Fin.last m)] := (hR_last w).mp hw₁
    have hw_L : w ∈ L j₀ := hPbar_sub r₀ w ((hPbar_r₀_supp w).mpr (Or.inr (Or.inl hw_mid)))
    by_cases hr : r = r₀
    · subst r
      rcases (hR_r₀ w).mp hw₂ with h1 | hH | h2
      · exact List.disjoint_left.mp hQ₁_vnz h1 hw_mid
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀_empty) hw_L (hH_sub w hH)
      · exact List.disjoint_left.mp hQ₂_vnz h2 hw_mid
    · exact List.disjoint_left.mp (hPbar_disj (Ne.symm hr))
        ((hPbar_r₀_supp w).mpr (Or.inr (Or.inl hw_mid))) ((hR_ne r hr w).mp hw₂)
  let J₀ : Finset (Fin ℓ) := insert j_empty {j₀}
  refine complete_case4_from_base hw hbip hcov hlace heq_ex hs_inj ht_inj hs_V₁ ht_V₂ hw_other
    J₀ (fun j hj hne ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact ht_not_empty
      · exact absurd (Finset.mem_singleton.mp hj') hne)
    (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa [v_end] using hvn_L
      | cast r => simpa [v_end] using hb₀_mem r)
    (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa [v_end] using hvn_V₂
      | cast r => simpa [v_end] using hb₀_V₂ r)
    (fun i hti ↦ by
      cases i using Fin.lastCases with
      | last => exact absurd hti ht_last
      | cast r => simpa [v_end] using hb₀_in r hti)
    R ?_ ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [R, E_last] using isPath_edgeWalk hvn_z.symm
    | cast r => by_cases hr : r = r₀ <;> simp [R, hr, hP_r₀_path, hPbar_path]
  · intro i₁ i₂ hne
    cases i₁ using Fin.lastCases with
    | last =>
      cases i₂ using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast r₂ => exact hR_last_disj r₂
    | cast r₁ =>
      cases i₂ using Fin.lastCases with
      | last => exact (hR_last_disj r₁).symm
      | cast r₂ =>
        have hr_ne : r₁ ≠ r₂ := fun hEq ↦ hne (congrArg Fin.castSucc hEq)
        refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        have hdisj_r₀ : ∀ r : Fin m, r ≠ r₀ →
            w ∈ (R r₀.castSucc).support → w ∈ (R r.castSucc).support → False := fun r hr h0 h1 ↦ by
          have hwP : w ∈ (Pbar r).support := (hR_ne r hr w).mp h1
          rcases (hR_r₀ w).mp h0 with hQ1 | hH | hQ2
          · exact List.disjoint_left.mp (hPbar_disj hr.symm)
              ((hPbar_r₀_supp w).mpr (Or.inl hQ1)) hwP
          · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀_empty)
              (hPbar_sub r w hwP) (hH_sub w hH)
          · exact List.disjoint_left.mp (hPbar_disj hr.symm)
              ((hPbar_r₀_supp w).mpr (Or.inr (Or.inr hQ2))) hwP
        by_cases hr₁ : r₁ = r₀
        · subst r₁; exact hdisj_r₀ r₂ hr_ne.symm hw₁ hw₂
        · by_cases hr₂ : r₂ = r₀
          · subst r₂; exact hdisj_r₀ r₁ hr₁ hw₂ hw₁
          · exact List.disjoint_left.mp (hPbar_disj hr_ne)
              ((hR_ne r₁ hr₁ w).mp hw₁) ((hR_ne r₂ hr₂ w).mp hw₂)
  · intro i w hw
    have mem_j₀ : ∀ {x}, x ∈ L j₀ → x ∈ ⋃ j ∈ (J₀ : Set (Fin ℓ)), L j := fun hx ↦
      Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₀)) hx
    cases i using Fin.lastCases with
    | last =>
      exact mem_j₀ (hPbar_sub r₀ w ((hPbar_r₀_supp w).mpr (Or.inr (Or.inl ((hR_last w).mp hw)))))
    | cast r =>
      by_cases hr : r = r₀
      · subst r
        rcases (hR_r₀ w).mp hw with h1 | hH | h2
        · exact mem_j₀ (hQ₁_sub w h1)
        · exact Set.mem_biUnion (Finset.mem_insert_self j_empty _) (hH_sub w hH)
        · exact mem_j₀ (hQ₂_sub w h2)
      · exact mem_j₀ (hPbar_sub r w ((hR_ne r hr w).mp hw))
  · intro w hwU
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hj) with rfl | hj'
    · exact ⟨r₀.castSucc, (hR_r₀ w).mpr (Or.inr (Or.inl (hH_cov w hwj)))⟩
    · rw [Finset.mem_singleton] at hj'
      subst hj'
      obtain ⟨r, hr⟩ := hPbar_cov w hwj
      by_cases hrr₀ : r = r₀
      · subst r
        rcases (hPbar_r₀_supp w).mp hr with hw₁ | hwmid | hw₂
        · exact ⟨r₀.castSucc, (hR_r₀ w).mpr (Or.inl hw₁)⟩
        · exact ⟨Fin.last m, (hR_last w).mpr hwmid⟩
        · exact ⟨r₀.castSucc, (hR_r₀ w).mpr (Or.inr (Or.inr hw₂))⟩
      · exact ⟨r.castSucc, (hR_ne r hrr₀ w).mpr hr⟩

/-- One-sided single-layer-containment paired path cover: if all source endpoints `s i` lie in a
single layer `L j₀`, at least one target endpoint `t i` lies outside `L j₀`, and every other layer
`L j` (`j ≠ j₀`) has weight `w_j ≤ n - 1`, then `G` admits an `n`-PDPC between `s` and `t`. -/
theorem induction_case4_left (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : n + 1 ≤ ℓ)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 2 * (n - 1) ≤ (L j).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hs_j₀ : ∀ i, s i ∈ L j₀)
    (ht_not : ∃ i, t i ∉ L j₀)
    (hw_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ n - 1) :
    G.HasPairedPathCover s t := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hfin : Finite V := hw.finite_of_layers_pdpc hlayers
  obtain ⟨_, hcov, hlace, heq_ex, hsplit⟩ :=
    layer_bipartite_data hbip (by omega) hlayers hcard
  have hcov' : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k := fun j k hk hkm ↦
    hcov j k hk (by omega)
  obtain ⟨i_out, hi_out⟩ := ht_not
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap i_out (Fin.last m)
  refine hasPairedPathCover_of_perm e ?_
  let s' : Fin (m + 1) → V := s ∘ e
  let t' : Fin (m + 1) → V := t ∘ e
  have hs'_inj : s'.Injective := hs_inj.comp e.injective
  have ht'_inj : t'.Injective := ht_inj.comp e.injective
  have hs'_V₁ : ∀ i, s' i ∈ V₁ := fun i ↦ hs_V₁ (e i)
  have ht'_V₂ : ∀ i, t' i ∈ V₂ := fun i ↦ ht_V₂ (e i)
  have hs'_j₀ : ∀ i, s' i ∈ L j₀ := fun i ↦ hs_j₀ (e i)
  have ht'_last : t' (Fin.last m) ∉ L j₀ := by
    simpa [t', e] using hi_out
  have hw'_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s' t' j ≤ m := fun j hj ↦ by
    rw [layerWeight_comp_equiv L s t e j]
    exact (hw_other j hj).trans (by omega)
  let I_in : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ t' r.castSucc ∈ L j₀
  let I_out : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ t' r.castSucc ∉ L j₀
  let F : Finset V := I_in.image fun r ↦ t' r.castSucc
  have hF_card : F.card + I_out.card ≤ (L j₀ ∩ V₂).ncard := by
    have hdisj : Disjoint I_in I_out :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : I_in ∪ I_out = Finset.univ := by
      ext r
      simp only [I_in, I_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    have hsum : I_in.card + I_out.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hF_le : F.card ≤ I_in.card := Finset.card_image_le
    have hV₂_ge : m ≤ (L j₀ ∩ V₂).ncard := by
      have hsp := hsplit j₀
      have hc := hcard j₀
      omega
    omega
  obtain ⟨f, hf_inj, hf_mem, hf_notF⟩ := exists_injective_mem_avoiding hF_card
  let eOut : {r : Fin m // r ∈ I_out} ≃ Fin I_out.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe I_out)
  let b₀ : Fin m → V := fun r ↦
    if hr : t' r.castSucc ∈ L j₀ then t' r.castSucc
    else f (eOut ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
  have hb₀_in : ∀ r : Fin m, t' r.castSucc ∈ L j₀ → b₀ r = t' r.castSucc := fun r hr ↦ by
    simp [b₀, hr]
  have hb₀_mem : ∀ r : Fin m, b₀ r ∈ L j₀ := fun r ↦ by
    by_cases hr : t' r.castSucc ∈ L j₀
    · simp [b₀, hr]
    · simp only [b₀, hr, ↓reduceDIte]
      exact (hf_mem _).1
  have hb₀_V₂ : ∀ r : Fin m, b₀ r ∈ V₂ := fun r ↦ by
    by_cases hr : t' r.castSucc ∈ L j₀
    · simp [b₀, hr, ht'_V₂]
    · simp only [b₀, hr, ↓reduceDIte]
      exact (hf_mem _).2
  have hb₀_inj : b₀.Injective := fun r₁ r₂ hEq ↦ by
    by_cases hr₁ : t' r₁.castSucc ∈ L j₀ <;> by_cases hr₂ : t' r₂.castSucc ∈ L j₀
    · simp only [b₀, hr₁, hr₂, ↓reduceDIte] at hEq
      exact Fin.castSucc_injective m (ht'_inj hEq)
    · simp only [b₀, hr₁, hr₂, ↓reduceDIte] at hEq
      have hmemF : t' r₁.castSucc ∈ F :=
        Finset.mem_image.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hr₁⟩, rfl⟩
      exact absurd (hEq ▸ hmemF) (hf_notF _)
    · simp only [b₀, hr₁, hr₂, ↓reduceDIte] at hEq
      have hmemF : t' r₂.castSucc ∈ F :=
        Finset.mem_image.mpr ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hr₂⟩, rfl⟩
      exact absurd (hEq.symm ▸ hmemF) (hf_notF _)
    · simp only [b₀, hr₁, hr₂, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (eOut.injective (hf_inj hEq))
  obtain ⟨Pbar, hPbar_path, hPbar_disj, hPbar_sub, hPbar_cov⟩ :=
    layer_pdpc_walks (hcov' j₀ m (by omega) le_rfl)
      (fun r₁ r₂ hEq ↦ Fin.castSucc_injective m (hs'_inj hEq))
      hb₀_inj (fun r ↦ hs'_j₀ r.castSucc) hb₀_mem (fun r ↦ hs'_V₁ r.castSucc) hb₀_V₂
  obtain ⟨r₀, hs_last_mem⟩ := hPbar_cov (s' (Fin.last m)) (hs'_j₀ (Fin.last m))
  by_cases ht_r₀ : t' r₀.castSucc ∈ L j₀
  · exact case4_subcase_b hw hbip (by omega) (by omega) hcov' hlace heq_ex
      hs'_inj ht'_inj hs'_V₁ ht'_V₂ ht'_last hw'_other
      hb₀_mem hb₀_V₂ hb₀_in Pbar hPbar_path hPbar_disj hPbar_sub hPbar_cov
      hs_last_mem ht_r₀
  · exact case4_subcase_a hw hbip hcov' hlace heq_ex
      hs'_inj ht'_inj hs'_V₁ ht'_V₂ ht'_last hw'_other
      hb₀_mem hb₀_V₂ hb₀_in Pbar hPbar_path hPbar_disj hPbar_sub hPbar_cov
      hs_last_mem ht_r₀

/-- Single-side layer containment paired path cover: if either all sources `s i` lie in `L j₀`
with some target `t i` outside `L j₀`, or all targets `t i` lie in `L j₀` with some source `s i`
outside `L j₀`, and every other layer `L j` (`j ≠ j₀`) has weight `w_j ≤ n - 1`, then `G` admits
an `n`-PDPC between `s` and `t`. -/
theorem induction_case4 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : n + 1 ≤ ℓ)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 2 * (n - 1) ≤ (L j).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ}
    (hsub : ((∀ i, s i ∈ L j₀) ∧ ∃ i, t i ∉ L j₀) ∨
      ((∀ i, t i ∈ L j₀) ∧ ∃ i, s i ∉ L j₀))
    (hw_other : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ n - 1) :
    G.HasPairedPathCover s t := by
  rcases hsub with ⟨hs_j₀, ht_not⟩ | ⟨ht_j₀, hs_not⟩
  · exact induction_case4_left hw hbip hn hℓ hlayers hcard hs_inj ht_inj hs_V₁ ht_V₂ hs_j₀ ht_not
      hw_other
  · have hw_other' : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L t s j ≤ n - 1 := fun j hj ↦ by
      rw [layerWeight_comm]
      exact hw_other j hj
    exact (induction_case4_left hw hbip.symm hn hℓ hlayers hcard ht_inj hs_inj ht_V₂ hs_V₁
      ht_j₀ hs_not hw_other').symm

end Case4

end Papers.arxiv_2402_11381
