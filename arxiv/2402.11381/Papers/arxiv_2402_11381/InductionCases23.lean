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
# Cases 2 and 3 of Proposition 1.6

This module formalizes Cases 2 and 3 of Proposition 1.6:

* Case 2 (`induction_case2`): all $2n$ endpoints $S \cup T$ lie in a single weld layer $L_{j_0}$
  (with $n \ge 3$ and $\ell \ge 3$ layers).
* Case 3 (`induction_case3`): all black endpoints $S$ lie in one weld layer $L_{j_1}$ and all
  white endpoints $T$ lie in a distinct weld layer $L_{j_2}$ (with $n \ge 3$ and $\ell \ge 4$
  layers).

## Main declarations

* `Papers.arxiv_2402_11381.induction_case2`: Proposition 1.6, Case 2
  ($S \cup T \subseteq L_{j_0}$).
* `Papers.arxiv_2402_11381.induction_case3`: Proposition 1.6, Case 3 ($S \subseteq L_{j_1}$ and
  $T \subseteq L_{j_2}$ with $j_1 \ne j_2$).

## Source correspondence

* `main.tex` (`\label{prop:inductionDPC}`, Cases 2 and 3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section Helpers

private lemma exists_two_other_layers {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j₀ : Fin ℓ) :
    ∃ j₁ j₂ : Fin ℓ, j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ := by
  have h1 : ({j₀} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    simp only [Finset.card_singleton, Fintype.card_fin]; omega
  obtain ⟨j₁, hj₁⟩ := exists_not_mem_finset_of_card_lt h1
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ hj₁ (by simp [h])
  have h2 : ({j₀, j₁} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    rw [Finset.card_pair hj₀₁, Fintype.card_fin]; omega
  obtain ⟨j₂, hj₂⟩ := exists_not_mem_finset_of_card_lt h2
  exact ⟨j₁, j₂, hj₀₁, fun h ↦ hj₂ (by simp [h]), fun h ↦ hj₂ (by simp [h])⟩

private lemma exists_two_other_layers_of_ne {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {j₁ j₂ : Fin ℓ}
    (hj₁₂ : j₁ ≠ j₂) :
    ∃ j₃ j₄ : Fin ℓ, j₁ ≠ j₃ ∧ j₁ ≠ j₄ ∧ j₂ ≠ j₃ ∧ j₂ ≠ j₄ ∧ j₃ ≠ j₄ := by
  have h3 : ({j₁, j₂} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    rw [Finset.card_pair hj₁₂, Fintype.card_fin]; omega
  obtain ⟨j₃, hj₃⟩ := exists_not_mem_finset_of_card_lt h3
  have h4 : (insert j₃ ({j₁, j₂} : Finset (Fin ℓ))).card < Fintype.card (Fin ℓ) := by
    rw [Finset.card_insert_of_notMem hj₃, Finset.card_pair hj₁₂, Fintype.card_fin]; omega
  obtain ⟨j₄, hj₄⟩ := exists_not_mem_finset_of_card_lt h4
  exact ⟨j₃, j₄, fun h ↦ hj₃ (by simp [h]), fun h ↦ hj₄ (by simp [h]),
    fun h ↦ hj₃ (by simp [h]), fun h ↦ hj₄ (by simp [h]), fun h ↦ hj₄ (by simp [h])⟩

private lemma fin2_pair_injective {α : Type*} {x y : α} (hxy : x ≠ y) :
    (fun k : Fin 2 ↦ if k = 0 then x else y).Injective := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · rfl
  · exact absurd (by simpa using hEq) hxy
  · exact absurd (by simpa using hEq.symm) hxy
  · rfl

private lemma pairwise_lastCases {m : ℕ} {R : Fin (m + 1) → Fin (m + 1) → Prop}
    (hsym : ∀ {a b}, R a b → R b a) (hlast : ∀ r : Fin m, R (Fin.last m) r.castSucc)
    (hcast : ∀ a b : Fin m, a ≠ b → R a.castSucc b.castSucc) : Pairwise R := by
  intro i₁ i₂ hne
  cases i₁ using Fin.lastCases with
  | last =>
    cases i₂ using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast r => exact hlast r
  | cast a =>
    cases i₂ using Fin.lastCases with
    | last => exact hsym (hlast a)
    | cast b => exact hcast a b (fun h ↦ hne (congrArg Fin.castSucc h))

private lemma adj_layerNeighbor_of_mem {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}
    (hw : IsWeld G L) {i j : ι} (hij : i ≠ j) {v : V} (hv : v ∈ L i) :
    G.Adj v (hw.layerNeighbor v j) :=
  hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hv]; exact hij.symm)

private lemma mem_pair_comm {α : Type*} {a b w : α} (h : w ∈ [a, b]) : w ∈ [b, a] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  exact h.symm

end Helpers

section Case2

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Single-layer-endpoint paired path cover when both `s (Fin.last m)` and `t (Fin.last m)` lie on
the same path `Pbar r₀` of the `m`-PDPC of `L j₀`. -/
private theorem induction_case2_same_path (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ} (hm : 1 ≤ m)
    (hcov : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hst : ∀ i r, s i ≠ t r)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ j₁ : Fin ℓ} (hj₀₁ : j₀ ≠ j₁)
    (Pbar : ∀ r : Fin m, G.Walk (s r.castSucc) (t r.castSucc))
    (hPbar_path : ∀ r, (Pbar r).IsPath)
    (hPbar_disj : Pairwise (fun r₁ r₂ ↦ (Pbar r₁).support.Disjoint (Pbar r₂).support))
    (hPbar_sub : ∀ r, ∀ w ∈ (Pbar r).support, w ∈ L j₀)
    (hPbar_cov : ∀ w ∈ L j₀, ∃ r, w ∈ (Pbar r).support)
    {r₀ : Fin m}
    (hs_mem : s (Fin.last m) ∈ (Pbar r₀).support)
    (ht_mem : t (Fin.last m) ∈ (Pbar r₀).support) :
    G.HasPairedPathCover s t := by
  classical
  obtain ⟨x, y, A₁, A₂, M, hopp, hA₁, hA₂, hM, hd₁₂, hd₁M, hd₂M, hsupp⟩ :=
    split_path_at_two_opp_color hbip (hs_V₁ r₀.castSucc) (ht_V₂ r₀.castSucc)
      (hs_V₁ (Fin.last m)) (ht_V₂ (Fin.last m)) (hPbar_path r₀) hs_mem ht_mem
      (hs_inj.ne (Fin.castSucc_ne_last r₀).symm)
      (ht_inj.ne (Fin.castSucc_ne_last r₀).symm)
  have hA₁_sub : ∀ w ∈ A₁.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₀ w ((hsupp w).mpr (Or.inl hw))
  have hA₂_sub : ∀ w ∈ A₂.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₀ w ((hsupp w).mpr (Or.inr (Or.inl hw)))
  have hM_sub : ∀ w ∈ M.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₀ w ((hsupp w).mpr (Or.inr (Or.inr hw)))
  obtain ⟨H, hadjx, hadjy, hH_path, hH_sub, hH_cov⟩ :=
    cross_layer_ham_path hw hbip hj₀₁ (hcov j₁ 1 le_rfl hm)
      (hA₁_sub x (Walk.end_mem_support A₁)) (hA₂_sub y (Walk.start_mem_support A₂)) hopp
  let P_r₀ : G.Walk (s r₀.castSucc) (t r₀.castSucc) := glue3 A₁ H A₂ hadjx hadjy.symm
  let P_cast : ∀ r : Fin m, G.Walk (s r.castSucc) (t r.castSucc) := fun r ↦
    if hr : r = r₀ then
      P_r₀.copy (congrArg (fun k : Fin m ↦ s k.castSucc) hr.symm)
        (congrArg (fun k : Fin m ↦ t k.castSucc) hr.symm)
    else Pbar r
  let P : ∀ i : Fin (m + 1), G.Walk (s i) (t i) :=
    Fin.lastCases (motive := fun i ↦ G.Walk (s i) (t i)) M P_cast
  have hP_last : ∀ w, w ∈ (P (Fin.last m)).support ↔ w ∈ M.support := fun w ↦ by simp [P]
  have hP_r₀ : ∀ w, w ∈ (P r₀.castSucc).support ↔
      w ∈ A₁.support ∨ w ∈ H.support ∨ w ∈ A₂.support := fun w ↦ by simp [P, P_cast, P_r₀]
  have hP_ne : ∀ r : Fin m, r ≠ r₀ → ∀ w, w ∈ (P r.castSucc).support ↔ w ∈ (Pbar r).support :=
    fun r hr w ↦ by simp [P, P_cast, hr]
  have hP_cases : ∀ r : Fin m, ∀ w ∈ (P r.castSucc).support,
      w ∈ (Pbar r).support ∨ (r = r₀ ∧ w ∈ H.support) := fun r w hw ↦ by
    by_cases hr : r = r₀
    · subst hr
      rcases (hP_r₀ w).mp hw with h1 | hH | h2
      · exact Or.inl ((hsupp w).mpr (Or.inl h1))
      · exact Or.inr ⟨rfl, hH⟩
      · exact Or.inl ((hsupp w).mpr (Or.inr (Or.inl h2)))
    · exact Or.inl ((hP_ne r hr w).mp hw)
  have hd_last : ∀ r : Fin m, (P (Fin.last m)).support.Disjoint (P r.castSucc).support := fun r ↦
    List.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rw [hP_last] at hw₁
      by_cases hr : r = r₀
      · subst hr
        rcases (hP_r₀ w).mp hw₂ with h1 | hH | h2
        · exact List.disjoint_left.mp hd₁M h1 hw₁
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁) (hM_sub w hw₁) (hH_sub w hH)
        · exact List.disjoint_left.mp hd₂M h2 hw₁
      · exact List.disjoint_left.mp (hPbar_disj (Ne.symm hr))
          ((hsupp w).mpr (Or.inr (Or.inr hw₁))) ((hP_ne r hr w).mp hw₂)
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex {j₀, j₁}
    (Nat.succ_pos m) hs_inj ht_inj hst P ?_ ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [P] using hM
    | cast r =>
      by_cases hr : r = r₀
      · simp only [P, Fin.lastCases_castSucc, P_cast, hr, ↓reduceDIte, Walk.isPath_copy]
        exact isPath_glue3 hA₁ hH_path hA₂ hadjx hadjy.symm
          (hw.disjoint_support_of_layers hj₀₁ hA₁_sub hH_sub) hd₁₂
          (hw.disjoint_support_of_layers hj₀₁.symm hH_sub hA₂_sub)
      · simp only [P, Fin.lastCases_castSucc, P_cast, hr, ↓reduceDIte]
        exact hPbar_path r
  · refine pairwise_lastCases (fun h ↦ h.symm) hd_last fun a b hab ↦
      List.disjoint_left.mpr fun w hwa hwb ↦ ?_
    rcases hP_cases a w hwa with hPa | ⟨ha0, hHa⟩ <;>
      rcases hP_cases b w hwb with hPb | ⟨hb0, hHb⟩
    · exact List.disjoint_left.mp (hPbar_disj hab) hPa hPb
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁) (hPbar_sub a w hPa) (hH_sub w hHb)
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁.symm)
        (hH_sub w hHa) (hPbar_sub b w hPb)
    · exact hab (ha0.trans hb0.symm)
  · intro i w hwP
    cases i using Fin.lastCases with
    | last => exact Set.mem_biUnion (by simp) (hM_sub w ((hP_last w).mp hwP))
    | cast r =>
      rcases hP_cases r w hwP with hPr | ⟨_, hH⟩
      · exact Set.mem_biUnion (by simp) (hPbar_sub r w hPr)
      · exact Set.mem_biUnion (by simp) (hH_sub w hH)
  · intro w hwU
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
    have hj' : j = j₀ ∨ j = j₁ := by simpa using hj
    rcases hj' with rfl | rfl
    · obtain ⟨r, hwr⟩ := hPbar_cov w hwj
      by_cases hr : r = r₀
      · subst hr
        rcases (hsupp w).mp hwr with hwA₁ | hwA₂ | hwM
        · exact ⟨r.castSucc, (hP_r₀ w).mpr (Or.inl hwA₁)⟩
        · exact ⟨r.castSucc, (hP_r₀ w).mpr (Or.inr (Or.inr hwA₂))⟩
        · exact ⟨Fin.last m, (hP_last w).mpr hwM⟩
      · exact ⟨r.castSucc, (hP_ne r hr w).mpr hwr⟩
    · exact ⟨r₀.castSucc, (hP_r₀ w).mpr (Or.inr (Or.inl (hH_cov w hwj)))⟩

/-- Single-layer-endpoint paired path cover when `s (Fin.last m)` and `t (Fin.last m)` lie on two
distinct paths `Pbar r₁` and `Pbar r₂` of the `m`-PDPC of `L j₀`. -/
private theorem induction_case2_diff_paths (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {m : ℕ} (hm : 2 ≤ m)
    (hcov : ∀ j : Fin ℓ, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin (m + 1) → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hst : ∀ i r, s i ≠ t r)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ j₁ j₂ : Fin ℓ} (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (Pbar : ∀ r : Fin m, G.Walk (s r.castSucc) (t r.castSucc))
    (hPbar_path : ∀ r, (Pbar r).IsPath)
    (hPbar_disj : Pairwise (fun r₁ r₂ ↦ (Pbar r₁).support.Disjoint (Pbar r₂).support))
    (hPbar_sub : ∀ r, ∀ w ∈ (Pbar r).support, w ∈ L j₀)
    (hPbar_cov : ∀ w ∈ L j₀, ∃ r, w ∈ (Pbar r).support)
    {r₁ r₂ : Fin m} (hr₁₂ : r₁ ≠ r₂)
    (hs_mem : s (Fin.last m) ∈ (Pbar r₁).support)
    (ht_mem : t (Fin.last m) ∈ (Pbar r₂).support) :
    G.HasPairedPathCover s t := by
  classical
  obtain ⟨u₁, v_n, v₁, Q₁₁, Q₁₂, -, hvns, -, hu₁_V₁, hvn_V₂, hv₁_V₂,
      hQ₁₁, hQ₁₂, hdQ₁, hdQ₁₁_vn, hdQ₁₂_vn, hsupp₁⟩ :=
    split_path_at_black_interior hbip (hs_V₁ r₁.castSucc) (hs_V₁ (Fin.last m))
      (hPbar_path r₁) hs_mem (hs_inj.ne (Fin.castSucc_ne_last r₁).symm)
      (hst (Fin.last m) r₁.castSucc)
  obtain ⟨u₂, u_n, v₂, Q₂₁, Q₂₂, -, htu_n, -, hu₂_V₁, hun_V₁, hv₂_V₂,
      hQ₂₁, hQ₂₂, hdQ₂, hdQ₂₁_un, hdQ₂₂_un, hsupp₂⟩ :=
    split_path_at_white_interior hbip (ht_V₂ r₂.castSucc) (ht_V₂ (Fin.last m))
      (hPbar_path r₂) ht_mem (hst r₂.castSucc (Fin.last m)).symm
      (ht_inj.ne (Fin.castSucc_ne_last r₂).symm)
  have hQ₁₁_sub : ∀ w ∈ Q₁₁.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₁ w ((hsupp₁ w).mpr (Or.inl hw))
  have hQ₁₂_sub : ∀ w ∈ Q₁₂.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₁ w ((hsupp₁ w).mpr (Or.inr (Or.inr hw)))
  have hQ₂₁_sub : ∀ w ∈ Q₂₁.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₂ w ((hsupp₂ w).mpr (Or.inl hw))
  have hQ₂₂_sub : ∀ w ∈ Q₂₂.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub r₂ w ((hsupp₂ w).mpr (Or.inr (Or.inr hw)))
  have hu₁_P : u₁ ∈ (Pbar r₁).support := (hsupp₁ u₁).mpr (Or.inl (Walk.end_mem_support Q₁₁))
  have hv₁_P : v₁ ∈ (Pbar r₁).support :=
    (hsupp₁ v₁).mpr (Or.inr (Or.inr (Walk.start_mem_support Q₁₂)))
  have hu₂_P : u₂ ∈ (Pbar r₂).support := (hsupp₂ u₂).mpr (Or.inl (Walk.end_mem_support Q₂₁))
  have hv₂_P : v₂ ∈ (Pbar r₂).support :=
    (hsupp₂ v₂).mpr (Or.inr (Or.inr (Walk.start_mem_support Q₂₂)))
  have hu₁_j₀ : u₁ ∈ L j₀ := hPbar_sub r₁ u₁ hu₁_P
  have hv₁_j₀ : v₁ ∈ L j₀ := hPbar_sub r₁ v₁ hv₁_P
  have hvn_j₀ : v_n ∈ L j₀ := hPbar_sub r₁ v_n ((hsupp₁ v_n).mpr (Or.inr (Or.inl (by simp))))
  have hu₂_j₀ : u₂ ∈ L j₀ := hPbar_sub r₂ u₂ hu₂_P
  have hv₂_j₀ : v₂ ∈ L j₀ := hPbar_sub r₂ v₂ hv₂_P
  have hun_j₀ : u_n ∈ L j₀ := hPbar_sub r₂ u_n ((hsupp₂ u_n).mpr (Or.inr (Or.inl (by simp))))
  have hu₁₂ : u₁ ≠ u₂ := fun hEq ↦ List.disjoint_left.mp (hPbar_disj hr₁₂) hu₁_P (hEq ▸ hu₂_P)
  have hv₁₂ : v₁ ≠ v₂ := fun hEq ↦ List.disjoint_left.mp (hPbar_disj hr₁₂) hv₁_P (hEq ▸ hv₂_P)
  let u₁s := hw.layerNeighbor u₁ j₁
  let u₂s := hw.layerNeighbor u₂ j₁
  let v₁s := hw.layerNeighbor v₁ j₁
  let v₂s := hw.layerNeighbor v₂ j₁
  have hadju₁ : G.Adj u₁ u₁s := adj_layerNeighbor_of_mem hw hj₀₁ hu₁_j₀
  have hadju₂ : G.Adj u₂ u₂s := adj_layerNeighbor_of_mem hw hj₀₁ hu₂_j₀
  have hadjv₁ : G.Adj v₁ v₁s := adj_layerNeighbor_of_mem hw hj₀₁ hv₁_j₀
  have hadjv₂ : G.Adj v₂ v₂s := adj_layerNeighbor_of_mem hw hj₀₁ hv₂_j₀
  let sj₁ : Fin 2 → V := fun k ↦ if k = 0 then v₁s else v₂s
  let tj₁ : Fin 2 → V := fun k ↦ if k = 0 then u₁s else u₂s
  obtain ⟨R, hR_path, hR_disj, hR_sub, hR_cov⟩ :=
    layer_pdpc_walks (hcov j₁ 2 (by omega) hm) (s := sj₁) (t := tj₁)
      (fin2_pair_injective fun hEq ↦
        hv₁₂ ((hw.layerNeighbor_eq_layerNeighbor_iff hv₁_j₀ hv₂_j₀).mp hEq))
      (fin2_pair_injective fun hEq ↦
        hu₁₂ ((hw.layerNeighbor_eq_layerNeighbor_iff hu₁_j₀ hu₂_j₀).mp hEq))
      (fun k ↦ by by_cases hk : k = 0 <;> simp [sj₁, hk, v₁s, v₂s])
      (fun k ↦ by by_cases hk : k = 0 <;> simp [tj₁, hk, u₁s, u₂s])
      (fun k ↦ by
        by_cases hk : k = 0
        · simp only [sj₁, hk, ↓reduceIte]; exact hbip.mem_of_mem_adj' hv₁_V₂ hadjv₁
        · simp only [sj₁, hk, ↓reduceIte]; exact hbip.mem_of_mem_adj' hv₂_V₂ hadjv₂)
      (fun k ↦ by
        by_cases hk : k = 0
        · simp only [tj₁, hk, ↓reduceIte]; exact hbip.mem_of_mem_adj hu₁_V₁ hadju₁
        · simp only [tj₁, hk, ↓reduceIte]; exact hbip.mem_of_mem_adj hu₂_V₁ hadju₂)
  let R₀ : G.Walk u₁s v₁s := (R 0).reverse.copy (by simp [tj₁]) (by simp [sj₁])
  let R₁ : G.Walk u₂s v₂s := (R 1).reverse.copy (by simp [tj₁]) (by simp [sj₁])
  have hR₀_supp : ∀ w, w ∈ R₀.support ↔ w ∈ (R 0).support := fun w ↦ by
    simp [R₀, Walk.support_reverse]
  have hR₁_supp : ∀ w, w ∈ R₁.support ↔ w ∈ (R 1).support := fun w ↦ by
    simp [R₁, Walk.support_reverse]
  obtain ⟨H₂, hadjvn, hadjun, hH₂_path, hH₂_sub, hH₂_cov⟩ :=
    cross_layer_ham_path hw hbip hj₀₂ (hcov j₂ 1 le_rfl (by omega))
      hvn_j₀ hun_j₀ (Or.inr ⟨hvn_V₂, hun_V₁⟩)
  let e_sn : G.Walk (s (Fin.last m)) v_n := edgeWalk hvns.symm
  let e_tn : G.Walk u_n (t (Fin.last m)) := edgeWalk htu_n.symm
  have he_sn_P : ∀ w ∈ e_sn.support, w ∈ (Pbar r₁).support := fun w hw ↦
    (hsupp₁ w).mpr (Or.inr (Or.inl (mem_pair_comm hw)))
  have he_tn_P : ∀ w ∈ e_tn.support, w ∈ (Pbar r₂).support := fun w hw ↦
    (hsupp₂ w).mpr (Or.inr (Or.inl (mem_pair_comm hw)))
  let P_last : G.Walk (s (Fin.last m)) (t (Fin.last m)) :=
    glue3 e_sn H₂ e_tn hadjvn hadjun.symm
  let P_r₁ : G.Walk (s r₁.castSucc) (t r₁.castSucc) := glue3 Q₁₁ R₀ Q₁₂ hadju₁ hadjv₁.symm
  let P_r₂ : G.Walk (s r₂.castSucc) (t r₂.castSucc) := glue3 Q₂₁ R₁ Q₂₂ hadju₂ hadjv₂.symm
  let P_cast : ∀ r : Fin m, G.Walk (s r.castSucc) (t r.castSucc) := fun r ↦
    if h1 : r = r₁ then
      P_r₁.copy (congrArg (fun k : Fin m ↦ s k.castSucc) h1.symm)
        (congrArg (fun k : Fin m ↦ t k.castSucc) h1.symm)
    else if h2 : r = r₂ then
      P_r₂.copy (congrArg (fun k : Fin m ↦ s k.castSucc) h2.symm)
        (congrArg (fun k : Fin m ↦ t k.castSucc) h2.symm)
    else Pbar r
  let P : ∀ i : Fin (m + 1), G.Walk (s i) (t i) :=
    Fin.lastCases (motive := fun i ↦ G.Walk (s i) (t i)) P_last P_cast
  have hP_last : ∀ w, w ∈ (P (Fin.last m)).support ↔
      w ∈ e_sn.support ∨ w ∈ H₂.support ∨ w ∈ e_tn.support := fun w ↦ by simp [P, P_last]
  have hP_r₁ : ∀ w, w ∈ (P r₁.castSucc).support ↔
      w ∈ Q₁₁.support ∨ w ∈ (R 0).support ∨ w ∈ Q₁₂.support := fun w ↦ by
    simp [P, P_cast, P_r₁, hR₀_supp]
  have hP_r₂ : ∀ w, w ∈ (P r₂.castSucc).support ↔
      w ∈ Q₂₁.support ∨ w ∈ (R 1).support ∨ w ∈ Q₂₂.support := fun w ↦ by
    simp [P, P_cast, P_r₂, hr₁₂.symm, hR₁_supp]
  have hP_other : ∀ r : Fin m, r ≠ r₁ → r ≠ r₂ → ∀ w,
      w ∈ (P r.castSucc).support ↔ w ∈ (Pbar r).support := fun r h1 h2 w ↦ by
    simp [P, P_cast, h1, h2]
  have hP_cases : ∀ r : Fin m, ∀ w ∈ (P r.castSucc).support,
      w ∈ (Pbar r).support ∨ (r = r₁ ∧ w ∈ (R 0).support) ∨ (r = r₂ ∧ w ∈ (R 1).support) :=
    fun r w hw ↦ by
      by_cases h1 : r = r₁
      · subst h1
        rcases (hP_r₁ w).mp hw with hq₁ | hR | hq₂
        · exact Or.inl ((hsupp₁ w).mpr (Or.inl hq₁))
        · exact Or.inr (Or.inl ⟨rfl, hR⟩)
        · exact Or.inl ((hsupp₁ w).mpr (Or.inr (Or.inr hq₂)))
      · by_cases h2 : r = r₂
        · subst h2
          rcases (hP_r₂ w).mp hw with hq₁ | hR | hq₂
          · exact Or.inl ((hsupp₂ w).mpr (Or.inl hq₁))
          · exact Or.inr (Or.inr ⟨rfl, hR⟩)
          · exact Or.inl ((hsupp₂ w).mpr (Or.inr (Or.inr hq₂)))
        · exact Or.inl ((hP_other r h1 h2 w).mp hw)
  have hd_last : ∀ r : Fin m, (P (Fin.last m)).support.Disjoint (P r.castSucc).support := fun r ↦
    List.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rcases (hP_last w).mp hw₁ with hsn | hH | htn
      · by_cases h1 : r = r₁
        · rw [h1] at hw₂
          rcases (hP_r₁ w).mp hw₂ with hq₁ | hR | hq₂
          · exact List.disjoint_left.mp hdQ₁₁_vn hq₁ (mem_pair_comm hsn)
          · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁)
              (hPbar_sub r₁ w (he_sn_P w hsn)) (hR_sub 0 w hR)
          · exact List.disjoint_left.mp hdQ₁₂_vn hq₂ (mem_pair_comm hsn)
        · rcases hP_cases r w hw₂ with hPr | ⟨_, hR⟩ | ⟨_, hR⟩
          · exact List.disjoint_left.mp (hPbar_disj (Ne.symm h1)) (he_sn_P w hsn) hPr
          · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁)
              (hPbar_sub r₁ w (he_sn_P w hsn)) (hR_sub 0 w hR)
          · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁)
              (hPbar_sub r₁ w (he_sn_P w hsn)) (hR_sub 1 w hR)
      · rcases hP_cases r w hw₂ with hPr | ⟨_, hR⟩ | ⟨_, hR⟩
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₂.symm)
            (hH₂_sub w hH) (hPbar_sub r w hPr)
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm)
            (hH₂_sub w hH) (hR_sub 0 w hR)
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm)
            (hH₂_sub w hH) (hR_sub 1 w hR)
      · by_cases h2 : r = r₂
        · rw [h2] at hw₂
          rcases (hP_r₂ w).mp hw₂ with hq₁ | hR | hq₂
          · exact List.disjoint_left.mp hdQ₂₁_un hq₁ (mem_pair_comm htn)
          · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁)
              (hPbar_sub r₂ w (he_tn_P w htn)) (hR_sub 1 w hR)
          · exact List.disjoint_left.mp hdQ₂₂_un hq₂ (mem_pair_comm htn)
        · rcases hP_cases r w hw₂ with hPr | ⟨_, hR⟩ | ⟨_, hR⟩
          · exact List.disjoint_left.mp (hPbar_disj (Ne.symm h2)) (he_tn_P w htn) hPr
          · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁)
              (hPbar_sub r₂ w (he_tn_P w htn)) (hR_sub 0 w hR)
          · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁)
              (hPbar_sub r₂ w (he_tn_P w htn)) (hR_sub 1 w hR)
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex {j₀, j₁, j₂}
    (Nat.succ_pos m) hs_inj ht_inj hst P ?_ ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [P, Fin.lastCases_last]
      exact isPath_glue3 (isPath_edgeWalk hvns.symm) hH₂_path (isPath_edgeWalk htu_n.symm)
        hadjvn hadjun.symm
        (hw.disjoint_support_of_layers hj₀₂ (fun w hw ↦ hPbar_sub r₁ w (he_sn_P w hw)) hH₂_sub)
        (List.disjoint_left.mpr fun w hw₁ hw₂ ↦
          List.disjoint_left.mp (hPbar_disj hr₁₂) (he_sn_P w hw₁) (he_tn_P w hw₂))
        (hw.disjoint_support_of_layers hj₀₂.symm hH₂_sub (fun w hw ↦ hPbar_sub r₂ w (he_tn_P w hw)))
    | cast r =>
      by_cases h1 : r = r₁
      · simp only [P, Fin.lastCases_castSucc, P_cast, h1, ↓reduceDIte, Walk.isPath_copy]
        exact isPath_glue3 hQ₁₁ (by simpa [R₀] using (hR_path 0).reverse) hQ₁₂ hadju₁ hadjv₁.symm
          (hw.disjoint_support_of_layers hj₀₁ hQ₁₁_sub (fun w hw ↦ hR_sub 0 w ((hR₀_supp w).mp hw)))
          hdQ₁
          (hw.disjoint_support_of_layers hj₀₁.symm
            (fun w hw ↦ hR_sub 0 w ((hR₀_supp w).mp hw)) hQ₁₂_sub)
      · by_cases h2 : r = r₂
        · subst h2
          simp only [P, Fin.lastCases_castSucc, P_cast, hr₁₂.symm, ↓reduceDIte, Walk.isPath_copy]
          exact isPath_glue3 hQ₂₁ (by simpa [R₁] using (hR_path 1).reverse) hQ₂₂ hadju₂ hadjv₂.symm
            (hw.disjoint_support_of_layers hj₀₁ hQ₂₁_sub
              (fun w hw ↦ hR_sub 1 w ((hR₁_supp w).mp hw)))
            hdQ₂
            (hw.disjoint_support_of_layers hj₀₁.symm
              (fun w hw ↦ hR_sub 1 w ((hR₁_supp w).mp hw)) hQ₂₂_sub)
        · simp only [P, Fin.lastCases_castSucc, P_cast, h1, h2, ↓reduceDIte]
          exact hPbar_path r
  · refine pairwise_lastCases (fun h ↦ h.symm) hd_last fun a b hab ↦
      List.disjoint_left.mpr fun w hwa hwb ↦ ?_
    rcases hP_cases a w hwa with hPa | ⟨ha1, hRa⟩ | ⟨ha2, hRa⟩ <;>
      rcases hP_cases b w hwb with hPb | ⟨hb1, hRb⟩ | ⟨hb2, hRb⟩
    · exact List.disjoint_left.mp (hPbar_disj hab) hPa hPb
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁) (hPbar_sub a w hPa) (hR_sub 0 w hRb)
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁) (hPbar_sub a w hPa) (hR_sub 1 w hRb)
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁.symm)
        (hR_sub 0 w hRa) (hPbar_sub b w hPb)
    · exact hab (ha1.trans hb1.symm)
    · exact List.disjoint_left.mp (hR_disj (by decide)) hRa hRb
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁.symm)
        (hR_sub 1 w hRa) (hPbar_sub b w hPb)
    · exact List.disjoint_left.mp (hR_disj (by decide)) hRa hRb
    · exact hab (ha2.trans hb2.symm)
  · intro i w hwP
    cases i using Fin.lastCases with
    | last =>
      rcases (hP_last w).mp hwP with hsn | hH | htn
      · exact Set.mem_biUnion (by simp) (hPbar_sub r₁ w (he_sn_P w hsn))
      · exact Set.mem_biUnion (by simp) (hH₂_sub w hH)
      · exact Set.mem_biUnion (by simp) (hPbar_sub r₂ w (he_tn_P w htn))
    | cast r =>
      rcases hP_cases r w hwP with hPr | ⟨_, hR⟩ | ⟨_, hR⟩
      · exact Set.mem_biUnion (by simp) (hPbar_sub r w hPr)
      · exact Set.mem_biUnion (by simp) (hR_sub 0 w hR)
      · exact Set.mem_biUnion (by simp) (hR_sub 1 w hR)
  · intro w hwU
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
    have hj' : j = j₀ ∨ j = j₁ ∨ j = j₂ := by simpa using hj
    rcases hj' with rfl | rfl | rfl
    · obtain ⟨r, hwr⟩ := hPbar_cov w hwj
      by_cases h1 : r = r₁
      · subst h1
        rcases (hsupp₁ w).mp hwr with hq₁ | hvn | hq₂
        · exact ⟨r.castSucc, (hP_r₁ w).mpr (Or.inl hq₁)⟩
        · exact ⟨Fin.last m, (hP_last w).mpr (Or.inl (mem_pair_comm hvn))⟩
        · exact ⟨r.castSucc, (hP_r₁ w).mpr (Or.inr (Or.inr hq₂))⟩
      · by_cases h2 : r = r₂
        · subst h2
          rcases (hsupp₂ w).mp hwr with hq₁ | hun | hq₂
          · exact ⟨r.castSucc, (hP_r₂ w).mpr (Or.inl hq₁)⟩
          · exact ⟨Fin.last m, (hP_last w).mpr (Or.inr (Or.inr (mem_pair_comm hun)))⟩
          · exact ⟨r.castSucc, (hP_r₂ w).mpr (Or.inr (Or.inr hq₂))⟩
        · exact ⟨r.castSucc, (hP_other r h1 h2 w).mpr hwr⟩
    · obtain ⟨⟨k, hk⟩, hwk⟩ := hR_cov w hwj
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact ⟨r₁.castSucc, (hP_r₁ w).mpr (Or.inr (Or.inl hwk))⟩
      · exact ⟨r₂.castSucc, (hP_r₂ w).mpr (Or.inr (Or.inl hwk))⟩
    · exact ⟨Fin.last m, (hP_last w).mpr (Or.inr (Or.inl (hH₂_cov w hwj)))⟩

/-- Single-layer-endpoint paired path cover ($S \cup T \subseteq L_{j_0}$): if all $2n$ endpoints
lie in a single weld layer `L j₀` (with `3 ≤ n` and `3 ≤ ℓ`), then `G` admits an `n`-PDPC between
`s` and `t`. -/
theorem induction_case2 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : 3 ≤ ℓ)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 2 * (n - 1) ≤ (L j).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hs_j₀ : ∀ i, s i ∈ L j₀) (ht_j₀ : ∀ i, t i ∈ L j₀) :
    G.HasPairedPathCover s t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨_, hcov, hlace, heq_ex, _⟩ := layer_bipartite_data hbip (by omega) hlayers hcard
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  obtain ⟨j₁, j₂, hj₀₁, hj₀₂, hj₁₂⟩ := exists_two_other_layers hℓ j₀
  obtain ⟨Pbar, hPbar_path, hPbar_disj, hPbar_sub, hPbar_cov⟩ :=
    layer_pdpc_walks (hcov j₀ m (by omega) le_rfl)
      (s := fun r : Fin m ↦ s r.castSucc) (t := fun r : Fin m ↦ t r.castSucc)
      (hs_inj.comp (Fin.castSucc_injective m)) (ht_inj.comp (Fin.castSucc_injective m))
      (fun r ↦ hs_j₀ r.castSucc) (fun r ↦ ht_j₀ r.castSucc)
      (fun r ↦ hs_V₁ r.castSucc) (fun r ↦ ht_V₂ r.castSucc)
  obtain ⟨r₁, hr₁⟩ := hPbar_cov (s (Fin.last m)) (hs_j₀ (Fin.last m))
  obtain ⟨r₂, hr₂⟩ := hPbar_cov (t (Fin.last m)) (ht_j₀ (Fin.last m))
  by_cases hr_eq : r₁ = r₂
  · exact induction_case2_same_path hw hbip (by omega) hcov hlace heq_ex hs_inj ht_inj hst
      hs_V₁ ht_V₂ hj₀₁ Pbar hPbar_path hPbar_disj hPbar_sub hPbar_cov hr₁ (hr_eq ▸ hr₂)
  · exact induction_case2_diff_paths hw hbip hm hcov hlace heq_ex hs_inj ht_inj hst
      hs_V₁ ht_V₂ hj₀₁ hj₀₂ hj₁₂ Pbar hPbar_path hPbar_disj hPbar_sub hPbar_cov hr_eq hr₁ hr₂

end Case2

section Case3

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Two-layer-separated paired path cover ($S \subseteq L_{j_1}$ and $T \subseteq L_{j_2}$ with
$j_1 \ne j_2$): if all black endpoints lie in `L j₁` and all white endpoints lie in a distinct
layer `L j₂` (with `3 ≤ n` and `4 ≤ ℓ`), then `G` admits an `n`-PDPC between `s` and `t`. -/
theorem induction_case3 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : 4 ≤ ℓ)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 2 * (n - 1) ≤ (L j).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (hs_j₁ : ∀ i, s i ∈ L j₁) (ht_j₂ : ∀ i, t i ∈ L j₂) :
    G.HasPairedPathCover s t := by
  classical
  have hfin : Finite V := hw.finite_of_layers_pdpc hlayers
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, hcov, hlace, heq_ex, hinter⟩ := layer_bipartite_data hbip (by omega) hlayers hcard
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  obtain ⟨j₃, j₄, hj₁₃, hj₁₄, hj₂₃, hj₂₄, hj₃₄⟩ := exists_two_other_layers_of_ne hℓ hj₁₂
  have hcard_j₁_V₂ : (∅ : Finset V).card + m ≤ (L j₁ ∩ V₂).ncard := by
    have h1 := hinter j₁
    have h2 := hcard j₁
    simp only [Finset.card_empty, zero_add]
    omega
  obtain ⟨v_init, hv_init_inj, hv_init_mem, _⟩ := exists_injective_mem_avoiding hcard_j₁_V₂
  obtain ⟨Pbar, hPbar_path, hPbar_disj, hPbar_sub, hPbar_cov⟩ :=
    layer_pdpc_walks (hcov j₁ m (by omega) le_rfl)
      (s := fun r : Fin m ↦ s r.castSucc) (t := v_init)
      (hs_inj.comp (Fin.castSucc_injective m)) hv_init_inj
      (fun r ↦ hs_j₁ r.castSucc) (fun r ↦ (hv_init_mem r).1)
      (fun r ↦ hs_V₁ r.castSucc) (fun r ↦ (hv_init_mem r).2)
  obtain ⟨r₁, hr₁⟩ := hPbar_cov (s (Fin.last m)) (hs_j₁ (Fin.last m))
  obtain ⟨w₁, hw₁s, A₁, A₂, -, hA₁_path, hA₂_path, hA_disj, hA_supp⟩ :=
    (hPbar_path r₁).split_before_mem hr₁ (hs_inj.ne (Fin.castSucc_ne_last r₁).symm)
  have hw₁_V₂ : w₁ ∈ V₂ := hbip.mem_of_mem_adj (hs_V₁ (Fin.last m)) hw₁s.symm
  let v' : Fin m → V := fun r ↦ if r = r₁ then w₁ else v_init r
  let v_n : V := v_init r₁
  have hv'_Pbar : ∀ r : Fin m, v' r ∈ (Pbar r).support := fun r ↦ by
    by_cases hr : r = r₁
    · subst hr
      simpa [v'] using (hA_supp w₁).mpr (Or.inl (Walk.end_mem_support A₁))
    · simp only [v', hr, ↓reduceIte]
      exact Walk.end_mem_support (Pbar r)
  have hv'_j₁ : ∀ r : Fin m, v' r ∈ L j₁ := fun r ↦ hPbar_sub r (v' r) (hv'_Pbar r)
  have hv'_V₂ : ∀ r : Fin m, v' r ∈ V₂ := fun r ↦ by
    by_cases hr : r = r₁
    · simp only [v', hr, ↓reduceIte]; exact hw₁_V₂
    · simp only [v', hr, ↓reduceIte]; exact (hv_init_mem r).2
  have hv'_inj : v'.Injective := fun a b hEq ↦ by
    by_contra hab
    exact List.disjoint_left.mp (hPbar_disj hab) (hv'_Pbar a) (hEq ▸ hv'_Pbar b)
  let u' : Fin m → V := fun r ↦ hw.layerNeighbor (v' r) j₂
  have hadjv' : ∀ r : Fin m, G.Adj (v' r) (u' r) := fun r ↦
    adj_layerNeighbor_of_mem hw hj₁₂ (hv'_j₁ r)
  have hu'_inj : u'.Injective := fun a b hEq ↦
    hv'_inj ((hw.layerNeighbor_eq_layerNeighbor_iff (hv'_j₁ a) (hv'_j₁ b)).mp hEq)
  have hu'_V₁ : ∀ r : Fin m, u' r ∈ V₁ := fun r ↦ hbip.mem_of_mem_adj' (hv'_V₂ r) (hadjv' r)
  obtain ⟨Phat, hPhat_path, hPhat_disj, hPhat_sub, hPhat_cov⟩ :=
    layer_pdpc_walks (hcov j₂ m (by omega) le_rfl)
      (s := u') (t := fun r : Fin m ↦ t r.castSucc)
      hu'_inj (ht_inj.comp (Fin.castSucc_injective m))
      (fun r ↦ hw.layerNeighbor_mem (v' r) j₂) (fun r ↦ ht_j₂ r.castSucc)
      hu'_V₁ (fun r ↦ ht_V₂ r.castSucc)
  obtain ⟨r₂, hr₂⟩ := hPhat_cov (t (Fin.last m)) (ht_j₂ (Fin.last m))
  have ht_ne_u' : t (Fin.last m) ≠ u' r₂ := fun hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hu'_V₁ r₂) (hEq ▸ ht_V₂ (Fin.last m))
  obtain ⟨u₀, u_n, v₀, B₁, B₂, -, htu_n, -, hu₀_V₁, hun_V₁, hv₀_V₂,
      hB₁_path, hB₂_path, hdB, hdB₁_un, hdB₂_un, hB_supp⟩ :=
    split_path_at_white_interior hbip (ht_V₂ r₂.castSucc) (ht_V₂ (Fin.last m))
      (hPhat_path r₂) hr₂ ht_ne_u' (ht_inj.ne (Fin.castSucc_ne_last r₂).symm)
  have hB₁_sub : ∀ w ∈ B₁.support, w ∈ L j₂ := fun w hw ↦
    hPhat_sub r₂ w ((hB_supp w).mpr (Or.inl hw))
  have hB₂_sub : ∀ w ∈ B₂.support, w ∈ L j₂ := fun w hw ↦
    hPhat_sub r₂ w ((hB_supp w).mpr (Or.inr (Or.inr hw)))
  have hun_j₂ : u_n ∈ L j₂ := hPhat_sub r₂ u_n ((hB_supp u_n).mpr (Or.inr (Or.inl (by simp))))
  obtain ⟨H₃, hadju₀, hadjv₀, hH₃_path, hH₃_sub, hH₃_cov⟩ :=
    cross_layer_ham_path hw hbip hj₂₃ (hcov j₃ 1 le_rfl (by omega))
      (hB₁_sub u₀ (Walk.end_mem_support B₁)) (hB₂_sub v₀ (Walk.start_mem_support B₂))
      (Or.inl ⟨hu₀_V₁, hv₀_V₂⟩)
  have hadjvn : G.Adj v_n (hw.layerNeighbor v_n j₄) :=
    adj_layerNeighbor_of_mem hw hj₁₄ (hv_init_mem r₁).1
  have hadjun : G.Adj u_n (hw.layerNeighbor u_n j₄) := adj_layerNeighbor_of_mem hw hj₂₄ hun_j₂
  obtain ⟨H₄, hH₄_path, hH₄_sub, hH₄_cov⟩ :=
    layer_ham_path_of_opp_color (hcov j₄ 1 le_rfl (by omega))
      (hw.layerNeighbor_mem v_n j₄) (hw.layerNeighbor_mem u_n j₄)
      (Or.inl ⟨hbip.mem_of_mem_adj' (hv_init_mem r₁).2 hadjvn,
        hbip.mem_of_mem_adj hun_V₁ hadjun⟩)
  let Q₁ : ∀ r : Fin m, G.Walk (s r.castSucc) (v' r) := fun r ↦
    if hr : r = r₁ then
      A₁.copy (congrArg (fun k : Fin m ↦ s k.castSucc) hr.symm) (by simp [v', hr])
    else (Pbar r).copy rfl (by simp [v', hr])
  let B_r₂ : G.Walk (u' r₂) (t r₂.castSucc) := glue3 B₁ H₃ B₂ hadju₀ hadjv₀.symm
  let Q₂ : ∀ r : Fin m, G.Walk (u' r) (t r.castSucc) := fun r ↦
    if hr : r = r₂ then
      B_r₂.copy (congrArg u' hr.symm) (congrArg (fun k : Fin m ↦ t k.castSucc) hr.symm)
    else Phat r
  let e_tn : G.Walk u_n (t (Fin.last m)) := edgeWalk htu_n.symm
  have hQ₁_path : ∀ r : Fin m, (Q₁ r).IsPath := fun r ↦ by
    by_cases hr : r = r₁
    · simp only [Q₁, hr, ↓reduceDIte, Walk.isPath_copy]; exact hA₁_path
    · simp only [Q₁, hr, ↓reduceDIte, Walk.isPath_copy]; exact hPbar_path r
  have hQ₁_Pbar : ∀ r : Fin m, ∀ w ∈ (Q₁ r).support, w ∈ (Pbar r).support := fun r w hw ↦ by
    by_cases hr : r = r₁
    · subst hr
      simp only [Q₁, ↓reduceDIte, Walk.support_copy] at hw
      exact (hA_supp w).mpr (Or.inl hw)
    · simpa [Q₁, hr] using hw
  have hQ₁_sub : ∀ r : Fin m, ∀ w ∈ (Q₁ r).support, w ∈ L j₁ := fun r w hw ↦
    hPbar_sub r w (hQ₁_Pbar r w hw)
  have hA₂_sub : ∀ w ∈ A₂.support, w ∈ L j₁ := fun w hw ↦
    hPbar_sub r₁ w ((hA_supp w).mpr (Or.inr hw))
  have hQ₁_disj : Pairwise (fun a b ↦ (Q₁ a).support.Disjoint (Q₁ b).support) := fun a b hab ↦
    List.disjoint_left.mpr fun w hwa hwb ↦
      List.disjoint_left.mp (hPbar_disj hab) (hQ₁_Pbar a w hwa) (hQ₁_Pbar b w hwb)
  have hQ₁_disj_A₂ : ∀ r : Fin m, (Q₁ r).support.Disjoint A₂.support := fun r ↦
    List.disjoint_left.mpr fun w hwr hwA ↦ by
      by_cases hr : r = r₁
      · subst hr
        simp only [Q₁, ↓reduceDIte, Walk.support_copy] at hwr
        exact List.disjoint_left.mp hA_disj hwr hwA
      · exact List.disjoint_left.mp (hPbar_disj hr) (hQ₁_Pbar r w hwr)
          ((hA_supp w).mpr (Or.inr hwA))
  have hQ₂_path : ∀ r : Fin m, (Q₂ r).IsPath := fun r ↦ by
    by_cases hr : r = r₂
    · simp only [Q₂, hr, ↓reduceDIte, Walk.isPath_copy]
      exact isPath_glue3 hB₁_path hH₃_path hB₂_path hadju₀ hadjv₀.symm
        (hw.disjoint_support_of_layers hj₂₃ hB₁_sub hH₃_sub) hdB
        (hw.disjoint_support_of_layers hj₂₃.symm hH₃_sub hB₂_sub)
    · simp only [Q₂, hr, ↓reduceDIte]; exact hPhat_path r
  have hQ₂_cases : ∀ r : Fin m, ∀ w ∈ (Q₂ r).support,
      w ∈ (Phat r).support ∨ (r = r₂ ∧ w ∈ H₃.support) := fun r w hw ↦ by
    by_cases hr : r = r₂
    · subst hr
      simp only [Q₂, ↓reduceDIte, Walk.support_copy, B_r₂, mem_support_glue3] at hw
      rcases hw with hwB₁ | hwH₃ | hwB₂
      · exact Or.inl ((hB_supp w).mpr (Or.inl hwB₁))
      · exact Or.inr ⟨rfl, hwH₃⟩
      · exact Or.inl ((hB_supp w).mpr (Or.inr (Or.inr hwB₂)))
    · simp only [Q₂, hr, ↓reduceDIte] at hw
      exact Or.inl hw
  have hQ₂_sub : ∀ r : Fin m, ∀ w ∈ (Q₂ r).support, w ∈ L j₂ ∨ w ∈ L j₃ := fun r w hw ↦ by
    rcases hQ₂_cases r w hw with hP | ⟨_, hH⟩
    · exact Or.inl (hPhat_sub r w hP)
    · exact Or.inr (hH₃_sub w hH)
  have hQ₂_disj : Pairwise (fun a b ↦ (Q₂ a).support.Disjoint (Q₂ b).support) := fun a b hab ↦
    List.disjoint_left.mpr fun w hwa hwb ↦ by
      rcases hQ₂_cases a w hwa with hPa | ⟨ha2, hHa⟩ <;>
        rcases hQ₂_cases b w hwb with hPb | ⟨hb2, hHb⟩
      · exact List.disjoint_left.mp (hPhat_disj hab) hPa hPb
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₃) (hPhat_sub a w hPa) (hH₃_sub w hHb)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₃.symm)
          (hH₃_sub w hHa) (hPhat_sub b w hPb)
      · exact hab (ha2.trans hb2.symm)
  have he_tn_Phat : ∀ w ∈ e_tn.support, w ∈ (Phat r₂).support := fun w hw ↦
    (hB_supp w).mpr (Or.inr (Or.inl (mem_pair_comm hw)))
  have he_tn_sub : ∀ w ∈ e_tn.support, w ∈ L j₂ := fun w hw ↦ hPhat_sub r₂ w (he_tn_Phat w hw)
  have hQ₂_disj_etn : ∀ r : Fin m, (Q₂ r).support.Disjoint e_tn.support := fun r ↦
    List.disjoint_left.mpr fun w hwr hwe ↦ by
      by_cases hr : r = r₂
      · subst hr
        simp only [Q₂, ↓reduceDIte, Walk.support_copy, B_r₂, mem_support_glue3] at hwr
        rcases hwr with hwB₁ | hwH₃ | hwB₂
        · exact List.disjoint_left.mp hdB₁_un hwB₁ (mem_pair_comm hwe)
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₃.symm)
            (hH₃_sub w hwH₃) (he_tn_sub w hwe)
        · exact List.disjoint_left.mp hdB₂_un hwB₂ (mem_pair_comm hwe)
      · simp only [Q₂, hr, ↓reduceDIte] at hwr
        exact List.disjoint_left.mp (hPhat_disj hr) hwr (he_tn_Phat w hwe)
  let P_last : G.Walk (s (Fin.last m)) (t (Fin.last m)) :=
    glue3 A₂ H₄ e_tn hadjvn hadjun.symm
  let P_cast : ∀ r : Fin m, G.Walk (s r.castSucc) (t r.castSucc) := fun r ↦
    glue2 (Q₁ r) (Q₂ r) (hadjv' r)
  let P : ∀ i : Fin (m + 1), G.Walk (s i) (t i) :=
    Fin.lastCases (motive := fun i ↦ G.Walk (s i) (t i)) P_last P_cast
  have hP_last : ∀ w, w ∈ (P (Fin.last m)).support ↔
      w ∈ A₂.support ∨ w ∈ H₄.support ∨ w ∈ e_tn.support := fun w ↦ by simp [P, P_last]
  have hP_cast : ∀ r : Fin m, ∀ w, w ∈ (P r.castSucc).support ↔
      w ∈ (Q₁ r).support ∨ w ∈ (Q₂ r).support := fun r w ↦ by simp [P, P_cast]
  have hd_Q₁_Q₂ : ∀ a b : Fin m, (Q₁ a).support.Disjoint (Q₂ b).support := fun a b ↦
    List.disjoint_left.mpr fun w hwa hwb ↦ by
      rcases hQ₂_sub b w hwb with hw2 | hw3
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hQ₁_sub a w hwa) hw2
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₃) (hQ₁_sub a w hwa) hw3
  have hd_last : ∀ r : Fin m, (P (Fin.last m)).support.Disjoint (P r.castSucc).support := fun r ↦
    List.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rcases (hP_last w).mp hw₁ with hwA | hwH | hwe <;>
        rcases (hP_cast r w).mp hw₂ with hwQ₁ | hwQ₂
      · exact List.disjoint_left.mp (hQ₁_disj_A₂ r) hwQ₁ hwA
      · rcases hQ₂_sub r w hwQ₂ with hw2 | hw3
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hA₂_sub w hwA) hw2
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₃) (hA₂_sub w hwA) hw3
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₄.symm)
          (hH₄_sub w hwH) (hQ₁_sub r w hwQ₁)
      · rcases hQ₂_sub r w hwQ₂ with hw2 | hw3
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₄.symm) (hH₄_sub w hwH) hw2
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₄.symm) (hH₄_sub w hwH) hw3
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm)
          (he_tn_sub w hwe) (hQ₁_sub r w hwQ₁)
      · exact List.disjoint_left.mp (hQ₂_disj_etn r) hwQ₂ hwe
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex {j₁, j₂, j₃, j₄}
    (Nat.succ_pos m) hs_inj ht_inj hst P ?_ ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [P, Fin.lastCases_last]
      exact isPath_glue3 hA₂_path hH₄_path (isPath_edgeWalk htu_n.symm) hadjvn hadjun.symm
        (hw.disjoint_support_of_layers hj₁₄ hA₂_sub hH₄_sub)
        (hw.disjoint_support_of_layers hj₁₂ hA₂_sub he_tn_sub)
        (hw.disjoint_support_of_layers hj₂₄.symm hH₄_sub he_tn_sub)
    | cast r =>
      simp only [P, Fin.lastCases_castSucc]
      exact isPath_glue2 (hQ₁_path r) (hQ₂_path r) (hadjv' r) (hd_Q₁_Q₂ r r)
  · refine pairwise_lastCases (fun h ↦ h.symm) hd_last fun a b hab ↦
      List.disjoint_left.mpr fun w hwa hwb ↦ ?_
    rcases (hP_cast a w).mp hwa with h1a | h2a <;> rcases (hP_cast b w).mp hwb with h1b | h2b
    · exact List.disjoint_left.mp (hQ₁_disj hab) h1a h1b
    · exact List.disjoint_left.mp (hd_Q₁_Q₂ a b) h1a h2b
    · exact List.disjoint_left.mp (hd_Q₁_Q₂ b a) h1b h2a
    · exact List.disjoint_left.mp (hQ₂_disj hab) h2a h2b
  · intro i w hwP
    cases i using Fin.lastCases with
    | last =>
      rcases (hP_last w).mp hwP with hwA | hwH | hwe
      · exact Set.mem_biUnion (by simp) (hA₂_sub w hwA)
      · exact Set.mem_biUnion (by simp) (hH₄_sub w hwH)
      · exact Set.mem_biUnion (by simp) (he_tn_sub w hwe)
    | cast r =>
      rcases (hP_cast r w).mp hwP with hwQ₁ | hwQ₂
      · exact Set.mem_biUnion (by simp) (hQ₁_sub r w hwQ₁)
      · rcases hQ₂_sub r w hwQ₂ with hw2 | hw3
        · exact Set.mem_biUnion (by simp) hw2
        · exact Set.mem_biUnion (by simp) hw3
  · intro w hwU
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
    have hj' : j = j₁ ∨ j = j₂ ∨ j = j₃ ∨ j = j₄ := by simpa using hj
    rcases hj' with rfl | rfl | rfl | rfl
    · obtain ⟨r, hwr⟩ := hPbar_cov w hwj
      by_cases hr : r = r₁
      · subst hr
        rcases (hA_supp w).mp hwr with hwA₁ | hwA₂
        · exact ⟨r.castSucc, (hP_cast r w).mpr (Or.inl (by simpa [Q₁] using hwA₁))⟩
        · exact ⟨Fin.last m, (hP_last w).mpr (Or.inl hwA₂)⟩
      · exact ⟨r.castSucc, (hP_cast r w).mpr (Or.inl (by simpa [Q₁, hr] using hwr))⟩
    · obtain ⟨r, hwr⟩ := hPhat_cov w hwj
      by_cases hr : r = r₂
      · subst hr
        rcases (hB_supp w).mp hwr with hwB₁ | hwun | hwB₂
        · exact ⟨r.castSucc, (hP_cast r w).mpr (Or.inr (by simp [Q₂, B_r₂, hwB₁]))⟩
        · exact ⟨Fin.last m, (hP_last w).mpr (Or.inr (Or.inr (mem_pair_comm hwun)))⟩
        · exact ⟨r.castSucc, (hP_cast r w).mpr (Or.inr (by simp [Q₂, B_r₂, hwB₂]))⟩
      · exact ⟨r.castSucc, (hP_cast r w).mpr (Or.inr (by simpa [Q₂, hr] using hwr))⟩
    · exact ⟨r₂.castSucc, (hP_cast r₂ w).mpr (Or.inr (by simp [Q₂, B_r₂, hH₃_cov w hwj]))⟩
    · exact ⟨Fin.last m, (hP_last w).mpr (Or.inr (Or.inl (hH₄_cov w hwj)))⟩

end Case3

end Papers.arxiv_2402_11381
