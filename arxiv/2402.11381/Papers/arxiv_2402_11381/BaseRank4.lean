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
public import Papers.arxiv_2402_11381.InductionCases23
public import Papers.arxiv_2402_11381.InductionCase4
public import Papers.arxiv_2402_11381.InductionStep

/-!
# Theorem 1.5(c): Rank-4 Bipartite Weld Base Case

This module proves the rank-4 base step (`\label{item:baserank4}`, part `(c)` of the proof of
Theorem 1.5 in `arXiv:2402.11381`) in its general bipartite-weld form: any bipartite weld `G` of
`ℓ ≥ 4` layers `G.induce (L j)` of order at least `6` that are side-prescribed `2`-to-`2` paired
disjoint path coverable is side-prescribed `3`-to-`3` paired disjoint path coverable with respect
to any ambient bipartition `(V₁, V₂)`.

Using `layerWeight_six_cases`, Cases 1–4 follow directly from `induction_case1`,
`induction_case2`, `induction_case3`, and `induction_case4` (since each layer satisfies
`|L j ∩ V₁| = |L j ∩ V₂| ≥ 3`). Cases 5 (`Case 5.1`, `Case 5.2`) and 6 are established directly
for `n = 3` under the weaker cardinality bound `|L j| ≥ 6` (where Proposition 1.6 requires
`|L j| ≥ 4n - 2 = 10`).

## Main declarations

* `Papers.arxiv_2402_11381.rank_four_weld_bipartitePairedPathCoverable`: bipartite welds of
  `ℓ ≥ 4` side-prescribed `2`-PDPC coverable layers of order at least `6` are side-prescribed
  `3`-PDPC coverable with respect to every bipartition `(V₁, V₂)`.

## Source correspondence

* `main.tex` (`\label{thm:transpositionDPC}`, part `(c)`
  `\label{item:baserank4}`, lines 451–521):
  * Cases 1–4 via Proposition 1.6 Cases 1–4 (`induction_case1`–`induction_case4`).
  * Case 5 (`Case 5.1` and `Case 5.2`, lines 470–511) and Case 6 (lines 513–520).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section Helpers

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

private lemma adj_layerNeighbor_of_mem (hw : IsWeld G L) {i j : ι} (hij : i ≠ j) {v : V}
    (hv : v ∈ L i) : G.Adj v (hw.layerNeighbor v j) :=
  hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hv]; exact hij.symm)

private lemma nil_sub_layer {j : ι} {v : V} (hv : v ∈ L j) :
    ∀ w ∈ (Walk.nil : G.Walk v v).support, w ∈ L j := fun _ hw ↦ by
  simp only [Walk.support_nil, List.mem_singleton] at hw
  exact hw ▸ hv

private lemma rev_sub_layer {j : ι} {a b : V} {p : G.Walk a b} (hp : ∀ w ∈ p.support, w ∈ L j) :
    ∀ w ∈ p.reverse.support, w ∈ L j :=
  fun w hw ↦ hp w (by simpa [Walk.support_reverse] using hw)

private lemma sub_biUnion {J : Finset ι} {j : ι} (hj : j ∈ J) {a b : V} {p : G.Walk a b}
    (hp : ∀ w ∈ p.support, w ∈ L j) : ∀ w ∈ p.support, w ∈ ⋃ k ∈ (J : Set ι), L k :=
  fun w hw ↦ Set.mem_biUnion hj (hp w hw)

private lemma sub_glue2 {S : Set V} {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    {hadj : G.Adj b c} (hp : ∀ w ∈ p.support, w ∈ S) (hq : ∀ w ∈ q.support, w ∈ S) :
    ∀ w ∈ (glue2 p q hadj).support, w ∈ S := fun w hw ↦
  ((mem_support_glue2 p q hadj w).mp hw).elim (hp w) (hq w)

private lemma sub_glue3 {S : Set V} {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    {p₁ : G.Walk a₁ b₁} {p₂ : G.Walk a₂ b₂} {p₃ : G.Walk a₃ b₃}
    {h₁₂ : G.Adj b₁ a₂} {h₂₃ : G.Adj b₂ a₃}
    (hp₁ : ∀ w ∈ p₁.support, w ∈ S) (hp₂ : ∀ w ∈ p₂.support, w ∈ S)
    (hp₃ : ∀ w ∈ p₃.support, w ∈ S) :
    ∀ w ∈ (glue3 p₁ p₂ p₃ h₁₂ h₂₃).support, w ∈ S :=
  sub_glue2 (sub_glue2 hp₁ hp₂) hp₃

private lemma disjoint_nil_left {v : V} {l : List V} (hv : v ∉ l) :
    (Walk.nil : G.Walk v v).support.Disjoint l :=
  List.disjoint_left.mpr fun _ hw hwl ↦ by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hv (hw ▸ hwl)

private lemma disjoint_nil_right {v : V} {l : List V} (hv : v ∉ l) :
    l.Disjoint (Walk.nil : G.Walk v v).support :=
  (disjoint_nil_left hv).symm

private lemma disjoint_rev_left {a b : V} {p : G.Walk a b} {l : List V}
    (h : p.support.Disjoint l) : p.reverse.support.Disjoint l :=
  List.disjoint_left.mpr fun _ hw ↦
    List.disjoint_left.mp h (by simpa [Walk.support_reverse] using hw)

private lemma disjoint_rev_right {a b : V} {p : G.Walk a b} {l : List V}
    (h : l.Disjoint p.support) : l.Disjoint p.reverse.support :=
  (disjoint_rev_left h.symm).symm

private lemma disjoint_glue3_left {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    {p₁ : G.Walk a₁ b₁} {p₂ : G.Walk a₂ b₂} {p₃ : G.Walk a₃ b₃}
    {h₁₂ : G.Adj b₁ a₂} {h₂₃ : G.Adj b₂ a₃} {l : List V}
    (h₁ : p₁.support.Disjoint l) (h₂ : p₂.support.Disjoint l) (h₃ : p₃.support.Disjoint l) :
    (glue3 p₁ p₂ p₃ h₁₂ h₂₃).support.Disjoint l :=
  disjoint_glue2_left (disjoint_glue2_left h₁ h₂) h₃

private lemma disjoint_glue3_right {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    {p₁ : G.Walk a₁ b₁} {p₂ : G.Walk a₂ b₂} {p₃ : G.Walk a₃ b₃}
    {h₁₂ : G.Adj b₁ a₂} {h₂₃ : G.Adj b₂ a₃} {l : List V}
    (h₁ : l.Disjoint p₁.support) (h₂ : l.Disjoint p₂.support) (h₃ : l.Disjoint p₃.support) :
    l.Disjoint (glue3 p₁ p₂ p₃ h₁₂ h₂₃).support :=
  (disjoint_glue3_left h₁.symm h₂.symm h₃.symm).symm

private lemma all_mem_of_layerWeight_eq {n : ℕ} {s t : Fin n → V} {j₀ : ι}
    (hw₀ : layerWeight L s t j₀ = n) : ∀ i : Fin n, s i ∈ L j₀ ∨ t i ∈ L j₀ := by
  classical
  have hcard : (Finset.univ.filter fun i : Fin n ↦ s i ∈ L j₀ ∨ t i ∈ L j₀).card =
      Fintype.card (Fin n) := by
    rw [← layerWeight_def, hw₀, Fintype.card_fin]
  have huniv := Finset.eq_univ_of_card _ hcard
  intro i
  have hi : i ∈ Finset.univ.filter fun r : Fin n ↦ s r ∈ L j₀ ∨ t r ∈ L j₀ := by
    rw [huniv]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

private lemma exists_perm_two_of_three {P : Fin 3 → Prop} [DecidablePred P]
    (hcard : (Finset.univ.filter P).card = 2) :
    ∃ e : Equiv.Perm (Fin 3), P (e 0) ∧ P (e 1) ∧ ¬ P (e 2) := by
  have hnot_all : ¬ ∀ i : Fin 3, P i := fun hall ↦ by
    have hEq : Finset.univ.filter P = Finset.univ := Finset.filter_eq_self.mpr fun i _ ↦ hall i
    have hc : (Finset.univ.filter P).card = 3 := by rw [hEq, Finset.card_univ, Fintype.card_fin]
    omega
  push Not at hnot_all
  obtain ⟨i₂, hi₂⟩ := hnot_all
  have hsub : Finset.univ.filter P ⊆ Finset.univ.erase i₂ := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun hEq ↦ hi₂ (hEq ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ i⟩
  have hce : (Finset.univ.erase i₂ : Finset (Fin 3)).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_univ, Fintype.card_fin]
  have hEq_set : Finset.univ.filter P = Finset.univ.erase i₂ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hP_of_ne : ∀ i : Fin 3, i ≠ i₂ → P i := fun i hi ↦ by
    have hm : i ∈ Finset.univ.filter P := by
      rw [hEq_set]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    exact (Finset.mem_filter.mp hm).2
  let e : Equiv.Perm (Fin 3) := Equiv.swap i₂ 2
  refine ⟨e, hP_of_ne (e 0) ?_, hP_of_ne (e 1) ?_, by simpa [e] using hi₂⟩
  · intro hEq
    have : (0 : Fin 3) = 2 := e.injective (hEq.trans (Equiv.swap_apply_right i₂ 2).symm)
    omega
  · intro hEq
    have : (1 : Fin 3) = 2 := e.injective (hEq.trans (Equiv.swap_apply_right i₂ 2).symm)
    omega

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
    exacts [rfl, absurd hEq ha, absurd hEq.symm ha, rfl]
  have ht'_inj : t'.Injective := fun k₁ k₂ hEq ↦ by
    fin_cases k₁ <;> fin_cases k₂
    exacts [rfl, absurd hEq hb, absurd hEq.symm hb, rfl]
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

private lemma split_layer_two_pdpc_first {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) {j : ι}
    (hcov₂ : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    {a₀ a₁ b₀ b₁ : V} (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (ha₀_L : a₀ ∈ L j) (ha₁_L : a₁ ∈ L j) (hb₀_L : b₀ ∈ L j) (hb₁_L : b₁ ∈ L j)
    (ha₀_V₁ : a₀ ∈ V₁) (ha₁_V₁ : a₁ ∈ V₁) (hb₀_V₂ : b₀ ∈ V₂) (hb₁_V₂ : b₁ ∈ V₂) :
    ∃ (P₀ : G.Walk a₀ b₀) (v₃ : V) (B₂ : G.Walk v₃ b₁),
      P₀.IsPath ∧ B₂.IsPath ∧ v₃ ∈ L j ∧ v₃ ∈ V₂ ∧ v₃ ≠ b₀ ∧
      a₁ ∉ P₀.support ∧ a₁ ∉ B₂.support ∧ P₀.support.Disjoint B₂.support ∧
      (∀ w ∈ P₀.support, w ∈ L j) ∧ (∀ w ∈ B₂.support, w ∈ L j) ∧
      ∀ w ∈ L j, w ∈ P₀.support ∨ w = a₁ ∨ w ∈ B₂.support := by
  obtain ⟨P₀, P₁, hP₀, hP₁, hdisj, hsub₀, hsub₁, hcov⟩ :=
    layer_two_pdpc hcov₂ ha hb ha₀_L ha₁_L hb₀_L hb₁_L ha₀_V₁ ha₁_V₁ hb₀_V₂ hb₁_V₂
  obtain ⟨v₃, _, B₂, hv₃_V₂, hB₂, ha₁_B₂, hsupp₁⟩ :=
    split_first_edge_of_opp_color hbip ha₁_V₁ hb₁_V₂ hP₁
  have hB₂_sub : ∀ w ∈ B₂.support, w ∈ L j := fun w hw ↦ hsub₁ w ((hsupp₁ w).mpr (Or.inr hw))
  refine ⟨P₀, v₃, B₂, hP₀, hB₂, hB₂_sub v₃ (Walk.start_mem_support B₂), hv₃_V₂,
    fun hEq ↦ List.disjoint_left.mp hdisj (Walk.end_mem_support P₀)
      (hEq ▸ (hsupp₁ v₃).mpr (Or.inr (Walk.start_mem_support B₂))),
    fun h ↦ List.disjoint_left.mp hdisj h (Walk.start_mem_support P₁), ha₁_B₂,
    List.disjoint_left.mpr fun w h0 hB ↦
      List.disjoint_left.mp hdisj h0 ((hsupp₁ w).mpr (Or.inr hB)),
    hsub₀, hB₂_sub, fun w hw ↦ ?_⟩
  rcases hcov w hw with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ((hsupp₁ w).mp h1)

private lemma split_layer_two_pdpc_last {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) {j : ι}
    (hcov₂ : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    {a₀ a₁ b₀ b₁ : V} (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (ha₀_L : a₀ ∈ L j) (ha₁_L : a₁ ∈ L j) (hb₀_L : b₀ ∈ L j) (hb₁_L : b₁ ∈ L j)
    (ha₀_V₁ : a₀ ∈ V₁) (ha₁_V₁ : a₁ ∈ V₁) (hb₀_V₂ : b₀ ∈ V₂) (hb₁_V₂ : b₁ ∈ V₂) :
    ∃ (P₀ : G.Walk a₀ b₀) (u₃ : V) (C₁ : G.Walk a₁ u₃),
      P₀.IsPath ∧ C₁.IsPath ∧ u₃ ∈ L j ∧ u₃ ∈ V₁ ∧
      b₁ ∉ P₀.support ∧ b₁ ∉ C₁.support ∧ P₀.support.Disjoint C₁.support ∧
      (∀ w ∈ P₀.support, w ∈ L j) ∧ (∀ w ∈ C₁.support, w ∈ L j) ∧
      ∀ w ∈ L j, w ∈ P₀.support ∨ w ∈ C₁.support ∨ w = b₁ := by
  obtain ⟨P₀, P₁, hP₀, hP₁, hdisj, hsub₀, hsub₁, hcov⟩ :=
    layer_two_pdpc hcov₂ ha hb ha₀_L ha₁_L hb₀_L hb₁_L ha₀_V₁ ha₁_V₁ hb₀_V₂ hb₁_V₂
  obtain ⟨u₃, _, C₁, hu₃_V₁, hC₁, hb₁_C₁, hsupp₁⟩ :=
    split_last_edge_of_opp_color hbip ha₁_V₁ hb₁_V₂ hP₁
  have hC₁_sub : ∀ w ∈ C₁.support, w ∈ L j := fun w hw ↦ hsub₁ w ((hsupp₁ w).mpr (Or.inl hw))
  refine ⟨P₀, u₃, C₁, hP₀, hC₁, hC₁_sub u₃ (Walk.end_mem_support C₁), hu₃_V₁,
    fun h ↦ List.disjoint_left.mp hdisj h (Walk.end_mem_support P₁), hb₁_C₁,
    List.disjoint_left.mpr fun w h0 hC ↦
      List.disjoint_left.mp hdisj h0 ((hsupp₁ w).mpr (Or.inl hC)),
    hsub₀, hC₁_sub, fun w hw ↦ ?_⟩
  rcases hcov w hw with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ((hsupp₁ w).mp h1)

private lemma layer_ham_split_after {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) {j : ι}
    (hcov₁ : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    {a b x : V} (ha_L : a ∈ L j) (hb_L : b ∈ L j) (hx_L : x ∈ L j)
    (ha_V₁ : a ∈ V₁) (hb_V₂ : b ∈ V₂) (hx_V₁ : x ∈ V₁) :
    ∃ (v₂ : V) (C₁ : G.Walk a x) (C₂ : G.Walk v₂ b),
      v₂ ∈ L j ∧ v₂ ∈ V₂ ∧ C₁.IsPath ∧ C₂.IsPath ∧ C₁.support.Disjoint C₂.support ∧
      (∀ w ∈ C₁.support, w ∈ L j) ∧ (∀ w ∈ C₂.support, w ∈ L j) ∧
      ∀ w ∈ L j, w ∈ C₁.support ∨ w ∈ C₂.support := by
  obtain ⟨P, hP, hsub, hcov⟩ :=
    layer_ham_path_of_opp_color hcov₁ ha_L hb_L (Or.inl ⟨ha_V₁, hb_V₂⟩)
  have hxb : x ≠ b := fun hEq ↦ Set.disjoint_left.mp hbip.disjoint hx_V₁ (hEq ▸ hb_V₂)
  obtain ⟨v₂, hxv, C₁, C₂, -, hC₁, hC₂, hdisj, hsupp⟩ := hP.split_after_mem (hcov x hx_L) hxb
  have hC₂_sub : ∀ w ∈ C₂.support, w ∈ L j := fun w hw ↦ hsub w ((hsupp w).mpr (Or.inr hw))
  exact ⟨v₂, C₁, C₂, hC₂_sub v₂ (Walk.start_mem_support C₂), hbip.mem_of_mem_adj hx_V₁ hxv,
    hC₁, hC₂, hdisj, fun w hw ↦ hsub w ((hsupp w).mpr (Or.inl hw)), hC₂_sub,
    fun w hw ↦ (hsupp w).mp (hcov w hw)⟩

private lemma layer_ham_split_before {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) {j : ι}
    (hcov₁ : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    {a b v₂ : V} (ha_L : a ∈ L j) (hb_L : b ∈ L j) (hv₂_L : v₂ ∈ L j)
    (ha_V₁ : a ∈ V₁) (hb_V₂ : b ∈ V₂) (hv₂_V₂ : v₂ ∈ V₂) :
    ∃ (u₃ : V) (C₁ : G.Walk a u₃) (C₂ : G.Walk v₂ b),
      u₃ ∈ L j ∧ u₃ ∈ V₁ ∧ C₁.IsPath ∧ C₂.IsPath ∧ C₁.support.Disjoint C₂.support ∧
      (∀ w ∈ C₁.support, w ∈ L j) ∧ (∀ w ∈ C₂.support, w ∈ L j) ∧
      ∀ w ∈ L j, w ∈ C₁.support ∨ w ∈ C₂.support := by
  obtain ⟨P, hP, hsub, hcov⟩ :=
    layer_ham_path_of_opp_color hcov₁ ha_L hb_L (Or.inl ⟨ha_V₁, hb_V₂⟩)
  have hva : v₂ ≠ a := fun hEq ↦ Set.disjoint_left.mp hbip.disjoint ha_V₁ (hEq ▸ hv₂_V₂)
  obtain ⟨u₃, huv, C₁, C₂, -, hC₁, hC₂, hdisj, hsupp⟩ := hP.split_before_mem (hcov v₂ hv₂_L) hva
  have hC₁_sub : ∀ w ∈ C₁.support, w ∈ L j := fun w hw ↦ hsub w ((hsupp w).mpr (Or.inl hw))
  exact ⟨u₃, C₁, C₂, hC₁_sub u₃ (Walk.end_mem_support C₁), hbip.mem_of_mem_adj' hv₂_V₂ huv.symm,
    hC₁, hC₂, hdisj, hC₁_sub, fun w hw ↦ hsub w ((hsupp w).mpr (Or.inr hw)),
    fun w hw ↦ (hsupp w).mp (hcov w hw)⟩

private lemma cross_two_layer_ham_path (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {i₁ i₂ k : ι} (h1 : i₁ ≠ k) (h2 : i₂ ≠ k)
    (hcov₁ : (G.induce (L k)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    {x y : V} (hx : x ∈ L i₁) (hy : y ∈ L i₂) (hx₁ : x ∈ V₁) (hy₂ : y ∈ V₂) :
    ∃ H : G.Walk (hw.layerNeighbor x k) (hw.layerNeighbor y k),
      G.Adj x (hw.layerNeighbor x k) ∧ G.Adj y (hw.layerNeighbor y k) ∧
      H.IsPath ∧ (∀ w ∈ H.support, w ∈ L k) ∧ (∀ w ∈ L k, w ∈ H.support) := by
  have hadjx : G.Adj x (hw.layerNeighbor x k) := adj_layerNeighbor_of_mem hw h1 hx
  have hadjy : G.Adj y (hw.layerNeighbor y k) := adj_layerNeighbor_of_mem hw h2 hy
  obtain ⟨H, hH, hsub, hcov⟩ := layer_ham_path_of_opp_color hcov₁
    (hw.layerNeighbor_mem x k) (hw.layerNeighbor_mem y k)
    (Or.inr ⟨hbip.mem_of_mem_adj hx₁ hadjx, hbip.mem_of_mem_adj' hy₂ hadjy⟩)
  exact ⟨H, hadjx, hadjy, hH, hsub, hcov⟩

private lemma exists_mem_avoiding_one [Finite V] {A : Set V} (hA : 2 ≤ A.ncard) (x : V) :
    ∃ v ∈ A, v ≠ x := by
  have hle : ({x} : Finset V).card + 1 ≤ A.ncard := by simp; omega
  obtain ⟨f, _, hmem, hnot⟩ := exists_injective_mem_avoiding hle
  exact ⟨f 0, hmem 0, fun h ↦ hnot 0 (by simp [h])⟩

private lemma exists_mem_avoiding_two [Finite V] {A : Set V} (hA : 3 ≤ A.ncard) (x y : V) :
    ∃ v ∈ A, v ≠ x ∧ v ≠ y := by
  classical
  have hle : ({x, y} : Finset V).card + 1 ≤ A.ncard := by
    have hc : ({x, y} : Finset V).card ≤ 2 := (Finset.card_insert_le x {y}).trans (by simp)
    omega
  obtain ⟨f, _, hmem, hnot⟩ := exists_injective_mem_avoiding hle
  have h0 := hnot 0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0
  exact ⟨f 0, hmem 0, h0.1, h0.2⟩

private lemma exists_layer_ne_three {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (a b c : Fin ℓ) :
    ∃ d : Fin ℓ, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  have hlt : ({a, b, c} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    have hc : ({a, b, c} : Finset (Fin ℓ)).card ≤ 3 :=
      (Finset.card_insert_le a {b, c}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le b {c}).trans (by simp)) 1)
    rw [Fintype.card_fin]; omega
  obtain ⟨d, hd⟩ := exists_not_mem_finset_of_card_lt hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  exact ⟨d, hd.1, hd.2.1, hd.2.2⟩

private lemma exists_layer_ne_two {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (a b : Fin ℓ) :
    ∃ c : Fin ℓ, c ≠ a ∧ c ≠ b := by
  obtain ⟨c, hca, hcb, _⟩ := exists_layer_ne_three hℓ a b b
  exact ⟨c, hca, hcb⟩

private lemma exists_two_layers_ne_two {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (a b : Fin ℓ) :
    ∃ c d : Fin ℓ, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨c, hca, hcb⟩ := exists_layer_ne_two hℓ a b
  obtain ⟨d, hda, hdb, hdc⟩ := exists_layer_ne_three hℓ a b c
  exact ⟨c, d, hca, hcb, hda, hdb, hdc⟩

/-- Assembles three explicit disjoint simple walks covering the subweld on `J` into a `3`-PDPC of
the full weld `G` via `IsWeld.hasPairedPathCover_of_layer_walks`. -/
private theorem hasPairedPathCover_three_of_walks {ℓ : ℕ} {L : Fin ℓ → Set V}
    (hw : IsWeld G L) {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (J : Finset (Fin ℓ)) {s t : Fin 3 → V}
    (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    (P₀ : G.Walk (s 0) (t 0)) (P₁ : G.Walk (s 1) (t 1)) (P₂ : G.Walk (s 2) (t 2))
    (hP₀ : P₀.IsPath) (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hd₀₁ : P₀.support.Disjoint P₁.support) (hd₀₂ : P₀.support.Disjoint P₂.support)
    (hd₁₂ : P₁.support.Disjoint P₂.support)
    (hsub₀ : ∀ w ∈ P₀.support, w ∈ ⋃ j ∈ (J : Set (Fin ℓ)), L j)
    (hsub₁ : ∀ w ∈ P₁.support, w ∈ ⋃ j ∈ (J : Set (Fin ℓ)), L j)
    (hsub₂ : ∀ w ∈ P₂.support, w ∈ ⋃ j ∈ (J : Set (Fin ℓ)), L j)
    (hcov : ∀ j ∈ J, ∀ w ∈ L j, w ∈ P₀.support ∨ w ∈ P₁.support ∨ w ∈ P₂.support) :
    G.HasPairedPathCover s t := by
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  let P : ∀ i : Fin 3, G.Walk (s i) (t i)
    | ⟨0, _⟩ => P₀
    | ⟨1, _⟩ => P₁
    | ⟨2, _⟩ => P₂
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex J (by decide : 1 ≤ 3)
    hs_inj ht_inj hst P (fun i ↦ by fin_cases i <;> assumption) ?_
    (fun i ↦ by fin_cases i <;> assumption) ?_
  · intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂
    exacts [absurd rfl hne, hd₀₁, hd₀₂, hd₀₁.symm, absurd rfl hne, hd₁₂,
      hd₀₂.symm, hd₁₂.symm, absurd rfl hne]
  · intro w hwU
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
    rcases hcov j hj w hwj with h0 | h1 | h2
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]

end Helpers

section Case5

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Rank-`4` `3`-PDPC when `{s 0, s 1, t 0, t 2} ⊆ L j₀`, `s 2 ∉ L j₀`, and `t 1 ∉ L j₀`. -/
private theorem rank_four_case5_1 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcov₁ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hcov₂ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hs0 : s 0 ∈ L j₀) (hs1 : s 1 ∈ L j₀) (hs2_not : s 2 ∉ L j₀)
    (ht0 : t 0 ∈ L j₀) (ht1_not : t 1 ∉ L j₀) (ht2 : t 2 ∈ L j₀) :
    G.HasPairedPathCover s t := by
  let j₂ := hw.layerIndex (t 1)
  have ht1_j₂ : t 1 ∈ L j₂ := hw.mem_layerIndex (t 1)
  have hj₀₂ : j₀ ≠ j₂ := fun hEq ↦ ht1_not (hEq ▸ ht1_j₂)
  obtain ⟨Pbar₀, v₃, B₂, hPbar₀, hB₂, hv₃_j₀, hv₃_V₂, -, hs1_Pbar₀, hs1_B₂, hd₀B,
      hPbar₀_sub, hB₂_sub, hcov_j₀⟩ :=
    split_layer_two_pdpc_first hbip (hcov₂ j₀) (hs_inj.ne (by decide)) (ht_inj.ne (by decide))
      hs0 hs1 ht0 ht2 (hs_V₁ 0) (hs_V₁ 1) (ht_V₂ 0) (ht_V₂ 2)
  let v₃s := hw.layerNeighbor v₃ j₂
  have hv₃_adj : G.Adj v₃ v₃s := adj_layerNeighbor_of_mem hw hj₀₂ hv₃_j₀
  have hv₃s_j₂ : v₃s ∈ L j₂ := hw.layerNeighbor_mem v₃ j₂
  have hv₃s_V₁ : v₃s ∈ V₁ := hbip.mem_of_mem_adj' hv₃_V₂ hv₃_adj
  have hnil1 : ∀ w ∈ (Walk.nil : G.Walk (s 1) (s 1)).support, w ∈ L j₀ := nil_sub_layer hs1
  by_cases hs2_j₂ : s 2 ∈ L j₂
  · -- Subcase 5.1a: `s 2 ∈ L j₂`.
    obtain ⟨v₂, C₁, C₂, hv₂_j₂, hv₂_V₂, hC₁, hC₂, hC_disj, hC₁_sub, hC₂_sub, hcov_j₂⟩ :=
      layer_ham_split_after hbip (hcov₁ j₂) hs2_j₂ ht1_j₂ hv₃s_j₂ (hs_V₁ 2) (ht_V₂ 1) hv₃s_V₁
    obtain ⟨j₃, hj₃₀, hj₃₂⟩ := exists_layer_ne_two hℓ j₀ j₂
    obtain ⟨H₃, hs1_adj, hv₂_adj, hH₃, hH₃_sub, hH₃_cov⟩ :=
      cross_two_layer_ham_path hw hbip hj₃₀.symm hj₃₂.symm (hcov₁ j₃) hs1 hv₂_j₂ (hs_V₁ 1) hv₂_V₂
    let P₁ : G.Walk (s 1) (t 1) := glue3 Walk.nil H₃ C₂ hs1_adj hv₂_adj.symm
    let P₂ : G.Walk (s 2) (t 2) := glue2 C₁ B₂ hv₃_adj.symm
    refine hasPairedPathCover_three_of_walks hw hbip hlace heq_ex {j₀, j₂, j₃}
      hs_inj ht_inj hs_V₁ ht_V₂ Pbar₀ P₁ P₂ hPbar₀ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact isPath_glue3 Walk.IsPath.nil hH₃ hC₂ hs1_adj hv₂_adj.symm
        (hw.disjoint_support_of_layers hj₃₀.symm hnil1 hH₃_sub)
        (hw.disjoint_support_of_layers hj₀₂ hnil1 hC₂_sub)
        (hw.disjoint_support_of_layers hj₃₂ hH₃_sub hC₂_sub)
    · exact isPath_glue2 hC₁ hB₂ hv₃_adj.symm
        (hw.disjoint_support_of_layers hj₀₂.symm hC₁_sub hB₂_sub)
    · exact disjoint_glue3_right (disjoint_nil_right hs1_Pbar₀)
        (hw.disjoint_support_of_layers hj₃₀.symm hPbar₀_sub hH₃_sub)
        (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub hC₂_sub)
    · exact disjoint_glue2_right (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub hC₁_sub) hd₀B
    · exact disjoint_glue3_left
        (disjoint_glue2_right (hw.disjoint_support_of_layers hj₀₂ hnil1 hC₁_sub)
          (disjoint_nil_left hs1_B₂))
        (disjoint_glue2_right (hw.disjoint_support_of_layers hj₃₂ hH₃_sub hC₁_sub)
          (hw.disjoint_support_of_layers hj₃₀ hH₃_sub hB₂_sub))
        (disjoint_glue2_right hC_disj.symm
          (hw.disjoint_support_of_layers hj₀₂.symm hC₂_sub hB₂_sub))
    · exact sub_biUnion (by simp) hPbar₀_sub
    · exact sub_glue3 (sub_biUnion (by simp) hnil1)
        (sub_biUnion (by simp) hH₃_sub) (sub_biUnion (by simp) hC₂_sub)
    · exact sub_glue2 (sub_biUnion (by simp) hC₁_sub) (sub_biUnion (by simp) hB₂_sub)
    · intro j hj w hwj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rcases hcov_j₀ w hwj with h0 | rfl | hB
        exacts [Or.inl h0, Or.inr (Or.inl (by simp [P₁])), Or.inr (Or.inr (by simp [P₂, hB]))]
      · rcases hcov_j₂ w hwj with hC₁ | hC₂
        exacts [Or.inr (Or.inr (by simp [P₂, hC₁])), Or.inr (Or.inl (by simp [P₁, hC₂]))]
      · exact Or.inr (Or.inl (by simp [P₁, hH₃_cov w hwj]))
  · -- Subcase 5.1b: `s 2 ∉ L j₂`.
    let j₃ := hw.layerIndex (s 2)
    have hs2_j₃ : s 2 ∈ L j₃ := hw.mem_layerIndex (s 2)
    have hj₃₀ : j₃ ≠ j₀ := fun hEq ↦ hs2_not (hEq ▸ hs2_j₃)
    have hj₃₂ : j₃ ≠ j₂ := fun hEq ↦ hs2_j₂ (hEq ▸ hs2_j₃)
    let v₂ := hw.layerNeighbor (s 1) j₂
    have hs1_v2 : G.Adj (s 1) v₂ := adj_layerNeighbor_of_mem hw hj₀₂ hs1
    obtain ⟨u₃, C₁, C₂, hu₃_j₂, hu₃_V₁, hC₁, hC₂, hC_disj, hC₁_sub, hC₂_sub, hcov_j₂⟩ :=
      layer_ham_split_before hbip (hcov₁ j₂) hv₃s_j₂ ht1_j₂ (hw.layerNeighbor_mem (s 1) j₂)
        hv₃s_V₁ (ht_V₂ 1) (hbip.mem_of_mem_adj (hs_V₁ 1) hs1_v2)
    have hu₃_adj : G.Adj u₃ (hw.layerNeighbor u₃ j₃) := adj_layerNeighbor_of_mem hw hj₃₂.symm hu₃_j₂
    obtain ⟨H₃, hH₃, hH₃_sub, hH₃_cov⟩ := layer_ham_path_of_opp_color (hcov₁ j₃)
      hs2_j₃ (hw.layerNeighbor_mem u₃ j₃)
      (Or.inl ⟨hs_V₁ 2, hbip.mem_of_mem_adj hu₃_V₁ hu₃_adj⟩)
    let P₁ : G.Walk (s 1) (t 1) := glue2 Walk.nil C₂ hs1_v2
    let P₂ : G.Walk (s 2) (t 2) := glue3 H₃ C₁.reverse B₂ hu₃_adj.symm hv₃_adj.symm
    refine hasPairedPathCover_three_of_walks hw hbip hlace heq_ex {j₀, j₂, j₃}
      hs_inj ht_inj hs_V₁ ht_V₂ Pbar₀ P₁ P₂ hPbar₀ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact isPath_glue2 Walk.IsPath.nil hC₂ hs1_v2
        (hw.disjoint_support_of_layers hj₀₂ hnil1 hC₂_sub)
    · exact isPath_glue3 hH₃ hC₁.reverse hB₂ hu₃_adj.symm hv₃_adj.symm
        (hw.disjoint_support_of_layers hj₃₂ hH₃_sub (rev_sub_layer hC₁_sub))
        (hw.disjoint_support_of_layers hj₃₀ hH₃_sub hB₂_sub)
        (hw.disjoint_support_of_layers hj₀₂.symm (rev_sub_layer hC₁_sub) hB₂_sub)
    · exact disjoint_glue2_right (disjoint_nil_right hs1_Pbar₀)
        (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub hC₂_sub)
    · exact disjoint_glue3_right (hw.disjoint_support_of_layers hj₃₀.symm hPbar₀_sub hH₃_sub)
        (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub (rev_sub_layer hC₁_sub)) hd₀B
    · exact disjoint_glue2_left
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₃₀.symm hnil1 hH₃_sub)
          (hw.disjoint_support_of_layers hj₀₂ hnil1 (rev_sub_layer hC₁_sub))
          (disjoint_nil_left hs1_B₂))
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₃₂.symm hC₂_sub hH₃_sub)
          (disjoint_rev_right hC_disj.symm)
          (hw.disjoint_support_of_layers hj₀₂.symm hC₂_sub hB₂_sub))
    · exact sub_biUnion (by simp) hPbar₀_sub
    · exact sub_glue2 (sub_biUnion (by simp) hnil1) (sub_biUnion (by simp) hC₂_sub)
    · exact sub_glue3 (sub_biUnion (by simp) hH₃_sub)
        (sub_biUnion (by simp) (rev_sub_layer hC₁_sub)) (sub_biUnion (by simp) hB₂_sub)
    · intro j hj w hwj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rcases hcov_j₀ w hwj with h0 | rfl | hB
        exacts [Or.inl h0, Or.inr (Or.inl (by simp [P₁])), Or.inr (Or.inr (by simp [P₂, hB]))]
      · rcases hcov_j₂ w hwj with hC₁ | hC₂
        exacts [Or.inr (Or.inr (by simp [P₂, Walk.support_reverse, hC₁])),
          Or.inr (Or.inl (by simp [P₁, hC₂]))]
      · exact Or.inr (Or.inr (by simp [P₂, hH₃_cov w hwj]))

/-- Rank-`4` `3`-PDPC when `{s 0, s 1, t 2} ⊆ L j₀`, `{s 2, t 0} ⊆ L j₂` (`j₀ ≠ j₂`),
`t 1 ∉ L j₀`, and `w_{j₂} ≤ 2` (forcing `t 1 ∉ L j₂`). -/
private theorem rank_four_case5_2a (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcov₁ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hcov₂ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (hcard_V₁ : ∀ j : Fin ℓ, 3 ≤ (L j ∩ V₁).ncard)
    (hcard_V₂ : ∀ j : Fin ℓ, 3 ≤ (L j ∩ V₂).ncard)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ j₂ : Fin ℓ} (hj₀₂ : j₀ ≠ j₂)
    (hs0 : s 0 ∈ L j₀) (hs1 : s 1 ∈ L j₀) (ht2 : t 2 ∈ L j₀)
    (hs2 : s 2 ∈ L j₂) (ht0 : t 0 ∈ L j₂) (ht1_not₀ : t 1 ∉ L j₀)
    (hw_j₂ : layerWeight L s t j₂ ≤ 2) :
    G.HasPairedPathCover s t := by
  have ht1_not₂ : t 1 ∉ L j₂ := by
    classical
    intro ht1₂
    have hfull : (Finset.univ.filter fun i : Fin 3 ↦ s i ∈ L j₂ ∨ t i ∈ L j₂) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ by
        fin_cases i
        exacts [Or.inr ht0, Or.inr ht1₂, Or.inl hs2]
    have hEq : layerWeight L s t j₂ = 3 := by
      rw [layerWeight_def, hfull, Finset.card_univ, Fintype.card_fin]
    omega
  let j₃ := hw.layerIndex (t 1)
  have ht1_j₃ : t 1 ∈ L j₃ := hw.mem_layerIndex (t 1)
  have hj₀₃ : j₀ ≠ j₃ := fun hEq ↦ ht1_not₀ (hEq ▸ ht1_j₃)
  have hj₂₃ : j₂ ≠ j₃ := fun hEq ↦ ht1_not₂ (hEq ▸ ht1_j₃)
  obtain ⟨v₁, ⟨hv₁_j₀, hv₁_V₂⟩, hv₁_ne_t2, hv₁_ne_s2n⟩ :=
    exists_mem_avoiding_two (hcard_V₂ j₀) (t 2) (hw.layerNeighbor (s 2) j₀)
  let u₁ := hw.layerNeighbor v₁ j₂
  have hv₁_adj : G.Adj v₁ u₁ := adj_layerNeighbor_of_mem hw hj₀₂ hv₁_j₀
  have hu₁_ne_s2 : u₁ ≠ s 2 := fun hEq ↦ hv₁_ne_s2n <| by
    have hback := congrArg (fun x ↦ hw.layerNeighbor x j₀) hEq
    simpa [u₁, hw.layerNeighbor_layerNeighbor_of_mem j₂ hv₁_j₀] using hback
  obtain ⟨Pbar₀, v₃, B₂, hPbar₀, hB₂, hv₃_j₀, hv₃_V₂, -, hs1_Pbar₀, hs1_B₂, hd₀B,
      hPbar₀_sub, hB₂_sub, hcov_j₀⟩ :=
    split_layer_two_pdpc_first hbip (hcov₂ j₀) (hs_inj.ne (by decide)) hv₁_ne_t2
      hs0 hs1 hv₁_j₀ ht2 (hs_V₁ 0) (hs_V₁ 1) hv₁_V₂ (ht_V₂ 2)
  let v₃s := hw.layerNeighbor v₃ j₃
  have hv₃_adj : G.Adj v₃ v₃s := adj_layerNeighbor_of_mem hw hj₀₃ hv₃_j₀
  obtain ⟨u₃, ⟨hu₃_j₃, hu₃_V₁⟩, _, hu₃_ne_t0n⟩ :=
    exists_mem_avoiding_two (hcard_V₁ j₃) v₃s (hw.layerNeighbor (t 0) j₃)
  let u₃s := hw.layerNeighbor u₃ j₂
  have hu₃_adj : G.Adj u₃ u₃s := adj_layerNeighbor_of_mem hw hj₂₃.symm hu₃_j₃
  have ht0_ne_u₃s : t 0 ≠ u₃s := fun hEq ↦ hu₃_ne_t0n <| by
    have hback := congrArg (fun x ↦ hw.layerNeighbor x j₃) hEq
    simpa [u₃s, hw.layerNeighbor_layerNeighbor_of_mem j₂ hu₃_j₃] using hback.symm
  obtain ⟨Q₀, Q₁, hQ₀, hQ₁, hQ_disj, hQ₀_sub, hQ₁_sub, hQ_cov⟩ :=
    layer_two_pdpc (hcov₂ j₂) hu₁_ne_s2 ht0_ne_u₃s (hw.layerNeighbor_mem v₁ j₂) hs2 ht0
      (hw.layerNeighbor_mem u₃ j₂) (hbip.mem_of_mem_adj' hv₁_V₂ hv₁_adj) (hs_V₁ 2) (ht_V₂ 0)
      (hbip.mem_of_mem_adj hu₃_V₁ hu₃_adj)
  obtain ⟨v₂, C₁, C₂, hv₂_j₃, hv₂_V₂, hC₁, hC₂, hC_disj, hC₁_sub, hC₂_sub, hcov_j₃⟩ :=
    layer_ham_split_after hbip (hcov₁ j₃) (hw.layerNeighbor_mem v₃ j₃) ht1_j₃ hu₃_j₃
      (hbip.mem_of_mem_adj' hv₃_V₂ hv₃_adj) (ht_V₂ 1) hu₃_V₁
  obtain ⟨j₄, hj₄₀, hj₄₂, hj₄₃⟩ := exists_layer_ne_three hℓ j₀ j₂ j₃
  obtain ⟨H₄, hs1_adj, hv₂_adj, hH₄, hH₄_sub, hH₄_cov⟩ :=
    cross_two_layer_ham_path hw hbip hj₄₀.symm hj₄₃.symm (hcov₁ j₄) hs1 hv₂_j₃ (hs_V₁ 1) hv₂_V₂
  have hnil1 : ∀ w ∈ (Walk.nil : G.Walk (s 1) (s 1)).support, w ∈ L j₀ := nil_sub_layer hs1
  let P₀ : G.Walk (s 0) (t 0) := glue2 Pbar₀ Q₀ hv₁_adj
  let P₁ : G.Walk (s 1) (t 1) := glue3 Walk.nil H₄ C₂ hs1_adj hv₂_adj.symm
  let P₂ : G.Walk (s 2) (t 2) := glue3 Q₁ C₁.reverse B₂ hu₃_adj.symm hv₃_adj.symm
  refine hasPairedPathCover_three_of_walks hw hbip hlace heq_ex {j₀, j₂, j₃, j₄}
    hs_inj ht_inj hs_V₁ ht_V₂ P₀ P₁ P₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact isPath_glue2 hPbar₀ hQ₀ hv₁_adj (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub hQ₀_sub)
  · exact isPath_glue3 Walk.IsPath.nil hH₄ hC₂ hs1_adj hv₂_adj.symm
      (hw.disjoint_support_of_layers hj₄₀.symm hnil1 hH₄_sub)
      (hw.disjoint_support_of_layers hj₀₃ hnil1 hC₂_sub)
      (hw.disjoint_support_of_layers hj₄₃ hH₄_sub hC₂_sub)
  · exact isPath_glue3 hQ₁ hC₁.reverse hB₂ hu₃_adj.symm hv₃_adj.symm
      (hw.disjoint_support_of_layers hj₂₃ hQ₁_sub (rev_sub_layer hC₁_sub))
      (hw.disjoint_support_of_layers hj₀₂.symm hQ₁_sub hB₂_sub)
      (hw.disjoint_support_of_layers hj₀₃.symm (rev_sub_layer hC₁_sub) hB₂_sub)
  · exact disjoint_glue2_left
      (disjoint_glue3_right (disjoint_nil_right hs1_Pbar₀)
        (hw.disjoint_support_of_layers hj₄₀.symm hPbar₀_sub hH₄_sub)
        (hw.disjoint_support_of_layers hj₀₃ hPbar₀_sub hC₂_sub))
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₂.symm hQ₀_sub hnil1)
        (hw.disjoint_support_of_layers hj₄₂.symm hQ₀_sub hH₄_sub)
        (hw.disjoint_support_of_layers hj₂₃ hQ₀_sub hC₂_sub))
  · exact disjoint_glue2_left
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub hQ₁_sub)
        (hw.disjoint_support_of_layers hj₀₃ hPbar₀_sub (rev_sub_layer hC₁_sub)) hd₀B)
      (disjoint_glue3_right hQ_disj
        (hw.disjoint_support_of_layers hj₂₃ hQ₀_sub (rev_sub_layer hC₁_sub))
        (hw.disjoint_support_of_layers hj₀₂.symm hQ₀_sub hB₂_sub))
  · exact disjoint_glue3_left
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₂ hnil1 hQ₁_sub)
        (hw.disjoint_support_of_layers hj₀₃ hnil1 (rev_sub_layer hC₁_sub))
        (disjoint_nil_left hs1_B₂))
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₄₂ hH₄_sub hQ₁_sub)
        (hw.disjoint_support_of_layers hj₄₃ hH₄_sub (rev_sub_layer hC₁_sub))
        (hw.disjoint_support_of_layers hj₄₀ hH₄_sub hB₂_sub))
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₂₃.symm hC₂_sub hQ₁_sub)
        (disjoint_rev_right hC_disj.symm)
        (hw.disjoint_support_of_layers hj₀₃.symm hC₂_sub hB₂_sub))
  · exact sub_glue2 (sub_biUnion (by simp) hPbar₀_sub) (sub_biUnion (by simp) hQ₀_sub)
  · exact sub_glue3 (sub_biUnion (by simp) hnil1)
      (sub_biUnion (by simp) hH₄_sub) (sub_biUnion (by simp) hC₂_sub)
  · exact sub_glue3 (sub_biUnion (by simp) hQ₁_sub)
      (sub_biUnion (by simp) (rev_sub_layer hC₁_sub)) (sub_biUnion (by simp) hB₂_sub)
  · intro j hj w hwj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rcases hcov_j₀ w hwj with h0 | rfl | hB
      exacts [Or.inl (by simp [P₀, h0]), Or.inr (Or.inl (by simp [P₁])),
        Or.inr (Or.inr (by simp [P₂, hB]))]
    · rcases hQ_cov w hwj with h0 | h1
      exacts [Or.inl (by simp [P₀, h0]), Or.inr (Or.inr (by simp [P₂, h1]))]
    · rcases hcov_j₃ w hwj with hC₁ | hC₂
      exacts [Or.inr (Or.inr (by simp [P₂, Walk.support_reverse, hC₁])),
        Or.inr (Or.inl (by simp [P₁, hC₂]))]
    · exact Or.inr (Or.inl (by simp [P₁, hH₄_cov w hwj]))

/-- Rank-`4` `3`-PDPC when `{s 0, s 1, t 2} ⊆ L j₀`, `s 2 ∈ L j₂` (`j₀ ≠ j₂`), and
`t 0, t 1 ∉ L j₀ ∪ L j₂`, handling both `τ(t 0) = τ(t 1)` and `τ(t 0) ≠ τ(t 1)`. -/
private theorem rank_four_case5_2b (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcov₁ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hcov₂ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (hcard_V₂ : ∀ j : Fin ℓ, 3 ≤ (L j ∩ V₂).ncard)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ j₂ : Fin ℓ} (hj₀₂ : j₀ ≠ j₂)
    (hs0 : s 0 ∈ L j₀) (hs1 : s 1 ∈ L j₀) (ht2 : t 2 ∈ L j₀) (hs2 : s 2 ∈ L j₂)
    (ht0_not₀ : t 0 ∉ L j₀) (ht1_not₀ : t 1 ∉ L j₀)
    (ht0_not₂ : t 0 ∉ L j₂) (ht1_not₂ : t 1 ∉ L j₂) :
    G.HasPairedPathCover s t := by
  let j₃ := hw.layerIndex (t 0)
  let j₄' := hw.layerIndex (t 1)
  have ht0_j₃ : t 0 ∈ L j₃ := hw.mem_layerIndex (t 0)
  have ht1_j₄' : t 1 ∈ L j₄' := hw.mem_layerIndex (t 1)
  have hj₀₃ : j₀ ≠ j₃ := fun hEq ↦ ht0_not₀ (hEq ▸ ht0_j₃)
  have hj₂₃ : j₂ ≠ j₃ := fun hEq ↦ ht0_not₂ (hEq ▸ ht0_j₃)
  have hj₀₄' : j₀ ≠ j₄' := fun hEq ↦ ht1_not₀ (hEq ▸ ht1_j₄')
  have hj₂₄' : j₂ ≠ j₄' := fun hEq ↦ ht1_not₂ (hEq ▸ ht1_j₄')
  obtain ⟨v₁, ⟨hv₁_j₀, hv₁_V₂⟩, hv₁_ne_t2⟩ :=
    exists_mem_avoiding_one (A := L j₀ ∩ V₂) (by have := hcard_V₂ j₀; omega) (t 2)
  let u₁ := hw.layerNeighbor v₁ j₃
  have hv₁_adj : G.Adj v₁ u₁ := adj_layerNeighbor_of_mem hw hj₀₃ hv₁_j₀
  have hu₁_j₃ : u₁ ∈ L j₃ := hw.layerNeighbor_mem v₁ j₃
  have hu₁_V₁ : u₁ ∈ V₁ := hbip.mem_of_mem_adj' hv₁_V₂ hv₁_adj
  obtain ⟨Pbar₀, v₃, B₂, hPbar₀, hB₂, hv₃_j₀, hv₃_V₂, hv₃_ne_v₁, hs1_Pbar₀, hs1_B₂, hd₀B,
      hPbar₀_sub, hB₂_sub, hcov_j₀⟩ :=
    split_layer_two_pdpc_first hbip (hcov₂ j₀) (hs_inj.ne (by decide)) hv₁_ne_t2
      hs0 hs1 hv₁_j₀ ht2 (hs_V₁ 0) (hs_V₁ 1) hv₁_V₂ (ht_V₂ 2)
  have hnil1 : ∀ w ∈ (Walk.nil : G.Walk (s 1) (s 1)).support, w ∈ L j₀ := nil_sub_layer hs1
  by_cases hj₃₄ : j₃ = j₄'
  · -- Subcase 5.2b(i): `t 0, t 1 ∈ L j₃`.
    have ht1_j₃ : t 1 ∈ L j₃ := hj₃₄ ▸ ht1_j₄'
    have hnil_t1 : ∀ w ∈ (Walk.nil : G.Walk (t 1) (t 1)).support, w ∈ L j₃ := nil_sub_layer ht1_j₃
    let v₃s := hw.layerNeighbor v₃ j₃
    have hv₃_adj : G.Adj v₃ v₃s := adj_layerNeighbor_of_mem hw hj₀₃ hv₃_j₀
    have hu₁_ne_v₃s : u₁ ≠ v₃s := fun hEq ↦
      hv₃_ne_v₁.symm ((hw.layerNeighbor_eq_layerNeighbor_iff hv₁_j₀ hv₃_j₀).mp hEq)
    obtain ⟨Phat₀, u₃, C₁, hPhat₀, hC₁, hu₃_j₃, hu₃_V₁, ht1_Phat₀, ht1_C₁, hdPhC,
        hPhat₀_sub, hC₁_sub, hcov_j₃⟩ :=
      split_layer_two_pdpc_last hbip (hcov₂ j₃) hu₁_ne_v₃s (ht_inj.ne (by decide))
        hu₁_j₃ (hw.layerNeighbor_mem v₃ j₃) ht0_j₃ ht1_j₃
        hu₁_V₁ (hbip.mem_of_mem_adj' hv₃_V₂ hv₃_adj) (ht_V₂ 0) (ht_V₂ 1)
    obtain ⟨j₄, hj₄₀, hj₄₂, hj₄₃⟩ := exists_layer_ne_three hℓ j₀ j₂ j₃
    have hu₃_adj : G.Adj u₃ (hw.layerNeighbor u₃ j₂) := adj_layerNeighbor_of_mem hw hj₂₃.symm hu₃_j₃
    obtain ⟨H₂, hH₂, hH₂_sub, hH₂_cov⟩ := layer_ham_path_of_opp_color (hcov₁ j₂)
      hs2 (hw.layerNeighbor_mem u₃ j₂) (Or.inl ⟨hs_V₁ 2, hbip.mem_of_mem_adj hu₃_V₁ hu₃_adj⟩)
    obtain ⟨H₄, hs1_v2, ht1_u2, hH₄, hH₄_sub, hH₄_cov⟩ :=
      cross_two_layer_ham_path hw hbip hj₄₀.symm hj₄₃.symm (hcov₁ j₄) hs1 ht1_j₃ (hs_V₁ 1) (ht_V₂ 1)
    let P₀ : G.Walk (s 0) (t 0) := glue2 Pbar₀ Phat₀ hv₁_adj
    let P₁ : G.Walk (s 1) (t 1) := glue3 Walk.nil H₄ Walk.nil hs1_v2 ht1_u2.symm
    let P₂ : G.Walk (s 2) (t 2) := glue3 H₂ C₁.reverse B₂ hu₃_adj.symm hv₃_adj.symm
    refine hasPairedPathCover_three_of_walks hw hbip hlace heq_ex {j₀, j₂, j₃, j₄}
      hs_inj ht_inj hs_V₁ ht_V₂ P₀ P₁ P₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact isPath_glue2 hPbar₀ hPhat₀ hv₁_adj
        (hw.disjoint_support_of_layers hj₀₃ hPbar₀_sub hPhat₀_sub)
    · exact isPath_glue3 Walk.IsPath.nil hH₄ Walk.IsPath.nil hs1_v2 ht1_u2.symm
        (hw.disjoint_support_of_layers hj₄₀.symm hnil1 hH₄_sub)
        (hw.disjoint_support_of_layers hj₀₃ hnil1 hnil_t1)
        (hw.disjoint_support_of_layers hj₄₃ hH₄_sub hnil_t1)
    · exact isPath_glue3 hH₂ hC₁.reverse hB₂ hu₃_adj.symm hv₃_adj.symm
        (hw.disjoint_support_of_layers hj₂₃ hH₂_sub (rev_sub_layer hC₁_sub))
        (hw.disjoint_support_of_layers hj₀₂.symm hH₂_sub hB₂_sub)
        (hw.disjoint_support_of_layers hj₀₃.symm (rev_sub_layer hC₁_sub) hB₂_sub)
    · exact disjoint_glue2_left
        (disjoint_glue3_right (disjoint_nil_right hs1_Pbar₀)
          (hw.disjoint_support_of_layers hj₄₀.symm hPbar₀_sub hH₄_sub)
          (hw.disjoint_support_of_layers hj₀₃ hPbar₀_sub hnil_t1))
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₃.symm hPhat₀_sub hnil1)
          (hw.disjoint_support_of_layers hj₄₃.symm hPhat₀_sub hH₄_sub)
          (disjoint_nil_right ht1_Phat₀))
    · exact disjoint_glue2_left
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub hH₂_sub)
          (hw.disjoint_support_of_layers hj₀₃ hPbar₀_sub (rev_sub_layer hC₁_sub)) hd₀B)
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₂₃.symm hPhat₀_sub hH₂_sub)
          (disjoint_rev_right hdPhC) (hw.disjoint_support_of_layers hj₀₃.symm hPhat₀_sub hB₂_sub))
    · exact disjoint_glue3_left
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₂ hnil1 hH₂_sub)
          (hw.disjoint_support_of_layers hj₀₃ hnil1 (rev_sub_layer hC₁_sub))
          (disjoint_nil_left hs1_B₂))
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₄₂ hH₄_sub hH₂_sub)
          (hw.disjoint_support_of_layers hj₄₃ hH₄_sub (rev_sub_layer hC₁_sub))
          (hw.disjoint_support_of_layers hj₄₀ hH₄_sub hB₂_sub))
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₂₃.symm hnil_t1 hH₂_sub)
          (disjoint_rev_right (disjoint_nil_left ht1_C₁))
          (hw.disjoint_support_of_layers hj₀₃.symm hnil_t1 hB₂_sub))
    · exact sub_glue2 (sub_biUnion (by simp) hPbar₀_sub) (sub_biUnion (by simp) hPhat₀_sub)
    · exact sub_glue3 (sub_biUnion (by simp) hnil1)
        (sub_biUnion (by simp) hH₄_sub) (sub_biUnion (by simp) hnil_t1)
    · exact sub_glue3 (sub_biUnion (by simp) hH₂_sub)
        (sub_biUnion (by simp) (rev_sub_layer hC₁_sub)) (sub_biUnion (by simp) hB₂_sub)
    · intro j hj w hwj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · rcases hcov_j₀ w hwj with h0 | rfl | hB
        exacts [Or.inl (by simp [P₀, h0]), Or.inr (Or.inl (by simp [P₁])),
          Or.inr (Or.inr (by simp [P₂, hB]))]
      · exact Or.inr (Or.inr (by simp [P₂, hH₂_cov w hwj]))
      · rcases hcov_j₃ w hwj with h0 | hC | rfl
        exacts [Or.inl (by simp [P₀, h0]),
          Or.inr (Or.inr (by simp [P₂, Walk.support_reverse, hC])), Or.inr (Or.inl (by simp [P₁]))]
      · exact Or.inr (Or.inl (by simp [P₁, hH₄_cov w hwj]))
  · -- Subcase 5.2b(ii): `j₃ ≠ j₄'` (all four layers `j₀, j₂, j₃, j₄'` distinct).
    have hs1_v2 : G.Adj (s 1) (hw.layerNeighbor (s 1) j₄') := adj_layerNeighbor_of_mem hw hj₀₄' hs1
    have hv₃_adj : G.Adj v₃ (hw.layerNeighbor v₃ j₄') := adj_layerNeighbor_of_mem hw hj₀₄' hv₃_j₀
    obtain ⟨u₃, C₁, C₂, hu₃_j₄', hu₃_V₁, hC₁, hC₂, hC_disj, hC₁_sub, hC₂_sub, hcov_j₄'⟩ :=
      layer_ham_split_before hbip (hcov₁ j₄') (hw.layerNeighbor_mem v₃ j₄') ht1_j₄'
        (hw.layerNeighbor_mem (s 1) j₄') (hbip.mem_of_mem_adj' hv₃_V₂ hv₃_adj) (ht_V₂ 1)
        (hbip.mem_of_mem_adj (hs_V₁ 1) hs1_v2)
    have hu₃_adj : G.Adj u₃ (hw.layerNeighbor u₃ j₂) :=
      adj_layerNeighbor_of_mem hw hj₂₄'.symm hu₃_j₄'
    obtain ⟨H₂, hH₂, hH₂_sub, hH₂_cov⟩ := layer_ham_path_of_opp_color (hcov₁ j₂)
      hs2 (hw.layerNeighbor_mem u₃ j₂) (Or.inl ⟨hs_V₁ 2, hbip.mem_of_mem_adj hu₃_V₁ hu₃_adj⟩)
    obtain ⟨H₃, hH₃, hH₃_sub, hH₃_cov⟩ := layer_ham_path_of_opp_color (hcov₁ j₃)
      hu₁_j₃ ht0_j₃ (Or.inl ⟨hu₁_V₁, ht_V₂ 0⟩)
    let P₀ : G.Walk (s 0) (t 0) := glue2 Pbar₀ H₃ hv₁_adj
    let P₁ : G.Walk (s 1) (t 1) := glue2 Walk.nil C₂ hs1_v2
    let P₂ : G.Walk (s 2) (t 2) := glue3 H₂ C₁.reverse B₂ hu₃_adj.symm hv₃_adj.symm
    refine hasPairedPathCover_three_of_walks hw hbip hlace heq_ex {j₀, j₂, j₃, j₄'}
      hs_inj ht_inj hs_V₁ ht_V₂ P₀ P₁ P₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact isPath_glue2 hPbar₀ hH₃ hv₁_adj (hw.disjoint_support_of_layers hj₀₃ hPbar₀_sub hH₃_sub)
    · exact isPath_glue2 Walk.IsPath.nil hC₂ hs1_v2
        (hw.disjoint_support_of_layers hj₀₄' hnil1 hC₂_sub)
    · exact isPath_glue3 hH₂ hC₁.reverse hB₂ hu₃_adj.symm hv₃_adj.symm
        (hw.disjoint_support_of_layers hj₂₄' hH₂_sub (rev_sub_layer hC₁_sub))
        (hw.disjoint_support_of_layers hj₀₂.symm hH₂_sub hB₂_sub)
        (hw.disjoint_support_of_layers hj₀₄'.symm (rev_sub_layer hC₁_sub) hB₂_sub)
    · exact disjoint_glue2_left
        (disjoint_glue2_right (disjoint_nil_right hs1_Pbar₀)
          (hw.disjoint_support_of_layers hj₀₄' hPbar₀_sub hC₂_sub))
        (disjoint_glue2_right (hw.disjoint_support_of_layers hj₀₃.symm hH₃_sub hnil1)
          (hw.disjoint_support_of_layers hj₃₄ hH₃_sub hC₂_sub))
    · exact disjoint_glue2_left
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₂ hPbar₀_sub hH₂_sub)
          (hw.disjoint_support_of_layers hj₀₄' hPbar₀_sub (rev_sub_layer hC₁_sub)) hd₀B)
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₂₃.symm hH₃_sub hH₂_sub)
          (hw.disjoint_support_of_layers hj₃₄ hH₃_sub (rev_sub_layer hC₁_sub))
          (hw.disjoint_support_of_layers hj₀₃.symm hH₃_sub hB₂_sub))
    · exact disjoint_glue2_left
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₀₂ hnil1 hH₂_sub)
          (hw.disjoint_support_of_layers hj₀₄' hnil1 (rev_sub_layer hC₁_sub))
          (disjoint_nil_left hs1_B₂))
        (disjoint_glue3_right (hw.disjoint_support_of_layers hj₂₄'.symm hC₂_sub hH₂_sub)
          (disjoint_rev_right hC_disj.symm)
          (hw.disjoint_support_of_layers hj₀₄'.symm hC₂_sub hB₂_sub))
    · exact sub_glue2 (sub_biUnion (by simp) hPbar₀_sub) (sub_biUnion (by simp) hH₃_sub)
    · exact sub_glue2 (sub_biUnion (by simp) hnil1) (sub_biUnion (by simp) hC₂_sub)
    · exact sub_glue3 (sub_biUnion (by simp) hH₂_sub)
        (sub_biUnion (by simp) (rev_sub_layer hC₁_sub)) (sub_biUnion (by simp) hB₂_sub)
    · intro j hj w hwj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · rcases hcov_j₀ w hwj with h0 | rfl | hB
        exacts [Or.inl (by simp [P₀, h0]), Or.inr (Or.inl (by simp [P₁])),
          Or.inr (Or.inr (by simp [P₂, hB]))]
      · exact Or.inr (Or.inr (by simp [P₂, hH₂_cov w hwj]))
      · exact Or.inl (by simp [P₀, hH₃_cov w hwj])
      · rcases hcov_j₄' w hwj with hC₁ | hC₂
        exacts [Or.inr (Or.inr (by simp [P₂, Walk.support_reverse, hC₁])),
          Or.inr (Or.inl (by simp [P₁, hC₂]))]

/-- Rank-`4` `3`-PDPC when `{s 0, s 1, t 2} ⊆ L j₀`, `s 2 ∉ L j₀`, `t 0 ∉ L j₀`, and
`t 1 ∉ L j₀`. -/
private theorem rank_four_case5_2 (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcov₁ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hcov₂ : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 2)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (hcard_V₁ : ∀ j : Fin ℓ, 3 ≤ (L j ∩ V₁).ncard)
    (hcard_V₂ : ∀ j : Fin ℓ, 3 ≤ (L j ∩ V₂).ncard)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hs0 : s 0 ∈ L j₀) (hs1 : s 1 ∈ L j₀) (hs2_not : s 2 ∉ L j₀)
    (ht0_not : t 0 ∉ L j₀) (ht1_not : t 1 ∉ L j₀) (ht2 : t 2 ∈ L j₀)
    (hother : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ 2) :
    G.HasPairedPathCover s t := by
  let j₂ := hw.layerIndex (s 2)
  have hs2_j₂ : s 2 ∈ L j₂ := hw.mem_layerIndex (s 2)
  have hj₀₂ : j₀ ≠ j₂ := fun hEq ↦ hs2_not (hEq ▸ hs2_j₂)
  by_cases ht0_j₂ : t 0 ∈ L j₂
  · exact rank_four_case5_2a hw hbip hℓ hcov₁ hcov₂ hlace heq_ex hcard_V₁ hcard_V₂
      hs_inj ht_inj hs_V₁ ht_V₂ hj₀₂ hs0 hs1 ht2 hs2_j₂ ht0_j₂ ht1_not (hother j₂ hj₀₂.symm)
  · by_cases ht1_j₂ : t 1 ∈ L j₂
    · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have he2 : e 2 = 2 := by decide
      refine hasPairedPathCover_of_perm e ?_
      have hw_j₂' : layerWeight L (s ∘ e) (t ∘ e) j₂ ≤ 2 := by
        rw [layerWeight_comp_equiv]; exact hother j₂ hj₀₂.symm
      exact rank_four_case5_2a hw hbip hℓ hcov₁ hcov₂ hlace heq_ex hcard_V₁ hcard_V₂
        (hs_inj.comp e.injective) (ht_inj.comp e.injective)
        (fun i ↦ hs_V₁ (e i)) (fun i ↦ ht_V₂ (e i)) hj₀₂
        (by simpa [e] using hs1) (by simpa [e] using hs0) (by simpa [he2] using ht2)
        (by simpa [he2] using hs2_j₂) (by simpa [e] using ht1_j₂) (by simpa [e] using ht0_not)
        hw_j₂'
    · exact rank_four_case5_2b hw hbip hℓ hcov₁ hcov₂ hlace heq_ex hcard_V₂
        hs_inj ht_inj hs_V₁ ht_V₂ hj₀₂ hs0 hs1 ht2 hs2_j₂ ht0_not ht1_not ht0_j₂ ht1_j₂

/-- One-sided unique-full-layer rank-`4` reduction: `w_{j₀} = 3`, `∃ i, s i ∉ L j₀`,
`∃ i, t i ∉ L j₀`, and at least two sources lie in `L j₀`. -/
private theorem rank_four_case5_of_two_sources (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcard : ∀ j : Fin ℓ, 6 ≤ (L j).ncard)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 2)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hw₀ : layerWeight L s t j₀ = 3)
    (hs_not : ∃ i, s i ∉ L j₀) (ht_not : ∃ i, t i ∉ L j₀)
    (hother : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ 2)
    [DecidablePred fun i : Fin 3 ↦ s i ∈ L j₀]
    (hS₂ : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ s i ∈ L j₀).card) :
    G.HasPairedPathCover s t := by
  have hS_eq : (Finset.univ.filter fun i : Fin 3 ↦ s i ∈ L j₀).card = 2 := by
    obtain ⟨i₂, hi₂⟩ := hs_not
    have hsub : (Finset.univ.filter fun i : Fin 3 ↦ s i ∈ L j₀) ⊆ Finset.univ.erase i₂ :=
      fun i hi ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ hi₂ (hEq ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ i⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨e, hs0, hs1, hs2_not⟩ := exists_perm_two_of_three hS_eq
  refine hasPairedPathCover_of_perm e ?_
  have ht2 : (t ∘ e) 2 ∈ L j₀ := (all_mem_of_layerWeight_eq hw₀ (e 2)).resolve_left hs2_not
  have ht01_not : (t ∘ e) 0 ∉ L j₀ ∨ (t ∘ e) 1 ∉ L j₀ := by
    obtain ⟨it, hit_not⟩ := ht_not
    have hk : (t ∘ e) (e.symm it) ∉ L j₀ := by simpa using hit_not
    have hne2 : e.symm it ≠ 2 := fun hEq ↦ hk (hEq ▸ ht2)
    rcases (by omega : e.symm it = 0 ∨ e.symm it = 1) with h0 | h1
    exacts [Or.inl (h0 ▸ hk), Or.inr (h1 ▸ hk)]
  have hfin : Finite V := hw.finite_of_layers_pdpc hlayers
  obtain ⟨_, hcov, hlace, heq_ex, hsplit⟩ :=
    layer_bipartite_data hbip (by decide : 2 ≤ 3) hlayers (fun j ↦ by have := hcard j; omega)
  have hcov₁ := fun j ↦ hcov j 1 le_rfl (by decide)
  have hcov₂ := fun j ↦ hcov j 2 (by decide) le_rfl
  have hcard_V₁ : ∀ j : Fin ℓ, 3 ≤ (L j ∩ V₁).ncard := fun j ↦ by
    have := hsplit j; have := hcard j; omega
  have hcard_V₂ : ∀ j : Fin ℓ, 3 ≤ (L j ∩ V₂).ncard := fun j ↦ by
    have := hsplit j; have := hcard j; omega
  have hother' : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L (s ∘ e) (t ∘ e) j ≤ 2 := fun j hj ↦ by
    rw [layerWeight_comp_equiv]; exact hother j hj
  by_cases ht0 : (t ∘ e) 0 ∈ L j₀
  · exact rank_four_case5_1 hw hbip hℓ hcov₁ hcov₂ hlace heq_ex
      (hs_inj.comp e.injective) (ht_inj.comp e.injective)
      (fun i ↦ hs_V₁ (e i)) (fun i ↦ ht_V₂ (e i))
      hs0 hs1 hs2_not ht0 (ht01_not.resolve_left (not_not.mpr ht0)) ht2
  · by_cases ht1 : (t ∘ e) 1 ∈ L j₀
    · let f : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hf2 : f 2 = 2 := by decide
      refine hasPairedPathCover_of_perm f ?_
      exact rank_four_case5_1 hw hbip hℓ hcov₁ hcov₂ hlace heq_ex
        ((hs_inj.comp e.injective).comp f.injective) ((ht_inj.comp e.injective).comp f.injective)
        (fun i ↦ hs_V₁ (e (f i))) (fun i ↦ ht_V₂ (e (f i)))
        (by simpa [f] using hs1) (by simpa [f] using hs0) (by simpa [hf2] using hs2_not)
        (by simpa [f] using ht1) (by simpa [f] using ht0) (by simpa [hf2] using ht2)
    · exact rank_four_case5_2 hw hbip hℓ hcov₁ hcov₂ hlace heq_ex hcard_V₁ hcard_V₂
        (hs_inj.comp e.injective) (ht_inj.comp e.injective)
        (fun i ↦ hs_V₁ (e i)) (fun i ↦ ht_V₂ (e i))
        hs0 hs1 hs2_not ht0 ht1 ht2 hother'

/-- Unique-full-layer rank-`4` `3`-PDPC: `w_{j₀} = 3`, `S ⊈ L j₀`, `T ⊈ L j₀`, and `w_j ≤ 2`
for all `j ≠ j₀`. -/
private theorem rank_four_case5 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcard : ∀ j : Fin ℓ, 6 ≤ (L j).ncard)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 2)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hw₀ : layerWeight L s t j₀ = 3)
    (hs_not : ∃ i, s i ∉ L j₀) (ht_not : ∃ i, t i ∉ L j₀)
    (hother : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ 2) :
    G.HasPairedPathCover s t := by
  classical
  let S₀ : Finset (Fin 3) := Finset.univ.filter fun i ↦ s i ∈ L j₀
  let T₀ : Finset (Fin 3) := Finset.univ.filter fun i ↦ t i ∈ L j₀
  by_cases hS : 2 ≤ S₀.card
  · exact rank_four_case5_of_two_sources hw hbip hℓ hcard hlayers
      hs_inj ht_inj hs_V₁ ht_V₂ hw₀ hs_not ht_not hother hS
  · have hunion : S₀ ∪ T₀ = Finset.univ := by
      ext i
      simp only [S₀, T₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact all_mem_of_layerWeight_eq hw₀ i
    have hcard_sum : 3 ≤ S₀.card + T₀.card := by
      calc 3 = (Finset.univ : Finset (Fin 3)).card := by simp
        _ = (S₀ ∪ T₀).card := by rw [hunion]
        _ ≤ S₀.card + T₀.card := Finset.card_union_le S₀ T₀
    have hT : 2 ≤ T₀.card := by omega
    exact (rank_four_case5_of_two_sources hw hbip.symm hℓ hcard hlayers
      ht_inj hs_inj ht_V₂ hs_V₁ (by rw [layerWeight_comm]; exact hw₀) ht_not hs_not
      (fun j hj ↦ by rw [layerWeight_comm]; exact hother j hj) hT).symm

end Case5

section Case6

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Directed two-full-layer rank-`4` `3`-PDPC: `{s 0, s 1, t 2} ⊆ L j₁` and
`{s 2, t 0, t 1} ⊆ L j₂`. -/
private theorem rank_four_case6_directed (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcard : ∀ j : Fin ℓ, 6 ≤ (L j).ncard)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 2)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (hs0 : s 0 ∈ L j₁) (hs1 : s 1 ∈ L j₁) (ht2 : t 2 ∈ L j₁)
    (hs2 : s 2 ∈ L j₂) (ht0 : t 0 ∈ L j₂) (ht1 : t 1 ∈ L j₂) :
    G.HasPairedPathCover s t := by
  have hfin : Finite V := hw.finite_of_layers_pdpc hlayers
  obtain ⟨_, hcov, hlace, heq_ex, hsplit⟩ :=
    layer_bipartite_data hbip (by decide : 2 ≤ 3) hlayers (fun j ↦ by have := hcard j; omega)
  have hcov₁ := fun j ↦ hcov j 1 le_rfl (by decide)
  have hcov₂ := fun j ↦ hcov j 2 (by decide) le_rfl
  have hcard_j₁_V₂ : 3 ≤ (L j₁ ∩ V₂).ncard := by
    have := hsplit j₁; have := hcard j₁; omega
  obtain ⟨v₁, ⟨hv₁_j₁, hv₁_V₂⟩, hv₁_ne_t2, hv₁_ne_s2n⟩ :=
    exists_mem_avoiding_two hcard_j₁_V₂ (t 2) (hw.layerNeighbor (s 2) j₁)
  let u₁ := hw.layerNeighbor v₁ j₂
  have hv₁_adj : G.Adj v₁ u₁ := adj_layerNeighbor_of_mem hw hj₁₂ hv₁_j₁
  have hu₁_ne_s2 : u₁ ≠ s 2 := fun hEq ↦ hv₁_ne_s2n <| by
    have hback := congrArg (fun x ↦ hw.layerNeighbor x j₁) hEq
    simpa [u₁, hw.layerNeighbor_layerNeighbor_of_mem j₂ hv₁_j₁] using hback
  obtain ⟨Pbar₀, v₃, B₂, hPbar₀, hB₂, hv₃_j₁, hv₃_V₂, -, hs1_Pbar₀, hs1_B₂, hd₀B,
      hPbar₀_sub, hB₂_sub, hcov_j₁⟩ :=
    split_layer_two_pdpc_first hbip (hcov₂ j₁) (hs_inj.ne (by decide)) hv₁_ne_t2
      hs0 hs1 hv₁_j₁ ht2 (hs_V₁ 0) (hs_V₁ 1) hv₁_V₂ (ht_V₂ 2)
  obtain ⟨Phat₀, u₃, C₁, hPhat₀, hC₁, hu₃_j₂, hu₃_V₁, ht1_Phat₀, ht1_C₁, hdPhC,
      hPhat₀_sub, hC₁_sub, hcov_j₂⟩ :=
    split_layer_two_pdpc_last hbip (hcov₂ j₂) hu₁_ne_s2 (ht_inj.ne (by decide))
      (hw.layerNeighbor_mem v₁ j₂) hs2 ht0 ht1
      (hbip.mem_of_mem_adj' hv₁_V₂ hv₁_adj) (hs_V₁ 2) (ht_V₂ 0) (ht_V₂ 1)
  obtain ⟨j₃, j₄, hj₃₁, hj₃₂, hj₄₁, hj₄₂, hj₄₃⟩ := exists_two_layers_ne_two hℓ j₁ j₂
  obtain ⟨H₃, hs1_v2, ht1_u2, hH₃, hH₃_sub, hH₃_cov⟩ :=
    cross_two_layer_ham_path hw hbip hj₃₁.symm hj₃₂.symm (hcov₁ j₃) hs1 ht1 (hs_V₁ 1) (ht_V₂ 1)
  obtain ⟨H₄, hu₃_adj, hv₃_adj, hH₄, hH₄_sub, hH₄_cov⟩ :=
    cross_two_layer_ham_path hw hbip hj₄₂.symm hj₄₁.symm (hcov₁ j₄) hu₃_j₂ hv₃_j₁ hu₃_V₁ hv₃_V₂
  have hnil1 : ∀ w ∈ (Walk.nil : G.Walk (s 1) (s 1)).support, w ∈ L j₁ := nil_sub_layer hs1
  have hnil_t1 : ∀ w ∈ (Walk.nil : G.Walk (t 1) (t 1)).support, w ∈ L j₂ := nil_sub_layer ht1
  let P₀ : G.Walk (s 0) (t 0) := glue2 Pbar₀ Phat₀ hv₁_adj
  let P₁ : G.Walk (s 1) (t 1) := glue3 Walk.nil H₃ Walk.nil hs1_v2 ht1_u2.symm
  let P₂ : G.Walk (s 2) (t 2) := glue3 C₁ H₄ B₂ hu₃_adj hv₃_adj.symm
  refine hasPairedPathCover_three_of_walks hw hbip hlace heq_ex {j₁, j₂, j₃, j₄}
    hs_inj ht_inj hs_V₁ ht_V₂ P₀ P₁ P₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact isPath_glue2 hPbar₀ hPhat₀ hv₁_adj
      (hw.disjoint_support_of_layers hj₁₂ hPbar₀_sub hPhat₀_sub)
  · exact isPath_glue3 Walk.IsPath.nil hH₃ Walk.IsPath.nil hs1_v2 ht1_u2.symm
      (hw.disjoint_support_of_layers hj₃₁.symm hnil1 hH₃_sub)
      (hw.disjoint_support_of_layers hj₁₂ hnil1 hnil_t1)
      (hw.disjoint_support_of_layers hj₃₂ hH₃_sub hnil_t1)
  · exact isPath_glue3 hC₁ hH₄ hB₂ hu₃_adj hv₃_adj.symm
      (hw.disjoint_support_of_layers hj₄₂.symm hC₁_sub hH₄_sub)
      (hw.disjoint_support_of_layers hj₁₂.symm hC₁_sub hB₂_sub)
      (hw.disjoint_support_of_layers hj₄₁ hH₄_sub hB₂_sub)
  · exact disjoint_glue2_left
      (disjoint_glue3_right (disjoint_nil_right hs1_Pbar₀)
        (hw.disjoint_support_of_layers hj₃₁.symm hPbar₀_sub hH₃_sub)
        (hw.disjoint_support_of_layers hj₁₂ hPbar₀_sub hnil_t1))
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₁₂.symm hPhat₀_sub hnil1)
        (hw.disjoint_support_of_layers hj₃₂.symm hPhat₀_sub hH₃_sub)
        (disjoint_nil_right ht1_Phat₀))
  · exact disjoint_glue2_left
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₁₂ hPbar₀_sub hC₁_sub)
        (hw.disjoint_support_of_layers hj₄₁.symm hPbar₀_sub hH₄_sub) hd₀B)
      (disjoint_glue3_right hdPhC
        (hw.disjoint_support_of_layers hj₄₂.symm hPhat₀_sub hH₄_sub)
        (hw.disjoint_support_of_layers hj₁₂.symm hPhat₀_sub hB₂_sub))
  · exact disjoint_glue3_left
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₁₂ hnil1 hC₁_sub)
        (hw.disjoint_support_of_layers hj₄₁.symm hnil1 hH₄_sub) (disjoint_nil_left hs1_B₂))
      (disjoint_glue3_right (hw.disjoint_support_of_layers hj₃₂ hH₃_sub hC₁_sub)
        (hw.disjoint_support_of_layers hj₄₃.symm hH₃_sub hH₄_sub)
        (hw.disjoint_support_of_layers hj₃₁ hH₃_sub hB₂_sub))
      (disjoint_glue3_right (disjoint_nil_left ht1_C₁)
        (hw.disjoint_support_of_layers hj₄₂.symm hnil_t1 hH₄_sub)
        (hw.disjoint_support_of_layers hj₁₂.symm hnil_t1 hB₂_sub))
  · exact sub_glue2 (sub_biUnion (by simp) hPbar₀_sub) (sub_biUnion (by simp) hPhat₀_sub)
  · exact sub_glue3 (sub_biUnion (by simp) hnil1)
      (sub_biUnion (by simp) hH₃_sub) (sub_biUnion (by simp) hnil_t1)
  · exact sub_glue3 (sub_biUnion (by simp) hC₁_sub)
      (sub_biUnion (by simp) hH₄_sub) (sub_biUnion (by simp) hB₂_sub)
  · intro j hj w hwj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rcases hcov_j₁ w hwj with h0 | rfl | hB
      exacts [Or.inl (by simp [P₀, h0]), Or.inr (Or.inl (by simp [P₁])),
        Or.inr (Or.inr (by simp [P₂, hB]))]
    · rcases hcov_j₂ w hwj with h0 | hC | rfl
      exacts [Or.inl (by simp [P₀, h0]), Or.inr (Or.inr (by simp [P₂, hC])),
        Or.inr (Or.inl (by simp [P₁]))]
    · exact Or.inr (Or.inl (by simp [P₁, hH₃_cov w hwj]))
    · exact Or.inr (Or.inr (by simp [P₂, hH₄_cov w hwj]))

private theorem rank_four_case6_of_two_sources (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcard : ∀ j : Fin ℓ, 6 ≤ (L j).ncard)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 2)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (hdich : ∀ i : Fin 3, (s i ∈ L j₁ ∧ t i ∈ L j₂) ∨ (s i ∈ L j₂ ∧ t i ∈ L j₁))
    [DecidablePred fun i : Fin 3 ↦ s i ∈ L j₁]
    (hS₁ : (Finset.univ.filter fun i : Fin 3 ↦ s i ∈ L j₁).card = 2) :
    G.HasPairedPathCover s t := by
  obtain ⟨e, hs0, hs1, hs2_not⟩ := exists_perm_two_of_three hS₁
  refine hasPairedPathCover_of_perm e ?_
  have ht0 : t (e 0) ∈ L j₂ :=
    ((hdich (e 0)).resolve_right fun h ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs0 h.1).2
  have ht1 : t (e 1) ∈ L j₂ :=
    ((hdich (e 1)).resolve_right fun h ↦ Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs1 h.1).2
  have h2 : s (e 2) ∈ L j₂ ∧ t (e 2) ∈ L j₁ := (hdich (e 2)).resolve_left fun h ↦ hs2_not h.1
  exact rank_four_case6_directed hw hbip hℓ hcard hlayers
    (hs_inj.comp e.injective) (ht_inj.comp e.injective)
    (fun i ↦ hs_V₁ (e i)) (fun i ↦ ht_V₂ (e i)) hj₁₂ hs0 hs1 h2.2 h2.1 ht0 ht1

/-- Two-full-layer rank-`4` `3`-PDPC: `j₁ ≠ j₂`, `w_{j₁} = w_{j₂} = 3`, `S ⊈ L j₁`, and
`T ⊈ L j₁`. -/
private theorem rank_four_case6 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcard : ∀ j : Fin ℓ, 6 ≤ (L j).ncard)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 2)
    {s t : Fin 3 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (hw₁ : layerWeight L s t j₁ = 3) (hw₂ : layerWeight L s t j₂ = 3)
    (hs_not₁ : ∃ i, s i ∉ L j₁) (ht_not₁ : ∃ i, t i ∉ L j₁) :
    G.HasPairedPathCover s t := by
  classical
  have hdich : ∀ i : Fin 3, (s i ∈ L j₁ ∧ t i ∈ L j₂) ∨ (s i ∈ L j₂ ∧ t i ∈ L j₁) := fun i ↦ by
    rcases all_mem_of_layerWeight_eq hw₁ i with hs1 | ht1
    · exact Or.inl ⟨hs1, (all_mem_of_layerWeight_eq hw₂ i).resolve_left fun hs2 ↦
        Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) hs1 hs2⟩
    · exact Or.inr ⟨(all_mem_of_layerWeight_eq hw₂ i).resolve_right fun ht2 ↦
        Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) ht1 ht2, ht1⟩
  let S₁ : Finset (Fin 3) := Finset.univ.filter fun i ↦ s i ∈ L j₁
  let S₂ : Finset (Fin 3) := Finset.univ.filter fun i ↦ s i ∈ L j₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) h1 h2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hdich i).imp And.left And.left
  have hsum : S₁.card + S₂.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hS₁_pos : 0 < S₁.card := by
    obtain ⟨i, hi_not⟩ := ht_not₁
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, ((hdich i).resolve_right fun h ↦ hi_not h.2).1⟩⟩
  have hS₂_pos : 0 < S₂.card := by
    obtain ⟨i, hi_not⟩ := hs_not₁
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, ((hdich i).resolve_left fun h ↦ hi_not h.1).1⟩⟩
  by_cases h2 : S₁.card = 2
  · exact rank_four_case6_of_two_sources hw hbip hℓ hcard hlayers
      hs_inj ht_inj hs_V₁ ht_V₂ hj₁₂ hdich h2
  · have hS₂_eq : S₂.card = 2 := by omega
    exact rank_four_case6_of_two_sources hw hbip hℓ hcard hlayers
      hs_inj ht_inj hs_V₁ ht_V₂ hj₁₂.symm (fun i ↦ (hdich i).symm) hS₂_eq

end Case6

section BaseRank4

/-- Side-prescribed `3`-to-`3` paired disjoint path coverability on rank-`4` bipartite welds:
every bipartite weld `G` of `ℓ ≥ 4` layers `G.induce (L j)`, each of order at least `6` and
side-prescribed `2`-to-`2` paired disjoint path coverable, is side-prescribed `3`-to-`3` paired
disjoint path coverable with respect to every ambient full bipartition `(V₁, V₂)`. -/
theorem rank_four_weld_bipartitePairedPathCoverable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    {L : Fin ℓ → Set V} (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 4 ≤ ℓ)
    (hcard : ∀ j : Fin ℓ, 6 ≤ (L j).ncard)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 2) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ 3 := by
  rw [isBipartitePairedPathCoverableWith_def]
  refine ⟨hbip, fun s t hs_inj ht_inj hs_V₁ ht_V₂ ↦ ?_⟩
  obtain ⟨_, _, _, _, hhalf⟩ :=
    layer_bipartite_data hbip (by decide : 2 ≤ 3) hlayers (fun j ↦ by have := hcard j; omega)
  have hcard_weak : ∀ j : Fin ℓ, 2 * (3 - 1) ≤ (L j).ncard := fun j ↦ by
    have := hcard j; omega
  have hmatch_card : ∀ j : Fin ℓ, 2 * (3 - 1) - 1 ≤ (L j ∩ V₂).ncard := fun j ↦ by
    have ⟨heq, htwo⟩ := hhalf j; have := hcard j; omega
  rcases layerWeight_six_cases hw (by decide : 1 ≤ 3) s t with
    h1 | ⟨j₀, hs₀, ht₀⟩ | ⟨j₁, j₂, hj₁₂, hs₁, ht₂⟩ |
    ⟨j₀, hsub, hother⟩ | ⟨j₀, hw₀, hs_not, ht_not, hother⟩ |
    ⟨j₁, j₂, hj₁₂, hw₁, hw₂, hs_not₁, ht_not₁⟩
  · exact induction_case1 hw hbip (by decide : 2 ≤ 3) hlayers hcard_weak hmatch_card
      hs_inj ht_inj hs_V₁ ht_V₂ h1
  · exact induction_case2 hw hbip (by decide : 3 ≤ 3) (by omega) hlayers hcard_weak
      hs_inj ht_inj hs_V₁ ht_V₂ hs₀ ht₀
  · exact induction_case3 hw hbip (by decide : 3 ≤ 3) hℓ hlayers hcard_weak
      hs_inj ht_inj hs_V₁ ht_V₂ hj₁₂ hs₁ ht₂
  · exact induction_case4 hw hbip (by decide : 3 ≤ 3) hℓ hlayers hcard_weak
      hs_inj ht_inj hs_V₁ ht_V₂ hsub hother
  · exact rank_four_case5 hw hbip hℓ hcard hlayers
      hs_inj ht_inj hs_V₁ ht_V₂ hw₀ hs_not ht_not hother
  · exact rank_four_case6 hw hbip hℓ hcard hlayers
      hs_inj ht_inj hs_V₁ ht_V₂ hj₁₂ hw₁ hw₂ hs_not₁ ht_not₁

end BaseRank4

end Papers.arxiv_2402_11381
