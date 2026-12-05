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
public import Papers.arxiv_2402_11381.InductionCase1
public import Papers.arxiv_2402_11381.InductionCases23
public import Papers.arxiv_2402_11381.InductionCase4
public import Papers.arxiv_2402_11381.InductionCase5
public import Papers.arxiv_2402_11381.InductionCase6

/-!
# Proposition 1.6: Inductive Step for Bipartite Welds

This module assembles Cases 1 through 6 into the full inductive step (`\label{prop:inductionDPC}`,
Proposition 1.6) of `arXiv:2402.11381`, together with the exhaustive 6-case partition lemma
`layerWeight_six_cases` reused in Theorem 1.5(b) and Theorem 1.5(c).

## Main declarations

* `Papers.arxiv_2402_11381.layerWeight_le`: every layer weight satisfies
  `layerWeight L s t j ≤ n`.
* `Papers.arxiv_2402_11381.layerWeight_six_cases`: exhaustive 6-case trichotomy on the layer
  weights `{layerWeight L s t j | j : Fin ℓ}` matching Cases 1–6 of Proposition 1.6 and
  Theorem 1.5(b)–(c).
* `Papers.arxiv_2402_11381.proposition_inductionDPC`: Proposition 1.6.

## Source correspondence

* `main.tex` (`\label{prop:inductionDPC}`, lines 164–179 and
  208–361):
  * Exhaustive 6-case classification of `S, T` across weld layers (`layerWeight_six_cases`).
  * Full statement and proof of Proposition 1.6 (`proposition_inductionDPC`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section CasePartition

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Every layer weight `layerWeight L s t j` is at most `n`. -/
theorem layerWeight_le {n : ℕ} (s t : Fin n → V) (j : Fin ℓ) :
    layerWeight L s t j ≤ n := by
  classical
  rw [layerWeight_def]
  calc (Finset.univ.filter fun i : Fin n ↦ s i ∈ L j ∨ t i ∈ L j).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Exhaustive 6-way partition of endpoint pairs `(s, t)` across the layers `L : Fin ℓ → Set V`
of a graph weld according to which layers attain full weight `n`. -/
theorem layerWeight_six_cases (hw : IsWeld G L) {n : ℕ} (hn : 1 ≤ n) (s t : Fin n → V) :
    (∀ j : Fin ℓ, layerWeight L s t j ≤ n - 1) ∨
    (∃ j₀ : Fin ℓ, (∀ i, s i ∈ L j₀) ∧ (∀ i, t i ∈ L j₀)) ∨
    (∃ j₁ j₂ : Fin ℓ, j₁ ≠ j₂ ∧ (∀ i, s i ∈ L j₁) ∧ (∀ i, t i ∈ L j₂)) ∨
    (∃ j₀ : Fin ℓ,
      (((∀ i, s i ∈ L j₀) ∧ ∃ i, t i ∉ L j₀) ∨ ((∀ i, t i ∈ L j₀) ∧ ∃ i, s i ∉ L j₀)) ∧
      ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ n - 1) ∨
    (∃ j₀ : Fin ℓ, layerWeight L s t j₀ = n ∧ (∃ i, s i ∉ L j₀) ∧ (∃ i, t i ∉ L j₀) ∧
      ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ n - 1) ∨
    (∃ j₁ j₂ : Fin ℓ, j₁ ≠ j₂ ∧ layerWeight L s t j₁ = n ∧ layerWeight L s t j₂ = n ∧
      (∃ i, s i ∉ L j₁) ∧ (∃ i, t i ∉ L j₁)) := by
  classical
  have hfull_iff : ∀ j : Fin ℓ,
      layerWeight L s t j = n ↔ ∀ i : Fin n, s i ∈ L j ∨ t i ∈ L j := by
    intro j
    rw [layerWeight_def]
    constructor
    · intro hEq i
      have hsub : (Finset.univ.filter fun r : Fin n ↦ s r ∈ L j ∨ t r ∈ L j) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hEq)
      have hi : i ∈ Finset.univ.filter fun r : Fin n ↦ s r ∈ L j ∨ t r ∈ L j := by
        rw [hsub]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    · intro hall
      have hsub : (Finset.univ.filter fun r : Fin n ↦ s r ∈ L j ∨ t r ∈ L j) = Finset.univ :=
        Finset.filter_eq_self.mpr fun r _ ↦ hall r
      rw [hsub, Finset.card_univ, Fintype.card_fin]
  by_cases h1 : ∀ j : Fin ℓ, layerWeight L s t j ≤ n - 1
  · exact Or.inl h1
  · push Not at h1
    obtain ⟨j₁, hj₁_gt⟩ := h1
    have hj₁_eq : layerWeight L s t j₁ = n := by
      have := layerWeight_le (L := L) s t j₁; omega
    by_cases hother : ∀ j : Fin ℓ, j ≠ j₁ → layerWeight L s t j ≤ n - 1
    · -- Unique layer `j₁` has `w_{j₁} = n`.
      by_cases hs₁ : ∀ i, s i ∈ L j₁ <;> by_cases ht₁ : ∀ i, t i ∈ L j₁
      · exact Or.inr (Or.inl ⟨j₁, hs₁, ht₁⟩)
      · push Not at ht₁
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j₁, Or.inl ⟨hs₁, ht₁⟩, hother⟩)))
      · push Not at hs₁
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j₁, Or.inr ⟨ht₁, hs₁⟩, hother⟩)))
      · push Not at hs₁ ht₁
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j₁, hj₁_eq, hs₁, ht₁, hother⟩))))
    · -- At least two distinct layers `j₁ ≠ j₂` have `w = n`.
      push Not at hother
      obtain ⟨j₂, hj₂₁, hj₂_gt⟩ := hother
      have hj₂_eq : layerWeight L s t j₂ = n := by
        have := layerWeight_le (L := L) s t j₂; omega
      have h12 : j₁ ≠ j₂ := hj₂₁.symm
      by_cases hs₁ : ∀ i, s i ∈ L j₁
      · -- Every `s i ∈ L j₁`, so `s i ∉ L j₂`, hence `t i ∈ L j₂` for all `i` (Case 3).
        have ht₂ : ∀ i, t i ∈ L j₂ := fun i ↦
          ((hfull_iff j₂).mp hj₂_eq i).resolve_left fun hsi2 ↦
            h12 (hw.mem_inj (hs₁ i) hsi2)
        exact Or.inr (Or.inr (Or.inl ⟨j₁, j₂, h12, hs₁, ht₂⟩))
      · push Not at hs₁
        by_cases ht₁ : ∀ i, t i ∈ L j₁
        · -- Every `t i ∈ L j₁`, so `t i ∉ L j₂`, hence `s i ∈ L j₂` for all `i` (Case 3).
          have hs₂ : ∀ i, s i ∈ L j₂ := fun i ↦
            ((hfull_iff j₂).mp hj₂_eq i).resolve_right fun hti2 ↦
              h12 (hw.mem_inj (ht₁ i) hti2)
          exact Or.inr (Or.inr (Or.inl ⟨j₂, j₁, hj₂₁, hs₂, ht₁⟩))
        · push Not at ht₁
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j₁, j₂, h12, hj₁_eq, hj₂_eq, hs₁, ht₁⟩))))

end CasePartition

section Proposition16

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Inductive step for paired disjoint path covers on bipartite welds: let `n ≥ 3` and
`ℓ ≥ n + 1`, and let `G` be a bipartite weld of `ℓ` layers `G_j = G.induce (L j)` such that each
layer has at least `4n - 2` vertices and is side-prescribed `(n - 1)`-to-`(n - 1)` paired disjoint
path coverable with respect to an equitable bipartition. Then for every full bipartition
`(V₁, V₂)` of `G` and every choice of `n`-subsets `S ⊆ V₁` and `T ⊆ V₂`, `G` admits an `n`-PDPC. -/
theorem proposition_inductionDPC (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 3 ≤ n) (hℓ : n + 1 ≤ ℓ)
    (hcard : ∀ j : Fin ℓ, 4 * n - 2 ≤ (L j).ncard)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1)) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ n := by
  rw [isBipartitePairedPathCoverableWith_def]
  refine ⟨hbip, fun s t hs_inj ht_inj hs_V₁ ht_V₂ ↦ ?_⟩
  obtain ⟨_, _, _, _, hhalf⟩ :=
    layer_bipartite_data hbip (by omega) hlayers (fun j ↦ by have := hcard j; omega)
  have hcard_weak : ∀ j : Fin ℓ, 2 * (n - 1) ≤ (L j).ncard := fun j ↦ by
    have := hcard j; omega
  have hmatch_card : ∀ j : Fin ℓ, 2 * (n - 1) - 1 ≤ (L j ∩ V₂).ncard := fun j ↦ by
    have ⟨heq, htwo⟩ := hhalf j; have := hcard j; omega
  rcases layerWeight_six_cases hw (by omega : 1 ≤ n) s t with
    h1 | ⟨j₀, hs₀, ht₀⟩ | ⟨j₁, j₂, hj₁₂, hs₁, ht₂⟩ |
    ⟨j₀, hsub, hother⟩ | ⟨j₀, hw₀, hs_not, ht_not, hother⟩ |
    ⟨j₁, j₂, hj₁₂, hw₁, hw₂, hs_not₁, ht_not₁⟩
  · exact induction_case1 hw hbip (by omega) hlayers hcard_weak hmatch_card
      hs_inj ht_inj hs_V₁ ht_V₂ h1
  · exact induction_case2 hw hbip hn (by omega) hlayers hcard_weak
      hs_inj ht_inj hs_V₁ ht_V₂ hs₀ ht₀
  · exact induction_case3 hw hbip hn (by omega) hlayers hcard_weak
      hs_inj ht_inj hs_V₁ ht_V₂ hj₁₂ hs₁ ht₂
  · exact induction_case4 hw hbip hn hℓ hlayers hcard_weak
      hs_inj ht_inj hs_V₁ ht_V₂ hsub hother
  · exact induction_case5 hw hbip hn hℓ hlayers hcard
      hs_inj ht_inj hs_V₁ ht_V₂ hw₀ hs_not ht_not hother
  · exact induction_case6 hw hbip hn (by omega) hlayers hcard
      hs_inj ht_inj hs_V₁ ht_V₂ hj₁₂ hw₁ hw₂ hs_not₁ ht_not₁

end Proposition16

end Papers.arxiv_2402_11381
