module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfei Yue, "Some new Bollob\'as-type
   inequalities", arXiv:2405.17639 (v2), https://arxiv.org/abs/2405.17639v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_17639.OrderedSetPair

/-!
# Partite Symmetric Bollobás-Type Inequalities and Partite LYM Variations

This module develops Wave 2B of the Lean 4 formalization of Erfei Yue, *Some new Bollobás-type
inequalities* (*Discrete Mathematics*, 2026; `arXiv:2405.17639`), covering Section 3 and the
corresponding main results from Section 1 on symmetric cross-disjoint set-pair systems over set
partitions and their Lubell–Yamamoto–Meshalkin (LYM) consequences:

1. **Hybrid block-permutation bound for cross-disjoint pairs**: combining ordinary `Numbering`
   separation on one distinguished block `X l` with `Numbering.SentinelSeparates` on `Option ↥(X k)`
   across all remaining blocks `k ≠ l` yields the general semifield bound
   `∑ i, (∏ k, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹ ≤
     (∏ k, (1 + (#(X k) : 𝕜))) / (1 + (#(X l) : 𝕜))`
   under a cover assumption `∀ i, A i ⊆ Finset.univ.biUnion X`, together with its `Fin m` / `Fin n`
   / `Fin r` specialization over `ℝ`.
2. **Sharp two-block symmetric Bollobás inequality and tightness**: applying the hybrid bound to a
   two-block cover `(X₁, X₂)` at `l = 0` and `l = 1` gives `≤ min (1 + #X₁) (1 + #X₂)`, hence
   `≤ 1 + ⌊n / 2⌋` for any disjoint two-partition of `Fin n`. Tightness for every `n : ℕ` is
   witnessed by all complementary `⌊n / 2⌋`-element pairs `(F, Fᶜ)` against an initial block `X₁`
   of size `⌊n / 2⌋`.
3. **General `r`-partition symmetric Bollobás inequality**: multiplying the hybrid bound across all
   `l : Fin r` (`1 ≤ r`) yields `≤ (∏ k, (1 + #(X k))) ^ ((r - 1) / r)` for any cover and
   `≤ (1 + n / r) ^ (r - 1)` for any pairwise-disjoint `r`-partition of `Fin n`, with the `r = 2`
   specialization `≤ 1 + n / 2`.
4. **Antichain bridge, partite LYM inequalities, and intended-domain witness**: equivalence between
   `Finset.IsCrossDisjointPairs F (fun i ↦ (F i)ᶜ)` and `Pairwise (fun i j ↦ ¬ F i ⊆ F j)` (and its
   decomposition into `Function.Injective F` and `IsAntichain (· ⊆ ·) (Set.range F)`), the classical
   LYM inequality, 2-partition and `r`-partition LYM variations in both `Finset` and `Fin m`-indexed
   forms, and a non-degenerate `r = 3, n = 6` intended-domain witness.

## Main declarations

- `Finset.sum_inv_prod_choose_add_le_div_one_add_card_of_isCrossDisjointPairs`,
  `Finset.sum_inv_prod_choose_add_le_div_one_add_card_fin`: single-block-omitted product upper
  bound via hybrid block permutations over an arbitrary semifield and over `ℝ` on `Fin n`.
- `Finset.sum_inv_mul_choose_add_le_min_one_add_card_fin`,
  `Finset.sum_inv_mul_choose_add_le_one_add_div_two_fin`,
  `Finset.sum_inv_prod_choose_add_le_one_add_div_two_fin_two`: sharp two-partition symmetric
  Bollobás bounds (`min (1 + #X₁) (1 + #X₂)` and `1 + ⌊n / 2⌋`).
- `Finset.exists_isCrossDisjointPairs_eq_one_add_div_two`: complementary `⌊n / 2⌋`-uniform family
  attaining `1 + ⌊n / 2⌋` for every `n : ℕ`.
- `Finset.sum_inv_prod_choose_add_le_rpow_prod_one_add_card_fin`,
  `Finset.sum_inv_prod_choose_add_le_one_add_div_pow_sub_one_fin`,
  `Finset.sum_inv_mul_choose_add_le_one_add_half_fin`: `r`-partition symmetric Bollobás bounds and
  their `r = 2` specialization.
- `Finset.isCrossDisjointPairs_compl_iff`,
  `Finset.pairwise_not_subset_iff_injective_and_isAntichain`,
  `Finset.sum_inv_choose_le_one_of_isAntichain_fin`,
  `Finset.sum_inv_choose_le_one_of_pairwise_not_subset_fin`,
  `Finset.sum_inv_mul_choose_le_one_add_div_two_of_isAntichain_fin`,
  `Finset.sum_inv_mul_choose_le_one_add_div_two_of_pairwise_not_subset_fin`,
  `Finset.sum_inv_prod_choose_le_one_add_div_pow_sub_one_of_isAntichain_fin`,
  `Finset.sum_inv_prod_choose_le_pow_sub_one_of_pairwise_not_subset_fin`: antichain-to-Bollobás
  bridge, classical LYM inequality, and 2-partition / `r`-partition LYM variations.
- `Finset.exists_partite_isCrossDisjointPairs_and_antichain_fin_six`: non-degenerate `r = 3, n = 6`
  intended-domain witness jointly satisfying the partite symmetric Bollobás and partite LYM
  hypotheses.

## Source correspondence

- `main.tex`:
  - Lemma 3.1 (`\label{L1}`, lines 343–350; proof lines 351–422):
    `Finset.sum_inv_prod_choose_add_le_div_one_add_card_of_isCrossDisjointPairs`,
    `Finset.sum_inv_prod_choose_add_le_div_one_add_card_fin`.
  - Theorem 1.8 (`\label{Th:2}`, lines 188–195; proof lines 424–429):
    `Finset.sum_inv_mul_choose_add_le_min_one_add_card_fin`,
    `Finset.sum_inv_mul_choose_add_le_one_add_div_two_fin`,
    `Finset.sum_inv_prod_choose_add_le_one_add_div_two_fin_two`.
  - Example 2 (`lizi`, lines 431–437):
    `Finset.exists_isCrossDisjointPairs_eq_one_add_div_two`.
  - Theorem 1.9 (`\label{Th:sym}`, lines 197–205; proof lines 439–444) and `r = 2` remark
    (lines 207–211):
    `Finset.sum_inv_prod_choose_add_le_rpow_prod_one_add_card_fin`,
    `Finset.sum_inv_prod_choose_add_le_one_add_div_pow_sub_one_fin`,
    `Finset.sum_inv_mul_choose_add_le_one_add_half_fin`.
  - Antichain definition and Bollobás reduction (lines 446, 457–458):
    `Finset.isCrossDisjointPairs_compl_iff`,
    `Finset.pairwise_not_subset_iff_injective_and_isAntichain`.
  - Theorem 3.2 (LYM inequality, lines 450–455):
    `Finset.sum_inv_choose_le_one_of_isAntichain_fin`,
    `Finset.sum_inv_choose_le_one_of_pairwise_not_subset_fin`.
  - Corollary 3.3 (2-partition LYM inequality, lines 461–467):
    `Finset.sum_inv_mul_choose_le_one_add_div_two_of_isAntichain_fin`,
    `Finset.sum_inv_mul_choose_le_one_add_div_two_of_pairwise_not_subset_fin`.
  - Corollary 3.4 (`r`-partition LYM inequality, lines 469–475, with `1 ≤ r` from line 197 guarding
    `(n : ℝ) / r` and `r - 1`):
    `Finset.sum_inv_prod_choose_le_one_add_div_pow_sub_one_of_isAntichain_fin`,
    `Finset.sum_inv_prod_choose_le_pow_sub_one_of_pairwise_not_subset_fin`.

## Formalization Notes

None.
-/

@[expose] public section

open Fintype Finset Nat PaperLib.Finset

namespace Finset

section HybridBlockBound

private def hybridBlockEvent {α κ : Type*} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    (X : κ → Finset α) (l : κ) (A B : Finset α) :
    Finset (Numbering ↥(X l) × ∀ k : ↥(Finset.univ.erase l), Numbering (Option ↥(X k.1))) :=
  PaperLib.Numbering.separatingFinset
      ((A ∩ X l).subtype (· ∈ X l)) ((B ∩ X l).subtype (· ∈ X l)) ×ˢ
    Fintype.piFinset fun k : ↥(Finset.univ.erase l) ↦
      Numbering.sentinelSeparatingFinset
        ((A ∩ X k.1).subtype (· ∈ X k.1)) ((B ∩ X k.1).subtype (· ∈ X k.1))

private lemma disjoint_hybridBlockEvent {α κ : Type*} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    {X : κ → Finset α} {l : κ} {A₁ B₁ A₂ B₂ : Finset α}
    (hA₁ : A₁ ⊆ Finset.univ.biUnion X) (hA₂ : A₂ ⊆ Finset.univ.biUnion X)
    (h₁₂ : ¬ Disjoint A₁ B₂) (h₂₁ : ¬ Disjoint A₂ B₁) :
    Disjoint (hybridBlockEvent X l A₁ B₁) (hybridBlockEvent X l A₂ B₂) := by
  rw [Finset.disjoint_left]
  rintro ⟨f, g⟩ hω₁ hω₂
  rcases Finset.mem_product.1 hω₁ with ⟨hf₁, hg₁⟩
  rcases Finset.mem_product.1 hω₂ with ⟨hf₂, hg₂⟩
  rw [PaperLib.Numbering.mem_separatingFinset] at hf₁ hf₂
  have hother :
      ∀ k : κ, k ≠ l → Disjoint (A₁ ∩ X k) (B₂ ∩ X k) ∧ Disjoint (A₂ ∩ X k) (B₁ ∩ X k) := by
    intro k hkl
    let k' : ↥(Finset.univ.erase l) := ⟨k, Finset.mem_erase.2 ⟨hkl, Finset.mem_univ k⟩⟩
    have hs₁ := Numbering.mem_sentinelSeparatingFinset.1 (Fintype.mem_piFinset.1 hg₁ k')
    have hs₂ := Numbering.mem_sentinelSeparatingFinset.1 (Fintype.mem_piFinset.1 hg₂ k')
    have hcross := hs₁.disjoint_cross hs₂
    exact ⟨(disjoint_subtype_inter_iff A₁ B₂ (X k)).1 hcross.1,
      (disjoint_subtype_inter_iff A₂ B₁ (X k)).1 hcross.2⟩
  have hnot₁₂ : ¬ Disjoint ((A₁ ∩ X l).subtype (· ∈ X l)) ((B₂ ∩ X l).subtype (· ∈ X l)) := by
    rw [disjoint_subtype_inter_iff]
    intro hdisj_l
    refine h₁₂ ((forall_disjoint_inter_iff_of_subset_biUnion hA₁).1 fun k ↦ ?_)
    by_cases hkl : k = l
    · exact hkl ▸ hdisj_l
    · exact (hother k hkl).1
  have hnot₂₁ : ¬ Disjoint ((A₂ ∩ X l).subtype (· ∈ X l)) ((B₁ ∩ X l).subtype (· ∈ X l)) := by
    rw [disjoint_subtype_inter_iff]
    intro hdisj_l
    refine h₂₁ ((forall_disjoint_inter_iff_of_subset_biUnion hA₂).1 fun k ↦ ?_)
    by_cases hkl : k = l
    · exact hkl ▸ hdisj_l
    · exact (hother k hkl).2
  exact PaperLib.Numbering.SeparatesPair.not_and_of_not_disjoint hnot₁₂ hnot₂₁ ⟨hf₁, hf₂⟩

private lemma card_hybridBlockEvent_mul_bound
    {α κ : Type*} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    (X : κ → Finset α) (l : κ) {A B : Finset α} (hAB : Disjoint A B) :
    (Fintype.card ↥(X l))! *
        (∏ k : ↥(Finset.univ.erase l), (Fintype.card (Option ↥(X k.1)))!) ≤
      (#(hybridBlockEvent X l A B) * ∏ k ∈ Finset.univ.erase l, (1 + #(X k))) *
        ∏ k : κ, (#(A ∩ X k) + #(B ∩ X k)).choose #(A ∩ X k) := by
  let K : Finset κ := Finset.univ.erase l
  let c : κ → ℕ := fun k ↦ (#(A ∩ X k) + #(B ∩ X k)).choose #(A ∩ X k)
  let s : κ → ℕ := fun k ↦ 1 + #(A ∩ X k) + #(B ∩ X k)
  have hdisj_sub : ∀ k : κ,
      Disjoint ((A ∩ X k).subtype (· ∈ X k)) ((B ∩ X k).subtype (· ∈ X k)) := fun k ↦
    (disjoint_subtype_inter_iff A B (X k)).2
      (hAB.mono Finset.inter_subset_left Finset.inter_subset_left)
  have hl_eq :
      #(PaperLib.Numbering.separatingFinset
          ((A ∩ X l).subtype (· ∈ X l)) ((B ∩ X l).subtype (· ∈ X l))) *
        c l = (Fintype.card ↥(X l))! := by
    have h := PaperLib.Numbering.card_separatingFinset_mul_choose (hdisj_sub l)
    rwa [card_subtype_inter_eq, card_subtype_inter_eq] at h
  have hk_eq : ∀ k : ↥K,
      #(Numbering.sentinelSeparatingFinset
          ((A ∩ X k.1).subtype (· ∈ X k.1)) ((B ∩ X k.1).subtype (· ∈ X k.1))) *
        (s k.1 * c k.1) = (Fintype.card (Option ↥(X k.1)))! := by
    intro k
    have h := Numbering.card_sentinelSeparatingFinset_mul_choose (hdisj_sub k.1)
    rwa [card_subtype_inter_eq, card_subtype_inter_eq] at h
  have hcard_E :
      #(hybridBlockEvent X l A B) =
        #(PaperLib.Numbering.separatingFinset
            ((A ∩ X l).subtype (· ∈ X l)) ((B ∩ X l).subtype (· ∈ X l))) *
          ∏ k : ↥K, #(Numbering.sentinelSeparatingFinset
            ((A ∩ X k.1).subtype (· ∈ X k.1)) ((B ∩ X k.1).subtype (· ∈ X k.1))) := by
    rw [hybridBlockEvent, Finset.card_product, Fintype.card_piFinset]
  have hprod_c : c l * (∏ k : ↥K, c k.1) = ∏ k : κ, c k := by
    rw [Finset.prod_coe_sort K c]
    exact Finset.mul_prod_erase Finset.univ c (Finset.mem_univ l)
  have hprod_s_le : (∏ k : ↥K, s k.1) ≤ ∏ k ∈ K, (1 + #(X k)) := by
    rw [Finset.prod_coe_sort K s]
    refine Finset.prod_le_prod fun k _ ↦ ?_
    have hle := card_inter_add_card_inter_le (S := X k) hAB
    dsimp [s]
    omega
  have hexact :
      (Fintype.card ↥(X l))! * (∏ k : ↥K, (Fintype.card (Option ↥(X k.1)))!) =
        (#(hybridBlockEvent X l A B) * ∏ k : ↥K, s k.1) * ∏ k : κ, c k := by
    calc
      (Fintype.card ↥(X l))! * (∏ k : ↥K, (Fintype.card (Option ↥(X k.1)))!)
          = (#(PaperLib.Numbering.separatingFinset
                ((A ∩ X l).subtype (· ∈ X l)) ((B ∩ X l).subtype (· ∈ X l))) * c l) *
              ∏ k : ↥K,
                (#(Numbering.sentinelSeparatingFinset
                    ((A ∩ X k.1).subtype (· ∈ X k.1)) ((B ∩ X k.1).subtype (· ∈ X k.1))) *
                  (s k.1 * c k.1)) := by
            rw [← hl_eq, Finset.prod_congr rfl fun k _ ↦ (hk_eq k).symm]
      _ = (#(hybridBlockEvent X l A B) * ∏ k : ↥K, s k.1) * (c l * ∏ k : ↥K, c k.1) := by
            rw [hcard_E, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            ring
      _ = (#(hybridBlockEvent X l A B) * ∏ k : ↥K, s k.1) * ∏ k : κ, c k := by
            rw [hprod_c]
  rw [hexact]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod_s_le)

/-- For any finite cover `(X k)_{k : κ}` of a cross-disjoint family `(A i, B i)_{i : ι}` (in the
sense that `A i ⊆ Finset.univ.biUnion X` for all `i`), any distinguished index `l : κ`, and any
strictly ordered semifield `𝕜`,
`∑ i : ι, ((∏ k : κ, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) ≤
  (∏ k : κ, (1 + (#(X k) : 𝕜))) / (1 + (#(X l) : 𝕜))`.
No disjointness hypothesis among the blocks `X k` is required for this single-block-omitted
product bound. -/
theorem sum_inv_prod_choose_add_le_div_one_add_card_of_isCrossDisjointPairs
    {α ι κ 𝕜 : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {X : κ → Finset α} {A B : ι → Finset α}
    (hcover : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (h : IsCrossDisjointPairs A B) (l : κ) :
    ∑ i : ι, ((∏ k : κ, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) ≤
      (∏ k : κ, (1 + (#(X k) : 𝕜))) / (1 + (#(X l) : 𝕜)) := by
  classical
  let K : Finset κ := Finset.univ.erase l
  let Ω := Numbering ↥(X l) × ∀ k : ↥K, Numbering (Option ↥(X k.1))
  let N : ℕ := (Fintype.card ↥(X l))! * ∏ k : ↥K, (Fintype.card (Option ↥(X k.1)))!
  let M : ℕ := ∏ k ∈ K, (1 + #(X k))
  let C : ι → ℕ := fun i ↦ ∏ k : κ, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k)
  have hN_pos : (0 : 𝕜) < (N : 𝕜) := by
    refine Nat.cast_pos.2 (Nat.mul_pos (Nat.factorial_pos _) ?_)
    exact Finset.prod_pos fun k _ ↦ Nat.factorial_pos _
  have hsum_E : ∑ i : ι, #(hybridBlockEvent X l (A i) (B i)) ≤ N := by
    calc
      ∑ i : ι, #(hybridBlockEvent X l (A i) (B i))
          = #(Finset.univ.biUnion fun i ↦ hybridBlockEvent X l (A i) (B i)) := by
            rw [Finset.card_biUnion]
            intro i _ j _ hij
            exact disjoint_hybridBlockEvent (hcover i) (hcover j)
              (h.not_disjoint hij) (h.not_disjoint hij.symm)
      _ ≤ #(Finset.univ : Finset Ω) := Finset.card_le_card (Finset.subset_univ _)
      _ = N := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_numbering, Fintype.card_pi]
            simp only [Fintype.card_numbering, N]
  have hterm : ∀ i : ι,
      ((∏ k : κ, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) ≤
        ((#(hybridBlockEvent X l (A i) (B i)) : 𝕜) / (N : 𝕜)) * (M : 𝕜) := by
    intro i
    have hCi_pos : (0 : 𝕜) < (C i : 𝕜) :=
      Nat.cast_pos.2 (Finset.prod_pos fun k _ ↦ PaperLib.Nat.choose_add_pos _ _)
    have hbound_nat := card_hybridBlockEvent_mul_bound X l (h.disjoint i)
    have hbound_cast :
        (N : 𝕜) ≤ ((#(hybridBlockEvent X l (A i) (B i)) : 𝕜) * (M : 𝕜)) * (C i : 𝕜) := by
      exact_mod_cast hbound_nat
    have hCi_eq :
        (∏ k : κ, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜)) = (C i : 𝕜) := by
      simp [C]
    rw [hCi_eq]
    have hdiv := div_le_div_of_nonneg_right hbound_cast (mul_pos hN_pos hCi_pos).le
    have hlhs : (N : 𝕜) / ((N : 𝕜) * (C i : 𝕜)) = (C i : 𝕜)⁻¹ := by
      rw [div_mul_eq_div_div, div_self hN_pos.ne', one_div]
    have hrhs :
        (((#(hybridBlockEvent X l (A i) (B i)) : 𝕜) * (M : 𝕜)) * (C i : 𝕜)) /
            ((N : 𝕜) * (C i : 𝕜)) =
          ((#(hybridBlockEvent X l (A i) (B i)) : 𝕜) / (N : 𝕜)) * (M : 𝕜) := by
      rw [mul_div_mul_right _ _ hCi_pos.ne', mul_div_right_comm]
    rwa [hlhs, hrhs] at hdiv
  have hM_eq : (M : 𝕜) = (∏ k : κ, (1 + (#(X k) : 𝕜))) / (1 + (#(X l) : 𝕜)) := by
    have hl_pos : (0 : 𝕜) < 1 + (#(X l) : 𝕜) := by positivity
    have hmul : (1 + (#(X l) : 𝕜)) * (M : 𝕜) = ∏ k : κ, (1 + (#(X k) : 𝕜)) := by
      have hnat := Finset.mul_prod_erase Finset.univ (fun k ↦ 1 + #(X k)) (Finset.mem_univ l)
      have hcast : (((1 + #(X l)) * M : ℕ) : 𝕜) = ((∏ k : κ, (1 + #(X k)) : ℕ) : 𝕜) :=
        congrArg Nat.cast hnat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using hcast
    exact eq_div_of_mul_eq hl_pos.ne' (by rw [mul_comm, hmul])
  calc
    ∑ i : ι, ((∏ k : κ, ((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹)
        ≤ ∑ i : ι, ((#(hybridBlockEvent X l (A i) (B i)) : 𝕜) / (N : 𝕜)) * (M : 𝕜) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((∑ i : ι, (#(hybridBlockEvent X l (A i) (B i)) : 𝕜)) / (N : 𝕜)) * (M : 𝕜) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    _ ≤ ((N : 𝕜) / (N : 𝕜)) * (M : 𝕜) := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN_pos.le)
            (Nat.cast_nonneg M)
          rw [← Nat.cast_sum]
          exact Nat.cast_le.2 hsum_E
    _ = (∏ k : κ, (1 + (#(X k) : 𝕜))) / (1 + (#(X l) : 𝕜)) := by
          rw [div_self hN_pos.ne', one_mul, hM_eq]

/-- For any family of blocks `X : Fin r → Finset (Fin n)` covering `Fin n`
(`Finset.univ.biUnion X = Finset.univ`), any cross-disjoint family `(A i, B i)` indexed by `Fin m`,
and any `l : Fin r`,
`∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  (∏ k : Fin r, (1 + (#(X k) : ℝ))) / (1 + (#(X l) : ℝ))`. -/
theorem sum_inv_prod_choose_add_le_div_one_add_card_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsCrossDisjointPairs A B) (l : Fin r) :
    ∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      (∏ k : Fin r, (1 + (#(X k) : ℝ))) / (1 + (#(X l) : ℝ)) :=
  sum_inv_prod_choose_add_le_div_one_add_card_of_isCrossDisjointPairs
    (fun i ↦ hunion.symm ▸ Finset.subset_univ (A i)) h l

end HybridBlockBound

section TwoPartitionSymmetric

private lemma biUnion_fin_two_eq {α : Type*} [DecidableEq α] (X₁ X₂ : Finset α) :
    Finset.univ.biUnion (![X₁, X₂] : Fin 2 → Finset α) = X₁ ∪ X₂ := by
  ext x
  simp [Fin.exists_fin_two]

private lemma pairwise_disjoint_fin_two {α : Type*} {X₁ X₂ : Finset α}
    (hdisj : Disjoint X₁ X₂) :
    Pairwise fun k₁ k₂ : Fin 2 ↦ Disjoint (![X₁, X₂] k₁) (![X₁, X₂] k₂) := by
  intro k₁ k₂ hk
  fin_cases k₁ <;> fin_cases k₂
  · exact False.elim (hk rfl)
  · exact hdisj
  · exact hdisj.symm
  · exact False.elim (hk rfl)

/-- For any two subsets `X₁, X₂ ⊆ Fin n` with `X₁ ∪ X₂ = Finset.univ` and any cross-disjoint
family `(A i, B i)` indexed by `Fin m`,
`∑ i : Fin m, ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
  (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) ≤
  min (1 + (#X₁ : ℝ)) (1 + (#X₂ : ℝ))`. -/
theorem sum_inv_mul_choose_add_le_min_one_add_card_fin
    {m n : ℕ} {X₁ X₂ : Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hunion : X₁ ∪ X₂ = Finset.univ) (h : IsCrossDisjointPairs A B) :
    ∑ i : Fin m,
        ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
          (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) ≤
      min (1 + (#X₁ : ℝ)) (1 + (#X₂ : ℝ)) := by
  let X : Fin 2 → Finset (Fin n) := ![X₁, X₂]
  have hbi : Finset.univ.biUnion X = Finset.univ := (biUnion_fin_two_eq X₁ X₂).trans hunion
  have hlhs :
      ∑ i : Fin m,
          ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
            (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) =
        ∑ i : Fin m, ((∏ k : Fin 2, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [X, Fin.prod_univ_two]
  rw [hlhs]
  refine le_min ?_ ?_
  · have h₁ := sum_inv_prod_choose_add_le_div_one_add_card_fin hbi h 1
    have hpos₂ : (0 : ℝ) < 1 + (#X₂ : ℝ) := by positivity
    simpa [X, Fin.prod_univ_two, mul_div_cancel_right₀ _ hpos₂.ne'] using h₁
  · have h₀ := sum_inv_prod_choose_add_le_div_one_add_card_fin hbi h 0
    have hpos₁ : (0 : ℝ) < 1 + (#X₁ : ℝ) := by positivity
    simpa [X, Fin.prod_univ_two, mul_div_cancel_left₀ _ hpos₁.ne'] using h₀

/-- **Two-Partition Symmetric Bollobás Inequality**: if `Fin n` is the disjoint union of `X₁` and
`X₂`, then for any cross-disjoint family `(A i, B i)` indexed by `Fin m`,
`∑ i : Fin m, ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
  (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) ≤ 1 + ((n / 2 : ℕ) : ℝ)`. -/
theorem sum_inv_mul_choose_add_le_one_add_div_two_fin
    {m n : ℕ} {X₁ X₂ : Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hdisj : Disjoint X₁ X₂) (hunion : X₁ ∪ X₂ = Finset.univ)
    (h : IsCrossDisjointPairs A B) :
    ∑ i : Fin m,
        ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
          (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) ≤
      1 + ((n / 2 : ℕ) : ℝ) := by
  have hsum_card : #X₁ + #X₂ = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  refine (sum_inv_mul_choose_add_le_min_one_add_card_fin hunion h).trans ?_
  by_cases hle : #X₁ ≤ #X₂
  · have hhalf : #X₁ ≤ n / 2 := by omega
    exact (min_le_left _ _).trans (by exact_mod_cast Nat.add_le_add_left hhalf 1)
  · have hhalf : #X₂ ≤ n / 2 := by omega
    exact (min_le_right _ _).trans (by exact_mod_cast Nat.add_le_add_left hhalf 1)

/-- Indexed `Fin 2` form of the two-partition symmetric Bollobás inequality: for any pairwise
disjoint partition `X : Fin 2 → Finset (Fin n)` with `Finset.univ.biUnion X = Finset.univ` and any
cross-disjoint family `(A i, B i)` indexed by `Fin m`,
`∑ i : Fin m, ((∏ k : Fin 2, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  1 + ((n / 2 : ℕ) : ℝ)`. -/
theorem sum_inv_prod_choose_add_le_one_add_div_two_fin_two
    {m n : ℕ} {X : Fin 2 → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsCrossDisjointPairs A B) :
    ∑ i : Fin m, ((∏ k : Fin 2, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      1 + ((n / 2 : ℕ) : ℝ) := by
  have hdisj₀₁ : Disjoint (X 0) (X 1) := hdisj (by decide)
  have hunion₀₁ : X 0 ∪ X 1 = Finset.univ := by
    ext x
    have hx : x ∈ Finset.univ.biUnion X := hunion.symm ▸ Finset.mem_univ x
    simpa [Fin.exists_fin_two] using hx
  simpa only [Fin.prod_univ_two, Nat.cast_mul] using
    sum_inv_mul_choose_add_le_one_add_div_two_fin hdisj₀₁ hunion₀₁ h

end TwoPartitionSymmetric

section TwoPartitionTightness

private lemma card_inter_add_card_compl_inter {α : Type*} [Fintype α] [DecidableEq α]
    (F S : Finset α) : #(F ∩ S) + #(Fᶜ ∩ S) = #S := by
  have hdisj : Disjoint (F ∩ S) (Fᶜ ∩ S) :=
    disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.union_inter_distrib_right,
    Finset.union_compl, Finset.univ_inter]

private lemma card_filter_powersetCard_inter_eq
    {α : Type*} [Fintype α] [DecidableEq α] {X₁ X₂ : Finset α}
    (hdisj : Disjoint X₁ X₂) (hunion : X₁ ∪ X₂ = Finset.univ) {k j : ℕ} (hj : j ≤ k) :
    #({F ∈ (Finset.univ : Finset α).powersetCard k | #(F ∩ X₁) = j}) =
      (#X₁).choose j * (#X₂).choose (k - j) := by
  let P := X₁.powersetCard j ×ˢ X₂.powersetCard (k - j)
  have hcardP : #P = (#X₁).choose j * (#X₂).choose (k - j) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  rw [← hcardP]
  symm
  refine Finset.card_bij (fun u _ ↦ u.1 ∪ u.2) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_product.1 hu with ⟨hu₁, hu₂⟩
    rcases Finset.mem_powersetCard.1 hu₁ with ⟨hsub₁, hcard₁⟩
    rcases Finset.mem_powersetCard.1 hu₂ with ⟨hsub₂, hcard₂⟩
    have hdisj_u : Disjoint u.1 u.2 := hdisj.mono hsub₁ hsub₂
    have hinter₁ : (u.1 ∪ u.2) ∩ X₁ = u.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hsub₁,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisj.symm.mono_left hsub₂), Finset.union_empty]
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj_u, hcard₁, hcard₂]
      omega
    · rw [hinter₁, hcard₁]
  · intro u hu v hv heq
    rcases Finset.mem_product.1 hu with ⟨hu₁, hu₂⟩
    rcases Finset.mem_product.1 hv with ⟨hv₁, hv₂⟩
    have hsub_u₁ := (Finset.mem_powersetCard.1 hu₁).1
    have hsub_u₂ := (Finset.mem_powersetCard.1 hu₂).1
    have hsub_v₁ := (Finset.mem_powersetCard.1 hv₁).1
    have hsub_v₂ := (Finset.mem_powersetCard.1 hv₂).1
    have heq₁ : u.1 = v.1 := by
      have h := congrArg (· ∩ X₁) heq
      simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hsub_u₁,
        Finset.inter_eq_left.2 hsub_v₁,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisj.symm.mono_left hsub_u₂),
        Finset.disjoint_iff_inter_eq_empty.1 (hdisj.symm.mono_left hsub_v₂),
        Finset.union_empty] using h
    have heq₂ : u.2 = v.2 := by
      have h := congrArg (· ∩ X₂) heq
      simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hsub_u₂,
        Finset.inter_eq_left.2 hsub_v₂,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisj.mono_left hsub_u₁),
        Finset.disjoint_iff_inter_eq_empty.1 (hdisj.mono_left hsub_v₁),
        Finset.empty_union] using h
    exact Prod.ext heq₁ heq₂
  · intro F hF
    rcases Finset.mem_filter.1 hF with ⟨hFS, hF₁⟩
    have hcardF : #F = k := (Finset.mem_powersetCard.1 hFS).2
    have hunionF : (F ∩ X₁) ∪ (F ∩ X₂) = F := by
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
    have hdisjF : Disjoint (F ∩ X₁) (F ∩ X₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hF₂ : #(F ∩ X₂) = k - j := by
      have hsum : #(F ∩ X₁) + #(F ∩ X₂) = k := by
        rw [← Finset.card_union_of_disjoint hdisjF, hunionF, hcardF]
      omega
    refine ⟨(F ∩ X₁, F ∩ X₂), Finset.mem_product.2 ⟨?_, ?_⟩, hunionF⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hF₁⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hF₂⟩

/-- **Tightness of the Two-Partition Symmetric Bollobás Inequality**: for every `n : ℕ`, taking an
initial block `X₁ ⊆ Fin n` of size `n / 2`, its complement `X₂ = X₁ᶜ`, and the complementary pairs
`(F, Fᶜ)` of all `(n / 2)`-element subsets `F ⊆ Fin n` yields a cross-disjoint family attaining
exact equality `1 + ((n / 2 : ℕ) : ℝ)`. -/
theorem exists_isCrossDisjointPairs_eq_one_add_div_two (n : ℕ) :
    ∃ (X₁ X₂ : Finset (Fin n)) (A B : Fin (n.choose (n / 2)) → Finset (Fin n)),
      Disjoint X₁ X₂ ∧
      X₁ ∪ X₂ = Finset.univ ∧
      #X₁ = n / 2 ∧
      IsCrossDisjointPairs A B ∧
      ∑ i : Fin (n.choose (n / 2)),
          ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
            (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) =
        1 + ((n / 2 : ℕ) : ℝ) := by
  let k : ℕ := n / 2
  let X₁ : Finset (Fin n) := {x : Fin n | x.1 < k}
  let X₂ : Finset (Fin n) := X₁ᶜ
  have hdisj : Disjoint X₁ X₂ := disjoint_compl_right
  have hunion : X₁ ∪ X₂ = Finset.univ := Finset.union_compl X₁
  have hcardX₁ : #X₁ = k := by
    have hcard_univ : #(Finset.univ : Finset (Fin k)) = k := by simp
    rw [← hcard_univ]
    symm
    refine Finset.card_bij (fun (a : Fin k) _ ↦ (⟨a.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩
    · intro a₁ _ a₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro x hx
      have hlt : x.1 < k := (Finset.mem_filter.1 hx).2
      exact ⟨⟨x.1, hlt⟩, Finset.mem_univ _, rfl⟩
  have hcardX₂ : #X₂ = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hcardX₁]
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hcardS : #S = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let e : ↥S ≃ Fin (n.choose k) := S.equivFinOfCardEq hcardS
  let A : Fin (n.choose k) → Finset (Fin n) := fun i ↦ (e.symm i).1
  let B : Fin (n.choose k) → Finset (Fin n) := fun i ↦ (A i)ᶜ
  have hcross : IsCrossDisjointPairs A B := by
    have hbase := isCrossDisjointPairs_powersetCard_sdiff (Finset.univ : Finset (Fin n)) k
    have hcompl : (fun x : ↥S ↦ (Finset.univ : Finset (Fin n)) \ x.1) = fun x : ↥S ↦ x.1ᶜ := by
      funext x
      ext y
      simp
    rw [hcompl] at hbase
    exact hbase.comp_injective e.symm.injective
  refine ⟨X₁, X₂, A, B, hdisj, hunion, hcardX₁, hcross, ?_⟩
  have hsum_reindex :
      ∑ i : Fin (n.choose k),
          ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
            (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) =
        ∑ F ∈ S, (((k.choose #(F ∩ X₁) * (n - k).choose #(F ∩ X₂) : ℝ)⁻¹)) := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, A, B]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [card_inter_add_card_compl_inter F.1 X₁, card_inter_add_card_compl_inter F.1 X₂,
      hcardX₁, hcardX₂]
  rw [hsum_reindex]
  have hmaps : ∀ F ∈ S, #(F ∩ X₁) ∈ Finset.range (k + 1) := by
    intro F hF
    have hle : #(F ∩ X₁) ≤ #F := Finset.card_le_card Finset.inter_subset_left
    rw [(Finset.mem_powersetCard.1 hF).2] at hle
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ j ∈ Finset.range (k + 1),
      ∑ F ∈ {F ∈ S | #(F ∩ X₁) = j},
          (((k.choose #(F ∩ X₁) * (n - k).choose #(F ∩ X₂) : ℝ)⁻¹)) = 1 := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hterm_eq : ∀ F ∈ {F ∈ S | #(F ∩ X₁) = j},
        (((k.choose #(F ∩ X₁) * (n - k).choose #(F ∩ X₂) : ℝ)⁻¹)) =
          (((k.choose j * (n - k).choose (k - j) : ℝ)⁻¹)) := by
      intro F hF
      rcases Finset.mem_filter.1 hF with ⟨hFS, hF₁⟩
      have hcardF : #F = k := (Finset.mem_powersetCard.1 hFS).2
      have hsum : #(F ∩ X₁) + #(F ∩ X₂) = k := by
        have hdisjF : Disjoint (F ∩ X₁) (F ∩ X₂) :=
          hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hdisjF, ← Finset.inter_union_distrib_left, hunion,
          Finset.inter_univ, hcardF]
      have hF₂ : #(F ∩ X₂) = k - j := by omega
      rw [hF₁, hF₂]
    have hcard_fib :
        #({F ∈ S | #(F ∩ X₁) = j}) = k.choose j * (n - k).choose (k - j) := by
      simpa only [S, hcardX₁, hcardX₂] using
        card_filter_powersetCard_inter_eq hdisj hunion hj_le
    have hpos : (0 : ℝ) < (k.choose j * (n - k).choose (k - j) : ℝ) := by
      have hk_le : k - j ≤ n - k := by omega
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hj_le) (Nat.choose_pos hk_le)
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, hcard_fib, Nat.cast_mul,
      mul_inv_cancel₀ hpos.ne']
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_range, nsmul_one, Nat.cast_add,
    Nat.cast_one, add_comm]

end TwoPartitionTightness

section MultiPartitionSymmetric

private lemma pow_sum_inv_prod_choose_add_le_pow_prod_one_add_card
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hr : 1 ≤ r) (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsCrossDisjointPairs A B) :
    (∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹)) ^ r ≤
      (∏ k : Fin r, (1 + (#(X k) : ℝ))) ^ (r - 1) := by
  let S : ℝ :=
    ∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹)
  let P : ℝ := ∏ k : Fin r, (1 + (#(X k) : ℝ))
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦
      inv_nonneg.2 (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ by positivity
  have hmul : ∀ l : Fin r, S * (1 + (#(X l) : ℝ)) ≤ P := by
    intro l
    have hl_pos : (0 : ℝ) < 1 + (#(X l) : ℝ) := by positivity
    exact (le_div_iff₀ hl_pos).1 (sum_inv_prod_choose_add_le_div_one_add_card_fin hunion h l)
  have hprod : (∏ l : Fin r, (S * (1 + (#(X l) : ℝ)))) ≤ ∏ _l : Fin r, P :=
    Finset.prod_le_prod₀ (fun l _ ↦ mul_nonneg hS_nonneg (by positivity)) fun l _ ↦ hmul l
  have hlhs : (∏ l : Fin r, (S * (1 + (#(X l) : ℝ)))) = S ^ r * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrhs : (∏ _l : Fin r, P) = P ^ (r - 1) * P := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hr]
    rw [pow_succ]
  rw [hlhs, hrhs] at hprod
  exact le_of_mul_le_mul_right hprod hP_pos

/-- For any `r ≥ 1`, any family of blocks `X : Fin r → Finset (Fin n)` covering `Fin n`
(`Finset.univ.biUnion X = Finset.univ`), and any cross-disjoint family `(A i, B i)` indexed by
`Fin m`,
`∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  (∏ k : Fin r, (1 + (#(X k) : ℝ))) ^ (((r - 1 : ℕ) : ℝ) / r)`. -/
theorem sum_inv_prod_choose_add_le_rpow_prod_one_add_card_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hr : 1 ≤ r) (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsCrossDisjointPairs A B) :
    ∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      (∏ k : Fin r, (1 + (#(X k) : ℝ))) ^ (((r - 1 : ℕ) : ℝ) / r) := by
  let P : ℝ := ∏ k : Fin r, (1 + (#(X k) : ℝ))
  have hr_ne : r ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hpow := pow_sum_inv_prod_choose_add_le_pow_prod_one_add_card hr hunion h
  have hrpow : (P ^ (((r - 1 : ℕ) : ℝ) / r)) ^ r = P ^ (r - 1) := by
    rw [← Real.rpow_natCast (P ^ _) r, ← Real.rpow_mul hP_nonneg,
      div_mul_cancel₀ _ hr_pos.ne', Real.rpow_natCast]
  rw [← hrpow] at hpow
  exact le_of_pow_le_pow_left₀ hr_ne (Real.rpow_nonneg hP_nonneg _) hpow

/-- **`r`-Partition Symmetric Bollobás Inequality**: for any partition of `Fin n` into `r ≥ 1`
pairwise-disjoint blocks `X : Fin r → Finset (Fin n)` with `Finset.univ.biUnion X = Finset.univ`
and any cross-disjoint family `(A i, B i)` indexed by `Fin m`,
`∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  (1 + (n : ℝ) / r) ^ (r - 1)`. -/
theorem sum_inv_prod_choose_add_le_one_add_div_pow_sub_one_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hr : 1 ≤ r) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsCrossDisjointPairs A B) :
    ∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      (1 + (n : ℝ) / r) ^ (r - 1) := by
  have hr_ne : r ≠ 0 := by omega
  have hpow_base := pow_sum_inv_prod_choose_add_le_pow_prod_one_add_card hr hunion h
  have hamgm := prod_one_add_card_le_one_add_div_pow hr hdisj hunion
  have hP_nonneg : (0 : ℝ) ≤ ∏ k : Fin r, (1 + (#(X k) : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hchain :
      (∑ i : Fin m,
          ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹)) ^ r ≤
        ((1 + (n : ℝ) / r) ^ (r - 1)) ^ r := by
    calc
      (∑ i : Fin m,
          ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹)) ^ r
          ≤ (∏ k : Fin r, (1 + (#(X k) : ℝ))) ^ (r - 1) := hpow_base
      _ ≤ ((1 + (n : ℝ) / r) ^ r) ^ (r - 1) := pow_le_pow_left₀ hP_nonneg hamgm (r - 1)
      _ = ((1 + (n : ℝ) / r) ^ (r - 1)) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
  exact le_of_pow_le_pow_left₀ hr_ne (by positivity) hchain

/-- Specialization of the `r`-partition symmetric Bollobás inequality to `r = 2`: if `Fin n` is the
disjoint union of `X₁` and `X₂`, then for any cross-disjoint family `(A i, B i)` indexed by `Fin m`,
`∑ i : Fin m, ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
  (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) ≤ 1 + (n : ℝ) / 2`. -/
theorem sum_inv_mul_choose_add_le_one_add_half_fin
    {m n : ℕ} {X₁ X₂ : Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hdisj : Disjoint X₁ X₂) (hunion : X₁ ∪ X₂ = Finset.univ)
    (h : IsCrossDisjointPairs A B) :
    ∑ i : Fin m,
        ((((#(A i ∩ X₁) + #(B i ∩ X₁)).choose #(A i ∩ X₁) *
          (#(A i ∩ X₂) + #(B i ∩ X₂)).choose #(A i ∩ X₂) : ℝ)⁻¹)) ≤
      1 + (n : ℝ) / 2 := by
  let X : Fin 2 → Finset (Fin n) := ![X₁, X₂]
  have hbi : Finset.univ.biUnion X = Finset.univ := (biUnion_fin_two_eq X₁ X₂).trans hunion
  have hbound := sum_inv_prod_choose_add_le_one_add_div_pow_sub_one_fin
    (by omega : 1 ≤ 2) (pairwise_disjoint_fin_two hdisj) hbi h
  simpa [X, Fin.prod_univ_two] using hbound

end MultiPartitionSymmetric

section PartiteLYM

/-- For any indexed family `F : ι → Finset X` of subsets of a finite type `X`, the complementary
pair family `(F i, (F i)ᶜ)` is cross-disjoint if and only if `¬ F i ⊆ F j` for all `i ≠ j`. -/
theorem isCrossDisjointPairs_compl_iff {X ι : Type*} [Fintype X] [DecidableEq X]
    {F : ι → Finset X} :
    IsCrossDisjointPairs F (fun i ↦ (F i)ᶜ) ↔ Pairwise fun i j ↦ ¬ F i ⊆ F j := by
  rw [isCrossDisjointPairs_iff]
  refine ⟨fun h i j hij hsub ↦ h.2 hij ?_, fun h ↦ ⟨fun _ ↦ disjoint_compl_right, ?_⟩⟩
  · exact Finset.disjoint_left.2 fun x hxA hxBc ↦ Finset.mem_compl.1 hxBc (hsub hxA)
  · intro i j hij hdisj
    refine h hij fun x hxA ↦ ?_
    by_contra hxB
    exact Finset.disjoint_left.1 hdisj hxA (Finset.mem_compl.2 hxB)

/-- An indexed family `F : ι → Finset α` satisfies `Pairwise (fun i j ↦ ¬ F i ⊆ F j)` if and only
if `F` is injective and its range `Set.range F` is an antichain under `⊆`. -/
theorem pairwise_not_subset_iff_injective_and_isAntichain {α ι : Type*} {F : ι → Finset α} :
    (Pairwise fun i j ↦ ¬ F i ⊆ F j) ↔
      Function.Injective F ∧ IsAntichain (· ⊆ ·) (Set.range F) := by
  constructor
  · intro h
    refine ⟨fun i j heq ↦ ?_, ?_⟩
    · by_contra hij
      exact h hij (heq ▸ Finset.Subset.rfl)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hsub
      exact h (fun hij ↦ hne (congrArg F hij)) hsub
  · rintro ⟨hinj, hanti⟩ i j hij hsub
    exact hanti ⟨i, rfl⟩ ⟨j, rfl⟩ (hinj.ne hij) hsub

private lemma pairwise_not_subset_of_isAntichain_equiv {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α))) :
    Pairwise fun i j : Fin #ℱ ↦ ¬ (ℱ.equivFin.symm i).1 ⊆ (ℱ.equivFin.symm j).1 := by
  intro i j hij hsub
  have hne : (ℱ.equivFin.symm i).1 ≠ (ℱ.equivFin.symm j).1 :=
    Subtype.coe_ne_coe.2 (ℱ.equivFin.symm.injective.ne hij)
  exact hℱ (ℱ.equivFin.symm i).2 (ℱ.equivFin.symm j).2 hne hsub

/-- **Lubell–Yamamoto–Meshalkin (LYM) Inequality (`Finset` form on `Fin n`)**: for any antichain
`ℱ` of subsets of `Fin n`, `∑ F ∈ ℱ, ((n.choose #F : ℝ)⁻¹) ≤ 1`. -/
theorem sum_inv_choose_le_one_of_isAntichain_fin
    {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ∑ F ∈ ℱ, ((n.choose #F : ℝ)⁻¹) ≤ 1 := by
  simpa only [Fintype.card_fin] using sum_inv_choose_le_one_of_isAntichain (𝕜 := ℝ) hℱ

/-- **Lubell–Yamamoto–Meshalkin (LYM) Inequality (`Fin m`-indexed form on `Fin n`)**: for any
family `F : Fin m → Finset (Fin n)` satisfying `¬ F i ⊆ F j` for all `i ≠ j`,
`∑ i : Fin m, ((n.choose #(F i) : ℝ)⁻¹) ≤ 1`. -/
theorem sum_inv_choose_le_one_of_pairwise_not_subset_fin
    {m n : ℕ} {F : Fin m → Finset (Fin n)}
    (hF : Pairwise fun i j ↦ ¬ F i ⊆ F j) :
    ∑ i : Fin m, ((n.choose #(F i) : ℝ)⁻¹) ≤ 1 := by
  have hbol := sum_inv_choose_add_le_one_fin (isCrossDisjointPairs_compl_iff.2 hF)
  refine le_trans (le_of_eq ?_) hbol
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : #(F i) + #((F i)ᶜ) = n := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_of_le]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (F i)
  rw [hcard]

/-- **Two-Partition LYM Inequality (`Fin m`-indexed form)**: if `Fin n` is the disjoint union of
`X₁` and `X₂`, then for any family `F : Fin m → Finset (Fin n)` with `¬ F i ⊆ F j` for all `i ≠ j`,
`∑ i : Fin m, ((((#X₁).choose #(F i ∩ X₁) * (#X₂).choose #(F i ∩ X₂) : ℝ)⁻¹)) ≤
  1 + ((n / 2 : ℕ) : ℝ)`. -/
theorem sum_inv_mul_choose_le_one_add_div_two_of_pairwise_not_subset_fin
    {m n : ℕ} {X₁ X₂ : Finset (Fin n)} {F : Fin m → Finset (Fin n)}
    (hdisj : Disjoint X₁ X₂) (hunion : X₁ ∪ X₂ = Finset.univ)
    (hF : Pairwise fun i j ↦ ¬ F i ⊆ F j) :
    ∑ i : Fin m, ((((#X₁).choose #(F i ∩ X₁) * (#X₂).choose #(F i ∩ X₂) : ℝ)⁻¹)) ≤
      1 + ((n / 2 : ℕ) : ℝ) := by
  have hbound := sum_inv_mul_choose_add_le_one_add_div_two_fin
    hdisj hunion (isCrossDisjointPairs_compl_iff.2 hF)
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_inter_add_card_compl_inter (F i) X₁, card_inter_add_card_compl_inter (F i) X₂]

/-- **Two-Partition LYM Inequality (`Finset` form)**: if `Fin n` is the disjoint union of `X₁` and
`X₂`, then for any antichain `ℱ` of subsets of `Fin n`,
`∑ F ∈ ℱ, ((((#X₁).choose #(F ∩ X₁) * (#X₂).choose #(F ∩ X₂) : ℝ)⁻¹)) ≤ 1 + ((n / 2 : ℕ) : ℝ)`. -/
theorem sum_inv_mul_choose_le_one_add_div_two_of_isAntichain_fin
    {n : ℕ} {X₁ X₂ : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hdisj : Disjoint X₁ X₂) (hunion : X₁ ∪ X₂ = Finset.univ)
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ∑ F ∈ ℱ, ((((#X₁).choose #(F ∩ X₁) * (#X₂).choose #(F ∩ X₂) : ℝ)⁻¹)) ≤
      1 + ((n / 2 : ℕ) : ℝ) := by
  have hbound := sum_inv_mul_choose_le_one_add_div_two_of_pairwise_not_subset_fin
    hdisj hunion (pairwise_not_subset_of_isAntichain_equiv hℱ)
  rw [← ℱ.equivFin.sum_comp] at hbound
  rw [← Finset.sum_coe_sort ℱ]
  simpa only [Equiv.symm_apply_apply] using hbound

/-- **`r`-Partition LYM Inequality (`Fin m`-indexed form)**: if `Fin n` is partitioned into `r ≥ 1`
pairwise-disjoint blocks `X : Fin r → Finset (Fin n)` with `Finset.univ.biUnion X = Finset.univ`,
then for any family `F : Fin m → Finset (Fin n)` with `¬ F i ⊆ F j` for all `i ≠ j`,
`∑ i : Fin m, ((∏ k : Fin r, (#(X k)).choose #(F i ∩ X k) : ℝ)⁻¹) ≤ (1 + (n : ℝ) / r) ^ (r - 1)`. -/
theorem sum_inv_prod_choose_le_pow_sub_one_of_pairwise_not_subset_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {F : Fin m → Finset (Fin n)}
    (hr : 1 ≤ r) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (hF : Pairwise fun i j ↦ ¬ F i ⊆ F j) :
    ∑ i : Fin m, ((∏ k : Fin r, (#(X k)).choose #(F i ∩ X k) : ℝ)⁻¹) ≤
      (1 + (n : ℝ) / r) ^ (r - 1) := by
  have hbound := sum_inv_prod_choose_add_le_one_add_div_pow_sub_one_fin
    hr hdisj hunion (isCrossDisjointPairs_compl_iff.2 hF)
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod :
      (∏ k : Fin r, ((#(X k)).choose #(F i ∩ X k) : ℝ)) =
        ∏ k : Fin r, ((#(F i ∩ X k) + #((F i)ᶜ ∩ X k)).choose #(F i ∩ X k) : ℝ) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [card_inter_add_card_compl_inter (F i) (X k)]
  rw [hprod]

/-- **`r`-Partition LYM Inequality (`Finset` form)**: if `Fin n` is partitioned into `r ≥ 1`
pairwise-disjoint blocks `X : Fin r → Finset (Fin n)` with `Finset.univ.biUnion X = Finset.univ`,
then for any antichain `ℱ` of subsets of `Fin n`,
`∑ F ∈ ℱ, ((∏ k : Fin r, (#(X k)).choose #(F ∩ X k) : ℝ)⁻¹) ≤ (1 + (n : ℝ) / r) ^ (r - 1)`. -/
theorem sum_inv_prod_choose_le_one_add_div_pow_sub_one_of_isAntichain_fin
    {n r : ℕ} {X : Fin r → Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hr : 1 ≤ r) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ∑ F ∈ ℱ, ((∏ k : Fin r, (#(X k)).choose #(F ∩ X k) : ℝ)⁻¹) ≤
      (1 + (n : ℝ) / r) ^ (r - 1) := by
  have hbound := sum_inv_prod_choose_le_pow_sub_one_of_pairwise_not_subset_fin
    hr hdisj hunion (pairwise_not_subset_of_isAntichain_equiv hℱ)
  rw [← ℱ.equivFin.sum_comp] at hbound
  rw [← Finset.sum_coe_sort ℱ]
  simpa only [Equiv.symm_apply_apply] using hbound

/-- Non-degenerate `r = 3, n = 6` intended-domain witness: three nonempty pairwise-disjoint blocks
`X : Fin 3 → Finset (Fin 6)` partitioning `Fin 6` together with a 3-element antichain `ℱ` and its
indexed complementary pair family `(F i, (F i)ᶜ)` jointly satisfying all hypotheses of the partite
symmetric Bollobás and partite LYM inequalities. -/
theorem exists_partite_isCrossDisjointPairs_and_antichain_fin_six :
    Nontrivial (Fin 6) ∧
      ∃ (X : Fin 3 → Finset (Fin 6)) (F : Fin 3 → Finset (Fin 6))
        (ℱ : Finset (Finset (Fin 6))),
        (∀ k, (X k).Nonempty) ∧
        (Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂)) ∧
        Finset.univ.biUnion X = Finset.univ ∧
        IsCrossDisjointPairs F (fun i ↦ (F i)ᶜ) ∧
        1 < #ℱ ∧
        IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin 6))) ∧
        ∑ G ∈ ℱ, ((∏ k : Fin 3, (#(X k)).choose #(G ∩ X k) : ℝ)⁻¹) ≤
          (1 + (6 : ℝ) / (3 : ℕ)) ^ (3 - 1) := by
  let X : Fin 3 → Finset (Fin 6) := ![{0, 1}, {2, 3}, {4, 5}]
  let F : Fin 3 → Finset (Fin 6) := ![{0, 2}, {2, 4}, {0, 4}]
  let ℱ : Finset (Finset (Fin 6)) := Finset.univ.image F
  have hne : ∀ k, (X k).Nonempty := by
    intro k
    fin_cases k <;> simp [X]
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂) := by
    intro k₁ k₂ hk
    revert k₁ k₂ hk
    decide
  have hunion : Finset.univ.biUnion X = Finset.univ := by decide
  have hpair : Pairwise fun i j ↦ ¬ F i ⊆ F j := by
    intro i j hij
    revert i j hij
    decide
  have hcross : IsCrossDisjointPairs F (fun i ↦ (F i)ᶜ) :=
    isCrossDisjointPairs_compl_iff.2 hpair
  have hcardℱ : 1 < #ℱ := by decide
  have hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin 6))) := by
    have hrange : (ℱ : Set (Finset (Fin 6))) = Set.range F := by
      simp [ℱ]
    rw [hrange]
    exact (pairwise_not_subset_iff_injective_and_isAntichain.1 hpair).2
  refine ⟨inferInstance, X, F, ℱ, hne, hdisj, hunion, hcross, hcardℱ, hanti, ?_⟩
  exact sum_inv_prod_choose_le_one_add_div_pow_sub_one_of_isAntichain_fin
    (by omega : 1 ≤ 3) hdisj hunion hanti

end PartiteLYM

end Finset
