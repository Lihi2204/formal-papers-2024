module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "Towards
   odd-sunflowers: Temperate families and lightnings", arXiv:2406.18437,
   https://arxiv.org/abs/2406.18437, DOI: https://doi.org/10.1016/j.jcta.2025.106133. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.PrefixChain
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2406_18437.Temperate

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Bounds for $t$-Temperate Set Families

This module formalizes the Lubell-weight expectation identity, binomial
ratio and window-unimodality lemmas, conditional downward Lubell inequality, and the sharp
middle-layer maximum size of a `t`-temperate family from Section 2
of Jan Petr and Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings*
(`arXiv:2406.18437`, `main.tex`, lines 106–113 and 190–239):

1. **Lubell weight expectation along random maximal chains**: double
   counting over `Numbering α` gives the exact slice-prefix counting identity
   `card_filter_nonempty_slice_prefixSubfamily_mul` and the three-step rational expectation chain
   `lubellWeight_expectation_fin_eq` on `Fin n`.
2. **Binomial window unimodality**: unimodality of `∑ j ∈ Icc (a - t) a, n.choose j`
   (`sum_Icc_choose_le_sum_choose_middleLayerIndices`), and exact parity characterizations of
   attaining windows (`sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_even`,
   `sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_odd`).
3. **Conditional Lubell bound & extremal maximum**: conditioning
   total Lubell weight on the chain-maximal element `chainMax? ℱ f` proves the local downward
   inequality (`sum_filter_choose_div_choose_le`, `sum_filter_choose_div_choose_eq_iff_of_lt`),
   the middle-layer upper bound (`card_le_sum_choose_middleLayerIndices_of_isTemperate`,
   `card_le_sum_choose_of_isTemperate`), chain-maximal equality extraction
   (`eq_of_isChainMaximal_of_isTemperate_card_eq`), and exact evaluations `temperateMax_eq`,
   `temperateMax_eq_sum_choose`, `max_card_isTemperate_fin`, and `temperateMax_eq_two_pow_of_le`.

## Main declarations

- `card_filter_nonempty_slice_prefixSubfamily_mul`, `lubellWeight_expectation_fin_eq`,
  `card_powerset_filter_card_sub_le`.
- `middleLayers_univ_eq_biUnion`, `sum_Icc_choose_le_sum_choose_middleLayerIndices`,
  `sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_even`,
  `sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_odd`.
- `sum_filter_chainMax?_prefixSubfamily_lubellWeight`, `sum_filter_choose_div_choose_le`,
  `sum_filter_choose_div_choose_eq_iff_of_lt`,
  `card_le_sum_choose_middleLayerIndices_of_isTemperate`, `card_le_sum_choose_of_isTemperate`,
  `eq_of_isChainMaximal_of_isTemperate_card_eq`, `temperateMax_eq`, `temperateMax_eq_sum_choose`,
  `max_card_isTemperate_fin`, `temperateMax_eq_two_pow_of_le`.

## Source correspondence

From `main.tex` (`arXiv:2406.18437`):

- Section 2 (`lines 192–203`, ):
  `card_filter_nonempty_slice_prefixSubfamily_mul`, `lubellWeight_expectation_fin_eq`.
- Section 2 (`lines 207–237`, ):
  `sum_filter_chainMax?_prefixSubfamily_lubellWeight`, `sum_filter_choose_div_choose_le`,
  `card_le_sum_choose_middleLayerIndices_of_isTemperate`, `card_le_sum_choose_of_isTemperate`,
  `eq_of_isChainMaximal_of_isTemperate_card_eq`, `temperateMax_eq`, `temperateMax_eq_sum_choose`,
  `max_card_isTemperate_fin`, `temperateMax_eq_two_pow_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_18437

open Finset Nat PaperLib.Finset

/-! ### 1. Lubell weight expectation (`ob:weight`) and subset-layer counts -/

section LubellWeightExpectation

/-- Exact count of subsets of `A` lying at most `l` layers below `A`: whenever `l ≤ #A`,
`#{B ⊆ A | #A - l ≤ #B} = ∑ j ∈ range (l + 1), (#A).choose j`. -/
theorem card_powerset_filter_card_sub_le {α : Type*} {A : Finset α} {l : ℕ} (hl : l ≤ #A) :
    (A.powerset.filter fun B ↦ #A - l ≤ #B).card = ∑ j ∈ range (l + 1), (#A).choose j := by
  classical
  have hpart : (A.powerset.filter fun B ↦ #A - l ≤ #B) =
      (range (l + 1)).biUnion fun j ↦ A.powersetCard (#A - j) := by
    ext B
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hBA, hcard⟩
      have hB_le : #B ≤ #A := card_le_card hBA
      exact ⟨#A - #B, by omega, hBA, by omega⟩
    · rintro ⟨j, hj, hBA, hcard⟩
      exact ⟨hBA, by omega⟩
  rw [hpart, card_biUnion]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [card_powersetCard, Nat.choose_symm ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hl)]
  · intro j₁ hj₁ j₂ hj₂ hne
    have h1 : j₁ ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hj₁)
    have h2 : j₂ ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hj₂)
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    rw [mem_powersetCard] at hB₁ hB₂
    omega

/-- Exact slice-prefix numbering count: for any family `ℱ` on a finite type `α` and `i ≤ |α|`,
the number of bijective numberings `f : Numbering α` whose prefix chain meets `ℱ # i` multiplied by
`|α|.choose i` equals `#(ℱ # i) * |α|!`. -/
theorem card_filter_nonempty_slice_prefixSubfamily_mul
    {α : Type*} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α))
    {i : ℕ} (hi : i ≤ Fintype.card α) :
    ((univ : Finset (Numbering α)).filter fun f ↦
        ((prefixSubfamily f ℱ) # i).Nonempty).card * (Fintype.card α).choose i =
      #(ℱ # i) * (Fintype.card α)! := by
  have hfilt :
      (univ : Finset (Numbering α)).filter (fun f ↦ ((prefixSubfamily f ℱ) # i).Nonempty) =
        (ℱ # i).biUnion Numbering.prefixed := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_slice, Numbering.mem_prefixed,
      Finset.Nonempty, mem_prefixSubfamily]
    exact ⟨fun ⟨A, ⟨hAℱ, hfA⟩, hAi⟩ ↦ ⟨A, ⟨hAℱ, hAi⟩, hfA⟩,
      fun ⟨A, ⟨hAℱ, hAi⟩, hfA⟩ ↦ ⟨A, ⟨hAℱ, hfA⟩, hAi⟩⟩
  have hdisj : (ℱ # i : Set (Finset α)).PairwiseDisjoint Numbering.prefixed := by
    intro A₁ hA₁ A₂ hA₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    rw [Numbering.mem_prefixed] at hf₁ hf₂
    rw [mem_coe, mem_slice] at hA₁ hA₂
    exact hne ((PaperLib.Numbering.IsPrefix.eq_iff_card_eq hf₁ hf₂).mpr (hA₁.2.trans hA₂.2.symm))
  have hcard :
      ((univ : Finset (Numbering α)).filter fun f ↦
          ((prefixSubfamily f ℱ) # i).Nonempty).card =
        #(ℱ # i) * (i ! * (Fintype.card α - i)!) := by
    rw [hfilt, card_biUnion hdisj]
    have hterm : ∀ A ∈ ℱ # i, #(Numbering.prefixed A) = i ! * (Fintype.card α - i)! :=
      fun A hA ↦ by rw [Numbering.card_prefixed, (mem_slice.mp hA).2]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  calc ((univ : Finset (Numbering α)).filter fun f ↦
          ((prefixSubfamily f ℱ) # i).Nonempty).card * (Fintype.card α).choose i
      = #(ℱ # i) * (i ! * (Fintype.card α - i)!) * (Fintype.card α).choose i := by rw [hcard]
    _ = #(ℱ # i) * ((Fintype.card α).choose i * i ! * (Fintype.card α - i)!) := by ring
    _ = #(ℱ # i) * (Fintype.card α)! := by rw [Nat.choose_mul_factorial_mul_factorial hi]

/-- **Lubell Weight Expectation Identity (`ob:weight`)**: for any family `ℱ` of subsets of `Fin n`,
averaging `lubellWeightSum (prefixSubfamily f ℱ)` over a uniformly random numbering
`f : Numbering (Fin n)` gives the full equality chain through layer-hitting probabilities and
slice cardinalities to `#ℱ`. -/
theorem lubellWeight_expectation_fin_eq {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (∑ f : Numbering (Fin n), (lubellWeightSum (prefixSubfamily f ℱ) : ℚ)) / (n ! : ℚ) =
        ∑ i ∈ range (n + 1), (n.choose i : ℚ) *
          ((((univ : Finset (Numbering (Fin n))).filter
            fun f ↦ ((prefixSubfamily f ℱ) # i).Nonempty).card : ℚ) / (n ! : ℚ)) ∧
      (∑ i ∈ range (n + 1), (n.choose i : ℚ) *
          ((((univ : Finset (Numbering (Fin n))).filter
            fun f ↦ ((prefixSubfamily f ℱ) # i).Nonempty).card : ℚ) / (n ! : ℚ))) =
        ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ((#(ℱ # i) : ℚ) / (n.choose i : ℚ)) ∧
      (∑ i ∈ range (n + 1), (n.choose i : ℚ) * ((#(ℱ # i) : ℚ) / (n.choose i : ℚ))) =
        (#ℱ : ℚ) := by
  have hfac_ne : ((n ! : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hE :
      (∑ f : Numbering (Fin n), (lubellWeightSum (prefixSubfamily f ℱ) : ℚ)) / (n ! : ℚ) =
        (#ℱ : ℚ) := by
    simpa [Fintype.card_fin] using sum_numbering_lubellWeightSum_div_factorial ℱ
  have h12 :
      (∑ i ∈ range (n + 1), (n.choose i : ℚ) *
          ((((univ : Finset (Numbering (Fin n))).filter
            fun f ↦ ((prefixSubfamily f ℱ) # i).Nonempty).card : ℚ) / (n ! : ℚ))) =
        ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ((#(ℱ # i) : ℚ) / (n.choose i : ℚ)) := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hch_ne : ((n.choose i : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
    have hmul := card_filter_nonempty_slice_prefixSubfamily_mul ℱ
      (by simpa [Fintype.card_fin] using hi_le)
    simp only [Fintype.card_fin] at hmul
    have hdiv :
        ((((univ : Finset (Numbering (Fin n))).filter
            fun f ↦ ((prefixSubfamily f ℱ) # i).Nonempty).card : ℚ) / (n ! : ℚ)) =
          (#(ℱ # i) : ℚ) / (n.choose i : ℚ) := by
      rw [div_eq_div_iff hfac_ne hch_ne]
      exact_mod_cast hmul
    rw [hdiv]
  have h23 :
      (∑ i ∈ range (n + 1), (n.choose i : ℚ) * ((#(ℱ # i) : ℚ) / (n.choose i : ℚ))) =
        (#ℱ : ℚ) := by
    have hterm :
        ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ((#(ℱ # i) : ℚ) / (n.choose i : ℚ)) =
          ∑ i ∈ range (n + 1), (#(ℱ # i) : ℚ) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hch_ne : ((n.choose i : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
      exact mul_div_cancel₀ _ hch_ne
    have hrange : range (n + 1) = Iic n := by
      ext k
      simp only [mem_range, mem_Iic, Nat.lt_succ_iff]
    have hslice := sum_card_slice ℱ
    rw [Fintype.card_fin, ← hrange] at hslice
    rw [hterm]
    exact_mod_cast hslice
  exact ⟨hE.trans (h12.trans h23).symm, h12, h23⟩

end LubellWeightExpectation

/-! ### 2. Binomial ratio monotonicity and unimodality of consecutive binomial sums -/

section BinomialRatioAndUnimodality

private lemma choose_mul_choose_succ_le {n a b : ℕ} (ha : a ≤ n) :
    n.choose b * a.choose (b + 1) ≤ n.choose (b + 1) * a.choose b := by
  have hmul : n.choose b * a.choose (b + 1) * (b + 1) ≤
      n.choose (b + 1) * a.choose b * (b + 1) := by
    calc n.choose b * a.choose (b + 1) * (b + 1)
        = n.choose b * (a.choose (b + 1) * (b + 1)) := by ring
      _ = n.choose b * a.choose b * (a - b) := by rw [Nat.choose_succ_right_eq a b]; ring
      _ ≤ n.choose b * a.choose b * (n - b) := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ha b)
      _ = n.choose (b + 1) * (b + 1) * a.choose b := by rw [Nat.choose_succ_right_eq n b]; ring
      _ = n.choose (b + 1) * a.choose b * (b + 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos b)

private lemma choose_mul_choose_succ_lt {n a b : ℕ} (hb : b < a) (ha : a < n) :
    n.choose b * a.choose (b + 1) < n.choose (b + 1) * a.choose b := by
  have hpos : 0 < n.choose b * a.choose b :=
    Nat.mul_pos (Nat.choose_pos (hb.le.trans ha.le)) (Nat.choose_pos hb.le)
  have hmul : n.choose b * a.choose (b + 1) * (b + 1) <
      n.choose (b + 1) * a.choose b * (b + 1) := by
    calc n.choose b * a.choose (b + 1) * (b + 1)
        = n.choose b * (a.choose (b + 1) * (b + 1)) := by ring
      _ = n.choose b * a.choose b * (a - b) := by rw [Nat.choose_succ_right_eq a b]; ring
      _ < n.choose b * a.choose b * (n - b) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      _ = n.choose (b + 1) * (b + 1) * a.choose b := by rw [Nat.choose_succ_right_eq n b]; ring
      _ = n.choose (b + 1) * a.choose b * (b + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_div_choose_le_succ {n a b : ℕ} (hb : b < a) (ha : a ≤ n) :
    (n.choose b : ℚ) / (a.choose b : ℚ) ≤ (n.choose (b + 1) : ℚ) / (a.choose (b + 1) : ℚ) := by
  have hpos₀ : (0 : ℚ) < (a.choose b : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hb.le)
  have hpos₁ : (0 : ℚ) < (a.choose (b + 1) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hb)
  rw [div_le_div_iff₀ hpos₀ hpos₁]
  exact_mod_cast choose_mul_choose_succ_le ha

private lemma choose_div_choose_lt_succ {n a b : ℕ} (hb : b < a) (ha : a < n) :
    (n.choose b : ℚ) / (a.choose b : ℚ) < (n.choose (b + 1) : ℚ) / (a.choose (b + 1) : ℚ) := by
  have hpos₀ : (0 : ℚ) < (a.choose b : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hb.le)
  have hpos₁ : (0 : ℚ) < (a.choose (b + 1) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hb)
  rw [div_lt_div_iff₀ hpos₀ hpos₁]
  exact_mod_cast choose_mul_choose_succ_lt hb ha

private lemma choose_div_choose_le_of_le {n a b₁ b₂ : ℕ}
    (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ a) (ha : a ≤ n) :
    (n.choose b₁ : ℚ) / (a.choose b₁ : ℚ) ≤ (n.choose b₂ : ℚ) / (a.choose b₂ : ℚ) := by
  induction hb₁₂ with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (ih (Nat.le_of_succ_le hb₂)).trans (choose_div_choose_le_succ hb₂ ha)

private lemma choose_div_choose_lt_of_lt {n a b₁ b₂ : ℕ}
    (hb₁₂ : b₁ < b₂) (hb₂ : b₂ ≤ a) (ha : a < n) :
    (n.choose b₁ : ℚ) / (a.choose b₁ : ℚ) < (n.choose b₂ : ℚ) / (a.choose b₂ : ℚ) := by
  induction hb₁₂ with
  | refl => exact choose_div_choose_lt_succ hb₂ ha
  | @step m _ ih =>
    exact (ih (Nat.le_of_succ_le hb₂)).trans (choose_div_choose_lt_succ hb₂ ha)

private lemma sum_Icc_choose_add_succ (n l t : ℕ) :
    (∑ j ∈ Icc l (l + t), n.choose j) + n.choose (l + t + 1) =
      n.choose l + ∑ j ∈ Icc (l + 1) (l + t + 1), n.choose j := by
  have h1 : insert (l + t + 1) (Icc l (l + t)) = Icc l (l + t + 1) := by
    ext x; simp only [mem_insert, mem_Icc]; omega
  have hnot1 : l + t + 1 ∉ Icc l (l + t) := by simp
  have h2 : insert l (Icc (l + 1) (l + t + 1)) = Icc l (l + t + 1) := by
    ext x; simp only [mem_insert, mem_Icc]; omega
  have hnot2 : l ∉ Icc (l + 1) (l + t + 1) := by simp
  rw [add_comm _ (n.choose (l + t + 1)), ← sum_insert hnot1, h1, ← h2, sum_insert hnot2]

private lemma choose_lt_succ_of_lt_half {n r : ℕ} (h : r < n / 2) :
    n.choose r < n.choose (r + 1) := by
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have hmul : n.choose r * (r + 1) < n.choose (r + 1) * (r + 1) := by
    rw [Nat.choose_succ_right_eq n r]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_lt_of_lt_le_half {n a b : ℕ} (hab : a < b) (hb : b ≤ n / 2) :
    n.choose a < n.choose b := by
  induction hab with
  | refl => exact choose_lt_succ_of_lt_half hb
  | @step m _ ih => exact (ih (Nat.le_of_succ_le hb)).trans (choose_lt_succ_of_lt_half hb)

private lemma choose_lt_choose_of_add_lt {n l m : ℕ}
    (hlm : l < m) (hm : m ≤ n) (hadd : l + m < n) :
    n.choose l < n.choose m := by
  rcases le_or_gt m (n / 2) with hle | hgt
  · exact choose_lt_of_lt_le_half hlm hle
  · rw [← Nat.choose_symm hm]
    exact choose_lt_of_lt_le_half (by omega) (by omega)

private lemma sum_Icc_choose_strictMono_step {n l t : ℕ} (hadd : 2 * l + t + 1 < n) :
    ∑ j ∈ Icc l (l + t), n.choose j < ∑ j ∈ Icc (l + 1) (l + t + 1), n.choose j := by
  have hlt := choose_lt_choose_of_add_lt (n := n) (l := l) (m := l + t + 1)
    (by omega) (by omega) (by omega)
  have htel := sum_Icc_choose_add_succ n l t
  omega

private lemma sum_Icc_choose_eq_step {n l t : ℕ} (hadd : 2 * l + t + 1 = n) :
    ∑ j ∈ Icc l (l + t), n.choose j = ∑ j ∈ Icc (l + 1) (l + t + 1), n.choose j := by
  have hsym : n.choose (l + t + 1) = n.choose l := by
    rw [← Nat.choose_symm (by omega : l + t + 1 ≤ n)]; congr 1; omega
  have htel := sum_Icc_choose_add_succ n l t
  omega

private lemma sum_Icc_choose_strictAnti_step {n l t : ℕ}
    (hle : l + t + 1 ≤ n) (hadd : n < 2 * l + t + 1) :
    ∑ j ∈ Icc (l + 1) (l + t + 1), n.choose j < ∑ j ∈ Icc l (l + t), n.choose j := by
  have hlt : n.choose (l + t + 1) < n.choose l := by
    rw [← Nat.choose_symm hle]
    exact choose_lt_choose_of_add_lt (by omega) (by omega) (by omega)
  have htel := sum_Icc_choose_add_succ n l t
  omega

private lemma sum_Icc_choose_le_of_le_half {n l₁ l₂ t : ℕ}
    (hl : l₁ ≤ l₂) (hadd : 2 * l₂ + t ≤ n) :
    ∑ j ∈ Icc l₁ (l₁ + t), n.choose j ≤ ∑ j ∈ Icc l₂ (l₂ + t), n.choose j := by
  have haux : ∀ (d l : ℕ), 2 * (l + d) + t ≤ n →
      ∑ j ∈ Icc l (l + t), n.choose j ≤ ∑ j ∈ Icc (l + d) (l + d + t), n.choose j := by
    intro d
    induction d with
    | zero => intro l _; simp
    | succ d ih =>
      intro l hbound
      have hstep : ∑ j ∈ Icc l (l + t), n.choose j <
          ∑ j ∈ Icc (l + 1) (l + 1 + t), n.choose j := by
        rw [Nat.add_right_comm l 1 t]
        exact sum_Icc_choose_strictMono_step (n := n) (l := l) (t := t) (by omega)
      have hih := ih (l + 1) (by omega)
      rw [Nat.add_assoc l 1 d, Nat.add_comm 1 d, ← Nat.add_assoc l d 1] at hih
      exact hstep.le.trans hih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  exact haux d l₁ hadd

private lemma sum_Icc_choose_lt_of_lt_half {n l₁ l₂ t : ℕ}
    (hl : l₁ < l₂) (hadd : 2 * l₂ + t ≤ n) :
    ∑ j ∈ Icc l₁ (l₁ + t), n.choose j < ∑ j ∈ Icc l₂ (l₂ + t), n.choose j := by
  have hstep : ∑ j ∈ Icc l₁ (l₁ + t), n.choose j <
      ∑ j ∈ Icc (l₁ + 1) (l₁ + 1 + t), n.choose j := by
    rw [Nat.add_right_comm l₁ 1 t]
    exact sum_Icc_choose_strictMono_step (n := n) (l := l₁) (t := t) (by omega)
  exact hstep.trans_le (sum_Icc_choose_le_of_le_half (Nat.succ_le_of_lt hl) hadd)

private lemma sum_Icc_choose_lt_of_half_lt {n l₁ l₂ t : ℕ}
    (hl : l₁ < l₂) (hle : l₂ + t ≤ n) (hadd : n ≤ 2 * l₁ + t) :
    ∑ j ∈ Icc l₂ (l₂ + t), n.choose j < ∑ j ∈ Icc l₁ (l₁ + t), n.choose j := by
  have haux : ∀ (d l : ℕ), l + 1 + d + t ≤ n → n ≤ 2 * l + t →
      ∑ j ∈ Icc (l + 1 + d) (l + 1 + d + t), n.choose j < ∑ j ∈ Icc l (l + t), n.choose j := by
    intro d
    induction d with
    | zero =>
      intro l h1 h2
      rw [Nat.add_zero, Nat.add_right_comm l 1 t]
      exact sum_Icc_choose_strictAnti_step (n := n) (l := l) (t := t) (by omega) (by omega)
    | succ d ih =>
      intro l h1 h2
      have hstep : ∑ j ∈ Icc (l + 1) (l + 1 + t), n.choose j <
          ∑ j ∈ Icc l (l + t), n.choose j := by
        rw [Nat.add_right_comm l 1 t]
        exact sum_Icc_choose_strictAnti_step (n := n) (l := l) (t := t) (by omega) (by omega)
      have hih := ih (l + 1) (by omega) (by omega)
      rw [show l + 1 + 1 + d = l + 1 + (d + 1) by omega] at hih
      exact hih.trans hstep
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_iff.mpr hl)
  exact haux d l₁ (by omega) hadd

private lemma sum_Icc_sub_lt_sum_Icc_zero {n a t : ℕ} (hat : a < t) (ht : t ≤ n) :
    ∑ j ∈ Icc (a - t) a, n.choose j < ∑ j ∈ Icc 0 (0 + t), n.choose j := by
  have hsub : Icc (a - t) a ⊆ Icc 0 t := fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega
  rw [zero_add, ← sum_sdiff hsub]
  have ht_mem : t ∈ Icc 0 t \ Icc (a - t) a := by rw [mem_sdiff, mem_Icc, mem_Icc]; omega
  have hsum_pos : 0 < ∑ j ∈ Icc 0 t \ Icc (a - t) a, n.choose j :=
    sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨t, ht_mem, Nat.choose_pos ht⟩
  omega

/-- Interval representation of `Finset.middleLayerIndices n (t + 1)` when `t ≤ n`. -/
theorem middleLayerIndices_eq_Icc_of_le {n t : ℕ} (ht : t ≤ n) :
    middleLayerIndices n (t + 1) = Icc ((n - t) / 2) ((n - t) / 2 + t) := by
  ext r
  rw [mem_middleLayerIndices, mem_Icc, min_eq_left (by omega : t + 1 ≤ n + 1),
    show n + 1 - (t + 1) = n - t by omega]
  omega

/-- Explicit `biUnion` representation of `Finset.middleLayers (t + 1) univ` when
`t ≤ Fintype.card α`. -/
theorem middleLayers_univ_eq_biUnion {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (ht : t ≤ Fintype.card α) :
    middleLayers (t + 1) (univ : Finset α) =
      (range (t + 1)).biUnion fun j ↦
        (univ : Finset α).powersetCard ((Fintype.card α - t) / 2 + j) := by
  rw [middleLayers_def, card_univ, middleLayerIndices_eq_Icc_of_le ht]
  ext A
  simp only [mem_biUnion, mem_Icc, mem_range, mem_powersetCard_univ]
  constructor
  · rintro ⟨r, ⟨hr₁, hr₂⟩, rfl⟩
    exact ⟨#A - (Fintype.card α - t) / 2, by omega, by omega⟩
  · rintro ⟨j, hj, hcard⟩
    exact ⟨(Fintype.card α - t) / 2 + j, ⟨by omega, by omega⟩, hcard⟩

/-- Unimodality upper bound for `(t + 1)`-wide binomial windows: for any `a ≤ n` and `t : ℕ`,
`∑ j ∈ Icc (a - t) a, n.choose j ≤ ∑ r ∈ middleLayerIndices n (t + 1), n.choose r`. -/
theorem sum_Icc_choose_le_sum_choose_middleLayerIndices {n a t : ℕ} (ha : a ≤ n) :
    ∑ j ∈ Icc (a - t) a, n.choose j ≤ ∑ r ∈ middleLayerIndices n (t + 1), n.choose r := by
  rcases le_or_gt n t with hnt | htn
  · have hM : middleLayerIndices n (t + 1) = range (n + 1) := by
      ext r
      rw [mem_middleLayerIndices, mem_range, min_eq_right (by omega : n + 1 ≤ t + 1),
        show n + 1 - (t + 1) = 0 by omega, Nat.zero_div, zero_add]
      omega
    rw [hM]
    refine sum_le_sum_of_subset fun j hj ↦ ?_
    rw [mem_Icc] at hj
    exact mem_range.mpr (by omega)
  · have ht : t ≤ n := htn.le
    rw [middleLayerIndices_eq_Icc_of_le ht]
    rcases lt_or_ge a t with hat | hta
    · exact (sum_Icc_sub_lt_sum_Icc_zero hat ht).le.trans
        (sum_Icc_choose_le_of_le_half (Nat.zero_le _) (by omega))
    · set l := a - t
      have ha_eq : l + t = a := Nat.sub_add_cancel hta
      rw [show Icc (a - t) a = Icc l (l + t) by congr 1; omega]
      rcases le_or_gt l ((n - t) / 2) with hle | hgt
      · exact sum_Icc_choose_le_of_le_half hle (by omega)
      · by_cases hmod : t ≡ n [MOD 2]
        · have hrem : n % 2 = t % 2 := hmod.symm
          exact (sum_Icc_choose_lt_of_half_lt hgt (by omega) (by omega)).le
        · have hrem : n % 2 ≠ t % 2 := fun h ↦ hmod h.symm
          have hstep := sum_Icc_choose_eq_step (n := n) (l := (n - t) / 2) (t := t) (by omega)
          rw [hstep]
          rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hgt) with heq | hgt1
          · rw [← heq, add_right_comm ((n - t) / 2) t 1]
          · have hlt := sum_Icc_choose_lt_of_half_lt (n := n) (l₁ := (n - t) / 2 + 1)
              (l₂ := l) (t := t) hgt1 (by omega) (by omega)
            simpa [add_right_comm ((n - t) / 2) t 1] using hlt.le

/-- Even-parity equality characterization for consecutive `(t + 1)`-layer binomial windows: when
`a ≤ n`, `t ≤ n`, and `t ≡ n [MOD 2]`, equality holds iff `a = (n + t) / 2`. -/
theorem sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_even {n a t : ℕ}
    (ha : a ≤ n) (ht : t ≤ n) (heven : t ≡ n [MOD 2]) :
    ∑ j ∈ Icc (a - t) a, n.choose j = ∑ r ∈ middleLayerIndices n (t + 1), n.choose r ↔
      a = (n + t) / 2 := by
  have hrem : n % 2 = t % 2 := heven.symm
  have hmid_eq : (n - t) / 2 + t = (n + t) / 2 := by omega
  rw [middleLayerIndices_eq_Icc_of_le ht]
  constructor
  · intro heq
    rcases lt_or_ge a t with hat | hta
    · have hlt := (sum_Icc_sub_lt_sum_Icc_zero hat ht).trans_le
        (sum_Icc_choose_le_of_le_half (Nat.zero_le ((n - t) / 2)) (by omega))
      exact absurd heq hlt.ne
    · set l := a - t
      have ha_eq : l + t = a := Nat.sub_add_cancel hta
      rw [show Icc (a - t) a = Icc l (l + t) by congr 1; omega] at heq
      rcases lt_trichotomy l ((n - t) / 2) with hlt | heql | hgt
      · exact absurd heq (sum_Icc_choose_lt_of_lt_half hlt (n := n) (t := t) (by omega)).ne
      · omega
      · exact absurd heq
          (sum_Icc_choose_lt_of_half_lt hgt (n := n) (t := t) (by omega) (by omega)).ne
  · rintro rfl
    rw [show (n + t) / 2 - t = (n - t) / 2 by omega, hmid_eq]

/-- Odd-parity equality characterization for consecutive `(t + 1)`-layer binomial windows: when
`a ≤ n`, `t ≤ n`, and `¬ t ≡ n [MOD 2]`, equality holds iff
`a = (n + t - 1) / 2 ∨ a = (n + t + 1) / 2`. -/
theorem sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_odd {n a t : ℕ}
    (ha : a ≤ n) (ht : t ≤ n) (hodd : ¬ t ≡ n [MOD 2]) :
    ∑ j ∈ Icc (a - t) a, n.choose j = ∑ r ∈ middleLayerIndices n (t + 1), n.choose r ↔
      a = (n + t - 1) / 2 ∨ a = (n + t + 1) / 2 := by
  have hrem : n % 2 ≠ t % 2 := fun h ↦ hodd h.symm
  have htn : t < n := lt_of_le_of_ne ht fun h ↦ hrem (by rw [h])
  have hmid_lo : (n - t) / 2 + t = (n + t - 1) / 2 := by omega
  have hmid_hi : (n - t) / 2 + 1 + t = (n + t + 1) / 2 := by omega
  have hstep := sum_Icc_choose_eq_step (n := n) (l := (n - t) / 2) (t := t) (by omega)
  rw [middleLayerIndices_eq_Icc_of_le ht]
  constructor
  · intro heq
    rcases lt_or_ge a t with hat | hta
    · have hlt := (sum_Icc_sub_lt_sum_Icc_zero hat ht).trans_le
        (sum_Icc_choose_le_of_le_half (Nat.zero_le ((n - t) / 2)) (by omega))
      exact absurd heq hlt.ne
    · set l := a - t
      have ha_eq : l + t = a := Nat.sub_add_cancel hta
      rw [show Icc (a - t) a = Icc l (l + t) by congr 1; omega] at heq
      rcases lt_trichotomy l ((n - t) / 2) with hlt | heql | hgt
      · exact absurd heq (sum_Icc_choose_lt_of_lt_half hlt (n := n) (t := t) (by omega)).ne
      · left; omega
      · rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hgt) with heq1 | hgt1
        · right; omega
        · rw [hstep] at heq
          have hs := sum_Icc_choose_lt_of_half_lt hgt1 (n := n) (t := t) (by omega) (by omega)
          have heq' : ∑ j ∈ Icc l (l + t), n.choose j =
              ∑ j ∈ Icc ((n - t) / 2 + 1) ((n - t) / 2 + 1 + t), n.choose j := by
            simpa [add_right_comm ((n - t) / 2) t 1] using heq
          exact absurd heq' hs.ne
  · rintro (rfl | rfl)
    · rw [show (n + t - 1) / 2 - t = (n - t) / 2 by omega, hmid_lo]
    · rw [show (n + t + 1) / 2 - t = (n - t) / 2 + 1 by omega, ← hmid_hi,
        add_right_comm ((n - t) / 2) 1 t, ← hstep]

end BinomialRatioAndUnimodality

/-! ### 3. Conditional Lubell bound and extremal maximum (`th:nintersecting`) -/

section ConditionalLubellAndExtremal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact conditional fiber Lubell weight identity: for any `A ∈ ℱ`, summing `lubellWeightSum`
over all numberings `f` with `chainMax? ℱ f = some A` equals the fiber size times
`∑ B ∈ ℱ.filter (· ⊆ A), (|α|.choose #B : ℚ) / (#A.choose #B : ℚ)`. -/
theorem sum_filter_chainMax?_prefixSubfamily_lubellWeight
    {ℱ : Finset (Finset α)} {A : Finset α} (hA : A ∈ ℱ) :
    (∑ f ∈ (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A),
        (lubellWeightSum (prefixSubfamily f ℱ) : ℚ)) =
      (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) *
        ∑ B ∈ ℱ.filter (· ⊆ A), ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ) := by
  let FA : Finset (Numbering α) :=
    (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)
  calc ∑ f ∈ FA, (lubellWeightSum (prefixSubfamily f ℱ) : ℚ)
      = ∑ f ∈ FA, ∑ B ∈ (ℱ.filter (· ⊆ A)).filter (f.IsPrefix ·),
          ((Fintype.card α).choose #B : ℚ) := by
        refine sum_congr rfl fun f hf ↦ ?_
        rw [lubellWeightSum_def, Nat.cast_sum,
          prefixSubfamily_eq_filter_subset_of_chainMax?_eq_some (mem_filter.mp hf).2]
        exact sum_congr rfl fun B _ ↦ by rw [lubellWeight_def]
    _ = ∑ f ∈ FA, ∑ B ∈ ℱ.filter (· ⊆ A),
          if f.IsPrefix B then ((Fintype.card α).choose #B : ℚ) else 0 :=
        sum_congr rfl fun _ _ ↦ sum_filter _ _
    _ = ∑ B ∈ ℱ.filter (· ⊆ A), ∑ f ∈ FA,
          if f.IsPrefix B then ((Fintype.card α).choose #B : ℚ) else 0 := sum_comm
    _ = ∑ B ∈ ℱ.filter (· ⊆ A),
          ((FA.filter (·.IsPrefix B)).card : ℚ) * ((Fintype.card α).choose #B : ℚ) :=
        sum_congr rfl fun B _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = ∑ B ∈ ℱ.filter (· ⊆ A),
          (FA.card : ℚ) * (((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ)) := by
        refine sum_congr rfl fun B hB ↦ ?_
        have hBA : B ⊆ A := (mem_filter.mp hB).2
        have hch_ne : ((#A).choose #B : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (card_le_card hBA)).ne'
        have hfilt : FA.filter (·.IsPrefix B) =
            (univ : Finset (Numbering α)).filter
              (fun f ↦ chainMax? ℱ f = some A ∧ f.IsPrefix B) := by
          ext f; simp [FA]
        have hid : ((FA.filter (·.IsPrefix B)).card : ℚ) * ((#A).choose #B : ℚ) =
            (FA.card : ℚ) := by
          rw [hfilt]; exact_mod_cast card_filter_chainMax?_and_isPrefix_mul_choose hA hBA
        rw [(eq_div_iff hch_ne).mpr hid, div_mul_eq_mul_div, mul_div_assoc]
    _ = (FA.card : ℚ) *
          ∑ B ∈ ℱ.filter (· ⊆ A), ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ) :=
        (mul_sum _ _ _).symm

omit [Fintype α] [DecidableEq α] in
private lemma card_powerset_filter_sub_le_eq_sum_range {A : Finset α} {t : ℕ} :
    (A.powerset.filter fun B ↦ #A - t ≤ #B).card = ∑ j ∈ range (t + 1), (#A).choose j := by
  have hsub : #A - t = #A - min t #A := by omega
  rw [hsub, card_powerset_filter_card_sub_le (min_le_right t #A)]
  rcases le_or_gt t #A with hle | hlt
  · rw [min_eq_left hle]
  · rw [min_eq_right hlt.le]
    symm
    rw [← sum_subset (range_mono (by omega : #A + 1 ≤ t + 1))]
    intro j _ hj_not
    exact Nat.choose_eq_zero_of_lt (not_lt.mp (mem_range.not.mp hj_not))

omit [Fintype α] [DecidableEq α] in
private lemma sum_powerset_filter_choose_div_choose (n : ℕ) (A : Finset α) (t : ℕ) :
    ∑ B ∈ A.powerset.filter (fun B ↦ #A - t ≤ #B),
        (n.choose #B : ℚ) / ((#A).choose #B : ℚ) =
      ∑ j ∈ Icc (#A - t) #A, (n.choose j : ℚ) := by
  classical
  let 𝒯 : Finset (Finset α) := A.powerset.filter (fun B ↦ #A - t ≤ #B)
  have hmaps : ∀ B ∈ 𝒯, #B ∈ Icc (#A - t) #A := fun B hB ↦ by
    rw [mem_filter, mem_powerset] at hB
    exact mem_Icc.mpr ⟨hB.2, card_le_card hB.1⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j hj ↦ ?_
  have hfib : 𝒯.filter (fun B ↦ #B = j) = A.powersetCard j := by
    ext B
    simp only [𝒯, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun ⟨⟨hBA, _⟩, hc⟩ ↦ ⟨hBA, hc⟩, fun ⟨hBA, hc⟩ ↦ ⟨⟨hBA, hc ▸ (mem_Icc.mp hj).1⟩, hc⟩⟩
  rw [hfib]
  have hterm : ∀ B ∈ A.powersetCard j,
      (n.choose #B : ℚ) / ((#A).choose #B : ℚ) = (n.choose j : ℚ) / ((#A).choose j : ℚ) :=
    fun B hB ↦ by rw [(mem_powersetCard.mp hB).2]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_powersetCard]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (mem_Icc.mp hj).2).ne')

private lemma sum_filter_choose_div_choose_split {ℱ : Finset (Finset α)} {A : Finset α}
    {t : ℕ} (hℱ : IsTemperate ℱ t) (hA : A ∈ ℱ) :
    let 𝒰 := ℱ.filter (· ⊆ A)
    let 𝒯 := A.powerset.filter (fun B ↦ #A - t ≤ #B)
    let w : Finset α → ℚ := fun B ↦ ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ)
    let C : ℚ := ((Fintype.card α).choose (#A - t) : ℚ) / ((#A).choose (#A - t) : ℚ)
    0 < C ∧
      (∑ B ∈ 𝒰 \ 𝒯, w B ≤ (#(𝒰 \ 𝒯) : ℚ) * C) ∧
      ((#(𝒰 \ 𝒯) : ℚ) * C ≤ (#(𝒯 \ 𝒰) : ℚ) * C) ∧
      ((#(𝒯 \ 𝒰) : ℚ) * C ≤ ∑ B ∈ 𝒯 \ 𝒰, w B) := by
  intro 𝒰 𝒯 w C
  have hA_le : #A ≤ Fintype.card α := card_le_univ A
  have hC_pos : 0 < C := div_pos
    (Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le _ _).trans hA_le)))
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le _ _)))
  have htemp : #𝒰 ≤ #𝒯 := by
    have hdeg := (isTemperate_iff.mp hℱ) A hA
    rw [layerSubDeg_def] at hdeg
    rwa [card_powerset_filter_sub_le_eq_sum_range]
  have hcard_sdiff : #(𝒰 \ 𝒯) ≤ #(𝒯 \ 𝒰) := by
    have h1 := card_sdiff_add_card_inter 𝒰 𝒯
    have h2 := card_sdiff_add_card_inter 𝒯 𝒰
    rw [inter_comm 𝒯 𝒰] at h2
    omega
  have hlow : ∑ B ∈ 𝒰 \ 𝒯, w B ≤ (#(𝒰 \ 𝒯) : ℚ) * C := by
    calc ∑ B ∈ 𝒰 \ 𝒯, w B
        ≤ ∑ _B ∈ 𝒰 \ 𝒯, C := by
          refine sum_le_sum fun B hB ↦ ?_
          rw [mem_sdiff, mem_filter, mem_filter, mem_powerset] at hB
          have hlt : #B < #A - t := by
            by_contra hge
            exact hB.2 ⟨hB.1.2, not_lt.mp hge⟩
          exact choose_div_choose_le_of_le hlt.le (Nat.sub_le _ _) hA_le
      _ = (#(𝒰 \ 𝒯) : ℚ) * C := by rw [sum_const, nsmul_eq_mul]
  have hmid : (#(𝒰 \ 𝒯) : ℚ) * C ≤ (#(𝒯 \ 𝒰) : ℚ) * C :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_sdiff) hC_pos.le
  have hhigh : (#(𝒯 \ 𝒰) : ℚ) * C ≤ ∑ B ∈ 𝒯 \ 𝒰, w B := by
    calc (#(𝒯 \ 𝒰) : ℚ) * C
        = ∑ _B ∈ 𝒯 \ 𝒰, C := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ B ∈ 𝒯 \ 𝒰, w B := by
          refine sum_le_sum fun B hB ↦ ?_
          rw [mem_sdiff, mem_filter, mem_powerset] at hB
          exact choose_div_choose_le_of_le hB.1.2 (card_le_card hB.1.1) hA_le
  exact ⟨hC_pos, hlow, hmid, hhigh⟩

omit [Fintype α] in
private lemma sum_eq_sdiff_add_inter (𝒰 𝒯 : Finset (Finset α)) (w : Finset α → ℚ) :
    (∑ B ∈ 𝒰, w B = (∑ B ∈ 𝒰 \ 𝒯, w B) + ∑ B ∈ 𝒰 ∩ 𝒯, w B) ∧
      (∑ B ∈ 𝒯, w B = (∑ B ∈ 𝒯 \ 𝒰, w B) + ∑ B ∈ 𝒰 ∩ 𝒯, w B) :=
  ⟨by rw [← sum_union (disjoint_sdiff_inter 𝒰 𝒯), sdiff_union_inter],
   by rw [inter_comm 𝒰 𝒯, ← sum_union (disjoint_sdiff_inter 𝒯 𝒰), sdiff_union_inter]⟩

/-- Local downward Lubell inequality for `t`-temperate families: for every `A ∈ ℱ`,
`∑ B ∈ ℱ.filter (· ⊆ A), (|α|.choose #B : ℚ) / (#A.choose #B : ℚ) ≤`
`∑ j ∈ Icc (#A - t) #A, (|α|.choose j : ℚ)`. -/
theorem sum_filter_choose_div_choose_le {ℱ : Finset (Finset α)} {A : Finset α} {t : ℕ}
    (hℱ : IsTemperate ℱ t) (hA : A ∈ ℱ) :
    ∑ B ∈ ℱ.filter (· ⊆ A), ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ) ≤
      ∑ j ∈ Icc (#A - t) #A, ((Fintype.card α).choose j : ℚ) := by
  let 𝒰 := ℱ.filter (· ⊆ A)
  let 𝒯 := A.powerset.filter (fun B ↦ #A - t ≤ #B)
  let w : Finset α → ℚ := fun B ↦ ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ)
  obtain ⟨_, hlow, hmid, hhigh⟩ := sum_filter_choose_div_choose_split hℱ hA
  obtain ⟨hs1, hs2⟩ := sum_eq_sdiff_add_inter 𝒰 𝒯 w
  rw [← sum_powerset_filter_choose_div_choose (Fintype.card α) A t]
  change ∑ B ∈ 𝒰, w B ≤ ∑ B ∈ 𝒯, w B
  linarith

/-- Local downward Lubell equality characterization when `#A < |α|`: equality holds in
`sum_filter_choose_div_choose_le` iff
`ℱ.filter (· ⊆ A) = A.powerset.filter fun B ↦ #A - t ≤ #B`. -/
theorem sum_filter_choose_div_choose_eq_iff_of_lt {ℱ : Finset (Finset α)} {A : Finset α} {t : ℕ}
    (hℱ : IsTemperate ℱ t) (hA : A ∈ ℱ) (ha : #A < Fintype.card α) :
    ∑ B ∈ ℱ.filter (· ⊆ A), ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ) =
        ∑ j ∈ Icc (#A - t) #A, ((Fintype.card α).choose j : ℚ) ↔
      ℱ.filter (· ⊆ A) = A.powerset.filter fun B ↦ #A - t ≤ #B := by
  let 𝒰 := ℱ.filter (· ⊆ A)
  let 𝒯 := A.powerset.filter (fun B ↦ #A - t ≤ #B)
  let w : Finset α → ℚ := fun B ↦ ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ)
  let C : ℚ := ((Fintype.card α).choose (#A - t) : ℚ) / ((#A).choose (#A - t) : ℚ)
  constructor
  · intro heq
    obtain ⟨hC_pos, hlow, hmid, hhigh⟩ := sum_filter_choose_div_choose_split hℱ hA
    obtain ⟨hs1, hs2⟩ := sum_eq_sdiff_add_inter 𝒰 𝒯 w
    rw [← sum_powerset_filter_choose_div_choose (Fintype.card α) A t] at heq
    change ∑ B ∈ 𝒰, w B = ∑ B ∈ 𝒯, w B at heq
    have hlow_eq : ∑ B ∈ 𝒰 \ 𝒯, w B = (#(𝒰 \ 𝒯) : ℚ) * C := by linarith
    have hsub : 𝒰 ⊆ 𝒯 := by
      rw [← sdiff_eq_empty_iff_subset]
      by_contra hne
      have hne' : (𝒰 \ 𝒯).Nonempty := nonempty_iff_ne_empty.mpr hne
      have hlt : ∑ B ∈ 𝒰 \ 𝒯, w B < ∑ _B ∈ 𝒰 \ 𝒯, C := by
        refine sum_lt_sum_of_nonempty hne' fun B hB ↦ ?_
        rw [mem_sdiff, mem_filter, mem_filter, mem_powerset] at hB
        have hlt_card : #B < #A - t := by
          by_contra hge; exact hB.2 ⟨hB.1.2, not_lt.mp hge⟩
        exact choose_div_choose_lt_of_lt hlt_card (Nat.sub_le _ _) ha
      rw [sum_const, nsmul_eq_mul] at hlt
      exact hlt.ne hlow_eq
    have hsdiff0 : ∑ B ∈ 𝒯 \ 𝒰, w B = 0 := by rw [← sum_sdiff hsub] at heq; linarith
    have hsup : 𝒯 ⊆ 𝒰 := by
      rw [← sdiff_eq_empty_iff_subset]
      by_contra hne
      obtain ⟨B, hB⟩ := nonempty_iff_ne_empty.mpr hne
      have hB_mem := mem_sdiff.mp hB
      have hBw_pos : 0 < w B := hC_pos.trans_le (choose_div_choose_le_of_le
        (mem_filter.mp hB_mem.1).2 (card_le_card (mem_powerset.mp (mem_filter.mp hB_mem.1).1))
        ha.le)
      have hsum_pos : 0 < ∑ B' ∈ 𝒯 \ 𝒰, w B' := hBw_pos.trans_le
        (single_le_sum (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB)
      exact hsum_pos.ne' hsdiff0
    exact Subset.antisymm hsub hsup
  · intro heq
    rw [show ℱ.filter (· ⊆ A) = 𝒯 from heq]
    exact sum_powerset_filter_choose_div_choose (Fintype.card α) A t

private lemma sum_card_filter_chainMax?_le (ℱ : Finset (Finset α)) :
    ∑ A ∈ ℱ, ((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card ≤
      (Fintype.card α)! := by
  have hsum := sum_numbering_eq_sum_filter_chainMax? ℱ
    (fun f ↦ if (prefixSubfamily f ℱ).Nonempty then (1 : ℕ) else 0)
    (fun f hf ↦ by simp [hf])
  have hlhs :
      ∑ A ∈ ℱ, ∑ f ∈ (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A),
          (if (prefixSubfamily f ℱ).Nonempty then (1 : ℕ) else 0) =
        ∑ A ∈ ℱ,
          ((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card := by
    refine sum_congr rfl fun A _ ↦ ?_
    have h1 : ∀ f ∈ (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A),
        (if (prefixSubfamily f ℱ).Nonempty then (1 : ℕ) else 0) = 1 := fun f hf ↦ by
      have hcm := (chainMax?_eq_some_iff ℱ f A).mp (mem_filter.mp hf).2
      have hne : (prefixSubfamily f ℱ).Nonempty := ⟨A, mem_prefixSubfamily.mpr ⟨hcm.1, hcm.2.1⟩⟩
      simp [hne]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
  rw [← hlhs, ← hsum]
  calc ∑ f : Numbering α, (if (prefixSubfamily f ℱ).Nonempty then (1 : ℕ) else 0)
      ≤ ∑ _f : Numbering α, (1 : ℕ) := sum_le_sum fun f _ ↦ by split_ifs <;> omega
    _ = (Fintype.card α)! := by simp

private lemma sum_term_eq_and_le_cap (ℱ : Finset (Finset α)) (t : ℕ) (hℱ : IsTemperate ℱ t) :
    let M : ℕ := ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r
    let term : Finset α → ℚ := fun X ↦
      (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some X)).card : ℚ) *
        ∑ B ∈ ℱ.filter (· ⊆ X), ((Fintype.card α).choose #B : ℚ) / ((#X).choose #B : ℚ)
    let cap : Finset α → ℚ := fun X ↦
      (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some X)).card : ℚ) * (M : ℚ)
    (∑ X ∈ ℱ, term X = (#ℱ : ℚ) * ((Fintype.card α)! : ℚ)) ∧
      (∀ X ∈ ℱ, term X ≤ cap X) ∧
      (∑ X ∈ ℱ, cap X ≤ (M : ℚ) * ((Fintype.card α)! : ℚ)) := by
  intro M term cap
  have hfac_pos : (0 : ℚ) < ((Fintype.card α)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsum_eq := sum_numbering_lubellWeightSum_div_factorial ℱ
  rw [div_eq_iff hfac_pos.ne'] at hsum_eq
  have hpart := sum_numbering_eq_sum_filter_chainMax? ℱ
    (fun f ↦ (lubellWeightSum (prefixSubfamily f ℱ) : ℚ)) (fun f hf ↦ by simp [hf])
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [term]
    rw [← hsum_eq, hpart]
    exact sum_congr rfl fun X hX ↦ (sum_filter_chainMax?_prefixSubfamily_lubellWeight hX).symm
  · intro X hX
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := sum_filter_choose_div_choose_le hℱ hX
    have h2 : ∑ j ∈ Icc (#X - t) #X, ((Fintype.card α).choose j : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast sum_Icc_choose_le_sum_choose_middleLayerIndices (card_le_univ X)
    exact h1.trans h2
  · calc ∑ X ∈ ℱ, cap X
        = (∑ X ∈ ℱ,
            (((univ : Finset (Numbering α)).filter
              (fun f ↦ chainMax? ℱ f = some X)).card : ℚ)) * (M : ℚ) := (sum_mul _ _ _).symm
      _ ≤ ((Fintype.card α)! : ℚ) * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_card_filter_chainMax?_le ℱ)
            (Nat.cast_nonneg _)
      _ = (M : ℚ) * ((Fintype.card α)! : ℚ) := mul_comm _ _

/-- **Petr–Turek Middle-Layer Upper Bound for $t$-Temperate Families (`th:nintersecting`)**: every
`t`-temperate family `ℱ` on a finite type `α` satisfies
`#ℱ ≤ ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r`. -/
theorem card_le_sum_choose_middleLayerIndices_of_isTemperate
    {ℱ : Finset (Finset α)} {t : ℕ} (hℱ : IsTemperate ℱ t) :
    #ℱ ≤ ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r := by
  let M : ℕ := ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r
  have hfac_pos : (0 : ℚ) < ((Fintype.card α)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨hterm_eq, hle_each, hcap_le⟩ := sum_term_eq_and_le_cap ℱ t hℱ
  have hmain : (#ℱ : ℚ) * ((Fintype.card α)! : ℚ) ≤ (M : ℚ) * ((Fintype.card α)! : ℚ) :=
    hterm_eq.symm.trans_le ((sum_le_sum hle_each).trans hcap_le)
  exact_mod_cast le_of_mul_le_mul_right hmain hfac_pos

/-- **Petr–Turek Middle-Layer Upper Bound (`t ≤ |α|` form)**: whenever `t ≤ Fintype.card α` and
`IsTemperate ℱ t`,
`#ℱ ≤ ∑ j ∈ range (t + 1), (Fintype.card α).choose ((Fintype.card α - t) / 2 + j)`. -/
theorem card_le_sum_choose_of_isTemperate
    {ℱ : Finset (Finset α)} {t : ℕ} (ht : t ≤ Fintype.card α) (hℱ : IsTemperate ℱ t) :
    #ℱ ≤ ∑ j ∈ range (t + 1), (Fintype.card α).choose ((Fintype.card α - t) / 2 + j) := by
  have hle := card_le_sum_choose_middleLayerIndices_of_isTemperate hℱ
  rw [middleLayerIndices_eq_Icc_of_le ht] at hle
  have hsum :
      ∑ r ∈ Icc ((Fintype.card α - t) / 2) ((Fintype.card α - t) / 2 + t),
          (Fintype.card α).choose r =
        ∑ j ∈ range (t + 1), (Fintype.card α).choose ((Fintype.card α - t) / 2 + j) := by
    refine sum_bij (fun r _ ↦ r - (Fintype.card α - t) / 2)
      (fun r hr ↦ mem_range.mpr (by rw [mem_Icc] at hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [mem_Icc] at hr₁ hr₂; omega)
      (fun j hj ↦ ⟨(Fintype.card α - t) / 2 + j,
        mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩, by omega⟩)
      (fun r hr ↦ by rw [mem_Icc] at hr; congr 1; omega)
  exact hle.trans_eq hsum

/-- Chain-maximal equality extraction for extremal `t`-temperate families: if `IsTemperate ℱ t`
attains `#ℱ = ∑ r ∈ middleLayerIndices |α| (t + 1), |α|.choose r`, then every chain-maximal
member `A` of `ℱ` maximizes `∑ j ∈ Icc (#A - t) #A, |α|.choose j` and, whenever `#A < |α|`,
`ℱ.filter (· ⊆ A) = A.powerset.filter fun B ↦ #A - t ≤ #B`. -/
theorem eq_of_isChainMaximal_of_isTemperate_card_eq {ℱ : Finset (Finset α)} {t : ℕ}
    (hℱ : IsTemperate ℱ t)
    (hcard : #ℱ = ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r)
    {A : Finset α} (hcm : IsChainMaximal ℱ A) :
    ∑ j ∈ Icc (#A - t) #A, (Fintype.card α).choose j =
        ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r ∧
      (#A < Fintype.card α →
        ℱ.filter (· ⊆ A) = A.powerset.filter fun B ↦ #A - t ≤ #B) := by
  let M : ℕ := ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r
  have hA : A ∈ ℱ := hcm.mem
  have hFA_pos :
      (0 : ℚ) < (((univ : Finset (Numbering α)).filter
        (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) :=
    Nat.cast_pos.mpr (isChainMaximal_iff_card_chainMax?_pos.mp hcm)
  obtain ⟨hterm_eq, hle_each, hcap_le⟩ := sum_term_eq_and_le_cap ℱ t hℱ
  let term : Finset α → ℚ := fun X ↦
    (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some X)).card : ℚ) *
      ∑ B ∈ ℱ.filter (· ⊆ X), ((Fintype.card α).choose #B : ℚ) / ((#X).choose #B : ℚ)
  let cap : Finset α → ℚ := fun X ↦
    (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some X)).card : ℚ) * (M : ℚ)
  have hlhs_eq : ∑ X ∈ ℱ, term X = (M : ℚ) * ((Fintype.card α)! : ℚ) := by
    change ∑ X ∈ ℱ, term X = (#ℱ : ℚ) * ((Fintype.card α)! : ℚ) at hterm_eq
    rw [hterm_eq, hcard]
  have hsum_cap_eq : ∑ X ∈ ℱ, term X = ∑ X ∈ ℱ, cap X :=
    le_antisymm (sum_le_sum hle_each) (hcap_le.trans_eq hlhs_eq.symm)
  have hA_eq : term A = cap A := by
    by_contra hne
    exact (sum_lt_sum hle_each ⟨A, hA, lt_of_le_of_ne (hle_each A hA) hne⟩).ne hsum_cap_eq
  have hinner_eq :
      ∑ B ∈ ℱ.filter (· ⊆ A), ((Fintype.card α).choose #B : ℚ) / ((#A).choose #B : ℚ) =
        (M : ℚ) :=
    mul_left_cancel₀ hFA_pos.ne' hA_eq
  have h1 := sum_filter_choose_div_choose_le hℱ hA
  have h2 : ∑ j ∈ Icc (#A - t) #A, ((Fintype.card α).choose j : ℚ) ≤ (M : ℚ) := by
    exact_mod_cast sum_Icc_choose_le_sum_choose_middleLayerIndices (card_le_univ A)
  have hIcc_rat : ∑ j ∈ Icc (#A - t) #A, ((Fintype.card α).choose j : ℚ) = (M : ℚ) := by linarith
  refine ⟨by exact_mod_cast hIcc_rat, fun ha_lt ↦ ?_⟩
  exact (sum_filter_choose_div_choose_eq_iff_of_lt hℱ hA ha_lt).mp (hinner_eq.trans hIcc_rat.symm)

/-- Exact evaluation of `temperateMax`:
`temperateMax n t = ∑ r ∈ middleLayerIndices n (t + 1), n.choose r`. -/
theorem temperateMax_eq (n t : ℕ) :
    temperateMax n t = ∑ r ∈ middleLayerIndices n (t + 1), n.choose r := by
  refine le_antisymm ?_ ?_
  · rw [temperateMax_le_iff]
    intro ℱ hℱ
    simpa [Fintype.card_fin] using card_le_sum_choose_middleLayerIndices_of_isTemperate hℱ
  · have htemp : IsTemperate (middleLayers (t + 1) (univ : Finset (Fin n))) t :=
      isTemperate_middleLayers t _
    have hcard : #(middleLayers (t + 1) (univ : Finset (Fin n))) =
        ∑ r ∈ middleLayerIndices n (t + 1), n.choose r := by
      simp [Fintype.card_fin]
    exact hcard.ge.trans (le_temperateMax_of_isTemperate (Fintype.card_fin n) htemp)

/-- Exact evaluation of `temperateMax` when `t ≤ n`:
`temperateMax n t = ∑ j ∈ range (t + 1), n.choose ((n - t) / 2 + j)`. -/
theorem temperateMax_eq_sum_choose {n t : ℕ} (ht : t ≤ n) :
    temperateMax n t = ∑ j ∈ range (t + 1), n.choose ((n - t) / 2 + j) := by
  refine le_antisymm ?_ ?_
  · rw [temperateMax_le_iff]
    intro ℱ hℱ
    simpa [Fintype.card_fin] using card_le_sum_choose_of_isTemperate
      (by simpa [Fintype.card_fin] using ht) hℱ
  · have htemp : IsTemperate (middleLayers (t + 1) (univ : Finset (Fin n))) t :=
      isTemperate_middleLayers t _
    have hle := le_temperateMax_of_isTemperate (Fintype.card_fin n) htemp
    rw [middleLayers_univ_eq_biUnion (by simpa [Fintype.card_fin] using ht), Fintype.card_fin,
      card_biUnion] at hle
    · refine le_trans ?_ hle
      refine le_of_eq (sum_congr rfl fun j _ ↦ ?_)
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      rw [mem_powersetCard_univ] at hA₁ hA₂
      omega

/-- **Maximum Size of a `t`-Temperate Family (`th:nintersecting`, `t ≤ n`)**: for `t ≤ n`, every
`t`-temperate family on `Fin n` has size at most `∑ j ∈ range (t + 1), n.choose ((n - t) / 2 + j)`,
attained by the middle `t + 1` layers, and `temperateMax n t` equals this sum. -/
theorem max_card_isTemperate_fin {n t : ℕ} (ht : t ≤ n) :
    (∀ ℱ : Finset (Finset (Fin n)), IsTemperate ℱ t →
        #ℱ ≤ ∑ j ∈ range (t + 1), n.choose ((n - t) / 2 + j)) ∧
      (let ℒ : Finset (Finset (Fin n)) :=
          (range (t + 1)).biUnion fun j ↦ (univ : Finset (Fin n)).powersetCard ((n - t) / 2 + j);
        IsTemperate ℒ t ∧ #ℒ = ∑ j ∈ range (t + 1), n.choose ((n - t) / 2 + j)) ∧
      temperateMax n t = ∑ j ∈ range (t + 1), n.choose ((n - t) / 2 + j) := by
  refine ⟨fun ℱ hℱ ↦ ?_, ?_, temperateMax_eq_sum_choose ht⟩
  · simpa [Fintype.card_fin] using
      card_le_sum_choose_of_isTemperate (by simpa [Fintype.card_fin] using ht) hℱ
  · dsimp only
    have hmid :
        ((range (t + 1)).biUnion fun j ↦
            (univ : Finset (Fin n)).powersetCard ((n - t) / 2 + j)) =
          middleLayers (t + 1) (univ : Finset (Fin n)) := by
      simpa [Fintype.card_fin] using
        (middleLayers_univ_eq_biUnion (α := Fin n) (by simpa [Fintype.card_fin] using ht)).symm
    refine ⟨hmid ▸ isTemperate_middleLayers t _, ?_⟩
    rw [card_biUnion]
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      rw [mem_powersetCard_univ] at hA₁ hA₂
      omega

/-- Beyond the `t ≤ n` regime, for every `n ≤ t` the full power set `univ` on `Fin n` is
`t`-temperate and `temperateMax n t = 2 ^ n`. -/
theorem temperateMax_eq_two_pow_of_le {n t : ℕ} (hnt : n ≤ t) :
    temperateMax n t = 2 ^ n := by
  refine le_antisymm ?_ ?_
  · rw [temperateMax_le_iff]
    intro ℱ _
    exact (card_le_univ ℱ).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
  · have htemp : IsTemperate (univ : Finset (Finset (Fin n))) t := by
      rw [isTemperate_iff]
      intro A _
      exact layerSubDeg_le_sum_choose_of_card_le univ
        (A.card_le_univ.trans (by rw [Fintype.card_fin]; exact hnt))
    have hcard : #(univ : Finset (Finset (Fin n))) = 2 ^ n := by
      rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    exact hcard ▸ le_temperateMax_of_isTemperate (Fintype.card_fin n) htemp

end ConditionalLubellAndExtremal

end Papers.arxiv_2406_18437
