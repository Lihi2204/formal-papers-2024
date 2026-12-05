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
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Papers.arxiv_2406_18437.Temperate

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chain Expectation Bound and Odd-$n$ Intersecting Temperate Maximum

This module formalizes the first half of Section 3 of Jan Petr and Pavel Turek, *Towards
odd-sunflowers: temperate families and lightnings* (`arXiv:2406.18437`,
`main.tex`, lines 131–145 and 269–319):

1. **Average chain-intersection bound**: for any `1`-temperate family `ℱ`
   with `∅ ∉ ℱ`, conditioning on `chainMax? ℱ f` yields the local bound
   `sum_filter_choose_inv_le_two`, its equality characterization `sum_filter_choose_inv_eq_two_iff`,
   the global chain expectation bound (`sum_numbering_card_prefixSubfamily_div_factorial_le_two`,
   `sum_card_slice_div_choose_le_two_of_isTemperate`), chain-maximal equality rigidity
   (`eq_of_isChainMaximal_of_isTemperate_sum_card_eq_two`), the bundled `Fin n` statement
   `chain_intersection_expectation_le_two_fin`, and a `Fin 3` sharpness witness showing `∅ ∉ ℱ` is
   necessary (`chain_expectation_gt_two_empty_witness_fin_three`).
2. **Complementary-layer intersecting bounds**:
   `card_slice_add_card_slice_compl_le_choose_of_intersecting`,
   `two_mul_card_slice_half_le_choose_of_intersecting`,
   `not_intersecting_powersetCard_of_two_mul_le`, `card_slice_lt_choose_of_intersecting`, and
   `card_slice_le_one_of_intersecting_one`.
3. **Odd-`n` intersecting `1`-temperate maximum**: for `1 ≤ k`
   and `|α| = 2 * k - 1`, `#ℱ ≤ (2 * k - 1).choose k + (2 * k - 1).choose (k + 1)`
   (`card_le_choose_add_choose_of_intersecting_isTemperate`), with the unconditional `2 * k + 1`
   form (`card_le_choose_add_choose_of_intersecting_isTemperate_odd`), upper-two-layer attainment
   (`isIntersecting_and_isTemperate_middle_layers`), exact `intersectingTemperateMax` evaluations
   (`intersectingTemperateMax_odd`, `intersectingTemperateMax_two_mul_add_one`), and `Fin` bundles
   (`odd_intersecting_temperate_max_fin`, `two_mul_add_one_intersecting_temperate_max_fin`).
4. **Classification on `|α| = 3` (`th:intersecting-class`, `k = 2` case)**:
   `isIntersecting_and_isTemperate_card_eq_iff_card_three`, `pairwise_ne_extremal_card_three`, and
   `fin_three_intersecting_temperate_extremal_iff`.

## Main declarations

- `sum_filter_choose_inv_le_two`, `sum_filter_choose_inv_eq_two_iff`,
  `sum_filter_chainMax?_card_prefixSubfamily`,
  `sum_numbering_card_prefixSubfamily_le_two_mul_factorial`,
  `sum_numbering_card_prefixSubfamily_div_factorial_le_two`,
  `sum_card_slice_div_choose_le_two_of_isTemperate`,
  `eq_of_isChainMaximal_of_isTemperate_sum_card_eq_two`,
  `chain_intersection_expectation_le_two_fin`,
  `chain_expectation_gt_two_empty_witness_fin_three`.
- `card_slice_add_card_slice_compl_le_choose_of_intersecting`,
  `two_mul_card_slice_half_le_choose_of_intersecting`,
  `not_intersecting_powersetCard_of_two_mul_le`, `card_slice_lt_choose_of_intersecting`,
  `card_slice_le_one_of_intersecting_one`.
- `card_le_choose_add_choose_of_intersecting_isTemperate`,
  `card_le_choose_add_choose_of_intersecting_isTemperate_odd`,
  `isIntersecting_and_isTemperate_middle_layers`, `intersectingTemperateMax_odd`,
  `intersectingTemperateMax_two_mul_add_one`, `odd_intersecting_temperate_max_fin`,
  `two_mul_add_one_intersecting_temperate_max_fin`.
- `isIntersecting_and_isTemperate_card_eq_iff_card_three`, `pairwise_ne_extremal_card_three`,
  `fin_three_intersecting_temperate_extremal_iff`.

## Source correspondence

From `main.tex` (`arXiv:2406.18437`):

- Section 3 (`lines 275–302`, ): `sum_filter_choose_inv_le_two`,
  `sum_filter_choose_inv_eq_two_iff`, `sum_card_slice_div_choose_le_two_of_isTemperate`,
  `eq_of_isChainMaximal_of_isTemperate_sum_card_eq_two`,
  `chain_intersection_expectation_le_two_fin`,
  `chain_expectation_gt_two_empty_witness_fin_three`.
- Section 3 (`line 312`, ):
  `card_slice_add_card_slice_compl_le_choose_of_intersecting`,
  `two_mul_card_slice_half_le_choose_of_intersecting`.
- Section 1 & Section 3 (`lines 134, 306–316`, ):
  `card_le_choose_add_choose_of_intersecting_isTemperate`, `intersectingTemperateMax_odd`,
  `odd_intersecting_temperate_max_fin`, `two_mul_add_one_intersecting_temperate_max_fin`.
- Section 1 & Section 3 (`lines 140–145, 320–327`,  at `n = 3`):
  `isIntersecting_and_isTemperate_card_eq_iff_card_three`, `pairwise_ne_extremal_card_three`,
  `fin_three_intersecting_temperate_extremal_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_18437

open Finset Nat PaperLib.Finset

/-! ### 1. Binomial helpers and average chain-intersection bound (`le:chain`) -/

section AverageChainBound

private lemma choose_symm_eq {n a b : ℕ} (h : a + b = n) : n.choose a = n.choose b := by
  subst h; rw [Nat.choose_symm_add]

private lemma choose_strictMono_le_half {a r s : ℕ} (hrs : r < s) (hs : s ≤ a / 2) :
    a.choose r < a.choose s := by
  have step : ∀ m, m < a / 2 → a.choose m < a.choose (m + 1) := fun m hm ↦
    Nat.lt_of_mul_lt_mul_right (by
      rw [Nat.choose_succ_right_eq a m]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega)) :
        a.choose m * (m + 1) < a.choose (m + 1) * (m + 1))
  induction hrs with
  | refl => exact step r (by omega)
  | @step m _ ih => exact (ih (by omega)).trans (step m (by omega))

private lemma choose_mono_le_half {a r s : ℕ} (hrs : r ≤ s) (hs : s ≤ a / 2) :
    a.choose r ≤ a.choose s := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · exact (choose_strictMono_le_half hlt hs).le

private lemma le_choose_of_one_le_lt {a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a) : a ≤ a.choose b := by
  rcases le_or_gt b (a / 2) with hle | hgt
  · exact (Nat.choose_one_right a).symm.trans_le (choose_mono_le_half hb1 hle)
  · rw [← Nat.choose_symm hba.le]
    exact (Nat.choose_one_right a).symm.trans_le (choose_mono_le_half (by omega) (by omega))

private lemma choose_eq_self_iff_of_one_le_lt {a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a) :
    a.choose b = a ↔ b = 1 ∨ b = a - 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne; push Not at hne
    rcases le_or_gt b (a / 2) with hle | hgt
    · exact ((Nat.choose_one_right a).symm.trans_lt
        (choose_strictMono_le_half (by omega) hle)).ne' heq
    · rw [← Nat.choose_symm hba.le] at heq
      exact ((Nat.choose_one_right a).symm.trans_lt
        (choose_strictMono_le_half (by omega) (by omega))).ne' heq
  · rintro (rfl | rfl) <;>
      simp [Nat.choose_one_right, choose_symm_eq (by omega : a - 1 + 1 = a)]

section LocalChainSum

variable {α : Type*} [DecidableEq α]

private lemma local_choose_inv_setup {ℱ : Finset (Finset α)} (hℱ : IsTemperate ℱ 1)
    (h0 : ∅ ∉ ℱ) {A : Finset α} (hA : A ∈ ℱ) :
    (0 : ℚ) < (#A : ℚ) ∧
      ((ℱ.filter (· ⊆ A)).erase A).card + 1 = layerSubDeg ℱ A ∧
      ((ℱ.filter (· ⊆ A)).erase A).card ≤ #A ∧
      (∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ =
        1 + ∑ B ∈ (ℱ.filter (· ⊆ A)).erase A, (((#A).choose #B : ℚ))⁻¹) ∧
      ∀ B ∈ (ℱ.filter (· ⊆ A)).erase A, (((#A).choose #B : ℚ))⁻¹ ≤ (#A : ℚ)⁻¹ := by
  have hA_in : A ∈ ℱ.filter (· ⊆ A) := mem_filter.mpr ⟨hA, Subset.rfl⟩
  have hA_rat : (0 : ℚ) < (#A : ℚ) := Nat.cast_pos.mpr
    (card_pos.mpr (nonempty_iff_ne_empty.mpr fun heq ↦ h0 (heq ▸ hA)))
  have := (by simpa [layerSubDeg_def] using isTemperate_one_iff.mp hℱ A hA :
    (ℱ.filter (· ⊆ A)).card ≤ #A + 1)
  have hS_card : ((ℱ.filter (· ⊆ A)).erase A).card + 1 = layerSubDeg ℱ A := by
    rw [layerSubDeg_def]; exact card_erase_add_one hA_in
  refine ⟨hA_rat, hS_card, by rw [layerSubDeg_def] at hS_card; omega,
    by rw [← sum_erase_add _ _ hA_in, Nat.choose_self, Nat.cast_one, inv_one, add_comm],
    fun B hB ↦ ?_⟩
  obtain ⟨hBA_ne, hB_mem⟩ := mem_erase.mp hB; obtain ⟨hBℱ, hBA⟩ := mem_filter.mp hB_mem
  exact inv_anti₀ hA_rat (Nat.cast_le.mpr (le_choose_of_one_le_lt
    (card_pos.mpr (nonempty_iff_ne_empty.mpr fun heq ↦ h0 (heq ▸ hBℱ)))
    (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBA_ne⟩))))

/-- Local chain-intersection bound for `1`-temperate families: for every `A ∈ ℱ` with `∅ ∉ ℱ`,
`∑ B ∈ ℱ.filter (· ⊆ A), (#A.choose #B : ℚ)⁻¹ ≤ 2`. -/
theorem sum_filter_choose_inv_le_two {ℱ : Finset (Finset α)} (hℱ : IsTemperate ℱ 1)
    (h0 : ∅ ∉ ℱ) {A : Finset α} (hA : A ∈ ℱ) :
    ∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ ≤ 2 := by
  obtain ⟨hA_rat, _, hS_le, hsplit, hterm⟩ := local_choose_inv_setup hℱ h0 hA
  have hsum_le : ∑ B ∈ (ℱ.filter (· ⊆ A)).erase A, (((#A).choose #B : ℚ))⁻¹ ≤
      (((ℱ.filter (· ⊆ A)).erase A).card : ℚ) * (#A : ℚ)⁻¹ := by
    simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm
  have hmul : (((ℱ.filter (· ⊆ A)).erase A).card : ℚ) * (#A : ℚ)⁻¹ ≤ (#A : ℚ) * (#A : ℚ)⁻¹ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_le) (inv_nonneg.mpr hA_rat.le)
  rw [mul_inv_cancel₀ hA_rat.ne'] at hmul; linarith

/-- Equality characterization in `sum_filter_choose_inv_le_two`. -/
theorem sum_filter_choose_inv_eq_two_iff {ℱ : Finset (Finset α)} (hℱ : IsTemperate ℱ 1)
    (h0 : ∅ ∉ ℱ) {A : Finset α} (hA : A ∈ ℱ) :
    ∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ = 2 ↔
      layerSubDeg ℱ A = #A + 1 ∧ ∀ B ∈ ℱ, B ⊂ A → #B = 1 ∨ #B = #A - 1 := by
  let S : Finset (Finset α) := (ℱ.filter (· ⊆ A)).erase A
  obtain ⟨hA_rat, hS_card, hS_le, hsplit, hterm⟩ := local_choose_inv_setup hℱ h0 hA
  have hsum_le : ∑ B ∈ S, (((#A).choose #B : ℚ))⁻¹ ≤ (#S : ℚ) * (#A : ℚ)⁻¹ := by
    simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm
  have hmul_le : (#S : ℚ) * (#A : ℚ)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_le) (inv_nonneg.mpr hA_rat.le)).trans_eq
      (mul_inv_cancel₀ hA_rat.ne')
  refine ⟨fun heq ↦ ?_, fun ⟨hdeg_eq, hall⟩ ↦ ?_⟩
  · have hsum_eq1 : ∑ B ∈ S, (((#A).choose #B : ℚ))⁻¹ = (#S : ℚ) * (#A : ℚ)⁻¹ := by linarith
    have hS_eq : #S = #A := by
      exact_mod_cast mul_right_cancel₀ (inv_ne_zero hA_rat.ne')
        ((by linarith : (#S : ℚ) * (#A : ℚ)⁻¹ = 1).trans (mul_inv_cancel₀ hA_rat.ne').symm)
    refine ⟨by dsimp only [S] at hS_eq; omega, fun B hB hBA ↦ ?_⟩
    have hBS : B ∈ S := mem_erase.mpr ⟨hBA.ne, mem_filter.mpr ⟨hB, hBA.subset⟩⟩
    have hB_eq : (((#A).choose #B : ℚ))⁻¹ = (#A : ℚ)⁻¹ := by
      by_contra hne
      have hlt := sum_lt_sum hterm ⟨B, hBS, lt_of_le_of_ne (hterm B hBS) hne⟩
      rw [sum_const, nsmul_eq_mul] at hlt; exact hlt.ne hsum_eq1
    have hB_pos : 1 ≤ #B := card_pos.mpr (nonempty_iff_ne_empty.mpr fun he ↦ h0 (he ▸ hB))
    exact (choose_eq_self_iff_of_one_le_lt hB_pos (card_lt_card hBA)).mp
      (by exact_mod_cast inv_injective hB_eq)
  · have hS_eq : #S = #A := by dsimp only [S]; omega
    have hterm_eq : ∀ B ∈ S, (((#A).choose #B : ℚ))⁻¹ = (#A : ℚ)⁻¹ := fun B hB ↦ by
      obtain ⟨hBA_ne, hB_mem⟩ := mem_erase.mp hB; obtain ⟨hBℱ, hBA⟩ := mem_filter.mp hB_mem
      have hss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBA_ne⟩
      have hB_pos : 1 ≤ #B := card_pos.mpr (nonempty_iff_ne_empty.mpr fun he ↦ h0 (he ▸ hBℱ))
      rw [(choose_eq_self_iff_of_one_le_lt hB_pos (card_lt_card hss)).mpr (hall B hBℱ hss)]
    rw [hsplit, sum_congr rfl hterm_eq, sum_const, nsmul_eq_mul, hS_eq, mul_inv_cancel₀ hA_rat.ne']
    norm_num

end LocalChainSum

section GlobalChainBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Conditional fiber prefix-size identity: summing `#(prefixSubfamily f ℱ)` over all numberings
`f` with `chainMax? ℱ f = some A` equals the fiber size times
`∑ B ∈ ℱ.filter (· ⊆ A), (#A.choose #B : ℚ)⁻¹`. -/
theorem sum_filter_chainMax?_card_prefixSubfamily {ℱ : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ ℱ) :
    (∑ f ∈ (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A),
        (#(prefixSubfamily f ℱ) : ℚ)) =
      (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) *
        ∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ := by
  let FA := (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)
  calc ∑ f ∈ FA, (#(prefixSubfamily f ℱ) : ℚ)
      = ∑ f ∈ FA, ∑ B ∈ ℱ.filter (· ⊆ A), if f.IsPrefix B then (1 : ℚ) else 0 :=
        sum_congr rfl fun f hf ↦ by
          rw [prefixSubfamily_eq_filter_subset_of_chainMax?_eq_some (mem_filter.mp hf).2,
            card_filter, Nat.cast_sum]; simp
    _ = ∑ B ∈ ℱ.filter (· ⊆ A), ((FA.filter (·.IsPrefix B)).card : ℚ) := by
        rw [sum_comm]; exact sum_congr rfl fun B _ ↦ by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ B ∈ ℱ.filter (· ⊆ A), (FA.card : ℚ) * (((#A).choose #B : ℚ))⁻¹ :=
        sum_congr rfl fun B hB ↦ by
          have hBA : B ⊆ A := (mem_filter.mp hB).2
          have hch_ne : ((#A).choose #B : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (card_le_card hBA)).ne'
          have hfilt : FA.filter (·.IsPrefix B) = (univ : Finset (Numbering α)).filter
              (fun f ↦ chainMax? ℱ f = some A ∧ f.IsPrefix B) := by ext f; simp [FA]
          have hid : ((FA.filter (·.IsPrefix B)).card : ℚ) * ((#A).choose #B : ℚ) =
              (FA.card : ℚ) := by
            rw [hfilt]; exact_mod_cast card_filter_chainMax?_and_isPrefix_mul_choose hA hBA
          rw [← mul_inv_cancel_right₀ hch_ne ((FA.filter (·.IsPrefix B)).card : ℚ), hid]
    _ = (FA.card : ℚ) * ∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ := (mul_sum _ _ _).symm

private lemma sum_prefixSubfamily_eq_and_le_two {ℱ : Finset (Finset α)} (hℱ : IsTemperate ℱ 1)
    (h0 : ∅ ∉ ℱ) :
    (∑ A ∈ ℱ, (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) *
        ∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ =
        ∑ f : Numbering α, (#(prefixSubfamily f ℱ) : ℚ)) ∧
      (∀ A ∈ ℱ, (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) *
        ∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ ≤
        (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) * 2) ∧
      (∑ A ∈ ℱ, (((univ : Finset (Numbering α)).filter
        (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) * 2 ≤ 2 * ((Fintype.card α)! : ℚ)) := by
  have hcard_le : ∑ A ∈ ℱ,
      ((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card ≤
        (Fintype.card α)! := by
    have hsum := sum_numbering_eq_sum_filter_chainMax? ℱ
      (fun f ↦ if (prefixSubfamily f ℱ).Nonempty then (1 : ℕ) else 0) (fun f hf ↦ by simp [hf])
    have hlhs : ∑ A ∈ ℱ, ∑ f ∈ (univ : Finset (Numbering α)).filter
          (fun f ↦ chainMax? ℱ f = some A),
          (if (prefixSubfamily f ℱ).Nonempty then (1 : ℕ) else 0) =
        ∑ A ∈ ℱ, ((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card :=
      sum_congr rfl fun A _ ↦ by
        have h1 : ∀ f ∈ (univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A),
            (if (prefixSubfamily f ℱ).Nonempty then (1 : ℕ) else 0) = 1 := fun f hf ↦ by
          have hcm := (chainMax?_eq_some_iff ℱ f A).mp (mem_filter.mp hf).2
          simp [show (prefixSubfamily f ℱ).Nonempty from
            ⟨A, mem_prefixSubfamily.mpr ⟨hcm.1, hcm.2.1⟩⟩]
        rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
    rw [← hlhs, ← hsum]
    exact (sum_le_sum (g := fun _ ↦ 1) fun f _ ↦ by split_ifs <;> omega).trans_eq (by simp)
  refine ⟨?_, fun A hA ↦ mul_le_mul_of_nonneg_left (sum_filter_choose_inv_le_two hℱ h0 hA)
    (Nat.cast_nonneg _), ?_⟩
  · rw [sum_numbering_eq_sum_filter_chainMax? ℱ (fun f ↦ (#(prefixSubfamily f ℱ) : ℚ))
      (fun f hf ↦ by simp [hf])]
    exact sum_congr rfl fun A hA ↦ (sum_filter_chainMax?_card_prefixSubfamily hA).symm
  · rw [← sum_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by norm_num)

/-- **Average Chain Intersection Bound (`le:chain`, factorial form)**. -/
theorem sum_numbering_card_prefixSubfamily_le_two_mul_factorial {ℱ : Finset (Finset α)}
    (hℱ : IsTemperate ℱ 1) (h0 : ∅ ∉ ℱ) :
    ∑ f : Numbering α, (#(prefixSubfamily f ℱ) : ℚ) ≤ 2 * ((Fintype.card α)! : ℚ) := by
  obtain ⟨hterm_eq, hle_each, hcap_le⟩ := sum_prefixSubfamily_eq_and_le_two hℱ h0
  exact hterm_eq.symm.trans_le ((sum_le_sum hle_each).trans hcap_le)

/-- **Average Chain Intersection Bound (`le:chain`, expectation form)**. -/
theorem sum_numbering_card_prefixSubfamily_div_factorial_le_two {ℱ : Finset (Finset α)}
    (hℱ : IsTemperate ℱ 1) (h0 : ∅ ∉ ℱ) :
    (∑ f : Numbering α, (#(prefixSubfamily f ℱ) : ℚ)) / ((Fintype.card α)! : ℚ) ≤ 2 :=
  (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
    (sum_numbering_card_prefixSubfamily_le_two_mul_factorial hℱ h0)

/-- **Average Chain Intersection Bound (`le:chain`, slice-density form)**. -/
theorem sum_card_slice_div_choose_le_two_of_isTemperate {ℱ : Finset (Finset α)}
    (hℱ : IsTemperate ℱ 1) (h0 : ∅ ∉ ℱ) :
    ∑ i ∈ range (Fintype.card α + 1), (#(ℱ # i) : ℚ) / ((Fintype.card α).choose i : ℚ) ≤ 2 := by
  rw [← sum_numbering_card_prefixSubfamily_div_factorial_eq_sum_slice ℱ]
  exact sum_numbering_card_prefixSubfamily_div_factorial_le_two hℱ h0

/-- **Chain-Maximal Equality Extraction (`le:chain`)**: when the slice-density sum equals `2`,
every chain-maximal `A` has `layerSubDeg ℱ A = #A + 1` and proper subsets in `ℱ` of size `1`
or `#A - 1`. -/
theorem eq_of_isChainMaximal_of_isTemperate_sum_card_eq_two {ℱ : Finset (Finset α)}
    (hℱ : IsTemperate ℱ 1) (h0 : ∅ ∉ ℱ)
    (hsum : ∑ i ∈ range (Fintype.card α + 1),
      (#(ℱ # i) : ℚ) / ((Fintype.card α).choose i : ℚ) = 2)
    {A : Finset α} (hcm : IsChainMaximal ℱ A) :
    layerSubDeg ℱ A = #A + 1 ∧ ∀ B ∈ ℱ, B ⊂ A → #B = 1 ∨ #B = #A - 1 := by
  have hfac_pos : (0 : ℚ) < ((Fintype.card α)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum_eq : ∑ f : Numbering α, (#(prefixSubfamily f ℱ) : ℚ) = 2 * ((Fintype.card α)! : ℚ) :=
    (div_eq_iff hfac_pos.ne').mp
      ((sum_numbering_card_prefixSubfamily_div_factorial_eq_sum_slice ℱ).trans hsum)
  obtain ⟨hterm_eq, hle_each, hcap_le⟩ := sum_prefixSubfamily_eq_and_le_two hℱ h0
  have hsum_cap_eq := le_antisymm (sum_le_sum hle_each)
    (hcap_le.trans_eq (hterm_eq.trans hnum_eq).symm)
  have hA_eq :
      (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) *
          ∑ B ∈ ℱ.filter (· ⊆ A), (((#A).choose #B : ℚ))⁻¹ =
        (((univ : Finset (Numbering α)).filter (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) * 2 := by
    by_contra hne
    exact (sum_lt_sum hle_each ⟨A, hcm.mem, lt_of_le_of_ne (hle_each A hcm.mem) hne⟩).ne
      hsum_cap_eq
  have hFA_pos : (0 : ℚ) < (((univ : Finset (Numbering α)).filter
      (fun f ↦ chainMax? ℱ f = some A)).card : ℚ) :=
    Nat.cast_pos.mpr (isChainMaximal_iff_card_chainMax?_pos.mp hcm)
  exact (sum_filter_choose_inv_eq_two_iff hℱ h0 hcm.mem).mp (mul_left_cancel₀ hFA_pos.ne' hA_eq)

end GlobalChainBound

/-- **Chain-intersection expectation bound on `Fin n` (`le:chain`)**: for any `1`-temperate family
`ℱ` on `Fin n` with `∅ ∉ ℱ`, the expected intersection size along a uniformly random numbering
equals the slice-density sum, is at most `2`, and when equal to `2` forces every chain-maximal `A`
to satisfy `layerSubDeg ℱ A = #A + 1` with all proper subsets of `A` in `ℱ` of size `1` or
`#A - 1`. -/
theorem chain_intersection_expectation_le_two_fin {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsTemperate ℱ 1) (h0 : ∅ ∉ ℱ) :
    ((∑ f : Numbering (Fin n), (#(prefixSubfamily f ℱ) : ℚ)) / (n ! : ℚ) =
        ∑ i ∈ range (n + 1), (#(ℱ # i) : ℚ) / (n.choose i : ℚ)) ∧
      (∑ f : Numbering (Fin n), (#(prefixSubfamily f ℱ) : ℚ)) / (n ! : ℚ) ≤ 2 ∧
      ((∑ f : Numbering (Fin n), (#(prefixSubfamily f ℱ) : ℚ)) / (n ! : ℚ) = 2 →
        ∀ {A : Finset (Fin n)}, IsChainMaximal ℱ A →
          layerSubDeg ℱ A = #A + 1 ∧ ∀ B ∈ ℱ, B ⊂ A → #B = 1 ∨ #B = #A - 1) := by
  have heq : (∑ f : Numbering (Fin n), (#(prefixSubfamily f ℱ) : ℚ)) / (n ! : ℚ) =
      ∑ i ∈ range (n + 1), (#(ℱ # i) : ℚ) / (n.choose i : ℚ) := by
    simpa [Fintype.card_fin] using sum_numbering_card_prefixSubfamily_div_factorial_eq_sum_slice ℱ
  have hle : (∑ f : Numbering (Fin n), (#(prefixSubfamily f ℱ) : ℚ)) / (n ! : ℚ) ≤ 2 := by
    simpa [Fintype.card_fin] using sum_numbering_card_prefixSubfamily_div_factorial_le_two hℱ h0
  refine ⟨heq, hle, fun htwo A hcm ↦ ?_⟩
  have hsum : ∑ i ∈ range (Fintype.card (Fin n) + 1),
      (#(ℱ # i) : ℚ) / ((Fintype.card (Fin n)).choose i : ℚ) = 2 := by
    simpa [Fintype.card_fin] using heq.symm.trans htwo
  exact eq_of_isChainMaximal_of_isTemperate_sum_card_eq_two hℱ h0 hsum hcm

/-- `[Nontrivial]` `Fin 3` sharpness witness for `∅ ∉ ℱ` in
`chain_intersection_expectation_le_two_fin`: `{∅, {0}, {0, 1}, {0, 2}, {1, 2}}` is `1`-temperate,
contains `∅`, and has chain expectation `7 / 3 > 2`. -/
theorem chain_expectation_gt_two_empty_witness_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ ℱ : Finset (Finset (Fin 3)), ∅ ∈ ℱ ∧ IsTemperate ℱ 1 ∧
        2 < (∑ f : Numbering (Fin 3), (#(prefixSubfamily f ℱ) : ℚ)) / ((3 : ℕ)! : ℚ) := by
  let ℱ : Finset (Finset (Fin 3)) := {∅, {0}, {0, 1}, {0, 2}, {1, 2}}
  have h03 : #(ℱ # 0) = 1 ∧ #(ℱ # 1) = 1 ∧ #(ℱ # 2) = 3 ∧ #(ℱ # 3) = 0 := by decide
  have hslice : ∑ i ∈ range (3 + 1),
      (#(ℱ # i) : ℚ) / ((3 : ℕ).choose i : ℚ) = 7 / 3 := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [h03.1, h03.2.1, h03.2.2.1, h03.2.2.2]
    norm_num
  have hexp : (∑ f : Numbering (Fin 3), (#(prefixSubfamily f ℱ) : ℚ)) / ((3 : ℕ)! : ℚ) =
      7 / 3 := by
    have h := sum_numbering_card_prefixSubfamily_div_factorial_eq_sum_slice ℱ
    simp only [Fintype.card_fin] at h
    exact h.trans hslice
  refine ⟨inferInstance, ℱ, by decide, by rw [isTemperate_iff_card_filter]; decide, ?_⟩
  rw [hexp]
  norm_num

end AverageChainBound

/-! ### 2. Complementary layer intersecting bounds (`eq:level bounds`) -/

section IntersectingLayerPairs

section FintypeLayers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Complementary-layer bound for intersecting families: `#(ℱ # r) + #(ℱ # (|α| - r)) ≤
|α|.choose r`. -/
theorem card_slice_add_card_slice_compl_le_choose_of_intersecting {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Intersecting) {r : ℕ} (hr : r ≤ Fintype.card α) :
    #(ℱ # r) + #(ℱ # (Fintype.card α - r)) ≤ (Fintype.card α).choose r := by
  let 𝒜 := ℱ # r; let ℬ := (ℱ # (Fintype.card α - r)).image compl
  have hdisj : Disjoint 𝒜 ℬ := Finset.disjoint_left.mpr fun A hA𝒜 hAℬ ↦ by
    obtain ⟨C, hC, hCA⟩ := mem_image.mp hAℬ
    exact hℱ.compl_notMem (mem_slice.mp hC).1 (hCA ▸ (mem_slice.mp hA𝒜).1)
  have hsub : 𝒜 ∪ ℬ ⊆ (univ : Finset α).powersetCard r := union_subset
    (fun A hA ↦ mem_powersetCard_univ.mpr (mem_slice.mp hA).2)
    (fun B hB ↦ by obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
                   rw [mem_powersetCard_univ, card_compl, (mem_slice.mp hC).2]; omega)
  calc #(ℱ # r) + #(ℱ # (Fintype.card α - r)) = #𝒜 + #ℬ := by
        rw [card_image_of_injective _ compl_injective]
    _ = #(𝒜 ∪ ℬ) := (card_union_of_disjoint hdisj).symm
    _ ≤ (Fintype.card α).choose r :=
        (card_le_card hsub).trans_eq (by rw [card_powersetCard, card_univ])

/-- Middle-layer intersecting bound on an even ground set `|α| = 2 * k`. -/
theorem two_mul_card_slice_half_le_choose_of_intersecting {ℱ : Finset (Finset α)} {k : ℕ}
    (hn : Fintype.card α = 2 * k) (hℱ : (ℱ : Set (Finset α)).Intersecting) :
    2 * #(ℱ # k) ≤ (2 * k).choose k := by
  have h := card_slice_add_card_slice_compl_le_choose_of_intersecting hℱ
    (by omega : k ≤ Fintype.card α)
  rw [hn, show 2 * k - k = k by omega, ← Nat.two_mul] at h; exact h

/-- A full `r`-uniform layer is never intersecting whenever `2 * r ≤ Fintype.card α`. -/
theorem not_intersecting_powersetCard_of_two_mul_le {r : ℕ} (hr : 2 * r ≤ Fintype.card α) :
    ¬ (((univ : Finset α).powersetCard r : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  intro hint
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by rw [card_univ]; omega : r ≤ #(univ : Finset α))
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (by rw [card_compl, hA]; omega : r ≤ #(Aᶜ))
  exact hint (mem_powersetCard_univ.mpr hA) (mem_powersetCard_univ.mpr hB)
    (disjoint_compl_right.mono_right hBA)

/-- Strict layer bound for intersecting families below or at the half-layer. -/
theorem card_slice_lt_choose_of_intersecting {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Intersecting) {r : ℕ} (hr : 2 * r ≤ Fintype.card α) :
    #(ℱ # r) < (Fintype.card α).choose r := by
  have hsub : ℱ # r ⊆ (univ : Finset α).powersetCard r := fun A hA ↦
    mem_powersetCard_univ.mpr (mem_slice.mp hA).2
  have hne : ℱ # r ≠ (univ : Finset α).powersetCard r := fun heq ↦
    not_intersecting_powersetCard_of_two_mul_le hr
      (heq ▸ hℱ.mono (coe_subset.mpr slice_subset) :
        (((univ : Finset α).powersetCard r : Finset (Finset α)) : Set (Finset α)).Intersecting)
  simpa [card_powersetCard, card_univ] using
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

end FintypeLayers

/-- An intersecting family contains at most one singleton. -/
theorem card_slice_le_one_of_intersecting_one {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Intersecting) : #(ℱ # 1) ≤ 1 := by
  by_contra hgt
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #(ℱ # 1))
  obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_slice.mp hA).2
  obtain ⟨b, rfl⟩ := card_eq_one.mp (mem_slice.mp hB).2
  exact hℱ (mem_slice.mp hA).1 (mem_slice.mp hB).1 (disjoint_singleton.mpr fun h ↦ hAB (by rw [h]))

end IntersectingLayerPairs

/-! ### 3. Odd-`n` extremal bound (`th:intersecting-odd`) and `Fin 3` classification -/

section OddExtremalAndFinThree

private lemma card_eq_sum_card_slice {α : Type*} [Fintype α] (ℱ : Finset (Finset α)) :
    #ℱ = ∑ i ∈ range (Fintype.card α + 1), #(ℱ # i) := by
  classical
  exact card_eq_sum_card_fiberwise (f := Finset.card)
    fun A _ ↦ mem_range_succ_iff.mpr A.card_le_univ

private lemma rat_odd_comb {C c s₁ s₂ : ℚ} (hC : C ≠ 0) (hc : c ≠ 0) :
    (C - c) * s₁ + c * (C * (s₁ / C + s₂ / c)) = (s₁ + s₂) * C := by
  calc (C - c) * s₁ + c * (C * (s₁ / C + s₂ / c))
      = (C - c) * s₁ + c * (C * (s₁ / C)) + C * (c * (s₂ / c)) := by ring
    _ = (s₁ + s₂) * C := by rw [mul_div_cancel₀ _ hC, mul_div_cancel₀ _ hc]; ring

private lemma choose_le_and_lt_odd_outside {k i : ℕ} (hk : 2 ≤ k) (hi : i ≤ 2 * k - 1)
    (hne1 : i ≠ k - 1) (hne2 : i ≠ k) :
    (2 * k - 1).choose i ≤ (2 * k - 1).choose (k + 1) ∧
      ((i ≠ k - 2 ∧ i ≠ k + 1) → (2 * k - 1).choose i < (2 * k - 1).choose (k + 1)) := by
  let n := 2 * k - 1
  have hsym_k1 : n.choose (k + 1) = n.choose (k - 2) := choose_symm_eq (by omega)
  rcases lt_or_ge i (k - 1) with hlt | hge
  · rw [hsym_k1]; rcases eq_or_lt_of_le (by omega : i ≤ k - 2) with rfl | hlt2
    · exact ⟨le_rfl, fun h ↦ absurd rfl h.1⟩
    · have hc := choose_strictMono_le_half (a := n) hlt2 (by omega); exact ⟨hc.le, fun _ ↦ hc⟩
  · rw [← Nat.choose_symm hi, ← Nat.choose_symm (by omega : k + 1 ≤ n)]
    rcases eq_or_lt_of_le (by omega : n - i ≤ n - (k + 1)) with heq | hlt2
    · rw [heq]; exact ⟨le_rfl, fun h ↦ absurd (by omega) h.2⟩
    · have hc := choose_strictMono_le_half (a := n) hlt2 (by omega); exact ⟨hc.le, fun _ ↦ hc⟩

/-- Bundled slice-density and complementary-layer inequalities for odd `n = 2 * k - 1` (`2 ≤ k`).
-/
theorem odd_two_le_bounds {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hn : Fintype.card α = 2 * k - 1) (hk : 2 ≤ k)
    (h_int : (ℱ : Set (Finset α)).Intersecting) (h_temp : IsTemperate ℱ 1) :
    ((2 * k - 1).choose (k + 1) : ℚ) < ((2 * k - 1).choose k : ℚ) ∧
      #ℱ = #(ℱ # (k - 1)) + #(ℱ # k) + ∑ i ∈ range (2 * k) \ {k - 1, k}, #(ℱ # i) ∧
      #(ℱ # (k - 1)) + #(ℱ # k) ≤ (2 * k - 1).choose k ∧
      ((∑ i ∈ range (2 * k) \ {k - 1, k}, #(ℱ # i) : ℕ) : ℚ) /
        ((2 * k - 1).choose (k + 1) : ℚ) ≤
        ∑ i ∈ range (2 * k) \ {k - 1, k}, (#(ℱ # i) : ℚ) / ((2 * k - 1).choose i : ℚ) ∧
      ((#(ℱ # (k - 1)) + #(ℱ # k) : ℕ) : ℚ) / ((2 * k - 1).choose k : ℚ) +
        ∑ i ∈ range (2 * k) \ {k - 1, k}, (#(ℱ # i) : ℚ) / ((2 * k - 1).choose i : ℚ) ≤ 2 := by
  have hc_lt_C : ((2 * k - 1).choose (k + 1) : ℚ) < ((2 * k - 1).choose k : ℚ) := by
    exact_mod_cast (by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k - 1),
        ← Nat.choose_symm (by omega : k ≤ 2 * k - 1)]
      exact choose_strictMono_le_half (a := 2 * k - 1) (by omega) (by omega) :
        (2 * k - 1).choose (k + 1) < (2 * k - 1).choose k)
  have hmid_sub : ({k - 1, k} : Finset ℕ) ⊆ range (2 * k) := fun i hi ↦ by
    simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; rcases hi with rfl | rfl <;> omega
  have hcard_split : #ℱ = #(ℱ # (k - 1)) + #(ℱ # k) +
      ∑ i ∈ range (2 * k) \ {k - 1, k}, #(ℱ # i) := by
    rw [card_eq_sum_card_slice ℱ, hn, show 2 * k - 1 + 1 = 2 * k by omega, ← sum_sdiff hmid_sub,
      sum_pair (by omega : k - 1 ≠ k), add_comm]
  have hS_mid_le : #(ℱ # (k - 1)) + #(ℱ # k) ≤ (2 * k - 1).choose k := by
    have := card_slice_add_card_slice_compl_le_choose_of_intersecting h_int
      (by rw [hn]; omega : k ≤ Fintype.card α)
    rw [hn, show 2 * k - 1 - k = k - 1 by omega] at this; omega
  have hlym := sum_card_slice_div_choose_le_two_of_isTemperate h_temp h_int.bot_notMem
  rw [hn, show 2 * k - 1 + 1 = 2 * k by omega, ← sum_sdiff hmid_sub,
    sum_pair (by omega : k - 1 ≠ k), choose_symm_eq (by omega : (k - 1) + k = 2 * k - 1)] at hlym
  have hlym' : ((#(ℱ # (k - 1)) + #(ℱ # k) : ℕ) : ℚ) / ((2 * k - 1).choose k : ℚ) +
      ∑ i ∈ range (2 * k) \ {k - 1, k}, (#(ℱ # i) : ℚ) / ((2 * k - 1).choose i : ℚ) ≤ 2 := by
    rw [← add_div, ← Nat.cast_add, add_comm] at hlym; exact hlym
  have hout_le : ((∑ i ∈ range (2 * k) \ {k - 1, k}, #(ℱ # i) : ℕ) : ℚ) /
        ((2 * k - 1).choose (k + 1) : ℚ) ≤
      ∑ i ∈ range (2 * k) \ {k - 1, k}, (#(ℱ # i) : ℚ) / ((2 * k - 1).choose i : ℚ) := by
    rw [Nat.cast_sum, sum_div]; refine sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ 2 * k - 1 := by have := mem_range.mp (sdiff_subset hi); omega
    have hne12 : i ≠ k - 1 ∧ i ≠ k := by simpa using (mem_sdiff.mp hi).2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.choose_pos hi_le))
      (Nat.cast_le.mpr (choose_le_and_lt_odd_outside hk hi_le hne12.1 hne12.2).1)
  exact ⟨hc_lt_C, hcard_split, hS_mid_le, hout_le, hlym'⟩

/-- **Petr–Turek Odd-`n` Intersecting Temperate Upper Bound (`th:intersecting-odd`)**. -/
theorem card_le_choose_add_choose_of_intersecting_isTemperate {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} (hn : Fintype.card α = 2 * k - 1)
    (hk : 1 ≤ k) (hℱ_int : (ℱ : Set (Finset α)).Intersecting) (hℱ_temp : IsTemperate ℱ 1) :
    #ℱ ≤ (2 * k - 1).choose k + (2 * k - 1).choose (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact ((card_le_card fun A hA ↦ mem_singleton.mpr (eq_univ_of_card A (by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr (hℱ_int.ne_bot hA))
      have := (by simpa [hn] using A.card_le_univ : #A ≤ 1); rw [hn]; omega))).trans (by simp))
  · obtain ⟨hc_lt_C, hcard_split, hS_mid_le, hout_le, hlym'⟩ :=
      odd_two_le_bounds hn hk2 hℱ_int hℱ_temp
    have hc_pos : (0 : ℚ) < ((2 * k - 1).choose (k + 1) : ℚ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hC_pos := hc_pos.trans hc_lt_C
    have hid := rat_odd_comb hC_pos.ne' hc_pos.ne' (s₁ := (#(ℱ # (k - 1)) + #(ℱ # k) : ℕ))
      (s₂ := (∑ i ∈ range (2 * k) \ {k - 1, k}, #(ℱ # i) : ℕ))
    rw [← Nat.cast_add, ← hcard_split] at hid
    have := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_mid_le) (sub_nonneg.mpr hc_lt_C.le)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith :
      ((#(ℱ # (k - 1)) + #(ℱ # k) : ℕ) : ℚ) / ((2 * k - 1).choose k : ℚ) +
        ((∑ i ∈ range (2 * k) \ {k - 1, k}, #(ℱ # i) : ℕ) : ℚ) /
          ((2 * k - 1).choose (k + 1) : ℚ) ≤ 2) hC_pos.le) hc_pos.le
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (#ℱ : ℚ) * ((2 * k - 1).choose k : ℚ) ≤
      (((2 * k - 1).choose k : ℚ) + ((2 * k - 1).choose (k + 1) : ℚ)) *
        ((2 * k - 1).choose k : ℚ)) hC_pos

/-- Unconditional `2 * k + 1` variant of the odd-`n` intersecting temperate upper bound. -/
theorem card_le_choose_add_choose_of_intersecting_isTemperate_odd {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} (hn : Fintype.card α = 2 * k + 1)
    (hℱ_int : (ℱ : Set (Finset α)).Intersecting) (hℱ_temp : IsTemperate ℱ 1) :
    #ℱ ≤ (2 * k + 1).choose (k + 1) + (2 * k + 1).choose (k + 2) := by
  have hn' : Fintype.card α = 2 * (k + 1) - 1 := by omega
  simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
    card_le_choose_add_choose_of_intersecting_isTemperate hn' (Nat.succ_pos k) hℱ_int hℱ_temp

/-- Upper two middle layers on odd ground type `α` of size `2 * k - 1` (`1 ≤ k`). -/
theorem isIntersecting_and_isTemperate_middle_layers {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : Fintype.card α = 2 * k - 1) (hk : 1 ≤ k) :
    let ℳ : Finset (Finset α) :=
      (univ : Finset α).powersetCard k ∪ (univ : Finset α).powersetCard (k + 1)
    (ℳ : Set (Finset α)).Intersecting ∧ IsTemperate ℳ 1 ∧
      #ℳ = (2 * k - 1).choose k + (2 * k - 1).choose (k + 1) := by
  intro ℳ
  have hdisj : Disjoint ((univ : Finset α).powersetCard k)
      ((univ : Finset α).powersetCard (k + 1)) := by
    rw [Finset.disjoint_left]; intro A hA1 hA2
    rw [mem_powersetCard_univ] at hA1 hA2; omega
  refine ⟨fun A hA B hB hdisjAB ↦ ?_, isTemperate_of_card_mem_Icc (l := k) fun A hA ↦ ?_, ?_⟩
  · rcases mem_union.mp (mem_coe.mp hA) with hAk | hAk <;>
      rcases mem_union.mp (mem_coe.mp hB) with hBk | hBk <;>
      · rw [mem_powersetCard_univ] at hAk hBk
        have hcard_le := (A ∪ B).card_le_univ
        rw [card_union_of_disjoint hdisjAB, hn] at hcard_le; omega
  · rcases mem_union.mp hA with hAk | hAk <;> rw [mem_powersetCard_univ] at hAk <;> omega
  · rw [card_union_of_disjoint hdisj, card_powersetCard, card_powersetCard, card_univ, hn]

/-- Exact evaluation of `intersectingTemperateMax` at `2 * k - 1` (`1 ≤ k`). -/
theorem intersectingTemperateMax_odd {k : ℕ} (hk : 1 ≤ k) :
    intersectingTemperateMax (2 * k - 1) =
      (2 * k - 1).choose k + (2 * k - 1).choose (k + 1) := by
  refine le_antisymm ?_ ?_
  · rw [intersectingTemperateMax_le_iff]; intro ℱ h_int h_temp
    exact card_le_choose_add_choose_of_intersecting_isTemperate (Fintype.card_fin _) hk h_int h_temp
  · obtain ⟨h_int, h_temp, hcard⟩ :=
      isIntersecting_and_isTemperate_middle_layers (α := Fin (2 * k - 1)) (Fintype.card_fin _) hk
    exact hcard.ge.trans (le_intersectingTemperateMax_of_intersecting_isTemperate
      (Fintype.card_fin _) h_int h_temp)

/-- Exact evaluation of `intersectingTemperateMax` at `2 * k + 1`. -/
theorem intersectingTemperateMax_two_mul_add_one (k : ℕ) :
    intersectingTemperateMax (2 * k + 1) =
      (2 * k + 1).choose (k + 1) + (2 * k + 1).choose (k + 2) := by
  simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
    intersectingTemperateMax_odd (Nat.succ_pos k)

/-- **Odd-`n` intersecting `1`-temperate maximum on `Fin (2 * k - 1)` (`1 ≤ k`)**: bundles the
universal upper bound, attainment by the upper two middle layers, and exact evaluation of
`intersectingTemperateMax (2 * k - 1)`. -/
theorem odd_intersecting_temperate_max_fin {k : ℕ} (hk : 1 ≤ k) :
    (∀ ℱ : Finset (Finset (Fin (2 * k - 1))),
      (ℱ : Set (Finset (Fin (2 * k - 1)))).Intersecting → IsTemperate ℱ 1 →
        #ℱ ≤ (2 * k - 1).choose k + (2 * k - 1).choose (k + 1)) ∧
      (let ℳ : Finset (Finset (Fin (2 * k - 1))) :=
        (univ : Finset (Fin (2 * k - 1))).powersetCard k ∪
          (univ : Finset (Fin (2 * k - 1))).powersetCard (k + 1)
      (ℳ : Set (Finset (Fin (2 * k - 1)))).Intersecting ∧ IsTemperate ℳ 1 ∧
        #ℳ = (2 * k - 1).choose k + (2 * k - 1).choose (k + 1)) ∧
      intersectingTemperateMax (2 * k - 1) =
        (2 * k - 1).choose k + (2 * k - 1).choose (k + 1) :=
  ⟨fun _ h_int h_temp ↦
    card_le_choose_add_choose_of_intersecting_isTemperate (Fintype.card_fin _) hk h_int h_temp,
    isIntersecting_and_isTemperate_middle_layers (Fintype.card_fin _) hk,
    intersectingTemperateMax_odd hk⟩

/-- Unconditional `2 * k + 1` variant of `odd_intersecting_temperate_max_fin`. -/
theorem two_mul_add_one_intersecting_temperate_max_fin (k : ℕ) :
    (∀ ℱ : Finset (Finset (Fin (2 * k + 1))),
      (ℱ : Set (Finset (Fin (2 * k + 1)))).Intersecting → IsTemperate ℱ 1 →
        #ℱ ≤ (2 * k + 1).choose (k + 1) + (2 * k + 1).choose (k + 2)) ∧
      (let ℳ : Finset (Finset (Fin (2 * k + 1))) :=
        (univ : Finset (Fin (2 * k + 1))).powersetCard (k + 1) ∪
          (univ : Finset (Fin (2 * k + 1))).powersetCard (k + 2)
      (ℳ : Set (Finset (Fin (2 * k + 1)))).Intersecting ∧ IsTemperate ℳ 1 ∧
        #ℳ = (2 * k + 1).choose (k + 1) + (2 * k + 1).choose (k + 2)) ∧
      intersectingTemperateMax (2 * k + 1) =
        (2 * k + 1).choose (k + 1) + (2 * k + 1).choose (k + 2) := by
  have hmid := isIntersecting_and_isTemperate_middle_layers (α := Fin (2 * k + 1)) (k := k + 1)
    (by rw [Fintype.card_fin]; omega) (Nat.succ_pos k)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hmid
  exact ⟨fun _ h_int h_temp ↦
    card_le_choose_add_choose_of_intersecting_isTemperate_odd (Fintype.card_fin _) h_int h_temp,
    hmid, intersectingTemperateMax_two_mul_add_one k⟩

private lemma card_filter_mem_eq_pow {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    ((univ : Finset α).powerset.filter (i ∈ ·)).card = 2 ^ (Fintype.card α - 1) := by
  have hbij : ((univ : Finset α).powerset.filter (i ∈ ·)).card = #((univ.erase i).powerset) :=
    card_bij (fun A _ ↦ A.erase i)
      (fun A _ ↦ by rw [mem_powerset, subset_erase]; exact ⟨subset_univ _, notMem_erase i A⟩)
      (fun A₁ hA₁ A₂ hA₂ heq ↦ by
        rw [← insert_erase (mem_filter.mp hA₁).2, heq, insert_erase (mem_filter.mp hA₂).2])
      (fun B hB ↦ by
        rw [mem_powerset, subset_erase] at hB
        exact ⟨insert i B, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_insert_self i B⟩,
          erase_insert hB.2⟩)
  rw [hbij, card_powerset, card_erase_of_mem (mem_univ i), card_univ]

/-- Full classification of extremal intersecting `1`-temperate families on `|α| = 3`. -/
theorem isIntersecting_and_isTemperate_card_eq_iff_card_three {α : Type*} [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 3) {ℱ : Finset (Finset α)} :
    (ℱ : Set (Finset α)).Intersecting ∧ IsTemperate ℱ 1 ∧ #ℱ = 4 ↔
      ℱ = (univ : Finset α).powersetCard 2 ∪ (univ : Finset α).powersetCard 3 ∨
        ∃ i : α, ℱ = (univ : Finset α).powerset.filter (i ∈ ·) := by
  constructor
  · rintro ⟨h_int, _, hcard⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (card_slice_le_one_of_intersecting_one h_int) with
      h0 | h1
    · have hsub : ℱ ⊆ (univ : Finset α).powersetCard 2 ∪ (univ : Finset α).powersetCard 3 :=
        fun A hA ↦ by
          have : #A ≠ 0 := fun h ↦ h_int.ne_bot hA (card_eq_zero.mp h)
          have : #A ≠ 1 := fun h ↦ by
            have : 0 < #(ℱ # 1) := card_pos.mpr ⟨A, mem_slice.mpr ⟨hA, h⟩⟩; omega
          have : #A ≤ 3 := hα ▸ A.card_le_univ
          rw [mem_union, mem_powersetCard_univ, mem_powersetCard_univ]; omega
      obtain ⟨_, _, hmid_card⟩ :=
        isIntersecting_and_isTemperate_middle_layers (k := 2) hα (by omega)
      exact Or.inl (eq_of_subset_of_card_le hsub (by rw [hmid_card, hcard]; decide))
    · obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < #(ℱ # 1))
      obtain ⟨hAℱ, hA1⟩ := mem_slice.mp hA; obtain ⟨i, rfl⟩ := card_eq_one.mp hA1
      have hsub : ℱ ⊆ (univ : Finset α).powerset.filter (i ∈ ·) := fun B hB ↦
        mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B), by
          by_contra hiB; exact h_int hAℱ hB (disjoint_singleton_left.mpr hiB)⟩
      exact Or.inr ⟨i, eq_of_subset_of_card_le hsub
        (by rw [card_filter_mem_eq_pow i, hα, hcard]; norm_num)⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · obtain ⟨h_int, h_temp, hcard⟩ :=
        isIntersecting_and_isTemperate_middle_layers (k := 2) hα (by omega)
      exact ⟨h_int, h_temp, by rw [hcard]; decide⟩
    · refine ⟨fun A hA B hB hdisj ↦ disjoint_left.mp hdisj
        (mem_filter.mp (mem_coe.mp hA)).2 (mem_filter.mp (mem_coe.mp hB)).2, ?_,
        by rw [card_filter_mem_eq_pow i, hα]; norm_num⟩
      rw [isTemperate_one_iff]; intro A hA
      have hA_le : #A ≤ 3 := hα ▸ A.card_le_univ; have hiA : i ∈ A := (mem_filter.mp hA).2
      have hsub : ((univ : Finset α).powerset.filter (i ∈ ·)).filter (· ⊆ A) ⊆
          (A.erase i).powerset.image (insert i) := fun B hB ↦ by
        obtain ⟨hBi, hBA⟩ := mem_filter.mp hB
        exact mem_image.mpr ⟨B.erase i, mem_powerset.mpr (erase_subset_erase i hBA),
          insert_erase (mem_filter.mp hBi).2⟩
      have hle_pow := (card_le_card hsub).trans
        (card_image_le.trans (by rw [card_powerset, card_erase_of_mem hiA]))
      have : 1 ≤ #A := card_pos.mpr ⟨i, hiA⟩; rw [layerSubDeg_def]
      rcases (by omega : #A = 1 ∨ #A = 2 ∨ #A = 3) with h | h | h <;>
        { rw [h] at hle_pow ⊢; exact hle_pow.trans (by decide) }

/-- Pairwise distinctness of the four extremal intersecting `1`-temperate families on `|α| = 3`. -/
theorem pairwise_ne_extremal_card_three {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) :
    (∀ i : α, (univ : Finset α).powersetCard 2 ∪ (univ : Finset α).powersetCard 3 ≠
        (univ : Finset α).powerset.filter (i ∈ ·)) ∧
      Pairwise (fun i j : α ↦ (univ : Finset α).powerset.filter (i ∈ ·) ≠
        (univ : Finset α).powerset.filter (j ∈ ·)) ∧
      ({(univ : Finset α).powersetCard 2 ∪ (univ : Finset α).powersetCard 3} ∪
        (univ : Finset α).image (fun i ↦ (univ : Finset α).powerset.filter (i ∈ ·))).card = 4 := by
  let ℳ := (univ : Finset α).powersetCard 2 ∪ (univ : Finset α).powersetCard 3
  let 𝒮 : α → Finset (Finset α) := fun i ↦ (univ : Finset α).powerset.filter (i ∈ ·)
  have h1 : ∀ i : α, ℳ ≠ 𝒮 i := fun i heq ↦ by
    have hm : ({i} : Finset α) ∈ 𝒮 i := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by simp⟩
    rw [← heq, mem_union, mem_powersetCard_univ, mem_powersetCard_univ] at hm; simp at hm
  have h2 : Pairwise (fun i j : α ↦ 𝒮 i ≠ 𝒮 j) := fun i j hij heq ↦ by
    have hm : ({i} : Finset α) ∈ 𝒮 i := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by simp⟩
    rw [heq, mem_filter] at hm; exact hij (mem_singleton.mp hm.2).symm
  have hnot : ℳ ∉ (univ : Finset α).image 𝒮 := fun h ↦ by
    obtain ⟨i, _, hi⟩ := mem_image.mp h; exact h1 i hi.symm
  exact ⟨h1, h2, by rw [← insert_eq, card_insert_of_notMem hnot,
    card_image_of_injOn (fun i _ j _ heq ↦ by by_contra hij; exact h2 hij heq),
    card_univ, hα]⟩

/-- **Classification on `Fin 3` (`k = 2`)**: an intersecting `1`-temperate family on `Fin 3` attains
`intersectingTemperateMax 3` iff it is either the upper two middle layers or one of the three
element-generated stars, forming exactly four distinct extremal families. -/
theorem fin_three_intersecting_temperate_extremal_iff :
    (∀ ℱ : Finset (Finset (Fin 3)),
      (ℱ : Set (Finset (Fin 3))).Intersecting ∧ IsTemperate ℱ 1 ∧
          #ℱ = intersectingTemperateMax 3 ↔
        ℱ = (univ : Finset (Fin 3)).powersetCard 2 ∪ (univ : Finset (Fin 3)).powersetCard 3 ∨
          ∃ i : Fin 3, ℱ = (univ : Finset (Fin 3)).powerset.filter (i ∈ ·)) ∧
      ({(univ : Finset (Fin 3)).powersetCard 2 ∪ (univ : Finset (Fin 3)).powersetCard 3} ∪
        (univ : Finset (Fin 3)).image
          (fun i ↦ (univ : Finset (Fin 3)).powerset.filter (i ∈ ·))).card = 4 := by
  have hmax : intersectingTemperateMax 3 = 4 := by
    rw [show (3 : ℕ) = 2 * 2 - 1 by decide, intersectingTemperateMax_odd (by decide)]
    decide
  refine ⟨fun ℱ ↦ ?_, (pairwise_ne_extremal_card_three (Fintype.card_fin 3)).2.2⟩
  rw [hmax]
  exact isIntersecting_and_isTemperate_card_eq_iff_card_three (Fintype.card_fin 3)

end OddExtremalAndFinThree

end Papers.arxiv_2406_18437
