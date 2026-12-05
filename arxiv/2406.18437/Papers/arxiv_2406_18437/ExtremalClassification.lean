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

public import Papers.arxiv_2406_18437.ExtremalTemperate

import PaperLib.Combinatorics.SetFamily.Sperner
import Mathlib.Data.Nat.Choose.Sum

/-!
# Extremal Classification for $t$-Temperate Set Families

This module formalizes the equality classification of extremal `t`-temperate families from
Section 2 of Jan Petr and Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings*
(`arXiv:2406.18437`, `main.tex`, lines 116–129 and 243–267):

1. **Even-parity uniqueness**: when `t ≤ |α|` and `t ≡ |α| [MOD 2]`,
   a `t`-temperate family attains `temperateMax |α| t` iff it equals the middle `t + 1` layers
   (`isTemperate_and_card_eq_iff_even`, `isTemperate_extremal_iff_even_fin`).
2. **Boundary `t + 1 = |α|`**: when `t + 1 = |α|`, a family is
   `t`-temperate of size `temperateMax |α| t = 2 ^ |α| - 1` iff `#ℱ = 2 ^ |α| - 1`
   (`isTemperate_and_card_eq_iff_pred`, `temperateMax_pred_fin`,
   `isTemperate_extremal_iff_pred_fin`, `isTemperate_extremal_of_card_eq_pred_fin`).
3. **Mismatched-parity interior two-family classification**: when
   `¬ t ≡ |α| [MOD 2]` and `t + 1 < |α|`, Johnson-walk propagation across the upper layer
   (`#A = (|α| + t + 1) / 2`) proves that a `t`-temperate family attains `temperateMax |α| t`
   iff it equals one of the two consecutive `(t + 1)`-layer middle unions
   (`isTemperate_and_card_eq_iff_odd_not_pred`, `isTemperate_extremal_iff_odd_not_pred_fin`).
4. **Concrete `Fin 4` witnesses**: `exists_extremalTemperate_witnesses_fin_four` verifies
   non-vacuity and sharpness across `ob:weight`, `th:nintersecting`, and all three branches of
   `th:nintersecting-class`.

## Main declarations

- `exists_numbering_isPrefix_pair_of_card_sdiff_eq_one`, `isTemperate_and_card_eq_iff_even`,
  `isTemperate_and_card_eq_iff_pred`, `isTemperate_and_card_eq_iff_odd_not_pred`.
- `isTemperate_extremal_iff_even_fin`, `temperateMax_pred_fin`,
  `isTemperate_extremal_iff_pred_fin`, `isTemperate_extremal_of_card_eq_pred_fin`,
  `isTemperate_extremal_iff_odd_not_pred_fin`.
- `exists_extremalTemperate_witnesses_fin_four`.

## Source correspondence

From `main.tex` (`arXiv:2406.18437`):

- Section 1 & Section 2 (`lines 116–129, 243–267`, ):
  -  (`line 121`): `isTemperate_and_card_eq_iff_even`,
    `isTemperate_extremal_iff_even_fin`.
  -  (`line 124`): `isTemperate_and_card_eq_iff_pred`,
    `temperateMax_pred_fin`, `isTemperate_extremal_iff_pred_fin`,
    `isTemperate_extremal_of_card_eq_pred_fin`.
  -  (`line 127`): `isTemperate_and_card_eq_iff_odd_not_pred`,
    `isTemperate_extremal_iff_odd_not_pred_fin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_18437

open Finset Nat PaperLib.Finset

/-! ### 1. General classification on finite types -/

section EqualityClassification

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Prefix-pair numbering helper: whenever `B ⊂ A'` with `#A' = #B + 1`, there exists a numbering
`f : Numbering α` having both `B` and `A'` as prefixes. -/
theorem exists_numbering_isPrefix_pair_of_card_sdiff_eq_one
    {B A' : Finset α} (hBA : B ⊂ A') (hcard : #A' = #B + 1) :
    ∃ f : Numbering α, f.IsPrefix B ∧ f.IsPrefix A' := by
  classical
  obtain ⟨x, _, hEq⟩ := exists_eq_insert_iff.mpr ⟨hBA.subset, by omega⟩
  have hpos : 0 < ((Numbering.prefixed (insert x B)).filter (·.IsPrefix B)).card := by
    rw [card_prefixed_filter_isPrefix_of_subset (subset_insert x B)]
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)
  obtain ⟨f, hf⟩ := card_pos.mp hpos
  rw [mem_filter, Numbering.mem_prefixed] at hf
  exact ⟨f, hf.2, hEq ▸ hf.1⟩

omit [Fintype α] [DecidableEq α] in
private lemma exists_maximal_superset {ℱ : Finset (Finset α)} {X : Finset α} (hX : X ∈ ℱ) :
    ∃ A ∈ ℱ, X ⊆ A ∧ Maximal (· ∈ ℱ) A := by
  classical
  let supX := ℱ.filter (X ⊆ ·)
  have hsupX_ne : supX.Nonempty := ⟨X, mem_filter.mpr ⟨hX, Subset.rfl⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := exists_max_image supX Finset.card hsupX_ne
  have hAX : X ⊆ A := (mem_filter.mp hA_mem).2
  have hAℱ : A ∈ ℱ := (mem_filter.mp hA_mem).1
  exact ⟨A, hAℱ, hAX, ⟨hAℱ, fun D hD hAD ↦
    (eq_of_subset_of_card_le hAD (hA_max D (mem_filter.mpr ⟨hD, hAX.trans hAD⟩))).ge⟩⟩

/-- **Even-Parity Extremal Classification (`th:nintersecting-class`, part (a))**: when `t ≤ |α|`
and `t ≡ |α| [MOD 2]`, a `t`-temperate family `ℱ` attains
`#ℱ = ∑ r ∈ middleLayerIndices |α| (t + 1), |α|.choose r` iff `ℱ = middleLayers (t + 1) univ`. -/
theorem isTemperate_and_card_eq_iff_even {ℱ : Finset (Finset α)} {t : ℕ}
    (ht : t ≤ Fintype.card α) (heven : t ≡ Fintype.card α [MOD 2]) :
    IsTemperate ℱ t ∧
        #ℱ = ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r ↔
      ℱ = middleLayers (t + 1) univ := by
  let n := Fintype.card α
  constructor
  · rintro ⟨hℱ, hcard⟩
    rcases eq_or_lt_of_le ht with rfl | htn
    · have hM : ∑ r ∈ middleLayerIndices (Fintype.card α) (Fintype.card α + 1),
          (Fintype.card α).choose r = 2 ^ Fintype.card α := by
        have hidx : middleLayerIndices (Fintype.card α) (Fintype.card α + 1) =
            range (Fintype.card α + 1) := by
          ext r; rw [mem_middleLayerIndices, mem_range, min_eq_right le_rfl,
            Nat.sub_self, Nat.zero_div, zero_add]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le r, h⟩⟩
        rw [hidx, Nat.sum_range_choose]
      have hcard_univ : #ℱ = #(univ : Finset (Finset α)) := by
        rw [card_univ, Fintype.card_finset, hcard, hM]
      have hmid_univ : middleLayers (Fintype.card α + 1) (univ : Finset α) = univ :=
        eq_univ_of_card _ (by rw [card_middleLayers_univ, hM, Fintype.card_finset])
      exact (eq_univ_of_card ℱ hcard_univ).trans hmid_univ.symm
    · have hrem : n % 2 = t % 2 := heven.symm
      have hmid_lt : (n + t) / 2 < n := by omega
      have hsub : ℱ ⊆ middleLayers (t + 1) univ := by
        intro X hX
        obtain ⟨A, _, hAX, hmax⟩ := exists_maximal_superset hX
        obtain ⟨hsum_eq, hfilt_eq⟩ :=
          eq_of_isChainMaximal_of_isTemperate_card_eq hℱ hcard (IsChainMaximal.of_maximal hmax)
        have hA_card : #A = (n + t) / 2 :=
          (sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_even
            (card_le_univ A) ht heven).mp hsum_eq
        have hfilt := hfilt_eq (hA_card ▸ hmid_lt)
        have hX_in : X ∈ ℱ.filter (· ⊆ A) := mem_filter.mpr ⟨hX, hAX⟩
        rw [hfilt, mem_filter, mem_powerset] at hX_in
        have hX_le : #X ≤ #A := card_le_card hX_in.1
        rw [middleLayers_univ_eq_biUnion ht, mem_biUnion]
        exact ⟨#X - (n - t) / 2, mem_range.mpr (by omega), mem_powersetCard_univ.mpr (by omega)⟩
      exact eq_of_subset_of_card_le hsub (by rw [card_middleLayers_univ, hcard])
  · rintro rfl
    exact ⟨isTemperate_middleLayers t _, card_middleLayers_univ (t + 1)⟩

/-- **Boundary `t + 1 = |α|` Extremal Classification (`th:nintersecting-class`, part (b))**: when
`t + 1 = Fintype.card α`, a family `ℱ` is `t`-temperate of size
`∑ r ∈ middleLayerIndices |α| (t + 1), |α|.choose r` iff `#ℱ = 2 ^ |α| - 1`. -/
theorem isTemperate_and_card_eq_iff_pred {ℱ : Finset (Finset α)} {t : ℕ}
    (ht : t + 1 = Fintype.card α) :
    IsTemperate ℱ t ∧
        #ℱ = ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r ↔
      #ℱ = 2 ^ Fintype.card α - 1 := by
  have hn_pos : 1 ≤ Fintype.card α := by omega
  have hM : ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r =
      2 ^ Fintype.card α - 1 := by
    have hidx : middleLayerIndices (Fintype.card α) (t + 1) = range (Fintype.card α) := by
      ext r
      rw [mem_middleLayerIndices, mem_range, min_eq_left (by omega : t + 1 ≤ Fintype.card α + 1),
        show Fintype.card α + 1 - (t + 1) = 1 by omega, show (1 : ℕ) / 2 = 0 by decide, zero_add,
        ht]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le r, h⟩⟩
    rw [hidx]
    have hfull := Nat.sum_range_choose (Fintype.card α)
    rw [sum_range_succ, Nat.choose_self] at hfull
    omega
  rw [hM]
  constructor
  · exact fun ⟨_, hcard⟩ ↦ hcard
  · intro hcard
    refine ⟨?_, hcard⟩
    rw [isTemperate_iff]
    intro A hA
    rcases le_or_gt #A t with hle | hgt
    · exact layerSubDeg_le_sum_choose_of_card_le ℱ hle
    · have hA_eq : #A = Fintype.card α := le_antisymm (card_le_univ A) (by omega)
      have hsum_A : ∑ j ∈ range (t + 1), (#A).choose j = 2 ^ Fintype.card α - 1 := by
        rw [hA_eq, ht]
        have hfull := Nat.sum_range_choose (Fintype.card α)
        rw [sum_range_succ, Nat.choose_self] at hfull
        omega
      exact (layerSubDeg_le_card ℱ A).trans (hcard.trans hsum_A.symm).le

private lemma eq_middle_upper_of_mem_card_hi {ℱ : Finset (Finset α)} {t : ℕ}
    (hodd : ¬ t ≡ Fintype.card α [MOD 2]) (ht : t + 1 < Fintype.card α) (ht1 : 1 ≤ t)
    (hbound : ∀ X ∈ ℱ, #X ≤ (Fintype.card α + t + 1) / 2)
    (hmax_eq : ∀ {A : Finset α}, IsChainMaximal ℱ A →
      #A < Fintype.card α ∧ ℱ.filter (· ⊆ A) = A.powerset.filter fun B ↦ #A - t ≤ #B)
    {A₀ : Finset α} (hA₀ : A₀ ∈ ℱ) (hA₀_card : #A₀ = (Fintype.card α + t + 1) / 2) :
    (univ : Finset α).powersetCard ((Fintype.card α + t + 1) / 2) ⊆ ℱ := by
  let n := Fintype.card α
  let hi := (n + t + 1) / 2
  let k₀ := (n - t - 1) / 2
  have hrem : n % 2 ≠ t % 2 := fun h ↦ hodd h.symm
  have hk_rel : hi = k₀ + t + 1 ∧ hi < n ∧ 1 ≤ k₀ := by omega
  have hwalk : ∀ (d : ℕ) (A A' : Finset α),
      A ∈ ℱ → #A = hi → #A' = hi → #(A' \ A) = d → A' ∈ ℱ := by
    intro d
    induction d with
    | zero =>
      intro A A' hA hAc hA'c hsdiff
      have hsub : A' ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hsdiff)
      rwa [eq_of_subset_of_card_le hsub (by omega)]
    | succ d ih =>
      intro A A' hA hAc hA'c hsdiff
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(A' \ A))
      have hyA' : y ∈ A' := (mem_sdiff.mp hy).1
      have hyA : y ∉ A := (mem_sdiff.mp hy).2
      have hcard_sdiff_eq : #(A \ A') = #(A' \ A) := by
        have h1 := card_sdiff_add_card_inter A A'
        have h2 := card_sdiff_add_card_inter A' A
        rw [inter_comm A' A] at h2; omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(A \ A'))
      have hxA : x ∈ A := (mem_sdiff.mp hx).1
      have hxA' : x ∉ A' := (mem_sdiff.mp hx).2
      let B : Finset α := A.erase x
      have hB_card : #B = hi - 1 := by rw [card_erase_of_mem hxA, hAc]
      have hA_max : Maximal (· ∈ ℱ) A :=
        ⟨hA, fun D hD hAD ↦ (eq_of_subset_of_card_le hAD ((hbound D hD).trans_eq hAc.symm)).ge⟩
      have hA_filt := (hmax_eq (IsChainMaximal.of_maximal hA_max)).2
      have hB_in : B ∈ ℱ := by
        have hB_in_pow : B ∈ A.powerset.filter fun C ↦ #A - t ≤ #C :=
          mem_filter.mpr ⟨mem_powerset.mpr (erase_subset x A), by omega⟩
        rw [← hA_filt] at hB_in_pow
        exact (mem_filter.mp hB_in_pow).1
      have hB_not_cm : ¬ IsChainMaximal ℱ B := by
        intro hcmB
        have hB_filt := (hmax_eq hcmB).2
        obtain ⟨C, hCB, hCk₀⟩ := exists_subset_card_eq (s := B) (n := k₀) (by omega)
        have hC_inB : C ∈ B.powerset.filter fun E ↦ #B - t ≤ #E :=
          mem_filter.mpr ⟨mem_powerset.mpr hCB, by omega⟩
        rw [← hB_filt] at hC_inB
        have hC_inA : C ∈ ℱ.filter (· ⊆ A) :=
          mem_filter.mpr ⟨(mem_filter.mp hC_inB).1, hCB.trans (erase_subset x A)⟩
        rw [hA_filt, mem_filter] at hC_inA
        omega
      let A₁ : Finset α := insert y B
      have hyB : y ∉ B := fun h ↦ hyA (erase_subset x A h)
      have hA₁_card : #A₁ = hi := by rw [card_insert_of_notMem hyB, hB_card]; omega
      obtain ⟨f, hfB, hfA₁⟩ := exists_numbering_isPrefix_pair_of_card_sdiff_eq_one
        (ssubset_insert hyB) (by rw [hA₁_card, hB_card]; omega)
      have hnot_cm : ∃ D ∈ ℱ, B ⊂ D ∧ f.IsPrefix D := by
        by_contra hno
        push Not at hno
        exact hB_not_cm (isChainMaximal_iff.mpr ⟨hB_in, f, hfB, hno⟩)
      obtain ⟨D, hDℱ, hBD, hfD⟩ := hnot_cm
      have hD_card : #D = hi := by
        have hltD : #B < #D := card_lt_card hBD
        have hleD : #D ≤ hi := hbound D hDℱ
        dsimp only [hi, n] at hltD hleD ⊢
        omega
      have hDA₁ : D = A₁ := Subset.antisymm
        (hfD.subset_of_card_le_card hfA₁ (by rw [hD_card, hA₁_card]))
        (hfA₁.subset_of_card_le_card hfD (by rw [hD_card, hA₁_card]))
      have hA₁ℱ : A₁ ∈ ℱ := hDA₁ ▸ hDℱ
      have hsdiff_eq : A' \ A₁ = (A' \ A).erase y := by
        ext z
        simp only [mem_sdiff, mem_erase, mem_insert, A₁, B]
        constructor
        · rintro ⟨hzA', hz_not⟩
          exact ⟨fun h ↦ hz_not (Or.inl h), hzA',
            fun hzA ↦ hz_not (Or.inr ⟨fun h ↦ hxA' (h ▸ hzA'), hzA⟩)⟩
        · rintro ⟨hzy, hzA', hzA⟩
          exact ⟨hzA', fun h ↦ h.elim hzy fun h' ↦ hzA h'.2⟩
      have hsdiff_card : #(A' \ A₁) = d := by
        rw [hsdiff_eq, card_erase_of_mem hy, hsdiff]; omega
      exact ih A₁ A' hA₁ℱ hA₁_card hA'c hsdiff_card
  intro A' hA'
  exact hwalk #(A' \ A₀) A₀ A' hA₀ hA₀_card (mem_powersetCard_univ.mp hA') rfl

/-- **Mismatched-Parity Interior Extremal Classification (`th:nintersecting-class`, part (c))**:
when `¬ t ≡ |α| [MOD 2]` and `t + 1 < |α|`, a `t`-temperate family `ℱ` attains
`#ℱ = ∑ r ∈ middleLayerIndices |α| (t + 1), |α|.choose r` iff `ℱ` equals one of the two
consecutive `(t + 1)`-layer middle unions
`⋃ j ≤ t, univ.powersetCard ((|α| - t - 1) / 2 + j)` or
`⋃ j ≤ t, univ.powersetCard ((|α| - t + 1) / 2 + j)`. -/
theorem isTemperate_and_card_eq_iff_odd_not_pred {ℱ : Finset (Finset α)} {t : ℕ}
    (hodd : ¬ t ≡ Fintype.card α [MOD 2]) (ht : t + 1 < Fintype.card α) :
    IsTemperate ℱ t ∧
        #ℱ = ∑ r ∈ middleLayerIndices (Fintype.card α) (t + 1), (Fintype.card α).choose r ↔
      ℱ = (range (t + 1)).biUnion
            (fun j ↦ (univ : Finset α).powersetCard ((Fintype.card α - t - 1) / 2 + j)) ∨
        ℱ = (range (t + 1)).biUnion
            (fun j ↦ (univ : Finset α).powersetCard ((Fintype.card α - t + 1) / 2 + j)) := by
  let n := Fintype.card α
  let k₀ := (n - t - 1) / 2
  let k₁ := (n - t + 1) / 2
  let ℒ₁ := (range (t + 1)).biUnion fun j ↦ (univ : Finset α).powersetCard (k₀ + j)
  let ℒ₂ := (range (t + 1)).biUnion fun j ↦ (univ : Finset α).powersetCard (k₁ + j)
  have hrem : n % 2 ≠ t % 2 := fun h ↦ hodd h.symm
  have hk_eq : k₀ = (n - t) / 2 ∧ k₁ = k₀ + 1 := by omega
  have ht_le : t ≤ n := by omega
  have hℒ₁_eq : ℒ₁ = middleLayers (t + 1) univ := by
    change (range (t + 1)).biUnion (fun j ↦ (univ : Finset α).powersetCard (k₀ + j)) = _
    rw [middleLayers_univ_eq_biUnion ht_le, hk_eq.1]
  have hℒ₂_card : #ℒ₂ = ∑ r ∈ middleLayerIndices n (t + 1), n.choose r := by
    have hdisj : ∀ j₁ ∈ range (t + 1), ∀ j₂ ∈ range (t + 1), j₁ ≠ j₂ →
        Disjoint ((univ : Finset α).powersetCard (k₁ + j₁))
          ((univ : Finset α).powersetCard (k₁ + j₂)) := fun j₁ _ j₂ _ hne ↦ by
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      rw [mem_powersetCard_univ] at hA₁ hA₂; omega
    change #((range (t + 1)).biUnion fun j ↦ (univ : Finset α).powersetCard (k₁ + j)) = _
    rw [card_biUnion hdisj]
    have hsum_term : ∑ j ∈ range (t + 1), #((univ : Finset α).powersetCard (k₁ + j)) =
        ∑ j ∈ Icc k₁ (k₁ + t), n.choose j := by
      refine sum_bij (fun j _ ↦ k₁ + j)
        (fun j hj ↦ mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun r hr ↦ by
          rcases mem_Icc.mp hr with ⟨hr₁, hr₂⟩
          exact ⟨r - k₁, mem_range.mpr (by omega), by omega⟩)
        (fun j _ ↦ by rw [card_powersetCard, card_univ])
    have hstep : ∑ j ∈ Icc k₀ (k₀ + t), n.choose j =
        ∑ j ∈ Icc (k₀ + 1) (k₀ + t + 1), n.choose j := by
      have h1 : insert (k₀ + t + 1) (Icc k₀ (k₀ + t)) = Icc k₀ (k₀ + t + 1) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      have h2 : insert k₀ (Icc (k₀ + 1) (k₀ + t + 1)) = Icc k₀ (k₀ + t + 1) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      have htel : (∑ j ∈ Icc k₀ (k₀ + t), n.choose j) + n.choose (k₀ + t + 1) =
          n.choose k₀ + ∑ j ∈ Icc (k₀ + 1) (k₀ + t + 1), n.choose j := by
        rw [add_comm _ (n.choose (k₀ + t + 1)), ← sum_insert (by simp), h1, ← h2,
          sum_insert (by simp)]
      have hsym : n.choose (k₀ + t + 1) = n.choose k₀ := by
        rw [← Nat.choose_symm (by omega : k₀ + t + 1 ≤ n)]; congr 1; omega
      omega
    rw [hsum_term, hk_eq.2, add_right_comm k₀ 1 t, ← hstep,
      middleLayerIndices_eq_Icc_of_le ht_le, hk_eq.1]
  constructor
  · rintro ⟨hℱ, hcard⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · have hodd_n : Odd n := Nat.odd_iff.mpr (by omega)
      have hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) :=
        isTemperate_zero_iff_isAntichain.mp hℱ
      have hM0 : ∑ r ∈ middleLayerIndices n (0 + 1), n.choose r = n.choose (n / 2) := by
        have hidx : middleLayerIndices n 1 = {n / 2} := by
          ext r; rw [mem_middleLayerIndices, mem_singleton, min_eq_left (by omega : 1 ≤ n + 1)]
          omega
        rw [hidx, sum_singleton]
      rw [hM0] at hcard
      have hsp := (IsAntichain.sperner_eq_iff_of_odd hanti hodd_n).mp hcard
      have hk0_eq : (Fintype.card α - 1) / 2 = Fintype.card α / 2 := by
        dsimp only [n] at *; omega
      have hk1_eq : (Fintype.card α + 1) / 2 = Fintype.card α / 2 + 1 := by
        dsimp only [n] at *; omega
      simpa [hk0_eq, hk1_eq] using hsp
    · let lo := (n + t - 1) / 2
      let hi := (n + t + 1) / 2
      have hbounds_rel : lo = k₀ + t ∧ hi = lo + 1 ∧ hi < n := by omega
      have hmax_eq : ∀ {A : Finset α}, IsChainMaximal ℱ A →
          (#A = lo ∨ #A = hi) ∧
            (#A < n ∧ ℱ.filter (· ⊆ A) = A.powerset.filter fun B ↦ #A - t ≤ #B) := by
        intro A hcm
        obtain ⟨hsum_eq, hfilt_eq⟩ := eq_of_isChainMaximal_of_isTemperate_card_eq hℱ hcard hcm
        have hA_cases : #A = lo ∨ #A = hi :=
          (sum_Icc_choose_eq_sum_choose_middleLayerIndices_iff_odd
            (card_le_univ A) ht_le hodd).mp hsum_eq
        have hA_lt : #A < n := by rcases hA_cases with h | h <;> omega
        exact ⟨hA_cases, hA_lt, hfilt_eq hA_lt⟩
      have hmem_bounds : ∀ X ∈ ℱ, k₀ ≤ #X ∧ #X ≤ hi := by
        intro X hX
        obtain ⟨A, _, hAX, hmax⟩ := exists_maximal_superset hX
        obtain ⟨hA_cases, _, hfilt⟩ := hmax_eq (IsChainMaximal.of_maximal hmax)
        have hX_in : X ∈ ℱ.filter (· ⊆ A) := mem_filter.mpr ⟨hX, hAX⟩
        rw [hfilt, mem_filter, mem_powerset] at hX_in
        have hX_le : #X ≤ #A := card_le_card hX_in.1
        rcases hA_cases with h | h <;> omega
      by_cases hhi : ∃ A₀ ∈ ℱ, #A₀ = hi
      · obtain ⟨A₀, hA₀, hA₀_card⟩ := hhi
        have hpow_sub : (univ : Finset α).powersetCard hi ⊆ ℱ :=
          eq_middle_upper_of_mem_card_hi hodd ht ht1 (fun X hX ↦ (hmem_bounds X hX).2)
            (fun hcm ↦ (hmax_eq hcm).2) hA₀ hA₀_card
        have hℒ₂_sub : ℒ₂ ⊆ ℱ := by
          intro E hE
          rw [mem_biUnion] at hE
          obtain ⟨j, hj, hEj⟩ := hE
          have hj_lt : j < t + 1 := mem_range.mp hj
          have hE_card : #E = k₁ + j := mem_powersetCard_univ.mp hEj
          obtain ⟨A', hEA', _, hA'_card⟩ := exists_subsuperset_card_eq (subset_univ E)
            (by omega : #E ≤ hi) (by rw [card_univ]; omega)
          have hA'ℱ : A' ∈ ℱ := hpow_sub (mem_powersetCard_univ.mpr hA'_card)
          have hA'_max : Maximal (· ∈ ℱ) A' :=
            ⟨hA'ℱ, fun D hD hAD ↦
              (eq_of_subset_of_card_le hAD ((hmem_bounds D hD).2.trans_eq hA'_card.symm)).ge⟩
          have hA'_filt := (hmax_eq (IsChainMaximal.of_maximal hA'_max)).2.2
          have hE_in : E ∈ A'.powerset.filter fun C ↦ #A' - t ≤ #C :=
            mem_filter.mpr ⟨mem_powerset.mpr hEA', by omega⟩
          rw [← hA'_filt] at hE_in
          exact (mem_filter.mp hE_in).1
        right
        exact (eq_of_subset_of_card_le hℒ₂_sub (by rw [hℒ₂_card, hcard])).symm
      · push Not at hhi
        have hℱ_sub : ℱ ⊆ ℒ₁ := by
          intro X hX
          have hXb := hmem_bounds X hX
          have hX_ne : #X ≠ hi := hhi X hX
          rw [mem_biUnion]
          exact ⟨#X - k₀, mem_range.mpr (by omega), mem_powersetCard_univ.mpr (by omega)⟩
        left
        exact eq_of_subset_of_card_le hℱ_sub
          (by change #ℒ₁ ≤ #ℱ; rw [hℒ₁_eq, card_middleLayers_univ, hcard])
  · rintro (rfl | rfl)
    · change IsTemperate ℒ₁ t ∧ #ℒ₁ = _
      rw [hℒ₁_eq]
      exact ⟨isTemperate_middleLayers t _, card_middleLayers_univ (t + 1)⟩
    · refine ⟨isTemperate_of_card_mem_Icc (l := k₁) ?_, hℒ₂_card⟩
      intro A hA
      rw [mem_biUnion] at hA
      obtain ⟨j, hj, hAj⟩ := hA
      rw [mem_range] at hj
      rw [mem_powersetCard_univ] at hAj
      omega

end EqualityClassification

/-! ### 2. `Fin n` specializations (`th:nintersecting-class`) and `Fin 4` witnesses -/

section FinClassificationAndWitnesses

/-- **Even-Parity Extremal Classification on `Fin n`**: when `t ≤ n` and `t ≡ n [MOD 2]`, a
family `ℱ` on `Fin n` is `t`-temperate of size `temperateMax n t` iff it equals the middle `t + 1`
layers `(range (t + 1)).biUnion fun j ↦ univ.powersetCard ((n - t) / 2 + j)`. -/
theorem isTemperate_extremal_iff_even_fin {n t : ℕ} (ht : t ≤ n) (heven : t ≡ n [MOD 2])
    (ℱ : Finset (Finset (Fin n))) :
    IsTemperate ℱ t ∧ #ℱ = temperateMax n t ↔
      ℱ = (range (t + 1)).biUnion fun j ↦
        (univ : Finset (Fin n)).powersetCard ((n - t) / 2 + j) := by
  rw [temperateMax_eq n t]
  have hiff := isTemperate_and_card_eq_iff_even (α := Fin n) (ℱ := ℱ) (t := t)
    (by simpa [Fintype.card_fin] using ht) (by simpa [Fintype.card_fin] using heven)
  have hmid :
      middleLayers (t + 1) (univ : Finset (Fin n)) =
        (range (t + 1)).biUnion fun j ↦ (univ : Finset (Fin n)).powersetCard ((n - t) / 2 + j) := by
    simpa [Fintype.card_fin] using
      middleLayers_univ_eq_biUnion (α := Fin n) (by simpa [Fintype.card_fin] using ht)
  simpa [Fintype.card_fin, hmid] using hiff

/-- Exact value of `temperateMax n t` at the boundary `t + 1 = n`: `temperateMax n t = 2 ^ n - 1`.
-/
theorem temperateMax_pred_fin {n t : ℕ} (ht : t + 1 = n) :
    temperateMax n t = 2 ^ n - 1 := by
  rw [temperateMax_eq_sum_choose (by omega : t ≤ n)]
  have hdiv : (n - t) / 2 = 0 := by omega
  simp only [hdiv, zero_add, ht]
  have hfull := Nat.sum_range_choose n
  rw [sum_range_succ, Nat.choose_self] at hfull
  omega

/-- **Boundary `t + 1 = n` Extremal Classification on `Fin n`**: a family `ℱ` on `Fin n` is
`t`-temperate of size `temperateMax n t` iff `#ℱ = 2 ^ n - 1`. -/
theorem isTemperate_extremal_iff_pred_fin {n t : ℕ} (ht : t + 1 = n)
    (ℱ : Finset (Finset (Fin n))) :
    IsTemperate ℱ t ∧ #ℱ = temperateMax n t ↔ #ℱ = 2 ^ n - 1 := by
  rw [temperateMax_eq n t]
  simpa [Fintype.card_fin] using
    isTemperate_and_card_eq_iff_pred (α := Fin n) (ℱ := ℱ) (t := t)
      (by simpa [Fintype.card_fin] using ht)

/-- When `t + 1 = n`, every family `ℱ` on `Fin n` of size `2 ^ n - 1` is `t`-temperate and attains
`#ℱ = temperateMax n t`. -/
theorem isTemperate_extremal_of_card_eq_pred_fin {n t : ℕ} (ht : t + 1 = n)
    {ℱ : Finset (Finset (Fin n))} (hcard : #ℱ = 2 ^ n - 1) :
    IsTemperate ℱ t ∧ #ℱ = temperateMax n t :=
  (isTemperate_extremal_iff_pred_fin ht ℱ).mpr hcard

private lemma div_sub_one_lt_div_add_one {n t : ℕ} (ht : t ≤ n) (hodd : ¬ t ≡ n [MOD 2]) :
    (n - t - 1) / 2 < (n - t + 1) / 2 := by
  have htn : t < n := lt_of_le_of_ne ht fun h ↦ hodd (by rw [h])
  omega

/-- **Mismatched-Parity Interior Extremal Classification on `Fin n`**: when `t ≤ n`,
`¬ t ≡ n [MOD 2]`, and `t < n - 1`, the two consecutive `(t + 1)`-layer unions centered around
`(n - t - 1) / 2` and `(n - t + 1) / 2` are distinct and are the exact `t`-temperate families on
`Fin n` attaining `temperateMax n t`. -/
theorem isTemperate_extremal_iff_odd_not_pred_fin {n t : ℕ}
    (ht : t ≤ n) (hodd : ¬ t ≡ n [MOD 2]) (hlt : t < n - 1) :
    let ℒ₁ : Finset (Finset (Fin n)) :=
      (range (t + 1)).biUnion fun j ↦ (univ : Finset (Fin n)).powersetCard ((n - t - 1) / 2 + j)
    let ℒ₂ : Finset (Finset (Fin n)) :=
      (range (t + 1)).biUnion fun j ↦ (univ : Finset (Fin n)).powersetCard ((n - t + 1) / 2 + j)
    ℒ₁ ≠ ℒ₂ ∧
      ∀ ℱ : Finset (Finset (Fin n)),
        (IsTemperate ℱ t ∧ #ℱ = temperateMax n t ↔ ℱ = ℒ₁ ∨ ℱ = ℒ₂) := by
  intro ℒ₁ ℒ₂
  have hk_lt : (n - t - 1) / 2 < (n - t + 1) / 2 := div_sub_one_lt_div_add_one ht hodd
  have hk_le : (n - t - 1) / 2 ≤ n :=
    (Nat.div_le_self _ 2).trans ((Nat.sub_le _ 1).trans (Nat.sub_le n t))
  constructor
  · intro heq
    obtain ⟨S, -, hScard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (n := (n - t - 1) / 2) (by rw [card_univ, Fintype.card_fin]; exact hk_le)
    have hS1 : S ∈ ℒ₁ := mem_biUnion.mpr
      ⟨0, mem_range.mpr (Nat.succ_pos t), mem_powersetCard_univ.mpr (by simpa using hScard)⟩
    have hS2 : S ∈ ℒ₂ := heq ▸ hS1
    obtain ⟨j, _, hSj⟩ := mem_biUnion.mp hS2
    have hScard2 := mem_powersetCard_univ.mp hSj
    omega
  · intro ℱ
    rw [temperateMax_eq n t]
    have hiff := isTemperate_and_card_eq_iff_odd_not_pred (α := Fin n) (ℱ := ℱ) (t := t)
      (by simpa [Fintype.card_fin] using hodd) (by rw [Fintype.card_fin]; omega)
    simpa [Fintype.card_fin] using hiff

/-- Concrete `[Nontrivial]` `Fin 4` witnesses exercising the Lubell weight expectation chain,
the `t ≤ n` middle-layer maximum, and all three extremal classification regimes (`even`,
`t + 1 = n`, and mismatched-parity interior) alongside positive and negative `IsTemperate`
witnesses. -/
theorem exists_extremalTemperate_witnesses_fin_four :
    Nontrivial (Fin 4) ∧
      (∃ ℱ₀ 𝒢₀ : Finset (Finset (Fin 4)),
        ℱ₀.Nonempty ∧ IsTemperate ℱ₀ 1 ∧ ¬ IsTemperate 𝒢₀ 1 ∧
        (∑ f : Numbering (Fin 4), (lubellWeightSum (prefixSubfamily f ℱ₀) : ℚ)) / (4 ! : ℚ) =
          ∑ i ∈ range (4 + 1),
            (Nat.choose 4 i : ℚ) * ((#(ℱ₀ # i) : ℚ) / (Nat.choose 4 i : ℚ)) ∧
        ∑ i ∈ range (4 + 1),
            (Nat.choose 4 i : ℚ) * ((#(ℱ₀ # i) : ℚ) / (Nat.choose 4 i : ℚ)) =
          (#ℱ₀ : ℚ) ∧ #ℱ₀ = 3) ∧
      (temperateMax 4 2 = 14 ∧
        ∃ ℒeven ℱbad : Finset (Finset (Fin 4)),
          IsTemperate ℒeven 2 ∧ #ℒeven = temperateMax 4 2 ∧
          (∀ ℱ : Finset (Finset (Fin 4)),
            IsTemperate ℱ 2 → #ℱ = temperateMax 4 2 → ℱ = ℒeven) ∧
          #ℱbad = temperateMax 4 2 ∧ ¬ IsTemperate ℱbad 2) ∧
      (temperateMax 4 3 = 15 ∧
        ∃ ℱb₁ ℱb₂ : Finset (Finset (Fin 4)),
          ℱb₁ ≠ ℱb₂ ∧ IsTemperate ℱb₁ 3 ∧ IsTemperate ℱb₂ 3 ∧
          #ℱb₁ = temperateMax 4 3 ∧ #ℱb₂ = temperateMax 4 3 ∧
          ¬ IsTemperate (univ : Finset (Finset (Fin 4))) 3) ∧
      (temperateMax 4 1 = 10 ∧
        ∃ ℒ₁ ℒ₂ : Finset (Finset (Fin 4)),
          ℒ₁ ≠ ℒ₂ ∧ IsTemperate ℒ₁ 1 ∧ IsTemperate ℒ₂ 1 ∧
          #ℒ₁ = temperateMax 4 1 ∧ #ℒ₂ = temperateMax 4 1 ∧
          ∀ ℱ : Finset (Finset (Fin 4)),
            IsTemperate ℱ 1 ∧ #ℱ = temperateMax 4 1 ↔ ℱ = ℒ₁ ∨ ℱ = ℒ₂) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · let ℱ₀ : Finset (Finset (Fin 4)) := {{0}, {1}, {0, 1}}
    let 𝒢₀ : Finset (Finset (Fin 4)) := ({0, 1} : Finset (Fin 4)).powerset
    have hℱ₀ : IsTemperate ℱ₀ 1 := by rw [isTemperate_iff_card_filter]; decide
    have h𝒢₀ : ¬ IsTemperate 𝒢₀ 1 := by rw [isTemperate_iff_card_filter]; decide
    obtain ⟨h01, h12, h23⟩ := lubellWeight_expectation_fin_eq ℱ₀
    exact ⟨ℱ₀, 𝒢₀, ⟨{0}, by decide⟩, hℱ₀, h𝒢₀, h01.trans h12, h23, by decide⟩
  · have hmax2 : temperateMax 4 2 = 14 := by
      rw [(max_card_isTemperate_fin (by decide : 2 ≤ 4)).2.2]
      decide
    let ℒeven : Finset (Finset (Fin 4)) :=
      (range (2 + 1)).biUnion fun j ↦ (univ : Finset (Fin 4)).powersetCard ((4 - 2) / 2 + j)
    let ℱbad : Finset (Finset (Fin 4)) := (univ : Finset (Finset (Fin 4))) \ {{0}, {1}}
    have hℒ := (max_card_isTemperate_fin (by decide : 2 ≤ 4)).2.1
    have hcard_ℒ : #ℒeven = temperateMax 4 2 :=
      hℒ.2.trans (max_card_isTemperate_fin (by decide : 2 ≤ 4)).2.2.symm
    have hbad_card : #ℱbad = temperateMax 4 2 := by rw [hmax2]; decide
    have hbad_not : ¬ IsTemperate ℱbad 2 := by rw [isTemperate_iff_card_filter]; decide
    refine ⟨hmax2, ℒeven, ℱbad, hℒ.1, hcard_ℒ, fun ℱ hℱ hc ↦ ?_, hbad_card, hbad_not⟩
    exact (isTemperate_extremal_iff_even_fin (by decide : 2 ≤ 4) (by decide : 2 ≡ 4 [MOD 2])
      ℱ).mp ⟨hℱ, hc⟩
  · have hmax3 : temperateMax 4 3 = 15 := temperateMax_pred_fin (by decide : 3 + 1 = 4)
    let ℱb₁ : Finset (Finset (Fin 4)) := (univ : Finset (Finset (Fin 4))).erase ∅
    let ℱb₂ : Finset (Finset (Fin 4)) := (univ : Finset (Finset (Fin 4))).erase {0}
    have hne : ℱb₁ ≠ ℱb₂ := fun heq ↦ by
      have hmem : (∅ : Finset (Fin 4)) ∈ ℱb₂ := by decide
      rw [← heq] at hmem
      exact absurd hmem (by decide)
    have h1 := isTemperate_extremal_of_card_eq_pred_fin (by decide : 3 + 1 = 4)
      (by decide : #ℱb₁ = 2 ^ 4 - 1)
    have h2 := isTemperate_extremal_of_card_eq_pred_fin (by decide : 3 + 1 = 4)
      (by decide : #ℱb₂ = 2 ^ 4 - 1)
    have hnot : ¬ IsTemperate (univ : Finset (Finset (Fin 4))) 3 := by
      rw [isTemperate_iff_card_filter]; decide
    exact ⟨hmax3, ℱb₁, ℱb₂, hne, h1.1, h2.1, h1.2, h2.2, hnot⟩
  · have hmax1 : temperateMax 4 1 = 10 := by
      rw [(max_card_isTemperate_fin (by decide : 1 ≤ 4)).2.2]
      decide
    let ℒ₁ : Finset (Finset (Fin 4)) :=
      (range (1 + 1)).biUnion fun j ↦ (univ : Finset (Fin 4)).powersetCard ((4 - 1 - 1) / 2 + j)
    let ℒ₂ : Finset (Finset (Fin 4)) :=
      (range (1 + 1)).biUnion fun j ↦ (univ : Finset (Fin 4)).powersetCard ((4 - 1 + 1) / 2 + j)
    obtain ⟨hne, hiff⟩ := isTemperate_extremal_iff_odd_not_pred_fin (n := 4) (t := 1)
      (by decide : 1 ≤ 4) (by decide : ¬ 1 ≡ 4 [MOD 2]) (by decide : 1 < 4 - 1)
    have h1 := (hiff ℒ₁).mpr (Or.inl rfl)
    have h2 := (hiff ℒ₂).mpr (Or.inr rfl)
    exact ⟨hmax1, ℒ₁, ℒ₂, hne, h1.1, h2.1, h1.2, h2.2, hiff⟩

end FinClassificationAndWitnesses

end Papers.arxiv_2406_18437
