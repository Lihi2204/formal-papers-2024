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

public import Papers.arxiv_2406_18437.ChainExpectationAndOddMax
public import Papers.arxiv_2406_18437.ExtremalClassification

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-$n$ Extremal Classification, Lightnings, and the Even-$n$ Conjecture

This module formalizes the second half of Section 3 of Jan Petr and Pavel Turek, *Towards
odd-sunflowers: temperate families and lightnings* (`arXiv:2406.18437`,
`main.tex`, lines 140–155 and 320–334):

1. **Odd-`n` extremal classification**: for `|α| = 2 * k - 1`
   with `1 ≤ k` and `k ≠ 2`, singleton exclusion (using the `4`-element reduction at `k = 3`,
   `n = 5`) and Johnson-walk propagation across layer `k + 1` prove that the upper two middle
   layers form the unique extremal intersecting `1`-temperate family
   (`isIntersecting_and_isTemperate_card_eq_iff_odd`,
   `odd_intersecting_temperate_extremal_iff_fin`).
2. **Lightning families and complement-exchange non-uniqueness**: exact cardinality
   (`card_lightningFamily`), intersecting and `1`-temperate properties
   (`intersecting_lightningFamily`, `isTemperate_lightningFamily`), complement-exchange
   constructions for `2 ≤ k` (`lightningFamily_exchange`, `exists_ne_lightningFamily_of_two_le`,
   `lightning_exchange_nonunique_fin`), and the `k = 1` exchange-pool sharpness note
   (`lightning_exchange_empty_k_one`).
3. **Weak even-`n` upper bound and strict lightning gap**: the LYM-type weak upper bound
   `two_mul_card_le_weak_even_of_intersecting_isTemperate` / `weak_even_bound_rat_fin` and the
   strict gap `two_mul_card_lightningFamily_lt_weak_even` / `lightning_lt_weak_even_rat_fin`
   for `2 ≤ k`.
4. **Canonical even-`n` conjecture, restricted three-layer
   conjecture, base cases, and witnesses**: equivalences and lower bounds for
   `IntersectingTemperateEvenConjectureAt`, unconditional `k ∈ {0, 1, 2}` base cases, the
   restricted three-layer conjecture `IntersectingTemperateEvenThreeLayerConjectureAt`, and
   `Fin 4` / `Fin 5` concrete witnesses.

## Main declarations

- `isIntersecting_and_isTemperate_card_eq_iff_odd`, `odd_intersecting_temperate_extremal_iff_fin`.
- `card_lightningFamily`, `intersecting_lightningFamily`, `isTemperate_lightningFamily`,
  `lightningFamily_exchange`, `exists_ne_lightningFamily_of_two_le`, `lightning_fin_summary`,
  `lightning_exchange_nonunique_fin`, `lightning_exchange_empty_k_one`.
- `two_mul_card_le_weak_even_of_intersecting_isTemperate`, `weak_even_bound_rat_fin`,
  `two_mul_card_lightningFamily_lt_weak_even`, `lightning_lt_weak_even_rat_fin`.
- `lightning_bound_le_intersectingTemperateMax`, `intersectingTemperateEvenConjectureAt_iff`,
  `intersectingTemperateEvenConjectureAt_iff_fintype`,
  `intersectingTemperateEvenConjectureAt_iff_fin_rat`,
  `card_le_of_intersectingTemperateEvenConjectureAt`,
  `intersectingTemperateEvenConjectureAt_zero`, `intersectingTemperateEvenConjectureAt_one`,
  `intersectingTemperateEvenConjectureAt_two`, `intersectingTemperateEvenConjectureAt_base_cases`,
  `IntersectingTemperateEvenThreeLayerConjectureAt`,
  `intersectingTemperateEvenThreeLayerConjectureAt_def`,
  `intersectingTemperateEvenThreeLayerConjectureAt_iff`,
  `intersectingTemperateEvenThreeLayerConjectureAt_of_conj`,
  `intersectingTemperateEvenThreeLayerConjectureAt_base_cases`.
- `exists_section3_witnesses_fin_four`, `exists_section3_witnesses_fin_five`.

## Source correspondence

From `main.tex` (`arXiv:2406.18437`):

- Section 1 & Section 3 (`lines 140, 320–327`, ):
  `isIntersecting_and_isTemperate_card_eq_iff_odd`, `odd_intersecting_temperate_extremal_iff_fin`.
- Section 1 & Section 3 (`lines 146, 149–154`,  & lightnings):
  `card_lightningFamily`, `intersecting_lightningFamily`, `isTemperate_lightningFamily`,
  `lightning_fin_summary`, `intersectingTemperateEvenConjectureAt_iff_fin_rat`,
  `intersectingTemperateEvenConjectureAt_base_cases`.
- Section 3 (`lines 329–333`, weak bound, non-uniqueness, and restricted three-layer step):
  `two_mul_card_le_weak_even_of_intersecting_isTemperate`, `weak_even_bound_rat_fin`,
  `two_mul_card_lightningFamily_lt_weak_even`, `lightning_lt_weak_even_rat_fin`,
  `lightningFamily_exchange`, `lightning_exchange_nonunique_fin`,
  `IntersectingTemperateEvenThreeLayerConjectureAt`,
  `intersectingTemperateEvenThreeLayerConjectureAt_of_conj`,
  `intersectingTemperateEvenThreeLayerConjectureAt_base_cases`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_18437

open Finset Nat PaperLib.Finset

/-! ### 1. Odd-`n` extremal uniqueness for `k ≠ 2` (`th:intersecting-class`) -/

section OddClassification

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

private lemma no_singleton_of_three_le_odd_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)} (hn : Fintype.card α = 2 * k - 1) (hk3 : 3 ≤ k)
    (h_int : (ℱ : Set (Finset α)).Intersecting) (h_temp : IsTemperate ℱ 1)
    (hcard : #ℱ = (2 * k - 1).choose k + (2 * k - 1).choose (k + 1))
    (hslice_zero : ∀ i, i ≠ k - 2 → i ≠ k - 1 → i ≠ k → i ≠ k + 1 → #(ℱ # i) = 0) :
    ∀ x : α, ({x} : Finset α) ∉ ℱ := by
  intro x hx
  rcases eq_or_lt_of_le hk3 with rfl | hk4
  · have hmem_x : ∀ A ∈ ℱ, x ∈ A := fun A hA ↦ by
      by_contra hnx; exact h_int hx hA (disjoint_singleton_left.mpr hnx)
    let β := {y : α // y ≠ x}; let ι : β ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    let φ : Finset α → Finset β := fun A ↦ (A.erase x).preimage ι Subtype.val_injective.injOn
    let ℱ' : Finset (Finset β) := (ℱ.erase {x}).image φ
    have hmap_φ : ∀ A : Finset α, (φ A).map ι = A.erase x := fun A ↦ by
      ext z; simp only [mem_map, φ, mem_preimage, mem_erase]
      exact ⟨fun ⟨⟨_, _⟩, hyA, rfl⟩ ↦ hyA, fun ⟨hzx, hzA⟩ ↦ ⟨⟨z, hzx⟩, ⟨hzx, hzA⟩, rfl⟩⟩
    have hx_not_map : ∀ B' : Finset β, x ∉ B'.map ι := fun B' h ↦ by
      obtain ⟨⟨_, hy⟩, _, hyx⟩ := mem_map.mp h; exact hy hyx
    have hrec_φ : ∀ {A : Finset α}, x ∈ A → insert x ((φ A).map ι) = A :=
      fun hAx ↦ by rw [hmap_φ, insert_erase hAx]
    have hsub_φ : ∀ {A B : Finset α}, x ∈ A → x ∈ B → (φ B ⊆ φ A ↔ B ⊆ A) := fun hAx hBx ↦ by
      rw [← map_subset_map (f := ι), hmap_φ, hmap_φ]
      exact ⟨fun h z hz ↦ if hzx : z = x then hzx ▸ hAx else
        (mem_erase.mp (h (mem_erase.mpr ⟨hzx, hz⟩))).2,
        fun h z hz ↦ mem_erase.mpr ⟨(mem_erase.mp hz).1, h (mem_erase.mp hz).2⟩⟩
    have hℱ'_temp : IsTemperate ℱ' 1 := by
      rw [isTemperate_one_iff]; intro A' hA'; obtain ⟨A, hA_er, rfl⟩ := mem_image.mp hA'
      have hAℱ := (mem_erase.mp hA_er).2; have hAx := hmem_x A hAℱ
      have := (by simpa [layerSubDeg_def] using isTemperate_one_iff.mp h_temp A hAℱ :
        (ℱ.filter (· ⊆ A)).card ≤ #A + 1)
      have hinj_map : Set.InjOn (fun B' : Finset β ↦ insert x (B'.map ι))
          (ℱ'.filter (· ⊆ φ A) : Set (Finset β)) := fun B₁ _ B₂ _ heq ↦ by
        have h1 := congrArg (·.erase x) heq
        rw [erase_insert (hx_not_map B₁), erase_insert (hx_not_map B₂)] at h1
        exact Finset.map_inj.mp h1
      have himg_sub : (ℱ'.filter (· ⊆ φ A)).image (fun B' : Finset β ↦ insert x (B'.map ι)) ⊆
          (ℱ.filter (· ⊆ A)).erase {x} := fun Z hZ ↦ by
        obtain ⟨B', hB', rfl⟩ := mem_image.mp hZ; obtain ⟨hB'ℱ', hB'A⟩ := mem_filter.mp hB'
        obtain ⟨B, hB_er, rfl⟩ := mem_image.mp hB'ℱ'; have hBx := hmem_x B (mem_erase.mp hB_er).2
        rw [hrec_φ hBx]; exact mem_erase.mpr ⟨(mem_erase.mp hB_er).1,
          mem_filter.mpr ⟨(mem_erase.mp hB_er).2, (hsub_φ hAx hBx).mp hB'A⟩⟩
      have := card_erase_add_one
        (mem_filter.mpr ⟨hx, singleton_subset_iff.mpr hAx⟩ : ({x} : Finset α) ∈ ℱ.filter (· ⊆ A))
      have := (card_image_of_injOn hinj_map).symm.trans_le (card_le_card himg_sub)
      have : #(φ A) + 1 = #A := by rw [← card_map ι, hmap_φ A, card_erase_add_one hAx]
      rw [layerSubDeg_def]; omega
    have hℱ'_card : #ℱ' = 14 := by
      have hinj_φ : Set.InjOn φ (ℱ.erase {x} : Set (Finset α)) := fun A hA B hB heq ↦ by
        rw [← hrec_φ (hmem_x A (mem_erase.mp (mem_coe.mp hA)).2), heq,
          hrec_φ (hmem_x B (mem_erase.mp (mem_coe.mp hB)).2)]
      rw [card_image_of_injOn hinj_φ, card_erase_of_mem hx, show #ℱ = 15 by rw [hcard]; decide]
    have hβ_card : Fintype.card β = 4 := by
      rw [Fintype.card_subtype_compl, hn, Fintype.card_unique]
    have hbound := card_le_sum_choose_of_isTemperate (α := β) (t := 1) (by rw [hβ_card]; decide)
      hℱ'_temp
    rw [hℱ'_card, hβ_card] at hbound
    have : ∑ j ∈ range (1 + 1), (4 : ℕ).choose ((4 - 1) / 2 + j) = 10 := by decide
    omega
  · have := hslice_zero 1 (by omega) (by omega) (by omega) (by omega)
    have : 0 < #(ℱ # 1) := card_pos.mpr ⟨{x}, mem_slice.mpr ⟨hx, card_singleton x⟩⟩; omega

private lemma eq_middle_layers_of_three_le_odd {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hn : Fintype.card α = 2 * k - 1) (hk3 : 3 ≤ k)
    (h_int : (ℱ : Set (Finset α)).Intersecting) (h_temp : IsTemperate ℱ 1)
    (hcard : #ℱ = (2 * k - 1).choose k + (2 * k - 1).choose (k + 1)) :
    ℱ = (univ : Finset α).powersetCard k ∪ (univ : Finset α).powersetCard (k + 1) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hc_lt_C, hcard_split, hS_mid_le, hout_le, hlym'⟩ := odd_two_le_bounds hn hk2 h_int h_temp
  let I_out := range (2 * k) \ {k - 1, k}
  let S_mid := #(ℱ # (k - 1)) + #(ℱ # k); let S_out := ∑ i ∈ I_out, #(ℱ # i)
  have hc_pos : (0 : ℚ) < ((2 * k - 1).choose (k + 1) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC_pos := hc_pos.trans hc_lt_C
  have hid := rat_odd_comb hC_pos.ne' hc_pos.ne' (s₁ := (S_mid : ℚ)) (s₂ := (S_out : ℚ))
  rw [← Nat.cast_add, ← hcard_split] at hid
  have h1_le := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_mid_le) (sub_nonneg.mpr hc_lt_C.le)
  have h2_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith :
    (S_mid : ℚ) / ((2 * k - 1).choose k : ℚ) +
      (S_out : ℚ) / ((2 * k - 1).choose (k + 1) : ℚ) ≤ 2) hC_pos.le) hc_pos.le
  have heq_tot : (#ℱ : ℚ) * ((2 * k - 1).choose k : ℚ) =
      (((2 * k - 1).choose k : ℚ) - ((2 * k - 1).choose (k + 1) : ℚ)) *
        ((2 * k - 1).choose k : ℚ) +
        ((2 * k - 1).choose (k + 1) : ℚ) * (((2 * k - 1).choose k : ℚ) * 2) := by
    rw [(by exact_mod_cast hcard :
      (#ℱ : ℚ) = ((2 * k - 1).choose k : ℚ) + ((2 * k - 1).choose (k + 1) : ℚ))]; ring
  have hS_mid_eq : S_mid = (2 * k - 1).choose k := by
    exact_mod_cast (mul_left_cancel₀ (sub_pos.mpr hc_lt_C).ne' (by linarith) :
      (S_mid : ℚ) = ((2 * k - 1).choose k : ℚ))
  have hcomb_eq : (S_mid : ℚ) / ((2 * k - 1).choose k : ℚ) +
      (S_out : ℚ) / ((2 * k - 1).choose (k + 1) : ℚ) = 2 :=
    mul_left_cancel₀ hC_pos.ne' (mul_left_cancel₀ hc_pos.ne' (by linarith))
  have hmid_sub : ({k - 1, k} : Finset ℕ) ⊆ range (2 * k) := fun i hi ↦ by
    simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; rcases hi with rfl | rfl <;> omega
  have hlym_eq : ∑ i ∈ range (Fintype.card α + 1),
      (#(ℱ # i) : ℚ) / ((Fintype.card α).choose i : ℚ) = 2 := by
    rw [hn, show 2 * k - 1 + 1 = 2 * k by omega, ← sum_sdiff hmid_sub,
      sum_pair (by omega : k - 1 ≠ k), choose_symm_eq (by omega : (k - 1) + k = 2 * k - 1)]
    have : (#(ℱ # (k - 1)) : ℚ) / ((2 * k - 1).choose k : ℚ) +
        (#(ℱ # k) : ℚ) / ((2 * k - 1).choose k : ℚ) =
        (S_mid : ℚ) / ((2 * k - 1).choose k : ℚ) := by rw [← add_div]; norm_cast
    linarith
  have hout_eq : (S_out : ℚ) / ((2 * k - 1).choose (k + 1) : ℚ) =
      ∑ i ∈ I_out, (#(ℱ # i) : ℚ) / ((2 * k - 1).choose i : ℚ) := by linarith
  have hslice_zero : ∀ i, i ≠ k - 2 → i ≠ k - 1 → i ≠ k → i ≠ k + 1 → #(ℱ # i) = 0 := by
    intro i hi1 hi2 hi3 hi4; by_cases hi_range : i ∈ range (2 * k)
    · have hi_le : i ≤ 2 * k - 1 := by rw [mem_range] at hi_range; omega
      by_contra hne0
      have hterm_lt : (#(ℱ # i) : ℚ) / ((2 * k - 1).choose (k + 1) : ℚ) <
          (#(ℱ # i) : ℚ) / ((2 * k - 1).choose i : ℚ) :=
        div_lt_div_of_pos_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0))
          (Nat.cast_pos.mpr (Nat.choose_pos hi_le))
          (Nat.cast_lt.mpr ((choose_le_and_lt_odd_outside hk2 hi_le hi2 hi3).2 ⟨hi1, hi4⟩))
      have hterm_le : ∀ j ∈ I_out, (#(ℱ # j) : ℚ) / ((2 * k - 1).choose (k + 1) : ℚ) ≤
            (#(ℱ # j) : ℚ) / ((2 * k - 1).choose j : ℚ) := fun j hj ↦ by
        have hj_le : j ≤ 2 * k - 1 := by have := mem_range.mp (sdiff_subset hj); omega
        have hne12 : j ≠ k - 1 ∧ j ≠ k := by simpa using (mem_sdiff.mp hj).2
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (Nat.cast_pos.mpr (Nat.choose_pos hj_le))
          (Nat.cast_le.mpr (choose_le_and_lt_odd_outside hk2 hj_le hne12.1 hne12.2).1)
      have hsum_lt := sum_lt_sum hterm_le
        ⟨i, mem_sdiff.mpr ⟨hi_range, by simp [hi2, hi3]⟩, hterm_lt⟩
      rw [← sum_div, ← Nat.cast_sum] at hsum_lt; exact hsum_lt.ne hout_eq
    · rw [mem_range] at hi_range; by_contra hne0
      obtain ⟨A, hA⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
      have := A.card_le_univ; rw [hn, (mem_slice.mp hA).2] at this; omega
  have hno_single := no_singleton_of_three_le_odd_card_eq hn hk3 h_int h_temp hcard hslice_zero
  have hbound_card : ∀ X ∈ ℱ, #X ≤ k + 1 := fun X hX ↦ by
    by_contra hgt; have := hslice_zero #X (by omega) (by omega) (by omega) (by omega)
    have : 0 < #(ℱ # #X) := card_pos.mpr ⟨X, mem_slice.mpr ⟨hX, rfl⟩⟩; omega
  have hS_out_eq : S_out = (2 * k - 1).choose (k + 1) := by
    change #ℱ = S_mid + S_out at hcard_split; dsimp only [S_mid] at hS_mid_eq ⊢; omega
  have hS_out_split : S_out = #(ℱ # (k - 2)) + #(ℱ # (k + 1)) := by
    have hsub : ({k - 2, k + 1} : Finset ℕ) ⊆ I_out := fun i hi ↦ by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_range.mpr (by omega), by simp; omega⟩
    change ∑ i ∈ I_out, #(ℱ # i) = _; rw [← sum_sdiff hsub]
    have hrest : ∑ i ∈ I_out \ {k - 2, k + 1}, #(ℱ # i) = 0 := sum_eq_zero fun i hi ↦ by
      have h12 : i ≠ k - 1 ∧ i ≠ k := by simpa using (mem_sdiff.mp (mem_sdiff.mp hi).1).2
      have h34 : i ≠ k - 2 ∧ i ≠ k + 1 := by simpa using (mem_sdiff.mp hi).2
      exact hslice_zero i h34.1 h12.1 h12.2 h34.2
    rw [hrest, zero_add, sum_pair (by omega : k - 2 ≠ k + 1)]
  have hlt_km2 : #(ℱ # (k - 2)) < (2 * k - 1).choose (k - 2) := by
    simpa [hn] using card_slice_lt_choose_of_intersecting h_int (r := k - 2) (by rw [hn]; omega)
  have hsym_km2 : (2 * k - 1).choose (k - 2) = (2 * k - 1).choose (k + 1) :=
    choose_symm_eq (by omega)
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < #(ℱ # (k + 1)))
  obtain ⟨hA₀ℱ, hA₀_card⟩ := mem_slice.mp hA₀
  have hcm_prop : ∀ {A : Finset α}, IsChainMaximal ℱ A →
      layerSubDeg ℱ A = #A + 1 ∧ ∀ B ∈ ℱ, B ⊂ A → #B = #A - 1 := fun {A} hcm ↦ by
    obtain ⟨hdeg, hsub⟩ :=
      eq_of_isChainMaximal_of_isTemperate_sum_card_eq_two h_temp h_int.bot_notMem hlym_eq hcm
    refine ⟨hdeg, fun B hB hBA ↦ (hsub B hB hBA).resolve_left fun h1 ↦ ?_⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp h1; exact hno_single x (hx ▸ hB)
  have hall_pred_of_cm : ∀ {A : Finset α}, IsChainMaximal ℱ A → 1 ≤ #A →
      A.powersetCard (#A - 1) ⊆ ℱ := fun {A} hcm hA1 ↦ by
    obtain ⟨hdeg, hsub⟩ := hcm_prop hcm
    have hS_card : ((ℱ.filter (· ⊆ A)).erase A).card = #A := by
      have := card_erase_add_one (mem_filter.mpr ⟨hcm.mem, Subset.rfl⟩ : A ∈ ℱ.filter (· ⊆ A))
      rw [layerSubDeg_def] at hdeg; omega
    have hS_sub : (ℱ.filter (· ⊆ A)).erase A ⊆ A.powersetCard (#A - 1) := fun B hB ↦ by
      obtain ⟨hBA_ne, hB_mem⟩ := mem_erase.mp hB; obtain ⟨hBℱ, hBA⟩ := mem_filter.mp hB_mem
      exact mem_powersetCard.mpr ⟨hBA, hsub B hBℱ (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBA_ne⟩)⟩
    have hpow_card : #(A.powersetCard (#A - 1)) = #A := by
      rw [card_powersetCard, choose_symm_eq (by omega : #A - 1 + 1 = #A), Nat.choose_one_right]
    intro B hB; rw [← eq_of_subset_of_card_le hS_sub (by rw [hS_card, hpow_card])] at hB
    exact (mem_filter.mp (mem_erase.mp hB).2).1
  have hwalk : ∀ (d : ℕ) (A A' : Finset α),
      A ∈ ℱ → #A = k + 1 → #A' = k + 1 → #(A' \ A) = d → A' ∈ ℱ := by
    intro d; induction d with
    | zero => intro A A' hA hAc hA'c hs; rwa [eq_of_subset_of_card_le
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hs)) (by omega)]
    | succ d ih =>
      intro A A' hA hAc hA'c hsdiff
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(A' \ A))
      obtain ⟨hyA', hyA⟩ := mem_sdiff.mp hy
      have hcard_sdiff_eq : #(A \ A') = #(A' \ A) := by
        have := card_sdiff_add_card_inter A A'
        have := card_sdiff_add_card_inter A' A; rw [inter_comm A' A] at *; omega
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcard_sdiff_eq, hsdiff]; omega : 0 < #(A \ A'))
      obtain ⟨hxA, hxA'⟩ := mem_sdiff.mp hx; let B : Finset α := A.erase x
      have hB_card : #B = k := by rw [card_erase_of_mem hxA, hAc]; omega
      have hA_cm : IsChainMaximal ℱ A := IsChainMaximal.of_maximal ⟨hA, fun D hD hAD ↦
        (eq_of_subset_of_card_le hAD ((hbound_card D hD).trans_eq hAc.symm)).ge⟩
      have hB_in : B ∈ ℱ := hall_pred_of_cm hA_cm (by omega)
        (mem_powersetCard.mpr ⟨erase_subset x A, by rw [hAc, Nat.add_sub_cancel]; exact hB_card⟩)
      have hB_not_cm : ¬ IsChainMaximal ℱ B := fun hcmB ↦ by
        obtain ⟨hdegB, _⟩ := hcm_prop hcmB
        have := card_erase_add_one (mem_filter.mpr ⟨hB_in, Subset.rfl⟩ : B ∈ ℱ.filter (· ⊆ B))
        rw [layerSubDeg_def] at hdegB
        obtain ⟨C, hC⟩ := card_pos.mp (by omega : 0 < #((ℱ.filter (· ⊆ B)).erase B))
        obtain ⟨hCB_ne, hC_mem⟩ := mem_erase.mp hC
        have := (hcm_prop hA_cm).2 C (mem_filter.mp hC_mem).1
          ((Finset.ssubset_iff_subset_ne.mpr ⟨(mem_filter.mp hC_mem).2, hCB_ne⟩).trans
            (erase_ssubset hxA))
        have := card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨(mem_filter.mp hC_mem).2, hCB_ne⟩)
        omega
      let A₁ : Finset α := insert y B; have hyB : y ∉ B := fun h ↦ hyA (erase_subset x A h)
      have hA₁_card : #A₁ = k + 1 := by rw [card_insert_of_notMem hyB, hB_card]
      obtain ⟨f, hfB, hfA₁⟩ := exists_numbering_isPrefix_pair_of_card_sdiff_eq_one
        (ssubset_insert hyB) (by rw [hA₁_card, hB_card])
      obtain ⟨D, hDℱ, hBD, hfD⟩ := (by
        by_contra hno; push Not at hno
        exact hB_not_cm (isChainMaximal_iff.mpr ⟨hB_in, f, hfB, hno⟩) :
          ∃ D ∈ ℱ, B ⊂ D ∧ f.IsPrefix D)
      have hD_card : #D = k + 1 := by
        have := card_lt_card hBD; have := hbound_card D hDℱ; omega
      have hDA₁ : D = A₁ := Subset.antisymm
        (hfD.subset_of_card_le_card hfA₁ (by rw [hD_card, hA₁_card]))
        (hfA₁.subset_of_card_le_card hfD (by rw [hD_card, hA₁_card]))
      have hsdiff_eq : A' \ A₁ = (A' \ A).erase y := by
        ext z; simp only [mem_sdiff, mem_insert, mem_erase, A₁, B]
        by_cases hzx : z = x
        · simp [hzx, hxA']
        · by_cases hzy : z = y <;> by_cases hzA : z ∈ A <;> by_cases hzA' : z ∈ A' <;>
            simp [hzx, hzy, hzA, hzA']
      exact ih A₁ A' (hDA₁ ▸ hDℱ) hA₁_card hA'c
        (by rw [hsdiff_eq, card_erase_of_mem hy, hsdiff]; omega)
  have hpow_hi : (univ : Finset α).powersetCard (k + 1) ⊆ ℱ := fun A' hA' ↦
    hwalk #(A' \ A₀) A₀ A' hA₀ℱ hA₀_card (mem_powersetCard_univ.mp hA') rfl
  have hpow_lo : (univ : Finset α).powersetCard k ⊆ ℱ := fun E hE ↦ by
    have hE_card : #E = k := mem_powersetCard_univ.mp hE
    obtain ⟨A', hEA', _, hA'_card⟩ := exists_subsuperset_card_eq (subset_univ E)
      (by omega : #E ≤ k + 1) (by rw [card_univ, hn]; omega)
    exact hall_pred_of_cm (IsChainMaximal.of_maximal ⟨hpow_hi (mem_powersetCard_univ.mpr hA'_card),
      fun D hD hAD ↦ (eq_of_subset_of_card_le hAD ((hbound_card D hD).trans_eq hA'_card.symm)).ge⟩)
      (by omega) (mem_powersetCard.mpr ⟨hEA', by omega⟩)
  obtain ⟨_, _, hmid_card⟩ := isIntersecting_and_isTemperate_middle_layers hn (by omega : 1 ≤ k)
  exact (eq_of_subset_of_card_le (union_subset hpow_lo hpow_hi) (by rw [hmid_card, hcard])).symm

/-- **Odd-`n` Equality Classification (`th:intersecting-class`)**: for `|α| = 2 * k - 1`
(`1 ≤ k`, `k ≠ 2`), the unique extremal intersecting `1`-temperate family is the union of the
upper two middle layers. -/
theorem isIntersecting_and_isTemperate_card_eq_iff_odd {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : Fintype.card α = 2 * k - 1) (hk : 1 ≤ k) (hk2 : k ≠ 2)
    {ℱ : Finset (Finset α)} :
    (ℱ : Set (Finset α)).Intersecting ∧ IsTemperate ℱ 1 ∧
        #ℱ = (2 * k - 1).choose k + (2 * k - 1).choose (k + 1) ↔
      ℱ = (univ : Finset α).powersetCard k ∪ (univ : Finset α).powersetCard (k + 1) := by
  refine ⟨?_, fun h ↦ h ▸ isIntersecting_and_isTemperate_middle_layers hn hk⟩
  rintro ⟨h_int, h_temp, hcard⟩
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · obtain ⟨A, hA_eq⟩ := card_eq_one.mp (by simpa using hcard : #ℱ = 1)
    have hA_mem : A ∈ ℱ := hA_eq ▸ mem_singleton_self A
    have hA_pos : 1 ≤ #A := card_pos.mpr (nonempty_iff_ne_empty.mpr (h_int.ne_bot hA_mem))
    have hA_le : #A ≤ 1 := by simpa [hn] using A.card_le_univ
    have hA_univ : A = univ := eq_univ_of_card A (by rw [hn]; omega)
    have hpow2 : (univ : Finset α).powersetCard 2 = ∅ := eq_empty_iff_forall_notMem.mpr
      fun B hB ↦ by
        have hBle := B.card_le_univ; rw [hn] at hBle; have := mem_powersetCard_univ.mp hB; omega
    have hpow1 : (univ : Finset α).powersetCard 1 = {univ} := by
      ext B; rw [mem_powersetCard_univ, mem_singleton]
      exact ⟨fun hc ↦ eq_univ_of_card B (by rw [hn, hc]), fun he ↦ by rw [he, card_univ, hn]⟩
    rw [hpow1, hpow2, union_empty, hA_eq, hA_univ]
  · exact eq_middle_layers_of_three_le_odd hn (by omega : 3 ≤ k) h_int h_temp hcard

/-- **Odd-`n` extremal classification on `Fin (2 * k - 1)` (`1 ≤ k`, `k ≠ 2`)**: the unique
extremal intersecting `1`-temperate family is the union of the upper two middle layers. -/
theorem odd_intersecting_temperate_extremal_iff_fin {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2)
    (ℱ : Finset (Finset (Fin (2 * k - 1)))) :
    (ℱ : Set (Finset (Fin (2 * k - 1)))).Intersecting ∧ IsTemperate ℱ 1 ∧
        #ℱ = intersectingTemperateMax (2 * k - 1) ↔
      ℱ = (univ : Finset (Fin (2 * k - 1))).powersetCard k ∪
        (univ : Finset (Fin (2 * k - 1))).powersetCard (k + 1) := by
  rw [intersectingTemperateMax_odd hk]
  exact isIntersecting_and_isTemperate_card_eq_iff_odd (Fintype.card_fin _) hk hk2

end OddClassification

/-! ### 2. Lightning families, weak even bound, and `conj:intersecting-even` -/

section EvenWeakAndLightning

private lemma choose_two_mul_half_eq {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose (k - 1) := by
  have h := Nat.choose_succ_succ (2 * k - 1) (k - 1)
  rw [show (2 * k - 1).succ = 2 * k by omega, show (k - 1).succ = k by omega] at h
  rw [h, choose_symm_eq (by omega : k + (k - 1) = 2 * k - 1), ← Nat.two_mul]

private lemma cast_choose_div_two {k : ℕ} (hk : 1 ≤ k) :
    (((2 * k).choose k / 2 : ℕ) : ℚ) = (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) := by
  rw [choose_two_mul_half_eq hk, Nat.mul_div_cancel_left _ (by decide)]
  push_cast
  linarith

/-- Exact cardinality of `lightningFamily x₀ k` when `Fintype.card α = 2 * k`. -/
theorem card_lightningFamily {α : Type*} [Fintype α] [DecidableEq α] {x₀ : α} {k : ℕ}
    (hn : Fintype.card α = 2 * k) :
    #(lightningFamily x₀ k) =
      (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) := by
  have hk : 1 ≤ k := by have := Fintype.card_pos_iff.mpr ⟨x₀⟩; omega
  let L₀ := ((univ : Finset α).powersetCard k).filter (x₀ ∈ ·)
  let L₁ := (univ : Finset α).powersetCard (k + 1)
  let L₂ := ((univ : Finset α).powersetCard (k + 2)).filter (x₀ ∉ ·)
  have hdisj01 : Disjoint L₀ L₁ := Finset.disjoint_left.mpr fun A h0 h1 ↦ by
    have := mem_powersetCard_univ.mp (mem_filter.mp h0).1; have := mem_powersetCard_univ.mp h1
    omega
  have hdisj012 : Disjoint (L₀ ∪ L₁) L₂ := Finset.disjoint_left.mpr fun A h01 h2 ↦ by
    have := mem_powersetCard_univ.mp (mem_filter.mp h2).1
    rcases mem_union.mp h01 with h0 | h1
    · have := mem_powersetCard_univ.mp (mem_filter.mp h0).1; omega
    · have := mem_powersetCard_univ.mp h1; omega
  have hL₀ : #L₀ = (2 * k).choose k / 2 := by
    have hbij : #L₀ = #((univ.erase x₀).powersetCard (k - 1)) := card_bij (fun A _ ↦ A.erase x₀)
      (fun A hA ↦ by
        rw [mem_filter, mem_powersetCard_univ] at hA
        rw [mem_powersetCard, subset_erase, card_erase_of_mem hA.2, hA.1]
        exact ⟨⟨subset_univ _, notMem_erase x₀ A⟩, rfl⟩)
      (fun A₁ h₁ A₂ h₂ heq ↦ by
        rw [← insert_erase (mem_filter.mp h₁).2, heq, insert_erase (mem_filter.mp h₂).2])
      (fun B hB ↦ by
        rw [mem_powersetCard, subset_erase] at hB
        exact ⟨insert x₀ B, mem_filter.mpr ⟨mem_powersetCard_univ.mpr
          (by rw [card_insert_of_notMem hB.1.2, hB.2]; omega), mem_insert_self _ _⟩,
          erase_insert hB.1.2⟩)
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ x₀), card_univ, hn,
      choose_two_mul_half_eq hk, Nat.mul_div_cancel_left _ (by decide)]
  have hL₂ : #L₂ = (2 * k - 1).choose (k + 2) := by
    have heq : L₂ = (univ.erase x₀).powersetCard (k + 2) := by
      ext A; simp only [L₂, mem_filter, mem_powersetCard, subset_erase, subset_univ, true_and,
        and_comm]
    rw [heq, card_powersetCard, card_erase_of_mem (mem_univ x₀), card_univ, hn]
  change #(L₀ ∪ L₁ ∪ L₂) = _
  rw [card_union_of_disjoint hdisj012, card_union_of_disjoint hdisj01, hL₀,
    show #L₁ = (2 * k).choose (k + 1) by rw [card_powersetCard, card_univ, hn], hL₂]

/-- Every lightning family on `2 * k` elements is intersecting. -/
theorem intersecting_lightningFamily {α : Type*} [Fintype α] [DecidableEq α] {x₀ : α} {k : ℕ}
    (hn : Fintype.card α = 2 * k) :
    ((lightningFamily x₀ k : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  intro A hA B hB hdisj; rw [mem_coe, mem_lightningFamily] at hA hB
  rcases hA with ⟨hAk, hAx⟩ | hAk1 | ⟨hAk2, _⟩ <;> rcases hB with ⟨hBk, hBx⟩ | hBk1 | ⟨hBk2, _⟩
  · exact disjoint_left.mp hdisj hAx hBx
  all_goals
    have hle := (A ∪ B).card_le_univ; rw [card_union_of_disjoint hdisj, hn] at hle; omega

private lemma card_powerset_filter_sub_one_le {α : Type*} {A : Finset α} (hA : 1 ≤ #A) :
    (A.powerset.filter fun B ↦ #A - 1 ≤ #B).card = #A + 1 := by
  have hcnt := card_powerset_filter_card_sub_le (A := A) (l := 1) hA
  rwa [sum_range_succ, range_one, sum_singleton, Nat.choose_zero_right, Nat.choose_one_right,
    add_comm] at hcnt

/-- Every lightning family `lightningFamily x₀ k` is `1`-temperate. -/
theorem isTemperate_lightningFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (k : ℕ) :
    IsTemperate (lightningFamily x₀ k) 1 := by
  rw [isTemperate_one_iff]; intro A hA; rw [mem_lightningFamily] at hA; rw [layerSubDeg_def]
  rcases hA with ⟨_, _⟩ | _ | ⟨_, hAnx⟩
  · refine (card_le_card (t := {A}) fun B hB ↦ ?_).trans (by rw [card_singleton]; omega)
    rw [mem_filter, mem_lightningFamily] at hB; have := card_le_card hB.2
    rcases hB.1 with ⟨_, _⟩ | _ | ⟨_, _⟩ <;> [exact mem_singleton.mpr
      (eq_of_subset_of_card_le hB.2 (by omega)); omega; omega]
  · refine (card_le_card (t := A.powerset.filter fun B ↦ #A - 1 ≤ #B) fun B hB ↦ ?_).trans_eq
      (card_powerset_filter_sub_one_le (by omega))
    rw [mem_filter, mem_lightningFamily] at hB; refine mem_filter.mpr ⟨mem_powerset.mpr hB.2, ?_⟩
    rcases hB.1 with ⟨_, _⟩ | _ | ⟨_, _⟩ <;> omega
  · refine (card_le_card (t := A.powerset.filter fun B ↦ #A - 1 ≤ #B) fun B hB ↦ ?_).trans_eq
      (card_powerset_filter_sub_one_le (by omega))
    rw [mem_filter, mem_lightningFamily] at hB; refine mem_filter.mpr ⟨mem_powerset.mpr hB.2, ?_⟩
    rcases hB.1 with ⟨_, hBx⟩ | _ | ⟨_, _⟩ <;> [exact absurd (hB.2 hBx) hAnx; omega; omega]

/-- Complement-exchange non-uniqueness for `lightningFamily` (`2 ≤ k`). -/
theorem lightningFamily_exchange {α : Type*} [Fintype α] [DecidableEq α] {x₀ : α} {k : ℕ}
    (hk : 2 ≤ k) (hn : Fintype.card α = 2 * k) {B : Finset α}
    (hB : B ∈ (univ : Finset α).powersetCard (k + 1)) (hx₀ : x₀ ∉ B) :
    let L' : Finset (Finset α) := insert Bᶜ ((lightningFamily x₀ k).erase B)
    (L' : Set (Finset α)).Intersecting ∧ IsTemperate L' 1 ∧
      #L' = #(lightningFamily x₀ k) ∧ L' ≠ lightningFamily x₀ k := by
  intro L'; have hB_card : #B = k + 1 := mem_powersetCard_univ.mp hB
  have hBc_card : #(Bᶜ) = k - 1 := by rw [card_compl, hn, hB_card]; omega
  have hBc_x₀ : x₀ ∈ Bᶜ := mem_compl.mpr hx₀
  have hB_in : B ∈ lightningFamily x₀ k := mem_lightningFamily.mpr (Or.inr (Or.inl hB_card))
  have hBc_not : Bᶜ ∉ lightningFamily x₀ k := by
    rw [mem_lightningFamily]; rintro (⟨_, _⟩ | _ | ⟨_, _⟩) <;> omega
  have hBc_not_er : Bᶜ ∉ (lightningFamily x₀ k).erase B := fun h ↦ hBc_not (erase_subset _ _ h)
  have hint : (L' : Set (Finset α)).Intersecting := by
    have hBc_inter : ∀ Z ∈ lightningFamily x₀ k, Z ≠ B → ¬ Disjoint Bᶜ Z := fun Z hZ hZB hdz ↦ by
      rw [mem_lightningFamily] at hZ; rcases hZ with ⟨_, hZx⟩ | hZk1 | ⟨hZk2, _⟩
      · exact disjoint_left.mp hdz hBc_x₀ hZx
      · have huniv : Bᶜ ∪ Z = univ := eq_univ_of_card _
          (by rw [card_union_of_disjoint hdz, hBc_card, hZk1, hn]; omega)
        exact hZB (by
          rw [← compl_compl B]; ext z; have hzu := huniv ▸ mem_univ z
          rw [mem_union] at hzu; rw [mem_compl]
          exact ⟨fun hzZ hzc ↦ disjoint_left.mp hdz hzc hzZ, fun hnot ↦ hzu.resolve_left hnot⟩)
      · have := (Bᶜ ∪ Z).card_le_univ; rw [card_union_of_disjoint hdz, hBc_card, hZk2, hn] at this
        omega
    intro X hX Y hY hdisj
    rcases mem_insert.mp (mem_coe.mp hX) with rfl | hXer <;>
      rcases mem_insert.mp (mem_coe.mp hY) with rfl | hYer
    · exact (by rw [← card_pos, hBc_card]; omega : (Bᶜ).Nonempty).ne_empty (disjoint_self.mp hdisj)
    · exact hBc_inter Y (erase_subset _ _ hYer) (ne_of_mem_erase hYer) hdisj
    · exact hBc_inter X (erase_subset _ _ hXer) (ne_of_mem_erase hXer) hdisj.symm
    · exact intersecting_lightningFamily hn (erase_subset _ _ hXer) (erase_subset _ _ hYer) hdisj
  have htemp : IsTemperate L' 1 := by
    rw [isTemperate_one_iff]; intro A hA; rw [layerSubDeg_def]
    rcases mem_insert.mp hA with rfl | hAer
    · refine (card_le_card (t := {Bᶜ}) fun Z hZ ↦ ?_).trans (by rw [card_singleton]; omega)
      rw [mem_filter] at hZ; rw [mem_singleton]
      rcases mem_insert.mp hZ.1 with rfl | hZer
      · rfl
      · have hZL := erase_subset _ _ hZer; have := card_le_card hZ.2
        rw [mem_lightningFamily] at hZL; rcases hZL with ⟨_, _⟩ | _ | ⟨_, _⟩ <;> omega
    · have hAL := erase_subset _ _ hAer; rw [mem_lightningFamily] at hAL
      rcases hAL with ⟨hAk, _⟩ | hAk1 | ⟨hAk2, hAnx⟩
      · refine (card_le_card (t := {Bᶜ, A}) fun Z hZ ↦ ?_).trans
          ((card_insert_le _ _).trans (by rw [card_singleton]; omega))
        rw [mem_filter] at hZ; rw [mem_insert, mem_singleton]
        rcases mem_insert.mp hZ.1 with rfl | hZer
        · exact Or.inl rfl
        · have hZL := erase_subset _ _ hZer; have := card_le_card hZ.2
          rw [mem_lightningFamily] at hZL; rcases hZL with ⟨_, _⟩ | _ | ⟨_, _⟩ <;>
            [exact Or.inr (eq_of_subset_of_card_le hZ.2 (by omega)); omega; omega]
      · have := card_powerset_filter_sub_one_le (A := A) (by omega : 1 ≤ #A)
        by_cases hx₀A : x₀ ∈ A
        · have hAer_not : A.erase x₀ ∉ L' := fun hmem ↦ by
            have hce : #(A.erase x₀) = k := by rw [card_erase_of_mem hx₀A, hAk1]; omega
            rcases mem_insert.mp hmem with heq | hm
            · rw [heq, hBc_card] at hce; omega
            · have hL := erase_subset _ _ hm; rw [mem_lightningFamily] at hL
              rcases hL with ⟨_, hxi⟩ | _ | ⟨_, _⟩ <;> [exact notMem_erase x₀ A hxi; omega; omega]
          have hAer_in : A.erase x₀ ∈ A.powerset.filter fun Z ↦ #A - 1 ≤ #Z := by
            rw [mem_filter, mem_powerset, card_erase_of_mem hx₀A, hAk1]
            exact ⟨erase_subset _ _, by omega⟩
          have hsub' : L'.filter (· ⊆ A) ⊆
              insert Bᶜ ((A.powerset.filter fun Z ↦ #A - 1 ≤ #Z).erase (A.erase x₀)) :=
            fun Z hZ ↦ by
              rw [mem_filter] at hZ; rcases mem_insert.mp hZ.1 with rfl | hZer
              · exact mem_insert_self _ _
              · have hZL := erase_subset _ _ hZer; rw [mem_lightningFamily] at hZL
                have hge : #A - 1 ≤ #Z := by
                  rcases hZL with ⟨_, _⟩ | _ | ⟨_, _⟩ <;>
                    [omega; omega; exact (by have := card_le_card hZ.2; omega)]
                exact mem_insert.mpr (Or.inr (mem_erase.mpr
                  ⟨fun heq ↦ hAer_not (heq ▸ hZ.1), mem_filter.mpr ⟨mem_powerset.mpr hZ.2, hge⟩⟩))
          have := card_erase_add_one hAer_in
          exact (card_le_card hsub').trans ((card_insert_le _ _).trans (by omega))
        · refine (card_le_card (t := {A}) fun Z hZ ↦ ?_).trans (by rw [card_singleton]; omega)
          rw [mem_filter] at hZ; rw [mem_singleton]; rcases mem_insert.mp hZ.1 with rfl | hZer
          · exact absurd (hZ.2 hBc_x₀) hx₀A
          · have hZL := erase_subset _ _ hZer; rw [mem_lightningFamily] at hZL
            rcases hZL with ⟨_, hZx⟩ | _ | ⟨_, _⟩ <;> [exact absurd (hZ.2 hZx) hx₀A;
              exact eq_of_subset_of_card_le hZ.2 (by omega);
              exact (by have := card_le_card hZ.2; omega)]
      · refine (card_le_card (t := A.powerset.filter fun Z ↦ #A - 1 ≤ #Z) fun Z hZ ↦ ?_).trans_eq
          (card_powerset_filter_sub_one_le (by omega))
        rw [mem_filter] at hZ; rw [mem_filter, mem_powerset]
        rcases mem_insert.mp hZ.1 with rfl | hZer
        · exact absurd (hZ.2 hBc_x₀) hAnx
        · have hZL := erase_subset _ _ hZer; rw [mem_lightningFamily] at hZL; refine ⟨hZ.2, ?_⟩
          rcases hZL with ⟨_, hZx⟩ | _ | ⟨_, _⟩ <;> [exact absurd (hZ.2 hZx) hAnx; omega; omega]
  exact ⟨hint, htemp, by rw [card_insert_of_notMem hBc_not_er, card_erase_add_one hB_in],
    fun heq ↦ hBc_not (heq ▸ mem_insert_self _ _)⟩

/-- Whenever `2 ≤ k` and `Fintype.card α = 2 * k`, there exists an intersecting `1`-temperate
family distinct from `lightningFamily x₀ k` of the same cardinality. -/
theorem exists_ne_lightningFamily_of_two_le {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α)
    {k : ℕ} (hk : 2 ≤ k) (hn : Fintype.card α = 2 * k) :
    ∃ ℱ : Finset (Finset α),
      (ℱ : Set (Finset α)).Intersecting ∧ IsTemperate ℱ 1 ∧
      #ℱ = #(lightningFamily x₀ k) ∧ ℱ ≠ lightningFamily x₀ k := by
  have hle : k + 1 ≤ #(univ.erase x₀) := by
    rw [card_erase_of_mem (mem_univ x₀), card_univ, hn]; omega
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hle
  exact ⟨_, lightningFamily_exchange hk hn (mem_powersetCard_univ.mpr hBcard)
    (fun h ↦ notMem_erase x₀ univ (hBsub h))⟩

private lemma choose_le_two_mul_outside {k i : ℕ} (hk : 2 ≤ k) (hi : i ≤ 2 * k)
    (hne1 : i ≠ k - 1) (hne2 : i ≠ k) (hne3 : i ≠ k + 1) :
    (2 * k).choose i ≤ (2 * k).choose (k + 2) := by
  have hsym : (2 * k).choose (k + 2) = (2 * k).choose (k - 2) := choose_symm_eq (by omega)
  rcases lt_or_ge i k with hlt | hge
  · rw [hsym]; exact choose_mono_le_half (a := 2 * k) (by omega) (by omega)
  · rw [← Nat.choose_symm hi, ← Nat.choose_symm (by omega : k + 2 ≤ 2 * k)]
    exact choose_mono_le_half (a := 2 * k) (by omega) (by omega)

private lemma rat_even_comb {C₀ C₁ C₂ a₀ a₁ a₂ : ℚ} (h₀ : C₀ ≠ 0) (h₁ : C₁ ≠ 0) (h₂ : C₂ ≠ 0) :
    (C₀ - C₂) * (2 * a₀ / C₀) + 2 * (C₁ - C₂) * (a₁ / C₁) +
      2 * C₂ * (a₀ / C₀ + a₁ / C₁ + a₂ / C₂) = 2 * (a₀ + a₁ + a₂) := by
  have hc : (C₀ - C₂) * (2 * a₀ / C₀) + 2 * (C₁ - C₂) * (a₁ / C₁) +
      2 * C₂ * (a₀ / C₀ + a₁ / C₁ + a₂ / C₂) =
      2 * (C₀ * (a₀ / C₀)) + 2 * (C₁ * (a₁ / C₁)) + 2 * (C₂ * (a₂ / C₂)) := by ring
  rw [hc, mul_div_cancel₀ _ h₀, mul_div_cancel₀ _ h₁, mul_div_cancel₀ _ h₂]; ring

/-- **Weak Even-`n` Intersecting Temperate Upper Bound**. -/
theorem two_mul_card_le_weak_even_of_intersecting_isTemperate {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} (hn : Fintype.card α = 2 * k)
    (hℱ_int : (ℱ : Set (Finset α)).Intersecting) (hℱ_temp : IsTemperate ℱ 1) :
    2 * #ℱ ≤ (2 * k).choose k + 2 * (2 * k).choose (k + 1) + (2 * k).choose (k + 2) := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk_eq : k = 0 := by omega
    subst hk_eq
    have h0 : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr (hℱ_int.ne_bot hA))
      have := (by simpa [hn] using A.card_le_univ : #A ≤ 0); omega
    rw [h0, card_empty]; simp
  · have := hℱ_int.card_le; rw [Fintype.card_finset, hn] at this; norm_num at this ⊢; omega
  · have hC₂_pos : (0 : ℚ) < ((2 * k).choose (k + 2) : ℚ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hC₂_le_C₁ : ((2 * k).choose (k + 2) : ℚ) ≤ ((2 * k).choose (k + 1) : ℚ) := by
      exact_mod_cast (by
        rw [← Nat.choose_symm (by omega : k + 2 ≤ 2 * k),
          ← Nat.choose_symm (by omega : k + 1 ≤ 2 * k)]
        exact choose_mono_le_half (a := 2 * k) (by omega) (by omega) :
          (2 * k).choose (k + 2) ≤ (2 * k).choose (k + 1))
    have hC₁_le_C₀ : ((2 * k).choose (k + 1) : ℚ) ≤ ((2 * k).choose k : ℚ) := by
      exact_mod_cast (by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k)]
        exact choose_mono_le_half (a := 2 * k) (by omega) (by omega) :
          (2 * k).choose (k + 1) ≤ (2 * k).choose k)
    have hC₂_le_C₀ := hC₂_le_C₁.trans hC₁_le_C₀
    have hC₁_pos := hC₂_pos.trans_le hC₂_le_C₁; have hC₀_pos := hC₁_pos.trans_le hC₁_le_C₀
    let I01 : Finset ℕ := {k - 1, k, k + 1}; let I2 : Finset ℕ := range (2 * k + 1) \ I01
    have hI01_sub : I01 ⊆ range (2 * k + 1) := fun i hi ↦ by
      simp only [I01, mem_insert, mem_singleton] at hi
      rw [mem_range]; rcases hi with rfl | rfl | rfl <;> omega
    let a₀ := #(ℱ # k); let a₁ := #(ℱ # (k - 1)) + #(ℱ # (k + 1)); let a₂ := ∑ i ∈ I2, #(ℱ # i)
    have hcard_split : #ℱ = a₀ + a₁ + a₂ := by
      rw [card_eq_sum_card_slice ℱ, hn, ← sum_sdiff hI01_sub]
      change (∑ i ∈ I2, #(ℱ # i)) + ∑ i ∈ I01, #(ℱ # i) = a₀ + a₁ + a₂
      rw [sum_insert (by simp; omega), sum_pair (by omega : k ≠ k + 1)]
      dsimp only [a₀, a₁, a₂]; omega
    have ha₀_le : 2 * (a₀ : ℚ) ≤ ((2 * k).choose k : ℚ) := by
      exact_mod_cast two_mul_card_slice_half_le_choose_of_intersecting hn hℱ_int
    have ha₁_le : (a₁ : ℚ) ≤ ((2 * k).choose (k + 1) : ℚ) := by
      have := card_slice_add_card_slice_compl_le_choose_of_intersecting hℱ_int
        (by rw [hn]; omega : k + 1 ≤ Fintype.card α)
      rw [hn, show 2 * k - (k + 1) = k - 1 by omega] at this
      exact_mod_cast (by dsimp only [a₁]; omega : a₁ ≤ (2 * k).choose (k + 1))
    have hlym := sum_card_slice_div_choose_le_two_of_isTemperate hℱ_temp hℱ_int.bot_notMem
    rw [hn, ← sum_sdiff hI01_sub, sum_insert (by simp; omega), sum_pair (by omega : k ≠ k + 1),
      choose_symm_eq (by omega : (k - 1) + (k + 1) = 2 * k)] at hlym
    have h01_rat : (#(ℱ # (k - 1)) : ℚ) / ((2 * k).choose (k + 1) : ℚ) +
        (#(ℱ # k) : ℚ) / ((2 * k).choose k : ℚ) +
        (#(ℱ # (k + 1)) : ℚ) / ((2 * k).choose (k + 1) : ℚ) =
        (a₀ : ℚ) / ((2 * k).choose k : ℚ) + (a₁ : ℚ) / ((2 * k).choose (k + 1) : ℚ) := by
      dsimp only [a₀, a₁]; push_cast; ring
    have hout_le : (a₂ : ℚ) / ((2 * k).choose (k + 2) : ℚ) ≤
        ∑ i ∈ I2, (#(ℱ # i) : ℚ) / ((2 * k).choose i : ℚ) := by
      rw [Nat.cast_sum, sum_div]; refine sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp (sdiff_subset hi))
      have hne : i ≠ k - 1 ∧ i ≠ k ∧ i ≠ k + 1 := by simpa [I01] using (mem_sdiff.mp hi).2
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.choose_pos hi_le))
        (Nat.cast_le.mpr (choose_le_two_mul_outside hk2 hi_le hne.1 hne.2.1 hne.2.2))
    have hcomb : (a₀ : ℚ) / ((2 * k).choose k : ℚ) + (a₁ : ℚ) / ((2 * k).choose (k + 1) : ℚ) +
        (a₂ : ℚ) / ((2 * k).choose (k + 2) : ℚ) ≤ 2 := by
      change (∑ i ∈ I2, (#(ℱ # i) : ℚ) / ((2 * k).choose i : ℚ)) + _ ≤ 2 at hlym; linarith
    have hid := rat_even_comb hC₀_pos.ne' hC₁_pos.ne' hC₂_pos.ne'
      (a₀ := (a₀ : ℚ)) (a₁ := (a₁ : ℚ)) (a₂ := (a₂ : ℚ))
    rw [← Nat.cast_add, ← Nat.cast_add, ← hcard_split] at hid
    have := mul_le_mul_of_nonneg_left ((div_le_one hC₀_pos).mpr ha₀_le) (sub_nonneg.mpr hC₂_le_C₀)
    have := mul_le_mul_of_nonneg_left ((div_le_one hC₁_pos).mpr ha₁_le)
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (sub_nonneg.mpr hC₂_le_C₁))
    have := mul_le_mul_of_nonneg_left hcomb (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hC₂_pos.le)
    exact_mod_cast (by linarith : (2 * (#ℱ : ℚ) ≤ ((2 * k).choose k : ℚ) +
      2 * ((2 * k).choose (k + 1) : ℚ) + ((2 * k).choose (k + 2) : ℚ)))

/-- Strict gap between `2 * #(lightningFamily x₀ k)` and the weak LYM bound (`2 ≤ k`). -/
theorem two_mul_card_lightningFamily_lt_weak_even {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ : α} {k : ℕ} (hk : 2 ≤ k) (hn : Fintype.card α = 2 * k) :
    2 * #(lightningFamily x₀ k) <
      (2 * k).choose k + 2 * (2 * k).choose (k + 1) + (2 * k).choose (k + 2) := by
  rw [card_lightningFamily hn]
  have h2k_half : 2 * ((2 * k).choose k / 2) = (2 * k).choose k := by
    rw [choose_two_mul_half_eq (by omega : 1 ≤ k), Nat.mul_div_cancel_left _ (by decide)]
  have hpascal : (2 * k).choose (k + 2) =
      (2 * k - 1).choose (k + 1) + (2 * k - 1).choose (k + 2) := by
    rw [show 2 * k = (2 * k - 1) + 1 by omega, show k + 2 = (k + 1) + 1 by omega]
    exact Nat.choose_succ_succ (2 * k - 1) (k + 1)
  have hstrict : (2 * k - 1).choose (k + 2) < (2 * k - 1).choose (k + 1) := by
    rcases eq_or_lt_of_le hk with rfl | _
    · decide
    · exact Nat.lt_of_mul_lt_mul_right (by
        rw [Nat.choose_succ_right_eq (2 * k - 1) (k + 1)]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega)) :
          (2 * k - 1).choose (k + 2) * (k + 2) < (2 * k - 1).choose (k + 1) * (k + 2))
  omega

/-- Unconditional lower bound from the lightning family for `1 ≤ k`. -/
theorem lightning_bound_le_intersectingTemperateMax {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) ≤
      intersectingTemperateMax (2 * k) := by
  let x₀ : Fin (2 * k) := ⟨0, by omega⟩
  exact (card_lightningFamily (α := Fin (2 * k)) (x₀ := x₀) (k := k)
    (Fintype.card_fin _)).ge.trans (le_intersectingTemperateMax_of_intersecting_isTemperate
      (Fintype.card_fin _) (intersecting_lightningFamily (Fintype.card_fin _))
      (isTemperate_lightningFamily x₀ k))

/-- Upper-bound characterization of `IntersectingTemperateEvenConjectureAt k` (`1 ≤ k`). -/
theorem intersectingTemperateEvenConjectureAt_iff {k : ℕ} (hk : 1 ≤ k) :
    IntersectingTemperateEvenConjectureAt k ↔ intersectingTemperateMax (2 * k) ≤
      (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) :=
  ⟨fun h ↦ (h hk).le, fun h _ ↦ le_antisymm h (lightning_bound_le_intersectingTemperateMax hk)⟩

private lemma intersecting_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {ℱ : Finset (Finset α)} :
    ((ℱ.image (·.map e.toEmbedding) : Finset (Finset β)) : Set (Finset β)).Intersecting ↔
      (ℱ : Set (Finset α)).Intersecting := by
  refine ⟨fun h A hA B hB ↦ ?_, fun h A' hA' B' hB' ↦ ?_⟩
  · simpa [Finset.disjoint_map] using
      h (mem_coe.mpr (mem_image_of_mem _ hA)) (mem_coe.mpr (mem_image_of_mem _ hB))
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    rw [Finset.disjoint_map]; exact h hA hB

/-- Equivalence between `IntersectingTemperateEvenConjectureAt k` and any `Fintype α`. -/
theorem intersectingTemperateEvenConjectureAt_iff_fintype {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : Fintype.card α = 2 * k) :
    IntersectingTemperateEvenConjectureAt k ↔
      (1 ≤ k → ∀ ℱ : Finset (Finset α),
        (ℱ : Set (Finset α)).Intersecting → IsTemperate ℱ 1 →
          #ℱ ≤ (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)) := by
  refine ⟨fun hconj hk ℱ h_int h_temp ↦
    (le_intersectingTemperateMax_of_intersecting_isTemperate hn h_int h_temp).trans_eq (hconj hk),
    fun h hk ↦ le_antisymm ?_ (lightning_bound_le_intersectingTemperateMax hk)⟩
  rw [intersectingTemperateMax_le_iff]; intro ℱ h_int h_temp
  let e : Fin (2 * k) ≃ α := (Fintype.equivFinOfCardEq hn).symm
  rw [← card_image_of_injective ℱ (map_injective e.toEmbedding)]
  exact h hk (ℱ.image (·.map e.toEmbedding))
    ((intersecting_image_equiv e).mpr h_int) ((isTemperate_image_equiv e).mpr h_temp)

/-- Conditional transfer of `IntersectingTemperateEvenConjectureAt` to `Fintype α`. -/
theorem card_le_of_intersectingTemperateEvenConjectureAt {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : Fintype.card α = 2 * k) (hconj : IntersectingTemperateEvenConjectureAt k)
    (hk : 1 ≤ k) {ℱ : Finset (Finset α)} (hℱ_int : (ℱ : Set (Finset α)).Intersecting)
    (hℱ_temp : IsTemperate ℱ 1) :
    #ℱ ≤ (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) :=
  (intersectingTemperateEvenConjectureAt_iff_fintype hn).mp hconj hk ℱ hℱ_int hℱ_temp

/-- Unconditional `k = 0` base case (vacuous since `¬ (1 ≤ 0)`). -/
theorem intersectingTemperateEvenConjectureAt_zero : IntersectingTemperateEvenConjectureAt 0 :=
  fun h ↦ absurd h (by decide)

/-- Unconditional `k = 1` base case (`n = 2`): `intersectingTemperateMax 2 = 2`. -/
theorem intersectingTemperateEvenConjectureAt_one : IntersectingTemperateEvenConjectureAt 1 := by
  rw [intersectingTemperateEvenConjectureAt_iff (by decide), intersectingTemperateMax_le_iff]
  intro ℱ h_int h_temp
  have := two_mul_card_le_weak_even_of_intersecting_isTemperate (k := 1) (Fintype.card_fin 2)
    h_int h_temp
  norm_num at this ⊢; omega

/-- Unconditional `k = 2` base case (`n = 4`): `intersectingTemperateMax 4 = 7`. -/
theorem intersectingTemperateEvenConjectureAt_two : IntersectingTemperateEvenConjectureAt 2 := by
  rw [intersectingTemperateEvenConjectureAt_iff (by decide), intersectingTemperateMax_le_iff]
  intro ℱ h_int h_temp
  have := two_mul_card_le_weak_even_of_intersecting_isTemperate (k := 2) (Fintype.card_fin 4)
    h_int h_temp
  have : (2 * 2).choose 2 + 2 * (2 * 2).choose (2 + 1) + (2 * 2).choose (2 + 2) = 15 := by decide
  have : (2 * 2).choose 2 / 2 + (2 * 2).choose (2 + 1) + (2 * 2 - 1).choose (2 + 2) = 7 := by decide
  omega

/-- **Rational conjecture equivalence for `1 ≤ k`**: `IntersectingTemperateEvenConjectureAt k`
holds iff `(intersectingTemperateMax (2 * k) : ℚ)` equals
`(1 / 2) * (2 * k).choose k + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)`. -/
theorem intersectingTemperateEvenConjectureAt_iff_fin_rat {k : ℕ} (hk : 1 ≤ k) :
    IntersectingTemperateEvenConjectureAt k ↔
      (intersectingTemperateMax (2 * k) : ℚ) =
        (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) +
          ((2 * k).choose (k + 1) : ℚ) + ((2 * k - 1).choose (k + 2) : ℚ) := by
  rw [intersectingTemperateEvenConjectureAt_def]
  have hcast :
      (((2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) : ℕ) : ℚ) =
        (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) +
          ((2 * k).choose (k + 1) : ℚ) + ((2 * k - 1).choose (k + 2) : ℚ) := by
    push_cast
    rw [cast_choose_div_two hk]
  refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
  · rw [h hk]
    exact hcast
  · exact Nat.cast_injective (R := ℚ) (h.trans hcast.symm)

/-- **Lightning construction summary on `Fin (2 * k)` (`1 ≤ k`)**: characterizes membership,
proves intersecting and `1`-temperate properties, computes the exact rational cardinality, and
deduces optimality conditional on `IntersectingTemperateEvenConjectureAt k`. -/
theorem lightning_fin_summary {k : ℕ} (hk : 1 ≤ k) :
    let x₀ : Fin (2 * k) := ⟨0, by omega⟩
    let L : Finset (Finset (Fin (2 * k))) := lightningFamily x₀ k
    (∀ A : Finset (Fin (2 * k)),
      A ∈ L ↔ (#A = k ∧ x₀ ∈ A) ∨ #A = k + 1 ∨ (#A = k + 2 ∧ x₀ ∉ A)) ∧
      (L : Set (Finset (Fin (2 * k)))).Intersecting ∧
      IsTemperate L 1 ∧
      (#L : ℚ) = (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) +
        ((2 * k).choose (k + 1) : ℚ) + ((2 * k - 1).choose (k + 2) : ℚ) ∧
      (IntersectingTemperateEvenConjectureAt k → #L = intersectingTemperateMax (2 * k)) := by
  intro x₀ L
  have hcard : #L = (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) :=
    card_lightningFamily (Fintype.card_fin _)
  refine ⟨fun _ ↦ mem_lightningFamily, intersecting_lightningFamily (Fintype.card_fin _),
    isTemperate_lightningFamily x₀ k, ?_, fun hconj ↦ ?_⟩
  · rw [hcard]
    push_cast
    rw [cast_choose_div_two hk]
  · rw [hcard, (intersectingTemperateEvenConjectureAt_def k).mp hconj hk]

/-- **Complement-exchange non-uniqueness (`2 ≤ k`)**: on `Fin (2 * k)`, there exists an
intersecting `1`-temperate family `L' ≠ lightningFamily x₀ k` of the same cardinality (hence
also extremal under `IntersectingTemperateEvenConjectureAt k`). -/
theorem lightning_exchange_nonunique_fin {k : ℕ} (hk : 2 ≤ k) :
    let x₀ : Fin (2 * k) := ⟨0, by omega⟩
    ∃ L' : Finset (Finset (Fin (2 * k))),
      L' ≠ lightningFamily x₀ k ∧
      (L' : Set (Finset (Fin (2 * k)))).Intersecting ∧
      IsTemperate L' 1 ∧
      #L' = #(lightningFamily x₀ k) ∧
      (IntersectingTemperateEvenConjectureAt k → #L' = intersectingTemperateMax (2 * k)) := by
  intro x₀
  obtain ⟨L', h_int, h_temp, h_card, h_ne⟩ :=
    exists_ne_lightningFamily_of_two_le x₀ hk (Fintype.card_fin _)
  refine ⟨L', h_ne, h_int, h_temp, h_card, fun hconj ↦ ?_⟩
  rw [h_card, card_lightningFamily (Fintype.card_fin _),
    (intersectingTemperateEvenConjectureAt_def k).mp hconj (by omega)]

/-- Sharpness of `2 ≤ k` for complement exchange at `k = 1`: on `Fin 2`, no `2`-element
subset avoids `0`, so the `(k + 1)`-layer exchange pool is empty. -/
theorem lightning_exchange_empty_k_one :
    ((univ : Finset (Fin 2)).powersetCard 2).filter ((0 : Fin 2) ∉ ·) = ∅ := by
  decide

/-- **Weak even-`n` rational LYM upper bound**: every intersecting `1`-temperate
family on `Fin (2 * k)` (and hence `intersectingTemperateMax (2 * k)`) has cardinality at most
`(1 / 2) * (2 * k).choose k + (2 * k).choose (k + 1) + (1 / 2) * (2 * k).choose (k + 2)`. -/
theorem weak_even_bound_rat_fin (k : ℕ) :
    (∀ ℱ : Finset (Finset (Fin (2 * k))),
      (ℱ : Set (Finset (Fin (2 * k)))).Intersecting → IsTemperate ℱ 1 →
        (#ℱ : ℚ) ≤ (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) + ((2 * k).choose (k + 1) : ℚ) +
          (1 / 2 : ℚ) * ((2 * k).choose (k + 2) : ℚ)) ∧
      (intersectingTemperateMax (2 * k) : ℚ) ≤
        (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) + ((2 * k).choose (k + 1) : ℚ) +
          (1 / 2 : ℚ) * ((2 * k).choose (k + 2) : ℚ) := by
  have hmem : ∀ ℱ : Finset (Finset (Fin (2 * k))),
      (ℱ : Set (Finset (Fin (2 * k)))).Intersecting → IsTemperate ℱ 1 →
        (#ℱ : ℚ) ≤ (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) + ((2 * k).choose (k + 1) : ℚ) +
          (1 / 2 : ℚ) * ((2 * k).choose (k + 2) : ℚ) := fun ℱ h_int h_temp ↦ by
    have hle : (2 * (#ℱ : ℚ)) ≤ ((2 * k).choose k : ℚ) + 2 * ((2 * k).choose (k + 1) : ℚ) +
        ((2 * k).choose (k + 2) : ℚ) := by
      exact_mod_cast two_mul_card_le_weak_even_of_intersecting_isTemperate
        (Fintype.card_fin _) h_int h_temp
    linarith
  obtain ⟨ℱ, h_int, h_temp, hcard⟩ := exists_card_eq_intersectingTemperateMax (2 * k)
  refine ⟨hmem, ?_⟩
  rw [← hcard]
  exact hmem ℱ h_int h_temp

/-- **Strict gap between the lightning construction and the weak LYM bound (`2 ≤ k`)**:
for `2 ≤ k`, `#(lightningFamily x₀ k)` is strictly smaller than the rational weak bound. -/
theorem lightning_lt_weak_even_rat_fin {k : ℕ} (hk : 2 ≤ k) :
    let x₀ : Fin (2 * k) := ⟨0, by omega⟩
    (#(lightningFamily x₀ k) : ℚ) <
      (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) + ((2 * k).choose (k + 1) : ℚ) +
        (1 / 2 : ℚ) * ((2 * k).choose (k + 2) : ℚ) := by
  intro x₀
  have hlt : (2 * (#(lightningFamily x₀ k) : ℚ)) <
      ((2 * k).choose k : ℚ) + 2 * ((2 * k).choose (k + 1) : ℚ) +
        ((2 * k).choose (k + 2) : ℚ) := by
    exact_mod_cast two_mul_card_lightningFamily_lt_weak_even (x₀ := x₀) hk (Fintype.card_fin _)
  linarith

/-- **Restricted Three-Layer Even Conjecture**: for `1 ≤ k`, every intersecting
`1`-temperate family on `Fin (2 * k)` contained in the union of layers `k`, `k + 1`, and `k + 2`
has cardinality at most
`(2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)`. -/
def IntersectingTemperateEvenThreeLayerConjectureAt (k : ℕ) : Prop :=
  1 ≤ k → ∀ ℱ : Finset (Finset (Fin (2 * k))),
    (ℱ : Set (Finset (Fin (2 * k)))).Intersecting → IsTemperate ℱ 1 →
    ℱ ⊆ (univ : Finset (Fin (2 * k))).powersetCard k ∪
      (univ : Finset (Fin (2 * k))).powersetCard (k + 1) ∪
      (univ : Finset (Fin (2 * k))).powersetCard (k + 2) →
    #ℱ ≤ (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)

/-- Definitional unfolding of `IntersectingTemperateEvenThreeLayerConjectureAt`. -/
theorem intersectingTemperateEvenThreeLayerConjectureAt_def (k : ℕ) :
    IntersectingTemperateEvenThreeLayerConjectureAt k ↔
      (1 ≤ k → ∀ ℱ : Finset (Finset (Fin (2 * k))),
        (ℱ : Set (Finset (Fin (2 * k)))).Intersecting → IsTemperate ℱ 1 →
        ℱ ⊆ (univ : Finset (Fin (2 * k))).powersetCard k ∪
          (univ : Finset (Fin (2 * k))).powersetCard (k + 1) ∪
          (univ : Finset (Fin (2 * k))).powersetCard (k + 2) →
        #ℱ ≤ (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)) :=
  Iff.rfl

/-- Rational layer-membership characterization of `IntersectingTemperateEvenThreeLayerConjectureAt`
for `1 ≤ k`. -/
theorem intersectingTemperateEvenThreeLayerConjectureAt_iff {k : ℕ} (hk : 1 ≤ k) :
    IntersectingTemperateEvenThreeLayerConjectureAt k ↔
      ∀ ℱ : Finset (Finset (Fin (2 * k))),
        (ℱ : Set (Finset (Fin (2 * k)))).Intersecting → IsTemperate ℱ 1 →
        (∀ A ∈ ℱ, #A = k ∨ #A = k + 1 ∨ #A = k + 2) →
        (#ℱ : ℚ) ≤ (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) +
          ((2 * k).choose (k + 1) : ℚ) + ((2 * k - 1).choose (k + 2) : ℚ) := by
  rw [intersectingTemperateEvenThreeLayerConjectureAt_def]
  have hmem_iff : ∀ ℱ : Finset (Finset (Fin (2 * k))),
      (ℱ ⊆ (univ : Finset (Fin (2 * k))).powersetCard k ∪
        (univ : Finset (Fin (2 * k))).powersetCard (k + 1) ∪
        (univ : Finset (Fin (2 * k))).powersetCard (k + 2)) ↔
      (∀ A ∈ ℱ, #A = k ∨ #A = k + 1 ∨ #A = k + 2) := fun ℱ ↦ by
    simp only [subset_iff, mem_union, mem_powersetCard_univ, or_assoc]
  have hcast :
      (((2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) : ℕ) : ℚ) =
        (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) +
          ((2 * k).choose (k + 1) : ℚ) + ((2 * k - 1).choose (k + 2) : ℚ) := by
    push_cast
    rw [cast_choose_div_two hk]
  refine ⟨fun h ℱ h_int h_temp hlayers ↦ ?_, fun h _ ℱ h_int h_temp hsub ↦ ?_⟩
  · have hle := h hk ℱ h_int h_temp ((hmem_iff ℱ).mpr hlayers)
    exact (Nat.cast_le (α := ℚ).mpr hle).trans_eq hcast
  · have hle := h ℱ h_int h_temp ((hmem_iff ℱ).mp hsub)
    rw [← hcast] at hle
    exact_mod_cast hle

/-- Conditional implication from `IntersectingTemperateEvenConjectureAt k` to the restricted
three-layer conjecture `IntersectingTemperateEvenThreeLayerConjectureAt k`. -/
theorem intersectingTemperateEvenThreeLayerConjectureAt_of_conj {k : ℕ}
    (hconj : IntersectingTemperateEvenConjectureAt k) :
    IntersectingTemperateEvenThreeLayerConjectureAt k := by
  rw [intersectingTemperateEvenThreeLayerConjectureAt_def]
  intro hk ℱ h_int h_temp _
  exact card_le_of_intersectingTemperateEvenConjectureAt (Fintype.card_fin _) hconj hk
    h_int h_temp

/-- Unconditional `k ∈ {0, 1, 2}` base cases for `IntersectingTemperateEvenConjectureAt`.
-/
theorem intersectingTemperateEvenConjectureAt_base_cases :
    IntersectingTemperateEvenConjectureAt 0 ∧
      IntersectingTemperateEvenConjectureAt 1 ∧
      IntersectingTemperateEvenConjectureAt 2 :=
  ⟨intersectingTemperateEvenConjectureAt_zero,
    intersectingTemperateEvenConjectureAt_one,
    intersectingTemperateEvenConjectureAt_two⟩

/-- Unconditional `k ∈ {0, 1, 2}` base cases for
`IntersectingTemperateEvenThreeLayerConjectureAt`. -/
theorem intersectingTemperateEvenThreeLayerConjectureAt_base_cases :
    IntersectingTemperateEvenThreeLayerConjectureAt 0 ∧
      IntersectingTemperateEvenThreeLayerConjectureAt 1 ∧
      IntersectingTemperateEvenThreeLayerConjectureAt 2 :=
  ⟨intersectingTemperateEvenThreeLayerConjectureAt_of_conj
      intersectingTemperateEvenConjectureAt_zero,
    intersectingTemperateEvenThreeLayerConjectureAt_of_conj
      intersectingTemperateEvenConjectureAt_one,
    intersectingTemperateEvenThreeLayerConjectureAt_of_conj
      intersectingTemperateEvenConjectureAt_two⟩

end EvenWeakAndLightning

/-! ### 3. Concrete `[Nontrivial]` witnesses for Section 3 -/

section Witnesses

/-- `[Nontrivial]` `Fin 4` witness exercising chain expectation equality, lightning optimality,
complement-exchange non-uniqueness, and strict gap below the weak even bound. -/
theorem exists_section3_witnesses_fin_four :
    Nontrivial (Fin 4) ∧
      (∃ (ℱeq : Finset (Finset (Fin 4))) (A B₁ B₂ : Finset (Fin 4)),
        ∅ ∉ ℱeq ∧ IsTemperate ℱeq 1 ∧
        (∑ f : Numbering (Fin 4), (#(prefixSubfamily f ℱeq) : ℚ)) / ((4 : ℕ)! : ℚ) = 2 ∧
        IsChainMaximal ℱeq A ∧ layerSubDeg ℱeq A = #A + 1 ∧
        B₁ ∈ ℱeq ∧ B₂ ∈ ℱeq ∧ B₁ ⊂ A ∧ B₂ ⊂ A ∧ #B₁ = 1 ∧ #B₂ = #A - 1 ∧ #B₁ ≠ #B₂) ∧
      (let x₀ : Fin (2 * 2) := ⟨0, by decide⟩
      let L : Finset (Finset (Fin 4)) := lightningFamily x₀ 2
      ∃ L' : Finset (Finset (Fin 4)), L' ≠ L ∧
        (L : Set (Finset (Fin 4))).Intersecting ∧ IsTemperate L 1 ∧
        (L' : Set (Finset (Fin 4))).Intersecting ∧ IsTemperate L' 1 ∧
        #L = 7 ∧ #L' = 7 ∧
        (#L : ℚ) < (1 / 2 : ℚ) * ((4 : ℕ).choose 2 : ℚ) + ((4 : ℕ).choose 3 : ℚ) +
          (1 / 2 : ℚ) * ((4 : ℕ).choose 4 : ℚ)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · let ℱeq : Finset (Finset (Fin 4)) := {{0}, {1}, {0, 1, 2}, {0, 1, 3}, univ}
    have h0 : (∅ : Finset (Fin 4)) ∉ ℱeq := by decide
    have htemp : IsTemperate ℱeq 1 := by rw [isTemperate_iff_card_filter]; decide
    have c04 : #(ℱeq # 0) = 0 ∧ #(ℱeq # 1) = 2 ∧ #(ℱeq # 2) = 0 ∧ #(ℱeq # 3) = 2 ∧
        #(ℱeq # 4) = 1 := by decide
    have hslice : ∑ i ∈ range (4 + 1), (#(ℱeq # i) : ℚ) / ((4 : ℕ).choose i : ℚ) = 2 := by
      simp only [sum_range_succ, range_zero, sum_empty, zero_add]
      rw [c04.1, c04.2.1, c04.2.2.1, c04.2.2.2.1, c04.2.2.2.2]
      norm_num
    obtain ⟨h_exp_eq, _, h_cm_prop⟩ := chain_intersection_expectation_le_two_fin htemp h0
    have hexp : (∑ f : Numbering (Fin 4), (#(prefixSubfamily f ℱeq) : ℚ)) / ((4 : ℕ)! : ℚ) =
        2 := h_exp_eq.trans hslice
    have hcm := IsChainMaximal.of_maximal
      (⟨by decide, fun D _ _ ↦ subset_univ D⟩ : Maximal (· ∈ ℱeq) (univ : Finset (Fin 4)))
    exact ⟨ℱeq, univ, {0}, {0, 1, 2}, h0, htemp, hexp, hcm, (h_cm_prop hexp hcm).1,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · dsimp only
    let x₀ : Fin (2 * 2) := ⟨0, by decide⟩
    let L : Finset (Finset (Fin 4)) := lightningFamily x₀ 2
    obtain ⟨_, hL_int, hL_temp, hL_rat, _⟩ := lightning_fin_summary (k := 2) (by decide)
    obtain ⟨L', h_ne, hL'_int, hL'_temp, h_card_eq, _⟩ :=
      lightning_exchange_nonunique_fin (k := 2) (by decide)
    have hc1 : (2 * 2).choose 2 = 6 := by decide
    have hc2 : (2 * 2).choose (2 + 1) = 4 := by decide
    have hc3 : (2 * 2 - 1).choose (2 + 2) = 0 := by decide
    have hL_card : #L = 7 := Nat.cast_injective (R := ℚ) (by rw [hL_rat, hc1, hc2, hc3]; norm_num)
    have hL_lt := lightning_lt_weak_even_rat_fin (k := 2) (by decide)
    refine ⟨L', h_ne, hL_int, hL_temp, hL'_int, hL'_temp, hL_card, h_card_eq.trans hL_card, ?_⟩
    simpa using hL_lt

/-- `[Nontrivial]` `Fin 5` witness exercising odd-`n` extremal uniqueness (`intersectingTemperateMax
5 = 15`), together with non-temperate intersecting, non-intersecting `1`-temperate, and strict
sub-extremal families. -/
theorem exists_section3_witnesses_fin_five :
    Nontrivial (Fin 5) ∧
      (intersectingTemperateMax 5 = 15 ∧
        let ℳ : Finset (Finset (Fin 5)) :=
          (univ : Finset (Fin 5)).powersetCard 3 ∪ (univ : Finset (Fin 5)).powersetCard 4
        (ℳ : Set (Finset (Fin 5))).Intersecting ∧ IsTemperate ℳ 1 ∧ #ℳ = 15 ∧
        ∀ ℱ : Finset (Finset (Fin 5)),
          (ℱ : Set (Finset (Fin 5))).Intersecting → IsTemperate ℱ 1 → #ℱ = 15 → ℱ = ℳ) ∧
      (∃ ℱstar ℱmid ℱsub : Finset (Finset (Fin 5)),
        (ℱstar : Set (Finset (Fin 5))).Intersecting ∧ ¬ IsTemperate ℱstar 1 ∧ 15 < #ℱstar ∧
        IsTemperate ℱmid 1 ∧ ¬ (ℱmid : Set (Finset (Fin 5))).Intersecting ∧ 15 < #ℱmid ∧
        (ℱsub : Set (Finset (Fin 5))).Intersecting ∧ IsTemperate ℱsub 1 ∧ #ℱsub < 15) := by
  obtain ⟨_, ⟨hM_int, hM_temp, hM_card⟩, hmax⟩ :=
    odd_intersecting_temperate_max_fin (k := 3) (by decide)
  have hmax5 : intersectingTemperateMax 5 = 15 := by
    rw [show (5 : ℕ) = 2 * 3 - 1 by decide, hmax]
    decide
  refine ⟨inferInstance, ⟨hmax5, ?_⟩, ?_⟩
  · dsimp only
    refine ⟨hM_int, hM_temp, by rw [hM_card]; decide, fun ℱ h_int h_temp h15 ↦ ?_⟩
    exact (odd_intersecting_temperate_extremal_iff_fin (k := 3) (by decide) (by decide) ℱ).mp
      ⟨h_int, h_temp, by rw [hmax5, h15]⟩
  · let ℱstar : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powerset.filter ((0 : Fin 5) ∈ ·)
    let ℱmid : Finset (Finset (Fin 5)) := middleLayers 2 (univ : Finset (Fin 5))
    let ℱsub : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powersetCard 3
    have hstar_card : #ℱstar = 16 := by decide
    have hstar_not_temp : ¬ IsTemperate ℱstar 1 := fun htemp ↦ by
      have hdeg := isTemperate_one_iff.mp htemp univ
        (mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, mem_univ _⟩)
      have hfilt : ℱstar.filter (· ⊆ univ) = ℱstar := filter_true_of_mem fun _ _ ↦ subset_univ _
      rw [layerSubDeg_def, hfilt, hstar_card, card_univ, Fintype.card_fin] at hdeg
      omega
    have hmid_card : #ℱmid = 20 := by
      rw [card_middleLayers_univ, Fintype.card_fin]
      decide
    have hmid_not_int : ¬ (ℱmid : Set (Finset (Fin 5))).Intersecting := fun hint ↦
      hint (mem_middleLayers.mpr ⟨subset_univ ({0, 1} : Finset (Fin 5)), by
        rw [mem_middleLayerIndices, card_univ, Fintype.card_fin]; decide⟩)
        (mem_middleLayers.mpr ⟨subset_univ ({2, 3} : Finset (Fin 5)), by
          rw [mem_middleLayerIndices, card_univ, Fintype.card_fin]; decide⟩) (by decide)
    have hsub_int : (ℱsub : Set (Finset (Fin 5))).Intersecting := fun A hA B hB hdisj ↦ by
      rw [mem_coe, mem_powersetCard_univ] at hA hB
      have hle := (A ∪ B).card_le_univ
      rw [card_union_of_disjoint hdisj, hA, hB, Fintype.card_fin] at hle
      omega
    have hsub_temp : IsTemperate ℱsub 1 := isTemperate_of_card_mem_Icc (l := 3) fun A hA ↦ by
      rw [mem_powersetCard_univ] at hA
      omega
    have hsub_card : #ℱsub = 10 := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      decide
    exact ⟨ℱstar, ℱmid, ℱsub, fun A hA B hB hdisj ↦ disjoint_left.mp hdisj
        (mem_filter.mp (mem_coe.mp hA)).2 (mem_filter.mp (mem_coe.mp hB)).2,
      hstar_not_temp, by rw [hstar_card]; decide,
      isTemperate_middleLayers 1 _, hmid_not_int, by rw [hmid_card]; decide,
      hsub_int, hsub_temp, by rw [hsub_card]; decide⟩

end Witnesses

end Papers.arxiv_2406_18437
