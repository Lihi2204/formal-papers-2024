module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Jaber, Shachar Lovett, Anthony
   Ostuni, "Strong Bounds for Skew-Corner-Free Sets", arXiv:2404.07380,
   https://arxiv.org/abs/2404.07380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.RegularBohr
public import Papers.arxiv_2404_07380.Defs

import PaperLib.Combinatorics.Additive.BohrDilationBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2404_07380.AbelianGroup
import Papers.arxiv_2404_07380.AbelianSpread
import Papers.arxiv_2404_07380.SpreadSets

/-!
# Main Skew-Corner-Free Bounds for Finite Abelian Groups and Integer Intervals

This module formalizes Section 4 (`ostuni_2025.tex`, lines 663–675 and 765–777) and the
integer-interval theorem (`thm:corners_bounds_int`, `ostuni_2025.tex`, lines 123–125) of
`arXiv:2404.07380`:

- `Papers.arxiv_2404_07380.skewCornerFree_card_le_exp_abelian` (`thm:corner_bounds_Abelian`):
  any skew-corner-free subset `A ⊆ G × G` of a finite additive abelian group `G` satisfies
  `|A| ≤ exp(-c * (log |G|)^(1/12)) * |G|^2` for a universal constant `c > 0`.
- `Papers.arxiv_2404_07380.skewCornerFree_card_le_exp_Ico`:
  half-open integer interval analogue on `[0, n) × [0, n)`, proved by embedding into
  `ZMod (2 * n) × ZMod (2 * n)`.
- `Papers.arxiv_2404_07380.skewCornerFree_card_le_exp_Icc` (`thm:corners_bounds_int`):
  any skew-corner-free subset `A ⊆ [1, n] × [1, n]` satisfies
  `|A| ≤ exp(-c * (log n)^(1/12)) * n^2` for a universal constant `c > 0`.

## Source correspondence

- Theorem `\label{thm:corner_bounds_Abelian}` (`ostuni_2025.tex:665-670, 765-777`):
  `skewCornerFree_card_le_exp_abelian`
- Theorem `\label{thm:corners_bounds_int}` (`ostuni_2025.tex:123-125, 672-674`):
  `skewCornerFree_card_le_exp_Icc` (via `skewCornerFree_card_le_exp_Ico`)
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Elementary Bounds and Parameter Estimates -/

section Helpers

private lemma card_le_half_sq_of_isSkewCornerFree
    {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset (G × G)) (hG : 2 ≤ Fintype.card G)
    (hA : IsSkewCornerFree (A : Set (G × G))) :
    (#A : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ) ^ 2 := by
  classical
  by_cases hA0 : A = ∅
  · subst hA0
    simp only [card_empty, Nat.cast_zero]
    positivity
  have hG2 : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun x ↦ #(columnSlice A x)) Finset.univ_nonempty
  set k : ℕ := #(columnSlice A x₀)
  by_cases hk : k ≤ 1
  · have hsum : #A ≤ Fintype.card G * k := by
      rw [← sum_card_columnSlice_eq A]
      calc
        ∑ x : G, #(columnSlice A x) ≤ ∑ _x : G, k :=
          Finset.sum_le_sum fun x _ ↦ hx₀_max x (Finset.mem_univ x)
        _ = Fintype.card G * k := by simp
    have hA_le_G : (#A : ℝ) ≤ Fintype.card G := by
      have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      have hsumR : (#A : ℝ) ≤ (Fintype.card G : ℝ) * (k : ℝ) := by exact_mod_cast hsum
      calc
        (#A : ℝ) ≤ (Fintype.card G : ℝ) * (k : ℝ) := hsumR
        _ ≤ (Fintype.card G : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg _)
        _ = Fintype.card G := mul_one _
    have hG_sq : (Fintype.card G : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ) ^ 2 := by
      have hmul : 2 * (Fintype.card G : ℝ) ≤ (Fintype.card G : ℝ) * (Fintype.card G : ℝ) :=
        mul_le_mul_of_nonneg_right hG2 (Nat.cast_nonneg _)
      rw [← sq] at hmul
      linarith only [hmul]
    exact hA_le_G.trans hG_sq
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < k)
    let E : Finset G := ((columnSlice A x₀).erase y₀).image fun y ↦ x₀ + (y - y₀)
    have hE_card : #E = k - 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_erase_of_mem hy₀
      · intro y₁ y₂ h
        exact sub_left_injective (add_left_cancel h)
    have hE_empty : ∀ x ∈ E, columnSlice A x = ∅ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_erase] at hy
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y' hy'
      have hmem1 : (x₀, y₀) ∈ (A : Set (G × G)) := (mem_columnSlice_iff A x₀ y₀).mp hy₀
      have hmem2 : (x₀, y₀ + (y - y₀)) ∈ (A : Set (G × G)) := by
        rw [add_sub_cancel]
        exact (mem_columnSlice_iff A x₀ y).mp hy.2
      have hmem3 : (x₀ + (y - y₀), y') ∈ (A : Set (G × G)) :=
        (mem_columnSlice_iff A (x₀ + (y - y₀)) y').mp hy'
      have hh0 : y - y₀ = 0 :=
        (isSkewCornerFree_def _).mp hA x₀ y₀ y' (y - y₀)
          ((isSkewCorner_def _ _ _ _ _).mpr ⟨hmem1, hmem2, hmem3⟩)
      exact hy.1 (sub_eq_zero.mp hh0)
    have hk_le_G : k ≤ Fintype.card G := Finset.card_le_univ (columnSlice A x₀)
    have hE_sub : E ⊆ Finset.univ := Finset.subset_univ E
    have hsum_A : #A ≤ (Fintype.card G - (k - 1)) * k := by
      rw [← sum_card_columnSlice_eq A, ← Finset.sum_sdiff hE_sub]
      have hsumE : ∑ x ∈ E, #(columnSlice A x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [hE_empty x hx, Finset.card_empty]
      rw [hsumE, add_zero]
      calc
        ∑ x ∈ Finset.univ \ E, #(columnSlice A x)
          ≤ ∑ _x ∈ Finset.univ \ E, k :=
            Finset.sum_le_sum fun x _ ↦ hx₀_max x (Finset.mem_univ x)
        _ = #(Finset.univ \ E) * k := by simp
        _ = (Fintype.card G - #E) * k := by
            rw [Finset.card_sdiff_of_subset hE_sub, Finset.card_univ]
        _ = (Fintype.card G - (k - 1)) * k := by rw [hE_card]
    have hA_real : (#A : ℝ) ≤ ((Fintype.card G : ℝ) - ((k : ℝ) - 1)) * (k : ℝ) := by
      have hk1_le : 1 ≤ k := by omega
      have hk1_le_G : k - 1 ≤ Fintype.card G := by omega
      have hnat : (#A : ℝ) ≤ ((Fintype.card G - (k - 1) : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hsum_A
      rwa [Nat.cast_sub hk1_le_G, Nat.cast_sub hk1_le, Nat.cast_one] at hnat
    have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hsq_nonneg : 0 ≤ ((Fintype.card G : ℝ) - (k : ℝ)) ^ 2 + (k : ℝ) * ((k : ℝ) - 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (by linarith only [hk2_real]))
    have hpoly : (Fintype.card G : ℝ) ^ 2 -
        2 * (((Fintype.card G : ℝ) - ((k : ℝ) - 1)) * (k : ℝ)) =
        ((Fintype.card G : ℝ) - (k : ℝ)) ^ 2 + (k : ℝ) * ((k : ℝ) - 2) := by ring
    linarith only [hA_real, hsq_nonneg, hpoly]

private lemma sqrt_one_add_inv_eighty_lt :
    Real.sqrt (1 + 1 / 80 : ℝ) < 1 + 1 / 160 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma log_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ x := by
  have hx0 : 0 < x := by linarith only [hx]
  linarith only [Real.log_le_sub_one_of_pos hx0]

private lemma log_dilate_ratio_bound {c_sp C_rk d ρ K_r K_rk A₀ B₀ K_ρ : ℝ}
    (hc_sp : 0 < c_sp) (hCrk : 0 < C_rk) (hd : 1 ≤ d) (hρ_pos : 0 < ρ)
    (hKr_eq : K_r = 256 * C_rk + 2)
    (hKrk_eq : K_rk = 642 * K_r)
    (hA₀_eq : A₀ = max 2 (2 * K_rk / c_sp))
    (hB₀_eq : B₀ = 128000 * K_rk)
    (hKρ_eq : K_ρ =
      (Real.log A₀ + 9 + 2 * Real.log 2) + 641 * (Real.log B₀ + 9 + 2 * Real.log 2)) :
    let r : ℕ := ⌈C_rk * (2 * d) ^ 8⌉₊ + 1
    let kMax : ℕ := ⌈4 * (2 * d) / (1 / 80 : ℝ)⌉₊
    let rkMax : ℕ := 1 + r * kMax
    let τ : ℝ := min (1 / 2 : ℝ) ((1 / 80 : ℝ) / (800 * (2 : ℝ) ^ (2 * d) * (rkMax : ℝ)))
    let ρ₀ : ℝ := min (1 / 2 : ℝ)
      (c_sp * (1 / 2 : ℝ) / (((r * (1 + kMax) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d)))
    ρ₀ * (τ / 2) ^ kMax ≤ ρ →
    (r : ℝ) ≤ K_r * d ^ 8 ∧
    ((r * (1 + kMax) : ℕ) : ℝ) ≤ K_rk * d ^ 9 ∧
    (kMax : ℝ) ≤ 641 * d ∧
    Real.log (1 / ρ) ≤ K_ρ * d ^ 2 := by
  intro r kMax rkMax τ ρ₀ hρ_lb
  have hd_pos : 0 < d := by linarith only [hd]
  have hd8 : 1 ≤ d ^ 8 := one_le_pow₀ hd
  have hd9 : 1 ≤ d ^ 9 := one_le_pow₀ hd
  have hr_le : (r : ℝ) ≤ K_r * d ^ 8 := by
    have hceil : (⌈C_rk * (2 * d) ^ 8⌉₊ : ℝ) < C_rk * (2 * d) ^ 8 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hr_cast : (r : ℝ) = (⌈C_rk * (2 * d) ^ 8⌉₊ : ℝ) + 1 := by push_cast [r]; rfl
    have h2d8 : C_rk * (2 * d) ^ 8 = 256 * C_rk * d ^ 8 := by ring
    have h2_le : (2 : ℝ) ≤ 2 * d ^ 8 := by linarith only [hd8]
    have hK_eq : K_r * d ^ 8 = 256 * C_rk * d ^ 8 + 2 * d ^ 8 := by rw [hKr_eq]; ring
    linarith only [hceil, hr_cast, h2d8, h2_le, hK_eq]
  have hkMax_le : (kMax : ℝ) ≤ 641 * d := by
    have hceil : (kMax : ℝ) < 4 * (2 * d) / (1 / 80 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [hceil, hd]
  have h1kMax_le : 1 + (kMax : ℝ) ≤ 642 * d := by linarith only [hkMax_le, hd]
  have hrk_prod_le : ((r * (1 + kMax) : ℕ) : ℝ) ≤ K_rk * d ^ 9 := by
    push_cast
    calc
      (r : ℝ) * (1 + (kMax : ℝ)) ≤ (K_r * d ^ 8) * (642 * d) :=
        mul_le_mul hr_le h1kMax_le (by positivity) (by rw [hKr_eq]; positivity)
      _ = K_rk * d ^ 9 := by rw [hKrk_eq]; ring
  have hrkMax_le : (rkMax : ℝ) ≤ K_rk * d ^ 9 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      have : 1 ≤ r := Nat.le_add_left 1 _
      exact_mod_cast this
    have hprod_eq : ((r * (1 + kMax) : ℕ) : ℝ) = (r : ℝ) + (r : ℝ) * (kMax : ℝ) := by
      push_cast; ring
    have hrk_eq : (rkMax : ℝ) = 1 + (r : ℝ) * (kMax : ℝ) := by dsimp only [rkMax]; push_cast; rfl
    have hnat : (rkMax : ℝ) ≤ ((r * (1 + kMax) : ℕ) : ℝ) := by
      linarith only [hr1, hprod_eq, hrk_eq]
    exact hnat.trans hrk_prod_le
  have hKrk_gt1 : 1 < K_rk := by
    have hKr : 2 < K_r := by rw [hKr_eq]; linarith only [hCrk]
    rw [hKrk_eq]
    linarith only [hKr]
  have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) :=
    Real.one_le_rpow (by norm_num) (by linarith only [hd])
  have hA₀_ge2 : 2 ≤ A₀ := by rw [hA₀_eq]; exact le_max_left _ _
  have hA₀_ge1 : 1 ≤ A₀ := by linarith only [hA₀_ge2]
  have hB₀_gt4 : 4 < B₀ := by rw [hB₀_eq]; linarith only [hKrk_gt1]
  have hB₀_ge1 : 1 ≤ B₀ := by linarith only [hB₀_gt4]
  have hρ₀_lb : (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹ ≤ ρ₀ := by
    refine le_min ?_ ?_
    · have h1 : 1 ≤ d ^ 9 * (2 : ℝ) ^ (2 * d) := one_le_mul_of_one_le_of_one_le hd9 h2d_ge1
      have hden : 2 ≤ A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d) := by
        calc
          (2 : ℝ) ≤ A₀ * 1 := by linarith only [hA₀_ge2]
          _ ≤ A₀ * (d ^ 9 * (2 : ℝ) ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left h1 (by linarith only [hA₀_ge1])
          _ = A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d) := by ring
      calc
        (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
        _ = 1 / 2 := by norm_num
    · have hA_c : 2 * K_rk / c_sp ≤ A₀ := by rw [hA₀_eq]; exact le_max_right _ _
      have hAc : 2 * K_rk ≤ A₀ * c_sp := (div_le_iff₀ hc_sp).mp hA_c
      have hrk_den : ((r * (1 + kMax) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d) ≤
          (c_sp * (1 / 2 : ℝ)) * (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) := by
        have hK_le : K_rk ≤ c_sp * (1 / 2 : ℝ) * A₀ := by linarith only [hAc]
        have h1 : ((r * (1 + kMax) : ℕ) : ℝ) ≤ (c_sp * (1 / 2 : ℝ)) * (A₀ * d ^ 9) := by
          calc
            ((r * (1 + kMax) : ℕ) : ℝ) ≤ K_rk * d ^ 9 := hrk_prod_le
            _ ≤ (c_sp * (1 / 2 : ℝ) * A₀) * d ^ 9 :=
              mul_le_mul_of_nonneg_right hK_le (by positivity)
            _ = (c_sp * (1 / 2 : ℝ)) * (A₀ * d ^ 9) := by ring
        calc
          ((r * (1 + kMax) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d)
            ≤ ((c_sp * (1 / 2 : ℝ)) * (A₀ * d ^ 9)) * (2 : ℝ) ^ (2 * d) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (c_sp * (1 / 2 : ℝ)) * (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) := by ring
      have hden_pos : 0 < ((r * (1 + kMax) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d) := by
        have hr_pos : 0 < r := Nat.succ_pos _
        have hk_pos : 0 < 1 + kMax := by omega
        positivity
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
      linarith only [hrk_den]
  have hτ2_lb : (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹ ≤ τ / 2 := by
    have hτ_eq : τ / 2 = min (1 / 4 : ℝ)
        ((1 / 128000 : ℝ) / ((2 : ℝ) ^ (2 * d) * (rkMax : ℝ))) := by
      rw [show τ / 2 = τ * (1 / 2) by ring, min_mul_of_nonneg _ _ (by norm_num)]
      congr 1 <;> ring
    rw [hτ_eq]
    refine le_min ?_ ?_
    · have h1 : 1 ≤ d ^ 9 * (2 : ℝ) ^ (2 * d) := one_le_mul_of_one_le_of_one_le hd9 h2d_ge1
      have hden : 4 ≤ B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d) := by
        calc
          (4 : ℝ) ≤ B₀ * 1 := by linarith only [hB₀_gt4]
          _ ≤ B₀ * (d ^ 9 * (2 : ℝ) ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left h1 (by linarith only [hB₀_ge1])
          _ = B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d) := by ring
      calc
        (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
        _ = 1 / 4 := by norm_num
    · have hrkMax_pos : (0 : ℝ) < rkMax := by
        have : 0 < rkMax := by dsimp only [rkMax]; omega
        exact_mod_cast this
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        1 * ((2 : ℝ) ^ (2 * d) * (rkMax : ℝ)) = (2 : ℝ) ^ (2 * d) * (rkMax : ℝ) := one_mul _
        _ ≤ (2 : ℝ) ^ (2 * d) * (K_rk * d ^ 9) :=
            mul_le_mul_of_nonneg_left hrkMax_le (by positivity)
        _ = (1 / 128000 : ℝ) * (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) := by
            rw [hB₀_eq]; ring
  have hinv_ρ_le : 1 / ρ ≤
      (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) * (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) ^ kMax := by
    have hprod_lb :
        (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹ *
          ((B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹) ^ kMax ≤ ρ := by
      calc
        (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹ *
            ((B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))⁻¹) ^ kMax
          ≤ ρ₀ * (τ / 2) ^ kMax :=
            mul_le_mul hρ₀_lb (pow_le_pow_left₀ (by positivity) hτ2_lb kMax)
              (by positivity) (by positivity)
        _ ≤ ρ := hρ_lb
    have hinv := one_div_le_one_div_of_le (by positivity) hprod_lb
    refine hinv.trans_eq ?_
    rw [one_div, mul_inv, inv_pow, inv_inv, inv_inv]
  have hlog_piece : ∀ {C : ℝ}, 1 ≤ C →
      Real.log (C * d ^ 9 * (2 : ℝ) ^ (2 * d)) ≤ (Real.log C + 9 + 2 * Real.log 2) * d := by
    intro C hC
    have hC_pos : 0 < C := by linarith only [hC]
    have hlogd : Real.log d ≤ d := log_le_self_of_one_le hd
    have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC
    calc
      Real.log (C * d ^ 9 * (2 : ℝ) ^ (2 * d))
        = Real.log (C * d ^ 9) + Real.log ((2 : ℝ) ^ (2 * d)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log C + Real.log (d ^ 9) + (2 * d) * Real.log 2 := by
          rw [Real.log_mul hC_pos.ne' (by positivity), Real.log_rpow zero_lt_two]
      _ = Real.log C + 9 * Real.log d + 2 * Real.log 2 * d := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log C * d + 9 * d + 2 * Real.log 2 * d := by
          have hC_d : Real.log C ≤ Real.log C * d := le_mul_of_one_le_right hlogC_nn hd
          have h9_d : 9 * Real.log d ≤ 9 * d := mul_le_mul_of_nonneg_left hlogd (by norm_num)
          linarith only [hC_d, h9_d]
      _ = (Real.log C + 9 + 2 * Real.log 2) * d := by ring
  have hlog_ρ : Real.log (1 / ρ) ≤ K_ρ * d ^ 2 := by
    have hA_pos : 0 < A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d) := by positivity
    have hB_pos : 0 < B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d) := by positivity
    have hlog_le : Real.log (1 / ρ) ≤
        Real.log (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) +
          (kMax : ℝ) * Real.log (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) := by
      calc
        Real.log (1 / ρ)
          ≤ Real.log ((A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) *
              (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) ^ kMax) :=
            Real.log_le_log (one_div_pos.mpr hρ_pos) hinv_ρ_le
        _ = Real.log (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) +
              (kMax : ℝ) * Real.log (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) := by
            rw [Real.log_mul hA_pos.ne' (pow_pos hB_pos kMax).ne', Real.log_pow]
    have hlogA : Real.log (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) ≤
        (Real.log A₀ + 9 + 2 * Real.log 2) * d ^ 2 := by
      have h1 := hlog_piece hA₀_ge1
      have hnn : 0 ≤ Real.log A₀ + 9 + 2 * Real.log 2 := by
        have hAlog := Real.log_nonneg hA₀_ge1
        have h2log := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        linarith only [hAlog, h2log]
      calc
        Real.log (A₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))
          ≤ (Real.log A₀ + 9 + 2 * Real.log 2) * d := h1
        _ ≤ (Real.log A₀ + 9 + 2 * Real.log 2) * d ^ 2 :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by norm_num)) hnn
    have hlogB : (kMax : ℝ) * Real.log (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) ≤
        641 * (Real.log B₀ + 9 + 2 * Real.log 2) * d ^ 2 := by
      have hB_ge1 : 1 ≤ B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB₀_ge1 hd9) h2d_ge1
      have hlogB_nn : 0 ≤ Real.log (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d)) := Real.log_nonneg hB_ge1
      calc
        (kMax : ℝ) * Real.log (B₀ * d ^ 9 * (2 : ℝ) ^ (2 * d))
          ≤ (641 * d) * ((Real.log B₀ + 9 + 2 * Real.log 2) * d) :=
            mul_le_mul hkMax_le (hlog_piece hB₀_ge1) hlogB_nn (by positivity)
        _ = 641 * (Real.log B₀ + 9 + 2 * Real.log 2) * d ^ 2 := by ring
    rw [hKρ_eq]
    linarith only [hlog_le, hlogA, hlogB]
  exact ⟨hr_le, hrk_prod_le, hkMax_le, hlog_ρ⟩

private lemma bohr_density_exp_lt {C_d K_rk K_ρ K_B C_δ d ρ : ℝ} {rk : ℕ}
    (hCd : 0 < C_d) (hKrk : 1 ≤ K_rk) (hKρ : 0 ≤ K_ρ) (hd : 1 ≤ d)
    (hKB_eq : K_B = K_rk * K_ρ + 4 * K_rk + 2 * K_rk * (Real.log K_rk + 9) + 1024)
    (hCδ_eq : C_δ = C_d * K_B + 1)
    (hrk_pos : 1 ≤ rk) (hrk_le : (rk : ℝ) ≤ K_rk * d ^ 9)
    (hlog_ρ : Real.log (1 / ρ) ≤ K_ρ * d ^ 2) :
    Real.exp (-C_δ * d ^ 11) <
      Real.exp (-C_d * ((rk : ℝ) * Real.log (1 / ρ) + (rk : ℝ) * (2 * d) ^ 2 +
        (rk : ℝ) * (2 * d) * Real.log (rk : ℝ) + (2 * d) ^ 10)) := by
  have hd_pos : 0 < d := by linarith only [hd]
  have hd11_pos : 0 < d ^ 11 := pow_pos hd_pos 11
  have hrk1 : (1 : ℝ) ≤ rk := by exact_mod_cast hrk_pos
  have hlog_rk_le : Real.log (rk : ℝ) ≤ (Real.log K_rk + 9) * d := by
    have hlogK_nn : 0 ≤ Real.log K_rk := Real.log_nonneg hKrk
    have hlogd : Real.log d ≤ d := log_le_self_of_one_le hd
    calc
      Real.log (rk : ℝ) ≤ Real.log (K_rk * d ^ 9) :=
        Real.log_le_log (by linarith only [hrk1]) hrk_le
      _ = Real.log K_rk + 9 * Real.log d := by
          rw [Real.log_mul (by linarith only [hKrk]) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ Real.log K_rk * d + 9 * d := by
          have h1 : Real.log K_rk ≤ Real.log K_rk * d := le_mul_of_one_le_right hlogK_nn hd
          have h2 : 9 * Real.log d ≤ 9 * d := mul_le_mul_of_nonneg_left hlogd (by norm_num)
          linarith only [h1, h2]
      _ = (Real.log K_rk + 9) * d := by ring
  have ht1 : (rk : ℝ) * Real.log (1 / ρ) ≤ (K_rk * K_ρ) * d ^ 11 := by
    rcases le_total 0 (Real.log (1 / ρ)) with hnn | hnp
    · calc
        (rk : ℝ) * Real.log (1 / ρ) ≤ (K_rk * d ^ 9) * (K_ρ * d ^ 2) :=
          mul_le_mul hrk_le hlog_ρ hnn (by positivity)
        _ = (K_rk * K_ρ) * d ^ 11 := by ring
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hrk1]) hnp).trans (by positivity)
  have ht2 : (rk : ℝ) * (2 * d) ^ 2 ≤ (4 * K_rk) * d ^ 11 := by
    calc
      (rk : ℝ) * (2 * d) ^ 2 ≤ (K_rk * d ^ 9) * (2 * d) ^ 2 :=
        mul_le_mul_of_nonneg_right hrk_le (by positivity)
      _ = (4 * K_rk) * d ^ 11 := by ring
  have ht3 : (rk : ℝ) * (2 * d) * Real.log (rk : ℝ) ≤
      (2 * K_rk * (Real.log K_rk + 9)) * d ^ 11 := by
    have hlog_nn : 0 ≤ Real.log (rk : ℝ) := Real.log_nonneg hrk1
    calc
      (rk : ℝ) * (2 * d) * Real.log (rk : ℝ)
        ≤ (K_rk * d ^ 9) * (2 * d) * ((Real.log K_rk + 9) * d) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrk_le (by positivity)) hlog_rk_le hlog_nn
            (by positivity)
      _ = (2 * K_rk * (Real.log K_rk + 9)) * d ^ 11 := by ring
  have ht4 : (2 * d) ^ 10 ≤ 1024 * d ^ 11 := by
    calc
      (2 * d) ^ 10 = 1024 * d ^ 10 * 1 := by ring
      _ ≤ 1024 * d ^ 10 * d := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 1024 * d ^ 11 := by ring
  have hsum_le :
      (rk : ℝ) * Real.log (1 / ρ) + (rk : ℝ) * (2 * d) ^ 2 +
          (rk : ℝ) * (2 * d) * Real.log (rk : ℝ) + (2 * d) ^ 10 ≤
        K_B * d ^ 11 := by
    have hK_eq : K_B * d ^ 11 = (K_rk * K_ρ) * d ^ 11 + (4 * K_rk) * d ^ 11 +
        (2 * K_rk * (Real.log K_rk + 9)) * d ^ 11 + 1024 * d ^ 11 := by
      rw [hKB_eq]; ring
    linarith only [ht1, ht2, ht3, ht4, hK_eq]
  apply Real.exp_lt_exp.mpr
  have hmul : C_d * ((rk : ℝ) * Real.log (1 / ρ) + (rk : ℝ) * (2 * d) ^ 2 +
      (rk : ℝ) * (2 * d) * Real.log (rk : ℝ) + (2 * d) ^ 10) ≤ C_d * (K_B * d ^ 11) :=
    mul_le_mul_of_nonneg_left hsum_le hCd.le
  have hC_eq : C_δ * d ^ 11 = C_d * (K_B * d ^ 11) + d ^ 11 := by rw [hCδ_eq]; ring
  linarith only [hmul, hC_eq, hd11_pos]

private lemma col_sum_sq_ge_of_density {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) {d : ℝ}
    (hA_eq : (#A : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) ^ 2) :
    (2 : ℝ) ^ (-(2 * d)) * (Fintype.card G : ℝ) ^ 3 ≤
      ∑ g : G, (#(columnSlice A g) : ℝ) ^ 2 := by
  by_cases hG0 : Fintype.card G = 0
  · rw [hG0, Nat.cast_zero, zero_pow (by norm_num), mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hG0)
  have hsumA : (#A : ℝ) = ∑ g : G, (#(columnSlice A g) : ℝ) := by
    exact_mod_cast (sum_card_columnSlice_eq A).symm
  have hcs : (#A : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) * ∑ g : G, (#(columnSlice A g) : ℝ) ^ 2 := by
    rw [hsumA]
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G))
        (f := fun g : G ↦ (#(columnSlice A g) : ℝ)))
  have hsq : (#A : ℝ) ^ 2 = (2 : ℝ) ^ (-(2 * d)) * (Fintype.card G : ℝ) ^ 4 := by
    rw [hA_eq, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-d)) 2, ← Real.rpow_mul (by norm_num)]
    have hpow2 : -d * (2 : ℕ) = -(2 * d) := by push_cast; ring
    rw [hpow2]
    ring
  rw [hsq] at hcs
  have hmul : (2 : ℝ) ^ (-(2 * d)) * (Fintype.card G : ℝ) ^ 3 * (Fintype.card G : ℝ) ≤
      (∑ g : G, (#(columnSlice A g) : ℝ) ^ 2) * (Fintype.card G : ℝ) := by
    have hrew : (2 : ℝ) ^ (-(2 * d)) * (Fintype.card G : ℝ) ^ 3 * (Fintype.card G : ℝ) =
        (2 : ℝ) ^ (-(2 * d)) * (Fintype.card G : ℝ) ^ 4 := by ring
    have hrew2 : (∑ g : G, (#(columnSlice A g) : ℝ) ^ 2) * (Fintype.card G : ℝ) =
        (Fintype.card G : ℝ) * ∑ g : G, (#(columnSlice A g) : ℝ) ^ 2 := mul_comm _ _
    linarith only [hcs, hrew, hrew2]
  exact le_of_mul_le_mul_right hmul hG_pos

private lemma sum_sq_col'_eq_vadd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) (R : BohrSpec G) (C : Finset G) (w : G) (x : G → G) :
    ∑ g ∈ C, (#((-x (g + w) +ᵥ columnSlice A (g + w)) ∩ R.toFinset) : ℝ) ^ 2 =
      ∑ h ∈ w +ᵥ C, (#((-x h +ᵥ columnSlice A h) ∩ R.toFinset) : ℝ) ^ 2 := by
  refine Finset.sum_bij (fun g _ ↦ w + g) (fun _ hg ↦ Finset.vadd_mem_vadd_finset hg)
    (fun _ _ _ _ h ↦ add_left_cancel h) (fun h hh ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_vadd_finset.mp hh
      exact ⟨g, hg, rfl⟩) (fun g _ ↦ by rw [add_comm w g])

private lemma isSkewCornerFree_sub_shift_biUnion
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) (hA : IsSkewCornerFree (A : Set (G × G)))
    (R : BohrSpec G) (C : Finset G) (w : G) (x : G → G) :
    let col' : G → Finset G := fun g ↦ (-x (g + w) +ᵥ columnSlice A (g + w)) ∩ R.toFinset
    let A' : Finset (G × G) := C.biUnion fun g ↦ (col' g).image fun y ↦ (g, y)
    IsSkewCornerFree (A' : Set (G × G)) ∧
      (∀ g : G, columnSlice A' g = if g ∈ C then col' g else ∅) ∧
      (#A' : ℝ) = ∑ g ∈ C, (#(col' g) : ℝ) := by
  intro col' A'
  have hmemA' : ∀ g y : G, (g, y) ∈ A' ↔ g ∈ C ∧ y ∈ col' g := by
    intro g y
    simp only [A', Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨g', hg', y', hy', rfl, rfl⟩
      exact ⟨hg', hy'⟩
    · rintro ⟨hg, hy⟩
      exact ⟨g, hg, y, hy, rfl, rfl⟩
  have hsub : A' ⊆ vShift (hShift A (-w)) (fun g ↦ -x (g + w)) := by
    rintro ⟨g, y⟩ hgy
    obtain ⟨_, hy⟩ := (hmemA' g y).mp hgy
    have hy' : y ∈ -x (g + w) +ᵥ columnSlice A (g + w) := (Finset.mem_inter.mp hy).1
    rcases Finset.mem_vadd_finset.mp hy' with ⟨y₀, hy₀, hy_eq⟩
    rw [mem_vShift_iff, mem_hShift_iff]
    have hgw : g - -w = g + w := sub_neg_eq_add g w
    have hyw : y - -x (g + w) = y₀ := by
      rw [← hy_eq, vadd_eq_add]
      abel
    rw [hgw, hyw]
    exact (mem_columnSlice_iff A (g + w) y₀).mp hy₀
  have hA'_free : IsSkewCornerFree (A' : Set (G × G)) := by
    have hshift : IsSkewCornerFree ((vShift (hShift A (-w)) (fun g ↦ -x (g + w)) :
        Finset (G × G)) : Set (G × G)) :=
      isSkewCornerFree_vShift _ (isSkewCornerFree_hShift (-w) hA)
    exact hshift.mono (Finset.coe_subset.mpr hsub)
  have hcol_slice : ∀ g : G, columnSlice A' g = if g ∈ C then col' g else ∅ := by
    intro g
    ext y
    rw [mem_columnSlice_iff, hmemA']
    by_cases hg : g ∈ C <;> simp [hg]
  have hcard : (#A' : ℝ) = ∑ g ∈ C, (#(col' g) : ℝ) := by
    have hnat : #A' = ∑ g ∈ C, #(col' g) := by
      dsimp only [A']
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        exact Finset.card_image_of_injective _ fun y₁ y₂ h ↦ (Prod.mk.inj h).2
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, h1eq⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h2eq⟩
        exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
    exact_mod_cast hnat
  exact ⟨hA'_free, hcol_slice, hcard⟩

private lemma log_card_le_of_isSkewCornerFree_struc
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) (hA : IsSkewCornerFree (A : Set (G × G)))
    {R : BohrSpec G} {ρ d K_rk K_ρ C_δ : ℝ} {kMax : ℕ}
    (hKrk : 1 ≤ K_rk) (hKρ : 0 ≤ K_ρ)
    (hd : 1 ≤ d) (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hrk_le : (R.rank : ℝ) ≤ K_rk * d ^ 9)
    (hlog_ρ : Real.log (1 / ρ) ≤ K_ρ * d ^ 2)
    (hkMax_le : (kMax : ℝ) ≤ 641 * d)
    (hC_δ : 0 ≤ C_δ)
    (hR_sz : Real.exp (-C_δ * d ^ 11) ^ kMax * (Fintype.card G : ℝ) ≤ (#R.toFinset : ℝ))
    (w : G) (x : G → G)
    (hsum_sq : (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) ^ 2 *
        (#(w +ᵥ (R.dilate ρ).toFinset) : ℝ) ≤
      ∑ g ∈ w +ᵥ (R.dilate ρ).toFinset,
        (#((-x g +ᵥ columnSlice A g) ∩ R.toFinset) : ℝ) ^ 2)
    (hstruc :
      |expectInner
          (normalizedDensity (skewConvSum
            (fun g ↦ (-x (g + w) +ᵥ columnSlice A (g + w)) ∩ R.toFinset)
            (R.dilate ρ).toFinset))
          (normalizedDensity fun z ↦
            if z ∈ (R.dilate ρ).toFinset then
              (#((-x (z + w) +ᵥ columnSlice A (z + w)) ∩ R.toFinset) : ℝ)
            else 0) -
          (Fintype.card G : ℝ) / (#R.toFinset : ℝ)| ≤
        (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ))) :
    Real.log (Fintype.card G : ℝ) ≤
      (7 + 2 * (641 * C_δ) + 3 * (K_rk * (4 + K_ρ) + 641 * C_δ)) * d ^ 12 := by
  let C : Finset G := (R.dilate ρ).toFinset
  let col' : G → Finset G := fun g ↦ (-x (g + w) +ᵥ columnSlice A (g + w)) ∩ R.toFinset
  let A' : Finset (G × G) := C.biUnion fun g ↦ (col' g).image fun y ↦ (g, y)
  obtain ⟨hA'_free, hcol_slice, hA'_card⟩ := isSkewCornerFree_sub_shift_biUnion A hA R C w x
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
  have hskew_eq : skewConvSum (columnSlice A') Finset.univ = skewConvSum col' C := by
    ext z
    rw [skewConvSum_apply, skewConvSum_apply, ← Finset.sum_subset (Finset.subset_univ C)]
    · refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [hcol_slice g, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hg))]
    · intro g _ hg
      have hcg : columnSlice A' g = ∅ := by
        rw [hcol_slice g, ite_eq_right_iff.mpr (fun h ↦ False.elim (hg h))]
      simp only [hcg, vadd_finset_empty, indicatorFun_def, coe_empty, Set.indicator_empty,
        diffConv_apply]
      simp
  have hcolSize_eq : columnSize A' = fun z ↦ if z ∈ C then (#(col' z) : ℝ) else 0 := by
    ext z
    rw [columnSize_apply, hcol_slice z]
    split_ifs <;> [rfl; simp]
  have hinner_ge : (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
      expectInner (normalizedDensity (skewConvSum (columnSlice A') Finset.univ))
        (normalizedDensity (columnSize A')) := by
    rw [hskew_eq, hcolSize_eq]
    have hsub := sub_le_of_abs_sub_le_left hstruc
    have hhalf_eq : (Fintype.card G : ℝ) / (#R.toFinset : ℝ) -
        (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) =
        (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) := by ring
    change (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤ _
    exact hhalf_eq.symm.trans_le hsub
  have hnc := normalized_corners_count A' (by positivity) hinner_ge
  have hcube : (skewCornerCount A' : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by
    exact_mod_cast skewCornerCount_le_card_cube_of_isSkewCornerFree hA'_free
  have hsum_sq_col' : (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) ≤
      ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 := by
    rw [show ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 =
        ∑ h ∈ w +ᵥ C, (#((-x h +ᵥ columnSlice A h) ∩ R.toFinset) : ℝ) ^ 2 from
      sum_sq_col'_eq_vadd A R C w x]
    calc
      (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ)
        = (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) ^ 2 * (#(w +ᵥ C) : ℝ) := by
          rw [Finset.card_vadd_finset]
      _ ≤ ∑ h ∈ w +ᵥ C, (#((-x h +ᵥ columnSlice A h) ∩ R.toFinset) : ℝ) ^ 2 := hsum_sq
  have hsum_col'_le :
      ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 ≤ (#R.toFinset : ℝ) * ∑ g ∈ C, (#(col' g) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hle : (#(col' g) : ℝ) ≤ #R.toFinset :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  have hA'_lb : (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) * (#C : ℝ) ≤ (#A' : ℝ) := by
    rw [hA'_card]
    have hmul := hsum_sq_col'.trans hsum_col'_le
    have hmul' : ((2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) * (#C : ℝ)) * (#R.toFinset : ℝ) ≤
        (∑ g ∈ C, (#(col' g) : ℝ)) * (#R.toFinset : ℝ) := by
      linarith only [hmul]
    exact le_of_mul_le_mul_right hmul' hR_pos
  have hpow3 :
      ((2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) * (#C : ℝ)) ^ 3 ≤ (#A' : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hA'_lb 3
  have hcomb :
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) ^ 3 ≤
        (Fintype.card G : ℝ) ^ 4 := by
    have h2pow3 : ((2 : ℝ) ^ (-(2 * d))) ^ 3 = (2 : ℝ) ^ (-(6 * d)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hmul_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) /
        (Fintype.card G : ℝ) ^ 2 := by positivity
    have h1 := (mul_le_mul_of_nonneg_left hpow3 hmul_pos).trans (by
      calc
        ((1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) / (Fintype.card G : ℝ) ^ 2) *
            (#A' : ℝ) ^ 3
          = (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) * (#A' : ℝ) ^ 3 /
              (Fintype.card G : ℝ) ^ 2 := by ring
        _ ≤ (skewCornerCount A' : ℝ) := hnc
        _ ≤ (Fintype.card G : ℝ) ^ 3 := hcube)
    have hrew :
        ((1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) / (Fintype.card G : ℝ) ^ 2) *
            ((2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) * (#C : ℝ)) ^ 3 * (Fintype.card G : ℝ) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, h2pow3]
      field_simp [hG_pos.ne', hR_pos.ne']
    rw [← hrew]
    exact mul_le_mul_of_nonneg_right h1 hG_pos.le
  have hR_lb : Real.exp (-(641 * C_δ) * d ^ 12) * (Fintype.card G : ℝ) ≤ (#R.toFinset : ℝ) := by
    have hexp_eq : Real.exp (-C_δ * d ^ 11) ^ kMax = Real.exp (-(C_δ * d ^ 11 * (kMax : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hexp_le : Real.exp (-(641 * C_δ) * d ^ 12) ≤ Real.exp (-(C_δ * d ^ 11 * (kMax : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hk : C_δ * d ^ 11 * (kMax : ℝ) ≤ C_δ * d ^ 11 * (641 * d) :=
        mul_le_mul_of_nonneg_left hkMax_le (by positivity)
      have heq : C_δ * d ^ 11 * (641 * d) = (641 * C_δ) * d ^ 12 := by ring
      linarith only [hk, heq]
    exact (mul_le_mul_of_nonneg_right hexp_le hG_pos.le).trans (hexp_eq ▸ hR_sz)
  have hC_lb :
      Real.exp (-(K_rk * (4 + K_ρ) + 641 * C_δ) * d ^ 12) * (Fintype.card G : ℝ) ≤ (#C : ℝ) := by
    have hdil : (ρ / 4) ^ R.rank * (#R.toFinset : ℝ) ≤ (#C : ℝ) :=
      R.card_dilate_ge hρ_pos hρ_lt1
    have hpow_eq : (ρ / 4) ^ R.rank = Real.exp (-((R.rank : ℝ) * Real.log (4 / ρ))) := by
      have hdiv_pos : 0 < ρ / 4 := by positivity
      have hinv : (ρ / 4) = (4 / ρ)⁻¹ := by field_simp
      rw [← Real.rpow_natCast (ρ / 4) R.rank, Real.rpow_def_of_pos hdiv_pos, hinv, Real.log_inv]
      congr 1; ring
    have hlog4_rho : Real.log (4 / ρ) ≤ (4 + K_ρ) * d ^ 2 := by
      have h4 : Real.log 4 ≤ 4 := log_le_self_of_one_le (by norm_num)
      have h1d2 : 1 ≤ d ^ 2 := one_le_pow₀ hd
      rw [Real.log_div (by norm_num) hρ_pos.ne']
      have hinv_eq : -Real.log ρ = Real.log (1 / ρ) := by rw [one_div, Real.log_inv]
      have h4d : 4 ≤ 4 * d ^ 2 := by linarith only [h1d2]
      have hexp : (4 + K_ρ) * d ^ 2 = 4 * d ^ 2 + K_ρ * d ^ 2 := by ring
      linarith only [h4, hlog_ρ, hinv_eq, h4d, hexp]
    have hrank_mul : (R.rank : ℝ) * Real.log (4 / ρ) ≤ (K_rk * (4 + K_ρ)) * d ^ 12 := by
      have hlog4_pos : 0 ≤ Real.log (4 / ρ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hρ_pos]
        linarith only [hρ_lt1]
      calc
        (R.rank : ℝ) * Real.log (4 / ρ)
          ≤ (K_rk * d ^ 9) * ((4 + K_ρ) * d ^ 2) :=
            mul_le_mul hrk_le hlog4_rho hlog4_pos (by positivity)
        _ = (K_rk * (4 + K_ρ)) * d ^ 11 * 1 := by ring
        _ ≤ (K_rk * (4 + K_ρ)) * d ^ 11 * d :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = (K_rk * (4 + K_ρ)) * d ^ 12 := by ring
    have hexp_dil : Real.exp (-(K_rk * (4 + K_ρ)) * d ^ 12) ≤ (ρ / 4) ^ R.rank := by
      rw [hpow_eq]
      apply Real.exp_le_exp.mpr
      linarith only [hrank_mul]
    calc
      Real.exp (-(K_rk * (4 + K_ρ) + 641 * C_δ) * d ^ 12) * (Fintype.card G : ℝ)
        = Real.exp (-(K_rk * (4 + K_ρ)) * d ^ 12) *
            (Real.exp (-(641 * C_δ) * d ^ 12) * (Fintype.card G : ℝ)) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ (ρ / 4) ^ R.rank * (#R.toFinset : ℝ) :=
          mul_le_mul hexp_dil hR_lb (by positivity) (by positivity)
      _ ≤ (#C : ℝ) := hdil
  set K_R : ℝ := 641 * C_δ
  set K_C : ℝ := K_rk * (4 + K_ρ) + 641 * C_δ
  have hprod_lb :
      Real.exp (-(7 + 2 * K_R + 3 * K_C) * d ^ 12) * (Fintype.card G : ℝ) ^ 5 ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) ^ 3 := by
    have hlog2_le : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hhalf_eq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have h2_6d_eq : (2 : ℝ) ^ (-(6 * d)) = Real.exp (-(6 * d * Real.log 2)) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1; ring
    have hd12 : 1 ≤ d ^ 12 := one_le_pow₀ hd
    have hd_d12 : d ≤ d ^ 12 := le_self_pow₀ hd (by norm_num)
    have hexp1 : Real.exp (-(7 * d ^ 12)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) := by
      rw [hhalf_eq, h2_6d_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log 2 ≤ d ^ 12 := hlog2_le.trans hd12
      have h2 : 6 * d * Real.log 2 ≤ 6 * d ^ 12 := by
        calc
          6 * d * Real.log 2 ≤ 6 * d * 1 := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
          _ = 6 * d := mul_one _
          _ ≤ 6 * d ^ 12 := mul_le_mul_of_nonneg_left hd_d12 (by norm_num)
      linarith only [h1, h2]
    have hR2 :
        Real.exp (-(2 * K_R * d ^ 12)) * (Fintype.card G : ℝ) ^ 2 ≤ (#R.toFinset : ℝ) ^ 2 := by
      calc
        Real.exp (-(2 * K_R * d ^ 12)) * (Fintype.card G : ℝ) ^ 2
          = (Real.exp (-(K_R * d ^ 12)) * (Fintype.card G : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
        _ ≤ (#R.toFinset : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by simpa only [neg_mul] using hR_lb) 2
    have hC3 : Real.exp (-(3 * K_C * d ^ 12)) * (Fintype.card G : ℝ) ^ 3 ≤ (#C : ℝ) ^ 3 := by
      calc
        Real.exp (-(3 * K_C * d ^ 12)) * (Fintype.card G : ℝ) ^ 3
          = (Real.exp (-(K_C * d ^ 12)) * (Fintype.card G : ℝ)) ^ 3 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
        _ ≤ (#C : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by simpa only [neg_mul] using hC_lb) 3
    have hexp_all :
        Real.exp (-(7 + 2 * K_R + 3 * K_C) * d ^ 12) =
          Real.exp (-(7 * d ^ 12)) * Real.exp (-(2 * K_R * d ^ 12)) *
            Real.exp (-(3 * K_C * d ^ 12)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hG5 :
        (Fintype.card G : ℝ) ^ 5 = (Fintype.card G : ℝ) ^ 2 * (Fintype.card G : ℝ) ^ 3 := by ring
    calc
      Real.exp (-(7 + 2 * K_R + 3 * K_C) * d ^ 12) * (Fintype.card G : ℝ) ^ 5
        = Real.exp (-(7 * d ^ 12)) *
            (Real.exp (-(2 * K_R * d ^ 12)) * (Fintype.card G : ℝ) ^ 2) *
            (Real.exp (-(3 * K_C * d ^ 12)) * (Fintype.card G : ℝ) ^ 3) := by
          rw [hexp_all, hG5]
          ring
      _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d))) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) ^ 3 := by
          refine mul_le_mul (mul_le_mul hexp1 hR2 (by positivity) (by positivity)) hC3
            (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) ^ 3 := by ring
  have hle_G4 : Real.exp (-(7 + 2 * K_R + 3 * K_C) * d ^ 12) * (Fintype.card G : ℝ) ^ 5 ≤
      (Fintype.card G : ℝ) ^ 4 := hprod_lb.trans hcomb
  have hle_one : Real.exp (-(7 + 2 * K_R + 3 * K_C) * d ^ 12) * (Fintype.card G : ℝ) ≤ 1 := by
    have h4 : (Fintype.card G : ℝ) ^ 4 > 0 := pow_pos hG_pos 4
    have hmul_eq :
        Real.exp (-(7 + 2 * K_R + 3 * K_C) * d ^ 12) * (Fintype.card G : ℝ) ^ 5 =
          (Real.exp (-(7 + 2 * K_R + 3 * K_C) * d ^ 12) * (Fintype.card G : ℝ)) *
            (Fintype.card G : ℝ) ^ 4 := by ring
    rw [hmul_eq] at hle_G4
    exact le_of_mul_le_mul_right (hle_G4.trans_eq (one_mul _).symm) h4
  have hG_le_exp : (Fintype.card G : ℝ) ≤ Real.exp ((7 + 2 * K_R + 3 * K_C) * d ^ 12) := by
    have hexp_pos : 0 < Real.exp ((7 + 2 * K_R + 3 * K_C) * d ^ 12) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_right hle_one hexp_pos.le
    have hadd0 :
        -(7 + 2 * K_R + 3 * K_C) * d ^ 12 + (7 + 2 * K_R + 3 * K_C) * d ^ 12 = 0 := by ring
    rw [mul_assoc, mul_comm (Fintype.card G : ℝ), ← mul_assoc, ← Real.exp_add, hadd0,
      Real.exp_zero, one_mul, one_mul] at h1
    exact h1
  calc
    Real.log (Fintype.card G : ℝ) ≤ Real.log (Real.exp ((7 + 2 * K_R + 3 * K_C) * d ^ 12)) :=
      Real.log_le_log hG_pos hG_le_exp
    _ = (7 + 2 * K_R + 3 * K_C) * d ^ 12 := Real.log_exp _

end Helpers

/-! ### Main Abelian Group Bound (`thm:corner_bounds_Abelian`) -/

section AbelianMain

private lemma abelian_density_contradiction
    {c_sp C_rk C_d K_r K_rk A₀ B₀ K_ρ K_B C_δ K_all : ℝ}
    (hc_sp0 : 0 < c_sp) (hCrk0 : 0 < C_rk) (hCd0 : 0 < C_d)
    (hKr_eq : K_r = 256 * C_rk + 2)
    (hKrk_eq : K_rk = 642 * K_r)
    (hA₀_eq : A₀ = max 2 (2 * K_rk / c_sp))
    (hB₀_eq : B₀ = 128000 * K_rk)
    (hKρ_eq : K_ρ =
      (Real.log A₀ + 9 + 2 * Real.log 2) + 641 * (Real.log B₀ + 9 + 2 * Real.log 2))
    (hKB_eq : K_B = K_rk * K_ρ + 4 * K_rk + 2 * K_rk * (Real.log K_rk + 9) + 1024)
    (hCδ_eq : C_δ = C_d * K_B + 1)
    (hKall_eq : K_all = 7 + 2 * (641 * C_δ) + 3 * (K_rk * (4 + K_ρ) + 641 * C_δ))
    (hKrk_ge1 : 1 ≤ K_rk) (hKρ_nn : 0 ≤ K_ρ) (hCδ_pos : 0 < C_δ)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hstruc : ∀ {R : BohrSpec G}, R.IsRegular → ∀ {σ : ℝ}, 0 < σ → ∀ {d' : ℝ}, 0 ≤ d' →
      σ ≤ c_sp * (1 / 2 : ℝ) / ((R.rank : ℝ) * (2 : ℝ) ^ d') →
      (R.dilate σ).IsRegular →
      ∀ (col : G → Finset G),
      (∀ g ∈ (R.dilate σ).toFinset, col g ⊆ R.toFinset) →
      (2 : ℝ) ^ (-d') * (#R.toFinset : ℝ) * (#(R.dilate σ).toFinset : ℝ) ≤
        ∑ g ∈ (R.dilate σ).toFinset, (#(col g) : ℝ) →
      |expectInner (normalizedDensity (skewConvSum col (R.dilate σ).toFinset))
          (normalizedDensity fun x ↦
            if x ∈ (R.dilate σ).toFinset then (#(col x) : ℝ) else 0) -
        (Fintype.card G : ℝ) / (#R.toFinset : ℝ)| ≤
        (1 / 2 : ℝ) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ∨
      ∃ B : BohrSpec G, B.IsRegular ∧ B ≤ R ∧
        (B.rank : ℝ) ≤ (R.rank : ℝ) + C_rk * d' ^ 8 ∧
        Real.exp (-C_d * ((R.rank : ℝ) * Real.log (1 / σ) + (R.rank : ℝ) * d' ^ 2 +
          (R.rank : ℝ) * d' * Real.log (R.rank : ℝ) + d' ^ 10)) * (#R.toFinset : ℝ) ≤
            (#B.toFinset : ℝ) ∧
        (1 + (1 / 2 : ℝ) / 80) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
          expectLinfNorm
            (expectConv (normalizedDensity (diagConvSum col (R.dilate σ).toFinset))
              (normalizedIndicator B.toFinset)))
    (A : Finset (G × G)) (hA : IsSkewCornerFree (A : Set (G × G)))
    {d : ℝ} (hd_ge1 : 1 ≤ d)
    (hA_eq : (#A : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) ^ 2)
    (hKall_d12_lt : K_all * d ^ 12 < Real.log (Fintype.card G : ℝ)) : False := by
  classical
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  let r : ℕ := ⌈C_rk * (2 * d) ^ 8⌉₊ + 1
  let kMax : ℕ := ⌈4 * (2 * d) / (1 / 80 : ℝ)⌉₊
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = Real.exp (-C_δ * d ^ 11) := ⟨_, rfl⟩
  let ρ₀ : ℝ := min (1 / 2 : ℝ)
    (c_sp * (1 / 2 : ℝ) / (((r * (1 + kMax) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d)))
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hδ0 : 0 < δ := by rw [hδ_eq]; exact Real.exp_pos _
  have hδ1 : δ < 1 := by
    rw [hδ_eq, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
    exact mul_pos hCδ_pos (pow_pos (by linarith only [hd_ge1]) 11)
  have hρ₀0 : 0 < ρ₀ := by
    refine lt_min (by norm_num) ?_
    have hr_pos : 0 < r := Nat.succ_pos _
    have hk_pos : 0 < 1 + kMax := by omega
    positivity
  have hρ₀1 : ρ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hcol_sq := col_sum_sq_ge_of_density A hA_eq
  obtain ⟨R, ρ, w, x, _, _, hR_reg, _, hR_rk_max, _, _, hR_sz, hC_reg, hρ_pos, hρ_le,
      _, hρ_lb, _, hsp, hsum_sq⟩ :=
    exists_bohr_isSimSpreadBohr (by norm_num : (0 : ℝ) < 1 / 80) (by norm_num) hδ0 hδ1
      hρ₀0 hρ₀1 hr1 (by linarith only [hd_ge1] : 0 ≤ 2 * d) (columnSlice A) hcol_sq
  have hρ_lt1 : ρ < 1 := hρ_le.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨_, hrk_prod_le, hkMax_le, hlog_ρ⟩ :=
    log_dilate_ratio_bound hc_sp0 hCrk0 hd_ge1 hρ_pos hKr_eq hKrk_eq hA₀_eq hB₀_eq hKρ_eq hρ_lb
  have hR_rk_le : (R.rank : ℝ) ≤ K_rk * d ^ 9 :=
    (by exact_mod_cast hR_rk_max : (R.rank : ℝ) ≤ ((r * (1 + kMax) : ℕ) : ℝ)).trans hrk_prod_le
  let C : Finset G := (R.dilate ρ).toFinset
  let col' : G → Finset G := fun g ↦ (-x (g + w) +ᵥ columnSlice A (g + w)) ∩ R.toFinset
  have hσ_sp : ρ ≤ c_sp * (1 / 2 : ℝ) / ((R.rank : ℝ) * (2 : ℝ) ^ (2 * d)) := by
    have h1 : ρ ≤ c_sp * (1 / 2 : ℝ) / (((r * (1 + kMax) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d)) :=
      hρ_le.trans (min_le_right _ _)
    refine h1.trans ?_
    have hR_pos_rk : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
    have hrk_cast : (R.rank : ℝ) ≤ ((r * (1 + kMax) : ℕ) : ℝ) := by exact_mod_cast hR_rk_max
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := Real.rpow_pos_of_pos zero_lt_two _
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hR_pos_rk h2d_pos)
      (mul_le_mul_of_nonneg_right hrk_cast h2d_pos.le)
  have hsub_R : ∀ g ∈ C, col' g ⊆ R.toFinset := fun _ _ ↦ Finset.inter_subset_right
  have hsum_col' :
      (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col' g) : ℝ) := by
    have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
    have hsum_sq' : (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) ≤
        ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 := by
      rw [show ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 =
          ∑ h ∈ w +ᵥ C, (#((-x h +ᵥ columnSlice A h) ∩ R.toFinset) : ℝ) ^ 2 from
        sum_sq_col'_eq_vadd A R C w x]
      simpa only [Finset.card_vadd_finset] using hsum_sq
    have hsum_le :
        ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 ≤ (#R.toFinset : ℝ) * ∑ g ∈ C, (#(col' g) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (Nat.cast_nonneg _)
    have hcomb := hsum_sq'.trans hsum_le
    have hcomb' : ((2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) * (#C : ℝ)) * (#R.toFinset : ℝ) ≤
        (∑ g ∈ C, (#(col' g) : ℝ)) * (#R.toFinset : ℝ) := by
      have hl : ((2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) * (#C : ℝ)) * (#R.toFinset : ℝ) =
          (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) ^ 2 * (#C : ℝ) := by ring
      have hr : (∑ g ∈ C, (#(col' g) : ℝ)) * (#R.toFinset : ℝ) =
          (#R.toFinset : ℝ) * ∑ g ∈ C, (#(col' g) : ℝ) := mul_comm _ _
      linarith only [hcomb, hl, hr]
    exact le_of_mul_le_mul_right hcomb' hR_pos
  rcases hstruc hR_reg hρ_pos (by linarith only [hd_ge1] : 0 ≤ 2 * d) hσ_sp hC_reg col' hsub_R
      hsum_col' with
    hcase1 | ⟨B, hB_reg, hB_le, hB_rk, hB_sz, hB_linf⟩
  · have hlog_le := log_card_le_of_isSkewCornerFree_struc A hA hKrk_ge1 hKρ_nn hd_ge1 hρ_pos
      hρ_lt1 hR_rk_le hlog_ρ hkMax_le hCδ_pos.le (hδ_eq ▸ hR_sz) w x hsum_sq hcase1
    rw [← hKall_eq] at hlog_le
    exact absurd hlog_le (not_le_of_gt hKall_d12_lt)
  · have hsp_tr : IsSimSpreadBohr R C r δ (1 + 1 / 80) col' :=
      isSimSpreadBohr_vadd_translate hsp
    obtain ⟨α, hα_eq⟩ :
        ∃ α : ℝ, α = ∑ g ∈ C, ((#(col' g) : ℝ) / (Fintype.card G : ℝ)) ^ 2 := ⟨_, rfl⟩
    have hα_pos : 0 < α := by
      have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
      have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr (R.dilate ρ).card_toFinset_pos
      have hsq_pos : 0 < ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 := by
        rw [show ∑ g ∈ C, (#(col' g) : ℝ) ^ 2 =
            ∑ h ∈ w +ᵥ C, (#((-x h +ᵥ columnSlice A h) ∩ R.toFinset) : ℝ) ^ 2 from
          sum_sq_col'_eq_vadd A R C w x]
        have hpos_lhs : 0 < (2 : ℝ) ^ (-(2 * d)) * (#R.toFinset : ℝ) ^ 2 *
            (#(w +ᵥ C) : ℝ) := by
          rw [Finset.card_vadd_finset]
          exact mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (sq_pos_of_pos hR_pos))
            hC_pos
        exact hpos_lhs.trans_le hsum_sq
      rw [hα_eq]
      simp_rw [div_pow, ← Finset.sum_div]
      exact div_pos hsq_pos (sq_pos_of_pos hG_pos)
    have hB_rk_nat : B.rank ≤ R.rank + r := by
      have hCrk_le : C_rk * (2 * d) ^ 8 ≤ (r : ℝ) :=
        (Nat.le_ceil _).trans (by push_cast [r]; linarith only)
      have hcast : (B.rank : ℝ) ≤ ((R.rank + r : ℕ) : ℝ) := by
        push_cast
        linarith only [hB_rk, hCrk_le]
      exact_mod_cast hcast
    have hδ_lt_exp := bohr_density_exp_lt hCd0 hKrk_ge1 hKρ_nn hd_ge1 hKB_eq hCδ_eq R.rank_pos
      hR_rk_le hlog_ρ
    rw [← hδ_eq] at hδ_lt_exp
    have hB_sz_δ : δ * (#R.toFinset : ℝ) ≤ (#B.toFinset : ℝ) :=
      (mul_le_mul_of_nonneg_right hδ_lt_exp.le (Nat.cast_nonneg _)).trans hB_sz
    have hlinf_ub := expectLinfNorm_expectConv_le_of_isSimSpreadBohr hr1 hδ0 hδ1
      (by norm_num : (1 : ℝ) < 1 + 1 / 80) hsp_tr hα_eq hα_pos hB_reg hB_le hB_rk_nat hB_sz_δ
    have hfun_eq : normalizedDensity (diagConvSum col' C) =
        fun z ↦ α⁻¹ * ∑ g ∈ C, diffConv (indicatorFun (col' g)) (indicatorFun (col' g)) z := by
      ext z
      rw [normalizedDensity_apply, expect_diagConvSum, diagConvSum_apply, div_eq_inv_mul, ← hα_eq]
    rw [hfun_eq] at hB_linf
    have hcomb_linf : (1 + (1 / 2 : ℝ) / 80) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
        Real.sqrt (1 + 1 / 80) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) :=
      hB_linf.trans hlinf_ub
    have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
    have hsqrt_ge : 1 + 1 / 160 ≤ Real.sqrt (1 + 1 / 80 : ℝ) := by
      have h := le_of_mul_le_mul_right hcomb_linf (div_pos hG_pos hR_pos)
      linarith only [h]
    exact absurd hsqrt_ge (not_le_of_gt sqrt_one_add_inv_eighty_lt)

/-- **Skew-corner-free bound in arbitrary finite abelian groups** (`thm:corner_bounds_Abelian`,
`ostuni_2025.tex:665-670, 765-777`): there exists an absolute constant `c > 0` such that any
skew-corner-free subset `A ⊆ G × G` of a finite additive abelian group `G` has cardinality at most
`exp(-c * (log |G|)^(1/12)) * |G|^2`. Depends on `AddChar.bohrAlmostPeriodicity_pillar`. -/
theorem skewCornerFree_card_le_exp_abelian :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A : Finset (G × G)), IsSkewCornerFree (A : Set (G × G)) →
        (#A : ℝ) ≤
          Real.exp (-c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ)) *
            (Fintype.card G : ℝ) ^ 2 := by
  classical
  obtain ⟨c_sp, hc_sp0, hsp_eps⟩ := bohr_struc_vs_pseudo
  obtain ⟨C_rk, C_d, hCrk0, hCd0, hstruc⟩ :=
    hsp_eps (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  clear hsp_eps
  obtain ⟨K_r, hKr_eq⟩ : ∃ K_r : ℝ, K_r = 256 * C_rk + 2 := ⟨_, rfl⟩
  obtain ⟨K_rk, hKrk_eq⟩ : ∃ K_rk : ℝ, K_rk = 642 * K_r := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀_eq⟩ : ∃ A₀ : ℝ, A₀ = max 2 (2 * K_rk / c_sp) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀_eq⟩ : ∃ B₀ : ℝ, B₀ = 128000 * K_rk := ⟨_, rfl⟩
  obtain ⟨K_ρ, hKρ_eq⟩ : ∃ K_ρ : ℝ,
      K_ρ = (Real.log A₀ + 9 + 2 * Real.log 2) + 641 * (Real.log B₀ + 9 + 2 * Real.log 2) :=
    ⟨_, rfl⟩
  obtain ⟨K_B, hKB_eq⟩ : ∃ K_B : ℝ,
      K_B = K_rk * K_ρ + 4 * K_rk + 2 * K_rk * (Real.log K_rk + 9) + 1024 := ⟨_, rfl⟩
  obtain ⟨C_δ, hCδ_eq⟩ : ∃ C_δ : ℝ, C_δ = C_d * K_B + 1 := ⟨_, rfl⟩
  obtain ⟨K_all, hKall_eq⟩ : ∃ K_all : ℝ,
      K_all = 7 + 2 * (641 * C_δ) + 3 * (K_rk * (4 + K_ρ) + 641 * C_δ) := ⟨_, rfl⟩
  have hKr_gt2 : 2 < K_r := by rw [hKr_eq]; linarith only [hCrk0]
  have hKrk_ge1 : 1 ≤ K_rk := by rw [hKrk_eq]; linarith only [hKr_gt2]
  have hKρ_nn : 0 ≤ K_ρ := by
    have hA₀_ge1 : 1 ≤ A₀ := by rw [hA₀_eq]; exact le_trans (by norm_num) (le_max_left _ _)
    have hB₀_ge1 : 1 ≤ B₀ := by rw [hB₀_eq]; linarith only [hKrk_ge1]
    have h1 := Real.log_nonneg hA₀_ge1
    have h2 := Real.log_nonneg hB₀_ge1
    have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    rw [hKρ_eq]
    linarith only [h1, h2, h3]
  have hCδ_pos : 0 < C_δ := by
    have hlogK_nn : 0 ≤ Real.log K_rk := Real.log_nonneg hKrk_ge1
    have hKB_nn : 0 ≤ K_B := by rw [hKB_eq]; positivity
    have hmul_nn : 0 ≤ C_d * K_B := mul_nonneg hCd0.le hKB_nn
    rw [hCδ_eq]
    linarith only [hmul_nn]
  have hKall_ge7 : 7 ≤ K_all := by
    have htail : 0 ≤ 2 * (641 * C_δ) + 3 * (K_rk * (4 + K_ρ) + 641 * C_δ) := by positivity
    rw [hKall_eq]
    linarith only [htail]
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = Real.log 2 / (2 * K_all) := ⟨_, rfl⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by rw [hc_eq]; exact div_pos hlog2_pos (by linarith only [hKall_ge7])
  refine ⟨c, hc_pos, ?_⟩
  intro G _ _ _ A hA
  by_cases hG1 : Fintype.card G ≤ 1
  · have hG_eq1 : Fintype.card G = 1 := le_antisymm hG1 Fintype.card_pos
    have hA_le1 : (#A : ℝ) ≤ 1 := by
      have hsub : #A ≤ Fintype.card (G × G) := Finset.card_le_univ A
      rw [Fintype.card_prod, hG_eq1, mul_one] at hsub
      exact_mod_cast hsub
    rw [hG_eq1]
    simp [Real.log_one, hA_le1]
  have hG2 : 2 ≤ Fintype.card G := by omega
  by_cases hA0 : A = ∅
  · subst hA0
    simp only [card_empty, Nat.cast_zero]
    positivity
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0).card_pos
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf := card_le_half_sq_of_isSkewCornerFree A hG2 hA
  have hlogG_pos : 0 < Real.log (Fintype.card G : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card G))
  by_cases hc_small : c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ) ≤ Real.log 2
  · have hexp_ge :
        (1 / 2 : ℝ) ≤ Real.exp (-c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ)) := by
      have h1 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [h1]
      exact Real.exp_le_exp.mpr (by linarith only [hc_small])
    exact hhalf.trans (mul_le_mul_of_nonneg_right hexp_ge (by positivity))
  push Not at hc_small
  by_contra! hgt
  obtain ⟨d, hd_eq⟩ :
      ∃ d : ℝ, d = Real.log ((Fintype.card G : ℝ) ^ 2 / (#A : ℝ)) / Real.log 2 := ⟨_, rfl⟩
  have hd_ge1 : 1 ≤ d := by
    have hratio : 2 ≤ (Fintype.card G : ℝ) ^ 2 / (#A : ℝ) := by
      rw [le_div_iff₀ hA_pos]
      linarith only [hhalf]
    have hlog_ge : Real.log 2 ≤ Real.log ((Fintype.card G : ℝ) ^ 2 / (#A : ℝ)) :=
      Real.log_le_log (by norm_num) hratio
    rw [hd_eq]
    exact (one_le_div hlog2_pos).mpr hlog_ge
  have hA_eq : (#A : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) ^ 2 := by
    have h2d : (2 : ℝ) ^ (-d) = (#A : ℝ) / (Fintype.card G : ℝ) ^ 2 := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have harg : Real.log 2 * -d = Real.log ((#A : ℝ) / (Fintype.card G : ℝ) ^ 2) := by
        rw [hd_eq, mul_neg, mul_div_cancel₀ _ hlog2_pos.ne', ← Real.log_inv, inv_div]
      rw [harg, Real.exp_log (div_pos hA_pos (sq_pos_of_pos hG_pos))]
    rw [h2d]
    exact (div_mul_cancel₀ (#A : ℝ) (sq_pos_of_pos hG_pos).ne').symm
  have hd_lt : d < (c / Real.log 2) * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ) := by
    have hratio_lt : (Fintype.card G : ℝ) ^ 2 / (#A : ℝ) <
        Real.exp (c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ)) := by
      rw [div_lt_iff₀ hA_pos]
      have hexp_mul := mul_lt_mul_of_pos_left hgt
        (Real.exp_pos (c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ)))
      have hsum0 : c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ) +
          -c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ) = 0 := by ring
      rw [← mul_assoc, ← Real.exp_add, hsum0, Real.exp_zero, one_mul] at hexp_mul
      exact hexp_mul
    have hlog_lt : Real.log ((Fintype.card G : ℝ) ^ 2 / (#A : ℝ)) <
        c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ) := by
      have hratio_pos : 0 < (Fintype.card G : ℝ) ^ 2 / (#A : ℝ) :=
        div_pos (sq_pos_of_pos hG_pos) hA_pos
      calc
        Real.log ((Fintype.card G : ℝ) ^ 2 / (#A : ℝ))
          < Real.log (Real.exp (c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ))) :=
            Real.log_lt_log hratio_pos hratio_lt
        _ = c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ) := Real.log_exp _
    rw [hd_eq, show (c / Real.log 2) * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ) =
        (c * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ)) / Real.log 2 by ring]
    exact div_lt_div_of_pos_right hlog_lt hlog2_pos
  have hKall_d12_lt : K_all * d ^ 12 < Real.log (Fintype.card G : ℝ) := by
    have hd12_lt :
        d ^ 12 < ((c / Real.log 2) * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ)) ^ 12 :=
      pow_lt_pow_left₀ hd_lt (by linarith only [hd_ge1]) (by norm_num)
    have hrhs_eq :
        ((c / Real.log 2) * (Real.log (Fintype.card G : ℝ)) ^ (1 / 12 : ℝ)) ^ 12 =
          ((2 * K_all) ^ 12)⁻¹ * Real.log (Fintype.card G : ℝ) := by
      have h12 : (1 / 12 : ℝ) * ((12 : ℕ) : ℝ) = 1 := by norm_num
      rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 12 : ℝ)) 12,
        ← Real.rpow_mul hlogG_pos.le, h12, Real.rpow_one]
      have hc_div : c / Real.log 2 = (2 * K_all)⁻¹ := by
        rw [hc_eq, div_div, mul_comm (2 * K_all), ← div_div, div_self hlog2_pos.ne', one_div]
      rw [hc_div, inv_pow]
    rw [hrhs_eq] at hd12_lt
    have hfac : K_all * ((2 * K_all) ^ 12)⁻¹ < 1 := by
      have hpow : 2 * K_all ≤ (2 * K_all) ^ 12 :=
        le_self_pow₀ (by linarith only [hKall_ge7]) (by norm_num)
      rw [← div_eq_mul_inv, div_lt_one (pow_pos (by linarith only [hKall_ge7]) 12)]
      linarith only [hpow, hKall_ge7]
    calc
      K_all * d ^ 12
        < K_all * (((2 * K_all) ^ 12)⁻¹ * Real.log (Fintype.card G : ℝ)) :=
          mul_lt_mul_of_pos_left hd12_lt (by linarith only [hKall_ge7])
      _ = (K_all * ((2 * K_all) ^ 12)⁻¹) * Real.log (Fintype.card G : ℝ) := by ring
      _ < 1 * Real.log (Fintype.card G : ℝ) := mul_lt_mul_of_pos_right hfac hlogG_pos
      _ = Real.log (Fintype.card G : ℝ) := one_mul _
  exact abelian_density_contradiction hc_sp0 hCrk0 hCd0 hKr_eq hKrk_eq hA₀_eq hB₀_eq hKρ_eq
    hKB_eq hCδ_eq hKall_eq hKrk_ge1 hKρ_nn hCδ_pos hstruc A hA hd_ge1 hA_eq hKall_d12_lt

end AbelianMain

/-! ### Integer Interval Bounds (`thm:corners_bounds_int`) -/

section IntegerInterval

private lemma isSkewCornerFree_image_zmod {n : ℕ} (hn : 0 < n) (A : Finset (ℤ × ℤ))
    (hsub : ∀ p ∈ A, p.1 ∈ Finset.Ico 0 (n : ℤ) ∧ p.2 ∈ Finset.Ico 0 (n : ℤ))
    (hA : IsSkewCornerFree (A : Set (ℤ × ℤ))) :
    let φ : ℤ × ℤ → ZMod (2 * n) × ZMod (2 * n) :=
      fun p ↦ ((p.1 : ZMod (2 * n)), (p.2 : ZMod (2 * n)))
    #(A.image φ) = #A ∧
      IsSkewCornerFree ((A.image φ : Finset _) : Set (ZMod (2 * n) × ZMod (2 * n))) := by
  intro φ
  have hN_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
  have hcast_inj : ∀ {a b : ℤ}, -(2 * (n : ℤ)) < a - b → a - b < 2 * (n : ℤ) →
      (a : ZMod (2 * n)) = (b : ZMod (2 * n)) → a = b := by
    intro a b hlo hhi heq
    have hdvd : ((2 * n : ℕ) : ℤ) ∣ a - b :=
      dvd_sub_comm.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub a b (2 * n)).mp heq)
    push_cast at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases Int.lt_or_lt_of_ne hk_ne with hk_neg | hk_pos
      · have hk_le : k ≤ -1 := by omega
        have hmul : (2 * (n : ℤ)) * k ≤ (2 * (n : ℤ)) * (-1) :=
          mul_le_mul_of_nonneg_left hk_le hN_pos.le
        omega
      · have hk_ge : 1 ≤ k := by omega
        have hmul : (2 * (n : ℤ)) * 1 ≤ (2 * (n : ℤ)) * k :=
          mul_le_mul_of_nonneg_left hk_ge hN_pos.le
        omega
    rw [hk0, mul_zero] at hk
    linarith only [hk]
  have hinj : Set.InjOn φ (A : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    obtain ⟨hp1, hp2⟩ := hsub p hp
    obtain ⟨hq1, hq2⟩ := hsub q hq
    simp only [Finset.mem_Ico] at hp1 hp2 hq1 hq2
    have h1 := hcast_inj (by omega) (by omega) (Prod.mk.inj hpq).1
    have h2 := hcast_inj (by omega) (by omega) (Prod.mk.inj hpq).2
    exact Prod.ext h1 h2
  have hcard : #(A.image φ) = #A := Finset.card_image_of_injOn hinj
  have hfree : IsSkewCornerFree ((A.image φ : Finset _) : Set (ZMod (2 * n) × ZMod (2 * n))) := by
    rw [isSkewCornerFree_def]
    intro x' y' y'' h' hsc
    rw [isSkewCorner_def] at hsc
    rcases hsc with ⟨h1, h2, h3⟩
    simp only [Finset.mem_coe, Finset.mem_image, Prod.exists, Prod.mk.injEq, φ] at h1 h2 h3
    rcases h1 with ⟨x₁, y₁, hmem1, hx₁, hy₁⟩
    rcases h2 with ⟨x₂, y₂, hmem2, hx₂, hy₂⟩
    rcases h3 with ⟨x₃, y₃, hmem3, hx₃, hy₃⟩
    obtain ⟨hx₁_bnd, hy₁_bnd⟩ := hsub (x₁, y₁) hmem1
    obtain ⟨hx₂_bnd, hy₂_bnd⟩ := hsub (x₂, y₂) hmem2
    obtain ⟨hx₃_bnd, hy₃_bnd⟩ := hsub (x₃, y₃) hmem3
    simp only [Finset.mem_Ico] at hx₁_bnd hy₁_bnd hx₂_bnd hy₂_bnd hx₃_bnd hy₃_bnd
    have hx₁₂ : x₁ = x₂ := hcast_inj (by omega) (by omega) (hx₁.trans hx₂.symm)
    subst hx₁₂
    have hh' : h' = ((y₂ - y₁ : ℤ) : ZMod (2 * n)) := by
      push_cast
      rw [hy₁, hy₂]
      ring
    have hx₃_eq : x₃ = x₁ + (y₂ - y₁) := by
      refine hcast_inj (by omega) (by omega) ?_
      rw [Int.cast_add, hx₃, hx₁, ← hh']
    have hzero : y₂ - y₁ = 0 := by
      refine (isSkewCornerFree_def _).mp hA x₁ y₁ y₃ (y₂ - y₁)
        ((isSkewCorner_def _ _ _ _ _).mpr ⟨Finset.mem_coe.mpr hmem1, ?_, ?_⟩)
      · simpa only [Finset.mem_coe, add_sub_cancel] using hmem2
      · simpa only [Finset.mem_coe, ← hx₃_eq] using hmem3
    rw [hh', hzero, Int.cast_zero]
  exact ⟨hcard, hfree⟩

private lemma card_le_sq_sub_one_of_isSkewCornerFree_Ico {n : ℕ} (hn : 2 ≤ n)
    (A : Finset (ℤ × ℤ))
    (hsub : ∀ p ∈ A, p.1 ∈ Finset.Ico 0 (n : ℤ) ∧ p.2 ∈ Finset.Ico 0 (n : ℤ))
    (hA : IsSkewCornerFree (A : Set (ℤ × ℤ))) :
    #A ≤ n ^ 2 - 1 := by
  let S : Finset (ℤ × ℤ) := Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)
  have hAS : A ⊆ S := fun p hp ↦ Finset.mem_product.mpr (hsub p hp)
  have hS_card : #S = n ^ 2 := by
    simp [S, Finset.card_product, Int.card_Ico, sq]
  have hnot_all : ¬((0, 0) ∈ A ∧ (0, 1) ∈ A ∧ (1, 0) ∈ A) := by
    rintro ⟨h00, h01, h10⟩
    have hzero : (1 : ℤ) = 0 :=
      (isSkewCornerFree_def _).mp hA 0 0 0 1
        ((isSkewCorner_def _ _ _ _ _).mpr ⟨h00, by simpa using h01, by simpa using h10⟩)
    omega
  have hss : A ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hAS, ?_⟩
    intro heq
    apply hnot_all
    refine ⟨?_, ?_, ?_⟩ <;> rw [heq] <;> simp [S, Finset.mem_product, Finset.mem_Ico] <;> omega
  have hlt : #A < #S := Finset.card_lt_card hss
  omega

/-- Half-open integer interval skew-corner-free bound (`Ico 0 n`): any skew-corner-free subset
`A ⊆ [0, n) × [0, n)` has cardinality at most `exp(-c * (log n)^(1/12)) * n^2` for a universal
constant `c > 0`. Depends on `AddChar.bohrAlmostPeriodicity_pillar`. -/
theorem skewCornerFree_card_le_exp_Ico :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (A : Finset (ℤ × ℤ)),
      (∀ p ∈ A, p.1 ∈ Finset.Ico 0 (n : ℤ) ∧ p.2 ∈ Finset.Ico 0 (n : ℤ)) →
      IsSkewCornerFree (A : Set (ℤ × ℤ)) →
      (#A : ℝ) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (n : ℝ) ^ 2 := by
  obtain ⟨c_ab, hc_ab_pos, hAb⟩ := skewCornerFree_card_le_exp_abelian
  let N₀ : ℕ := max 2 ⌈Real.exp ((2 * Real.log 4 / c_ab) ^ 12)⌉₊
  have hN₀2 : 2 ≤ N₀ := le_max_left _ _
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  let c : ℝ := min (c_ab / 2) ((1 / (N₀ : ℝ) ^ 2) / (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ))
  have hc_pos : 0 < c := by
    refine lt_min (by positivity) ?_
    have hN₀_pos : (0 : ℝ) < N₀ := by positivity
    positivity
  refine ⟨c, hc_pos, ?_⟩
  intro n A hsub hA
  rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq
    have hA_empty : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp1 := (hsub p hp).1
      simp at hp1
    simp [hA_empty]
  · subst hn1
    have hA_le1 : #A ≤ 1 := by
      have hsub1 : A ⊆ ({(0, 0)} : Finset (ℤ × ℤ)) := fun p hp ↦ by
        obtain ⟨h1, h2⟩ := hsub p hp
        simp only [Finset.mem_Ico, Nat.cast_one] at h1 h2
        rw [Finset.mem_singleton]
        ext <;> omega
      exact (Finset.card_le_card hsub1).trans (by simp)
    have hA_real : (#A : ℝ) ≤ 1 := by exact_mod_cast hA_le1
    simp [Real.log_one, hA_real]
  · have hn_pos : 0 < n := by omega
    have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    by_cases hbig : N₀ ≤ n
    · have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by norm_num) hn_pos.ne'⟩
      obtain ⟨hcard, hfree⟩ := isSkewCornerFree_image_zmod hn_pos A hsub hA
      have hbound := hAb _ hfree
      have hcard_ZMod : Fintype.card (ZMod (2 * n)) = 2 * n := ZMod.card (2 * n)
      rw [hcard, hcard_ZMod] at hbound
      have hN_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
      rw [hN_cast] at hbound
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hn_cast])
      have hlog2n_ge : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith only [hn_cast])
      have hrpow_le : (Real.log (n : ℝ)) ^ (1 / 12 : ℝ) ≤
          (Real.log (2 * (n : ℝ))) ^ (1 / 12 : ℝ) :=
        Real.rpow_le_rpow hlogn_pos.le hlog2n_ge (by norm_num)
      have hexp_N₀ : Real.exp ((2 * Real.log 4 / c_ab) ^ 12) ≤ (n : ℝ) := by
        have h1 : Real.exp ((2 * Real.log 4 / c_ab) ^ 12) ≤
            (⌈Real.exp ((2 * Real.log 4 / c_ab) ^ 12)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈Real.exp ((2 * Real.log 4 / c_ab) ^ 12)⌉₊ : ℝ) ≤ (N₀ : ℝ) := by
          exact_mod_cast le_max_right 2 _
        have h3 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
        exact h1.trans (h2.trans h3)
      have hlog_ge : (2 * Real.log 4 / c_ab) ^ 12 ≤ Real.log (n : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_N₀
      have hlog4_le : Real.log 4 ≤ (c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ) := by
        have hbase : 2 * Real.log 4 / c_ab ≤ (Real.log (n : ℝ)) ^ (1 / 12 : ℝ) := by
          have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have h1 := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 12)
          rw [← Real.rpow_natCast (_ / c_ab) 12, ← Real.rpow_mul (by positivity)] at h1
          have h12 : (12 : ℕ) * (1 / 12 : ℝ) = 1 := by norm_num
          rw [h12, Real.rpow_one] at h1
          exact h1
        have hmul := (div_le_iff₀ hc_ab_pos).mp hbase
        linarith only [hmul]
      have h4_exp : 4 * Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) ≤ 1 := by
        have h4eq : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        rw [h4eq, ← Real.exp_add, Real.exp_le_one_iff]
        linarith only [hlog4_le]
      have hc_le : c ≤ c_ab / 2 := min_le_left _ _
      have hexp_split :
          Real.exp (-c_ab * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (4 * (n : ℝ) ^ 2) =
            (4 * Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ))) *
              (Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (n : ℝ) ^ 2) := by
        have hexp_id : Real.exp (-c_ab * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) =
            Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) *
              Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) := by
          rw [← Real.exp_add]
          congr 1; ring
        rw [hexp_id]
        ring
      calc
        (#A : ℝ) ≤ Real.exp (-c_ab * (Real.log (2 * (n : ℝ))) ^ (1 / 12 : ℝ)) * (2 * (n : ℝ)) ^ 2 :=
          hbound
        _ ≤ Real.exp (-c_ab * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (4 * (n : ℝ) ^ 2) := by
          have hexp_mono : Real.exp (-c_ab * (Real.log (2 * (n : ℝ))) ^ (1 / 12 : ℝ)) ≤
              Real.exp (-c_ab * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) := by
            rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
            exact mul_le_mul_of_nonneg_left hrpow_le hc_ab_pos.le
          have hsq : (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 := by ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_right hexp_mono (by positivity)
        _ = (4 * Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ))) *
              (Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (n : ℝ) ^ 2) :=
          hexp_split
        _ ≤ 1 * (Real.exp (-c * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (n : ℝ) ^ 2) := by
          have hexp_c : Real.exp (-(c_ab / 2) * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) ≤
              Real.exp (-c * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) := by
            rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
            have hpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ (1 / 12 : ℝ) :=
              Real.rpow_nonneg hlogn_pos.le _
            exact mul_le_mul_of_nonneg_right hc_le hpow_nn
          exact mul_le_mul h4_exp (mul_le_mul_of_nonneg_right hexp_c (by positivity))
            (by positivity) zero_le_one
        _ = Real.exp (-c * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (n : ℝ) ^ 2 := one_mul _
    · push Not at hbig
      have hcard_le : #A ≤ n ^ 2 - 1 := card_le_sq_sub_one_of_isSkewCornerFree_Ico hn2 A hsub hA
      have hcard_real : (#A : ℝ) ≤ (1 - 1 / (N₀ : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
        have h1 : (#A : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by
          have h1_le : 1 ≤ n ^ 2 := by
            calc
              1 ≤ n := by omega
              _ ≤ n * n := Nat.le_mul_self n
              _ = n ^ 2 := (sq n).symm
          have hcast : (#A : ℝ) ≤ ((n ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          rwa [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one] at hcast
        have hn_le_N₀ : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hbig.le
        have hdiv_le : 1 / (N₀ : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by gcongr
        calc
          (#A : ℝ) ≤ (n : ℝ) ^ 2 - 1 := h1
          _ = (1 - 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by field_simp
          _ ≤ (1 - 1 / (N₀ : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hdiv_le]) (sq_nonneg (n : ℝ))
      have h1_exp : 1 - 1 / (N₀ : ℝ) ^ 2 ≤ Real.exp (-(1 / (N₀ : ℝ) ^ 2)) := by
        linarith only [Real.add_one_le_exp (-(1 / (N₀ : ℝ) ^ 2))]
      have hrpow_le : (Real.log (n : ℝ)) ^ (1 / 12 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ) := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hn_cast])
        have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hbig.le)
        exact Real.rpow_le_rpow hlogn_nn hlog_le (by norm_num)
      have hexp_mono : Real.exp (-(1 / (N₀ : ℝ) ^ 2)) ≤
          Real.exp (-c * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hc_N₀ : c * (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ) ≤ 1 / (N₀ : ℝ) ^ 2 := by
          have hrpow_pos : 0 < (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ) :=
            Real.rpow_pos_of_pos hlogN₀_pos _
          calc
            c * (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ)
              ≤ ((1 / (N₀ : ℝ) ^ 2) / (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ)) *
                  (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hrpow_pos.le
            _ = 1 / (N₀ : ℝ) ^ 2 := div_mul_cancel₀ _ hrpow_pos.ne'
        have hc_n :
            c * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ) ≤ c * (Real.log (N₀ : ℝ)) ^ (1 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le hc_pos.le
        linarith only [hc_N₀, hc_n]
      exact hcard_real.trans (mul_le_mul_of_nonneg_right (h1_exp.trans hexp_mono) (by positivity))

/-- **Skew-corner-free bound in integer intervals** (`thm:corners_bounds_int`,
`ostuni_2025.tex:123-125, 672-674`): there exists an absolute constant `c > 0` such that any
skew-corner-free subset `A ⊆ [1, n] × [1, n]` has cardinality at most
`exp(-c * (log n)^(1/12)) * n^2`. Depends on `AddChar.bohrAlmostPeriodicity_pillar`. -/
theorem skewCornerFree_card_le_exp_Icc :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (A : Finset (ℤ × ℤ)),
      (∀ p ∈ A, p.1 ∈ Finset.Icc 1 (n : ℤ) ∧ p.2 ∈ Finset.Icc 1 (n : ℤ)) →
      IsSkewCornerFree (A : Set (ℤ × ℤ)) →
      (#A : ℝ) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ (1 / 12 : ℝ)) * (n : ℝ) ^ 2 := by
  obtain ⟨c, hc_pos, hIco⟩ := skewCornerFree_card_le_exp_Ico
  refine ⟨c, hc_pos, ?_⟩
  intro n A hsub hA
  let B : Finset (ℤ × ℤ) := vShift (hShift A (-1)) (fun _ ↦ (-1 : ℤ))
  have hB_card : #B = #A := by
    dsimp only [B]
    rw [card_vShift, card_hShift]
  have hB_free : IsSkewCornerFree (B : Set (ℤ × ℤ)) :=
    isSkewCornerFree_vShift _ (isSkewCornerFree_hShift (-1) hA)
  have hB_sub : ∀ p ∈ B, p.1 ∈ Finset.Ico 0 (n : ℤ) ∧ p.2 ∈ Finset.Ico 0 (n : ℤ) := by
    rintro ⟨x, y⟩ hp
    dsimp only [B] at hp
    rw [mem_vShift_iff, mem_hShift_iff] at hp
    have hmem := hsub (x - -1, y - -1) hp
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hmem ⊢
    omega
  have hbound := hIco n B hB_sub hB_free
  rwa [hB_card] at hbound

end IntegerInterval

end Papers.arxiv_2404_07380
