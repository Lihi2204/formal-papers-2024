module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Autry, Slade Gunter, Christopher
   Housholder, and Steven Senger, "Bounds on distinct and repeated dot product trees",
   arXiv:2409.09683 (2024), https://arxiv.org/abs/2409.09683. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09683.Defs

import Papers.arxiv_2409_09683.PinnedDotProducts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort

/-!
# Higher-Dimensional Pinned Dot Product Lower Bounds

Formalizes Theorem 1.2 of `arXiv:2409.09683` (`dpTree3arxiv.tex`,
lines 87–90 and 181–208): for every dimension `d ≥ 2`, there exist `c > 0` and `N₀ : ℕ` such that
every finite point set `E ⊆ EuclideanSpace ℝ (Fin d)` with `|E| ≥ N₀` contains a point `x ∈ E`
determining at least `c * |E|^(2 / (2d - 1))` distinct dot products with `E`.

## Main declarations

- `exists_good_pin_higherDim`: Theorem 1.2 in `EuclideanSpace ℝ (Fin d)`
  for all `d ≥ 2`.

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Theorem 1.2 (`\label{highDim1}`, lines 87–90 and 181–208): `exists_good_pin_higherDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open AffineSubspace
open scoped InnerProductSpace

section HigherDimPinned

private noncomputable def hyperplaneIsometry {d' : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (d' + 1))} (hx₀ : x₀ ≠ 0) (α : ℝ) :
    (innerEqHyperplane x₀ α).direction ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d') :=
  (stdOrthonormalBasis ℝ (innerEqHyperplane x₀ α).direction).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (by rw [finrank_direction_innerEqHyperplane hx₀ α]; omega)))

private lemma inner_eq_base_add_hyperplaneIsometry {d' : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (d' + 1))} (hx₀ : x₀ ≠ 0) (α : ℝ) :
    let p₀ : EuclideanSpace ℝ (Fin (d' + 1)) := (α / ‖x₀‖ ^ 2) • x₀
    ∀ p q : EuclideanSpace ℝ (Fin (d' + 1)),
      ∀ (hp : p ∈ innerEqHyperplane x₀ α) (hq : q ∈ innerEqHyperplane x₀ α),
      ⟪p, q⟫_ℝ = ⟪p₀, p₀⟫_ℝ +
        ⟪hyperplaneIsometry hx₀ α ⟨p - p₀, by
            have hp₀ : p₀ ∈ innerEqHyperplane x₀ α := by
              rw [mem_innerEqHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
              exact div_mul_cancel₀ α (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))
            simpa [vsub_eq_sub] using vsub_mem_direction hp hp₀⟩,
          hyperplaneIsometry hx₀ α ⟨q - p₀, by
            have hp₀ : p₀ ∈ innerEqHyperplane x₀ α := by
              rw [mem_innerEqHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
              exact div_mul_cancel₀ α (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))
            simpa [vsub_eq_sub] using vsub_mem_direction hq hp₀⟩⟫_ℝ := by
  intro p₀ p q hp hq
  have hp₀ : p₀ ∈ innerEqHyperplane x₀ α := by
    rw [mem_innerEqHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ α (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))
  have hp_sub : ⟪x₀, p - p₀⟫_ℝ = 0 := by
    rw [inner_sub_right, (mem_innerEqHyperplane_iff x₀ p α).mp hp,
      (mem_innerEqHyperplane_iff x₀ p₀ α).mp hp₀, sub_self]
  have hq_sub : ⟪x₀, q - p₀⟫_ℝ = 0 := by
    rw [inner_sub_right, (mem_innerEqHyperplane_iff x₀ q α).mp hq,
      (mem_innerEqHyperplane_iff x₀ p₀ α).mp hp₀, sub_self]
  have hp₀_q : ⟪p₀, q - p₀⟫_ℝ = 0 := by
    change ⟪(α / ‖x₀‖ ^ 2) • x₀, q - p₀⟫_ℝ = 0
    rw [inner_smul_left, hq_sub, mul_zero]
  have hp_p₀ : ⟪p - p₀, p₀⟫_ℝ = 0 := by
    rw [real_inner_comm]
    change ⟪(α / ‖x₀‖ ^ 2) • x₀, p - p₀⟫_ℝ = 0
    rw [inner_smul_left, hp_sub, mul_zero]
  have hiso : ⟪hyperplaneIsometry hx₀ α ⟨p - p₀, by
        simpa [vsub_eq_sub] using vsub_mem_direction hp hp₀⟩,
      hyperplaneIsometry hx₀ α ⟨q - p₀, by
        simpa [vsub_eq_sub] using vsub_mem_direction hq hp₀⟩⟫_ℝ =
      ⟪p - p₀, q - p₀⟫_ℝ :=
    (hyperplaneIsometry hx₀ α).inner_map_map _ _
  rw [hiso]
  calc
    ⟪p, q⟫_ℝ = ⟪p₀ + (p - p₀), p₀ + (q - p₀)⟫_ℝ := by rw [add_sub_cancel, add_sub_cancel]
    _ = ⟪p₀, p₀⟫_ℝ + ⟪p₀, q - p₀⟫_ℝ + (⟪p - p₀, p₀⟫_ℝ + ⟪p - p₀, q - p₀⟫_ℝ) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
    _ = ⟪p₀, p₀⟫_ℝ + ⟪p - p₀, q - p₀⟫_ℝ := by rw [hp₀_q, hp_p₀]; ring

private lemma exists_hyperplane_slice_card_ge {d : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ E) :
    ∃ α ∈ pinnedDotProducts x₀ E,
      E.card ≤ (pinnedDotProducts x₀ E).card *
        (by classical exact (E.filter (· ∈ innerEqHyperplane x₀ α)).card) := by
  classical
  have hne : (pinnedDotProducts x₀ E).Nonempty :=
    ⟨⟪x₀, x₀⟫_ℝ, (mem_pinnedDotProducts_iff x₀ E _).mpr ⟨x₀, hx₀, rfl⟩⟩
  have hcover : E = (pinnedDotProducts x₀ E).biUnion
      (fun α ↦ E.filter (· ∈ innerEqHyperplane x₀ α)) := by
    ext y
    simp only [Finset.mem_biUnion, mem_pinnedDotProducts_iff, Finset.mem_filter,
      mem_innerEqHyperplane_iff]
    constructor
    · intro hy
      exact ⟨⟪x₀, y⟫_ℝ, ⟨y, hy, rfl⟩, hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩
      exact hy
  have hsum : E.card ≤ ∑ α ∈ pinnedDotProducts x₀ E,
      (E.filter (· ∈ innerEqHyperplane x₀ α)).card := by
    conv_lhs => rw [hcover]
    exact Finset.card_biUnion_le
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := Finset.exists_max_image (pinnedDotProducts x₀ E)
    (fun α ↦ (E.filter (· ∈ innerEqHyperplane x₀ α)).card) hne
  refine ⟨α₀, hα₀_mem, hsum.trans ?_⟩
  calc
    ∑ α ∈ pinnedDotProducts x₀ E, (E.filter (· ∈ innerEqHyperplane x₀ α)).card
      ≤ ∑ _α ∈ pinnedDotProducts x₀ E, (E.filter (· ∈ innerEqHyperplane x₀ α₀)).card :=
        Finset.sum_le_sum fun α hα ↦ hα₀_max α hα
    _ = (pinnedDotProducts x₀ E).card * (E.filter (· ∈ innerEqHyperplane x₀ α₀)).card := by
        rw [Finset.sum_const, smul_eq_mul]

private lemma exists_good_pin_higherDim_aux :
    ∀ m : ℕ, ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (E : Finset (EuclideanSpace ℝ (Fin (m + 2)))), N₀ ≤ E.card →
        ∃ x ∈ E,
          c * (E.card : ℝ) ^ ((2 : ℝ) / (2 * ((m + 2 : ℕ) : ℝ) - 1)) ≤
            ((pinnedDotProducts x E).card : ℝ)
  | 0 => by
    obtain ⟨c, N₀, hc, h2⟩ := exists_good_pin
    refine ⟨c, N₀, hc, fun E hE ↦ ?_⟩
    obtain ⟨x, hx, hcard⟩ := h2 E hE
    refine ⟨x, hx, ?_⟩
    convert hcard using 3
    norm_num
  | m + 1 => by
    obtain ⟨c', N', hc', hIH⟩ := exists_good_pin_higherDim_aux m
    let d' : ℕ := m + 2
    let d : ℕ := m + 3
    have hd'_ge : (2 : ℝ) ≤ (d' : ℝ) := by dsimp [d']; exact_mod_cast (by omega : 2 ≤ m + 2)
    have hdenom'_pos : 0 < 2 * (d' : ℝ) - 1 := by linarith
    have hdenom_pos : 0 < 2 * (d : ℝ) - 1 := by
      have : (d : ℝ) = (d' : ℝ) + 1 := by dsimp [d, d']; push_cast; ring
      linarith
    let exp_d : ℝ := (2 : ℝ) / (2 * (d : ℝ) - 1)
    let exp_d' : ℝ := (2 : ℝ) / (2 * (d' : ℝ) - 1)
    let ratio : ℝ := (2 * (d' : ℝ) - 1) / (2 * (d : ℝ) - 1)
    let c : ℝ := min 1 (c' ^ ratio)
    let M : ℕ := max N' 1
    let N₀ : ℕ := max 4 (M ^ 2 + 1)
    refine ⟨c, N₀, lt_min zero_lt_one (Real.rpow_pos_of_pos hc' ratio), fun E hn_ge ↦ ?_⟩
    classical
    set n : ℕ := E.card
    have hn4 : 4 ≤ n := le_trans (le_max_left 4 _) hn_ge
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hE_ne : E.Nonempty := Finset.card_pos.mp hn1
    let t₁ : ℕ := E.sup fun x ↦ (pinnedDotProducts x E).card
    obtain ⟨x_star, hx_star_mem, hx_star_eq⟩ :=
      Finset.exists_mem_eq_sup E hE_ne (fun x ↦ (pinnedDotProducts x E).card)
    have ht₁_le : ∀ x ∈ E, (pinnedDotProducts x E).card ≤ t₁ :=
      fun x hx ↦ Finset.le_sup (f := fun x ↦ (pinnedDotProducts x E).card) hx
    have hx_star_card : ((pinnedDotProducts x_star E).card : ℝ) = (t₁ : ℝ) := by
      exact_mod_cast hx_star_eq.symm
    refine ⟨x_star, hx_star_mem, ?_⟩
    rw [hx_star_card]
    by_cases ht₁_big : (n : ℝ) ^ exp_d ≤ (t₁ : ℝ)
    · have hc_le1 : c ≤ 1 := min_le_left 1 _
      have hpow_nn : 0 ≤ (n : ℝ) ^ exp_d := Real.rpow_nonneg hn_pos.le _
      nlinarith
    · push Not at ht₁_big
      have hE₀_ne : (E.erase 0).Nonempty := Finset.card_pos.mp (by
        have := Finset.pred_card_le_card_erase (s := E) (a := (0 : EuclideanSpace ℝ (Fin d)))
        omega)
      obtain ⟨x₀, hx₀_erase⟩ := hE₀_ne
      have hx₀_ne : x₀ ≠ 0 := (Finset.mem_erase.mp hx₀_erase).1
      have hx₀_mem : x₀ ∈ E := (Finset.mem_erase.mp hx₀_erase).2
      obtain ⟨α₀, _, hslice_mul⟩ := exists_hyperplane_slice_card_ge E hx₀_mem
      let E₁ : Finset (EuclideanSpace ℝ (Fin d)) := E.filter (· ∈ innerEqHyperplane x₀ α₀)
      have hn_le_mul : n ≤ t₁ * E₁.card :=
        hslice_mul.trans (Nat.mul_le_mul_right _ (ht₁_le x₀ hx₀_mem))
      have ht₁_pos_nat : 1 ≤ t₁ := by
        by_contra h0
        have ht0 : t₁ = 0 := by omega
        rw [ht0, zero_mul] at hn_le_mul
        omega
      have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := Nat.cast_pos.mpr ht₁_pos_nat
      have hdiv_le_E₁ : (n : ℝ) / (t₁ : ℝ) ≤ (E₁.card : ℝ) := by
        rw [div_le_iff₀ ht₁_pos]
        exact_mod_cast (by simpa [Nat.mul_comm] using hn_le_mul : n ≤ E₁.card * t₁)
      have hd_eq : (d : ℝ) = (d' : ℝ) + 1 := by dsimp [d, d']; push_cast; ring
      have hsub_exp : 1 - exp_d = ratio := by
        dsimp [exp_d, ratio]
        rw [one_sub_div (by linarith : 2 * (d : ℝ) - 1 ≠ 0), hd_eq]
        congr 1
        ring
      have hratio_ge_half : (1 : ℝ) / 2 ≤ ratio := by
        dsimp [ratio]
        rw [div_le_div_iff₀ (by norm_num) hdenom_pos, hd_eq]
        linarith
      have hM_lt_sqrt : (M : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hM_sq : (M : ℝ) ^ 2 < (n : ℝ) := by
          have : M ^ 2 + 1 ≤ n := le_trans (le_max_right 4 _) hn_ge
          exact_mod_cast (by omega : M ^ 2 < n)
        have hsqrt_sq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num
        nlinarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 2), Nat.cast_nonneg (α := ℝ) M]
      have hE₁_gt_M : (M : ℝ) < (E₁.card : ℝ) := by
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ratio :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hratio_ge_half
        have h2 : (n : ℝ) ^ ratio = (n : ℝ) / (n : ℝ) ^ exp_d := by
          rw [← hsub_exp, Real.rpow_sub hn_pos, Real.rpow_one]
        have h3 : (n : ℝ) / (n : ℝ) ^ exp_d < (n : ℝ) / (t₁ : ℝ) :=
          div_lt_div_of_pos_left hn_pos ht₁_pos ht₁_big
        linarith
      have hE₁_ge_N' : N' ≤ E₁.card := by
        have hM_lt_nat : M < E₁.card := by exact_mod_cast hE₁_gt_M
        exact le_trans (le_max_left N' 1) (le_of_lt hM_lt_nat)
      let p₀ : EuclideanSpace ℝ (Fin d) := (α₀ / ‖x₀‖ ^ 2) • x₀
      have hp₀ : p₀ ∈ innerEqHyperplane x₀ α₀ := by
        rw [mem_innerEqHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
        exact div_mul_cancel₀ α₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀_ne))
      let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') := fun p ↦
        if hp : p ∈ innerEqHyperplane x₀ α₀ then
          hyperplaneIsometry hx₀_ne α₀ ⟨p - p₀, by
            simpa [vsub_eq_sub] using vsub_mem_direction hp hp₀⟩
        else 0
      have hψ_inj : Set.InjOn ψ (E₁ : Set (EuclideanSpace ℝ (Fin d))) := by
        intro p hp q hq hpq
        have hp_mem : p ∈ innerEqHyperplane x₀ α₀ := (Finset.mem_filter.mp hp).2
        have hq_mem : q ∈ innerEqHyperplane x₀ α₀ := (Finset.mem_filter.mp hq).2
        dsimp [ψ] at hpq
        rw [dite_eq_left hp_mem, dite_eq_left hq_mem] at hpq
        have hsub_eq := Subtype.ext_iff.mp ((hyperplaneIsometry hx₀_ne α₀).injective hpq)
        exact sub_left_inj.mp hsub_eq
      let E₁' : Finset (EuclideanSpace ℝ (Fin d')) := E₁.image ψ
      have hE₁'_card : E₁'.card = E₁.card := Finset.card_image_of_injOn hψ_inj
      obtain ⟨y', hy', hy'_good⟩ := hIH E₁' (hE₁'_card ▸ hE₁_ge_N')
      obtain ⟨p, hp_mem_E₁, rfl⟩ := Finset.mem_image.mp hy'
      have hp_in_E : p ∈ E := (Finset.mem_filter.mp hp_mem_E₁).1
      have hp_hyp : p ∈ innerEqHyperplane x₀ α₀ := (Finset.mem_filter.mp hp_mem_E₁).2
      have hcard_pin_eq : (pinnedDotProducts (ψ p) E₁').card = (pinnedDotProducts p E₁).card := by
        have himg_eq : pinnedDotProducts (ψ p) E₁' =
            (pinnedDotProducts p E₁).image (fun r ↦ r - ⟪p₀, p₀⟫_ℝ) := by
          ext β
          simp only [mem_pinnedDotProducts_iff, Finset.mem_image, E₁']
          constructor
          · rintro ⟨_, ⟨q, hq_mem_E₁, rfl⟩, rfl⟩
            have hq_hyp : q ∈ innerEqHyperplane x₀ α₀ := (Finset.mem_filter.mp hq_mem_E₁).2
            refine ⟨⟪p, q⟫_ℝ, ⟨q, hq_mem_E₁, rfl⟩, ?_⟩
            have hinner_eq := inner_eq_base_add_hyperplaneIsometry hx₀_ne α₀ p q hp_hyp hq_hyp
            dsimp [ψ]
            rw [dite_eq_left hp_hyp, dite_eq_left hq_hyp]
            linarith
          · rintro ⟨_, ⟨q, hq_mem_E₁, rfl⟩, rfl⟩
            have hq_hyp : q ∈ innerEqHyperplane x₀ α₀ := (Finset.mem_filter.mp hq_mem_E₁).2
            refine ⟨ψ q, ⟨q, hq_mem_E₁, rfl⟩, ?_⟩
            have hinner_eq := inner_eq_base_add_hyperplaneIsometry hx₀_ne α₀ p q hp_hyp hq_hyp
            dsimp [ψ]
            rw [dite_eq_left hp_hyp, dite_eq_left hq_hyp]
            linarith
        rw [himg_eq]
        exact Finset.card_image_of_injective _ (sub_left_injective)
      have hp_le_t₁ : ((pinnedDotProducts p E₁).card : ℝ) ≤ (t₁ : ℝ) := by
        have hsub : (pinnedDotProducts p E₁).card ≤ (pinnedDotProducts p E).card :=
          Finset.card_le_card (pinnedDotProducts_mono p (Finset.filter_subset _ _))
        exact_mod_cast hsub.trans (ht₁_le p hp_in_E)
      have hstep1 : c' * ((n : ℝ) / (t₁ : ℝ)) ^ exp_d' ≤ (t₁ : ℝ) := by
        have hpow_mono : ((n : ℝ) / (t₁ : ℝ)) ^ exp_d' ≤ (E₁.card : ℝ) ^ exp_d' :=
          Real.rpow_le_rpow (by positivity) hdiv_le_E₁ (by dsimp [exp_d']; positivity)
        rw [hE₁'_card, hcard_pin_eq] at hy'_good
        nlinarith [hc']
      have hpow_raise : (c' * ((n : ℝ) / (t₁ : ℝ)) ^ exp_d') ^ (2 * (d' : ℝ) - 1) ≤
          (t₁ : ℝ) ^ (2 * (d' : ℝ) - 1) :=
        Real.rpow_le_rpow (by positivity) hstep1 hdenom'_pos.le
      rw [Real.mul_rpow hc'.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity)] at hpow_raise
      have hexp_cancel : exp_d' * (2 * (d' : ℝ) - 1) = 2 := by
        dsimp [exp_d']
        exact div_mul_cancel₀ 2 hdenom'_pos.ne'
      rw [hexp_cancel, Real.rpow_two, div_pow] at hpow_raise
      have hmul_tsq : c' ^ (2 * (d' : ℝ) - 1) * (n : ℝ) ^ 2 ≤
          (t₁ : ℝ) ^ (2 * (d : ℝ) - 1) := by
        have ht_sq_pos : (0 : ℝ) < (t₁ : ℝ) ^ 2 := sq_pos_of_pos ht₁_pos
        have h1 : c' ^ (2 * (d' : ℝ) - 1) * (n : ℝ) ^ 2 ≤
            (t₁ : ℝ) ^ (2 * (d' : ℝ) - 1) * (t₁ : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hpow_raise ht_sq_pos.le
          rwa [mul_assoc, div_mul_cancel₀ _ ht_sq_pos.ne'] at this
        have h2 : (t₁ : ℝ) ^ (2 * (d' : ℝ) - 1) * (t₁ : ℝ) ^ 2 =
            (t₁ : ℝ) ^ (2 * (d : ℝ) - 1) := by
          rw [← Real.rpow_two (t₁ : ℝ), ← Real.rpow_add ht₁_pos, hd_eq]
          congr 1
          ring
        exact h1.trans_eq h2
      have hfinal := Real.rpow_le_rpow (by positivity) hmul_tsq
        (one_div_nonneg.mpr hdenom_pos.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hc'.le _) (sq_nonneg _),
        ← Real.rpow_mul hc'.le, ← Real.rpow_two (n : ℝ), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul ht₁_pos.le, mul_one_div_cancel hdenom_pos.ne', Real.rpow_one] at hfinal
      have hrat_eq : (2 * (d' : ℝ) - 1) * (1 / (2 * (d : ℝ) - 1)) = ratio := by
        dsimp [ratio]; ring
      have hexp_eq : (2 : ℝ) * (1 / (2 * (d : ℝ) - 1)) = exp_d := by
        dsimp [exp_d]; ring
      rw [hrat_eq, hexp_eq] at hfinal
      have hc_le_right : c ≤ c' ^ ratio := min_le_right 1 _
      nlinarith [Real.rpow_nonneg hn_pos.le exp_d]

/-- **Theorem 1.2 (`\label{highDim1}`, `dpTree3arxiv.tex` lines 87–90 and 181–208)**:
for every ambient dimension `d ≥ 2`, there exist constants `c > 0` and `N₀ : ℕ` such that for
every finite point set `E ⊆ EuclideanSpace ℝ (Fin d)` with `N₀ ≤ E.card`, there exists a pin
`x ∈ E` determining at least `c * |E|^(2 / (2d - 1))` distinct dot products with points of `E`. -/
theorem exists_good_pin_higherDim {d : ℕ} (hd : 2 ≤ d) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (E : Finset (EuclideanSpace ℝ (Fin d))), N₀ ≤ E.card →
        ∃ x ∈ E,
          c * (E.card : ℝ) ^ ((2 : ℝ) / (2 * (d : ℝ) - 1)) ≤
            ((pinnedDotProducts x E).card : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact exists_good_pin_higherDim_aux m

end HigherDimPinned
end Papers.arxiv_2409_09683
