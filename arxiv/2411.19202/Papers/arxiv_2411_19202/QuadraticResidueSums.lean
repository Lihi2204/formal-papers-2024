module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Zsuzsa Weiner, "Points
   below a parabola in affine planes of prime order", arXiv:2411.19202,
   https://arxiv.org/abs/2411.19202, DOI: https://doi.org/10.36045/j.bbms.241203. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2411_19202.CharacterSums

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sums of Quadratic Residues and Consecutive Residue Pairs

This module completes the formalization of Section 2 of Sam Adriaensen and Zsuzsa Weiner,
*"Points below a parabola in affine planes of prime order"* (arXiv:2411.19202v2), under standard
Lean axioms:

- Lebesgue's exact formulas (`lebesgue_sum_squares`, `Res:Lebesgue`) and Pólya–Vinogradov-derived
  bounds (`lebesgue_sum_squares_bound`, `Crl:Lebesgue`) for the sum of canonical representatives
  `nu p x` over nonzero quadratic residues `x ∈ nonZeroSquares p`.
- Jacobsthal's character sum and exact counts of consecutive pairs in `Q`, `Q ∪ {0}`, and `N`
  (`jacobsthal_consecutive_squares`, `Lm:Consecutive`).
- Lower bound `(p - 5) / 4` on the number of consecutive pairs in the image of any quadratic
  polynomial over `ZMod p` (`quadratic_image_consecutive_pairs`, `Lm:Consecutive`).
-/

@[expose] public section

namespace Papers.arxiv_2411_19202

open scoped BigOperators

section Lebesgue

private lemma sum_zmod_val (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, x.val = p * (p - 1) / 2 := by
  have h : ∑ x : ZMod p, x.val = ∑ i ∈ Finset.range p, i := by
    refine Finset.sum_bij (fun (x : ZMod p) _ ↦ x.val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x₁ _ x₂ _ h; exact ZMod.val_injective p h
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨(i : ZMod p), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩
    · intro _ _; rfl
  rw [h, Finset.sum_range_id]

private lemma sum_squares_plus_nonsquares {p : ℕ} [Fact p.Prime] :
    ∑ x ∈ nonZeroSquares p, x.val + ∑ x ∈ nonSquares p, x.val = p * (p - 1) / 2 := by
  have hunion := nonZeroSquares_union_nonSquares p
  have hdisj := disjoint_nonZeroSquares_nonSquares p
  have h1 : ∑ x ∈ nonZeroSquares p ∪ nonSquares p, x.val = ∑ x : ZMod p, x.val := by
    rw [hunion, ← Finset.add_sum_erase Finset.univ (fun x : ZMod p ↦ x.val) (Finset.mem_univ 0),
      ZMod.val_zero, zero_add]
  rw [← Finset.sum_union hdisj, h1, sum_zmod_val]

private lemma mul_two_val_lt {p : ℕ} [Fact p.Prime] (hp : 2 < p) {x : ZMod p}
    (hx : x.val ≤ (p - 1) / 2) : (2 * x).val = 2 * x.val := by
  rw [ZMod.val_mul]
  have h2 : (2 : ZMod p).val = 2 := by
    have : ((2 : ℕ) : ZMod p).val = 2 % p := ZMod.val_natCast (n := p) 2
    simpa [Nat.mod_eq_of_lt hp] using this
  rw [h2, Nat.mod_eq_of_lt (by omega)]

private lemma mul_two_val_gt {p : ℕ} [Fact p.Prime] (hp : 2 < p) {x : ZMod p}
    (hx : (p - 1) / 2 + 1 ≤ x.val) : (2 * x).val = 2 * x.val - p := by
  rw [ZMod.val_mul]
  have h2 : (2 : ZMod p).val = 2 := by
    have : ((2 : ℕ) : ZMod p).val = 2 % p := ZMod.val_natCast (n := p) 2
    simpa [Nat.mod_eq_of_lt hp] using this
  have hlt : x.val < p := ZMod.val_lt x
  rw [h2]
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hbound : p ≤ 2 * x.val ∧ 2 * x.val < 2 * p := by omega
  rw [Nat.mod_eq_sub_mod hbound.1, Nat.mod_eq_of_lt (by omega)]

/-- **Lebesgue's formulas for the sum of quadratic residues** (`Res:Lebesgue`, proved via
Aebi–Cairns 2017): For an odd prime `p > 2` and `n = |N ∩ [1, (p - 1) / 2]|`, gives the exact
sum `∑ x ∈ nonZeroSquares p, nu p x` in the three residue classes `p % 4 = 1`, `p % 8 = 7`, and
`p % 8 = 3`. -/
theorem lebesgue_sum_squares {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    let n := ((nonSquares p).filter fun x ↦ 1 ≤ x.val ∧ x.val ≤ (p - 1) / 2).card
    (p % 4 = 1 → ∑ x ∈ nonZeroSquares p, nu p x = p * (p - 1) / 4) ∧
    (p % 8 = 7 → ∑ x ∈ nonZeroSquares p, nu p x = p * n) ∧
    (p % 8 = 3 → 3 * ∑ x ∈ nonZeroSquares p, nu p x = p * n + p * (p - 1) / 2) ∧
    (p % 8 = 3 → ((∑ x ∈ nonZeroSquares p, nu p x : ℕ) : ℝ) =
      (p : ℝ) * ((n : ℝ) / 3 + (p - 1 : ℝ) / 6)) := by
  intro n
  simp only [nu_def]
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  set M : ℕ := (p - 1) / 2
  set Q₁ := (nonZeroSquares p).filter fun x ↦ 1 ≤ x.val ∧ x.val ≤ M
  set Q₂ := (nonZeroSquares p).filter fun x ↦ ¬ (1 ≤ x.val ∧ x.val ≤ M)
  set N₁ := (nonSquares p).filter fun x ↦ 1 ≤ x.val ∧ x.val ≤ M
  have hQ_split : ∑ x ∈ nonZeroSquares p, x.val = ∑ x ∈ Q₁, x.val + ∑ x ∈ Q₂, x.val :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Case 1: p % 4 = 1
  have hcase1 : p % 4 = 1 → ∑ x ∈ nonZeroSquares p, x.val = p * (p - 1) / 4 := by
    intro hp4
    have hneg1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hneg_bij : ∑ x ∈ nonZeroSquares p, (-x).val = ∑ x ∈ nonZeroSquares p, x.val := by
      refine Finset.sum_bij (fun x _ ↦ -x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_nonZeroSquares] at hx ⊢
        refine ⟨neg_ne_zero.mpr hx.1, ?_⟩
        rw [neg_eq_neg_one_mul]
        exact hneg1.mul hx.2
      · intro x₁ _ x₂ _ h; exact neg_injective h
      · intro y hy
        rw [mem_nonZeroSquares] at hy
        refine ⟨-y, (mem_nonZeroSquares p).mpr ⟨neg_ne_zero.mpr hy.1, ?_⟩, neg_neg y⟩
        rw [neg_eq_neg_one_mul]; exact hneg1.mul hy.2
      · intro _ _; rfl
    have hsum2 : 2 * ∑ x ∈ nonZeroSquares p, x.val = (nonZeroSquares p).card * p := by
      calc 2 * ∑ x ∈ nonZeroSquares p, x.val
          = ∑ x ∈ nonZeroSquares p, x.val + ∑ x ∈ nonZeroSquares p, (-x).val := by
              rw [hneg_bij]; ring
        _ = ∑ x ∈ nonZeroSquares p, (x.val + (-x).val) := (Finset.sum_add_distrib).symm
        _ = ∑ x ∈ nonZeroSquares p, p := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hx0 := ((mem_nonZeroSquares p).mp hx).1
              have hpos := ZMod.val_pos.mpr hx0
              have hlt := ZMod.val_lt x
              rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
              omega
        _ = (nonZeroSquares p).card * p := by simp
    rw [card_nonZeroSquares p hp] at hsum2
    have hp4' : (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega
    have hp4'' : p * (p - 1) / 4 = ((p - 1) / 4) * p := by
      have hsub4 : p - 1 = 4 * ((p - 1) / 4) := by omega
      have hmul : p * (p - 1) = (((p - 1) / 4) * p) * 4 := by
        calc p * (p - 1) = p * (4 * ((p - 1) / 4)) := congrArg (p * ·) hsub4
          _ = (((p - 1) / 4) * p) * 4 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by norm_num)]
    rw [hp4', mul_assoc] at hsum2
    rw [hp4'']
    omega
  -- When p % 4 = 3, x ↦ -x gives a bijection from N₁ to Q₂, so Q₂.card = n
  have hQ₂_card : p % 4 = 3 → Q₂.card = n := by
    intro hp4
    have hnot_neg1 : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hneg_sq_iff : ∀ x : ZMod p, x ≠ 0 → (IsSquare (-x) ↔ ¬ IsSquare x) := by
      intro x hx
      have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have h1 : quadraticChar (ZMod p) (-1 * x) = -quadraticChar (ZMod p) x := by
        rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hnot_neg1, neg_one_mul]
      rw [neg_eq_neg_one_mul, ← quadraticChar_one_iff_isSquare (mul_ne_zero hneg1_ne hx),
        ← quadraticChar_neg_one_iff_not_isSquare, h1]
      omega
    symm
    refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
    · intro x hx
      simp only [Q₂, Finset.mem_filter, mem_nonSquares, mem_nonZeroSquares] at hx ⊢
      have hx0 : x ≠ 0 := by rintro rfl; exact hx.1 IsSquare.zero
      have hpos := ZMod.val_pos.mpr hx0
      have hlt := ZMod.val_lt x
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨neg_ne_zero.mpr hx0, (hneg_sq_iff x hx0).mpr hx.1⟩, by omega⟩
    · intro x₁ _ x₂ _ h; exact neg_injective h
    · intro y hy
      simp only [Q₂, Finset.mem_filter, mem_nonSquares, mem_nonZeroSquares] at hy ⊢
      have hy0 : y ≠ 0 := hy.1.1
      have hpos := ZMod.val_pos.mpr hy0
      have hlt := ZMod.val_lt y
      refine ⟨-y, ⟨mt (hneg_sq_iff y hy0).mp (not_not.mpr hy.1.2), ?_⟩, neg_neg y⟩
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]; omega
  -- Compute ∑ x ∈ Q, (2 * x).val = 2 * ∑ x ∈ Q, x.val - p * Q₂.card
  have hmul2_sum : ∑ x ∈ nonZeroSquares p, (2 * x).val + p * Q₂.card =
      2 * ∑ x ∈ nonZeroSquares p, x.val := by
    have hsplit2 : ∑ x ∈ nonZeroSquares p, (2 * x).val =
        ∑ x ∈ Q₁, (2 * x).val + ∑ x ∈ Q₂, (2 * x).val :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hQ₁_sum : ∑ x ∈ Q₁, (2 * x).val = 2 * ∑ x ∈ Q₁, x.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_mem := (Finset.mem_filter.mp hx).2
      exact mul_two_val_lt hp hx_mem.2
    have hQ₂_sum : ∑ x ∈ Q₂, (2 * x).val + p * Q₂.card = 2 * ∑ x ∈ Q₂, x.val := by
      have hterm : ∀ x ∈ Q₂, (2 * x).val + p = 2 * x.val := by
        intro x hx
        have hx_mem := Finset.mem_filter.mp hx
        have hx0 : x ≠ 0 := ((mem_nonZeroSquares p).mp hx_mem.1).1
        have hx_pos : 1 ≤ x.val := ZMod.val_pos.mpr hx0
        have hx_gt : M + 1 ≤ x.val := by omega
        have hgt := mul_two_val_gt hp hx_gt
        have hlt := ZMod.val_lt x
        omega
      calc ∑ x ∈ Q₂, (2 * x).val + p * Q₂.card
          = ∑ x ∈ Q₂, ((2 * x).val + p) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ x ∈ Q₂, (2 * x.val) := Finset.sum_congr rfl hterm
        _ = 2 * ∑ x ∈ Q₂, x.val := (Finset.mul_sum _ _ _).symm
    omega
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at hcast
    exact Nat.not_dvd_of_pos_of_lt two_pos hp hcast
  -- Case 2: p % 8 = 7 (2 is a square, so x ↦ 2 * x permutes Q)
  have hcase2 : p % 8 = 7 → ∑ x ∈ nonZeroSquares p, x.val = p * n := by
    intro hp8
    have h2_sq : IsSquare (2 : ZMod p) :=
      (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hp8)
    have hbij : ∑ x ∈ nonZeroSquares p, (2 * x).val = ∑ x ∈ nonZeroSquares p, x.val := by
      refine Finset.sum_bij (fun x _ ↦ 2 * x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_nonZeroSquares] at hx ⊢
        exact ⟨mul_ne_zero h2_ne_zero hx.1, h2_sq.mul hx.2⟩
      · intro x₁ _ x₂ _ h; exact mul_left_cancel₀ h2_ne_zero h
      · intro y hy
        rw [mem_nonZeroSquares] at hy
        refine ⟨(2 : ZMod p)⁻¹ * y, (mem_nonZeroSquares p).mpr
          ⟨mul_ne_zero (inv_ne_zero h2_ne_zero) hy.1, ?_⟩, ?_⟩
        · have hinv_sq : IsSquare ((2 : ZMod p)⁻¹) := by
            rcases h2_sq with ⟨r, hr⟩
            refine ⟨r⁻¹, ?_⟩
            rw [← mul_inv, ← hr]
          exact hinv_sq.mul hy.2
        · rw [← mul_assoc, mul_inv_cancel₀ h2_ne_zero, one_mul]
      · intro _ _; rfl
    have hQ₂ : Q₂.card = n := hQ₂_card (by omega)
    rw [hQ₂] at hmul2_sum
    omega
  -- Case 3: p % 8 = 3 (2 is a non-square, so x ↦ 2 * x maps Q bijectively to N)
  have hcase3_nat : p % 8 = 3 → 3 * ∑ x ∈ nonZeroSquares p, x.val = p * n + p * (p - 1) / 2 := by
    intro hp8
    have h2_nsq : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega
    have h2inv_nsq : ¬ IsSquare ((2 : ZMod p)⁻¹) := by
      rintro ⟨r, hr⟩
      apply h2_nsq
      refine ⟨r⁻¹, ?_⟩
      have hinv := congr_arg Inv.inv hr
      rw [inv_inv, mul_inv] at hinv
      exact hinv
    have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hbij : ∑ x ∈ nonZeroSquares p, (2 * x).val = ∑ y ∈ nonSquares p, y.val := by
      refine Finset.sum_bij (fun x _ ↦ 2 * x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_nonZeroSquares] at hx
        rw [mem_nonSquares, ← quadraticChar_neg_one_iff_not_isSquare, map_mul,
          quadraticChar_neg_one_iff_not_isSquare.mpr h2_nsq,
          (quadraticChar_one_iff_isSquare hx.1).mpr hx.2]
        norm_num
      · intro x₁ _ x₂ _ h; exact mul_left_cancel₀ h2_ne_zero h
      · intro y hy
        rw [mem_nonSquares] at hy
        have hy0 : y ≠ 0 := by rintro rfl; exact hy IsSquare.zero
        refine ⟨(2 : ZMod p)⁻¹ * y, (mem_nonZeroSquares p).mpr
          ⟨mul_ne_zero (inv_ne_zero h2_ne_zero) hy0, ?_⟩, ?_⟩
        · rw [← quadraticChar_one_iff_isSquare (mul_ne_zero (inv_ne_zero h2_ne_zero) hy0), map_mul,
            quadraticChar_neg_one_iff_not_isSquare.mpr h2inv_nsq,
            quadraticChar_neg_one_iff_not_isSquare.mpr hy]
          norm_num
        · rw [← mul_assoc, mul_inv_cancel₀ h2_ne_zero, one_mul]
      · intro _ _; rfl
    have hQ₂ : Q₂.card = n := hQ₂_card (by omega)
    have hsum_all := sum_squares_plus_nonsquares (p := p)
    rw [hQ₂, hbij] at hmul2_sum
    omega
  refine ⟨hcase1, hcase2, hcase3_nat, ?_⟩
  intro hp8
  have hnat := hcase3_nat hp8
  have hcast : (3 : ℝ) * ((∑ x ∈ nonZeroSquares p, x.val : ℕ) : ℝ) =
      (p : ℝ) * (n : ℝ) + ((p * (p - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hdiv2 : ((p * (p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) * (p - 1 : ℝ) / 2 := by
    have hdvd : 2 ∣ p * (p - 1) := dvd_mul_of_dvd_right (by omega) p
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  rw [hdiv2] at hcast
  linarith

/-- **Bounds on the sum of quadratic residues** (`Crl:Lebesgue`): Deduced from
`polya_vinogradov_bound` on `[1, (p - 1) / 2]` and `lebesgue_sum_squares`. -/
theorem lebesgue_sum_squares_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    let n := ((nonSquares p).filter fun x ↦ 1 ≤ x.val ∧ x.val ≤ (p - 1) / 2).card
    |(n : ℝ) - (p - 1 : ℝ) / 4| ≤ (1 / 2) * Real.sqrt p * Real.log p ∧
    (p % 4 = 1 → |((∑ x ∈ nonZeroSquares p, nu p x : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4| ≤ 0) ∧
    (p % 8 = 7 → |((∑ x ∈ nonZeroSquares p, nu p x : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4| ≤
      (1 / 2) * (p : ℝ) * Real.sqrt p * Real.log p) ∧
    (p % 8 = 3 → |((∑ x ∈ nonZeroSquares p, nu p x : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4| ≤
      (1 / 6) * (p : ℝ) * Real.sqrt p * Real.log p) := by
  intro n
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  set M : ℕ := (p - 1) / 2
  have hM_cast : (M : ℝ) = (p - 1 : ℝ) / 2 := by
    have hdvd : 2 ∣ p - 1 := by omega
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_sub (by omega)]
    norm_num
  have hsum_Icc : ∑ k ∈ Finset.Icc (1 : ℤ) M, quadCharInt p k =
      (M : ℝ) - 2 * (n : ℝ) := by
    have hbij : ∑ k ∈ Finset.Icc (1 : ℤ) M, quadCharInt p k =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ 1 ≤ x.val ∧ x.val ≤ M), quadChar p x := by
      refine Finset.sum_bij (fun (k : ℤ) _ ↦ (k : ZMod p)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hk0 : 0 ≤ k := by omega
        have hkeq : (k : ZMod p) = (k.toNat : ZMod p) := by
          cases k with
          | ofNat m => simp
          | negSucc m => omega
        have hk_val : (k : ZMod p).val = k.toNat := by
          rw [hkeq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        have hk₁0 : 0 ≤ k₁ := by omega
        have hk₂0 : 0 ≤ k₂ := by omega
        have hk₁eq : (k₁ : ZMod p) = (k₁.toNat : ZMod p) := by
          cases k₁ with
          | ofNat m => simp
          | negSucc m => omega
        have hk₂eq : (k₂ : ZMod p) = (k₂.toNat : ZMod p) := by
          cases k₂ with
          | ofNat m => simp
          | negSucc m => omega
        have hv1 : (k₁ : ZMod p).val = k₁.toNat := by
          rw [hk₁eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hv2 : (k₂ : ZMod p).val = k₂.toNat := by
          rw [hk₂eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hnat : k₁.toNat = k₂.toNat := hv1.symm.trans ((congr_arg ZMod.val h).trans hv2)
        omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hx ⊢
        refine ⟨(x.val : ℤ), ⟨by omega, by omega⟩, ?_⟩
        simp
      · intro _ _; rfl
    rw [hbij]
    set U := Finset.univ.filter (fun x : ZMod p ↦ 1 ≤ x.val ∧ x.val ≤ M)
    have hU_card : U.card = M := by
      have : U = (Finset.Icc 1 M).image (fun m : ℕ ↦ (m : ZMod p)) := by
        ext x
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Icc]
        refine ⟨fun hx ↦ ⟨x.val, hx, ZMod.natCast_zmod_val x⟩, ?_⟩
        rintro ⟨m, hm, rfl⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact hm
      rw [this, Finset.card_image_of_injOn]
      · simp
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
        have hv := congr_arg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
    have hN₁_eq : (nonSquares p).filter (fun x ↦ 1 ≤ x.val ∧ x.val ≤ M) =
        U.filter (fun x ↦ ¬ IsSquare x) := by
      ext x; simp [U, mem_nonSquares, and_comm]
    have hterm : ∀ x ∈ U, quadChar p x = 1 - 2 * if ¬ IsSquare x then (1 : ℝ) else 0 := by
      intro x hx
      have hx_pos : 1 ≤ x.val := (Finset.mem_filter.mp hx).2.1
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx_pos
      by_cases hsq : IsSquare x
      · simp [(quadChar_eq_one_iff p hx0).mpr hsq, hsq]
      · simp [(quadChar_eq_neg_one_iff p).mpr hsq, hsq]
        norm_num
    have hbool : ∑ x ∈ U, (if ¬ IsSquare x then (1 : ℝ) else 0) = (n : ℝ) := by
      have h1 : (∑ x ∈ U, if ¬ IsSquare x then (1 : ℝ) else 0) =
          ((U.filter (fun x ↦ ¬ IsSquare x)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp
      rw [h1, ← hN₁_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hbool,
      Finset.sum_const, hU_card, nsmul_eq_mul, mul_one]
  have hpv := polya_vinogradov_bound hp 1 M
  rw [hsum_Icc, hM_cast] at hpv
  have hn_bound : |(n : ℝ) - (p - 1 : ℝ) / 4| ≤ (1 / 2) * Real.sqrt p * Real.log p := by
    have habs : |(p - 1 : ℝ) / 2 - 2 * (n : ℝ)| = 2 * |(n : ℝ) - (p - 1 : ℝ) / 4| := by
      have : (p - 1 : ℝ) / 2 - 2 * (n : ℝ) = (-2) * ((n : ℝ) - (p - 1 : ℝ) / 4) := by ring
      rw [this, abs_mul]
      norm_num
    linarith
  obtain ⟨hc1, hc2, _, hc3⟩ := lebesgue_sum_squares hp
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨hn_bound, ?_, ?_, ?_⟩
  · intro hp4
    have h1 := hc1 hp4
    have h0 : ((∑ x ∈ nonZeroSquares p, nu p x : ℕ) : ℝ) = ((p * (p - 1) / 4 : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) h1
    have hdvd : 4 ∣ p * (p - 1) := dvd_mul_of_dvd_right (by omega) p
    rw [h0, Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  · intro hp8
    have h2 := hc2 hp8
    have hcast : ((∑ x ∈ nonZeroSquares p, nu p x : ℕ) : ℝ) = (p : ℝ) * (n : ℝ) := by
      exact_mod_cast h2
    rw [hcast]
    have hdiff : (p : ℝ) * (n : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4 =
        (p : ℝ) * ((n : ℝ) - (p - 1 : ℝ) / 4) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hp_nonneg]
    calc (p : ℝ) * |(n : ℝ) - (p - 1 : ℝ) / 4|
        ≤ (p : ℝ) * ((1 / 2) * Real.sqrt p * Real.log p) :=
          mul_le_mul_of_nonneg_left hn_bound hp_nonneg
      _ = (1 / 2) * (p : ℝ) * Real.sqrt p * Real.log p := by ring
  · intro hp8
    have h3 := hc3 hp8
    rw [h3]
    have hdiff : (p : ℝ) * ((n : ℝ) / 3 + (p - 1 : ℝ) / 6) - (p : ℝ) * (p - 1 : ℝ) / 4 =
        ((p : ℝ) / 3) * ((n : ℝ) - (p - 1 : ℝ) / 4) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    calc ((p : ℝ) / 3) * |(n : ℝ) - (p - 1 : ℝ) / 4|
        ≤ ((p : ℝ) / 3) * ((1 / 2) * Real.sqrt p * Real.log p) :=
          mul_le_mul_of_nonneg_left hn_bound (by positivity)
      _ = (1 / 6) * (p : ℝ) * Real.sqrt p * Real.log p := by ring

end Lebesgue

section Jacobsthal

/-- Two elements `x, y ∈ ZMod p` are *consecutive* if `y = x + 1` and `y ≠ 0`. -/
def AreConsecutive {p : ℕ} [Fact p.Prime] (x y : ZMod p) : Prop :=
  y = x + 1 ∧ y ≠ 0

/-- Decidability of `AreConsecutive` over `ZMod p`. -/
instance instDecidableAreConsecutive {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    Decidable (AreConsecutive x y) :=
  inferInstanceAs (Decidable (y = x + 1 ∧ y ≠ 0))

private def consecutiveStarts {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) : Finset (ZMod p) :=
  S.filter fun x ↦ x + 1 ∈ S ∧ x + 1 ≠ 0

private lemma card_consecutivePairs_eq {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    ((S ×ˢ S).filter fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2).card =
      (consecutiveStarts S).card := by
  refine Finset.card_bij (fun (ab : ZMod p × ZMod p) _ ↦ ab.1) ?_ ?_ ?_
  · intro ab hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    simp only [consecutiveStarts, Finset.mem_filter]
    exact ⟨hab.1.1, hab.2.1 ▸ hab.1.2, hab.2.1 ▸ hab.2.2⟩
  · intro ab₁ hab₁ ab₂ hab₂ h
    rw [Finset.mem_filter, Finset.mem_product] at hab₁ hab₂
    ext
    · exact h
    · rw [hab₁.2.1, hab₂.2.1, h]
  · intro x hx
    simp only [consecutiveStarts, Finset.mem_filter] at hx
    exact ⟨(x, x + 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx.1, hx.2.1⟩, rfl, hx.2.2⟩, rfl⟩

private lemma jacobsthal_character_sum {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∑ x : ZMod p, quadChar p x * quadChar p (x + 1) = -1 := by
  have h0 : quadChar p 0 * quadChar p (0 + 1) = 0 := by simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), h0, zero_add]
  have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      quadChar p x * quadChar p (x + 1) = quadChar p (1 + x⁻¹) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hfactor : x + 1 = x * (1 + x⁻¹) := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hx0, add_comm]
    rw [hfactor, quadChar_mul, ← mul_assoc, ← sq, quadChar_sq_eq_one p hx0, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ x ∈ Finset.univ.erase (0 : ZMod p), quadChar p (1 + x⁻¹) =
      ∑ y ∈ Finset.univ.erase (1 : ZMod p), quadChar p y := by
    refine Finset.sum_bij (fun x _ ↦ 1 + x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro h1
      have : x⁻¹ = 0 := by linear_combination h1
      exact hx.1 (inv_eq_zero.mp this)
    · intro x₁ _ x₂ _ h
      have hinv : x₁⁻¹ = x₂⁻¹ := add_left_cancel h
      exact inv_injective hinv
    · intro y hy
      rw [Finset.mem_erase] at hy
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy.1
      refine ⟨(y - 1)⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero hy1, Finset.mem_univ _⟩, ?_⟩
      rw [inv_inv, add_sub_cancel]
    · intro _ _; rfl
  rw [hbij]
  have hsum_all := sum_quadChar p hp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ZMod p)), quadChar_one] at hsum_all
  linarith

/-- **Jacobsthal's consecutive quadratic residue and nonresidue counts** (`Lm:Consecutive`):
For an odd prime `p > 2`, `∑ x : ZMod p, quadChar p x * quadChar p (x + 1) = -1`, and the numbers
of consecutive pairs in `Q`, `Q ∪ {0}`, and `N` are `(p - 3) / 4`, `(p + 1) / 4`, and
`(p - 1) / 4` respectively. -/
theorem jacobsthal_consecutive_squares {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (∑ x : ZMod p, quadChar p x * quadChar p (x + 1) = -1) ∧
    (((nonZeroSquares p ×ˢ nonZeroSquares p).filter
        fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2).card = (p - 3) / 4) ∧
    ((((insert 0 (nonZeroSquares p)) ×ˢ (insert 0 (nonZeroSquares p))).filter
        fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2).card = (p + 1) / 4) ∧
    (((nonSquares p ×ˢ nonSquares p).filter
        fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2).card = (p - 1) / 4) := by
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hjac := jacobsthal_character_sum hp
  set U : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).erase (-1 : ZMod p)
  have hneg1_ne_zero : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hU_card : U.card = p - 2 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hneg1_ne_zero, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hsum_U_x : ∑ x ∈ U, quadChar p x = -quadChar p (-1) := by
    have h1 := sum_quadChar p hp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), quadChar_zero,
      zero_add, ← Finset.add_sum_erase (Finset.univ.erase 0) _
        (Finset.mem_erase.mpr ⟨hneg1_ne_zero, Finset.mem_univ _⟩)] at h1
    dsimp [U]; linarith
  have hsum_U_x1 : ∑ x ∈ U, quadChar p (x + 1) = -1 := by
    have hbij : ∑ x ∈ U, quadChar p (x + 1) = ∑ y ∈ U.image (· + 1), quadChar p y :=
      (Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)).symm
    have himg : U.image (· + 1) = (Finset.univ.erase (1 : ZMod p)).erase (0 : ZMod p) := by
      ext y
      simp only [U, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx1, hx0⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro h0; exact hx1 (by linear_combination h0)
        · intro h1; exact hx0 (by linear_combination h1)
      · rintro ⟨hy0, hy1⟩
        refine ⟨y - 1, ⟨?_, ?_⟩, sub_add_cancel y 1⟩
        · intro h; exact hy0 (by linear_combination h)
        · intro h; exact hy1 (by linear_combination h)
    rw [hbij, himg]
    have h1 := sum_quadChar p hp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ZMod p)), quadChar_one,
      ← Finset.add_sum_erase (Finset.univ.erase 1) _
        (Finset.mem_erase.mpr ⟨zero_ne_one, Finset.mem_univ _⟩), quadChar_zero, zero_add] at h1
    linarith
  have hsum_U_prod : ∑ x ∈ U, quadChar p x * quadChar p (x + 1) = -1 := by
    have h1 := hjac
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), quadChar_zero,
      zero_mul, zero_add, ← Finset.add_sum_erase (Finset.univ.erase 0) _
        (Finset.mem_erase.mpr ⟨hneg1_ne_zero, Finset.mem_univ _⟩)] at h1
    have hneg1_term : quadChar p (-1) * quadChar p (-1 + 1) = 0 := by simp
    rw [hneg1_term, zero_add] at h1
    exact h1
  have hadd1_ne : ∀ x : ZMod p, x + 1 ≠ 0 ↔ x ≠ -1 := fun x ↦ by
    rw [ne_eq, ne_eq, add_eq_zero_iff_eq_neg]
  -- Count consecutiveStarts (nonZeroSquares p)
  have hQ_cons : (consecutiveStarts (nonZeroSquares p)).card = (p - 3) / 4 := by
    have hfilter : consecutiveStarts (nonZeroSquares p) =
        U.filter fun x ↦ x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p := by
      ext x
      simp only [consecutiveStarts, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, mem_nonZeroSquares, hadd1_ne]
      tauto
    have hsum4 : 4 * ((consecutiveStarts (nonZeroSquares p)).card : ℝ) =
        (p : ℝ) - 4 - quadChar p (-1) := by
      rw [hfilter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      have hterm : ∀ x ∈ U,
          (4 : ℝ) * (if x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p then (1 : ℝ) else 0) =
          1 + quadChar p x + quadChar p (x + 1) + quadChar p x * quadChar p (x + 1) := by
        intro x hx
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hx
        have hx0 : x ≠ 0 := hx.2
        have hx10 : x + 1 ≠ 0 := (hadd1_ne x).mpr hx.1
        by_cases hsq1 : IsSquare x <;> by_cases hsq2 : IsSquare (x + 1)
        · have hm1 : x ∈ nonZeroSquares p := (mem_nonZeroSquares p).mpr ⟨hx0, hsq1⟩
          have hm2 : x + 1 ∈ nonZeroSquares p := (mem_nonZeroSquares p).mpr ⟨hx10, hsq2⟩
          have hite :
              (if x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm1, hm2⟩ h
          rw [hite, (quadChar_eq_one_iff p hx0).mpr hsq1,
            (quadChar_eq_one_iff p hx10).mpr hsq2]
          norm_num
        · have hm : ¬ (x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p) :=
            fun h ↦ hsq2 ((mem_nonZeroSquares p).mp h.2).2
          have hite :
              (if x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hm
          rw [hite, (quadChar_eq_one_iff p hx0).mpr hsq1,
            (quadChar_eq_neg_one_iff p).mpr hsq2]
          norm_num
        · have hm : ¬ (x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p) :=
            fun h ↦ hsq1 ((mem_nonZeroSquares p).mp h.1).2
          have hite :
              (if x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hm
          rw [hite, (quadChar_eq_neg_one_iff p).mpr hsq1,
            (quadChar_eq_one_iff p hx10).mpr hsq2]
          norm_num
        · have hm : ¬ (x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p) :=
            fun h ↦ hsq1 ((mem_nonZeroSquares p).mp h.1).2
          have hite :
              (if x ∈ nonZeroSquares p ∧ x + 1 ∈ nonZeroSquares p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hm
          rw [hite, (quadChar_eq_neg_one_iff p).mpr hsq1,
            (quadChar_eq_neg_one_iff p).mpr hsq2]
          norm_num
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, hU_card, nsmul_eq_mul, mul_one,
        hsum_U_x, hsum_U_x1, hsum_U_prod, Nat.cast_sub (by omega)]
      push_cast; ring
    by_cases hp4 : p % 4 = 1
    · have hneg1_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have hc : quadChar p (-1) = 1 := (quadChar_eq_one_iff p hneg1_ne_zero).mpr hneg1_sq
      rw [hc] at hsum4
      have hnat : 4 * (consecutiveStarts (nonZeroSquares p)).card = p - 5 := by
        apply Nat.cast_injective (R := ℝ)
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast; linarith
      omega
    · have hp4_3 : p % 4 = 3 := by omega
      have hneg1_nsq : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]; omega
      have hc : quadChar p (-1) = -1 := (quadChar_eq_neg_one_iff p).mpr hneg1_nsq
      rw [hc] at hsum4
      have hnat : 4 * (consecutiveStarts (nonZeroSquares p)).card = p - 3 := by
        apply Nat.cast_injective (R := ℝ)
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast; linarith
      omega
  -- Count consecutiveStarts (insert 0 (nonZeroSquares p))
  have hQ0_cons : (consecutiveStarts (insert 0 (nonZeroSquares p))).card = (p + 1) / 4 := by
    have heq : consecutiveStarts (insert 0 (nonZeroSquares p)) =
        insert 0 (consecutiveStarts (nonZeroSquares p)) := by
      ext x
      simp only [consecutiveStarts, Finset.mem_filter, Finset.mem_insert, mem_nonZeroSquares]
      by_cases hx : x = 0
      · subst hx; simp [IsSquare.one]
      · simp only [hx, false_or]
        refine ⟨fun ⟨hxQ, h1, h10⟩ ↦ ⟨hxQ, ?_, h10⟩, fun ⟨hxQ, h1, h10⟩ ↦ ⟨hxQ, Or.inr h1, h10⟩⟩
        rcases h1 with h0 | h1Q
        · exact absurd h0 h10
        · exact h1Q
    rw [heq, Finset.card_insert_of_notMem (by simp [consecutiveStarts]), hQ_cons]
    omega
  -- Count consecutiveStarts (nonSquares p)
  have hN_cons : (consecutiveStarts (nonSquares p)).card = (p - 1) / 4 := by
    have hfilter : consecutiveStarts (nonSquares p) =
        U.filter fun x ↦ x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p := by
      ext x
      simp only [consecutiveStarts, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, mem_nonSquares, hadd1_ne]
      refine ⟨fun ⟨hxN, hx1N, hx1⟩ ↦ ⟨⟨hx1, ?_⟩, hxN, hx1N⟩,
        fun ⟨⟨hx1, _⟩, hxN, hx1N⟩ ↦ ⟨hxN, hx1N, hx1⟩⟩
      rintro rfl; exact hxN IsSquare.zero
    have hsum4 : 4 * ((consecutiveStarts (nonSquares p)).card : ℝ) =
        (p : ℝ) - 2 + quadChar p (-1) := by
      rw [hfilter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      have hterm : ∀ x ∈ U,
          (4 : ℝ) * (if x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p then (1 : ℝ) else 0) =
          1 - quadChar p x - quadChar p (x + 1) + quadChar p x * quadChar p (x + 1) := by
        intro x hx
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hx
        have hx0 : x ≠ 0 := hx.2
        have hx10 : x + 1 ≠ 0 := (hadd1_ne x).mpr hx.1
        by_cases hsq1 : IsSquare x <;> by_cases hsq2 : IsSquare (x + 1)
        · have hm : ¬ (x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p) :=
            fun h ↦ (mem_nonSquares p).mp h.1 hsq1
          have hite : (if x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hm
          rw [hite, (quadChar_eq_one_iff p hx0).mpr hsq1,
            (quadChar_eq_one_iff p hx10).mpr hsq2]
          norm_num
        · have hm : ¬ (x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p) :=
            fun h ↦ (mem_nonSquares p).mp h.1 hsq1
          have hite : (if x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hm
          rw [hite, (quadChar_eq_one_iff p hx0).mpr hsq1,
            (quadChar_eq_neg_one_iff p).mpr hsq2]
          norm_num
        · have hm : ¬ (x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p) :=
            fun h ↦ (mem_nonSquares p).mp h.2 hsq2
          have hite : (if x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hm
          rw [hite, (quadChar_eq_neg_one_iff p).mpr hsq1,
            (quadChar_eq_one_iff p hx10).mpr hsq2]
          norm_num
        · have hm1 : x ∈ nonSquares p := (mem_nonSquares p).mpr hsq1
          have hm2 : x + 1 ∈ nonSquares p := (mem_nonSquares p).mpr hsq2
          have hite : (if x ∈ nonSquares p ∧ x + 1 ∈ nonSquares p then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm1, hm2⟩ h
          rw [hite, (quadChar_eq_neg_one_iff p).mpr hsq1,
            (quadChar_eq_neg_one_iff p).mpr hsq2]
          norm_num
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, hU_card, nsmul_eq_mul, mul_one,
        hsum_U_x, hsum_U_x1, hsum_U_prod, Nat.cast_sub (by omega)]
      push_cast; ring
    by_cases hp4 : p % 4 = 1
    · have hneg1_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have hc : quadChar p (-1) = 1 := (quadChar_eq_one_iff p hneg1_ne_zero).mpr hneg1_sq
      rw [hc] at hsum4
      have hnat : 4 * (consecutiveStarts (nonSquares p)).card = p - 1 := by
        apply Nat.cast_injective (R := ℝ)
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast; linarith
      omega
    · have hp4_3 : p % 4 = 3 := by omega
      have hneg1_nsq : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]; omega
      have hc : quadChar p (-1) = -1 := (quadChar_eq_neg_one_iff p).mpr hneg1_nsq
      rw [hc] at hsum4
      have hnat : 4 * (consecutiveStarts (nonSquares p)).card = p - 3 := by
        apply Nat.cast_injective (R := ℝ)
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast; linarith
      omega
  refine ⟨hjac, ?_, ?_, ?_⟩
  · rw [card_consecutivePairs_eq (p := p), hQ_cons]
  · rw [card_consecutivePairs_eq (p := p), hQ0_cons]
  · rw [card_consecutivePairs_eq (p := p), hN_cons]

private lemma card_consecutiveStarts_translate {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (c : ZMod p) :
    (consecutiveStarts S).card - 1 ≤ (consecutiveStarts (S.image (· + c))).card := by
  have hsub : ((consecutiveStarts S).erase (-1 - c)).image (· + c) ⊆
      consecutiveStarts (S.image (· + c)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_erase, consecutiveStarts, Finset.mem_filter] at hx
    simp only [consecutiveStarts, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨x, hx.2.1, rfl⟩, ⟨x + 1, hx.2.2.1, by ring⟩, ?_⟩
    intro h0
    exact hx.1 (by linear_combination h0)
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)] at hcard1
  by_cases ha : (-1 - c) ∈ consecutiveStarts S
  · rw [Finset.card_erase_of_mem ha] at hcard1; omega
  · rw [Finset.erase_eq_of_notMem ha] at hcard1; omega

/-- **Consecutive pairs in the image of a quadratic polynomial** (`Lm:Consecutive`): For an odd
prime `p > 2` and any quadratic polynomial `f = C α * X ^ 2 + C β * X + C γ` with `α ≠ 0`, the
image `Finset.univ.image (fun x ↦ f.eval x)` contains at least `(p - 5 : ℝ) / 4` consecutive
pairs. -/
theorem quadratic_image_consecutive_pairs {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (α β γ : ZMod p) (hα : α ≠ 0) :
    let f : Polynomial (ZMod p) :=
      Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
    let imf : Finset (ZMod p) := Finset.univ.image fun x ↦ f.eval x
    ((p - 5 : ℝ) / 4) ≤
      (((imf ×ˢ imf).filter fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2).card : ℝ) := by
  intro f imf
  rw [card_consecutivePairs_eq (p := p)]
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at hcast
    exact Nat.not_dvd_of_pos_of_lt two_pos hp hcast
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2_ne h2_ne
  set h : ZMod p := -β * (2 * α)⁻¹
  set c : ZMod p := γ - β ^ 2 * (4 * α)⁻¹
  have heval : ∀ x : ZMod p, f.eval x = α * (x - h) ^ 2 + c := by
    intro x
    dsimp [f, h, c]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4eq]
    field_simp [hα, h2_ne]
    ring
  have him_sq : (Finset.univ.image fun x : ZMod p ↦ (x - h) ^ 2) = insert 0 (nonZeroSquares p) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, mem_nonZeroSquares]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      by_cases hx : (x - h) ^ 2 = 0
      · exact Or.inl hx
      · exact Or.inr ⟨hx, x - h, by ring⟩
    · rintro (rfl | ⟨_, r, rfl⟩)
      · exact ⟨h, by simp⟩
      · exact ⟨r + h, by ring⟩
  have himf_eq : imf = (insert 0 (nonZeroSquares p)).image (fun s ↦ α * s + c) := by
    have hcomp :
        imf = (Finset.univ.image fun x : ZMod p ↦ (x - h) ^ 2).image (fun s ↦ α * s + c) := by
      ext y
      simp only [imf, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩; exact ⟨(x - h) ^ 2, ⟨x, rfl⟩, (heval x).symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, heval x⟩
    rw [hcomp, him_sq]
  obtain ⟨_, hQ_cons, hQ0_cons, hN_cons⟩ := jacobsthal_consecutive_squares hp
  rw [card_consecutivePairs_eq (p := p)] at hQ_cons hQ0_cons hN_cons
  by_cases hα_sq : IsSquare α
  · have hmul_α : (insert 0 (nonZeroSquares p)).image (fun s ↦ α * s) =
        insert 0 (nonZeroSquares p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, mem_nonZeroSquares]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, rfl | ⟨hs0, hs_sq⟩, rfl⟩
        · exact Or.inl (mul_zero α)
        · exact Or.inr ⟨mul_ne_zero hα hs0, hα_sq.mul hs_sq⟩
      · rintro (rfl | ⟨hy0, hy_sq⟩)
        · exact ⟨0, Or.inl rfl, mul_zero α⟩
        · refine ⟨α⁻¹ * y, Or.inr ⟨mul_ne_zero (inv_ne_zero hα) hy0, ?_⟩, ?_⟩
          · rcases hα_sq with ⟨r, hr⟩
            exact IsSquare.mul (⟨r⁻¹, by rw [← mul_inv, ← hr]⟩ : IsSquare α⁻¹) hy_sq
          · rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    have himf_trans : imf = (insert 0 (nonZeroSquares p)).image (· + c) := by
      calc imf = (insert 0 (nonZeroSquares p)).image (fun s ↦ α * s + c) := himf_eq
        _ = ((insert 0 (nonZeroSquares p)).image (fun s ↦ α * s)).image (· + c) := by
            rw [Finset.image_image]; rfl
        _ = (insert 0 (nonZeroSquares p)).image (· + c) := by rw [hmul_α]
    rw [himf_trans]
    have hlb := card_consecutiveStarts_translate (insert 0 (nonZeroSquares p)) c
    rw [hQ0_cons] at hlb
    have hnat :
        p - 5 ≤ 4 * (consecutiveStarts ((insert 0 (nonZeroSquares p)).image (· + c))).card := by
      omega
    have hreal : (p : ℝ) - 5 ≤
        4 * ((consecutiveStarts ((insert 0 (nonZeroSquares p)).image (· + c))).card : ℝ) := by
      have hcast : ((p - 5 : ℕ) : ℝ) ≤
          ((4 * (consecutiveStarts ((insert 0 (nonZeroSquares p)).image (· + c))).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      by_cases hp5 : 5 ≤ p
      · rw [Nat.cast_sub hp5, Nat.cast_mul] at hcast
        push_cast at hcast; linarith
      · have : (0 : ℝ) ≤
            4 * ((consecutiveStarts ((insert 0 (nonZeroSquares p)).image (· + c))).card : ℝ) :=
          by positivity
        have : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
        linarith
    linarith
  · have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hαinv_nsq : ¬ IsSquare α⁻¹ := by
      rintro ⟨r, hr⟩
      apply hα_sq
      refine ⟨r⁻¹, ?_⟩
      have hinv := congr_arg Inv.inv hr
      rw [inv_inv, mul_inv] at hinv
      exact hinv
    have hmul_α : (insert 0 (nonZeroSquares p)).image (fun s ↦ α * s) =
        insert 0 (nonSquares p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, mem_nonZeroSquares, mem_nonSquares]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, rfl | ⟨hs0, hs_sq⟩, rfl⟩
        · exact Or.inl (mul_zero α)
        · refine Or.inr ?_
          rw [← quadraticChar_neg_one_iff_not_isSquare, map_mul,
            quadraticChar_neg_one_iff_not_isSquare.mpr hα_sq,
            (quadraticChar_one_iff_isSquare hs0).mpr hs_sq]
          norm_num
      · rintro (rfl | hy_nsq)
        · exact ⟨0, Or.inl rfl, mul_zero α⟩
        · have hy0 : y ≠ 0 := by rintro rfl; exact hy_nsq IsSquare.zero
          refine ⟨α⁻¹ * y, Or.inr ⟨mul_ne_zero (inv_ne_zero hα) hy0, ?_⟩, ?_⟩
          · rw [← quadraticChar_one_iff_isSquare (mul_ne_zero (inv_ne_zero hα) hy0), map_mul,
              quadraticChar_neg_one_iff_not_isSquare.mpr hαinv_nsq,
              quadraticChar_neg_one_iff_not_isSquare.mpr hy_nsq]
            norm_num
          · rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    have himf_trans : imf = (insert 0 (nonSquares p)).image (· + c) := by
      calc imf = (insert 0 (nonZeroSquares p)).image (fun s ↦ α * s + c) := himf_eq
        _ = ((insert 0 (nonZeroSquares p)).image (fun s ↦ α * s)).image (· + c) := by
            rw [Finset.image_image]; rfl
        _ = (insert 0 (nonSquares p)).image (· + c) := by rw [hmul_α]
    have hN0_cons : (consecutiveStarts (insert 0 (nonSquares p))).card = (p - 1) / 4 := by
      have heq : consecutiveStarts (insert 0 (nonSquares p)) =
          consecutiveStarts (nonSquares p) := by
        ext x
        simp only [consecutiveStarts, Finset.mem_filter, Finset.mem_insert, mem_nonSquares]
        by_cases hx : x = 0
        · subst hx; simp [IsSquare.one]
        · simp only [hx, false_or]
          refine ⟨fun ⟨hxN, h1, h10⟩ ↦ ⟨hxN, ?_, h10⟩, fun ⟨hxN, h1, h10⟩ ↦ ⟨hxN, Or.inr h1, h10⟩⟩
          rcases h1 with h0 | h1N
          · exact absurd h0 h10
          · exact h1N
      rw [heq, hN_cons]
    rw [himf_trans]
    by_cases hp4 : p % 4 = 1
    · have hlb := card_consecutiveStarts_translate (insert 0 (nonSquares p)) c
      rw [hN0_cons] at hlb
      have hnat :
          p - 5 ≤ 4 * (consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card := by
        omega
      have hreal : (p : ℝ) - 5 ≤
          4 * ((consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card : ℝ) := by
        have hcast : ((p - 5 : ℕ) : ℝ) ≤
            ((4 * (consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        by_cases hp5 : 5 ≤ p
        · rw [Nat.cast_sub hp5, Nat.cast_mul] at hcast
          push_cast at hcast; linarith
        · have : (0 : ℝ) ≤
              4 * ((consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card : ℝ) :=
            by positivity
          have : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
          linarith
      linarith
    · have hp4_3 : p % 4 = 3 := by omega
      have hlb : (p - 3) / 4 ≤
          (consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card := by
        by_cases hc0 : c = 0
        · rw [hc0]
          have him0 : (insert 0 (nonSquares p)).image (· + (0 : ZMod p)) =
              insert 0 (nonSquares p) := by simp
          rw [him0, hN0_cons]
          omega
        · have hneg1_N : (-1 : ZMod p) ∈ nonSquares p := by
            rw [mem_nonSquares, ZMod.exists_sq_eq_neg_one_iff]; omega
          have hsub : insert (-1 + c)
              (((consecutiveStarts (insert 0 (nonSquares p))).erase (-1 - c)).image (· + c)) ⊆
              consecutiveStarts ((insert 0 (nonSquares p)).image (· + c)) := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy2
            · simp only [consecutiveStarts, Finset.mem_filter, Finset.mem_image, Finset.mem_insert]
              refine ⟨⟨-1, Or.inr hneg1_N, rfl⟩, ⟨0, Or.inl rfl, by ring⟩, ?_⟩
              simpa using hc0
            · rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
              rw [Finset.mem_erase, consecutiveStarts, Finset.mem_filter] at hx
              simp only [consecutiveStarts, Finset.mem_filter, Finset.mem_image]
              refine ⟨⟨x, hx.2.1, rfl⟩, ⟨x + 1, hx.2.2.1, by ring⟩, ?_⟩
              intro h0
              exact hx.1 (by linear_combination h0)
          have hnotmem : (-1 + c) ∉
              ((consecutiveStarts (insert 0 (nonSquares p))).erase (-1 - c)).image (· + c) := by
            simp only [Finset.mem_image, Finset.mem_erase, consecutiveStarts, Finset.mem_filter]
            rintro ⟨x, ⟨_, _, _, h10⟩, heq_c⟩
            have hx_neg1 : x = -1 := add_right_cancel heq_c
            subst hx_neg1
            simp at h10
          have hcard1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnotmem,
            Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)] at hcard1
          by_cases ha : (-1 - c) ∈ consecutiveStarts (insert 0 (nonSquares p))
          · rw [Finset.card_erase_of_mem ha, hN0_cons] at hcard1; omega
          · rw [Finset.erase_eq_of_notMem ha, hN0_cons] at hcard1; omega
      have hnat :
          p - 5 ≤ 4 * (consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card := by
        omega
      have hreal : (p : ℝ) - 5 ≤
          4 * ((consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card : ℝ) := by
        have hcast : ((p - 5 : ℕ) : ℝ) ≤
            ((4 * (consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        by_cases hp5 : 5 ≤ p
        · rw [Nat.cast_sub hp5, Nat.cast_mul] at hcast
          push_cast at hcast; linarith
        · have : (0 : ℝ) ≤
              4 * ((consecutiveStarts ((insert 0 (nonSquares p)).image (· + c))).card : ℝ) :=
            by positivity
          have : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
          linarith
      linarith

end Jacobsthal

end Papers.arxiv_2411_19202
