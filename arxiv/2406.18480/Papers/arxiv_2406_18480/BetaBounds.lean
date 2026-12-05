module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18480.BetaEval

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Recurrence, Fluctuation Bounds, and Upper Bound $\beta_t^* < 1/2$

This module defines the step functions `betaStepF1`, `betaStepF2`, and `betaStepF3`, derives the
repaired step-6 recurrences for `betaStar t`, establishes the Section 6 fluctuation and tail
bounds, and proves that $\beta_t^* < 1/2$ for all $t \ge 1$ (`betaStar_lt_half`).

## Main declarations

- **Step functions**: `betaStepF1`, `betaStepF2`, `betaStepF3`, `betaStepF2_of_pos`,
  `betaStepF3_of_dvd`, `betaStepF3_of_not_dvd`.
- **Repaired step-6 recurrences**: `betaStar_recurrence_even`, `betaStar_recurrence_odd`.
- **Pairwise step bounds**: `betaStepF1_add_betaStepF2_le_paper`,
  `betaStepF1_add_betaStepF2_le_inv_mul`, `betaStepF1_add_betaStepF2_sub_three_nonpos`.
- **Logarithmic integral bounds**: `betaLogIntegral_nonneg`, `betaLogIntegral_le`,
  `betaStepF3_nonneg`, `betaStepF3_le`.
- **Upper bound $\beta_t^* < 1/2$**: `betaStar_lt_half_of_le_twenty`, `betaStar_lt_half`.

## Source correspondence

Source file: `main.tex`:
- Auxiliary functions $f_1, f_2, f_3$ (L976–983): `betaStepF1`, `betaStepF2`, `betaStepF3`.
- Step-6 recurrences (L985, L987): `betaStar_recurrence_even`, `betaStar_recurrence_odd`.
- Pairwise bounds `\label{bound1}`, `\label{bound2}` (L989–991):
  `betaStepF1_add_betaStepF2_le_paper`, `betaStepF1_add_betaStepF2_le_inv_mul`,
  `betaStepF1_add_betaStepF2_sub_three_nonpos`.
- Logarithmic tail bound `\label{bound3}` (L993): `betaStepF3_nonneg`, `betaStepF3_le`.
- `\label{theorem2}`(3) (L201, L995–1008): `betaStar_lt_half_of_le_twenty`, `betaStar_lt_half`.

## Formalization Notes

1. In L980, `f_2(n)` prints `+ 1_{2|n} (-1)^{(n-1)/2} / ...` instead of
   `- 1_{2|(n-1)} (-1)^{(n-1)/2} / ...` (we reuse `betaWeight2` from `BetaEval`, guarding `n = 0`
   to `0` since `n - 1 = -1` is odd in `ℤ` whereas `0 - 1 = 0` in `ℕ`).
2. L985 and L987 omit both the overall factor `1 / 2` and the `- f_3(t - 6)` subtraction term.
3. `\label{bound2}` (L990–991) fails at `n = 6` (`5/128 > 1/128`); for `n ≥ 7`, the stronger
   inequality `betaStepF1 n + betaStepF2 (n - 3) ≤ 0` holds.
4. `\label{bound3}` (L993) prints `(1/2)^{t/3} - 1` instead of `(1/2)^{t/3 - 1}`.
5. L999 and L1006 print `2^{t/3}` instead of `2^{n/3}` inside the sum over `n`.
6. L1003 lists `0.30472711...` as `β*_21`, which is actually `β*_19`; the true value is
   `β*_21 ≈ 0.30485491`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2406_18480

/-! ### Auxiliary Step Functions -/

/-- First step function `f_1(n) = (1 - betaWeight1 n) / n` appearing in the step-6 recurrence
for `betaStar`. -/
noncomputable def betaStepF1 (n : ℕ) : ℝ := (1 - betaWeight1 n) / (n : ℝ)

theorem betaStepF1_def (n : ℕ) : betaStepF1 n = (1 - betaWeight1 n) / (n : ℝ) := rfl

@[simp, grind =] theorem betaStepF1_zero : betaStepF1 0 = 0 := by simp [betaStepF1_def]

/-- Second step function `f_2(n) = -betaWeight2 n / (n + 3/2)` for `1 ≤ n`, with `f_2(0) = 0`
(matching the integer-exponent evaluation `-1/2 - 1/4 + 3/4 = 0` at `n = 0`, where `n - 1 = -1`
is not even). -/
noncomputable def betaStepF2 (n : ℕ) : ℝ :=
  if n = 0 then 0 else -betaWeight2 n / ((n : ℝ) + 3 / 2)

theorem betaStepF2_def (n : ℕ) :
    betaStepF2 n = if n = 0 then 0 else -betaWeight2 n / ((n : ℝ) + 3 / 2) := rfl

@[simp, grind =] theorem betaStepF2_zero : betaStepF2 0 = 0 := by simp [betaStepF2_def]

/-- Evaluation of `betaStepF2 n` for `1 ≤ n`. -/
theorem betaStepF2_of_pos {n : ℕ} (hn : 1 ≤ n) :
    betaStepF2 n = -betaWeight2 n / ((n : ℝ) + 3 / 2) := by
  rw [betaStepF2_def, ite_eq_right (by omega)]

/-- Third step function `f_3(n)`, equal to `0` when `3 ∣ n` and `betaLogIntegral (n / 3)`
otherwise. -/
noncomputable def betaStepF3 (n : ℕ) : ℝ := if 3 ∣ n then 0 else betaLogIntegral (n / 3)

theorem betaStepF3_def (n : ℕ) : betaStepF3 n = if 3 ∣ n then 0 else betaLogIntegral (n / 3) := rfl

@[simp, grind =] theorem betaStepF3_zero : betaStepF3 0 = 0 := by simp [betaStepF3_def]

/-- `betaStepF3 n` vanishes whenever `3 ∣ n`. -/
theorem betaStepF3_of_dvd {n : ℕ} (hn : 3 ∣ n) : betaStepF3 n = 0 :=
  betaStepF3_def n ▸ ite_eq_left hn

/-- Evaluation of `betaStepF3 n` when `¬ 3 ∣ n`. -/
theorem betaStepF3_of_not_dvd {n : ℕ} (hn : ¬ 3 ∣ n) : betaStepF3 n = betaLogIntegral (n / 3) :=
  betaStepF3_def n ▸ ite_eq_right hn

/-! ### Repaired Step-6 Recurrences -/

private lemma mod3Sum_sub_betaWeight1 (x hi : ℤ) :
    mod3Sum x hi (fun n ↦ 1 / (n : ℝ)) - mod3Sum x hi (fun n ↦ betaWeight1 n / (n : ℝ)) =
      mod3Sum x hi betaStepF1 := by
  rw [mod3Sum_def, mod3Sum_def, mod3Sum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [betaStepF1_def]; ring

private lemma neg_mod3Sum_betaWeight2 (x hi : ℤ) :
    -mod3Sum x hi (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) =
      mod3Sum x hi betaStepF2 := by
  rw [mod3Sum_def, mod3Sum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [betaStepF2_of_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1]; ring

private lemma mod3Sum_sub_shift (x hi : ℤ) (hmod : hi ≡ x [ZMOD 3]) (hhi : 0 ≤ hi)
    (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    mod3Sum x hi f - mod3Sum (x - 3) (hi - 3) f = f hi.toNat := by
  have hcong : mod3Sum (x - 3) (hi - 3) f = mod3Sum x (hi - 3) f := by
    rw [mod3Sum_def, mod3Sum_def]; congr 1; ext n
    simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    change ((n : ℤ) % 3 = (x - 3) % 3) ↔ ((n : ℤ) % 3 = x % 3); omega
  rw [hcong]
  by_cases h0 : hi = 0
  · subst h0; rw [mod3Sum_zero_right, mod3Sum_of_le_zero _ (by omega), sub_zero,
      Int.toNat_zero, hf0]
  · have hset : (Finset.Icc 1 hi.toNat).filter (fun n : ℕ ↦ (n : ℤ) ≡ x [ZMOD 3]) =
        insert hi.toNat
          ((Finset.Icc 1 (hi - 3).toNat).filter fun n : ℕ ↦ (n : ℤ) ≡ x [ZMOD 3]) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      rw [show ((n : ℤ) ≡ x [ZMOD 3] ↔ (n : ℤ) % 3 = hi % 3) from by
        have := hmod.eq; change ((n : ℤ) % 3 = x % 3) ↔ ((n : ℤ) % 3 = hi % 3); omega]
      refine ⟨fun ⟨⟨hn1, _⟩, hm⟩ ↦ if hne : n = hi.toNat then Or.inl hne
        else Or.inr ⟨⟨hn1, by omega⟩, hm⟩, ?_⟩
      rintro (rfl | ⟨⟨hn1, _⟩, hm⟩)
      · exact ⟨⟨by omega, le_rfl⟩, by rw [Int.toNat_of_nonneg hhi]⟩
      · exact ⟨⟨hn1, by omega⟩, hm⟩
    have hnot : hi.toNat ∉
        (Finset.Icc 1 (hi - 3).toNat).filter (fun n : ℕ ↦ (n : ℤ) ≡ x [ZMOD 3]) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [mod3Sum_def, mod3Sum_def, hset, Finset.sum_insert hnot]; ring

private lemma even_logIntegral_eq_betaStepF3 {t : ℕ} (heven : Even t) :
    (if (6 : ℤ) ∣ (t : ℤ) - 4 then betaLogIntegral ((t + 2) / 3 - 1) else 0) +
      (if (6 : ℤ) ∣ (t : ℤ) - 2 then betaLogIntegral ((t + 1) / 3 - 1) else 0) = betaStepF3 t := by
  by_cases h3 : 3 ∣ t
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, betaStepF3_of_dvd h3]
  · rw [betaStepF3_of_not_dvd h3]; rcases heven with ⟨k, rfl⟩
    rcases (by omega : (k + k) % 6 = 2 ∨ (k + k) % 6 = 4) with h2 | h4
    · rw [ite_eq_right (by omega), ite_eq_left ⟨((k + k - 2) / 6 : ℕ), by omega⟩, zero_add,
        show (k + k + 1) / 3 - 1 = (k + k) / 3 by omega]
    · rw [ite_eq_left ⟨((k + k - 4) / 6 : ℕ), by omega⟩, ite_eq_right (by omega), add_zero,
        show (k + k + 2) / 3 - 1 = (k + k) / 3 by omega]

private lemma odd_logIntegral_eq_betaStepF3 {t : ℕ} (hodd : Odd t) :
    (if (6 : ℤ) ∣ (t : ℤ) - 1 then betaLogIntegral ((t + 2) / 3 - 1) else 0) +
      (if (6 : ℤ) ∣ (t : ℤ) - 5 then betaLogIntegral ((t + 1) / 3 - 1) else 0) = betaStepF3 t := by
  by_cases h3 : 3 ∣ t
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, betaStepF3_of_dvd h3]
  · rw [betaStepF3_of_not_dvd h3]; rcases hodd with ⟨k, rfl⟩
    rcases (by omega : (2 * k + 1) % 6 = 1 ∨ (2 * k + 1) % 6 = 5) with h1 | h5
    · rw [ite_eq_left ⟨((2 * k) / 6 : ℕ), by omega⟩, ite_eq_right (by omega), add_zero,
        show (2 * k + 1 + 2) / 3 - 1 = (2 * k + 1) / 3 by omega]
    · rw [ite_eq_right (by omega), ite_eq_left ⟨((2 * k + 1 - 5) / 6 : ℕ), by omega⟩, zero_add,
        show (2 * k + 1 + 1) / 3 - 1 = (2 * k + 1) / 3 by omega]

private lemma betaStar_eq_even_step {t : ℕ} (ht : 2 ≤ t) (heven : Even t) :
    betaStar t =
      (1 / 2 : ℝ) *
        (mod3Sum ((t : ℤ) / 2 - 2) ((t : ℤ) / 2 - 2) betaStepF1 +
          mod3Sum ((t : ℤ) / 2 - 1) ((t : ℤ) / 2 - 1) betaStepF1 +
          mod3Sum ((t : ℤ) / 2 - 2) ((t : ℤ) / 2 - 2) betaStepF2 +
          mod3Sum ((t : ℤ) / 2 - 1) ((t : ℤ) / 2 - 4) betaStepF2 +
          betaStepF3 t) := by
  rw [betaStar_eq_even ht heven]
  linarith [mod3Sum_sub_betaWeight1 ((t : ℤ) / 2 - 2) ((t : ℤ) / 2 - 2),
    mod3Sum_sub_betaWeight1 ((t : ℤ) / 2 - 1) ((t : ℤ) / 2 - 1),
    neg_mod3Sum_betaWeight2 ((t : ℤ) / 2 - 2) ((t : ℤ) / 2 - 2),
    neg_mod3Sum_betaWeight2 ((t : ℤ) / 2 - 1) ((t : ℤ) / 2 - 4),
    even_logIntegral_eq_betaStepF3 heven]

private lemma betaStar_eq_odd_step {t : ℕ} (hodd : Odd t) :
    betaStar t =
      (1 / 2 : ℝ) *
        (mod3Sum (((t : ℤ) - 1) / 2) (((t : ℤ) - 1) / 2) betaStepF1 +
          mod3Sum (((t : ℤ) - 5) / 2) (((t : ℤ) - 5) / 2) betaStepF1 +
          mod3Sum (((t : ℤ) - 1) / 2) (((t : ℤ) - 1) / 2 - 3) betaStepF2 +
          mod3Sum (((t : ℤ) - 5) / 2) (((t : ℤ) - 5) / 2) betaStepF2 +
          betaStepF3 t) := by
  rw [betaStar_eq_odd hodd]
  linarith [mod3Sum_sub_betaWeight1 (((t : ℤ) - 1) / 2) (((t : ℤ) - 1) / 2),
    mod3Sum_sub_betaWeight1 (((t : ℤ) - 5) / 2) (((t : ℤ) - 5) / 2),
    neg_mod3Sum_betaWeight2 (((t : ℤ) - 1) / 2) (((t : ℤ) - 1) / 2 - 3),
    neg_mod3Sum_betaWeight2 (((t : ℤ) - 5) / 2) (((t : ℤ) - 5) / 2),
    odd_logIntegral_eq_betaStepF3 hodd]

/-- Repaired step-6 recurrence for `betaStar t` when `8 ≤ t` and `Even t` (including the factor
`1 / 2` and the subtracted tail term `betaStepF3 (t - 6)`). -/
theorem betaStar_recurrence_even {t : ℕ} (ht : 8 ≤ t) (heven : Even t) :
    betaStar t = betaStar (t - 6) + (1 / 2 : ℝ) *
      (betaStepF1 (t / 2 - 2) + betaStepF1 (t / 2 - 1) + betaStepF2 (t / 2 - 2) +
        betaStepF2 (t / 2 - 4) + betaStepF3 t - betaStepF3 (t - 6)) := by
  rcases heven with ⟨k, rfl⟩
  rw [betaStar_eq_even_step (by omega) ⟨k, rfl⟩, betaStar_eq_even_step (by omega) ⟨k - 3, by omega⟩]
  have hd1 := mod3Sum_sub_shift ((k : ℤ) - 2) ((k : ℤ) - 2) Int.ModEq.rfl (by omega)
    betaStepF1 betaStepF1_zero
  have hd2 := mod3Sum_sub_shift ((k : ℤ) - 1) ((k : ℤ) - 1) Int.ModEq.rfl (by omega)
    betaStepF1 betaStepF1_zero
  have hd3 := mod3Sum_sub_shift ((k : ℤ) - 2) ((k : ℤ) - 2) Int.ModEq.rfl (by omega)
    betaStepF2 betaStepF2_zero
  have hd4 := mod3Sum_sub_shift ((k : ℤ) - 1) ((k : ℤ) - 4) (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    (by omega) betaStepF2 betaStepF2_zero
  rw [show ((k + k : ℕ) : ℤ) / 2 = (k : ℤ) by omega,
    show ((k + k - 6 : ℕ) : ℤ) / 2 - 2 = (k : ℤ) - 2 - 3 by omega,
    show ((k + k - 6 : ℕ) : ℤ) / 2 - 1 = (k : ℤ) - 1 - 3 by omega,
    show ((k + k - 6 : ℕ) : ℤ) / 2 - 4 = (k : ℤ) - 4 - 3 by omega]
  rw [show ((k : ℤ) - 2).toNat = (k + k) / 2 - 2 by omega] at hd1 hd3
  rw [show ((k : ℤ) - 1).toNat = (k + k) / 2 - 1 by omega] at hd2
  rw [show ((k : ℤ) - 4).toNat = (k + k) / 2 - 4 by omega] at hd4
  linarith

/-- Repaired step-6 recurrence for `betaStar t` when `7 ≤ t` and `Odd t` (including the factor
`1 / 2` and the subtracted tail term `betaStepF3 (t - 6)`). -/
theorem betaStar_recurrence_odd {t : ℕ} (ht : 7 ≤ t) (hodd : Odd t) :
    betaStar t = betaStar (t - 6) + (1 / 2 : ℝ) *
      (betaStepF1 ((t - 1) / 2) + betaStepF1 ((t - 5) / 2) + betaStepF2 ((t - 1) / 2 - 3) +
        betaStepF2 ((t - 5) / 2) + betaStepF3 t - betaStepF3 (t - 6)) := by
  rcases hodd with ⟨k, rfl⟩
  rw [betaStar_eq_odd_step ⟨k, rfl⟩, betaStar_eq_odd_step ⟨k - 3, by omega⟩]
  have hd1 := mod3Sum_sub_shift (k : ℤ) (k : ℤ) Int.ModEq.rfl (by omega)
    betaStepF1 betaStepF1_zero
  have hd2 := mod3Sum_sub_shift ((k : ℤ) - 2) ((k : ℤ) - 2) Int.ModEq.rfl (by omega)
    betaStepF1 betaStepF1_zero
  have hd3 := mod3Sum_sub_shift (k : ℤ) ((k : ℤ) - 3) (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    (by omega) betaStepF2 betaStepF2_zero
  have hd4 := mod3Sum_sub_shift ((k : ℤ) - 2) ((k : ℤ) - 2) Int.ModEq.rfl (by omega)
    betaStepF2 betaStepF2_zero
  rw [show (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 = (k : ℤ) by omega,
    show (((2 * k + 1 : ℕ) : ℤ) - 5) / 2 = (k : ℤ) - 2 by omega,
    show (((2 * k + 1 - 6 : ℕ) : ℤ) - 1) / 2 = (k : ℤ) - 3 by omega,
    show (((2 * k + 1 - 6 : ℕ) : ℤ) - 5) / 2 = (k : ℤ) - 2 - 3 by omega]
  rw [show (k : ℤ).toNat = (2 * k + 1 - 1) / 2 by omega] at hd1
  rw [show ((k : ℤ) - 2).toNat = (2 * k + 1 - 5) / 2 by omega] at hd2 hd4
  rw [show ((k : ℤ) - 3).toNat = (2 * k + 1 - 1) / 2 - 3 by omega] at hd3
  linarith

/-! ### Pairwise Bounds on `betaStepF1` and `betaStepF2` -/

private lemma neg_neg_one_pow_le_one (k : ℕ) : -((-1 : ℝ) ^ k) ≤ 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [pow_add, ← mul_pow]; norm_num
  · rw [pow_succ, pow_mul]; norm_num

private lemma betaStepF1_le {n : ℕ} (hn : 1 ≤ n) :
    betaStepF1 n ≤ 1 / (2 * (n : ℝ)) + 1 / ((n : ℝ) * (2 : ℝ) ^ n) +
      if 3 ∣ n then (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [betaStepF1_def, betaWeight1_def]
  have h2 : -(if 2 ∣ n then (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) ≤ 1 / (2 : ℝ) ^ n := by
    split_ifs
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_neg_one_pow_le_one _) h2pos.le
    · rw [neg_zero]; exact div_nonneg zero_le_one h2pos.le
  have h3 : (if 3 ∣ n then (3 / 2 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) / (n : ℝ) =
      if 3 ∣ n then (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0 := by
    split_ifs <;> [skip; simp]
    have h2p : (2 : ℝ) ^ (2 * n / 3) ≠ 0 := by positivity
    field_simp [hnR.ne', h2p]
  rw [show (1 - (1 / 2 + (if 2 ∣ n then (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) -
        (if 3 ∣ n then (3 / 2 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0))) / (n : ℝ) =
      1 / (2 * (n : ℝ)) + (-(if 2 ∣ n then (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0)) / (n : ℝ) +
        (if 3 ∣ n then (3 / 2 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) / (n : ℝ) by
        field_simp [hnR.ne']; ring, h3]
  have h2' := (div_le_div_of_nonneg_right h2 hnR.le).trans_eq
    (by field_simp [hnR.ne', h2pos.ne'] :
      (1 / (2 : ℝ) ^ n) / (n : ℝ) = 1 / ((n : ℝ) * (2 : ℝ) ^ n))
  linarith

private lemma betaStepF2_le {m : ℕ} (hm : 1 ≤ m) :
    betaStepF2 m ≤ -1 / (2 * ((m : ℝ) + 3 / 2)) + 1 / (4 * ((m : ℝ) + 3 / 2) * (2 : ℝ) ^ m) +
      if 3 ∣ m then (3 / 4 : ℝ) / (((m : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * m / 3)) else 0 := by
  have hmR : (0 : ℝ) < (m : ℝ) + 3 / 2 := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [betaStepF2_of_pos hm, betaWeight2_def]
  have h2 : -(if 2 ∣ m then (1 / 4 : ℝ) * (-1 : ℝ) ^ (m / 2) / (2 : ℝ) ^ m else 0) -
      (if 2 ∣ (m - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((m - 1) / 2) / (2 : ℝ) ^ m else 0) ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_left ⟨k, by omega⟩, ite_eq_right (by omega), sub_zero, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [neg_neg_one_pow_le_one ((k + k) / 2)]) h2pos.le
    · rw [ite_eq_right (by omega), ite_eq_left ⟨k, by omega⟩, neg_zero, zero_sub, ← neg_div]
      exact div_le_div_of_nonneg_right
        (by linarith [neg_neg_one_pow_le_one ((2 * k + 1 - 1) / 2)]) h2pos.le
  have h3 : (if 3 ∣ m then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * m / 3) else 0) / ((m : ℝ) + 3 / 2) =
      if 3 ∣ m then (3 / 4 : ℝ) / (((m : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * m / 3)) else 0 := by
    split_ifs <;> [skip; simp]
    have h2p : (2 : ℝ) ^ (2 * m / 3) ≠ 0 := by positivity
    field_simp [hmR.ne', h2p]
  rw [show -(1 / 2 + (if 2 ∣ m then (1 / 4 : ℝ) * (-1 : ℝ) ^ (m / 2) / (2 : ℝ) ^ m else 0) +
        (if 2 ∣ (m - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((m - 1) / 2) / (2 : ℝ) ^ m else 0) -
        (if 3 ∣ m then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * m / 3) else 0)) / ((m : ℝ) + 3 / 2) =
      -1 / (2 * ((m : ℝ) + 3 / 2)) +
        (-(if 2 ∣ m then (1 / 4 : ℝ) * (-1 : ℝ) ^ (m / 2) / (2 : ℝ) ^ m else 0) -
          (if 2 ∣ (m - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((m - 1) / 2) / (2 : ℝ) ^ m else 0)) /
            ((m : ℝ) + 3 / 2) +
        (if 3 ∣ m then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * m / 3) else 0) / ((m : ℝ) + 3 / 2) by
        field_simp [hmR.ne']; ring, h3]
  have h2' := (div_le_div_of_nonneg_right h2 hmR.le).trans_eq (by field_simp [hmR.ne', h2pos.ne'] :
    ((1 / 4 : ℝ) / (2 : ℝ) ^ m) / ((m : ℝ) + 3 / 2) = 1 / (4 * ((m : ℝ) + 3 / 2) * (2 : ℝ) ^ m))
  linarith

private lemma betaStepF1_add_betaStepF2_le_natPow {n : ℕ} (hn : 1 ≤ n) :
    betaStepF1 n + betaStepF2 n ≤ 3 / (4 * (n : ℝ) ^ 2) + 5 / (4 * (n : ℝ) * (2 : ℝ) ^ n) +
      if 3 ∣ n then 9 / (4 * (n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmain : 1 / (2 * (n : ℝ)) + -1 / (2 * ((n : ℝ) + 3 / 2)) ≤ 3 / (4 * (n : ℝ) ^ 2) := by
    rw [show 1 / (2 * (n : ℝ)) + -1 / (2 * ((n : ℝ) + 3 / 2)) =
      3 / (4 * (n : ℝ) * ((n : ℝ) + 3 / 2)) by field_simp [hnR.ne', hmR.ne']; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hpow2 : 1 / ((n : ℝ) * (2 : ℝ) ^ n) + 1 / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n) ≤
      5 / (4 * (n : ℝ) * (2 : ℝ) ^ n) := by
    have hle : 1 / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n) ≤ 1 / (4 * (n : ℝ) * (2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    linarith [show 1 / ((n : ℝ) * (2 : ℝ) ^ n) + 1 / (4 * (n : ℝ) * (2 : ℝ) ^ n) =
      5 / (4 * (n : ℝ) * (2 : ℝ) ^ n) by field_simp [hnR.ne', h2pos.ne']; ring]
  have hpow3 : (if 3 ∣ n then (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0) +
      (if 3 ∣ n then (3 / 4 : ℝ) / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * n / 3)) else 0) ≤
      if 3 ∣ n then 9 / (4 * (n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0 := by
    split_ifs <;> [skip; simp]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * n / 3) := by positivity
    have hle : (3 / 4 : ℝ) / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * n / 3)) ≤
        (3 / 4 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith [show (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) +
      (3 / 4 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) =
      9 / (4 * (n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) by field_simp [hnR.ne', h2p.ne']; ring]
  linarith [betaStepF1_le hn, betaStepF2_le hn]

/-- Pairwise upper bound on `betaStepF1 n + betaStepF2 n` for `2 ≤ n`:
`betaStepF1 n + betaStepF2 n ≤ 3 / (4 * n^2) + 5 / (4 * n * 2^n) + 9 / (4 * n * 2^(2n/3))`. -/
theorem betaStepF1_add_betaStepF2_le_paper {n : ℕ} (hn : 2 ≤ n) :
    betaStepF1 n + betaStepF2 n ≤
      3 / (4 * (n : ℝ) ^ 2) + 5 / (4 * (n : ℝ) * (2 : ℝ) ^ n) +
        9 / (4 * (n : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * n / 3)) := by
  have hrpow : (if 3 ∣ n then 9 / (4 * (n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0) ≤
      9 / (4 * (n : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * n / 3)) := by
    split_ifs with h3
    · rcases h3 with ⟨k, rfl⟩
      rw [show 2 * (3 * k) / 3 = 2 * k by omega,
        show (2 : ℝ) * ((3 * k : ℕ) : ℝ) / 3 = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    · have := Real.rpow_pos_of_pos two_pos ((2 : ℝ) * n / 3); positivity
  linarith [betaStepF1_add_betaStepF2_le_natPow (by omega : 1 ≤ n)]

private lemma ten_mul_le_two_pow {n : ℕ} (hn : 7 ≤ n) : 10 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ]; omega

private lemma fiftyfour_mul_le_four_pow {k : ℕ} (hk : 4 ≤ k) : 54 * k ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

/-- Rational telescoping bound for `betaStepF1 n + betaStepF2 n` when `7 ≤ n`. -/
theorem betaStepF1_add_betaStepF2_le_inv_mul {n : ℕ} (hn : 7 ≤ n) :
    betaStepF1 n + betaStepF2 n ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h7R : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
  have h10 : 10 * (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast ten_mul_le_two_pow hn
  have h2term : 5 / (4 * (n : ℝ) * (2 : ℝ) ^ n) ≤ 1 / (8 * (n : ℝ) ^ 2) := by
    rw [show 1 / (8 * (n : ℝ) ^ 2) = 5 / (40 * (n : ℝ) ^ 2) by field_simp [hnR.ne']; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  by_cases h9 : n = 9
  · subst h9; rw [betaStepF1_def, betaStepF2_of_pos (by omega), betaWeight1_def, betaWeight2_def]
    norm_num
  · have h3term : (if 3 ∣ n then 9 / (4 * (n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0) ≤
        1 / (8 * (n : ℝ) ^ 2) := by
      split_ifs with h3
      · rcases h3 with ⟨k, rfl⟩
        have hkR : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
        have h54 : 54 * (k : ℝ) ≤ (4 : ℝ) ^ k :=
          by exact_mod_cast fiftyfour_mul_le_four_pow (by omega)
        rw [show (2 : ℝ) ^ (2 * (3 * k) / 3) = (4 : ℝ) ^ k by
            rw [show 2 * (3 * k) / 3 = 2 * k by omega, pow_mul]; norm_num,
          show ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) by push_cast; ring,
          show 1 / (8 * (3 * (k : ℝ)) ^ 2) = 9 / (648 * (k : ℝ) ^ 2) by
            have hk0 : (k : ℝ) ≠ 0 := by linarith
            field_simp [hk0]; ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      · positivity
    linarith [betaStepF1_add_betaStepF2_le_natPow (by omega : 1 ≤ n),
      show 3 / (4 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) =
        1 / (n : ℝ) ^ 2 by field_simp [hnR.ne']; ring]

/-- For all `7 ≤ n`, `betaStepF1 n + betaStepF2 (n - 3) ≤ 0`. -/
theorem betaStepF1_add_betaStepF2_sub_three_nonpos {n : ℕ} (hn : 7 ≤ n) :
    betaStepF1 n + betaStepF2 (n - 3) ≤ 0 := by
  by_cases h9 : n = 9
  · subst h9; rw [betaStepF1_def, betaStepF2_of_pos (by omega), betaWeight1_def, betaWeight2_def]
    norm_num
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hmpos : (0 : ℝ) < (n : ℝ) - 3 / 2 := by
      have : (7 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hmle : (n : ℝ) - 3 / 2 ≤ n := by linarith
    have hf1 := betaStepF1_le (by omega : 1 ≤ n)
    have hf2 := betaStepF2_le (m := n - 3) (by omega)
    rw [show ((n - 3 : ℕ) : ℝ) + 3 / 2 = (n : ℝ) - 3 / 2 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at hf2
    have hmain : 1 / (2 * (n : ℝ)) + -1 / (2 * ((n : ℝ) - 3 / 2)) =
        -3 / (4 * (n : ℝ) * ((n : ℝ) - 3 / 2)) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]; ring
    have h2term : 1 / ((n : ℝ) * (2 : ℝ) ^ n) +
        1 / (4 * ((n : ℝ) - 3 / 2) * (2 : ℝ) ^ (n - 3)) ≤
        3 / (((n : ℝ) - 3 / 2) * (2 : ℝ) ^ n) := by
      have ha : 1 / ((n : ℝ) * (2 : ℝ) ^ n) ≤ 1 / (((n : ℝ) - 3 / 2) * (2 : ℝ) ^ n) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_right hmle (by positivity))
      have h2m : (2 : ℝ) ^ (n - 3) ≠ 0 := by positivity
      have hb : 1 / (4 * ((n : ℝ) - 3 / 2) * (2 : ℝ) ^ (n - 3)) =
          2 / (((n : ℝ) - 3 / 2) * (2 : ℝ) ^ n) := by
        rw [show (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (n - 3) by
          rw [show n = 3 + (n - 3) by omega, pow_add]; norm_num]
        field_simp [hmpos.ne', h2m]; ring
      linarith [show 1 / (((n : ℝ) - 3 / 2) * (2 : ℝ) ^ n) +
        2 / (((n : ℝ) - 3 / 2) * (2 : ℝ) ^ n) = 3 / (((n : ℝ) - 3 / 2) * (2 : ℝ) ^ n) by ring]
    have h10 : 10 * (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast ten_mul_le_two_pow hn
    by_cases h3 : 3 ∣ n
    · rcases h3 with ⟨k, rfl⟩
      have h54 : 54 * (k : ℝ) ≤ (4 : ℝ) ^ k :=
        by exact_mod_cast fiftyfour_mul_le_four_pow (by omega)
      have hpow4m : (2 : ℝ) ^ (2 * (3 * k - 3) / 3) * 4 = (4 : ℝ) ^ k := by
        rw [show 2 * (3 * k - 3) / 3 = 2 * (k - 1) by omega, pow_mul,
          show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_succ, show k - 1 + 1 = k by omega]
      have h3term :
          (if 3 ∣ 3 * k then (3 / 2 : ℝ) / ((3 * k : ℕ) * (2 : ℝ) ^ (2 * (3 * k) / 3)) else 0) +
            (if 3 ∣ 3 * k - 3 then
                (3 / 4 : ℝ) / (((3 * k : ℕ) - 3 / 2) * (2 : ℝ) ^ (2 * (3 * k - 3) / 3))
              else 0) ≤
            9 / (2 * ((3 * k : ℕ) - 3 / 2) * (4 : ℝ) ^ k) := by
        rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k - 1, by omega⟩,
          show (2 : ℝ) ^ (2 * (3 * k) / 3) = (4 : ℝ) ^ k by
            rw [show 2 * (3 * k) / 3 = 2 * k by omega, pow_mul]; norm_num]
        have ha : (3 / 2 : ℝ) / (((3 * k : ℕ) : ℝ) * (4 : ℝ) ^ k) ≤
            (3 / 2 : ℝ) / ((((3 * k : ℕ) : ℝ) - 3 / 2) * (4 : ℝ) ^ k) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_right hmle (by positivity))
        have hne2 : (2 : ℝ) ^ (2 * (3 * k - 3) / 3) ≠ 0 := by positivity
        have hne3 : (4 : ℝ) ^ k ≠ 0 := by positivity
        have hb : (3 / 4 : ℝ) / ((((3 * k : ℕ) : ℝ) - 3 / 2) * (2 : ℝ) ^ (2 * (3 * k - 3) / 3)) =
            3 / ((((3 * k : ℕ) : ℝ) - 3 / 2) * (4 : ℝ) ^ k) := by
          rw [← hpow4m]; field_simp [hmpos.ne', hne2]
        linarith [show (3 / 2 : ℝ) / ((((3 * k : ℕ) : ℝ) - 3 / 2) * (4 : ℝ) ^ k) +
          3 / ((((3 * k : ℕ) : ℝ) - 3 / 2) * (4 : ℝ) ^ k) =
          9 / (2 * (((3 * k : ℕ) : ℝ) - 3 / 2) * (4 : ℝ) ^ k) by field_simp [hmpos.ne', hne3]; ring]
      have hb1 : 3 / ((((3 * k : ℕ) : ℝ) - 3 / 2) * (2 : ℝ) ^ (3 * k)) ≤
          3 / (8 * ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) - 3 / 2)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have h8 : 8 * ((3 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * k) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h8 hmpos.le]
      have hb2 : 9 / (2 * (((3 * k : ℕ) : ℝ) - 3 / 2) * (4 : ℝ) ^ k) ≤
          3 / (8 * ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) - 3 / 2)) := by
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        rw [show 3 / (8 * ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) - 3 / 2)) =
            9 / (72 * (k : ℝ) * (((3 * k : ℕ) : ℝ) - 3 / 2)) by
          rw [show ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) by push_cast; ring]
          field_simp [hk0.ne', hmpos.ne']; ring]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have h36 : 36 * (k : ℝ) ≤ (4 : ℝ) ^ k := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h36 hmpos.le]
      linarith [show -3 / (4 * ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) - 3 / 2)) +
        3 / (8 * ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) - 3 / 2)) +
        3 / (8 * ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) - 3 / 2)) = 0 by
        field_simp [hnR.ne', hmpos.ne']; ring]
    · rw [ite_eq_right h3, add_zero] at hf1
      rw [ite_eq_right (fun h ↦ h3 (by omega) : ¬ 3 ∣ (n - 3)), add_zero] at hf2
      have hbound : 3 / (((n : ℝ) - 3 / 2) * (2 : ℝ) ^ n) ≤
          3 / (4 * (n : ℝ) * ((n : ℝ) - 3 / 2)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have h4 : 4 * (n : ℝ) ≤ (2 : ℝ) ^ n := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h4 hmpos.le]
      linarith [show -3 / (4 * (n : ℝ) * ((n : ℝ) - 3 / 2)) +
        3 / (4 * (n : ℝ) * ((n : ℝ) - 3 / 2)) = 0 by ring]

/-! ### Logarithmic Integral and `betaStepF3` Bounds -/

/-- `betaLogIntegral m` is nonnegative for every `m : ℕ`. -/
theorem betaLogIntegral_nonneg (m : ℕ) : 0 ≤ betaLogIntegral m := by
  rw [betaLogIntegral_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) m) (by linarith [hx.1])

/-- Upper bound `betaLogIntegral m ≤ log 2 / 2 ^ m` for every `m : ℕ`. -/
theorem betaLogIntegral_le (m : ℕ) : betaLogIntegral m ≤ Real.log 2 / (2 : ℝ) ^ m := by
  rw [betaLogIntegral_def]
  have hmem0 : (0 : ℝ) ∉ Set.uIcc (1 / 2 : ℝ) 1 := Set.notMem_uIcc_of_lt (by norm_num) one_pos
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ m / x) MeasureTheory.volume (1 / 2) 1 :=
    (((continuous_const.sub continuous_id).pow m).continuousOn.div continuousOn_id
      fun _ hx h ↦ hmem0 (h ▸ hx)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) ^ m * x⁻¹)
      MeasureTheory.volume (1 / 2) 1 :=
    (continuousOn_const.mul ((continuousOn_inv₀ (G₀ := ℝ)).mono
      fun _ hx h ↦ hmem0 (h ▸ hx))).intervalIntegrable
  have hle : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (1 - x) ^ m / x ≤ (1 / 2 : ℝ) ^ m * x⁻¹ := fun _ hx ↦ by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]) m)
      (inv_nonneg.mpr (by linarith [hx.1]))
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 hle
  rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) one_pos,
    show (1 : ℝ) / (1 / 2) = 2 by norm_num, one_div_pow, one_div_mul_eq_div] at hmono

/-- `betaStepF3 n` is nonnegative for every `n : ℕ`. -/
theorem betaStepF3_nonneg (n : ℕ) : 0 ≤ betaStepF3 n := by
  by_cases h3 : 3 ∣ n
  · rw [betaStepF3_of_dvd h3]
  · rw [betaStepF3_of_not_dvd h3]; exact betaLogIntegral_nonneg (n / 3)

/-- For `1 ≤ n`, `betaStepF3 n ≤ Real.log 2 / (2 : ℝ) ^ (n / 3)`. -/
theorem betaStepF3_le {n : ℕ} (hn : 1 ≤ n) :
    betaStepF3 n ≤ Real.log 2 / (2 : ℝ) ^ (n / 3) := by
  by_cases h3 : 3 ∣ n
  · rw [betaStepF3_of_dvd h3, show n / 3 = (n - 3) / 3 + 1 by rcases h3 with ⟨k, rfl⟩; omega]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  · rw [betaStepF3_of_not_dvd h3]; exact betaLogIntegral_le (n / 3)

/-! ### Upper Bound $\beta_t^* < 1/2$ -/

private noncomputable def betaStarRatPart (t : ℕ) : ℝ :=
  betaStar t - (1 / 2 : ℝ) * betaStepF3 t

private lemma betaStar_eq_ratPart_add (t : ℕ) :
    betaStar t = betaStarRatPart t + (1 / 2 : ℝ) * betaStepF3 t := by
  rw [betaStarRatPart]; ring

private noncomputable def stepVal (t : ℕ) : ℝ :=
  if t % 2 = 0 then
    betaStepF1 (t / 2 - 2) + betaStepF2 (t / 2 - 2) +
      (betaStepF1 (t / 2 - 1) + betaStepF2 (t / 2 - 4))
  else
    betaStepF1 ((t - 5) / 2) + betaStepF2 ((t - 5) / 2) +
      (betaStepF1 ((t - 1) / 2) + betaStepF2 ((t - 1) / 2 - 3))

private lemma betaStarRatPart_rec {t : ℕ} (ht : 7 ≤ t) :
    betaStarRatPart t = betaStarRatPart (t - 6) + (1 / 2 : ℝ) * stepVal t := by
  simp only [betaStarRatPart, stepVal]
  rcases Nat.even_or_odd t with hev | hod
  · rw [ite_eq_left (Nat.even_iff.mp hev)]
    linarith [betaStar_recurrence_even (by rcases hev with ⟨k, rfl⟩; omega) hev]
  · rw [ite_eq_right (by have := Nat.odd_iff.mp hod; omega)]
    linarith [betaStar_recurrence_odd ht hod]

private lemma betaStarRatPart_step {t : ℕ} {q₀ q₁ : ℝ} (ht : 7 ≤ t)
    (hq₀ : betaStarRatPart (t - 6) = q₀) (hstep : stepVal t = 2 * (q₁ - q₀)) :
    betaStarRatPart t = q₁ := by
  rw [betaStarRatPart_rec ht, hq₀, hstep]; ring

private lemma mod3Sum_singleton {x hi : ℤ} {a : ℕ}
    (hset : (Finset.Icc 1 hi.toNat).filter (fun n : ℕ ↦ (n : ℤ) ≡ x [ZMOD 3]) = {a})
    (f : ℕ → ℝ) : mod3Sum x hi f = f a := by
  rw [mod3Sum_def, hset, Finset.sum_singleton]

private lemma betaStarRatPart_base_eval :
    betaStarRatPart 1 = 0 ∧ betaStarRatPart 2 = 0 ∧ betaStarRatPart 3 = 1 / 4 ∧
    betaStarRatPart 4 = 1 / 4 ∧ betaStarRatPart 5 = 3 / 16 ∧ betaStarRatPart 6 = 5 / 16 := by
  have hm1 : ∀ x f, mod3Sum x (-1) f = 0 := fun x f ↦ mod3Sum_of_le_zero x (by decide) f
  have hm2 : ∀ x f, mod3Sum x (-2) f = 0 := fun x f ↦ mod3Sum_of_le_zero x (by decide) f
  have hm3 : ∀ x f, mod3Sum x (-3) f = 0 := fun x f ↦ mod3Sum_of_le_zero x (by decide) f
  have hs11 : ∀ f, mod3Sum 1 1 f = f 1 := mod3Sum_singleton (by decide)
  have hs22 : ∀ f, mod3Sum 2 2 f = f 2 := mod3Sum_singleton (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [betaStarRatPart, betaStar_eq_odd_step (by decide)]; norm_num [hm2, hm3]
  · rw [betaStarRatPart, betaStar_eq_even_step (by omega) (by decide)]; norm_num [hm1, hm3]
  · rw [betaStarRatPart, betaStar_eq_odd_step (by decide)]; norm_num
    rw [hm1, hm1, hm2, hs11, betaStepF1_def, betaWeight1_def]; norm_num; ring
  · rw [betaStarRatPart, betaStar_eq_even_step (by omega) (by decide)]; norm_num
    rw [hm2, hs11, betaStepF1_def, betaWeight1_def]; norm_num; ring
  · rw [betaStarRatPart, betaStar_eq_odd_step (by decide)]; norm_num
    rw [hm1, hs22, betaStepF1_def, betaWeight1_def]; norm_num; ring
  · rw [betaStarRatPart, betaStar_eq_even_step (by omega) (by decide)]; norm_num
    rw [hm1, hs11, hs22, hs11, betaStepF1_def, betaStepF1_def, betaStepF2_def,
      betaWeight1_def, betaWeight1_def, betaWeight2_def]; norm_num; ring

private lemma betaStarRatPart_small_eval :
    betaStarRatPart 7 = 13 / 48 ∧ betaStarRatPart 8 = 13 / 48 ∧
    betaStarRatPart 9 = 39 / 128 ∧ betaStarRatPart 10 = 113 / 384 ∧
    betaStarRatPart 11 = 139 / 480 ∧ betaStarRatPart 12 = 197 / 640 ∧
    betaStarRatPart 13 = 229 / 768 ∧ betaStarRatPart 14 = 1157 / 3840 ∧
    betaStarRatPart 15 = 341 / 1120 ∧ betaStarRatPart 16 = 817 / 2688 ∧
    betaStarRatPart 17 = 18577 / 61440 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := betaStarRatPart_base_eval
  have hs : ∀ {t : ℕ} {q₀ q₁ : ℝ}, 7 ≤ t → betaStarRatPart (t - 6) = q₀ →
      stepVal t = 2 * (q₁ - q₀) → betaStarRatPart t = q₁ :=
    fun ht hq hst ↦ betaStarRatPart_step ht hq hst
  have h7 := hs (t := 7) (q₁ := 13 / 48) (by omega) h1
    (by norm_num [stepVal, betaStepF1_def, betaStepF2_def, betaWeight1_def, betaWeight2_def])
  have h8 := hs (t := 8) (q₁ := 13 / 48) (by omega) h2
    (by norm_num [stepVal, betaStepF1_def, betaStepF2_def, betaWeight1_def, betaWeight2_def])
  have h9 := hs (t := 9) (q₁ := 39 / 128) (by omega) h3
    (by norm_num [stepVal, betaStepF1_def, betaStepF2_def, betaWeight1_def, betaWeight2_def])
  have h10 := hs (t := 10) (q₁ := 113 / 384) (by omega) h4
    (by norm_num [stepVal, betaStepF1_def, betaStepF2_def, betaWeight1_def, betaWeight2_def])
  have h11 := hs (t := 11) (q₁ := 139 / 480) (by omega) h5
    (by norm_num [stepVal, betaStepF1_def, betaStepF2_def, betaWeight1_def, betaWeight2_def])
  refine ⟨h7, h8, h9, h10, h11, hs (by omega) h6 ?_, hs (by omega) h7 ?_, hs (by omega) h8 ?_,
    hs (by omega) h9 ?_, hs (by omega) h10 ?_, hs (by omega) h11 ?_⟩ <;>
    norm_num [stepVal, betaStepF1_def, betaStepF2_def, betaWeight1_def, betaWeight2_def]

private def stepIdx (t : ℕ) : ℕ :=
  if t % 2 = 0 then t / 2 - 2 else (t - 5) / 2

private lemma betaStarRatPart_step_invariant {t : ℕ} (ht : 18 ≤ t) :
    betaStarRatPart t + 1 / (6 * (stepIdx t : ℝ)) ≤
      betaStarRatPart (t - 6) + 1 / (6 * (stepIdx (t - 6) : ℝ)) := by
  have hm7 : 7 ≤ stepIdx t := by dsimp [stepIdx]; split_ifs <;> omega
  have hmprev : stepIdx (t - 6) = stepIdx t - 3 := by dsimp [stepIdx]; split_ifs <;> omega
  have hrec : betaStarRatPart t ≤
      betaStarRatPart (t - 6) + (1 / 2 : ℝ) * (1 / ((stepIdx t : ℝ) * ((stepIdx t : ℝ) - 1))) := by
    rw [betaStarRatPart_rec (by omega), stepVal, stepIdx]
    split_ifs with hpar
    · have h1 := betaStepF1_add_betaStepF2_le_inv_mul (n := t / 2 - 2) (by omega)
      have h2 := betaStepF1_add_betaStepF2_sub_three_nonpos (n := t / 2 - 1) (by omega)
      rw [show t / 2 - 1 - 3 = t / 2 - 4 by omega] at h2; linarith
    · have h1 := betaStepF1_add_betaStepF2_le_inv_mul (n := (t - 5) / 2) (by omega)
      have h2 := betaStepF1_add_betaStepF2_sub_three_nonpos (n := (t - 1) / 2) (by omega)
      linarith
  have hmR : (7 : ℝ) ≤ stepIdx t := by exact_mod_cast hm7
  have hdiff : 1 / (6 * (stepIdx t : ℝ)) - 1 / (6 * ((stepIdx t : ℝ) - 3)) =
      -(1 / 2 : ℝ) * (1 / ((stepIdx t : ℝ) * ((stepIdx t : ℝ) - 3))) := by
    have hne1 : (stepIdx t : ℝ) ≠ 0 := by linarith
    have hne2 : (stepIdx t : ℝ) - 3 ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  have hcomp : 1 / ((stepIdx t : ℝ) * ((stepIdx t : ℝ) - 1)) ≤
      1 / ((stepIdx t : ℝ) * ((stepIdx t : ℝ) - 3)) :=
    div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
  rw [show ((stepIdx (t - 6) : ℕ) : ℝ) = (stepIdx t : ℝ) - 3 by
    rw [hmprev, Nat.cast_sub (by omega)]; norm_num]
  linarith

private lemma betaStarRatPart_lt_nine_twentyfifths {t : ℕ} (ht : 12 ≤ t) :
    betaStarRatPart t < 9 / 25 := by
  suffices hinv : betaStarRatPart t + 1 / (6 * (stepIdx t : ℝ)) ≤ 9 / 25 by
    have hpos : 0 < 1 / (6 * (stepIdx t : ℝ)) := by
      have : 4 ≤ stepIdx t := by dsimp [stepIdx]; split_ifs <;> omega
      positivity
    linarith
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn18 : 18 ≤ n
    · exact (betaStarRatPart_step_invariant hn18).trans (ih (n - 6) (by omega) (by omega))
    · have hn_le : n ≤ 17 := by omega
      obtain ⟨_, _, _, _, _, h12, h13, h14, h15, h16, h17⟩ := betaStarRatPart_small_eval
      interval_cases n <;> norm_num [stepIdx, h12, h13, h14, h15, h16, h17]

private lemma betaStar_lt_half_of_twelve_le {t : ℕ} (ht : 12 ≤ t) : betaStar t < 1 / 2 := by
  have hrat := betaStarRatPart_lt_nine_twentyfifths ht
  have hf3 : betaStepF3 t ≤ Real.log 2 / (2 : ℝ) ^ 4 :=
    (betaStepF3_le (by omega)).trans <| div_le_div_of_nonneg_left
      (Real.log_nonneg (by norm_num)) (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlog : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [betaStar_eq_ratPart_add t]; linarith

/-- Finite base check for the upper bound on $\beta_t^*$: for all `1 ≤ t ≤ 20`,
`betaStar t < 1 / 2`. -/
theorem betaStar_lt_half_of_le_twenty (t : ℕ) (ht : 1 ≤ t) (ht20 : t ≤ 20) :
    betaStar t < 1 / 2 := by
  by_cases ht12 : 12 ≤ t
  · exact betaStar_lt_half_of_twelve_le ht12
  · have hlog : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := betaStarRatPart_base_eval
    rcases (by omega : t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t ≤ 11)) with rfl | rfl | ⟨ht3, ht11⟩
    · rw [betaStar_eq_ratPart_add 1, h1]
      linarith [(betaStepF3_le (by omega : 1 ≤ 1)).trans_lt
        (by rw [show (1 : ℕ) / 3 = 0 by decide, pow_zero, div_one]; exact hlog)]
    · rw [betaStar_eq_ratPart_add 2, h2]
      linarith [(betaStepF3_le (by omega : 1 ≤ 2)).trans_lt
        (by rw [show (2 : ℕ) / 3 = 0 by decide, pow_zero, div_one]; exact hlog)]
    · obtain ⟨h7, h8, h9, h10, h11, _⟩ := betaStarRatPart_small_eval
      have hrat : betaStarRatPart t ≤ 5 / 16 := by
        interval_cases t <;> norm_num [h3, h4, h5, h6, h7, h8, h9, h10, h11]
      have hf3 : betaStepF3 t < (7 / 10 : ℝ) / 2 := by
        have h := betaStepF3_le (by omega : 1 ≤ t)
        have h1 : Real.log 2 / (2 : ℝ) ^ (t / 3) ≤ Real.log 2 / 2 := by
          simpa using div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ t / 3))
        linarith
      rw [betaStar_eq_ratPart_add t]; linarith

/-- For every `1 ≤ t` (in particular every `2 ≤ t`), `betaStar t < 1 / 2`. -/
theorem betaStar_lt_half {t : ℕ} (ht : 1 ≤ t) : betaStar t < 1 / 2 :=
  if ht20 : t ≤ 20 then betaStar_lt_half_of_le_twenty t ht ht20
  else betaStar_lt_half_of_twelve_le (by omega)

end Papers.arxiv_2406_18480

end
