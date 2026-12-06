module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2412_07873.GeneratingPolynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Falling-Factorial Moments, Mean, Variance, and Standard Deviation of Lucky Cars

Formalization of the falling-factorial moment identity and the exact mean, variance, and
standard deviation of the number of lucky cars and lucky spots from Steve Butler, Kimberly
Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky cars and lucky spots in
parking functions* (`lucky.tex`, `arXiv:2412.07873v1`, Section 2).

## Main declarations

- `Papers.arxiv_2412_07873.expectation_descFactorial_luckyCars`,
  `Papers.arxiv_2412_07873.expectation_descFactorial_luckySpots`.
- `Papers.arxiv_2412_07873.luckyCarsMean`, `Papers.arxiv_2412_07873.luckyCarsMean_def`,
  `Papers.arxiv_2412_07873.luckySpotsMean`, `Papers.arxiv_2412_07873.luckySpotsMean_def`,
  `Papers.arxiv_2412_07873.luckySpotsMean_eq_luckyCarsMean`,
  `Papers.arxiv_2412_07873.luckyCarsMean_eq`.
- `Papers.arxiv_2412_07873.luckyCarsVariance`,
  `Papers.arxiv_2412_07873.luckyCarsVariance_def`,
  `Papers.arxiv_2412_07873.luckySpotsVariance`,
  `Papers.arxiv_2412_07873.luckySpotsVariance_def`,
  `Papers.arxiv_2412_07873.luckySpotsVariance_eq_luckyCarsVariance`,
  `Papers.arxiv_2412_07873.luckyCarsVariance_eq`,
  `Papers.arxiv_2412_07873.luckyCarsVariance_nonneg`.
- `Papers.arxiv_2412_07873.luckyCarsStdDev`,
  `Papers.arxiv_2412_07873.luckyCarsStdDev_def`,
  `Papers.arxiv_2412_07873.luckyCarsStdDev_eq`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 2, lines 119–140):
- Factorial moments, mean, variance, and standard deviation (lines 119–140):
  `expectation_descFactorial_luckyCars`, `expectation_descFactorial_luckySpots`,
  `luckyCarsMean_eq`, `luckyCarsVariance_eq`, `luckyCarsStdDev_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics Polynomial

/-! ### Factorial moments, mean, variance, and standard deviation -/

section Moments

private theorem descFactorial_cast_eq_prod_range (k ℓ : ℕ) :
    (k.descFactorial ℓ : ℚ) = ∏ r ∈ Finset.range ℓ, ((k : ℚ) - (r : ℚ)) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ]
    by_cases h : k < ℓ
    · have h0 : k.descFactorial ℓ = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
      simp [h0]
    · have hle : ℓ ≤ k := not_lt.mp h
      rw [Nat.cast_mul, Nat.cast_sub hle]
      ring

private theorem sum_descFactorial_luckyCars_eq_eval_iterateDeriv_one (n ℓ : ℕ) :
    (∑ x ∈ parkingFunctions n, ∏ r ∈ Finset.range ℓ, (((luckyCars x).card : ℚ) - (r : ℚ))) =
      (Polynomial.derivative^[ℓ] (luckyCarGenPoly n)).eval 1 := by
  have hder :
      (Polynomial.derivative^[ℓ] (luckyCarGenPoly n)).eval 1 =
        ∑ k ∈ Finset.range (n + 1),
          (luckyCarDistCount n k : ℚ) * ∏ r ∈ Finset.range ℓ, ((k : ℚ) - (r : ℚ)) := by
    rw [luckyCarGenPoly_eq_sum_range, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, eval_mul, eval_C,
      eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, descFactorial_cast_eq_prod_range]
  rw [hder]
  have hmaps : ∀ x ∈ parkingFunctions n, (luckyCars x).card ∈ Finset.range (n + 1) := by
    intro x _
    have hle : (luckyCars x).card ≤ n := by
      simpa using Finset.card_le_univ (luckyCars x)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := parkingFunctions n)
    (t := Finset.range (n + 1)) (g := fun x ↦ (luckyCars x).card) hmaps
    (fun x ↦ ∏ r ∈ Finset.range ℓ, (((luckyCars x).card : ℚ) - (r : ℚ)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∀ x ∈ (parkingFunctions n).filter (fun x ↦ (luckyCars x).card = k),
        (∏ r ∈ Finset.range ℓ, (((luckyCars x).card : ℚ) - (r : ℚ))) =
          ∏ r ∈ Finset.range ℓ, ((k : ℚ) - (r : ℚ)) := fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, luckyCarDistCount_def]

/-- Falling-factorial moment formula for the number of lucky cars: for all `n` and `ℓ`, the `ℓ`-th
falling factorial moment equals `(derivative^[ℓ] (luckyCarGenPoly n)).eval 1` divided by
`(n + 1) ^ (n - 1)`. -/
theorem expectation_descFactorial_luckyCars (n ℓ : ℕ) :
    (∑ x ∈ parkingFunctions n, ∏ r ∈ Finset.range ℓ, (((luckyCars x).card : ℚ) - (r : ℚ))) /
        ((n + 1 : ℚ) ^ (n - 1)) =
      (Polynomial.derivative^[ℓ] (luckyCarGenPoly n)).eval 1 / ((n + 1 : ℚ) ^ (n - 1)) := by
  rw [sum_descFactorial_luckyCars_eq_eval_iterateDeriv_one]

/-- Falling-factorial moment formula for the number of lucky spots. -/
theorem expectation_descFactorial_luckySpots (n ℓ : ℕ) :
    (∑ x ∈ parkingFunctions n, ∏ r ∈ Finset.range ℓ, (((luckySpots x).card : ℚ) - (r : ℚ))) /
        ((n + 1 : ℚ) ^ (n - 1)) =
      (Polynomial.derivative^[ℓ] (luckyCarGenPoly n)).eval 1 / ((n + 1 : ℚ) ^ (n - 1)) := by
  have hsum :
      (∑ x ∈ parkingFunctions n, ∏ r ∈ Finset.range ℓ, (((luckySpots x).card : ℚ) - (r : ℚ))) =
        ∑ x ∈ parkingFunctions n, ∏ r ∈ Finset.range ℓ, (((luckyCars x).card : ℚ) - (r : ℚ)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [card_luckyCars_eq_card_luckySpots]
  rw [hsum, sum_descFactorial_luckyCars_eq_eval_iterateDeriv_one]

/-- The expected number of lucky cars across all parking functions of length `n`. -/
@[nolint defsWithUnderscore]
def luckyCarsMean (n : ℕ) : ℚ :=
  (∑ x ∈ parkingFunctions n, ((luckyCars x).card : ℚ)) / ((parkingFunctions n).card : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCarsMean`. -/
theorem luckyCarsMean_def (n : ℕ) :
    luckyCarsMean n =
      (∑ x ∈ parkingFunctions n, ((luckyCars x).card : ℚ)) / ((parkingFunctions n).card : ℚ) := by
  rw [luckyCarsMean]

/-- The expected number of lucky spots across all parking functions of length `n`. -/
@[nolint defsWithUnderscore]
def luckySpotsMean (n : ℕ) : ℚ :=
  (∑ x ∈ parkingFunctions n, ((luckySpots x).card : ℚ)) / ((parkingFunctions n).card : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckySpotsMean`. -/
theorem luckySpotsMean_def (n : ℕ) :
    luckySpotsMean n =
      (∑ x ∈ parkingFunctions n, ((luckySpots x).card : ℚ)) / ((parkingFunctions n).card : ℚ) := by
  rw [luckySpotsMean]

/-- The expected number of lucky spots equals the expected number of lucky cars. -/
theorem luckySpotsMean_eq_luckyCarsMean (n : ℕ) :
    luckySpotsMean n = luckyCarsMean n := by
  simp only [luckySpotsMean_def, luckyCarsMean_def, card_luckyCars_eq_card_luckySpots]

/-- The variance of the number of lucky cars across all parking functions of length `n`. -/
@[nolint defsWithUnderscore]
def luckyCarsVariance (n : ℕ) : ℚ :=
  (∑ x ∈ parkingFunctions n, ((luckyCars x).card : ℚ) ^ 2) / ((parkingFunctions n).card : ℚ) -
    luckyCarsMean n ^ 2

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCarsVariance`. -/
theorem luckyCarsVariance_def (n : ℕ) :
    luckyCarsVariance n =
      (∑ x ∈ parkingFunctions n, ((luckyCars x).card : ℚ) ^ 2) / ((parkingFunctions n).card : ℚ) -
        luckyCarsMean n ^ 2 := by
  rw [luckyCarsVariance]

/-- The variance of the number of lucky spots across all parking functions of length `n`. -/
@[nolint defsWithUnderscore]
def luckySpotsVariance (n : ℕ) : ℚ :=
  (∑ x ∈ parkingFunctions n, ((luckySpots x).card : ℚ) ^ 2) / ((parkingFunctions n).card : ℚ) -
    luckySpotsMean n ^ 2

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckySpotsVariance`. -/
theorem luckySpotsVariance_def (n : ℕ) :
    luckySpotsVariance n =
      (∑ x ∈ parkingFunctions n, ((luckySpots x).card : ℚ) ^ 2) / ((parkingFunctions n).card : ℚ) -
        luckySpotsMean n ^ 2 := by
  rw [luckySpotsVariance]

/-- The variance of the number of lucky spots equals the variance of the number of lucky cars. -/
theorem luckySpotsVariance_eq_luckyCarsVariance (n : ℕ) :
    luckySpotsVariance n = luckyCarsVariance n := by
  simp only [luckySpotsVariance_def, luckyCarsVariance_def, luckySpotsMean_eq_luckyCarsMean,
    card_luckyCars_eq_card_luckySpots]

private theorem sum_range_id_rat (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_sq_rat (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℚ) ^ 2 =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_weights_eq (n : ℕ) :
    ∑ a : Fin n, ((n : ℚ) + 1 - (a.1 : ℚ)) = (n : ℚ) * ((n : ℚ) + 3) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (n : ℚ) + 1 - (k : ℚ)), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_id_rat]
  ring

private theorem sum_weights_sq_eq (n : ℕ) :
    ∑ a : Fin n, ((n : ℚ) + 1 - (a.1 : ℚ)) ^ 2 =
      (n : ℚ) * (2 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 13) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((n : ℚ) + 1 - (k : ℚ)) ^ 2)]
  have hexp : ∀ k ∈ Finset.range n, ((n : ℚ) + 1 - (k : ℚ)) ^ 2 =
      ((n : ℚ) + 1) ^ 2 - 2 * ((n : ℚ) + 1) * (k : ℚ) + (k : ℚ) ^ 2 := fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    sum_range_id_rat, sum_range_sq_rat]
  ring

private theorem eval_one_deriv_luckyCarGenPoly {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.derivative (luckyCarGenPoly n)).eval 1 =
      (n + 1 : ℚ) ^ (n - 1) * ((n : ℚ) * ((n : ℚ) + 3) / (2 * ((n : ℚ) + 1))) := by
  let p : Fin n → ℚ[X] :=
    fun i ↦ Polynomial.C ((n : ℚ) + 1 - (i.1 : ℚ)) * Polynomial.X + Polynomial.C (i.1 : ℚ)
  have hpeval : ∀ i : Fin n, (p i).eval 1 = (n + 1 : ℚ) := fun i ↦ by
    simp only [p, eval_add, eval_mul, eval_C, eval_X, mul_one]
    ring
  have hpder : ∀ i : Fin n, Polynomial.derivative (p i) =
      Polynomial.C ((n : ℚ) + 1 - (i.1 : ℚ)) := fun i ↦ by
    simp only [p, derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero]
  rw [luckyCarGenPoly_def, derivative_C_mul, derivative_prod_finset, eval_mul, eval_C,
    eval_finsetSum]
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      ((∏ b ∈ Finset.univ.erase a, p b) * Polynomial.derivative (p a)).eval 1 =
        (n + 1 : ℚ) ^ (n - 1) * ((n : ℚ) + 1 - (a.1 : ℚ)) := by
    intro a _
    rw [hpder a, eval_mul, eval_prod, eval_C]
    have hconst : ∀ b ∈ (Finset.univ : Finset (Fin n)).erase a, (p b).eval 1 = (n + 1 : ℚ) :=
      fun b _ ↦ hpeval b
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_weights_eq]
  have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]

private theorem eval_one_deriv2_luckyCarGenPoly {n : ℕ} (hn : 2 ≤ n) :
    (Polynomial.derivative^[2] (luckyCarGenPoly n)).eval 1 =
      (n + 1 : ℚ) ^ (n - 1) *
        (((((n : ℚ) * ((n : ℚ) + 3) / 2) ^ 2) -
          ∑ a : Fin n, ((n : ℚ) + 1 - (a.1 : ℚ)) ^ 2) / ((n : ℚ) + 1) ^ 2) := by
  let p : Fin n → ℚ[X] :=
    fun i ↦ Polynomial.C ((n : ℚ) + 1 - (i.1 : ℚ)) * Polynomial.X + Polynomial.C (i.1 : ℚ)
  let w : Fin n → ℚ := fun i ↦ (n : ℚ) + 1 - (i.1 : ℚ)
  have hpeval : ∀ i : Fin n, (p i).eval 1 = (n + 1 : ℚ) := fun i ↦ by
    simp only [p, eval_add, eval_mul, eval_C, eval_X, mul_one]
    ring
  have hpder : ∀ i : Fin n, Polynomial.derivative (p i) = Polynomial.C (w i) := fun i ↦ by
    simp only [p, w, derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero]
  have hder2 : Polynomial.derivative^[2] (luckyCarGenPoly n) =
      Polynomial.C ((n + 1 : ℚ)⁻¹) *
        ∑ a : Fin n,
          (∑ c ∈ (Finset.univ : Finset (Fin n)).erase a,
            (∏ b ∈ (Finset.univ.erase a).erase c, p b) * Polynomial.C (w c)) *
          Polynomial.C (w a) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, luckyCarGenPoly_def,
      derivative_C_mul, derivative_prod_finset, derivative_C_mul, derivative_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hpder a, derivative_mul, derivative_C, mul_zero, add_zero, derivative_prod_finset]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hpder c]
  rw [hder2, eval_mul, eval_C, eval_finsetSum]
  have houter : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      (((∑ c ∈ (Finset.univ : Finset (Fin n)).erase a,
          (∏ b ∈ (Finset.univ.erase a).erase c, p b) * Polynomial.C (w c)) *
        Polynomial.C (w a)).eval 1) =
        (n + 1 : ℚ) ^ (n - 2) * ((∑ c ∈ (Finset.univ : Finset (Fin n)).erase a, w c) * w a) := by
    intro a _
    rw [eval_mul, eval_C, eval_finsetSum]
    have hinner : ∀ c ∈ (Finset.univ : Finset (Fin n)).erase a,
        ((∏ b ∈ (Finset.univ.erase a).erase c, p b) * Polynomial.C (w c)).eval 1 =
          (n + 1 : ℚ) ^ (n - 2) * w c := by
      intro c hc
      rw [eval_mul, eval_C, eval_prod]
      have hconst : ∀ b ∈ (Finset.univ.erase a).erase c, (p b).eval 1 = (n + 1 : ℚ) :=
        fun b _ ↦ hpeval b
      have hcard2 : ((Finset.univ.erase a).erase c).card = n - 2 := by
        rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard2]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl houter, ← Finset.mul_sum]
  have hdiag :
      ∑ a : Fin n, (∑ c ∈ (Finset.univ : Finset (Fin n)).erase a, w c) * w a =
        ((∑ a : Fin n, w a) ^ 2) - ∑ a : Fin n, w a ^ 2 := by
    have hsplit : ∀ a : Fin n,
        ∑ c ∈ (Finset.univ : Finset (Fin n)).erase a, w c = (∑ c : Fin n, w c) - w a := by
      intro a
      rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ a)]
      ring
    simp only [hsplit, sub_mul, Finset.sum_sub_distrib, ← sq]
    rw [← Finset.mul_sum, sq]
  rw [hdiag, show (∑ a : Fin n, w a) = (n : ℚ) * ((n : ℚ) + 3) / 2 from sum_weights_eq n]
  have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hpow : (n + 1 : ℚ) ^ (n - 1) = (n + 1 : ℚ) * (n + 1 : ℚ) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
    rw [pow_succ']
  rw [hpow]
  field_simp [hne]
  ring

/-- Exact closed-form expected number of lucky cars (and lucky spots) for parking functions of
length `n`: `n * (n + 3) / (2 * (n + 1))`. -/
theorem luckyCarsMean_eq (n : ℕ) :
    luckyCarsMean n = (n : ℚ) * ((n : ℚ) + 3) / (2 * ((n : ℚ) + 1)) := by
  rw [luckyCarsMean_def, card_parkingFunctions]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hall : ∀ x ∈ parkingFunctions 0, (luckyCars x).card = 0 := fun x _ ↦
      Nat.eq_zero_of_le_zero (by simpa using Finset.card_le_univ (luckyCars x))
    rw [Finset.sum_eq_zero fun x hx ↦ by rw [hall x hx]; rfl]
    norm_num
  · have hmom := expectation_descFactorial_luckyCars n 1
    simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero,
      Function.iterate_one] at hmom
    push_cast
    rw [hmom, eval_one_deriv_luckyCarGenPoly hn]
    have hpow_ne : (n + 1 : ℚ) ^ (n - 1) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
    rw [mul_div_cancel_left₀ _ hpow_ne]

/-- Exact closed-form variance of the number of lucky cars (and lucky spots) for parking
functions of length `n`: `(n - 1) * n * (n + 4) / (6 * (n + 1) ^ 2)`. -/
theorem luckyCarsVariance_eq (n : ℕ) :
    luckyCarsVariance n =
      ((n : ℚ) - 1) * (n : ℚ) * ((n : ℚ) + 4) / (6 * ((n : ℚ) + 1) ^ 2) := by
  rcases n with _ | _ | m
  · rw [luckyCarsVariance_def, luckyCarsMean_eq]
    have hall : ∀ x ∈ parkingFunctions 0, (luckyCars x).card = 0 := fun x _ ↦
      Nat.eq_zero_of_le_zero (by simpa using Finset.card_le_univ (luckyCars x))
    rw [Finset.sum_eq_zero fun x hx ↦ by rw [hall x hx]; norm_num]
    norm_num
  · rw [luckyCarsVariance_def, luckyCarsMean_eq]
    have hall : ∀ x ∈ parkingFunctions 1, (luckyCars x).card = 1 := fun x _ ↦ by
      have hle : (luckyCars x).card ≤ 1 := by simpa using Finset.card_le_univ (luckyCars x)
      have hpos : 0 < (luckyCars x).card :=
        Finset.card_pos.mpr ⟨0, mem_luckyCars.mpr (isLuckyCar_of_val_eq_zero x rfl)⟩
      omega
    have hsum : (∑ x ∈ parkingFunctions 1, ((luckyCars x).card : ℚ) ^ 2) =
        ((parkingFunctions 1).card : ℚ) := by
      have hterm : ∀ x ∈ parkingFunctions 1, ((luckyCars x).card : ℚ) ^ 2 = 1 :=
        fun x hx ↦ by rw [hall x hx]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, card_parkingFunctions]
    norm_num
  · set k := m + 2 with hk_def
    have hk2 : 2 ≤ k := by omega
    rw [luckyCarsVariance_def, luckyCarsMean_eq, card_parkingFunctions]
    have hmom2 := sum_descFactorial_luckyCars_eq_eval_iterateDeriv_one k 2
    have hdesc :
        (∑ x ∈ parkingFunctions k,
            ∏ r ∈ Finset.range 2, (((luckyCars x).card : ℚ) - (r : ℚ))) =
          (∑ x ∈ parkingFunctions k, ((luckyCars x).card : ℚ) ^ 2) -
            ∑ x ∈ parkingFunctions k, ((luckyCars x).card : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      ring
    have hmean_sum :
        (∑ x ∈ parkingFunctions k, ((luckyCars x).card : ℚ)) =
          (k + 1 : ℚ) ^ (k - 1) * ((k : ℚ) * ((k : ℚ) + 3) / (2 * ((k : ℚ) + 1))) := by
      have hm1 := sum_descFactorial_luckyCars_eq_eval_iterateDeriv_one k 1
      simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero,
        Function.iterate_one] at hm1
      rw [hm1, eval_one_deriv_luckyCarGenPoly (by omega)]
    have hsq_sum :
        (∑ x ∈ parkingFunctions k, ((luckyCars x).card : ℚ) ^ 2) =
          (Polynomial.derivative^[2] (luckyCarGenPoly k)).eval 1 +
            (k + 1 : ℚ) ^ (k - 1) * ((k : ℚ) * ((k : ℚ) + 3) / (2 * ((k : ℚ) + 1))) := by
      linarith [hmom2, hdesc, hmean_sum]
    have hcast_pow : (((k + 1) ^ (k - 1) : ℕ) : ℚ) = (k + 1 : ℚ) ^ (k - 1) := by push_cast; rfl
    rw [hcast_pow, hsq_sum, eval_one_deriv2_luckyCarGenPoly hk2, sum_weights_sq_eq]
    have hne : (k + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hpow_ne : (k + 1 : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne
    field_simp [hne, hpow_ne]
    ring

/-- The variance of the number of lucky cars is always nonnegative. -/
theorem luckyCarsVariance_nonneg (n : ℕ) : 0 ≤ luckyCarsVariance n := by
  rw [luckyCarsVariance_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (0 : ℚ) ≤ (n : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
    positivity

/-- The standard deviation of the number of lucky cars across all parking functions of length
`n`. -/
@[nolint defsWithUnderscore]
noncomputable def luckyCarsStdDev (n : ℕ) : ℝ :=
  Real.sqrt (luckyCarsVariance n : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCarsStdDev`. -/
theorem luckyCarsStdDev_def (n : ℕ) :
    luckyCarsStdDev n = Real.sqrt (luckyCarsVariance n : ℝ) := by
  rw [luckyCarsStdDev]

/-- Exact closed-form standard deviation of the number of lucky cars:
`√((n - 1) * n * (n + 4) / (6 * (n + 1) ^ 2))`. -/
theorem luckyCarsStdDev_eq (n : ℕ) :
    luckyCarsStdDev n =
      Real.sqrt (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 4) / (6 * ((n : ℝ) + 1) ^ 2)) := by
  rw [luckyCarsStdDev_def, luckyCarsVariance_eq]
  push_cast
  rfl

end Moments

end Papers.arxiv_2412_07873
