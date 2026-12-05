module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze,
"Sufficient conditions for solvability of linear Diophantine equations, and Frobenius numbers",
arXiv:2408.17266, https://arxiv.org/abs/2408.17266.
Original paper copyright (c) 2024 Eteri Samsonadze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_17266.Defs
public import Papers.arxiv_2408_17266.PeriodDenumerant
public import Papers.arxiv_2408_17266.FrobeniusFormulas

import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Counterexamples for Source Statement Discrepancies

This module records compiling counterexamples, on genuine positive coprime coefficient tuples
satisfying all standing hypotheses of the paper, for the three statement discrepancies identified
in `Sufficient_conditions_for_solvability.tex` (`arXiv:2408.17266`),
and cross-references the repaired theorems proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.17266».erratum_sum_periodCoeff_lower_index`: for `a = ![2, 3]` and `r = 0`,
  `periodCutoff a 0 = 1`, `periodCoeff a 0 0 = 1`, `periodCoeff a 0 1 = 0`, and
  `tupleLcm a ^ (2 - 1) / (∏ i, a i) = 1`, so summing from `k = 1` gives `0 ≠ 1` whereas summing
  from `k = 0` (`sum_periodCoeff_eq`) gives `1`.
- `Papers.«arxiv-2408.17266».erratum_prop_2_3_side_condition_equivalence`: for `a = ![3, 4, 6]`
  (distinct integers $\ge 3$, `tupleGcd a = 1`, `tupleLcm a = 12`, `∑ i, a i = 13`),
  `(3 - 2) * M - 2 ≤ ∑ i, a i` holds (`10 ≤ 13`), whereas `(3 - 1) * M - ∑ i, a i ≤ M - 2`
  fails (`11 > 10`); the exact equivalence holds with `+ 2` (`sum_ge_add_two_iff_sub_le`), and the
  solvability threshold itself holds unconditionally (`isSolvable_of_gt_pred_mul_sub_sum`).
- `Papers.«arxiv-2408.17266».erratum_two_mul_three_even_b`: for `(k, a, b) = (3, 7, 4)`, the
  coprime tuple `![2 * 3, 7 * 3, 4] = ![6, 21, 4]` has `frobeniusNumber ![6, 21, 4] = 23`, whereas
  selecting `c = min 7 4 = 4` yields `3 * (4 - 2) + 4 * (3 - 1) = 14 ≠ 23`; the corrected formula
  is `frobeniusNumber_two_mul_three` (with specializations `frobeniusNumber_two_mul_three_of_odd`
  and `frobeniusNumber_two_mul_three_of_even_k`).

## Source correspondence

All references are to `Sufficient_conditions_for_solvability.tex`
(`arXiv:2408.17266`, Sections 1–2):

- Section 2, Equation `(2.4)` (`\label{2.6}`, lower summation index `i = 1` vs `i = 0`):
  `erratum_sum_periodCoeff_lower_index`.
- Section 2, Proposition 2.3 (parenthetical equivalence `- 2` vs `+ 2`):
  `erratum_prop_2_3_side_condition_equivalence`.
- Section 1 and Section 2, Proposition 2.11 (three-variable specialization when `a` is odd and `b`
  is even): `erratum_two_mul_three_even_b`.

Detailed notes on each item appear in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17266

/-- Counterexample to the lower index `i = 1` in the period-coefficient sum identity: for
`a = ![2, 3]` (positive coprime, `tupleLcm a = 6`) and `r = 0`, `periodCutoff a 0 = 1`,
`periodCoeff a 0 0 = 1`, `periodCoeff a 0 1 = 0`, and `tupleLcm a ^ (2 - 1) / (∏ i, a i) = 1`, so
`∑ k ∈ Finset.Icc 1 (periodCutoff a 0), periodCoeff a 0 k = 0 ≠ 1`, while summing from `0` gives
`1`. -/
theorem erratum_sum_periodCoeff_lower_index :
    tupleGcd ![2, 3] = 1 ∧
      tupleLcm ![2, 3] = 6 ∧
      periodCutoff ![2, 3] 0 = 1 ∧
      periodCoeff ![2, 3] 0 0 = 1 ∧
      periodCoeff ![2, 3] 0 1 = 0 ∧
      ∑ k ∈ Finset.Icc 1 (periodCutoff ![2, 3] 0), periodCoeff ![2, 3] 0 k ≠
        tupleLcm ![2, 3] ^ (2 - 1) / ∏ i, (![2, 3] : Fin 2 → ℕ) i ∧
      ∑ k ∈ Finset.Iic (periodCutoff ![2, 3] 0), periodCoeff ![2, 3] 0 k =
        tupleLcm ![2, 3] ^ (2 - 1) / ∏ i, (![2, 3] : Fin 2 → ℕ) i := by
  have hgcd : tupleGcd ![2, 3] = 1 := by
    rw [tupleGcd_pair]
    decide
  have hlcm : tupleLcm ![2, 3] = 6 := by
    rw [tupleLcm_pair]
    decide
  have hcut : periodCutoff ![2, 3] 0 = 1 := by
    rw [periodCutoff_def, hlcm]
    have hsum : ∑ i, (![2, 3] : Fin 2 → ℕ) i = 5 := by simp [Fin.sum_univ_two]
    rw [hsum]
  have ha_pos : ∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hc0 : periodCoeff ![2, 3] 0 0 = 1 := by
    rw [periodCoeff_zero_eq_denumerant (by rw [hlcm]; decide)]
    exact denumerant_zero_of_pos ha_pos
  have hc1 : periodCoeff ![2, 3] 0 1 = 0 := by
    have hempty : periodBoxSet ![2, 3] 0 1 = ∅ := by
      ext x
      simp only [mem_periodBoxSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hsum, hbound⟩
      rw [hlcm, Fin.sum_univ_two] at hsum
      have h0 := hbound 0
      have h1 := hbound 1
      rw [hlcm] at h0 h1
      change 2 * x 0 + 3 * x 1 = 0 + 6 * 1 at hsum
      change x 0 ≤ 6 / 2 - 1 at h0
      change x 1 ≤ 6 / 3 - 1 at h1
      omega
    rw [periodCoeff_def, hempty, Set.ncard_empty]
  have hprod : ∏ i, (![2, 3] : Fin 2 → ℕ) i = 6 := by simp [Fin.prod_univ_two]
  have hrhs : tupleLcm ![2, 3] ^ (2 - 1) / ∏ i, (![2, 3] : Fin 2 → ℕ) i = 1 := by
    rw [hlcm, hprod]
    decide
  refine ⟨hgcd, hlcm, hcut, hc0, hc1, ?_, ?_⟩
  · rw [hcut, hrhs]
    simp [hc1]
  · rw [hcut, hrhs]
    have hIic : (Finset.Iic 1 : Finset ℕ) = {0, 1} := by decide
    rw [hIic, Finset.sum_pair (by decide), hc0, hc1]

/-- Counterexample to the equivalence of `∑ a_i ≥ (n - 2) * M - 2` and
`(n - 1) * M - ∑ a_i ≤ M - 2`: for `a = ![3, 4, 6]` (distinct positive integers with
`tupleGcd a = 1`, `tupleLcm a = 12`, and `∑ a_i = 13`), `(3 - 2) * 12 - 2 ≤ 13` holds whereas
`(3 - 1) * 12 - 13 ≤ 12 - 2` fails. -/
theorem erratum_prop_2_3_side_condition_equivalence :
    let a : Fin 3 → ℕ := ![3, 4, 6]
    tupleGcd a = 1 ∧
      tupleLcm a = 12 ∧
      ∑ i, a i = 13 ∧
      ((3 - 2 : ℕ) : ℤ) * tupleLcm a - 2 ≤ ∑ i, (a i : ℤ) ∧
      ¬ (((3 - 1 : ℕ) : ℤ) * tupleLcm a - ∑ i, (a i : ℤ) ≤ (tupleLcm a : ℤ) - 2) := by
  intro a
  have hgcd : tupleGcd a = 1 := by
    apply Nat.dvd_one.mp
    have h0 : tupleGcd a ∣ 3 := tupleGcd_dvd a 0
    have h1 : tupleGcd a ∣ 4 := tupleGcd_dvd a 1
    exact (Nat.dvd_add_iff_right h0).mpr h1
  have hlcm : tupleLcm a = 12 := by
    apply Nat.dvd_antisymm
    · rw [tupleLcm_dvd_iff]
      intro i
      fin_cases i <;> decide
    · have h0 : 3 ∣ tupleLcm a := dvd_tupleLcm a 0
      have h1 : 4 ∣ tupleLcm a := dvd_tupleLcm a 1
      have h2 : 6 ∣ tupleLcm a := dvd_tupleLcm a 2
      have hdvd : Nat.lcm 3 (Nat.lcm 4 6) ∣ tupleLcm a := Nat.lcm_dvd h0 (Nat.lcm_dvd h1 h2)
      rwa [show Nat.lcm 3 (Nat.lcm 4 6) = 12 by decide] at hdvd
  have hsum : ∑ i, a i = 13 := by simp [a, Fin.sum_univ_three]
  have hsum_int : ∑ i, (a i : ℤ) = 13 := by exact_mod_cast hsum
  refine ⟨hgcd, hlcm, hsum, ?_, ?_⟩
  · rw [hlcm, hsum_int]
    norm_num
  · rw [hlcm, hsum_int]
    norm_num

/-- Counterexample to the unconditional three-variable specialization
`g(2k, ak, b) = k(c - 2) + b(k - 1)` with `c = if Even a then b else min a b`: for
`(k, a, b) = (3, 7, 4)`, the positive coprime tuple `![2 * 3, 7 * 3, 4] = ![6, 21, 4]` has
`frobeniusNumber ![6, 21, 4] = 23`, whereas taking `c = min 7 4 = 4` evaluates to `14`. -/
theorem erratum_two_mul_three_even_b :
    tupleGcd ![2 * 3, 7 * 3, 4] = 1 ∧
      frobeniusNumber ![2 * 3, 7 * 3, 4] = 23 ∧
      (3 : ℤ) * (((if Even 7 then 4 else min 7 4 : ℕ) : ℤ) - 2) +
        (4 : ℤ) * ((3 : ℤ) - 1) = 14 ∧
      frobeniusNumber ![2 * 3, 7 * 3, 4] ≠
        (3 : ℤ) * (((if Even 7 then 4 else min 7 4 : ℕ) : ℤ) - 2) +
          (4 : ℤ) * ((3 : ℤ) - 1) := by
  have hcop : tupleGcd ![2 * 3, 7 * 3, 4] = 1 := by
    apply Nat.dvd_one.mp
    have h1 : tupleGcd ![2 * 3, 7 * 3, 4] ∣ 21 := tupleGcd_dvd ![2 * 3, 7 * 3, 4] 1
    have h2 : tupleGcd ![2 * 3, 7 * 3, 4] ∣ 4 := tupleGcd_dvd ![2 * 3, 7 * 3, 4] 2
    exact Nat.dvd_sub h1 (dvd_mul_of_dvd_right h2 5)
  have hval : frobeniusNumber ![2 * 3, 7 * 3, 4] = 23 := by
    have h := frobeniusNumber_two_mul_three (k := 3) (a := 7) (b := 4)
      (by decide) (by decide) (by decide) hcop
    have h7 : ¬ Even 7 := by decide
    have h4 : Even 4 := by decide
    simp only [h7, h4, ↓reduceIte] at h
    norm_num at h
    exact h
  have hlit :
      (3 : ℤ) * (((if Even 7 then 4 else min 7 4 : ℕ) : ℤ) - 2) +
        (4 : ℤ) * ((3 : ℤ) - 1) = 14 := by
    have h7 : ¬ Even 7 := by decide
    simp only [h7, ↓reduceIte]
    norm_num
  refine ⟨hcop, hval, hlit, ?_⟩
  omega

end Papers.arxiv_2408_17266
