module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12152.LogExpBounds

import PaperLib.Analysis.SpecialFunctions.StirlingBinet

/-!
# Factorial and Stirling Refinement Bounds

This module formalizes Robbins's two-sided factorial bounds, the two-term Binet–Stirling lower
bound, and the localized factorial ratio bounds from Section 5 (`section5.tex`) of Jonatan
Gomez, *On the Stieltjes Approximation Error to the
Logarithmic Integral* (`arXiv:2406.12152v4`), under standard Lean axioms. It also publicly
re-exports the logarithmic and exponential auxiliary bounds from
`Papers.arxiv_2406_12152.LogExpBounds`.

## Main declarations

* `stirling_robbins_factorial_bounds`, `stirling_binet_two_term_lt_factorial`:
  Robbins's two-sided factorial bounds and the stricter two-term Binet lower bound for `1 ≤ n`.
* `factorial_div_pow_mul_exp_bounds`: explicit two-sided bounds on
  `n! / (n + α) ^ (n + 1) * exp (n + α)` (`1 ≤ n`, `0 ≤ α ≤ 1`).

## Source correspondence

* Section 5 (`section5.tex`):
  * Proposition `\label{prop:n_(n+a)}` (`\label{eq:stirling_refinement_formula}`, lines 80–85) →
    `factorial_div_pow_mul_exp_bounds` (invoking Robbins's bounds
    `stirling_robbins_factorial_bounds`, supplemented by `stirling_binet_two_term_lt_factorial`,
    and combining with `div_rpow_add_half_bounds` from `LogExpBounds`).
-/

public section

namespace Papers.arxiv_2406_12152

open Real

/-- Two-sided Robbins factorial inequality for `1 ≤ n`. -/
theorem stirling_robbins_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    √(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ) + 1)) <
      (n.factorial : ℝ) ∧
    (n.factorial : ℝ) <
      √(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ))) :=
  ⟨stirling_robbins_lt_factorial hn, factorial_lt_stirling_robbins hn⟩

/-- Two-term Binet–Stirling lower bound for `n!` (`1 ≤ n`), strictly sharper than Robbins's
rational exponent `1 / (12 * n + 1)`. -/
theorem stirling_binet_two_term_lt_factorial {n : ℕ} (hn : 1 ≤ n) :
    √(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n *
      exp (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)) < (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 := neg_one_pow_mul_binetMu_sub_sum_pos hn_pos 2
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, hb4] at h2
  norm_num at h2
  have hmu : 1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) < robbinsRem n := by
    rw [robbinsRem_eq_binetMu hn]
    have heq : 1 / 6 / (2 * (n : ℝ)) + -(1 / 30) / (12 * (n : ℝ) ^ 3) =
        1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) := by ring
    linarith
  rw [robbinsRem_def] at hmu
  have hexp := exp_lt_exp.mpr (show (n : ℝ) * log n - n + log (2 * π * n) / 2 +
      (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)) < log (n.factorial : ℝ) by linarith)
  have h1 : exp (log (2 * π * n) / 2) = √(2 * π * n) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by positivity)]
    ring_nf
  have h2_eq : exp ((n : ℝ) * log n - n) = ((n : ℝ) / exp 1) ^ n := by
    rw [show (n : ℝ) * log n - n = (n : ℕ) * (log n - 1) by ring, exp_nat_mul, exp_sub,
      exp_log hn_pos]
  rw [exp_add, exp_add, h1, h2_eq, exp_log hfac_pos] at hexp
  calc
    √(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n *
        exp (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3))
      = ((n : ℝ) / exp 1) ^ n * √(2 * π * (n : ℝ)) *
          exp (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)) := by ring
    _ < (n.factorial : ℝ) := hexp

/-- Explicit two-sided bounds on `n! / (n + α) ^ (n + 1) * exp (n + α)` for `1 ≤ n` and
`0 ≤ α ≤ 1`. -/
theorem factorial_div_pow_mul_exp_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    √(2 * π) * exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) -
      α * (1 - α) / (4 * (n : ℝ))) / √((n : ℝ) + α) <
      (n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) ∧
    (n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) <
      √(2 * π) * exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) / √((n : ℝ) + α) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) + α := by linarith
  have hsna_pos : 0 < √((n : ℝ) + α) := sqrt_pos.mpr hna_pos
  have hdiv_pos : 0 < (n : ℝ) / ((n : ℝ) + α) := div_pos hn_pos hna_pos
  obtain ⟨hrob_lt, hlt_rob⟩ := stirling_robbins_factorial_bounds hn
  obtain ⟨hrpow_low, hrpow_upp⟩ := div_rpow_add_half_bounds hn hα0 hα1
  -- Rewrite the Stirling main factor after dividing by `(n + α)^(n + 1)` and multiplying by
  -- `exp (n + α)`
  have hmain : ∀ c : ℝ,
      (√(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n * exp c) / ((n : ℝ) + α) ^ (n + 1) *
        exp ((n : ℝ) + α) =
      √(2 * π) * (((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) * exp (c + α)) /
        √((n : ℝ) + α) := by
    intro c
    have hexpn : (exp 1) ^ n = exp (n : ℝ) := by
      rw [← exp_nat_mul, mul_one]
    have hrpow_split : ((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) =
        ((n : ℝ) ^ n / ((n : ℝ) + α) ^ n) * (√(n : ℝ) / √((n : ℝ) + α)) := by
      rw [rpow_add hdiv_pos, rpow_natCast, div_pow, ← sqrt_eq_rpow,
        sqrt_div hn_pos.le]
    have hsq_na : √((n : ℝ) + α) * √((n : ℝ) + α) = (n : ℝ) + α := mul_self_sqrt hna_pos.le
    rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), div_pow, hexpn, exp_add (n : ℝ) α,
      exp_add c α, hrpow_split, pow_succ ((n : ℝ) + α) n]
    have hexpn_ne : exp (n : ℝ) ≠ 0 := (exp_pos _).ne'
    have hpown_ne : ((n : ℝ) + α) ^ n ≠ 0 := pow_ne_zero n hna_pos.ne'
    calc
      (√(2 * π) * √(n : ℝ) * ((n : ℝ) ^ n / exp (n : ℝ)) * exp c) /
          (((n : ℝ) + α) ^ n * ((n : ℝ) + α)) * (exp (n : ℝ) * exp α)
        = (√(2 * π) * √(n : ℝ) * ((n : ℝ) ^ n / exp (n : ℝ)) * exp c) /
            (((n : ℝ) + α) ^ n * (√((n : ℝ) + α) * √((n : ℝ) + α))) *
            (exp (n : ℝ) * exp α) := by rw [hsq_na]
      _ = √(2 * π) * (((n : ℝ) ^ n / ((n : ℝ) + α) ^ n * (√(n : ℝ) / √((n : ℝ) + α))) *
            (exp c * exp α)) / √((n : ℝ) + α) := by
          field_simp [hexpn_ne, hpown_ne, hsna_pos.ne']
  constructor
  · have hstep1 : (√(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ) + 1))) /
        ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) <
        (n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) := by
      gcongr
    rw [hmain] at hstep1
    have hstep2 : √(2 * π) * exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) -
        α * (1 - α) / (4 * (n : ℝ))) / √((n : ℝ) + α) ≤
        √(2 * π) * (((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) *
          exp (1 / (12 * (n : ℝ) + 1) + α)) / √((n : ℝ) + α) := by
      have hexp_eq : exp (1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) -
          α * (1 - α) / (4 * (n : ℝ))) =
          exp (-α - α * (1 - α) / (4 * (n : ℝ)) - 1 / (16 * (n : ℝ))) *
            exp (1 / (12 * (n : ℝ) + 1) + α) := by
        rw [← exp_add]
        congr 1
        ring
      rw [hexp_eq]
      gcongr
    exact hstep2.trans_lt hstep1
  · have hstep1 : (n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) <
        (√(2 * π * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ)))) /
          ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α) := by
      gcongr
    rw [hmain] at hstep1
    have hstep2 : √(2 * π) * (((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) *
        exp (1 / (12 * (n : ℝ)) + α)) / √((n : ℝ) + α) ≤
        √(2 * π) * exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) /
          √((n : ℝ) + α) := by
      have hexp_eq : exp (1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ))) =
          exp (-α - α * (1 - α) / (4 * (n : ℝ))) * exp (1 / (12 * (n : ℝ)) + α) := by
        rw [← exp_add]
        congr 1
        ring
      rw [hexp_eq]
      gcongr
    exact hstep1.trans_le hstep2

end Papers.arxiv_2406_12152
end
