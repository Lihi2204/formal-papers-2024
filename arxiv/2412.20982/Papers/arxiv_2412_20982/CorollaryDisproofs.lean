module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.MinPercolatingLower
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Refutations of Theorem `\label{thm: min-set}` (`(8)–(11)`) and Non-Vacuity Witnesses

This module formalizes direct negations of the four published asymptotic lower bounds in
Theorem `\label{thm: min-set}` (`main.tex`, L254–264, Equations `(8)–(11)`, proved at L1322–1334)
of `arXiv:2412.20982v4`, proves via `counterexample_cor25_with_pow_l` that Equation `(8)`
(`\label{eq:k=2}`, `main.tex:258`, with `2^{\sqrt{2 c r^ℓ}}`) fails for `2 ≤ r < 2^n` when
`r ≤ (n^2 / (2 c))^{1/ℓ}` is omitted, and provides unconditional standing-hypothesis non-vacuity
witnesses for Lemma `\label{lemma: lower bound}` (`lemma_lower_bound`, `main.tex` L1296–1320)
and `repaired_corollary_part25`–`repaired_corollary_part28`.

## Main declarations

* `Papers.arxiv_2412_20982.disproof_thm_min_set_part8`:
  formal negation of Theorem `\label{thm: min-set}` Equation `(8)`.
* `Papers.arxiv_2412_20982.disproof_thm_min_set_part9`:
  formal negation of Theorem `\label{thm: min-set}` Equation `(9)`.
* `Papers.arxiv_2412_20982.disproof_thm_min_set_part10`:
  formal negation of Theorem `\label{thm: min-set}` Equation `(10)`.
* `Papers.arxiv_2412_20982.disproof_thm_min_set_part11`:
  formal negation of Theorem `\label{thm: min-set}` Equation `(11)`.
* `Papers.arxiv_2412_20982.counterexample_cor25_with_pow_l`: unbounded counterexample family
  showing Equation `(8)` (`2^{\sqrt{2 c r^ℓ}}`) fails when `r ≤ (n^2 / (2 c))^{1/ℓ}` is omitted.
* `Papers.arxiv_2412_20982.nonvacuity_lemma_lower_bound`: unconditional non-degenerate
  joint-hypothesis non-vacuity witness for Lemma `\label{lemma: lower bound}`.
* `Papers.arxiv_2412_20982.nonvacuity_repaired_corollary_part25`–`...28`:
  non-vacuity witnesses for `repaired_corollary_part25`–`repaired_corollary_part28`.
-/

public section

namespace Papers.arxiv_2412_20982

/-! ### Counterexample to Equation `(8)` -/

private lemma pow_five_lt_two_pow : ∀ n : ℕ, 23 ≤ n → n ^ 5 < 2 ^ n
  | 0, h => absurd h (by decide)
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h23 | hgt
    · have : n = 22 := by omega
      subst this; decide
    · have ih := pow_five_lt_two_pow n (by omega)
      have h1 : 5 * n + 1 ≤ n ^ 2 := by nlinarith
      have h2 : 11 * n ^ 2 ≤ n ^ 3 :=
        (Nat.mul_le_mul_right (n ^ 2) (by omega)).trans_eq (pow_succ' n 2).symm
      have h3 : 11 * n ^ 3 ≤ n ^ 4 :=
        (Nat.mul_le_mul_right (n ^ 3) (by omega)).trans_eq (pow_succ' n 3).symm
      have h4 : 6 * n ^ 4 ≤ n ^ 5 :=
        (Nat.mul_le_mul_right (n ^ 4) (by omega)).trans_eq (pow_succ' n 4).symm
      have hpow5 : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by nlinarith
      exact hpow5.trans_lt
        ((Nat.mul_lt_mul_of_pos_left ih (by decide)).trans_eq (pow_succ' 2 n).symm)

/-- Unbounded counterexample family (`k = 2`, `c = ℓ = δ = 1/2`, `n = max N 23`, `r = n^5 < 2^n`)
showing that Equation `(8)` (`\label{eq:k=2}`, `main.tex:258`, with `2^{\sqrt{2 c r^ℓ}}`) fails
without the upper cutoff `r ≤ (n^2 / (2 c))^{1/ℓ}`. -/
theorem counterexample_cor25_with_pow_l :
    ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ,
      2 ≤ r ∧
      r < 2 ^ n ∧
      (n : ℝ) ^ ((2 : ℝ) / (2 - (1 / 2 : ℝ))) *
        (Real.sqrt (2 * (1 / 2 : ℝ)) / (2 * (1 - (1 / 2 : ℝ)))) ^
          ((2 : ℝ) / (2 - (1 / 2 : ℝ))) ≤ (r : ℝ) ∧
      ¬ ((1 / 2 : ℝ) * (2 : ℝ) ^ (Real.sqrt (2 * (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ))) ≤
        ((qnkGraph n 2).neighborPercolationNum r : ℝ)) := by
  intro N
  let n := max N 23
  have hn23 : 23 ≤ n := le_max_right N 23
  have hr2 : 2 ≤ n ^ 5 := by
    calc
      2 ≤ n := by omega
      _ ≤ n ^ 5 := Nat.le_self_pow (by decide) n
  refine ⟨n, le_max_left N 23, n ^ 5, hr2, pow_five_lt_two_pow n hn23, ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hcoeff : Real.sqrt (2 * (1 / 2 : ℝ)) / (2 * (1 - (1 / 2 : ℝ))) = 1 := by norm_num
    rw [hcoeff, Real.one_rpow, mul_one]
    calc
      (n : ℝ) ^ ((2 : ℝ) / (2 - (1 / 2 : ℝ))) ≤ (n : ℝ) ^ (5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = ((n ^ 5 : ℕ) : ℝ) := by norm_cast
  · set x : ℝ := Real.sqrt (2 * (1 / 2 : ℝ) * ((n ^ 5 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = ((n ^ 5 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [x] using Real.sq_sqrt (by positivity)
    have hx4 : x ^ 4 = ((n ^ 5 : ℕ) : ℝ) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hnat45 : (n + 1) ^ 4 < n ^ 5 := by
      have h1 : (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      have h3 : 16 * n ^ 4 < n * n ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      exact (h1.trans_eq h2).trans_lt (h3.trans_eq (pow_succ' n 4).symm)
    have hn1_lt_x : (n : ℝ) + 1 < x := by
      by_contra hle
      push Not at hle
      have hpow_le : x ^ 4 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ hx_nonneg hle 4
      have hpow_lt : ((n : ℝ) + 1) ^ 4 < x ^ 4 := by rw [hx4]; exact_mod_cast hnat45
      linarith
    have hpow2_lt : (2 : ℝ) ^ ((n : ℝ) + 1) < (2 : ℝ) ^ x :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn1_lt_x
    have hpow2_eq : (2 : ℝ) ^ ((n : ℝ) + 1) = 2 * (2 : ℝ) ^ n := by
      rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, pow_succ']
    have hnum_le : ((qnkGraph n 2).neighborPercolationNum (n ^ 5) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast neighborPercolationNum_qnk_le_two_pow n 2 (n ^ 5)
    linarith

/-! ### Direct refutations of Theorem `\label{thm: min-set}` (`(8)–(11)`) -/

/-- Formal refutation of Theorem `\label{thm: min-set}` Equation `(8)` (`\label{eq:k=2}`,
`main.tex:258`) under all standing hypotheses. -/
theorem disproof_thm_min_set_part8 :
    ¬ (∀ {c l δ : ℝ}, 0 < c → c < 1 → 0 < l → l < 1 → 0 < δ → δ < 1 →
      ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n → 2 ≤ r → r < 2 ^ n →
        (n : ℝ) ^ ((2 : ℝ) / (2 - l)) *
          (Real.sqrt (2 * c) / (2 * (1 - c))) ^ ((2 : ℝ) / (2 - l)) ≤ (r : ℝ) →
        δ * (2 : ℝ) ^ (Real.sqrt (2 * c * (r : ℝ) ^ l)) ≤
          ((qnkGraph n 2).neighborPercolationNum r : ℝ)) := by
  intro h
  obtain ⟨N, hN⟩ := h (c := 1 / 2) (l := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n, hn, r, hr_ge2, hr2, hr_lo, hnot⟩ := counterexample_cor25_with_pow_l N
  exact hnot (hN hn hr_ge2 hr2 hr_lo)

/-- Formal refutation of Theorem `\label{thm: min-set}` Equation `(9)` (`\label{eq: k=2,l=1}`,
`main.tex:259`) under all standing hypotheses. -/
theorem disproof_thm_min_set_part9 :
    ¬ (∀ {c δ : ℝ}, 0 < c → c < 1 → 0 < δ → δ < 1 →
      ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n → 2 ≤ r → r < 2 ^ n →
        (n : ℝ) ^ 2 / (Real.sqrt (2 * c) + (1 - c) / Real.sqrt (2 * c)) ^ 2 ≤ (r : ℝ) →
        δ * (2 : ℝ) ^ (Real.sqrt (2 * c * (r : ℝ))) ≤
          ((qnkGraph n 2).neighborPercolationNum r : ℝ)) := by
  intro h
  obtain ⟨N, hN⟩ := h (c := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n, hn, r, hr_ge2, hr2, hr_lo, hnot⟩ := counterexample_cor26 N
  exact hnot (hN hn hr_ge2 hr2 hr_lo)

/-- Formal refutation of Theorem `\label{thm: min-set}` Equation `(10)` (`\label{eq: k>=3,l<1}`,
`main.tex:260`) under all standing hypotheses. -/
theorem disproof_thm_min_set_part10 :
    ¬ (∀ {k : ℕ} {c l δ : ℝ}, 3 ≤ k → 0 < c → c < 1 → 0 < l → l < 1 → 0 < δ → δ < 1 →
      ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n → 2 ≤ r → r < 2 ^ n →
        (n : ℝ) ^ (((k : ℝ) * ((k : ℝ) - 1)) / ((k : ℝ) - l)) *
          (Real.exp 1 / ((k : ℝ) - 1)) ^
            ((((k : ℝ) - 1) * (k : ℝ)) / ((k : ℝ) - l)) *
          (c / 2) ^ (((k : ℝ) / ((k : ℝ) * ((k : ℝ) - l))) * (1 / (1 - c))) ≤ (r : ℝ) →
        δ * Real.exp ((r : ℝ) ^ (l / (k : ℝ)) *
            ((k : ℝ) / Real.exp 1) * ((c / (k : ℝ)) ^ ((k : ℝ)⁻¹))) ≤
          ((qnkGraph n k).neighborPercolationNum r : ℝ)) := by
  intro h
  obtain ⟨N, hN⟩ := h (k := 3) (c := 1 / 2) (l := 1 / 2) (δ := 1 / 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n, hn, r, hr_ge2, hr2, hr_lo, hnot⟩ := counterexample_cor27 N
  exact hnot (hN hn hr_ge2 hr2 (by simpa using hr_lo))

/-- Formal refutation of Theorem `\label{thm: min-set}` Equation `(11)` (`\label{eq: k>=3}`,
`main.tex:261`) under all standing hypotheses. -/
theorem disproof_thm_min_set_part11 :
    ¬ (∀ {k : ℕ} {c δ : ℝ}, 3 ≤ k → 0 < c → c < 1 → 0 < δ → δ < 1 →
      ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n → 2 ≤ r → r < 2 ^ n →
        (n : ℝ) ^ k *
          ((2 / (1 - c)) * (Real.exp 1 / ((k : ℝ) - 1)) ^ (k - 1) *
            (c / 2) ^ ((k : ℝ)⁻¹) * ((k : ℝ) / Real.exp 1)) ^
              ((k : ℝ) / ((k : ℝ) - 1)) ≤ (r : ℝ) →
        δ * Real.exp ((r : ℝ) ^ ((k : ℝ)⁻¹) *
            ((k : ℝ) / Real.exp 1) * ((c / 2) ^ ((k : ℝ)⁻¹))) ≤
          ((qnkGraph n k).neighborPercolationNum r : ℝ)) := by
  intro h
  obtain ⟨N, hN⟩ := h (k := 3) (c := 1 / 2) (δ := 1 / 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n, hn, r, hr_ge2, hr2, hr_lo, hnot⟩ := counterexample_cor28 N
  exact hnot (hN hn hr_ge2 hr2 (by simpa using hr_lo))

/-! ### Non-vacuity witnesses -/

private lemma four_mul_lt_two_pow : ∀ n : ℕ, 6 ≤ n → 4 * n < 2 ^ n
  | 0, h => absurd h (by decide)
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h6 | hgt
    · have : n = 5 := by omega
      subst this; decide
    · have ih := four_mul_lt_two_pow n (by omega)
      rw [pow_succ']; omega

/-- Unconditional standing-hypothesis non-vacuity witness for Lemma `\label{lemma: lower bound}`
(`lemma_lower_bound`, `main.tex:1296–1300`; `k = 2`, `c = 1/2`, `ℓ = 1`, `δ = 1/2`,
`n = max N 6`, `n' = 2`, `r = 4 * n`). -/
theorem nonvacuity_lemma_lower_bound :
    ∀ N : ℕ, ∃ n ≥ N, ∃ n' : ℕ, 2 ≤ n' ∧ n' ≤ n ∧ ∃ r : ℕ,
      2 ≤ r ∧ r < 2 ^ n ∧
      (∑ i ∈ Finset.Icc 1 2, (Nat.choose n' i : ℝ)) ≤ (1 / 2 : ℝ) * (r : ℝ) ^ (1 : ℝ) ∧
      (∑ i ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.Icc 1 (2 - i),
        (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤
          (r : ℝ) - (1 / 2 : ℝ) * (r : ℝ) ^ (1 : ℝ) := by
  intro N
  let n := max N 6
  have hn6 : 6 ≤ n := le_max_right N 6
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  refine ⟨n, le_max_left N 6, 2, le_rfl, by omega, 4 * n, by omega,
    four_mul_lt_two_pow n hn6, ?_, ?_⟩
  · have hsum : (∑ i ∈ Finset.Icc 1 2, (Nat.choose 2 i : ℝ)) = 3 := by
      simp [Finset.sum_Icc_succ_top]; norm_num
    rw [hsum, Real.rpow_one]
    push_cast; linarith
  · have hsum :
        (∑ i ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.Icc 1 (2 - i),
          (Nat.choose 2 j : ℝ) * (Nat.choose (n - 2) i : ℝ)) =
            2 * ((n : ℝ) - 2) := by
      simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Nat.choose_one_right]
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    rw [hsum, Real.rpow_one]
    push_cast
    rw [show 2 * ((n : ℝ) - 2) = 2 * (n : ℝ) - 4 by ring,
      show (4 : ℝ) * (n : ℝ) - (1 / 2 : ℝ) * (4 * (n : ℝ)) = 2 * (n : ℝ) by ring]
    linarith

private lemma sq_lt_two_pow : ∀ n : ℕ, 5 ≤ n → n ^ 2 < 2 ^ n
  | 0, h => absurd h (by decide)
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h5 | hgt
    · have : n = 4 := by omega
      subst this; decide
    · have ih := sq_lt_two_pow n (by omega)
      have hsq : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      calc
        (n + 1) ^ 2 ≤ 2 * n ^ 2 := hsq
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

/-- Unconditional standing-hypothesis non-vacuity witness for `repaired_corollary_part25`
(`c = ℓ = 1/2`, `n = max N 16`, `r = n^2`). -/
theorem nonvacuity_repaired_corollary_part25 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ, 2 ≤ r ∧ r < 2 ^ n ∧
      ((Real.sqrt (2 * (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) * (n : ℝ)) ^
          ((2 : ℝ) / (2 - (1 / 2 : ℝ))) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ ((n : ℝ) ^ 2 / (2 * (1 / 2 : ℝ))) ^ (1 / (1 / 2 : ℝ)) := by
  intro N
  let n := max N 16
  have hn16 : 16 ≤ n := le_max_right N 16
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  refine ⟨n, le_max_left N 16, n ^ 2, by nlinarith, sq_lt_two_pow n (by omega), ?_, ?_⟩
  · have hcoeff : Real.sqrt (2 * (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hcoeff]
    have hlhs : ((2 * (n : ℝ)) ^ ((2 : ℝ) / (2 - (1 / 2 : ℝ)))) ^ (3 : ℕ) =
        16 * (n : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      ring
    have hrhs : (((n ^ 2 : ℕ) : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 6 := by push_cast; ring
    have hn2 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hle3 : ((2 * (n : ℝ)) ^ ((2 : ℝ) / (2 - (1 / 2 : ℝ)))) ^ (3 : ℕ) ≤
        (((n ^ 2 : ℕ) : ℝ)) ^ (3 : ℕ) := by
      rw [hlhs, hrhs]
      calc
        16 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
        _ = (n : ℝ) ^ 6 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hle3
  · rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, div_one,
      show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hle : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := by
      calc
        (n : ℝ) ^ 2 = 1 * (n : ℝ) ^ 2 := (one_mul _).symm
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn1 (by positivity)
        _ = ((n : ℝ) ^ 2) ^ 2 := (sq _).symm
    push_cast
    exact hle

/-- Unconditional standing-hypothesis non-vacuity witness for `repaired_corollary_part26`
(`c = 1/2`, `n = max N 7`, `r = n^2`). -/
theorem nonvacuity_repaired_corollary_part26 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ, 2 ≤ r ∧ r < 2 ^ n ∧
      ((n : ℝ) + 2) ^ 2 /
        (Real.sqrt (2 * (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) / Real.sqrt (2 * (1 / 2 : ℝ))) ^ 2 ≤
          (r : ℝ) ∧
      (r : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (1 / 2 : ℝ)) := by
  intro N
  let n := max N 7
  have hn7 : 7 ≤ n := le_max_right N 7
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
  refine ⟨n, le_max_left N 7, n ^ 2, by nlinarith, sq_lt_two_pow n (by omega), ?_, ?_⟩
  · have hden : (Real.sqrt (2 * (1 / 2 : ℝ)) +
        (1 - (1 / 2 : ℝ)) / Real.sqrt (2 * (1 / 2 : ℝ))) ^ 2 = 9 / 4 := by norm_num
    rw [hden, div_le_iff₀ (by norm_num)]
    push_cast
    nlinarith
  · rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, div_one]
    push_cast
    exact le_rfl

private lemma cube_lt_two_pow : ∀ n : ℕ, 10 ≤ n → n ^ 3 < 2 ^ n
  | 0, h => absurd h (by decide)
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h10 | hgt
    · have : n = 9 := by omega
      subst this; decide
    · have ih := cube_lt_two_pow n (by omega)
      have h1 : 3 * n + 1 ≤ n ^ 2 := by nlinarith
      have h2 : 4 * n ^ 2 ≤ n ^ 3 :=
        (Nat.mul_le_mul_right (n ^ 2) (by omega)).trans_eq (pow_succ' n 2).symm
      have hcube : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by nlinarith
      calc
        (n + 1) ^ 3 ≤ 2 * n ^ 3 := hcube
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

/-- Unconditional standing-hypothesis non-vacuity witness for `repaired_corollary_part27`
(`k = 3`, `c = ℓ = 1/2`, `n = max N 102`, `r = n^3`). -/
theorem nonvacuity_repaired_corollary_part27 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ, 2 ≤ r ∧ r < 2 ^ n ∧
      ((4 * (3 : ℝ) * (1 / 2 : ℝ) ^ ((3 : ℝ)⁻¹) / (Real.exp 1 * (1 - (1 / 2 : ℝ)))) *
          (n : ℝ) ^ (3 - 1)) ^ ((3 : ℝ) / ((3 : ℝ) - (1 / 2 : ℝ))) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ ((Real.exp 1 * (n : ℝ) / 3) ^ 3 / (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) := by
  intro N
  let n := max N 102
  have hn102 : 102 ≤ n := le_max_right N 102
  have hnR : (102 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn102
  have hexp_gt : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hr2 : 2 ≤ n ^ 3 := by
    calc
      2 ≤ n := by omega
      _ ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  refine ⟨n, le_max_left N 102, n ^ 3, hr2, cube_lt_two_pow n (by omega), ?_, ?_⟩
  · let C : ℝ := 4 * (3 : ℝ) * (1 / 2 : ℝ) ^ ((3 : ℝ)⁻¹) / (Real.exp 1 * (1 - (1 / 2 : ℝ)))
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hrpow_le : (1 / 2 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hC_le : C ≤ 10 := by
      have hnum : 4 * (3 : ℝ) * (1 / 2 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ 12 := by linarith
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hC2_le : C ^ 2 ≤ (n : ℝ) := by nlinarith
    have hC6_le : C ^ 6 ≤ (n : ℝ) ^ 3 := by
      calc
        C ^ 6 = (C ^ 2) ^ 3 := by ring
        _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hC2_le 3
    have hlhs : ((C * (n : ℝ) ^ (3 - 1)) ^ ((3 : ℝ) / ((3 : ℝ) - (1 / 2 : ℝ)))) ^ (5 : ℕ) =
        C ^ 6 * (n : ℝ) ^ 12 := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      ring
    have hrhs : (((n ^ 3 : ℕ) : ℝ)) ^ (5 : ℕ) = (n : ℝ) ^ 15 := by push_cast; ring
    have hle5 : ((C * (n : ℝ) ^ (3 - 1)) ^ ((3 : ℝ) / ((3 : ℝ) - (1 / 2 : ℝ)))) ^ (5 : ℕ) ≤
        (((n ^ 3 : ℕ) : ℝ)) ^ (5 : ℕ) := by
      rw [hlhs, hrhs]
      calc
        C ^ 6 * (n : ℝ) ^ 12 ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hC6_le (by positivity)
        _ = (n : ℝ) ^ 15 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hle5
  · rw [show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbase_ge : (n : ℝ) ^ 3 ≤ (Real.exp 1 * (n : ℝ) / 3) ^ 3 / (1 / 2 : ℝ) := by
      have hexp3 : (125 / 216 : ℝ) ≤ (Real.exp 1 / 3) ^ 3 := by
        have h1 : (5 / 6 : ℝ) ≤ Real.exp 1 / 3 := by linarith
        calc
          (125 / 216 : ℝ) = (5 / 6 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      have hcoeff : (1 : ℝ) ≤ (Real.exp 1 / 3) ^ 3 / (1 / 2 : ℝ) :=
        (le_div_iff₀ (by norm_num)).mpr (by linarith)
      calc
        (n : ℝ) ^ 3 = 1 * (n : ℝ) ^ 3 := (one_mul _).symm
        _ ≤ ((Real.exp 1 / 3) ^ 3 / (1 / 2 : ℝ)) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = (Real.exp 1 * (n : ℝ) / 3) ^ 3 / (1 / 2 : ℝ) := by ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
      simpa using pow_le_pow_left₀ zero_le_one hn1 3
    have hsq_ge : (Real.exp 1 * (n : ℝ) / 3) ^ 3 / (1 / 2 : ℝ) ≤
        ((Real.exp 1 * (n : ℝ) / 3) ^ 3 / (1 / 2 : ℝ)) ^ 2 := by
      have hx1 : (1 : ℝ) ≤ (Real.exp 1 * (n : ℝ) / 3) ^ 3 / (1 / 2 : ℝ) := hn3_ge1.trans hbase_ge
      nlinarith
    push_cast
    exact hbase_ge.trans hsq_ge

private lemma one_sub_mul_le_pow' {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * t ≤ (1 - t) ^ m
  | 0 => by norm_num
  | m + 1 => by
    have ih := one_sub_mul_le_pow' ht0 ht1 m
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    calc
      1 - ((m + 1 : ℕ) : ℝ) * t ≤ (1 - (m : ℝ) * t) * (1 - t) := by
        push_cast; nlinarith [sq_nonneg t]
      _ ≤ (1 - t) ^ m * (1 - t) := mul_le_mul_of_nonneg_right ih h1t
      _ = (1 - t) ^ (m + 1) := (pow_succ (1 - t) m).symm

private lemma pow_succ_le_two_mul_pow {k n : ℕ} (hn : 2 * k ≤ n) :
    (n + 1) ^ k ≤ 2 * n ^ k := by
  have h1 : (1 / 2 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ k := by
    have ht0 : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have ht1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hbern := one_sub_mul_le_pow' ht0 ht1 k
    have hsub : 1 - (1 : ℝ) / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hkt : (k : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 2 := by
      have h2k : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [hsub ▸ hbern]
  have h2 : ((n : ℝ) + 1) ^ k ≤ 2 * (n : ℝ) ^ k := by
    rw [div_pow] at h1
    have hpos : 0 < ((n : ℝ) + 1) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith
  have h2R : (((n + 1) ^ k : ℕ) : ℝ) ≤ ((2 * n ^ k : ℕ) : ℝ) := by
    push_cast
    exact h2
  exact Nat.cast_le.mp h2R

private lemma mul_add_three_lt_two_pow : ∀ k : ℕ, (k + 3) * k < 2 ^ (k + 3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have ih := mul_add_three_lt_two_pow (k + 2)
    have hle : 2 * k + 8 ≤ (k + 5) * (k + 2) := by nlinarith
    calc
      (k + 3 + 3) * (k + 3) = (k + 2 + 3) * (k + 2) + (2 * k + 8) := by ring
      _ ≤ 2 * ((k + 2 + 3) * (k + 2)) := by linarith
      _ < 2 * 2 ^ (k + 2 + 3) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 3 + 3) := (pow_succ' 2 (k + 2 + 3)).symm

private lemma two_mul_le_two_pow_add_three : ∀ k : ℕ, 2 * k ≤ 2 ^ (k + 3)
  | 0 => by decide
  | k + 1 => by
    have ih := two_mul_le_two_pow_add_three k
    have h2 : 2 ≤ 2 ^ (k + 3) := by
      calc
        2 ≤ 2 ^ 3 := by decide
        _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2 * (k + 1) = 2 * k + 2 := by ring
      _ ≤ 2 ^ (k + 3) + 2 ^ (k + 3) := Nat.add_le_add ih h2
      _ = 2 ^ (k + 1 + 3) := by rw [pow_succ']; ring

private lemma pow_lt_two_pow_of_le (k : ℕ) :
    ∀ n : ℕ, 2 ^ (k + 3) ≤ n → n ^ k < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (mul_add_three_lt_two_pow k)
  | succ m hm ih =>
    have h2k : 2 * k ≤ m := (two_mul_le_two_pow_add_three k).trans hm
    calc
      (m + 1) ^ k ≤ 2 * m ^ k := pow_succ_le_two_mul_pow h2k
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

/-- Asymptotic standing-hypothesis non-vacuity witness for `repaired_corollary_part28`
(`r = ⌊(e n / k)^k / c⌋`). -/
theorem nonvacuity_repaired_corollary_part28 :
    ∀ {k : ℕ} {c : ℝ}, 3 ≤ k → 0 < c → c < 1 →
      let η : ℝ := min ((2 * (k : ℝ))⁻¹) ((1 - c) / (16 * c) * (Real.exp 1 / (k : ℝ)) ^ k)
      ∀ᶠ (n : ℕ) in Filter.atTop, ∃ r : ℕ, 2 ≤ r ∧ r < 2 ^ n ∧
        ((1 - η) * Real.exp 1 * (n : ℝ) / k) ^ k / c ≤ (r : ℝ) ∧
        (r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / k) ^ k / c := by
  intro k c hk hc0 hc1 η
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hkpos : (0 : ℝ) < k := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hη_pos : 0 < η :=
    lt_min (by positivity)
      (mul_pos (div_pos h1c (by positivity)) (pow_pos (div_pos hexp_pos hkpos) k))
  have hη_le_sixth : η ≤ 1 / 6 := by
    refine (min_le_left _ _).trans ?_
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1η_pos : 0 < 1 - η := by linarith
  have h1η_lt1 : 1 - η < 1 := by linarith
  have h1η_pow_lt : (1 - η) ^ k < 1 := pow_lt_one₀ h1η_pos.le h1η_lt1 (by omega)
  let A : ℝ := (Real.exp 1 / k) ^ k / c
  have hA_pos : 0 < A := by positivity
  let B : ℝ := (1 - (1 - η) ^ k) * A
  have hB_pos : 0 < B := mul_pos (sub_pos.mpr h1η_pow_lt) hA_pos
  let M : ℕ := Nat.ceil c⁻¹ + 1
  let N₀ : ℕ := max (max 1 (Nat.ceil B⁻¹)) (max (Nat.ceil (2 / A)) (max (2 ^ (k + 4) : ℕ) (M + 1)))
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n (hn : N₀ ≤ n) ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnB : Nat.ceil B⁻¹ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnA : Nat.ceil (2 / A) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnPow : 2 ^ (k + 4) ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnM : M + 1 ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_le_nk : (n : ℝ) ≤ (n : ℝ) ^ k := by
    calc
      (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ k := pow_right_mono₀ hn1R (by omega)
  let U : ℝ := (Real.exp 1 * (n : ℝ) / k) ^ k / c
  have hU_eq : U = A * (n : ℝ) ^ k := by
    dsimp [U, A]
    rw [show Real.exp 1 * (n : ℝ) / k = (Real.exp 1 / k) * (n : ℝ) by ring, mul_pow]
    ring
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  let L : ℝ := ((1 - η) * Real.exp 1 * (n : ℝ) / k) ^ k / c
  have hL_eq : L = (1 - η) ^ k * U := by
    dsimp [L, U]
    rw [show (1 - η) * Real.exp 1 * (n : ℝ) / k = (1 - η) * (Real.exp 1 * (n : ℝ) / k) by ring,
      mul_pow]
    ring
  have hwidth : 1 ≤ U - L := by
    have hB_le_n : B⁻¹ ≤ (n : ℝ) := (Nat.le_ceil B⁻¹).trans (by exact_mod_cast hnB)
    have h1_le_Bn : 1 ≤ B * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hB_le_n hB_pos.le
      rwa [mul_inv_cancel₀ hB_pos.ne'] at this
    calc
      1 ≤ B * (n : ℝ) := h1_le_Bn
      _ ≤ B * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hn_le_nk hB_pos.le
      _ = U - L := by rw [hL_eq, hU_eq]; dsimp [B]; ring
  have h2_le_U : (2 : ℝ) ≤ U := by
    have hA_le_n : 2 / A ≤ (n : ℝ) := (Nat.le_ceil (2 / A)).trans (by exact_mod_cast hnA)
    have h2_le_An : 2 ≤ A * (n : ℝ) := (div_le_iff₀' hA_pos).mp hA_le_n
    calc
      (2 : ℝ) ≤ A * (n : ℝ) := h2_le_An
      _ ≤ A * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hn_le_nk hA_pos.le
      _ = U := hU_eq.symm
  have hU_lt_two_pow : U < (2 : ℝ) ^ n := by
    have hek : Real.exp 1 / (k : ℝ) ≤ 1 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact (div_le_one hkpos).mpr (hexp_lt3.le.trans hk3)
    have hU_le_nk : U ≤ (n : ℝ) ^ k / c := by
      dsimp [U]
      have h1 : Real.exp 1 * (n : ℝ) / k ≤ (n : ℝ) := by
        rw [show Real.exp 1 * (n : ℝ) / k = (Real.exp 1 / k) * (n : ℝ) by ring]
        exact mul_le_of_le_one_left (Nat.cast_nonneg n) hek
      have hpow : (Real.exp 1 * (n : ℝ) / k) ^ k ≤ (n : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
      exact div_le_div_of_nonneg_right hpow hc0.le
    have hcM : c⁻¹ ≤ (M : ℝ) := by
      have : Nat.ceil c⁻¹ ≤ M := Nat.le_succ _
      exact (Nat.le_ceil c⁻¹).trans (by exact_mod_cast this)
    have hnk_div : (n : ℝ) ^ k / c ≤ ((M * n ^ k : ℕ) : ℝ) := by
      rw [div_eq_mul_inv, mul_comm ((n : ℝ) ^ k) c⁻¹]
      push_cast
      exact mul_le_mul_of_nonneg_right hcM (by positivity)
    have hnat_lt : M * n ^ k < 2 ^ n := by
      calc
        M * n ^ k < n * n ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = n ^ (k + 1) := (pow_succ' n k).symm
        _ < 2 ^ n := pow_lt_two_pow_of_le (k + 1) n hnPow
    have hreal_lt : ((M * n ^ k : ℕ) : ℝ) < (2 : ℝ) ^ n := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]
      exact Nat.cast_lt.mpr hnat_lt
    exact hU_le_nk.trans_lt (hnk_div.trans_lt hreal_lt)
  refine ⟨Nat.floor U, Nat.le_floor h2_le_U, ?_, ?_, Nat.floor_le hU_nn⟩
  · have hfloor_lt : ((Nat.floor U : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (Nat.floor_le hU_nn).trans_lt hU_lt_two_pow
    exact Nat.cast_lt.mp hfloor_lt
  · exact (by linarith : L ≤ U - 1).trans (Nat.sub_one_lt_floor U).le

end Papers.arxiv_2412_20982
