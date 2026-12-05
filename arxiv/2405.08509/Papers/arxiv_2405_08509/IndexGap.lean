module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "A classification of Markoff-Fibonacci m-triples",
   arXiv:2405.08509, https://arxiv.org/abs/2405.08509. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08509.FibonacciBounds
public import Papers.arxiv_2405_08509.Positivity
public import Papers.arxiv_2405_08509.KaramataBounds

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Index-Gap Elimination for Minimal Markoff--Fibonacci $m$-Triples

Formalizes Section 4.2 of D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, and
A. Srinivasan, *A classification of Markoff-Fibonacci $m$-triples* (`arXiv:2405.08509`), proving
that two ordered minimal Markoff--Fibonacci $m$-triples with $c \ge 20$ and $c' \le c$ must have
the same maximum index $c = c'$:

- Initial index-gap bound `c_sub_two_le_of_a_eq_two_or_three` ($c' \ge c - 1$ for $a \in \{2, 3\}$
  and $c \ge 10$, except $(a, c) = (3, b + 4)$ where $c' \ge c - 2$).
- Elimination of $c' = c - 2$ via Vajda's identity (`c_eq_or_sub_one_of_a_eq_two_or_three`),
  yielding $c' \in \{c, c - 1\}$ for all $c \ge 10$ (`c_eq_or_sub_one_of_ten_le`).
- Tight sum constraints on $a' + b'$ when $c' = c - 1$ (`sum_a'_b'_cases_of_c_eq_sub_one`) and
  exclusion of $(a, a') = (2, 2)$ (`not_a_eq_two_and_a'_eq_two_of_c_eq_sub_one`).
- Final equality `c_eq_c'_of_twenty_le`: $c = c'$ whenever $c \ge 20$.

## Main declarations

- `c_sub_two_le_of_a_eq_two_or_three`, `c_eq_or_sub_one_of_a_eq_two_or_three`,
  `c_eq_or_sub_one_of_ten_le`.
- `sum_a'_b'_cases_of_c_eq_sub_one`, `not_a_eq_two_and_a'_eq_two_of_c_eq_sub_one`,
  `c_eq_c'_of_twenty_le`.

## Source correspondence

- `main.tex` (`arXiv:2405.08509`):
  - Lemma `\label{lemma3.5}`: `c_sub_two_le_of_a_eq_two_or_three`.
  - Lemma `\label{lemma:c'c-1part2}`: `c_eq_or_sub_one_of_a_eq_two_or_three`,
    `c_eq_or_sub_one_of_ten_le`.
  - Lemma `\label{lemma:suma'b'}`: `sum_a'_b'_cases_of_c_eq_sub_one`.
  - Lemma `\label{lemma:a2a'2}`: `not_a_eq_two_and_a'_eq_two_of_c_eq_sub_one`.
  - Lemma `\label{lemma:c=c'}`: `c_eq_c'_of_twenty_le`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_08509

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-! ### Fibonacci quotient and division-by-$F(c)^2$ helpers -/

private lemma fib_div_nonneg (x c : ℕ) : 0 ≤ (Nat.fib x : ℝ) / (Nat.fib c : ℝ) := by
  positivity

private lemma fib_div_mono {x y c : ℕ} (hxy : x ≤ y) :
    (Nat.fib x : ℝ) / (Nat.fib c : ℝ) ≤ (Nat.fib y : ℝ) / (Nat.fib c : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.fib_mono hxy)) (by positivity)

private lemma markoffFibM_div_fib_sq {x y z c : ℕ} (hc : 1 ≤ c) :
    (markoffFibM x y z : ℝ) / (Nat.fib c : ℝ) ^ 2 =
      ((Nat.fib x : ℝ) / (Nat.fib c : ℝ)) ^ 2 +
        ((Nat.fib y : ℝ) / (Nat.fib c : ℝ)) ^ 2 +
        ((Nat.fib z : ℝ) / (Nat.fib c : ℝ)) ^ 2 -
        3 * (Nat.fib x : ℝ) * ((Nat.fib y : ℝ) / (Nat.fib c : ℝ)) *
          ((Nat.fib z : ℝ) / (Nat.fib c : ℝ)) := by
  have hfc : (Nat.fib c : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.fib_pos.mpr hc))
  rw [markoffFibM_def]
  push_cast
  field_simp [hfc]

private lemma upper_div_fib_sq_of_le_sub {m a' b' c' c d : ℕ}
    (h2 : IsMinimalMarkoffFibIndices m a' b' c') (hc'5 : 5 ≤ c') (hcd : c' ≤ c - d)
    (hd : d + 3 ≤ c) :
    (m : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤
      ((Nat.fib (c - d) : ℝ) / (Nat.fib c : ℝ)) ^ 2 +
        2 * ((Nat.fib (c - (d + 3)) : ℝ) / (Nat.fib c : ℝ)) ^ 2 := by
  have h2_copy := h2
  obtain ⟨⟨hm, ha', hab', hbc', heq2⟩, _⟩ := h2
  have hmin := ((isMinimalMarkoffFibIndices_cases_iff hm ha' hab' hbc').mp h2_copy).2
  have habc' : a' + b' + 1 ≤ c' := by
    rcases hmin with h | ⟨_, _, rfl⟩
    · exact h
    · omega
  have hb'_le : b' ≤ c - (d + 3) := by omega
  have ha'_le : a' ≤ c - (d + 3) := by omega
  have hm_eq : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 =
      (markoffFibM a' b' c' : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
    have : ((m : ℤ) : ℝ) = (markoffFibM a' b' c' : ℝ) := by exact_mod_cast heq2.symm
    simpa using congrArg (fun x : ℝ ↦ x / (Nat.fib c : ℝ) ^ 2) this
  rw [hm_eq, markoffFibM_div_fib_sq (by omega : 1 ≤ c)]
  have h1 : ((Nat.fib a' : ℝ) / (Nat.fib c : ℝ)) ^ 2 ≤
      ((Nat.fib (c - (d + 3)) : ℝ) / (Nat.fib c : ℝ)) ^ 2 := by
    nlinarith [fib_div_nonneg a' c, fib_div_mono (c := c) ha'_le]
  have h2' : ((Nat.fib b' : ℝ) / (Nat.fib c : ℝ)) ^ 2 ≤
      ((Nat.fib (c - (d + 3)) : ℝ) / (Nat.fib c : ℝ)) ^ 2 := by
    nlinarith [fib_div_nonneg b' c, fib_div_mono (c := c) hb'_le]
  have h3 : ((Nat.fib c' : ℝ) / (Nat.fib c : ℝ)) ^ 2 ≤
      ((Nat.fib (c - d) : ℝ) / (Nat.fib c : ℝ)) ^ 2 := by
    nlinarith [fib_div_nonneg c' c, fib_div_mono (c := c) hcd]
  have hprod : 0 ≤ 3 * (Nat.fib a' : ℝ) * ((Nat.fib b' : ℝ) / (Nat.fib c : ℝ)) *
      ((Nat.fib c' : ℝ) / (Nat.fib c : ℝ)) := by
    positivity
  linarith

/-! ### Sandwich bounds for `F(c - d) / F(c)` for `c ≥ 10`, `c ≥ 19`, and `c ≥ 20` -/

private lemma fib_sub_two_div_bounds_10 {c : ℕ} (hc : 10 ≤ c) :
    (381 / 1000 : ℝ) ≤ (Nat.fib (c - 2) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 2) : ℝ) / (Nat.fib c : ℝ) ≤ 383 / 1000 := by
  have f8 : Nat.fib 8 = 21 := by decide
  have f9 : Nat.fib 9 = 34 := by decide
  have f10 : Nat.fib 10 = 55 := by decide
  have f11 : Nat.fib 11 = 89 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 10) (d := 2) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 10) (d := 2) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f8, f9, f10, f11]

private lemma fib_sub_three_div_bounds_10 {c : ℕ} (hc : 10 ≤ c) :
    (235 / 1000 : ℝ) ≤ (Nat.fib (c - 3) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 3) : ℝ) / (Nat.fib c : ℝ) ≤ 237 / 1000 := by
  have f7 : Nat.fib 7 = 13 := by decide
  have f8 : Nat.fib 8 = 21 := by decide
  have f10 : Nat.fib 10 = 55 := by decide
  have f11 : Nat.fib 11 = 89 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 10) (d := 3) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 10) (d := 3) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f7, f8, f10, f11]

private lemma fib_sub_four_div_bounds_10 {c : ℕ} (hc : 10 ≤ c) :
    (145 / 1000 : ℝ) ≤ (Nat.fib (c - 4) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 4) : ℝ) / (Nat.fib c : ℝ) ≤ 147 / 1000 := by
  have f6 : Nat.fib 6 = 8 := by decide
  have f7 : Nat.fib 7 = 13 := by decide
  have f10 : Nat.fib 10 = 55 := by decide
  have f11 : Nat.fib 11 = 89 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 10) (d := 4) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 10) (d := 4) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f6, f7, f10, f11]

private lemma fib_sub_five_div_upper_10 {c : ℕ} (hc : 10 ≤ c) :
    (Nat.fib (c - 5) : ℝ) / (Nat.fib c : ℝ) ≤ 1 / 11 := by
  have f5 : Nat.fib 5 = 5 := by decide
  have f6 : Nat.fib 6 = 8 := by decide
  have f10 : Nat.fib 10 = 55 := by decide
  have f11 : Nat.fib 11 = 89 := by decide
  refine fib_sub_div_fib_le_of_le (N := 10) (d := 5) (by omega) hc ?_ ?_
  all_goals norm_num [f5, f6, f10, f11]

private lemma fib_sub_six_div_upper_10 {c : ℕ} (hc : 10 ≤ c) :
    (Nat.fib (c - 6) : ℝ) / (Nat.fib c : ℝ) ≤ 57 / 1000 := by
  have f4 : Nat.fib 4 = 3 := by decide
  have f5 : Nat.fib 5 = 5 := by decide
  have f10 : Nat.fib 10 = 55 := by decide
  have f11 : Nat.fib 11 = 89 := by decide
  refine fib_sub_div_fib_le_of_le (N := 10) (d := 6) (by omega) hc ?_ ?_
  all_goals norm_num [f4, f5, f10, f11]

private lemma fib_sub_seven_div_bounds_10 {c : ℕ} (hc : 10 ≤ c) :
    (337 / 10000 : ℝ) ≤ (Nat.fib (c - 7) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 7) : ℝ) / (Nat.fib c : ℝ) ≤ 364 / 10000 := by
  have f3 : Nat.fib 3 = 2 := by decide
  have f4 : Nat.fib 4 = 3 := by decide
  have f10 : Nat.fib 10 = 55 := by decide
  have f11 : Nat.fib 11 = 89 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 10) (d := 7) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 10) (d := 7) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f3, f4, f10, f11]

private lemma fib_sub_eight_div_bounds_10 {c : ℕ} (hc : 10 ≤ c) :
    (18 / 1000 : ℝ) ≤ (Nat.fib (c - 8) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 8) : ℝ) / (Nat.fib c : ℝ) ≤ 225 / 10000 := by
  have f2 : Nat.fib 2 = 1 := by decide
  have f3 : Nat.fib 3 = 2 := by decide
  have f10 : Nat.fib 10 = 55 := by decide
  have f11 : Nat.fib 11 = 89 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 10) (d := 8) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 10) (d := 8) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f2, f3, f10, f11]

private lemma fib_sub_one_div_bounds_19 {c : ℕ} (hc : 19 ≤ c) :
    (61803 / 100000 : ℝ) ≤ (Nat.fib (c - 1) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 1) : ℝ) / (Nat.fib c : ℝ) ≤ 61804 / 100000 := by
  have f18 : Nat.fib 18 = 2584 := by decide
  have f19 : Nat.fib 19 = 4181 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 19) (d := 1) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 19) (d := 1) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f18, f19, f20]

private lemma fib_sub_four_div_bounds_19 {c : ℕ} (hc : 19 ≤ c) :
    (14589 / 100000 : ℝ) ≤ (Nat.fib (c - 4) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 4) : ℝ) / (Nat.fib c : ℝ) ≤ 14590 / 100000 := by
  have f15 : Nat.fib 15 = 610 := by decide
  have f16 : Nat.fib 16 = 987 := by decide
  have f19 : Nat.fib 19 = 4181 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 19) (d := 4) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 19) (d := 4) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f15, f16, f19, f20]

private lemma fib_sub_five_div_bounds_19 {c : ℕ} (hc : 19 ≤ c) :
    (9016 / 100000 : ℝ) ≤ (Nat.fib (c - 5) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 5) : ℝ) / (Nat.fib c : ℝ) ≤ 9018 / 100000 := by
  have f14 : Nat.fib 14 = 377 := by decide
  have f15 : Nat.fib 15 = 610 := by decide
  have f19 : Nat.fib 19 = 4181 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 19) (d := 5) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 19) (d := 5) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f14, f15, f19, f20]

private lemma fib_sub_six_div_bounds_19 {c : ℕ} (hc : 19 ≤ c) :
    (5572 / 100000 : ℝ) ≤ (Nat.fib (c - 6) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 6) : ℝ) / (Nat.fib c : ℝ) ≤ 5573 / 100000 := by
  have f13 : Nat.fib 13 = 233 := by decide
  have f14 : Nat.fib 14 = 377 := by decide
  have f19 : Nat.fib 19 = 4181 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 19) (d := 6) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 19) (d := 6) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f13, f14, f19, f20]

private lemma fib_sub_one_div_bounds_20 {c : ℕ} (hc : 20 ≤ c) :
    (618033 / 1000000 : ℝ) ≤ (Nat.fib (c - 1) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 1) : ℝ) / (Nat.fib c : ℝ) ≤ 618035 / 1000000 := by
  have f19 : Nat.fib 19 = 4181 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  have f21 : Nat.fib 21 = 10946 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 20) (d := 1) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 20) (d := 1) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f19, f20, f21]

private lemma fib_sub_three_div_bounds_20 {c : ℕ} (hc : 20 ≤ c) :
    (236067 / 1000000 : ℝ) ≤ (Nat.fib (c - 3) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 3) : ℝ) / (Nat.fib c : ℝ) ≤ 236069 / 1000000 := by
  have f17 : Nat.fib 17 = 1597 := by decide
  have f18 : Nat.fib 18 = 2584 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  have f21 : Nat.fib 21 = 10946 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 20) (d := 3) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 20) (d := 3) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f17, f18, f20, f21]

private lemma fib_sub_five_div_bounds_20 {c : ℕ} (hc : 20 ≤ c) :
    (90169 / 1000000 : ℝ) ≤ (Nat.fib (c - 5) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 5) : ℝ) / (Nat.fib c : ℝ) ≤ 90171 / 1000000 := by
  have f15 : Nat.fib 15 = 610 := by decide
  have f16 : Nat.fib 16 = 987 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  have f21 : Nat.fib 21 = 10946 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 20) (d := 5) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 20) (d := 5) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f15, f16, f20, f21]

private lemma fib_sub_six_div_bounds_20 {c : ℕ} (hc : 20 ≤ c) :
    (55727 / 1000000 : ℝ) ≤ (Nat.fib (c - 6) : ℝ) / (Nat.fib c : ℝ) ∧
      (Nat.fib (c - 6) : ℝ) / (Nat.fib c : ℝ) ≤ 55729 / 1000000 := by
  have f14 : Nat.fib 14 = 377 := by decide
  have f15 : Nat.fib 15 = 610 := by decide
  have f20 : Nat.fib 20 = 6765 := by decide
  have f21 : Nat.fib 21 = 10946 := by decide
  refine ⟨le_fib_sub_div_fib_of_le (N := 20) (d := 6) (by omega) hc ?_ ?_,
    fib_sub_div_fib_le_of_le (N := 20) (d := 6) (by omega) hc ?_ ?_⟩
  all_goals norm_num [f14, f15, f20, f21]

/-! ### Initial small-$a$ index-gap bounds -/

private lemma five_le_c'_of_ten_le {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hc10 : 10 ≤ c) : 5 ≤ c' := by
  by_contra hlt
  have h2_copy := h2
  obtain ⟨⟨hm, ha', hab', hbc', heq2⟩, _⟩ := h2
  have hmin2 := ((isMinimalMarkoffFibIndices_cases_iff hm ha' hab' hbc').mp h2_copy).2
  have h224 : a' = 2 ∧ b' = 2 ∧ c' = 4 := by
    rcases hmin2 with h | h
    · omega
    · exact h
  obtain ⟨rfl, rfl, rfl⟩ := h224
  have hm2 : (m : ℤ) = 2 := by
    have hval : markoffFibM 2 2 4 = 2 := by decide
    linarith
  have h1_copy := h1
  obtain ⟨⟨_, ha, hab, hbc, heq1⟩, _⟩ := h1
  have hmin1 := ((isMinimalMarkoffFibIndices_cases_iff hm ha hab hbc).mp h1_copy).2
  have habc : a + b + 1 ≤ c := by
    rcases hmin1 with h | ⟨_, _, rfl⟩
    · exact h
    · omega
  have h3lt : 3 * Nat.fib a * Nat.fib b < Nat.fib c :=
    (three_mul_lt_fib_iff ha (ha.trans hab)).mpr habc
  have hfc_ge : 55 ≤ Nat.fib c := (by decide : 55 ≤ Nat.fib 10).trans (Nat.fib_mono hc10)
  have h3ltZ : 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) ≤ (Nat.fib c : ℤ) - 1 := by
    have : 3 * Nat.fib a * Nat.fib b + 1 ≤ Nat.fib c := by omega
    have hcast : (3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ)) + 1 ≤ (Nat.fib c : ℤ) := by
      exact_mod_cast this
    linarith
  have hfcZ : 55 ≤ (Nat.fib c : ℤ) := by exact_mod_cast hfc_ge
  have hprod : 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) * (Nat.fib c : ℤ) ≤
      ((Nat.fib c : ℤ) - 1) * (Nat.fib c : ℤ) :=
    mul_le_mul_of_nonneg_right h3ltZ (by omega)
  rw [markoffFibM_def] at heq1
  nlinarith

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' ≤ c`,
`a ∈ {2, 3}`, and `c ≥ 10`, we have `c' ≥ c - 1` except possibly when `a = 3` and
`c = b + 4`, where `c' ≥ c - 2`. -/
theorem c_sub_two_le_of_a_eq_two_or_three {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' ≤ c) (ha : a = 2 ∨ a = 3) (hc10 : 10 ≤ c) :
    (¬ (a = 3 ∧ c = b + 4) → c - 1 ≤ c') ∧ (a = 3 ∧ c = b + 4 → c - 2 ≤ c') := by
  have hc'5 : 5 ≤ c' := five_le_c'_of_ten_le h1 h2 hc10
  have h1_copy := h1
  obtain ⟨⟨hm, ha1, hab, hbc, heq1⟩, _⟩ := h1
  have hmin1 := ((isMinimalMarkoffFibIndices_cases_iff hm ha1 hab hbc).mp h1_copy).2
  have habc : a + b + 1 ≤ c := by
    rcases hmin1 with h | ⟨_, _, rfl⟩
    · exact h
    · omega
  have hfc_pos : 0 < (Nat.fib c : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
  have hup_d2 : c' ≤ c - 2 → (m : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤ 17 / 100 := by
    intro hcd
    have hraw := upper_div_fib_sq_of_le_sub h2 hc'5 hcd (by omega)
    obtain ⟨_, hu2⟩ := fib_sub_two_div_bounds_10 hc10
    have hu5 := fib_sub_five_div_upper_10 hc10
    have hl2 := fib_div_nonneg (c - 2) c
    have hl5 := fib_div_nonneg (c - 5) c
    nlinarith only [hraw, hu2, hu5, hl2, hl5]
  have hup_d3 : c' ≤ c - 3 → (m : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤ 63 / 1000 := by
    intro hcd
    have hraw := upper_div_fib_sq_of_le_sub h2 hc'5 hcd (by omega)
    obtain ⟨_, hu3⟩ := fib_sub_three_div_bounds_10 hc10
    have hu6 := fib_sub_six_div_upper_10 hc10
    have hl3 := fib_div_nonneg (c - 3) c
    have hl6 := fib_div_nonneg (c - 6) c
    nlinarith only [hraw, hu3, hu6, hl3, hl6]
  refine ⟨fun hnot ↦ ?_, fun heq34 ↦ ?_⟩
  · by_contra hlt
    have hcd : c' ≤ c - 2 := by omega
    have hup := hup_d2 hcd
    rcases ha with rfl | rfl
    · have hborder : markoffFibM 2 (c - 3) c ≤ markoffFibM 2 b c := by
        have hsub : c - 2 - 1 = c - 3 := by omega
        have hb0 := markoffFibM_ge_border (a := 2) (b := b) (c := c) (t := 1) le_rfl hab habc
        rwa [hsub] at hb0
      have hdiv : (markoffFibM 2 (c - 3) c : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤
          (m : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
        have hle : (markoffFibM 2 (c - 3) c : ℝ) ≤ (m : ℝ) := by
          have : markoffFibM 2 (c - 3) c ≤ (m : ℤ) := heq1 ▸ hborder
          exact_mod_cast this
        exact div_le_div_of_nonneg_right hle hfc_pos.le
      rw [markoffFibM_div_fib_sq (by omega : 1 ≤ c),
        div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))))] at hdiv
      have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num [Nat.fib]
      rw [hfib2] at hdiv
      obtain ⟨hl3, hu3⟩ := fib_sub_three_div_bounds_10 hc10
      have hpos2 : 0 ≤ (1 / (Nat.fib c : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hdiv, hup, hl3, hu3, hpos2]
    · have hb5 : 3 + b + 2 ≤ c := by omega
      have hborder : markoffFibM 3 (c - 5) c ≤ markoffFibM 3 b c := by
        have hsub : c - 3 - 2 = c - 5 := by omega
        have hb0 := markoffFibM_ge_border (a := 3) (b := b) (c := c) (t := 2) (by omega) hab hb5
        rwa [hsub] at hb0
      have hdiv : (markoffFibM 3 (c - 5) c : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤
          (m : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
        have hle : (markoffFibM 3 (c - 5) c : ℝ) ≤ (m : ℝ) := by
          have : markoffFibM 3 (c - 5) c ≤ (m : ℤ) := heq1 ▸ hborder
          exact_mod_cast this
        exact div_le_div_of_nonneg_right hle hfc_pos.le
      rw [markoffFibM_div_fib_sq (by omega : 1 ≤ c),
        div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))))] at hdiv
      have hu5 := fib_sub_five_div_upper_10 hc10
      have hfib3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib]
      rw [hfib3] at hdiv
      have hpos3 : 0 ≤ (2 / (Nat.fib c : ℝ)) ^ 2 := sq_nonneg _
      have hpos5 : 0 ≤ ((Nat.fib (c - 5) : ℝ) / (Nat.fib c : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hdiv, hup, hu5, hpos3, hpos5]
  · by_contra hlt
    have hcd : c' ≤ c - 3 := by omega
    have hup := hup_d3 hcd
    obtain ⟨rfl, rfl⟩ := heq34
    have hb_eq : b + 4 - 4 = b := by omega
    have hdiv : (markoffFibM 3 b (b + 4) : ℝ) / (Nat.fib (b + 4) : ℝ) ^ 2 =
        (m : ℝ) / (Nat.fib (b + 4) : ℝ) ^ 2 := by
      have : (markoffFibM 3 b (b + 4) : ℝ) = (m : ℝ) := by exact_mod_cast heq1
      exact congrArg (fun x : ℝ ↦ x / (Nat.fib (b + 4) : ℝ) ^ 2) this
    rw [markoffFibM_div_fib_sq (by omega : 1 ≤ b + 4),
      div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))))] at hdiv
    obtain ⟨hl4, hu4⟩ := fib_sub_four_div_bounds_10 hc10
    rw [hb_eq] at hl4 hu4
    have hfib3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib]
    rw [hfib3] at hdiv
    have hpos3 : 0 ≤ (2 / (Nat.fib (b + 4) : ℝ)) ^ 2 := sq_nonneg _
    nlinarith only [hdiv, hup, hl4, hu4, hpos3]

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' ≤ c`,
`a ∈ {2, 3}`, and `c ≥ 10`, either `c' = c` or `c' = c - 1`. -/
theorem c_eq_or_sub_one_of_a_eq_two_or_three {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' ≤ c) (ha : a = 2 ∨ a = 3) (hc10 : 10 ≤ c) :
    c' = c ∨ c' = c - 1 := by
  obtain ⟨hnot, heq34⟩ := c_sub_two_le_of_a_eq_two_or_three h1 h2 hcc' ha hc10
  by_cases hcase : a = 3 ∧ c = b + 4
  · have hge := heq34 hcase
    rcases eq_or_lt_of_le hge with hsub2 | hge1
    · exfalso
      obtain ⟨rfl, rfl⟩ := hcase
      have hc'eq : c' = b + 2 := by omega
      subst hc'eq
      obtain ⟨⟨_, _, _, _, heq1⟩, _⟩ := h1
      obtain ⟨⟨_, ha', hab', hb'c', heq2⟩, _⟩ := h2
      have hb6 : 6 ≤ b := by omega
      have hf1 : Nat.fib (b + 1) = Nat.fib (b - 1) + Nat.fib b := by
        simpa [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega] using
          Nat.fib_add_two (n := b - 1)
      have hf2 : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
      have hf3 : Nat.fib (b + 3) = Nat.fib (b + 1) + Nat.fib (b + 2) := Nat.fib_add_two
      have hf4 : Nat.fib (b + 4) = Nat.fib (b + 2) + Nat.fib (b + 3) := Nat.fib_add_two
      have hv := vajda_fib (b - 2) 2 1
      have hv_idx1 : b - 2 + 2 = b := by omega
      have hv_idx2 : b - 2 + 1 = b - 1 := by omega
      have hv_idx3 : b - 2 + 2 + 1 = b + 1 := by omega
      rw [hv_idx3, hv_idx1, hv_idx2, show (Nat.fib 2 : ℤ) = 1 from rfl,
        show (Nat.fib 1 : ℤ) = 1 from rfl] at hv
      have hsq_diff : (Nat.fib b : ℤ) ^ 2 - (Nat.fib (b - 1) : ℤ) ^ 2 =
          (Nat.fib (b - 2) : ℤ) * (Nat.fib (b + 1) : ℤ) := by
        have hfb_rec : (Nat.fib b : ℤ) = (Nat.fib (b - 2) : ℤ) + (Nat.fib (b - 1) : ℤ) := by
          have := Nat.fib_add_two (n := b - 2)
          rw [hv_idx1, hv_idx2] at this
          exact_mod_cast this
        have hf1Z : (Nat.fib (b + 1) : ℤ) = (Nat.fib (b - 1) : ℤ) + (Nat.fib b : ℤ) := by
          exact_mod_cast hf1
        nlinarith only [hfb_rec, hf1Z]
      have hpow_ge : (-1 : ℤ) ≤ (-1 : ℤ) ^ (b - 2) := by
        rcases Nat.even_or_odd (b - 2) with hev | hodd
        · rw [hev.neg_one_pow]; norm_num
        · rw [hodd.neg_one_pow]
      have hm_eq : markoffFibM 3 b (b + 4) = markoffFibM a' b' (b + 2) := heq1.trans heq2.symm
      rw [markoffFibM_def, markoffFibM_def, show (Nat.fib 3 : ℤ) = 2 from rfl] at hm_eq
      have hf2_lin : (Nat.fib (b + 2) : ℤ) = 2 * (Nat.fib b : ℤ) + (Nat.fib (b - 1) : ℤ) := by
        omega
      have hf4_lin : (Nat.fib (b + 4) : ℤ) = 5 * (Nat.fib b : ℤ) + 3 * (Nat.fib (b - 1) : ℤ) := by
        omega
      have hfb2_sq : (Nat.fib (b + 2) : ℤ) ^ 2 =
          (2 * (Nat.fib b : ℤ) + (Nat.fib (b - 1) : ℤ)) ^ 2 := by
        rw [hf2_lin]
      rw [hf4_lin, hfb2_sq] at hm_eq
      have hrel_eq :
          3 * (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ) * (Nat.fib (b + 2) : ℤ) -
              ((Nat.fib a' : ℤ) ^ 2 + (Nat.fib b' : ℤ) ^ 2) =
            -8 * (-1 : ℤ) ^ (b - 2) - 4 := by
        linear_combination hm_eq + 8 * hsq_diff - 8 * hv
      have hrel : 3 * (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ) * (Nat.fib (b + 2) : ℤ) ≤
          (Nat.fib a' : ℤ) ^ 2 + (Nat.fib b' : ℤ) ^ 2 + 4 := by
        linarith only [hrel_eq, hpow_ge]
      have hfa'_pos : (1 : ℤ) ≤ (Nat.fib a' : ℤ) := by
        exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hfa'_le : (Nat.fib a' : ℤ) ≤ (Nat.fib b' : ℤ) := by
        exact_mod_cast Nat.fib_mono hab'
      have hfb'_le : (Nat.fib b' : ℤ) ≤ (Nat.fib (b + 2) : ℤ) := by
        exact_mod_cast Nat.fib_mono hb'c'
      have hfb2_ge : (21 : ℤ) ≤ (Nat.fib (b + 2) : ℤ) := by
        exact_mod_cast (by decide : 21 ≤ Nat.fib 8).trans (Nat.fib_mono (by omega : 8 ≤ b + 2))
      have hfb'b2_nn : 0 ≤ 3 * (Nat.fib b' : ℤ) * (Nat.fib (b + 2) : ℤ) := by positivity
      have hprod_ge : 3 * (Nat.fib b' : ℤ) * (Nat.fib (b + 2) : ℤ) ≤
          3 * (Nat.fib a' : ℤ) * (Nat.fib b' : ℤ) * (Nat.fib (b + 2) : ℤ) := by
        have h := mul_le_mul_of_nonneg_right hfa'_pos hfb'b2_nn
        linarith
      have hsq_le : (Nat.fib a' : ℤ) ^ 2 + (Nat.fib b' : ℤ) ^ 2 ≤ 2 * (Nat.fib b' : ℤ) ^ 2 := by
        nlinarith only [hfa'_pos, hfa'_le]
      nlinarith only [hrel, hprod_ge, hsq_le, hfa'_pos, hfa'_le, hfb'_le, hfb2_ge]
    · omega
  · have hge := hnot hcase
    omega

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' ≤ c` and
`c ≥ 10`, either `c' = c` or `c' = c - 1`. -/
theorem c_eq_or_sub_one_of_ten_le {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' ≤ c) (hc10 : 10 ≤ c) :
    c' = c ∨ c' = c - 1 := by
  have ha2 : 2 ≤ a := h1.1.2.1
  rcases eq_or_lt_of_le ha2 with rfl | ha3
  · exact c_eq_or_sub_one_of_a_eq_two_or_three h1 h2 hcc' (Or.inl rfl) hc10
  · rcases eq_or_lt_of_le (show 3 ≤ a by omega) with rfl | ha4
    · exact c_eq_or_sub_one_of_a_eq_two_or_three h1 h2 hcc' (Or.inr rfl) hc10
    · exact c_eq_or_sub_one_of_four_le h1 h2 hcc' ha4 (by omega)

/-! ### Karamata envelope evaluation helpers -/

private lemma goldenRatio_pos : (0 : ℝ) < φ := by linarith [goldenRatio_gt]

private lemma goldenRatio_one_lt : (1 : ℝ) < φ := by linarith [goldenRatio_gt]

private lemma zpow_le_zpow_goldenRatio {i j : ℤ} (hij : i ≤ j) : φ ^ i ≤ φ ^ j :=
  zpow_le_zpow_right₀ goldenRatio_one_lt.le hij

private lemma karamataLower_zpow (A t C : ℕ) :
    karamataLower A t C =
      1 - 3 * ((1 / √5) * φ ^ (-(t : ℤ))) +
        φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) -
        3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2 * (A : ℤ))) -
        3 * ((1 / √5) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ))) -
        6 * φ ^ (-2 * (C : ℤ)) -
        3 * ((1 / √5) * φ ^ ((t : ℤ) - 2 * (C : ℤ))) -
        9 * ((1 / √5) * φ ^ (-2 * (C : ℤ))) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hp1 : φ ^ (t : ℤ) * φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) =
      φ ^ (-(t : ℤ) - 2 * (A : ℤ)) := by
    rw [← zpow_add₀ hne]; ring_nf
  have hp2 : φ ^ (t : ℤ) * φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) =
      φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ)) := by
    rw [← zpow_add₀ hne]; ring_nf
  have hp3 : φ ^ (t : ℤ) * φ ^ (-2 * (C : ℤ)) = φ ^ ((t : ℤ) - 2 * (C : ℤ)) := by
    rw [← zpow_add₀ hne]; ring_nf
  rw [karamataLower_def]
  calc
    1 - (3 / √5) * φ ^ (-(t : ℤ)) +
        (1 - (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) -
        (6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) * φ ^ (-2 * (C : ℤ))
      = 1 - 3 * ((1 / √5) * φ ^ (-(t : ℤ))) +
          φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) -
          3 * ((1 / √5) * (φ ^ (t : ℤ) * φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)))) -
          3 * ((1 / √5) * (φ ^ (t : ℤ) * φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)))) -
          6 * φ ^ (-2 * (C : ℤ)) -
          3 * ((1 / √5) * (φ ^ (t : ℤ) * φ ^ (-2 * (C : ℤ)))) -
          9 * ((1 / √5) * φ ^ (-2 * (C : ℤ))) := by ring
    _ = _ := by rw [hp1, hp2, hp3]

private lemma karamataUpper_zpow (A t C : ℕ) :
    karamataUpper A t C =
      1 - 3 * ((1 / √5) * φ ^ (-(t : ℤ))) +
        φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) +
        3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2 * (A : ℤ))) +
        3 * ((1 / √5) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ))) +
        9 * φ ^ (-2 * (C : ℤ)) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hp1 : φ ^ (t : ℤ) * φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) =
      φ ^ (-(t : ℤ) - 2 * (A : ℤ)) := by
    rw [← zpow_add₀ hne]; ring_nf
  have hp2 : φ ^ (t : ℤ) * φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) =
      φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ)) := by
    rw [← zpow_add₀ hne]; ring_nf
  rw [karamataUpper_def]
  calc
    1 - (3 / √5) * φ ^ (-(t : ℤ)) +
        (1 + (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) +
        9 * φ ^ (-2 * (C : ℤ))
      = 1 - 3 * ((1 / √5) * φ ^ (-(t : ℤ))) +
          φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) +
          3 * ((1 / √5) * (φ ^ (t : ℤ) * φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)))) +
          3 * ((1 / √5) * (φ ^ (t : ℤ) * φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)))) +
          9 * φ ^ (-2 * (C : ℤ)) := by ring
    _ = _ := by rw [hp1, hp2]

private lemma phi_neg_two_mul_karamataLower_zpow (A t C : ℕ) :
    φ ^ (-2 : ℤ) * karamataLower A t C =
      φ ^ (-2 : ℤ) - 3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2)) +
        φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ) - 2) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ) - 2) -
        3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2 * (A : ℤ) - 2)) -
        3 * ((1 / √5) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ) - 2)) -
        6 * φ ^ (-2 * (C : ℤ) - 2) -
        3 * ((1 / √5) * φ ^ ((t : ℤ) - 2 * (C : ℤ) - 2)) -
        9 * ((1 / √5) * φ ^ (-2 * (C : ℤ) - 2)) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have mul_z (e : ℤ) : φ ^ (-2 : ℤ) * φ ^ e = φ ^ (e - 2) := by
    rw [← zpow_add₀ hne]; ring_nf
  rw [karamataLower_zpow]
  calc
    φ ^ (-2 : ℤ) *
        (1 - 3 * ((1 / √5) * φ ^ (-(t : ℤ))) +
          φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) -
          3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2 * (A : ℤ))) -
          3 * ((1 / √5) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ))) -
          6 * φ ^ (-2 * (C : ℤ)) -
          3 * ((1 / √5) * φ ^ ((t : ℤ) - 2 * (C : ℤ))) -
          9 * ((1 / √5) * φ ^ (-2 * (C : ℤ))))
      = φ ^ (-2 : ℤ) - 3 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ (-(t : ℤ)))) +
          (φ ^ (-2 : ℤ) * φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ))) +
          (φ ^ (-2 : ℤ) * φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) -
          3 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ (-(t : ℤ) - 2 * (A : ℤ)))) -
          3 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ)))) -
          6 * (φ ^ (-2 : ℤ) * φ ^ (-2 * (C : ℤ))) -
          3 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ ((t : ℤ) - 2 * (C : ℤ)))) -
          9 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ (-2 * (C : ℤ)))) := by ring
    _ = _ := by simp only [mul_z]

private lemma phi_neg_two_mul_karamataUpper_zpow (A t C : ℕ) :
    φ ^ (-2 : ℤ) * karamataUpper A t C =
      φ ^ (-2 : ℤ) - 3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2)) +
        φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ) - 2) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ) - 2) +
        3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2 * (A : ℤ) - 2)) +
        3 * ((1 / √5) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ) - 2)) +
        9 * φ ^ (-2 * (C : ℤ) - 2) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have mul_z (e : ℤ) : φ ^ (-2 : ℤ) * φ ^ e = φ ^ (e - 2) := by
    rw [← zpow_add₀ hne]; ring_nf
  rw [karamataUpper_zpow]
  calc
    φ ^ (-2 : ℤ) *
        (1 - 3 * ((1 / √5) * φ ^ (-(t : ℤ))) +
          φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) +
          3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2 * (A : ℤ))) +
          3 * ((1 / √5) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ))) +
          9 * φ ^ (-2 * (C : ℤ)))
      = φ ^ (-2 : ℤ) - 3 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ (-(t : ℤ)))) +
          (φ ^ (-2 : ℤ) * φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ))) +
          (φ ^ (-2 : ℤ) * φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) +
          3 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ (-(t : ℤ) - 2 * (A : ℤ)))) +
          3 * ((1 / √5) * (φ ^ (-2 : ℤ) * φ ^ ((t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ)))) +
          9 * (φ ^ (-2 : ℤ) * φ ^ (-2 * (C : ℤ))) := by ring
    _ = _ := by simp only [mul_z]

private lemma karamataUpper_eval (A t C : ℕ) (e1 e2 e3 e4 e5 e6 : ℤ)
    (h1 : -(t : ℤ) = e1) (h2 : -2 * (t : ℤ) - 2 * (A : ℤ) = e2)
    (h3 : 2 * (A : ℤ) - 2 * (C : ℤ) = e3) (h4 : -(t : ℤ) - 2 * (A : ℤ) = e4)
    (h5 : (t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ) = e5) (h6 : -2 * (C : ℤ) = e6) :
    karamataUpper A t C =
      1 - 3 * ((1 / √5) * φ ^ e1) + φ ^ e2 + φ ^ e3 +
        3 * ((1 / √5) * φ ^ e4) + 3 * ((1 / √5) * φ ^ e5) + 9 * φ ^ e6 := by
  rw [karamataUpper_zpow, h4, h5, h1, h2, h3, h6]

private lemma karamataLower_eval (A t C : ℕ) (e1 e2 e3 e4 e5 e6 e7 : ℤ)
    (h1 : -(t : ℤ) = e1) (h2 : -2 * (t : ℤ) - 2 * (A : ℤ) = e2)
    (h3 : 2 * (A : ℤ) - 2 * (C : ℤ) = e3) (h4 : -(t : ℤ) - 2 * (A : ℤ) = e4)
    (h5 : (t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ) = e5) (h6 : -2 * (C : ℤ) = e6)
    (h7 : (t : ℤ) - 2 * (C : ℤ) = e7) :
    karamataLower A t C =
      1 - 3 * ((1 / √5) * φ ^ e1) + φ ^ e2 + φ ^ e3 -
        3 * ((1 / √5) * φ ^ e4) - 3 * ((1 / √5) * φ ^ e5) -
        6 * φ ^ e6 - 3 * ((1 / √5) * φ ^ e7) - 9 * ((1 / √5) * φ ^ e6) := by
  rw [karamataLower_zpow, h4, h5, h7, h1, h2, h3, h6]

private lemma phi_neg_two_mul_karamataUpper_eval (A t C : ℕ) (e1 e2 e3 e4 e5 e6 : ℤ)
    (h1 : -(t : ℤ) - 2 = e1) (h2 : -2 * (t : ℤ) - 2 * (A : ℤ) - 2 = e2)
    (h3 : 2 * (A : ℤ) - 2 * (C : ℤ) - 2 = e3) (h4 : -(t : ℤ) - 2 * (A : ℤ) - 2 = e4)
    (h5 : (t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ) - 2 = e5) (h6 : -2 * (C : ℤ) - 2 = e6) :
    φ ^ (-2 : ℤ) * karamataUpper A t C =
      φ ^ (-2 : ℤ) - 3 * ((1 / √5) * φ ^ e1) + φ ^ e2 + φ ^ e3 +
        3 * ((1 / √5) * φ ^ e4) + 3 * ((1 / √5) * φ ^ e5) + 9 * φ ^ e6 := by
  rw [phi_neg_two_mul_karamataUpper_zpow, h4, h5, h1, h2, h3, h6]

private lemma phi_neg_two_mul_karamataLower_eval (A t C : ℕ) (e1 e2 e3 e4 e5 e6 e7 : ℤ)
    (h1 : -(t : ℤ) - 2 = e1) (h2 : -2 * (t : ℤ) - 2 * (A : ℤ) - 2 = e2)
    (h3 : 2 * (A : ℤ) - 2 * (C : ℤ) - 2 = e3) (h4 : -(t : ℤ) - 2 * (A : ℤ) - 2 = e4)
    (h5 : (t : ℤ) + 2 * (A : ℤ) - 2 * (C : ℤ) - 2 = e5) (h6 : -2 * (C : ℤ) - 2 = e6)
    (h7 : (t : ℤ) - 2 * (C : ℤ) - 2 = e7) :
    φ ^ (-2 : ℤ) * karamataLower A t C =
      φ ^ (-2 : ℤ) - 3 * ((1 / √5) * φ ^ e1) + φ ^ e2 + φ ^ e3 -
        3 * ((1 / √5) * φ ^ e4) - 3 * ((1 / √5) * φ ^ e5) -
        6 * φ ^ e6 - 3 * ((1 / √5) * φ ^ e7) - 9 * ((1 / √5) * φ ^ e6) := by
  rw [phi_neg_two_mul_karamataLower_zpow, h4, h5, h7, h1, h2, h3, h6]

private lemma goldenRatio_gt_tight : (161803398874989 / 100000000000000 : ℝ) < φ := by
  have hs : (223606797749978 / 100000000000000 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hdef : φ = (1 + √5) / 2 := rfl
  linarith

private lemma goldenRatio_lt_tight : φ < (161803398874990 / 100000000000000 : ℝ) := by
  have hs : √5 < (223606797749980 / 100000000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdef : φ = (1 + √5) / 2 := rfl
  linarith

private lemma karamataUpper_2_1_19_lt : karamataUpper 2 1 19 < 348 / 1000 := by
  rw [karamataUpper_eval 2 1 19 (-1) (-6) (-34) (-5) (-33) (-38)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-1), inv_sqrt_five_mul_goldenRatio_zpow (-5),
    inv_sqrt_five_mul_goldenRatio_zpow (-33), goldenRatio_zpow (-6),
    goldenRatio_zpow (-34), goldenRatio_zpow (-38)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma phi_neg_two_mul_karamataUpper_2_1_19_lt :
    φ ^ (-2 : ℤ) * karamataUpper 2 1 19 < 140 / 1000 := by
  rw [phi_neg_two_mul_karamataUpper_eval 2 1 19 (-3) (-8) (-36) (-7) (-35) (-40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-3), inv_sqrt_five_mul_goldenRatio_zpow (-7),
    inv_sqrt_five_mul_goldenRatio_zpow (-35), goldenRatio_zpow (-2), goldenRatio_zpow (-8),
    goldenRatio_zpow (-36), goldenRatio_zpow (-40)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataUpper_4_1_19_lt : karamataUpper 4 1 19 < 197 / 1000 := by
  rw [karamataUpper_eval 4 1 19 (-1) (-10) (-30) (-9) (-29) (-38)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-1), inv_sqrt_five_mul_goldenRatio_zpow (-9),
    inv_sqrt_five_mul_goldenRatio_zpow (-29), goldenRatio_zpow (-10),
    goldenRatio_zpow (-30), goldenRatio_zpow (-38)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataUpper_6_1_19_lt : karamataUpper 6 1 19 < 175 / 1000 := by
  rw [karamataUpper_eval 6 1 19 (-1) (-14) (-26) (-13) (-25) (-38)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-1), inv_sqrt_five_mul_goldenRatio_zpow (-13),
    inv_sqrt_five_mul_goldenRatio_zpow (-25), goldenRatio_zpow (-14),
    goldenRatio_zpow (-26), goldenRatio_zpow (-38)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataLower_3_2_18_gt : (178 / 1000 : ℝ) < φ ^ (-2 : ℤ) * karamataLower 3 2 18 := by
  rw [phi_neg_two_mul_karamataLower_eval 3 2 18 (-4) (-12) (-32) (-10) (-30) (-38) (-36)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-4), inv_sqrt_five_mul_goldenRatio_zpow (-10),
    inv_sqrt_five_mul_goldenRatio_zpow (-30), inv_sqrt_five_mul_goldenRatio_zpow (-36),
    inv_sqrt_five_mul_goldenRatio_zpow (-38), goldenRatio_zpow (-2), goldenRatio_zpow (-12),
    goldenRatio_zpow (-32), goldenRatio_zpow (-38)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataLower_3_3_18_gt : (255 / 1000 : ℝ) < φ ^ (-2 : ℤ) * karamataLower 3 3 18 := by
  rw [phi_neg_two_mul_karamataLower_eval 3 3 18 (-5) (-14) (-32) (-11) (-29) (-38) (-35)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-5), inv_sqrt_five_mul_goldenRatio_zpow (-11),
    inv_sqrt_five_mul_goldenRatio_zpow (-29), inv_sqrt_five_mul_goldenRatio_zpow (-35),
    inv_sqrt_five_mul_goldenRatio_zpow (-38), goldenRatio_zpow (-2), goldenRatio_zpow (-14),
    goldenRatio_zpow (-32), goldenRatio_zpow (-38)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataLower_3_6_18_gt : (351 / 1000 : ℝ) < φ ^ (-2 : ℤ) * karamataLower 3 6 18 := by
  rw [phi_neg_two_mul_karamataLower_eval 3 6 18 (-8) (-20) (-32) (-14) (-26) (-38) (-32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-8), inv_sqrt_five_mul_goldenRatio_zpow (-14),
    inv_sqrt_five_mul_goldenRatio_zpow (-26), inv_sqrt_five_mul_goldenRatio_zpow (-32),
    inv_sqrt_five_mul_goldenRatio_zpow (-38), goldenRatio_zpow (-2), goldenRatio_zpow (-20),
    goldenRatio_zpow (-32), goldenRatio_zpow (-38)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataLower_3_1_20_gt : (145 / 1000 : ℝ) < karamataLower 3 1 20 := by
  rw [karamataLower_eval 3 1 20 (-1) (-8) (-34) (-7) (-33) (-40) (-39)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-1), inv_sqrt_five_mul_goldenRatio_zpow (-7),
    inv_sqrt_five_mul_goldenRatio_zpow (-33), inv_sqrt_five_mul_goldenRatio_zpow (-39),
    inv_sqrt_five_mul_goldenRatio_zpow (-40), goldenRatio_zpow (-8), goldenRatio_zpow (-34),
    goldenRatio_zpow (-40)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataUpper_3_le4_19_lt {t : ℕ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    φ ^ (-2 : ℤ) * karamataUpper 3 t 19 < 340 / 1000 := by
  have hbound :
      φ ^ (-2 : ℤ) * karamataUpper 3 t 19 ≤
        φ ^ (-2 : ℤ) - 3 * ((1 / √5) * φ ^ (-6 : ℤ)) + φ ^ (-10 : ℤ) + φ ^ (-34 : ℤ) +
          3 * ((1 / √5) * φ ^ (-9 : ℤ)) + 3 * ((1 / √5) * φ ^ (-30 : ℤ)) +
          9 * φ ^ (-40 : ℤ) := by
    rw [phi_neg_two_mul_karamataUpper_zpow]
    have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : φ ^ (-6 : ℤ) ≤ φ ^ (-(t : ℤ) - 2) := zpow_le_zpow_goldenRatio (by omega)
    have h2 : φ ^ (-2 * (t : ℤ) - 2 * ((3 : ℕ) : ℤ) - 2) ≤ φ ^ (-10 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    have h3 : φ ^ (-(t : ℤ) - 2 * ((3 : ℕ) : ℤ) - 2) ≤ φ ^ (-9 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    have h4 : φ ^ ((t : ℤ) + 2 * ((3 : ℕ) : ℤ) - 2 * ((19 : ℕ) : ℤ) - 2) ≤ φ ^ (-30 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    have h1' : 3 * ((1 / √5) * φ ^ (-6 : ℤ)) ≤ 3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2)) := by
      gcongr
    have h3' : 3 * ((1 / √5) * φ ^ (-(t : ℤ) - 2 * ((3 : ℕ) : ℤ) - 2)) ≤
        3 * ((1 / √5) * φ ^ (-9 : ℤ)) := by gcongr
    have h4' : 3 * ((1 / √5) * φ ^ ((t : ℤ) + 2 * ((3 : ℕ) : ℤ) - 2 * ((19 : ℕ) : ℤ) - 2)) ≤
        3 * ((1 / √5) * φ ^ (-30 : ℤ)) := by gcongr
    have he3 : (2 * ((3 : ℕ) : ℤ) - 2 * ((19 : ℕ) : ℤ) - 2) = -34 := by norm_num
    have he6 : (-2 * ((19 : ℕ) : ℤ) - 2) = -40 := by norm_num
    rw [he3, he6]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (sub_le_sub_left h1' _) h2) le_rfl) h3') h4') le_rfl
  have hnum :
      φ ^ (-2 : ℤ) - 3 * ((1 / √5) * φ ^ (-6 : ℤ)) + φ ^ (-10 : ℤ) + φ ^ (-34 : ℤ) +
          3 * ((1 / √5) * φ ^ (-9 : ℤ)) + 3 * ((1 / √5) * φ ^ (-30 : ℤ)) +
          9 * φ ^ (-40 : ℤ) < 340 / 1000 := by
    rw [inv_sqrt_five_mul_goldenRatio_zpow (-6), inv_sqrt_five_mul_goldenRatio_zpow (-9),
      inv_sqrt_five_mul_goldenRatio_zpow (-30), goldenRatio_zpow (-2), goldenRatio_zpow (-10),
      goldenRatio_zpow (-34), goldenRatio_zpow (-40)]
    norm_num [Int.fib, Int.even_iff]
    linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]
  exact lt_of_le_of_lt hbound hnum

private lemma karamataUpper_3_5_19_lt : φ ^ (-2 : ℤ) * karamataUpper 3 5 19 < 340 / 1000 := by
  rw [phi_neg_two_mul_karamataUpper_eval 3 5 19 (-7) (-18) (-34) (-13) (-29) (-40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-7), inv_sqrt_five_mul_goldenRatio_zpow (-13),
    inv_sqrt_five_mul_goldenRatio_zpow (-29), goldenRatio_zpow (-2), goldenRatio_zpow (-18),
    goldenRatio_zpow (-34), goldenRatio_zpow (-40)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma karamataUpper_4_2_19_lt : φ ^ (-2 : ℤ) * karamataUpper 4 2 19 < 192 / 1000 := by
  rw [phi_neg_two_mul_karamataUpper_eval 4 2 19 (-4) (-14) (-32) (-12) (-30) (-40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    inv_sqrt_five_mul_goldenRatio_zpow (-4), inv_sqrt_five_mul_goldenRatio_zpow (-12),
    inv_sqrt_five_mul_goldenRatio_zpow (-30), goldenRatio_zpow (-2), goldenRatio_zpow (-14),
    goldenRatio_zpow (-32), goldenRatio_zpow (-40)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt_tight, goldenRatio_lt_tight]

private lemma fib_sq_ge_scale {c : ℕ} (hc : 19 ≤ c) :
    (9999 / 10000 : ℝ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) ≤ (Nat.fib c : ℝ) ^ 2 := by
  have hsq := (fib_sq_binet_bounds c).1
  have hpow : (20000 : ℝ) ≤ φ ^ (2 * (c : ℤ)) := by
    have h1 : φ ^ (38 : ℤ) ≤ φ ^ (2 * (c : ℤ)) := zpow_le_zpow_goldenRatio (by omega)
    rw [goldenRatio_zpow 38] at h1
    norm_num [Int.fib] at h1
    linarith [goldenRatio_gt]
  linarith

private lemma fib_sq_le_scale {c : ℕ} (hc : 19 ≤ c) :
    (Nat.fib c : ℝ) ^ 2 ≤ (10001 / 10000 : ℝ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) := by
  have hsq := (fib_sq_binet_bounds c).2
  have hpow : (30000 : ℝ) ≤ φ ^ (2 * (c : ℤ)) := by
    have h1 : φ ^ (38 : ℤ) ≤ φ ^ (2 * (c : ℤ)) := zpow_le_zpow_goldenRatio (by omega)
    rw [goldenRatio_zpow 38] at h1
    norm_num [Int.fib] at h1
    linarith [goldenRatio_gt]
  linarith

private lemma scale_c'_eq_sub_one {c c' : ℕ} (hcc' : c' = c - 1) (hc : 1 ≤ c) :
    (1 / 5 : ℝ) * φ ^ (2 * (c' : ℤ)) = φ ^ (-2 : ℤ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) := by
  have hc'Z : (c' : ℤ) = (c : ℤ) - 1 := by omega
  have hp : φ ^ (-2 : ℤ) * φ ^ (2 * (c : ℤ)) = φ ^ (2 * (c' : ℤ)) := by
    rw [← zpow_add₀ Real.goldenRatio_ne_zero, hc'Z]
    ring_nf
  linarith

private lemma karamata_contr {m a b c a' b' c' A t C A' t' C' : ℕ}
    (hle1 : (m : ℤ) ≤ markoffFibM a b c) (hle2 : markoffFibM a' b' c' ≤ (m : ℤ))
    (hcc' : c' = c - 1) (hc1 : 1 ≤ c)
    (ht : 1 ≤ t) (hAa : A ≤ a) (hab : a ≤ b) (hbc : c = a + b + t) (hCc : C ≤ c)
    (ht' : 1 ≤ t') (hAa' : A' ≤ a') (hab' : a' ≤ b') (hbc' : c' = a' + b' + t') (hCc' : C' ≤ c')
    (hgap : karamataUpper A t C < φ ^ (-2 : ℤ) * karamataLower A' t' C') : False := by
  have hup := markoffFibM_le_karamataUpper (A := A) (t := t) (C := C) ht hAa hab hbc hCc
  have hlo := karamataLower_le_markoffFibM (A := A') (t := t') (C := C') ht' hAa' hab' hbc' hCc'
  have hm1 : (m : ℝ) ≤ (markoffFibM a b c : ℝ) := by exact_mod_cast hle1
  have hm2 : (markoffFibM a' b' c' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle2
  rw [scale_c'_eq_sub_one hcc' hc1] at hlo
  have hpos : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
    have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
    positivity
  have hlt := mul_lt_mul_of_pos_right hgap hpos
  linarith

private lemma karamata_contr_rev {m a b c a' b' c' A t C A' t' C' : ℕ}
    (hle1 : markoffFibM a b c ≤ (m : ℤ)) (hle2 : (m : ℤ) ≤ markoffFibM a' b' c')
    (hcc' : c' = c - 1) (hc1 : 1 ≤ c)
    (ht : 1 ≤ t) (hAa : A ≤ a) (hab : a ≤ b) (hbc : c = a + b + t) (hCc : C ≤ c)
    (ht' : 1 ≤ t') (hAa' : A' ≤ a') (hab' : a' ≤ b') (hbc' : c' = a' + b' + t') (hCc' : C' ≤ c')
    (hgap : φ ^ (-2 : ℤ) * karamataUpper A' t' C' < karamataLower A t C) : False := by
  have hlo := karamataLower_le_markoffFibM (A := A) (t := t) (C := C) ht hAa hab hbc hCc
  have hup := markoffFibM_le_karamataUpper (A := A') (t := t') (C := C') ht' hAa' hab' hbc' hCc'
  have hm1 : (markoffFibM a b c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle1
  have hm2 : (m : ℝ) ≤ (markoffFibM a' b' c' : ℝ) := by exact_mod_cast hle2
  rw [scale_c'_eq_sub_one hcc' hc1] at hup
  have hpos : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
    have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
    positivity
  have hlt := mul_lt_mul_of_pos_right hgap hpos
  linarith

/-! ### Index-sum constraints when `c' = c - 1` -/

private lemma m_three_or_five_upper_scale {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' = c - 1) (ha : a = 3 ∨ a = 5) (hc19 : 19 ≤ c) :
    (m : ℝ) ≤ (17 / 100 : ℝ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) := by
  have hab : a + b = c - 1 := add_eq_sub_one_of_c_eq_sub_one h1 h2 hcc' (by omega)
  obtain ⟨⟨_, _, _, _, heq1⟩, _⟩ := h1
  have hfc_pos : 0 < (Nat.fib c : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
  have hfc_ge : (4181 : ℝ) ≤ (Nat.fib c : ℝ) := by
    exact_mod_cast (by decide : 4181 ≤ Nat.fib 19).trans (Nat.fib_mono hc19)
  have hdiv_le : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤ 169 / 1000 := by
    rcases ha with rfl | rfl
    · have hb_eq : b = c - 4 := by omega
      subst hb_eq
      have hdiv : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 =
          (markoffFibM 3 (c - 4) c : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
        have : (m : ℝ) = (markoffFibM 3 (c - 4) c : ℝ) := by exact_mod_cast heq1.symm
        exact congrArg (fun x : ℝ ↦ x / (Nat.fib c : ℝ) ^ 2) this
      rw [hdiv, markoffFibM_div_fib_sq (by omega : 1 ≤ c),
        div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))))]
      obtain ⟨hl4, hu4⟩ := fib_sub_four_div_bounds_19 hc19
      have hfib3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib]
      rw [hfib3]
      have h3c : (2 / (Nat.fib c : ℝ)) ^ 2 ≤ (2 / 4181 : ℝ) ^ 2 := by gcongr
      nlinarith
    · have hb_eq : b = c - 6 := by omega
      subst hb_eq
      have hdiv : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 =
          (markoffFibM 5 (c - 6) c : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
        have : (m : ℝ) = (markoffFibM 5 (c - 6) c : ℝ) := by exact_mod_cast heq1.symm
        exact congrArg (fun x : ℝ ↦ x / (Nat.fib c : ℝ) ^ 2) this
      rw [hdiv, markoffFibM_div_fib_sq (by omega : 1 ≤ c),
        div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))))]
      obtain ⟨hl6, hu6⟩ := fib_sub_six_div_bounds_19 hc19
      have hfib5 : (Nat.fib 5 : ℝ) = 5 := by norm_num [Nat.fib]
      rw [hfib5]
      have h5c : (5 / (Nat.fib c : ℝ)) ^ 2 ≤ (5 / 4181 : ℝ) ^ 2 := by gcongr
      nlinarith
  have hm_le : (m : ℝ) ≤ (169 / 1000 : ℝ) * (Nat.fib c : ℝ) ^ 2 :=
    (div_le_iff₀ hfc_pos).mp hdiv_le
  have hscale := fib_sq_le_scale hc19
  have hpow_pos : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
    have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
    positivity
  nlinarith

private lemma sum_a'_b'_a'_eq_two_contr {m a b c b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m 2 b' c')
    (hcc' : c' = c - 1) (ha3 : 3 ≤ a) (hb' : 2 + b' + 2 ≤ c') (hc19 : 19 ≤ c) : False := by
  have hab : a + b = c - 1 := add_eq_sub_one_of_c_eq_sub_one h1 h2 hcc' (by omega)
  have h1_copy := h1
  have h2_copy := h2
  obtain ⟨⟨_, _, hab1, _, heq1⟩, _⟩ := h1
  obtain ⟨⟨_, _, hb'2, _, heq2⟩, _⟩ := h2
  have hpow_pos : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
    have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
    positivity
  have hm_up : (m : ℝ) ≤ (197 / 1000 : ℝ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) := by
    rcases eq_or_lt_of_le ha3 with rfl | ha4
    · have h3 := m_three_or_five_upper_scale h1_copy h2_copy hcc' (Or.inl rfl) hc19
      nlinarith
    · have hku := markoffFibM_le_karamataUpper (A := 4) (t := 1) (C := 19)
        le_rfl ha4 hab1 (by omega) hc19
      have hm_eq : (m : ℝ) = (markoffFibM a b c : ℝ) := by exact_mod_cast heq1.symm
      rw [← hm_eq] at hku
      have hlt := mul_lt_mul_of_pos_right karamataUpper_4_1_19_lt hpow_pos
      linarith
  have hlo_m : markoffFibM 2 (c - 5) (c - 1) ≤ markoffFibM 2 b' c' := by
    rw [hcc']
    exact (markoffFibM_anti_left_right le_rfl hb'2 le_rfl (by omega) (by omega) (by omega)).1
  have hfc_pos : 0 < (Nat.fib c : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
  have hlo_div : (markoffFibM 2 (c - 5) (c - 1) : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤
      (m : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
    have : (markoffFibM 2 (c - 5) (c - 1) : ℝ) ≤ (m : ℝ) := by
      have : markoffFibM 2 (c - 5) (c - 1) ≤ (m : ℤ) := heq2 ▸ hlo_m
      exact_mod_cast this
    exact div_le_div_of_nonneg_right this hfc_pos.le
  rw [markoffFibM_div_fib_sq (by omega : 1 ≤ c)] at hlo_div
  obtain ⟨hl1, hu1⟩ := fib_sub_one_div_bounds_19 hc19
  obtain ⟨hl5, hu5⟩ := fib_sub_five_div_bounds_19 hc19
  have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num [Nat.fib]
  rw [hfib2] at hlo_div
  have hpos2 : 0 ≤ (1 / (Nat.fib c : ℝ)) ^ 2 := sq_nonneg _
  have hm_div_lo : (22 / 100 : ℝ) ≤ (m : ℝ) / (Nat.fib c : ℝ) ^ 2 := by nlinarith
  have hm_ge_fsq : (22 / 100 : ℝ) * (Nat.fib c : ℝ) ^ 2 ≤ (m : ℝ) :=
    (le_div_iff₀ hfc_pos).mp hm_div_lo
  have hscale := fib_sq_ge_scale hc19
  nlinarith

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' = c - 1`,
`(a, a') ≠ (2, 2)`, and `c ≥ 19`:
- if `a ≠ 2` and `a ≠ 4`, then `a' + b' = c' - 1`;
- if `a = 4`, then `a' + b' = c' - 1` or `a' + b' = c' - 2`;
- if `a = 2`, then `a' + b' + 1 ≤ c' ≤ a' + b' + 5`. -/
theorem sum_a'_b'_cases_of_c_eq_sub_one {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' = c - 1) (hna : ¬ (a = 2 ∧ a' = 2)) (hc19 : 19 ≤ c) :
    (a ≠ 2 ∧ a ≠ 4 → a' + b' = c' - 1) ∧
      (a = 4 → a' + b' = c' - 1 ∨ a' + b' = c' - 2) ∧
      (a = 2 → a' + b' + 1 ≤ c' ∧ c' ≤ a' + b' + 5) := by
  have hab : a + b = c - 1 := add_eq_sub_one_of_c_eq_sub_one h1 h2 hcc' (by omega)
  have h1_copy := h1
  have h2_copy := h2
  obtain ⟨⟨hm, ha', hab', hbc', heq2⟩, _⟩ := h2
  obtain ⟨⟨_, ha, hab1, _, heq1⟩, _⟩ := h1
  have hmin2 := ((isMinimalMarkoffFibIndices_cases_iff hm ha' hab' hbc').mp h2_copy).2
  have habc' : a' + b' + 1 ≤ c' := by
    rcases hmin2 with h | ⟨_, _, rfl⟩
    · exact h
    · omega
  refine ⟨fun ⟨ha_ne2, ha_ne4⟩ ↦ ?_, fun ha_eq4 ↦ ?_, fun ha_eq2 ↦ ?_⟩
  · by_contra hne
    have habc'2 : a' + b' + 2 ≤ c' := by omega
    rcases eq_or_lt_of_le ha' with rfl | ha'3
    · exact sum_a'_b'_a'_eq_two_contr h1_copy h2_copy hcc' (by omega) habc'2 hc19
    · have hborder' : markoffFibM a' (c' - a' - 2) c' ≤ markoffFibM a' b' c' :=
        markoffFibM_ge_border ha' hab' habc'2
      have hborder'_eq : markoffFibM a' (c' - a' - 2) c' ≤ (m : ℤ) := heq2 ▸ hborder'
      by_cases ha35 : a = 3 ∨ a = 5
      · have hup := m_three_or_five_upper_scale h1_copy h2_copy hcc' ha35 hc19
        have hlo := karamataLower_le_markoffFibM (A := 3) (t := 2) (C := 18) (a := a')
          (b := c' - a' - 2) (c := c') (by omega) ha'3 (by omega) (by omega) (by omega)
        have hm_lo : (m : ℝ) ≥ (markoffFibM a' (c' - a' - 2) c' : ℝ) := by
          exact_mod_cast hborder'_eq
        rw [scale_c'_eq_sub_one hcc' (by omega)] at hlo
        have hpos : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
          have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
          positivity
        have hlt := mul_lt_mul_of_pos_right karamataLower_3_2_18_gt hpos
        linarith
      · have ha6 : 6 ≤ a := by omega
        exact karamata_contr (A := 6) (t := 1) (C := 19) (A' := 3) (t' := 2) (C' := 18)
          heq1.symm.le hborder'_eq hcc' (by omega) le_rfl ha6 hab1 (by omega) hc19
          (by omega) ha'3 (by omega) (by omega) (by omega)
          (by linarith [karamataUpper_6_1_19_lt, karamataLower_3_2_18_gt])
  · subst ha_eq4
    by_contra hne
    have habc'3 : a' + b' + 3 ≤ c' := by omega
    rcases eq_or_lt_of_le ha' with rfl | ha'3
    · exact sum_a'_b'_a'_eq_two_contr h1_copy h2_copy hcc' (by omega) (by omega) hc19
    · have hborder' : markoffFibM a' (c' - a' - 3) c' ≤ markoffFibM a' b' c' :=
        markoffFibM_ge_border ha' hab' habc'3
      have hborder'_eq : markoffFibM a' (c' - a' - 3) c' ≤ (m : ℤ) := heq2 ▸ hborder'
      exact karamata_contr (A := 4) (t := 1) (C := 19) (A' := 3) (t' := 3) (C' := 18)
        heq1.symm.le hborder'_eq hcc' (by omega) le_rfl le_rfl hab1 (by omega) hc19
        (by omega) ha'3 (by omega) (by omega) (by omega)
        (by linarith [karamataUpper_4_1_19_lt, karamataLower_3_3_18_gt])
  · subst ha_eq2
    refine ⟨habc', ?_⟩
    by_contra hlt
    have habc'6 : a' + b' + 6 ≤ c' := by omega
    have ha'3 : 3 ≤ a' := by omega
    have hborder' : markoffFibM a' (c' - a' - 6) c' ≤ markoffFibM a' b' c' :=
      markoffFibM_ge_border ha' hab' habc'6
    have hborder'_eq : markoffFibM a' (c' - a' - 6) c' ≤ (m : ℤ) := heq2 ▸ hborder'
    exact karamata_contr (A := 2) (t := 1) (C := 19) (A' := 3) (t' := 6) (C' := 18)
      heq1.symm.le hborder'_eq hcc' (by omega) le_rfl le_rfl hab1 (by omega) hc19
      (by omega) ha'3 (by omega) (by omega) (by omega)
      (by linarith [karamataUpper_2_1_19_lt, karamataLower_3_6_18_gt])

/-! ### Exclusion of `(a, a') = (2, 2)` when `c' = c - 1` -/

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' = c - 1` and
`c ≥ 11`, we cannot have `a = 2` and `a' = 2`. -/
theorem not_a_eq_two_and_a'_eq_two_of_c_eq_sub_one {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' = c - 1) (hc11 : 11 ≤ c) :
    ¬ (a = 2 ∧ a' = 2) := by
  rintro ⟨rfl, rfl⟩
  have hab : 2 + b = c - 1 := add_eq_sub_one_of_c_eq_sub_one h1 h2 hcc' (by omega)
  have hb_eq : b = c - 3 := by omega
  subst hb_eq
  obtain ⟨⟨_, _, _, _, heq1⟩, _⟩ := h1
  obtain ⟨⟨_, _, _, hb'c', heq2⟩, _⟩ := h2
  subst hcc'
  let n := c - 1
  have hn10 : 10 ≤ n := by omega
  have hc_eq : c = n + 1 := by omega
  have hc3_eq : c - 3 = n - 2 := by omega
  have hc4_eq : c - 4 = n - 3 := by omega
  have hc8_eq : c - 8 = n - 7 := by omega
  have hc9_eq : c - 9 = n - 8 := by omega
  have hm_eq : markoffFibM 2 (n - 2) (n + 1) = markoffFibM 2 b' n := by
    rw [← hc3_eq, ← hc_eq]
    exact heq1.trans heq2.symm
  rw [markoffFibM_def, markoffFibM_def, show (Nat.fib 2 : ℤ) = 1 from rfl] at hm_eq
  have hv := vajda_fib (n - 2) 4 1
  have hv1 : n - 2 + 4 = n + 2 := by omega
  have hv2 : n - 2 + 1 = n - 1 := by omega
  have hv3 : n - 2 + 4 + 1 = n + 3 := by omega
  rw [hv3, hv1, hv2, show (Nat.fib 4 : ℤ) = 3 from rfl,
    show (Nat.fib 1 : ℤ) = 1 from rfl] at hv
  have hf_n1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := by
    simpa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] using
      Nat.fib_add_two (n := n - 1)
  have hf_n2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hf_n3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hf_n : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
    simpa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] using
      Nat.fib_add_two (n := n - 2)
  have hf_n1_sub : Nat.fib (n - 1) = Nat.fib (n - 3) + Nat.fib (n - 2) := by
    simpa [show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] using
      Nat.fib_add_two (n := n - 3)
  have hsq_diff : (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib n : ℤ) ^ 2 =
      (Nat.fib (n + 2) : ℤ) * (Nat.fib (n - 1) : ℤ) := by
    have h1Z : (Nat.fib (n + 1) : ℤ) = (Nat.fib (n - 1) : ℤ) + (Nat.fib n : ℤ) := by
      exact_mod_cast hf_n1
    have h2Z : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast hf_n2
    nlinarith only [h1Z, h2Z]
  have hk_id :
      (Nat.fib b' : ℤ) ^ 2 - 3 * (Nat.fib b' : ℤ) * (Nat.fib n : ℤ) =
        -(Nat.fib (n - 2) : ℤ) * (Nat.fib (n - 3) : ℤ) + 3 * (-1 : ℤ) ^ (n - 2) := by
    have h1Z : (Nat.fib (n + 1) : ℤ) = (Nat.fib (n - 1) : ℤ) + (Nat.fib n : ℤ) := by
      exact_mod_cast hf_n1
    have h2Z : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast hf_n2
    have h3Z : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
      exact_mod_cast hf_n3
    have hn1Z : (Nat.fib (n - 1) : ℤ) = (Nat.fib (n - 3) : ℤ) + (Nat.fib (n - 2) : ℤ) := by
      exact_mod_cast hf_n1_sub
    linear_combination -hm_eq + hsq_diff + hv +
      (Nat.fib (n - 2) : ℤ) * (h3Z + h2Z - h1Z - hn1Z)
  have hk_cast :
      ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 - 3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) =
        -((Nat.fib (n - 2) : ℝ) / (Nat.fib n : ℝ)) * ((Nat.fib (n - 3) : ℝ) / (Nat.fib n : ℝ)) +
          3 * (-1 : ℝ) ^ (n - 2) / (Nat.fib n : ℝ) ^ 2 := by
    have hfn_ne : (Nat.fib n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.fib_pos.mpr (by omega)))
    have hkR : (Nat.fib b' : ℝ) ^ 2 - 3 * (Nat.fib b' : ℝ) * (Nat.fib n : ℝ) =
        -(Nat.fib (n - 2) : ℝ) * (Nat.fib (n - 3) : ℝ) + 3 * (-1 : ℝ) ^ (n - 2) := by
      exact_mod_cast hk_id
    calc
      ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 - 3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ))
        = ((Nat.fib b' : ℝ) ^ 2 - 3 * (Nat.fib b' : ℝ) * (Nat.fib n : ℝ)) /
            (Nat.fib n : ℝ) ^ 2 := by field_simp [hfn_ne]
      _ = (-(Nat.fib (n - 2) : ℝ) * (Nat.fib (n - 3) : ℝ) + 3 * (-1 : ℝ) ^ (n - 2)) /
            (Nat.fib n : ℝ) ^ 2 := by rw [hkR]
      _ = -((Nat.fib (n - 2) : ℝ) / (Nat.fib n : ℝ)) * ((Nat.fib (n - 3) : ℝ) / (Nat.fib n : ℝ)) +
            3 * (-1 : ℝ) ^ (n - 2) / (Nat.fib n : ℝ) ^ 2 := by field_simp [hfn_ne]
  have hpow_bounds : (-1 : ℝ) ≤ (-1 : ℝ) ^ (n - 2) ∧ (-1 : ℝ) ^ (n - 2) ≤ 1 := by
    rcases Nat.even_or_odd (n - 2) with hev | hodd
    · rw [hev.neg_one_pow]; norm_num
    · rw [hodd.neg_one_pow]; norm_num
  have hfn_ge : (55 : ℝ) ≤ (Nat.fib n : ℝ) := by
    exact_mod_cast (by decide : 55 ≤ Nat.fib 10).trans (Nat.fib_mono hn10)
  have hfn_sq_pos : 0 < (Nat.fib n : ℝ) ^ 2 := by positivity
  have herr_hi : 3 * (-1 : ℝ) ^ (n - 2) / (Nat.fib n : ℝ) ^ 2 ≤ 1 / 1000 := by
    rw [div_le_iff₀ hfn_sq_pos]
    nlinarith
  have herr_lo : -(1 / 1000 : ℝ) ≤ 3 * (-1 : ℝ) ^ (n - 2) / (Nat.fib n : ℝ) ^ 2 := by
    rw [le_div_iff₀ hfn_sq_pos]
    nlinarith
  obtain ⟨hl2, hu2⟩ := fib_sub_two_div_bounds_10 hn10
  obtain ⟨hl3, hu3⟩ := fib_sub_three_div_bounds_10 hn10
  obtain ⟨hl7, hu7⟩ := fib_sub_seven_div_bounds_10 hn10
  obtain ⟨hl8, hu8⟩ := fib_sub_eight_div_bounds_10 hn10
  have hmid_hi :
      ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 - 3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ≤
        -(88 / 1000) := by
    have h1 := fib_div_nonneg (n - 2) n
    have h2' := fib_div_nonneg (n - 3) n
    nlinarith
  have hmid_lo :
      -(92 / 1000 : ℝ) ≤
        ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 - 3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) := by
    have h1 := fib_div_nonneg (n - 2) n
    have h2' := fib_div_nonneg (n - 3) n
    nlinarith
  rcases le_or_gt b' (n - 8) with hb'_le | hb'_gt
  · have hfb'_le : (Nat.fib b' : ℝ) / (Nat.fib n : ℝ) ≤
        (Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ) := fib_div_mono hb'_le
    have hfb'_nn := fib_div_nonneg b' n
    have hquad_le :
        ((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
            3 * ((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ)) ≤
          ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
            3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) := by
      have hid :
          (((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
              3 * ((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ))) -
            (((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
              3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ))) =
          ((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ) - (Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) *
            ((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ) + (Nat.fib b' : ℝ) / (Nat.fib n : ℝ) - 3) := by
        ring
      have hprod :
          ((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ) - (Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) *
            ((Nat.fib (n - 8) : ℝ) / (Nat.fib n : ℝ) +
              (Nat.fib b' : ℝ) / (Nat.fib n : ℝ) - 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hfb'_le])
          (by linarith only [hfb'_le, hu8])
      linarith only [hid, hprod]
    nlinarith only [hmid_hi, hquad_le, hl8, hu8]
  · have hb'_ge : n - 7 ≤ b' := by omega
    have hfb'_ge : (Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ) ≤
        (Nat.fib b' : ℝ) / (Nat.fib n : ℝ) := fib_div_mono hb'_ge
    have hfb'_le1 : (Nat.fib b' : ℝ) / (Nat.fib n : ℝ) ≤ 1 := by
      have hle : (Nat.fib b' : ℝ) ≤ (Nat.fib n : ℝ) := Nat.cast_le.mpr (Nat.fib_mono hb'c')
      exact (div_le_one (by linarith only [hfn_ge])).mpr hle
    have hquad_le :
        ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
            3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ≤
          ((Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
            3 * ((Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ)) := by
      have hid :
          (((Nat.fib b' : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
              3 * ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ))) -
            (((Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ)) ^ 2 -
              3 * ((Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ))) =
          ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ) - (Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ)) *
            ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ) +
              (Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ) - 3) := by
        ring
      have hprod :
          ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ) - (Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ)) *
            ((Nat.fib b' : ℝ) / (Nat.fib n : ℝ) +
              (Nat.fib (n - 7) : ℝ) / (Nat.fib n : ℝ) - 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hfb'_ge])
          (by linarith only [hfb'_le1, hu7])
      linarith only [hid, hprod]
    nlinarith only [hmid_lo, hquad_le, hl7, hu7]

/-! ### Equality of maximal indices for `c ≥ 20` -/

private lemma c_eq_c'_case_two_contr {m b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m 2 b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' = c - 1) (ha'3 : 3 ≤ a') (hsum' : a' + b' + 1 ≤ c' ∧ c' ≤ a' + b' + 5)
    (hc20 : 20 ≤ c) : False := by
  have hab : 2 + b = c - 1 := add_eq_sub_one_of_c_eq_sub_one h1 h2 hcc' (by omega)
  have hb_eq : b = c - 3 := by omega
  subst hb_eq
  obtain ⟨⟨_, _, _, _, heq1⟩, _⟩ := h1
  obtain ⟨⟨_, _, hab', _, heq2⟩, _⟩ := h2
  have hfc_pos : 0 < (Nat.fib c : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
  have hdiv : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 =
      (markoffFibM 2 (c - 3) c : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
    have : (m : ℝ) = (markoffFibM 2 (c - 3) c : ℝ) := by exact_mod_cast heq1.symm
    exact congrArg (fun x : ℝ ↦ x / (Nat.fib c : ℝ) ^ 2) this
  rw [markoffFibM_div_fib_sq (by omega : 1 ≤ c),
    div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))))] at hdiv
  have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num [Nat.fib]
  rw [hfib2] at hdiv
  obtain ⟨hl3, hu3⟩ := fib_sub_three_div_bounds_20 hc20
  have hpos2 : 0 ≤ (1 / (Nat.fib c : ℝ)) ^ 2 := sq_nonneg _
  have hm_div_ge : (3475 / 10000 : ℝ) ≤ (m : ℝ) / (Nat.fib c : ℝ) ^ 2 := by nlinarith
  have hm_ge_fsq : (3475 / 10000 : ℝ) * (Nat.fib c : ℝ) ^ 2 ≤ (m : ℝ) :=
    (le_div_iff₀ hfc_pos).mp hm_div_ge
  have hscale := fib_sq_ge_scale (by omega : 19 ≤ c)
  have hpow_pos : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
    have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
    positivity
  have hm_lo : (347 / 1000 : ℝ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) ≤ (m : ℝ) := by nlinarith
  let t' := c' - (a' + b')
  have ht'1 : 1 ≤ t' := by omega
  have ht'5 : t' ≤ 5 := by omega
  have hc'_eq : c' = a' + b' + t' := by omega
  have hup := markoffFibM_le_karamataUpper (A := 3) (t := t') (C := 19)
    (a := a') (b := b') (c := c') ht'1 ha'3 hab' hc'_eq (by omega)
  have hm_up : (m : ℝ) ≤ karamataUpper 3 t' 19 * ((1 / 5 : ℝ) * φ ^ (2 * (c' : ℤ))) := by
    have : (m : ℝ) = (markoffFibM a' b' c' : ℝ) := by exact_mod_cast heq2.symm
    rwa [this]
  rw [scale_c'_eq_sub_one hcc' (by omega)] at hm_up
  have hku_lt : φ ^ (-2 : ℤ) * karamataUpper 3 t' 19 < 340 / 1000 := by
    rcases le_or_gt t' 4 with ht'4 | ht'gt4
    · exact karamataUpper_3_le4_19_lt ht'1 ht'4
    · have ht'eq : t' = 5 := by omega
      rw [ht'eq]
      exact karamataUpper_3_5_19_lt
  have hlt := mul_lt_mul_of_pos_right hku_lt hpow_pos
  linarith

private lemma c_eq_c'_case_four_contr {m c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m 4 (c - 5) c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' = c - 1) (hsum' : a' + b' = c' - 2) (hc20 : 20 ≤ c) : False := by
  obtain ⟨⟨_, _, _, _, heq1⟩, _⟩ := h1
  obtain ⟨⟨_, ha', hab', _, heq2⟩, _⟩ := h2
  have hfc_pos : 0 < (Nat.fib c : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
  have hfc_ge : (6765 : ℝ) ≤ (Nat.fib c : ℝ) := by
    exact_mod_cast (by decide : 6765 ≤ Nat.fib 20).trans (Nat.fib_mono hc20)
  have hdiv1 : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 =
      (markoffFibM 4 (c - 5) c : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
    have : (m : ℝ) = (markoffFibM 4 (c - 5) c : ℝ) := by exact_mod_cast heq1.symm
    exact congrArg (fun x : ℝ ↦ x / (Nat.fib c : ℝ) ^ 2) this
  rw [markoffFibM_div_fib_sq (by omega : 1 ≤ c),
    div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))))] at hdiv1
  obtain ⟨hl1, hu1⟩ := fib_sub_one_div_bounds_20 hc20
  obtain ⟨hl5, hu5⟩ := fib_sub_five_div_bounds_20 hc20
  obtain ⟨hl6, hu6⟩ := fib_sub_six_div_bounds_20 hc20
  have hfib4 : (Nat.fib 4 : ℝ) = 3 := by norm_num [Nat.fib]
  rw [hfib4] at hdiv1
  have h4c : (3 / (Nat.fib c : ℝ)) ^ 2 ≤ (3 / 6765 : ℝ) ^ 2 := by gcongr
  have hpos4 : 0 ≤ (3 / (Nat.fib c : ℝ)) ^ 2 := sq_nonneg _
  have hm_div_lo : (1965 / 10000 : ℝ) ≤ (m : ℝ) / (Nat.fib c : ℝ) ^ 2 := by nlinarith
  have hm_div_hi : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 ≤ 1967 / 10000 := by nlinarith
  rcases eq_or_lt_of_le ha' with rfl | ha'3
  · have hb'_eq : b' = c - 5 := by omega
    subst hb'_eq
    subst hcc'
    have hdiv2 : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 =
        (markoffFibM 2 (c - 5) (c - 1) : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
      have : (m : ℝ) = (markoffFibM 2 (c - 5) (c - 1) : ℝ) := by exact_mod_cast heq2.symm
      exact congrArg (fun x : ℝ ↦ x / (Nat.fib c : ℝ) ^ 2) this
    rw [markoffFibM_div_fib_sq (by omega : 1 ≤ c)] at hdiv2
    have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num [Nat.fib]
    rw [hfib2] at hdiv2
    have hpos2 : 0 ≤ (1 / (Nat.fib c : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  · rcases eq_or_lt_of_le (show 3 ≤ a' by omega) with rfl | ha'4
    · have hb'_eq : b' = c - 6 := by omega
      subst hb'_eq
      subst hcc'
      have hdiv2 : (m : ℝ) / (Nat.fib c : ℝ) ^ 2 =
          (markoffFibM 3 (c - 6) (c - 1) : ℝ) / (Nat.fib c : ℝ) ^ 2 := by
        have : (m : ℝ) = (markoffFibM 3 (c - 6) (c - 1) : ℝ) := by exact_mod_cast heq2.symm
        exact congrArg (fun x : ℝ ↦ x / (Nat.fib c : ℝ) ^ 2) this
      rw [markoffFibM_div_fib_sq (by omega : 1 ≤ c)] at hdiv2
      have hfib3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib]
      rw [hfib3] at hdiv2
      have h3c : (2 / (Nat.fib c : ℝ)) ^ 2 ≤ (2 / 6765 : ℝ) ^ 2 := by gcongr
      nlinarith
    · have hm_ge_fsq : (1965 / 10000 : ℝ) * (Nat.fib c : ℝ) ^ 2 ≤ (m : ℝ) :=
        (le_div_iff₀ hfc_pos).mp hm_div_lo
      have hscale := fib_sq_ge_scale (by omega : 19 ≤ c)
      have hpow_pos : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
        have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
        positivity
      have hm_lo : (196 / 1000 : ℝ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) ≤ (m : ℝ) := by nlinarith
      have hup := markoffFibM_le_karamataUpper (A := 4) (t := 2) (C := 19)
        (a := a') (b := b') (c := c') (by omega) ha'4 hab' (by omega) (by omega)
      have hm_up : (m : ℝ) ≤ karamataUpper 4 2 19 * ((1 / 5 : ℝ) * φ ^ (2 * (c' : ℤ))) := by
        have : (m : ℝ) = (markoffFibM a' b' c' : ℝ) := by exact_mod_cast heq2.symm
        rwa [this]
      rw [scale_c'_eq_sub_one hcc' (by omega)] at hm_up
      have hlt := mul_lt_mul_of_pos_right karamataUpper_4_2_19_lt hpow_pos
      linarith

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' ≤ c` and
`c ≥ 20`, we have `c = c'`. -/
theorem c_eq_c'_of_twenty_le {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' ≤ c) (hc20 : 20 ≤ c) :
    c = c' := by
  rcases c_eq_or_sub_one_of_ten_le h1 h2 hcc' (by omega) with rfl | hcc'1
  · rfl
  · exfalso
    have hab : a + b = c - 1 := add_eq_sub_one_of_c_eq_sub_one h1 h2 hcc'1 (by omega)
    have hna : ¬ (a = 2 ∧ a' = 2) :=
      not_a_eq_two_and_a'_eq_two_of_c_eq_sub_one h1 h2 hcc'1 (by omega)
    obtain ⟨hne24, heq4, heq2⟩ :=
      sum_a'_b'_cases_of_c_eq_sub_one h1 h2 hcc'1 hna (by omega)
    have h1_copy := h1
    have h2_copy := h2
    obtain ⟨⟨_, ha, hab1, _, heq1⟩, _⟩ := h1
    obtain ⟨⟨_, ha', hab', _, heq2'⟩, _⟩ := h2
    rcases eq_or_lt_of_le ha with rfl | ha3
    · exact c_eq_c'_case_two_contr h1_copy h2_copy hcc'1 (by omega) (heq2 rfl) hc20
    · by_cases ha4 : a = 4
      · rcases heq4 ha4 with hsum1 | hsum2
        · exact karamata_contr_rev (A := 3) (t := 1) (C := 20) (A' := 2) (t' := 1) (C' := 19)
            heq1.le heq2'.symm.le hcc'1 (by omega) le_rfl (by omega) hab1
            (by omega) hc20 le_rfl ha' hab' (by omega) (by omega)
            (by linarith [phi_neg_two_mul_karamataUpper_2_1_19_lt, karamataLower_3_1_20_gt])
        · subst ha4
          have hb_eq : b = c - 5 := by omega
          subst hb_eq
          exact c_eq_c'_case_four_contr h1_copy h2_copy hcc'1 hsum2 hc20
      · have hsum1 := hne24 ⟨by omega, ha4⟩
        exact karamata_contr_rev (A := 3) (t := 1) (C := 20) (A' := 2) (t' := 1) (C' := 19)
          heq1.le heq2'.symm.le hcc'1 (by omega) le_rfl (by omega) hab1
          (by omega) hc20 le_rfl ha' hab' (by omega) (by omega)
          (by linarith [phi_neg_two_mul_karamataUpper_2_1_19_lt, karamataLower_3_1_20_gt])

end Papers.arxiv_2405_08509
