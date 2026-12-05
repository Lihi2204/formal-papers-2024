module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Segun Olofin Akerele, Robert
   Frontczak, "Convolutions of second order sequences: A direct approach", arXiv:2409.14358
   (v1), https://arxiv.org/abs/2409.14358. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14358.HoradamConvolutions
public import Papers.arxiv_2409_14358.SecondOrderConvolutions

import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2409.14358v1`)

This module records machine-checked counterexamples over `ℚ` on the paper's genuine sequence
carriers (`chebT`, `chebU`, `fibZ`, `lucasZ`, `pellZ`, `pellLucasZ`, `jacobsthalZ`,
`jacobsthalLucasZ`) demonstrating that the five unedited equations in `arXiv:2409.14358v1`
(`main.tex:320`, `main.tex:390`, `main.tex:496/505/506`, `main.tex:544/555–557`, and
`main.tex:588/601`) do not hold as printed. Each discrepancy is documented in
`README.md#formalization-notes` and paired with its sharp repaired theorem in
`SecondOrderConvolutions` or `HoradamConvolutions`.

## Main declarations

* `Papers.arxiv_2409_14358.erratum1_counterexample`: counterexample to `main.tex:320` at
  `r = 1`, `n = 0`, `x = 2` (`1 ≠ 1 / 2`).
* `Papers.arxiv_2409_14358.erratum2_counterexample`: counterexample to `main.tex:390` at
  `r = 1`, `n = 1`, `x = 0` (`-2 ≠ 0`).
* `Papers.arxiv_2409_14358.erratum3_gamma_counterexample`,
  `Papers.arxiv_2409_14358.erratum3_r2_counterexample`,
  `Papers.arxiv_2409_14358.erratum3_r3_counterexample`: counterexamples to Theorem 9
  (`main.tex:496`) and its `r = 2, 3` instances (`main.tex:505–506`).
* `Papers.arxiv_2409_14358.erratum4_thm_counterexample`,
  `Papers.arxiv_2409_14358.erratum4_r1_counterexample`,
  `Papers.arxiv_2409_14358.erratum4_r2_counterexample`,
  `Papers.arxiv_2409_14358.erratum4_r3_counterexample`: counterexamples to Theorem 11
  (`main.tex:544`) and its `r = 1, 2, 3` instances (`main.tex:555–557`).
* `Papers.arxiv_2409_14358.erratum5_thm_counterexample`,
  `Papers.arxiv_2409_14358.erratum5_r3_counterexample`: counterexamples to Theorem 13
  (`main.tex:588`) and its `r = 3` instance (`main.tex:601`).
-/

public section

namespace Papers.arxiv_2409_14358

open Finset LinearRecurrence

/-! ### Private small-index evaluation helpers over `ℚ` -/

private lemma chebT_two_zero : (chebT 2 (0 : ℚ)) = -1 := by
  have h := chebT_add_two (0 : ℤ) (0 : ℚ)
  simpa using h

private lemma chebU_two_zero : (chebU 2 (0 : ℚ)) = -1 := by
  have h := chebU_add_two (0 : ℤ) (0 : ℚ)
  simpa using h

private lemma small_seq_vals_rat :
    ((fibZ (0 : ℤ) : ℚ) = 0 ∧ (fibZ (2 : ℤ) : ℚ) = 1 ∧ (fibZ (3 : ℤ) : ℚ) = 2 ∧
      (fibZ (4 : ℤ) : ℚ) = 3 ∧ (fibZ (6 : ℤ) : ℚ) = 8 ∧ (fibZ (9 : ℤ) : ℚ) = 34) ∧
    ((lucasZ (0 : ℤ) : ℚ) = 2 ∧ (lucasZ (1 : ℤ) : ℚ) = 1 ∧ (lucasZ (2 : ℤ) : ℚ) = 3 ∧
      (lucasZ (3 : ℤ) : ℚ) = 4 ∧ (lucasZ (4 : ℤ) : ℚ) = 7 ∧ (lucasZ (6 : ℤ) : ℚ) = 18) ∧
    ((pellZ (0 : ℤ) : ℚ) = 0 ∧ (pellZ (1 : ℤ) : ℚ) = 1 ∧ (pellZ (2 : ℤ) : ℚ) = 2 ∧
      (pellZ (3 : ℤ) : ℚ) = 5 ∧ (pellZ (4 : ℤ) : ℚ) = 12 ∧ (pellZ (6 : ℤ) : ℚ) = 70 ∧
      (pellZ (9 : ℤ) : ℚ) = 985) ∧
    ((pellLucasZ (1 : ℤ) : ℚ) = 2 ∧ (pellLucasZ (2 : ℤ) : ℚ) = 6 ∧
      (pellLucasZ (3 : ℤ) : ℚ) = 14 ∧ (pellLucasZ (4 : ℤ) : ℚ) = 34 ∧
      (pellLucasZ (6 : ℤ) : ℚ) = 198) ∧
    ((jacobsthalZ (0 : ℤ) : ℚ) = 0 ∧ (jacobsthalZ (1 : ℤ) : ℚ) = 1 ∧
      (jacobsthalZ (2 : ℤ) : ℚ) = 1 ∧ (jacobsthalZ (3 : ℤ) : ℚ) = 3 ∧
      (jacobsthalZ (6 : ℤ) : ℚ) = 21 ∧ (jacobsthalZ (9 : ℤ) : ℚ) = 171) ∧
    ((jacobsthalLucasZ (0 : ℤ) : ℚ) = 2 ∧ (jacobsthalLucasZ (1 : ℤ) : ℚ) = 1 ∧
      (jacobsthalLucasZ (2 : ℤ) : ℚ) = 5 ∧ (jacobsthalLucasZ (3 : ℤ) : ℚ) = 7 ∧
      (jacobsthalLucasZ (4 : ℤ) : ℚ) = 17 ∧ (jacobsthalLucasZ (6 : ℤ) : ℚ) = 65) := by
  have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
  have hm2 : (-2 : ℚ) ≠ 0 := by norm_num
  have hF0 : (fibZ (0 : ℤ) : ℚ) = 0 := by simp [fibZ_def]
  have hF1 : (fibZ (1 : ℤ) : ℚ) = 1 := by simp [fibZ_def]
  have hF2 : (fibZ (2 : ℤ) : ℚ) = 1 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 0; simp [fibZ_def] at h ⊢; linarith
  have hF3 : (fibZ (3 : ℤ) : ℚ) = 2 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 1; simp [fibZ_def] at hF2 h ⊢; linarith
  have hF4 : (fibZ (4 : ℤ) : ℚ) = 3 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 2; simp [fibZ_def] at hF2 hF3 h ⊢; linarith
  have hF5 : (fibZ (5 : ℤ) : ℚ) = 5 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 3; simp [fibZ_def] at hF3 hF4 h ⊢; linarith
  have hF6 : (fibZ (6 : ℤ) : ℚ) = 8 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 4; simp [fibZ_def] at hF4 hF5 h ⊢; linarith
  have hF7 : (fibZ (7 : ℤ) : ℚ) = 13 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 5; simp [fibZ_def] at hF5 hF6 h ⊢; linarith
  have hF8 : (fibZ (8 : ℤ) : ℚ) = 21 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 6; simp [fibZ_def] at hF6 hF7 h ⊢; linarith
  have hF9 : (fibZ (9 : ℤ) : ℚ) = 34 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm1 7; simp [fibZ_def] at hF7 hF8 h ⊢; linarith
  have hL0 : (lucasZ (0 : ℤ) : ℚ) = 2 := by simp [lucasZ_def]
  have hL1 : (lucasZ (1 : ℤ) : ℚ) = 1 := by simp [lucasZ_def]
  have hL2 : (lucasZ (2 : ℤ) : ℚ) = 3 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm1 0; simp [lucasZ_def] at h ⊢; linarith
  have hL3 : (lucasZ (3 : ℤ) : ℚ) = 4 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm1 1; simp [lucasZ_def] at hL2 h ⊢; linarith
  have hL4 : (lucasZ (4 : ℤ) : ℚ) = 7 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm1 2; simp [lucasZ_def] at hL2 hL3 h ⊢; linarith
  have hL5 : (lucasZ (5 : ℤ) : ℚ) = 11 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm1 3; simp [lucasZ_def] at hL3 hL4 h ⊢; linarith
  have hL6 : (lucasZ (6 : ℤ) : ℚ) = 18 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm1 4; simp [lucasZ_def] at hL4 hL5 h ⊢; linarith
  have hP0 : (pellZ (0 : ℤ) : ℚ) = 0 := by simp [pellZ_def]
  have hP1 : (pellZ (1 : ℤ) : ℚ) = 1 := by simp [pellZ_def]
  have hP2 : (pellZ (2 : ℤ) : ℚ) = 2 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 0; simp [pellZ_def] at h ⊢; linarith
  have hP3 : (pellZ (3 : ℤ) : ℚ) = 5 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 1; simp [pellZ_def] at hP2 h ⊢; linarith
  have hP4 : (pellZ (4 : ℤ) : ℚ) = 12 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 2; simp [pellZ_def] at hP2 hP3 h ⊢; linarith
  have hP5 : (pellZ (5 : ℤ) : ℚ) = 29 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 3; simp [pellZ_def] at hP3 hP4 h ⊢; linarith
  have hP6 : (pellZ (6 : ℤ) : ℚ) = 70 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 4; simp [pellZ_def] at hP4 hP5 h ⊢; linarith
  have hP7 : (pellZ (7 : ℤ) : ℚ) = 169 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 5; simp [pellZ_def] at hP5 hP6 h ⊢; linarith
  have hP8 : (pellZ (8 : ℤ) : ℚ) = 408 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 6; simp [pellZ_def] at hP6 hP7 h ⊢; linarith
  have hP9 : (pellZ (9 : ℤ) : ℚ) = 985 := by
    have h := lucasUZ_add_two (p := (2 : ℚ)) hm1 7; simp [pellZ_def] at hP7 hP8 h ⊢; linarith
  have hQ1 : (pellLucasZ (1 : ℤ) : ℚ) = 2 := by simp [pellLucasZ_def]
  have hQ2 : (pellLucasZ (2 : ℤ) : ℚ) = 6 := by
    have h := lucasVZ_add_two (p := (2 : ℚ)) hm1 0; simp [pellLucasZ_def] at h ⊢; linarith
  have hQ3 : (pellLucasZ (3 : ℤ) : ℚ) = 14 := by
    have h := lucasVZ_add_two (p := (2 : ℚ)) hm1 1; simp [pellLucasZ_def] at hQ2 h ⊢; linarith
  have hQ4 : (pellLucasZ (4 : ℤ) : ℚ) = 34 := by
    have h := lucasVZ_add_two (p := (2 : ℚ)) hm1 2; simp [pellLucasZ_def] at hQ2 hQ3 h ⊢; linarith
  have hQ5 : (pellLucasZ (5 : ℤ) : ℚ) = 82 := by
    have h := lucasVZ_add_two (p := (2 : ℚ)) hm1 3; simp [pellLucasZ_def] at hQ3 hQ4 h ⊢; linarith
  have hQ6 : (pellLucasZ (6 : ℤ) : ℚ) = 198 := by
    have h := lucasVZ_add_two (p := (2 : ℚ)) hm1 4; simp [pellLucasZ_def] at hQ4 hQ5 h ⊢; linarith
  have hJ0 : (jacobsthalZ (0 : ℤ) : ℚ) = 0 := by simp [jacobsthalZ_def]
  have hJ1 : (jacobsthalZ (1 : ℤ) : ℚ) = 1 := by simp [jacobsthalZ_def]
  have hJ2 : (jacobsthalZ (2 : ℤ) : ℚ) = 1 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 0; simp [jacobsthalZ_def] at h ⊢; linarith
  have hJ3 : (jacobsthalZ (3 : ℤ) : ℚ) = 3 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 1; simp [jacobsthalZ_def] at hJ2 h ⊢; linarith
  have hJ4 : (jacobsthalZ (4 : ℤ) : ℚ) = 5 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 2; simp [jacobsthalZ_def] at hJ2 hJ3 h ⊢; linarith
  have hJ5 : (jacobsthalZ (5 : ℤ) : ℚ) = 11 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 3; simp [jacobsthalZ_def] at hJ3 hJ4 h ⊢; linarith
  have hJ6 : (jacobsthalZ (6 : ℤ) : ℚ) = 21 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 4; simp [jacobsthalZ_def] at hJ4 hJ5 h ⊢; linarith
  have hJ7 : (jacobsthalZ (7 : ℤ) : ℚ) = 43 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 5; simp [jacobsthalZ_def] at hJ5 hJ6 h ⊢; linarith
  have hJ8 : (jacobsthalZ (8 : ℤ) : ℚ) = 85 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 6; simp [jacobsthalZ_def] at hJ6 hJ7 h ⊢; linarith
  have hJ9 : (jacobsthalZ (9 : ℤ) : ℚ) = 171 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) hm2 7; simp [jacobsthalZ_def] at hJ7 hJ8 h ⊢; linarith
  have hj0 : (jacobsthalLucasZ (0 : ℤ) : ℚ) = 2 := by simp [jacobsthalLucasZ_def]
  have hj1 : (jacobsthalLucasZ (1 : ℤ) : ℚ) = 1 := by simp [jacobsthalLucasZ_def]
  have hj2 : (jacobsthalLucasZ (2 : ℤ) : ℚ) = 5 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm2 0; simp [jacobsthalLucasZ_def] at h ⊢; linarith
  have hj3 : (jacobsthalLucasZ (3 : ℤ) : ℚ) = 7 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm2 1; simp [jacobsthalLucasZ_def] at hj2 h ⊢; linarith
  have hj4 : (jacobsthalLucasZ (4 : ℤ) : ℚ) = 17 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm2 2
    simp [jacobsthalLucasZ_def] at hj2 hj3 h ⊢; linarith
  have hj5 : (jacobsthalLucasZ (5 : ℤ) : ℚ) = 31 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm2 3
    simp [jacobsthalLucasZ_def] at hj3 hj4 h ⊢; linarith
  have hj6 : (jacobsthalLucasZ (6 : ℤ) : ℚ) = 65 := by
    have h := lucasVZ_add_two (p := (1 : ℚ)) hm2 4
    simp [jacobsthalLucasZ_def] at hj4 hj5 h ⊢; linarith
  exact ⟨⟨hF0, hF2, hF3, hF4, hF6, hF9⟩, ⟨hL0, hL1, hL2, hL3, hL4, hL6⟩,
    ⟨hP0, hP1, hP2, hP3, hP4, hP6, hP9⟩, ⟨hQ1, hQ2, hQ3, hQ4, hQ6⟩,
    ⟨hJ0, hJ1, hJ2, hJ3, hJ6, hJ9⟩, ⟨hj0, hj1, hj2, hj3, hj4, hj6⟩⟩

/-! ### Counterexamples to the five unedited source equations -/

/-- **Erratum 1 (`main.tex:320`).** At `r = 1`, `n = 0`, `x = 2` (with `λ + γ = 2 x = 4`),
the unedited claim `\sum_{k=0}^n t_{rk}(x) u_{r(n-k)}(x) = \frac{x(n+1)}{\lambda + \gamma}
u_{rn}(x)` evaluates to `1 = 1 / 2`, which is false. See `conv_chebT_chebU_sub_one` for the
repair. -/
theorem erratum1_counterexample :
    ∑ k ∈ range (0 + 1),
        chebT ((1 : ℤ) * k) (2 : ℚ) * chebU ((1 : ℤ) * (0 - k : ℕ)) (2 : ℚ) ≠
      ((2 : ℚ) * ((0 : ℕ) + 1) / (2 * (2 : ℚ))) *
        chebU ((1 : ℤ) * (0 : ℕ)) (2 : ℚ) := by
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, Nat.sub_self,
    chebT_zero, chebU_zero, mul_one]
  norm_num

/-- **Erratum 2 (`main.tex:390`).** At `r = 1`, `n = 1`, `x = 0`, the unedited claim
`\sum_{k=0}^n t_{2rk}(x) u_{2r(n-k)}(x) = (n + 1) t_{rn}(x) u_{rn}(x)` evaluates to `-2 = 0`,
which is false. See `conv_chebT_chebU_even_sub_one` for the repair. -/
theorem erratum2_counterexample :
    ∑ k ∈ range (1 + 1),
        chebT (2 * (1 : ℤ) * k) (0 : ℚ) * chebU (2 * (1 : ℤ) * (1 - k : ℕ)) (0 : ℚ) ≠
      ((1 : ℕ) + 1 : ℚ) * chebT ((1 : ℤ) * (1 : ℕ)) (0 : ℚ) *
        chebU ((1 : ℤ) * (1 : ℕ)) (0 : ℚ) := by
  rw [sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, mul_zero, Nat.sub_zero, Nat.cast_one, mul_one, Nat.sub_self,
    chebT_zero, chebU_zero, chebT_one, chebU_one, chebT_two_zero, chebU_two_zero]
  norm_num

/-- **Erratum 3 (`main.tex:496`, Theorem 9).** At `r = 2`, `n = 2`, the unedited formula
`\gamma(r) = 2 - ((-1)^r + (-1)^r) L_r Q_r + (-1)^r Q_{2r} + (-2)^r L_r^2` evaluates to
`36 * (F_0 P_4 + F_2 P_2 + F_4 P_0) = 72` on the left versus `18` on the right. -/
theorem erratum3_gamma_counterexample :
    (2 - ((-1 : ℚ) ^ (2 : ℤ) + (-1 : ℚ) ^ (2 : ℤ)) * lucasZ 2 * pellLucasZ 2 +
        (-1 : ℚ) ^ (2 : ℤ) * pellLucasZ 4 + (-2 : ℚ) ^ (2 : ℤ) * lucasZ 2 ^ 2) *
      ∑ k ∈ range (2 + 1), (fibZ ((2 : ℤ) * k) : ℚ) * pellZ ((2 : ℤ) * (2 - k : ℕ)) ≠
      (-1 : ℚ) ^ (2 : ℤ) * fibZ 4 * (lucasZ 2 * pellZ 2 - pellZ 4) -
        fibZ 6 * (((-1 : ℚ) ^ (2 : ℤ) - lucasZ 2 * pellLucasZ 2 + pellLucasZ 4) * pellZ 2 +
          lucasZ 2 * pellZ 4 - pellZ 6) +
        (-1 : ℚ) ^ (2 : ℤ) * pellZ 4 * (pellLucasZ 2 * fibZ 2 - fibZ 4) -
        pellZ 6 * (((-1 : ℚ) ^ (2 : ℤ) - pellLucasZ 2 * lucasZ 2 + lucasZ 4) * fibZ 2 +
          pellLucasZ 2 * fibZ 4 - fibZ 6) := by
  obtain ⟨⟨hF0, hF2, _, hF4, hF6, _⟩, ⟨_, _, hL2, _, hL4, _⟩,
    ⟨hP0, _, hP2, _, hP4, hP6, _⟩, ⟨_, hQ2, _, hQ4, _⟩, _, _⟩ := small_seq_vals_rat
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
    Nat.sub_zero, Nat.sub_self, show (2 : ℤ) * 2 = 4 by norm_num,
    show (2 : ℤ) * (2 - 1 : ℕ) = 2 by norm_num]
  rw [hF0, hF2, hF4, hF6, hL2, hL4, hP0, hP2, hP4, hP6, hQ2, hQ4]
  norm_num

/-- **Erratum 3a (`main.tex:505`).** At `r = 2`, `n = 2`, the unedited example
`12 \sum_{k=0}^n F_{2k} P_{2n-2k} = P_{2n} - 2 F_{2n}` evaluates to `24 = 6`, which is false. -/
theorem erratum3_r2_counterexample :
    (12 : ℚ) * ∑ k ∈ range (2 + 1), (fibZ (2 * k : ℕ) : ℚ) * pellZ (2 * (2 - k) : ℕ) ≠
      pellZ (2 * 2 : ℕ) - 2 * fibZ (2 * 2 : ℕ) := by
  obtain ⟨⟨hF0, hF2, _, hF4, _, _⟩, _, ⟨hP0, _, hP2, _, hP4, _, _⟩, _, _, _⟩ := small_seq_vals_rat
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.reduceSubDiff, Nat.sub_zero, Nat.sub_self, Nat.mul_zero,
    Nat.mul_one, Nat.reduceMul, Nat.cast_zero, Nat.cast_ofNat]
  rw [hF0, hF2, hF4, hP0, hP2, hP4]
  norm_num

/-- **Erratum 3b (`main.tex:506`).** At `r = 3`, `n = 2`, the unedited example
`106 \sum_{k=0}^n F_{3k} P_{3n-3k} = 10 P_{3n} - 25 F_{3n}` evaluates to `1060 = 500`, which is
false. -/
theorem erratum3_r3_counterexample :
    (106 : ℚ) * ∑ k ∈ range (2 + 1), (fibZ (3 * k : ℕ) : ℚ) * pellZ (3 * (2 - k) : ℕ) ≠
      10 * pellZ (3 * 2 : ℕ) - 25 * fibZ (3 * 2 : ℕ) := by
  obtain ⟨⟨hF0, _, hF3, _, hF6, _⟩, _, ⟨hP0, _, _, hP3, _, hP6, _⟩, _, _, _⟩ := small_seq_vals_rat
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.reduceSubDiff, Nat.sub_zero, Nat.sub_self, Nat.mul_zero,
    Nat.mul_one, Nat.reduceMul, Nat.cast_zero, Nat.cast_ofNat]
  rw [hF0, hF3, hF6, hP0, hP3, hP6]
  norm_num

/-- **Erratum 4 (`main.tex:544`, Theorem 11).** At `r = 2`, `n = 0`, the unedited right-hand side
replacing `J_r` with `J_{2r}` in `((-1)^r - Q_r j_r + j_{2r}) J_{2r}` evaluates to
`0 = -288 ≠ 0`. -/
theorem erratum4_thm_counterexample :
    (1 + (4 : ℚ) ^ (2 : ℤ) -
        ((-1 : ℚ) ^ (2 : ℤ) + (-2 : ℚ) ^ (2 : ℤ)) * pellLucasZ 2 * jacobsthalLucasZ 2 +
        (-1 : ℚ) ^ (2 : ℤ) * jacobsthalLucasZ 4 + (-2 : ℚ) ^ (2 : ℤ) * pellLucasZ 2 ^ 2) *
      ∑ k ∈ range (0 + 1), (pellZ ((2 : ℤ) * k) : ℚ) * jacobsthalZ ((2 : ℤ) * (0 - k : ℕ)) ≠
      (-1 : ℚ) ^ (2 : ℤ) * pellZ 0 * (pellLucasZ 2 * jacobsthalZ 2 - jacobsthalZ 4) -
        pellZ 2 * (((-1 : ℚ) ^ (2 : ℤ) - pellLucasZ 2 * jacobsthalLucasZ 2 +
          jacobsthalLucasZ 4) * jacobsthalZ 4 + pellLucasZ 2 * jacobsthalZ 4 - jacobsthalZ 6) +
        (-2 : ℚ) ^ (2 : ℤ) * jacobsthalZ 0 * (jacobsthalLucasZ 2 * pellZ 2 - pellZ 4) -
        jacobsthalZ 2 * (((-2 : ℚ) ^ (2 : ℤ) - jacobsthalLucasZ 2 * pellLucasZ 2 +
          pellLucasZ 4) * pellZ 2 + jacobsthalLucasZ 2 * pellZ 4 - pellZ 6) := by
  obtain ⟨_, _, ⟨hP0, _, hP2, _, hP4, hP6, _⟩, ⟨_, hQ2, _, hQ4, _⟩,
    ⟨hJ0, _, hJ2, hJ3, hJ6, _⟩, ⟨_, _, hj2, _, hj4, _⟩⟩ := small_seq_vals_rat
  have hJ4 : (jacobsthalZ (4 : ℤ) : ℚ) = 5 := by
    have h := lucasUZ_add_two (p := (1 : ℚ)) (by norm_num : (-2 : ℚ) ≠ 0) 2
    simp [jacobsthalZ_def] at hJ2 hJ3 h ⊢; linarith
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, Nat.sub_self]
  rw [hP0, hP2, hP4, hP6, hQ2, hQ4, hJ0, hJ2, hJ4, hJ6, hj2, hj4]
  norm_num

/-- **Erratum 4a (`main.tex:555`).** At `r = 1`, `n = 0`, the unedited example
`2 \sum_{k=0}^n P_k J_{n-k} = 2 J_n - J_{n+1} - P_n - P_{n+1}` evaluates to `0 = -2`, which is
false. -/
theorem erratum4_r1_counterexample :
    (2 : ℚ) * ∑ k ∈ range (0 + 1), (pellZ (k : ℤ) : ℚ) * jacobsthalZ (0 - k : ℕ) ≠
      2 * jacobsthalZ (0 : ℕ) - jacobsthalZ (1 : ℕ) - pellZ (0 : ℕ) - pellZ (1 : ℕ) := by
  obtain ⟨_, _, ⟨hP0, hP1, _, _, _, _, _⟩, _, ⟨hJ0, hJ1, _, _, _, _⟩, _⟩ := small_seq_vals_rat
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, Nat.sub_self, Nat.cast_one]
  rw [hP0, hP1, hJ0, hJ1]
  norm_num

/-- **Erratum 4b (`main.tex:556`).** At `r = 2`, `n = 0`, the unedited example
`28 \sum_{k=0}^n P_{2k} J_{2n-2k} = P_{2n} + 51 P_{2n+2} - 6 J_{2n+2} - 8 J_{2n}` evaluates to
`0 = 96`, which is false. -/
theorem erratum4_r2_counterexample :
    (28 : ℚ) * ∑ k ∈ range (0 + 1), (pellZ (2 * k : ℕ) : ℚ) * jacobsthalZ (2 * (0 - k) : ℕ) ≠
      pellZ (0 : ℕ) + 51 * pellZ (2 : ℕ) - 6 * jacobsthalZ (2 : ℕ) - 8 * jacobsthalZ (0 : ℕ) := by
  obtain ⟨_, _, ⟨hP0, _, hP2, _, _, _, _⟩, _, ⟨hJ0, _, hJ2, _, _, _⟩, _⟩ := small_seq_vals_rat
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.mul_zero, Nat.cast_zero, Nat.sub_self,
    Nat.cast_ofNat]
  rw [hP0, hP2, hJ0, hJ2]
  norm_num

/-- **Erratum 4c (`main.tex:557`).** At `r = 3`, `n = 0`, the unedited example
`686 \sum_{k=0}^n P_{3k} J_{3n-3k} = 21 P_{3n} - 591 P_{3n+3} - 35 J_{3n+3} - 280 J_{3n}`
evaluates to `0 = -3060`, which is false. -/
theorem erratum4_r3_counterexample :
    (686 : ℚ) * ∑ k ∈ range (0 + 1), (pellZ (3 * k : ℕ) : ℚ) * jacobsthalZ (3 * (0 - k) : ℕ) ≠
      21 * pellZ (0 : ℕ) - 591 * pellZ (3 : ℕ) -
        35 * jacobsthalZ (3 : ℕ) - 280 * jacobsthalZ (0 : ℕ) := by
  obtain ⟨_, _, ⟨hP0, _, _, hP3, _, _, _⟩, _, ⟨hJ0, _, _, hJ3, _, _⟩, _⟩ := small_seq_vals_rat
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.mul_zero, Nat.cast_zero, Nat.sub_self,
    Nat.cast_ofNat]
  rw [hP0, hP3, hJ0, hJ3]
  norm_num

/-- **Erratum 5 (`main.tex:588`, Theorem 13).** At `r = 1`, `n = 0`, omitting the `+` sign between
`2((-2)^r - j_r L_r + L_{2r})` and `j_r L_r - L_{2r}` evaluates to `12 = -2`, which is false. -/
theorem erratum5_thm_counterexample :
    (1 + (4 : ℚ) ^ (1 : ℤ) -
        ((-1 : ℚ) ^ (1 : ℤ) + (-2 : ℚ) ^ (1 : ℤ)) * lucasZ 1 * jacobsthalLucasZ 1 +
        (-1 : ℚ) ^ (1 : ℤ) * jacobsthalLucasZ 2 + (-2 : ℚ) ^ (1 : ℤ) * lucasZ 1 ^ 2) *
      ∑ k ∈ range (0 + 1), (lucasZ ((1 : ℤ) * k) : ℚ) * jacobsthalLucasZ ((1 : ℤ) * (0 - k : ℕ)) ≠
      (-1 : ℚ) ^ (1 : ℤ) * lucasZ 0 *
          (2 * ((-1 : ℚ) ^ (1 : ℤ) - lucasZ 1 * jacobsthalLucasZ 1 + jacobsthalLucasZ 2) +
            lucasZ 1 * jacobsthalLucasZ 1 - jacobsthalLucasZ 2) -
        lucasZ 1 * (((-1 : ℚ) ^ (1 : ℤ) - lucasZ 1 * jacobsthalLucasZ 1 +
          jacobsthalLucasZ 2) * jacobsthalLucasZ 1 +
          lucasZ 1 * jacobsthalLucasZ 2 - jacobsthalLucasZ 3) +
        (-2 : ℚ) ^ (1 : ℤ) * jacobsthalLucasZ 0 *
          (2 * ((-2 : ℚ) ^ (1 : ℤ) - jacobsthalLucasZ 1 * lucasZ 1 + lucasZ 2) *
            jacobsthalLucasZ 1 * lucasZ 1 - lucasZ 2) -
        jacobsthalLucasZ 1 * (((-2 : ℚ) ^ (1 : ℤ) - jacobsthalLucasZ 1 * lucasZ 1 +
          lucasZ 2) * lucasZ 1 + jacobsthalLucasZ 1 * lucasZ 2 - lucasZ 3) := by
  obtain ⟨_, ⟨hL0, hL1, hL2, hL3, _, _⟩, _, _, _, ⟨hj0, hj1, hj2, hj3, _, _⟩⟩ := small_seq_vals_rat
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, Nat.sub_self]
  rw [hL0, hL1, hL2, hL3, hj0, hj1, hj2, hj3]
  norm_num

/-- **Erratum 5a (`main.tex:601`).** At `r = 3`, `n = 0`, the unedited example
`140 \sum_{k=0}^n L_{3k} j_{3n-3k} = 35 L_{3n} + L_{3n+3} + 42 j_{3n+3} - 176 j_{3n}` evaluates to
`560 = 16`, which is false. -/
theorem erratum5_r3_counterexample :
    (140 : ℚ) *
        ∑ k ∈ range (0 + 1), (lucasZ (3 * k : ℕ) : ℚ) * jacobsthalLucasZ (3 * (0 - k) : ℕ) ≠
      35 * lucasZ (0 : ℕ) + lucasZ (3 : ℕ) +
        42 * jacobsthalLucasZ (3 : ℕ) - 176 * jacobsthalLucasZ (0 : ℕ) := by
  obtain ⟨_, ⟨hL0, _, _, hL3, _, _⟩, _, _, _, ⟨hj0, _, _, hj3, _, _⟩⟩ := small_seq_vals_rat
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.mul_zero, Nat.cast_zero, Nat.sub_self,
    Nat.cast_ofNat]
  rw [hL0, hL3, hj0, hj3]
  norm_num

end Papers.arxiv_2409_14358
