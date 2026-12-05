module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09847.AlphaBeta
public import Papers.arxiv_2409_09847.ReducedRecurrence

import Mathlib.Tactic.NormNum

/-!
# Main Theorem: Pattern Complexity of the Squiral Tiling

This module proves Theorem 1 (`thm:main`, `eq:main`) of Johan Nilsson, *The Pattern Complexity of
the Squiral Tiling* (`arXiv:2409.09847v1`), in Lean with standard Lean axioms.

Combining the strong-induction uniqueness theorem `squiralA_eq_of_simprec` for the simplified
5-equation recurrence system `eq:simprec` (`ReducedRecurrence.lean`) with the verification that
`squiralClosedForm` matches $A_1, \dots, A_8$ and satisfies `eq:simprec` for all $n \ge 2$
(`AlphaBeta.lean`), we establish $A_1 = 2$, $A_2 = 14$, $A_3 = 70$, and for every $n \ge 4$,
$$A_n = (4 + 8\alpha - 8\beta)(n - 1)^2 + (12 \cdot 3^{\alpha} + 24 \cdot 3^{\beta})(n - 1)
  - 18 \cdot 9^{\alpha},$$
where $\alpha = \lfloor \log_3(n - 2) \rfloor$ and $\beta = \lfloor \log_3((n - 2) / 2) \rfloor$.

## Main declarations

- `Papers.arxiv_2409_09847.squiralA_eq_squiralClosedForm`:
  `(squiralA n : ℤ) = squiralClosedForm n` for all `n ≥ 1`.
- `Papers.arxiv_2409_09847.squiralA_formula_int`:
  explicit integer closed form (`eq:main`) for `n ≥ 4`.
- `Papers.arxiv_2409_09847.squiralA_formula_real`:
  explicit real-valued `Real.rpow` closed form (`eq:main`) using `⌊Real.logb 3 ...⌋` for `n ≥ 4`.
- `Papers.arxiv_2409_09847.squiralA_formula_natLog`:
  explicit `Nat.log 3` closed form for `n ≥ 4`.
- `Papers.arxiv_2409_09847.theorem_main`:
  full statement of Theorem 1 (`thm:main` / `eq:main`) over `ℝ` with `A_1 = 2`, `A_2 = 14`,
  `A_3 = 70`, and the closed-form formula for `n ≥ 4`.
- `Papers.arxiv_2409_09847.theorem_main_int`:
  full statement of Theorem 1 (`thm:main` / `eq:main`) over `ℤ`.
- `Papers.arxiv_2409_09847.squiralA_245`:
  exact evaluation $A_{245} = 837390$ illustrating the closing remark at $n = 243 + 2$.

## Source correspondence

- `squiral.tex`:
  - Section 1 (`\label{thm:main}`, lines `109–117`): `theorem_main`,
    `theorem_main_int`, `squiralA_eq_squiralClosedForm`, `squiralA_formula_real`,
    `squiralA_formula_int`.
  - Section 4 (lines `1367`, `1402–1406`): conclusion of proof and evaluation at $n = 245$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-- Agreement of the square pattern complexity $A_n$ with the piecewise closed-form sequence
`squiralClosedForm` for all $n \ge 1$. -/
theorem squiralA_eq_squiralClosedForm {n : ℕ} (hn : 1 ≤ n) :
    (squiralA n : ℤ) = squiralClosedForm n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := squiralClosedForm_initial_values
  exact (squiralA_eq_of_simprec squiralClosedForm h1 h2 h3 h4 h5 h6 h7 h8
    (fun k hk => squiralClosedForm_three_mul_sub_two hk)
    (fun k hk => squiralClosedForm_nine_mul_sub_seven hk)
    (fun k hk => squiralClosedForm_nine_mul_sub_four hk)
    (fun k hk => squiralClosedForm_nine_mul_sub_one hk)
    (fun k hk => by have h := squiralClosedForm_three_mul hk; omega) n hn).symm

/-- Integer closed form (`eq:main`) for $A_n$ at $n \ge 4$:
$$A_n = (4 + 8\alpha(n) - 8\beta(n))(n - 1)^2
  + (12 \cdot 3^{\alpha(n)} + 24 \cdot 3^{\beta(n)})(n - 1) - 18 \cdot 9^{\alpha(n)}.$$ -/
theorem squiralA_formula_int {n : ℕ} (hn : 4 ≤ n) :
    (squiralA n : ℤ) =
      (4 + 8 * alphaExp n - 8 * betaExp n) * ((n : ℤ) - 1) ^ 2 +
        (12 * (3 : ℤ) ^ (alphaExp n).toNat + 24 * (3 : ℤ) ^ (betaExp n).toNat) * ((n : ℤ) - 1) -
        18 * (9 : ℤ) ^ (alphaExp n).toNat := by
  rw [squiralA_eq_squiralClosedForm (by omega), squiralClosedForm_of_four_le hn,
    squiralClosedFormExpr_def]

/-- Exact `Nat.log 3` form of `eq:main` for $n \ge 4$: with $a = \lfloor \log_3(n - 2) \rfloor$
and $b = \lfloor \log_3((n - 2)/2) \rfloor$ computed via `Nat.log 3`. -/
theorem squiralA_formula_natLog {n : ℕ} (hn : 4 ≤ n) :
    (squiralA n : ℤ) =
      (4 + 8 * (Nat.log 3 (n - 2) : ℤ) - 8 * (Nat.log 3 ((n - 2) / 2) : ℤ)) *
          ((n : ℤ) - 1) ^ 2 +
        (12 * (3 : ℤ) ^ Nat.log 3 (n - 2) + 24 * (3 : ℤ) ^ Nat.log 3 ((n - 2) / 2)) *
          ((n : ℤ) - 1) -
        18 * (9 : ℤ) ^ Nat.log 3 (n - 2) := by
  rw [squiralA_formula_int hn, alphaExp_eq_natLog (by omega), betaExp_eq_natLog hn,
    Int.toNat_natCast, Int.toNat_natCast]

/-- Real-valued closed form (`eq:main`) for $A_n$ at $n \ge 4$ stated verbatim with
$\alpha = \lfloor \log_3(n - 2) \rfloor$, $\beta = \lfloor \log_3((n - 2) / 2) \rfloor$,
and real powers `Real.rpow`. -/
theorem squiralA_formula_real {n : ℕ} (hn : 4 ≤ n) :
    let α : ℤ := ⌊Real.logb 3 ((n : ℝ) - 2)⌋
    let β : ℤ := ⌊Real.logb 3 (((n : ℝ) - 2) / 2)⌋
    (squiralA n : ℝ) =
      (4 + 8 * (α : ℝ) - 8 * (β : ℝ)) * ((n : ℝ) - 1) ^ 2 +
        (12 * (3 : ℝ) ^ (α : ℝ) + 24 * (3 : ℝ) ^ (β : ℝ)) * ((n : ℝ) - 1) -
        18 * (9 : ℝ) ^ (α : ℝ) := by
  have hcast : ((squiralA n : ℤ) : ℝ) = (squiralClosedFormExpr n : ℝ) := by
    rw [squiralA_eq_squiralClosedForm (by omega), squiralClosedForm_of_four_le hn]
  have hreal := squiralClosedFormExpr_cast_real hn
  simpa only [Int.cast_natCast, alphaExp_def, betaExp_def] using hcast.trans hreal

/-- **Theorem 1 (`thm:main`, `eq:main`)** of Johan Nilsson, *The Pattern Complexity of the Squiral
Tiling* (`arXiv:2409.09847v1`): letting $A_n := |P(T, n \times n)|$ denote the number of distinct
$n \times n$ patterns occurring in the squiral tiling $T$, we have $A_1 = 2$, $A_2 = 14$,
$A_3 = 70$, and for every $n \ge 4$,
$$A_n = (4 + 8\alpha - 8\beta)(n - 1)^2 + (12 \cdot 3^{\alpha} + 24 \cdot 3^{\beta})(n - 1)
  - 18 \cdot 9^{\alpha},$$
where $\alpha = \lfloor \log_3(n - 2) \rfloor$ and
$\beta = \lfloor \log_3((n - 2) / 2) \rfloor$. -/
theorem theorem_main :
    squiralA 1 = 2 ∧ squiralA 2 = 14 ∧ squiralA 3 = 70 ∧
      ∀ n : ℕ, 4 ≤ n →
        let α : ℤ := ⌊Real.logb 3 ((n : ℝ) - 2)⌋
        let β : ℤ := ⌊Real.logb 3 (((n : ℝ) - 2) / 2)⌋
        (squiralA n : ℝ) =
          (4 + 8 * (α : ℝ) - 8 * (β : ℝ)) * ((n : ℝ) - 1) ^ 2 +
            (12 * (3 : ℝ) ^ (α : ℝ) + 24 * (3 : ℝ) ^ (β : ℝ)) * ((n : ℝ) - 1) -
            18 * (9 : ℝ) ^ (α : ℝ) := by
  obtain ⟨h1, h2, h3, _⟩ := squiralA_initial_values
  exact ⟨h1, h2, h3, fun _ hn => squiralA_formula_real hn⟩

/-- Integer version of **Theorem 1 (`thm:main`, `eq:main`)** expressing $A_n$ over $\mathbb{Z}$
in terms of `alphaExp` and `betaExp`. -/
theorem theorem_main_int :
    squiralA 1 = 2 ∧ squiralA 2 = 14 ∧ squiralA 3 = 70 ∧
      ∀ n : ℕ, 4 ≤ n →
        (squiralA n : ℤ) =
          (4 + 8 * alphaExp n - 8 * betaExp n) * ((n : ℤ) - 1) ^ 2 +
            (12 * (3 : ℤ) ^ (alphaExp n).toNat + 24 * (3 : ℤ) ^ (betaExp n).toNat) *
              ((n : ℤ) - 1) -
            18 * (9 : ℤ) ^ (alphaExp n).toNat := by
  obtain ⟨h1, h2, h3, _⟩ := squiralA_initial_values
  exact ⟨h1, h2, h3, fun _ hn => squiralA_formula_int hn⟩

/-- Exact evaluation at $n = 245 = 243 + 2$ (`squiral.tex:1402–1406`): since $\alpha(245) = 5$
and $\beta(245) = 4$, Theorem 1 yields $A_{245} = 837390$. -/
theorem squiralA_245 : squiralA 245 = 837390 := by
  have h := squiralA_formula_int (n := 245) (by omega)
  have ha : alphaExp 245 = 5 := alphaExp_245
  have hb : betaExp 245 = 4 := betaExp_eq_of_mem (n := 245) (k := 4) (by norm_num) (by norm_num)
  rw [ha, hb] at h
  norm_num at h
  exact_mod_cast h

end Papers.arxiv_2409_09847
