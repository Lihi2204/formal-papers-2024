module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Primes and Bivariate
   Polynomials without Constant Terms: A Recursive Algorithm", arXiv:2405.10519,
   https://arxiv.org/abs/2405.10519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10519.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Counterexamples for Section 4 Statements of arXiv:2405.10519

This module records machine-checked counterexamples, proved under standard Lean axioms, to the
unguarded Section 4 statements in `arXiv:2405.10519`. Every witness polynomial
`f : MvPolynomial (Fin 2) ℕ` satisfies the standing assumptions `MvPolynomial.constantCoeff f = 0`
and `f ≠ 0`, and all integer inputs satisfy the stated positivity bounds (`1 ≤ ...`).

## Main declarations

* `Papers.arxiv_2405_10519.witness_one_lt_gcd_prime_X0`,
  `Papers.arxiv_2405_10519.witness_one_lt_gcd_prime_X1`,
  `Papers.arxiv_2405_10519.not_not_prime_of_one_lt_gcd`: prime evaluations when
  $\gcd(a, b) > 1$ for coordinate projections.
* `Papers.arxiv_2405_10519.witness_comp_diag_prime_X0`,
  `Papers.arxiv_2405_10519.witness_comp_diag_prime_X1`,
  `Papers.arxiv_2405_10519.not_not_prime_bivarEval_comp_diag`: prime evaluations of
  $f(f(a, b), f(a, b))$ for coordinate projections.
* `Papers.arxiv_2405_10519.witness_comp_zero_prime_add`,
  `Papers.arxiv_2405_10519.witness_comp_zero_prime_sq_add`,
  `Papers.arxiv_2405_10519.witness_comp_zero_prime_X0`,
  `Papers.arxiv_2405_10519.not_not_prime_bivarEval_comp_zero_of_ne_proj`,
  `Papers.arxiv_2405_10519.not_not_prime_bivarEval_comp_zero_of_two_le`: prime evaluations of
  $f(x, f(x, 0))$ at $x = 1$ (including nonlinear two-variable polynomials) and at $x = 2$ for
  $f = X_0$.
* `Papers.arxiv_2405_10519.witness_shift_dvd_nat`,
  `Papers.arxiv_2405_10519.not_dvd_of_dvd_shift_nat`,
  `Papers.arxiv_2405_10519.witness_shift_dvd_int`,
  `Papers.arxiv_2405_10519.not_dvd_of_dvd_sub_int`: common divisors of $f(x, y \pm a)$ and
  $f(x, y)$ that do not divide $\pm a$.
* `Papers.arxiv_2405_10519.witness_cor_m_part1_eval_prime`,
  `Papers.arxiv_2405_10519.witness_cor_m_part1_inner_prime`,
  `Papers.arxiv_2405_10519.witness_cor_m_part1_shift_prime`,
  `Papers.arxiv_2405_10519.not_cor_m_part1_of_eval_prime`,
  `Papers.arxiv_2405_10519.not_cor_m_part1_of_shift_prime`: failures of pairwise coprimality
  for $(f(x, y + f(x, b)), f(x, y), f(x, b))$.
* `Papers.arxiv_2405_10519.witness_cor_m_part2_first_clause`,
  `Papers.arxiv_2405_10519.not_cor_m_part2_first_clause`,
  `Papers.arxiv_2405_10519.witness_cor_m_part2_gcd_b_y`,
  `Papers.arxiv_2405_10519.not_cor_m_part2_gcd_b_y`: counterexamples to both clauses of the
  asymmetric shift primality consequence.
* `Papers.arxiv_2405_10519.witness_cor_m_part3`,
  `Papers.arxiv_2405_10519.not_cor_m_part3`: prime self-shifted evaluation $f(x, b + f(x, b))$
  with non-prime $f(x, b) = 1$.

## Source correspondence

* Section 4, unnumbered $\gcd(a, b) > 1$ claim: `witness_one_lt_gcd_prime_X0`,
  `witness_one_lt_gcd_prime_X1`, `not_not_prime_of_one_lt_gcd`.
* Section 4.1, Lemma 3(1): `witness_comp_diag_prime_X0`, `witness_comp_diag_prime_X1`,
  `not_not_prime_bivarEval_comp_diag`.
* Section 4.1, Lemma 3(2): `witness_comp_zero_prime_add`, `witness_comp_zero_prime_sq_add`,
  `witness_comp_zero_prime_X0`, `not_not_prime_bivarEval_comp_zero_of_ne_proj`,
  `not_not_prime_bivarEval_comp_zero_of_two_le`.
* Section 4.1, Lemma 4, part 3: `witness_shift_dvd_nat`,
  `not_dvd_of_dvd_shift_nat`.
* Section 4.1, Corollary 1, part 3: `witness_shift_dvd_int`, `not_dvd_of_dvd_sub_int`.
* Section 4.1, Corollary 2, part 1: `witness_cor_m_part1_eval_prime`,
  `witness_cor_m_part1_inner_prime`, `witness_cor_m_part1_shift_prime`,
  `not_cor_m_part1_of_eval_prime`, `not_cor_m_part1_of_shift_prime`.
* Section 4.1, Corollary 2, part 2: `witness_cor_m_part2_first_clause`,
  `not_cor_m_part2_first_clause`, `witness_cor_m_part2_gcd_b_y`, `not_cor_m_part2_gcd_b_y`.
* Section 4.1, Corollary 2, part 3: `witness_cor_m_part3`,
  `not_cor_m_part3`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10519

private theorem constantCoeff_eq_zero_of_eval {f : MvPolynomial (Fin 2) ℕ}
    (h : bivarEval f 0 0 = 0) : MvPolynomial.constantCoeff f = 0 := by
  rwa [← bivarEval_zero_zero]

private theorem ne_zero_of_bivarEval_ne_zero {f : MvPolynomial (Fin 2) ℕ} {x y : ℕ}
    (h : bivarEval f x y ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact h (bivarEval_zero x y)

private theorem ne_X0_of_bivarEval_ne {f : MvPolynomial (Fin 2) ℕ} {x y : ℕ}
    (h : bivarEval f x y ≠ x) : f ≠ MvPolynomial.X 0 := by
  rintro rfl
  exact h (bivarEval_X0 x y)

private theorem ne_X1_of_bivarEval_ne {f : MvPolynomial (Fin 2) ℕ} {x y : ℕ}
    (h : bivarEval f x y ≠ y) : f ≠ MvPolynomial.X 1 := by
  rintro rfl
  exact h (bivarEval_X1 x y)

/-! ### Unnumbered `gcd(a, b) > 1` claim -/

/-- Witness showing that `X 0` has zero constant term, is nonzero, and evaluates to the prime `2`
at `(2, 2)` despite `Nat.gcd 2 2 = 2 > 1`. -/
theorem witness_one_lt_gcd_prime_X0 :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      1 < Nat.gcd 2 2 ∧
      bivarEval (MvPolynomial.X 0) 2 2 = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0) 2 2) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    by decide, by simp, ?_⟩
  simp [Nat.prime_two]

/-- Witness showing that `X 1` has zero constant term, is nonzero, and evaluates to the prime `2`
at `(2, 2)` despite `Nat.gcd 2 2 = 2 > 1`. -/
theorem witness_one_lt_gcd_prime_X1 :
    MvPolynomial.constantCoeff (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      1 < Nat.gcd 2 2 ∧
      bivarEval (MvPolynomial.X 1) 2 2 = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 1) 2 2) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    by decide, by simp, ?_⟩
  simp [Nat.prime_two]

/-- Without excluding the coordinate projections `X 0` and `X 1`, `Nat.gcd a b > 1` does not
imply that `f(a, b)` is non-prime for positive inputs `a, b`. -/
theorem not_not_prime_of_one_lt_gcd :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (a b : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 → 1 ≤ a → 1 ≤ b →
        1 < Nat.gcd a b → ¬ Nat.Prime (bivarEval f a b) := by
  intro h
  obtain ⟨h0, hne, hg, _, hp⟩ := witness_one_lt_gcd_prime_X0
  exact h _ 2 2 h0 hne (by decide) (by decide) hg hp

/-! ### Self-composition `f(f(a, b), f(a, b))` -/

/-- Witness showing that `f(f(a, b), f(a, b))` can be prime when `f = X 0`, evaluated at
`(a, b) = (2, 1)`. -/
theorem witness_comp_diag_prime_X0 :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      bivarEval (MvPolynomial.X 0)
        (bivarEval (MvPolynomial.X 0) 2 1) (bivarEval (MvPolynomial.X 0) 2 1) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0)
        (bivarEval (MvPolynomial.X 0) 2 1) (bivarEval (MvPolynomial.X 0) 2 1)) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    by simp, ?_⟩
  simp [Nat.prime_two]

/-- Witness showing that `f(f(a, b), f(a, b))` can be prime when `f = X 1`, evaluated at
`(a, b) = (1, 2)`. -/
theorem witness_comp_diag_prime_X1 :
    MvPolynomial.constantCoeff (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      bivarEval (MvPolynomial.X 1)
        (bivarEval (MvPolynomial.X 1) 1 2) (bivarEval (MvPolynomial.X 1) 1 2) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 1)
        (bivarEval (MvPolynomial.X 1) 1 2) (bivarEval (MvPolynomial.X 1) 1 2)) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    by simp, ?_⟩
  simp [Nat.prime_two]

/-- Without excluding `X 0` and `X 1`, `f(f(a, b), f(a, b))` need not be composite for positive
integers `a, b`. -/
theorem not_not_prime_bivarEval_comp_diag :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (a b : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 → 1 ≤ a → 1 ≤ b →
        ¬ Nat.Prime (bivarEval f (bivarEval f a b) (bivarEval f a b)) := by
  intro h
  obtain ⟨h0, hne, _, hp⟩ := witness_comp_diag_prime_X0
  exact h _ 2 1 h0 hne (by decide) (by decide) hp

/-! ### Composition with zero second argument `f(x, f(x, 0))` -/

/-- Witness showing that for `f = X 0 + X 1` (distinct from `X 0` and `X 1`), `f(1, f(1, 0))`
equals the prime `2`. -/
theorem witness_comp_zero_prime_add :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1)
        1 (bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1) 1 0) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1)
        1 (bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1) 1 0)) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, ?_⟩
  simp [Nat.prime_two]

/-- Nonlinear witness showing that for `f = X 0 ^ 2 + X 1` (distinct from `X 0` and `X 1`),
`f(1, f(1, 0))` equals the prime `2`. -/
theorem witness_comp_zero_prime_sq_add :
    MvPolynomial.constantCoeff
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
        1 (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) 1 0) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
        1 (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) 1 0)) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, ?_⟩
  simp [Nat.prime_two]

/-- Witness showing that for `f = X 0`, `f(2, f(2, 0))` equals the prime `2` even though
`2 ≤ 2`. -/
theorem witness_comp_zero_prime_X0 :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      bivarEval (MvPolynomial.X 0) 2 (bivarEval (MvPolynomial.X 0) 2 0) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0) 2 (bivarEval (MvPolynomial.X 0) 2 0)) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    by simp, ?_⟩
  simp [Nat.prime_two]

/-- Even when `f ≠ X 0` and `f ≠ X 1`, `f(x, f(x, 0))` can be prime at `x = 1`. -/
theorem not_not_prime_bivarEval_comp_zero_of_ne_proj :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (x : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        f ≠ MvPolynomial.X 0 → f ≠ MvPolynomial.X 1 → 1 ≤ x →
        ¬ Nat.Prime (bivarEval f x (bivarEval f x 0)) := by
  intro h
  obtain ⟨h0, hne, hX0, hX1, _, hp⟩ := witness_comp_zero_prime_sq_add
  exact h _ 1 h0 hne hX0 hX1 (by decide) hp

/-- Even when `2 ≤ x`, `f(x, f(x, 0))` can be prime when `f = X 0`. -/
theorem not_not_prime_bivarEval_comp_zero_of_two_le :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (x : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 → 2 ≤ x →
        ¬ Nat.Prime (bivarEval f x (bivarEval f x 0)) := by
  intro h
  obtain ⟨h0, hne, _, hp⟩ := witness_comp_zero_prime_X0
  exact h _ 2 h0 hne (by decide) hp

/-! ### Shift divisibility converse over `ℕ` and `ℤ` -/

/-- Witness over `ℕ` showing that for `f = X 0 + X 1 ^ 2`, `e = 3` divides both `f(2, 1 + 1) = 6`
and `f(2, 1) = 3`, yet does not divide `1`. -/
theorem witness_shift_dvd_nat :
    MvPolynomial.constantCoeff
        (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 (1 + 1) = 6 ∧
      bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 1 = 3 ∧
      3 ∣ bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 (1 + 1) ∧
      3 ∣ bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 1 ∧
      ¬ (3 ∣ 1) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, by simp, ?_, ?_, by decide⟩ <;> simp

/-- Dividing both `f(x, y + a)` and `f(x, y)` does not imply dividing `a`, even for nonlinear
two-variable polynomials with zero constant term and positive inputs. -/
theorem not_dvd_of_dvd_shift_nat :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (e x y a : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        f ≠ MvPolynomial.X 0 → f ≠ MvPolynomial.X 1 →
        1 ≤ e → 1 ≤ x → 1 ≤ y → 1 ≤ a →
        e ∣ bivarEval f x (y + a) → e ∣ bivarEval f x y → e ∣ a := by
  intro h
  obtain ⟨h0, hne, hX0, hX1, _, _, h6, h3, hnot⟩ := witness_shift_dvd_nat
  exact hnot (h _ 3 2 1 1 h0 hne hX0 hX1 (by decide) (by decide) (by decide) (by decide) h6 h3)

/-- Witness over `ℤ` showing that for `f = X 0 + X 1 ^ 2`, `(3 : ℤ)` divides both
`f(2, 2 - 1) = 3` and `f(2, 2) = 6`, yet divides neither `-1` nor `1`. -/
theorem witness_shift_dvd_int :
    MvPolynomial.constantCoeff
        (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEvalZ (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 (2 - 1) = 3 ∧
      bivarEvalZ (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 2 = 6 ∧
      (3 : ℤ) ∣ bivarEvalZ (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 (2 - 1) ∧
      (3 : ℤ) ∣ bivarEvalZ (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) 2 2 ∧
      ¬ ((3 : ℤ) ∣ -(1 : ℤ)) ∧
      ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, by simp, by simp, by simp, by decide, by decide⟩

/-- Over `ℤ`, dividing both `f(x, y - a)` and `f(x, y)` does not imply dividing `-a`. -/
theorem not_dvd_of_dvd_sub_int :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (e : ℕ) (x y a : ℤ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        f ≠ MvPolynomial.X 0 → f ≠ MvPolynomial.X 1 →
        1 ≤ e → 1 ≤ x → 1 ≤ y → 1 ≤ a →
        (e : ℤ) ∣ bivarEvalZ f x (y - a) → (e : ℤ) ∣ bivarEvalZ f x y → (e : ℤ) ∣ (-a) := by
  intro h
  obtain ⟨h0, hne, hX0, hX1, _, _, h3, h6, hnot, _⟩ := witness_shift_dvd_int
  exact hnot (h _ 3 2 2 1 h0 hne hX0 hX1 (by decide) (by decide) (by decide) (by decide) h3 h6)

/-! ### Pairwise coprimality of `(f(x, y + f(x, b)), f(x, y), f(x, b))` -/

/-- Witness showing that for `f = X 0 ^ 2 + X 1 ^ 2`, `f(1, 1) = 2` is prime, yet `f(1, 1) = 2`,
`f(1, 3) = 10`, and `f(1, 1 + f(1, 3)) = 122` all have pairwise gcd `2`. -/
theorem witness_cor_m_part1_eval_prime :
    MvPolynomial.constantCoeff
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1 = 2 ∧
      bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3 = 10 ∧
      bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
        1 (1 + bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3) = 122 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1) ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1)
        (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3) = 2 ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
          1 (1 + bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3))
        (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1) = 2 ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
          1 (1 + bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3))
        (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3) = 2 := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, by simp, by simp, by simp [Nat.prime_two], by simp, by simp, by simp⟩

/-- Witness showing that for `f = X 0 ^ 2 + X 1 ^ 2` at `(x, y, b) = (1, 3, 1)`, the inner value
`f(1, 1) = 2` is prime, yet `f(1, 3) = 10`, `f(1, 1) = 2`, and `f(1, 3 + f(1, 1)) = 26` all
have pairwise gcd `2`. -/
theorem witness_cor_m_part1_inner_prime :
    MvPolynomial.constantCoeff
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1 = 2 ∧
      bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3 = 10 ∧
      bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
        1 (3 + bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1) = 26 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1) ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3)
        (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1) = 2 ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
          1 (3 + bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1))
        (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 3) = 2 ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
          1 (3 + bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1))
        (bivarEval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1 1) = 2 := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, by simp, by simp, by simp [Nat.prime_two], by simp, by simp, by simp⟩

/-- Witness showing that for `f = X 0`, `f(2, 1 + f(2, 1)) = 2` is prime while all three
evaluations `f(2, 1 + f(2, 1))`, `f(2, 1)`, and `f(2, 1)` equal `2`, so pairwise gcd is `2`. -/
theorem witness_cor_m_part1_shift_prime :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      bivarEval (MvPolynomial.X 0) 2 1 = 2 ∧
      bivarEval (MvPolynomial.X 0) 2 (1 + bivarEval (MvPolynomial.X 0) 2 1) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0) 2 (1 + bivarEval (MvPolynomial.X 0) 2 1)) ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0) 2 (1 + bivarEval (MvPolynomial.X 0) 2 1))
        (bivarEval (MvPolynomial.X 0) 2 1) = 2 ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0) 2 1) (bivarEval (MvPolynomial.X 0) 2 1) = 2 := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    by simp, by simp, ?_, ?_, ?_⟩
  · simp [Nat.prime_two]
  · simp
  · simp

/-- Primality of `f(x, y)` does not force `f(x, y + f(x, b))`, `f(x, y)`, and `f(x, b)` to be
pairwise coprime, even for nonlinear symmetric polynomials distinct from `X 0` and `X 1`. -/
theorem not_cor_m_part1_of_eval_prime :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (x y b : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        f ≠ MvPolynomial.X 0 → f ≠ MvPolynomial.X 1 →
        1 ≤ x → 1 ≤ y → 1 ≤ b → Nat.Prime (bivarEval f x y) →
        Nat.gcd (bivarEval f x (y + bivarEval f x b)) (bivarEval f x y) = 1 ∧
          Nat.gcd (bivarEval f x (y + bivarEval f x b)) (bivarEval f x b) = 1 ∧
          Nat.gcd (bivarEval f x y) (bivarEval f x b) = 1 := by
  intro h
  obtain ⟨h0, hne, hX0, hX1, _, _, _, hp, hgcd, _, _⟩ := witness_cor_m_part1_eval_prime
  have hres := h _ 1 1 3 h0 hne hX0 hX1 (by decide) (by decide) (by decide) hp
  omega

/-- Primality of `f(x, y + f(x, b))` does not force pairwise coprimality of
`f(x, y + f(x, b))`, `f(x, y)`, and `f(x, b)` without ruling out projection dependence on the
second variable. -/
theorem not_cor_m_part1_of_shift_prime :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (x y b : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        1 ≤ x → 1 ≤ y → 1 ≤ b → Nat.Prime (bivarEval f x (y + bivarEval f x b)) →
        Nat.gcd (bivarEval f x (y + bivarEval f x b)) (bivarEval f x y) = 1 ∧
          Nat.gcd (bivarEval f x (y + bivarEval f x b)) (bivarEval f x b) = 1 ∧
          Nat.gcd (bivarEval f x y) (bivarEval f x b) = 1 := by
  intro h
  obtain ⟨h0, hne, _, _, hp, hgcd, _⟩ := witness_cor_m_part1_shift_prime
  have hres := h _ 2 1 1 h0 hne (by decide) (by decide) (by decide) hp
  omega

/-! ### Asymmetric shift primality and `gcd b y = 1` -/

/-- Witness showing that for `f = X 0`, `f(2, 1 + f(4, 1)) = 2` is prime, yet
`Nat.gcd (f(2, 1)) (f(4, 1)) = 2 ≠ 1` and `f(2, 1) = 2 ≠ 4 = f(4, 1)`. -/
theorem witness_cor_m_part2_first_clause :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      bivarEval (MvPolynomial.X 0) 2 (1 + bivarEval (MvPolynomial.X 0) 4 1) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0) 2 (1 + bivarEval (MvPolynomial.X 0) 4 1)) ∧
      bivarEval (MvPolynomial.X 0) 2 1 = 2 ∧
      bivarEval (MvPolynomial.X 0) 4 1 = 4 ∧
      Nat.gcd (bivarEval (MvPolynomial.X 0) 2 1) (bivarEval (MvPolynomial.X 0) 4 1) = 2 ∧
      bivarEval (MvPolynomial.X 0) 2 1 ≠ bivarEval (MvPolynomial.X 0) 4 1 := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    by simp, by simp [Nat.prime_two], by simp, by simp, by simp, by simp⟩

/-- Without a strict-growth hypothesis on `f(x, y)` under second-argument shifts, primality of
`f(x, y + f(a, b))` does not imply `Nat.gcd (f(x, y)) (f(a, b)) = 1 ∨ f(x, y) = f(a, b)`. -/
theorem not_cor_m_part2_first_clause :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (x y a b : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        1 ≤ x → 1 ≤ y → 1 ≤ a → 1 ≤ b →
        Nat.Prime (bivarEval f x (y + bivarEval f a b)) →
        Nat.gcd (bivarEval f x y) (bivarEval f a b) = 1 ∨
          (bivarEval f x y = bivarEval f a b ∧ Nat.Prime (bivarEval f x y)) := by
  intro h
  obtain ⟨h0, hne, _, hp, _, _, hgcd, hneq⟩ := witness_cor_m_part2_first_clause
  rcases h _ 2 1 4 1 h0 hne (by decide) (by decide) (by decide) (by decide) hp with h1 | ⟨heq, _⟩
  · omega
  · exact hneq heq

/-- Witness showing that for `f = X 0 + X 1`, `(x, y, a, b) = (2, 2, 1, 2)` gives `y = x` and
prime `f(2, 2 + f(1, 2)) = 7`, yet `Nat.gcd b y = Nat.gcd 2 2 = 2`. -/
theorem witness_cor_m_part2_gcd_b_y :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1)
        2 (2 + bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1) 1 2) = 7 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1)
        2 (2 + bivarEval (MvPolynomial.X 0 + MvPolynomial.X 1) 1 2)) ∧
      Nat.gcd 2 2 = 2 := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, ?_, by decide⟩
  simp only [bivarEval_add, bivarEval_X0, bivarEval_X1]
  norm_num

/-- Primality of `f(x, y + f(a, b))` together with `y = x` does not imply `Nat.gcd b y = 1`, even
when `f ≠ X 0` and `f ≠ X 1`. -/
theorem not_cor_m_part2_gcd_b_y :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (x y a b : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        f ≠ MvPolynomial.X 0 → f ≠ MvPolynomial.X 1 →
        1 ≤ x → 1 ≤ y → 1 ≤ a → 1 ≤ b →
        Nat.Prime (bivarEval f x (y + bivarEval f a b)) → y = x → Nat.gcd b y = 1 := by
  intro h
  obtain ⟨h0, hne, hX0, hX1, _, hp, hgcd⟩ := witness_cor_m_part2_gcd_b_y
  have h1 := h _ 2 2 1 2 h0 hne hX0 hX1 (by decide) (by decide) (by decide) (by decide) hp rfl
  omega

/-! ### Self-shift primality `f(x, b + f(x, b))` -/

/-- Witness showing that for `f = X 0 * X 1`, `f(1, 1 + f(1, 1)) = 2` is prime while
`f(1, 1) = 1` is not prime. -/
theorem witness_cor_m_part3 :
    MvPolynomial.constantCoeff (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) = 0 ∧
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ 0 ∧
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ≠ MvPolynomial.X 1 ∧
      bivarEval (MvPolynomial.X 0 * MvPolynomial.X 1)
        1 (1 + bivarEval (MvPolynomial.X 0 * MvPolynomial.X 1) 1 1) = 2 ∧
      Nat.Prime (bivarEval (MvPolynomial.X 0 * MvPolynomial.X 1)
        1 (1 + bivarEval (MvPolynomial.X 0 * MvPolynomial.X 1) 1 1)) ∧
      bivarEval (MvPolynomial.X 0 * MvPolynomial.X 1) 1 1 = 1 ∧
      ¬ Nat.Prime (bivarEval (MvPolynomial.X 0 * MvPolynomial.X 1) 1 1) := by
  refine ⟨constantCoeff_eq_zero_of_eval (by simp),
    ne_zero_of_bivarEval_ne_zero (x := 1) (y := 1) (by simp),
    ne_X0_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    ne_X1_of_bivarEval_ne (x := 2) (y := 2) (by simp),
    by simp, ?_, by simp, ?_⟩
  · simp [Nat.prime_two]
  · simp [Nat.not_prime_one]

/-- Primality of `f(x, b + f(x, b))` does not imply primality of `f(x, b)` when `f(x, b) = 1`
is permitted. -/
theorem not_cor_m_part3 :
    ¬ ∀ (f : MvPolynomial (Fin 2) ℕ) (x b : ℕ),
      MvPolynomial.constantCoeff f = 0 → f ≠ 0 →
        f ≠ MvPolynomial.X 0 → f ≠ MvPolynomial.X 1 →
        1 ≤ x → 1 ≤ b →
        Nat.Prime (bivarEval f x (b + bivarEval f x b)) → Nat.Prime (bivarEval f x b) := by
  intro h
  obtain ⟨h0, hne, hX0, hX1, _, hp, _, hnot⟩ := witness_cor_m_part3
  exact hnot (h _ 1 1 h0 hne hX0 hX1 (by decide) (by decide) hp)

end Papers.arxiv_2405_10519
