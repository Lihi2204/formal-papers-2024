module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, "Three new classes of
   binomial Fibonacci sums", arXiv:2403.07878 (v1), https://arxiv.org/abs/2403.07878. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07878.BinetAndDattoli

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Motivating H-882 Identities and Binomial Sum Relations

This module formalizes the motivating Problem H-882 identities from Section 1 and all results
of Section 4 of Robert Frontczak's *Three new classes of binomial Fibonacci sums*
(`arXiv:2403.07878v1`). All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_07878.sum_choose_div_succ_fib_add_lucas` and
  `Papers.arxiv_2403_07878.sum_choose_div_succ_mul_fib_add_lucas`: motivating Problem H-882
  binomial identities for `F_k + L_k`.
* `Papers.arxiv_2403_07878.sum_choose_neg_one_pow_div_add_two_fib`,
  `Papers.arxiv_2403_07878.sum_choose_neg_one_pow_div_add_two_lucas`, and
  `Papers.arxiv_2403_07878.sum_choose_neg_one_pow_div_add_two_fib_add_lucas`: Section 4
  unnumbered sum relations and their closed-form evaluation.
* `Papers.arxiv_2403_07878.sum_relation_fib`,
  `Papers.arxiv_2403_07878.sum_relation_lucas`,
  `Papers.arxiv_2403_07878.sum_relation_particular_fib`, and
  `Papers.arxiv_2403_07878.sum_relation_particular_lucas`: general three-parameter
  Fibonacci/Lucas sum relations (`r ≠ 0`, `r + s ≠ 0`) and their `r = 1, s = 1, t = 0`
  specializations.
* `Papers.arxiv_2403_07878.sum_relation_even_fib`,
  `Papers.arxiv_2403_07878.sum_relation_even_lucas`,
  `Papers.arxiv_2403_07878.sum_relation_even_particular_fib`, and
  `Papers.arxiv_2403_07878.sum_relation_even_particular_lucas`: even-step Lucas-weighted
  sum relations and their `s = 2, t = 0` specializations.

## Source correspondence

From Robert Frontczak (`arXiv:2403.07878v1`):
* Section 1 (Problem H-882): `sum_choose_div_succ_fib_add_lucas`,
  `sum_choose_div_succ_mul_fib_add_lucas`.
* Section 4 (unnumbered identities):
  `sum_choose_neg_one_pow_div_add_two_fib`, `sum_choose_neg_one_pow_div_add_two_lucas`,
  `sum_choose_neg_one_pow_div_add_two_fib_add_lucas`.
* Section 4, Theorem 16: `sum_relation_fib`, `sum_relation_lucas`,
  `sum_relation_particular_fib`, `sum_relation_particular_lucas`.
* Section 4, Theorem 17: `sum_relation_even_fib`,
  `sum_relation_even_lucas`, `sum_relation_even_particular_fib`,
  `sum_relation_even_particular_lucas`.
-/

@[expose] public section

namespace Papers.arxiv_2403_07878

/-! ### Private golden-pair, Binet recombination, and Dattoli closed-form helpers -/

section Helpers

private abbrev IsGoldenPair (a b : ℝ) : Prop :=
  (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
    (a = Real.goldenConj ∧ b = Real.goldenRatio)

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := by positivity

private lemma cast_add_one_ne_zero (m : ℕ) : (m : ℝ) + 1 ≠ 0 := by positivity

private lemma cast_add_two_ne_zero (m : ℕ) : (m : ℝ) + 2 ≠ 0 := by positivity

private lemma fib_ne_zero_of_ne_zero {m : ℤ} (hm : m ≠ 0) : (Int.fib m : ℝ) ≠ 0 := by
  exact_mod_cast mt Int.fib_eq_zero.mp hm

private lemma one_add_goldenPair_eq_sq {a b : ℝ} (hab : IsGoldenPair a b) : 1 + a = a ^ 2 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [Real.goldenRatio_sq]
  · linarith [Real.goldenConj_sq]

private lemma goldenPair_inv_eq_neg {a b : ℝ} (hab : IsGoldenPair a b) : a⁻¹ = -b := by
  have ha := (goldenPair_ne_zero hab).1
  have hmul := goldenPair_mul hab
  field_simp [ha]
  linarith

private lemma goldenPair_zpow_neg_eq {a b : ℝ} (hab : IsGoldenPair a b) (m : ℤ) :
    a ^ (-m) = (-1 : ℝ) ^ m * b ^ m := by
  have h := goldenPair_zpow_symm hab m
  calc
    a ^ (-m) = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * a ^ (-m) := by
      rw [neg_one_zpow_mul_self, one_mul]
    _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * a ^ (-m)) := by ring
    _ = (-1 : ℝ) ^ m * b ^ m := by rw [← h]

private lemma neg_one_zpow_of_even {m : ℤ} (hm : Even m) : (-1 : ℝ) ^ m = 1 := by
  obtain ⟨q, rfl⟩ := hm
  rw [← two_mul, neg_one_zpow_two_mul]

private lemma coe_intFib_neg (m : ℤ) :
    (Int.fib (-m) : ℝ) = (-1 : ℝ) ^ (m + 1) * (Int.fib m : ℝ) := by
  have h := congrArg (Rat.cast (K := ℝ)) (Int.coe_fib_neg m)
  simpa using h

private lemma coe_intLucas_neg (m : ℤ) :
    (Int.lucas (-m) : ℝ) = (-1 : ℝ) ^ m * (Int.lucas m : ℝ) := by
  rw [coe_intLucas_eq, coe_intLucas_eq, goldenRatio_zpow_neg, goldenConj_zpow_neg]
  ring

private lemma binet_fib_sub_swap (m : ℤ) :
    (Real.goldenConj ^ m - Real.goldenRatio ^ m) / Real.sqrt 5 = -(Int.fib m : ℝ) := by
  rw [← neg_sub (Real.goldenRatio ^ m), neg_div, Real.coe_intFib_eq]

private lemma binet_lucas_add_swap (m : ℤ) :
    Real.goldenConj ^ m + Real.goldenRatio ^ m = (Int.lucas m : ℝ) := by
  rw [add_comm, coe_intLucas_eq]

private lemma binet_fib_of_mul_sum_eq {n : ℕ} {P : ℝ} {c₁ c₂ : ℕ → ℝ} {i₁ i₂ : ℕ → ℤ}
    (h : ∀ a b, IsGoldenPair a b →
      P * ∑ k ∈ Finset.range (n + 1), c₁ k * a ^ i₁ k =
        ∑ k ∈ Finset.range (n + 1), c₂ k * a ^ i₂ k) :
    P * ∑ k ∈ Finset.range (n + 1), c₁ k * (Int.fib (i₁ k) : ℝ) =
      ∑ k ∈ Finset.range (n + 1), c₂ k * (Int.fib (i₂ k) : ℝ) := by
  rw [← sum_binet_fib, ← sum_binet_fib, mul_div_assoc', mul_sub,
    h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)]

private lemma binet_lucas_of_mul_sum_eq {n : ℕ} {P : ℝ} {c₁ c₂ : ℕ → ℝ} {i₁ i₂ : ℕ → ℤ}
    (h : ∀ a b, IsGoldenPair a b →
      P * ∑ k ∈ Finset.range (n + 1), c₁ k * a ^ i₁ k =
        ∑ k ∈ Finset.range (n + 1), c₂ k * a ^ i₂ k) :
    P * ∑ k ∈ Finset.range (n + 1), c₁ k * (Int.lucas (i₁ k) : ℝ) =
      ∑ k ∈ Finset.range (n + 1), c₂ k * (Int.lucas (i₂ k) : ℝ) := by
  rw [← sum_binet_lucas, ← sum_binet_lucas, mul_add,
    h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)]

private lemma binet_fib_sum_eq_three_swap {n : ℕ} {c : ℕ → ℝ} {idx : ℕ → ℤ}
    {A B C : ℝ} {i₁ i₂ i₃ : ℤ}
    (h : ∀ a b, IsGoldenPair a b →
      ∑ k ∈ Finset.range (n + 1), c k * a ^ idx k = A * b ^ i₁ + B * b ^ i₂ + C * b ^ i₃) :
    ∑ k ∈ Finset.range (n + 1), c k * (Int.fib (idx k) : ℝ) =
      -(A * (Int.fib i₁ : ℝ)) - B * (Int.fib i₂ : ℝ) - C * (Int.fib i₃ : ℝ) := by
  rw [← sum_binet_fib, h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)]
  have h1 := binet_fib_sub_swap i₁
  have h2 := binet_fib_sub_swap i₂
  have h3 := binet_fib_sub_swap i₃
  calc
    (A * Real.goldenConj ^ i₁ + B * Real.goldenConj ^ i₂ + C * Real.goldenConj ^ i₃ -
        (A * Real.goldenRatio ^ i₁ + B * Real.goldenRatio ^ i₂ + C * Real.goldenRatio ^ i₃)) /
        Real.sqrt 5
      = A * ((Real.goldenConj ^ i₁ - Real.goldenRatio ^ i₁) / Real.sqrt 5) +
          B * ((Real.goldenConj ^ i₂ - Real.goldenRatio ^ i₂) / Real.sqrt 5) +
          C * ((Real.goldenConj ^ i₃ - Real.goldenRatio ^ i₃) / Real.sqrt 5) := by ring
    _ = -(A * (Int.fib i₁ : ℝ)) - B * (Int.fib i₂ : ℝ) - C * (Int.fib i₃ : ℝ) := by
          rw [h1, h2, h3]; ring

private lemma binet_lucas_sum_eq_three_swap {n : ℕ} {c : ℕ → ℝ} {idx : ℕ → ℤ}
    {A B C : ℝ} {i₁ i₂ i₃ : ℤ}
    (h : ∀ a b, IsGoldenPair a b →
      ∑ k ∈ Finset.range (n + 1), c k * a ^ idx k = A * b ^ i₁ + B * b ^ i₂ + C * b ^ i₃) :
    ∑ k ∈ Finset.range (n + 1), c k * (Int.lucas (idx k) : ℝ) =
      A * (Int.lucas i₁ : ℝ) + B * (Int.lucas i₂ : ℝ) + C * (Int.lucas i₃ : ℝ) := by
  rw [← sum_binet_lucas, h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)]
  calc
    A * Real.goldenConj ^ i₁ + B * Real.goldenConj ^ i₂ + C * Real.goldenConj ^ i₃ +
        (A * Real.goldenRatio ^ i₁ + B * Real.goldenRatio ^ i₂ + C * Real.goldenRatio ^ i₃)
      = A * (Real.goldenConj ^ i₁ + Real.goldenRatio ^ i₁) +
          B * (Real.goldenConj ^ i₂ + Real.goldenRatio ^ i₂) +
          C * (Real.goldenConj ^ i₃ + Real.goldenRatio ^ i₃) := by ring
    _ = A * (Int.lucas i₁ : ℝ) + B * (Int.lucas i₂ : ℝ) + C * (Int.lucas i₃ : ℝ) := by
          rw [binet_lucas_add_swap, binet_lucas_add_swap, binet_lucas_add_swap]

private lemma binet_fib_sum_eq_one_two_swap {n : ℕ} {c : ℕ → ℝ} {idx : ℕ → ℤ}
    {A B C : ℝ} {i₁ i₂ i₃ : ℤ}
    (h : ∀ a b, IsGoldenPair a b →
      ∑ k ∈ Finset.range (n + 1), c k * a ^ idx k = A * a ^ i₁ + B * b ^ i₂ + C * b ^ i₃) :
    ∑ k ∈ Finset.range (n + 1), c k * (Int.fib (idx k) : ℝ) =
      A * (Int.fib i₁ : ℝ) - B * (Int.fib i₂ : ℝ) - C * (Int.fib i₃ : ℝ) := by
  rw [← sum_binet_fib, h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)]
  have h1 := (Real.coe_intFib_eq i₁).symm
  have h2 := binet_fib_sub_swap i₂
  have h3 := binet_fib_sub_swap i₃
  calc
    (A * Real.goldenRatio ^ i₁ + B * Real.goldenConj ^ i₂ + C * Real.goldenConj ^ i₃ -
        (A * Real.goldenConj ^ i₁ + B * Real.goldenRatio ^ i₂ + C * Real.goldenRatio ^ i₃)) /
        Real.sqrt 5
      = A * ((Real.goldenRatio ^ i₁ - Real.goldenConj ^ i₁) / Real.sqrt 5) +
          B * ((Real.goldenConj ^ i₂ - Real.goldenRatio ^ i₂) / Real.sqrt 5) +
          C * ((Real.goldenConj ^ i₃ - Real.goldenRatio ^ i₃) / Real.sqrt 5) := by ring
    _ = A * (Int.fib i₁ : ℝ) - B * (Int.fib i₂ : ℝ) - C * (Int.fib i₃ : ℝ) := by
          rw [h1, h2, h3]; ring

private lemma binet_lucas_sum_eq_one_two_swap {n : ℕ} {c : ℕ → ℝ} {idx : ℕ → ℤ}
    {A B C : ℝ} {i₁ i₂ i₃ : ℤ}
    (h : ∀ a b, IsGoldenPair a b →
      ∑ k ∈ Finset.range (n + 1), c k * a ^ idx k = A * a ^ i₁ + B * b ^ i₂ + C * b ^ i₃) :
    ∑ k ∈ Finset.range (n + 1), c k * (Int.lucas (idx k) : ℝ) =
      A * (Int.lucas i₁ : ℝ) + B * (Int.lucas i₂ : ℝ) + C * (Int.lucas i₃ : ℝ) := by
  rw [← sum_binet_lucas, h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)]
  calc
    A * Real.goldenRatio ^ i₁ + B * Real.goldenConj ^ i₂ + C * Real.goldenConj ^ i₃ +
        (A * Real.goldenConj ^ i₁ + B * Real.goldenRatio ^ i₂ + C * Real.goldenRatio ^ i₃)
      = A * (Real.goldenRatio ^ i₁ + Real.goldenConj ^ i₁) +
          B * (Real.goldenConj ^ i₂ + Real.goldenRatio ^ i₂) +
          C * (Real.goldenConj ^ i₃ + Real.goldenRatio ^ i₃) := by ring
    _ = A * (Int.lucas i₁ : ℝ) + B * (Int.lucas i₂ : ℝ) + C * (Int.lucas i₃ : ℝ) := by
          rw [coe_intLucas_eq, binet_lucas_add_swap, binet_lucas_add_swap]

private lemma dattoli_rhs_closed_form {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (x ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (((1 + x) ^ (n + 2) - 1) / x ^ 2) -
        (1 / ((n : ℝ) + 1)) * (1 / x) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hn1 : (n : ℝ) + 1 ≠ 0 := cast_add_one_ne_zero n
  have hn2 : (n : ℝ) + 2 ≠ 0 := cast_add_two_ne_zero n
  have hrel := dattoli_sum_relation x n
  have h2 := dattoli_identity_two x n
  have hmul : x ^ 2 *
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (x ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      ((1 + x) ^ (n + 2) - ((n : ℝ) + 2) * x - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [← hrel, Finset.mul_sum, ← h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add x k 2]
    ring
  have hsplit :
      ((1 + x) ^ (n + 2) - ((n : ℝ) + 2) * x - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        x ^ 2 * ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (((1 + x) ^ (n + 2) - 1) / x ^ 2) -
          (1 / ((n : ℝ) + 1)) * (1 / x)) := by
    field_simp [hx, hx2, hn1, hn2]
    ring
  rw [hsplit] at hmul
  exact mul_left_cancel₀ hx2 hmul

end Helpers

/-! ### Motivating Problem H-882 identities -/

section MotivatingH882

private lemma goldenPair_sum_choose_div_succ {a b : ℝ} (hab : IsGoldenPair a b) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (a ^ ((k : ℤ) + 1) / ((k : ℝ) + 1)) =
      (a ^ (2 * (n : ℤ) + 2) - 1) / ((n : ℝ) + 1) := by
  have ha := (goldenPair_ne_zero hab).1
  have h1 := sum_choose_div_succ_mul_pow a n
  have hsq : 1 + a = a ^ 2 := one_add_goldenPair_eq_sq hab
  rw [hsq, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega] at h1
  have hpow : a ^ (2 * n + 2) = a ^ (2 * (n : ℤ) + 2) := by
    rw [← zpow_natCast a (2 * n + 2)]
    push_cast
    rfl
  rw [← hpow, ← h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : a ^ ((k : ℤ) + 1) = a ^ (k + 1) := by
    rw [← zpow_natCast a (k + 1)]
    push_cast
    rfl
  rw [hk]

private lemma goldenPair_sum_choose_div_succ_mul {a b : ℝ} (hab : IsGoldenPair a b) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (a ^ ((k : ℤ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (a ^ (2 * (n : ℤ) + 3) + b - ((n : ℝ) + 2)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have ha := (goldenPair_ne_zero hab).1
  have hinv := goldenPair_inv_eq_neg hab
  have hsq : 1 + a = a ^ 2 := one_add_goldenPair_eq_sq hab
  have hrhs := dattoli_rhs_closed_form ha n
  have hmul := congrArg (a * ·) hrhs
  rw [Finset.mul_sum] at hmul
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          a * ((n.choose k : ℝ) * (a ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (a ^ ((k : ℤ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : a ^ ((k : ℤ) + 1) = a * a ^ k := by
      rw [zpow_add₀ ha, zpow_natCast, zpow_one, mul_comm]
    rw [hk]
    ring
  rw [hL] at hmul
  rw [hmul, hsq, ← pow_mul, show 2 * (n + 2) = 2 * n + 4 by omega]
  have hn1 : (n : ℝ) + 1 ≠ 0 := cast_add_one_ne_zero n
  have hn2 : (n : ℝ) + 2 ≠ 0 := cast_add_two_ne_zero n
  have hpow : a ^ (2 * n + 4) = a * a ^ (2 * (n : ℤ) + 3) := by
    rw [← zpow_natCast a (2 * n + 4), show ((2 * n + 4 : ℕ) : ℤ) = 1 + (2 * (n : ℤ) + 3) by
      push_cast; ring, zpow_add₀ ha, zpow_one]
  rw [hpow]
  field_simp [ha, hn1, hn2]
  have hinv' : a * b = -1 := goldenPair_mul hab
  calc
    a * a ^ (2 * (n : ℤ) + 3) - 1 - a * ((n : ℝ) + 2)
      = a * a ^ (2 * (n : ℤ) + 3) + a * b - a * ((n : ℝ) + 2) := by rw [hinv']; ring
    _ = a * (a ^ (2 * (n : ℤ) + 3) + b - ((n : ℝ) + 2)) := by ring

/-- Motivating binomial identity with denominator `k + 1` for `F_k + L_k`. -/
theorem sum_choose_div_succ_fib_add_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (((Int.fib k : ℝ) + (Int.lucas k : ℝ)) / ((k : ℝ) + 1)) =
      ((Int.fib (2 * (n : ℤ) + 1) : ℝ) + (Int.lucas (2 * (n : ℤ) + 1) : ℝ)) /
        ((n : ℝ) + 1) := by
  have hcomb : ∀ m : ℤ, (Int.fib m : ℝ) + (Int.lucas m : ℝ) = 2 * (Int.fib (m + 1) : ℝ) := by
    intro m
    exact_mod_cast (Int.two_mul_fib_add_one m).symm
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (((Int.fib k : ℝ) + (Int.lucas k : ℝ)) / ((k : ℝ) + 1)) =
        2 * ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / ((k : ℝ) + 1)) * (Int.fib ((k : ℤ) + 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcomb k]
    ring
  rw [hsum, hcomb (2 * (n : ℤ) + 1)]
  rw [show 2 * (n : ℤ) + 1 + 1 = 2 * (n : ℤ) + 2 by ring]
  have hfib :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / ((k : ℝ) + 1)) * (Int.fib ((k : ℤ) + 1) : ℝ) =
        (Int.fib (2 * (n : ℤ) + 2) : ℝ) / ((n : ℝ) + 1) := by
    rw [← sum_binet_fib]
    have hφ := goldenPair_sum_choose_div_succ (Or.inl ⟨rfl, rfl⟩) n
    have hψ := goldenPair_sum_choose_div_succ (Or.inr ⟨rfl, rfl⟩) n
    have hφ' : ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / ((k : ℝ) + 1)) * Real.goldenRatio ^ ((k : ℤ) + 1) =
        (Real.goldenRatio ^ (2 * (n : ℤ) + 2) - 1) / ((n : ℝ) + 1) := by
      rw [← hφ]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hψ' : ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / ((k : ℝ) + 1)) * Real.goldenConj ^ ((k : ℤ) + 1) =
        (Real.goldenConj ^ (2 * (n : ℤ) + 2) - 1) / ((n : ℝ) + 1) := by
      rw [← hψ]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hφ', hψ', Real.coe_intFib_eq]
    ring
  rw [hfib]
  ring

/-- Motivating binomial identity with denominator `(k + 1) * (k + 2)` for `F_k + L_k`. -/
theorem sum_choose_div_succ_mul_fib_add_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (((Int.fib k : ℝ) + (Int.lucas k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      ((Int.fib (2 * (n : ℤ) + 2) : ℝ) + (Int.lucas (2 * (n : ℤ) + 2) : ℝ) - 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hcomb : ∀ m : ℤ, (Int.fib m : ℝ) + (Int.lucas m : ℝ) = 2 * (Int.fib (m + 1) : ℝ) := by
    intro m
    exact_mod_cast (Int.two_mul_fib_add_one m).symm
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            (((Int.fib k : ℝ) + (Int.lucas k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        2 * ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (Int.fib ((k : ℤ) + 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcomb k]
    ring
  rw [hsum, hcomb (2 * (n : ℤ) + 2)]
  rw [show 2 * (n : ℤ) + 2 + 1 = 2 * (n : ℤ) + 3 by ring]
  have hfib :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (Int.fib ((k : ℤ) + 1) : ℝ) =
        ((Int.fib (2 * (n : ℤ) + 3) : ℝ) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [← sum_binet_fib]
    have hφ := goldenPair_sum_choose_div_succ_mul (Or.inl ⟨rfl, rfl⟩) n
    have hψ := goldenPair_sum_choose_div_succ_mul (Or.inr ⟨rfl, rfl⟩) n
    have hφ' : ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * Real.goldenRatio ^ ((k : ℤ) + 1) =
        (Real.goldenRatio ^ (2 * (n : ℤ) + 3) + Real.goldenConj - ((n : ℝ) + 2)) /
          (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [← hφ]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hψ' : ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * Real.goldenConj ^ ((k : ℤ) + 1) =
        (Real.goldenConj ^ (2 * (n : ℤ) + 3) + Real.goldenRatio - ((n : ℝ) + 2)) /
          (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [← hψ]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hφ', hψ', Real.coe_intFib_eq]
    have hdiff : Real.goldenRatio - Real.goldenConj = Real.sqrt 5 :=
      Real.goldenRatio_sub_goldenConj
    have hn1 : (n : ℝ) + 1 ≠ 0 := cast_add_one_ne_zero n
    have hn2 : (n : ℝ) + 2 ≠ 0 := cast_add_two_ne_zero n
    field_simp [sqrt5_ne_zero, hn1, hn2]
    linarith
  rw [hfib]
  ring

end MotivatingH882

/-! ### Unnumbered Section 4 identities -/

section UnnumberedSumRelations

private lemma goldenPair_sum_choose_neg_one_pow_div_add_two {a b : ℝ} (hab : IsGoldenPair a b)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2))) * a ^ (2 * (n : ℤ) - k) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * a ^ (k : ℤ) := by
  have hsq : 1 + a = a ^ 2 := one_add_goldenPair_eq_sq hab
  have hrel := dattoli_sum_relation a n
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2))) * a ^ (2 * (n : ℤ) - k) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) * a ^ k * (1 + a) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : a ^ (2 * (n : ℤ) - k) = a ^ k * (1 + a) ^ (n - k) := by
      rw [hsq, ← pow_mul, ← pow_add, ← zpow_natCast a (k + 2 * (n - k))]
      congr 1
      omega
    rw [hpow]
    ring
  have hR :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (a ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * a ^ (k : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_natCast]
    ring
  rw [hL, hrel, hR]

/-- Alternating binomial Fibonacci sum with weight `1 / (k + 2)`. -/
theorem sum_choose_neg_one_pow_div_add_two_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
          (Int.fib (2 * (n : ℤ) - k) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.fib k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have h := binet_fib_of_mul_sum_eq (P := 1) fun a b hab ↦
    (one_mul _).trans (goldenPair_sum_choose_neg_one_pow_div_add_two hab n)
  rw [one_mul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ by ring
  · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Alternating binomial Lucas sum with weight `1 / (k + 2)`. -/
theorem sum_choose_neg_one_pow_div_add_two_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
          (Int.lucas (2 * (n : ℤ) - k) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.lucas k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have h := binet_lucas_of_mul_sum_eq (P := 1) fun a b hab ↦
    (one_mul _).trans (goldenPair_sum_choose_neg_one_pow_div_add_two hab n)
  rw [one_mul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ by ring
  · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Alternating binomial sum identity for `F + L` and its closed-form evaluation. -/
theorem sum_choose_neg_one_pow_div_add_two_fib_add_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (((Int.fib (2 * (n : ℤ) - k) : ℝ) + (Int.lucas (2 * (n : ℤ) - k) : ℝ)) /
            ((k : ℝ) + 2)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (((Int.fib k : ℝ) + (Int.lucas k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (((Int.fib k : ℝ) + (Int.lucas k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      ((Int.fib (2 * (n : ℤ) + 2) : ℝ) + (Int.lucas (2 * (n : ℤ) + 2) : ℝ) - 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  refine ⟨?_, sum_choose_div_succ_mul_fib_add_lucas n⟩
  have hF := sum_choose_neg_one_pow_div_add_two_fib n
  have hL := sum_choose_neg_one_pow_div_add_two_lucas n
  have hadd := congrArg₂ (· + ·) hF hL
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hadd
  calc
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (((Int.fib (2 * (n : ℤ) - k) : ℝ) + (Int.lucas (2 * (n : ℤ) - k) : ℝ)) /
            ((k : ℝ) + 2))
      = ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
              (Int.fib (2 * (n : ℤ) - k) : ℝ) +
            (n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
              (Int.lucas (2 * (n : ℤ) - k) : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * ((Int.fib k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) +
            (n.choose k : ℝ) * ((Int.lucas k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) := hadd
    _ = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            (((Int.fib k : ℝ) + (Int.lucas k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring

end UnnumberedSumRelations

/-! ### General three-parameter sum relations and specializations -/

section SumRelationOne

private lemma goldenPair_one_add_shift {a b : ℝ} (hab : IsGoldenPair a b) {r s : ℤ}
    (hrs : r + s ≠ 0) :
    1 + (-(Int.fib r : ℝ) / (Int.fib (r + s) : ℝ) * a ^ s) =
      (-1 : ℝ) ^ r * a ^ (-r) * ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) := by
  have hF : (Int.fib (r + s) : ℝ) ≠ 0 := fib_ne_zero_of_ne_zero hrs
  have hshift := goldenPair_intFib_shift hab r s
  have hsymm := goldenPair_zpow_symm hab r
  have hnum : (Int.fib (r + s) : ℝ) - (Int.fib r : ℝ) * a ^ s =
      (-1 : ℝ) ^ r * a ^ (-r) * (Int.fib s : ℝ) := by
    rw [hshift, hsymm]
  field_simp [hF]
  linarith

private lemma goldenPair_sum_relation_lhs_eq_mid {a b : ℝ} (hab : IsGoldenPair a b)
    {r s : ℤ} (hrs : r + s ≠ 0) (t : ℤ) (n : ℕ) :
    (Int.fib (r + s) : ℝ) ^ (-(n : ℤ)) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
            (Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k)) *
            a ^ (s * k - r * ((n : ℤ) - k) + t) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k) * a ^ (s * k + t) := by
  have ha := (goldenPair_ne_zero hab).1
  have hF : (Int.fib (r + s) : ℝ) ≠ 0 := fib_ne_zero_of_ne_zero hrs
  set x : ℝ := -(Int.fib r : ℝ) / (Int.fib (r + s) : ℝ) * a ^ s
  have hx1 : 1 + x = (-1 : ℝ) ^ r * a ^ (-r) * ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) :=
    goldenPair_one_add_shift hab hrs
  have hrel := congrArg (a ^ t * ·) (dattoli_sum_relation x n)
  rw [Finset.mul_sum, Finset.mul_sum] at hrel
  have hL :
      (Int.fib (r + s) : ℝ) ^ (-(n : ℤ)) *
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
              (Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k)) *
              a ^ (s * k - r * ((n : ℤ) - k) + t) =
        ∑ k ∈ Finset.range (n + 1),
          a ^ t * ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
            x ^ k * (1 + x) ^ (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hx1]
    have hxk : x ^ k = (-1 : ℝ) ^ k * ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k *
        a ^ (s * (k : ℤ)) := by
      rw [show x = (-1 : ℝ) * ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) * a ^ s by
        dsimp [x]; ring]
      rw [mul_pow, mul_pow, ← zpow_natCast (a ^ s) k, ← zpow_mul]
    have h1xk : ((-1 : ℝ) ^ r * a ^ (-r) * ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ))) ^ (n - k) =
        (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * a ^ (-r * ((n : ℤ) - k)) *
          ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ (n - k) := by
      rw [mul_pow, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ r) (n - k), ← zpow_mul,
        ← zpow_natCast (a ^ (-r)) (n - k), ← zpow_mul]
      rw [Int.ofNat_sub hkn]
    rw [hxk, h1xk, div_pow, div_pow, zpow_neg, zpow_natCast]
    have hFpow : (Int.fib (r + s) : ℝ) ^ k * (Int.fib (r + s) : ℝ) ^ (n - k) =
        (Int.fib (r + s) : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hapow : a ^ t * a ^ (s * (k : ℤ)) * a ^ (-r * ((n : ℤ) - k)) =
        a ^ (s * k - r * ((n : ℤ) - k) + t) := by
      rw [← zpow_add₀ ha, ← zpow_add₀ ha]
      congr 1
      ring
    have hm1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      ((Int.fib (r + s) : ℝ) ^ n)⁻¹ *
          (((n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
            (Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k)) *
            a ^ (s * k - r * ((n : ℤ) - k) + t))
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
            ((Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k) /
              ((Int.fib (r + s) : ℝ) ^ k * (Int.fib (r + s) : ℝ) ^ (n - k))) *
            (a ^ t * a ^ (s * (k : ℤ)) * a ^ (-r * ((n : ℤ) - k))) := by
          rw [hFpow, hapow]; ring
      _ = a ^ t * ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
            ((-1 : ℝ) ^ k * ((Int.fib r : ℝ) ^ k / (Int.fib (r + s) : ℝ) ^ k) *
              a ^ (s * (k : ℤ))) *
            ((-1 : ℝ) ^ (r * ((n : ℤ) - k)) * a ^ (-r * ((n : ℤ) - k)) *
              ((Int.fib s : ℝ) ^ (n - k) / (Int.fib (r + s) : ℝ) ^ (n - k)))) := by
          have := hm1
          calc
            (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
                ((Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k) /
                  ((Int.fib (r + s) : ℝ) ^ k * (Int.fib (r + s) : ℝ) ^ (n - k))) *
                (a ^ t * a ^ (s * (k : ℤ)) * a ^ (-r * ((n : ℤ) - k)))
              = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
                  ((n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
                    ((Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k) /
                      ((Int.fib (r + s) : ℝ) ^ k * (Int.fib (r + s) : ℝ) ^ (n - k))) *
                    (a ^ t * a ^ (s * (k : ℤ)) * a ^ (-r * ((n : ℤ) - k)))) := by
                  rw [this, one_mul]
            _ = _ := by ring
  have hR :
      ∑ k ∈ Finset.range (n + 1),
          a ^ t * ((n.choose k : ℝ) * (x ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
            ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k) * a ^ (s * k + t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxk : x ^ k = (-1 : ℝ) ^ k * ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k *
        a ^ (s * (k : ℤ)) := by
      rw [show x = (-1 : ℝ) * ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) * a ^ s by
        dsimp [x]; ring]
      rw [mul_pow, mul_pow, ← zpow_natCast (a ^ s) k, ← zpow_mul]
    have hapow : a ^ (s * (k : ℤ)) * a ^ t = a ^ (s * k + t) := (zpow_add₀ ha _ _).symm
    rw [hxk, ← hapow]
    ring
  rw [hL, hrel, hR]

private lemma goldenPair_sum_relation_mid_eq_rhs {a b : ℝ} (hab : IsGoldenPair a b)
    {r s : ℤ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k) * a ^ (s * k + t) =
      ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.fib s : ℝ) / (Int.fib r : ℝ)) ^ 2 *
          ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ n * (-1 : ℝ) ^ t) *
          b ^ (2 * s + r * (n + 2) - t) +
        (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) ^ 2 * (-1 : ℝ) ^ t) *
          b ^ (2 * s - t) +
        ((1 / ((n : ℝ) + 1)) * ((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) *
          (-1 : ℝ) ^ (s + t)) * b ^ (s - t) := by
  have ha := (goldenPair_ne_zero hab).1
  have hFr : (Int.fib r : ℝ) ≠ 0 := fib_ne_zero_of_ne_zero hr
  have hFrs : (Int.fib (r + s) : ℝ) ≠ 0 := fib_ne_zero_of_ne_zero hrs
  set x : ℝ := -(Int.fib r : ℝ) / (Int.fib (r + s) : ℝ) * a ^ s
  have hx : x ≠ 0 := mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hFr) hFrs) (zpow_ne_zero s ha)
  have hx1 : 1 + x = (-1 : ℝ) ^ r * a ^ (-r) * ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) :=
    goldenPair_one_add_shift hab hrs
  have hcl := congrArg (a ^ t * ·) (dattoli_rhs_closed_form hx n)
  rw [Finset.mul_sum] at hcl
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
            ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k) * a ^ (s * k + t) =
        ∑ k ∈ Finset.range (n + 1),
          a ^ t * ((n.choose k : ℝ) * (x ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxk : x ^ k = (-1 : ℝ) ^ k * ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k *
        a ^ (s * (k : ℤ)) := by
      rw [show x = (-1 : ℝ) * ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) * a ^ s by
        dsimp [x]; ring]
      rw [mul_pow, mul_pow, ← zpow_natCast (a ^ s) k, ← zpow_mul]
    rw [hxk, show a ^ (s * k + t) = a ^ t * a ^ (s * (k : ℤ)) from by
      rw [← zpow_add₀ ha]; congr 1; ring]
    ring
  rw [hL, hcl, hx1]
  have hxpow : x ^ 2 = ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ 2 * a ^ (2 * s) := by
    dsimp [x]
    rw [mul_pow, ← zpow_natCast (a ^ s) 2, ← zpow_mul,
      show s * (2 : ℕ) = 2 * s by push_cast; ring]
    ring
  have h1xpow :
      ((-1 : ℝ) ^ r * a ^ (-r) * ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ))) ^ (n + 2) =
        (-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * a ^ (-r * ((n : ℤ) + 2)) *
          ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ (n + 2) := by
    rw [mul_pow, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ r) (n + 2), ← zpow_mul,
      ← zpow_natCast (a ^ (-r)) (n + 2), ← zpow_mul]
    push_cast
    rfl
  rw [hxpow, h1xpow]
  have hT1 : a ^ t * (a ^ (-r * ((n : ℤ) + 2)) / a ^ (2 * s)) =
      (-1 : ℝ) ^ (r * ((n : ℤ) + 2) + t) * b ^ (2 * s + r * (n + 2) - t) := by
    rw [← zpow_sub₀ ha, ← zpow_add₀ ha]
    have hexp : t + (-r * ((n : ℤ) + 2) - 2 * s) = -(2 * s + r * (n + 2) - t) := by ring
    rw [hexp, goldenPair_zpow_neg_eq hab]
    have hsign : (-1 : ℝ) ^ (2 * s + r * (n + 2) - t) = (-1 : ℝ) ^ (r * ((n : ℤ) + 2) + t) := by
      have hev : (-1 : ℝ) ^ (2 * (s - t)) = 1 := neg_one_zpow_two_mul (s - t)
      calc
        (-1 : ℝ) ^ (2 * s + r * (n + 2) - t)
          = (-1 : ℝ) ^ ((r * ((n : ℤ) + 2) + t) + 2 * (s - t)) := by congr 1; ring
        _ = (-1 : ℝ) ^ (r * ((n : ℤ) + 2) + t) * (-1 : ℝ) ^ (2 * (s - t)) :=
              neg_one_zpow_add _ _
        _ = (-1 : ℝ) ^ (r * ((n : ℤ) + 2) + t) := by rw [hev, mul_one]
    rw [hsign]
  have hT2 : a ^ t / a ^ (2 * s) = (-1 : ℝ) ^ t * b ^ (2 * s - t) := by
    rw [← zpow_sub₀ ha, show t - 2 * s = -(2 * s - t) by ring, goldenPair_zpow_neg_eq hab]
    have hsign : (-1 : ℝ) ^ (2 * s - t) = (-1 : ℝ) ^ t := by
      have hev : (-1 : ℝ) ^ (2 * (s - t)) = 1 := neg_one_zpow_two_mul (s - t)
      calc
        (-1 : ℝ) ^ (2 * s - t) = (-1 : ℝ) ^ (t + 2 * (s - t)) := by congr 1; ring
        _ = (-1 : ℝ) ^ t * (-1 : ℝ) ^ (2 * (s - t)) := neg_one_zpow_add _ _
        _ = (-1 : ℝ) ^ t := by rw [hev, mul_one]
    rw [hsign]
  have hT3 : a ^ t / x = -((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) *
      (-1 : ℝ) ^ (s + t) * b ^ (s - t) := by
    have hsub : a ^ t / a ^ s = (-1 : ℝ) ^ (s + t) * b ^ (s - t) := by
      rw [← zpow_sub₀ ha, show t - s = -(s - t) by ring, goldenPair_zpow_neg_eq hab]
      have hsign : (-1 : ℝ) ^ (s - t) = (-1 : ℝ) ^ (s + t) := by
        have hev : (-1 : ℝ) ^ (2 * (-t)) = 1 := neg_one_zpow_two_mul (-t)
        calc
          (-1 : ℝ) ^ (s - t) = (-1 : ℝ) ^ ((s + t) + 2 * (-t)) := by congr 1; ring
          _ = (-1 : ℝ) ^ (s + t) * (-1 : ℝ) ^ (2 * (-t)) := neg_one_zpow_add _ _
          _ = (-1 : ℝ) ^ (s + t) := by rw [hev, mul_one]
      rw [hsign]
    dsimp [x]
    rw [show a ^ t / (-(Int.fib r : ℝ) / (Int.fib (r + s) : ℝ) * a ^ s) =
        -((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) * (a ^ t / a ^ s) by
      field_simp [hFr, hFrs, zpow_ne_zero s ha]]
    rw [hsub]
    ring
  have hsign1 : (-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) + 2) + t) =
      (-1 : ℝ) ^ t := by
    rw [neg_one_zpow_add, ← mul_assoc, neg_one_zpow_mul_self, one_mul]
  have hpow2 : ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ (n + 2) /
      ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ 2 =
      ((Int.fib s : ℝ) / (Int.fib r : ℝ)) ^ 2 *
        ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ n := by
    rw [pow_add]
    field_simp [hFr, hFrs]
  calc
    a ^ t *
        ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
            (((-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * a ^ (-r * ((n : ℤ) + 2)) *
                ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ (n + 2) - 1) /
              (((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ 2 * a ^ (2 * s))) -
          (1 / ((n : ℝ) + 1)) * (1 / x))
      = (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
            (((-1 : ℝ) ^ (r * ((n : ℤ) + 2)) *
                (((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ (n + 2) /
                  ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ 2) *
                (a ^ t * (a ^ (-r * ((n : ℤ) + 2)) / a ^ (2 * s)))) -
              (1 / ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ 2) * (a ^ t / a ^ (2 * s))) -
          (1 / ((n : ℝ) + 1)) * (a ^ t / x) := by ring
    _ = _ := by
          rw [hT1, hT2, hT3, hpow2]
          field_simp [hFr, hFrs]
          linear_combination
            (Int.fib s : ℝ) ^ 2 * (Int.fib s : ℝ) ^ n * (Int.fib (r + s) : ℝ)⁻¹ ^ n *
              b ^ (2 * s + r * ((n : ℤ) + 2) - t) * hsign1

/-- Three-parameter Fibonacci binomial sum relation for `r ≠ 0` and `r + s ≠ 0`. -/
theorem sum_relation_fib {r s : ℤ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (t : ℤ) (n : ℕ) :
    (Int.fib (r + s) : ℝ) ^ (-(n : ℤ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
            (Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k) *
            (Int.fib (s * k - r * ((n : ℤ) - k) + t) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k * (Int.fib (s * k + t) : ℝ) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k * (Int.fib (s * k + t) : ℝ) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          (((Int.fib s : ℝ) / (Int.fib r : ℝ)) ^ 2 *
              ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ n *
              (-1 : ℝ) ^ (t + 1) * (Int.fib (2 * s + r * (n + 2) - t) : ℝ) -
            ((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) ^ 2 *
              (-1 : ℝ) ^ (t + 1) * (Int.fib (2 * s - t) : ℝ)) +
        (1 / ((n : ℝ) + 1)) * ((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) *
          (-1 : ℝ) ^ (s + t + 1) * (Int.fib (s - t) : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := binet_fib_of_mul_sum_eq fun a b hab ↦
      goldenPair_sum_relation_lhs_eq_mid hab hrs t n
    simpa only [mul_assoc] using h
  · have h := binet_fib_sum_eq_three_swap fun a b hab ↦
      goldenPair_sum_relation_mid_eq_rhs hab hr hrs t n
    rw [h]
    have ht1 : (-1 : ℝ) ^ (t + 1) = -(-1 : ℝ) ^ t := by
      rw [neg_one_zpow_add, zpow_one]; ring
    have hst1 : (-1 : ℝ) ^ (s + t + 1) = -(-1 : ℝ) ^ (s + t) := by
      rw [neg_one_zpow_add, zpow_one]; ring
    rw [ht1, hst1]
    ring_nf

/-- Three-parameter Lucas binomial sum relation for `r ≠ 0` and `r + s ≠ 0`. -/
theorem sum_relation_lucas {r s : ℤ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (t : ℤ) (n : ℕ) :
    (Int.fib (r + s) : ℝ) ^ (-(n : ℤ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
            (Int.fib r : ℝ) ^ k * (Int.fib s : ℝ) ^ (n - k) *
            (Int.lucas (s * k - r * ((n : ℤ) - k) + t) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k * (Int.lucas (s * k + t) : ℝ) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          ((Int.fib r : ℝ) / (Int.fib (r + s) : ℝ)) ^ k * (Int.lucas (s * k + t) : ℝ) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          (((Int.fib s : ℝ) / (Int.fib r : ℝ)) ^ 2 *
              ((Int.fib s : ℝ) / (Int.fib (r + s) : ℝ)) ^ n *
              (-1 : ℝ) ^ t * (Int.lucas (2 * s + r * (n + 2) - t) : ℝ) -
            ((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) ^ 2 *
              (-1 : ℝ) ^ t * (Int.lucas (2 * s - t) : ℝ)) +
        (1 / ((n : ℝ) + 1)) * ((Int.fib (r + s) : ℝ) / (Int.fib r : ℝ)) *
          (-1 : ℝ) ^ (s + t) * (Int.lucas (s - t) : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := binet_lucas_of_mul_sum_eq fun a b hab ↦
      goldenPair_sum_relation_lhs_eq_mid hab hrs t n
    simpa only [mul_assoc] using h
  · have h := binet_lucas_sum_eq_three_swap fun a b hab ↦
      goldenPair_sum_relation_mid_eq_rhs hab hr hrs t n
    rw [h]
    ring_nf

/-- Specialization of the three-parameter Fibonacci sum relation at `r = 1`, `s = 1`, `t = 0`. -/
theorem sum_relation_particular_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (k + 1) *
          (Int.fib ((n : ℤ) - 2 * k) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (((-1 : ℝ) ^ k * (Int.fib k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (((-1 : ℝ) ^ k * (Int.fib k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (1 - (Int.fib ((n : ℤ) + 4) : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + 1 / ((n : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := sum_relation_fib (r := 1) (s := 1) (by decide) (by decide) 0 n
  have hf1 : (Int.fib 1 : ℝ) = 1 := by simp
  have hf2 : (Int.fib (1 + 1) : ℝ) = 1 := by simp
  simp only [hf1, hf2, one_zpow, one_pow, one_mul, mul_one] at h1 h2
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (k + 1) *
            (Int.fib ((n : ℤ) - 2 * k) : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ ((n : ℤ) - k) *
            (Int.fib ((k : ℤ) - ((n : ℤ) - k) + 0) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℤ) - ((n : ℤ) - k) + 0 = -((n : ℤ) - 2 * k) by ring, coe_intFib_neg]
    have hsign : (-1 : ℝ) ^ ((n : ℤ) - k) * (-1 : ℝ) ^ (((n : ℤ) - 2 * k) + 1) =
        (-1 : ℝ) ^ (k + 1) := by
      rw [← neg_one_zpow_add]
      have hev : (-1 : ℝ) ^ (2 * ((n : ℤ) - 2 * k)) = 1 :=
        neg_one_zpow_two_mul ((n : ℤ) - 2 * k)
      calc
        (-1 : ℝ) ^ (((n : ℤ) - k) + ((n : ℤ) - 2 * k + 1))
          = (-1 : ℝ) ^ (2 * ((n : ℤ) - 2 * k) + ((k + 1 : ℕ) : ℤ)) := by
              congr 1; push_cast; ring
        _ = (-1 : ℝ) ^ (2 * ((n : ℤ) - 2 * k)) * (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) :=
              neg_one_zpow_add _ _
        _ = (-1 : ℝ) ^ (k + 1) := by rw [hev, one_mul, zpow_natCast]
    calc
      (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (k + 1) *
          (Int.fib ((n : ℤ) - 2 * k) : ℝ)
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) *
            ((-1 : ℝ) ^ ((n : ℤ) - k) * (-1 : ℝ) ^ (((n : ℤ) - 2 * k) + 1)) *
            (Int.fib ((n : ℤ) - 2 * k) : ℝ) := by rw [hsign]
      _ = _ := by ring
  have hM :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
            ((1 : ℝ) / 1) ^ k * (Int.fib ((k : ℤ) + 0) : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (((-1 : ℝ) ^ k * (Int.fib k : ℝ)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [div_one, one_pow, mul_one, add_zero]
    ring
  have h1' := hL.trans (h1.trans hM)
  refine ⟨h1', ?_⟩
  rw [← hM, h2]
  simp only [div_one, one_pow, one_mul, mul_one, zero_add, sub_zero, add_zero]
  rw [show 2 + ((n : ℤ) + 2) = (n : ℤ) + 4 by ring]
  have hf2' : (Int.fib 2 : ℝ) = 1 := by simp
  have hf1' : (Int.fib 1 : ℝ) = 1 := by simp
  rw [hf2', hf1']
  field_simp [cast_add_one_ne_zero n, cast_add_two_ne_zero n]
  ring

/-- Specialization of the three-parameter Lucas sum relation at `r = 1`, `s = 1`, `t = 0`. -/
theorem sum_relation_particular_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k *
          (Int.lucas ((n : ℤ) - 2 * k) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (((-1 : ℝ) ^ k * (Int.lucas k : ℝ)) /
          (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (((-1 : ℝ) ^ k * (Int.lucas k : ℝ)) /
          (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      ((Int.lucas ((n : ℤ) + 4) : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / ((n : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := sum_relation_lucas (r := 1) (s := 1) (by decide) (by decide) 0 n
  have hf1 : (Int.fib 1 : ℝ) = 1 := by simp
  have hf2 : (Int.fib (1 + 1) : ℝ) = 1 := by simp
  simp only [hf1, hf2, one_zpow, one_pow, one_mul, mul_one] at h1 h2
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k *
            (Int.lucas ((n : ℤ) - 2 * k) : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ ((n : ℤ) - k) *
            (Int.lucas ((k : ℤ) - ((n : ℤ) - k) + 0) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℤ) - ((n : ℤ) - k) + 0 = -((n : ℤ) - 2 * k) by ring, coe_intLucas_neg]
    have hsign : (-1 : ℝ) ^ ((n : ℤ) - k) * (-1 : ℝ) ^ ((n : ℤ) - 2 * k) =
        (-1 : ℝ) ^ k := by
      rw [← neg_one_zpow_add]
      have hev : (-1 : ℝ) ^ (2 * ((n : ℤ) - 2 * k)) = 1 :=
        neg_one_zpow_two_mul ((n : ℤ) - 2 * k)
      calc
        (-1 : ℝ) ^ (((n : ℤ) - k) + ((n : ℤ) - 2 * k))
          = (-1 : ℝ) ^ (2 * ((n : ℤ) - 2 * k) + (k : ℤ)) := by congr 1; ring
        _ = (-1 : ℝ) ^ (2 * ((n : ℤ) - 2 * k)) * (-1 : ℝ) ^ (k : ℤ) := neg_one_zpow_add _ _
        _ = (-1 : ℝ) ^ k := by rw [hev, one_mul, zpow_natCast]
    calc
      (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k *
          (Int.lucas ((n : ℤ) - 2 * k) : ℝ)
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) *
            ((-1 : ℝ) ^ ((n : ℤ) - k) * (-1 : ℝ) ^ ((n : ℤ) - 2 * k)) *
            (Int.lucas ((n : ℤ) - 2 * k) : ℝ) := by rw [hsign]
      _ = _ := by ring
  have hM :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
            ((1 : ℝ) / 1) ^ k * (Int.lucas ((k : ℤ) + 0) : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (((-1 : ℝ) ^ k * (Int.lucas k : ℝ)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [div_one, one_pow, mul_one, add_zero]
    ring
  have h1' := hL.trans (h1.trans hM)
  refine ⟨h1', ?_⟩
  rw [← hM, h2]
  simp only [div_one, one_pow, one_mul, mul_one, sub_zero, add_zero, zpow_zero]
  rw [show 2 + ((n : ℤ) + 2) = (n : ℤ) + 4 by ring]
  have hl2 : (Int.lucas 2 : ℝ) = 3 := by simp
  have hl1 : (Int.lucas 1 : ℝ) = 1 := by simp
  rw [hl2, hl1]
  field_simp [cast_add_one_ne_zero n, cast_add_two_ne_zero n]
  ring

end SumRelationOne

/-! ### Even-step Lucas-weighted sum relations and specializations -/

section SumRelationEven

private lemma goldenPair_one_add_even_zpow {a b : ℝ} (hab : IsGoldenPair a b) {s : ℤ}
    (hs : Even s) : 1 + a ^ (2 * s) = a ^ s * (Int.lucas s : ℝ) := by
  have h := goldenPair_neg_one_add_zpow_two_mul hab s
  rwa [neg_one_zpow_of_even hs] at h

private lemma goldenPair_sum_relation_even_lhs_eq_mid {a b : ℝ} (hab : IsGoldenPair a b)
    {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k)) *
          a ^ (s * ((n : ℤ) + k) + t) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * a ^ (2 * s * k + t) := by
  have ha := (goldenPair_ne_zero hab).1
  have h1x := goldenPair_one_add_even_zpow hab hs
  have hrel := congrArg (a ^ t * ·) (dattoli_sum_relation (a ^ (2 * s)) n)
  rw [Finset.mul_sum, Finset.mul_sum] at hrel
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k)) *
            a ^ (s * ((n : ℤ) + k) + t) =
        ∑ k ∈ Finset.range (n + 1),
          a ^ t * ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
            (a ^ (2 * s)) ^ k * (1 + a ^ (2 * s)) ^ (n - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [h1x, mul_pow, ← zpow_natCast (a ^ (2 * s)) k, ← zpow_mul,
      ← zpow_natCast (a ^ s) (n - k), ← zpow_mul, Int.ofNat_sub hkn]
    have hapow : a ^ t * a ^ (2 * s * (k : ℤ)) * a ^ (s * ((n : ℤ) - k)) =
        a ^ (s * ((n : ℤ) + k) + t) := by
      rw [← zpow_add₀ ha, ← zpow_add₀ ha]
      congr 1
      ring
    calc
      ((n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k)) *
          a ^ (s * ((n : ℤ) + k) + t)
        = (n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) * (Int.lucas s : ℝ) ^ (n - k) *
            (a ^ t * a ^ (2 * s * (k : ℤ)) * a ^ (s * ((n : ℤ) - k))) := by rw [hapow]; ring
      _ = _ := by ring
  have hR :
      ∑ k ∈ Finset.range (n + 1),
          a ^ t * ((n.choose k : ℝ) * ((a ^ (2 * s)) ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * a ^ (2 * s * k + t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← zpow_natCast (a ^ (2 * s)) k, ← zpow_mul]
    rw [show a ^ t * ((n.choose k : ℝ) * (a ^ (2 * s * (k : ℤ)) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
        ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          (a ^ (2 * s * (k : ℤ)) * a ^ t) by ring]
    rw [← zpow_add₀ ha]
  rw [hL, hrel, hR]

private lemma goldenPair_sum_relation_even_mid_eq_rhs {a b : ℝ} (hab : IsGoldenPair a b)
    {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * a ^ (2 * s * k + t) =
      ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (Int.lucas s : ℝ) ^ (n + 2)) *
          a ^ (s * ((n : ℤ) - 2) + t) +
        (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (-1 : ℝ) ^ t) * b ^ (4 * s - t) +
        (-((-1 : ℝ) ^ t / ((n : ℝ) + 1))) * b ^ (2 * s - t) := by
  have ha := (goldenPair_ne_zero hab).1
  have hx : a ^ (2 * s) ≠ 0 := zpow_ne_zero (2 * s) ha
  have h1x := goldenPair_one_add_even_zpow hab hs
  have hcl := congrArg (a ^ t * ·) (dattoli_rhs_closed_form hx n)
  rw [Finset.mul_sum] at hcl
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * a ^ (2 * s * k + t) =
        ∑ k ∈ Finset.range (n + 1),
          a ^ t * ((n.choose k : ℝ) * ((a ^ (2 * s)) ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← zpow_natCast (a ^ (2 * s)) k, ← zpow_mul,
      show a ^ (2 * s * k + t) = a ^ t * a ^ (2 * s * (k : ℤ)) from by
        rw [← zpow_add₀ ha]; congr 1; ring]
    ring
  rw [hL, hcl, h1x, mul_pow, ← zpow_natCast (a ^ s) (n + 2), ← zpow_mul,
    ← zpow_natCast (a ^ (2 * s)) 2, ← zpow_mul]
  have hT1 : a ^ t * (a ^ (s * ((n + 2 : ℕ) : ℤ)) / a ^ (2 * s * (2 : ℤ))) =
      a ^ (s * ((n : ℤ) - 2) + t) := by
    rw [← zpow_sub₀ ha, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  have hT2 : a ^ t / a ^ (2 * s * (2 : ℤ)) = (-1 : ℝ) ^ t * b ^ (4 * s - t) := by
    rw [← zpow_sub₀ ha, show t - 2 * s * 2 = -(4 * s - t) by ring, goldenPair_zpow_neg_eq hab]
    have hsign : (-1 : ℝ) ^ (4 * s - t) = (-1 : ℝ) ^ t := by
      have hev2 : (-1 : ℝ) ^ (2 * (2 * s - t)) = 1 := neg_one_zpow_two_mul (2 * s - t)
      calc
        (-1 : ℝ) ^ (4 * s - t) = (-1 : ℝ) ^ (t + 2 * (2 * s - t)) := by congr 1; ring
        _ = (-1 : ℝ) ^ t * (-1 : ℝ) ^ (2 * (2 * s - t)) := neg_one_zpow_add _ _
        _ = (-1 : ℝ) ^ t := by rw [hev2, mul_one]
    rw [hsign]
  have hT3 : a ^ t / a ^ (2 * s) = (-1 : ℝ) ^ t * b ^ (2 * s - t) := by
    rw [← zpow_sub₀ ha, show t - 2 * s = -(2 * s - t) by ring, goldenPair_zpow_neg_eq hab]
    have hsign : (-1 : ℝ) ^ (2 * s - t) = (-1 : ℝ) ^ t := by
      have hev2 : (-1 : ℝ) ^ (2 * (s - t)) = 1 := neg_one_zpow_two_mul (s - t)
      calc
        (-1 : ℝ) ^ (2 * s - t) = (-1 : ℝ) ^ (t + 2 * (s - t)) := by congr 1; ring
        _ = (-1 : ℝ) ^ t * (-1 : ℝ) ^ (2 * (s - t)) := neg_one_zpow_add _ _
        _ = (-1 : ℝ) ^ t := by rw [hev2, mul_one]
    rw [hsign]
  calc
    a ^ t *
        ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
            ((a ^ (s * ((n + 2 : ℕ) : ℤ)) * (Int.lucas s : ℝ) ^ (n + 2) - 1) /
              a ^ (2 * s * (2 : ℤ))) -
          (1 / ((n : ℝ) + 1)) * (1 / a ^ (2 * s)))
      = (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
            ((Int.lucas s : ℝ) ^ (n + 2) *
                (a ^ t * (a ^ (s * ((n + 2 : ℕ) : ℤ)) / a ^ (2 * s * (2 : ℤ)))) -
              a ^ t / a ^ (2 * s * (2 : ℤ))) -
          (1 / ((n : ℝ) + 1)) * (a ^ t / a ^ (2 * s)) := by ring
    _ = _ := by
          rw [hT1, hT2, hT3]
          ring

/-- Even-step Lucas-weighted Fibonacci binomial sum relation. -/
theorem sum_relation_even_fib {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          (Int.fib (s * ((n : ℤ) + k) + t) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.fib (2 * s * k + t) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.fib (2 * s * k + t) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.lucas s : ℝ) ^ (n + 2) * (Int.fib (s * ((n : ℤ) - 2) + t) : ℝ) +
            (-1 : ℝ) ^ t * (Int.fib (4 * s - t) : ℝ)) +
        ((-1 : ℝ) ^ t / ((n : ℝ) + 1)) * (Int.fib (2 * s - t) : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := binet_fib_of_mul_sum_eq (P := 1) fun a b hab ↦
      (one_mul _).trans (goldenPair_sum_relation_even_lhs_eq_mid hab hs t n)
    rw [one_mul] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have h := binet_fib_sum_eq_one_two_swap fun a b hab ↦
      goldenPair_sum_relation_even_mid_eq_rhs hab hs t n
    have h' :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) *
              ((Int.fib (2 * s * k + t) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
              (Int.fib (2 * s * k + t) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h', h]
    ring

/-- Even-step Lucas-weighted Lucas binomial sum relation. -/
theorem sum_relation_even_lucas {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          (Int.lucas (s * ((n : ℤ) + k) + t) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          ((Int.lucas (2 * s * k + t) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          ((Int.lucas (2 * s * k + t) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.lucas s : ℝ) ^ (n + 2) * (Int.lucas (s * ((n : ℤ) - 2) + t) : ℝ) -
            (-1 : ℝ) ^ t * (Int.lucas (4 * s - t) : ℝ)) -
        ((-1 : ℝ) ^ t / ((n : ℝ) + 1)) * (Int.lucas (2 * s - t) : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := binet_lucas_of_mul_sum_eq (P := 1) fun a b hab ↦
      (one_mul _).trans (goldenPair_sum_relation_even_lhs_eq_mid hab hs t n)
    rw [one_mul] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have h := binet_lucas_sum_eq_one_two_swap fun a b hab ↦
      goldenPair_sum_relation_even_mid_eq_rhs hab hs t n
    have h' :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) *
              ((Int.lucas (2 * s * k + t) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
              (Int.lucas (2 * s * k + t) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h', h]
    ring

/-- Specialization of the even-step Fibonacci sum relation at `s = 2`, `t = 0`. -/
theorem sum_relation_even_particular_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (3 : ℝ) ^ (n - k) *
          (Int.fib (2 * ((n : ℤ) + k)) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.fib (4 * (k : ℤ)) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.fib (4 * (k : ℤ)) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((3 : ℝ) ^ (n + 2) * (Int.fib (2 * ((n : ℤ) - 2)) : ℝ) + 21) +
        3 / ((n : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := sum_relation_even_fib (s := 2) ⟨1, rfl⟩ 0 n
  have hl2 : (Int.lucas 2 : ℝ) = 3 := by simp
  have hf8 : (Int.fib (4 * 2 - 0) : ℝ) = 21 := by
    exact_mod_cast (by decide : Int.fib (4 * 2 - 0) = 21)
  have hf4 : (Int.fib (2 * 2 - 0) : ℝ) = 3 := by
    exact_mod_cast (by decide : Int.fib (2 * 2 - 0) = 3)
  rw [hl2] at h1 h2
  simp only [add_zero, zpow_zero, one_mul] at h1 h2
  rw [hf8, hf4] at h2
  have h1' :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((Int.fib (2 * 2 * k) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((Int.fib (4 * (k : ℤ)) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (2 : ℤ) * 2 * k = 4 * (k : ℤ) by ring]
  rw [h1'] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2]
  ring

/-- Specialization of the even-step Lucas sum relation at `s = 2`, `t = 0`. -/
theorem sum_relation_even_particular_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (3 : ℝ) ^ (n - k) *
          (Int.lucas (2 * ((n : ℤ) + k)) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.lucas (4 * (k : ℤ)) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((Int.lucas (4 * (k : ℤ)) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((3 : ℝ) ^ (n + 2) * (Int.lucas (2 * ((n : ℤ) - 2)) : ℝ) - 47) -
        7 / ((n : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := sum_relation_even_lucas (s := 2) ⟨1, rfl⟩ 0 n
  have hl2 : (Int.lucas 2 : ℝ) = 3 := by simp
  have hl3 : Int.lucas 3 = 4 := by simpa using Int.lucas_add_two 1
  have hl4 : Int.lucas 4 = 7 := by simpa [hl3] using Int.lucas_add_two 2
  have hl5 : Int.lucas 5 = 11 := by simpa [hl3, hl4] using Int.lucas_add_two 3
  have hl6 : Int.lucas 6 = 18 := by simpa [hl4, hl5] using Int.lucas_add_two 4
  have hl7 : Int.lucas 7 = 29 := by simpa [hl5, hl6] using Int.lucas_add_two 5
  have hl8 : Int.lucas 8 = 47 := by simpa [hl6, hl7] using Int.lucas_add_two 6
  have hl8r : (Int.lucas (4 * 2 - 0) : ℝ) = 47 := by exact_mod_cast hl8
  have hl4r : (Int.lucas (2 * 2 - 0) : ℝ) = 7 := by exact_mod_cast hl4
  rw [hl2] at h1 h2
  simp only [add_zero, zpow_zero, one_mul] at h1 h2
  rw [hl8r, hl4r] at h2
  have h1' :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((Int.lucas (2 * 2 * k) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((Int.lucas (4 * (k : ℤ)) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (2 : ℤ) * 2 * k = 4 * (k : ℤ) by ring]
  rw [h1'] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2]
  ring

end SumRelationEven

end Papers.arxiv_2403_07878
