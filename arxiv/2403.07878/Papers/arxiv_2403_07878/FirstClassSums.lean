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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First Class of Binomial Fibonacci and Lucas Sums

This module formalizes Section 2 of Robert Frontczak's *Three new classes of binomial Fibonacci
sums* (`arXiv:2403.07878v1`), establishing the first class of `(1 / (k + 1))`-weighted binomial
Fibonacci and Lucas sum identities under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All parametric identities are proved via the homogenized first Dattoli polynomial identity
`dattoli_identity_one_homog` (avoiding division by `F_{r + s}` or `F_r`, so no non-vanishing
side conditions are required) and `dattoli_identity_one` (for even shifts), together with the
Hoggatt--Bicknell and quadratic golden-ratio identities from
`Papers.arxiv_2403_07878.BinetAndDattoli`.

## Main declarations

* `Papers.arxiv_2403_07878.first_class_fib_sum`,
  `Papers.arxiv_2403_07878.first_class_lucas_sum`: general three-parameter first-class binomial
  Fibonacci and Lucas sums.
* `Papers.arxiv_2403_07878.first_class_fib_sum_one_one` through
  `Papers.arxiv_2403_07878.first_class_lucas_sum_two_neg_four`: the sixteen specialized
  Fibonacci and Lucas identities derived from the general first-class theorem.
* `Papers.arxiv_2403_07878.first_class_even_fib_sum`,
  `Papers.arxiv_2403_07878.first_class_even_lucas_sum`,
  `Papers.arxiv_2403_07878.first_class_even_fib_sum_two`,
  `Papers.arxiv_2403_07878.first_class_even_lucas_sum_two`: even-shift Lucas-weighted sums and
  the `s = 2` specialization.
* `Papers.arxiv_2403_07878.first_class_dual_fib_sum`,
  `Papers.arxiv_2403_07878.first_class_dual_lucas_sum`: dual three-parameter first-class
  binomial Fibonacci and Lucas sums.

## Source correspondence

From Section 2 of Robert Frontczak (`arXiv:2403.07878v1`):
* Theorem 1: `first_class_fib_sum`, `first_class_lucas_sum`.
* Corollary 2: `first_class_fib_sum_one_one`, `first_class_lucas_sum_one_one`.
* Corollary 3: `first_class_fib_sum_one_two`, `first_class_lucas_sum_one_two`.
* Corollary 4: `first_class_fib_sum_two_one`, `first_class_lucas_sum_two_one`.
* Corollary 5: `first_class_fib_sum_two_two`, `first_class_lucas_sum_two_two`.
* Corollary 6: `first_class_fib_sum_two_neg_one`, `first_class_lucas_sum_two_neg_one`.
* Corollary 7: `first_class_fib_sum_one_neg_three`, `first_class_lucas_sum_one_neg_three`.
* Corollary 8: `first_class_fib_sum_two_neg_three`, `first_class_lucas_sum_two_neg_three`.
* Corollary 9: `first_class_fib_sum_two_neg_four`, `first_class_lucas_sum_two_neg_four`.
* Theorem 10: `first_class_even_fib_sum`, `first_class_even_lucas_sum`.
* Remark after Theorem 10 (`s = 2`): `first_class_even_fib_sum_two`,
  `first_class_even_lucas_sum_two`.
* Theorem 11: `first_class_dual_fib_sum`, `first_class_dual_lucas_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2403_07878

/-! ### Internal golden-pair, parity, and Binet-recombination helpers -/

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := by positivity

private lemma neg_one_zpow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  obtain ⟨m, hm⟩ := h
  have ha : a = b + 2 * m := by omega
  rw [ha, neg_one_zpow_add, neg_one_zpow_two_mul, mul_one]

private lemma neg_one_zpow_eq_one_of_even {a : ℤ} (h : Even a) : (-1 : ℝ) ^ a = 1 :=
  neg_one_zpow_eq_of_even_sub (b := 0) (by simpa using h)

private lemma neg_one_zpow_add_one (a : ℤ) : (-1 : ℝ) ^ (a + 1) = -((-1 : ℝ) ^ a) := by
  rw [neg_one_zpow_add, zpow_one, mul_neg_one]

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_natCast]
  exact neg_one_zpow_mul_self k

private lemma neg_one_pow_mul_succ (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, neg_one_pow_mul_self, one_mul]

private lemma goldenPair_zpow_neg_eq {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio)) (m : ℤ) :
    a ^ (-m) = (-1 : ℝ) ^ m * b ^ m := by
  have h := goldenPair_zpow_symm hab m
  calc
    a ^ (-m) = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * a ^ (-m)) := by
      rw [← mul_assoc, neg_one_zpow_mul_self, one_mul]
    _ = (-1 : ℝ) ^ m * b ^ m := by rw [← h]

private lemma coe_intFib_neg (t : ℤ) :
    (Int.fib (-t) : ℝ) = (-1 : ℝ) ^ (t + 1) * (Int.fib t : ℝ) := by
  have h := congrArg (Rat.cast (K := ℝ)) (Int.coe_fib_neg t)
  simpa using h

private lemma coe_intLucas_neg (t : ℤ) :
    (Int.lucas (-t) : ℝ) = (-1 : ℝ) ^ t * (Int.lucas t : ℝ) := by
  rw [coe_intLucas_eq, coe_intLucas_eq, goldenRatio_zpow_neg, goldenConj_zpow_neg]
  ring

private lemma fib_of_conj_pair {n : ℕ} {w : ℕ → ℝ} {idx : ℕ → ℤ}
    {c₁ c₂ : ℝ} {i₁ i₂ : ℤ}
    (hφψ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenConj ^ idx k =
      c₁ * Real.goldenConj ^ i₁ + c₂ * Real.goldenRatio ^ i₂)
    (hψφ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenRatio ^ idx k =
      c₁ * Real.goldenRatio ^ i₁ + c₂ * Real.goldenConj ^ i₂) :
    ∑ k ∈ Finset.range (n + 1), w k * (Int.fib (idx k) : ℝ) =
      c₁ * (Int.fib i₁ : ℝ) - c₂ * (Int.fib i₂ : ℝ) := by
  rw [← sum_binet_fib, hψφ, hφψ, Real.coe_intFib_eq i₁, Real.coe_intFib_eq i₂]
  field_simp [sqrt5_ne_zero]
  ring

private lemma lucas_of_conj_pair {n : ℕ} {w : ℕ → ℝ} {idx : ℕ → ℤ}
    {c₁ c₂ : ℝ} {i₁ i₂ : ℤ}
    (hφψ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenConj ^ idx k =
      c₁ * Real.goldenConj ^ i₁ + c₂ * Real.goldenRatio ^ i₂)
    (hψφ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenRatio ^ idx k =
      c₁ * Real.goldenRatio ^ i₁ + c₂ * Real.goldenConj ^ i₂) :
    ∑ k ∈ Finset.range (n + 1), w k * (Int.lucas (idx k) : ℝ) =
      c₁ * (Int.lucas i₁ : ℝ) + c₂ * (Int.lucas i₂ : ℝ) := by
  rw [← sum_binet_lucas, hψφ, hφψ, coe_intLucas_eq i₁, coe_intLucas_eq i₂]
  ring

private lemma fib_of_same_pair {n : ℕ} {w : ℕ → ℝ} {idx : ℕ → ℤ}
    {c₁ c₂ : ℝ} {i₁ i₂ : ℤ}
    (hφ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenRatio ^ idx k =
      c₁ * Real.goldenRatio ^ i₁ + c₂ * Real.goldenRatio ^ i₂)
    (hψ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenConj ^ idx k =
      c₁ * Real.goldenConj ^ i₁ + c₂ * Real.goldenConj ^ i₂) :
    ∑ k ∈ Finset.range (n + 1), w k * (Int.fib (idx k) : ℝ) =
      c₁ * (Int.fib i₁ : ℝ) + c₂ * (Int.fib i₂ : ℝ) := by
  rw [← sum_binet_fib, hφ, hψ, Real.coe_intFib_eq i₁, Real.coe_intFib_eq i₂]
  field_simp [sqrt5_ne_zero]
  ring

private lemma lucas_of_same_pair {n : ℕ} {w : ℕ → ℝ} {idx : ℕ → ℤ}
    {c₁ c₂ : ℝ} {i₁ i₂ : ℤ}
    (hφ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenRatio ^ idx k =
      c₁ * Real.goldenRatio ^ i₁ + c₂ * Real.goldenRatio ^ i₂)
    (hψ : ∑ k ∈ Finset.range (n + 1), w k * Real.goldenConj ^ idx k =
      c₁ * Real.goldenConj ^ i₁ + c₂ * Real.goldenConj ^ i₂) :
    ∑ k ∈ Finset.range (n + 1), w k * (Int.lucas (idx k) : ℝ) =
      c₁ * (Int.lucas i₁ : ℝ) + c₂ * (Int.lucas i₂ : ℝ) := by
  rw [← sum_binet_lucas, hφ, hψ, coe_intLucas_eq i₁, coe_intLucas_eq i₂]
  ring

/-! ### General first-class parametric sums -/

private lemma first_class_root {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio))
    (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t) *
          (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k)) *
          b ^ (r * n - s * (k + 1) - r * k - t) =
      (1 / ((n : ℝ) + 1)) * (-1 : ℝ) ^ t * (Int.fib s : ℝ) ^ (n + 1) * b ^ (r * (n + 1) - t) +
        (-(1 / ((n : ℝ) + 1)) * (Int.fib (r + s) : ℝ) ^ (n + 1)) * a ^ t := by
  have ha0 : a ≠ 0 := (goldenPair_ne_zero hab).1
  have hdat := dattoli_identity_one_homog (-(Int.fib r : ℝ) * a ^ s) (Int.fib (r + s) : ℝ) n
  have hsum_eq : (Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s = b ^ r * (Int.fib s : ℝ) := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact goldenPair_intFib_shift hab r s
  rw [hsum_eq] at hdat
  have hmul := congrArg (fun x ↦ a ^ t * x) hdat
  rw [Finset.mul_sum] at hmul
  have hL : ∑ k ∈ Finset.range (n + 1),
      a ^ t * ((n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        (-(Int.fib r : ℝ) * a ^ s) ^ (k + 1) * (b ^ r * (Int.fib s : ℝ)) ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t) *
          (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k)) *
          b ^ (r * n - s * (k + 1) - r * k - t) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
    set m : ℤ := r * n - s * (k + 1) - r * k - t
    have hpow_neg : (-1 : ℝ) ^ k * (-(Int.fib r : ℝ) * a ^ s) ^ (k + 1) =
        -((Int.fib r : ℝ) ^ (k + 1) * a ^ (s * ((k : ℤ) + 1))) := by
      rw [neg_mul, neg_eq_neg_one_mul ((Int.fib r : ℝ) * a ^ s), mul_pow, mul_pow,
        ← zpow_natCast (a ^ s) (k + 1), ← zpow_mul, ← mul_assoc, neg_one_pow_mul_succ]
      push_cast
      ring
    have hb_pow : (b ^ r) ^ (n - k) =
        (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * a ^ (-(r * ((n : ℤ) - k))) := by
      rw [← zpow_natCast (b ^ r) (n - k), ← zpow_mul, Nat.cast_sub hk_le, goldenPair_zpow_symm hab]
    have ha_comb : a ^ t * a ^ (s * ((k : ℤ) + 1)) * a ^ (-(r * ((n : ℤ) - k))) = a ^ (-m) := by
      rw [← zpow_add₀ ha0, ← zpow_add₀ ha0]
      congr 1
      dsimp [m]
      ring
    have hsgn : (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * -(-1 : ℝ) ^ m =
        (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t) := by
      rw [← neg_one_zpow_add_one, ← neg_one_zpow_add]
      refine neg_one_zpow_eq_of_even_sub ⟨r * ((n : ℤ) - k) - s * ((k : ℤ) + 1) - t, ?_⟩
      dsimp [m]
      ring
    rw [mul_pow (b ^ r) (Int.fib s : ℝ) (n - k)]
    calc
      a ^ t * ((n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          (-(Int.fib r : ℝ) * a ^ s) ^ (k + 1) * ((b ^ r) ^ (n - k) * (Int.fib s : ℝ) ^ (n - k)))
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
            ((-1 : ℝ) ^ k * (-(Int.fib r : ℝ) * a ^ s) ^ (k + 1)) *
            (b ^ r) ^ (n - k) * (Int.fib s : ℝ) ^ (n - k) * a ^ t := by ring
      _ = -((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (Int.fib r : ℝ) ^ (k + 1) *
            (Int.fib s : ℝ) ^ (n - k) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
            (a ^ t * a ^ (s * ((k : ℤ) + 1)) * a ^ (-(r * ((n : ℤ) - k))))) := by
            rw [hpow_neg, hb_pow]
            ring
      _ = (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (Int.fib r : ℝ) ^ (k + 1) *
            (Int.fib s : ℝ) ^ (n - k) * ((-1 : ℝ) ^ (r * ((n : ℤ) - k)) * -(-1 : ℝ) ^ m) *
            b ^ m := by
            rw [ha_comb, goldenPair_zpow_neg_eq hab m]
            ring
      _ = _ := by rw [hsgn]; ring
  have hR : a ^ t * (((b ^ r * (Int.fib s : ℝ)) ^ (n + 1) - (Int.fib (r + s) : ℝ) ^ (n + 1)) /
      ((n : ℝ) + 1)) =
      (1 / ((n : ℝ) + 1)) * (-1 : ℝ) ^ t * (Int.fib s : ℝ) ^ (n + 1) * b ^ (r * (n + 1) - t) +
        (-(1 / ((n : ℝ) + 1)) * (Int.fib (r + s) : ℝ) ^ (n + 1)) * a ^ t := by
    have hbr : (b ^ r) ^ (n + 1) =
        (-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * a ^ (-(r * ((n : ℤ) + 1))) := by
      rw [← zpow_natCast (b ^ r) (n + 1), ← zpow_mul, goldenPair_zpow_symm hab]
      push_cast
      rfl
    have ha_rhs : a ^ t * a ^ (-(r * ((n : ℤ) + 1))) = a ^ (-(r * ((n : ℤ) + 1) - t)) := by
      rw [← zpow_add₀ ha0]
      congr 1
      ring
    have hsgn_rhs : (-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (-1 : ℝ) ^ (r * ((n : ℤ) + 1) - t) =
        (-1 : ℝ) ^ t := by
      rw [← neg_one_zpow_add]
      exact neg_one_zpow_eq_of_even_sub ⟨r * ((n : ℤ) + 1) - t, by ring⟩
    rw [mul_pow (b ^ r) (Int.fib s : ℝ) (n + 1), hbr]
    calc
      a ^ t * (((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * a ^ (-(r * ((n : ℤ) + 1))) *
            (Int.fib s : ℝ) ^ (n + 1) - (Int.fib (r + s) : ℝ) ^ (n + 1)) / ((n : ℝ) + 1))
        = (1 / ((n : ℝ) + 1)) * ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) *
            (a ^ t * a ^ (-(r * ((n : ℤ) + 1))))) +
            (-(1 / ((n : ℝ) + 1)) * (Int.fib (r + s) : ℝ) ^ (n + 1)) * a ^ t := by ring
      _ = (1 / ((n : ℝ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) *
            ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (-1 : ℝ) ^ (r * ((n : ℤ) + 1) - t)) *
            b ^ (r * ((n : ℤ) + 1) - t) +
            (-(1 / ((n : ℝ) + 1)) * (Int.fib (r + s) : ℝ) ^ (n + 1)) * a ^ t := by
            rw [ha_rhs, goldenPair_zpow_neg_eq hab]
            ring
      _ = _ := by rw [hsgn_rhs]; ring
  rw [hL, hR] at hmul
  exact hmul

/-- General first-class binomial Fibonacci sum identity for all integers `r s t : ℤ` and
`n : ℕ`. -/
theorem first_class_fib_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + t) *
          (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.fib (r * n - s * (k + 1) - r * k - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ (t + 1) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r * (n + 1) - t) : ℝ) -
          (Int.fib t : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 1)) := by
  have h := congrArg Neg.neg <| fib_of_conj_pair
    (first_class_root (Or.inl ⟨rfl, rfl⟩) r s t n)
    (first_class_root (Or.inr ⟨rfl, rfl⟩) r s t n)
  rw [← Finset.sum_neg_distrib] at h
  have hL : ∑ k ∈ Finset.range (n + 1),
      -((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t) *
          (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.fib (r * n - s * (k + 1) - r * k - t) : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + t) *
          (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.fib (r * n - s * (k + 1) - r * k - t) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsgn : -((-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t)) =
        (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + t) := by
      rw [show s * ((k : ℤ) + 1) + 1 + t = (s * ((k : ℤ) + 1) + t) + 1 by ring,
        neg_one_zpow_add_one, neg_neg]
    calc
      -((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t) *
          (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.fib (r * n - s * (k + 1) - r * k - t) : ℝ))
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * -((-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t)) *
            (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
            (Int.fib (r * n - s * (k + 1) - r * k - t) : ℝ) := by ring
      _ = _ := by rw [hsgn]
  rw [hL] at h
  rw [h, neg_one_zpow_add_one]
  ring

/-- General first-class binomial Lucas sum identity for all integers `r s t : ℤ` and `n : ℕ`. -/
theorem first_class_lucas_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + t) *
          (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.lucas (r * n - s * (k + 1) - r * k - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ t * (Int.fib s : ℝ) ^ (n + 1) * (Int.lucas (r * (n + 1) - t) : ℝ) -
          (Int.lucas t : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 1)) := by
  have h := lucas_of_conj_pair
    (first_class_root (Or.inl ⟨rfl, rfl⟩) r s t n)
    (first_class_root (Or.inr ⟨rfl, rfl⟩) r s t n)
  rw [h]
  ring

/-! ### Specialized first-class Fibonacci and Lucas identities -/

private lemma fib_three_eq : Int.fib 3 = 2 := by decide
private lemma fib_four_eq : Int.fib 4 = 3 := by decide
private lemma fib_neg_three_eq : Int.fib (-3) = 2 := by decide
private lemma fib_neg_four_eq : Int.fib (-4) = -3 := by decide

private lemma first_class_fib_spec_neg_t (r s t : ℤ) (n : ℕ)
    (hr : Int.fib r = 1) {fs frs : ℝ} (hfs : (Int.fib s : ℝ) = fs)
    (hfrs : (Int.fib (r + s) : ℝ) = frs)
    {sgn : ℕ → ℝ} {w : ℕ → ℝ} {idx : ℕ → ℤ} {rhs_idx : ℤ} {rhs_sgn : ℝ}
    (hsgn : ∀ k ≤ n, rhs_sgn * ((-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1) * fs ^ (n - k)) =
      sgn k * w k)
    (hidx : ∀ k : ℕ, r * (n : ℤ) - s * ((k : ℤ) + 1) - r * (k : ℤ) + t = idx k)
    (hridx : r * ((n : ℤ) + 1) + t = rhs_idx)
    {a b : ℝ} (ha : rhs_sgn * fs ^ (n + 1) = a) (hb : rhs_sgn * frs ^ (n + 1) = b) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * sgn k * w k * (Int.fib (idx k) : ℝ) =
      (1 / ((n : ℝ) + 1)) * (a * (Int.fib rhs_idx : ℝ) - (Int.fib t : ℝ) * b) := by
  have h := congrArg (fun x ↦ (rhs_sgn * (-1 : ℝ) ^ (t + 1)) * x)
    (first_class_fib_sum r s (-t) n)
  rw [Finset.mul_sum] at h
  have hL : ∑ k ∈ Finset.range (n + 1),
      (rhs_sgn * (-1 : ℝ) ^ (t + 1)) * ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
        (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + -t) *
        (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
        (Int.fib (r * n - s * (k + 1) - r * k - -t) : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * sgn k * w k * (Int.fib (idx k) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hpow : (-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + -t) =
        (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1) := by
      rw [← neg_one_zpow_add]
      exact neg_one_zpow_eq_of_even_sub ⟨0, by ring⟩
    have hidx' : r * (n : ℤ) - s * ((k : ℤ) + 1) - r * (k : ℤ) - -t = idx k := by
      rw [← hidx k]
      ring
    rw [hr, Int.cast_one, one_pow, mul_one, hfs, hidx']
    calc
      (rhs_sgn * (-1 : ℝ) ^ (t + 1)) * ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
          (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + -t) * fs ^ (n - k) * (Int.fib (idx k) : ℝ))
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
            (rhs_sgn * (((-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + -t)) *
              fs ^ (n - k))) * (Int.fib (idx k) : ℝ) := by ring
      _ = _ := by rw [hpow, hsgn k hk_le]; ring
  have h1 : (-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ (-t + 1) = 1 := by
    rw [← neg_one_zpow_add]
    exact neg_one_zpow_eq_one_of_even ⟨1, by ring⟩
  have hridx' : r * ((n : ℤ) + 1) - -t = rhs_idx := by
    rw [← hridx]
    ring
  rw [hL, hfs, hfrs, hridx', coe_intFib_neg] at h
  rw [h]
  calc
    (rhs_sgn * (-1 : ℝ) ^ (t + 1)) * ((1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ (-t + 1) * fs ^ (n + 1) * (Int.fib rhs_idx : ℝ) -
          (-1 : ℝ) ^ (t + 1) * (Int.fib t : ℝ) * frs ^ (n + 1)))
      = (1 / ((n : ℝ) + 1)) * (((-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ (-t + 1)) *
          (rhs_sgn * fs ^ (n + 1)) * (Int.fib rhs_idx : ℝ) -
          (Int.fib t : ℝ) * (((-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ (t + 1)) *
            (rhs_sgn * frs ^ (n + 1)))) := by ring
    _ = _ := by rw [h1, neg_one_zpow_mul_self, ha, hb]; ring

private lemma first_class_lucas_spec_neg_t (r s t : ℤ) (n : ℕ)
    (hr : Int.fib r = 1) {fs frs : ℝ} (hfs : (Int.fib s : ℝ) = fs)
    (hfrs : (Int.fib (r + s) : ℝ) = frs)
    {sgn : ℕ → ℝ} {w : ℕ → ℝ} {idx : ℕ → ℤ} {rhs_idx : ℤ} {rhs_sgn : ℝ}
    (hsgn : ∀ k ≤ n, rhs_sgn * ((-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1) * fs ^ (n - k)) =
      sgn k * w k)
    (hidx : ∀ k : ℕ, r * (n : ℤ) - s * ((k : ℤ) + 1) - r * (k : ℤ) + t = idx k)
    (hridx : r * ((n : ℤ) + 1) + t = rhs_idx)
    {a b : ℝ} (ha : rhs_sgn * fs ^ (n + 1) = a) (hb : rhs_sgn * frs ^ (n + 1) = b) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * sgn k * w k * (Int.lucas (idx k) : ℝ) =
      (1 / ((n : ℝ) + 1)) * (a * (Int.lucas rhs_idx : ℝ) - (Int.lucas t : ℝ) * b) := by
  have h := congrArg (fun x ↦ (rhs_sgn * (-1 : ℝ) ^ t) * x)
    (first_class_lucas_sum r s (-t) n)
  rw [Finset.mul_sum] at h
  have hL : ∑ k ∈ Finset.range (n + 1),
      (rhs_sgn * (-1 : ℝ) ^ t) * ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
        (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + -t) *
        (Int.fib r : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
        (Int.lucas (r * n - s * (k + 1) - r * k - -t) : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * sgn k * w k * (Int.lucas (idx k) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hpow : (-1 : ℝ) ^ t * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + -t) =
        (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1) := by
      rw [← neg_one_zpow_add]
      exact neg_one_zpow_eq_of_even_sub ⟨0, by ring⟩
    have hidx' : r * (n : ℤ) - s * ((k : ℤ) + 1) - r * (k : ℤ) - -t = idx k := by
      rw [← hidx k]
      ring
    rw [hr, Int.cast_one, one_pow, mul_one, hfs, hidx']
    calc
      (rhs_sgn * (-1 : ℝ) ^ t) * ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
          (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + -t) * fs ^ (n - k) * (Int.lucas (idx k) : ℝ))
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
            (rhs_sgn * (((-1 : ℝ) ^ t * (-1 : ℝ) ^ (s * ((k : ℤ) + 1) + 1 + -t)) *
              fs ^ (n - k))) * (Int.lucas (idx k) : ℝ) := by ring
      _ = _ := by rw [hpow, hsgn k hk_le]; ring
  have h1 : (-1 : ℝ) ^ t * (-1 : ℝ) ^ (-t) = 1 := by
    rw [← neg_one_zpow_add, add_neg_cancel, zpow_zero]
  have hridx' : r * ((n : ℤ) + 1) - -t = rhs_idx := by
    rw [← hridx]
    ring
  rw [hL, hfs, hfrs, hridx', coe_intLucas_neg] at h
  rw [h]
  calc
    (rhs_sgn * (-1 : ℝ) ^ t) * ((1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ (-t) * fs ^ (n + 1) * (Int.lucas rhs_idx : ℝ) -
          (-1 : ℝ) ^ t * (Int.lucas t : ℝ) * frs ^ (n + 1)))
      = (1 / ((n : ℝ) + 1)) * (((-1 : ℝ) ^ t * (-1 : ℝ) ^ (-t)) *
          (rhs_sgn * fs ^ (n + 1)) * (Int.lucas rhs_idx : ℝ) -
          (Int.lucas t : ℝ) * (((-1 : ℝ) ^ t * (-1 : ℝ) ^ t) *
            (rhs_sgn * frs ^ (n + 1)))) := by ring
    _ = _ := by rw [h1, neg_one_zpow_mul_self, ha, hb]; ring

private lemma neg_one_zpow_one_succ (k : ℕ) :
    (-1 : ℝ) ^ ((1 : ℤ) * ((k : ℤ) + 1) + 1) = (-1 : ℝ) ^ k := by
  rw [← zpow_natCast (-1 : ℝ) k]
  exact neg_one_zpow_eq_of_even_sub ⟨1, by ring⟩

private lemma neg_one_zpow_neg_one_succ (k : ℕ) :
    (-1 : ℝ) ^ ((-1 : ℤ) * ((k : ℤ) + 1) + 1) = (-1 : ℝ) ^ k := by
  rw [← zpow_natCast (-1 : ℝ) k]
  exact neg_one_zpow_eq_of_even_sub ⟨-k, by ring⟩

private lemma neg_one_zpow_neg_three_succ (k : ℕ) :
    (-1 : ℝ) ^ ((-3 : ℤ) * ((k : ℤ) + 1) + 1) = (-1 : ℝ) ^ k := by
  rw [← zpow_natCast (-1 : ℝ) k]
  exact neg_one_zpow_eq_of_even_sub ⟨-2 * k - 1, by ring⟩

private lemma neg_one_zpow_two_succ (a : ℤ) (k : ℕ) :
    (-1 : ℝ) ^ ((2 : ℤ) * ((k : ℤ) + 1) + a) = (-1 : ℝ) ^ a :=
  neg_one_zpow_eq_of_even_sub ⟨(k : ℤ) + 1, by ring⟩

private lemma cor6_sgn (n k : ℕ) :
    (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ ((-3 : ℤ) * ((k : ℤ) + 1) + 1) = (-1 : ℝ) ^ (n + k + 1) := by
  rw [neg_one_zpow_neg_three_succ, ← pow_add, show n + 1 + k = n + k + 1 by omega]

private lemma cor8_sgn {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ ((-4 : ℤ) * ((k : ℤ) + 1) + 1) * (-3 : ℝ) ^ (n - k)) =
      (-1 : ℝ) ^ k * (3 : ℝ) ^ (n - k) := by
  have h4 : (-1 : ℝ) ^ ((-4 : ℤ) * ((k : ℤ) + 1) + 1) = -1 := by
    rw [neg_one_zpow_add_one, neg_one_zpow_eq_one_of_even ⟨(-2 : ℤ) * ((k : ℤ) + 1), by ring⟩]
  have h3 : (-3 : ℝ) ^ (n - k) = (-1 : ℝ) ^ (n - k) * (3 : ℝ) ^ (n - k) := by
    rw [neg_eq_neg_one_mul (3 : ℝ), mul_pow]
  have h1 : (-1 : ℝ) ^ (n + 1) * -((-1 : ℝ) ^ (n - k)) = (-1 : ℝ) ^ k := by
    rw [← zpow_natCast (-1 : ℝ) (n + 1), ← zpow_natCast (-1 : ℝ) (n - k),
      ← zpow_natCast (-1 : ℝ) k, ← neg_one_zpow_add_one, ← neg_one_zpow_add]
    refine neg_one_zpow_eq_of_even_sub ⟨(n - k : ℕ) + 1, ?_⟩
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [h4, h3]
  calc
    (-1 : ℝ) ^ (n + 1) * (-1 * ((-1 : ℝ) ^ (n - k) * (3 : ℝ) ^ (n - k)))
      = ((-1 : ℝ) ^ (n + 1) * -((-1 : ℝ) ^ (n - k))) * (3 : ℝ) ^ (n - k) := by ring
    _ = _ := by rw [h1]

/-- Alternating `(-1)^k`-weighted binomial Fibonacci sum specializing the first-class identity at
`(r, s) = (1, 1)` with shifted index `n - 2k - 1 + t`. -/
theorem first_class_fib_sum_one_one (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.fib ((n : ℤ) - 2 * k - 1 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) * ((Int.fib ((n : ℤ) + 1 + t) : ℝ) - (Int.fib t : ℝ)) := by
  have h := first_class_fib_spec_neg_t 1 1 t n Int.fib_one
    (fs := 1) (frs := 1) (by simp) (by simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun _ ↦ 1)
    (idx := fun k ↦ (n : ℤ) - 2 * k - 1 + t)
    (rhs_idx := (n : ℤ) + 1 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, one_pow, neg_one_zpow_one_succ, mul_one])
    (fun k ↦ by ring) (by ring)
    (a := 1) (b := 1) (by simp) (by simp)
  simpa only [mul_one, one_mul] using h

/-- Alternating `(-1)^k`-weighted binomial Lucas sum specializing the first-class identity at
`(r, s) = (1, 1)` with shifted index `n - 2k - 1 + t`. -/
theorem first_class_lucas_sum_one_one (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.lucas ((n : ℤ) - 2 * k - 1 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) * ((Int.lucas ((n : ℤ) + 1 + t) : ℝ) - (Int.lucas t : ℝ)) := by
  have h := first_class_lucas_spec_neg_t 1 1 t n Int.fib_one
    (fs := 1) (frs := 1) (by simp) (by simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun _ ↦ 1)
    (idx := fun k ↦ (n : ℤ) - 2 * k - 1 + t)
    (rhs_idx := (n : ℤ) + 1 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, one_pow, neg_one_zpow_one_succ, mul_one])
    (fun k ↦ by ring) (by ring)
    (a := 1) (b := 1) (by simp) (by simp)
  simpa only [mul_one, one_mul] using h

/-- Binomial Fibonacci sum specializing the first-class identity at `(r, s) = (1, 2)` with shifted
index `n - 3k - 2 - t`. -/
theorem first_class_fib_sum_one_two (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ t *
          (Int.fib ((n : ℤ) - 3 * k - 2 - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ (t + 1) * (Int.fib ((n : ℤ) + 1 - t) : ℝ) -
          (Int.fib t : ℝ) * (2 : ℝ) ^ (n + 1)) := by
  have h := first_class_fib_sum 1 2 t n
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fib_one, Int.fib_two, Int.cast_one, one_pow, one_pow, mul_one, mul_one,
      neg_one_zpow_two_succ]
    congr 1
    exact congrArg (fun m : ℤ ↦ (Int.fib m : ℝ)) (by ring)
  · rw [Int.fib_two, Int.cast_one, one_pow, mul_one, show (1 : ℤ) + 2 = 3 by rfl, fib_three_eq]
    congr 1
    congr 1
    congr 1
    exact congrArg (fun m : ℤ ↦ (Int.fib m : ℝ)) (by ring)

/-- Binomial Lucas sum specializing the first-class identity at `(r, s) = (1, 2)` with shifted
index `n - 3k - 2 - t`. -/
theorem first_class_lucas_sum_one_two (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (t + 1) *
          (Int.lucas ((n : ℤ) - 3 * k - 2 - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ t * (Int.lucas ((n : ℤ) + 1 - t) : ℝ) -
          (Int.lucas t : ℝ) * (2 : ℝ) ^ (n + 1)) := by
  have h := first_class_lucas_sum 1 2 t n
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fib_one, Int.fib_two, Int.cast_one, one_pow, one_pow, mul_one, mul_one,
      show (2 : ℤ) * ((k : ℤ) + 1) + 1 + t = 2 * ((k : ℤ) + 1) + (t + 1) by ring,
      neg_one_zpow_two_succ]
    congr 1
    exact congrArg (fun m : ℤ ↦ (Int.lucas m : ℝ)) (by ring)
  · rw [Int.fib_two, Int.cast_one, one_pow, mul_one, show (1 : ℤ) + 2 = 3 by rfl, fib_three_eq]
    congr 1
    congr 1
    congr 1
    exact congrArg (fun m : ℤ ↦ (Int.lucas m : ℝ)) (by ring)

/-- Alternating `(-1)^k`-weighted binomial Fibonacci sum specializing the first-class identity at
`(r, s) = (2, 1)` with shifted index `2n - 3k - 1 + t`. -/
theorem first_class_fib_sum_two_one (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.fib (2 * (n : ℤ) - 3 * k - 1 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((Int.fib (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.fib t : ℝ) * (2 : ℝ) ^ (n + 1)) := by
  have h := first_class_fib_spec_neg_t 2 1 t n Int.fib_two
    (fs := 1) (frs := 2) (by simp)
    (by rw [show (2 : ℤ) + 1 = 3 by rfl, fib_three_eq]; norm_num)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun _ ↦ 1)
    (idx := fun k ↦ 2 * (n : ℤ) - 3 * k - 1 + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, one_pow, neg_one_zpow_one_succ, mul_one])
    (fun k ↦ by ring) (by ring)
    (a := 1) (b := (2 : ℝ) ^ (n + 1)) (by simp) (by simp)
  simpa only [mul_one, one_mul] using h

/-- Alternating `(-1)^k`-weighted binomial Lucas sum specializing the first-class identity at
`(r, s) = (2, 1)` with shifted index `2n - 3k - 1 + t`. -/
theorem first_class_lucas_sum_two_one (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.lucas (2 * (n : ℤ) - 3 * k - 1 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((Int.lucas (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.lucas t : ℝ) * (2 : ℝ) ^ (n + 1)) := by
  have h := first_class_lucas_spec_neg_t 2 1 t n Int.fib_two
    (fs := 1) (frs := 2) (by simp)
    (by rw [show (2 : ℤ) + 1 = 3 by rfl, fib_three_eq]; norm_num)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun _ ↦ 1)
    (idx := fun k ↦ 2 * (n : ℤ) - 3 * k - 1 + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, one_pow, neg_one_zpow_one_succ, mul_one])
    (fun k ↦ by ring) (by ring)
    (a := 1) (b := (2 : ℝ) ^ (n + 1)) (by simp) (by simp)
  simpa only [mul_one, one_mul] using h

/-- Binomial Fibonacci sum specializing the first-class identity at `(r, s) = (2, 2)` with shifted
index `2n - 4k - 2 - t`. -/
theorem first_class_fib_sum_two_two (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ t *
          (Int.fib (2 * (n : ℤ) - 4 * k - 2 - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ (t + 1) * (Int.fib (2 * (n : ℤ) + 2 - t) : ℝ) -
          (Int.fib t : ℝ) * (3 : ℝ) ^ (n + 1)) := by
  have h := first_class_fib_sum 2 2 t n
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fib_two, Int.cast_one, one_pow, one_pow, mul_one, mul_one,
      neg_one_zpow_two_succ]
    congr 1
    exact congrArg (fun m : ℤ ↦ (Int.fib m : ℝ)) (by ring)
  · rw [Int.fib_two, Int.cast_one, one_pow, mul_one, show (2 : ℤ) + 2 = 4 by rfl, fib_four_eq,
      Int.cast_ofNat]
    congr 3

/-- Binomial Lucas sum specializing the first-class identity at `(r, s) = (2, 2)` with shifted
index `2n - 4k - 2 - t`. -/
theorem first_class_lucas_sum_two_two (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (t + 1) *
          (Int.lucas (2 * (n : ℤ) - 4 * k - 2 - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ t * (Int.lucas (2 * (n : ℤ) + 2 - t) : ℝ) -
          (Int.lucas t : ℝ) * (3 : ℝ) ^ (n + 1)) := by
  have h := first_class_lucas_sum 2 2 t n
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fib_two, Int.cast_one, one_pow, one_pow, mul_one, mul_one,
      show (2 : ℤ) * ((k : ℤ) + 1) + 1 + t = 2 * ((k : ℤ) + 1) + (t + 1) by ring,
      neg_one_zpow_two_succ]
    congr 1
    exact congrArg (fun m : ℤ ↦ (Int.lucas m : ℝ)) (by ring)
  · rw [Int.fib_two, Int.cast_one, one_pow, mul_one, show (2 : ℤ) + 2 = 4 by rfl, fib_four_eq,
      Int.cast_ofNat]
    congr 3

/-- Alternating `(-1)^k`-weighted binomial Fibonacci sum specializing the first-class identity at
`(r, s) = (2, -1)` with shifted index `2n - k + 1 + t`. -/
theorem first_class_fib_sum_two_neg_one (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.fib (2 * (n : ℤ) - k + 1 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) * ((Int.fib (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.fib t : ℝ)) := by
  have h := first_class_fib_spec_neg_t 2 (-1) t n Int.fib_two
    (fs := 1) (frs := 1) (by simp) (by simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun _ ↦ 1)
    (idx := fun k ↦ 2 * (n : ℤ) - k + 1 + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, one_pow, neg_one_zpow_neg_one_succ, mul_one])
    (fun k ↦ by ring) (by ring)
    (a := 1) (b := 1) (by simp) (by simp)
  simpa only [mul_one, one_mul] using h

/-- Alternating `(-1)^k`-weighted binomial Lucas sum specializing the first-class identity at
`(r, s) = (2, -1)` with shifted index `2n - k + 1 + t`. -/
theorem first_class_lucas_sum_two_neg_one (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.lucas (2 * (n : ℤ) - k + 1 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) * ((Int.lucas (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.lucas t : ℝ)) := by
  have h := first_class_lucas_spec_neg_t 2 (-1) t n Int.fib_two
    (fs := 1) (frs := 1) (by simp) (by simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun _ ↦ 1)
    (idx := fun k ↦ 2 * (n : ℤ) - k + 1 + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, one_pow, neg_one_zpow_neg_one_succ, mul_one])
    (fun k ↦ by ring) (by ring)
    (a := 1) (b := 1) (by simp) (by simp)
  simpa only [mul_one, one_mul] using h

/-- Binomial Fibonacci sum with `2^{n - k}` weight specializing the first-class identity at
`(r, s) = (1, -3)` with shifted index `n + 2k + 3 + t`. -/
theorem first_class_fib_sum_one_neg_three (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (n + k + 1) *
          (2 : ℝ) ^ (n - k) * (Int.fib ((n : ℤ) + 2 * k + 3 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-2 : ℝ) ^ (n + 1) * (Int.fib ((n : ℤ) + 1 + t) : ℝ) - (Int.fib t : ℝ)) := by
  have h := first_class_fib_spec_neg_t 1 (-3) t n Int.fib_one
    (fs := 2) (frs := -1)
    (by rw [fib_neg_three_eq]; norm_num) (by rw [show (1 : ℤ) + (-3) = -2 by rfl]; simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ (n + k + 1)) (w := fun k ↦ (2 : ℝ) ^ (n - k))
    (idx := fun k ↦ (n : ℤ) + 2 * k + 3 + t)
    (rhs_idx := (n : ℤ) + 1 + t) (rhs_sgn := (-1 : ℝ) ^ (n + 1))
    (fun k _ ↦ by rw [← mul_assoc, cor6_sgn])
    (fun k ↦ by ring) (by ring)
    (a := (-2 : ℝ) ^ (n + 1)) (b := 1)
    (by rw [← mul_pow]; norm_num) (neg_one_pow_mul_self (n + 1))
  simpa only [mul_assoc, one_mul, mul_one] using h

/-- Binomial Lucas sum with `2^{n - k}` weight specializing the first-class identity at
`(r, s) = (1, -3)` with shifted index `n + 2k + 3 + t`. -/
theorem first_class_lucas_sum_one_neg_three (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (n + k + 1) *
          (2 : ℝ) ^ (n - k) * (Int.lucas ((n : ℤ) + 2 * k + 3 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((-2 : ℝ) ^ (n + 1) * (Int.lucas ((n : ℤ) + 1 + t) : ℝ) - (Int.lucas t : ℝ)) := by
  have h := first_class_lucas_spec_neg_t 1 (-3) t n Int.fib_one
    (fs := 2) (frs := -1)
    (by rw [fib_neg_three_eq]; norm_num) (by rw [show (1 : ℤ) + (-3) = -2 by rfl]; simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ (n + k + 1)) (w := fun k ↦ (2 : ℝ) ^ (n - k))
    (idx := fun k ↦ (n : ℤ) + 2 * k + 3 + t)
    (rhs_idx := (n : ℤ) + 1 + t) (rhs_sgn := (-1 : ℝ) ^ (n + 1))
    (fun k _ ↦ by rw [← mul_assoc, cor6_sgn])
    (fun k ↦ by ring) (by ring)
    (a := (-2 : ℝ) ^ (n + 1)) (b := 1)
    (by rw [← mul_pow]; norm_num) (neg_one_pow_mul_self (n + 1))
  simpa only [mul_assoc, one_mul, mul_one] using h

/-- Alternating `(-1)^k 2^{n - k}`-weighted binomial Fibonacci sum specializing the first-class
identity at `(r, s) = (2, -3)` with shifted index `2n + k + 3 + t`. -/
theorem first_class_fib_sum_two_neg_three (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (2 : ℝ) ^ (n - k) * (Int.fib (2 * (n : ℤ) + k + 3 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((2 : ℝ) ^ (n + 1) * (Int.fib (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.fib t : ℝ)) := by
  have h := first_class_fib_spec_neg_t 2 (-3) t n Int.fib_two
    (fs := 2) (frs := 1)
    (by rw [fib_neg_three_eq]; norm_num) (by rw [show (2 : ℤ) + (-3) = -1 by rfl]; simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun k ↦ (2 : ℝ) ^ (n - k))
    (idx := fun k ↦ 2 * (n : ℤ) + k + 3 + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, neg_one_zpow_neg_three_succ])
    (fun k ↦ by ring) (by ring)
    (a := (2 : ℝ) ^ (n + 1)) (b := 1)
    (one_mul _) (by simp)
  simpa only [mul_assoc, mul_one] using h

/-- Alternating `(-1)^k 2^{n - k}`-weighted binomial Lucas sum specializing the first-class
identity at `(r, s) = (2, -3)` with shifted index `2n + k + 3 + t`. -/
theorem first_class_lucas_sum_two_neg_three (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (2 : ℝ) ^ (n - k) * (Int.lucas (2 * (n : ℤ) + k + 3 + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((2 : ℝ) ^ (n + 1) * (Int.lucas (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.lucas t : ℝ)) := by
  have h := first_class_lucas_spec_neg_t 2 (-3) t n Int.fib_two
    (fs := 2) (frs := 1)
    (by rw [fib_neg_three_eq]; norm_num) (by rw [show (2 : ℤ) + (-3) = -1 by rfl]; simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun k ↦ (2 : ℝ) ^ (n - k))
    (idx := fun k ↦ 2 * (n : ℤ) + k + 3 + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := 1)
    (fun k _ ↦ by rw [one_mul, neg_one_zpow_neg_three_succ])
    (fun k ↦ by ring) (by ring)
    (a := (2 : ℝ) ^ (n + 1)) (b := 1)
    (one_mul _) (by simp)
  simpa only [mul_assoc, mul_one] using h

/-- Alternating `(-1)^k 3^{n - k}`-weighted binomial Fibonacci sum specializing the first-class
identity at `(r, s) = (2, -4)` with shifted index `2(n + k + 2) + t`. -/
theorem first_class_fib_sum_two_neg_four (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (3 : ℝ) ^ (n - k) * (Int.fib (2 * ((n : ℤ) + k + 2) + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((3 : ℝ) ^ (n + 1) * (Int.fib (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.fib t : ℝ)) := by
  have h := first_class_fib_spec_neg_t 2 (-4) t n Int.fib_two
    (fs := -3) (frs := -1)
    (by rw [fib_neg_four_eq]; norm_num) (by rw [show (2 : ℤ) + (-4) = -2 by rfl]; simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun k ↦ (3 : ℝ) ^ (n - k))
    (idx := fun k ↦ 2 * ((n : ℤ) + k + 2) + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := (-1 : ℝ) ^ (n + 1))
    (fun _ hk ↦ cor8_sgn hk) (fun k ↦ by ring) (by ring)
    (a := (3 : ℝ) ^ (n + 1)) (b := 1)
    (by rw [← mul_pow]; norm_num) (neg_one_pow_mul_self (n + 1))
  simpa only [mul_assoc, one_mul, mul_one] using h

/-- Alternating `(-1)^k 3^{n - k}`-weighted binomial Lucas sum specializing the first-class
identity at `(r, s) = (2, -4)` with shifted index `2(n + k + 2) + t`. -/
theorem first_class_lucas_sum_two_neg_four (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (3 : ℝ) ^ (n - k) * (Int.lucas (2 * ((n : ℤ) + k + 2) + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((3 : ℝ) ^ (n + 1) * (Int.lucas (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.lucas t : ℝ)) := by
  have h := first_class_lucas_spec_neg_t 2 (-4) t n Int.fib_two
    (fs := -3) (frs := -1)
    (by rw [fib_neg_four_eq]; norm_num) (by rw [show (2 : ℤ) + (-4) = -2 by rfl]; simp)
    (sgn := fun k ↦ (-1 : ℝ) ^ k) (w := fun k ↦ (3 : ℝ) ^ (n - k))
    (idx := fun k ↦ 2 * ((n : ℤ) + k + 2) + t)
    (rhs_idx := 2 * (n : ℤ) + 2 + t) (rhs_sgn := (-1 : ℝ) ^ (n + 1))
    (fun _ hk ↦ cor8_sgn hk) (fun k ↦ by ring) (by ring)
    (a := (3 : ℝ) ^ (n + 1)) (b := 1)
    (by rw [← mul_pow]; norm_num) (neg_one_pow_mul_self (n + 1))
  simpa only [mul_assoc, one_mul, mul_one] using h

/-! ### Even-shift Lucas-weighted first-class sums and the `s = 2` remark -/

private lemma first_class_even_root {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio))
    {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k)) *
          a ^ (s * (n + k + 2) + t) =
      ((1 / ((n : ℝ) + 1)) * (Int.lucas s : ℝ) ^ (n + 1)) * a ^ (s * (n + 1) + t) +
        (-(1 / ((n : ℝ) + 1))) * a ^ t := by
  have ha0 : a ≠ 0 := (goldenPair_ne_zero hab).1
  have hdat := dattoli_identity_one (a ^ (2 * s)) n
  have hquad : 1 + a ^ (2 * s) = a ^ s * (Int.lucas s : ℝ) := by
    have hq := goldenPair_neg_one_add_zpow_two_mul hab s
    rwa [neg_one_zpow_eq_one_of_even hs] at hq
  rw [hquad] at hdat
  have hmul := congrArg (fun x ↦ a ^ t * x) hdat
  rw [Finset.mul_sum] at hmul
  have hL : ∑ k ∈ Finset.range (n + 1),
      a ^ t * ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) *
        (a ^ (2 * s)) ^ (k + 1) * (a ^ s * (Int.lucas s : ℝ)) ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k)) *
          a ^ (s * (n + k + 2) + t) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have ha_pow : a ^ t * ((a ^ (2 * s)) ^ (k + 1) * (a ^ s) ^ (n - k)) =
        a ^ (s * (n + k + 2) + t) := by
      rw [← zpow_natCast (a ^ (2 * s)) (k + 1), ← zpow_natCast (a ^ s) (n - k),
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ ha0, ← zpow_add₀ ha0, Nat.cast_sub hk_le]
      congr 1
      push_cast
      ring
    rw [mul_pow (a ^ s) (Int.lucas s : ℝ) (n - k)]
    calc
      a ^ t * ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) *
          (a ^ (2 * s)) ^ (k + 1) * ((a ^ s) ^ (n - k) * (Int.lucas s : ℝ) ^ (n - k)))
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
            (a ^ t * ((a ^ (2 * s)) ^ (k + 1) * (a ^ s) ^ (n - k))) := by ring
      _ = _ := by rw [ha_pow]
  have hR : a ^ t * (((a ^ s * (Int.lucas s : ℝ)) ^ (n + 1) - 1) / ((n : ℝ) + 1)) =
      ((1 / ((n : ℝ) + 1)) * (Int.lucas s : ℝ) ^ (n + 1)) * a ^ (s * (n + 1) + t) +
        (-(1 / ((n : ℝ) + 1))) * a ^ t := by
    have ha_rhs : a ^ t * (a ^ s) ^ (n + 1) = a ^ (s * (n + 1) + t) := by
      rw [← zpow_natCast (a ^ s) (n + 1), ← zpow_mul, ← zpow_add₀ ha0]
      congr 1
      push_cast
      ring
    rw [mul_pow (a ^ s) (Int.lucas s : ℝ) (n + 1)]
    calc
      a ^ t * (((a ^ s) ^ (n + 1) * (Int.lucas s : ℝ) ^ (n + 1) - 1) / ((n : ℝ) + 1))
        = (1 / ((n : ℝ) + 1)) * (Int.lucas s : ℝ) ^ (n + 1) * (a ^ t * (a ^ s) ^ (n + 1)) +
            (-(1 / ((n : ℝ) + 1))) * a ^ t := by ring
      _ = _ := by rw [ha_rhs]
  rw [hL, hR] at hmul
  exact hmul

/-- Even-shift Lucas-weighted first-class binomial Fibonacci sum identity for every even integer
`s`, arbitrary `t : ℤ`, and `n : ℕ`. -/
theorem first_class_even_fib_sum {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          (Int.fib (s * (n + k + 2) + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((Int.lucas s : ℝ) ^ (n + 1) * (Int.fib (s * (n + 1) + t) : ℝ) - (Int.fib t : ℝ)) := by
  have h := fib_of_same_pair
    (first_class_even_root (Or.inl ⟨rfl, rfl⟩) hs t n)
    (first_class_even_root (Or.inr ⟨rfl, rfl⟩) hs t n)
  rw [h]
  ring

/-- Even-shift Lucas-weighted first-class binomial Lucas sum identity for every even integer `s`,
arbitrary `t : ℤ`, and `n : ℕ`. -/
theorem first_class_even_lucas_sum {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          (Int.lucas (s * (n + k + 2) + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((Int.lucas s : ℝ) ^ (n + 1) * (Int.lucas (s * (n + 1) + t) : ℝ) - (Int.lucas t : ℝ)) := by
  have h := lucas_of_same_pair
    (first_class_even_root (Or.inl ⟨rfl, rfl⟩) hs t n)
    (first_class_even_root (Or.inr ⟨rfl, rfl⟩) hs t n)
  rw [h]
  ring

/-- Direct derivation of the `(-1)^k 3^{n - k}`-weighted first-class binomial Fibonacci sum by
evaluating the even-shift identity at `s = 2`. -/
theorem first_class_even_fib_sum_two (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (3 : ℝ) ^ (n - k) * (Int.fib (2 * ((n : ℤ) + k + 2) + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((3 : ℝ) ^ (n + 1) * (Int.fib (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.fib t : ℝ)) := by
  have h := first_class_even_fib_sum (by decide : Even (2 : ℤ)) t n
  simpa [Int.lucas_two, show 2 * ((n : ℤ) + 1) + t = 2 * (n : ℤ) + 2 + t by ring] using h

/-- Direct derivation of the `(-1)^k 3^{n - k}`-weighted first-class binomial Lucas sum by
evaluating the even-shift identity at `s = 2`. -/
theorem first_class_even_lucas_sum_two (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (3 : ℝ) ^ (n - k) * (Int.lucas (2 * ((n : ℤ) + k + 2) + t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((3 : ℝ) ^ (n + 1) * (Int.lucas (2 * (n : ℤ) + 2 + t) : ℝ) - (Int.lucas t : ℝ)) := by
  have h := first_class_even_lucas_sum (by decide : Even (2 : ℤ)) t n
  simpa [Int.lucas_two, show 2 * ((n : ℤ) + 1) + t = 2 * (n : ℤ) + 2 + t by ring] using h

/-! ### Dual first-class parametric sums -/

private lemma first_class_dual_root {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio))
    (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.fib (r + s) : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k)) *
          b ^ (s * (k + 1) + (r + s) * (n - k) - t) =
      ((1 / ((n : ℝ) + 1)) * (Int.fib s : ℝ) ^ (n + 1)) * b ^ ((r + s) * (n + 1) - t) +
        ((1 / ((n : ℝ) + 1)) * (-1 : ℝ) ^ ((s + 1) * ((n : ℤ) + 1) + t + 1) *
          (Int.fib r : ℝ) ^ (n + 1)) * a ^ t := by
  have hb0 : b ≠ 0 := (goldenPair_ne_zero hab).2
  have hdat := dattoli_identity_one_homog (-(Int.fib (r + s) : ℝ)) (a ^ s * (Int.fib r : ℝ)) n
  have hsum_eq : a ^ s * (Int.fib r : ℝ) + -(Int.fib (r + s) : ℝ) =
      -(b ^ r * (Int.fib s : ℝ)) := by
    linarith [goldenPair_intFib_shift hab r s]
  rw [hsum_eq] at hdat
  have hmul := congrArg (fun x ↦ (-1 : ℝ) ^ (n + 1) * b ^ (s * ((n : ℤ) + 1) - t) * x) hdat
  rw [Finset.mul_sum] at hmul
  have hL : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n + 1) * b ^ (s * ((n : ℤ) + 1) - t) *
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          (-(Int.fib (r + s) : ℝ)) ^ (k + 1) * (-(b ^ r * (Int.fib s : ℝ))) ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.fib (r + s) : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k)) *
          b ^ (s * (k + 1) + (r + s) * (n - k) - t) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hsgn : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (n - k) =
        (-1 : ℝ) ^ k := by
      rw [← pow_add, ← pow_add, ← pow_add,
        show n + 1 + k + (k + 1) + (n - k) = 2 * n + 2 + k by omega, pow_add, pow_add, pow_mul]
      norm_num
    have hb_pow : b ^ (s * ((n : ℤ) + 1) - t) * (b ^ r) ^ (n - k) =
        b ^ (s * (k + 1) + (r + s) * (n - k) - t) := by
      rw [← zpow_natCast (b ^ r) (n - k), ← zpow_mul, ← zpow_add₀ hb0]
      congr 1
      rw [Nat.cast_sub hk_le]
      ring
    rw [neg_eq_neg_one_mul (Int.fib (r + s) : ℝ), mul_pow,
      neg_eq_neg_one_mul (b ^ r * (Int.fib s : ℝ)), mul_pow, mul_pow]
    calc
      (-1 : ℝ) ^ (n + 1) * b ^ (s * ((n : ℤ) + 1) - t) *
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
            ((-1 : ℝ) ^ (k + 1) * (Int.fib (r + s) : ℝ) ^ (k + 1)) *
            ((-1 : ℝ) ^ (n - k) * ((b ^ r) ^ (n - k) * (Int.fib s : ℝ) ^ (n - k))))
        = (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) *
            ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (n - k)) *
            (Int.fib (r + s) : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
            (b ^ (s * ((n : ℤ) + 1) - t) * (b ^ r) ^ (n - k)) := by ring
      _ = _ := by rw [hsgn, hb_pow]
  have hR : (-1 : ℝ) ^ (n + 1) * b ^ (s * ((n : ℤ) + 1) - t) *
      (((-(b ^ r * (Int.fib s : ℝ))) ^ (n + 1) - (a ^ s * (Int.fib r : ℝ)) ^ (n + 1)) /
        ((n : ℝ) + 1)) =
      ((1 / ((n : ℝ) + 1)) * (Int.fib s : ℝ) ^ (n + 1)) * b ^ ((r + s) * (n + 1) - t) +
        ((1 / ((n : ℝ) + 1)) * (-1 : ℝ) ^ ((s + 1) * ((n : ℤ) + 1) + t + 1) *
          (Int.fib r : ℝ) ^ (n + 1)) * a ^ t := by
    have hb_first : b ^ (s * ((n : ℤ) + 1) - t) * (b ^ r) ^ (n + 1) =
        b ^ ((r + s) * (n + 1) - t) := by
      rw [← zpow_natCast (b ^ r) (n + 1), ← zpow_mul, ← zpow_add₀ hb0]
      congr 1
      push_cast
      ring
    have hab_prod : b ^ (s * ((n : ℤ) + 1) - t) * (a ^ s) ^ (n + 1) =
        (-1 : ℝ) ^ (s * ((n : ℤ) + 1) + t) * a ^ t := by
      have ha_s : (a ^ s) ^ (n + 1) = a ^ (s * ((n : ℤ) + 1)) := by
        rw [← zpow_natCast (a ^ s) (n + 1), ← zpow_mul]; push_cast; rfl
      have hsub : b ^ (s * ((n : ℤ) + 1) - t) = b ^ (s * ((n : ℤ) + 1)) * b ^ (-t) := by
        rw [sub_eq_add_neg, zpow_add₀ hb0]
      have hba : (b * a) ^ (s * ((n : ℤ) + 1)) = (-1 : ℝ) ^ (s * ((n : ℤ) + 1)) := by
        rw [mul_comm b a, goldenPair_mul hab]
      have hbt : b ^ (-t) = (-1 : ℝ) ^ t * a ^ t := by
        rw [goldenPair_zpow_symm hab (-t), neg_neg,
          neg_one_zpow_eq_of_even_sub (a := -t) (b := t) ⟨-t, by ring⟩]
      rw [ha_s, hsub]
      calc
        b ^ (s * ((n : ℤ) + 1)) * b ^ (-t) * a ^ (s * ((n : ℤ) + 1))
          = (b * a) ^ (s * ((n : ℤ) + 1)) * b ^ (-t) := by rw [mul_zpow]; ring
        _ = (-1 : ℝ) ^ (s * ((n : ℤ) + 1)) * ((-1 : ℝ) ^ t * a ^ t) := by rw [hba, hbt]
        _ = _ := by rw [← mul_assoc, ← neg_one_zpow_add]
    have hsgn2 : -((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (s * ((n : ℤ) + 1) + t)) =
        (-1 : ℝ) ^ ((s + 1) * ((n : ℤ) + 1) + t + 1) := by
      rw [← zpow_natCast (-1 : ℝ) (n + 1), ← neg_one_zpow_add, ← neg_one_zpow_add_one]
      exact neg_one_zpow_eq_of_even_sub ⟨0, by push_cast; ring⟩
    rw [neg_eq_neg_one_mul (b ^ r * (Int.fib s : ℝ)), mul_pow, mul_pow, mul_pow]
    calc
      (-1 : ℝ) ^ (n + 1) * b ^ (s * ((n : ℤ) + 1) - t) *
          (((-1 : ℝ) ^ (n + 1) * ((b ^ r) ^ (n + 1) * (Int.fib s : ℝ) ^ (n + 1)) -
            (a ^ s) ^ (n + 1) * (Int.fib r : ℝ) ^ (n + 1)) / ((n : ℝ) + 1))
        = (1 / ((n : ℝ) + 1)) * ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
            (Int.fib s : ℝ) ^ (n + 1) * (b ^ (s * ((n : ℤ) + 1) - t) * (b ^ r) ^ (n + 1)) +
            (1 / ((n : ℝ) + 1)) * (-((-1 : ℝ) ^ (n + 1))) * (Int.fib r : ℝ) ^ (n + 1) *
              (b ^ (s * ((n : ℤ) + 1) - t) * (a ^ s) ^ (n + 1)) := by ring
      _ = (1 / ((n : ℝ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) * b ^ ((r + s) * (n + 1) - t) +
            (1 / ((n : ℝ) + 1)) *
              (-((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (s * ((n : ℤ) + 1) + t))) *
              (Int.fib r : ℝ) ^ (n + 1) * a ^ t := by
            rw [neg_one_pow_mul_self (n + 1), hb_first, hab_prod]; ring
      _ = _ := by rw [hsgn2]
  rw [hL, hR] at hmul
  exact hmul

/-- Dual first-class binomial Fibonacci sum identity for all integers `r s t : ℤ` and `n : ℕ`. -/
theorem first_class_dual_fib_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.fib (r + s) : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.fib (s * (k + 1) + (r + s) * (n - k) - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((Int.fib s : ℝ) ^ (n + 1) * (Int.fib ((r + s) * (n + 1) - t) : ℝ) +
          (-1 : ℝ) ^ ((s + 1) * ((n : ℤ) + 1) + t) * (Int.fib t : ℝ) *
            (Int.fib r : ℝ) ^ (n + 1)) := by
  have h := fib_of_conj_pair
    (first_class_dual_root (Or.inl ⟨rfl, rfl⟩) r s t n)
    (first_class_dual_root (Or.inr ⟨rfl, rfl⟩) r s t n)
  rw [h, neg_one_zpow_add_one]
  ring

/-- Dual first-class binomial Lucas sum identity for all integers `r s t : ℤ` and `n : ℕ`. -/
theorem first_class_dual_lucas_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k *
          (Int.fib (r + s) : ℝ) ^ (k + 1) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.lucas (s * (k + 1) + (r + s) * (n - k) - t) : ℝ) =
      (1 / ((n : ℝ) + 1)) *
        ((Int.fib s : ℝ) ^ (n + 1) * (Int.lucas ((r + s) * (n + 1) - t) : ℝ) +
          (-1 : ℝ) ^ ((s + 1) * ((n : ℤ) + 1) + t + 1) *
            (Int.lucas t : ℝ) * (Int.fib r : ℝ) ^ (n + 1)) := by
  have h := lucas_of_conj_pair
    (first_class_dual_root (Or.inl ⟨rfl, rfl⟩) r s t n)
    (first_class_dual_root (Or.inr ⟨rfl, rfl⟩) r s t n)
  rw [h]
  ring

end Papers.arxiv_2403_07878
