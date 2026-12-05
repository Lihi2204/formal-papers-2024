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
# Second and Third Classes of Binomial Fibonacci and Lucas Sums

This module formalizes Section 3 of Robert Frontczak's *Three new classes of binomial Fibonacci
sums* (`arXiv:2403.07878v1`), establishing the second and third classes of weighted binomial sums
for bilateral Fibonacci (`Int.fib`) and Lucas (`Int.lucas`) numbers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_07878.second_class_fib_sum` and
  `Papers.arxiv_2403_07878.second_class_lucas_sum`: general second-class binomial sums with
  denominator `k + 2`.
* `Papers.arxiv_2403_07878.second_class_even_fib_sum` and
  `Papers.arxiv_2403_07878.second_class_even_lucas_sum`: even-shift Lucas-weighted second-class
  binomial sums.
* `Papers.arxiv_2403_07878.third_class_fib_sum` and
  `Papers.arxiv_2403_07878.third_class_lucas_sum`: general third-class binomial sums with
  denominator `(k + 1)(k + 2)`.
* `Papers.arxiv_2403_07878.third_class_even_fib_sum` and
  `Papers.arxiv_2403_07878.third_class_even_lucas_sum`: even-shift Lucas-weighted third-class
  binomial sums.

## Source correspondence

From Section 3 of Robert Frontczak (`arXiv:2403.07878v1`):
* Theorem 12: `second_class_fib_sum`, `second_class_lucas_sum`.
* Theorem 13: `second_class_even_fib_sum`, `second_class_even_lucas_sum`.
* Theorem 14: `third_class_fib_sum`, `third_class_lucas_sum`.
* Theorem 15: `third_class_even_fib_sum`, `third_class_even_lucas_sum`.
-/

namespace Papers.arxiv_2403_07878

@[expose] public section

/-! ### Private golden-pair, parity, and Binet recombination helpers -/

section Helpers

private abbrev GoldenPair (a b : ℝ) : Prop :=
  (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
    (a = Real.goldenConj ∧ b = Real.goldenRatio)

private lemma cast_add_one_ne_zero (n : ℕ) : (n : ℝ) + 1 ≠ 0 := by positivity

private lemma cast_add_two_ne_zero (n : ℕ) : (n : ℝ) + 2 ≠ 0 := by positivity

private lemma neg_one_zpow_neg (m : ℤ) : (-1 : ℝ) ^ (-m) = (-1 : ℝ) ^ m := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_of_even {s : ℤ} (hs : Even s) : (-1 : ℝ) ^ s = 1 := by
  rcases hs with ⟨m, rfl⟩
  rw [← two_mul, neg_one_zpow_two_mul]

private lemma neg_one_zpow_add_two_nat (k : ℕ) : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
  rw [pow_add]
  norm_num

private lemma intFib_neg_sub (A u : ℤ) :
    (-1 : ℝ) ^ A * (Int.fib (-(A - u)) : ℝ) = (-1 : ℝ) ^ (u + 1) * (Int.fib (A - u) : ℝ) := by
  rw [Real.coe_intFib_eq (-(A - u)), Real.coe_intFib_eq (A - u),
    goldenRatio_zpow_neg, goldenConj_zpow_neg]
  have hsign : (-1 : ℝ) ^ A * (-1 : ℝ) ^ (A - u) = (-1 : ℝ) ^ (u + 1) * (-1 : ℝ) := by
    calc
      (-1 : ℝ) ^ A * (-1 : ℝ) ^ (A - u)
        = (-1 : ℝ) ^ (A + (A - u)) := (neg_one_zpow_add A (A - u)).symm
      _ = (-1 : ℝ) ^ (2 * A + -u) := by ring_nf
      _ = (-1 : ℝ) ^ (2 * A) * (-1 : ℝ) ^ (-u) := neg_one_zpow_add (2 * A) (-u)
      _ = 1 * (-1 : ℝ) ^ u := by rw [neg_one_zpow_two_mul, neg_one_zpow_neg]
      _ = (-1 : ℝ) ^ (u + 1) * (-1 : ℝ) := by rw [neg_one_zpow_add, zpow_one]; ring
  calc
    (-1 : ℝ) ^ A *
        (((-1 : ℝ) ^ (A - u) * Real.goldenConj ^ (A - u) -
          (-1 : ℝ) ^ (A - u) * Real.goldenRatio ^ (A - u)) / Real.sqrt 5)
      = ((-1 : ℝ) ^ A * (-1 : ℝ) ^ (A - u)) *
          (-(Real.goldenRatio ^ (A - u) - Real.goldenConj ^ (A - u))) / Real.sqrt 5 := by ring
    _ = ((-1 : ℝ) ^ (u + 1) * (-1 : ℝ)) *
          (-(Real.goldenRatio ^ (A - u) - Real.goldenConj ^ (A - u))) / Real.sqrt 5 := by
        rw [hsign]
    _ = (-1 : ℝ) ^ (u + 1) *
          ((Real.goldenRatio ^ (A - u) - Real.goldenConj ^ (A - u)) / Real.sqrt 5) := by ring

private lemma intLucas_neg_sub (A u : ℤ) :
    (-1 : ℝ) ^ A * (Int.lucas (-(A - u)) : ℝ) = (-1 : ℝ) ^ u * (Int.lucas (A - u) : ℝ) := by
  rw [coe_intLucas_eq (-(A - u)), coe_intLucas_eq (A - u),
    goldenRatio_zpow_neg, goldenConj_zpow_neg]
  have hsign : (-1 : ℝ) ^ A * (-1 : ℝ) ^ (A - u) = (-1 : ℝ) ^ u := by
    calc
      (-1 : ℝ) ^ A * (-1 : ℝ) ^ (A - u)
        = (-1 : ℝ) ^ (A + (A - u)) := (neg_one_zpow_add A (A - u)).symm
      _ = (-1 : ℝ) ^ (2 * A + -u) := by ring_nf
      _ = (-1 : ℝ) ^ (2 * A) * (-1 : ℝ) ^ (-u) := neg_one_zpow_add (2 * A) (-u)
      _ = (-1 : ℝ) ^ u := by rw [neg_one_zpow_two_mul, one_mul, neg_one_zpow_neg]
  calc
    (-1 : ℝ) ^ A *
        ((-1 : ℝ) ^ (A - u) * Real.goldenConj ^ (A - u) +
          (-1 : ℝ) ^ (A - u) * Real.goldenRatio ^ (A - u))
      = ((-1 : ℝ) ^ A * (-1 : ℝ) ^ (A - u)) *
          (Real.goldenRatio ^ (A - u) + Real.goldenConj ^ (A - u)) := by ring
    _ = (-1 : ℝ) ^ u * (Real.goldenRatio ^ (A - u) + Real.goldenConj ^ (A - u)) := by rw [hsign]

private lemma binet_fib_three_term {n : ℕ} (c : ℕ → ℝ) (idx : ℕ → ℤ)
    (w₁ p₁ p₂ w₂ p₃ : ℝ) (e₁ e₂ e₃ : ℤ)
    (hgp : ∀ {a b : ℝ}, GoldenPair a b →
      ∑ k ∈ Finset.range (n + 1), c k * a ^ idx k =
        w₁ * (p₁ * a ^ e₁ - p₂ * a ^ e₂) + w₂ * p₃ * a ^ e₃) :
    ∑ k ∈ Finset.range (n + 1), c k * (Int.fib (idx k) : ℝ) =
      w₁ * (p₁ * (Int.fib e₁ : ℝ) - p₂ * (Int.fib e₂ : ℝ)) + w₂ * p₃ * (Int.fib e₃ : ℝ) := by
  rw [← sum_binet_fib, hgp (Or.inl ⟨rfl, rfl⟩), hgp (Or.inr ⟨rfl, rfl⟩)]
  simp only [Real.coe_intFib_eq]
  ring

private lemma binet_lucas_three_term {n : ℕ} (c : ℕ → ℝ) (idx : ℕ → ℤ)
    (w₁ p₁ p₂ w₂ p₃ : ℝ) (e₁ e₂ e₃ : ℤ)
    (hgp : ∀ {a b : ℝ}, GoldenPair a b →
      ∑ k ∈ Finset.range (n + 1), c k * a ^ idx k =
        w₁ * (p₁ * a ^ e₁ - p₂ * a ^ e₂) + w₂ * p₃ * a ^ e₃) :
    ∑ k ∈ Finset.range (n + 1), c k * (Int.lucas (idx k) : ℝ) =
      w₁ * (p₁ * (Int.lucas e₁ : ℝ) - p₂ * (Int.lucas e₂ : ℝ)) +
        w₂ * p₃ * (Int.lucas e₃ : ℝ) := by
  rw [← sum_binet_lucas, hgp (Or.inl ⟨rfl, rfl⟩), hgp (Or.inr ⟨rfl, rfl⟩)]
  simp only [coe_intLucas_eq]
  ring

private lemma general_shift_pow {a b : ℝ} (hab : GoldenPair a b) (r s : ℤ) (m : ℕ) :
    ((Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s) ^ m =
      (-1 : ℝ) ^ (r * (m : ℤ)) * (Int.fib s : ℝ) ^ m * a ^ (-(r * (m : ℤ))) := by
  have hshift : (Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s =
      ((-1 : ℝ) ^ r * a ^ (-r)) * (Int.fib s : ℝ) := by
    have hs := goldenPair_intFib_shift hab r s
    have hb := goldenPair_zpow_symm hab r
    linarith [show (Int.fib (r + s) : ℝ) - (Int.fib r : ℝ) * a ^ s =
      (Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s by ring,
      show b ^ r * (Int.fib s : ℝ) = ((-1 : ℝ) ^ r * a ^ (-r)) * (Int.fib s : ℝ) by rw [hb]]
  rw [hshift, mul_pow, mul_pow]
  have h1 : ((-1 : ℝ) ^ r) ^ m = (-1 : ℝ) ^ (r * (m : ℤ)) := by
    rw [← zpow_natCast ((-1 : ℝ) ^ r) m, ← zpow_mul]
  have ha : (a ^ (-r)) ^ m = a ^ (-(r * (m : ℤ))) := by
    rw [← zpow_natCast (a ^ (-r)) m, ← zpow_mul, neg_mul]
  rw [h1, ha]
  ring

private lemma general_sum_eq_dattoli {a b : ℝ} (hab : GoldenPair a b) (r s t : ℤ) (n : ℕ)
    (w : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * w k * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
          (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k) *
          a ^ (s * (k + 2) - r * ((n : ℤ) - k) + t) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * w k * (-(Int.fib r : ℝ) * a ^ s) ^ (k + 2) *
          ((Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s) ^ (n - k)) * a ^ t := by
  have ha : a ≠ 0 := (goldenPair_ne_zero hab).1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hz : (-(Int.fib r : ℝ) * a ^ s) ^ (k + 2) =
      (-1 : ℝ) ^ k * (Int.fib r : ℝ) ^ (k + 2) * a ^ (s * ((k : ℤ) + 2)) := by
    rw [neg_mul, neg_eq_neg_one_mul, mul_pow, mul_pow, neg_one_zpow_add_two_nat,
      ← zpow_natCast (a ^ s) (k + 2), ← zpow_mul]
    push_cast
    ring
  have hyz := general_shift_pow hab r s (n - k)
  rw [Int.ofNat_sub hk'] at hyz
  have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hpow : a ^ (s * ((k : ℤ) + 2)) * a ^ (-(r * ((n : ℤ) - k))) * a ^ t =
      a ^ (s * (k + 2) - r * ((n : ℤ) - k) + t) := by
    rw [← zpow_add₀ ha, ← zpow_add₀ ha, show s * ((k : ℤ) + 2) + -(r * ((n : ℤ) - k)) + t =
      s * (k + 2) - r * ((n : ℤ) - k) + t by ring]
  rw [hz, hyz]
  calc
    (n.choose k : ℝ) * w k * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * (Int.fib r : ℝ) ^ (k + 2) *
        (Int.fib s : ℝ) ^ (n - k) * a ^ (s * (k + 2) - r * ((n : ℤ) - k) + t)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ((n.choose k : ℝ) * w k * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
            (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k) *
            (a ^ (s * ((k : ℤ) + 2)) * a ^ (-(r * ((n : ℤ) - k))) * a ^ t)) := by
        rw [hneg, one_mul, hpow]
    _ = (n.choose k : ℝ) * (-1 : ℝ) ^ k * w k *
          ((-1 : ℝ) ^ k * (Int.fib r : ℝ) ^ (k + 2) * a ^ (s * ((k : ℤ) + 2))) *
          ((-1 : ℝ) ^ (r * ((n : ℤ) - k)) * (Int.fib s : ℝ) ^ (n - k) *
            a ^ (-(r * ((n : ℤ) - k)))) * a ^ t := by
        ring

private lemma even_shift_pow {a b : ℝ} (hab : GoldenPair a b) {s : ℤ} (hs : Even s) (m : ℕ) :
    (1 + a ^ (2 * s)) ^ m = (Int.lucas s : ℝ) ^ m * a ^ (s * (m : ℤ)) := by
  have hbase : 1 + a ^ (2 * s) = (Int.lucas s : ℝ) * a ^ s := by
    have hq := goldenPair_neg_one_add_zpow_two_mul hab s
    rw [neg_one_zpow_of_even hs] at hq
    linarith [hq]
  rw [hbase, mul_pow, ← zpow_natCast (a ^ s) m, ← zpow_mul]

private lemma even_sum_eq_dattoli {a b : ℝ} (hab : GoldenPair a b) {s : ℤ} (hs : Even s)
    (t : ℤ) (n : ℕ) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * w k * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          a ^ (2 * s * (k + 2) + s * ((n : ℤ) - k) + t) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * w k * (a ^ (2 * s)) ^ (k + 2) *
          (1 + a ^ (2 * s)) ^ (n - k)) * a ^ t := by
  have ha : a ≠ 0 := (goldenPair_ne_zero hab).1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hy := even_shift_pow hab hs (n - k)
  rw [Int.ofNat_sub hk'] at hy
  have hx : (a ^ (2 * s)) ^ (k + 2) = a ^ (2 * s * ((k : ℤ) + 2)) := by
    rw [← zpow_natCast (a ^ (2 * s)) (k + 2), ← zpow_mul]
    push_cast
    rfl
  have hpow : a ^ (2 * s * ((k : ℤ) + 2)) * a ^ (s * ((n : ℤ) - k)) * a ^ t =
      a ^ (2 * s * (k + 2) + s * ((n : ℤ) - k) + t) := by
    rw [← zpow_add₀ ha, ← zpow_add₀ ha, show 2 * s * ((k : ℤ) + 2) + s * ((n : ℤ) - k) + t =
      2 * s * (k + 2) + s * ((n : ℤ) - k) + t by ring]
  rw [hx, hy, ← hpow]
  ring

/-! ### Parametric golden-pair Dattoli instantiations -/

private lemma second_class_goldenPair {a b : ℝ} (hab : GoldenPair a b) (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
          (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k) *
          a ^ (s * (k + 2) - r * ((n : ℤ) - k) + t) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (Int.fib s : ℝ) ^ (n + 2) *
            a ^ (-(r * ((n : ℤ) + 2) - t)) - (Int.fib (r + s) : ℝ) ^ (n + 2) * a ^ t) +
        (1 / ((n : ℝ) + 1)) * ((Int.fib r : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 1)) *
          a ^ (s + t) := by
  have ha : a ≠ 0 := (goldenPair_ne_zero hab).1
  have hd := congrArg (· * a ^ t)
    (dattoli_identity_two_homog (-(Int.fib r : ℝ) * a ^ s) (Int.fib (r + s) : ℝ) n)
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) *
            (-(Int.fib r : ℝ) * a ^ s) ^ (k + 2) *
            ((Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s) ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 2) *
            (-(Int.fib r : ℝ) * a ^ s) ^ (k + 2) *
            ((Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [general_sum_eq_dattoli hab r s t n (fun k ↦ 1 / ((k : ℝ) + 2)), hsum, hd]
  have hyz := general_shift_pow hab r s (n + 2)
  push_cast at hyz
  have hpow1 : a ^ (-(r * ((n : ℤ) + 2))) * a ^ t = a ^ (-(r * ((n : ℤ) + 2) - t)) := by
    rw [← zpow_add₀ ha, show -(r * ((n : ℤ) + 2)) + t = -(r * ((n : ℤ) + 2) - t) by ring]
  have hpow2 : a ^ s * a ^ t = a ^ (s + t) := (zpow_add₀ ha s t).symm
  have hn1 : (n : ℝ) + 1 ≠ 0 := cast_add_one_ne_zero n
  have hn2 : (n : ℝ) + 2 ≠ 0 := cast_add_two_ne_zero n
  rw [hyz, ← hpow1, ← hpow2]
  field_simp [hn1, hn2]
  ring

private lemma second_class_even_goldenPair {a b : ℝ} (hab : GoldenPair a b) {s : ℤ}
    (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          a ^ (2 * s * (k + 2) + s * ((n : ℤ) - k) + t) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.lucas s : ℝ) ^ (n + 2) * a ^ (s * ((n : ℤ) + 2) + t) - 1 * a ^ t) +
        (-(1 / ((n : ℝ) + 1))) * (1 : ℝ) * a ^ (2 * s + t) := by
  have ha : a ≠ 0 := (goldenPair_ne_zero hab).1
  have hd := congrArg (· * a ^ t) (dattoli_identity_two (a ^ (2 * s)) n)
  rw [even_sum_eq_dattoli hab hs t n (fun k ↦ 1 / ((k : ℝ) + 2)), hd]
  have hy := even_shift_pow hab hs (n + 2)
  push_cast at hy
  have hpow1 : a ^ (s * ((n : ℤ) + 2)) * a ^ t = a ^ (s * ((n : ℤ) + 2) + t) :=
    (zpow_add₀ ha _ _).symm
  have hpow2 : a ^ (2 * s) * a ^ t = a ^ (2 * s + t) := (zpow_add₀ ha _ _).symm
  have hn1 : (n : ℝ) + 1 ≠ 0 := cast_add_one_ne_zero n
  have hn2 : (n : ℝ) + 2 ≠ 0 := cast_add_two_ne_zero n
  rw [hy, ← hpow1, ← hpow2]
  field_simp [hn1, hn2]
  ring

private lemma third_class_goldenPair {a b : ℝ} (hab : GoldenPair a b) (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * (Int.fib r : ℝ) ^ (k + 2) *
          (Int.fib s : ℝ) ^ (n - k) * a ^ (s * (k + 2) - r * ((n : ℤ) - k) + t) =
      (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) *
          ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) *
            (Int.fib (r + s) : ℝ) * a ^ (-(r * ((n : ℤ) + 1) - t)) -
            (Int.fib (r + s) : ℝ) ^ (n + 2) * a ^ t) +
        (-(1 / ((n : ℝ) + 2))) *
          ((Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) * (-1 : ℝ) ^ (r * ((n : ℤ) + 1))) *
          a ^ (-(r * ((n : ℤ) + 1) - (s + t))) := by
  have ha : a ≠ 0 := (goldenPair_ne_zero hab).1
  have hd := congrArg (· * a ^ t)
    (dattoli_identity_three_homog (-(Int.fib r : ℝ) * a ^ s) (Int.fib (r + s) : ℝ) n)
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
            (-(Int.fib r : ℝ) * a ^ s) ^ (k + 2) *
            ((Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s) ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (-(Int.fib r : ℝ) * a ^ s) ^ (k + 2) *
            ((Int.fib (r + s) : ℝ) + -(Int.fib r : ℝ) * a ^ s) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [general_sum_eq_dattoli hab r s t n (fun k ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))), hsum, hd]
  have hyz := general_shift_pow hab r s (n + 1)
  push_cast at hyz
  have hpow1 : a ^ (-(r * ((n : ℤ) + 1))) * a ^ t = a ^ (-(r * ((n : ℤ) + 1) - t)) := by
    rw [← zpow_add₀ ha, show -(r * ((n : ℤ) + 1)) + t = -(r * ((n : ℤ) + 1) - t) by ring]
  have hpow2 :
      a ^ s * a ^ (-(r * ((n : ℤ) + 1))) * a ^ t = a ^ (-(r * ((n : ℤ) + 1) - (s + t))) := by
    rw [← zpow_add₀ ha, ← zpow_add₀ ha,
      show s + -(r * ((n : ℤ) + 1)) + t = -(r * ((n : ℤ) + 1) - (s + t)) by ring]
  have hn1 : (n : ℝ) + 1 ≠ 0 := cast_add_one_ne_zero n
  have hn2 : (n : ℝ) + 2 ≠ 0 := cast_add_two_ne_zero n
  rw [hyz, ← hpow1, ← hpow2]
  field_simp [hn1, hn2]
  ring

private lemma third_class_even_goldenPair {a b : ℝ} (hab : GoldenPair a b) {s : ℤ}
    (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          (Int.lucas s : ℝ) ^ (n - k) * a ^ (s * ((n : ℤ) + k + 4) + t) =
      (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) *
          ((Int.lucas s : ℝ) ^ (n + 1) * a ^ (s * ((n : ℤ) + 1) + t) - 1 * a ^ t) +
        (1 / ((n : ℝ) + 2)) * (Int.lucas s : ℝ) ^ (n + 1) * a ^ (s * ((n : ℤ) + 3) + t) := by
  have ha : a ≠ 0 := (goldenPair_ne_zero hab).1
  have hd := congrArg (· * a ^ t) (dattoli_identity_three (a ^ (2 * s)) n)
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
            (Int.lucas s : ℝ) ^ (n - k) * a ^ (s * ((n : ℤ) + k + 4) + t) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
            (Int.lucas s : ℝ) ^ (n - k) * a ^ (2 * s * (k + 2) + s * ((n : ℤ) - k) + t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show s * ((n : ℤ) + k + 4) + t = 2 * s * (k + 2) + s * ((n : ℤ) - k) + t by ring]
  rw [hsum, even_sum_eq_dattoli hab hs t n (fun k ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))), hd]
  have hy := even_shift_pow hab hs (n + 1)
  push_cast at hy
  have hpow1 : a ^ (s * ((n : ℤ) + 1)) * a ^ t = a ^ (s * ((n : ℤ) + 1) + t) :=
    (zpow_add₀ ha _ _).symm
  have hpow2 :
      a ^ (2 * s) * a ^ (s * ((n : ℤ) + 1)) * a ^ t = a ^ (s * ((n : ℤ) + 3) + t) := by
    rw [← zpow_add₀ ha, ← zpow_add₀ ha,
      show 2 * s + s * ((n : ℤ) + 1) + t = s * ((n : ℤ) + 3) + t by ring]
  have hn1 : (n : ℝ) + 1 ≠ 0 := cast_add_one_ne_zero n
  have hn2 : (n : ℝ) + 2 ≠ 0 := cast_add_two_ne_zero n
  rw [hy, ← hpow1, ← hpow2]
  field_simp [hn1, hn2]
  ring

end Helpers

/-! ### Second class of binomial Fibonacci and Lucas sums -/

section SecondClass

/-- Second-class binomial Fibonacci sum: for any integers `r`, `s`, `t` and `n : ℕ`, expresses
the `(k + 2)⁻¹`-weighted alternating binomial sum of `F_r^{k+2} F_s^{n-k} F_{s(k+2)-r(n-k)+t}`
in closed form. -/
theorem second_class_fib_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
          (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.fib (s * (k + 2) - r * ((n : ℤ) - k) + t) : ℝ) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((-1 : ℝ) ^ (t + 1) * (Int.fib s : ℝ) ^ (n + 2) *
            (Int.fib (r * (n + 2) - t) : ℝ) -
            (Int.fib t : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 2)) +
        (1 / ((n : ℝ) + 1)) * (Int.fib r : ℝ) * (Int.fib (s + t) : ℝ) *
          (Int.fib (r + s) : ℝ) ^ (n + 1) := by
  have h := binet_fib_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
      (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k))
    (fun k ↦ s * (k + 2) - r * ((n : ℤ) - k) + t)
    (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    ((-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (Int.fib s : ℝ) ^ (n + 2))
    ((Int.fib (r + s) : ℝ) ^ (n + 2))
    (1 / ((n : ℝ) + 1))
    ((Int.fib r : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 1))
    (-(r * ((n : ℤ) + 2) - t)) t (s + t)
    (fun hab ↦ by simpa only [mul_assoc] using second_class_goldenPair hab r s t n)
  rw [h, show (-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (Int.fib s : ℝ) ^ (n + 2) *
      (Int.fib (-(r * ((n : ℤ) + 2) - t)) : ℝ) =
    (Int.fib s : ℝ) ^ (n + 2) *
      ((-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (Int.fib (-(r * ((n : ℤ) + 2) - t)) : ℝ)) by ring,
    intFib_neg_sub (r * ((n : ℤ) + 2)) t]
  ring

/-- Second-class binomial Lucas sum: for any integers `r`, `s`, `t` and `n : ℕ`, expresses
the `(k + 2)⁻¹`-weighted alternating binomial sum of `F_r^{k+2} F_s^{n-k} L_{s(k+2)-r(n-k)+t}`
in closed form. -/
theorem second_class_lucas_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
          (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k) *
          (Int.lucas (s * (k + 2) - r * ((n : ℤ) - k) + t) : ℝ) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((-1 : ℝ) ^ t * (Int.fib s : ℝ) ^ (n + 2) * (Int.lucas (r * (n + 2) - t) : ℝ) -
            (Int.lucas t : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 2)) +
        (1 / ((n : ℝ) + 1)) * (Int.fib r : ℝ) * (Int.lucas (s + t) : ℝ) *
          (Int.fib (r + s) : ℝ) ^ (n + 1) := by
  have h := binet_lucas_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ (r * ((n : ℤ) - k)) *
      (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k))
    (fun k ↦ s * (k + 2) - r * ((n : ℤ) - k) + t)
    (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    ((-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (Int.fib s : ℝ) ^ (n + 2))
    ((Int.fib (r + s) : ℝ) ^ (n + 2))
    (1 / ((n : ℝ) + 1))
    ((Int.fib r : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 1))
    (-(r * ((n : ℤ) + 2) - t)) t (s + t)
    (fun hab ↦ by simpa only [mul_assoc] using second_class_goldenPair hab r s t n)
  rw [h, show (-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (Int.fib s : ℝ) ^ (n + 2) *
      (Int.lucas (-(r * ((n : ℤ) + 2) - t)) : ℝ) =
    (Int.fib s : ℝ) ^ (n + 2) *
      ((-1 : ℝ) ^ (r * ((n : ℤ) + 2)) * (Int.lucas (-(r * ((n : ℤ) + 2) - t)) : ℝ)) by ring,
    intLucas_neg_sub (r * ((n : ℤ) + 2)) t]
  ring

/-- Even-shift Lucas-weighted second-class binomial Fibonacci sum: for any even integer `s`,
any `t : ℤ`, and `n : ℕ`, expresses the `(k + 2)⁻¹`-weighted alternating binomial sum of
`L_s^{n-k} F_{2s(k+2)+s(n-k)+t}` in closed form. -/
theorem second_class_even_fib_sum {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          (Int.fib (2 * s * (k + 2) + s * ((n : ℤ) - k) + t) : ℝ) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.lucas s : ℝ) ^ (n + 2) * (Int.fib (s * (n + 2) + t) : ℝ) - (Int.fib t : ℝ)) -
        (1 / ((n : ℝ) + 1)) * (Int.fib (2 * s + t) : ℝ) := by
  have h := binet_fib_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k))
    (fun k ↦ 2 * s * (k + 2) + s * ((n : ℤ) - k) + t)
    (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    ((Int.lucas s : ℝ) ^ (n + 2)) (1 : ℝ)
    (-(1 / ((n : ℝ) + 1))) (1 : ℝ)
    (s * ((n : ℤ) + 2) + t) t (2 * s + t)
    (fun hab ↦ by simpa only [mul_assoc] using second_class_even_goldenPair hab hs t n)
  rw [h]
  ring

/-- Even-shift Lucas-weighted second-class binomial Lucas sum: for any even integer `s`,
any `t : ℤ`, and `n : ℕ`, expresses the `(k + 2)⁻¹`-weighted alternating binomial sum of
`L_s^{n-k} L_{2s(k+2)+s(n-k)+t}` in closed form. -/
theorem second_class_even_lucas_sum {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k) *
          (Int.lucas (2 * s * (k + 2) + s * ((n : ℤ) - k) + t) : ℝ) =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.lucas s : ℝ) ^ (n + 2) * (Int.lucas (s * (n + 2) + t) : ℝ) -
            (Int.lucas t : ℝ)) -
        (1 / ((n : ℝ) + 1)) * (Int.lucas (2 * s + t) : ℝ) := by
  have h := binet_lucas_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / ((k : ℝ) + 2)) * (-1 : ℝ) ^ k * (Int.lucas s : ℝ) ^ (n - k))
    (fun k ↦ 2 * s * (k + 2) + s * ((n : ℤ) - k) + t)
    (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    ((Int.lucas s : ℝ) ^ (n + 2)) (1 : ℝ)
    (-(1 / ((n : ℝ) + 1))) (1 : ℝ)
    (s * ((n : ℤ) + 2) + t) t (2 * s + t)
    (fun hab ↦ by simpa only [mul_assoc] using second_class_even_goldenPair hab hs t n)
  rw [h]
  ring

end SecondClass

/-! ### Third class of binomial Fibonacci and Lucas sums -/

section ThirdClass

/-- Third-class binomial Fibonacci sum: for any integers `r`, `s`, `t` and `n : ℕ`, expresses
the `((k + 1)(k + 2))⁻¹`-weighted alternating binomial sum of
`F_r^{k+2} F_s^{n-k} F_{s(k+2)-r(n-k)+t}` in closed form. -/
theorem third_class_fib_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * (Int.fib r : ℝ) ^ (k + 2) *
          (Int.fib s : ℝ) ^ (n - k) * (Int.fib (s * (k + 2) - r * ((n : ℤ) - k) + t) : ℝ) =
      -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((-1 : ℝ) ^ (t + 1) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ) *
            (Int.fib (r * (n + 1) - t) : ℝ) -
            (Int.fib t : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 2)) +
        (1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
          (-1 : ℝ) ^ (s + t) * (Int.fib (r * (n + 1) - s - t) : ℝ) := by
  have h := binet_fib_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
      (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k))
    (fun k ↦ s * (k + 2) - r * ((n : ℤ) - k) + t)
    (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))))
    ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ))
    ((Int.fib (r + s) : ℝ) ^ (n + 2))
    (-(1 / ((n : ℝ) + 2)))
    ((Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) * (-1 : ℝ) ^ (r * ((n : ℤ) + 1)))
    (-(r * ((n : ℤ) + 1) - t)) t (-(r * ((n : ℤ) + 1) - (s + t)))
    (fun hab ↦ by simpa only [mul_assoc] using third_class_goldenPair hab r s t n)
  have hsign : -((-1 : ℝ) ^ (s + t + 1)) = (-1 : ℝ) ^ (s + t) := by
    rw [neg_one_zpow_add (s + t) 1, zpow_one]
    ring
  rw [h,
    show (-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ) *
        (Int.fib (-(r * ((n : ℤ) + 1) - t)) : ℝ) =
      (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ) *
        ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.fib (-(r * ((n : ℤ) + 1) - t)) : ℝ)) by ring,
    show -(1 / ((n : ℝ) + 2)) *
        ((Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) * (-1 : ℝ) ^ (r * ((n : ℤ) + 1))) *
        (Int.fib (-(r * ((n : ℤ) + 1) - (s + t))) : ℝ) =
      -(1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
        ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) *
          (Int.fib (-(r * ((n : ℤ) + 1) - (s + t))) : ℝ)) by ring,
    intFib_neg_sub (r * ((n : ℤ) + 1)) t, intFib_neg_sub (r * ((n : ℤ) + 1)) (s + t),
    show r * ((n : ℤ) + 1) - (s + t) = r * ((n : ℤ) + 1) - s - t by ring,
    show -(1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
        ((-1 : ℝ) ^ (s + t + 1) * (Int.fib (r * ((n : ℤ) + 1) - s - t) : ℝ)) =
      (1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
        (-((-1 : ℝ) ^ (s + t + 1))) * (Int.fib (r * ((n : ℤ) + 1) - s - t) : ℝ) by ring,
    hsign]
  ring

/-- Third-class binomial Lucas sum: for any integers `r`, `s`, `t` and `n : ℕ`, expresses
the `((k + 1)(k + 2))⁻¹`-weighted alternating binomial sum of
`F_r^{k+2} F_s^{n-k} L_{s(k+2)-r(n-k)+t}` in closed form. -/
theorem third_class_lucas_sum (r s t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * (Int.fib r : ℝ) ^ (k + 2) *
          (Int.fib s : ℝ) ^ (n - k) * (Int.lucas (s * (k + 2) - r * ((n : ℤ) - k) + t) : ℝ) =
      -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((-1 : ℝ) ^ t * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ) *
            (Int.lucas (r * (n + 1) - t) : ℝ) -
            (Int.lucas t : ℝ) * (Int.fib (r + s) : ℝ) ^ (n + 2)) +
        (1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
          (-1 : ℝ) ^ (s + t + 1) * (Int.lucas (r * (n + 1) - s - t) : ℝ) := by
  have h := binet_lucas_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
      (-1 : ℝ) ^ (r * ((n : ℤ) - k)) * (Int.fib r : ℝ) ^ (k + 2) * (Int.fib s : ℝ) ^ (n - k))
    (fun k ↦ s * (k + 2) - r * ((n : ℤ) - k) + t)
    (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))))
    ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ))
    ((Int.fib (r + s) : ℝ) ^ (n + 2))
    (-(1 / ((n : ℝ) + 2)))
    ((Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) * (-1 : ℝ) ^ (r * ((n : ℤ) + 1)))
    (-(r * ((n : ℤ) + 1) - t)) t (-(r * ((n : ℤ) + 1) - (s + t)))
    (fun hab ↦ by simpa only [mul_assoc] using third_class_goldenPair hab r s t n)
  have hsign : -((-1 : ℝ) ^ (s + t)) = (-1 : ℝ) ^ (s + t + 1) := by
    rw [neg_one_zpow_add (s + t) 1, zpow_one]
    ring
  rw [h,
    show (-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ) *
        (Int.lucas (-(r * ((n : ℤ) + 1) - t)) : ℝ) =
      (Int.fib s : ℝ) ^ (n + 1) * (Int.fib (r + s) : ℝ) *
        ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) * (Int.lucas (-(r * ((n : ℤ) + 1) - t)) : ℝ)) by ring,
    show -(1 / ((n : ℝ) + 2)) *
        ((Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) * (-1 : ℝ) ^ (r * ((n : ℤ) + 1))) *
        (Int.lucas (-(r * ((n : ℤ) + 1) - (s + t))) : ℝ) =
      -(1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
        ((-1 : ℝ) ^ (r * ((n : ℤ) + 1)) *
          (Int.lucas (-(r * ((n : ℤ) + 1) - (s + t))) : ℝ)) by ring,
    intLucas_neg_sub (r * ((n : ℤ) + 1)) t, intLucas_neg_sub (r * ((n : ℤ) + 1)) (s + t),
    show r * ((n : ℤ) + 1) - (s + t) = r * ((n : ℤ) + 1) - s - t by ring,
    show -(1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
        ((-1 : ℝ) ^ (s + t) * (Int.lucas (r * ((n : ℤ) + 1) - s - t) : ℝ)) =
      (1 / ((n : ℝ) + 2)) * (Int.fib s : ℝ) ^ (n + 1) * (Int.fib r : ℝ) *
        (-((-1 : ℝ) ^ (s + t))) * (Int.lucas (r * ((n : ℤ) + 1) - s - t) : ℝ) by ring,
    hsign]
  ring

/-- Even-shift Lucas-weighted third-class binomial Fibonacci sum: for any even integer `s`,
any `t : ℤ`, and `n : ℕ`, expresses the `((k + 1)(k + 2))⁻¹`-weighted alternating binomial sum of
`L_s^{n-k} F_{s(n+k+4)+t}` in closed form. -/
theorem third_class_even_fib_sum {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          (Int.lucas s : ℝ) ^ (n - k) * (Int.fib (s * (n + k + 4) + t) : ℝ) =
      -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.lucas s : ℝ) ^ (n + 1) * (Int.fib (s * (n + 1) + t) : ℝ) - (Int.fib t : ℝ)) +
        (1 / ((n : ℝ) + 2)) * (Int.lucas s : ℝ) ^ (n + 1) * (Int.fib (s * (n + 3) + t) : ℝ) := by
  have h := binet_fib_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
      (Int.lucas s : ℝ) ^ (n - k))
    (fun k ↦ s * (n + k + 4) + t)
    (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))))
    ((Int.lucas s : ℝ) ^ (n + 1)) (1 : ℝ)
    (1 / ((n : ℝ) + 2)) ((Int.lucas s : ℝ) ^ (n + 1))
    (s * ((n : ℤ) + 1) + t) t (s * ((n : ℤ) + 3) + t)
    (fun hab ↦ by simpa only [mul_assoc] using third_class_even_goldenPair hab hs t n)
  rw [h]
  ring

/-- Even-shift Lucas-weighted third-class binomial Lucas sum: for any even integer `s`,
any `t : ℤ`, and `n : ℕ`, expresses the `((k + 1)(k + 2))⁻¹`-weighted alternating binomial sum of
`L_s^{n-k} L_{s(n+k+4)+t}` in closed form. -/
theorem third_class_even_lucas_sum {s : ℤ} (hs : Even s) (t : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
          (Int.lucas s : ℝ) ^ (n - k) * (Int.lucas (s * (n + k + 4) + t) : ℝ) =
      -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((Int.lucas s : ℝ) ^ (n + 1) * (Int.lucas (s * (n + 1) + t) : ℝ) -
            (Int.lucas t : ℝ)) +
        (1 / ((n : ℝ) + 2)) * (Int.lucas s : ℝ) ^ (n + 1) * (Int.lucas (s * (n + 3) + t) : ℝ) := by
  have h := binet_lucas_three_term
    (fun k ↦ (n.choose k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (-1 : ℝ) ^ k *
      (Int.lucas s : ℝ) ^ (n - k))
    (fun k ↦ s * (n + k + 4) + t)
    (-(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))))
    ((Int.lucas s : ℝ) ^ (n + 1)) (1 : ℝ)
    (1 / ((n : ℝ) + 2)) ((Int.lucas s : ℝ) ^ (n + 1))
    (s * ((n : ℤ) + 1) + t) t (s * ((n : ℤ) + 3) + t)
    (fun hab ↦ by simpa only [mul_assoc] using third_class_even_goldenPair hab hs t n)
  rw [h]
  ring

end ThirdClass

end

end Papers.arxiv_2403_07878
