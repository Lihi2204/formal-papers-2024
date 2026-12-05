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

public import PaperLib.Data.Int.Lucas
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binet Formulas, Hoggatt Identities, and Dattoli Polynomial Sums

This module establishes the foundational identities used throughout the formalization of
Robert Frontczak's *Three new classes of binomial Fibonacci sums* (`arXiv:2403.07878v1`):

* Binet's formula for bilateral integer Lucas numbers `Int.lucas`, along with sign-reflection
  and golden-pair recombination identities for `Int.fib` and `Int.lucas` in `ℝ`.
* The quadratic golden-ratio Lucas identities `(-1)^s + α^{2s} = α^s L_s` and
  `(-1)^s + β^{2s} = β^s L_s`.
* The four Hoggatt--Bicknell mixed shift identities relating `Int.fib`, `Int.lucas`, `φ`, and `ψ`.
* Dattoli--Licciardi--Pidatella binomial polynomial identities (both single-variable over any
  characteristic-zero field `K` and two-variable homogenized forms avoiding division).

## Main declarations

* `Papers.arxiv_2403_07878.coe_intLucas_eq`: Binet's formula `(Int.lucas n : ℝ) = φ ^ n + ψ ^ n`.
* `Papers.arxiv_2403_07878.neg_one_zpow_add_goldenRatio_zpow_two_mul` and
  `Papers.arxiv_2403_07878.neg_one_zpow_add_goldenConj_zpow_two_mul`: quadratic Lucas identities.
* `Papers.arxiv_2403_07878.intLucas_add_sub_mul_goldenRatio_zpow`,
  `Papers.arxiv_2403_07878.intLucas_add_sub_mul_goldenConj_zpow`,
  `Papers.arxiv_2403_07878.intFib_add_sub_mul_goldenRatio_zpow`, and
  `Papers.arxiv_2403_07878.intFib_add_sub_mul_goldenConj_zpow`:
  Hoggatt--Bicknell shift identities.
* `Papers.arxiv_2403_07878.dattoli_identity_one`, `dattoli_identity_two`,
  `dattoli_identity_three`, and `dattoli_sum_relation` (together with `*_homog` variants).
* `Papers.arxiv_2403_07878.sum_binet_fib`, `sum_binet_lucas`: finite-sum Binet recombination.

## Source correspondence

From Robert Frontczak (`arXiv:2403.07878v1`):
* Section 1 (Binet forms): `coe_intLucas_eq`, `goldenRatio_zpow_neg`, `goldenConj_zpow_neg`.
* Section 1, Eq. (1): `dattoli_identity_one`, `dattoli_identity_one_homog`.
* Section 1, Eq. (2): `dattoli_identity_two`, `dattoli_identity_two_homog`.
* Section 1, Eq. (3): `dattoli_identity_three`, `dattoli_identity_three_homog`.
* Section 1, Lemma 1 (Eq. (4)): `neg_one_zpow_add_goldenRatio_zpow_two_mul`,
  `neg_one_zpow_add_goldenConj_zpow_two_mul`.
* Section 1, Lemma 2 (Eqs. (5)–(8)): `intLucas_add_sub_mul_goldenRatio_zpow`,
  `intLucas_add_sub_mul_goldenConj_zpow`, `intFib_add_sub_mul_goldenRatio_zpow`,
  `intFib_add_sub_mul_goldenConj_zpow`.
* Section 4, Eq. (39) (Dattoli sum relation): `dattoli_sum_relation`,
  `dattoli_sum_relation_homog`.
-/

@[expose] public section

namespace Papers.arxiv_2403_07878

/-! ### Binet formulas and golden-ratio identities -/

section GoldenBinet

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := by positivity

private lemma goldenRatio_inv_eq : Real.goldenRatio⁻¹ = -Real.goldenConj :=
  Real.inv_goldenRatio

private lemma goldenConj_inv_eq : Real.goldenConj⁻¹ = -Real.goldenRatio :=
  Real.inv_goldenConj

/-- Reciprocal zpow identity: `φ ^ (-m) = (-1) ^ m * ψ ^ m` for all `m : ℤ`. -/
theorem goldenRatio_zpow_neg (m : ℤ) :
    Real.goldenRatio ^ (-m) = (-1 : ℝ) ^ m * Real.goldenConj ^ m := by
  rw [zpow_neg, ← inv_zpow, goldenRatio_inv_eq, neg_eq_neg_one_mul, mul_zpow]

/-- Reciprocal zpow identity: `ψ ^ (-m) = (-1) ^ m * φ ^ m` for all `m : ℤ`. -/
theorem goldenConj_zpow_neg (m : ℤ) :
    Real.goldenConj ^ (-m) = (-1 : ℝ) ^ m * Real.goldenRatio ^ m := by
  rw [zpow_neg, ← inv_zpow, goldenConj_inv_eq, neg_eq_neg_one_mul, mul_zpow]

/-- **Binet's formula** for bilateral integer Lucas numbers: `(Int.lucas n : ℝ) = φ ^ n + ψ ^ n`
for all `n : ℤ`. -/
theorem coe_intLucas_eq (n : ℤ) :
    (Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have hlin : (Int.lucas n : ℝ) = (Int.fib (n - 1) : ℝ) + (Int.fib (n + 1) : ℝ) := by
    exact_mod_cast Int.lucas_eq_fib_sub_one_add_fib_add_one n
  rw [hlin, Real.coe_intFib_eq, Real.coe_intFib_eq]
  have hp : Real.goldenRatio ^ (n - 1) + Real.goldenRatio ^ (n + 1) =
      Real.goldenRatio ^ n * Real.sqrt 5 := by
    rw [sub_eq_add_neg, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenRatio_ne_zero,
      zpow_neg_one, zpow_one, Real.inv_goldenRatio]
    have hdiff : -Real.goldenConj + Real.goldenRatio = Real.sqrt 5 := by
      linarith [Real.goldenRatio_sub_goldenConj]
    calc
      Real.goldenRatio ^ n * (-Real.goldenConj) + Real.goldenRatio ^ n * Real.goldenRatio
        = Real.goldenRatio ^ n * (-Real.goldenConj + Real.goldenRatio) := by ring
      _ = Real.goldenRatio ^ n * Real.sqrt 5 := by rw [hdiff]
  have hq : Real.goldenConj ^ (n - 1) + Real.goldenConj ^ (n + 1) =
      -(Real.goldenConj ^ n * Real.sqrt 5) := by
    rw [sub_eq_add_neg, zpow_add₀ Real.goldenConj_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
      zpow_neg_one, zpow_one, Real.inv_goldenConj]
    have hdiff : -Real.goldenRatio + Real.goldenConj = -Real.sqrt 5 := by
      linarith [Real.goldenRatio_sub_goldenConj]
    calc
      Real.goldenConj ^ n * (-Real.goldenRatio) + Real.goldenConj ^ n * Real.goldenConj
        = Real.goldenConj ^ n * (-Real.goldenRatio + Real.goldenConj) := by ring
      _ = -(Real.goldenConj ^ n * Real.sqrt 5) := by rw [hdiff]; ring
  calc
    (Real.goldenRatio ^ (n - 1) - Real.goldenConj ^ (n - 1)) / Real.sqrt 5 +
        (Real.goldenRatio ^ (n + 1) - Real.goldenConj ^ (n + 1)) / Real.sqrt 5
      = ((Real.goldenRatio ^ (n - 1) + Real.goldenRatio ^ (n + 1)) -
          (Real.goldenConj ^ (n - 1) + Real.goldenConj ^ (n + 1))) / Real.sqrt 5 := by ring
    _ = (Real.goldenRatio ^ n * Real.sqrt 5 - -(Real.goldenConj ^ n * Real.sqrt 5)) /
          Real.sqrt 5 := by rw [hp, hq]
    _ = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
          field_simp [sqrt5_ne_zero]
          ring

/-- Quadratic golden-ratio Lucas identity `(-1)^s + φ^{2s} = φ^s L_s` for all `s : ℤ`. -/
theorem neg_one_zpow_add_goldenRatio_zpow_two_mul (s : ℤ) :
    (-1 : ℝ) ^ s + Real.goldenRatio ^ (2 * s) = Real.goldenRatio ^ s * (Int.lucas s : ℝ) := by
  have hprod : (-1 : ℝ) ^ s = Real.goldenRatio ^ s * Real.goldenConj ^ s := by
    rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]
  rw [hprod, two_mul, zpow_add₀ Real.goldenRatio_ne_zero, coe_intLucas_eq]
  ring

/-- Quadratic golden-conjugate Lucas identity `(-1)^s + ψ^{2s} = ψ^s L_s` for all `s : ℤ`. -/
theorem neg_one_zpow_add_goldenConj_zpow_two_mul (s : ℤ) :
    (-1 : ℝ) ^ s + Real.goldenConj ^ (2 * s) = Real.goldenConj ^ s * (Int.lucas s : ℝ) := by
  have hprod : (-1 : ℝ) ^ s = Real.goldenConj ^ s * Real.goldenRatio ^ s := by
    rw [← mul_zpow, Real.goldenConj_mul_goldenRatio]
  rw [hprod, two_mul, zpow_add₀ Real.goldenConj_ne_zero, coe_intLucas_eq]
  ring

/-- First Hoggatt--Bicknell Lucas shift identity:
`L_{r + s} - L_r φ^s = -ψ^r F_s √5` for all `r, s : ℤ`. -/
theorem intLucas_add_sub_mul_goldenRatio_zpow (r s : ℤ) :
    (Int.lucas (r + s) : ℝ) - (Int.lucas r : ℝ) * Real.goldenRatio ^ s =
      -(Real.goldenConj ^ r) * (Int.fib s : ℝ) * Real.sqrt 5 := by
  rw [coe_intLucas_eq, coe_intLucas_eq, Real.coe_intFib_eq,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  field_simp [sqrt5_ne_zero]
  ring

/-- Second Hoggatt--Bicknell Lucas shift identity:
`L_{r + s} - L_r ψ^s = φ^r F_s √5` for all `r, s : ℤ`. -/
theorem intLucas_add_sub_mul_goldenConj_zpow (r s : ℤ) :
    (Int.lucas (r + s) : ℝ) - (Int.lucas r : ℝ) * Real.goldenConj ^ s =
      Real.goldenRatio ^ r * (Int.fib s : ℝ) * Real.sqrt 5 := by
  rw [coe_intLucas_eq, coe_intLucas_eq, Real.coe_intFib_eq,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  field_simp [sqrt5_ne_zero]
  ring

/-- Third Hoggatt--Bicknell Fibonacci shift identity:
`F_{r + s} - F_r φ^s = ψ^r F_s` for all `r, s : ℤ`. -/
theorem intFib_add_sub_mul_goldenRatio_zpow (r s : ℤ) :
    (Int.fib (r + s) : ℝ) - (Int.fib r : ℝ) * Real.goldenRatio ^ s =
      Real.goldenConj ^ r * (Int.fib s : ℝ) := by
  rw [Real.coe_intFib_eq, Real.coe_intFib_eq, Real.coe_intFib_eq,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  ring

/-- Fourth Hoggatt--Bicknell Fibonacci shift identity:
`F_{r + s} - F_r ψ^s = φ^r F_s` for all `r, s : ℤ`. -/
theorem intFib_add_sub_mul_goldenConj_zpow (r s : ℤ) :
    (Int.fib (r + s) : ℝ) - (Int.fib r : ℝ) * Real.goldenConj ^ s =
      Real.goldenRatio ^ r * (Int.fib s : ℝ) := by
  rw [Real.coe_intFib_eq, Real.coe_intFib_eq, Real.coe_intFib_eq,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  ring

/-! ### Golden-pair symmetric wrappers and finite-sum Binet recombination -/

/-- For `(a, b) = (φ, ψ)` or `(ψ, φ)`, `a ≠ 0` and `b ≠ 0`. -/
lemma goldenPair_ne_zero {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio)) : a ≠ 0 ∧ b ≠ 0 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Real.goldenRatio_ne_zero, Real.goldenConj_ne_zero⟩
  · exact ⟨Real.goldenConj_ne_zero, Real.goldenRatio_ne_zero⟩

/-- For `(a, b) = (φ, ψ)` or `(ψ, φ)`, `a * b = -1`. -/
lemma goldenPair_mul {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio)) : a * b = -1 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Real.goldenRatio_mul_goldenConj
  · exact Real.goldenConj_mul_goldenRatio

/-- For `(a, b) = (φ, ψ)` or `(ψ, φ)`, `b ^ m = (-1) ^ m * a ^ (-m)` for all `m : ℤ`. -/
lemma goldenPair_zpow_symm {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio)) (m : ℤ) :
    b ^ m = (-1 : ℝ) ^ m * a ^ (-m) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := goldenRatio_zpow_neg m
    have hm1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    calc
      Real.goldenConj ^ m = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * Real.goldenConj ^ m := by
        rw [hm1, one_mul]
      _ = (-1 : ℝ) ^ m * Real.goldenRatio ^ (-m) := by rw [mul_assoc, ← h]
  · have h := goldenConj_zpow_neg m
    have hm1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    calc
      Real.goldenRatio ^ m = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * Real.goldenRatio ^ m := by
        rw [hm1, one_mul]
      _ = (-1 : ℝ) ^ m * Real.goldenConj ^ (-m) := by rw [mul_assoc, ← h]

/-- Symmetric Hoggatt Fibonacci identity for any golden pair `(a, b)`:
`F_{r + s} - F_r * a^s = b^r * F_s`. -/
lemma goldenPair_intFib_shift {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio)) (r s : ℤ) :
    (Int.fib (r + s) : ℝ) - (Int.fib r : ℝ) * a ^ s = b ^ r * (Int.fib s : ℝ) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact intFib_add_sub_mul_goldenRatio_zpow r s
  · exact intFib_add_sub_mul_goldenConj_zpow r s

/-- Symmetric quadratic Lucas identity for any golden pair `(a, b)`:
`(-1)^s + a^{2s} = a^s * L_s`. -/
lemma goldenPair_neg_one_add_zpow_two_mul {a b : ℝ}
    (hab : (a = Real.goldenRatio ∧ b = Real.goldenConj) ∨
      (a = Real.goldenConj ∧ b = Real.goldenRatio)) (s : ℤ) :
    (-1 : ℝ) ^ s + a ^ (2 * s) = a ^ s * (Int.lucas s : ℝ) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact neg_one_zpow_add_goldenRatio_zpow_two_mul s
  · exact neg_one_zpow_add_goldenConj_zpow_two_mul s

/-- Finite-sum Binet recombination for `Int.fib`: subtracting the `ψ`-sum from the `φ`-sum
and dividing by `√5` gives the Fibonacci-weighted sum. -/
theorem sum_binet_fib {n : ℕ} (c : ℕ → ℝ) (idx : ℕ → ℤ) :
    (∑ k ∈ Finset.range (n + 1), c k * Real.goldenRatio ^ idx k -
        ∑ k ∈ Finset.range (n + 1), c k * Real.goldenConj ^ idx k) / Real.sqrt 5 =
      ∑ k ∈ Finset.range (n + 1), c k * (Int.fib (idx k) : ℝ) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.coe_intFib_eq]
  ring

/-- Finite-sum Binet recombination for `Int.lucas`: adding the `φ`-sum and `ψ`-sum
gives the Lucas-weighted sum. -/
theorem sum_binet_lucas {n : ℕ} (c : ℕ → ℝ) (idx : ℕ → ℤ) :
    ∑ k ∈ Finset.range (n + 1), c k * Real.goldenRatio ^ idx k +
        ∑ k ∈ Finset.range (n + 1), c k * Real.goldenConj ^ idx k =
      ∑ k ∈ Finset.range (n + 1), c k * (Int.lucas (idx k) : ℝ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_intLucas_eq]
  ring

/-- Negative-one integer-power exponentiation helper: `(-1 : ℝ) ^ (a + b) = (-1) ^ a * (-1) ^ b`. -/
lemma neg_one_zpow_add (a b : ℤ) :
    (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b :=
  zpow_add₀ (by norm_num) a b

/-- Negative-one integer-power cancellation: `(-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1`. -/
lemma neg_one_zpow_mul_self (a : ℤ) : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
  rw [← neg_one_zpow_add, ← two_mul, zpow_mul]
  norm_num

/-- Negative-one parity helper: `(-1 : ℝ) ^ (2 * a) = 1`. -/
lemma neg_one_zpow_two_mul (a : ℤ) : (-1 : ℝ) ^ (2 * a) = 1 := by
  rw [zpow_mul]
  norm_num

end GoldenBinet

/-! ### Dattoli--Licciardi--Pidatella polynomial identities -/

section Dattoli

private lemma cast_add_one_ne_zero {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (m : K) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero m

private lemma cast_add_two_ne_zero {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (m : K) + 2 ≠ 0 := by
  exact_mod_cast (by omega : m + 2 ≠ 0)

private lemma choose_div_succ {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    (n.choose k : K) / ((k : K) + 1) = ((n + 1).choose (k + 1) : K) / ((n : K) + 1) := by
  have hk : (k : K) + 1 ≠ 0 := cast_add_one_ne_zero k
  have hn : (n : K) + 1 ≠ 0 := cast_add_one_ne_zero n
  rw [div_eq_div_iff hk hn]
  have h : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq n k
  have h' : ((n : K) + 1) * (n.choose k : K) =
      ((n + 1).choose (k + 1) : K) * ((k : K) + 1) := by
    exact_mod_cast h
  linear_combination h'

private lemma choose_div_succ_mul_add_two {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    (n.choose k : K) / (((k : K) + 1) * ((k : K) + 2)) =
      ((n + 2).choose (k + 2) : K) / (((n : K) + 1) * ((n : K) + 2)) := by
  have hk1 : (k : K) + 1 ≠ 0 := cast_add_one_ne_zero k
  have hk2 : (k : K) + 2 ≠ 0 := cast_add_two_ne_zero k
  have hn1 : (n : K) + 1 ≠ 0 := cast_add_one_ne_zero n
  have hn2 : (n : K) + 2 ≠ 0 := cast_add_two_ne_zero n
  rw [div_eq_div_iff (mul_ne_zero hk1 hk2) (mul_ne_zero hn1 hn2)]
  have h1 : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq n k
  have h2 : (n + 2) * (n + 1).choose (k + 1) = (n + 2).choose (k + 2) * (k + 2) :=
    Nat.add_one_mul_choose_eq (n + 1) (k + 1)
  have h1' : ((n : K) + 1) * (n.choose k : K) =
      ((n + 1).choose (k + 1) : K) * ((k : K) + 1) := by
    exact_mod_cast h1
  have h2' : ((n : K) + 2) * ((n + 1).choose (k + 1) : K) =
      ((n + 2).choose (k + 2) : K) * ((k : K) + 2) := by
    exact_mod_cast h2
  calc
    (n.choose k : K) * (((n : K) + 1) * ((n : K) + 2))
      = (((n : K) + 1) * (n.choose k : K)) * ((n : K) + 2) := by ring
    _ = ((n + 1).choose (k + 1) : K) * ((k : K) + 1) * ((n : K) + 2) := by rw [h1']
    _ = (((n : K) + 2) * ((n + 1).choose (k + 1) : K)) * ((k : K) + 1) := by ring
    _ = ((n + 2).choose (k + 2) : K) * ((k : K) + 2) * ((k : K) + 1) := by rw [h2']
    _ = ((n + 2).choose (k + 2) : K) * (((k : K) + 1) * ((k : K) + 2)) := by ring

/-- Homogenized first Dattoli polynomial identity over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/(k+1) z^{k+1} (y+z)^{n-k} = ((y+z)^{n+1} - y^{n+1}) / (n+1)`. -/
theorem dattoli_identity_one_homog {K : Type*} [Field K] [CharZero K] (z y : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k / ((k : K) + 1) * z ^ (k + 1) * (y + z) ^ (n - k) =
      ((y + z) ^ (n + 1) - y ^ (n + 1)) / ((n : K) + 1) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (-1 : K) ^ k / ((k : K) + 1) * z ^ (k + 1) * (y + z) ^ (n - k) =
        -(((n + 1).choose (k + 1) : K) * (-z) ^ (k + 1) * (y + z) ^ ((n + 1) - (k + 1))) /
          ((n : K) + 1) := by
    intro k _
    have hch := choose_div_succ (K := K) n k
    have hpow : (-z) ^ (k + 1) = -((-1 : K) ^ k * z ^ (k + 1)) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ]
      ring
    rw [Nat.succ_sub_succ, mul_div_right_comm, hch, hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_neg_distrib]
  have hbin : ((-z) + (y + z)) ^ (n + 1) =
      ∑ j ∈ Finset.range (n + 2),
        (-z) ^ j * (y + z) ^ (n + 1 - j) * ((n + 1).choose j : K) :=
    add_pow (-z) (y + z) (n + 1)
  have hy : ((-z) + (y + z)) ^ (n + 1) = y ^ (n + 1) := by ring
  rw [hy, Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at hbin
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : K) * (-z) ^ (k + 1) * (y + z) ^ (n + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (n + 1),
          (-z) ^ (k + 1) * (y + z) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : K) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  linear_combination hbin

/-- First Dattoli polynomial identity over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/(k+1) x^{k+1} (1+x)^{n-k} = ((1+x)^{n+1} - 1) / (n+1)`. -/
theorem dattoli_identity_one {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (1 / ((k : K) + 1)) *
          x ^ (k + 1) * (1 + x) ^ (n - k) =
      ((1 + x) ^ (n + 1) - 1) / ((n : K) + 1) := by
  have h := dattoli_identity_one_homog x (1 : K) n
  simp only [one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Homogenized third Dattoli polynomial identity over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/((k+1)(k+2)) z^{k+2} (y+z)^{n-k} =
((n+1) z (y+z)^{n+1} - y (y+z)^{n+1} + y^{n+2}) / ((n+1)(n+2))`. -/
theorem dattoli_identity_three_homog {K : Type*} [Field K] [CharZero K] (z y : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k / (((k : K) + 1) * ((k : K) + 2)) *
          z ^ (k + 2) * (y + z) ^ (n - k) =
      (((n : K) + 1) * z * (y + z) ^ (n + 1) - y * (y + z) ^ (n + 1) + y ^ (n + 2)) /
        (((n : K) + 1) * ((n : K) + 2)) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (-1 : K) ^ k / (((k : K) + 1) * ((k : K) + 2)) *
          z ^ (k + 2) * (y + z) ^ (n - k) =
        (((n + 2).choose (k + 2) : K) * (-z) ^ (k + 2) * (y + z) ^ ((n + 2) - (k + 2))) /
          (((n : K) + 1) * ((n : K) + 2)) := by
    intro k _
    have hch := choose_div_succ_mul_add_two (K := K) n k
    have hpow : (-z) ^ (k + 2) = (-1 : K) ^ k * z ^ (k + 2) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_add]
      norm_num
    rw [show n + 2 - (k + 2) = n - k by omega, mul_div_right_comm, hch, hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hbin : ((-z) + (y + z)) ^ (n + 2) =
      ∑ j ∈ Finset.range (n + 3),
        (-z) ^ j * (y + z) ^ (n + 2 - j) * ((n + 2).choose j : K) :=
    add_pow (-z) (y + z) (n + 2)
  have hy : ((-z) + (y + z)) ^ (n + 2) = y ^ (n + 2) := by ring
  rw [hy, Finset.sum_range_succ', Finset.sum_range_succ'] at hbin
  simp only [zero_add, pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul, mul_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat] at hbin
  have hsub : (n + 2) - 1 = n + 1 := by omega
  rw [hsub] at hbin
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((n + 2).choose (k + 2) : K) * (-z) ^ (k + 2) * (y + z) ^ (n + 2 - (k + 2)) =
        ∑ k ∈ Finset.range (n + 1),
          (-z) ^ (k + 1 + 1) * (y + z) ^ (n + 2 - (k + 1 + 1)) *
            ((n + 2).choose (k + 1 + 1) : K) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  linear_combination -hbin

/-- Third Dattoli polynomial identity over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/((k+1)(k+2)) x^{k+2} (1+x)^{n-k} =
((n+1) x (1+x)^{n+1} - (1+x)^{n+1} + 1) / ((n+1)(n+2))`. -/
theorem dattoli_identity_three {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (1 / (((k : K) + 1) * ((k : K) + 2))) *
          x ^ (k + 2) * (1 + x) ^ (n - k) =
      (((n : K) + 1) * x * (1 + x) ^ (n + 1) - (1 + x) ^ (n + 1) + 1) /
        (((n : K) + 1) * ((n : K) + 2)) := by
  have h := dattoli_identity_three_homog x (1 : K) n
  simp only [one_mul, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Homogenized second Dattoli polynomial identity over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/(k+2) z^{k+2} (y+z)^{n-k} =
((y+z)^{n+2} - (n+2) z y^{n+1} - y^{n+2}) / ((n+1)(n+2))`. -/
theorem dattoli_identity_two_homog {K : Type*} [Field K] [CharZero K] (z y : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k / ((k : K) + 2) * z ^ (k + 2) * (y + z) ^ (n - k) =
      ((y + z) ^ (n + 2) - ((n : K) + 2) * z * y ^ (n + 1) - y ^ (n + 2)) /
        (((n : K) + 1) * ((n : K) + 2)) := by
  have h1 := dattoli_identity_one_homog z y n
  have h3 := dattoli_identity_three_homog z y n
  have hdiff : z * ((y + z) ^ (n + 1) - y ^ (n + 1)) / ((n : K) + 1) -
      (((n : K) + 1) * z * (y + z) ^ (n + 1) - y * (y + z) ^ (n + 1) + y ^ (n + 2)) /
        (((n : K) + 1) * ((n : K) + 2)) =
      ((y + z) ^ (n + 2) - ((n : K) + 2) * z * y ^ (n + 1) - y ^ (n + 2)) /
        (((n : K) + 1) * ((n : K) + 2)) := by
    have hn1 : (n : K) + 1 ≠ 0 := cast_add_one_ne_zero n
    have hn2 : (n : K) + 2 ≠ 0 := cast_add_two_ne_zero n
    field_simp [hn1, hn2]
    ring
  rw [← hdiff]
  have hz1 : z * (((y + z) ^ (n + 1) - y ^ (n + 1)) / ((n : K) + 1)) =
      z * ((y + z) ^ (n + 1) - y ^ (n + 1)) / ((n : K) + 1) := by ring
  rw [← hz1, ← h1, ← h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : (k : K) + 1 ≠ 0 := cast_add_one_ne_zero k
  have hk2 : (k : K) + 2 ≠ 0 := cast_add_two_ne_zero k
  field_simp [hk1, hk2]
  rw [pow_succ z (k + 1)]
  ring

/-- Second Dattoli polynomial identity over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/(k+2) x^{k+2} (1+x)^{n-k} =
((1+x)^{n+2} - (n+2) x - 1) / ((n+1)(n+2))`. -/
theorem dattoli_identity_two {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (1 / ((k : K) + 2)) *
          x ^ (k + 2) * (1 + x) ^ (n - k) =
      ((1 + x) ^ (n + 2) - ((n : K) + 2) * x - 1) / (((n : K) + 1) * ((n : K) + 2)) := by
  have h := dattoli_identity_two_homog x (1 : K) n
  simp only [one_pow, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Homogenized Dattoli sum relation over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/(k+2) z^k (y+z)^{n-k} = ∑_{k=0}^n C(n,k) z^k y^{n-k} / ((k+1)(k+2))`. -/
theorem dattoli_sum_relation_homog {K : Type*} [Field K] [CharZero K] (z y : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k / ((k : K) + 2) * z ^ k * (y + z) ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (z ^ k * y ^ (n - k) / (((k : K) + 1) * ((k : K) + 2))) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hL : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k / ((k : K) + 2) * (0 : K) ^ k * (y + 0) ^ (n - k) =
        y ^ n / 2 := by
      rw [Finset.sum_eq_single 0]
      · simp [div_eq_inv_mul]
      · intro k _ hk0
        simp [zero_pow hk0]
      · simp
    have hR : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * ((0 : K) ^ k * y ^ (n - k) / (((k : K) + 1) * ((k : K) + 2))) =
        y ^ n / 2 := by
      rw [Finset.sum_eq_single 0]
      · simp [div_eq_inv_mul]
      · intro k _ hk0
        simp [zero_pow hk0]
      · simp
    rw [hL, hR]
  · refine mul_left_cancel₀ (pow_ne_zero 2 hz) ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    have hL : ∑ k ∈ Finset.range (n + 1),
        z ^ 2 * ((n.choose k : K) * (-1 : K) ^ k / ((k : K) + 2) *
          z ^ k * (y + z) ^ (n - k)) =
        ((y + z) ^ (n + 2) - ((n : K) + 2) * z * y ^ (n + 1) - y ^ (n + 2)) /
          (((n : K) + 1) * ((n : K) + 2)) := by
      rw [← dattoli_identity_two_homog z y n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add z k 2]
      ring
    have hR : ∑ k ∈ Finset.range (n + 1),
        z ^ 2 * ((n.choose k : K) * (z ^ k * y ^ (n - k) / (((k : K) + 1) * ((k : K) + 2)))) =
        ((y + z) ^ (n + 2) - ((n : K) + 2) * z * y ^ (n + 1) - y ^ (n + 2)) /
          (((n : K) + 1) * ((n : K) + 2)) := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          z ^ 2 * ((n.choose k : K) * (z ^ k * y ^ (n - k) / (((k : K) + 1) * ((k : K) + 2)))) =
            (z ^ (k + 2) * y ^ (n + 2 - (k + 2)) * ((n + 2).choose (k + 2) : K)) /
              (((n : K) + 1) * ((n : K) + 2)) := by
        intro k _
        have hch := choose_div_succ_mul_add_two (K := K) n k
        rw [show n + 2 - (k + 2) = n - k by omega, pow_add z k 2]
        calc
          z ^ 2 * ((n.choose k : K) * (z ^ k * y ^ (n - k) / (((k : K) + 1) * ((k : K) + 2))))
            = ((n.choose k : K) / (((k : K) + 1) * ((k : K) + 2))) *
                (z ^ k * z ^ 2 * y ^ (n - k)) := by ring
          _ = (((n + 2).choose (k + 2) : K) / (((n : K) + 1) * ((n : K) + 2))) *
                (z ^ k * z ^ 2 * y ^ (n - k)) := by rw [hch]
          _ = z ^ k * z ^ 2 * y ^ (n - k) * ((n + 2).choose (k + 2) : K) /
                (((n : K) + 1) * ((n : K) + 2)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      congr 1
      have hbin : (y + z) ^ (n + 2) =
          ∑ j ∈ Finset.range (n + 3), z ^ j * y ^ (n + 2 - j) * ((n + 2).choose j : K) := by
        rw [add_comm y z]
        exact add_pow z y (n + 2)
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hbin
      simp only [zero_add, pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul, mul_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat] at hbin
      have hsub : (n + 2) - 1 = n + 1 := by omega
      rw [hsub] at hbin
      have hsum :
          ∑ k ∈ Finset.range (n + 1),
              z ^ (k + 2) * y ^ (n + 2 - (k + 2)) * ((n + 2).choose (k + 2) : K) =
            ∑ k ∈ Finset.range (n + 1),
              z ^ (k + 1 + 1) * y ^ (n + 2 - (k + 1 + 1)) * ((n + 2).choose (k + 1 + 1) : K) :=
        rfl
      rw [hsum]
      linear_combination -hbin
    rw [hL, hR]

/-- Dattoli sum relation over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k) (-1)^k/(k+2) x^k (1+x)^{n-k} = ∑_{k=0}^n C(n,k) x^k/((k+1)(k+2))`. -/
theorem dattoli_sum_relation {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (1 / ((k : K) + 2)) * x ^ k * (1 + x) ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (x ^ k / (((k : K) + 1) * ((k : K) + 2))) := by
  have h := dattoli_sum_relation_homog x (1 : K) n
  simp only [one_pow, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unalternated Dattoli binomial sum over any characteristic-zero field `K`:
`∑_{k=0}^n C(n,k)/(k+1) x^{k+1} = ((1+x)^{n+1} - 1) / (n+1)`. -/
theorem sum_choose_div_succ_mul_pow {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (x ^ (k + 1) / ((k : K) + 1)) =
      ((1 + x) ^ (n + 1) - 1) / ((n : K) + 1) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (x ^ (k + 1) / ((k : K) + 1)) =
        (x ^ (k + 1) * (1 : K) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : K)) /
          ((n : K) + 1) := by
    intro k _
    have hch := choose_div_succ (K := K) n k
    rw [one_pow, mul_one]
    calc
      (n.choose k : K) * (x ^ (k + 1) / ((k : K) + 1))
        = ((n.choose k : K) / ((k : K) + 1)) * x ^ (k + 1) := by ring
      _ = (((n + 1).choose (k + 1) : K) / ((n : K) + 1)) * x ^ (k + 1) := by rw [hch]
      _ = x ^ (k + 1) * ((n + 1).choose (k + 1) : K) / ((n : K) + 1) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hbin : (1 + x) ^ (n + 1) =
      ∑ j ∈ Finset.range (n + 2), x ^ j * (1 : K) ^ (n + 1 - j) * ((n + 1).choose j : K) := by
    rw [add_comm 1 x]
    exact add_pow x 1 (n + 1)
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
  have hsum :
      ∑ k ∈ Finset.range (n + 1), x ^ (k + 1) * 1 ^ (n + 1 - (k + 1)) *
          ((n + 1).choose (k + 1) : K) =
        ∑ k ∈ Finset.range (n + 1), x ^ (k + 1) * ((n + 1).choose (k + 1) : K) := by
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hsum]
  linear_combination -hbin

end Dattoli

end Papers.arxiv_2403_07878
