module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "On other two
   representations of the C-recursive integer sequences by terms in modular arithmetic",
   arXiv:2406.06436, https://arxiv.org/abs/2406.06436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06436.LowDegreeDeg2

/-!
# Section 9.2 Examples: Degree-2 Sequences with Positive Free Coefficient (First Four Sequences)

This module formalizes the explicit remainder–quotient and remainder–remainder arithmetic term
formulas in the first part of Section 9.2 of `arXiv:2406.06436` for degree-`2` sequences with
positive terms and positive trailing recurrence coefficient (`α₂ > 0`), together with exact
counterexamples and sharp repairs for the three overclaimed remainder–remainder index bounds:

* **Non-negative integers** (`n ↦ n`, OEIS A001477, `PropFormulaNaturals`) with `b = 4` and `b = 2`;
* **All-twos sequence** (`n ↦ 2`, OEIS A007395) with `b = 5` and `b = 2`;
* **Mersenne numbers** (`n ↦ 2 ^ n - 1`, OEIS A000225, `PropFormulaMersenne`) with `b = 6` and
  `b = 4`;
* **Sequence `2 ^ n + 1`** (OEIS A000051) with `b = 7`.

## Main declarations

* `isHomogRecurrence_id_nat`, `nat_modDiv_four`, `floor_nat_modDiv_four`,
  `counterexample_nat_modMod_two_at_two`, `counterexample_nat_modMod_two_at_four`,
  `nat_modMod_two`: recurrence, remainder–quotient formula, counterexamples at `n = 2, 4`, and
  sharp `n = 3 ∨ 5 ≤ n` remainder–remainder formula for `n ↦ n`.
* `isHomogRecurrence_const_two`, `constTwo_modDiv_five`, `floor_constTwo_modDiv_five`,
  `constTwo_modMod_two`: recurrence and modular formulas for the all-twos sequence.
* `isHomogRecurrence_mersenne`, `mersenne_modDiv_six`, `floor_mersenne_modDiv_six`,
  `counterexample_mersenne_modMod_four_even`, `real_counterexample_mersenne_modMod_four_even`,
  `mersenne_modMod_four_odd`, `real_mersenne_modMod_four_odd`: recurrence, remainder–quotient
  formula, universal even counterexample (`n ≥ 2`, `n % 2 = 0`), and sharp odd repair
  (`n ≥ 2`, `n % 2 = 1`) for Mersenne numbers.
* `isHomogRecurrence_twoPowAddOne`, `twoPowAddOne_modDiv_seven`,
  `floor_twoPowAddOne_modDiv_seven`, `counterexample_twoPowAddOne_modMod_seven_at_two`,
  `real_counterexample_twoPowAddOne_modMod_seven_at_two`, `twoPowAddOne_modMod_seven`,
  `real_twoPowAddOne_modMod_seven`: recurrence, remainder–quotient formula, counterexample at
  `n = 2`, and sharp `n = 1 ∨ 3 ≤ n` remainder–remainder formula for `2 ^ n + 1`.

## Source correspondence

* Section 9.2 (`arXiv:2406.06436`, lines 512–544): `PropFormulaNaturals`, the all-twos
  proposition, `PropFormulaMersenne`, and the `2 ^ n + 1` proposition.

## Formalization notes

* `PropFormulaNaturals` (`b = 2` remainder–remainder): claimed for `n ≥ 2`, but evaluates to
  `3 ≠ 2` at `n = 2` and `5 ≠ 4` at `n = 4`; repaired sharply to `n = 3 ∨ 5 ≤ n`.
* `PropFormulaMersenne` (`b = 4` remainder–remainder): claimed for `n ≥ 2`, but evaluates to
  `2 ^ n ≠ 2 ^ n - 1` for every even `n ≥ 2`; repaired sharply to `2 ≤ n` with `n % 2 = 1`.
* `2 ^ n + 1` (`b = 7` remainder–remainder): claimed for `n ≥ 1`, but evaluates to `6 ≠ 5` at
  `n = 2`; repaired sharply to `n = 1 ∨ 3 ≤ n`.
-/

public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial

section Helpers

private lemma pow_two_mul_int (b : ℤ) (n : ℕ) : (b ^ n) ^ 2 = b ^ (2 * n) := by
  rw [← pow_mul, mul_comm n 2]

private lemma pow_sq_int (b : ℤ) (n : ℕ) : (b ^ n) ^ n = b ^ (n ^ 2) := by
  rw [← pow_mul, sq]

private lemma pow_mul_succ_int (b : ℤ) (n : ℕ) : (b ^ n) ^ (n + 1) = b ^ (n * (n + 1)) := by
  rw [← pow_mul]

private lemma pow_two_mul_eq_mul (b : ℤ) (n : ℕ) : b ^ (2 * n) = b ^ n * b ^ n := by
  rw [← pow_two_mul_int, sq]

private lemma deg2_rem_sum_one (α₁ α₂ : ℤ) (s : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    ∑ i ∈ Finset.range 1, (remPoly 2 ![α₁, α₂] s k).coeff i * x ^ i = α₂ * s k := by
  rw [Finset.sum_range_one, pow_zero, mul_one, coeff_remPoly_zero (by decide : 0 < 2)]
  rfl

private lemma deg2_rem_eval (α₁ α₂ : ℤ) {s : ℕ → ℤ} (hs : IsHomogRecurrence 2 ![α₁, α₂] s)
    {k : ℕ} (hk : 1 ≤ k) (x : ℤ) :
    (remPoly 2 ![α₁, α₂] s k).eval x = -(s (k + 1)) * x + α₂ * s k := by
  rw [remPoly_two α₁ α₂ hs hk]
  simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X]
  ring

private lemma deg2_modDiv_of_bounds {α₁ α₂ : ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] s) {n : ℕ} (hn : 2 ≤ n) (corr x : ℤ)
    (hr0 : 0 ≤ corr - α₂ * s (n - 1)) (hrx : corr - α₂ * s (n - 1) < x)
    (hM0 : 0 ≤ corr + s n * x - α₂ * s (n - 1))
    (hMB : corr + s n * x - α₂ * s (n - 1) < x ^ 2 + α₁ * x + α₂) :
    ((corr + x ^ n * (s 0 * x + (α₁ * s 0 + s 1))) % (x ^ 2 + α₁ * x + α₂)) / x = s n := by
  have hk : 1 ≤ n - 1 := by omega
  have hnk : n - 1 + 1 = n := by omega
  have hev : (remPoly 2 ![α₁, α₂] s (n - 1)).eval x = -(s n) * x + α₂ * s (n - 1) := by
    rw [deg2_rem_eval α₁ α₂ hs hk, hnk]
  have hmod := modDiv_eq_of_bounds (by decide : 2 ≤ 2) ![α₁, α₂] hs hk corr x
    (by rw [deg2_rem_sum_one]; exact hr0)
    (by rw [deg2_rem_sum_one, pow_one]; exact hrx)
    (by rw [hev]; linarith)
    (by rw [hev, eval_recurrencePoly_two]; linarith)
  rw [hnk, pow_one, eval_numPoly_two, eval_recurrencePoly_two] at hmod
  exact hmod

private lemma deg2_modMod_of_bounds {α₁ α₂ : ℤ} (hα₂ : 0 < α₂) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] s) {n : ℕ} (hn : 1 ≤ n) (q₀ x : ℤ)
    (hsn0 : 0 ≤ s n) (hskx : α₂ * s n < x)
    (hM0 : 0 ≤ x * q₀ - s (n + 1) * x + α₂ * s n)
    (hMB : x * q₀ - s (n + 1) * x + α₂ * s n < x ^ 2 + α₁ * x + α₂) :
    (((x * q₀ - x ^ (n + 1) * (s 0 * x + (α₁ * s 0 + s 1))) %
        (x ^ 2 + α₁ * x + α₂)) % x) / α₂ = s n := by
  have hα : (![α₁, α₂] : Fin 2 → ℤ) ⟨1, by decide⟩ = α₂ := rfl
  have hsign : Int.sign α₂ = 1 := Int.sign_eq_one_of_pos hα₂
  have habs : |α₂| = α₂ := abs_of_pos hα₂
  have hev : (remPoly 2 ![α₁, α₂] s n).eval x = -(s (n + 1)) * x + α₂ * s n :=
    deg2_rem_eval α₁ α₂ hs hn x
  have hmod := modMod_eq_of_bounds (by decide : 2 ≤ 2) ![α₁, α₂]
    (by rw [hα]; exact hα₂.ne') hs hn q₀ x hsn0
    (by rw [hα, habs]; exact hskx)
    (by rw [hα, hsign, one_mul, hev]; linarith)
    (by rw [hα, hsign, one_mul, hev, eval_recurrencePoly_two]; linarith)
  rw [hα, hsign, habs, one_mul, eval_numPoly_two, eval_recurrencePoly_two] at hmod
  exact hmod

private lemma real_deg2_modMod_of_bounds {α₁ α₂ : ℤ} (hα₂ : 0 < α₂) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] s) {n : ℕ} (hn : 1 ≤ n) (q₀ x : ℤ)
    (hsn0 : 0 ≤ s n) (hskx : α₂ * s n < x)
    (hM0 : 0 ≤ x * q₀ - s (n + 1) * x + α₂ * s n)
    (hMB : x * q₀ - s (n + 1) * x + α₂ * s n < x ^ 2 + α₁ * x + α₂) :
    1 / (α₂ : ℝ) *
        ((((x * q₀ - x ^ (n + 1) * (s 0 * x + (α₁ * s 0 + s 1))) %
            (x ^ 2 + α₁ * x + α₂)) % x : ℤ) : ℝ) = (s n : ℝ) := by
  have hα : (![α₁, α₂] : Fin 2 → ℤ) ⟨1, by decide⟩ = α₂ := rfl
  have hsign : Int.sign α₂ = 1 := Int.sign_eq_one_of_pos hα₂
  have habs : |α₂| = α₂ := abs_of_pos hα₂
  have habsR : |(α₂ : ℝ)| = (α₂ : ℝ) := abs_of_pos (Int.cast_pos.mpr hα₂)
  have hev : (remPoly 2 ![α₁, α₂] s n).eval x = -(s (n + 1)) * x + α₂ * s n :=
    deg2_rem_eval α₁ α₂ hs hn x
  have hmod := real_modMod_eq_of_bounds (by decide : 2 ≤ 2) ![α₁, α₂]
    (by rw [hα]; exact hα₂.ne') hs hn q₀ x hsn0
    (by rw [hα, habs]; exact hskx)
    (by rw [hα, hsign, one_mul, hev]; linarith)
    (by rw [hα, hsign, one_mul, hev, eval_recurrencePoly_two]; linarith)
  rw [hα, hsign, habsR, one_mul, eval_numPoly_two, eval_recurrencePoly_two] at hmod
  exact hmod

end Helpers

section Naturals

/-- The sequence `n ↦ (n : ℤ)` satisfies `s (n + 2) - 2 * s (n + 1) + s n = 0`. -/
theorem isHomogRecurrence_id_nat :
    IsHomogRecurrence 2 ![-2, 1] (fun n ↦ (n : ℤ)) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  push_cast
  ring

private lemma nat_le_four_pow_div_two {n : ℕ} (hn : 1 ≤ n) : n ≤ 4 ^ (n / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => norm_num
  | more k ih0 _ =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hk0 := ih0 hk
      have hpow : 4 ^ ((k + 2) / 2) = 4 * 4 ^ (k / 2) := by
        rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']
      omega

private lemma nat_add_three_le_four_pow {n : ℕ} (hn : 2 ≤ n) : n + 3 ≤ 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ']; omega

/-- **`PropFormulaNaturals` (remainder–quotient):** for all `n ≥ 1`,
`((4 ^ ⌊n / 2⌋ + 4 ^ (n ^ 2)) % (4 ^ (2 * n) - 2 * 4 ^ n + 1)) / 4 ^ n = n`. -/
theorem nat_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    (((4 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + (4 : ℤ) ^ (n ^ 2)) %
        ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n + 1)) / (4 : ℤ) ^ n = (n : ℤ) := by
  rw [natFloor_div_two_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have h4_div_lt : (4 : ℤ) ^ (n / 2) < (4 : ℤ) ^ n :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have hn_le_4div : (n : ℤ) ≤ (4 : ℤ) ^ (n / 2) := by
      exact_mod_cast nat_le_four_pow_div_two hn
    have hn3_le_4n : (n : ℤ) + 3 ≤ (4 : ℤ) ^ n := by
      exact_mod_cast nat_add_three_le_four_pow hn2
    have h4p : (0 : ℤ) ≤ (4 : ℤ) ^ n := by positivity
    have h4n_mul : (0 : ℤ) ≤ (n : ℤ) * (4 : ℤ) ^ n := by positivity
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hmod := deg2_modDiv_of_bounds isHomogRecurrence_id_nat hn2
      ((4 : ℤ) ^ (n / 2)) ((4 : ℤ) ^ n)
      (by omega) (by omega) (by linarith)
      (by rw [sq, hcast]; nlinarith)
    have hnum : (4 : ℤ) ^ (n / 2) + ((4 : ℤ) ^ n) ^ n * ((((0 : ℕ) : ℤ)) * (4 : ℤ) ^ n +
        (-2 * (((0 : ℕ) : ℤ)) + (((1 : ℕ) : ℤ)))) = (4 : ℤ) ^ (n / 2) + (4 : ℤ) ^ (n ^ 2) := by
      rw [pow_sq_int]; norm_num
    have hden : ((4 : ℤ) ^ n) ^ 2 + (-2) * (4 : ℤ) ^ n + 1 =
        (4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n + 1 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-floor form of `nat_modDiv_four`. -/
theorem floor_nat_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    ⌊((((4 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + (4 : ℤ) ^ (n ^ 2)) %
        ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n + 1) : ℤ) : ℝ) / ((4 : ℝ) ^ n)⌋ = (n : ℤ) := by
  have h4 : ((4 : ℝ) ^ n) = (((4 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [h4, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]
  exact nat_modDiv_four hn

/-- Counterexample at `n = 2` to the `b = 2` remainder–remainder claim in
`PropFormulaNaturals`: the left-hand side evaluates to `3 ≠ 2`. -/
theorem counterexample_nat_modMod_two_at_two :
    (((2 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - (2 : ℤ) ^ (2 ^ 2 + 2)) %
        ((2 : ℤ) ^ (2 * 2) - 2 * (2 : ℤ) ^ 2 + 1)) % (2 : ℤ) ^ 2 = 3 ∧
      (((2 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - (2 : ℤ) ^ (2 ^ 2 + 2)) %
        ((2 : ℤ) ^ (2 * 2) - 2 * (2 : ℤ) ^ 2 + 1)) % (2 : ℤ) ^ 2 ≠ (2 : ℤ) := by
  norm_num [natCeil_div_two_eq]

/-- Counterexample at `n = 4` to the `b = 2` remainder–remainder claim in
`PropFormulaNaturals`: the left-hand side evaluates to `5 ≠ 4`. -/
theorem counterexample_nat_modMod_two_at_four :
    (((2 : ℤ) ^ (4 + Nat.ceil ((4 : ℝ) / 2)) - (2 : ℤ) ^ (4 ^ 2 + 4)) %
        ((2 : ℤ) ^ (2 * 4) - 2 * (2 : ℤ) ^ 4 + 1)) % (2 : ℤ) ^ 4 = 5 ∧
      (((2 : ℤ) ^ (4 + Nat.ceil ((4 : ℝ) / 2)) - (2 : ℤ) ^ (4 ^ 2 + 4)) %
        ((2 : ℤ) ^ (2 * 4) - 2 * (2 : ℤ) ^ 4 + 1)) % (2 : ℤ) ^ 4 ≠ (4 : ℤ) := by
  norm_num [natCeil_div_two_eq]

private lemma nat_add_one_le_two_pow_succ_div_two {n : ℕ} (hn : 5 ≤ n) :
    n + 1 ≤ 2 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more k ih0 _ =>
    rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk
    · norm_num
    · norm_num
    · have hk0 := ih0 hk
      have hpow : 2 ^ ((k + 2 + 1) / 2) = 2 * 2 ^ ((k + 1) / 2) := by
        rw [show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 by omega, pow_succ']
      omega

/-- Sharp repaired `b = 2` remainder–remainder formula for `n ↦ n`: valid for `n = 3` and
all `n ≥ 5`. -/
theorem nat_modMod_two {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    (((2 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (2 : ℤ) ^ (n ^ 2 + n)) %
        ((2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n + 1)) % (2 : ℤ) ^ n = (n : ℤ) := by
  rw [natCeil_div_two_eq]
  rcases hn with rfl | hn5
  · norm_num
  · have hn_lt : (n : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    have hceil_ge : (n : ℤ) + 1 ≤ (2 : ℤ) ^ ((n + 1) / 2) := by
      exact_mod_cast nat_add_one_le_two_pow_succ_div_two hn5
    have hceil_le : (2 : ℤ) ^ ((n + 1) / 2) ≤ (2 : ℤ) ^ (n - 2) :=
      pow_le_pow_right₀ (by decide) (by omega)
    have h2n_eq : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
      conv_lhs => rw [show n = n - 2 + 2 by omega, pow_add]
      ring
    have h2n_ge : (32 : ℤ) ≤ (2 : ℤ) ^ n := by
      calc (32 : ℤ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hn5
    have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
    have h1 : ((n : ℤ) + 1) * (2 : ℤ) ^ n ≤ (2 : ℤ) ^ ((n + 1) / 2) * (2 : ℤ) ^ n :=
      mul_le_mul_of_nonneg_right hceil_ge h2p
    have h2 : 4 * ((2 : ℤ) ^ n * (2 : ℤ) ^ ((n + 1) / 2)) ≤ (2 : ℤ) ^ n * (2 : ℤ) ^ n := by
      nlinarith
    have hmod := deg2_modMod_of_bounds (by decide : (0 : ℤ) < 1) isHomogRecurrence_id_nat
      (by omega : 1 ≤ n) ((2 : ℤ) ^ ((n + 1) / 2)) ((2 : ℤ) ^ n) (by omega)
      (by linarith)
      (by push_cast; linarith)
      (by push_cast; rw [sq]; nlinarith)
    have hnum : (2 : ℤ) ^ n * (2 : ℤ) ^ ((n + 1) / 2) -
        ((2 : ℤ) ^ n) ^ (n + 1) * ((((0 : ℕ) : ℤ)) * (2 : ℤ) ^ n +
          (-2 * (((0 : ℕ) : ℤ)) + (((1 : ℕ) : ℤ)))) =
        (2 : ℤ) ^ (n + (n + 1) / 2) - (2 : ℤ) ^ (n ^ 2 + n) := by
      rw [← pow_add, pow_mul_succ_int, show n * (n + 1) = n ^ 2 + n by ring]
      norm_num
    have hden : ((2 : ℤ) ^ n) ^ 2 + (-2) * (2 : ℤ) ^ n + 1 =
        (2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n + 1 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden, Int.ediv_one] at hmod
    exact hmod

end Naturals

section ConstTwo

/-- The constant sequence `n ↦ 2` satisfies `s (n + 2) - 2 * s (n + 1) + s n = 0`. -/
theorem isHomogRecurrence_const_two :
    IsHomogRecurrence 2 ![-2, 1] (fun _ ↦ (2 : ℤ)) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  ring

/-- Remainder–quotient representation for the all-twos sequence (`arXiv:2406.06436`, Section 9.2):
for all `n ≥ 1`,
`((5 ^ ⌈n / 2⌉ + 2 * 5 ^ (n ^ 2 + n) - 2 * 5 ^ (n ^ 2)) %`
`  (5 ^ (2 * n) - 2 * 5 ^ n + 1)) / 5 ^ n = 2`. -/
theorem constTwo_modDiv_five {n : ℕ} (hn : 1 ≤ n) :
    (((5 : ℤ) ^ Nat.ceil ((n : ℝ) / 2) + 2 * (5 : ℤ) ^ (n ^ 2 + n) -
        2 * (5 : ℤ) ^ (n ^ 2)) %
        ((5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n + 1)) / (5 : ℤ) ^ n = 2 := by
  rw [natCeil_div_two_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have h5_ge5 : (5 : ℤ) ≤ (5 : ℤ) ^ ((n + 1) / 2) := by
      calc (5 : ℤ) = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ ((n + 1) / 2) := pow_le_pow_right₀ (by decide) (by omega)
    have h5_lt : (5 : ℤ) ^ ((n + 1) / 2) < (5 : ℤ) ^ n :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have h5n_ge25 : (25 : ℤ) ≤ (5 : ℤ) ^ n := by
      calc (25 : ℤ) = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ n := pow_le_pow_right₀ (by decide) hn2
    have hmod := deg2_modDiv_of_bounds isHomogRecurrence_const_two hn2
      ((5 : ℤ) ^ ((n + 1) / 2)) ((5 : ℤ) ^ n)
      (by omega) (by omega) (by linarith)
      (by rw [sq]; nlinarith)
    have hnum : (5 : ℤ) ^ ((n + 1) / 2) + ((5 : ℤ) ^ n) ^ n *
        ((2 : ℤ) * (5 : ℤ) ^ n + (-2 * (2 : ℤ) + (2 : ℤ))) =
        (5 : ℤ) ^ ((n + 1) / 2) + 2 * (5 : ℤ) ^ (n ^ 2 + n) - 2 * (5 : ℤ) ^ (n ^ 2) := by
      rw [pow_sq_int, pow_add]; ring
    have hden : ((5 : ℤ) ^ n) ^ 2 + (-2) * (5 : ℤ) ^ n + 1 =
        (5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n + 1 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-floor form of `constTwo_modDiv_five`. -/
theorem floor_constTwo_modDiv_five {n : ℕ} (hn : 1 ≤ n) :
    ⌊((((5 : ℤ) ^ Nat.ceil ((n : ℝ) / 2) + 2 * (5 : ℤ) ^ (n ^ 2 + n) -
        2 * (5 : ℤ) ^ (n ^ 2)) %
        ((5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n + 1) : ℤ) : ℝ) / ((5 : ℝ) ^ n)⌋ = 2 := by
  have h5 : ((5 : ℝ) ^ n) = (((5 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [h5, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]
  exact constTwo_modDiv_five hn

/-- Remainder–remainder representation for the all-twos sequence (`arXiv:2406.06436`, Section 9.2):
for all `n ≥ 2`,
`((2 ^ (n + ⌊n / 2⌋) - 2 * 2 ^ (n ^ 2 + 2 * n) + 2 * 2 ^ (n ^ 2 + n)) %`
`  (2 ^ (2 * n) - 2 * 2 ^ n + 1)) % 2 ^ n = 2`. -/
theorem constTwo_modMod_two {n : ℕ} (hn : 2 ≤ n) :
    (((2 : ℤ) ^ (n + Nat.floor ((n : ℝ) / 2)) - 2 * (2 : ℤ) ^ (n ^ 2 + 2 * n) +
        2 * (2 : ℤ) ^ (n ^ 2 + n)) %
        ((2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n + 1)) % (2 : ℤ) ^ n = 2 := by
  rw [natFloor_div_two_eq]
  have h2n_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ n := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hn
  have h2div_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (n / 2) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n / 2) := pow_le_pow_right₀ (by decide) (by omega)
  have h2div_le : 2 * (2 : ℤ) ^ (n / 2) ≤ (2 : ℤ) ^ n := by
    have hle : (2 : ℤ) ^ (n / 2) ≤ (2 : ℤ) ^ (n - 1) :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    linarith
  have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
  have hmod := deg2_modMod_of_bounds (by decide : (0 : ℤ) < 1) isHomogRecurrence_const_two
    (by omega : 1 ≤ n) ((2 : ℤ) ^ (n / 2)) ((2 : ℤ) ^ n) (by decide)
    (by omega) (by nlinarith)
    (by rw [sq]; nlinarith)
  have hnum : (2 : ℤ) ^ n * (2 : ℤ) ^ (n / 2) -
      ((2 : ℤ) ^ n) ^ (n + 1) * ((2 : ℤ) * (2 : ℤ) ^ n + (-2 * (2 : ℤ) + (2 : ℤ))) =
      (2 : ℤ) ^ (n + n / 2) - 2 * (2 : ℤ) ^ (n ^ 2 + 2 * n) + 2 * (2 : ℤ) ^ (n ^ 2 + n) := by
    have he1 : n ^ 2 + 2 * n = n * (n + 1) + n := by ring
    have he2 : n ^ 2 + n = n * (n + 1) := by ring
    rw [← pow_add, pow_mul_succ_int, he1, he2, pow_add]
    ring
  have hden : ((2 : ℤ) ^ n) ^ 2 + (-2) * (2 : ℤ) ^ n + 1 =
      (2 : ℤ) ^ (2 * n) - 2 * (2 : ℤ) ^ n + 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden, Int.ediv_one] at hmod
  exact hmod

end ConstTwo

section Mersenne

/-- The Mersenne sequence `n ↦ 2 ^ n - 1` satisfies `s (n + 2) - 3 * s (n + 1) + 2 * s n = 0`. -/
theorem isHomogRecurrence_mersenne :
    IsHomogRecurrence 2 ![-3, 2] (fun n ↦ ((2 ^ n - 1 : ℕ) : ℤ)) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  rw [Int.ofNat_sub Nat.one_le_two_pow, Int.ofNat_sub Nat.one_le_two_pow,
    Int.ofNat_sub Nat.one_le_two_pow]
  push_cast
  ring

private lemma isHomogRecurrence_mersenne_int :
    IsHomogRecurrence 2 ![-3, 2] (fun n ↦ (2 : ℤ) ^ n - 1) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  ring

private lemma two_pow_le_six_pow_div_two {n : ℕ} (hn : 4 ≤ n) : 2 ^ n ≤ 6 ^ (n / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more k ih0 _ =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk
    · norm_num
    · norm_num
    · have hk0 := ih0 hk
      have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have hpow6 : 6 ^ ((k + 2) / 2) = 6 * 6 ^ (k / 2) := by
        rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']
      omega

private lemma two_pow_add_three_le_six_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ^ n + 3 ≤ (6 : ℤ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h6 : (6 : ℤ) ^ (k + 1) = 6 * (6 : ℤ) ^ k := by rw [pow_succ']
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
    have h2nn : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
    omega

/-- **`PropFormulaMersenne` (remainder–quotient):** for all `n ≥ 1`,
`((6 ^ ⌊n / 2⌋ + 6 ^ (n ^ 2)) % (6 ^ (2 * n) - 3 * 6 ^ n + 2)) / 6 ^ n = 2 ^ n - 1`. -/
theorem mersenne_modDiv_six {n : ℕ} (hn : 1 ≤ n) :
    (((6 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + (6 : ℤ) ^ (n ^ 2)) %
        ((6 : ℤ) ^ (2 * n) - 3 * (6 : ℤ) ^ n + 2)) / (6 : ℤ) ^ n = (2 : ℤ) ^ n - 1 := by
  rw [natFloor_div_two_eq]
  rcases (by omega : n < 4 ∨ 4 ≤ n) with hn4 | hn4
  · interval_cases n <;> norm_num
  · have hc0_eq : 2 * ((2 : ℤ) ^ (n - 1) - 1) = (2 : ℤ) ^ n - 2 := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      ring
    have h2_le_6div : (2 : ℤ) ^ n ≤ (6 : ℤ) ^ (n / 2) := by
      exact_mod_cast two_pow_le_six_pow_div_two hn4
    have h6_div_lt : (6 : ℤ) ^ (n / 2) < (6 : ℤ) ^ n :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have h2_3_le_6n : (2 : ℤ) ^ n + 3 ≤ (6 : ℤ) ^ n := two_pow_add_three_le_six_pow hn
    have h2_ge16 : (16 : ℤ) ≤ (2 : ℤ) ^ n := by
      calc (16 : ℤ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hn4
    have h6p : (0 : ℤ) ≤ (6 : ℤ) ^ n := by positivity
    have hmod := deg2_modDiv_of_bounds isHomogRecurrence_mersenne_int (by omega : 2 ≤ n)
      ((6 : ℤ) ^ (n / 2)) ((6 : ℤ) ^ n)
      (by rw [hc0_eq]; omega)
      (by rw [hc0_eq]; omega)
      (by rw [hc0_eq]; nlinarith)
      (by rw [hc0_eq, sq]; nlinarith)
    have hnum : (6 : ℤ) ^ (n / 2) + ((6 : ℤ) ^ n) ^ n *
        (((2 : ℤ) ^ 0 - 1) * (6 : ℤ) ^ n + (-3 * ((2 : ℤ) ^ 0 - 1) + ((2 : ℤ) ^ 1 - 1))) =
        (6 : ℤ) ^ (n / 2) + (6 : ℤ) ^ (n ^ 2) := by
      rw [pow_sq_int]; ring
    have hden : ((6 : ℤ) ^ n) ^ 2 + (-3) * (6 : ℤ) ^ n + 2 =
        (6 : ℤ) ^ (2 * n) - 3 * (6 : ℤ) ^ n + 2 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-floor form of `mersenne_modDiv_six`. -/
theorem floor_mersenne_modDiv_six {n : ℕ} (hn : 1 ≤ n) :
    ⌊((((6 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + (6 : ℤ) ^ (n ^ 2)) %
        ((6 : ℤ) ^ (2 * n) - 3 * (6 : ℤ) ^ n + 2) : ℤ) : ℝ) / ((6 : ℝ) ^ n)⌋ =
      (2 : ℤ) ^ n - 1 := by
  have h6 : ((6 : ℝ) ^ n) = (((6 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [h6, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]
  exact mersenne_modDiv_six hn

private lemma mersenne_four_even_rem {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
        ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n = (2 : ℤ) ^ (n + 1) := by
  rw [natCeil_div_two_eq]
  have h4ceil : (4 : ℤ) ^ ((n + 1) / 2) = (2 : ℤ) ^ n := by
    rw [show (n + 1) / 2 = n / 2 by omega]
    calc (4 : ℤ) ^ (n / 2) = ((2 : ℤ) ^ 2) ^ (n / 2) := by norm_num
      _ = (2 : ℤ) ^ (2 * (n / 2)) := by rw [← pow_mul]
      _ = (2 : ℤ) ^ n := by rw [show 2 * (n / 2) = n by omega]
  let s : ℕ → ℤ := fun m ↦ (2 : ℤ) ^ m - 1
  have hmod := emod_recurrencePoly_sub_eq (by decide : 2 ≤ 2) isHomogRecurrence_mersenne_int
    (by omega : 1 ≤ n) ((4 : ℤ) ^ n * (4 : ℤ) ^ ((n + 1) / 2)) 1 ((4 : ℤ) ^ n)
  rw [eval_numPoly_two, eval_recurrencePoly_two, pow_two_mul_int, pow_mul_succ_int, ← pow_add]
    at hmod
  have hnum : (4 : ℤ) ^ (n + (n + 1) / 2) -
      1 * ((4 : ℤ) ^ (n * (n + 1)) * (s 0 * (4 : ℤ) ^ n + (-3 * s 0 + s 1))) =
      (4 : ℤ) ^ (n + (n + 1) / 2) - (4 : ℤ) ^ (n ^ 2 + n) := by
    rw [show n * (n + 1) = n ^ 2 + n by ring]
    simp [s]
  have hden : (4 : ℤ) ^ (2 * n) + (-3) * (4 : ℤ) ^ n + 2 =
      (4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2 := by ring
  rw [hnum, hden] at hmod
  have hev : (remPoly 2 ![-3, 2] s n).eval ((4 : ℤ) ^ n) =
      -((2 : ℤ) ^ (n + 1) - 1) * (4 : ℤ) ^ n + (2 * (2 : ℤ) ^ n - 2) := by
    rw [deg2_rem_eval (-3) 2 isHomogRecurrence_mersenne_int (by omega)]
    ring
  set B : ℤ := (4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2
  set M' : ℤ :=
    (4 : ℤ) ^ (n + (n + 1) / 2) + 1 * (remPoly 2 ![-3, 2] s n).eval ((4 : ℤ) ^ n) + B * 1
  have hM'_eq : M' = ((4 : ℤ) ^ n - ((2 : ℤ) ^ n + 2)) * (4 : ℤ) ^ n + (2 : ℤ) ^ (n + 1) := by
    dsimp [M', B]
    rw [pow_add, h4ceil, hev, pow_succ]
    ring
  have h2n_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ n := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hn
  have h4_eq : (4 : ℤ) ^ n = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [← mul_pow]; norm_num
  have hdiff : (2 : ℤ) ^ n + 2 ≤ (4 : ℤ) ^ n := by nlinarith
  have h4p : (0 : ℤ) ≤ (4 : ℤ) ^ n := by positivity
  have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ (n + 1) := by positivity
  have hM'_nonneg : 0 ≤ M' := by rw [hM'_eq]; nlinarith
  have hM'_lt : M' < B := by
    have hsub : B - M' = ((2 : ℤ) ^ n - 1) * (4 : ℤ) ^ n - (2 * (2 : ℤ) ^ n - 2) := by
      dsimp [M', B]
      rw [pow_add, h4ceil, hev, pow_succ]
      ring
    nlinarith
  have hmod2 : ((4 : ℤ) ^ (n + (n + 1) / 2) - (4 : ℤ) ^ (n ^ 2 + n)) % B = M' := by
    calc ((4 : ℤ) ^ (n + (n + 1) / 2) - (4 : ℤ) ^ (n ^ 2 + n)) % B
        = ((4 : ℤ) ^ (n + (n + 1) / 2) + 1 * (remPoly 2 ![-3, 2] s n).eval ((4 : ℤ) ^ n)) % B :=
          hmod
      _ = M' % B := by dsimp [M']; rw [Int.add_mul_emod_self_left]
      _ = M' := Int.emod_eq_of_lt hM'_nonneg hM'_lt
  rw [hmod2, hM'_eq, add_comm _ ((2 : ℤ) ^ (n + 1)), mul_comm ((4 : ℤ) ^ n - _),
    Int.add_mul_emod_self_left]
  refine Int.emod_eq_of_lt h2p ?_
  rw [pow_succ, h4_eq]
  nlinarith

/-- Universal even counterexample to the `b = 4` remainder–remainder claim in
`PropFormulaMersenne`: for every even `n ≥ 2`, the integer expression evaluates to
`2 ^ n ≠ 2 ^ n - 1`. -/
theorem counterexample_mersenne_modMod_four_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    ((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
        ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n) / 2 = (2 : ℤ) ^ n ∧
      ((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
        ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n) / 2 ≠ (2 : ℤ) ^ n - 1 := by
  have hrem := mersenne_four_even_rem hn heven
  have hval : ((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
      ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n) / 2 = (2 : ℤ) ^ n := by
    rw [hrem, pow_succ']; omega
  exact ⟨hval, by omega⟩

/-- Real-division version of `counterexample_mersenne_modMod_four_even`. -/
theorem real_counterexample_mersenne_modMod_four_even {n : ℕ} (hn : 2 ≤ n)
    (heven : n % 2 = 0) :
    1 / (2 : ℝ) *
        (((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
            ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n : ℤ) : ℝ) =
        (2 : ℝ) ^ n ∧
      1 / (2 : ℝ) *
        (((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
            ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n : ℤ) : ℝ) ≠
        ((2 ^ n - 1 : ℕ) : ℝ) := by
  have hrem := mersenne_four_even_rem hn heven
  have hval : 1 / (2 : ℝ) *
      (((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
          ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n : ℤ) : ℝ) =
      (2 : ℝ) ^ n := by
    rw [hrem]
    push_cast
    rw [pow_succ']
    ring
  refine ⟨hval, ?_⟩
  rw [hval, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  linarith

private lemma mersenne_four_odd_bounds {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    2 * ((2 : ℤ) ^ n - 1) < (4 : ℤ) ^ n ∧
    0 ≤ (4 : ℤ) ^ n * (4 : ℤ) ^ ((n + 1) / 2) - ((2 : ℤ) ^ (n + 1) - 1) * (4 : ℤ) ^ n +
      2 * ((2 : ℤ) ^ n - 1) ∧
    (4 : ℤ) ^ n * (4 : ℤ) ^ ((n + 1) / 2) - ((2 : ℤ) ^ (n + 1) - 1) * (4 : ℤ) ^ n +
      2 * ((2 : ℤ) ^ n - 1) < (4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2 := by
  have hn3 : 3 ≤ n := by omega
  have h4ceil : (4 : ℤ) ^ ((n + 1) / 2) = (2 : ℤ) ^ (n + 1) := by
    rw [show (n + 1) / 2 = n / 2 + 1 by omega, pow_succ']
    have h4 : (4 : ℤ) ^ (n / 2) = (2 : ℤ) ^ (2 * (n / 2)) := by
      calc (4 : ℤ) ^ (n / 2) = ((2 : ℤ) ^ 2) ^ (n / 2) := by norm_num
        _ = (2 : ℤ) ^ (2 * (n / 2)) := by rw [← pow_mul]
    rw [h4, show n + 1 = 2 * (n / 2) + 2 by omega, pow_add]
    ring
  have h4_eq : (4 : ℤ) ^ n = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [← mul_pow]; norm_num
  have h2_ge8 : (8 : ℤ) ≤ (2 : ℤ) ^ n := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hn3
  have h4_ge64 : (64 : ℤ) ≤ (4 : ℤ) ^ n := by
    calc (64 : ℤ) = 4 ^ 3 := by norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by decide) hn3
  rw [h4ceil, pow_two_mul_eq_mul, pow_succ]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Sharp odd repaired `b = 4` remainder–remainder formula for Mersenne numbers (`arXiv:2406.06436`,
Section 9.2): valid for every odd `n ≥ 2`. -/
theorem mersenne_modMod_four_odd {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    ((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
        ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n) / 2 = (2 : ℤ) ^ n - 1 := by
  rw [natCeil_div_two_eq]
  obtain ⟨hskx, hM0, hMB⟩ := mersenne_four_odd_bounds hn hodd
  have hmod := deg2_modMod_of_bounds (by decide : (0 : ℤ) < 2) isHomogRecurrence_mersenne_int
    (by omega : 1 ≤ n) ((4 : ℤ) ^ ((n + 1) / 2)) ((4 : ℤ) ^ n)
    (by have : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide); omega)
    hskx hM0 (by rw [pow_two_mul_int]; exact hMB)
  have hnum : (4 : ℤ) ^ n * (4 : ℤ) ^ ((n + 1) / 2) - ((4 : ℤ) ^ n) ^ (n + 1) *
      (((2 : ℤ) ^ 0 - 1) * (4 : ℤ) ^ n + (-3 * ((2 : ℤ) ^ 0 - 1) + ((2 : ℤ) ^ 1 - 1))) =
      (4 : ℤ) ^ (n + (n + 1) / 2) - (4 : ℤ) ^ (n ^ 2 + n) := by
    rw [← pow_add, pow_mul_succ_int, show n * (n + 1) = n ^ 2 + n by ring]; ring
  have hden : ((4 : ℤ) ^ n) ^ 2 + (-3) * (4 : ℤ) ^ n + 2 =
      (4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden] at hmod
  exact hmod

/-- Real-division version of `mersenne_modMod_four_odd`. -/
theorem real_mersenne_modMod_four_odd {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    1 / (2 : ℝ) *
        (((((4 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (4 : ℤ) ^ (n ^ 2 + n)) %
            ((4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2)) % (4 : ℤ) ^ n : ℤ) : ℝ) =
      ((2 ^ n - 1 : ℕ) : ℝ) := by
  rw [natCeil_div_two_eq]
  obtain ⟨hskx, hM0, hMB⟩ := mersenne_four_odd_bounds hn hodd
  have hmod := real_deg2_modMod_of_bounds (by decide : (0 : ℤ) < 2) isHomogRecurrence_mersenne_int
    (by omega : 1 ≤ n) ((4 : ℤ) ^ ((n + 1) / 2)) ((4 : ℤ) ^ n)
    (by have : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide); omega)
    hskx hM0 (by rw [pow_two_mul_int]; exact hMB)
  have hnum : (4 : ℤ) ^ n * (4 : ℤ) ^ ((n + 1) / 2) - ((4 : ℤ) ^ n) ^ (n + 1) *
      (((2 : ℤ) ^ 0 - 1) * (4 : ℤ) ^ n + (-3 * ((2 : ℤ) ^ 0 - 1) + ((2 : ℤ) ^ 1 - 1))) =
      (4 : ℤ) ^ (n + (n + 1) / 2) - (4 : ℤ) ^ (n ^ 2 + n) := by
    rw [← pow_add, pow_mul_succ_int, show n * (n + 1) = n ^ 2 + n by ring]; ring
  have hden : ((4 : ℤ) ^ n) ^ 2 + (-3) * (4 : ℤ) ^ n + 2 =
      (4 : ℤ) ^ (2 * n) - 3 * (4 : ℤ) ^ n + 2 := by
    rw [pow_two_mul_int]; ring
  have hcast : (((2 : ℤ) ^ n - 1 : ℤ) : ℝ) = ((2 ^ n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  rw [hnum, hden, hcast] at hmod
  simpa using hmod

end Mersenne

section TwoPowAddOne

/-- The sequence `n ↦ 2 ^ n + 1` satisfies `s (n + 2) - 3 * s (n + 1) + 2 * s n = 0`. -/
theorem isHomogRecurrence_twoPowAddOne :
    IsHomogRecurrence 2 ![-3, 2] (fun n ↦ (2 : ℤ) ^ n + 1) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  ring

private lemma two_pow_add_two_le_seven_pow_succ_div_two {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n + 2 ≤ 7 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more k ih0 _ =>
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk
    · norm_num
    · norm_num
    · have hk0 := ih0 hk
      have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have hpow7 : 7 ^ ((k + 2 + 1) / 2) = 7 * 7 ^ ((k + 1) / 2) := by
        rw [show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 by omega, pow_succ']
      omega

private lemma two_pow_add_five_le_seven_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ^ n + 5 ≤ (7 : ℤ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h7 : (7 : ℤ) ^ (k + 1) = 7 * (7 : ℤ) ^ k := by rw [pow_succ']
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
    have h2nn : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
    omega

/-- Remainder–quotient representation for `2 ^ n + 1` (`arXiv:2406.06436`, Section 9.2): for all
`n ≥ 1`,
`((7 ^ ⌈n / 2⌉ + 2 * 7 ^ (n ^ 2 + n) - 3 * 7 ^ (n ^ 2)) %`
`  (7 ^ (2 * n) - 3 * 7 ^ n + 2)) / 7 ^ n = 2 ^ n + 1`. -/
theorem twoPowAddOne_modDiv_seven {n : ℕ} (hn : 1 ≤ n) :
    (((7 : ℤ) ^ Nat.ceil ((n : ℝ) / 2) + 2 * (7 : ℤ) ^ (n ^ 2 + n) -
        3 * (7 : ℤ) ^ (n ^ 2)) %
        ((7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2)) / (7 : ℤ) ^ n = (2 : ℤ) ^ n + 1 := by
  rw [natCeil_div_two_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have hc0_eq : 2 * ((2 : ℤ) ^ (n - 1) + 1) = (2 : ℤ) ^ n + 2 := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      ring
    have h_le_7div : (2 : ℤ) ^ n + 2 ≤ (7 : ℤ) ^ ((n + 1) / 2) := by
      exact_mod_cast two_pow_add_two_le_seven_pow_succ_div_two hn2
    have h7_div_lt : (7 : ℤ) ^ ((n + 1) / 2) < (7 : ℤ) ^ n :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have h2_5_le_7n : (2 : ℤ) ^ n + 5 ≤ (7 : ℤ) ^ n := two_pow_add_five_le_seven_pow hn
    have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
    have h7p : (0 : ℤ) ≤ (7 : ℤ) ^ n := by positivity
    have hmod := deg2_modDiv_of_bounds isHomogRecurrence_twoPowAddOne hn2
      ((7 : ℤ) ^ ((n + 1) / 2)) ((7 : ℤ) ^ n)
      (by rw [hc0_eq]; omega)
      (by rw [hc0_eq]; omega)
      (by rw [hc0_eq]; nlinarith)
      (by rw [hc0_eq, sq]; nlinarith)
    have hnum : (7 : ℤ) ^ ((n + 1) / 2) + ((7 : ℤ) ^ n) ^ n *
        (((2 : ℤ) ^ 0 + 1) * (7 : ℤ) ^ n + (-3 * ((2 : ℤ) ^ 0 + 1) + ((2 : ℤ) ^ 1 + 1))) =
        (7 : ℤ) ^ ((n + 1) / 2) + 2 * (7 : ℤ) ^ (n ^ 2 + n) - 3 * (7 : ℤ) ^ (n ^ 2) := by
      rw [pow_sq_int, pow_add]; ring
    have hden : ((7 : ℤ) ^ n) ^ 2 + (-3) * (7 : ℤ) ^ n + 2 =
        (7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-floor form of `twoPowAddOne_modDiv_seven`. -/
theorem floor_twoPowAddOne_modDiv_seven {n : ℕ} (hn : 1 ≤ n) :
    ⌊((((7 : ℤ) ^ Nat.ceil ((n : ℝ) / 2) + 2 * (7 : ℤ) ^ (n ^ 2 + n) -
        3 * (7 : ℤ) ^ (n ^ 2)) %
        ((7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2) : ℤ) : ℝ) / ((7 : ℝ) ^ n)⌋ =
      (2 : ℤ) ^ n + 1 := by
  have h7 : ((7 : ℝ) ^ n) = (((7 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [h7, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]
  exact twoPowAddOne_modDiv_seven hn

/-- Counterexample at `n = 2` to the `b = 7` remainder–remainder claim for `2 ^ n + 1`: the
integer expression evaluates to `6 ≠ 5`. -/
theorem counterexample_twoPowAddOne_modMod_seven_at_two :
    ((((7 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - 2 * (7 : ℤ) ^ (2 ^ 2 + 2 * 2) +
        3 * (7 : ℤ) ^ (2 ^ 2 + 2)) %
        ((7 : ℤ) ^ (2 * 2) - 3 * (7 : ℤ) ^ 2 + 2)) % (7 : ℤ) ^ 2) / 2 = 6 ∧
      ((((7 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - 2 * (7 : ℤ) ^ (2 ^ 2 + 2 * 2) +
        3 * (7 : ℤ) ^ (2 ^ 2 + 2)) %
        ((7 : ℤ) ^ (2 * 2) - 3 * (7 : ℤ) ^ 2 + 2)) % (7 : ℤ) ^ 2) / 2 ≠ (2 : ℤ) ^ 2 + 1 := by
  norm_num [natCeil_div_two_eq]

/-- Real-division version of `counterexample_twoPowAddOne_modMod_seven_at_two`: at `n = 2`, the
left-hand side evaluates to `6 ≠ 5`. -/
theorem real_counterexample_twoPowAddOne_modMod_seven_at_two :
    1 / (2 : ℝ) *
        (((((7 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - 2 * (7 : ℤ) ^ (2 ^ 2 + 2 * 2) +
            3 * (7 : ℤ) ^ (2 ^ 2 + 2)) %
            ((7 : ℤ) ^ (2 * 2) - 3 * (7 : ℤ) ^ 2 + 2)) % (7 : ℤ) ^ 2 : ℤ) : ℝ) = 6 ∧
      1 / (2 : ℝ) *
        (((((7 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - 2 * (7 : ℤ) ^ (2 ^ 2 + 2 * 2) +
            3 * (7 : ℤ) ^ (2 ^ 2 + 2)) %
            ((7 : ℤ) ^ (2 * 2) - 3 * (7 : ℤ) ^ 2 + 2)) % (7 : ℤ) ^ 2 : ℤ) : ℝ) ≠
        (2 : ℝ) ^ 2 + 1 := by
  norm_num [natCeil_div_two_eq]

private lemma two_pow_succ_add_one_le_seven_pow_succ_div_two {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n + 1) + 1 ≤ 7 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more k ih0 _ =>
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk
    · norm_num
    · norm_num
    · have hk0 := ih0 hk
      have hpow2 : 2 ^ (k + 2 + 1) = 4 * 2 ^ (k + 1) := by ring
      have hpow7 : 7 ^ ((k + 2 + 1) / 2) = 7 * 7 ^ ((k + 1) / 2) := by
        rw [show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 by omega, pow_succ']
      omega

private lemma twoPowAddOne_seven_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 * ((2 : ℤ) ^ n + 1) < (7 : ℤ) ^ n ∧
    0 ≤ (7 : ℤ) ^ n * (7 : ℤ) ^ ((n + 1) / 2) - ((2 : ℤ) ^ (n + 1) + 1) * (7 : ℤ) ^ n +
      2 * ((2 : ℤ) ^ n + 1) ∧
    (7 : ℤ) ^ n * (7 : ℤ) ^ ((n + 1) / 2) - ((2 : ℤ) ^ (n + 1) + 1) * (7 : ℤ) ^ n +
      2 * ((2 : ℤ) ^ n + 1) < (7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2 := by
  have h2_le_7div : (2 : ℤ) ^ (n + 1) + 1 ≤ (7 : ℤ) ^ ((n + 1) / 2) := by
    exact_mod_cast two_pow_succ_add_one_le_seven_pow_succ_div_two hn
  have h7div_le : 7 * (7 : ℤ) ^ ((n + 1) / 2) ≤ (7 : ℤ) ^ n := by
    have hle : (7 : ℤ) ^ ((n + 1) / 2) ≤ (7 : ℤ) ^ (n - 1) :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hpow : (7 : ℤ) ^ n = 7 * (7 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    linarith
  have h7_ge343 : (343 : ℤ) ≤ (7 : ℤ) ^ n := by
    calc (343 : ℤ) = 7 ^ 3 := by norm_num
      _ ≤ 7 ^ n := pow_le_pow_right₀ (by decide) hn
  have h7p : (0 : ℤ) ≤ (7 : ℤ) ^ n := by positivity
  have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ (n + 1) := by positivity
  have hmul : 7 * ((7 : ℤ) ^ n * (7 : ℤ) ^ ((n + 1) / 2)) ≤ (7 : ℤ) ^ n * (7 : ℤ) ^ n := by
    nlinarith
  rw [pow_two_mul_eq_mul, pow_succ] at *
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

/-- Sharp repaired `b = 7` remainder–remainder formula for `2 ^ n + 1`: valid for `n = 1` and
all `n ≥ 3`. -/
theorem twoPowAddOne_modMod_seven {n : ℕ} (hn : n = 1 ∨ 3 ≤ n) :
    ((((7 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - 2 * (7 : ℤ) ^ (n ^ 2 + 2 * n) +
        3 * (7 : ℤ) ^ (n ^ 2 + n)) %
        ((7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2)) % (7 : ℤ) ^ n) / 2 = (2 : ℤ) ^ n + 1 := by
  rw [natCeil_div_two_eq]
  rcases hn with rfl | hn3
  · norm_num
  · obtain ⟨hskx, hM0, hMB⟩ := twoPowAddOne_seven_bounds hn3
    have hmod := deg2_modMod_of_bounds (by decide : (0 : ℤ) < 2) isHomogRecurrence_twoPowAddOne
      (by omega : 1 ≤ n) ((7 : ℤ) ^ ((n + 1) / 2)) ((7 : ℤ) ^ n) (by positivity)
      hskx hM0 (by rw [pow_two_mul_int]; exact hMB)
    have hnum : (7 : ℤ) ^ n * (7 : ℤ) ^ ((n + 1) / 2) - ((7 : ℤ) ^ n) ^ (n + 1) *
        (((2 : ℤ) ^ 0 + 1) * (7 : ℤ) ^ n + (-3 * ((2 : ℤ) ^ 0 + 1) + ((2 : ℤ) ^ 1 + 1))) =
        (7 : ℤ) ^ (n + (n + 1) / 2) - 2 * (7 : ℤ) ^ (n ^ 2 + 2 * n) +
          3 * (7 : ℤ) ^ (n ^ 2 + n) := by
      have he1 : n ^ 2 + 2 * n = n * (n + 1) + n := by ring
      have he2 : n ^ 2 + n = n * (n + 1) := by ring
      rw [← pow_add, pow_mul_succ_int, he1, he2, pow_add]; ring
    have hden : ((7 : ℤ) ^ n) ^ 2 + (-3) * (7 : ℤ) ^ n + 2 =
        (7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-division form of `twoPowAddOne_modMod_seven`. -/
theorem real_twoPowAddOne_modMod_seven {n : ℕ} (hn : n = 1 ∨ 3 ≤ n) :
    1 / (2 : ℝ) *
        (((((7 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - 2 * (7 : ℤ) ^ (n ^ 2 + 2 * n) +
            3 * (7 : ℤ) ^ (n ^ 2 + n)) %
            ((7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2)) % (7 : ℤ) ^ n : ℤ) : ℝ) =
      (2 : ℝ) ^ n + 1 := by
  rw [natCeil_div_two_eq]
  rcases hn with rfl | hn3
  · norm_num
  · obtain ⟨hskx, hM0, hMB⟩ := twoPowAddOne_seven_bounds hn3
    have hmod := real_deg2_modMod_of_bounds (by decide : (0 : ℤ) < 2)
      isHomogRecurrence_twoPowAddOne (by omega : 1 ≤ n) ((7 : ℤ) ^ ((n + 1) / 2)) ((7 : ℤ) ^ n)
      (by positivity) hskx hM0 (by rw [pow_two_mul_int]; exact hMB)
    have hnum : (7 : ℤ) ^ n * (7 : ℤ) ^ ((n + 1) / 2) - ((7 : ℤ) ^ n) ^ (n + 1) *
        (((2 : ℤ) ^ 0 + 1) * (7 : ℤ) ^ n + (-3 * ((2 : ℤ) ^ 0 + 1) + ((2 : ℤ) ^ 1 + 1))) =
        (7 : ℤ) ^ (n + (n + 1) / 2) - 2 * (7 : ℤ) ^ (n ^ 2 + 2 * n) +
          3 * (7 : ℤ) ^ (n ^ 2 + n) := by
      have he1 : n ^ 2 + 2 * n = n * (n + 1) + n := by ring
      have he2 : n ^ 2 + n = n * (n + 1) := by ring
      rw [← pow_add, pow_mul_succ_int, he1, he2, pow_add]; ring
    have hden : ((7 : ℤ) ^ n) ^ 2 + (-3) * (7 : ℤ) ^ n + 2 =
        (7 : ℤ) ^ (2 * n) - 3 * (7 : ℤ) ^ n + 2 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden] at hmod
    simpa using hmod

end TwoPowAddOne

end Papers.arxiv_2406_06436

end
