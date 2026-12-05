module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "On other two
   representations of the C-recursive integer sequences by terms in modular arithmetic",
   arXiv:2406.06436, https://arxiv.org/abs/2406.06436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06436.Pell

/-!
# Section 9.2 Examples: Pell Equation `X ^ 2 - 7 * Y ^ 2 = 1` with Base `b = 256`

This module formalizes the four explicit base-`256` modular arithmetic formulas in Section 9.2 of
`arXiv:2406.06436` for the fundamental solution `(x(1), y(1)) = (8, 3)` of Pell's equation
`X ^ 2 - 7 * Y ^ 2 = 1` (`OEIS A001081` and `OEIS A001080`), together with exact counterexamples
and sharp necessary-and-sufficient (`iff`) validity domains:

* Both remainder–quotient formulas fail at `n = 0` (`8 ≠ 1 = x(0)` and `4 ≠ 0 = y(0)`) and hold
  if and only if `1 ≤ n`.
* The `x(n)` remainder–remainder formula fails at `n = 0` (`0 ≠ 1`) and at every even `n` with
  `2 ≤ n ≤ 528` (evaluating to `x(n) + 1 ≠ x(n)`), and holds if and only if `n % 2 = 1 ∨ 530 ≤ n`.
* The `y(n)` remainder–remainder formula holds trivially at `n = 0`, fails at every even `n` with
  `2 ≤ n ≤ 280` (evaluating to `y(n) + 1 ≠ y(n)`), and holds if and only if
  `n = 0 ∨ n % 2 = 1 ∨ 282 ≤ n`.

## Main declarations

* `pellSevenFund`, `isFundamental_pellSevenFund`: fundamental solution `(8, 3)` of
  `X ^ 2 - 7 * Y ^ 2 = 1`.
* `counterexample_pellSevenX_modDiv_at_zero`, `pellSevenX_modDiv_twoFiveSix`,
  `floor_pellSevenX_modDiv_twoFiveSix`, `pellSevenX_modDiv_twoFiveSix_iff`: `b = 256`
  remainder–quotient formula for `x(n)`.
* `counterexample_pellSevenX_modMod_at_zero`, `counterexample_pellSevenX_modMod_at_two`,
  `counterexample_pellSevenX_modMod_at_four`, `counterexample_pellSevenX_modMod_even`,
  `pellSevenX_modMod_twoFiveSix`, `real_pellSevenX_modMod_twoFiveSix`,
  `pellSevenX_modMod_twoFiveSix_iff`: `b = 256` remainder–remainder formula for `x(n)`.
* `counterexample_pellSevenY_modDiv_at_zero`, `pellSevenY_modDiv_twoFiveSix`,
  `floor_pellSevenY_modDiv_twoFiveSix`, `pellSevenY_modDiv_twoFiveSix_iff`: `b = 256`
  remainder–quotient formula for `y(n)`.
* `counterexample_pellSevenY_modMod_at_two`, `counterexample_pellSevenY_modMod_at_four`,
  `counterexample_pellSevenY_modMod_even`, `pellSevenY_modMod_twoFiveSix`,
  `real_pellSevenY_modMod_twoFiveSix`, `pellSevenY_modMod_twoFiveSix_iff`: `b = 256`
  remainder–remainder formula for `y(n)`.

## Source correspondence

* Section 9.2 (`arXiv:2406.06436`, lines 545–559): Pell `X ^ 2 - 7 * Y ^ 2 = 1` (`b = 256`).

## Formalization notes

* The Section 9.2 Pell proposition claims all four `b = 256` formulas for `n ≥ 0`. Both
  remainder–quotient formulas fail at `n = 0` (`8 ≠ 1` for `x(0)` and `4 ≠ 0` for `y(0)`, since
  `B(1) = -14 < 0`) and hold iff `1 ≤ n`. The `x(n)` remainder–remainder formula fails at `n = 0`
  (`0 ≠ 1`) and at every even `2 ≤ n ≤ 528` (where it evaluates to `x(n) + 1 ≠ x(n)`), holding iff
  `n % 2 = 1 ∨ 530 ≤ n`. The `y(n)` remainder–remainder formula fails at every even `2 ≤ n ≤ 280`
  (where it evaluates to `y(n) + 1 ≠ y(n)`), holding iff `n = 0 ∨ n % 2 = 1 ∨ 282 ≤ n`.
-/

public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial

section FundamentalSolution

/-- The fundamental solution `(8, 3)` of Pell's equation `X ^ 2 - 7 * Y ^ 2 = 1`. -/
@[expose] def pellSevenFund : Pell.Solution₁ 7 := Pell.Solution₁.mk 8 3 (by norm_num)

/-- Definitional formula for `pellSevenFund`. -/
theorem pellSevenFund_def : pellSevenFund = Pell.Solution₁.mk 8 3 (by norm_num) := rfl

/-- First coordinate of `pellSevenFund`. -/
@[simp, grind =]
theorem pellSevenFund_x : pellSevenFund.x = 8 := rfl

/-- Second coordinate of `pellSevenFund`. -/
@[simp, grind =]
theorem pellSevenFund_y : pellSevenFund.y = 3 := rfl

/-- `(8, 3)` is a fundamental solution of `X ^ 2 - 7 * Y ^ 2 = 1`. -/
theorem isFundamental_pellSevenFund : Pell.IsFundamental pellSevenFund := by
  refine ⟨by norm_num, by norm_num, fun {b} hb ↦ ?_⟩
  by_contra! hlt
  have hbx_le : b.x ≤ 7 := by simp only [pellSevenFund_x] at hlt; omega
  have hprop := b.prop
  have ⟨hby_lo, hby_hi⟩ : -2 ≤ b.y ∧ b.y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  interval_cases hby : b.y <;>
    first | nlinarith | (rcases le_or_gt b.x 5 with h5 | h6 <;> nlinarith) |
      (rcases le_or_gt b.x 2 with h2 | h3 <;> nlinarith)

/-- The `X`-coordinate sequence for `X ^ 2 - 7 * Y ^ 2 = 1` satisfies
`s (n + 2) - 16 * s (n + 1) + s n = 0`. -/
theorem isHomogRecurrence_pellSevenX :
    IsHomogRecurrence 2 ![-16, 1] (pellX pellSevenFund) := by
  simpa [pellSevenFund_x] using isHomogRecurrence_pellX pellSevenFund

/-- The `Y`-coordinate sequence for `X ^ 2 - 7 * Y ^ 2 = 1` satisfies
`s (n + 2) - 16 * s (n + 1) + s n = 0`. -/
theorem isHomogRecurrence_pellSevenY :
    IsHomogRecurrence 2 ![-16, 1] (pellY pellSevenFund) := by
  simpa [pellSevenFund_x] using isHomogRecurrence_pellY pellSevenFund

/-- Recurrence equation `x(n + 2) = 16 * x(n + 1) - x(n)` for `pellX pellSevenFund`. -/
@[simp, grind =]
theorem pellSevenX_add_two (n : ℕ) :
    pellX pellSevenFund (n + 2) = 16 * pellX pellSevenFund (n + 1) - pellX pellSevenFund n := by
  have h := (isHomogRecurrence_two_iff (-16) 1 (pellX pellSevenFund)).mp
    isHomogRecurrence_pellSevenX n
  linarith

/-- Recurrence equation `y(n + 2) = 16 * y(n + 1) - y(n)` for `pellY pellSevenFund`. -/
@[simp, grind =]
theorem pellSevenY_add_two (n : ℕ) :
    pellY pellSevenFund (n + 2) = 16 * pellY pellSevenFund (n + 1) - pellY pellSevenFund n := by
  have h := (isHomogRecurrence_two_iff (-16) 1 (pellY pellSevenFund)).mp
    isHomogRecurrence_pellSevenY n
  linarith

/-- Every `pellX pellSevenFund n` is strictly positive. -/
theorem pellSevenX_pos (n : ℕ) : 0 < pellX pellSevenFund n :=
  pellX_pos (by simp) n

/-- Every `pellY pellSevenFund n` is nonnegative. -/
theorem pellSevenY_nonneg (n : ℕ) : 0 ≤ pellY pellSevenFund n :=
  pellY_nonneg (by simp) (by simp) n

/-- Strict comparison `2 * y(n) < x(n)` for all `n : ℕ`. -/
theorem two_mul_pellSevenY_lt_pellSevenX (n : ℕ) :
    2 * pellY pellSevenFund n < pellX pellSevenFund n := by
  have hpell := pellX_sq_sub_mul_pellY_sq pellSevenFund n
  have hx : 0 < pellX pellSevenFund n := pellSevenX_pos n
  have hy : 0 ≤ pellY pellSevenFund n := pellSevenY_nonneg n
  nlinarith

/-- Upper bound `x(n) ≤ 8 * 16 ^ (n - 1)` for all `n ≥ 1`. -/
theorem pellSevenX_le_eight_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    pellX pellSevenFund n ≤ 8 * (16 : ℤ) ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k _ ih1 =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [pellSevenX_add_two]
    · have h1 := ih1 (by omega)
      have hx0 : 0 < pellX pellSevenFund k := pellSevenX_pos k
      have hpow : (16 : ℤ) ^ (k + 1) = 16 * (16 : ℤ) ^ k := by ring
      rw [pellSevenX_add_two, Nat.add_sub_cancel] at *
      rw [show k + 2 - 1 = k + 1 by omega]
      nlinarith

/-- Upper bound `x(n) ≤ 16 ^ n` for all `n : ℕ`. -/
theorem pellSevenX_le_sixteen_pow (n : ℕ) : pellX pellSevenFund n ≤ (16 : ℤ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := pellSevenX_le_eight_mul_pow hn
    have hpow : (16 : ℤ) ^ n = 16 * (16 : ℤ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hnn : (0 : ℤ) ≤ (16 : ℤ) ^ (n - 1) := by positivity
    linarith

end FundamentalSolution

section Helpers

private lemma pow_two_mul_int (b : ℤ) (n : ℕ) : (b ^ n) ^ 2 = b ^ (2 * n) := by
  rw [← pow_mul, mul_comm n 2]

private lemma pow_sq_int (b : ℤ) (n : ℕ) : (b ^ n) ^ n = b ^ (n ^ 2) := by
  rw [← pow_mul, sq]

private lemma pow_mul_succ_int (b : ℤ) (n : ℕ) : (b ^ n) ^ (n + 1) = b ^ (n * (n + 1)) := by
  rw [← pow_mul]

private lemma sixteen_pow_eq_twoFiveSix (m : ℕ) :
    (16 : ℤ) ^ (2 * m) = (256 : ℤ) ^ m := by
  calc
    (16 : ℤ) ^ (2 * m) = ((16 : ℤ) ^ 2) ^ m := by rw [pow_mul]
    _ = (256 : ℤ) ^ m := by norm_num

private lemma deg2_rem_sum_one_pell (s : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    ∑ i ∈ Finset.range 1, (remPoly 2 ![-16, 1] s k).coeff i * x ^ i = s k := by
  rw [Finset.sum_range_one, pow_zero, mul_one, coeff_remPoly_zero (by decide : 0 < 2)]
  simp

private lemma deg2_rem_eval_pell {s : ℕ → ℤ} (hs : IsHomogRecurrence 2 ![-16, 1] s)
    {k : ℕ} (hk : 1 ≤ k) (x : ℤ) :
    (remPoly 2 ![-16, 1] s k).eval x = -(s (k + 1)) * x + s k := by
  rw [remPoly_two (-16) 1 hs hk]
  simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X]
  ring

private lemma pell_modDiv_of_bounds {s : ℕ → ℤ} (hs : IsHomogRecurrence 2 ![-16, 1] s)
    {n : ℕ} (hn : 2 ≤ n) (corr x : ℤ)
    (hr0 : 0 ≤ corr - s (n - 1)) (hrx : corr - s (n - 1) < x)
    (hM0 : 0 ≤ corr + s n * x - s (n - 1))
    (hMB : corr + s n * x - s (n - 1) < x ^ 2 - 16 * x + 1) :
    ((corr + x ^ n * (s 0 * x + (-16 * s 0 + s 1))) % (x ^ 2 - 16 * x + 1)) / x = s n := by
  have hk : 1 ≤ n - 1 := by omega
  have hnk : n - 1 + 1 = n := by omega
  have hev : (remPoly 2 ![-16, 1] s (n - 1)).eval x = -(s n) * x + s (n - 1) := by
    rw [deg2_rem_eval_pell hs hk, hnk]
  have hmod := modDiv_eq_of_bounds (by decide : 2 ≤ 2) ![-16, 1] hs hk corr x
    (by rw [deg2_rem_sum_one_pell]; exact hr0)
    (by rw [deg2_rem_sum_one_pell, pow_one]; exact hrx)
    (by rw [hev]; linarith)
    (by rw [hev, eval_recurrencePoly_two]; linarith)
  rw [hnk, pow_one, eval_numPoly_two, eval_recurrencePoly_two] at hmod
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmod

private lemma pell_modMod_of_bounds {s : ℕ → ℤ} (hs : IsHomogRecurrence 2 ![-16, 1] s)
    {n : ℕ} (hn : 1 ≤ n) (q₀ x : ℤ)
    (hsn0 : 0 ≤ s n) (hskx : s n < x)
    (hM0 : 0 ≤ (q₀ - s (n + 1)) * x + s n)
    (hMB : (q₀ - s (n + 1)) * x + s n < x ^ 2 - 16 * x + 1) :
    ((x * q₀ - x ^ (n + 1) * (s 0 * x + (-16 * s 0 + s 1))) %
        (x ^ 2 - 16 * x + 1)) % x = s n := by
  have hα : (![-16, 1] : Fin 2 → ℤ) ⟨1, by decide⟩ = 1 := rfl
  have hev : (remPoly 2 ![-16, 1] s n).eval x = -(s (n + 1)) * x + s n :=
    deg2_rem_eval_pell hs hn x
  have hmod := modMod_eq_of_bounds (by decide : 2 ≤ 2) ![-16, 1]
    (by rw [hα]; decide) hs hn q₀ x hsn0
    (by rw [hα, abs_one, one_mul]; exact hskx)
    (by rw [hα, Int.sign_one, one_mul, hev]; linarith)
    (by rw [hα, Int.sign_one, one_mul, hev, eval_recurrencePoly_two]; linarith)
  rw [hα, Int.sign_one, abs_one, one_mul, Int.ediv_one, eval_numPoly_two,
    eval_recurrencePoly_two] at hmod
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmod

private lemma pell_modMod_shift_eval {s : ℕ → ℤ} (hs : IsHomogRecurrence 2 ![-16, 1] s)
    {n : ℕ} (hn : 1 ≤ n) (q₀ x : ℤ)
    (hsn_inc : 0 ≤ s n + 1) (hsn_lt : s n + 1 < x)
    (hM_lo : 0 ≤ (x - 16 + q₀ - s (n + 1)) * x + (s n + 1))
    (hM_hi : (x - 16 + q₀ - s (n + 1)) * x + (s n + 1) < x ^ 2 - 16 * x + 1) :
    ((x * q₀ - x ^ (n + 1) * (s 0 * x + (-16 * s 0 + s 1))) %
        (x ^ 2 - 16 * x + 1)) % x = s n + 1 := by
  set B : ℤ := x ^ 2 - 16 * x + 1
  set M' : ℤ := (x - 16 + q₀ - s (n + 1)) * x + (s n + 1)
  have hmod := emod_recurrencePoly_sub_eq (by decide : 2 ≤ 2) hs hn (x * q₀) 1 x
  rw [one_mul, eval_numPoly_two, eval_recurrencePoly_two,
    deg2_rem_eval_pell hs hn x, one_mul] at hmod
  have hM'_eq : x * q₀ + (-(s (n + 1)) * x + s n) + B * 1 = M' := by
    dsimp [B, M']; ring
  have hB : x ^ 2 + (-16) * x + 1 = B := by dsimp [B]; ring
  have hA : -16 * s 0 + s 1 = s 1 + -16 * s 0 := by ring
  rw [hB, hA] at hmod
  have hmod1 : (x * q₀ - x ^ (n + 1) * (s 0 * x + (s 1 + -16 * s 0))) % B = M' := by
    calc
      (x * q₀ - x ^ (n + 1) * (s 0 * x + (s 1 + -16 * s 0))) % B
        = (x * q₀ + (-(s (n + 1)) * x + s n)) % B := hmod
      _ = (x * q₀ + (-(s (n + 1)) * x + s n) + B * 1) % B := by
          rw [Int.add_mul_emod_self_left]
      _ = M' % B := by rw [hM'_eq]
      _ = M' := Int.emod_eq_of_lt hM_lo hM_hi
  rw [← hA] at hmod1
  rw [hmod1]
  have hM'_split : M' = (s n + 1) + x * (x - 16 + q₀ - s (n + 1)) := by
    dsimp [M']; ring
  rw [hM'_split, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt hsn_inc hsn_lt

end Helpers

section RealBounds

private noncomputable def alpha7 : ℝ := 8 + 3 * √(7 : ℝ)
private noncomputable def beta7 : ℝ := 8 - 3 * √(7 : ℝ)

private lemma alpha7_pos : 0 < alpha7 := by
  dsimp [alpha7]; positivity

private lemma alpha7_mul_beta7 : alpha7 * beta7 = 1 := by
  dsimp [alpha7, beta7]
  have h7 : √(7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma beta7_pos : 0 < beta7 := by
  have hmul : alpha7 * beta7 = 1 := alpha7_mul_beta7
  have ha : 0 < alpha7 := alpha7_pos
  nlinarith

private lemma beta7_lt_inv_15 : beta7 < 1 / 15 := by
  have h7 : (7 : ℝ) < 3 * √(7 : ℝ) := by
    have hsq : (7 : ℝ) ^ 2 < (3 * √(7 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 7]
  have ha : 15 < alpha7 := by dsimp [alpha7]; linarith
  have hmul : alpha7 * beta7 = 1 := alpha7_mul_beta7
  have hb : 0 < beta7 := beta7_pos
  nlinarith

private lemma alpha7_lo : (63749 : ℝ) / 4000 < alpha7 := by
  dsimp [alpha7]
  have hsq : ((31749 : ℝ) / 4000) ^ 2 < (3 * √(7 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : (31749 : ℝ) / 4000 < 3 * √(7 : ℝ) := by nlinarith [Real.sqrt_nonneg 7]
  linarith

private lemma alpha7_hi : alpha7 < (796863 : ℝ) / 50000 := by
  dsimp [alpha7]
  have hsq : (3 * √(7 : ℝ)) ^ 2 < ((396863 : ℝ) / 50000) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : 3 * √(7 : ℝ) < (396863 : ℝ) / 50000 := by nlinarith [Real.sqrt_nonneg 7]
  linarith

private lemma alpha7_lt_sixteen : alpha7 < 16 :=
  alpha7_hi.trans (by norm_num)

private lemma two_mul_sqrt_seven_eq : (2 : ℝ) * √(7 : ℝ) = √(28 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
  norm_num

private lemma sqrt28_lo : (5291502 : ℝ) / 1000000 < √(28 : ℝ) := by
  have hsq : ((5291502 : ℝ) / 1000000) ^ 2 < (√(28 : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 28]

private lemma sqrt28_hi : √(28 : ℝ) < (5291503 : ℝ) / 1000000 := by
  have hsq : (√(28 : ℝ)) ^ 2 < ((5291503 : ℝ) / 1000000) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 28]

private lemma pellSevenX_real_eq (n : ℕ) :
    (pellX pellSevenFund n : ℝ) = (alpha7 ^ n + beta7 ^ n) / 2 := by
  have hp := pellX_add_pellY_mul_sqrt (by norm_num : (0 : ℤ) ≤ 7) pellSevenFund n
  have hm := pellX_sub_pellY_mul_sqrt (by norm_num : (0 : ℤ) ≤ 7) pellSevenFund n
  simp only [pellSevenFund_x, pellSevenFund_y, Int.cast_ofNat] at hp hm
  change (pellX pellSevenFund n : ℝ) + (pellY pellSevenFund n : ℝ) * √(7 : ℝ) = alpha7 ^ n at hp
  change (pellX pellSevenFund n : ℝ) - (pellY pellSevenFund n : ℝ) * √(7 : ℝ) = beta7 ^ n at hm
  linarith

private lemma pellSevenY_real_eq (n : ℕ) :
    (pellY pellSevenFund n : ℝ) = (alpha7 ^ n - beta7 ^ n) / √(28 : ℝ) := by
  have hp := pellX_add_pellY_mul_sqrt (by norm_num : (0 : ℤ) ≤ 7) pellSevenFund n
  have hm := pellX_sub_pellY_mul_sqrt (by norm_num : (0 : ℤ) ≤ 7) pellSevenFund n
  simp only [pellSevenFund_x, pellSevenFund_y, Int.cast_ofNat] at hp hm
  change (pellX pellSevenFund n : ℝ) + (pellY pellSevenFund n : ℝ) * √(7 : ℝ) = alpha7 ^ n at hp
  change (pellX pellSevenFund n : ℝ) - (pellY pellSevenFund n : ℝ) * √(7 : ℝ) = beta7 ^ n at hm
  have hsub : (pellY pellSevenFund n : ℝ) * √(28 : ℝ) = alpha7 ^ n - beta7 ^ n := by
    rw [← two_mul_sqrt_seven_eq]; linarith
  have hpos : (0 : ℝ) < √(28 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  exact eq_div_of_mul_eq hpos.ne' hsub

private lemma sq_step_lb {x a b : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hba : b ≤ a ^ 2) :
    b ≤ x ^ 2 :=
  hba.trans (pow_le_pow_left₀ ha0 hax 2)

private lemma sq_step_ub {x a b : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) (hab : a ^ 2 ≤ b) :
    x ^ 2 ≤ b :=
  (pow_le_pow_left₀ hx0 hxa 2).trans hab

private lemma u_pow_bounds :
    let u : ℝ := (63749 : ℝ) / 64000
    (969049 : ℝ) / 1000000 ≤ u ^ 8 ∧
      (187811 : ℝ) / 200000 ≤ u ^ 16 ∧
      (365639 : ℝ) / 1000000 ≤ u ^ 256 ∧
      (133691 : ℝ) / 1000000 ≤ u ^ 512 := by
  intro u
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have h1 : (992171 : ℝ) / 1000000 ≤ u ^ 2 := by dsimp [u]; norm_num
  have h2 : (984403 : ℝ) / 1000000 ≤ u ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h1 (by norm_num)
  have h3 : (969049 : ℝ) / 1000000 ≤ u ^ 8 := by
    rw [show u ^ 8 = (u ^ 4) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h2 (by norm_num)
  have h4 : (187811 : ℝ) / 200000 ≤ u ^ 16 := by
    rw [show u ^ 16 = (u ^ 8) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h3 (by norm_num)
  have h5 : (27557 : ℝ) / 31250 ≤ u ^ 32 := by
    rw [show u ^ 32 = (u ^ 16) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h4 (by norm_num)
  have h6 : (777613 : ℝ) / 1000000 ≤ u ^ 64 := by
    rw [show u ^ 64 = (u ^ 32) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h5 (by norm_num)
  have h7 : (604681 : ℝ) / 1000000 ≤ u ^ 128 := by
    rw [show u ^ 128 = (u ^ 64) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h6 (by norm_num)
  have h8 : (365639 : ℝ) / 1000000 ≤ u ^ 256 := by
    rw [show u ^ 256 = (u ^ 128) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h7 (by norm_num)
  have h9 : (133691 : ℝ) / 1000000 ≤ u ^ 512 := by
    rw [show u ^ 512 = (u ^ 256) ^ 2 by ring]
    exact sq_step_lb (by norm_num) h8 (by norm_num)
  exact ⟨h3, h4, h8, h9⟩

private lemma v_pow_bounds :
    let v : ℝ := (796863 : ℝ) / 800000
    v ^ 2 ≤ (992173 : ℝ) / 1000000 ∧
      v ^ 8 ≤ (48453 : ℝ) / 50000 ∧
      v ^ 16 ≤ (469539 : ℝ) / 500000 ∧
      v ^ 256 ≤ (36579 : ℝ) / 100000 ∧
      v ^ 512 ≤ (133803 : ℝ) / 1000000 := by
  intro v
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have h1 : v ^ 2 ≤ (992173 : ℝ) / 1000000 := by dsimp [v]; norm_num
  have h2 : v ^ 4 ≤ (123051 : ℝ) / 125000 := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 2) h1 (by norm_num)
  have h3 : v ^ 8 ≤ (48453 : ℝ) / 50000 := by
    rw [show v ^ 8 = (v ^ 4) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 4) h2 (by norm_num)
  have h4 : v ^ 16 ≤ (469539 : ℝ) / 500000 := by
    rw [show v ^ 16 = (v ^ 8) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 8) h3 (by norm_num)
  have h5 : v ^ 32 ≤ (220467 : ℝ) / 250000 := by
    rw [show v ^ 32 = (v ^ 16) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 16) h4 (by norm_num)
  have h6 : v ^ 64 ≤ (194423 : ℝ) / 250000 := by
    rw [show v ^ 64 = (v ^ 32) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 32) h5 (by norm_num)
  have h7 : v ^ 128 ≤ (120961 : ℝ) / 200000 := by
    rw [show v ^ 128 = (v ^ 64) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 64) h6 (by norm_num)
  have h8 : v ^ 256 ≤ (36579 : ℝ) / 100000 := by
    rw [show v ^ 256 = (v ^ 128) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 128) h7 (by norm_num)
  have h9 : v ^ 512 ≤ (133803 : ℝ) / 1000000 := by
    rw [show v ^ 512 = (v ^ 256) ^ 2 by ring]
    exact sq_step_ub (pow_nonneg hv0 256) h8 (by norm_num)
  exact ⟨h1, h3, h4, h8, h9⟩

private lemma sixteen_pow_lt_pellSevenX_succ_of_le {n : ℕ} (hn : n ≤ 528) :
    (16 : ℤ) ^ n < pellX pellSevenFund (n + 1) := by
  refine (Int.cast_lt (R := ℝ)).mp ?_
  push_cast
  rw [pellSevenX_real_eq]
  have hb_nn : 0 ≤ beta7 ^ (n + 1) := pow_nonneg beta7_pos.le (n + 1)
  have ha16_le : alpha7 / 16 ≤ 1 := by linarith [alpha7_lt_sixteen]
  have ha16_nn : 0 ≤ alpha7 / 16 := div_nonneg alpha7_pos.le (by norm_num)
  have hu_le : ((63749 : ℝ) / 64000) ≤ alpha7 / 16 := by linarith [alpha7_lo]
  obtain ⟨_, h4, _, h9⟩ := u_pow_bounds
  have hu528 : ((63749 : ℝ) / 64000) ^ 528 ≤ (alpha7 / 16) ^ 528 :=
    pow_le_pow_left₀ (by norm_num) hu_le 528
  have hdec : (alpha7 / 16) ^ 528 ≤ (alpha7 / 16) ^ n :=
    pow_le_pow_of_le_one ha16_nn ha16_le hn
  have h528_prod : ((133691 : ℝ) / 1000000) * ((187811 : ℝ) / 200000) ≤
      ((63749 : ℝ) / 64000) ^ 528 := by
    rw [show (528 : ℕ) = 512 + 16 by rfl, pow_add]
    exact mul_le_mul h9 h4 (by norm_num) (pow_nonneg (by norm_num) 512)
  have hmul_lo : 1 < (alpha7 / 16) ^ n * (alpha7 / 2) := by
    have hlo : (63749 : ℝ) / 8000 < alpha7 / 2 := by linarith [alpha7_lo]
    have hp : (1 : ℝ) < ((133691 : ℝ) / 1000000) * ((187811 : ℝ) / 200000) *
        ((63749 : ℝ) / 8000) := by norm_num
    have hpow_le : ((133691 : ℝ) / 1000000) * ((187811 : ℝ) / 200000) ≤ (alpha7 / 16) ^ n :=
      h528_prod.trans (hu528.trans hdec)
    nlinarith
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
  have heq : alpha7 ^ (n + 1) / 2 = (16 : ℝ) ^ n * ((alpha7 / 16) ^ n * (alpha7 / 2)) := by
    rw [div_pow, pow_succ]
    field_simp [h16_pos.ne']
  have hlt1 : (16 : ℝ) ^ n < alpha7 ^ (n + 1) / 2 := by
    rw [heq]
    exact lt_mul_of_one_lt_right h16_pos hmul_lo
  linarith

private lemma pellSevenX_succ_lt_sixteen_pow_of_ge {n : ℕ} (hn : 530 ≤ n) :
    pellX pellSevenFund (n + 1) < (16 : ℤ) ^ n := by
  refine (Int.cast_lt (R := ℝ)).mp ?_
  push_cast
  rw [pellSevenX_real_eq]
  have ha16_le : alpha7 / 16 ≤ 1 := by linarith [alpha7_lt_sixteen]
  have ha16_nn : 0 ≤ alpha7 / 16 := div_nonneg alpha7_pos.le (by norm_num)
  have hv_ge : alpha7 / 16 ≤ (796863 : ℝ) / 800000 := by linarith [alpha7_hi]
  obtain ⟨h1, _, h4, _, h9⟩ := v_pow_bounds
  have hv530 : (alpha7 / 16) ^ 530 ≤ ((796863 : ℝ) / 800000) ^ 530 :=
    pow_le_pow_left₀ ha16_nn hv_ge 530
  have hdec : (alpha7 / 16) ^ n ≤ (alpha7 / 16) ^ 530 :=
    pow_le_pow_of_le_one ha16_nn ha16_le hn
  have h530_prod : ((796863 : ℝ) / 800000) ^ 530 ≤
      ((133803 : ℝ) / 1000000) * ((469539 : ℝ) / 500000) * ((992173 : ℝ) / 1000000) := by
    rw [show (530 : ℕ) = (512 + 16) + 2 by rfl, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul h9 h4 (pow_nonneg (by norm_num) 16) (by norm_num)) h1
      (pow_nonneg (by norm_num) 2) (by norm_num)
  have hmul_hi : (alpha7 / 16) ^ n * (alpha7 / 2) < (255 : ℝ) / 256 := by
    have hhi : alpha7 / 2 < (796863 : ℝ) / 100000 := by linarith [alpha7_hi]
    have hprod_lt : ((133803 : ℝ) / 1000000) * ((469539 : ℝ) / 500000) *
        ((992173 : ℝ) / 1000000) * ((796863 : ℝ) / 100000) < (255 : ℝ) / 256 := by norm_num
    have hpow_le : (alpha7 / 16) ^ n ≤ ((133803 : ℝ) / 1000000) *
        ((469539 : ℝ) / 500000) * ((992173 : ℝ) / 1000000) :=
      hdec.trans (hv530.trans h530_prod)
    have hpow_nn : 0 ≤ (alpha7 / 16) ^ n := pow_nonneg ha16_nn n
    nlinarith
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
  have heq : alpha7 ^ (n + 1) / 2 = (16 : ℝ) ^ n * ((alpha7 / 16) ^ n * (alpha7 / 2)) := by
    rw [div_pow, pow_succ]
    field_simp [h16_pos.ne']
  have halpha_part : alpha7 ^ (n + 1) / 2 < ((255 : ℝ) / 256) * (16 : ℝ) ^ n := by
    rw [heq]; nlinarith
  have hb_lt1 : beta7 ^ (n + 1) < 1 :=
    pow_lt_one₀ beta7_pos.le (beta7_lt_inv_15.trans (by norm_num)) (Nat.succ_ne_zero n)
  have h16_ge256 : (256 : ℝ) ≤ (16 : ℝ) ^ n := by
    calc (256 : ℝ) = (16 : ℝ) ^ 2 := by norm_num
      _ ≤ (16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbeta_part : beta7 ^ (n + 1) / 2 < ((1 : ℝ) / 256) * (16 : ℝ) ^ n := by nlinarith
  linarith

private lemma sixteen_pow_lt_pellSevenY_succ_of_le {n : ℕ} (hn2 : 2 ≤ n) (hn280 : n ≤ 280) :
    (16 : ℤ) ^ n < pellY pellSevenFund (n + 1) := by
  refine (Int.cast_lt (R := ℝ)).mp ?_
  push_cast
  rw [pellSevenY_real_eq]
  have ha16_le : alpha7 / 16 ≤ 1 := by linarith [alpha7_lt_sixteen]
  have ha16_nn : 0 ≤ alpha7 / 16 := div_nonneg alpha7_pos.le (by norm_num)
  have hu_le : ((63749 : ℝ) / 64000) ≤ alpha7 / 16 := by linarith [alpha7_lo]
  obtain ⟨h3, h4, h8, _⟩ := u_pow_bounds
  have hu280 : ((63749 : ℝ) / 64000) ^ 280 ≤ (alpha7 / 16) ^ 280 :=
    pow_le_pow_left₀ (by norm_num) hu_le 280
  have hdec : (alpha7 / 16) ^ 280 ≤ (alpha7 / 16) ^ n :=
    pow_le_pow_of_le_one ha16_nn ha16_le hn280
  have h280_prod : ((365639 : ℝ) / 1000000) * ((187811 : ℝ) / 200000) *
      ((969049 : ℝ) / 1000000) ≤ ((63749 : ℝ) / 64000) ^ 280 := by
    rw [show (280 : ℕ) = (256 + 16) + 8 by rfl, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul h8 h4 (by norm_num) (pow_nonneg (by norm_num) 256)) h3
      (by norm_num) (by norm_num)
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
  have h16_ge256 : (256 : ℝ) ≤ (16 : ℝ) ^ n := by
    calc (256 : ℝ) = (16 : ℝ) ^ 2 := by norm_num
      _ ≤ (16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
  have hbeta_lt : beta7 ^ (n + 1) < (1 / 100 : ℝ) * (16 : ℝ) ^ n := by
    have hb1 : beta7 ^ (n + 1) < 1 := pow_lt_one₀ beta7_pos.le
      (beta7_lt_inv_15.trans (by norm_num)) (Nat.succ_ne_zero n)
    linarith
  have hnum_lo : ((5291503 : ℝ) / 1000000) * (16 : ℝ) ^ n < alpha7 ^ (n + 1) - beta7 ^ (n + 1) := by
    have hlo : (63749 : ℝ) / 4000 < alpha7 := alpha7_lo
    have hp : (5291503 : ℝ) / 1000000 <
        ((365639 : ℝ) / 1000000) * ((187811 : ℝ) / 200000) * ((969049 : ℝ) / 1000000) *
          ((63749 : ℝ) / 4000) - (1 / 100 : ℝ) := by norm_num
    have hpow_le : ((365639 : ℝ) / 1000000) * ((187811 : ℝ) / 200000) *
        ((969049 : ℝ) / 1000000) ≤ (alpha7 / 16) ^ n :=
      h280_prod.trans (hu280.trans hdec)
    have halpha_eq : alpha7 ^ (n + 1) = (16 : ℝ) ^ n * ((alpha7 / 16) ^ n * alpha7) := by
      rw [div_pow, pow_succ]
      field_simp [h16_pos.ne']
    have hprod_lt : ((5291503 : ℝ) / 1000000) + 1 / 100 < (alpha7 / 16) ^ n * alpha7 := by
      have hpow_pos : 0 < (alpha7 / 16) ^ n := pow_pos (div_pos alpha7_pos (by norm_num)) n
      have hmul :
          ((365639 : ℝ) / 1000000) * ((187811 : ℝ) / 200000) * ((969049 : ℝ) / 1000000) *
              ((63749 : ℝ) / 4000) <
            (alpha7 / 16) ^ n * alpha7 :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpow_le hlo (by norm_num) hpow_pos
      linarith
    have halpha_gt : (((5291503 : ℝ) / 1000000) + 1 / 100) * (16 : ℝ) ^ n < alpha7 ^ (n + 1) := by
      rw [halpha_eq]
      nlinarith
    linarith
  have hs28_pos : (0 : ℝ) < √(28 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hs28_pos]
  nlinarith [sqrt28_hi]

private lemma pellSevenY_succ_lt_sixteen_pow_of_ge {n : ℕ} (hn : 282 ≤ n) :
    pellY pellSevenFund (n + 1) < (16 : ℤ) ^ n := by
  refine (Int.cast_lt (R := ℝ)).mp ?_
  push_cast
  rw [pellSevenY_real_eq]
  have ha16_le : alpha7 / 16 ≤ 1 := by linarith [alpha7_lt_sixteen]
  have ha16_nn : 0 ≤ alpha7 / 16 := div_nonneg alpha7_pos.le (by norm_num)
  have hv_ge : alpha7 / 16 ≤ (796863 : ℝ) / 800000 := by linarith [alpha7_hi]
  obtain ⟨h1, h3, h4, h8, _⟩ := v_pow_bounds
  have hv282 : (alpha7 / 16) ^ 282 ≤ ((796863 : ℝ) / 800000) ^ 282 :=
    pow_le_pow_left₀ ha16_nn hv_ge 282
  have hdec : (alpha7 / 16) ^ n ≤ (alpha7 / 16) ^ 282 :=
    pow_le_pow_of_le_one ha16_nn ha16_le hn
  have h282_prod : ((796863 : ℝ) / 800000) ^ 282 ≤
      ((36579 : ℝ) / 100000) * ((469539 : ℝ) / 500000) * ((48453 : ℝ) / 50000) *
        ((992173 : ℝ) / 1000000) := by
    rw [show (282 : ℕ) = ((256 + 16) + 8) + 2 by rfl, pow_add, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul (mul_le_mul h8 h4 (pow_nonneg (by norm_num) 16) (by norm_num)) h3
      (pow_nonneg (by norm_num) 8) (by norm_num)) h1 (pow_nonneg (by norm_num) 2) (by norm_num)
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
  have hb_nn : 0 ≤ beta7 ^ (n + 1) := pow_nonneg beta7_pos.le (n + 1)
  have hnum_hi : alpha7 ^ (n + 1) - beta7 ^ (n + 1) < ((5291502 : ℝ) / 1000000) * (16 : ℝ) ^ n := by
    have hhi : alpha7 < (796863 : ℝ) / 50000 := alpha7_hi
    have hp : ((36579 : ℝ) / 100000) * ((469539 : ℝ) / 500000) * ((48453 : ℝ) / 50000) *
        ((992173 : ℝ) / 1000000) * ((796863 : ℝ) / 50000) < (5291502 : ℝ) / 1000000 := by norm_num
    have hpow_le : (alpha7 / 16) ^ n ≤
        ((36579 : ℝ) / 100000) * ((469539 : ℝ) / 500000) * ((48453 : ℝ) / 50000) *
          ((992173 : ℝ) / 1000000) :=
      hdec.trans (hv282.trans h282_prod)
    have halpha_eq : alpha7 ^ (n + 1) = (16 : ℝ) ^ n * ((alpha7 / 16) ^ n * alpha7) := by
      rw [div_pow, pow_succ]
      field_simp [h16_pos.ne']
    have hprod_hi : (alpha7 / 16) ^ n * alpha7 < (5291502 : ℝ) / 1000000 := by
      have hmul :
          (alpha7 / 16) ^ n * alpha7 <
            ((36579 : ℝ) / 100000) * ((469539 : ℝ) / 500000) * ((48453 : ℝ) / 50000) *
              ((992173 : ℝ) / 1000000) * ((796863 : ℝ) / 50000) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpow_le hhi alpha7_pos.le (by norm_num)
      linarith
    nlinarith
  have hs28_pos : (0 : ℝ) < √(28 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hs28_pos]
  nlinarith [sqrt28_lo]

end RealBounds

section PellSevenFormulas

/-- Counterexample at `n = 0` to the `b = 256` remainder–quotient formula for `x(n)`: the integer
quotient expression evaluates to `8 ≠ 1 = pellX pellSevenFund 0`. -/
theorem counterexample_pellSevenX_modDiv_at_zero :
    (((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + (256 : ℤ) ^ (0 ^ 2 + 0) -
        8 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1)) / (256 : ℤ) ^ 0 = 8 ∧
      (((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + (256 : ℤ) ^ (0 ^ 2 + 0) -
        8 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1)) / (256 : ℤ) ^ 0 ≠
        pellX pellSevenFund 0 := by
  rw [show (0 : ℝ) / 2 = 0 by norm_num, Nat.floor_zero, pellX_zero]
  norm_num

/-- Real-floor counterexample at `n = 0` to the `b = 256` remainder–quotient formula for `x(n)`. -/
theorem floor_counterexample_pellSevenX_modDiv_at_zero :
    ⌊((((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + (256 : ℤ) ^ (0 ^ 2 + 0) -
          8 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1) : ℤ) : ℝ) / ((256 : ℝ) ^ 0)⌋ = 8 ∧
      ⌊((((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + (256 : ℤ) ^ (0 ^ 2 + 0) -
          8 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1) : ℤ) : ℝ) / ((256 : ℝ) ^ 0)⌋ ≠
        pellX pellSevenFund 0 := by
  rw [show (0 : ℝ) / 2 = 0 by norm_num, Nat.floor_zero, pellX_zero]
  norm_num

/-- Repaired `b = 256` remainder–quotient representation for `x(n)` (`X ^ 2 - 7 * Y ^ 2 = 1`):
valid for all `n ≥ 1`. -/
theorem pellSevenX_modDiv_twoFiveSix {n : ℕ} (hn : 1 ≤ n) :
    (((256 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + (256 : ℤ) ^ (n ^ 2 + n) -
        8 * (256 : ℤ) ^ (n ^ 2)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) / (256 : ℤ) ^ n =
      pellX pellSevenFund n := by
  rw [natFloor_div_two_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [pellX_one]
  · have h256_n : (256 : ℤ) ^ n = (16 : ℤ) ^ (2 * n) := (sixteen_pow_eq_twoFiveSix n).symm
    have h256_half : (256 : ℤ) ^ (n / 2) = (16 : ℤ) ^ (2 * (n / 2)) :=
      (sixteen_pow_eq_twoFiveSix (n / 2)).symm
    have hx_prev_le : pellX pellSevenFund (n - 1) ≤ (256 : ℤ) ^ (n / 2) := by
      refine (pellSevenX_le_sixteen_pow (n - 1)).trans ?_
      rw [h256_half]
      exact pow_le_pow_right₀ (by decide) (by omega)
    have h256_half_lt : (256 : ℤ) ^ (n / 2) < (256 : ℤ) ^ n :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have hx_prev_pos : 0 < pellX pellSevenFund (n - 1) := pellSevenX_pos (n - 1)
    have hxn_pos : 0 < pellX pellSevenFund n := pellSevenX_pos n
    have hxn_ub : pellX pellSevenFund n + 17 ≤ (256 : ℤ) ^ n := by
      have h16_le : (16 : ℤ) ^ n + 17 ≤ (16 : ℤ) ^ (2 * n) := by
        have h16_ge256 : (256 : ℤ) ≤ (16 : ℤ) ^ n := by
          calc (256 : ℤ) = 16 ^ 2 := by norm_num
            _ ≤ (16 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn2
        have hsq : (16 : ℤ) ^ (2 * n) = (16 : ℤ) ^ n * (16 : ℤ) ^ n := by
          rw [← pow_two_mul_int, sq]
        nlinarith
      rw [← h256_n] at h16_le
      linarith [pellSevenX_le_sixteen_pow n]
    have h256_pos : (0 : ℤ) < (256 : ℤ) ^ n := by positivity
    have hmod := pell_modDiv_of_bounds isHomogRecurrence_pellSevenX hn2
      ((256 : ℤ) ^ (n / 2)) ((256 : ℤ) ^ n) (by omega) (by omega)
      (by nlinarith) (by nlinarith)
    have hnum : (256 : ℤ) ^ (n / 2) + ((256 : ℤ) ^ n) ^ n *
        (pellX pellSevenFund 0 * (256 : ℤ) ^ n +
          (-16 * pellX pellSevenFund 0 + pellX pellSevenFund 1)) =
        (256 : ℤ) ^ (n / 2) + (256 : ℤ) ^ (n ^ 2 + n) - 8 * (256 : ℤ) ^ (n ^ 2) := by
      rw [pellX_zero, pellX_one, pellSevenFund_x, pow_sq_int, pow_add]; ring
    have hden : ((256 : ℤ) ^ n) ^ 2 - 16 * (256 : ℤ) ^ n + 1 =
        (256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1 := by
      rw [pow_two_mul_int]
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-floor form of `pellSevenX_modDiv_twoFiveSix`. -/
theorem floor_pellSevenX_modDiv_twoFiveSix {n : ℕ} (hn : 1 ≤ n) :
    ⌊((((256 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + (256 : ℤ) ^ (n ^ 2 + n) -
          8 * (256 : ℤ) ^ (n ^ 2)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1) : ℤ) : ℝ) / ((256 : ℝ) ^ n)⌋ =
      pellX pellSevenFund n := by
  have h256 : ((256 : ℝ) ^ n) = (((256 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [h256, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]
  exact pellSevenX_modDiv_twoFiveSix hn

/-- Exact validity domain (`1 ≤ n`) for the `b = 256` remainder–quotient formula for `x(n)`. -/
theorem pellSevenX_modDiv_twoFiveSix_iff (n : ℕ) :
    1 ≤ n ↔
      (((256 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + (256 : ℤ) ^ (n ^ 2 + n) -
          8 * (256 : ℤ) ^ (n ^ 2)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) / (256 : ℤ) ^ n =
        pellX pellSevenFund n := by
  constructor
  · exact pellSevenX_modDiv_twoFiveSix
  · intro heq
    by_contra hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp at heq

/-- Counterexample at `n = 0` to the `b = 256` remainder–quotient formula for `y(n)`: the integer
quotient expression evaluates to `4 ≠ 0 = pellY pellSevenFund 0`. -/
theorem counterexample_pellSevenY_modDiv_at_zero :
    (((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + 3 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1)) / (256 : ℤ) ^ 0 = 4 ∧
      (((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + 3 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1)) / (256 : ℤ) ^ 0 ≠
        pellY pellSevenFund 0 := by
  rw [show (0 : ℝ) / 2 = 0 by norm_num, Nat.floor_zero, pellY_zero]
  norm_num

/-- Real-floor counterexample at `n = 0` to the `b = 256` remainder–quotient formula for `y(n)`. -/
theorem floor_counterexample_pellSevenY_modDiv_at_zero :
    ⌊((((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + 3 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1) : ℤ) : ℝ) / ((256 : ℝ) ^ 0)⌋ = 4 ∧
      ⌊((((256 : ℤ) ^ Nat.floor ((0 : ℝ) / 2) + 3 * (256 : ℤ) ^ (0 ^ 2)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1) : ℤ) : ℝ) / ((256 : ℝ) ^ 0)⌋ ≠
        pellY pellSevenFund 0 := by
  rw [show (0 : ℝ) / 2 = 0 by norm_num, Nat.floor_zero, pellY_zero]
  norm_num

/-- Repaired `b = 256` remainder–quotient representation for `y(n)` (`X ^ 2 - 7 * Y ^ 2 = 1`):
valid for all `n ≥ 1`. -/
theorem pellSevenY_modDiv_twoFiveSix {n : ℕ} (hn : 1 ≤ n) :
    (((256 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + 3 * (256 : ℤ) ^ (n ^ 2)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) / (256 : ℤ) ^ n =
      pellY pellSevenFund n := by
  rw [natFloor_div_two_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [pellY_one]
  · have h256_n : (256 : ℤ) ^ n = (16 : ℤ) ^ (2 * n) := (sixteen_pow_eq_twoFiveSix n).symm
    have h256_half : (256 : ℤ) ^ (n / 2) = (16 : ℤ) ^ (2 * (n / 2)) :=
      (sixteen_pow_eq_twoFiveSix (n / 2)).symm
    have hy_prev_le : pellY pellSevenFund (n - 1) ≤ (256 : ℤ) ^ (n / 2) := by
      have hlt := two_mul_pellSevenY_lt_pellSevenX (n - 1)
      have hyn : 0 ≤ pellY pellSevenFund (n - 1) := pellSevenY_nonneg (n - 1)
      have hx_le := pellSevenX_le_sixteen_pow (n - 1)
      rw [h256_half]
      have hpow : (16 : ℤ) ^ (n - 1) ≤ (16 : ℤ) ^ (2 * (n / 2)) :=
        pow_le_pow_right₀ (by decide) (by omega)
      linarith
    have h256_half_lt : (256 : ℤ) ^ (n / 2) < (256 : ℤ) ^ n :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have hy_prev_nn : 0 ≤ pellY pellSevenFund (n - 1) := pellSevenY_nonneg (n - 1)
    have hyn_nn : 0 ≤ pellY pellSevenFund n := pellSevenY_nonneg n
    have hyn_ub : pellY pellSevenFund n + 17 ≤ (256 : ℤ) ^ n := by
      have hlt := two_mul_pellSevenY_lt_pellSevenX n
      have h16_le : (16 : ℤ) ^ n + 17 ≤ (16 : ℤ) ^ (2 * n) := by
        have h16_ge256 : (256 : ℤ) ≤ (16 : ℤ) ^ n := by
          calc (256 : ℤ) = 16 ^ 2 := by norm_num
            _ ≤ (16 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn2
        have hsq : (16 : ℤ) ^ (2 * n) = (16 : ℤ) ^ n * (16 : ℤ) ^ n := by
          rw [← pow_two_mul_int, sq]
        nlinarith
      rw [← h256_n] at h16_le
      linarith [pellSevenX_le_sixteen_pow n]
    have h256_pos : (0 : ℤ) < (256 : ℤ) ^ n := by positivity
    have hmod := pell_modDiv_of_bounds isHomogRecurrence_pellSevenY hn2
      ((256 : ℤ) ^ (n / 2)) ((256 : ℤ) ^ n) (by omega) (by omega)
      (by nlinarith) (by nlinarith)
    have hnum : (256 : ℤ) ^ (n / 2) + ((256 : ℤ) ^ n) ^ n *
        (pellY pellSevenFund 0 * (256 : ℤ) ^ n +
          (-16 * pellY pellSevenFund 0 + pellY pellSevenFund 1)) =
        (256 : ℤ) ^ (n / 2) + 3 * (256 : ℤ) ^ (n ^ 2) := by
      rw [pellY_zero, pellY_one, pellSevenFund_y, pow_sq_int]; ring
    have hden : ((256 : ℤ) ^ n) ^ 2 - 16 * (256 : ℤ) ^ n + 1 =
        (256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1 := by
      rw [pow_two_mul_int]
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-floor form of `pellSevenY_modDiv_twoFiveSix`. -/
theorem floor_pellSevenY_modDiv_twoFiveSix {n : ℕ} (hn : 1 ≤ n) :
    ⌊((((256 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + 3 * (256 : ℤ) ^ (n ^ 2)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1) : ℤ) : ℝ) / ((256 : ℝ) ^ n)⌋ =
      pellY pellSevenFund n := by
  have h256 : ((256 : ℝ) ^ n) = (((256 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [h256, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]
  exact pellSevenY_modDiv_twoFiveSix hn

/-- Exact validity domain (`1 ≤ n`) for the `b = 256` remainder–quotient formula for `y(n)`. -/
theorem pellSevenY_modDiv_twoFiveSix_iff (n : ℕ) :
    1 ≤ n ↔
      (((256 : ℤ) ^ Nat.floor ((n : ℝ) / 2) + 3 * (256 : ℤ) ^ (n ^ 2)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) / (256 : ℤ) ^ n =
        pellY pellSevenFund n := by
  constructor
  · exact pellSevenY_modDiv_twoFiveSix
  · intro heq
    by_contra hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp at heq

private lemma pellSevenX_modMod_num_den (n : ℕ) :
    (256 : ℤ) ^ n * (256 : ℤ) ^ ((n + 1) / 2) - ((256 : ℤ) ^ n) ^ (n + 1) *
        (pellX pellSevenFund 0 * (256 : ℤ) ^ n +
          (-16 * pellX pellSevenFund 0 + pellX pellSevenFund 1)) =
      (256 : ℤ) ^ (n + (n + 1) / 2) - (256 : ℤ) ^ (n ^ 2 + 2 * n) +
        8 * (256 : ℤ) ^ (n ^ 2 + n) ∧
      ((256 : ℤ) ^ n) ^ 2 - 16 * (256 : ℤ) ^ n + 1 =
        (256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1 := by
  refine ⟨?_, by rw [pow_two_mul_int]⟩
  have he1 : n ^ 2 + 2 * n = n * (n + 1) + n := by ring
  have he2 : n ^ 2 + n = n * (n + 1) := by ring
  rw [pellX_zero, pellX_one, pellSevenFund_x, ← pow_add, pow_mul_succ_int, he1, he2, pow_add]
  ring

/-- Counterexample at `n = 0` to the `b = 256` remainder–remainder formula for `x(n)`:
evaluates to `0 ≠ 1 = pellX pellSevenFund 0`. -/
theorem counterexample_pellSevenX_modMod_at_zero :
    (((256 : ℤ) ^ (0 + Nat.ceil ((0 : ℝ) / 2)) - (256 : ℤ) ^ (0 ^ 2 + 2 * 0) +
        8 * (256 : ℤ) ^ (0 ^ 2 + 0)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1)) % (256 : ℤ) ^ 0 = 0 ∧
      (((256 : ℤ) ^ (0 + Nat.ceil ((0 : ℝ) / 2)) - (256 : ℤ) ^ (0 ^ 2 + 2 * 0) +
        8 * (256 : ℤ) ^ (0 ^ 2 + 0)) %
        ((256 : ℤ) ^ (2 * 0) - 16 * (256 : ℤ) ^ 0 + 1)) % (256 : ℤ) ^ 0 ≠
        pellX pellSevenFund 0 := by
  rw [show (0 : ℝ) / 2 = 0 by norm_num, Nat.ceil_zero, pellX_zero]
  norm_num

/-- Universal even counterexample to the `b = 256` remainder–remainder formula for `x(n)`: for
every even `n` with `2 ≤ n ≤ 528`, the expression evaluates to `pellX pellSevenFund n + 1`. -/
theorem counterexample_pellSevenX_modMod_even {n : ℕ} (hn2 : 2 ≤ n) (hn528 : n ≤ 528)
    (heven : n % 2 = 0) :
    (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (256 : ℤ) ^ (n ^ 2 + 2 * n) +
        8 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n =
      pellX pellSevenFund n + 1 ∧
    (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (256 : ℤ) ^ (n ^ 2 + 2 * n) +
        8 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n ≠
      pellX pellSevenFund n := by
  rw [natCeil_div_two_eq]
  have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ n := by
    rw [show (n + 1) / 2 = n / 2 by omega, ← sixteen_pow_eq_twoFiveSix,
      show 2 * (n / 2) = n by omega]
  have h16_lt_succ : (16 : ℤ) ^ n < pellX pellSevenFund (n + 1) :=
    sixteen_pow_lt_pellSevenX_succ_of_le hn528
  have hsucc_le : pellX pellSevenFund (n + 1) ≤ 8 * (16 : ℤ) ^ n := by
    simpa [Nat.add_sub_cancel] using pellSevenX_le_eight_mul_pow (by omega : 1 ≤ n + 1)
  have hxn_pos : 0 < pellX pellSevenFund n := pellSevenX_pos n
  have hxn_le : pellX pellSevenFund n ≤ (16 : ℤ) ^ n := pellSevenX_le_sixteen_pow n
  have h256_eq : (256 : ℤ) ^ n = (16 : ℤ) ^ n * (16 : ℤ) ^ n := by
    rw [← sixteen_pow_eq_twoFiveSix, ← pow_two_mul_int, sq]
  have h16_ge256 : (256 : ℤ) ≤ (16 : ℤ) ^ n := by
    calc (256 : ℤ) = 16 ^ 2 := by norm_num
      _ ≤ (16 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn2
  have h256_pos : (0 : ℤ) < (256 : ℤ) ^ n := by positivity
  have hlin_lo :
      0 ≤ (256 : ℤ) ^ n - 16 + (16 : ℤ) ^ n - pellX pellSevenFund (n + 1) := by
    rw [h256_eq]
    nlinarith
  have hlin_hi :
      (256 : ℤ) ^ n - 16 + (16 : ℤ) ^ n - pellX pellSevenFund (n + 1) ≤ (256 : ℤ) ^ n - 17 := by
    linarith
  have hshift := pell_modMod_shift_eval isHomogRecurrence_pellSevenX (by omega : 1 ≤ n)
    ((256 : ℤ) ^ ((n + 1) / 2)) ((256 : ℤ) ^ n) (by omega)
    (by nlinarith)
    (by rw [hceil]; nlinarith [hlin_lo])
    (by rw [hceil]; nlinarith [hlin_hi])
  obtain ⟨hnum, hden⟩ := pellSevenX_modMod_num_den n
  rw [hnum, hden] at hshift
  exact ⟨hshift, by omega⟩

/-- Concrete counterexample at `n = 2` to the `b = 256` remainder–remainder formula for `x(n)`:
evaluates to `128 ≠ 127`. -/
theorem counterexample_pellSevenX_modMod_at_two :
    (((256 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - (256 : ℤ) ^ (2 ^ 2 + 2 * 2) +
        8 * (256 : ℤ) ^ (2 ^ 2 + 2)) %
        ((256 : ℤ) ^ (2 * 2) - 16 * (256 : ℤ) ^ 2 + 1)) % (256 : ℤ) ^ 2 = 128 ∧
      (((256 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - (256 : ℤ) ^ (2 ^ 2 + 2 * 2) +
        8 * (256 : ℤ) ^ (2 ^ 2 + 2)) %
        ((256 : ℤ) ^ (2 * 2) - 16 * (256 : ℤ) ^ 2 + 1)) % (256 : ℤ) ^ 2 ≠
        pellX pellSevenFund 2 := by
  have h := counterexample_pellSevenX_modMod_even (n := 2) (by decide) (by decide) (by decide)
  have hx2 : pellX pellSevenFund 2 = 127 := by simp [pellSevenX_add_two]
  rw [hx2] at h
  exact ⟨h.1, h.2⟩

/-- Concrete counterexample at `n = 4` to the `b = 256` remainder–remainder formula for `x(n)`:
evaluates to `32258 ≠ 32257`. -/
theorem counterexample_pellSevenX_modMod_at_four :
    (((256 : ℤ) ^ (4 + Nat.ceil ((4 : ℝ) / 2)) - (256 : ℤ) ^ (4 ^ 2 + 2 * 4) +
        8 * (256 : ℤ) ^ (4 ^ 2 + 4)) %
        ((256 : ℤ) ^ (2 * 4) - 16 * (256 : ℤ) ^ 4 + 1)) % (256 : ℤ) ^ 4 = 32258 ∧
      (((256 : ℤ) ^ (4 + Nat.ceil ((4 : ℝ) / 2)) - (256 : ℤ) ^ (4 ^ 2 + 2 * 4) +
        8 * (256 : ℤ) ^ (4 ^ 2 + 4)) %
        ((256 : ℤ) ^ (2 * 4) - 16 * (256 : ℤ) ^ 4 + 1)) % (256 : ℤ) ^ 4 ≠
        pellX pellSevenFund 4 := by
  have h := counterexample_pellSevenX_modMod_even (n := 4) (by decide) (by decide) (by decide)
  have hx4 : pellX pellSevenFund 4 = 32257 := by simp [pellSevenX_add_two]
  rw [hx4] at h
  exact ⟨h.1, h.2⟩

/-- Repaired `b = 256` remainder–remainder representation for `x(n)` (`X ^ 2 - 7 * Y ^ 2 = 1`):
valid for every `n` satisfying `n % 2 = 1 ∨ 530 ≤ n`. -/
theorem pellSevenX_modMod_twoFiveSix {n : ℕ} (hn : n % 2 = 1 ∨ 530 ≤ n) :
    (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (256 : ℤ) ^ (n ^ 2 + 2 * n) +
        8 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n =
      pellX pellSevenFund n := by
  rw [natCeil_div_two_eq]
  have hn1 : 1 ≤ n := by omega
  have hxn_pos : 0 < pellX pellSevenFund n := pellSevenX_pos n
  have hxn_lt : pellX pellSevenFund n < (256 : ℤ) ^ n := by
    refine (pellSevenX_le_sixteen_pow n).trans_lt ?_
    rw [← sixteen_pow_eq_twoFiveSix]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  have hsucc_le : pellX pellSevenFund (n + 1) ≤ (256 : ℤ) ^ ((n + 1) / 2) := by
    rcases hn with hodd | h530
    · have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ (n + 1) := by
        rw [← sixteen_pow_eq_twoFiveSix, show 2 * ((n + 1) / 2) = n + 1 by omega]
      rw [hceil]
      have hle := pellSevenX_le_eight_mul_pow (by omega : 1 ≤ n + 1)
      have hnn : (0 : ℤ) ≤ (16 : ℤ) ^ n := by positivity
      rw [Nat.add_sub_cancel] at hle
      rw [pow_succ']
      linarith
    · rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ n := by
          rw [show (n + 1) / 2 = n / 2 by omega, ← sixteen_pow_eq_twoFiveSix,
            show 2 * (n / 2) = n by omega]
        rw [hceil]
        exact (pellSevenX_succ_lt_sixteen_pow_of_ge h530).le
      · have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ (n + 1) := by
          rw [← sixteen_pow_eq_twoFiveSix, show 2 * ((n + 1) / 2) = n + 1 by omega]
        rw [hceil]
        have hle := pellSevenX_le_eight_mul_pow (by omega : 1 ≤ n + 1)
        have hnn : (0 : ℤ) ≤ (16 : ℤ) ^ n := by positivity
        rw [Nat.add_sub_cancel] at hle
        rw [pow_succ']
        linarith
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · norm_num [pellX_one]
  · have hhalf : (256 : ℤ) ^ ((n + 1) / 2) ≤ (256 : ℤ) ^ (n - 1) :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hpow : (256 : ℤ) ^ n = 256 * (256 : ℤ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    have hprev : (256 : ℤ) ≤ (256 : ℤ) ^ (n - 1) := by
      calc (256 : ℤ) = 256 ^ 1 := by norm_num
        _ ≤ (256 : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by decide) (by omega)
    have h256_diff : (256 : ℤ) ^ ((n + 1) / 2) ≤ (256 : ℤ) ^ n - 17 := by linarith
    have h256_pos : (0 : ℤ) < (256 : ℤ) ^ n := by positivity
    have hsucc_pos : 0 < pellX pellSevenFund (n + 1) := pellSevenX_pos (n + 1)
    have hmod := pell_modMod_of_bounds isHomogRecurrence_pellSevenX hn1
      ((256 : ℤ) ^ ((n + 1) / 2)) ((256 : ℤ) ^ n) hxn_pos.le hxn_lt
      (by nlinarith) (by nlinarith)
    obtain ⟨hnum, hden⟩ := pellSevenX_modMod_num_den n
    rw [hnum, hden] at hmod
    exact hmod

/-- Real-equality form of `pellSevenX_modMod_twoFiveSix`. -/
theorem real_pellSevenX_modMod_twoFiveSix {n : ℕ} (hn : n % 2 = 1 ∨ 530 ≤ n) :
    (((((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (256 : ℤ) ^ (n ^ 2 + 2 * n) +
        8 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n : ℤ) : ℝ) =
      (pellX pellSevenFund n : ℝ) :=
  congrArg (Int.cast : ℤ → ℝ) (pellSevenX_modMod_twoFiveSix hn)

/-- Exact validity domain (`n % 2 = 1 ∨ 530 ≤ n`) for the `b = 256` remainder–remainder formula
for `x(n)`. -/
theorem pellSevenX_modMod_twoFiveSix_iff (n : ℕ) :
    n % 2 = 1 ∨ 530 ≤ n ↔
      (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - (256 : ℤ) ^ (n ^ 2 + 2 * n) +
          8 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n =
        pellX pellSevenFund n := by
  constructor
  · exact pellSevenX_modMod_twoFiveSix
  · intro heq
    by_contra hn
    rcases (by omega : n = 0 ∨ (2 ≤ n ∧ n ≤ 528 ∧ n % 2 = 0)) with rfl | ⟨hn2, hn528, heven⟩
    · simp at heq
    · exact (counterexample_pellSevenX_modMod_even hn2 hn528 heven).2 heq

private lemma pellSevenY_modMod_num_den (n : ℕ) :
    (256 : ℤ) ^ n * (256 : ℤ) ^ ((n + 1) / 2) - ((256 : ℤ) ^ n) ^ (n + 1) *
        (pellY pellSevenFund 0 * (256 : ℤ) ^ n +
          (-16 * pellY pellSevenFund 0 + pellY pellSevenFund 1)) =
      (256 : ℤ) ^ (n + (n + 1) / 2) - 3 * (256 : ℤ) ^ (n ^ 2 + n) ∧
      ((256 : ℤ) ^ n) ^ 2 - 16 * (256 : ℤ) ^ n + 1 =
        (256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1 := by
  refine ⟨?_, by rw [pow_two_mul_int]⟩
  rw [pellY_zero, pellY_one, pellSevenFund_y, ← pow_add, pow_mul_succ_int,
    show n * (n + 1) = n ^ 2 + n by ring]
  ring

/-- Universal even counterexample to the `b = 256` remainder–remainder formula for `y(n)`: for
every even `n` with `2 ≤ n ≤ 280`, the expression evaluates to `pellY pellSevenFund n + 1`. -/
theorem counterexample_pellSevenY_modMod_even {n : ℕ} (hn2 : 2 ≤ n) (hn280 : n ≤ 280)
    (heven : n % 2 = 0) :
    (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - 3 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n =
      pellY pellSevenFund n + 1 ∧
    (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - 3 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n ≠
      pellY pellSevenFund n := by
  rw [natCeil_div_two_eq]
  have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ n := by
    rw [show (n + 1) / 2 = n / 2 by omega, ← sixteen_pow_eq_twoFiveSix,
      show 2 * (n / 2) = n by omega]
  have h16_lt_succ : (16 : ℤ) ^ n < pellY pellSevenFund (n + 1) :=
    sixteen_pow_lt_pellSevenY_succ_of_le hn2 hn280
  have hsucc_le : pellY pellSevenFund (n + 1) ≤ 8 * (16 : ℤ) ^ n := by
    have hlt := two_mul_pellSevenY_lt_pellSevenX (n + 1)
    have hyn : 0 ≤ pellY pellSevenFund (n + 1) := pellSevenY_nonneg (n + 1)
    have hle := pellSevenX_le_eight_mul_pow (by omega : 1 ≤ n + 1)
    rw [Nat.add_sub_cancel] at hle
    linarith
  have hyn_nn : 0 ≤ pellY pellSevenFund n := pellSevenY_nonneg n
  have hyn_le : pellY pellSevenFund n ≤ (16 : ℤ) ^ n := by
    have hlt := two_mul_pellSevenY_lt_pellSevenX n
    linarith [pellSevenX_le_sixteen_pow n]
  have h256_eq : (256 : ℤ) ^ n = (16 : ℤ) ^ n * (16 : ℤ) ^ n := by
    rw [← sixteen_pow_eq_twoFiveSix, ← pow_two_mul_int, sq]
  have h16_ge256 : (256 : ℤ) ≤ (16 : ℤ) ^ n := by
    calc (256 : ℤ) = 16 ^ 2 := by norm_num
      _ ≤ (16 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn2
  have h256_pos : (0 : ℤ) < (256 : ℤ) ^ n := by positivity
  have hlin_lo :
      0 ≤ (256 : ℤ) ^ n - 16 + (16 : ℤ) ^ n - pellY pellSevenFund (n + 1) := by
    rw [h256_eq]
    nlinarith
  have hlin_hi :
      (256 : ℤ) ^ n - 16 + (16 : ℤ) ^ n - pellY pellSevenFund (n + 1) ≤ (256 : ℤ) ^ n - 17 := by
    linarith
  have hshift := pell_modMod_shift_eval isHomogRecurrence_pellSevenY (by omega : 1 ≤ n)
    ((256 : ℤ) ^ ((n + 1) / 2)) ((256 : ℤ) ^ n) (by omega)
    (by nlinarith)
    (by rw [hceil]; nlinarith [hlin_lo])
    (by rw [hceil]; nlinarith [hlin_hi])
  obtain ⟨hnum, hden⟩ := pellSevenY_modMod_num_den n
  rw [hnum, hden] at hshift
  exact ⟨hshift, by omega⟩

/-- Concrete counterexample at `n = 2` to the `b = 256` remainder–remainder formula for `y(n)`:
evaluates to `49 ≠ 48`. -/
theorem counterexample_pellSevenY_modMod_at_two :
    (((256 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - 3 * (256 : ℤ) ^ (2 ^ 2 + 2)) %
        ((256 : ℤ) ^ (2 * 2) - 16 * (256 : ℤ) ^ 2 + 1)) % (256 : ℤ) ^ 2 = 49 ∧
      (((256 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) - 3 * (256 : ℤ) ^ (2 ^ 2 + 2)) %
        ((256 : ℤ) ^ (2 * 2) - 16 * (256 : ℤ) ^ 2 + 1)) % (256 : ℤ) ^ 2 ≠
        pellY pellSevenFund 2 := by
  have h := counterexample_pellSevenY_modMod_even (n := 2) (by decide) (by decide) (by decide)
  have hy2 : pellY pellSevenFund 2 = 48 := by simp [pellSevenY_add_two]
  rw [hy2] at h
  exact ⟨h.1, h.2⟩

/-- Concrete counterexample at `n = 4` to the `b = 256` remainder–remainder formula for `y(n)`:
evaluates to `12193 ≠ 12192`. -/
theorem counterexample_pellSevenY_modMod_at_four :
    (((256 : ℤ) ^ (4 + Nat.ceil ((4 : ℝ) / 2)) - 3 * (256 : ℤ) ^ (4 ^ 2 + 4)) %
        ((256 : ℤ) ^ (2 * 4) - 16 * (256 : ℤ) ^ 4 + 1)) % (256 : ℤ) ^ 4 = 12193 ∧
      (((256 : ℤ) ^ (4 + Nat.ceil ((4 : ℝ) / 2)) - 3 * (256 : ℤ) ^ (4 ^ 2 + 4)) %
        ((256 : ℤ) ^ (2 * 4) - 16 * (256 : ℤ) ^ 4 + 1)) % (256 : ℤ) ^ 4 ≠
        pellY pellSevenFund 4 := by
  have h := counterexample_pellSevenY_modMod_even (n := 4) (by decide) (by decide) (by decide)
  have hy4 : pellY pellSevenFund 4 = 12192 := by simp [pellSevenY_add_two]
  rw [hy4] at h
  exact ⟨h.1, h.2⟩

/-- Repaired `b = 256` remainder–remainder representation for `y(n)` (`X ^ 2 - 7 * Y ^ 2 = 1`):
valid for `n = 0`, every odd `n`, and every `n ≥ 282`. -/
theorem pellSevenY_modMod_twoFiveSix {n : ℕ} (hn : n = 0 ∨ n % 2 = 1 ∨ 282 ≤ n) :
    (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - 3 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n =
      pellY pellSevenFund n := by
  rw [natCeil_div_two_eq]
  rcases hn with rfl | hn_pos
  · simp [pellY_zero]
  · have hn1 : 1 ≤ n := by omega
    have hyn_nn : 0 ≤ pellY pellSevenFund n := pellSevenY_nonneg n
    have hyn_lt : pellY pellSevenFund n < (256 : ℤ) ^ n := by
      have hlt := two_mul_pellSevenY_lt_pellSevenX n
      have hx_le := pellSevenX_le_sixteen_pow n
      have hlt2 : (16 : ℤ) ^ n < (256 : ℤ) ^ n := by
        rw [← sixteen_pow_eq_twoFiveSix]
        exact pow_lt_pow_right₀ (by decide) (by omega)
      linarith
    have hsucc_le : pellY pellSevenFund (n + 1) ≤ (256 : ℤ) ^ ((n + 1) / 2) := by
      rcases hn_pos with hodd | h282
      · have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ (n + 1) := by
          rw [← sixteen_pow_eq_twoFiveSix, show 2 * ((n + 1) / 2) = n + 1 by omega]
        rw [hceil]
        have hlt := two_mul_pellSevenY_lt_pellSevenX (n + 1)
        have hyn1 : 0 ≤ pellY pellSevenFund (n + 1) := pellSevenY_nonneg (n + 1)
        have hle := pellSevenX_le_eight_mul_pow (by omega : 1 ≤ n + 1)
        rw [Nat.add_sub_cancel] at hle
        rw [pow_succ']
        linarith
      · rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
        · have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ n := by
            rw [show (n + 1) / 2 = n / 2 by omega, ← sixteen_pow_eq_twoFiveSix,
              show 2 * (n / 2) = n by omega]
          rw [hceil]
          exact (pellSevenY_succ_lt_sixteen_pow_of_ge h282).le
        · have hceil : (256 : ℤ) ^ ((n + 1) / 2) = (16 : ℤ) ^ (n + 1) := by
            rw [← sixteen_pow_eq_twoFiveSix, show 2 * ((n + 1) / 2) = n + 1 by omega]
          rw [hceil]
          have hlt := two_mul_pellSevenY_lt_pellSevenX (n + 1)
          have hyn1 : 0 ≤ pellY pellSevenFund (n + 1) := pellSevenY_nonneg (n + 1)
          have hle := pellSevenX_le_eight_mul_pow (by omega : 1 ≤ n + 1)
          rw [Nat.add_sub_cancel] at hle
          rw [pow_succ']
          linarith
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · norm_num [pellY_one]
    · have hhalf : (256 : ℤ) ^ ((n + 1) / 2) ≤ (256 : ℤ) ^ (n - 1) :=
        pow_le_pow_right₀ (by decide) (by omega)
      have hpow : (256 : ℤ) ^ n = 256 * (256 : ℤ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]
      have hprev : (256 : ℤ) ≤ (256 : ℤ) ^ (n - 1) := by
        calc (256 : ℤ) = 256 ^ 1 := by norm_num
          _ ≤ (256 : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by decide) (by omega)
      have h256_diff : (256 : ℤ) ^ ((n + 1) / 2) ≤ (256 : ℤ) ^ n - 17 := by linarith
      have h256_pos : (0 : ℤ) < (256 : ℤ) ^ n := by positivity
      have hsucc_nn : 0 ≤ pellY pellSevenFund (n + 1) := pellSevenY_nonneg (n + 1)
      have hmod := pell_modMod_of_bounds isHomogRecurrence_pellSevenY hn1
        ((256 : ℤ) ^ ((n + 1) / 2)) ((256 : ℤ) ^ n) hyn_nn hyn_lt
        (by nlinarith) (by nlinarith)
      obtain ⟨hnum, hden⟩ := pellSevenY_modMod_num_den n
      rw [hnum, hden] at hmod
      exact hmod

/-- Real-equality form of `pellSevenY_modMod_twoFiveSix`. -/
theorem real_pellSevenY_modMod_twoFiveSix {n : ℕ} (hn : n = 0 ∨ n % 2 = 1 ∨ 282 ≤ n) :
    (((((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - 3 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n : ℤ) : ℝ) =
      (pellY pellSevenFund n : ℝ) :=
  congrArg (Int.cast : ℤ → ℝ) (pellSevenY_modMod_twoFiveSix hn)

/-- Exact validity domain (`n = 0 ∨ n % 2 = 1 ∨ 282 ≤ n`) for the `b = 256`
remainder–remainder formula for `y(n)`. -/
theorem pellSevenY_modMod_twoFiveSix_iff (n : ℕ) :
    n = 0 ∨ n % 2 = 1 ∨ 282 ≤ n ↔
      (((256 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) - 3 * (256 : ℤ) ^ (n ^ 2 + n)) %
        ((256 : ℤ) ^ (2 * n) - 16 * (256 : ℤ) ^ n + 1)) % (256 : ℤ) ^ n =
        pellY pellSevenFund n := by
  constructor
  · exact pellSevenY_modMod_twoFiveSix
  · intro heq
    by_contra hn
    have hbounds : 2 ≤ n ∧ n ≤ 280 ∧ n % 2 = 0 := by omega
    exact (counterexample_pellSevenY_modMod_even hbounds.1 hbounds.2.1 hbounds.2.2).2 heq

end PellSevenFormulas

end Papers.arxiv_2406_06436

end
