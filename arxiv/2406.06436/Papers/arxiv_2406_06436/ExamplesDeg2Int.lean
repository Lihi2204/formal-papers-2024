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
# Section 9.3 Examples: Degree-2 Integer Sequences

This module formalizes the explicit remainder–quotient and remainder–remainder arithmetic term
formulas in Section 9.3 of `arXiv:2406.06436` for two oscillating degree-`2` integer sequences:

* **Generalized Gaussian Fibonacci integers** (`genGaussFib`, OEIS A088137) shifted by
  `3 ^ (n + 1)` (`genGaussFibShift`), with `b = 32` remainder–quotient and `b = 128`
  remainder–remainder representations;
* **OEIS A002249** (`a002249Seq`) shifted by `2 ^ (n + 1)` (`a002249Shift`), with `b = 8`
  remainder–quotient and `b = 32` remainder–remainder representations.

## Main declarations

* `genGaussFib`, `genGaussFibShift`, `isHomogRecurrence_genGaussFib`,
  `isHomogRecurrence_genGaussFibShift`, `abs_genGaussFib_le`, `genGaussFibShift_pos`,
  `genGaussFibShift_le`: sequence definitions, shifted degree-`3` recurrence, and growth bounds
  for OEIS A088137.
* `counterexample_genGaussFibShift_modDiv_at_two`, `genGaussFibShift_modDiv_thirtyTwo`,
  `floor_genGaussFibShift_modDiv_thirtyTwo`, `genGaussFib_modDiv_thirtyTwo`,
  `floor_genGaussFib_modDiv_thirtyTwo`, `genGaussFib_modMod_oneTwoEight`,
  `real_genGaussFib_modMod_oneTwoEight`: `b = 32` refutation at `n = 2`, repaired `b = 32`
  remainder–quotient formulas for `n = 1` and `n ≥ 3`, and `b = 128` remainder–remainder formulas
  for `n ≥ 1`.
* `a002249Seq`, `a002249Shift`, `isHomogRecurrence_a002249Seq`,
  `isHomogRecurrence_a002249Shift`, `a002249Seq_quad_invariant`, `a002249Seq_sq_le`,
  `abs_a002249Seq_le`, `a002249Shift_pos`, `a002249Shift_le`: sequence definitions, shifted
  degree-`3` recurrence, quadratic invariant, and growth bounds for OEIS A002249.
* `a002249_modDiv_eight`, `floor_a002249_modDiv_eight`, `a002249_modMod_thirtyTwo`,
  `real_a002249_modMod_thirtyTwo`: `b = 8` remainder–quotient and `b = 32` remainder–remainder
  formulas for OEIS A002249 (`n ≥ 1`).

## Source correspondence

* Section 9.3 (`arXiv:2406.06436`): all declarations in this module.

## Formalization notes

* In Section 9.3 (`arXiv:2406.06436`), the `b = 32` remainder–quotient formula for the shifted
  generalized Gaussian Fibonacci sequence `t(n) = s(n) + 3 ^ (n + 1)` (`OEIS A088137`) is claimed
  for all `n ≥ 1`, but fails at `n = 2` (`counterexample_genGaussFibShift_modDiv_at_two`), where
  the formula gives `28 ≠ 29 = t(2)` (and `1 ≠ 2 = s(2)`), because
  `32 ^ 1 = 32 < 9 * t(1) - 9 * t(0) = 63`. The formula holds for `n = 1` and all `n ≥ 3`
  (`genGaussFibShift_modDiv_thirtyTwo`–`floor_genGaussFib_modDiv_thirtyTwo`).
* In the same proposition, the source text contains minor typesetting omissions `\lfloor n/2`
  and `9 128^n` in the `b = 128` remainder–remainder formula; the intended expression holds for
  all `n ≥ 1` (`genGaussFib_modMod_oneTwoEight`, `real_genGaussFib_modMod_oneTwoEight`).
-/

public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial

section Helpers

private lemma pow_two_mul_int (b : ℤ) (n : ℕ) : (b ^ n) ^ 2 = b ^ (2 * n) := by
  rw [← pow_mul, mul_comm n 2]

private lemma pow_three_mul_int (b : ℤ) (n : ℕ) : (b ^ n) ^ 3 = b ^ (3 * n) := by
  rw [← pow_mul, mul_comm n 3]

private lemma pow_sq_int (b : ℤ) (n : ℕ) : (b ^ n) ^ n = b ^ (n ^ 2) := by
  rw [← pow_mul, sq]

private lemma pow_mul_succ_int (b : ℤ) (n : ℕ) : (b ^ n) ^ (n + 1) = b ^ (n * (n + 1)) := by
  rw [← pow_mul]

private lemma eval_recurrencePoly_deg3_shift (α₁ a x : ℤ) :
    (recurrencePoly 3 ![α₁, a, -a]).eval x = x ^ 3 + α₁ * x ^ 2 + a * x - a := by
  rw [recurrencePoly_three]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

private lemma remPoly_sum_deg3_shift {α₁ a : ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 3 ![α₁, a, -a] s) {k : ℕ} (hk : 2 ≤ k) (x : ℤ) :
    ∑ i ∈ Finset.range (3 - 1), (remPoly 3 ![α₁, a, -a] s k).coeff i * x ^ i =
      (-a) * s k + (a * s k - a * s (k - 1)) * x := by
  rw [show (3 - 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  rw [remPoly_three α₁ a (-a) hs hk]
  conv_lhs =>
    simp only [coeff_add, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      pow_zero, pow_one, mul_one]
    norm_num
  ring

private lemma eval_remPoly_deg3_shift {α₁ a : ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 3 ![α₁, a, -a] s) {k : ℕ} (hk : 2 ≤ k) (x : ℤ) :
    (remPoly 3 ![α₁, a, -a] s k).eval x =
      -(s (k + 1) * x ^ 2) + (a * s k - a * s (k - 1)) * x - a * s k := by
  rw [remPoly_three α₁ a (-a) hs hk]
  simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_pow]
  ring

private lemma modDiv_deg3_of_shifted_bounds {α₁ a : ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 3 ![α₁, a, -a] s) {n b : ℕ} (hn : 3 ≤ n) (hb : 3 ≤ b)
    (ha : 0 < a) (hs2 : 0 < s (n - 2)) (hs1 : 0 < s (n - 1)) (hsn : 0 < s n)
    (h1 : a * s (n - 1) ≤ (b : ℤ) ^ ((n + 1) / 2))
    (h2 : a * s (n - 2) ≤ (b : ℤ) ^ ((n + 1) / 2))
    (hsn_ub : s n + 1 - α₁ ≤ (b : ℤ) ^ n) :
    (((b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
        ((b : ℤ) ^ n) ^ n * (numPoly 3 ![α₁, a, -a] s).eval ((b : ℤ) ^ n)) %
      (recurrencePoly 3 ![α₁, a, -a]).eval ((b : ℤ) ^ n)) / (b : ℤ) ^ (2 * n) = s n := by
  set x : ℤ := (b : ℤ) ^ n
  set cpow : ℤ := (b : ℤ) ^ ((n + 1) / 2)
  set corr : ℤ := (b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2))
  have hk : 2 ≤ n - 1 := by omega
  have hkn : n - 1 + 1 = n := by omega
  have hx_pos : 0 < x := by positivity
  have hcorr_eq : corr = x * cpow := by
    simp only [corr, x, cpow, natCeil_div_two_eq, pow_add]
  have hceil_le : cpow ≤ (b : ℤ) ^ (n - 1) :=
    pow_le_pow_right₀ (by omega) (by omega)
  have hxp : x = (b : ℤ) * (b : ℤ) ^ (n - 1) := by
    dsimp [x]; rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hrem_eq :
      corr - ∑ i ∈ Finset.range (3 - 1),
          (remPoly 3 ![α₁, a, -a] s (n - 1)).coeff i * x ^ i =
        x * (cpow - a * s (n - 1) + a * s (n - 2)) + a * s (n - 1) := by
    rw [remPoly_sum_deg3_shift hs hk x, hcorr_eq, show n - 1 - 1 = n - 2 by omega]
    ring
  have has2_pos : 0 < a * s (n - 2) := mul_pos ha hs2
  have has1_pos : 0 < a * s (n - 1) := mul_pos ha hs1
  have hr0 :
      0 ≤ corr - ∑ i ∈ Finset.range (3 - 1),
          (remPoly 3 ![α₁, a, -a] s (n - 1)).coeff i * x ^ i := by
    rw [hrem_eq]
    have hmid : 0 ≤ cpow - a * s (n - 1) + a * s (n - 2) := by linarith
    nlinarith
  have hrx :
      corr - ∑ i ∈ Finset.range (3 - 1),
          (remPoly 3 ![α₁, a, -a] s (n - 1)).coeff i * x ^ i < x ^ (3 - 1) := by
    rw [hrem_eq]
    have hmid : cpow - a * s (n - 1) + a * s (n - 2) < 2 * (b : ℤ) ^ (n - 1) := by linarith
    have hm1 : x * (cpow - a * s (n - 1) + a * s (n - 2)) <
        x * (2 * (b : ℤ) ^ (n - 1)) := mul_lt_mul_of_pos_left hmid hx_pos
    have hm2 : a * s (n - 1) ≤ (b : ℤ) ^ (n - 1) := h1.trans hceil_le
    have hpow_pos : (0 : ℤ) < (b : ℤ) ^ (n - 1) := by positivity
    have hx_ge1 : (1 : ℤ) ≤ x := by linarith
    have hm2' : a * s (n - 1) ≤ x * (b : ℤ) ^ (n - 1) :=
      hm2.trans (le_mul_of_one_le_left hpow_pos.le hx_ge1)
    have hb3 : (3 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hmul_b : x * (3 * (b : ℤ) ^ (n - 1)) ≤ x * ((b : ℤ) * (b : ℤ) ^ (n - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb3 hpow_pos.le) hx_pos.le
    have h3 : x * (2 * (b : ℤ) ^ (n - 1)) + x * (b : ℤ) ^ (n - 1) =
        x * (3 * (b : ℤ) ^ (n - 1)) := by ring
    have hsq : x ^ (3 - 1) = x * ((b : ℤ) * (b : ℤ) ^ (n - 1)) := by
      rw [show (3 - 1 : ℕ) = 2 by rfl, sq, ← hxp]
    linarith
  have hM_eq :
      corr - (remPoly 3 ![α₁, a, -a] s (n - 1)).eval x =
        s n * x ^ 2 +
          (corr - ∑ i ∈ Finset.range (3 - 1),
            (remPoly 3 ![α₁, a, -a] s (n - 1)).coeff i * x ^ i) := by
    rw [eval_remPoly_deg3_shift hs hk x, remPoly_sum_deg3_shift hs hk x, hkn]
    ring
  have hM0 : 0 ≤ corr - (remPoly 3 ![α₁, a, -a] s (n - 1)).eval x := by
    rw [hM_eq]; nlinarith [sq_nonneg x]
  have hMB :
      corr - (remPoly 3 ![α₁, a, -a] s (n - 1)).eval x <
        (recurrencePoly 3 ![α₁, a, -a]).eval x := by
    rw [eval_recurrencePoly_deg3_shift α₁ a x, hM_eq]
    have hsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    have hmul : (s n + 1) * x ^ 2 ≤ (x + α₁) * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hsq_pos.le
    have hx_gt1 : 1 < x := by
      have : (b : ℤ) ^ (n - 1) ≥ 1 := one_le_pow₀ (by omega)
      have : (3 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
      nlinarith
    have hax : 0 < a * x - a := by nlinarith
    have hrx2 :
        corr - ∑ i ∈ Finset.range (3 - 1),
            (remPoly 3 ![α₁, a, -a] s (n - 1)).coeff i * x ^ i < x ^ 2 := by
      simpa using hrx
    nlinarith
  have hmod := modDiv_eq_of_bounds (by decide : 2 ≤ 3) ![α₁, a, -a] hs hk corr x hr0 hrx hM0 hMB
  dsimp only [x, corr] at hmod
  rw [hkn, show ((b : ℤ) ^ n) ^ (3 - 1) = (b : ℤ) ^ (2 * n) by
    rw [show (3 - 1 : ℕ) = 2 by rfl, pow_two_mul_int]] at hmod
  exact hmod

private lemma modMod_deg3_of_shifted_bounds {α₁ a : ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 3 ![α₁, a, -a] s) {n b : ℕ} (hn : 2 ≤ n) (hb : 8 ≤ b)
    (ha : 0 < a) (hα₁ : -α₁ ≤ (b : ℤ))
    (hs_prev : 0 < s (n - 1)) (hsn : 0 < s n) (hs_succ : 0 < s (n + 1))
    (hasn : a * s n < (b : ℤ) ^ n)
    (hs_succ_ub : s (n + 1) ≤ (b : ℤ) ^ (n - 1))
    (has_prev_ub : a * s (n - 1) ≤ (b : ℤ) ^ (n - 1)) :
    ((((b : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          ((b : ℤ) ^ n) ^ (n + 1) * (numPoly 3 ![α₁, a, -a] s).eval ((b : ℤ) ^ n)) %
        (recurrencePoly 3 ![α₁, a, -a]).eval ((b : ℤ) ^ n)) % (b : ℤ) ^ n) / a = s n ∧
    1 / (a : ℝ) *
      (((((b : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          ((b : ℤ) ^ n) ^ (n + 1) * (numPoly 3 ![α₁, a, -a] s).eval ((b : ℤ) ^ n)) %
        (recurrencePoly 3 ![α₁, a, -a]).eval ((b : ℤ) ^ n)) %
        (b : ℤ) ^ n : ℤ) : ℝ) = (s n : ℝ) := by
  set x : ℤ := (b : ℤ) ^ n
  set q₀ : ℤ := (b : ℤ) ^ (n + n / 2)
  set P : ℤ := (b : ℤ) ^ (3 * n - 1)
  have hα_last : (![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩ = -a := rfl
  have hne : (![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩ ≠ 0 := by rw [hα_last]; omega
  have hsign : Int.sign ((![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩) = -1 := by
    rw [hα_last]; exact Int.sign_eq_neg_one_of_neg (by omega)
  have habs : |((![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩)| = a := by
    rw [hα_last, abs_neg, abs_of_pos ha]
  have habsR : |((![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩ : ℝ)| = (a : ℝ) := by
    rw [← Int.cast_abs, habs]
  have hx_pos : 0 < x := by positivity
  have hP_pos : 0 < P := by positivity
  have hx_le_q0 : x ≤ q₀ := pow_le_pow_right₀ (by omega) (Nat.le_add_right n (n / 2))
  have hq0_le : q₀ ≤ (b : ℤ) ^ (2 * n - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hM_eq :
      x * q₀ + Int.sign ((![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩) *
          (remPoly 3 ![α₁, a, -a] s n).eval x =
        s (n + 1) * x ^ 2 + (q₀ - a * s n + a * s (n - 1)) * x + a * s n := by
    rw [hsign, eval_remPoly_deg3_shift hs hn x]; ring
  have hM0 :
      0 ≤ x * q₀ + Int.sign ((![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩) *
          (remPoly 3 ![α₁, a, -a] s n).eval x := by
    rw [hM_eq]
    have hap : 0 < a * s (n - 1) := mul_pos ha hs_prev
    have han : 0 < a * s n := mul_pos ha hsn
    have hmid : 0 ≤ q₀ - a * s n + a * s (n - 1) := by linarith
    nlinarith [sq_nonneg x]
  have hMB :
      x * q₀ + Int.sign ((![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩) *
          (remPoly 3 ![α₁, a, -a] s n).eval x <
        (recurrencePoly 3 ![α₁, a, -a]).eval x := by
    rw [hM_eq, eval_recurrencePoly_deg3_shift α₁ a x]
    have htsucc_x2 : s (n + 1) * x ^ 2 ≤ P := by
      have hx2P : (b : ℤ) ^ (n - 1) * x ^ 2 = P := by
        dsimp [x, P]; rw [pow_two_mul_int, ← pow_add, show n - 1 + 2 * n = 3 * n - 1 by omega]
      exact (mul_le_mul_of_nonneg_right hs_succ_ub (sq_nonneg x)).trans_eq hx2P
    have hq0_x : q₀ * x ≤ P := by
      have h1 := mul_le_mul_of_nonneg_right hq0_le hx_pos.le
      have h2 : (b : ℤ) ^ (2 * n - 1) * x = P := by
        dsimp [x, P]; rw [← pow_add, show 2 * n - 1 + n = 3 * n - 1 by omega]
      exact h1.trans_eq h2
    have hprev_x : a * s (n - 1) * x ≤ P := by
      have hxP : (b : ℤ) ^ (n - 1) * x ≤ P := by
        dsimp [x, P]; rw [← pow_add]; exact pow_le_pow_right₀ (by omega) (by omega)
      exact (mul_le_mul_of_nonneg_right has_prev_ub hx_pos.le).trans hxP
    have han_P : a * s n ≤ P :=
      hasn.le.trans (pow_le_pow_right₀ (by omega) (by omega))
    have han_x_nn : 0 ≤ a * s n * x := mul_nonneg (mul_pos ha hsn).le hx_pos.le
    have hx3_eq : x ^ 3 = (b : ℤ) * P := by
      dsimp [x, P]; rw [pow_three_mul_int, ← pow_succ', show 3 * n - 1 + 1 = 3 * n by omega]
    have hα1_x2 : (-α₁) * x ^ 2 ≤ P := by
      have hx2_le : x ^ 2 ≤ (b : ℤ) ^ (3 * n - 2) := by
        dsimp [x]; rw [pow_two_mul_int]; exact pow_le_pow_right₀ (by omega) (by omega)
      have hP2 : P = (b : ℤ) * (b : ℤ) ^ (3 * n - 2) := by
        dsimp [P]; rw [← pow_succ', show 3 * n - 2 + 1 = 3 * n - 1 by omega]
      have hb_nn : (0 : ℤ) ≤ (b : ℤ) ^ (3 * n - 2) := by positivity
      calc
        (-α₁) * x ^ 2 ≤ (b : ℤ) * x ^ 2 := mul_le_mul_of_nonneg_right hα₁ (sq_nonneg x)
        _ ≤ (b : ℤ) * (b : ℤ) ^ (3 * n - 2) := mul_le_mul_of_nonneg_left hx2_le (by omega)
        _ = P := hP2.symm
    have hax : 0 < a * x - a := by
      have hb8 : (8 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
      have hx_ge : (8 : ℤ) ≤ x := by
        calc (8 : ℤ) ≤ (b : ℤ) ^ 1 := by simpa using hb8
          _ ≤ x := pow_le_pow_right₀ (by omega) (by omega)
      nlinarith
    have hb8 : (8 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    nlinarith
  have hsnx : |((![α₁, a, -a] : Fin 3 → ℤ) ⟨2, by decide⟩)| * s n < x := by rw [habs]; exact hasn
  have hmodZ := modMod_eq_of_bounds (by decide : 2 ≤ 3) ![α₁, a, -a] hne hs hn q₀ x hsn.le
    hsnx hM0 hMB
  have hmodR := real_modMod_eq_of_bounds (by decide : 2 ≤ 3) ![α₁, a, -a] hne hs hn q₀ x hsn.le
    hsnx hM0 hMB
  have hcorr : x * q₀ = (b : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) := by
    dsimp [x, q₀]
    rw [natFloor_div_two_eq, ← pow_add, show n + (n + n / 2) = 2 * n + n / 2 by omega]
  rw [hsign, habs, neg_one_mul, sub_neg_eq_add, hcorr] at hmodZ
  rw [hsign, habsR, neg_one_mul, sub_neg_eq_add, hcorr] at hmodR
  exact ⟨hmodZ, hmodR⟩

end Helpers

section GenGaussFib

/-- The generalized Gaussian Fibonacci integer sequence (OEIS A088137), defined by `s 0 = 0`,
`s 1 = 1`, and `s (n + 2) = 2 * s (n + 1) - 3 * s n`. -/
def genGaussFib : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * genGaussFib (n + 1) - 3 * genGaussFib n

/-- Definitional formula for `genGaussFib`. -/
theorem genGaussFib_def (n : ℕ) :
    genGaussFib n = match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => 2 * genGaussFib (k + 1) - 3 * genGaussFib k := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base value `genGaussFib 0 = 0`. -/
@[simp, grind =]
theorem genGaussFib_zero : genGaussFib 0 = 0 := by rfl

/-- Base value `genGaussFib 1 = 1`. -/
@[simp, grind =]
theorem genGaussFib_one : genGaussFib 1 = 1 := by rfl

/-- Recurrence relation for `genGaussFib`. -/
@[simp, grind =]
theorem genGaussFib_add_two (n : ℕ) :
    genGaussFib (n + 2) = 2 * genGaussFib (n + 1) - 3 * genGaussFib n := by rfl

/-- Shifted generalized Gaussian Fibonacci sequence `t(n) = genGaussFib n + 3 ^ (n + 1)`. -/
def genGaussFibShift (n : ℕ) : ℤ := genGaussFib n + 3 ^ (n + 1)

/-- Definitional formula for `genGaussFibShift`. -/
theorem genGaussFibShift_def :
    genGaussFibShift = fun n : ℕ ↦ genGaussFib n + 3 ^ (n + 1) := by rfl

/-- Evaluation formula for `genGaussFibShift`. -/
@[simp, grind =]
theorem genGaussFibShift_apply (n : ℕ) :
    genGaussFibShift n = genGaussFib n + 3 ^ (n + 1) := by rfl

/-- `genGaussFib` satisfies the degree-`2` recurrence `s (n + 2) - 2 * s (n + 1) + 3 * s n = 0`. -/
theorem isHomogRecurrence_genGaussFib :
    IsHomogRecurrence 2 ![-2, 3] genGaussFib := by
  rw [isHomogRecurrence_two_iff]
  intro n
  rw [genGaussFib_add_two]
  ring

/-- `genGaussFibShift` satisfies the degree-`3` recurrence with polynomial
`X ^ 3 - 5 * X ^ 2 + 9 * X - 9`. -/
theorem isHomogRecurrence_genGaussFibShift :
    IsHomogRecurrence 3 ![-5, 9, -9] genGaussFibShift := by
  have h := isHomogRecurrence_genGaussFib.add_pow_succ (3 : ℤ)
  rw [shiftPolyCoeffs_two] at h
  have hcoeff : ![(-2 : ℤ) - 3, 3 - 3 * (-2), -(3 * 3)] = ![-5, 9, -9] := by
    ext i; fin_cases i <;> norm_num
  rw [hcoeff] at h
  simpa only [genGaussFibShift_def] using h

/-- Inductive growth bound `|genGaussFib n| ≤ 3 ^ n` for all `n : ℕ`. -/
theorem abs_genGaussFib_le (n : ℕ) : |genGaussFib n| ≤ (3 : ℤ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more k ih0 ih1 =>
    rw [genGaussFib_add_two]
    have htri : |2 * genGaussFib (k + 1) - 3 * genGaussFib k| ≤
        2 * |genGaussFib (k + 1)| + 3 * |genGaussFib k| := by
      calc
        |2 * genGaussFib (k + 1) - 3 * genGaussFib k|
          ≤ |2 * genGaussFib (k + 1)| + |3 * genGaussFib k| := abs_sub _ _
        _ = 2 * |genGaussFib (k + 1)| + 3 * |genGaussFib k| := by
            rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide, show |(3 : ℤ)| = 3 by decide]
    have hpow : (3 : ℤ) ^ (k + 2) = 2 * (3 : ℤ) ^ (k + 1) + 3 * (3 : ℤ) ^ k := by ring
    linarith

/-- Every term of `genGaussFibShift` is strictly positive. -/
theorem genGaussFibShift_pos (n : ℕ) : 0 < genGaussFibShift n := by
  rw [genGaussFibShift_apply]
  have h := (abs_le.mp (abs_genGaussFib_le n)).1
  have hpow : (0 : ℤ) < (3 : ℤ) ^ n := by positivity
  have h3 : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by ring
  linarith

/-- Upper growth bound `genGaussFibShift n ≤ 4 * 3 ^ n` for all `n : ℕ`. -/
theorem genGaussFibShift_le (n : ℕ) : genGaussFibShift n ≤ 4 * (3 : ℤ) ^ n := by
  rw [genGaussFibShift_apply]
  have h := (abs_le.mp (abs_genGaussFib_le n)).2
  have h3 : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by ring
  linarith

private lemma eval_numPoly_genGaussFibShift (x : ℤ) :
    (numPoly 3 ![-5, 9, -9] genGaussFibShift).eval x = 3 * x ^ 2 - 5 * x + 6 := by
  rw [numPoly_three]
  simp only [genGaussFibShift_apply, genGaussFib_zero, genGaussFib_one, genGaussFib_add_two,
    eval_add, eval_mul, eval_C, eval_X, eval_pow]
  norm_num
  ring

private lemma twelve_mul_three_pow_le_thirtyTwo_ceil {n : ℕ} (hn : 3 ≤ n) :
    (12 : ℤ) * 3 ^ n ≤ 32 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more k ih0 _ =>
    rcases le_or_gt 3 k with hk | hk
    · have h := ih0 hk
      have hdiv : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
      have h32 : (32 : ℤ) ^ ((k + 1) / 2 + 1) = 32 * (32 : ℤ) ^ ((k + 1) / 2) := by ring
      have h3k : (12 : ℤ) * 3 ^ (k + 2) = 9 * ((12 : ℤ) * 3 ^ k) := by ring
      have hpow_nn : (0 : ℤ) ≤ (32 : ℤ) ^ ((k + 1) / 2) := by positivity
      rw [hdiv, h32, h3k]
      linarith
    · have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl <;> norm_num

private lemma twelve_mul_three_pow_le_oneTwoEight_pred {n : ℕ} (hn : 2 ≤ n) :
    (12 : ℤ) * 3 ^ n ≤ 128 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hpow : (128 : ℤ) ^ k = 128 * (128 : ℤ) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpow_nn : (0 : ℤ) ≤ (128 : ℤ) ^ (k - 1) := by positivity
    rw [hpow, show (12 : ℤ) * 3 ^ (k + 1) = 3 * ((12 : ℤ) * 3 ^ k) by ring]
    linarith

private lemma thirtySix_mul_three_pow_lt_oneTwoEight_pow {n : ℕ} (hn : 2 ≤ n) :
    (36 : ℤ) * 3 ^ n < 128 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (36 : ℤ) * 3 ^ (k + 1) = 3 * ((36 : ℤ) * 3 ^ k) := by ring
    have h2 : (128 : ℤ) ^ (k + 1) = 128 * (128 : ℤ) ^ k := by ring
    have hpow_pos : (0 : ℤ) < (128 : ℤ) ^ k := by positivity
    linarith

/-- **Source erratum (`arXiv:2406.06436`, Section 9.3):** the `b = 32` remainder–quotient formula
for `genGaussFibShift` fails at `n = 2`, evaluating to `28 ≠ 29 = genGaussFibShift 2` (and hence
`1 ≠ 2 = genGaussFib 2` after subtracting `3 ^ 3`), because
`32 ^ 1 = 32 < 9 * genGaussFibShift 1 - 9 * genGaussFibShift 0 = 63`. -/
theorem counterexample_genGaussFibShift_modDiv_at_two :
    (((32 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) +
        3 * (32 : ℤ) ^ (2 ^ 2 + 2 * 2) - 5 * (32 : ℤ) ^ (2 ^ 2 + 2) +
        6 * (32 : ℤ) ^ (2 ^ 2)) %
      ((32 : ℤ) ^ (3 * 2) - 5 * (32 : ℤ) ^ (2 * 2) + 9 * (32 : ℤ) ^ 2 - 9)) /
        (32 : ℤ) ^ (2 * 2) = 28 ∧
    ⌊((((((32 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) +
          3 * (32 : ℤ) ^ (2 ^ 2 + 2 * 2) - 5 * (32 : ℤ) ^ (2 ^ 2 + 2) +
          6 * (32 : ℤ) ^ (2 ^ 2)) %
        ((32 : ℤ) ^ (3 * 2) - 5 * (32 : ℤ) ^ (2 * 2) + 9 * (32 : ℤ) ^ 2 - 9)) : ℤ) : ℝ) /
      ((32 : ℝ) ^ (2 * 2)))⌋ = 28 ∧
    genGaussFibShift 2 = 29 ∧
    (((32 : ℤ) ^ (2 + Nat.ceil ((2 : ℝ) / 2)) +
        3 * (32 : ℤ) ^ (2 ^ 2 + 2 * 2) - 5 * (32 : ℤ) ^ (2 ^ 2 + 2) +
        6 * (32 : ℤ) ^ (2 ^ 2)) %
      ((32 : ℤ) ^ (3 * 2) - 5 * (32 : ℤ) ^ (2 * 2) + 9 * (32 : ℤ) ^ 2 - 9)) /
        (32 : ℤ) ^ (2 * 2) - (3 : ℤ) ^ (2 + 1) ≠ genGaussFib 2 := by
  have hceil : Nat.ceil ((2 : ℝ) / 2) = 1 := by norm_num
  have hdiv :
      (((32 : ℤ) ^ (2 + 1) + 3 * (32 : ℤ) ^ (2 ^ 2 + 2 * 2) -
          5 * (32 : ℤ) ^ (2 ^ 2 + 2) + 6 * (32 : ℤ) ^ (2 ^ 2)) %
        ((32 : ℤ) ^ (3 * 2) - 5 * (32 : ℤ) ^ (2 * 2) + 9 * (32 : ℤ) ^ 2 - 9)) /
          (32 : ℤ) ^ (2 * 2) = 28 := by norm_num
  have hfl :
      ⌊((((((32 : ℤ) ^ (2 + 1) + 3 * (32 : ℤ) ^ (2 ^ 2 + 2 * 2) -
            5 * (32 : ℤ) ^ (2 ^ 2 + 2) + 6 * (32 : ℤ) ^ (2 ^ 2)) %
          ((32 : ℤ) ^ (3 * 2) - 5 * (32 : ℤ) ^ (2 * 2) + 9 * (32 : ℤ) ^ 2 - 9)) : ℤ) : ℝ) /
        ((32 : ℝ) ^ (2 * 2)))⌋ = 28 := by
    have h32 : ((32 : ℝ) ^ (2 * 2)) = (((32 : ℤ) ^ (2 * 2) : ℤ) : ℝ) := by norm_num
    rw [h32, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]
    exact hdiv
  have ht2 : genGaussFibShift 2 = 29 := by simp
  have hs2 : genGaussFib 2 = 2 := by simp
  rw [hceil]
  refine ⟨hdiv, hfl, ht2, ?_⟩
  rw [hdiv, hs2]
  norm_num

/-- Repaired `b = 32` remainder–quotient representation for `genGaussFibShift` (`OEIS A088137`
shifted by `3 ^ (n + 1)`), valid for `n = 1` and all `n ≥ 3`. -/
theorem genGaussFibShift_modDiv_thirtyTwo {n : ℕ} (hn : n = 1 ∨ 3 ≤ n) :
    genGaussFibShift n =
      (((32 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
          3 * (32 : ℤ) ^ (n ^ 2 + 2 * n) - 5 * (32 : ℤ) ^ (n ^ 2 + n) +
          6 * (32 : ℤ) ^ (n ^ 2)) %
        ((32 : ℤ) ^ (3 * n) - 5 * (32 : ℤ) ^ (2 * n) + 9 * (32 : ℤ) ^ n - 9)) /
        (32 : ℤ) ^ (2 * n) := by
  rcases hn with rfl | hn3
  · rw [natCeil_div_two_eq]; norm_num
  · have h9prev : 9 * genGaussFibShift (n - 1) ≤ (32 : ℤ) ^ ((n + 1) / 2) := by
      have hle := genGaussFibShift_le (n - 1)
      have h3n : (3 : ℤ) ^ n = 3 * (3 : ℤ) ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      exact (by linarith : 9 * genGaussFibShift (n - 1) ≤ 12 * 3 ^ n).trans
        (twelve_mul_three_pow_le_thirtyTwo_ceil hn3)
    have h9prev2 : 9 * genGaussFibShift (n - 2) ≤ (32 : ℤ) ^ ((n + 1) / 2) := by
      have hle := genGaussFibShift_le (n - 2)
      have h3n : (3 : ℤ) ^ n = 9 * (3 : ℤ) ^ (n - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n), pow_add]
        ring
      have h3p : (0 : ℤ) < (3 : ℤ) ^ (n - 2) := by positivity
      exact (by linarith : 9 * genGaussFibShift (n - 2) ≤ 12 * 3 ^ n).trans
        (twelve_mul_three_pow_le_thirtyTwo_ceil hn3)
    have hsn_ub : genGaussFibShift n + 1 - (-5) ≤ (32 : ℤ) ^ n := by
      have hle := genGaussFibShift_le n
      have h3p : (1 : ℤ) ≤ (3 : ℤ) ^ n := one_le_pow₀ (by decide)
      have hpow : (32 : ℤ) ^ ((n + 1) / 2) ≤ (32 : ℤ) ^ n :=
        pow_le_pow_right₀ (by omega) (by omega)
      exact (by linarith : genGaussFibShift n + 1 - (-5) ≤ 12 * 3 ^ n).trans
        ((twelve_mul_three_pow_le_thirtyTwo_ceil hn3).trans hpow)
    have hmod := modDiv_deg3_of_shifted_bounds isHomogRecurrence_genGaussFibShift hn3
      (by omega : 3 ≤ 32) (by decide) (genGaussFibShift_pos (n - 2))
      (genGaussFibShift_pos (n - 1)) (genGaussFibShift_pos n) h9prev h9prev2 hsn_ub
    rw [eval_numPoly_genGaussFibShift, eval_recurrencePoly_deg3_shift] at hmod
    have hnum :
        ((32 : ℤ) ^ n) ^ n * (3 * ((32 : ℤ) ^ n) ^ 2 - 5 * (32 : ℤ) ^ n + 6) =
          3 * (32 : ℤ) ^ (n ^ 2 + 2 * n) - 5 * (32 : ℤ) ^ (n ^ 2 + n) + 6 * (32 : ℤ) ^ (n ^ 2) := by
      rw [pow_sq_int, pow_two_mul_int]
      have h1 : (32 : ℤ) ^ (n ^ 2 + 2 * n) = (32 : ℤ) ^ (n ^ 2) * (32 : ℤ) ^ (2 * n) :=
        pow_add _ _ _
      have h2 : (32 : ℤ) ^ (n ^ 2 + n) = (32 : ℤ) ^ (n ^ 2) * (32 : ℤ) ^ n := pow_add _ _ _
      rw [h1, h2]; ring
    have hden :
        ((32 : ℤ) ^ n) ^ 3 + (-5) * ((32 : ℤ) ^ n) ^ 2 + 9 * (32 : ℤ) ^ n - 9 =
          (32 : ℤ) ^ (3 * n) - 5 * (32 : ℤ) ^ (2 * n) + 9 * (32 : ℤ) ^ n - 9 := by
      rw [pow_three_mul_int, pow_two_mul_int]; ring
    simp only [Nat.cast_ofNat] at hmod
    rw [hnum, hden] at hmod
    rw [show (32 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) + 3 * (32 : ℤ) ^ (n ^ 2 + 2 * n) -
        5 * (32 : ℤ) ^ (n ^ 2 + n) + 6 * (32 : ℤ) ^ (n ^ 2) =
      (32 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) + (3 * (32 : ℤ) ^ (n ^ 2 + 2 * n) -
        5 * (32 : ℤ) ^ (n ^ 2 + n) + 6 * (32 : ℤ) ^ (n ^ 2)) by ring]
    exact hmod.symm

/-- Real-floor form of `genGaussFibShift_modDiv_thirtyTwo`. -/
theorem floor_genGaussFibShift_modDiv_thirtyTwo {n : ℕ} (hn : n = 1 ∨ 3 ≤ n) :
    genGaussFibShift n =
      ⌊((((((32 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
            3 * (32 : ℤ) ^ (n ^ 2 + 2 * n) - 5 * (32 : ℤ) ^ (n ^ 2 + n) +
            6 * (32 : ℤ) ^ (n ^ 2)) %
          ((32 : ℤ) ^ (3 * n) - 5 * (32 : ℤ) ^ (2 * n) + 9 * (32 : ℤ) ^ n - 9)) : ℤ) : ℝ) /
        ((32 : ℝ) ^ (2 * n)))⌋ := by
  have h32 : ((32 : ℝ) ^ (2 * n)) = (((32 : ℤ) ^ (2 * n) : ℤ) : ℝ) := by push_cast; rfl
  rw [genGaussFibShift_modDiv_thirtyTwo hn, h32, Int.floor_div_cast_of_nonneg (by positivity),
    Int.floor_intCast]

/-- Repaired `b = 32` remainder–quotient representation for `genGaussFib` (`OEIS A088137`),
valid for `n = 1` and all `n ≥ 3`. -/
theorem genGaussFib_modDiv_thirtyTwo {n : ℕ} (hn : n = 1 ∨ 3 ≤ n) :
    genGaussFib n =
      (((32 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
          3 * (32 : ℤ) ^ (n ^ 2 + 2 * n) - 5 * (32 : ℤ) ^ (n ^ 2 + n) +
          6 * (32 : ℤ) ^ (n ^ 2)) %
        ((32 : ℤ) ^ (3 * n) - 5 * (32 : ℤ) ^ (2 * n) + 9 * (32 : ℤ) ^ n - 9)) /
        (32 : ℤ) ^ (2 * n) - (3 : ℤ) ^ (n + 1) := by
  have h := genGaussFibShift_modDiv_thirtyTwo hn
  rw [genGaussFibShift_apply] at h
  linarith

/-- Real-floor form of `genGaussFib_modDiv_thirtyTwo`. -/
theorem floor_genGaussFib_modDiv_thirtyTwo {n : ℕ} (hn : n = 1 ∨ 3 ≤ n) :
    genGaussFib n =
      ⌊((((((32 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
            3 * (32 : ℤ) ^ (n ^ 2 + 2 * n) - 5 * (32 : ℤ) ^ (n ^ 2 + n) +
            6 * (32 : ℤ) ^ (n ^ 2)) %
          ((32 : ℤ) ^ (3 * n) - 5 * (32 : ℤ) ^ (2 * n) + 9 * (32 : ℤ) ^ n - 9)) : ℤ) : ℝ) /
        ((32 : ℝ) ^ (2 * n)))⌋ - (3 : ℤ) ^ (n + 1) := by
  have h := floor_genGaussFibShift_modDiv_thirtyTwo hn
  rw [genGaussFibShift_apply] at h
  linarith

private lemma oneTwoEight_modMod_pair {n : ℕ} (hn : 2 ≤ n) :
    ((((128 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          3 * (128 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (128 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (128 : ℤ) ^ (n ^ 2 + n)) %
        ((128 : ℤ) ^ (3 * n) - 5 * (128 : ℤ) ^ (2 * n) + 9 * (128 : ℤ) ^ n - 9)) %
        (128 : ℤ) ^ n) / 9 - (3 : ℤ) ^ (n + 1) = genGaussFib n ∧
    1 / (9 : ℝ) *
      (((((128 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          3 * (128 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (128 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (128 : ℤ) ^ (n ^ 2 + n)) %
        ((128 : ℤ) ^ (3 * n) - 5 * (128 : ℤ) ^ (2 * n) + 9 * (128 : ℤ) ^ n - 9)) %
        (128 : ℤ) ^ n : ℤ) : ℝ) - (3 : ℝ) ^ (n + 1) = (genGaussFib n : ℝ) := by
  have h9n : 9 * genGaussFibShift n < (128 : ℤ) ^ n := by
    have hle := genGaussFibShift_le n
    exact (by linarith : 9 * genGaussFibShift n ≤ 36 * 3 ^ n).trans_lt
      (thirtySix_mul_three_pow_lt_oneTwoEight_pow hn)
  have hsucc : genGaussFibShift (n + 1) ≤ (128 : ℤ) ^ (n - 1) := by
    have hle := genGaussFibShift_le (n + 1)
    have h3n : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by ring
    exact (by linarith : genGaussFibShift (n + 1) ≤ 12 * 3 ^ n).trans
      (twelve_mul_three_pow_le_oneTwoEight_pred hn)
  have hprev : 9 * genGaussFibShift (n - 1) ≤ (128 : ℤ) ^ (n - 1) := by
    have hle := genGaussFibShift_le (n - 1)
    have h3n : (3 : ℤ) ^ n = 3 * (3 : ℤ) ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    exact (by linarith : 9 * genGaussFibShift (n - 1) ≤ 12 * 3 ^ n).trans
      (twelve_mul_three_pow_le_oneTwoEight_pred hn)
  obtain ⟨hZ, hR⟩ := modMod_deg3_of_shifted_bounds isHomogRecurrence_genGaussFibShift hn
    (by omega : 8 ≤ 128) (by decide) (by omega) (genGaussFibShift_pos (n - 1))
    (genGaussFibShift_pos n) (genGaussFibShift_pos (n + 1)) h9n hsucc hprev
  have hnum :
      ((128 : ℤ) ^ n) ^ (n + 1) * (3 * ((128 : ℤ) ^ n) ^ 2 - 5 * (128 : ℤ) ^ n + 6) =
        3 * (128 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (128 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (128 : ℤ) ^ (n ^ 2 + n) := by
    rw [pow_mul_succ_int, pow_two_mul_int, show n * (n + 1) = n ^ 2 + n by ring]
    have h1 : (128 : ℤ) ^ (n ^ 2 + 3 * n) = (128 : ℤ) ^ (n ^ 2 + n) * (128 : ℤ) ^ (2 * n) := by
      rw [← pow_add]; congr 1; ring
    have h2 : (128 : ℤ) ^ (n ^ 2 + 2 * n) = (128 : ℤ) ^ (n ^ 2 + n) * (128 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; ring
    rw [h1, h2]; ring
  have hden :
      ((128 : ℤ) ^ n) ^ 3 + (-5) * ((128 : ℤ) ^ n) ^ 2 + 9 * (128 : ℤ) ^ n - 9 =
        (128 : ℤ) ^ (3 * n) - 5 * (128 : ℤ) ^ (2 * n) + 9 * (128 : ℤ) ^ n - 9 := by
    rw [pow_three_mul_int, pow_two_mul_int]; ring
  simp only [Nat.cast_ofNat] at hZ hR
  rw [eval_numPoly_genGaussFibShift, eval_recurrencePoly_deg3_shift, hnum, hden,
    genGaussFibShift_apply] at hZ hR
  have hassoc :
      (128 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) + 3 * (128 : ℤ) ^ (n ^ 2 + 3 * n) -
          5 * (128 : ℤ) ^ (n ^ 2 + 2 * n) + 6 * (128 : ℤ) ^ (n ^ 2 + n) =
        (128 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          (3 * (128 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (128 : ℤ) ^ (n ^ 2 + 2 * n) +
            6 * (128 : ℤ) ^ (n ^ 2 + n)) := by ring
  rw [← hassoc] at hZ hR
  push_cast at hR
  exact ⟨by linarith, by linarith⟩

/-- Base-`128` remainder–remainder representation for `genGaussFib` (`OEIS A088137`), valid for
all `n ≥ 1`. -/
theorem genGaussFib_modMod_oneTwoEight {n : ℕ} (hn : 1 ≤ n) :
    genGaussFib n =
      ((((128 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          3 * (128 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (128 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (128 : ℤ) ^ (n ^ 2 + n)) %
        ((128 : ℤ) ^ (3 * n) - 5 * (128 : ℤ) ^ (2 * n) + 9 * (128 : ℤ) ^ n - 9)) %
        (128 : ℤ) ^ n) / 9 - (3 : ℤ) ^ (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [natFloor_div_two_eq]; norm_num
  · exact (oneTwoEight_modMod_pair hn2).1.symm

/-- Real-division form of `genGaussFib_modMod_oneTwoEight`. -/
theorem real_genGaussFib_modMod_oneTwoEight {n : ℕ} (hn : 1 ≤ n) :
    1 / (9 : ℝ) *
      (((((128 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          3 * (128 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (128 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (128 : ℤ) ^ (n ^ 2 + n)) %
        ((128 : ℤ) ^ (3 * n) - 5 * (128 : ℤ) ^ (2 * n) + 9 * (128 : ℤ) ^ n - 9)) %
        (128 : ℤ) ^ n : ℤ) : ℝ) - (3 : ℝ) ^ (n + 1) = (genGaussFib n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [natFloor_div_two_eq]; norm_num
  · exact (oneTwoEight_modMod_pair hn2).2

end GenGaussFib

section A002249

/-- The Lucas-type oscillating sequence OEIS A002249, defined by `s 0 = 2`, `s 1 = 1`, and
`s (n + 2) = s (n + 1) - 2 * s n`. -/
def a002249Seq : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => a002249Seq (n + 1) - 2 * a002249Seq n

/-- Definitional formula for `a002249Seq`. -/
theorem a002249Seq_def (n : ℕ) :
    a002249Seq n = match n with
      | 0 => 2
      | 1 => 1
      | k + 2 => a002249Seq (k + 1) - 2 * a002249Seq k := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base value `a002249Seq 0 = 2`. -/
@[simp, grind =]
theorem a002249Seq_zero : a002249Seq 0 = 2 := by rfl

/-- Base value `a002249Seq 1 = 1`. -/
@[simp, grind =]
theorem a002249Seq_one : a002249Seq 1 = 1 := by rfl

/-- Recurrence relation for `a002249Seq`. -/
@[simp, grind =]
theorem a002249Seq_add_two (n : ℕ) :
    a002249Seq (n + 2) = a002249Seq (n + 1) - 2 * a002249Seq n := by rfl

/-- Shifted sequence `t(n) = a002249Seq n + 2 ^ (n + 1)`. -/
def a002249Shift (n : ℕ) : ℤ := a002249Seq n + 2 ^ (n + 1)

/-- Definitional formula for `a002249Shift`. -/
theorem a002249Shift_def :
    a002249Shift = fun n : ℕ ↦ a002249Seq n + 2 ^ (n + 1) := by rfl

/-- Evaluation formula for `a002249Shift`. -/
@[simp, grind =]
theorem a002249Shift_apply (n : ℕ) :
    a002249Shift n = a002249Seq n + 2 ^ (n + 1) := by rfl

/-- `a002249Seq` satisfies the degree-`2` recurrence `s (n + 2) - s (n + 1) + 2 * s n = 0`. -/
theorem isHomogRecurrence_a002249Seq :
    IsHomogRecurrence 2 ![-1, 2] a002249Seq := by
  rw [isHomogRecurrence_two_iff]
  intro n
  rw [a002249Seq_add_two]
  ring

/-- `a002249Shift` satisfies the degree-`3` recurrence with polynomial
`X ^ 3 - 3 * X ^ 2 + 4 * X - 4`. -/
theorem isHomogRecurrence_a002249Shift :
    IsHomogRecurrence 3 ![-3, 4, -4] a002249Shift := by
  have h := isHomogRecurrence_a002249Seq.add_pow_succ (2 : ℤ)
  rw [shiftPolyCoeffs_two] at h
  have hcoeff : ![(-1 : ℤ) - 2, 2 - 2 * (-1), -(2 * 2)] = ![-3, 4, -4] := by
    ext i; fin_cases i <;> norm_num
  rw [hcoeff] at h
  simpa only [a002249Shift_def] using h

/-- Quadratic invariant `(2 * s (n + 1) - s n) ^ 2 + 7 * s n ^ 2 = 28 * 2 ^ n` for `a002249Seq`. -/
theorem a002249Seq_quad_invariant (n : ℕ) :
    (2 * a002249Seq (n + 1) - a002249Seq n) ^ 2 + 7 * a002249Seq n ^ 2 = 28 * (2 : ℤ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [a002249Seq_add_two]
    calc
      (2 * (a002249Seq (k + 1) - 2 * a002249Seq k) - a002249Seq (k + 1)) ^ 2 +
          7 * a002249Seq (k + 1) ^ 2
        = 2 * ((2 * a002249Seq (k + 1) - a002249Seq k) ^ 2 + 7 * a002249Seq k ^ 2) := by ring
      _ = 2 * (28 * (2 : ℤ) ^ k) := by rw [ih]
      _ = 28 * (2 : ℤ) ^ (k + 1) := by ring

/-- Quadratic upper bound `a002249Seq n ^ 2 ≤ 4 * 2 ^ n` for all `n : ℕ`. -/
theorem a002249Seq_sq_le (n : ℕ) : a002249Seq n ^ 2 ≤ 4 * (2 : ℤ) ^ n := by
  have hinv := a002249Seq_quad_invariant n
  have hsq : 0 ≤ (2 * a002249Seq (n + 1) - a002249Seq n) ^ 2 := sq_nonneg _
  linarith

/-- Growth bound `|a002249Seq n| ≤ 2 ^ n` for all `n ≥ 1`. -/
theorem abs_a002249Seq_le {n : ℕ} (hn : 1 ≤ n) : |a002249Seq n| ≤ (2 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ n := by
      calc (4 : ℤ) = 2 ^ 2 := by ring
        _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by omega) hn2
    have hpow_nn : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
    have hsq : a002249Seq n ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := by
      calc a002249Seq n ^ 2 ≤ 4 * (2 : ℤ) ^ n := a002249Seq_sq_le n
        _ ≤ (2 : ℤ) ^ n * (2 : ℤ) ^ n := mul_le_mul_of_nonneg_right h4 hpow_nn
        _ = ((2 : ℤ) ^ n) ^ 2 := by rw [sq]
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hpow_nn)

/-- Every term of `a002249Shift` is strictly positive. -/
theorem a002249Shift_pos (n : ℕ) : 0 < a002249Shift n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · rw [a002249Shift_apply]
    have h := (abs_le.mp (abs_a002249Seq_le hn)).1
    have hpow : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    have h2 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
    linarith

/-- Upper growth bound `a002249Shift n ≤ 3 * 2 ^ n` for all `n ≥ 1`. -/
theorem a002249Shift_le {n : ℕ} (hn : 1 ≤ n) : a002249Shift n ≤ 3 * (2 : ℤ) ^ n := by
  rw [a002249Shift_apply]
  have h := (abs_le.mp (abs_a002249Seq_le hn)).2
  have h2 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
  linarith

private lemma eval_numPoly_a002249Shift (x : ℤ) :
    (numPoly 3 ![-3, 4, -4] a002249Shift).eval x = 4 * x ^ 2 - 7 * x + 6 := by
  rw [numPoly_three]
  simp only [a002249Shift_apply, a002249Seq_zero, a002249Seq_one, a002249Seq_add_two,
    eval_add, eval_mul, eval_C, eval_X, eval_pow]
  norm_num
  ring

private lemma six_mul_two_pow_le_eight_ceil {n : ℕ} (hn : 5 ≤ n) :
    (6 : ℤ) * 2 ^ n ≤ 8 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more k ih0 _ =>
    rcases le_or_gt 5 k with hk | hk
    · have h := ih0 hk
      have hdiv : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
      have h8 : (8 : ℤ) ^ ((k + 1) / 2 + 1) = 8 * (8 : ℤ) ^ ((k + 1) / 2) := by ring
      have h2k : (6 : ℤ) * 2 ^ (k + 2) = 4 * ((6 : ℤ) * 2 ^ k) := by ring
      have hpow_nn : (0 : ℤ) ≤ (8 : ℤ) ^ ((k + 1) / 2) := by positivity
      rw [hdiv, h8, h2k]
      linarith
    · have hk34 : k = 3 ∨ k = 4 := by omega
      rcases hk34 with rfl | rfl <;> norm_num

private lemma twelve_mul_two_pow_le_thirtyTwo_pred {n : ℕ} (hn : 3 ≤ n) :
    (12 : ℤ) * 2 ^ n ≤ 32 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hpow : (32 : ℤ) ^ k = 32 * (32 : ℤ) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpow_nn : (0 : ℤ) ≤ (32 : ℤ) ^ (k - 1) := by positivity
    rw [hpow, show (12 : ℤ) * 2 ^ (k + 1) = 2 * ((12 : ℤ) * 2 ^ k) by ring]
    linarith

/-- Base-`8` remainder–quotient representation for `a002249Seq` (`OEIS A002249`), valid for all
`n ≥ 1`. -/
theorem a002249_modDiv_eight {n : ℕ} (hn : 1 ≤ n) :
    a002249Seq n =
      (((8 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
          4 * (8 : ℤ) ^ (n ^ 2 + 2 * n) - 7 * (8 : ℤ) ^ (n ^ 2 + n) +
          6 * (8 : ℤ) ^ (n ^ 2)) %
        ((8 : ℤ) ^ (3 * n) - 3 * (8 : ℤ) ^ (2 * n) + 4 * (8 : ℤ) ^ n - 4)) /
        (8 : ℤ) ^ (2 * n) - (2 : ℤ) ^ (n + 1) := by
  rcases lt_or_ge n 5 with hn5 | hn5
  · rw [natCeil_div_two_eq]
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
  · have h4prev : 4 * a002249Shift (n - 1) ≤ (8 : ℤ) ^ ((n + 1) / 2) := by
      have hle := a002249Shift_le (by omega : 1 ≤ n - 1)
      have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      exact (by linarith : 4 * a002249Shift (n - 1) ≤ 6 * 2 ^ n).trans
        (six_mul_two_pow_le_eight_ceil hn5)
    have h4prev2 : 4 * a002249Shift (n - 2) ≤ (8 : ℤ) ^ ((n + 1) / 2) := by
      have hle := a002249Shift_le (by omega : 1 ≤ n - 2)
      have h2n : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n), pow_add]
        ring
      have h2p : (0 : ℤ) < (2 : ℤ) ^ (n - 2) := by positivity
      exact (by linarith : 4 * a002249Shift (n - 2) ≤ 6 * 2 ^ n).trans
        (six_mul_two_pow_le_eight_ceil hn5)
    have hsn_ub : a002249Shift n + 1 - (-3) ≤ (8 : ℤ) ^ n := by
      have hle := a002249Shift_le hn
      have h2n_ge : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
        calc (2 : ℤ) = 2 ^ 1 := by ring
          _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by omega) hn
      have hpow : (8 : ℤ) ^ ((n + 1) / 2) ≤ (8 : ℤ) ^ n :=
        pow_le_pow_right₀ (by omega) (by omega)
      exact (by linarith : a002249Shift n + 1 - (-3) ≤ 6 * 2 ^ n).trans
        ((six_mul_two_pow_le_eight_ceil hn5).trans hpow)
    have hmod := modDiv_deg3_of_shifted_bounds isHomogRecurrence_a002249Shift
      (by omega : 3 ≤ n) (by omega : 3 ≤ 8) (by decide) (a002249Shift_pos (n - 2))
      (a002249Shift_pos (n - 1)) (a002249Shift_pos n) h4prev h4prev2 hsn_ub
    rw [eval_numPoly_a002249Shift, eval_recurrencePoly_deg3_shift] at hmod
    have hnum :
        ((8 : ℤ) ^ n) ^ n * (4 * ((8 : ℤ) ^ n) ^ 2 - 7 * (8 : ℤ) ^ n + 6) =
          4 * (8 : ℤ) ^ (n ^ 2 + 2 * n) - 7 * (8 : ℤ) ^ (n ^ 2 + n) + 6 * (8 : ℤ) ^ (n ^ 2) := by
      rw [pow_sq_int, pow_two_mul_int]
      have h1 : (8 : ℤ) ^ (n ^ 2 + 2 * n) = (8 : ℤ) ^ (n ^ 2) * (8 : ℤ) ^ (2 * n) := pow_add _ _ _
      have h2 : (8 : ℤ) ^ (n ^ 2 + n) = (8 : ℤ) ^ (n ^ 2) * (8 : ℤ) ^ n := pow_add _ _ _
      rw [h1, h2]; ring
    have hden :
        ((8 : ℤ) ^ n) ^ 3 + (-3) * ((8 : ℤ) ^ n) ^ 2 + 4 * (8 : ℤ) ^ n - 4 =
          (8 : ℤ) ^ (3 * n) - 3 * (8 : ℤ) ^ (2 * n) + 4 * (8 : ℤ) ^ n - 4 := by
      rw [pow_three_mul_int, pow_two_mul_int]; ring
    simp only [Nat.cast_ofNat] at hmod
    rw [hnum, hden, a002249Shift_apply] at hmod
    have hassoc :
        (8 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) + 4 * (8 : ℤ) ^ (n ^ 2 + 2 * n) -
            7 * (8 : ℤ) ^ (n ^ 2 + n) + 6 * (8 : ℤ) ^ (n ^ 2) =
          (8 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) + (4 * (8 : ℤ) ^ (n ^ 2 + 2 * n) -
            7 * (8 : ℤ) ^ (n ^ 2 + n) + 6 * (8 : ℤ) ^ (n ^ 2)) := by ring
    rw [← hassoc] at hmod
    linarith

/-- Real-floor form of `a002249_modDiv_eight`. -/
theorem floor_a002249_modDiv_eight {n : ℕ} (hn : 1 ≤ n) :
    a002249Seq n =
      ⌊((((((8 : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
            4 * (8 : ℤ) ^ (n ^ 2 + 2 * n) - 7 * (8 : ℤ) ^ (n ^ 2 + n) +
            6 * (8 : ℤ) ^ (n ^ 2)) %
          ((8 : ℤ) ^ (3 * n) - 3 * (8 : ℤ) ^ (2 * n) + 4 * (8 : ℤ) ^ n - 4)) : ℤ) : ℝ) /
        ((8 : ℝ) ^ (2 * n)))⌋ - (2 : ℤ) ^ (n + 1) := by
  have h8 : ((8 : ℝ) ^ (2 * n)) = (((8 : ℤ) ^ (2 * n) : ℤ) : ℝ) := by push_cast; rfl
  rw [a002249_modDiv_eight hn, h8, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

private lemma thirtyTwo_modMod_pair {n : ℕ} (hn : 3 ≤ n) :
    ((((32 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          4 * (32 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (32 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (32 : ℤ) ^ (n ^ 2 + n)) %
        ((32 : ℤ) ^ (3 * n) - 3 * (32 : ℤ) ^ (2 * n) + 4 * (32 : ℤ) ^ n - 4)) %
        (32 : ℤ) ^ n) / 4 - (2 : ℤ) ^ (n + 1) = a002249Seq n ∧
    1 / (4 : ℝ) *
      (((((32 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          4 * (32 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (32 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (32 : ℤ) ^ (n ^ 2 + n)) %
        ((32 : ℤ) ^ (3 * n) - 3 * (32 : ℤ) ^ (2 * n) + 4 * (32 : ℤ) ^ n - 4)) %
        (32 : ℤ) ^ n : ℤ) : ℝ) - (2 : ℝ) ^ (n + 1) = (a002249Seq n : ℝ) := by
  have h32_pred := twelve_mul_two_pow_le_thirtyTwo_pred hn
  have h4n : 4 * a002249Shift n < (32 : ℤ) ^ n := by
    have hle := a002249Shift_le (by omega : 1 ≤ n)
    have hlt : (32 : ℤ) ^ (n - 1) < (32 : ℤ) ^ n := pow_lt_pow_right₀ (by omega) (by omega)
    linarith
  have hsucc : a002249Shift (n + 1) ≤ (32 : ℤ) ^ (n - 1) := by
    have hle := a002249Shift_le (by omega : 1 ≤ n + 1)
    have h2n : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
    have h2nn : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
    linarith
  have hprev : 4 * a002249Shift (n - 1) ≤ (32 : ℤ) ^ (n - 1) := by
    have hle := a002249Shift_le (by omega : 1 ≤ n - 1)
    have h2n : (2 : ℤ) ^ (n - 1) ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by omega) (by omega)
    linarith
  obtain ⟨hZ, hR⟩ := modMod_deg3_of_shifted_bounds isHomogRecurrence_a002249Shift
    (by omega : 2 ≤ n) (by omega : 8 ≤ 32) (by decide) (by omega) (a002249Shift_pos (n - 1))
    (a002249Shift_pos n) (a002249Shift_pos (n + 1)) h4n hsucc hprev
  have hnum :
      ((32 : ℤ) ^ n) ^ (n + 1) * (4 * ((32 : ℤ) ^ n) ^ 2 - 7 * (32 : ℤ) ^ n + 6) =
        4 * (32 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (32 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (32 : ℤ) ^ (n ^ 2 + n) := by
    rw [pow_mul_succ_int, pow_two_mul_int, show n * (n + 1) = n ^ 2 + n by ring]
    have h1 : (32 : ℤ) ^ (n ^ 2 + 3 * n) = (32 : ℤ) ^ (n ^ 2 + n) * (32 : ℤ) ^ (2 * n) := by
      rw [← pow_add]; congr 1; ring
    have h2 : (32 : ℤ) ^ (n ^ 2 + 2 * n) = (32 : ℤ) ^ (n ^ 2 + n) * (32 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; ring
    rw [h1, h2]; ring
  have hden :
      ((32 : ℤ) ^ n) ^ 3 + (-3) * ((32 : ℤ) ^ n) ^ 2 + 4 * (32 : ℤ) ^ n - 4 =
        (32 : ℤ) ^ (3 * n) - 3 * (32 : ℤ) ^ (2 * n) + 4 * (32 : ℤ) ^ n - 4 := by
    rw [pow_three_mul_int, pow_two_mul_int]; ring
  simp only [Nat.cast_ofNat] at hZ hR
  rw [eval_numPoly_a002249Shift, eval_recurrencePoly_deg3_shift, hnum, hden,
    a002249Shift_apply] at hZ hR
  have hassoc :
      (32 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) + 4 * (32 : ℤ) ^ (n ^ 2 + 3 * n) -
          7 * (32 : ℤ) ^ (n ^ 2 + 2 * n) + 6 * (32 : ℤ) ^ (n ^ 2 + n) =
        (32 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          (4 * (32 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (32 : ℤ) ^ (n ^ 2 + 2 * n) +
            6 * (32 : ℤ) ^ (n ^ 2 + n)) := by ring
  rw [← hassoc] at hZ hR
  push_cast at hR
  exact ⟨by linarith, by linarith⟩

/-- Base-`32` remainder–remainder representation for `a002249Seq` (`OEIS A002249`), valid for all
`n ≥ 1`. -/
theorem a002249_modMod_thirtyTwo {n : ℕ} (hn : 1 ≤ n) :
    a002249Seq n =
      ((((32 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          4 * (32 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (32 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (32 : ℤ) ^ (n ^ 2 + n)) %
        ((32 : ℤ) ^ (3 * n) - 3 * (32 : ℤ) ^ (2 * n) + 4 * (32 : ℤ) ^ n - 4)) %
        (32 : ℤ) ^ n) / 4 - (2 : ℤ) ^ (n + 1) := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · rw [natFloor_div_two_eq]
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  · exact (thirtyTwo_modMod_pair hn3).1.symm

/-- Real-division form of `a002249_modMod_thirtyTwo`. -/
theorem real_a002249_modMod_thirtyTwo {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 : ℝ) *
      (((((32 : ℤ) ^ (2 * n + Nat.floor ((n : ℝ) / 2)) +
          4 * (32 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (32 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (32 : ℤ) ^ (n ^ 2 + n)) %
        ((32 : ℤ) ^ (3 * n) - 3 * (32 : ℤ) ^ (2 * n) + 4 * (32 : ℤ) ^ n - 4)) %
        (32 : ℤ) ^ n : ℤ) : ℝ) - (2 : ℝ) ^ (n + 1) = (a002249Seq n : ℝ) := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · rw [natFloor_div_two_eq]
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  · exact (thirtyTwo_modMod_pair hn3).2

end A002249

end Papers.arxiv_2406_06436

end
