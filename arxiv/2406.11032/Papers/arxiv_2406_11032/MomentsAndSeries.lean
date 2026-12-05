module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Moments, Partial Fractions, Meixner–Pollaczek Polynomials, and Binomial Identities

This module formalizes the partial-fraction expansion, moment formulas, three-term moment
recurrence, auxiliary orthogonal polynomials $p_m(x)$, Meixner–Pollaczek connection, and the
alternating binomial sum identity (`Theorem.rat.func`, `Remark:moments`, line 1334 factorial
bound, and line 489 binomial identity) from
`DyachFonsTyagl_SchwarzMatrices.tex`.

## Main declarations

* `alphaCoeff`, `schwarzQBinomPoly`, `two_mul_schwarzQBinomPoly`,
  `schwarzQBinomPoly_eq_sum_alphaCoeff`, `eval_schwarzQBinomPoly_div`,
  `alphaCoeff_eq_inv_factorial_mul_iterate_derivative_eval`: partial-fraction expansion of
  $q(z) / (z - a)^n$ and Taylor coefficient formula.
* `momentS`, `momentS_eq_pow_mul_one`, `momentS_eq_sum_alphaCoeff`,
  `momentS_eq_sum_zpow_alphaCoeff`, `hasSum_momentS_div_pow`, `norm_momentS_le`: closed-form
  moments $s_m$, Laurent series expansion for $\|a\| < \|z\|$, and factorial moment bound.
* `momentS_recurrence`, `momentPolyP`, `momentS_eq_momentPolyP`,
  `eval_momentPolyP_two_mul_eq_div_momentS`, `eval_momentPolyP_two_mul_natCast_eq_hypergeometric`,
  `eval_momentPolyP_two_mul_eq_hypergeometric`, `meixnerPollaczekOne`,
  `eval_momentPolyP_two_mul_eq_meixnerPollaczekOne`,
  `eval_momentPolyP_two_mul_natCast_eq_meixnerPollaczekOne`: three-term moment recurrence,
  polynomials $p_m(x)$, repaired $p_m(2n)$ evaluation, and Meixner–Pollaczek connection.
* `alternating_choose_sum_identity`, `alternating_choose_sum_identity_of_le`: alternating binomial
  sum identity $\sum_{k=0}^m (-1)^{m-k} \binom{m}{k} \binom{k+\ell}{i} = \binom{\ell}{i-m}$.

## Source correspondence

* `\label{Theorem.rat.func}` (`\eqref{alpha_k}`, `\eqref{s_k}`): `alphaCoeff`, `schwarzQBinomPoly`,
  `two_mul_schwarzQBinomPoly`, `schwarzQBinomPoly_eq_sum_alphaCoeff`, `eval_schwarzQBinomPoly_div`,
  `alphaCoeff_eq_inv_factorial_mul_iterate_derivative_eval`, `momentS`, `momentS_eq_sum_alphaCoeff`,
  `momentS_eq_sum_zpow_alphaCoeff`, `hasSum_momentS_div_pow`.
* Line 1334 factorial bound: `norm_momentS_le`.
* `\label{Remark:moments}`: `momentS_recurrence`, `momentPolyP`, `momentS_eq_momentPolyP`,
  `eval_momentPolyP_two_mul_eq_div_momentS`, `eval_momentPolyP_two_mul_natCast_eq_hypergeometric`,
  `eval_momentPolyP_two_mul_eq_hypergeometric`, `meixnerPollaczekOne`,
  `eval_momentPolyP_two_mul_eq_meixnerPollaczekOne`,
  `eval_momentPolyP_two_mul_natCast_eq_meixnerPollaczekOne`.
* Line 489 binomial identity: `alternating_choose_sum_identity`,
  `alternating_choose_sum_identity_of_le`.

## Formalization Notes

* In `Theorem.rat.func` (line 253), the second term `\alpha_1/(z-a)^2` should be
  `\alpha_2/(z-a)^2`.
* In `Remark:moments` (lines 330 and 364), `p_m(n)` should be `p_m(2n)`.
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

noncomputable section

open Finset Polynomial Complex
open scoped Nat

/-! ### 1. Partial-fraction coefficients and the odd/even part polynomial $q(z)$ -/

section PartialFraction

/-- Partial-fraction numerator coefficient `\alpha_k = -2^{k-1} a^k \binom{n}{k}` for
`1 ≤ k ≤ n`, extended by `0` outside `1 ≤ k ≤ n`. -/
def alphaCoeff {R : Type*} [Ring R] (n : ℕ) (a : R) (k : ℕ) : R :=
  if 1 ≤ k ∧ k ≤ n then -(2 : R) ^ (k - 1) * a ^ k * (n.choose k : R) else 0

/-- Definitional unfolding of `alphaCoeff` as a function of `k`. -/
theorem alphaCoeff_def {R : Type*} [Ring R] (n : ℕ) (a : R) :
    alphaCoeff n a = fun k ↦
      if 1 ≤ k ∧ k ≤ n then -(2 : R) ^ (k - 1) * a ^ k * (n.choose k : R) else 0 := rfl

/-- Pointwise evaluation formula for `alphaCoeff`. -/
theorem alphaCoeff_apply {R : Type*} [Ring R] (n : ℕ) (a : R) (k : ℕ) :
    alphaCoeff n a k =
      if 1 ≤ k ∧ k ≤ n then -(2 : R) ^ (k - 1) * a ^ k * (n.choose k : R) else 0 := rfl

@[simp, grind =]
theorem alphaCoeff_zero {R : Type*} [Ring R] (n : ℕ) (a : R) : alphaCoeff n a 0 = 0 := by
  simp [alphaCoeff_apply]

@[simp, grind =]
theorem alphaCoeff_eq_zero_of_lt {R : Type*} [Ring R] {n : ℕ} (a : R) {k : ℕ} (hnk : n < k) :
    alphaCoeff n a k = 0 := by
  simp [alphaCoeff_apply, not_le.mpr hnk]

@[simp, grind =]
theorem alphaCoeff_eq_of_mem {R : Type*} [Ring R] {n : ℕ} (a : R) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    alphaCoeff n a k = -(2 : R) ^ (k - 1) * a ^ k * (n.choose k : R) := by
  simp [alphaCoeff_apply, hk1, hkn]

theorem alphaCoeff_eq_neg_mul_of_one_le {R : Type*} [Ring R] (n : ℕ) (a : R) {k : ℕ}
    (hk1 : 1 ≤ k) :
    alphaCoeff n a k = -(2 : R) ^ (k - 1) * a ^ k * (n.choose k : R) := by
  by_cases hkn : k ≤ n
  · exact alphaCoeff_eq_of_mem a hk1 hkn
  · have hnk : n < k := Nat.lt_of_not_le hkn
    rw [alphaCoeff_eq_zero_of_lt a hnk, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, mul_zero]

/-- The polynomial `q(z) = -\sum_{j=0}^{\lfloor (n-1)/2 \rfloor} \binom{n}{2j+1} a^{2j+1}`
`X^{n-2j-1}` for `1 ≤ n`, and `0` for `n = 0`. -/
def schwarzQBinomPoly {R : Type*} [CommRing R] (n : ℕ) (a : R) : R[X] :=
  if n = 0 then 0
  else -∑ j ∈ range ((n - 1) / 2 + 1),
    C ((n.choose (2 * j + 1) : R) * a ^ (2 * j + 1)) * X ^ (n - (2 * j + 1))

/-- Definitional unfolding of `schwarzQBinomPoly`. -/
theorem schwarzQBinomPoly_def {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    schwarzQBinomPoly n a =
      if n = 0 then 0
      else -∑ j ∈ range ((n - 1) / 2 + 1),
        C ((n.choose (2 * j + 1) : R) * a ^ (2 * j + 1)) * X ^ (n - (2 * j + 1)) := rfl

@[simp, grind =]
theorem schwarzQBinomPoly_zero {R : Type*} [CommRing R] (a : R) :
    schwarzQBinomPoly 0 a = 0 := by
  simp [schwarzQBinomPoly_def]

theorem schwarzQBinomPoly_of_pos {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (a : R) :
    schwarzQBinomPoly n a =
      -∑ j ∈ range ((n - 1) / 2 + 1),
        C ((n.choose (2 * j + 1) : R) * a ^ (2 * j + 1)) * X ^ (n - (2 * j + 1)) := by
  simp [schwarzQBinomPoly_def, Nat.ne_of_gt hn]

private lemma neg_X_sub_C_pow_eq {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    C ((-1 : R) ^ n) * (-X - C a) ^ n = (X + C a) ^ n := by
  rw [map_pow, map_neg, map_one, ← mul_pow]
  congr 1
  ring

private lemma odd_binom_sum_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (f : ℕ → R[X]) :
    ∑ k ∈ range (n + 1), ((-1 : R[X]) ^ k - 1) * f k =
      -(C (2 : R) * ∑ j ∈ range ((n - 1) / 2 + 1), f (2 * j + 1)) := by
  have hsplit : ∀ k ∈ range (n + 1),
      ((-1 : R[X]) ^ k - 1) * f k = if k % 2 = 1 then -C (2 : R) * f k else 0 := by
    intro k _
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmod : (m + m) % 2 = 0 := by omega
      rw [hmod, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow, sub_self, zero_mul]
      simp
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      rw [hmod, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, map_ofNat]
      simp only [↓reduceIte]
      ring
  rw [sum_congr rfl hsplit, ← sum_filter]
  have himg : (range (n + 1)).filter (fun k ↦ k % 2 = 1) =
      (range ((n - 1) / 2 + 1)).image (fun j ↦ 2 * j + 1) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    exact ⟨fun ⟨hk, hmod⟩ ↦ ⟨k / 2, by omega, by omega⟩, fun ⟨j, hj, hkj⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, sum_image (fun i _ j _ hij ↦ by omega), mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Doubling identity `(C 2) * q(z) = (z - a)^n - (-1)^n (-z - a)^n` for `1 ≤ n`. -/
theorem two_mul_schwarzQBinomPoly {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (a : R) :
    C (2 : R) * schwarzQBinomPoly n a =
      (X - C a) ^ n - C ((-1 : R) ^ n) * (-X - C a) ^ n := by
  rw [schwarzQBinomPoly_of_pos hn, neg_X_sub_C_pow_eq]
  rw [show X - C a = (-C a) + X by ring, show X + C a = C a + X by ring,
    add_pow, add_pow, ← sum_sub_distrib]
  have hdiff : ∑ k ∈ range (n + 1),
      ((-C a) ^ k * X ^ (n - k) * (n.choose k : R[X]) -
        (C a) ^ k * X ^ (n - k) * (n.choose k : R[X])) =
      ∑ k ∈ range (n + 1), ((-1 : R[X]) ^ k - 1) *
        (C ((n.choose k : R) * a ^ k) * X ^ (n - k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show (-C a : R[X]) = (-1 : R[X]) * C a by ring, mul_pow, map_mul, map_natCast, map_pow]
    ring
  rw [hdiff, odd_binom_sum_eq hn]
  ring

/-- Polynomial form of `Theorem.rat.func`:
`schwarzQBinomPoly n a = ∑ k ∈ Finset.Icc 1 n, C (alphaCoeff n a k) * (X - C a) ^ (n - k)`. -/
theorem schwarzQBinomPoly_eq_sum_alphaCoeff {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (a : K) :
    schwarzQBinomPoly n a =
      ∑ k ∈ Icc 1 n, C (alphaCoeff n a k) * (X - C a) ^ (n - k) := by
  apply mul_left_cancel₀ (show C (2 : K) ≠ 0 by simp)
  rw [two_mul_schwarzQBinomPoly hn, neg_X_sub_C_pow_eq,
    show X + C a = C (2 * a) + (X - C a) by rw [map_mul, map_ofNat]; ring,
    add_pow, sum_range_succ' _ n, Nat.choose_zero_right, Nat.sub_zero,
    pow_zero, one_mul, Nat.cast_one, mul_one]
  have hzero : (X - C a) ^ n -
      (∑ k ∈ range n, C (2 * a) ^ (k + 1) * (X - C a) ^ (n - (k + 1)) *
        (n.choose (k + 1) : K[X]) + (X - C a) ^ n) =
      -∑ k ∈ range n, C ((2 * a) ^ (k + 1) * (n.choose (k + 1) : K)) *
        (X - C a) ^ (n - (k + 1)) := by
    rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← map_pow, ← C_eq_natCast, mul_assoc, mul_comm ((X - C a) ^ (n - (k + 1))),
      ← mul_assoc, ← C_mul]
  have hIcc : ∑ k ∈ Icc 1 n, C (2 : K) * (C (alphaCoeff n a k) * (X - C a) ^ (n - k)) =
      ∑ k ∈ range n, C (2 : K) * (C (alphaCoeff n a (k + 1)) * (X - C a) ^ (n - (k + 1))) := by
    rw [← Nat.Ico_zero_eq_range, sum_Ico_add'
      (fun k ↦ C (2 : K) * (C (alphaCoeff n a k) * (X - C a) ^ (n - k))) 0 n 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc]
  rw [hzero, mul_sum, hIcc, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k + 1 ≤ n := by rw [mem_range] at hk; omega
  rw [alphaCoeff_eq_of_mem a (by omega) hkn, ← mul_assoc, ← C_mul, ← neg_mul, ← map_neg]
  congr 2
  rw [mul_pow, pow_succ', show k + 1 - 1 = k by omega]
  ring

/-- Partial-fraction expansion (`Theorem.rat.func`) at `z ≠ a`:
`(schwarzQBinomPoly n a).eval z / (z - a) ^ n = ∑ k ∈ Icc 1 n, alphaCoeff n a k / (z - a) ^ k`. -/
theorem eval_schwarzQBinomPoly_div {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (a : K) {z : K} (hza : z ≠ a) :
    (schwarzQBinomPoly n a).eval z / (z - a) ^ n =
      ∑ k ∈ Icc 1 n, alphaCoeff n a k / (z - a) ^ k := by
  have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
  rw [schwarzQBinomPoly_eq_sum_alphaCoeff hn, eval_finsetSum, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := (mem_Icc.mp hk).2
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [show (z - a) ^ n = (z - a) ^ (n - k) * (z - a) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk_le]]
  have hpow : (z - a) ^ (n - k) ≠ 0 := pow_ne_zero _ hsub
  have hpowk : (z - a) ^ k ≠ 0 := pow_ne_zero _ hsub
  field_simp [hpow, hpowk]

private lemma iterate_derivative_X_sub_C_pow {R : Type*} [CommRing R] (a : R) (m r : ℕ) :
    derivative^[m] ((X - C a) ^ r) =
      if m ≤ r then C ((r.descFactorial m : R)) * (X - C a) ^ (r - m) else 0 := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    cases r with
    | zero =>
      rw [pow_zero, Function.iterate_succ_apply, derivative_one, iterate_derivative_zero]
      simp
    | succ r =>
      rw [Function.iterate_succ_apply', ih (r + 1)]
      split_ifs with h1 h2 h3
      · rw [derivative_C_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
          sub_zero, mul_one, show r + 1 - m = (r - m) + 1 by omega, Nat.add_sub_cancel,
          ← mul_assoc, ← C_mul, ← Nat.cast_mul,
          mul_comm ((r + 1).descFactorial m), show r - m + 1 = r + 1 - m by omega,
          ← Nat.descFactorial_succ, show r + 1 - (m + 1) = r - m by omega]
      · have hmr : m = r + 1 := by omega
        subst hmr
        simp
      · omega
      · simp

/-- Taylor-coefficient characterization (`Theorem.rat.func` proof): `alphaCoeff n a k =`
`((n - k).factorial : K)⁻¹ * (derivative^[n - k] (schwarzQBinomPoly n a)).eval a`. -/
theorem alphaCoeff_eq_inv_factorial_mul_iterate_derivative_eval {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (a : K) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    alphaCoeff n a k =
      ((n - k).factorial : K)⁻¹ * (derivative^[n - k] (schwarzQBinomPoly n a)).eval a := by
  rw [schwarzQBinomPoly_eq_sum_alphaCoeff (hk1.trans hkn)]
  have hlin : (derivative^[n - k]
      (∑ j ∈ Icc 1 n, C (alphaCoeff n a j) * (X - C a) ^ (n - j))).eval a =
      ∑ j ∈ Icc 1 n, alphaCoeff n a j * (derivative^[n - k] ((X - C a) ^ (n - j))).eval a := by
    rw [iterate_derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C]
  rw [hlin, sum_eq_single k]
  · rw [iterate_derivative_X_sub_C_pow, ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl _) h),
      Nat.sub_self, pow_zero, mul_one, eval_C, Nat.descFactorial_self]
    have hfac : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
  · intro j hj hjk
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    rw [iterate_derivative_X_sub_C_pow]
    split_ifs with hle
    · rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow (by omega), mul_zero, mul_zero]
    · simp
  · exact fun hkmem ↦ absurd (mem_Icc.mpr ⟨hk1, hkn⟩) hkmem

end PartialFraction

/-! ### 2. Moments $s_m$, Laurent series, factorial bound, and polynomials $p_m(x)$ -/

section Moments

/-- The `m`-th moment `s_m = -a^{m+1} \sum_{k=1}^n 2^{k-1} \binom{m}{k-1} \binom{n}{k}`
(`\eqref{s_k}`). -/
def momentS {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) : R :=
  -a ^ (m + 1) * ∑ k ∈ Icc 1 n, (2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R)

/-- Definitional unfolding of `momentS` as a function of `m`. -/
theorem momentS_def {R : Type*} [Ring R] (n : ℕ) (a : R) :
    momentS n a = fun m ↦
      -a ^ (m + 1) * ∑ k ∈ Icc 1 n, (2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R) :=
  rfl

/-- Pointwise evaluation formula for `momentS`. -/
theorem momentS_apply {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    momentS n a m =
      -a ^ (m + 1) * ∑ k ∈ Icc 1 n, (2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R) :=
  rfl

@[simp, grind =]
theorem momentS_zero_left {R : Type*} [Ring R] (a : R) (m : ℕ) : momentS 0 a m = 0 := by
  simp [momentS_apply]

@[simp, grind =]
theorem momentS_zero_middle {R : Type*} [Ring R] (n m : ℕ) : momentS n (0 : R) m = 0 := by
  simp [momentS_apply, zero_pow (Nat.succ_ne_zero m)]

/-- `momentS` scales as `a ^ (m + 1) * momentS n 1 m`. -/
theorem momentS_eq_pow_mul_one {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    momentS n a m = a ^ (m + 1) * momentS n 1 m := by
  simp only [momentS_apply, one_pow, neg_mul]
  have hcast : ∀ k ∈ Icc 1 n,
      (2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R) =
        ((2 ^ (k - 1) * m.choose (k - 1) * n.choose k : ℕ) : R) := by
    intro k _; push_cast; ring
  rw [sum_congr rfl hcast, ← Nat.cast_sum]
  ring

private lemma momentS_term_eq_alphaCoeff {R : Type*} [CommRing R] {n m k : ℕ} (a : R)
    (hk1 : 1 ≤ k) (hkm : k - 1 ≤ m) :
    a ^ (m + 1 - k) * (m.choose (k - 1) : R) * alphaCoeff n a k =
      -a ^ (m + 1) * ((2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R)) := by
  rw [alphaCoeff_eq_neg_mul_of_one_le n a hk1]
  have hpow : a ^ (m + 1 - k) * a ^ k = a ^ (m + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  linear_combination ((2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R)) * (-hpow)

/-- Equivalence between `momentS` and the `alphaCoeff` sum over `k ∈ Icc 1 (min n (m + 1))`
without any `a ≠ 0` assumption (`k - 1 ≤ m` on the summation range). -/
theorem momentS_eq_sum_alphaCoeff {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    momentS n a m =
      ∑ k ∈ Icc 1 (min n (m + 1)),
        a ^ (m + 1 - k) * (m.choose (k - 1) : R) * alphaCoeff n a k := by
  rw [momentS_apply, mul_sum, ← sum_subset (Icc_subset_Icc_right (min_le_left n (m + 1)))]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkm : k - 1 ≤ m := by have := (mem_Icc.mp hk).2; omega
    exact (momentS_term_eq_alphaCoeff a hk1 hkm).symm
  · intro k hk hnot
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hk_le : k ≤ n := (mem_Icc.mp hk).2
    have hlt : m < k - 1 := by
      rw [mem_Icc, not_and, not_le] at hnot
      have hmin : min n (m + 1) < k := hnot hk1
      rw [min_lt_iff] at hmin
      rcases hmin with hlt | hlt <;> omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Equivalence between `momentS` and the `zpow` formula `\eqref{s_k}` for `a ≠ 0`. -/
theorem momentS_eq_sum_zpow_alphaCoeff {K : Type*} [Field K] (n : ℕ) {a : K} (ha : a ≠ 0)
    (m : ℕ) :
    momentS n a m =
      ∑ k ∈ Icc 1 n,
        a ^ ((m : ℤ) - (k : ℤ) + 1) * (m.choose (k - 1) : K) * alphaCoeff n a k := by
  rw [momentS_apply, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [alphaCoeff_eq_of_mem a (mem_Icc.mp hk).1 (mem_Icc.mp hk).2]
  have hpow : a ^ ((m : ℤ) - (k : ℤ) + 1) * a ^ k = a ^ (m + 1) := by
    rw [← zpow_natCast a k, ← zpow_add₀ ha, show (m : ℤ) - (k : ℤ) + 1 + (k : ℤ) = (m + 1 : ℕ) by
      push_cast; ring, zpow_natCast]
  calc -a ^ (m + 1) * ((2 : K) ^ (k - 1) * (m.choose (k - 1) : K) * (n.choose k : K))
      = -(a ^ ((m : ℤ) - (k : ℤ) + 1) * a ^ k) *
          ((2 : K) ^ (k - 1) * (m.choose (k - 1) : K) * (n.choose k : K)) := by rw [hpow]
    _ = a ^ ((m : ℤ) - (k : ℤ) + 1) * (m.choose (k - 1) : K) *
          (-(2 : K) ^ (k - 1) * a ^ k * (n.choose k : K)) := by ring

private lemma sum_range_add_choose (ℓ N : ℕ) :
    ∑ r ∈ range (N + 1), (r + ℓ).choose ℓ = (N + ℓ + 1).choose (ℓ + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, show N + 1 + ℓ = N + ℓ + 1 by omega,
      Nat.choose_succ_succ (N + ℓ + 1) ℓ, add_comm]

private lemma summable_and_hasSum_choose_mul_pow (ℓ : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun r : ℕ ↦ ‖((r + ℓ).choose ℓ : ℂ) * w ^ r‖) ∧
      HasSum (fun r : ℕ ↦ ((r + ℓ).choose ℓ : ℂ) * w ^ r) (((1 - w) ^ (ℓ + 1))⁻¹) := by
  induction ℓ with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact ⟨by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw,
      by simpa using hasSum_geometric_of_norm_lt_one hw⟩
  | succ ℓ ih =>
    have hgeom_norm : Summable (fun r : ℕ ↦ ‖w ^ r‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw
    have hgeom := hasSum_geometric_of_norm_lt_one hw
    have hsum_norm := summable_norm_sum_mul_range_of_summable_norm ih.1 hgeom_norm
    have hhas := hasSum_sum_range_mul_of_summable_norm ih.1 hgeom_norm
    rw [ih.2.tsum_eq, hgeom.tsum_eq, ← mul_inv, ← pow_succ] at hhas
    have hcongr : ∀ N : ℕ,
        ∑ r ∈ range (N + 1), (((r + ℓ).choose ℓ : ℂ) * w ^ r) * w ^ (N - r) =
          ((N + (ℓ + 1)).choose (ℓ + 1) : ℂ) * w ^ N := by
      intro N
      have hterm : ∀ r ∈ range (N + 1),
          (((r + ℓ).choose ℓ : ℂ) * w ^ r) * w ^ (N - r) =
            ((r + ℓ).choose ℓ : ℂ) * w ^ N := fun r hr ↦ by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hr))]
      rw [sum_congr rfl hterm, ← sum_mul, ← Nat.cast_sum, sum_range_add_choose ℓ N,
        show N + ℓ + 1 = N + (ℓ + 1) by omega]
    exact ⟨hsum_norm.congr (fun N ↦ by rw [hcongr N]), hhas.congr_fun (fun N ↦ (hcongr N).symm)⟩

private lemma hasSum_choose_mul_zpow_div (k : ℕ) (hk : 1 ≤ k) {a z : ℂ} (haz : ‖a‖ < ‖z‖) :
    HasSum
      (fun m : ℕ ↦ (m.choose (k - 1) : ℂ) * a ^ ((m : ℤ) - (k : ℤ) + 1) / z ^ (m + 1))
      (1 / (z - a) ^ k) := by
  have hz_pos : 0 < ‖z‖ := (norm_nonneg a).trans_lt haz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hw : ‖a / z‖ < 1 := by rw [norm_div]; exact (div_lt_one hz_pos).mpr haz
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ℕ, k = ℓ + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hbase := ((summable_and_hasSum_choose_mul_pow ℓ hw).2.mul_left (1 / z ^ (ℓ + 1))).congr_fun
    fun r : ℕ ↦ show
        (((r + ℓ).choose ℓ : ℂ) * a ^ (((r + ℓ : ℕ) : ℤ) - ((ℓ + 1 : ℕ) : ℤ) + 1) /
          z ^ (r + ℓ + 1)) =
        (1 / z ^ (ℓ + 1)) * (((r + ℓ).choose ℓ : ℂ) * (a / z) ^ r) by
      have hexp : (((r + ℓ : ℕ) : ℤ) - ((ℓ + 1 : ℕ) : ℤ) + 1) = (r : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_natCast, div_pow]
      field_simp [hz0]
      rw [show r + ℓ + 1 = (ℓ + 1) + r by omega, pow_add]
      ring
  have hrhs : (1 / z ^ (ℓ + 1)) * ((1 - a / z) ^ (ℓ + 1))⁻¹ = 1 / (z - a) ^ (ℓ + 1) := by
    rw [one_div, one_div, ← mul_inv, ← mul_pow]
    congr 1
    field_simp [hz0]
  rw [hrhs] at hbase
  rw [← hasSum_nat_add_iff' ℓ]
  have hhead : ∑ m ∈ range ℓ,
      (m.choose ℓ : ℂ) * a ^ ((m : ℤ) - ((ℓ + 1 : ℕ) : ℤ) + 1) / z ^ (m + 1) = 0 :=
    sum_eq_zero fun m hm ↦ by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hm)]; simp
  rwa [hhead, sub_zero]

/-- Complex analytic Laurent expansion (`Theorem.rat.func`): for `1 ≤ n` and `‖a‖ < ‖z‖`,
`∑_{m=0}^∞ s_m / z^{m+1} = q(z) / (z - a)^n`. -/
theorem hasSum_momentS_div_pow {n : ℕ} (hn : 1 ≤ n) (a z : ℂ) (haz : ‖a‖ < ‖z‖) :
    HasSum (fun m : ℕ ↦ momentS n a m / z ^ (m + 1))
      ((schwarzQBinomPoly n a).eval z / (z - a) ^ n) := by
  have hza : z ≠ a := fun h ↦ lt_irrefl _ (h ▸ haz)
  rw [eval_schwarzQBinomPoly_div hn a hza]
  by_cases ha : a = 0
  · subst ha
    simp only [momentS_zero_middle, zero_div, alphaCoeff_apply]
    have h0 : ∑ k ∈ Icc 1 n, (if 1 ≤ k ∧ k ≤ n then
        -(2 : ℂ) ^ (k - 1) * (0 : ℂ) ^ k * (n.choose k : ℂ) else 0) /
        (z - 0) ^ k = 0 :=
      sum_eq_zero fun k hk ↦ by simp [Nat.ne_of_gt (mem_Icc.mp hk).1]
    rw [h0]
    exact hasSum_zero
  · have hterm_sum : ∀ k ∈ Icc 1 n,
        HasSum (fun m : ℕ ↦
            (a ^ ((m : ℤ) - (k : ℤ) + 1) * (m.choose (k - 1) : ℂ) * alphaCoeff n a k) /
              z ^ (m + 1))
          (alphaCoeff n a k / (z - a) ^ k) := fun k hk ↦ by
      have h := (hasSum_choose_mul_zpow_div k (mem_Icc.mp hk).1 haz).mul_right (alphaCoeff n a k)
      rw [show (1 / (z - a) ^ k) * alphaCoeff n a k = alphaCoeff n a k / (z - a) ^ k by ring] at h
      exact h.congr_fun fun m ↦ by ring
    exact (hasSum_sum hterm_sum).congr_fun fun m ↦ by
      rw [momentS_eq_sum_zpow_alphaCoeff n ha m, sum_div]

/-- Factorial bound on the moments (line 1334):
`∃ C > 0, ∀ m : ℕ, ‖momentS n a m‖ ≤ C * ‖a‖ ^ m * (m.factorial : ℝ)`. -/
theorem norm_momentS_le {K : Type*} [NormedField K] (n : ℕ) (a : K) :
    ∃ C > 0, ∀ m : ℕ, ‖momentS n a m‖ ≤ C * ‖a‖ ^ m * (m.factorial : ℝ) := by
  refine ⟨‖a‖ * ((3 : ℝ) ^ n - 1) / 2 + 1, ?_, fun m ↦ ?_⟩
  · have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have : 0 ≤ ‖a‖ * ((3 : ℝ) ^ n - 1) / 2 := by positivity
    linarith
  · rw [momentS_apply, norm_mul, norm_neg, norm_pow, pow_succ]
    have hsum_le :
        ‖∑ k ∈ Icc 1 n, (2 : K) ^ (k - 1) * (m.choose (k - 1) : K) * (n.choose k : K)‖ ≤
          ∑ k ∈ Icc 1 n, (2 : ℝ) ^ (k - 1) * (m.choose (k - 1) : ℝ) * (n.choose k : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow]
      have h2 : ‖(2 : K)‖ ≤ 2 := by simpa using Nat.norm_cast_le (α := K) 2
      have hm : ‖(m.choose (k - 1) : K)‖ ≤ (m.choose (k - 1) : ℝ) := by
        simpa using Nat.norm_cast_le (α := K) (m.choose (k - 1))
      have hn : ‖(n.choose k : K)‖ ≤ (n.choose k : ℝ) := by
        simpa using Nat.norm_cast_le (α := K) (n.choose k)
      gcongr
    have hchoose_le : ∀ j : ℕ, (m.choose j : ℝ) ≤ (m.factorial : ℝ) := fun j ↦ by
      have hnat : m.choose j ≤ m.factorial := by
        by_cases hjm : j ≤ m
        · have hfac := Nat.choose_mul_factorial_mul_factorial hjm
          have hpos : 1 ≤ j.factorial * (m - j).factorial :=
            Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (m - j))
          calc m.choose j = m.choose j * 1 := (Nat.mul_one _).symm
            _ ≤ m.choose j * (j.factorial * (m - j).factorial) := Nat.mul_le_mul_left _ hpos
            _ = m.choose j * j.factorial * (m - j).factorial := (Nat.mul_assoc _ _ _).symm
            _ = m.factorial := hfac
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjm)]
          exact Nat.zero_le _
      exact_mod_cast hnat
    have hsum_binom :
        ∑ k ∈ Icc 1 n, (2 : ℝ) ^ (k - 1) * (m.choose (k - 1) : ℝ) * (n.choose k : ℝ) ≤
          (m.factorial : ℝ) * (((3 : ℝ) ^ n - 1) / 2) := by
      have h1 :
          ∑ k ∈ Icc 1 n, (2 : ℝ) ^ (k - 1) * (m.choose (k - 1) : ℝ) * (n.choose k : ℝ) ≤
            (m.factorial : ℝ) * ∑ k ∈ Icc 1 n, (2 : ℝ) ^ (k - 1) * (n.choose k : ℝ) := by
        rw [mul_sum]
        refine sum_le_sum fun k _ ↦ ?_
        have hch := hchoose_le (k - 1)
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by positivity
        have hnpos : (0 : ℝ) ≤ (n.choose k : ℝ) := by positivity
        calc (2 : ℝ) ^ (k - 1) * (m.choose (k - 1) : ℝ) * (n.choose k : ℝ)
            ≤ (2 : ℝ) ^ (k - 1) * (m.factorial : ℝ) * (n.choose k : ℝ) := by gcongr
          _ = (m.factorial : ℝ) * ((2 : ℝ) ^ (k - 1) * (n.choose k : ℝ)) := by ring
      have h2 : 2 * ∑ k ∈ Icc 1 n, (2 : ℝ) ^ (k - 1) * (n.choose k : ℝ) = (3 : ℝ) ^ n - 1 := by
        rw [mul_sum]
        have hterm : ∀ k ∈ Icc 1 n,
            2 * ((2 : ℝ) ^ (k - 1) * (n.choose k : ℝ)) =
              (2 : ℝ) ^ k * 1 ^ (n - k) * (n.choose k : ℝ) := fun k hk ↦ by
          rw [one_pow, mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (mem_Icc.mp hk).1]
        have hbin : ∑ k ∈ range (n + 1), (2 : ℝ) ^ k * 1 ^ (n - k) * (n.choose k : ℝ) =
            (3 : ℝ) ^ n := by rw [← add_pow (2 : ℝ) 1 n]; norm_num
        rw [sum_congr rfl hterm, ← hbin, sum_range_eq_add_Ico _ (Nat.succ_pos n)]
        simp [Finset.Ico_add_one_right_eq_Icc]
      have h3 : ∑ k ∈ Icc 1 n, (2 : ℝ) ^ (k - 1) * (n.choose k : ℝ) = ((3 : ℝ) ^ n - 1) / 2 := by
        linarith
      rwa [h3] at h1
    have hbound1 :
        ‖a‖ ^ m * ‖a‖ *
            ‖∑ k ∈ Icc 1 n, (2 : K) ^ (k - 1) * (m.choose (k - 1) : K) * (n.choose k : K)‖ ≤
          (‖a‖ * ((3 : ℝ) ^ n - 1) / 2) * ‖a‖ ^ m * (m.factorial : ℝ) := by
      have hm_le := hsum_le.trans hsum_binom
      calc ‖a‖ ^ m * ‖a‖ *
              ‖∑ k ∈ Icc 1 n, (2 : K) ^ (k - 1) * (m.choose (k - 1) : K) * (n.choose k : K)‖
          ≤ ‖a‖ ^ m * ‖a‖ * ((m.factorial : ℝ) * (((3 : ℝ) ^ n - 1) / 2)) := by gcongr
        _ = (‖a‖ * ((3 : ℝ) ^ n - 1) / 2) * ‖a‖ ^ m * (m.factorial : ℝ) := by ring
    have hnonneg2 : 0 ≤ ‖a‖ ^ m * (m.factorial : ℝ) := by positivity
    linarith [hbound1, hnonneg2]

private lemma choose_mul_sub_eq_succ {m k : ℕ} :
    (m + 1) * m.choose k = (m + 1 - k) * (m + 1).choose k := by
  by_cases hkm : k ≤ m + 1
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkm
    by_cases hkm0 : k ≤ m
    · have h0 := Nat.choose_mul_factorial_mul_factorial hkm0
      have hfac : k ! * (m + 1 - k)! ≠ 0 := by positivity
      apply Nat.mul_right_cancel (Nat.pos_of_ne_zero hfac)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      calc (m + 1) * m.choose k * (k ! * (m + 1 - k)!)
          = (m + 1) * (m.choose k * k ! * (m - k)!) * (m + 1 - k) := by
            rw [hsub, Nat.factorial_succ]; ring
        _ = (m + 1)! * (m + 1 - k) := by rw [h0, Nat.factorial_succ]
        _ = (m + 1 - k) * ((m + 1).choose k * k ! * (m + 1 - k)!) := by
            rw [h1, Nat.mul_comm]
        _ = (m + 1 - k) * (m + 1).choose k * (k ! * (m + 1 - k)!) := by ring
    · have hkr : k = m + 1 := by omega
      subst hkr; simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : m < k),
      Nat.choose_eq_zero_of_lt (by omega : m + 1 < k)]

private lemma momentS_recurrence_binom_identity (m r : ℕ) :
    (m + 1 : ℤ) * (m.choose (r + 1) : ℤ) +
        2 * (r + 2 : ℤ) * ((m + 1).choose (r + 1) : ℤ) +
        (r + 2 : ℤ) * ((m + 1).choose r : ℤ) -
      (m + 3 : ℤ) * ((m + 2).choose (r + 1) : ℤ) = 0 := by
  have h1 : ((m + 1 : ℤ) * (m.choose (r + 1) : ℤ)) =
      ((m + 1 - (r + 1) : ℕ) : ℤ) * ((m + 1).choose (r + 1) : ℤ) := by
    have hz : (((m + 1) * m.choose (r + 1) : ℕ) : ℤ) =
        (((m + 1 - (r + 1)) * (m + 1).choose (r + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast (choose_mul_sub_eq_succ (m := m) (k := r + 1))
    rw [Nat.succ_sub_succ]
    push_cast at hz
    exact hz
  have h2 : ((m + 2 : ℤ) * ((m + 1).choose (r + 1) : ℤ)) =
      ((m + 2 - (r + 1) : ℕ) : ℤ) * ((m + 2).choose (r + 1) : ℤ) := by
    have hz : (((m + 2) * (m + 1).choose (r + 1) : ℕ) : ℤ) =
        (((m + 2 - (r + 1)) * (m + 2).choose (r + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast (choose_mul_sub_eq_succ (m := m + 1) (k := r + 1))
    rw [Nat.succ_sub_succ]
    push_cast at hz
    exact hz
  have hpas : ((m + 1).choose (r + 1) : ℤ) + ((m + 1).choose r : ℤ) =
      ((m + 2).choose (r + 1) : ℤ) := by
    have hnat : (m + 1).choose (r + 1) + (m + 1).choose r = (m + 2).choose (r + 1) := by
      rw [add_comm, ← Nat.choose_succ_succ (m + 1) r]
    exact_mod_cast hnat
  by_cases hrm : r ≤ m
  · have hcast1 : ((m - r : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) := by omega
    have hcast2 : ((m + 1 - r : ℕ) : ℤ) = (m : ℤ) + 1 - (r : ℤ) := by omega
    have h1' : ((m : ℤ) + 1) * (m.choose (r + 1) : ℤ) =
        ((m : ℤ) - (r : ℤ)) * ((m + 1).choose (r + 1) : ℤ) := by
      simpa [Nat.succ_sub_succ, hcast1] using h1
    have h2' : ((m : ℤ) + 2) * ((m + 1).choose (r + 1) : ℤ) =
        ((m : ℤ) + 1 - (r : ℤ)) * ((m + 2).choose (r + 1) : ℤ) := by
      simpa [Nat.succ_sub_succ, hcast2] using h2
    linear_combination h1' + h2' + (r + 2 : ℤ) * hpas
  · have h1a : m.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    by_cases hrm1 : r ≤ m + 1
    · have hrr : r = m + 1 := by omega
      subst hrr
      rw [h1a, Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2), Nat.choose_self,
        Nat.choose_self]
      push_cast; ring
    · simp [h1a, Nat.choose_eq_zero_of_lt (by omega : m + 1 < r),
        Nat.choose_eq_zero_of_lt (by omega : m + 1 < r + 1),
        Nat.choose_eq_zero_of_lt (by omega : m + 2 < r + 1)]

/-- Three-term recurrence for the moments `s_m` (`Remark:moments`, line 323):
`(m + 1) a^2 s_m + 2 n a s_{m+1} - (m + 3) s_{m+2} = 0`. -/
theorem momentS_recurrence {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    ((m : R) + 1) * a ^ 2 * momentS n a m +
        2 * (n : R) * a * momentS n a (m + 1) -
      ((m : R) + 3) * momentS n a (m + 2) = 0 := by
  rw [momentS_eq_pow_mul_one n a m, momentS_eq_pow_mul_one n a (m + 1),
    momentS_eq_pow_mul_one n a (m + 2)]
  suffices h1 :
      ((m : R) + 1) * momentS n 1 m + 2 * (n : R) * momentS n 1 (m + 1) -
        ((m : R) + 3) * momentS n 1 (m + 2) = 0 by
    calc ((m : R) + 1) * a ^ 2 * (a ^ (m + 1) * momentS n 1 m) +
            2 * (n : R) * a * (a ^ (m + 1 + 1) * momentS n 1 (m + 1)) -
          ((m : R) + 3) * (a ^ (m + 2 + 1) * momentS n 1 (m + 2))
        = a ^ (m + 3) * (((m : R) + 1) * momentS n 1 m +
            2 * (n : R) * momentS n 1 (m + 1) -
            ((m : R) + 3) * momentS n 1 (m + 2)) := by
          rw [show m + 3 = (m + 1) + 2 by omega, pow_add, pow_succ]; ring
      _ = 0 := by rw [h1, mul_zero]
  simp only [momentS_apply, one_pow, neg_mul, one_mul]
  have hn_choose : ∀ k ∈ Icc 1 n,
      (n : R) * (n.choose k : R) =
        (k : R) * (n.choose k : R) + ((k + 1 : ℕ) : R) * (n.choose (k + 1) : R) := by
    intro k hk
    have hkn : k ≤ n := (mem_Icc.mp hk).2
    have hnat : n * n.choose k = k * n.choose k + (k + 1) * n.choose (k + 1) := by
      have hsucc : (n - k) * n.choose k = (k + 1) * n.choose (k + 1) := by
        simpa [Nat.mul_comm] using (Nat.choose_succ_right_eq n k).symm
      zify [hkn] at hsucc ⊢; linarith
    have hz : ((n * n.choose k : ℕ) : R) =
        ((k * n.choose k + (k + 1) * n.choose (k + 1) : ℕ) : R) := congrArg Nat.cast hnat
    simpa [Nat.cast_mul, Nat.cast_add] using hz
  have hmid :
      2 * (n : R) *
          ∑ k ∈ Icc 1 n, (2 : R) ^ (k - 1) * ((m + 1).choose (k - 1) : R) * (n.choose k : R) =
        (∑ k ∈ Icc 1 n,
            (2 : R) ^ k * (k : R) * ((m + 1).choose (k - 1) : R) * (n.choose k : R)) +
          ∑ k ∈ Icc 1 n,
            (2 : R) ^ k * ((k + 1 : ℕ) : R) * ((m + 1).choose (k - 1) : R) *
              (n.choose (k + 1) : R) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hnk := hn_choose k hk
    calc 2 * (n : R) * ((2 : R) ^ (k - 1) * ((m + 1).choose (k - 1) : R) * (n.choose k : R))
        = (2 : R) * (2 : R) ^ (k - 1) * ((m + 1).choose (k - 1) : R) *
            ((n : R) * (n.choose k : R)) := by ring
      _ = (2 : R) ^ k * ((m + 1).choose (k - 1) : R) *
            ((k : R) * (n.choose k : R) + ((k + 1 : ℕ) : R) * (n.choose (k + 1) : R)) := by
          rw [← pow_succ', Nat.sub_add_cancel (mem_Icc.mp hk).1, hnk]
      _ = _ := by ring
  have hshift :
      ∑ k ∈ Icc 1 n,
          (2 : R) ^ k * ((k + 1 : ℕ) : R) * ((m + 1).choose (k - 1) : R) *
            (n.choose (k + 1) : R) =
        ∑ k ∈ Icc 1 n,
          if k = 1 then 0
          else (2 : R) ^ (k - 1) * (k : R) * ((m + 1).choose (k - 2) : R) *
            (n.choose k : R) := by
    cases n with
    | zero => simp
    | succ n' =>
      have hleft :
          ∑ k ∈ Icc 1 (n' + 1),
              (2 : R) ^ k * ((k + 1 : ℕ) : R) * ((m + 1).choose (k - 1) : R) *
                ((n' + 1).choose (k + 1) : R) =
            ∑ j ∈ Icc 2 (n' + 1),
              (2 : R) ^ (j - 1) * (j : R) * ((m + 1).choose (j - 2) : R) *
                ((n' + 1).choose j : R) := by
        rw [show Icc 1 (n' + 1) = insert (n' + 1) (Icc 1 n') by
              ext x; simp only [mem_insert, mem_Icc]; omega,
          sum_insert (by simp), Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_add,
          ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
          show (2 : ℕ) = 1 + 1 by rfl, show (n' + 1 + 1 : ℕ) = (n' + 1) + 1 by rfl,
          ← sum_Ico_add' (fun j : ℕ ↦ (2 : R) ^ (j - 1) * (j : R) *
            ((m + 1).choose (j - 2) : R) * ((n' + 1).choose j : R)) 1 (n' + 1) 1]
        exact sum_congr rfl fun k _ ↦ by
          rw [show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
      have hright :
          ∑ k ∈ Icc 1 (n' + 1),
              (if k = 1 then 0
              else (2 : R) ^ (k - 1) * (k : R) * ((m + 1).choose (k - 2) : R) *
                ((n' + 1).choose k : R)) =
            ∑ j ∈ Icc 2 (n' + 1),
              (2 : R) ^ (j - 1) * (j : R) * ((m + 1).choose (j - 2) : R) *
                ((n' + 1).choose j : R) := by
        rw [show Icc 1 (n' + 1) = insert 1 (Icc 2 (n' + 1)) by
              ext x; simp only [mem_insert, mem_Icc]; omega,
          sum_insert (by simp)]
        simp only [↓reduceIte, zero_add]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj1 : j ≠ 1 := by have := (mem_Icc.mp hj).1; omega
        simp [hj1]
      rw [hleft, hright]
  rw [show ((m : R) + 1) * -∑ k ∈ Icc 1 n,
        (2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R) +
      2 * (n : R) * -∑ k ∈ Icc 1 n,
        (2 : R) ^ (k - 1) * ((m + 1).choose (k - 1) : R) * (n.choose k : R) -
      ((m : R) + 3) * -∑ k ∈ Icc 1 n,
        (2 : R) ^ (k - 1) * ((m + 2).choose (k - 1) : R) * (n.choose k : R) =
      -(((m : R) + 1) * ∑ k ∈ Icc 1 n,
          (2 : R) ^ (k - 1) * (m.choose (k - 1) : R) * (n.choose k : R) +
        2 * (n : R) * ∑ k ∈ Icc 1 n,
          (2 : R) ^ (k - 1) * ((m + 1).choose (k - 1) : R) * (n.choose k : R) -
        ((m : R) + 3) * ∑ k ∈ Icc 1 n,
          (2 : R) ^ (k - 1) * ((m + 2).choose (k - 1) : R) * (n.choose k : R)) by ring,
    hmid, hshift, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib,
    neg_eq_zero]
  refine sum_eq_zero fun k hk ↦ ?_
  rcases eq_or_lt_of_le (mem_Icc.mp hk).1 with rfl | hk2
  · simp; ring
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 2 := ⟨k - 2, by omega⟩
    have hne1 : r + 2 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
    have hcast : (((m + 1 : ℤ) * (m.choose (r + 1) : ℤ) +
        2 * (r + 2 : ℤ) * ((m + 1).choose (r + 1) : ℤ) +
        (r + 2 : ℤ) * ((m + 1).choose r : ℤ) -
        (m + 3 : ℤ) * ((m + 2).choose (r + 1) : ℤ) : ℤ) : R) = 0 := by
      rw [momentS_recurrence_binom_identity m r, Int.cast_zero]
    push_cast at hcast ⊢
    linear_combination ((2 : R) ^ (r + 1) * (n.choose (r + 2) : R)) * hcast

/-- The auxiliary orthogonal polynomials `p_m(x)` (`Remark:moments`):
`p_0 = 1`, `p_1 = X`, `p_{m+2} = X * p_{m+1} + C (((m + 1) * (m + 2) : ℕ) : R) * p_m`. -/
def momentPolyP (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | m + 2 => X * momentPolyP R (m + 1) + C (((m + 1) * (m + 2) : ℕ) : R) * momentPolyP R m

/-- Definitional unfolding of `momentPolyP`. -/
theorem momentPolyP_def (R : Type*) [CommRing R] (m : ℕ) :
    momentPolyP R m = match m with
      | 0 => 1
      | 1 => X
      | k + 2 => X * momentPolyP R (k + 1) + C (((k + 1) * (k + 2) : ℕ) : R) * momentPolyP R k :=
  match m with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp, grind =]
theorem momentPolyP_zero (R : Type*) [CommRing R] : momentPolyP R 0 = 1 := rfl

@[simp, grind =]
theorem momentPolyP_one (R : Type*) [CommRing R] : momentPolyP R 1 = X := rfl

@[simp, grind =]
theorem momentPolyP_add_two (R : Type*) [CommRing R] (m : ℕ) :
    momentPolyP R (m + 2) =
      X * momentPolyP R (m + 1) + C (((m + 1) * (m + 2) : ℕ) : R) * momentPolyP R m := rfl

private lemma momentS_one_zero {R : Type*} [CommRing R] (n : ℕ) :
    momentS n (1 : R) 0 = -(n : R) := by
  cases n with
  | zero => simp
  | succ n' =>
    rw [momentS_apply, zero_add, pow_one, neg_one_mul,
      show Icc 1 (n' + 1) = insert 1 (Icc 2 (n' + 1)) by
        ext x; simp only [mem_insert, mem_Icc]; omega, sum_insert (by simp)]
    have htail : ∑ k ∈ Icc 2 (n' + 1),
        (2 : R) ^ (k - 1) * ((0 : ℕ).choose (k - 1) : R) * ((n' + 1).choose k : R) = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Icc.mp hk).1; omega : 0 < k - 1)]; simp
    rw [htail, add_zero]
    simp

private lemma momentS_one_one {R : Type*} [CommRing R] (n : ℕ) :
    momentS n (1 : R) 1 = -((n : R) ^ 2) := by
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | h2
  · have hn0 : n = 0 := by omega
    subst hn0; simp
  · simp [momentS_apply]
  · rw [momentS_apply,
      show Icc 1 n = insert 1 (insert 2 (Icc 3 n)) by
        ext x; simp only [mem_insert, mem_Icc]; omega,
      sum_insert (by simp), sum_insert (by simp)]
    have htail : ∑ k ∈ Icc 3 n,
        (2 : R) ^ (k - 1) * ((1 : ℕ).choose (k - 1) : R) * (n.choose k : R) = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Icc.mp hk).1; omega : 1 < k - 1)]; simp
    rw [htail, add_zero]
    simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      Nat.choose_one_right, show 2 - 1 = 1 by rfl, pow_one, Nat.choose_self, one_pow, neg_mul]
    have hch2 : (2 : R) * (n.choose 2 : R) = (n : R) * ((n : R) - 1) := by
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have hz : ((2 * n.choose 2 : ℕ) : R) = ((n * (n - 1) : ℕ) : R) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hz
      exact hz
    linear_combination -hch2

/-- Repaired relation (`Remark:moments`, line 330 with `p_m(2n)`): `momentS n a m =`
`-(a ^ (m + 1) * (n : K) / ((m + 1).factorial : K)) * (momentPolyP K m).eval (2 * (n : K))`. -/
theorem momentS_eq_momentPolyP {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) (m : ℕ) :
    momentS n a m =
      -(a ^ (m + 1) * (n : K) / ((m + 1).factorial : K)) *
        (momentPolyP K m).eval (2 * (n : K)) := by
  cases n with
  | zero => simp
  | succ n' =>
    set n := n' + 1
    suffices h1 : ∀ k : ℕ,
        momentS n (1 : K) k = -((n : K) / ((k + 1).factorial : K)) *
          (momentPolyP K k).eval (2 * (n : K)) by
      rw [momentS_eq_pow_mul_one, h1 m]; ring
    intro k
    induction k using Nat.twoStepInduction with
    | zero => rw [momentS_one_zero, momentPolyP_zero, eval_one]; norm_num
    | one => rw [momentS_one_one, momentPolyP_one, eval_X]; norm_num [Nat.factorial]; ring
    | more k ih0 ih1 =>
      have hrec := momentS_recurrence n (1 : K) k
      simp only [one_pow] at hrec
      rw [ih0, ih1] at hrec
      rw [momentPolyP_add_two, eval_add, eval_mul, eval_X, eval_mul, eval_C]
      have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hk2 : ((k + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hk3 : ((k + 3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hf1 : ((k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((k + 2).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : ((k + 2).factorial : K) = ((k + 2 : ℕ) : K) * ((k + 1).factorial : K) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac3 : ((k + 3).factorial : K) = ((k + 3 : ℕ) : K) * ((k + 2).factorial : K) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [show (k + 2 + 1 : ℕ) = k + 3 by omega]
      have heq_rec :
          ((k + 3 : ℕ) : K) * momentS n 1 (k + 2) =
            -((k + 1 : ℕ) : K) * ((n : K) / ((k + 1).factorial : K)) *
                (momentPolyP K k).eval (2 * (n : K)) -
              2 * (n : K) * ((n : K) / ((k + 2).factorial : K)) *
                (momentPolyP K (k + 1)).eval (2 * (n : K)) := by
        push_cast at hrec ⊢; linear_combination -hrec
      have hmul : momentS n 1 (k + 2) =
          -(((k + 1 : ℕ) : K) * (n : K) / (((k + 3 : ℕ) : K) * ((k + 1).factorial : K)) *
              (momentPolyP K k).eval (2 * (n : K)) +
            2 * (n : K) * (n : K) / (((k + 3 : ℕ) : K) * ((k + 2).factorial : K)) *
              (momentPolyP K (k + 1)).eval (2 * (n : K))) := by
        apply mul_left_cancel₀ hk3
        rw [heq_rec]; field_simp [hk3, hf1, hf2]; ring
      rw [hmul, hfac3, hfac2]
      push_cast at hk1 hk2 hk3 ⊢
      field_simp [hk1, hk2, hk3, hf1]; ring

/-- Divided form of `Remark:moments` (line 366 with `p_m(2n)`): for `1 ≤ n` and `a ≠ 0`,
`-(m + 1)! / (a^{m + 1} n) s_m = p_m(2n)`. -/
theorem eval_momentPolyP_two_mul_eq_div_momentS {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {a : K} (ha : a ≠ 0) (m : ℕ) :
    -(((m + 1).factorial : K) / (a ^ (m + 1) * (n : K))) * momentS n a m =
      (momentPolyP K m).eval (2 * (n : K)) := by
  rw [momentS_eq_momentPolyP n a m]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hapow : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha
  have hfac : ((m + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn0, hapow, hfac]

private lemma ascPochhammer_eval_two_eq_factorial_succ {K : Type*} [CommRing K] (k : ℕ) :
    (ascPochhammer K k).eval (2 : K) = ((k + 1).factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, show (2 : K) + (k : K) = ((k + 2 : ℕ) : K) by
        push_cast; ring,
      ← Nat.cast_mul, mul_comm ((k + 1).factorial),
      show (k + 2) * (k + 1).factorial = (k + 2).factorial from
        (Nat.factorial_succ (k + 1)).symm]

private lemma ordinaryHypergeometric_neg_natCast_two {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (x : K) :
    ((m + 1).factorial : K) * ordinaryHypergeometric (-(m : K)) (1 - x) 2 (2 : K) =
      ∑ k ∈ range (m + 1),
        (m.choose k : K) * ((m + 1).factorial : K) / ((k + 1).factorial : K) *
          (-2 : K) ^ k * (ascPochhammer K k).eval (1 - x) := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (m + 1))]
  · rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hneg_m : (k ! : K)⁻¹ * (ascPochhammer K k).eval (-(m : K)) =
        (m.choose k : K) * (-1 : K) ^ k := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer K (m : K) k,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      push_cast; field_simp [hk_ne]
    rw [smul_eq_mul, ascPochhammer_eval_two_eq_factorial_succ,
      show (-2 : K) ^ k = (-1 : K) ^ k * (2 : K) ^ k by rw [← mul_pow]; norm_num]
    calc ((m + 1).factorial : K) *
            ((k ! : K)⁻¹ * (ascPochhammer K k).eval (-(m : K)) *
              (ascPochhammer K k).eval (1 - x) *
              (((k + 1).factorial : K))⁻¹ * (2 : K) ^ k)
        = ((m + 1).factorial : K) *
            (((k ! : K)⁻¹ * (ascPochhammer K k).eval (-(m : K))) *
              (ascPochhammer K k).eval (1 - x) *
              (((k + 1).factorial : K))⁻¹ * (2 : K) ^ k) := by ring
      _ = _ := by rw [hneg_m]; ring
  · intro k hk
    have hk_gt : m < k := by rw [mem_range, not_lt] at hk; omega
    simp [ascPochhammer_eval_neg_natCast_of_lt hk_gt]

/-- Repaired hypergeometric evaluation at `n : ℕ` (`Remark:moments`, line 369 with `p_m(2n)`). -/
theorem eval_momentPolyP_two_mul_natCast_eq_hypergeometric {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m n : ℕ) (hn : 1 ≤ n) :
    (momentPolyP K m).eval (2 * (n : K)) =
      ((m + 1).factorial : K) * ordinaryHypergeometric (-(m : K)) (1 - (n : K)) 2 (2 : K) := by
  rw [ordinaryHypergeometric_neg_natCast_two]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hterm : ∀ k ∈ range (m + 1),
      (n : K) * ((m.choose k : K) * ((m + 1).factorial : K) / ((k + 1).factorial : K) *
          (-2 : K) ^ k * (ascPochhammer K k).eval (1 - (n : K))) =
        ((m + 1).factorial : K) *
          ((2 : K) ^ k * (m.choose k : K) * (n.choose (k + 1) : K)) := by
    intro k _
    have hpoch : (ascPochhammer K k).eval (1 - (n : K)) =
        (-1 : K) ^ k * ((n - 1).descFactorial k : K) := by
      have h1 : (1 - (n : K)) = -((n - 1 : ℕ) : K) := by rw [Nat.cast_sub hn, Nat.cast_one]; ring
      rw [h1, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
    have hdesc : n * (n - 1).descFactorial k = (k + 1).factorial * n.choose (k + 1) := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      rw [Nat.succ_sub_one, ← Nat.succ_descFactorial_succ n' k,
        Nat.descFactorial_eq_factorial_mul_choose]
    have hdescK : (n : K) * ((n - 1).descFactorial k : K) =
        ((k + 1).factorial : K) * (n.choose (k + 1) : K) := by exact_mod_cast hdesc
    have hfac_ne : ((k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hpoch, show (-2 : K) ^ k = (-1 : K) ^ k * (2 : K) ^ k by rw [← mul_pow]; norm_num]
    calc (n : K) * ((m.choose k : K) * ((m + 1).factorial : K) / ((k + 1).factorial : K) *
            ((-1 : K) ^ k * (2 : K) ^ k) * ((-1 : K) ^ k * ((n - 1).descFactorial k : K)))
        = (m.choose k : K) * ((m + 1).factorial : K) / ((k + 1).factorial : K) *
            ((-1 : K) ^ k * (-1 : K) ^ k) * (2 : K) ^ k *
            ((n : K) * ((n - 1).descFactorial k : K)) := by ring
      _ = (m.choose k : K) * ((m + 1).factorial : K) / ((k + 1).factorial : K) * 1 * (2 : K) ^ k *
            (((k + 1).factorial : K) * (n.choose (k + 1) : K)) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, hdescK]
      _ = ((m + 1).factorial : K) * ((2 : K) ^ k * (m.choose k : K) * (n.choose (k + 1) : K)) := by
          field_simp [hfac_ne]
  apply mul_left_cancel₀ hn0
  rw [mul_sum, sum_congr rfl hterm, ← mul_sum]
  have hS := eval_momentPolyP_two_mul_eq_div_momentS hn (one_ne_zero : (1 : K) ≠ 0) m
  have hfac : ((m + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hS, one_pow, one_mul, momentS_apply, one_pow, neg_one_mul]
  have hsum :
      ∑ k ∈ range (m + 1), (2 : K) ^ k * (m.choose k : K) * (n.choose (k + 1) : K) =
        ∑ j ∈ Icc 1 n, (2 : K) ^ (j - 1) * (m.choose (j - 1) : K) * (n.choose j : K) := by
    have hr : ∑ k ∈ range (m + 1), (2 : K) ^ k * (m.choose k : K) * (n.choose (k + 1) : K) =
        ∑ j ∈ Icc 1 (m + 1), (2 : K) ^ (j - 1) * (m.choose (j - 1) : K) * (n.choose j : K) := by
      have hr0 :
          ∑ k ∈ range (m + 1), (2 : K) ^ k * (m.choose k : K) * (n.choose (k + 1) : K) =
            ∑ k ∈ Ico 0 (m + 1),
              (2 : K) ^ ((k + 1) - 1) * (m.choose ((k + 1) - 1) : K) * (n.choose (k + 1) : K) := by
        rw [Nat.Ico_zero_eq_range]; simp
      rw [hr0, ← Finset.Ico_add_one_right_eq_Icc,
        sum_Ico_add' (fun j : ℕ ↦ (2 : K) ^ (j - 1) * (m.choose (j - 1) : K) *
          (n.choose j : K)) 0 (m + 1) 1, zero_add]
    have hL :
        ∑ j ∈ Icc 1 (min (m + 1) n),
            (2 : K) ^ (j - 1) * (m.choose (j - 1) : K) * (n.choose j : K) =
          ∑ j ∈ Icc 1 (m + 1),
            (2 : K) ^ (j - 1) * (m.choose (j - 1) : K) * (n.choose j : K) := by
      refine sum_subset (Icc_subset_Icc_right (min_le_left _ _)) fun j hj hnot ↦ ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hj_le : j ≤ m + 1 := (mem_Icc.mp hj).2
      simp only [mem_Icc, not_and, not_le] at hnot
      have hmin : min (m + 1) n < j := hnot hj1
      rw [min_lt_iff] at hmin
      have hjlt : n < j := by rcases hmin with h1 | h2 <;> omega
      rw [Nat.choose_eq_zero_of_lt hjlt, Nat.cast_zero, mul_zero]
    have hR :
        ∑ j ∈ Icc 1 (min (m + 1) n),
            (2 : K) ^ (j - 1) * (m.choose (j - 1) : K) * (n.choose j : K) =
          ∑ j ∈ Icc 1 n,
            (2 : K) ^ (j - 1) * (m.choose (j - 1) : K) * (n.choose j : K) := by
      refine sum_subset (Icc_subset_Icc_right (min_le_right _ _)) fun j hj hnot ↦ ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hj_le : j ≤ n := (mem_Icc.mp hj).2
      simp only [mem_Icc, not_and, not_le] at hnot
      have hmin : min (m + 1) n < j := hnot hj1
      rw [min_lt_iff] at hmin
      have hjlt : m < j - 1 := by rcases hmin with h1 | h2 <;> omega
      rw [Nat.choose_eq_zero_of_lt hjlt, Nat.cast_zero, mul_zero, zero_mul]
    rw [hr, ← hL, hR]
  rw [hsum]
  field_simp [hn0, hfac]

/-- Repaired hypergeometric formula (`Remark:moments`, line 369 with `p_m(2x)`): for any `m : ℕ`
and `x : K`, `(momentPolyP K m).eval (2 * x) =`
`((m + 1).factorial : K) * ordinaryHypergeometric (-(m : K)) (1 - x) 2 2`. -/
theorem eval_momentPolyP_two_mul_eq_hypergeometric {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (x : K) :
    (momentPolyP K m).eval (2 * x) =
      ((m + 1).factorial : K) * ordinaryHypergeometric (-(m : K)) (1 - x) 2 (2 : K) := by
  classical
  let Q : K[X] := ∑ k ∈ range (m + 1),
    C ((m.choose k : K) * ((m + 1).factorial : K) / ((k + 1).factorial : K) * (-2 : K) ^ k) *
      (ascPochhammer K k).comp (1 - X)
  let P : K[X] := (momentPolyP K m).comp (C (2 : K) * X)
  have hdiff : P - Q = 0 := by
    by_contra hne
    set d : ℕ := (P - Q).natDegree
    let S : Finset K := (Icc 1 (d + 1)).image (Nat.cast : ℕ → K)
    have hcard : S.card = d + 1 := by
      rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
    have hroots : S ⊆ (P - Q).roots.toFinset := by
      intro y hy
      obtain ⟨n, hn_mem, rfl⟩ := mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, sub_eq_zero]
      have hP : P.eval (n : K) = (momentPolyP K m).eval (2 * (n : K)) := by simp [P, eval_comp]
      have hQ : Q.eval (n : K) =
          ((m + 1).factorial : K) * ordinaryHypergeometric (-(m : K)) (1 - (n : K)) 2 2 := by
        rw [ordinaryHypergeometric_neg_natCast_two]; simp [Q, eval_finsetSum, eval_comp]
      rw [hP, hQ]
      exact eval_momentPolyP_two_mul_natCast_eq_hypergeometric m n (mem_Icc.mp hn_mem).1
    have hle : S.card ≤ (P - Q).natDegree :=
      (card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q)))
    omega
  have heval := congrArg (fun p : K[X] ↦ p.eval x) (sub_eq_zero.mp hdiff)
  have hP : P.eval x = (momentPolyP K m).eval (2 * x) := by simp [P, eval_comp]
  have hQ : Q.eval x =
      ((m + 1).factorial : K) * ordinaryHypergeometric (-(m : K)) (1 - x) 2 2 := by
    rw [ordinaryHypergeometric_neg_natCast_two]; simp [Q, eval_finsetSum, eval_comp]
  rw [← hP, ← hQ, heval]

end Moments

/-! ### 3. Connection to Meixner–Pollaczek polynomials $P_m^{(1)}(\cdot\,;\pi/2)$ -/

section MeixnerPollaczek

/-- The Meixner–Pollaczek polynomial `P_m^{(1)}(x; \pi / 2)` (`Remark:moments`, line 370):
`((m + 1 : ℕ) : ℂ) * Complex.I ^ m * ordinaryHypergeometric (-(m : ℂ)) (1 + Complex.I * x) 2 2`. -/
def meixnerPollaczekOne (x : ℂ) (m : ℕ) : ℂ :=
  ((m + 1 : ℕ) : ℂ) * Complex.I ^ m *
    ordinaryHypergeometric (-(m : ℂ)) (1 + Complex.I * x) 2 2

/-- Definitional unfolding of `meixnerPollaczekOne`. -/
theorem meixnerPollaczekOne_def (x : ℂ) (m : ℕ) :
    meixnerPollaczekOne x m =
      ((m + 1 : ℕ) : ℂ) * Complex.I ^ m *
        ordinaryHypergeometric (-(m : ℂ)) (1 + Complex.I * x) 2 2 := rfl

/-- Repaired Meixner–Pollaczek relation (`Remark:moments`, line 370 with `p_m(2x)`):
for any `x : ℂ` and `m : ℕ`, `(momentPolyP ℂ m).eval (2 * x) =`
`(m.factorial : ℂ) / Complex.I ^ m * meixnerPollaczekOne (Complex.I * x) m`. -/
theorem eval_momentPolyP_two_mul_eq_meixnerPollaczekOne (x : ℂ) (m : ℕ) :
    (momentPolyP ℂ m).eval (2 * x) =
      (m.factorial : ℂ) / Complex.I ^ m * meixnerPollaczekOne (Complex.I * x) m := by
  rw [eval_momentPolyP_two_mul_eq_hypergeometric, meixnerPollaczekOne_def]
  have hI : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have harg : 1 + Complex.I * (Complex.I * x) = 1 - x := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [harg, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hI]

/-- Repaired Meixner–Pollaczek relation at `x = n : ℕ` (`Remark:moments`, line 370 with
`p_m(2n)`). -/
theorem eval_momentPolyP_two_mul_natCast_eq_meixnerPollaczekOne (n m : ℕ) :
    (momentPolyP ℂ m).eval (2 * (n : ℂ)) =
      (m.factorial : ℂ) / Complex.I ^ m * meixnerPollaczekOne (Complex.I * (n : ℂ)) m :=
  eval_momentPolyP_two_mul_eq_meixnerPollaczekOne (n : ℂ) m

end MeixnerPollaczek

/-! ### 4. Alternating binomial sum identity -/

section BinomialIdentity

/-- Alternating binomial sum identity (line 489 of `DyachFonsTyagl_SchwarzMatrices.tex`):
for all `m, ℓ, i : ℕ`,
`\sum_{k=0}^m (-1)^{m-k} \binom{m}{k} \binom{k+\ell}{i} = \binom{\ell}{i-m}` (where the right-hand
side is `0` when `i < m`). -/
theorem alternating_choose_sum_identity {R : Type*} [CommRing R] (m ℓ i : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * ((k + ℓ).choose i : R) =
      if m ≤ i then (ℓ.choose (i - m) : R) else 0 := by
  induction m generalizing ℓ i with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ' _ (m + 1), Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      zero_add]
    have hterm : ∀ j ∈ range (m + 1),
        (-1 : R) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : R) *
          ((j + 1 + ℓ).choose i : R) =
        (-1 : R) ^ (m - j) * (m.choose (j + 1) : R) * ((j + 1 + ℓ).choose i : R) +
          (-1 : R) ^ (m - j) * (m.choose j : R) * ((j + (ℓ + 1)).choose i : R) := by
      intro j _
      rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add,
        show j + 1 + ℓ = j + (ℓ + 1) by omega]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib]
    have hshift :
        ∑ j ∈ range (m + 1),
            (-1 : R) ^ (m - j) * (m.choose (j + 1) : R) * ((j + 1 + ℓ).choose i : R) +
          (-1 : R) ^ (m + 1) * (ℓ.choose i : R) =
        -∑ k ∈ range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * ((k + ℓ).choose i : R) := by
      have h0 :
          ∑ k ∈ range (m + 1), (-1 : R) ^ (m + 1 - k) * (m.choose k : R) * ((k + ℓ).choose i : R) =
            ∑ j ∈ range m,
              (-1 : R) ^ (m - j) * (m.choose (j + 1) : R) * ((j + 1 + ℓ).choose i : R) +
              (-1 : R) ^ (m + 1) * (ℓ.choose i : R) := by
        rw [sum_range_succ' _ m, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          zero_add]
        refine congrArg (· + (-1 : R) ^ (m + 1) * (ℓ.choose i : R)) (sum_congr rfl fun j _ ↦ ?_)
        rw [Nat.succ_sub_succ]
      have hm_last :
          ∑ j ∈ range (m + 1),
              (-1 : R) ^ (m - j) * (m.choose (j + 1) : R) * ((j + 1 + ℓ).choose i : R) =
            ∑ j ∈ range m,
              (-1 : R) ^ (m - j) * (m.choose (j + 1) : R) * ((j + 1 + ℓ).choose i : R) := by
        rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
          mul_zero, zero_mul, add_zero]
      have hneg :
          ∑ k ∈ range (m + 1),
              (-1 : R) ^ (m + 1 - k) * (m.choose k : R) * ((k + ℓ).choose i : R) =
            -∑ k ∈ range (m + 1),
              (-1 : R) ^ (m - k) * (m.choose k : R) * ((k + ℓ).choose i : R) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
        ring
      rw [hm_last, ← h0, hneg]
    calc (∑ j ∈ range (m + 1),
            (-1 : R) ^ (m - j) * (m.choose (j + 1) : R) * ((j + 1 + ℓ).choose i : R) +
          ∑ j ∈ range (m + 1),
            (-1 : R) ^ (m - j) * (m.choose j : R) * ((j + (ℓ + 1)).choose i : R)) +
          (-1 : R) ^ (m + 1) * (ℓ.choose i : R)
        = (∑ j ∈ range (m + 1),
            (-1 : R) ^ (m - j) * (m.choose j : R) * ((j + (ℓ + 1)).choose i : R)) +
          (∑ j ∈ range (m + 1),
            (-1 : R) ^ (m - j) * (m.choose (j + 1) : R) * ((j + 1 + ℓ).choose i : R) +
            (-1 : R) ^ (m + 1) * (ℓ.choose i : R)) := by ring
      _ = (if m ≤ i then ((ℓ + 1).choose (i - m) : R) else 0) +
          -(if m ≤ i then (ℓ.choose (i - m) : R) else 0) := by rw [hshift, ih (ℓ + 1) i, ih ℓ i]
      _ = if m + 1 ≤ i then (ℓ.choose (i - (m + 1)) : R) else 0 := by
          split_ifs with h1 h2
          · rw [show i - m = (i - (m + 1)) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
            ring
          · have him : i = m := by omega
            subst him
            simp
          · omega
          · simp

/-- Alternating binomial sum identity for `m ≤ i` (line 489 of
`DyachFonsTyagl_SchwarzMatrices.tex`). -/
theorem alternating_choose_sum_identity_of_le {R : Type*} [CommRing R] {m i : ℕ} (hmi : m ≤ i)
    (ℓ : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * ((k + ℓ).choose i : R) =
      (ℓ.choose (i - m) : R) := by
  rw [alternating_choose_sum_identity, ite_eq_left hmi]

end BinomialIdentity

section Discrepancies

/-- Concrete discrepancy witness (`Theorem.rat.func`, line 253): at `n = 3, a = 1, z = 2`, the
second partial-fraction term has numerator `alphaCoeff 3 1 2 = -6`, not `alphaCoeff 3 1 1 = -3`. -/
theorem theorem_rat_func_paper_discrepancy :
    (schwarzQBinomPoly (3 : ℕ) (1 : ℚ)).eval (2 : ℚ) / ((2 : ℚ) - 1) ^ 3 ≠
      alphaCoeff 3 (1 : ℚ) 1 / ((2 : ℚ) - 1) ^ 1 +
        alphaCoeff 3 (1 : ℚ) 1 / ((2 : ℚ) - 1) ^ 2 +
        alphaCoeff 3 (1 : ℚ) 3 / ((2 : ℚ) - 1) ^ 3 := by
  rw [eval_schwarzQBinomPoly_div (by decide) (1 : ℚ) (by norm_num)]
  simp [Finset.sum_Icc_succ_top, alphaCoeff_apply]
  norm_num

/-- Concrete discrepancy witness (`Remark:moments`, lines 330 and 364): at `n = 1, m = 1, a = 1`,
`momentS 1 1 1 = -1`, whereas `-(1 ^ 2 * 1 / 2!) * (momentPolyP ℚ 1).eval 1 = -1 / 2`. -/
theorem remark_moments_paper_discrepancy :
    momentS 1 (1 : ℚ) 1 ≠
      -((1 : ℚ) ^ 2 * (1 : ℕ) / ((2 : ℕ).factorial : ℚ)) * (momentPolyP ℚ 1).eval (1 : ℚ) := by
  simp [momentS_apply, momentPolyP_one]

end Discrepancies

end

end Papers.arxiv_2406_11032
