module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Gurin, "Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3",
arXiv:2407.17121 (dated 2025-06-30), https://arxiv.org/abs/2407.17121. Original paper copyright
(c) 2025 Nikita Gurin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.SuccPred.Int

/-!
# Base Power-Sum Identities and Fermat's Little Theorem

Formalization of Section 1 (Introduction) of Nikita Gurin, *"Integer Powers Expressed as Nested
Sums of Lower Powers modulo 2, 3"* (`arXiv:2407.17121`, dated `2025-06-30`), establishing
reusable integer-interval summation helpers, parity sign-extension formulas for negative bases,
the base telescoping power-sum representations over `ℤ`, `ℚ`, and `ℕ`, and a proof of Fermat's
Little Theorem via the first base power-sum identity.

## Main declarations

- `Papers.arxiv_2407_17121.sum_int_Icc_one_succ`, `Papers.arxiv_2407_17121.sum_int_Icc_shift_one`,
  `Papers.arxiv_2407_17121.two_dvd_pred_mul`: reusable integer-interval sum and parity divisibility
  helpers.
- `neg_pow_eq_neg_abs_of_odd`, `neg_pow_eq_abs_of_even`:
  sign-extension identities for powers of negated integers.
- `base_identity_tail_eq`, `pow_eq_add_sum_succ_sub`,
  `pow_eq_add_sum_succ_sub_rat`, `pow_eq_add_sum_succ_sub_nat`:
  base identity expressing $x^n$ as $x + \sum_{k=1}^{x-1} ((k+1)^n - (k^n + 1))$ over `ℤ`, `ℚ`,
  and `ℕ`, together with its inductive tail invariant.
- `Papers.arxiv_2407_17121.factorial_mul_factorial_dvd_factorial_pred`,
  `Papers.arxiv_2407_17121.succ_pow_sub_pow_sub_one_eq_prime_mul`,
  `fermat_little_theorem`, `fermat_little_theorem_nat`:
  prime-factorial divisibility and Fermat's Little Theorem over `ℤ` and `ℕ`.
- `Papers.arxiv_2407_17121.pow_eq_sum_sub_pred`, `Papers.arxiv_2407_17121.pow_eq_sum_sub_pred_rat`:
  shifted difference-of-powers identity $x^n = \sum_{k=1}^{x} (k^n - (k - 1)^n)$ over `ℤ` and `ℚ`.

## Source correspondence

- Source file (in `arXiv:2407.17121`, `arXiv:2407.17121` dated `2025-06-30`):
  `Integer_Powers_Expressed_as_Nested_Sums_of_Lower_Powers_modulo_2,_3.tex`:
  - `L37` (sign extension to negative integers): `neg_pow_eq_neg_abs_of_odd`,
    `Papers.arxiv_2407_17121.neg_pow_eq_abs_of_even`.
  - `L38`, `L42-64` (Identity (1) / Lemma 1.1): `Papers.arxiv_2407_17121.base_identity_tail_eq`,
    `pow_eq_add_sum_succ_sub`, `pow_eq_add_sum_succ_sub_rat`,
    `Papers.arxiv_2407_17121.pow_eq_add_sum_succ_sub_nat`.
  - `L66-71` (Theorem 1.1, Fermat's Little Theorem):
    `Papers.arxiv_2407_17121.factorial_mul_factorial_dvd_factorial_pred`,
    `Papers.arxiv_2407_17121.succ_pow_sub_pow_sub_one_eq_prime_mul`,
    `fermat_little_theorem`, `fermat_little_theorem_nat`.
  - `L75-83` (Identity (2) / Lemma 1.2): `Papers.arxiv_2407_17121.pow_eq_sum_sub_pred`,
    `Papers.arxiv_2407_17121.pow_eq_sum_sub_pred_rat`.
  - Reusable helpers for downstream modules: `Papers.arxiv_2407_17121.sum_int_Icc_one_succ`,
    `Papers.arxiv_2407_17121.sum_int_Icc_shift_one`, `Papers.arxiv_2407_17121.two_dvd_pred_mul`.
-/

public section

open scoped Nat

namespace Papers.arxiv_2407_17121

/-! ### 1. Reusable Interval Sum and Parity Helpers -/

/-- Splitting off the top endpoint `m + 1` of a sum over `Finset.Icc (1 : ℤ) (m + 1)` when
`0 ≤ m`. -/
theorem sum_int_Icc_one_succ {R : Type*} [AddCommMonoid R] (m : ℤ) (hm : 0 ≤ m) (f : ℤ → R) :
    ∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), f k = (∑ k ∈ Finset.Icc (1 : ℤ) m, f k) + f (m + 1) := by
  have hmem : m + 1 ∉ Finset.Icc (1 : ℤ) m := by simp
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : (1 : ℤ) ≤ m + 1),
    Finset.sum_insert hmem, add_comm]

/-- Shifting the summation index by `1` on an integer closed interval from `1` to `x - 1`. -/
theorem sum_int_Icc_shift_one {R : Type*} [AddCommMonoid R] (x : ℤ) (f : ℤ → R) :
    ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), f (k + 1) = ∑ k ∈ Finset.Icc (2 : ℤ) x, f k := by
  have hsum : ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), f (k + 1) =
      ∑ k ∈ (Finset.Icc (1 : ℤ) (x - 1)).map (addRightEmbedding 1), f k := by
    rw [Finset.sum_map]
    rfl
  rw [hsum, Finset.map_add_right_Icc]
  have h1 : (1 : ℤ) + 1 = 2 := by norm_num
  have h2 : x - 1 + 1 = x := by omega
  rw [h1, h2]

/-- Two consecutive integers have an even product: `2 ∣ (x - 1) * x` for every `x : ℤ`. -/
theorem two_dvd_pred_mul (x : ℤ) : (2 : ℤ) ∣ (x - 1) * x := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' x
  · exact ⟨(2 * k - 1) * k, by ring⟩
  · exact ⟨k * (2 * k + 1), by ring⟩

/-! ### 2. Sign Extension to Negative Integers -/

/-- For a nonnegative integer `x` and an odd exponent `n`, `(-x) ^ n = - |x ^ n|`. -/
theorem neg_pow_eq_neg_abs_of_odd {x : ℤ} (hx : 0 ≤ x) {n : ℕ} (hn : Odd n) :
    (-x) ^ n = - |x ^ n| := by
  rw [hn.neg_pow, abs_of_nonneg (pow_nonneg hx n)]

/-- For any integer `x` and an even exponent `n`, `(-x) ^ n = |x ^ n|`. -/
theorem neg_pow_eq_abs_of_even (x : ℤ) {n : ℕ} (hn : Even n) : (-x) ^ n = |x ^ n| := by
  rw [hn.neg_pow, abs_of_nonneg (hn.pow_nonneg x)]

/-! ### 3. Base Power-Sum Representation -/

/-- Inductive tail invariant for the base power-sum identity: for every integer `i` with
`1 ≤ i ≤ x - 1`, replacing the initial prefix `1, …, i - 1` of the sum
`∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ((k + 1) ^ n - (k ^ n + 1))` by `i ^ n - i` preserves the
expression `x + ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ((k + 1) ^ n - (k ^ n + 1))`. -/
theorem base_identity_tail_eq (x : ℤ) (n : ℕ) (i : ℤ) (hi1 : 1 ≤ i) (hix : i ≤ x - 1) :
    x + (∑ k ∈ Finset.Icc i (x - 1), ((k + 1) ^ n - (k ^ n + 1))) + i ^ n - i =
      x + ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ((k + 1) ^ n - (k ^ n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, 1 + (m : ℤ) = i := ⟨(i - 1).toNat, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hix' : 1 + (m : ℤ) ≤ x - 1 := by omega
    have hsplit : ∑ k ∈ Finset.Icc (1 + (m : ℤ)) (x - 1), ((k + 1) ^ n - (k ^ n + 1)) =
        ((1 + (m : ℤ) + 1) ^ n - ((1 + (m : ℤ)) ^ n + 1)) +
          ∑ k ∈ Finset.Icc (1 + (m : ℤ) + 1) (x - 1), ((k + 1) ^ n - (k ^ n + 1)) := by
      have hmem : 1 + (m : ℤ) ∉ Finset.Icc (1 + (m : ℤ) + 1) (x - 1) := by simp
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hix', Finset.sum_insert hmem]
    have hih := ih (by omega) hix'
    rw [hsplit] at hih
    have hm1 : (1 : ℤ) + ↑(m + 1) = 1 + (m : ℤ) + 1 := by push_cast; ring
    rw [hm1]
    linarith

/-- Base power-sum representation over `ℤ`: for every positive integer `x` and every positive
natural exponent `n`, `x ^ n = x + ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ((k + 1) ^ n - (k ^ n + 1))`.
-/
theorem pow_eq_add_sum_succ_sub (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    x ^ n = x + ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ((k + 1) ^ n - (k ^ n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_lt_of_le (by omega : (1 : ℤ) ≤ x) with rfl | hx2
  · simp
  · have htail := base_identity_tail_eq x (m + 1) (x - 1) (by omega) le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton] at htail
    have hstep : x - 1 + 1 = x := by omega
    rw [hstep] at htail
    linarith

/-- Rational-valued version of the base power-sum representation for a positive integer `x` and
a positive natural exponent `n`. -/
theorem pow_eq_add_sum_succ_sub_rat (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    (x : ℚ) ^ n =
      (x : ℚ) + ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), (((k + 1 : ℤ) : ℚ) ^ n - ((k : ℚ) ^ n + 1)) :=
  by
  have h := congrArg (Int.cast (R := ℚ)) (pow_eq_add_sum_succ_sub x hx n hn)
  push_cast at h ⊢
  exact h

/-- Natural-number version of the base power-sum representation: for positive natural numbers
`x` and `n`, `x ^ n = x + ∑ k ∈ Finset.Ico 1 x, ((k + 1) ^ n - (k ^ n + 1))`. -/
theorem pow_eq_add_sum_succ_sub_nat (x n : ℕ) (hx : 0 < x) (hn : 0 < n) :
    x ^ n = x + ∑ k ∈ Finset.Ico 1 x, ((k + 1) ^ n - (k ^ n + 1)) := by
  have hle : ∀ k : ℕ, k ^ n + 1 ≤ (k + 1) ^ n :=
    fun k ↦ Nat.pow_lt_pow_left (Nat.lt_succ_self k) hn.ne'
  have hz := pow_eq_add_sum_succ_sub (x : ℤ) (Int.natCast_pos.mpr hx) n hn
  have hsum :
      ((∑ k ∈ Finset.Ico 1 x, ((k + 1) ^ n - (k ^ n + 1)) : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc (1 : ℤ) ((x : ℤ) - 1), ((k + 1) ^ n - (k ^ n + 1)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_nbij' (fun k : ℕ ↦ (k : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k _
      exact Int.toNat_natCast k
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Int.toNat_of_nonneg (by omega)
    · intro k _
      rw [Int.ofNat_sub (hle k)]
      push_cast
      rfl
  exact Int.natCast_inj.mp (by rw [Nat.cast_pow, Nat.cast_add, hsum]; exact hz)

/-! ### 4. Fermat's Little Theorem via the Base Identity -/

/-- For a prime `p` and `1 ≤ i ≤ p - 1`, the product `i ! * (p - i)!` divides `(p - 1)!`. -/
theorem factorial_mul_factorial_dvd_factorial_pred {p i : ℕ} (hp : p.Prime)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) : i ! * (p - i)! ∣ (p - 1)! := by
  have hpi : p - i < p := by omega
  have hip_lt : i < p := by omega
  have hcop : Nat.Coprime (i ! * (p - i)!) p :=
    ((hp.coprime_factorial_of_lt hip_lt).mul_right (hp.coprime_factorial_of_lt hpi)).symm
  have hdvd : i ! * (p - i)! ∣ p * (p - 1)! := by
    rw [Nat.mul_factorial_pred hp.ne_zero]
    exact Nat.factorial_mul_factorial_dvd_factorial (by omega)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Binomial expansion of `(k + 1) ^ p - k ^ p - 1` for prime `p`, factoring out `(p : ℤ)` via
the integer quotients `(p - 1)! / (i ! * (p - i)!)`. -/
theorem succ_pow_sub_pow_sub_one_eq_prime_mul (p : ℕ) (hp : p.Prime) (k : ℤ) :
    (k + 1) ^ p - k ^ p - 1 =
      (p : ℤ) * ∑ i ∈ Finset.Icc 1 (p - 1), (((p - 1)! / (i ! * (p - i)!)) : ℤ) * k ^ i := by
  have hbinom := add_pow k (1 : ℤ) p
  simp only [one_pow, mul_one] at hbinom
  have hsplit : ∑ i ∈ Finset.range (p + 1), k ^ i * (p.choose i : ℤ) =
      1 + (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * k ^ i) + k ^ p := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp.pos]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have hIco : Finset.Ico 1 p = Finset.Icc 1 (p - 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, hp1]
    rw [hIco]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_self, mul_one]
    have hcomm : ∑ x ∈ Finset.Icc 1 (p - 1), k ^ x * (p.choose x : ℤ) =
        ∑ x ∈ Finset.Icc 1 (p - 1), (p.choose x : ℤ) * k ^ x := by
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
  rw [hbinom, hsplit]
  have hsub : 1 + (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * k ^ i) + k ^ p - k ^ p - 1 =
      ∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * k ^ i := by ring
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hdvd := factorial_mul_factorial_dvd_factorial_pred hp hi.1 hi.2
  have hchoose : p.choose i = p * ((p - 1)! / (i ! * (p - i)!)) := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega), ← Nat.mul_factorial_pred hp.ne_zero,
      Nat.mul_div_assoc p hdvd]
  rw [hchoose, Nat.cast_mul, Int.natCast_ediv, Int.natCast_mul, mul_assoc]

/-- Fermat's Little Theorem for positive integers, proved from the base power-sum identity and the
prime binomial expansion of `(k + 1) ^ p - k ^ p - 1`. -/
theorem fermat_little_theorem (x : ℤ) (hx : 0 < x) (p : ℕ) (hp : p.Prime) :
    x ^ p ≡ x [ZMOD (p : ℤ)] := by
  have hbase := pow_eq_add_sum_succ_sub x hx p hp.pos
  have hdiff : x ^ p - x =
      (p : ℤ) * ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
        ∑ i ∈ Finset.Icc 1 (p - 1), (((p - 1)! / (i ! * (p - i)!)) : ℤ) * k ^ i := by
    rw [hbase, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← succ_pow_sub_pow_sub_one_eq_prime_mul p hp k]
    ring
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  exact ⟨∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
      ∑ i ∈ Finset.Icc 1 (p - 1), (((p - 1)! / (i ! * (p - i)!)) : ℤ) * k ^ i, hdiff⟩

/-- Natural-number version of Fermat's Little Theorem for positive `x` and prime `p`. -/
theorem fermat_little_theorem_nat (x p : ℕ) (hx : 0 < x) (hp : p.Prime) :
    x ^ p ≡ x [MOD p] :=
  Int.natCast_modEq_iff.mp (fermat_little_theorem (x : ℤ) (Int.natCast_pos.mpr hx) p hp)

/-! ### 5. Shifted Difference-of-Powers Identity -/

/-- Shifted difference-of-powers identity over `ℤ`: for every positive integer `x` and positive
natural exponent `n`, `x ^ n = ∑ k ∈ Finset.Icc (1 : ℤ) x, (k ^ n - (k - 1) ^ n)`. -/
theorem pow_eq_sum_sub_pred (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    x ^ n = ∑ k ∈ Finset.Icc (1 : ℤ) x, (k ^ n - (k - 1) ^ n) := by
  have hbase := pow_eq_add_sum_succ_sub x hx n hn
  have hcongr : ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ((k + 1) ^ n - (k ^ n + 1)) =
      ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ((k + 1) ^ n - (k + 1 - 1) ^ n - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k + 1 - 1 = k := by omega
    rw [hk]
    ring
  have hshift := sum_int_Icc_shift_one x (fun k : ℤ ↦ k ^ n - (k - 1) ^ n - 1)
  have hinsert : ∑ k ∈ Finset.Icc (1 : ℤ) x, (k ^ n - (k - 1) ^ n - 1) =
      ∑ k ∈ Finset.Icc (2 : ℤ) x, (k ^ n - (k - 1) ^ n - 1) := by
    have hmem : (1 : ℤ) ∉ Finset.Icc (2 : ℤ) x := by simp
    have h12 : (1 : ℤ) + 1 = 2 := by norm_num
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : (1 : ℤ) ≤ x), h12,
      Finset.sum_insert hmem]
    simp [zero_pow hn.ne']
  have hconst : ∑ _k ∈ Finset.Icc (1 : ℤ) x, (1 : ℤ) = x := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      Int.card_Icc_of_le (1 : ℤ) x (by omega : (1 : ℤ) ≤ x + 1)]
    omega
  rw [hbase, hcongr, hshift, ← hinsert, Finset.sum_sub_distrib, hconst]
  ring

/-- Rational-valued version of the shifted difference-of-powers identity for a positive integer `x`
and a positive natural exponent `n`. -/
theorem pow_eq_sum_sub_pred_rat (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    (x : ℚ) ^ n = ∑ k ∈ Finset.Icc (1 : ℤ) x, ((k : ℚ) ^ n - ((k - 1 : ℤ) : ℚ) ^ n) := by
  have h := congrArg (Int.cast (R := ℚ)) (pow_eq_sum_sub_pred x hx n hn)
  push_cast at h ⊢
  exact h

end Papers.arxiv_2407_17121

end
