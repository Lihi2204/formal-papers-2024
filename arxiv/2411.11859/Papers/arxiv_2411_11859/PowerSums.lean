module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "On sums of powers of
   natural numbers", arXiv:2411.11859 (v1), https://arxiv.org/abs/2411.11859v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11859.PolynomialInterpolation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Rising-Factorial Formulas for Power Sums of Natural Numbers

Formalization of Theorems 2.4 and 2.5, Proposition 2.6, and Equations (1.1)–(1.3) and
(2.7)–(2.10) from Eteri Samsonadze, *"On sums of powers of natural numbers"*
(`arXiv:2411.11859v1`).

## Main declarations

- `Papers.arxiv_2411_11859.risingDiffCoeff_X_pow_div`: Bridge relating the rising-factorial
  coefficients of $f(X) = X^n$ to `powerSumCoeff K n i`.
- `Papers.arxiv_2411_11859.theorem_2_4` and `Papers.arxiv_2411_11859.theorem_2_4_binomial`:
  Explicit rising-factorial formula for $S_n(m) = \sum_{x=1}^m x^n$ without Bernoulli numbers
  (Theorem 2.4, Equations (1.1)–(1.2), (2.7)–(2.8), and the binomial form from `\cite{S}`).
- `Papers.arxiv_2411_11859.X_mul_X_add_one_dvd_powerSumPoly`: Polynomial divisibility of
  `powerSumPoly K n` by $X(X + 1)$ for $n \ge 1$.
- `Papers.arxiv_2411_11859.powerSumCoeff_self`: Closed form $a_n = \frac{(-1)^n}{n+1}$ derived
  from the leading coefficient of $S_n(m)$ (Equations (1.3) and (2.10)).
- `Papers.arxiv_2411_11859.theorem_2_5` and `Papers.arxiv_2411_11859.theorem_2_5_split`:
  Factored formula for $S_n(m)$ when $n \ge 3$ isolating $a_1 = -1/2$ and $a_n = (-1)^n/(n+1)$
  (Theorem 2.5).
- `Papers.arxiv_2411_11859.proposition_2_6` and
  `Papers.arxiv_2411_11859.proposition_2_6_int`: Combinatorial identity
  $\sum_{k=1}^n (-1)^k \binom{n}{k} k^n = (-1)^n n!$ (Proposition 2.6).

## Source correspondence

- `theorem_2_4` and `theorem_2_4_binomial`: Equations (1.1)–(1.2), `main.tex:77-86`, and
  Theorem 2.4, Equations (2.7)–(2.8), `main.tex:177-186`.
- `X_mul_X_add_one_dvd_powerSumPoly`: Divisibility remark at `main.tex:190`.
- `powerSumCoeff_self`: Equations (1.3) and (2.10), `main.tex:93-96` and `main.tex:196-199`.
- `theorem_2_5` and `theorem_2_5_split`: Theorem 2.5, `main.tex:204-208` (and `main.tex:53, 98`).
- `proposition_2_6` and `proposition_2_6_int`: Proposition 2.6, `main.tex:214-217`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11859

open Polynomial Finset Nat

section Theorem2_4

variable {K : Type*} [Field K]

/-- For $n \ge 1$ and $i \ge 0$, the scaled forward-difference coefficient
$d_i / (i + 1)$ of $f(X) = X^n$ equals $(-1)^n a_i$. -/
theorem risingDiffCoeff_X_pow_div {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    risingDiffCoeff (X ^ n : K[X]) i / ((i : K) + 1) = (-1 : K) ^ n * powerSumCoeff K n i := by
  rw [risingDiffCoeff_def, powerSumCoeff_def, div_eq_inv_mul, mul_sum, mul_sum, mul_sum]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos i)]
  have hn0 : n ≠ 0 := by omega
  have h0 :
      ((i : K) + 1)⁻¹ * ((-1 : K) ^ 0 * (X ^ n : K[X]).eval (-((0 : ℕ) : K)) /
        ((0 ! : K) * ((i - 0)! : K))) = 0 := by
    simp [zero_pow hn0]
  rw [h0, zero_add]
  have hIco : Ico (0 + 1) (i + 1) = Icc 1 i := by
    ext k
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hIco]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_pow, eval_X, neg_pow]
  ring

/-- **Theorem 2.4** (Equations (1.1)–(1.2) and (2.7)–(2.8)): For any positive natural number
$n \ge 1$ and any $m \in \mathbb{N}$,
$\sum_{x=1}^m x^n = (-1)^n \sum_{i=1}^n a_i \, m(m+1)\cdots(m+i)$. -/
theorem theorem_2_4 [CharZero K] {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    powerSum K n m =
      (-1 : K) ^ n *
        ∑ i ∈ Icc 1 n, powerSumCoeff K n i * (ascPochhammer K (i + 1)).eval (m : K) := by
  have hdeg : (X ^ n : K[X]).natDegree ≤ n := natDegree_X_pow_le n
  have hn0 : n ≠ 0 := by omega
  have hsum : powerSum K n m = polyPrefixSum (X ^ n : K[X]) m := by
    rw [powerSum_def, polyPrefixSum_def]
    simp
  rw [hsum, theorem_2_2 hdeg m]
  simp only [eval_pow, eval_X, zero_pow hn0, mul_zero, zero_add]
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [risingDiffCoeff_X_pow_div hn]
  ring

/-- Binomial-coefficient form of Theorem 2.4 (`main.tex:85`):
$\sum_{x=1}^m x^n = \sum_{i=1}^n \sum_{k=1}^i
\frac{(-1)^{k+n} k^n m(m+1)\cdots(m+i) \binom{i}{k}}{(i+1)!}$. -/
theorem theorem_2_4_binomial [CharZero K] {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    powerSum K n m =
      ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 i,
        (-1 : K) ^ (k + n) * (k : K) ^ n * (ascPochhammer K (i + 1)).eval (m : K) *
          (i.choose k : K) / (((i + 1)! : K)) := by
  rw [theorem_2_4 hn m, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [powerSumCoeff_eq_choose]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

/-- Evaluation of `powerSumPoly K n` at `m` equals `powerSum K n m` for any $n \ge 1$. -/
theorem powerSum_eq_eval_powerSumPoly [CharZero K] {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    powerSum K n m = (powerSumPoly K n).eval (m : K) := by
  rw [theorem_2_4 hn m, eval_powerSumPoly]

private lemma ascPochhammer_two : ascPochhammer K 2 = X * (X + 1) := by
  rw [ascPochhammer_succ_right, ascPochhammer_one]
  simp

private lemma X_mul_X_add_one_dvd_ascPochhammer {r : ℕ} (hr : 2 ≤ r) :
    X * (X + 1) ∣ ascPochhammer K r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [← ascPochhammer_mul K 2 d, ascPochhammer_two]
  exact dvd_mul_right _ _

/-- Polynomial divisibility (`main.tex:190`): For any $n \ge 1$, the polynomial
`powerSumPoly K n` is divisible by $X(X + 1)$ in $K[X]$. -/
theorem X_mul_X_add_one_dvd_powerSumPoly {n : ℕ} (_hn : 1 ≤ n) :
    X * (X + 1) ∣ powerSumPoly K n := by
  rw [powerSumPoly_def]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun i hi ↦ ?_) _
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  exact dvd_mul_of_dvd_right (X_mul_X_add_one_dvd_ascPochhammer (by omega)) _

end Theorem2_4

section LeadingCoeffAndTheorem2_5

variable {K : Type*} [Field K]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [sum_insert ha]

private lemma natDegree_powerSumPoly_le (n : ℕ) : (powerSumPoly K n).natDegree ≤ n + 1 := by
  rw [powerSumPoly_def]
  refine (natDegree_mul_le).trans ?_
  have h1 : ((-1 : K[X]) ^ n).natDegree = 0 := by
    rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
  rw [h1, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hin : i ≤ n := (mem_Icc.mp hi).2
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [ascPochhammer_natDegree]
  omega

private lemma coeff_powerSumPoly_succ {n : ℕ} (hn : 1 ≤ n) :
    (powerSumPoly K n).coeff (n + 1) = (-1 : K) ^ n * powerSumCoeff K n n := by
  rw [powerSumPoly_def]
  have h1 : ((-1 : K[X]) ^ n) = C ((-1 : K) ^ n) := by
    rw [← C_1, ← C_neg, ← C_pow]
  rw [h1, coeff_C_mul, coeff_finset_sum]
  have hnn : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn, le_rfl⟩
  rw [← insert_erase hnn, sum_insert (notMem_erase n _)]
  have hzero :
      ∑ i ∈ (Icc 1 n).erase n,
        (C (powerSumCoeff K n i) * ascPochhammer K (i + 1)).coeff (n + 1) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rcases mem_erase.mp hi with ⟨hine, hiIcc⟩
    have hin : i ≤ n := (mem_Icc.mp hiIcc).2
    have hdeg : (C (powerSumCoeff K n i) * ascPochhammer K (i + 1)).natDegree < n + 1 := by
      refine (natDegree_C_mul_le _ _).trans_lt ?_
      rw [ascPochhammer_natDegree]
      omega
    exact coeff_eq_zero_of_natDegree_lt hdeg
  rw [hzero, add_zero, coeff_C_mul]
  have hmonic : (ascPochhammer K (n + 1)).coeff (n + 1) = 1 := by
    have hm : (ascPochhammer K (n + 1)).Monic := monic_ascPochhammer K (n + 1)
    have hcd := hm.coeff_natDegree
    rwa [ascPochhammer_natDegree] at hcd
  rw [hmonic, mul_one]

private lemma powerSumPoly_comp_X_add_one_sub [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (powerSumPoly K n).comp (X + 1) - powerSumPoly K n = (X + 1 : K[X]) ^ n := by
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun m : Fin (n + 2) ↦ ((m : ℕ) : K)) ?_ ?_ ?_
  · intro m₁ m₂ h
    exact Fin.ext (Nat.cast_injective h)
  · intro m
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_pow]
    have hm1 : ((m : ℕ) : K) + 1 = (((m : ℕ) + 1 : ℕ) : K) := by push_cast; rfl
    rw [hm1, ← powerSum_eq_eval_powerSumPoly hn (m : ℕ),
      ← powerSum_eq_eval_powerSumPoly hn ((m : ℕ) + 1), powerSum_succ]
    ring
  · rw [Fintype.card_fin]
    have hdegL : ((powerSumPoly K n).comp (X + 1) - powerSumPoly K n).natDegree ≤ n + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_powerSumPoly_le n))
      rw [natDegree_comp]
      simpa using natDegree_powerSumPoly_le n
    have hdegR : ((X + 1 : K[X]) ^ n).natDegree ≤ n + 1 := by
      rw [natDegree_pow]
      simp [Nat.le_succ n]
    exact Nat.lt_succ_of_le (max_le hdegL hdegR)

private lemma coeff_comp_X_add_one_sub_top (P : K[X]) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : P.natDegree ≤ n + 1) :
    (P.comp (X + 1) - P).coeff n = ((n : K) + 1) * P.coeff (n + 1) := by
  have hP : P = ∑ j ∈ range (n + 2), C (P.coeff j) * X ^ j := by
    conv_lhs => rw [P.as_sum_range' (n + 2) (Nat.lt_succ_of_le hdeg)]
    simp only [C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hP]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp,
    coeff_finset_sum, coeff_sub]
  rw [← sum_sub_distrib]
  have hsplit :
      ∑ j ∈ range (n + 2),
        ((C (P.coeff j) * (X + 1 : K[X]) ^ j).coeff n - (C (P.coeff j) * X ^ j).coeff n) =
      ((C (P.coeff (n + 1)) * (X + 1 : K[X]) ^ (n + 1)).coeff n -
          (C (P.coeff (n + 1)) * X ^ (n + 1)).coeff n) +
        ∑ j ∈ range (n + 1),
          ((C (P.coeff j) * (X + 1 : K[X]) ^ j).coeff n - (C (P.coeff j) * X ^ j).coeff n) := by
    rw [sum_range_succ, add_comm]
  rw [hsplit]
  have hlow :
      ∑ j ∈ range (n + 1),
        ((C (P.coeff j) * (X + 1 : K[X]) ^ j).coeff n - (C (P.coeff j) * X ^ j).coeff n) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rcases lt_or_eq_of_le hjn with hlt | rfl
    · have h1 : (C (P.coeff j) * (X + 1 : K[X]) ^ j).natDegree < n := by
        refine (natDegree_C_mul_le _ _).trans_lt ?_
        rw [natDegree_pow]
        simp [hlt]
      rw [coeff_eq_zero_of_natDegree_lt h1, coeff_C_mul_X_pow]
      split_ifs with h
      · omega
      · simp
    · rw [coeff_C_mul, coeff_X_add_one_pow, Nat.choose_self, Nat.cast_one, mul_one,
        coeff_C_mul_X_pow]
      split_ifs with h
      · ring
      · contradiction
  rw [hlow, add_zero, coeff_C_mul, coeff_X_add_one_pow, Nat.choose_succ_self_right,
    coeff_C_mul_X_pow]
  split_ifs with h
  · omega
  · push_cast
    ring

/-- **Equations (1.3) and (2.10)**: Comparing the leading coefficient $\frac{1}{n+1} m^{n+1}$
of $S_n(m)$ with $(-1)^n a_n m^{n+1}$ yields $a_n = \frac{(-1)^n}{n+1}$ for every $n \ge 1$. -/
theorem powerSumCoeff_self [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    powerSumCoeff K n n = (-1 : K) ^ n / ((n : K) + 1) := by
  have hcomp := congrArg (fun P : K[X] ↦ P.coeff n) (powerSumPoly_comp_X_add_one_sub (K := K) hn)
  rw [coeff_comp_X_add_one_sub_top (powerSumPoly K n) hn (natDegree_powerSumPoly_le n),
    coeff_powerSumPoly_succ hn, coeff_X_add_one_pow, Nat.choose_self, Nat.cast_one] at hcomp
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hmul : (-1 : K) ^ n * powerSumCoeff K n n = ((n : K) + 1)⁻¹ := by
    rw [mul_comm] at hcomp
    exact eq_inv_of_mul_eq_one_left hcomp
  calc
    powerSumCoeff K n n = ((-1 : K) ^ n * (-1 : K) ^ n) * powerSumCoeff K n n := by
      rw [hsign, one_mul]
    _ = (-1 : K) ^ n * ((-1 : K) ^ n * powerSumCoeff K n n) := by ring
    _ = (-1 : K) ^ n / ((n : K) + 1) := by rw [hmul, div_eq_mul_inv]

/-- Product identity for ascending Pochhammer polynomials at $m$:
$m(m+1)\cdots(m+i) = m(m+1) \prod_{r=2}^i (m + r)$ for $i \ge 1$. -/
theorem ascPochhammer_succ_eval_eq_mul_prod {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    (ascPochhammer K (i + 1)).eval (m : K) =
      (m : K) * ((m : K) + 1) * ∏ r ∈ Icc 2 i, ((m : K) + (r : K)) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [ascPochhammer_two]
    simp
  | succ i hi ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih,
      prod_Icc_succ_top (by omega)]
    push_cast
    ring

/-- **Theorem 2.5** (`main.tex:53, 98, 204-208`): For any $n \ge 3$ and any $m \in \mathbb{N}$,
$\sum_{x=1}^m x^n = (-1)^n m(m+1)\left(-\frac{1}{2} +
\sum_{i=2}^n a_i (m+2)(m+3)\cdots(m+i)\right)$. -/
theorem theorem_2_5 [CharZero K] {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    powerSum K n m =
      (-1 : K) ^ n * (m : K) * ((m : K) + 1) *
        (-(2 : K)⁻¹ + ∑ i ∈ Icc 2 n, powerSumCoeff K n i * ∏ r ∈ Icc 2 i, ((m : K) + (r : K))) := by
  have hn1 : 1 ≤ n := by omega
  rw [theorem_2_4 hn1 m]
  have hIcc : Icc 1 n = insert 1 (Icc 2 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, sum_insert (by simp), powerSumCoeff_one, ascPochhammer_succ_eval_eq_mul_prod le_rfl m]
  have htail :
      ∑ i ∈ Icc 2 n, powerSumCoeff K n i * (ascPochhammer K (i + 1)).eval (m : K) =
        (m : K) * ((m : K) + 1) *
          ∑ i ∈ Icc 2 n, powerSumCoeff K n i * ∏ r ∈ Icc 2 i, ((m : K) + (r : K)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (mem_Icc.mp hi).1
    rw [ascPochhammer_succ_eval_eq_mul_prod (by omega) m]
    ring
  rw [htail]
  simp only [Icc_eq_empty_of_lt (by omega : 1 < 2), prod_empty, mul_one]
  ring

/-- **Theorem 2.5** (explicit $a_n$ split, `main.tex:207`): Separating the $i = n$ term
$a_n = \frac{(-1)^n}{n+1}$ in Theorem 2.5 for $n \ge 3$. -/
theorem theorem_2_5_split [CharZero K] {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    powerSum K n m =
      (-1 : K) ^ n * (m : K) * ((m : K) + 1) *
        (-(2 : K)⁻¹ +
          (∑ i ∈ Icc 2 (n - 1), powerSumCoeff K n i * ∏ r ∈ Icc 2 i, ((m : K) + (r : K))) +
          ((-1 : K) ^ n / ((n : K) + 1)) * ∏ r ∈ Icc 2 n, ((m : K) + (r : K))) := by
  rw [theorem_2_5 hn m]
  have hsplit : Icc 2 n = insert n (Icc 2 (n - 1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have hnotmem : n ∉ Icc 2 (n - 1) := by
    simp only [mem_Icc]
    omega
  have hsum :
      ∑ i ∈ Icc 2 n, powerSumCoeff K n i * ∏ r ∈ Icc 2 i, ((m : K) + (r : K)) =
        (∑ i ∈ Icc 2 (n - 1), powerSumCoeff K n i * ∏ r ∈ Icc 2 i, ((m : K) + (r : K))) +
          ((-1 : K) ^ n / ((n : K) + 1)) * ∏ r ∈ Icc 2 n, ((m : K) + (r : K)) := by
    conv_lhs => rw [hsplit]
    rw [sum_insert hnotmem, powerSumCoeff_self (by omega), add_comm]
  rw [hsum]
  ring

end LeadingCoeffAndTheorem2_5

section Proposition2_6AndChecks

/-- **Proposition 2.6** (in any characteristic-zero field $K$): For any positive natural number
$n \ge 1$, $\sum_{k=1}^n (-1)^k \binom{n}{k} k^n = (-1)^n n!$. -/
theorem proposition_2_6 (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (-1 : K) ^ k * (n.choose k : K) * (k : K) ^ n = (-1 : K) ^ n * (n ! : K) := by
  have h1 := powerSumCoeff_eq_choose K n n
  have h2 := powerSumCoeff_self (K := K) hn
  rw [h2] at h1
  have hfac : ((n + 1)! : K) = ((n : K) + 1) * (n ! : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1_ne : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn_ne : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_ne : ((n + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  rw [hfac] at h1 hfac_ne
  field_simp [hn1_ne, hn_ne, hfac_ne] at h1
  exact h1.symm

/-- **Proposition 2.6** (over $\mathbb{Z}$): For any $n \ge 1$,
$\sum_{k=1}^n (-1)^k \binom{n}{k} k^n = (-1)^n n!$. -/
theorem proposition_2_6_int {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (-1 : ℤ) ^ k * (n.choose k : ℤ) * (k : ℤ) ^ n = (-1 : ℤ) ^ n * (n ! : ℤ) := by
  have hq := proposition_2_6 ℚ hn
  exact_mod_cast hq

/-- Sanity check for $n = 1$: $\sum_{x=1}^m x = \frac{m(m+1)}{2}$. -/
theorem powerSum_one_eq (m : ℕ) :
    powerSum ℚ 1 m = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
  rw [theorem_2_4 le_rfl m, Icc_self, sum_singleton, powerSumCoeff_one, ascPochhammer_two]
  simp only [eval_mul, eval_X, eval_add, eval_one]
  ring

/-- Sanity check for $n = 2$: $\sum_{x=1}^m x^2 = \frac{m(m+1)(2m+1)}{6}$. -/
theorem powerSum_two_eq (m : ℕ) :
    powerSum ℚ 2 m = (m : ℚ) * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) / 6 := by
  rw [theorem_2_4 (by omega : 1 ≤ 2) m]
  have hIcc : Icc 1 2 = {1, 2} := rfl
  have ha2 : powerSumCoeff ℚ 2 2 = 1 / 3 := by
    rw [powerSumCoeff_def]
    have hIcc2 : Icc 1 2 = {1, 2} := rfl
    rw [hIcc2, sum_pair (by norm_num)]
    norm_num
  rw [hIcc, sum_pair (by norm_num), powerSumCoeff_one, ha2, ascPochhammer_two,
    ascPochhammer_succ_right, ascPochhammer_two]
  simp only [eval_mul, eval_X, eval_add, eval_one, eval_natCast]
  push_cast
  ring

/-- Sanity check for $n = 3$ via Theorem 2.5: $\sum_{x=1}^m x^3 = \frac{m^2(m+1)^2}{4}$. -/
theorem powerSum_three_eq (m : ℕ) :
    powerSum ℚ 3 m = (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2 / 4 := by
  rw [theorem_2_5_split le_rfl m]
  have hIcc : Icc 2 2 = {2} := rfl
  have ha2 : powerSumCoeff ℚ 3 2 = 1 := by
    rw [powerSumCoeff_def]
    have hIcc2 : Icc 1 2 = {1, 2} := rfl
    rw [hIcc2, sum_pair (by norm_num)]
    norm_num
  have hprod3 : ∏ r ∈ Icc (2 : ℕ) 3, ((m : ℚ) + (r : ℚ)) = ((m : ℚ) + 2) * ((m : ℚ) + 3) := by
    rw [prod_Icc_succ_top (by omega), Icc_self, prod_singleton]
    push_cast
    ring
  rw [hIcc, sum_singleton, ha2, Icc_self, prod_singleton, hprod3]
  push_cast
  ring

end Proposition2_6AndChecks

end Papers.arxiv_2411_11859
