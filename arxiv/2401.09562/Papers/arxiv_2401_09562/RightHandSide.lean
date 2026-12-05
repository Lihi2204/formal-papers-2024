module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maxim L. Yattselev,
"On an identity by Ercolani, Lega, and Tippings", arXiv:2401.09562 (v1),
https://arxiv.org/abs/2401.09562. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Right-Hand-Side Falling-Factorial Expansion

This module formalizes the falling-factorial polynomial expansion of the binomial-product sum on
the right-hand side of the identity of Ercolani, Lega, and Tippings proved by Yattselev:
$$\sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l) = 2^N R_j(N),$$
where $R_j(x) = \sum_{i=0}^j R(i, j)\, x^{\underline{i}}$ has coefficients uniquely determined by
$R(0, j) = 2^j (2j - 1)!!$, $R(j, j) = 1$, and
$R(i, j + 1) = 2(2j + i + 1) R(i, j) + R(i - 1, j)$ for $1 \le i \le j$.

## Main declarations

* `Nat.oddProdCoeff`, `Nat.oddProdCoeff_def`, `Nat.oddProdCoeff_zero_zero`,
  `Nat.oddProdCoeff_succ_zero`, `Nat.oddProdCoeff_zero_succ`, `Nat.oddProdCoeff_succ_succ`,
  `Nat.oddProdCoeff_zero_left`, `Nat.oddProdCoeff_eq_zero_of_lt`, `Nat.oddProdCoeff_self`,
  `Nat.oddProdCoeff_succ_right`, `Nat.eq_oddProdCoeff_of_recurrence`: coefficients $C_{k, j}$ of
  $\prod_{i=0}^{j-1} (2i + 1 + x)$, their marginals, triangular recurrence, and uniqueness.
* `Polynomial.prod_two_mul_add_one_add_X`, `prod_two_mul_add_one_add_eq_sum_oddProdCoeff`:
  monomial expansion of $\prod_{i=0}^{j-1} (2i + 1 + X)$ and its point evaluation.
* `Nat.yattselevR`, `Nat.yattselevR_def`, `Nat.yattselevR_zero_left`, `Nat.yattselevR_succ_zero`,
  `Nat.yattselevR_succ_succ`, `Nat.yattselevR_eq_zero_of_lt`, `Nat.yattselevR_self`,
  `Nat.yattselevR_succ_right`, `Nat.eq_yattselevR_of_recurrence`,
  `Nat.eq_yattselevR_of_recurrence_nat`, `Nat.yattselevR_eq_sum_oddProdCoeff_stirlingSecond`:
  falling-factorial coefficients $R(i, j)$, uniqueness from boundary values and recurrence, and
  explicit expansion in terms of `Nat.oddProdCoeff` and `Nat.stirlingSecond`.
* `Polynomial.yattselevRPoly`, `Polynomial.yattselevRPoly_def`,
  `Polynomial.eval_yattselevRPoly`, `Polynomial.yattselevRPoly_map`: the polynomial
  $R_j(X) = \sum_{i=0}^j R(i, j)\, X^{\underline{i}}$ over any ring.
* `sum_choose_mul_descPochhammer_eval_mul_two_pow`, `sum_choose_mul_descPochhammer_eval`:
  binomial moment identities for falling factorials over commutative rings and characteristic-zero
  fields.
* `sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly`, `Nat.sum_choose_prod_two_mul_odd_eq`,
  `Real.sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly`: evaluation of the right-hand-side
  sum as $2^N R_j(N)$ over commutative rings, natural numbers, and real numbers.

## Source correspondence

* `identity.tex` (`arXiv:2401.09562v1`), lines 83--149:
  * Lines 97--103 (Lemma 2): `Nat.yattselevR`, `Polynomial.yattselevRPoly`,
    `Nat.eq_yattselevR_of_recurrence`, `Nat.eq_yattselevR_of_recurrence_nat`,
    `sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly`,
    `Nat.sum_choose_prod_two_mul_odd_eq`,
    `Real.sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly`.
  * Lines 105--118 (odd-product coefficients $C_{k, j}$): `Nat.oddProdCoeff`,
    `Nat.oddProdCoeff_zero_left`, `Nat.oddProdCoeff_self`, `Nat.oddProdCoeff_succ_right`,
    `Nat.eq_oddProdCoeff_of_recurrence`, `Polynomial.prod_two_mul_add_one_add_X`,
    `prod_two_mul_add_one_add_eq_sum_oddProdCoeff`.
  * Lines 126--129 (binomial falling-factorial sum):
    `sum_choose_mul_descPochhammer_eval_mul_two_pow`, `sum_choose_mul_descPochhammer_eval`.
  * Lines 136--148 (Stirling second-kind representation and recurrence proof):
    `Nat.yattselevR_eq_sum_oddProdCoeff_stirlingSecond`.
-/

@[expose] public section

open Polynomial
open scoped Nat

namespace Papers.arxiv_2401_09562

/-! ### Odd-product polynomial coefficients $C_{k, j}$ -/

namespace Nat

/-- Coefficients $C_{k, j}$ of the odd linear product
$\prod_{i=0}^{j-1} (2i + 1 + x) = \sum_{k=0}^j C_{k, j} x^k$, defined recursively on
$\mathbb{N}$. -/
def oddProdCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, j + 1 => (2 * j + 1) * oddProdCoeff 0 j
  | k + 1, j + 1 => (2 * j + 1) * oddProdCoeff (k + 1) j + oddProdCoeff k j

/-- Pattern-matching characterization of `Nat.oddProdCoeff`. -/
theorem oddProdCoeff_def (k j : ℕ) :
    oddProdCoeff k j =
      match k, j with
      | 0, 0 => 1
      | _ + 1, 0 => 0
      | 0, j + 1 => (2 * j + 1) * oddProdCoeff 0 j
      | k + 1, j + 1 => (2 * j + 1) * oddProdCoeff (k + 1) j + oddProdCoeff k j := by
  cases k <;> cases j <;> rfl

/-- Base value $C_{0, 0} = 1$. -/
@[simp, grind =]
theorem oddProdCoeff_zero_zero : oddProdCoeff 0 0 = 1 :=
  rfl

/-- Boundary vanishing $C_{k + 1, 0} = 0$. -/
@[simp, grind =]
theorem oddProdCoeff_succ_zero (k : ℕ) : oddProdCoeff (k + 1) 0 = 0 :=
  rfl

/-- Constant-term recurrence $C_{0, j + 1} = (2j + 1) C_{0, j}$. -/
@[simp, grind =]
theorem oddProdCoeff_zero_succ (j : ℕ) :
    oddProdCoeff 0 (j + 1) = (2 * j + 1) * oddProdCoeff 0 j :=
  rfl

/-- Triangular recurrence $C_{k + 1, j + 1} = (2j + 1) C_{k + 1, j} + C_{k, j}$. -/
@[simp, grind =]
theorem oddProdCoeff_succ_succ (k j : ℕ) :
    oddProdCoeff (k + 1) (j + 1) = (2 * j + 1) * oddProdCoeff (k + 1) j + oddProdCoeff k j :=
  rfl

/-- Constant-term closed form $C_{0, j} = (2j - 1)!!$ for all $j \in \mathbb{N}$. -/
theorem oddProdCoeff_zero_left (j : ℕ) : oddProdCoeff 0 j = (2 * j - 1)‼ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [oddProdCoeff_zero_succ, ih, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      Nat.doubleFactorial_add_one (2 * j)]

/-- The odd-product coefficients $C_{k, j}$ vanish above the main diagonal ($j < k$). -/
theorem oddProdCoeff_eq_zero_of_lt {k j : ℕ} (h : j < k) : oddProdCoeff k j = 0 := by
  induction j generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [oddProdCoeff_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      simp

/-- Main-diagonal evaluation $C_{j, j} = 1$ for all $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem oddProdCoeff_self (j : ℕ) : oddProdCoeff j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [oddProdCoeff_succ_succ, oddProdCoeff_eq_zero_of_lt j.lt_succ_self, mul_zero, zero_add, ih]

/-- Positive-row recurrence $C_{k, j + 1} = (2j + 1) C_{k, j} + C_{k - 1, j}$ for $1 \le k$. -/
theorem oddProdCoeff_succ_right {k j : ℕ} (hk : 1 ≤ k) :
    oddProdCoeff k (j + 1) = (2 * j + 1) * oddProdCoeff k j + oddProdCoeff (k - 1) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Uniqueness of the odd-product coefficients $C_{k, j}$ over any semiring $S$ for $1 \le j$ and
$k \le j$ from the boundary values $F(0, j) = (2j - 1)!!$, $F(j, j) = 1$, and the recurrence
$F(k, j + 1) = (2j + 1) F(k, j) + F(k - 1, j)$ for $1 \le k \le j$. -/
theorem eq_oddProdCoeff_of_recurrence {S : Type*} [Semiring S] {F : ℕ → ℕ → S}
    (h0 : ∀ j, 1 ≤ j → F 0 j = ((2 * j - 1)‼ : S))
    (hdiag : ∀ j, 1 ≤ j → F j j = 1)
    (hrec : ∀ j, 1 ≤ j → ∀ k, 1 ≤ k → k ≤ j →
      F k (j + 1) = (2 * (j : S) + 1) * F k j + F (k - 1) j)
    {k j : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j) :
    F k j = (oddProdCoeff k j : S) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction m generalizing k with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkj with rfl | rfl
    · rw [h0 1 le_rfl, oddProdCoeff_zero_left]
    · rw [hdiag 1 le_rfl, oddProdCoeff_self, Nat.cast_one]
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · rw [h0 (m + 2) (by omega), oddProdCoeff_zero_left]
    · rcases eq_or_lt_of_le hkj with rfl | hklt
      · rw [hdiag (m + 2) (by omega), oddProdCoeff_self, Nat.cast_one]
      · have hk1 : 1 ≤ k := hkpos
        have hkm : k ≤ m + 1 := by omega
        rw [hrec (m + 1) (by omega) k hk1 hkm, ih (by omega) hkm, ih (by omega) (by omega),
          oddProdCoeff_succ_right (j := m + 1) hk1]
        push_cast
        rfl

end Nat

namespace Polynomial

private lemma prod_two_mul_add_one_add_X_nat (j : ℕ) :
    ∏ i ∈ Finset.range j, ((2 * (i : ℕ[X]) + 1) + X) =
      ∑ k ∈ Finset.range (j + 1), C (Nat.oddProdCoeff k j) * (X : ℕ[X]) ^ k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hconst : (2 * (j : ℕ[X]) + 1 : ℕ[X]) = C (2 * j + 1) := by
      rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add, ← C_eq_natCast,
        Nat.cast_id]
    have hmul1 :
        (∑ k ∈ Finset.range (j + 1), C (Nat.oddProdCoeff k j) * (X : ℕ[X]) ^ k) *
            C (2 * j + 1) =
          C ((2 * j + 1) * Nat.oddProdCoeff 0 j) +
            ∑ k ∈ Finset.range j,
              C ((2 * j + 1) * Nat.oddProdCoeff (k + 1) j) * (X : ℕ[X]) ^ (k + 1) := by
      rw [Finset.sum_mul, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, ← C_mul, mul_comm (Nat.oddProdCoeff _ j) (2 * j + 1)]
      rw [add_comm]
      refine congrArg (C ((2 * j + 1) * Nat.oddProdCoeff 0 j) + ·)
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [mul_right_comm, ← C_mul, mul_comm (Nat.oddProdCoeff (k + 1) j) (2 * j + 1)]
    have hmul2 :
        (∑ k ∈ Finset.range (j + 1), C (Nat.oddProdCoeff k j) * (X : ℕ[X]) ^ k) * X =
          (∑ k ∈ Finset.range j, C (Nat.oddProdCoeff k j) * (X : ℕ[X]) ^ (k + 1)) +
            (X : ℕ[X]) ^ (j + 1) := by
      rw [Finset.sum_mul, Finset.sum_range_succ]
      simp [mul_assoc, ← pow_succ]
    rw [Finset.prod_range_succ, ih, hconst, mul_add, hmul1, hmul2]
    rw [Finset.sum_range_succ' _ (j + 1), Finset.sum_range_succ _ j]
    simp only [Nat.oddProdCoeff_zero_succ, pow_zero, mul_one, Nat.oddProdCoeff_self, map_one,
      one_mul, Nat.oddProdCoeff_succ_succ, map_add, add_mul, Finset.sum_add_distrib]
    ring

/-- Monomial expansion $\prod_{i=0}^{j-1} ((2i + 1) + X) = \sum_{k=0}^j C_{k, j} X^k$ in $S[X]$
over any commutative semiring $S$. -/
theorem prod_two_mul_add_one_add_X (S : Type*) [CommSemiring S] (j : ℕ) :
    ∏ i ∈ Finset.range j, ((2 * (i : S[X]) + 1) + X) =
      ∑ k ∈ Finset.range (j + 1), C (Nat.oddProdCoeff k j : S) * X ^ k := by
  have h := congrArg (Polynomial.mapRingHom (Nat.castRingHom S))
    (prod_two_mul_add_one_add_X_nat j)
  simpa [Polynomial.coe_mapRingHom, map_prod, map_sum] using h

end Polynomial

/-- Pointwise evaluation $\prod_{i=0}^{j-1} (2i + 1 + x) = \sum_{k=0}^j C_{k, j} x^k$ in any
commutative semiring $S$. -/
theorem prod_two_mul_add_one_add_eq_sum_oddProdCoeff {S : Type*} [CommSemiring S] (j : ℕ)
    (x : S) :
    ∏ i ∈ Finset.range j, (2 * (i : S) + 1 + x) =
      ∑ k ∈ Finset.range (j + 1), (Nat.oddProdCoeff k j : S) * x ^ k := by
  have h := congrArg (Polynomial.eval x) (Polynomial.prod_two_mul_add_one_add_X S j)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h

/-! ### Falling-factorial expansion coefficients $R(i, j)$ -/

namespace Nat

/-- Falling-factorial expansion coefficients $R(i, j)$ of the polynomial $R_j(x)$, defined
recursively on $\mathbb{N}$. -/
def yattselevR : ℕ → ℕ → ℕ
  | 0, j => 2 ^ j * (2 * j - 1)‼
  | _ + 1, 0 => 0
  | i + 1, j + 1 => 2 * (2 * j + i + 2) * yattselevR (i + 1) j + yattselevR i j

/-- Pattern-matching characterization of `Nat.yattselevR`. -/
theorem yattselevR_def (i j : ℕ) :
    yattselevR i j =
      match i, j with
      | 0, j => 2 ^ j * (2 * j - 1)‼
      | _ + 1, 0 => 0
      | i + 1, j + 1 => 2 * (2 * j + i + 2) * yattselevR (i + 1) j + yattselevR i j := by
  cases i <;> cases j <;> rfl

/-- Constant-term marginal $R(0, j) = 2^j (2j - 1)!!$ for all $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem yattselevR_zero_left (j : ℕ) : yattselevR 0 j = 2 ^ j * (2 * j - 1)‼ := by
  cases j <;> rfl

/-- Boundary vanishing $R(i + 1, 0) = 0$. -/
@[simp, grind =]
theorem yattselevR_succ_zero (i : ℕ) : yattselevR (i + 1) 0 = 0 :=
  rfl

/-- Triangular recurrence $R(i + 1, j + 1) = 2(2j + i + 2) R(i + 1, j) + R(i, j)$. -/
@[simp, grind =]
theorem yattselevR_succ_succ (i j : ℕ) :
    yattselevR (i + 1) (j + 1) = 2 * (2 * j + i + 2) * yattselevR (i + 1) j + yattselevR i j :=
  rfl

/-- The coefficients $R(i, j)$ vanish above the main diagonal ($j < i$). -/
theorem yattselevR_eq_zero_of_lt {i j : ℕ} (h : j < i) : yattselevR i j = 0 := by
  induction j generalizing i with
  | zero =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [yattselevR_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      simp

/-- Main-diagonal evaluation $R(j, j) = 1$ for all $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem yattselevR_self (j : ℕ) : yattselevR j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [yattselevR_succ_succ, yattselevR_eq_zero_of_lt j.lt_succ_self, mul_zero, zero_add, ih]

/-- Positive-row recurrence $R(i, j + 1) = 2(2j + i + 1) R(i, j) + R(i - 1, j)$ for $1 \le i$. -/
theorem yattselevR_succ_right {i j : ℕ} (hi : 1 ≤ i) :
    yattselevR i (j + 1) = 2 * (2 * j + i + 1) * yattselevR i j + yattselevR (i - 1) j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [yattselevR_succ_succ, show 2 * j + (i + 1) + 1 = 2 * j + i + 2 by omega, Nat.add_sub_cancel]

/-- Uniqueness of the coefficient table $R(i, j)$ over any semiring $S$ for $1 \le j$ and $i \le j$
from the boundary values $F(0, j) = 2^j (2j - 1)!!$, $F(j, j) = 1$, and the recurrence
$F(i, j + 1) = 2(2j + i + 1) F(i, j) + F(i - 1, j)$ for $1 \le i \le j$. -/
theorem eq_yattselevR_of_recurrence {S : Type*} [Semiring S] {F : ℕ → ℕ → S}
    (h0 : ∀ j, 1 ≤ j → F 0 j = ((2 ^ j * (2 * j - 1)‼ : ℕ) : S))
    (hdiag : ∀ j, 1 ≤ j → F j j = 1)
    (hrec : ∀ j, 1 ≤ j → ∀ i, 1 ≤ i → i ≤ j →
      F i (j + 1) = 2 * (2 * (j : S) + (i : S) + 1) * F i j + F (i - 1) j)
    {i j : ℕ} (hj : 1 ≤ j) (hij : i ≤ j) :
    F i j = (yattselevR i j : S) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction m generalizing i with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hij with rfl | rfl
    · rw [h0 1 le_rfl, yattselevR_zero_left]
    · rw [hdiag 1 le_rfl, yattselevR_self, Nat.cast_one]
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · rw [h0 (m + 2) (by omega), yattselevR_zero_left]
    · rcases eq_or_lt_of_le hij with rfl | hilt
      · rw [hdiag (m + 2) (by omega), yattselevR_self, Nat.cast_one]
      · have hi1 : 1 ≤ i := hipos
        have him : i ≤ m + 1 := by omega
        rw [hrec (m + 1) (by omega) i hi1 him, ih (by omega) him, ih (by omega) (by omega),
          yattselevR_succ_right (j := m + 1) hi1]
        push_cast
        rfl

/-- Natural-number uniqueness of the coefficient table $R(i, j)$ for $1 \le j$ and $i \le j$ from
$F(0, j) = 2^j (2j - 1)!!$, $F(j, j) = 1$, and
$F(i, j + 1) = 2(2j + i + 1) F(i, j) + F(i - 1, j)$ for $1 \le i \le j$. -/
theorem eq_yattselevR_of_recurrence_nat {F : ℕ → ℕ → ℕ}
    (h0 : ∀ j, 1 ≤ j → F 0 j = 2 ^ j * (2 * j - 1)‼)
    (hdiag : ∀ j, 1 ≤ j → F j j = 1)
    (hrec : ∀ j, 1 ≤ j → ∀ i, 1 ≤ i → i ≤ j →
      F i (j + 1) = 2 * (2 * j + i + 1) * F i j + F (i - 1) j)
    {i j : ℕ} (hj : 1 ≤ j) (hij : i ≤ j) :
    F i j = yattselevR i j :=
  eq_yattselevR_of_recurrence (S := ℕ) h0 hdiag hrec hj hij

private lemma stirling_formula_zero_left (j : ℕ) :
    2 ^ (j - 0) * ∑ k ∈ Finset.Icc 0 j, oddProdCoeff k j * Nat.stirlingSecond k 0 =
      2 ^ j * (2 * j - 1)‼ := by
  have hsum : ∑ k ∈ Finset.Icc 0 j, oddProdCoeff k j * Nat.stirlingSecond k 0 = (2 * j - 1)‼ := by
    rw [Finset.sum_eq_single 0]
    · rw [oddProdCoeff_zero_left, Nat.stirlingSecond_zero, mul_one]
    · intro k _ hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk0)
      simp
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩) hmem
  rw [Nat.sub_zero, hsum]

/-- Closed-form expression $R(i, j) = 2^{j - i} \sum_{k=i}^j C_{k, j} \genfrac{\{}{\}}{0pt}{}{k}{i}$
for $1 \le i \le j$ in terms of `Nat.oddProdCoeff` and Stirling numbers of the second kind. -/
theorem yattselevR_eq_sum_oddProdCoeff_stirlingSecond {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    yattselevR i j =
      2 ^ (j - i) * ∑ k ∈ Finset.Icc i j, oddProdCoeff k j * Nat.stirlingSecond k i := by
  let F : ℕ → ℕ → ℕ := fun a b ↦
    2 ^ (b - a) * ∑ k ∈ Finset.Icc a b, oddProdCoeff k b * Nat.stirlingSecond k a
  suffices hF : F i j = yattselevR i j from hF.symm
  refine eq_yattselevR_of_recurrence_nat ?_ ?_ ?_ (le_trans hi hij) hij
  · intro b _
    exact stirling_formula_zero_left b
  · intro b _
    simp [F, Nat.stirlingSecond_self]
  · intro b _ a ha1 hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha1
    have hpow : 2 ^ (b + 1 - (m + 1)) = 2 * 2 ^ (b - (m + 1)) := by
      rw [show b + 1 - (m + 1) = (b - (m + 1)) + 1 by omega, pow_succ']
    have hsplit :
        ∑ k ∈ Finset.Icc (m + 1) (b + 1), oddProdCoeff k (b + 1) * Nat.stirlingSecond k (m + 1) =
          (2 * b + 1) * ∑ k ∈ Finset.Icc (m + 1) b,
              oddProdCoeff k b * Nat.stirlingSecond k (m + 1) +
            ∑ k ∈ Finset.Icc m b,
              oddProdCoeff k b * Nat.stirlingSecond (k + 1) (m + 1) := by
      have hstep :
          ∑ k ∈ Finset.Icc (m + 1) (b + 1),
              oddProdCoeff k (b + 1) * Nat.stirlingSecond k (m + 1) =
            (∑ k ∈ Finset.Icc (m + 1) (b + 1),
                (2 * b + 1) * oddProdCoeff k b * Nat.stirlingSecond k (m + 1)) +
              ∑ k ∈ Finset.Icc (m + 1) (b + 1),
                oddProdCoeff (k - 1) b * Nat.stirlingSecond k (m + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        rw [oddProdCoeff_succ_right hk1, add_mul]
      have hfirst :
          ∑ k ∈ Finset.Icc (m + 1) (b + 1),
              (2 * b + 1) * oddProdCoeff k b * Nat.stirlingSecond k (m + 1) =
            (2 * b + 1) * ∑ k ∈ Finset.Icc (m + 1) b,
              oddProdCoeff k b * Nat.stirlingSecond k (m + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ b + 1),
          oddProdCoeff_eq_zero_of_lt b.lt_succ_self, mul_zero, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsecond :
          ∑ k ∈ Finset.Icc (m + 1) (b + 1),
              oddProdCoeff (k - 1) b * Nat.stirlingSecond k (m + 1) =
            ∑ k ∈ Finset.Icc m b,
              oddProdCoeff k b * Nat.stirlingSecond (k + 1) (m + 1) := by
        refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          omega
        · intro k _
          omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          congr 2
          omega
      rw [hstep, hfirst, hsecond]
    dsimp only [F]
    rw [hsplit]
    have hbot :
        ∑ k ∈ Finset.Icc m b,
            oddProdCoeff k b * ((m + 1) * Nat.stirlingSecond k (m + 1)) =
          (m + 1) * ∑ k ∈ Finset.Icc (m + 1) b,
            oddProdCoeff k b * Nat.stirlingSecond k (m + 1) := by
      have hsub :
          ∑ k ∈ Finset.Icc m b,
              oddProdCoeff k b * ((m + 1) * Nat.stirlingSecond k (m + 1)) =
            ∑ k ∈ Finset.Icc (m + 1) b,
              oddProdCoeff k b * ((m + 1) * Nat.stirlingSecond k (m + 1)) := by
        symm
        refine Finset.sum_subset ?_ fun k hk hnot ↦ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
        · have hkm : k = m := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hk hnot
            omega
          rw [hkm, Nat.stirlingSecond_eq_zero_of_lt m.lt_succ_self, mul_zero, mul_zero]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hstirl' :
        ∑ k ∈ Finset.Icc m b, oddProdCoeff k b * Nat.stirlingSecond (k + 1) (m + 1) =
          (m + 1) * ∑ k ∈ Finset.Icc (m + 1) b,
              oddProdCoeff k b * Nat.stirlingSecond k (m + 1) +
            ∑ k ∈ Finset.Icc m b, oddProdCoeff k b * Nat.stirlingSecond k m := by
      simp_rw [Nat.stirlingSecond_succ_succ, mul_add, Finset.sum_add_distrib, hbot]
    rw [hstirl', Nat.add_sub_cancel, mul_add, mul_add]
    nth_rw 3 [Nat.succ_sub_succ_eq_sub b m]
    rw [hpow]
    ring

end Nat

/-! ### Polynomial $R_j(x)$, falling-factorial binomial moments, and right-hand-side identity -/

namespace Polynomial

/-- Falling-factorial polynomial $R_j(X) = \sum_{i=0}^j R(i, j)\, X^{\underline{i}}$ over any ring
$R$. -/
noncomputable def yattselevRPoly (R : Type*) [Ring R] (j : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (j + 1), (Nat.yattselevR i j : R) • descPochhammer R i

/-- Unfolding identity for `Polynomial.yattselevRPoly`. -/
theorem yattselevRPoly_def (R : Type*) [Ring R] (j : ℕ) :
    yattselevRPoly R j =
      ∑ i ∈ Finset.range (j + 1), (Nat.yattselevR i j : R) • descPochhammer R i :=
  rfl

/-- Evaluation of `Polynomial.yattselevRPoly` in the falling Pochhammer basis. -/
@[simp, grind =]
theorem eval_yattselevRPoly (R : Type*) [Ring R] (j : ℕ) (x : R) :
    (yattselevRPoly R j).eval x =
      ∑ i ∈ Finset.range (j + 1), (Nat.yattselevR i j : R) * (descPochhammer R i).eval x := by
  simp [yattselevRPoly_def, eval_finsetSum, smul_eq_C_mul]

/-- Mapping `Polynomial.yattselevRPoly` along a ring homomorphism preserves the polynomial. -/
@[simp]
theorem yattselevRPoly_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (j : ℕ) :
    (yattselevRPoly R j).map f = yattselevRPoly S j := by
  simp [yattselevRPoly_def, Polynomial.map_sum, smul_eq_C_mul]

end Polynomial

private lemma sum_choose_mul_descFactorial_nat (N i : ℕ) :
    2 ^ i * ∑ l ∈ Finset.range (N + 1), N.choose l * l.descFactorial i =
      2 ^ N * N.descFactorial i := by
  by_cases hiN : i ≤ N
  · have hvanish :
        ∑ l ∈ Finset.range (N + 1), N.choose l * l.descFactorial i =
          ∑ m ∈ Finset.range (N - i + 1), N.choose (i + m) * (i + m).descFactorial i := by
      have hsplit := Finset.sum_range_add (fun l ↦ N.choose l * l.descFactorial i) i (N - i + 1)
      rw [show i + (N - i + 1) = N + 1 by omega] at hsplit
      rw [hsplit]
      have hzero : ∑ l ∈ Finset.range i, N.choose l * l.descFactorial i = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hl), mul_zero]
      rw [hzero, zero_add]
    have hterm :
        ∀ m ∈ Finset.range (N - i + 1),
          N.choose (i + m) * (i + m).descFactorial i = N.descFactorial i * (N - i).choose m := by
      intro m _
      have h2 : N.choose (i + m) * (i + m).choose i = N.choose i * (N - i).choose m := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := N) (k := i + m) (s := i)
      calc
        N.choose (i + m) * (i + m).descFactorial i
            = i.factorial * (N.choose (i + m) * (i + m).choose i) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          ring
        _ = (i.factorial * N.choose i) * (N - i).choose m := by
          rw [h2]
          ring
        _ = N.descFactorial i * (N - i).choose m := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
    rw [hvanish, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose]
    calc
      2 ^ i * (N.descFactorial i * 2 ^ (N - i))
          = (2 ^ i * 2 ^ (N - i)) * N.descFactorial i := by ring
      _ = 2 ^ N * N.descFactorial i := by rw [← pow_add, Nat.add_sub_of_le hiN]
  · have hlt : N < i := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, mul_zero]
    suffices h0 : ∑ l ∈ Finset.range (N + 1), N.choose l * l.descFactorial i = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hli : l < i := by
      have := Finset.mem_range.mp hl
      omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hli, mul_zero]

/-- Cleared-power binomial falling-factorial moment identity
$2^i \sum_{l=0}^N \binom{N}{l} l^{\underline{i}} = 2^N N^{\underline{i}}$ over any commutative
ring $R$. -/
theorem sum_choose_mul_descPochhammer_eval_mul_two_pow (R : Type*) [CommRing R] (N i : ℕ) :
    (2 : R) ^ i *
        ∑ l ∈ Finset.range (N + 1), (N.choose l : R) * (descPochhammer R i).eval (l : R) =
      (2 : R) ^ N * (descPochhammer R i).eval (N : R) := by
  simp_rw [descPochhammer_eval_eq_descFactorial]
  simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using
    congrArg (Nat.cast : ℕ → R) (sum_choose_mul_descFactorial_nat N i)

/-- Binomial falling-factorial moment identity
$\sum_{l=0}^N \binom{N}{l} l^{\underline{i}} = 2^{N - i} N^{\underline{i}}$ over any
characteristic-zero field $\mathbb{K}$. -/
theorem sum_choose_mul_descPochhammer_eval (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂] (N i : ℕ) :
    ∑ l ∈ Finset.range (N + 1), (N.choose l : 𝕂) * (descPochhammer 𝕂 i).eval (l : 𝕂) =
      (2 : 𝕂) ^ ((N : ℤ) - (i : ℤ)) * (descPochhammer 𝕂 i).eval (N : 𝕂) := by
  have h2 : (2 : 𝕂) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  apply mul_left_cancel₀ (pow_ne_zero i h2)
  rw [sum_choose_mul_descPochhammer_eval_mul_two_pow 𝕂 N i, ← mul_assoc, ← zpow_natCast (2 : 𝕂) i,
    ← zpow_add₀ h2, add_sub_cancel, zpow_natCast]

namespace Nat

private lemma yattselevR_eq_two_pow_mul_sum_range {i j : ℕ} (hij : i ≤ j) :
    yattselevR i j =
      2 ^ (j - i) * ∑ k ∈ Finset.range (j + 1), oddProdCoeff k j * Nat.stirlingSecond k i := by
  have hrange :
      ∑ k ∈ Finset.range (j + 1), oddProdCoeff k j * Nat.stirlingSecond k i =
        ∑ k ∈ Finset.Icc i j, oddProdCoeff k j * Nat.stirlingSecond k i := by
    symm
    refine Finset.sum_subset ?_ fun k hk hnot ↦ ?_
    · intro k hk
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    · have hki : k < i := by
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hki, mul_zero]
  rw [hrange]
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
  · rw [yattselevR_zero_left, stirling_formula_zero_left]
  · exact yattselevR_eq_sum_oddProdCoeff_stirlingSecond hipos hij

/-- Natural-number right-hand-side identity
$\sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l) =
2^N \sum_{i=0}^j R(i, j)\, N^{\underline{i}}$. -/
theorem sum_choose_prod_two_mul_odd_eq (N j : ℕ) :
    ∑ l ∈ Finset.range (N + 1), N.choose l * ∏ i ∈ Finset.range j, 2 * (2 * i + 1 + l) =
      2 ^ N * ∑ i ∈ Finset.range (j + 1), yattselevR i j * N.descFactorial i := by
  have hprod :
      ∀ l : ℕ,
        ∏ m ∈ Finset.range j, 2 * (2 * m + 1 + l) =
          ∑ i ∈ Finset.range (j + 1),
            yattselevR i j * (2 ^ i * l.descFactorial i) := by
    intro l
    have hfactor :
        ∏ m ∈ Finset.range j, 2 * (2 * m + 1 + l) =
          2 ^ j * ∏ m ∈ Finset.range j, (2 * m + 1 + l) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hpoly :
        ∏ m ∈ Finset.range j, (2 * m + 1 + l) =
          ∑ i ∈ Finset.range (j + 1),
            (∑ k ∈ Finset.range (j + 1), oddProdCoeff k j * Nat.stirlingSecond k i) *
              l.descFactorial i := by
      have hp := prod_two_mul_add_one_add_eq_sum_oddProdCoeff (S := ℕ) j l
      simp only [Nat.cast_id] at hp
      rw [hp]
      calc
        ∑ k ∈ Finset.range (j + 1), oddProdCoeff k j * l ^ k
            = ∑ k ∈ Finset.range (j + 1),
                oddProdCoeff k j *
                  ∑ i ∈ Finset.range (j + 1), Nat.stirlingSecond k i * l.descFactorial i := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (oddProdCoeff k j * ·) ?_
          rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial l k]
          refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
            fun i _ hi ↦ ?_
          have hki : k < i := by
            simp only [Finset.mem_range, not_lt] at hi
            omega
          rw [Nat.stirlingSecond_eq_zero_of_lt hki, zero_mul]
        _ = ∑ i ∈ Finset.range (j + 1),
              (∑ k ∈ Finset.range (j + 1), oddProdCoeff k j * Nat.stirlingSecond k i) *
                l.descFactorial i := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    rw [hfactor, hpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2j : 2 ^ j = 2 ^ (j - i) * 2 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hij]
    rw [yattselevR_eq_two_pow_mul_sum_range hij, h2j]
    ring
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ l ∈ Finset.range (N + 1), N.choose l * (yattselevR i j * (2 ^ i * l.descFactorial i))
        = yattselevR i j *
            (2 ^ i * ∑ l ∈ Finset.range (N + 1), N.choose l * l.descFactorial i) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = yattselevR i j * (2 ^ N * N.descFactorial i) := by
      rw [sum_choose_mul_descFactorial_nat N i]
    _ = 2 ^ N * (yattselevR i j * N.descFactorial i) := by ring

end Nat

/-- Commutative-ring evaluation of the right-hand-side binomial-product sum as $2^N R_j(N)$. -/
theorem sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly (R : Type*) [CommRing R]
    (N j : ℕ) :
    ∑ l ∈ Finset.range (N + 1),
        (N.choose l : R) * ∏ i ∈ Finset.range j, 2 * (2 * (i : R) + 1 + (l : R)) =
      (2 : R) ^ N * (Polynomial.yattselevRPoly R j).eval (N : R) := by
  rw [Polynomial.eval_yattselevRPoly]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  simpa [Nat.cast_sum, Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using
    congrArg (Nat.cast : ℕ → R) (Nat.sum_choose_prod_two_mul_odd_eq N j)

namespace Real

/-- Real-valued right-hand-side evaluation
$\sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l) = 2^N R_j(N)$ for all
$N, j \in \mathbb{N}$. -/
theorem sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly (N j : ℕ) :
    ∑ l ∈ Finset.range (N + 1),
        (N.choose l : ℝ) * ∏ i ∈ Finset.range j, 2 * (2 * (i : ℝ) + 1 + (l : ℝ)) =
      (2 : ℝ) ^ N * (Polynomial.yattselevRPoly ℝ j).eval (N : ℝ) :=
  Papers.arxiv_2401_09562.sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly ℝ N j

end Real

end Papers.arxiv_2401_09562
