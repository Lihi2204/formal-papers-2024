module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Anguas, D. Barrios Rolanía, "New
   tools for the study of Bochner differential operators", arXiv:2410.07449 (v1),
   https://arxiv.org/abs/2410.07449. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identities and Triangular Coefficient Inversion for Bochner Operators

This module develops under standard Lean axioms the combinatorial binomial identities, rational
partial fraction decompositions, and triangular factorial-binomial inversion equivalences that
underpin the direct and inverse spectral analysis of Bochner differential operators.

Given a polynomial differential operator $L = \sum_{i=0}^N a_i(x) \partial_x^i$ with
$a_i(x) = \sum_{k=0}^i a_{i,k} x^k$, the auxiliary triangular array
$\delta_n^{(k)} = \sum_{i=k}^n \binom{n}{i} i!\, a_{i,i-k}$ encodes the action of $L$ on monic
polynomial bases and can be inverted explicitly via signed binomial sums. Together with
alternating binomial convolution identities, rational beta-type sums, and linear-factor partial
fraction decompositions, these identities govern both the finite-order recurrence relations of
$\delta_n^{(k)}$ and the vanishing of higher-order operator coefficients in the inverse problem.

## Main declarations

* `Papers.arxiv_2410_07449.alt_sum_choose_mul_choose_eq_zero`: vanishing of the alternating
  product sum $\sum_{r=k}^{m+1} (-1)^{r-k} \binom{r}{k} \binom{m+1}{r} = 0$ for $k \le m$.
* `Papers.arxiv_2410_07449.alt_sum_choose_mul_choose_Icc`: truncated alternating product sum
  $\sum_{i=s}^m \binom{m+1}{i} \binom{i}{s} (-1)^{i-s} = -\binom{m+1}{s} (-1)^{m+1-s}$ for
  $s \le m$.
* `Papers.arxiv_2410_07449.alt_sum_choose_add_succ` and
  `Papers.arxiv_2410_07449.alt_sum_choose_add_succ_range`: partial alternating binomial sum
  $\sum_{r=0}^m \binom{m+k+1}{r} (-1)^r = (-1)^m \binom{m+k}{k}$.
* `Papers.arxiv_2410_07449.alt_sum_choose_div_add` and
  `Papers.arxiv_2410_07449.alt_sum_choose_div_add_range`: rational alternating binomial sum
  $\sum_{j=0}^{k-1} \binom{k-1}{j} \frac{(-1)^j}{j+m+1} = \frac{1}{k \binom{m+k}{k}}$ for
  $1 \le k$ over a characteristic-zero field.
* `Papers.arxiv_2410_07449.alt_sum_choose_mul_choose_shift`: shifted alternating binomial
  convolution $\sum_{s=0}^q (-1)^s \binom{q}{s} \binom{n-q+s}{r}$ for $q \le n$.
* `Papers.arxiv_2410_07449.weighted_alt_sum_choose_mul_choose`: rational-weighted alternating
  binomial convolution
  $\sum_{s=1}^{m+1} \frac{s}{s+k} (-1)^s \binom{m+1}{s} \binom{n-m+s}{r} =
  -\binom{n-m-k}{r} / \binom{m+k+1}{k}$.
* `Papers.arxiv_2410_07449.delta_eq_iff_factorial_mul_coeff_eq` and
  `Papers.arxiv_2410_07449.delta_eq_iff_coeff_eq_div_factorial`: triangular binomial inversion
  relating $a_{n,n-k}$ and $\delta_n^{(k)}$.
* `Papers.arxiv_2410_07449.partial_fraction_prod_sub`: partial fraction decomposition of
  $\prod_{i=1}^{n-N+1} (i - s)^{-1}$ over a characteristic-zero field.
* `Papers.arxiv_2410_07449.order_bound_step_coeff` and
  `Papers.arxiv_2410_07449.order_bound_vanish_coeff`: combinatorial binomial kernel identities
  for finite-order operator recurrences and coefficient vanishing above order $N$.

## Source correspondence

* Theorem 1 (Eqs. (5), (6), and (60)): `delta_eq_iff_factorial_mul_coeff_eq`,
  `delta_eq_iff_coeff_eq_div_factorial`.
* Lemma 1 (Eqs. (7), (8), and (22)): `alt_sum_choose_mul_choose_eq_zero`,
  `alt_sum_choose_mul_choose_Icc`, `alt_sum_choose_add_succ`, `alt_sum_choose_add_succ_range`.
* Lemma 2 (Eq. (9)): `alt_sum_choose_div_add`, `alt_sum_choose_div_add_range`.
* Lemma 3 (Eq. (10)): `alt_sum_choose_mul_choose_shift`.
* Lemma 4 (Eq. (12)): `weighted_alt_sum_choose_mul_choose`.
* Theorem 4 proof (Eqs. (34), (35), and (38)): `partial_fraction_prod_sub`,
  `order_bound_step_coeff`.
* Theorem 6 proof (Eqs. (62)–(63)): `order_bound_vanish_coeff`.
-/

public section

namespace Papers.arxiv_2410_07449

/-! ### Alternating Binomial Sums -/

/-- Vanishing of the alternating sum of binomial coefficients $\sum_{j=0}^n (-1)^j \binom{n}{j} = 0$
for $n \neq 0$ over any commutative ring. -/
private lemma alt_sum_range_choose_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    ∑ j ∈ Finset.range (n + 1), (-1 : R) ^ j * (n.choose j : R) = 0 := by
  have h := add_pow (-1 : R) 1 n
  simp only [neg_add_cancel, zero_pow hn, one_pow, mul_one] at h
  exact h.symm

/-- For integers $0 \le k \le m$ and any commutative ring $R$, the alternating product of nested
binomial coefficients $\sum_{r=k}^{m+1} (-1)^{r-k} \binom{r}{k} \binom{m+1}{r}$ vanishes. -/
theorem alt_sum_choose_mul_choose_eq_zero {R : Type*} [CommRing R] (m k : ℕ) (hk : k ≤ m) :
    ∑ r ∈ Finset.Icc k (m + 1),
      (-1 : R) ^ (r - k) * (r.choose k : R) * ((m + 1).choose r : R) = 0 := by
  have hbij :
      ∑ r ∈ Finset.Icc k (m + 1),
        (-1 : R) ^ (r - k) * (r.choose k : R) * ((m + 1).choose r : R) =
      ∑ j ∈ Finset.range (m + 1 - k + 1),
        (((m + 1).choose k : R) * ((-1 : R) ^ j * ((m + 1 - k).choose j : R))) := by
    refine Finset.sum_nbij' (fun r => r - k) (fun j => k + j) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      omega
    · intro j _
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hmul : (m + 1).choose r * r.choose k = (m + 1).choose k * (m + 1 - k).choose (r - k) :=
        Nat.choose_mul hr.1
      have hmulR :
          ((m + 1).choose r : R) * (r.choose k : R) =
            ((m + 1).choose k : R) * ((m + 1 - k).choose (r - k) : R) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hmul
      calc
        (-1 : R) ^ (r - k) * (r.choose k : R) * ((m + 1).choose r : R) =
            (-1 : R) ^ (r - k) * (((m + 1).choose r : R) * (r.choose k : R)) := by ring
        _ = (-1 : R) ^ (r - k) * (((m + 1).choose k : R) * ((m + 1 - k).choose (r - k) : R)) := by
            rw [hmulR]
        _ = ((m + 1).choose k : R) * ((-1 : R) ^ (r - k) * ((m + 1 - k).choose (r - k) : R)) := by
            ring
  rw [hbij, ← Finset.mul_sum, alt_sum_range_choose_eq_zero (by omega), mul_zero]

/-- Truncating the alternating nested binomial sum at $m$ yields the negated top term
$-\binom{m+1}{s} (-1)^{m+1-s}$ for $s \le m$. -/
theorem alt_sum_choose_mul_choose_Icc {R : Type*} [CommRing R] (m s : ℕ) (hs : s ≤ m) :
    ∑ i ∈ Finset.Icc s m,
      ((m + 1).choose i : R) * (i.choose s : R) * (-1 : R) ^ (i - s) =
      -(((m + 1).choose s : R) * (-1 : R) ^ (m + 1 - s)) := by
  have hzero := alt_sum_choose_mul_choose_eq_zero (R := R) m s hs
  rw [Finset.sum_Icc_succ_top (by omega), Nat.choose_self, Nat.cast_one, mul_one] at hzero
  have hconv :
      ∑ i ∈ Finset.Icc s m,
        ((m + 1).choose i : R) * (i.choose s : R) * (-1 : R) ^ (i - s) =
      ∑ r ∈ Finset.Icc s m,
        (-1 : R) ^ (r - s) * (r.choose s : R) * ((m + 1).choose r : R) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hconv]
  linear_combination hzero

/-- Partial alternating sum of binomial coefficients in row $N + 1$ up to $m$. -/
private lemma alt_sum_choose_succ_range {R : Type*} [CommRing R] (N m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), ((N + 1).choose r : R) * (-1 : R) ^ r =
      (-1 : R) ^ m * (N.choose m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- Over any commutative ring $R$, the partial alternating binomial sum
$\sum_{r=0}^m \binom{m+k+1}{r} (-1)^r$ over `Finset.range (m + 1)` equals
$(-1)^m \binom{m+k}{k}$. -/
theorem alt_sum_choose_add_succ_range {R : Type*} [CommRing R] (m k : ℕ) :
    ∑ r ∈ Finset.range (m + 1), ((m + k + 1).choose r : R) * (-1 : R) ^ r =
      (-1 : R) ^ m * ((m + k).choose k : R) := by
  rw [alt_sum_choose_succ_range (m + k) m, Nat.choose_symm_add]

/-- Over any commutative ring $R$, the partial alternating binomial sum
$\sum_{r=0}^m \binom{m+k+1}{r} (-1)^r$ over `Finset.Icc 0 m` equals $(-1)^m \binom{m+k}{k}$. -/
theorem alt_sum_choose_add_succ {R : Type*} [CommRing R] (m k : ℕ) :
    ∑ r ∈ Finset.Icc 0 m, ((m + k + 1).choose r : R) * (-1 : R) ^ r =
      (-1 : R) ^ m * ((m + k).choose k : R) := by
  rw [← Nat.range_succ_eq_Icc_zero, alt_sum_choose_add_succ_range]

/-! ### Rational Alternating Beta-Type Sum -/

/-- Auxiliary zero-indexed form of the rational alternating binomial identity over a field of
characteristic zero. -/
private lemma alt_sum_choose_div_add_succ_range {K : Type*} [Field K] [CharZero K] (n m : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : K) * ((-1 : K) ^ j / ((j : K) + (m : K) + 1)) =
      1 / (((n + 1 : ℕ) : K) * ((m + n + 1).choose (n + 1) : K)) := by
  induction n generalizing m with
  | zero =>
    simp [add_assoc]
  | succ n ih =>
    have hsplit :
        ∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : K) * ((-1 : K) ^ j / ((j : K) + (m : K) + 1)) =
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : K) * ((-1 : K) ^ j / ((j : K) + (m : K) + 1))) -
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : K) * ((-1 : K) ^ j / ((j : K) + ((m + 1 : ℕ) : K) + 1))) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.cast_zero, zero_add]
      have hterm :
          ∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose (k + 1) : K) *
              ((-1 : K) ^ (k + 1) / (((k + 1 : ℕ) : K) + (m : K) + 1)) =
          (∑ k ∈ Finset.range (n + 1),
            (n.choose (k + 1) : K) *
              ((-1 : K) ^ (k + 1) / (((k + 1 : ℕ) : K) + (m : K) + 1))) -
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k : K) * ((-1 : K) ^ k / ((k : K) + ((m + 1 : ℕ) : K) + 1))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        push_cast
        ring
      rw [hterm]
      have hfirst :
          1 / ((m : K) + 1) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : K) *
                ((-1 : K) ^ (k + 1) / (((k + 1 : ℕ) : K) + (m : K) + 1)) =
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : K) * ((-1 : K) ^ j / ((j : K) + (m : K) + 1)) := by
        rw [Finset.sum_range_succ _ n]
        simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' _ n]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.cast_zero, zero_add]
        ring
      linear_combination hfirst
    rw [hsplit, ih m, ih (m + 1)]
    have hc1 : (m + 1) * (m + n + 2).choose (n + 1) = (m + n + 2) * (m + n + 1).choose (n + 1) := by
      have h := Nat.choose_mul_succ_eq (m + n + 1) (n + 1)
      have hsub : m + n + 1 + 1 - (n + 1) = m + 1 := by omega
      rw [hsub, Nat.mul_comm, Nat.mul_comm ((m + n + 2).choose (n + 1))] at h
      exact h.symm
    have hc2 : (n + 2) * (m + n + 2).choose (n + 2) = (m + n + 2) * (m + n + 1).choose (n + 1) := by
      have h := Nat.add_one_mul_choose_eq (m + n + 1) (n + 1)
      rw [Nat.mul_comm ((m + n + 2).choose (n + 2))] at h
      exact h.symm
    have hc1K :
        ((m + 1 : ℕ) : K) * ((m + n + 2).choose (n + 1) : K) =
          ((m + n + 2 : ℕ) : K) * ((m + n + 1).choose (n + 1) : K) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hc1
    have hc2K :
        ((n + 2 : ℕ) : K) * ((m + n + 2).choose (n + 2) : K) =
          ((m + n + 2 : ℕ) : K) * ((m + n + 1).choose (n + 1) : K) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hc2
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch1 : ((m + n + 1).choose (n + 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hch2 : ((m + n + 2).choose (n + 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hadd : m + 1 + n + 1 = m + n + 2 := by omega
    have hadd' : m + (n + 1) + 1 = m + n + 2 := by omega
    have hn2_eq : n + 1 + 1 = n + 2 := by omega
    have hc3K :
        ((n + 2 : ℕ) : K) * ((m + n + 2).choose (n + 2) : K) =
          ((m + 1 : ℕ) : K) * ((m + n + 2).choose (n + 1) : K) :=
      hc2K.trans hc1K.symm
    rw [hadd, hadd', hn2_eq, hc3K]
    field_simp
    push_cast at hc1K ⊢
    linear_combination hc1K

/-- Over any field $K$ of characteristic zero and integers $k \ge 1$ and $m \ge 0$, the alternating
rational binomial sum $\sum_{j=0}^{k-1} \binom{k-1}{j} \frac{(-1)^j}{j+m+1}$ over `Finset.range k`
equals $\frac{1}{k \binom{m+k}{k}}$. -/
theorem alt_sum_choose_div_add_range {K : Type*} [Field K] [CharZero K]
    (k m : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k,
      ((k - 1).choose j : K) * ((-1 : K) ^ j / ((j : K) + (m : K) + 1)) =
      1 / ((k : K) * ((m + k).choose k : K)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 1 + n - 1 = n := by omega
  have h2 : 1 + n = n + 1 := by omega
  have h3 : m + (n + 1) = m + n + 1 := by omega
  rw [h1, h2, h3]
  exact alt_sum_choose_div_add_succ_range n m

/-- Over any field $K$ of characteristic zero and integers $k \ge 1$ and $m \ge 0$, the alternating
rational binomial sum $\sum_{j=0}^{k-1} \binom{k-1}{j} \frac{(-1)^j}{j+m+1}$ over
`Finset.Icc 0 (k - 1)` equals $\frac{1}{k \binom{m+k}{k}}$. -/
theorem alt_sum_choose_div_add {K : Type*} [Field K] [CharZero K]
    (k m : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 0 (k - 1),
      ((k - 1).choose j : K) * ((-1 : K) ^ j / ((j : K) + (m : K) + 1)) =
      1 / ((k : K) * ((m + k).choose k : K)) := by
  rw [← Nat.range_eq_Icc_zero_sub_one k (by omega)]
  exact alt_sum_choose_div_add_range k m hk

/-! ### Shifted Alternating Binomial Convolutions -/

/-- Auxiliary shifted alternating binomial convolution parameterized by $m = n - q$. -/
private lemma alt_sum_choose_mul_choose_add_range {R : Type*} [CommRing R] (q m r : ℕ) :
    ∑ s ∈ Finset.range (q + 1), (-1 : R) ^ s * (q.choose s : R) * ((m + s).choose r : R) =
      if r < q then 0 else (-1 : R) ^ q * (m.choose (r - q) : R) := by
  induction q generalizing m r with
  | zero =>
    simp
  | succ q ih =>
    have hsplit :
        ∑ s ∈ Finset.range (q + 2),
          (-1 : R) ^ s * ((q + 1).choose s : R) * ((m + s).choose r : R) =
        (∑ s ∈ Finset.range (q + 1),
          (-1 : R) ^ s * (q.choose s : R) * ((m + s).choose r : R)) -
        (∑ s ∈ Finset.range (q + 1),
          (-1 : R) ^ s * (q.choose s : R) * ((m + 1 + s).choose r : R)) := by
      rw [Finset.sum_range_succ' _ (q + 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, one_mul]
      have hterm :
          ∑ k ∈ Finset.range (q + 1),
            (-1 : R) ^ (k + 1) * ((q + 1).choose (k + 1) : R) * ((m + (k + 1)).choose r : R) =
          (∑ k ∈ Finset.range (q + 1),
            (-1 : R) ^ (k + 1) * (q.choose (k + 1) : R) * ((m + (k + 1)).choose r : R)) -
          (∑ k ∈ Finset.range (q + 1),
            (-1 : R) ^ k * (q.choose k : R) * ((m + 1 + k).choose r : R)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hadd : m + (k + 1) = m + 1 + k := by omega
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, hadd]
        ring
      rw [hterm]
      have hfirst :
          (m.choose r : R) +
            ∑ k ∈ Finset.range (q + 1),
              (-1 : R) ^ (k + 1) * (q.choose (k + 1) : R) * ((m + (k + 1)).choose r : R) =
          ∑ s ∈ Finset.range (q + 1),
            (-1 : R) ^ s * (q.choose s : R) * ((m + s).choose r : R) := by
        rw [Finset.sum_range_succ _ q]
        simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' _ q]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, one_mul]
        ring
      linear_combination hfirst
    rw [hsplit, ih m r, ih (m + 1) r]
    rcases lt_trichotomy r q with hrq | rfl | hqr
    · have hrq1 : r < q + 1 := by omega
      simp [hrq, hrq1]
    · have hrq1 : r < r + 1 := by omega
      simp [hrq1]
    · have h1 : ¬(r < q) := by omega
      have h2 : ¬(r < q + 1) := by omega
      have hsub : r - q = (r - (q + 1)) + 1 := by omega
      simp only [h1, h2, ↓reduceIte, hsub, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- Over any commutative ring $R$ and integers $q \le n$ and $r \ge 0$, the alternating binomial
convolution $\sum_{s=0}^q (-1)^s \binom{q}{s} \binom{n-q+s}{r}$ vanishes for $r < q$ and equals
$(-1)^q \binom{n-q}{r-q}$ for $r \ge q$. -/
theorem alt_sum_choose_mul_choose_shift {R : Type*} [CommRing R]
    (n q r : ℕ) (hq : q ≤ n) :
    ∑ s ∈ Finset.Icc 0 q, (-1 : R) ^ s * (q.choose s : R) * ((n - q + s).choose r : R) =
      if r < q then 0 else (-1 : R) ^ q * ((n - q).choose (r - q) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_sub_cancel_left, ← Nat.range_succ_eq_Icc_zero]
  exact alt_sum_choose_mul_choose_add_range q m r

/-! ### Weighted Alternating Binomial Convolution -/

/-- Auxiliary shifted rational-weighted binomial sum evaluated by induction on $u$. -/
private lemma weighted_choose_div_sum_aux {K : Type*} [Field K] [CharZero K]
    (m k u r : ℕ) (hrm : r ≤ m) :
    ∑ j ∈ Finset.range (m + 1),
      ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) *
        (m.choose j : K) * ((k + u + j + 1).choose r : K) =
      (u.choose r : K) / (((m + 1 : ℕ) : K) * ((m + k + 1).choose k : K)) := by
  induction u generalizing r with
  | zero =>
    rcases r with _ | r'
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      have hconv :
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) * (m.choose j : K) =
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : K) * ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hconv, alt_sum_choose_div_add_succ_range m k]
      have hsymm : (k + m + 1).choose (m + 1) = (m + k + 1).choose k := by
        have hadd : k + m + 1 = (m + 1) + k := by omega
        have hadd2 : (m + 1) + k = m + k + 1 := by omega
        rw [hadd, Nat.choose_symm_add, hadd2]
      rw [hsymm]
    · simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_div, add_zero]
      have hr' : ((r' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrew :
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) *
              (m.choose j : K) * ((k + j + 1).choose (r' + 1) : K) =
          (1 / ((r' + 1 : ℕ) : K)) *
            ∑ j ∈ Finset.range (m + 1),
              (-1 : K) ^ j * (m.choose j : K) * ((k + j).choose r' : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hch : (k + j + 1) * (k + j).choose r' = (k + j + 1).choose (r' + 1) * (r' + 1) :=
          Nat.add_one_mul_choose_eq (k + j) r'
        have hchK :
            (((k + j + 1 : ℕ) : K)) * ((k + j).choose r' : K) =
              ((k + j + 1).choose (r' + 1) : K) * ((r' + 1 : ℕ) : K) := by
          simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hch
        have hjk : (j : K) + (k : K) + 1 ≠ 0 := by
          have hne : (((j + k + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast at hne
          exact hne
        field_simp
        push_cast at hchK ⊢
        linear_combination (m.choose j : K) * hchK.symm
      rw [hrew, alt_sum_choose_mul_choose_add_range m k r']
      have hlt : r' < m := by omega
      simp [hlt]
  | succ u ih =>
    rcases r with _ | r'
    · simp only [Nat.choose_zero_right]
      simpa only [Nat.choose_zero_right] using ih 0 (Nat.zero_le m)
    · have hsum :
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) *
              (m.choose j : K) * ((k + (u + 1) + j + 1).choose (r' + 1) : K) =
          (∑ j ∈ Finset.range (m + 1),
            ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) *
              (m.choose j : K) * ((k + u + j + 1).choose (r' + 1) : K)) +
          (∑ j ∈ Finset.range (m + 1),
            ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) *
              (m.choose j : K) * ((k + u + j + 1).choose r' : K)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : k + (u + 1) + j + 1 = (k + u + j + 1) + 1 := by omega
        rw [hadd, Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hsum, ih (r' + 1) hrm, ih r' (by omega), ← add_div, ← Nat.cast_add,
        Nat.add_comm (u.choose (r' + 1)), ← Nat.choose_succ_succ]

/-- Over any field $K$ of characteristic zero and integers $r \le m \le n$ and $k \le n - m$,
the rational-weighted alternating binomial convolution
$\sum_{s=1}^{m+1} \frac{s}{s+k} (-1)^s \binom{m+1}{s} \binom{n-m+s}{r}$ equals
$-\binom{n-m-k}{r} / \binom{m+k+1}{k}$. -/
theorem weighted_alt_sum_choose_mul_choose {K : Type*} [Field K] [CharZero K]
    (k n m r : ℕ) (hrm : r ≤ m) (hmn : m ≤ n) (hk : k ≤ n - m) :
    ∑ s ∈ Finset.Icc 1 (m + 1),
      ((s : K) / ((s : K) + (k : K))) * (-1 : K) ^ s *
        ((m + 1).choose s : K) * ((n - m + s).choose r : K) =
      -(((n - m - k).choose r : K) / (((m + k + 1).choose k : K))) := by
  have hkm : k + m ≤ n := Nat.add_le_of_le_sub hmn hk
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hsub1 : k + m + u - m = k + u := by omega
  have hsub2 : k + u - k = u := by omega
  rw [hsub1, hsub2]
  have hbij :
      ∑ s ∈ Finset.Icc 1 (m + 1),
        ((s : K) / ((s : K) + (k : K))) * (-1 : K) ^ s *
          ((m + 1).choose s : K) * ((k + u + s).choose r : K) =
      -(((m + 1 : ℕ) : K) *
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : K) ^ j / ((j : K) + (k : K) + 1)) *
            (m.choose j : K) * ((k + u + j + 1).choose r : K)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun s => s - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      omega
    · intro j _
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
      have hsub3 : j + 1 - 1 = j := by omega
      have hadd3 : k + u + (j + 1) = k + u + j + 1 := by omega
      rw [hsub3, hadd3]
      have hch : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq m j
      have hchK :
          ((m + 1 : ℕ) : K) * (m.choose j : K) =
            ((m + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hch
      have hden : ((j + 1 : ℕ) : K) + (k : K) = (j : K) + (k : K) + 1 := by
        push_cast
        ring
      rw [hden, pow_succ]
      have hjk : (j : K) + (k : K) + 1 ≠ 0 := by
        have hne : (((j + k + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hne
        exact hne
      field_simp
      linear_combination -(((k + u + j + 1).choose r : K)) * hchK.symm
  rw [hbij, weighted_choose_div_sum_aux m k u r hrm]
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-! ### Triangular Binomial-Factorial Coefficient Inversion -/

/-- Sign identity $(-1)^{n - i} = (-1)^{n - s} (-1)^{i - s}$ for $s \le i \le n$ in any
commutative ring. -/
private lemma neg_one_pow_sub_split {R : Type*} [CommRing R] {n i s : ℕ}
    (hsi : s ≤ i) (hin : i ≤ n) :
    (-1 : R) ^ (n - i) = (-1 : R) ^ (n - s) * (-1 : R) ^ (i - s) := by
  have h1 : n - s = (n - i) + (i - s) := by omega
  have hsq : ((-1 : R) ^ (i - s)) * ((-1 : R) ^ (i - s)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc
    (-1 : R) ^ (n - i) = (-1 : R) ^ (n - i) * (((-1 : R) ^ (i - s)) * ((-1 : R) ^ (i - s))) := by
      rw [hsq, mul_one]
    _ = ((-1 : R) ^ (n - i) * (-1 : R) ^ (i - s)) * (-1 : R) ^ (i - s) := by ring
    _ = (-1 : R) ^ (n - s) * (-1 : R) ^ (i - s) := by rw [← pow_add, ← h1]

/-- Swaps summation order on the triangular index set $k \le s \le i \le n$. -/
private lemma sum_Icc_Icc_comm {R : Type*} [AddCommMonoid R] (k n : ℕ) (f : ℕ → ℕ → R) :
    (∑ i ∈ Finset.Icc k n, ∑ s ∈ Finset.Icc k i, f i s) =
      ∑ s ∈ Finset.Icc k n, ∑ i ∈ Finset.Icc s n, f i s := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
    omega

/-- Orthogonality of the signed nested binomial kernel on $s \le i \le n$. -/
private lemma sum_Icc_choose_neg_one_pow_choose {R : Type*} [CommRing R] {s n : ℕ}
    (hsn : s ≤ n) (hne : s ≠ n) :
    ∑ i ∈ Finset.Icc s n, (n.choose i : R) * (-1 : R) ^ (n - i) * (i.choose s : R) = 0 := by
  have hn1 : (n - 1) + 1 = n := by omega
  have hsm : s ≤ n - 1 := by omega
  have hrew :
      ∑ i ∈ Finset.Icc s n, (n.choose i : R) * (-1 : R) ^ (n - i) * (i.choose s : R) =
      (-1 : R) ^ (n - s) *
        ∑ i ∈ Finset.Icc s ((n - 1) + 1),
          (-1 : R) ^ (i - s) * (i.choose s : R) * (((n - 1) + 1).choose i : R) := by
    rw [hn1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [neg_one_pow_sub_split hi.1 hi.2]
    ring
  rw [hrew, alt_sum_choose_mul_choose_eq_zero (n - 1) s hsm, mul_zero]

/-- Triangular binomial inversion for sequences supported above index $k$. -/
private lemma binomial_inversion_Icc {R : Type*} [CommRing R] (k : ℕ) (f g : ℕ → R) :
    (∀ n, k ≤ n → g n = ∑ i ∈ Finset.Icc k n, (n.choose i : R) * f i) ↔
    (∀ n, k ≤ n → f n = ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (-1 : R) ^ (n - i) * g i) := by
  constructor
  · intro hg n hkn
    have hsub :
        ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (-1 : R) ^ (n - i) * g i =
        ∑ i ∈ Finset.Icc k n, ∑ s ∈ Finset.Icc k i,
          ((n.choose i : R) * (-1 : R) ^ (n - i) * (i.choose s : R)) * f s := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [hg i hi.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    calc
      f n =
          ∑ i ∈ Finset.Icc n n,
            ((n.choose i : R) * (-1 : R) ^ (n - i) * (i.choose n : R)) * f n := by
        simp
      _ = ∑ s ∈ Finset.Icc k n, ∑ i ∈ Finset.Icc s n,
            ((n.choose i : R) * (-1 : R) ^ (n - i) * (i.choose s : R)) * f s := by
        symm
        refine Finset.sum_eq_single n ?_ ?_
        · intro s hs hne
          rw [Finset.mem_Icc] at hs
          rw [← Finset.sum_mul, sum_Icc_choose_neg_one_pow_choose hs.2 hne, zero_mul]
        · intro hn
          exact absurd (Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩) hn
      _ = ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (-1 : R) ^ (n - i) * g i := by
        rw [← sum_Icc_Icc_comm, ← hsub]
  · intro hf n hkn
    have hsub :
        ∑ i ∈ Finset.Icc k n, (n.choose i : R) * f i =
        ∑ i ∈ Finset.Icc k n, ∑ s ∈ Finset.Icc k i,
          ((-1 : R) ^ (i - s) * (i.choose s : R) * (n.choose i : R)) * g s := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [hf i hi.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    calc
      g n =
          ∑ i ∈ Finset.Icc n n,
            ((-1 : R) ^ (i - n) * (i.choose n : R) * (n.choose i : R)) * g n := by
        simp
      _ = ∑ s ∈ Finset.Icc k n, ∑ i ∈ Finset.Icc s n,
            ((-1 : R) ^ (i - s) * (i.choose s : R) * (n.choose i : R)) * g s := by
        symm
        refine Finset.sum_eq_single n ?_ ?_
        · intro s hs hne
          rw [Finset.mem_Icc] at hs
          have hn1 : (n - 1) + 1 = n := by omega
          have hsm : s ≤ n - 1 := by omega
          rw [← Finset.sum_mul, ← hn1, alt_sum_choose_mul_choose_eq_zero (n - 1) s hsm, zero_mul]
        · intro hn
          exact absurd (Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩) hn
      _ = ∑ i ∈ Finset.Icc k n, (n.choose i : R) * f i := by
        rw [← sum_Icc_Icc_comm, ← hsub]

/-- Over any commutative ring $R$, the triangular factorial-binomial expansion
$\delta_n^{(k)} = \sum_{i=k}^n \binom{n}{i} i!\, a_{i,i-k}$ for all $0 \le k \le n$ is equivalent
to the signed binomial inversion formula
$n!\, a_{n,n-k} = \sum_{i=k}^n \binom{n}{i} (-1)^{n-i} \delta_i^{(k)}$ for all $0 \le k \le n$. -/
theorem delta_eq_iff_factorial_mul_coeff_eq {R : Type*} [CommRing R] (a δ : ℕ → ℕ → R) :
    (∀ n : ℕ, ∀ k ≤ n,
      δ n k = ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (i.factorial : R) * a i (i - k)) ↔
    (∀ n : ℕ, ∀ k ≤ n,
      (n.factorial : R) * a n (n - k) =
        ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (-1 : R) ^ (n - i) * δ i k) := by
  constructor
  · intro hδ n k hkn
    have hinv := (binomial_inversion_Icc k (fun i => (i.factorial : R) * a i (i - k))
      (fun i => δ i k)).mp
    refine hinv ?_ n hkn
    intro m hkm
    rw [hδ m k hkm]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro ha n k hkn
    have hinv := (binomial_inversion_Icc k (fun i => (i.factorial : R) * a i (i - k))
      (fun i => δ i k)).mpr
    rw [hinv (fun m hkm => ha m k hkm) n hkn]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Over any field $K$ of characteristic zero, the triangular expansion
$\delta_n^{(k)} = \sum_{i=k}^n \binom{n}{i} i!\, a_{i,i-k}$ for all $0 \le k \le n$ is equivalent
to the explicit coefficient formula
$a_{n,n-k} = \frac{1}{n!} \sum_{i=k}^n \binom{n}{i} (-1)^{n-i} \delta_i^{(k)}$ for all
$0 \le k \le n$. -/
theorem delta_eq_iff_coeff_eq_div_factorial {K : Type*} [Field K] [CharZero K]
    (a δ : ℕ → ℕ → K) :
    (∀ n : ℕ, ∀ k ≤ n,
      δ n k = ∑ i ∈ Finset.Icc k n, (n.choose i : K) * (i.factorial : K) * a i (i - k)) ↔
    (∀ n : ℕ, ∀ k ≤ n,
      a n (n - k) =
        (1 / (n.factorial : K)) *
          ∑ i ∈ Finset.Icc k n, (n.choose i : K) * (-1 : K) ^ (n - i) * δ i k) := by
  rw [delta_eq_iff_factorial_mul_coeff_eq]
  refine forall_congr' fun n => forall_congr' fun k => imp_congr_right fun _ => ?_
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  constructor <;> intro h
  · field_simp
    rw [mul_comm]
    exact h
  · rw [h]
    field_simp

/-! ### Partial Fraction Decomposition and Order-Bound Binomial Kernels -/

/-- Auxiliary partial fraction decomposition of $\prod_{i=1}^{M+1} (i - s)^{-1}$ over a field of
characteristic zero. -/
private lemma partial_fraction_prod_sub_aux {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (s : K) (hs : ∀ i ∈ Finset.Icc 1 (M + 1), s ≠ (i : K)) :
    1 / (∏ i ∈ Finset.Icc 1 (M + 1), ((i : K) - s)) =
      ∑ i ∈ Finset.Icc 1 (M + 1),
        (-1 : K) ^ (i - 1) /
          (((M + 1 - i).factorial : K) * ((i - 1).factorial : K) * ((i : K) - s)) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    have hs_prev : ∀ i ∈ Finset.Icc 1 (M + 1), s ≠ (i : K) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact hs i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    have hs_top : (((M + 2 : ℕ) : K) - s) ≠ 0 :=
      sub_ne_zero.mpr (hs (M + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm
    have hprod_ne : (∏ i ∈ Finset.Icc 1 (M + 1), ((i : K) - s)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      exact sub_ne_zero.mpr (hs_prev i hi).symm
    have hM2 : M + 1 + 1 = M + 2 := by omega
    have hprod_split :
        1 / (∏ i ∈ Finset.Icc 1 (M + 2), ((i : K) - s)) =
        (1 / (∏ i ∈ Finset.Icc 1 (M + 1), ((i : K) - s))) *
          (1 / (((M + 2 : ℕ) : K) - s)) := by
      rw [← hM2, Finset.prod_Icc_succ_top (by omega), hM2]
      field_simp
    rw [hM2, hprod_split, ih hs_prev, Finset.sum_mul]
    have hsplit :
        ∑ i ∈ Finset.Icc 1 (M + 1),
          ((-1 : K) ^ (i - 1) /
            (((M + 1 - i).factorial : K) * ((i - 1).factorial : K) * ((i : K) - s))) *
          (1 / (((M + 2 : ℕ) : K) - s)) =
        (∑ i ∈ Finset.Icc 1 (M + 1),
          (-1 : K) ^ (i - 1) /
            (((M + 2 - i).factorial : K) * ((i - 1).factorial : K) * ((i : K) - s))) -
        (∑ i ∈ Finset.Icc 1 (M + 1),
          (-1 : K) ^ (i - 1) /
            (((M + 2 - i).factorial : K) * ((i - 1).factorial : K))) *
          (1 / (((M + 2 : ℕ) : K) - s)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      have hi_ne : ((i : K) - s) ≠ 0 :=
        sub_ne_zero.mpr (hs_prev i (Finset.mem_Icc.mpr hi)).symm
      have hf1 : ((M + 1 - i).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (((i - 1).factorial : K)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac : (M + 2 - i).factorial = (M + 2 - i) * (M + 1 - i).factorial := by
        have hsub : M + 2 - i = (M + 1 - i) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
      have hfacK :
          ((M + 2 - i).factorial : K) =
            (((M + 2 : ℕ) : K) - (i : K)) * ((M + 1 - i).factorial : K) := by
        have h1 :
            ((M + 2 - i).factorial : K) =
              ((M + 2 - i : ℕ) : K) * ((M + 1 - i).factorial : K) := by
          simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hfac
        rw [h1, Nat.cast_sub (by omega)]
      have hdiff_ne : (((M + 2 : ℕ) : K) - (i : K)) ≠ 0 := by
        rw [← Nat.cast_sub (by omega)]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hf3 : ((M + 2 - i).factorial : K) ≠ 0 := by
        rw [hfacK]
        exact mul_ne_zero hdiff_ne hf1
      field_simp
      rw [hfacK]
      ring
    rw [hsplit]
    conv_rhs => rw [← hM2, Finset.sum_Icc_succ_top (by omega), hM2]
    have hcoeff :
        -(∑ i ∈ Finset.Icc 1 (M + 1),
          (-1 : K) ^ (i - 1) / (((M + 2 - i).factorial : K) * ((i - 1).factorial : K))) =
        (-1 : K) ^ (M + 1) / ((M + 1).factorial : K) := by
      have hMf : (((M + 1).factorial : K)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsum_alt :
          ((M + 1).factorial : K) *
            (∑ i ∈ Finset.Icc 1 (M + 1),
              (-1 : K) ^ (i - 1) / (((M + 2 - i).factorial : K) * ((i - 1).factorial : K))) =
          ∑ j ∈ Finset.range (M + 1), (-1 : K) ^ j * (((M + 1).choose j : K)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          omega
        · intro j _
          omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          have hsub : M + 2 - i = M + 1 - (i - 1) := by omega
          rw [hsub]
          have hch := Nat.choose_mul_factorial_mul_factorial (n := M + 1) (k := i - 1) (by omega)
          have hchK :
              (((M + 1).choose (i - 1) : K) * (((i - 1).factorial : K)) *
                (((M + 1 - (i - 1)).factorial : K))) =
              (((M + 1).factorial : K)) := by
            simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hch
          have hf1 : (((M + 1 - (i - 1)).factorial : K)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : (((i - 1).factorial : K)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [← hchK]
          field_simp
      have hzero := alt_sum_range_choose_eq_zero (R := K) (n := M + 1) (by omega)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hzero
      have hsum_val :
          (∑ j ∈ Finset.range (M + 1), (-1 : K) ^ j * (((M + 1).choose j : K))) =
          -((-1 : K) ^ (M + 1)) := by
        linear_combination hzero
      rw [hsum_val] at hsum_alt
      field_simp
      linear_combination -hsum_alt
    have htop_simp :
        (-1 : K) ^ (M + 2 - 1) /
          (((M + 2 - (M + 2)).factorial : K) * (((M + 2 - 1).factorial : K)) *
            (((M + 2 : ℕ) : K) - s)) =
        ((-1 : K) ^ (M + 1) / ((M + 1).factorial : K)) * (1 / (((M + 2 : ℕ) : K) - s)) := by
      have hs1 : M + 2 - 1 = M + 1 := by omega
      have hs2 : M + 2 - (M + 2) = 0 := by omega
      rw [hs1, hs2]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      field_simp
    rw [htop_simp]
    linear_combination hcoeff * (1 / (((M + 2 : ℕ) : K) - s))

/-- Partial fraction decomposition of the reciprocal rising linear product
$\frac{1}{\prod_{i=1}^{n-N+1} (i - s)}$ over any field $K$ of characteristic zero for $N \le n$
and $s \notin \{1, 2, \dots, n - N + 1\}$. -/
theorem partial_fraction_prod_sub {K : Type*} [Field K] [CharZero K]
    (N n : ℕ) (hNn : N ≤ n) (s : K)
    (hs : ∀ i ∈ Finset.Icc 1 (n - N + 1), s ≠ (i : K)) :
    1 / (∏ i ∈ Finset.Icc 1 (n - N + 1), ((i : K) - s)) =
      ∑ i ∈ Finset.Icc 1 (n - N + 1),
        (-1 : K) ^ (i - 1) /
          (((n - N + 1 - i).factorial : K) * ((i - 1).factorial : K) * ((i : K) - s)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hNn
  rw [Nat.add_sub_cancel_left] at hs ⊢
  exact partial_fraction_prod_sub_aux M s hs

/-- Core vanishing identity for the signed binomial kernel on $M + 1 \le d$. -/
private lemma alt_sum_choose_mul_pred_choose {R : Type*} [CommRing R] (M d : ℕ)
    (hMd : M + 1 ≤ d) :
    (-1 : R) ^ d +
      ∑ j ∈ Finset.Icc (M + 1) d,
        (d.choose j : R) * (-1 : R) ^ (d - j) * (-1 : R) ^ M * ((j - 1).choose M : R) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hMd
  induction t with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel, mul_one, pow_succ]
    ring
  | succ t ih =>
    set d := M + 1 + t
    have hd_succ : M + 1 + (t + 1) = d + 1 := by omega
    rw [hd_succ]
    have hsplit :
        ∑ j ∈ Finset.Icc (M + 1) (d + 1),
          ((d + 1).choose j : R) * (-1 : R) ^ (d + 1 - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R) =
        (∑ j ∈ Finset.Icc (M + 1) (d + 1),
          (d.choose j : R) * (-1 : R) ^ (d + 1 - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R)) +
        (∑ j ∈ Finset.Icc (M + 1) (d + 1),
          (d.choose (j - 1) : R) * (-1 : R) ^ (d + 1 - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
      have hs : s + 1 - 1 = s := by omega
      rw [hs, Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hpart1 :
        (-1 : R) ^ (d + 1) +
          ∑ j ∈ Finset.Icc (M + 1) (d + 1),
            (d.choose j : R) * (-1 : R) ^ (d + 1 - j) *
              (-1 : R) ^ M * ((j - 1).choose M : R) = 0 := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      have hneg :
          ∑ j ∈ Finset.Icc (M + 1) d,
            (d.choose j : R) * (-1 : R) ^ (d + 1 - j) *
              (-1 : R) ^ M * ((j - 1).choose M : R) =
          -(∑ j ∈ Finset.Icc (M + 1) d,
            (d.choose j : R) * (-1 : R) ^ (d - j) *
              (-1 : R) ^ M * ((j - 1).choose M : R)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hsub : d + 1 - j = (d - j) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hneg, pow_succ]
      linear_combination -(ih (by omega))
    have hpart2 :
        ∑ j ∈ Finset.Icc (M + 1) (d + 1),
          (d.choose (j - 1) : R) * (-1 : R) ^ (d + 1 - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R) = 0 := by
      have hbij :
          ∑ j ∈ Finset.Icc (M + 1) (d + 1),
            (d.choose (j - 1) : R) * (-1 : R) ^ (d + 1 - j) *
              (-1 : R) ^ M * ((j - 1).choose M : R) =
          ((-1 : R) ^ M * (-1 : R) ^ (d - M)) *
            ∑ s ∈ Finset.Icc M ((M + t) + 1),
              (-1 : R) ^ (s - M) * (s.choose M : R) * (((M + t) + 1).choose s : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun j => j - 1) (fun s => s + 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj ⊢
          omega
        · intro s hs
          rw [Finset.mem_Icc] at hs ⊢
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          omega
        · intro s _
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hd_eq : (M + t) + 1 = d := by omega
          have hsub : d + 1 - j = d - (j - 1) := by omega
          rw [hd_eq, hsub, neg_one_pow_sub_split (s := M) (by omega) (by omega)]
          ring
      rw [hbij, alt_sum_choose_mul_choose_eq_zero (M + t) M (by omega), mul_zero]
    rw [hsplit]
    linear_combination hpart1 + hpart2

/-- Over any commutative ring $R$ and integers $\ell \le N$ and $N + 1 \le n$, the signed binomial
kernel $\binom{n}{\ell} (-1)^{n-\ell} + \sum_{i=N+1}^n \binom{n}{i} (-1)^{n-i} (-1)^{N-\ell}
\binom{i}{\ell} \binom{i-\ell-1}{N-\ell}$ vanishes identically. -/
theorem order_bound_vanish_coeff {R : Type*} [CommRing R]
    (N n ℓ : ℕ) (hℓ : ℓ ≤ N) (hn : N + 1 ≤ n) :
    (n.choose ℓ : R) * (-1 : R) ^ (n - ℓ) +
      ∑ i ∈ Finset.Icc (N + 1) n,
        (n.choose i : R) * (-1 : R) ^ (n - i) * (-1 : R) ^ (N - ℓ) *
          (i.choose ℓ : R) * ((i - ℓ - 1).choose (N - ℓ) : R) = 0 := by
  have hMd : (N - ℓ) + 1 ≤ n - ℓ := by omega
  have hbij :
      ∑ i ∈ Finset.Icc (N + 1) n,
        (n.choose i : R) * (-1 : R) ^ (n - i) * (-1 : R) ^ (N - ℓ) *
          (i.choose ℓ : R) * ((i - ℓ - 1).choose (N - ℓ) : R) =
      (n.choose ℓ : R) *
        ∑ j ∈ Finset.Icc ((N - ℓ) + 1) (n - ℓ),
          ((n - ℓ).choose j : R) * (-1 : R) ^ (n - ℓ - j) *
            (-1 : R) ^ (N - ℓ) * ((j - 1).choose (N - ℓ) : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun i => i - ℓ) (fun j => ℓ + j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro j _
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hmul : n.choose i * i.choose ℓ = n.choose ℓ * (n - ℓ).choose (i - ℓ) :=
        Nat.choose_mul (by omega)
      have hmulR :
          (n.choose i : R) * (i.choose ℓ : R) =
            (n.choose ℓ : R) * ((n - ℓ).choose (i - ℓ) : R) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hmul
      have hsub : n - ℓ - (i - ℓ) = n - i := by omega
      rw [hsub]
      calc
        (n.choose i : R) * (-1 : R) ^ (n - i) * (-1 : R) ^ (N - ℓ) *
            (i.choose ℓ : R) * ((i - ℓ - 1).choose (N - ℓ) : R) =
          ((n.choose i : R) * (i.choose ℓ : R)) *
            ((-1 : R) ^ (n - i) * (-1 : R) ^ (N - ℓ) * ((i - ℓ - 1).choose (N - ℓ) : R)) := by
            ring
        _ = (n.choose ℓ : R) *
            (((n - ℓ).choose (i - ℓ) : R) * (-1 : R) ^ (n - i) *
              (-1 : R) ^ (N - ℓ) * ((i - ℓ - 1).choose (N - ℓ) : R)) := by
            rw [hmulR]
            ring
  rw [hbij, ← mul_add, alt_sum_choose_mul_pred_choose (N - ℓ) (n - ℓ) hMd, mul_zero]

/-- Over any commutative ring $R$ and integers $\ell \le N$ and $N + 1 \le n$, the inductive
finite-order recurrence kernel satisfies
$\binom{n+1}{\ell} (-1)^{n-\ell} + \sum_{i=N+1}^n \binom{n+1}{i} (-1)^{N-\ell+n-i}
\binom{i}{\ell} \binom{i-\ell-1}{N-\ell} = (-1)^{N-\ell} \binom{n+1}{\ell} \binom{n-\ell}{N-\ell}$.
-/
theorem order_bound_step_coeff {R : Type*} [CommRing R]
    (N n ℓ : ℕ) (hℓ : ℓ ≤ N) (hn : N + 1 ≤ n) :
    ((n + 1).choose ℓ : R) * (-1 : R) ^ (n - ℓ) +
      ∑ i ∈ Finset.Icc (N + 1) n,
        ((n + 1).choose i : R) * (-1 : R) ^ (N - ℓ + n - i) *
          (i.choose ℓ : R) * ((i - ℓ - 1).choose (N - ℓ) : R) =
      (-1 : R) ^ (N - ℓ) * ((n + 1).choose ℓ : R) * ((n - ℓ).choose (N - ℓ) : R) := by
  set M := N - ℓ
  set d := n - ℓ
  have hMd : M + 1 ≤ d := by omega
  have hbij :
      ∑ i ∈ Finset.Icc (N + 1) n,
        ((n + 1).choose i : R) * (-1 : R) ^ (M + n - i) *
          (i.choose ℓ : R) * ((i - ℓ - 1).choose M : R) =
      ((n + 1).choose ℓ : R) *
        ∑ j ∈ Finset.Icc (M + 1) d,
          ((d + 1).choose j : R) * (-1 : R) ^ (d - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun i => i - ℓ) (fun j => ℓ + j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro j _
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hmul : (n + 1).choose i * i.choose ℓ = (n + 1).choose ℓ * (n + 1 - ℓ).choose (i - ℓ) :=
        Nat.choose_mul (by omega)
      have hd1 : n + 1 - ℓ = d + 1 := by omega
      rw [hd1] at hmul
      have hmulR :
          ((n + 1).choose i : R) * (i.choose ℓ : R) =
            ((n + 1).choose ℓ : R) * ((d + 1).choose (i - ℓ) : R) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hmul
      have hexp : M + n - i = M + (d - (i - ℓ)) := by omega
      rw [hexp, pow_add]
      calc
        ((n + 1).choose i : R) * ((-1 : R) ^ M * (-1 : R) ^ (d - (i - ℓ))) *
            (i.choose ℓ : R) * ((i - ℓ - 1).choose M : R) =
          (((n + 1).choose i : R) * (i.choose ℓ : R)) *
            ((-1 : R) ^ (d - (i - ℓ)) * (-1 : R) ^ M * ((i - ℓ - 1).choose M : R)) := by
            ring
        _ = ((n + 1).choose ℓ : R) *
            (((d + 1).choose (i - ℓ) : R) * (-1 : R) ^ (d - (i - ℓ)) *
              (-1 : R) ^ M * ((i - ℓ - 1).choose M : R)) := by
            rw [hmulR]
            ring
  have hcore :
      (-1 : R) ^ d +
        ∑ j ∈ Finset.Icc (M + 1) d,
          ((d + 1).choose j : R) * (-1 : R) ^ (d - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R) =
      (-1 : R) ^ M * (d.choose M : R) := by
    have hsplit :
        ∑ j ∈ Finset.Icc (M + 1) d,
          ((d + 1).choose j : R) * (-1 : R) ^ (d - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R) =
        (∑ j ∈ Finset.Icc (M + 1) d,
          (d.choose j : R) * (-1 : R) ^ (d - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R)) +
        (∑ j ∈ Finset.Icc (M + 1) d,
          (d.choose (j - 1) : R) * (-1 : R) ^ (d - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
      have hs : s + 1 - 1 = s := by omega
      rw [hs, Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hvan := alt_sum_choose_mul_pred_choose (R := R) M d hMd
    have hd_pos : (d - 1) + 1 = d := by omega
    have hMd1 : M ≤ d - 1 := by omega
    have hpart2 :
        ∑ j ∈ Finset.Icc (M + 1) d,
          (d.choose (j - 1) : R) * (-1 : R) ^ (d - j) *
            (-1 : R) ^ M * ((j - 1).choose M : R) =
        ((-1 : R) ^ M * (-1 : R) ^ (d - 1 - M)) *
          ∑ s ∈ Finset.Icc M (d - 1),
            (((d - 1) + 1).choose s : R) * (s.choose M : R) * (-1 : R) ^ (s - M) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun j => j - 1) (fun s => s + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro s hs
        rw [Finset.mem_Icc] at hs ⊢
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        omega
      · intro s _
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hsub : d - j = (d - 1) - (j - 1) := by omega
        rw [hd_pos, hsub, neg_one_pow_sub_split (s := M) (by omega) (by omega)]
        ring
    rw [hsplit, hpart2, alt_sum_choose_mul_choose_Icc (d - 1) M hMd1, hd_pos]
    have hpow : (-1 : R) ^ (d - 1 - M) * (-1 : R) ^ (d - M) = -1 := by
      have hexp : (d - 1 - M) + (d - M) = 2 * (d - 1 - M) + 1 := by omega
      rw [← pow_add, hexp, pow_succ, pow_mul]
      simp
    have hrhs :
        ((-1 : R) ^ M * (-1 : R) ^ (d - 1 - M)) * (-((d.choose M : R) * (-1 : R) ^ (d - M))) =
        (-1 : R) ^ M * (d.choose M : R) := by
      calc
        ((-1 : R) ^ M * (-1 : R) ^ (d - 1 - M)) * (-((d.choose M : R) * (-1 : R) ^ (d - M))) =
            -((-1 : R) ^ M * (d.choose M : R) *
              ((-1 : R) ^ (d - 1 - M) * (-1 : R) ^ (d - M))) := by ring
        _ = (-1 : R) ^ M * (d.choose M : R) := by
            rw [hpow]
            ring
    rw [hrhs]
    linear_combination hvan
  calc
    ((n + 1).choose ℓ : R) * (-1 : R) ^ d +
        ∑ i ∈ Finset.Icc (N + 1) n,
          ((n + 1).choose i : R) * (-1 : R) ^ (M + n - i) *
            (i.choose ℓ : R) * ((i - ℓ - 1).choose M : R) =
        ((n + 1).choose ℓ : R) *
          ((-1 : R) ^ d +
            ∑ j ∈ Finset.Icc (M + 1) d,
              ((d + 1).choose j : R) * (-1 : R) ^ (d - j) *
                (-1 : R) ^ M * ((j - 1).choose M : R)) := by
      rw [hbij, mul_add]
    _ = ((n + 1).choose ℓ : R) * ((-1 : R) ^ M * (d.choose M : R)) := by rw [hcore]
    _ = (-1 : R) ^ M * ((n + 1).choose ℓ : R) * (d.choose M : R) := by ring

end Papers.arxiv_2410_07449
