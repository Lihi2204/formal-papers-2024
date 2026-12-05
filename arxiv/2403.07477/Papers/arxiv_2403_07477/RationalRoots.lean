module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2403_07477.Basic

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Data.Nat.Digits

/-!
# Rational Roots of $m$-ary Partition Polynomials

This module formalizes the rational-root and $t = -1$ evaluation results from Section 3 of
Błażej Żmija, "$M$-ary partition polynomials" (`arXiv:2403.07477`), including the exact order of
$0$ as a root of $p_m(n, t)$, the restriction of rational roots to $\{-1, 0\}$, and the explicit
formula for $p_m(n, -1) = e_m(n) - o_m(n) \in \{-1, 0, 1\}$ when $m$ is even.

## Main declarations

- `Papers.«arxiv-2403.07477».natTrailingDegree_mryPoly`,
  `Papers.«arxiv-2403.07477».rootMultiplicity_zero_mryPoly`,
  `Papers.«arxiv-2403.07477».trailingCoeff_mryPoly`: the exact order of $0$ as a root of
  $p_m(n, t)$ equals `(Nat.digits m n).sum`, and the trailing coefficient is $1$.
- `Papers.«arxiv-2403.07477».mryPartCount_eq_zero_of_lt_sum_digits`,
  `Papers.«arxiv-2403.07477».mryPartCount_sum_digits`,
  `Papers.«arxiv-2403.07477».X_pow_sum_digits_dvd_mryPoly`: vanishing below the digit sum,
  uniqueness at `(Nat.digits m n).sum`, and divisibility by $t^{s_m(n)}$.
- `Papers.«arxiv-2403.07477».rational_root_mryPoly`: every rational root of $p_m(n, t)$ lies in
  $\{-1, 0\}$.
- `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_of_even`,
  `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_of_even_digits`,
  `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_mem_of_even`,
  `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_eq_zero_iff_of_even`,
  `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_eq_zero_iff_of_even_digits`: for even $m$,
  explicit formula and vanishing criterion for $p_m(n, -1) \in \{-1, 0, 1\}$.
- `Papers.«arxiv-2403.07477».mryEvenPartTotal`, `Papers.«arxiv-2403.07477».mryOddPartTotal`,
  `Papers.«arxiv-2403.07477».mryPoly_eval_neg_one_eq_even_sub_odd`,
  `Papers.«arxiv-2403.07477».mryEvenPartTotal_sub_odd_of_even`,
  `Papers.«arxiv-2403.07477».mryEvenPartTotal_sub_odd_of_even_digits`,
  `Papers.«arxiv-2403.07477».abs_mryEvenPartTotal_sub_odd_le_one_of_even`: interpretation of
  $p_m(n, -1)$ as $e_m(n) - o_m(n)$ and its bound $|e_m(n) - o_m(n)| \le 1$ for even $m$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`), Section 3 (`\label{SectionRationalRoots}`):

- `\label{LemRationalRoots}`: `rational_root_mryPoly`.
- `\label{ThmRootsPm}`: `natTrailingDegree_mryPoly`, `rootMultiplicity_zero_mryPoly`,
  `trailingCoeff_mryPoly`, `mryPartCount_eq_zero_of_lt_sum_digits`, `mryPartCount_sum_digits`,
  `X_pow_sum_digits_dvd_mryPoly`.
- `\label{Thmmarypoly-1}`: `mryPoly_eval_neg_one_of_even`,
  `mryPoly_eval_neg_one_of_even_digits`, `mryPoly_eval_neg_one_mem_of_even`,
  `mryPoly_eval_neg_one_eq_zero_iff_of_even`, `mryPoly_eval_neg_one_eq_zero_iff_of_even_digits`.
- `\label{CorDiffEvenOdd}`: `mryEvenPartTotal`, `mryOddPartTotal`,
  `mryPoly_eval_neg_one_eq_even_sub_odd`, `mryEvenPartTotal_sub_odd_of_even`,
  `mryEvenPartTotal_sub_odd_of_even_digits`, `abs_mryEvenPartTotal_sub_odd_le_one_of_even`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_07477

/-! ### Sum of Base-$m$ Digits and Order of $0$ as a Root -/

/-- Incrementing $k$ increases the base-$m$ digit sum by at most $1$. -/
theorem sum_digits_succ_le (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    (Nat.digits m (k + 1)).sum ≤ (Nat.digits m k).sum + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hdvd : m ∣ k + 1
    · obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
      have hqlt : q - 1 < k := by have : 2 * q ≤ m * q := Nat.mul_le_mul_right q hm; omega
      have hmq : m * q = m * (q - 1) + m := by
        calc m * q = m * (q - 1 + 1) := by congr 1; omega
          _ = m * (q - 1) + m := Nat.mul_succ m (q - 1)
      have h1 : (Nat.digits m (k + 1)).sum = (Nat.digits m q).sum := by
        rw [hq, ← zero_add (m * q), Nat.sum_digits_add_mul (by omega), zero_add]
      have h2 : (Nat.digits m k).sum = (m - 1) + (Nat.digits m (q - 1)).sum := by
        rw [show k = (m - 1) + m * (q - 1) by omega, Nat.sum_digits_add_mul (by omega)]
      have hih := ih (q - 1) hqlt
      rw [h1, show q = (q - 1) + 1 by omega, h2]
      omega
    · have hmod_lt : k % m + 1 < m := by
        have hlt : k % m < m := Nat.mod_lt k (by omega)
        by_contra hge
        apply hdvd
        refine ⟨k / m + 1, ?_⟩
        have hdm := Nat.div_add_mod k m
        rw [Nat.mul_add, mul_one]
        omega
      have hdm := Nat.div_add_mod k m
      rw [show k + 1 = (k % m + 1) + m * (k / m) by omega, Nat.sum_digits_add_mul hmod_lt]
      conv_rhs =>
        rw [show k = k % m + m * (k / m) by omega,
          Nat.sum_digits_add_mul (Nat.mod_lt k (by omega))]
      omega

private theorem sum_digits_lt_succ_mul_sub_one (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.digits m n).sum < 1 + (Nat.digits m (m * n - 1)).sum := by
  have hmq : m * n = m * (n - 1) + m := by
    calc m * n = m * (n - 1 + 1) := by congr 1; omega
      _ = m * (n - 1) + m := Nat.mul_succ m (n - 1)
  rw [show m * n - 1 = (m - 1) + m * (n - 1) by omega, Nat.sum_digits_add_mul (by omega)]
  have hle := sum_digits_succ_le m hm (n - 1)
  rw [show n - 1 + 1 = n by omega] at hle
  omega

private theorem natTrailingDegree_add_eq_right_of_lt {f g : Polynomial ℤ} (hg : g ≠ 0)
    (hlt : g.natTrailingDegree < f.natTrailingDegree) :
    (f + g).natTrailingDegree = g.natTrailingDegree ∧
      (f + g).trailingCoeff = g.trailingCoeff := by
  set d := g.natTrailingDegree
  have hcoeff_lt : ∀ k < d, (f + g).coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans hlt),
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk, add_zero]
  have hcoeff_d : (f + g).coeff d = g.trailingCoeff := by
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_add]
    rfl
  have hne : f + g ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hcoeff_d
    exact Polynomial.trailingCoeff_ne_zero.mpr hg hcoeff_d.symm
  have hdeg : (f + g).natTrailingDegree = d := le_antisymm
    (Polynomial.natTrailingDegree_le_of_ne_zero (by
      rw [hcoeff_d]; exact Polynomial.trailingCoeff_ne_zero.mpr hg))
    (Polynomial.le_natTrailingDegree hne hcoeff_lt)
  exact ⟨hdeg, by rw [Polynomial.trailingCoeff, hdeg, hcoeff_d]⟩

private theorem natTrailingDegree_and_trailingCoeff_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (mryPoly m hm n).natTrailingDegree = (Nat.digits m n).sum ∧
      (mryPoly m hm n).trailingCoeff = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [mryPoly_zero, Nat.digits_zero, List.sum_nil, Polynomial.trailingCoeff,
        Polynomial.natTrailingDegree_one, AddMonoidAlgebra.coeff_one_zero]
      exact ⟨rfl, rfl⟩
    | succ k =>
      by_cases hdvd : m ∣ k + 1
      · obtain ⟨q, hq⟩ := hdvd
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
        obtain ⟨ih_prev_deg, _⟩ := ih (m * q - 1) (by omega)
        obtain ⟨ih_q_deg, ih_q_coeff⟩ := ih q (by nlinarith)
        have hX_deg : (Polynomial.X * mryPoly m hm (m * q - 1)).natTrailingDegree =
            1 + (Nat.digits m (m * q - 1)).sum := by
          rw [mul_comm, ← pow_one (Polynomial.X : Polynomial ℤ),
            Polynomial.natTrailingDegree_mul_X_pow (mryPoly_ne_zero m hm _) 1,
            ih_prev_deg, add_comm]
        have hlt_deg : (mryPoly m hm q).natTrailingDegree <
            (Polynomial.X * mryPoly m hm (m * q - 1)).natTrailingDegree := by
          rw [hX_deg, ih_q_deg]
          exact sum_digits_lt_succ_mul_sub_one m hm hq1
        have hadd := natTrailingDegree_add_eq_right_of_lt (mryPoly_ne_zero m hm q) hlt_deg
        have hsum_eq : (Nat.digits m (m * q)).sum = (Nat.digits m q).sum := by
          rw [← zero_add (m * q), Nat.sum_digits_add_mul (by omega), zero_add]
        rw [hq, mryPoly_mul m hm hq1]
        exact ⟨hadd.1.trans (ih_q_deg.trans hsum_eq.symm), hadd.2.trans ih_q_coeff⟩
      · obtain ⟨ih_deg, ih_coeff⟩ := ih k (Nat.lt_succ_self k)
        have hX_deg : (Polynomial.X * mryPoly m hm k).natTrailingDegree =
            (mryPoly m hm k).natTrailingDegree + 1 := by
          rw [mul_comm, ← pow_one (Polynomial.X : Polynomial ℤ),
            Polynomial.natTrailingDegree_mul_X_pow (mryPoly_ne_zero m hm k) 1]
        have hX_coeff : (Polynomial.X * mryPoly m hm k).trailingCoeff =
            (mryPoly m hm k).trailingCoeff := by
          rw [Polynomial.trailingCoeff, hX_deg, Polynomial.coeff_X_mul]; rfl
        have hmod_pos : 1 ≤ (k + 1) % m := by
          by_contra h0; exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
        have hdm := Nat.div_add_mod (k + 1) m
        have hsum_succ : (Nat.digits m (k + 1)).sum = (Nat.digits m k).sum + 1 := by
          have hlt1 : (k + 1) % m < m := Nat.mod_lt (k + 1) (by omega)
          conv_lhs =>
            rw [show k + 1 = (k + 1) % m + m * ((k + 1) / m) by omega,
              Nat.sum_digits_add_mul hlt1]
          conv_rhs =>
            rw [show k = ((k + 1) % m - 1) + m * ((k + 1) / m) by omega,
              Nat.sum_digits_add_mul (by omega : (k + 1) % m - 1 < m)]
          omega
        rw [mryPoly_succ_of_not_dvd m hm hdvd]
        exact ⟨hX_deg.trans (by rw [ih_deg, hsum_succ]), hX_coeff.trans ih_coeff⟩

/-- The trailing degree of $p_m(n, t)$ equals the sum of the base-$m$ digits of $n$. -/
@[simp]
theorem natTrailingDegree_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (mryPoly m hm n).natTrailingDegree = (Nat.digits m n).sum :=
  (natTrailingDegree_and_trailingCoeff_mryPoly m hm n).1

/-- The trailing coefficient of every $m$-ary partition polynomial $p_m(n, t)$ is $1$. -/
@[simp]
theorem trailingCoeff_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (mryPoly m hm n).trailingCoeff = 1 :=
  (natTrailingDegree_and_trailingCoeff_mryPoly m hm n).2

/-- The multiplicity of $0$ as a root of $p_m(n, t)$ equals the sum of the base-$m$ digits
of $n$. -/
@[simp]
theorem rootMultiplicity_zero_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (mryPoly m hm n).rootMultiplicity 0 = (Nat.digits m n).sum := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_mryPoly]

/-- No $m$-ary partition of $n$ has strictly fewer than `(Nat.digits m n).sum` parts. -/
theorem mryPartCount_eq_zero_of_lt_sum_digits (m : ℕ) (hm : 2 ≤ m) {j n : ℕ}
    (hj : j < (Nat.digits m n).sum) : mryPartCount m hm j n = 0 := by
  have hcoeff : (mryPoly m hm n).coeff j = 0 :=
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by rwa [natTrailingDegree_mryPoly])
  rw [coeff_mryPoly] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- There is a unique $m$-ary partition of $n$ with exactly `(Nat.digits m n).sum` parts. -/
@[simp]
theorem mryPartCount_sum_digits (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryPartCount m hm (Nat.digits m n).sum n = 1 := by
  have hcoeff : (mryPoly m hm n).coeff (Nat.digits m n).sum = 1 := by
    rw [← natTrailingDegree_mryPoly m hm n]
    exact trailingCoeff_mryPoly m hm n
  rw [coeff_mryPoly] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- For every $n \in \mathbb{N}$, $t^{s_m(n)}$ divides $p_m(n, t)$ in $\mathbb{Z}[t]$. -/
theorem X_pow_sum_digits_dvd_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    Polynomial.X ^ (Nat.digits m n).sum ∣ mryPoly m hm n := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [coeff_mryPoly, mryPartCount_eq_zero_of_lt_sum_digits m hm hd, Nat.cast_zero]

/-! ### Rational Roots of $m$-ary Partition Polynomials -/

/-- Every nonnegative integer $n$ admits at least one $m$-ary partition ($b_m(n) \ge 1$). -/
theorem one_le_mryPartTotal (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    1 ≤ mryPartTotal m hm n := by
  rw [mryPartTotal_def, maryPartTotal_eq_sum_maryPartCount]
  have hle : maryPartCount (MarySeq.const m hm) n n ≤
      ∑ j ∈ Finset.range (n + 1), maryPartCount (MarySeq.const m hm) j n :=
    Finset.single_le_sum (f := fun j ↦ maryPartCount (MarySeq.const m hm) j n)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [← mryPartCount_def] at hle
  exact (by simp : 1 ≤ mryPartCount m hm n n).trans hle

/-- Every rational root of $p_m(n, t)$ is either $-1$ or $0$. -/
theorem rational_root_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) {r : ℚ}
    (hr : Polynomial.aeval r (mryPoly m hm n) = 0) : r = -1 ∨ r = 0 := by
  by_cases hr0 : r = 0
  · exact Or.inr hr0
  left
  obtain ⟨q, hq⟩ := X_pow_sum_digits_dvd_mryPoly m hm n
  set s := (Nat.digits m n).sum
  have hqr : Polynomial.aeval r q = 0 := by
    have hmul : Polynomial.aeval r (Polynomial.X ^ s * q) = 0 := by rwa [← hq]
    rw [map_mul, map_pow, Polynomial.aeval_X] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero s hr0)
  have hq_monic : q.Monic := by
    have hm_lead := (monic_mryPoly m hm n).leadingCoeff
    rw [hq, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow s).leadingCoeff, one_mul]
      at hm_lead
    exact hm_lead
  have hq0 : q.coeff 0 = 1 := by
    have hmul := Polynomial.coeff_X_pow_mul q s 0
    rw [zero_add, ← hq, coeff_mryPoly, mryPartCount_sum_digits, Nat.cast_one] at hmul
    exact hmul.symm
  obtain ⟨r', hr_eq, hr_dvd⟩ := exists_integer_of_is_root_of_monic hq_monic hqr
  rw [hq0] at hr_dvd
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hr_dvd) with rfl | rfl
  · exfalso
    rw [show r = 1 by simpa using hr_eq] at hr
    have heval : Polynomial.aeval (1 : ℚ) (mryPoly m hm n) =
        ((mryPartTotal m hm n : ℤ) : ℚ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        show (1 : ℚ) = algebraMap ℤ ℚ 1 by simp, Polynomial.eval_map, Polynomial.eval₂_hom,
        mryPoly_eval_one]
      simp
    rw [heval, Int.cast_eq_zero, Nat.cast_eq_zero] at hr
    have hpos := one_le_mryPartTotal m hm n
    omega
  · simpa using hr_eq

/-! ### Even $m$: Exact Formula at $t = -1$ -/

private theorem sum_range_even_neg_one_pow {m : ℕ} (hm : Even m) :
    ∑ j ∈ Finset.range m, (-1 : ℤ) ^ j = 0 := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + (k + 1) = (k + k) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_add]

private theorem sum_range_succ_neg_one_pow (a : ℕ) :
    ∑ j ∈ Finset.range (a + 1), (-1 : ℤ) ^ j = (1 + (-1 : ℤ) ^ a) / 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd a with ha | ha <;>
      rw [ha.neg_one_pow, ha.add_one.neg_one_pow] <;> norm_num

/-- Evaluating $p_m(m q + r, -1)$ for $r < m$ multiplies $p_m(m q, -1)$ by $(-1)^r$. -/
theorem eval_neg_one_mul_add_eq {m : ℕ} (hm : 2 ≤ m) (q : ℕ) {r : ℕ} (hr : r < m) :
    (mryPoly m hm (m * q + r)).eval (-1) = (-1 : ℤ) ^ r * (mryPoly m hm (m * q)).eval (-1) := by
  rw [mryPoly_mul_add_eq_pow_mul m hm q hr, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]

private theorem eval_neg_one_mul_eq_sum {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (q : ℕ) :
    (mryPoly m hm (m * q)).eval (-1) =
      ∑ l ∈ Finset.range (q + 1), (mryPoly m hm l).eval (-1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mryPoly_mul_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, heven.neg_one_pow, one_mul, ih, ← Finset.sum_range_succ]

private theorem eval_neg_one_mul_eq_prod {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (q : ℕ) :
    (mryPoly m hm (m * q)).eval (-1) =
      ((Nat.digits m q).map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)).prod := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    cases q with
    | zero => simp
    | succ q =>
      set n := q + 1
      have hdiv_lt : n / m < n := Nat.div_lt_self (Nat.succ_pos q) (by omega)
      have hdm := Nat.div_add_mod n m
      have hblocks : ∑ l ∈ Finset.range (m * (n / m)), (mryPoly m hm l).eval (-1) = 0 := by
        induction n / m with
        | zero => simp
        | succ t iht =>
          rw [Nat.mul_succ, Finset.sum_range_add, iht, zero_add]
          have hblock :
              ∑ j ∈ Finset.range m, (mryPoly m hm (m * t + j)).eval (-1) =
                (∑ j ∈ Finset.range m, (-1 : ℤ) ^ j) * (mryPoly m hm (m * t)).eval (-1) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j hj ↦
              eval_neg_one_mul_add_eq hm t (Finset.mem_range.mp hj)
          rw [hblock, sum_range_even_neg_one_pow heven, zero_mul]
      have htail :
          ∑ j ∈ Finset.range (n % m + 1), (mryPoly m hm (m * (n / m) + j)).eval (-1) =
            ((1 + (-1 : ℤ) ^ (n % m)) / 2) * (mryPoly m hm (m * (n / m))).eval (-1) := by
        have hcongr :
            ∑ j ∈ Finset.range (n % m + 1), (mryPoly m hm (m * (n / m) + j)).eval (-1) =
              (∑ j ∈ Finset.range (n % m + 1), (-1 : ℤ) ^ j) *
                (mryPoly m hm (m * (n / m))).eval (-1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ eval_neg_one_mul_add_eq hm (n / m) ?_
          exact (Finset.mem_range.mp hj).trans_le (Nat.mod_lt n (by omega))
        rw [hcongr, sum_range_succ_neg_one_pow]
      rw [eval_neg_one_mul_eq_sum hm heven n, show n + 1 = m * (n / m) + (n % m + 1) by omega,
        Finset.sum_range_add, hblocks, zero_add, htail, ih (n / m) hdiv_lt,
        Nat.digits_def' (by omega : 1 < m) (Nat.succ_pos q), List.map_cons, List.prod_cons]

/-- For even $m \ge 2$, $p_m(n, -1) = (-1)^{n \bmod m} \prod_{j=1}^k \frac{1 + (-1)^{a_j}}{2}$,
where `[a₁, …, aₖ] = (Nat.digits m n).tail`. -/
theorem mryPoly_eval_neg_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (n : ℕ) :
    (mryPoly m hm n).eval (-1) =
      (-1 : ℤ) ^ (n % m) *
        (((Nat.digits m n).tail.map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)).prod) := by
  have htail : (Nat.digits m n).tail = Nat.digits m (n / m) := by
    cases n with
    | zero => simp
    | succ k => rw [Nat.digits_def' (by omega : 1 < m) (Nat.succ_pos k), List.tail_cons]
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [eval_neg_one_mul_add_eq hm (n / m) (Nat.mod_lt n (by omega)),
    eval_neg_one_mul_eq_prod hm heven (n / m), htail]

private theorem prod_map_digits_sum_range (m k : ℕ) (b : ℕ → ℕ) (hb : ∀ j ≤ k, b j < m) :
    ((Nat.digits m (∑ j ∈ Finset.range (k + 1), b j * m ^ j)).map
        (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)).prod =
      ∏ j ∈ Finset.range (k + 1), (1 + (-1 : ℤ) ^ (b j)) / 2 := by
  have hg0 : (fun d : ℕ ↦ (1 + (-1 : ℤ) ^ d) / 2) 0 = 1 := by norm_num
  induction k generalizing b with
  | zero =>
    have h0 : ∑ j ∈ Finset.range 1, b j * m ^ j = b 0 + m * 0 := by simp
    rw [h0, Nat.prod_map_digits_add_mul hg0 (hb 0 (le_refl 0))]
    simp
  | succ k ih =>
    have hsplit : ∑ j ∈ Finset.range (k + 2), b j * m ^ j =
        b 0 + m * ∑ j ∈ Finset.range (k + 1), b (j + 1) * m ^ j := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    rw [hsplit, Nat.prod_map_digits_add_mul hg0 (hb 0 (Nat.zero_le _)),
      ih (fun j ↦ b (j + 1)) (fun j hj ↦ hb (j + 1) (by omega))]
    conv_rhs => rw [Finset.prod_range_succ', mul_comm]

/-- Base-$m$ expansion form of $p_m(n, -1)$ for even $m \ge 2$: if $n = \sum_{j=0}^k a_j m^j$
with $a_j < m$, then $p_m(n, -1) = (-1)^{a_0} \prod_{j=1}^k \frac{1 + (-1)^{a_j}}{2}$. -/
theorem mryPoly_eval_neg_one_of_even_digits {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {k : ℕ}
    {a : ℕ → ℕ} (ha : ∀ j ≤ k, a j < m) :
    (mryPoly m hm (∑ j ∈ Finset.range (k + 1), a j * m ^ j)).eval (-1) =
      (-1 : ℤ) ^ (a 0) * ∏ j ∈ Finset.Icc 1 k, (1 + (-1 : ℤ) ^ (a j)) / 2 := by
  rw [mryPoly_eval_neg_one_of_even hm heven]
  cases k with
  | zero =>
    have h0 : ∑ j ∈ Finset.range 1, a j * m ^ j = a 0 := by simp
    rw [h0, Nat.mod_eq_of_lt (ha 0 le_rfl)]
    rcases eq_or_ne (a 0) 0 with h0' | h0'
    · simp [h0']
    · simp [Nat.digits_of_lt m (a 0) h0' (ha 0 le_rfl)]
  | succ k =>
    set y := ∑ j ∈ Finset.range (k + 1), a (j + 1) * m ^ j
    have hsum : ∑ j ∈ Finset.range (k + 2), a j * m ^ j = a 0 + m * y := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    have ha0 : a 0 < m := ha 0 (Nat.zero_le _)
    have hmod : (a 0 + m * y) % m = a 0 := by
      rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha0]
    have hdiv : (a 0 + m * y) / m = y := by
      rw [add_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt ha0, add_zero]
    have htail : (Nat.digits m (a 0 + m * y)).tail = Nat.digits m y := by
      rcases eq_or_ne (a 0 + m * y) 0 with h0' | h0'
      · have hy0 : y = 0 := by
          by_contra hy
          have : 0 < m * y := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hy)
          omega
        simp [show a 0 = 0 by omega, hy0]
      · rw [Nat.digits_def' (by omega : 1 < m) (Nat.pos_of_ne_zero h0'), List.tail_cons, hdiv]
    have hprod_icc :
        ∏ j ∈ Finset.Icc 1 (k + 1), (1 + (-1 : ℤ) ^ (a j)) / 2 =
          ∏ j ∈ Finset.range (k + 1), (1 + (-1 : ℤ) ^ (a (j + 1))) / 2 := by
      refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro b hb; exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hb; omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
    rw [hsum, hmod, htail,
      prod_map_digits_sum_range m k (fun j ↦ a (j + 1)) (fun j hj ↦ ha (j + 1) (by omega)),
      hprod_icc]

/-- For every natural number $d$, $(1 + (-1)^d) / 2$ equals $1$ if $d$ is even and $0$ if $d$
is odd. -/
theorem half_one_add_neg_one_pow_eq_ite (d : ℕ) :
    (1 + (-1 : ℤ) ^ d) / 2 = if Even d then 1 else 0 := by
  rcases Nat.even_or_odd d with hd | hd
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hd.neg_one_pow]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hd)), hd.neg_one_pow]
    norm_num

private theorem prod_half_one_add_neg_one_pow_mem (L : List ℕ) :
    ((L.map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)).prod) ∈ ({0, 1} : Set ℤ) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [List.map_cons, List.prod_cons, half_one_add_neg_one_pow_eq_ite]
    rcases ih with ih0 | ih1
    · simp [ih0]
    · split_ifs <;> simp [ih1]

/-- For even $m \ge 2$, $p_m(n, -1) \in \{-1, 0, 1\}$. -/
theorem mryPoly_eval_neg_one_mem_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (n : ℕ) :
    (mryPoly m hm n).eval (-1) ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mryPoly_eval_neg_one_of_even hm heven n]
  have hprod := prod_half_one_add_neg_one_pow_mem (Nat.digits m n).tail
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hprod ⊢
  rcases Nat.even_or_odd (n % m) with h0 | h1
  · rw [h0.neg_one_pow, one_mul]; rcases hprod with h | h <;> rw [h] <;> norm_num
  · rw [h1.neg_one_pow]; rcases hprod with h | h <;> rw [h] <;> norm_num

/-- For even $m \ge 2$, $p_m(n, -1) = 0$ if and only if some base-$m$ digit of $n$ beyond the
units digit is odd. -/
theorem mryPoly_eval_neg_one_eq_zero_iff_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (n : ℕ) :
    (mryPoly m hm n).eval (-1) = 0 ↔ ∃ d ∈ (Nat.digits m n).tail, ¬ Even d := by
  rw [mryPoly_eval_neg_one_of_even hm heven n, mul_eq_zero]
  have hpow : (-1 : ℤ) ^ (n % m) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [or_iff_right hpow, List.prod_eq_zero_iff, List.mem_map]
  constructor
  · rintro ⟨d, hd, hval⟩
    refine ⟨d, hd, ?_⟩
    rw [half_one_add_neg_one_pow_eq_ite] at hval
    intro hev; simp [hev] at hval
  · rintro ⟨d, hd, hodd⟩
    exact ⟨d, hd, by rw [half_one_add_neg_one_pow_eq_ite, ite_eq_right_iff.mpr (fun h ↦
      absurd h hodd)]⟩

/-- Base-$m$ expansion vanishing criterion for even $m \ge 2$: $p_m(\sum_{j=0}^k a_j m^j, -1) = 0$
if and only if $2 \nmid a_j$ for some $1 \le j \le k$. -/
theorem mryPoly_eval_neg_one_eq_zero_iff_of_even_digits {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {k : ℕ} {a : ℕ → ℕ} (ha : ∀ j ≤ k, a j < m) :
    (mryPoly m hm (∑ j ∈ Finset.range (k + 1), a j * m ^ j)).eval (-1) = 0 ↔
      ∃ j ∈ Finset.Icc 1 k, ¬ 2 ∣ a j := by
  rw [mryPoly_eval_neg_one_of_even_digits hm heven ha, mul_eq_zero]
  have hpow : (-1 : ℤ) ^ (a 0) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [or_iff_right hpow, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, hval⟩
    refine ⟨j, hj, ?_⟩
    rw [half_one_add_neg_one_pow_eq_ite] at hval
    intro hdvd; simp [even_iff_two_dvd.mpr hdvd] at hval
  · rintro ⟨j, hj, hndvd⟩
    have hne : ¬ Even (a j) := fun hev ↦ hndvd (even_iff_two_dvd.mp hev)
    exact ⟨j, hj, by rw [half_one_add_neg_one_pow_eq_ite, ite_eq_right_iff.mpr (fun h ↦
      absurd h hne)]⟩

/-! ### Even and Odd Part Count Difference -/

/-- The number $e_m(n)$ of $m$-ary partitions of $n$ into an even number of parts. -/
noncomputable def mryEvenPartTotal (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : ℕ :=
  #{p ∈ maryPartitions (MarySeq.const m hm) n | Even p.parts.card}

/-- Definitional unfolding of `mryEvenPartTotal`. -/
theorem mryEvenPartTotal_def (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryEvenPartTotal m hm n =
      #{p ∈ maryPartitions (MarySeq.const m hm) n | Even p.parts.card} := by
  rfl

/-- The number $o_m(n)$ of $m$-ary partitions of $n$ into an odd number of parts. -/
noncomputable def mryOddPartTotal (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : ℕ :=
  #{p ∈ maryPartitions (MarySeq.const m hm) n | Odd p.parts.card}

/-- Definitional unfolding of `mryOddPartTotal`. -/
theorem mryOddPartTotal_def (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryOddPartTotal m hm n =
      #{p ∈ maryPartitions (MarySeq.const m hm) n | Odd p.parts.card} := by
  rfl

private theorem partition_parts_card_le {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have hle : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := fun s hs ↦ by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have hp := hle p.parts fun x hx ↦ p.parts_pos hx
  rwa [p.parts_sum] at hp

/-- Evaluating $p_m(n, t)$ at $t = -1$ gives $e_m(n) - o_m(n)$. -/
theorem mryPoly_eval_neg_one_eq_even_sub_odd (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (mryPoly m hm n).eval (-1) =
      (mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ) := by
  rw [mryPoly_def, maryPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  have hsum_poly :
      ∑ j ∈ Finset.range (n + 1),
          Polynomial.evalRingHom (-1 : ℤ)
            (Polynomial.monomial j (maryPartCount (MarySeq.const m hm) j n : ℤ)) =
        ∑ j ∈ Finset.range (n + 1),
          ∑ p ∈ {p ∈ maryPartitions (MarySeq.const m hm) n | p.parts.card = j},
            (-1 : ℤ) ^ p.parts.card := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, maryPartCount_def]
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_poly, Finset.sum_fiberwise_of_maps_to fun p _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (partition_parts_card_le p))]
  rw [← Finset.sum_filter_add_sum_filter_not (maryPartitions (MarySeq.const m hm) n)
    (fun p : Nat.Partition n ↦ Even p.parts.card)]
  have heven_sum :
      ∑ p ∈ {p ∈ maryPartitions (MarySeq.const m hm) n | Even p.parts.card},
          (-1 : ℤ) ^ p.parts.card =
        (mryEvenPartTotal m hm n : ℤ) := by
    rw [Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one, mryEvenPartTotal_def]
  have hodd_filter :
      {p ∈ maryPartitions (MarySeq.const m hm) n | ¬ Even p.parts.card} =
        {p ∈ maryPartitions (MarySeq.const m hm) n | Odd p.parts.card} := by
    ext p; simp [Nat.not_even_iff_odd]
  have hodd_sum :
      ∑ p ∈ {p ∈ maryPartitions (MarySeq.const m hm) n | ¬ Even p.parts.card},
          (-1 : ℤ) ^ p.parts.card =
        -(mryOddPartTotal m hm n : ℤ) := by
    rw [hodd_filter,
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one, mryOddPartTotal_def]
  rw [heven_sum, hodd_sum, sub_eq_add_neg]

/-- For even $m \ge 2$,
$e_m(n) - o_m(n) = (-1)^{n \bmod m} \prod_{j=1}^k \frac{1 + (-1)^{a_j}}{2}$,
where `[a₁, …, aₖ] = (Nat.digits m n).tail`. -/
theorem mryEvenPartTotal_sub_odd_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (n : ℕ) :
    (mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ) =
      (-1 : ℤ) ^ (n % m) *
        (((Nat.digits m n).tail.map (fun d ↦ (1 + (-1 : ℤ) ^ d) / 2)).prod) := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd, mryPoly_eval_neg_one_of_even hm heven n]

/-- Base-$m$ expansion form of $e_m(n) - o_m(n)$ for even $m \ge 2$: if $n = \sum_{j=0}^k a_j m^j$
with $a_j < m$, then $e_m(n) - o_m(n) = (-1)^{a_0} \prod_{j=1}^k \frac{1 + (-1)^{a_j}}{2}$. -/
theorem mryEvenPartTotal_sub_odd_of_even_digits {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {k : ℕ}
    {a : ℕ → ℕ} (ha : ∀ j ≤ k, a j < m) :
    (mryEvenPartTotal m hm (∑ j ∈ Finset.range (k + 1), a j * m ^ j) : ℤ) -
        (mryOddPartTotal m hm (∑ j ∈ Finset.range (k + 1), a j * m ^ j) : ℤ) =
      (-1 : ℤ) ^ (a 0) * ∏ j ∈ Finset.Icc 1 k, (1 + (-1 : ℤ) ^ (a j)) / 2 := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd, mryPoly_eval_neg_one_of_even_digits hm heven ha]

/-- For even $m \ge 2$, the difference $|e_m(n) - o_m(n)|$ is at most $1$. -/
theorem abs_mryEvenPartTotal_sub_odd_le_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (n : ℕ) :
    |(mryEvenPartTotal m hm n : ℤ) - (mryOddPartTotal m hm n : ℤ)| ≤ 1 := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd]
  have hmem := mryPoly_eval_neg_one_mem_of_even hm heven n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [h]

/-! ### Concrete Non-Vacuity Checks -/

/-- The order of $0$ as a root of $p_2(6, t)$ is $2$. -/
example : (mryPoly 2 le_rfl 6).rootMultiplicity 0 = 2 := by
  rw [rootMultiplicity_zero_mryPoly]
  decide

/-- For $m = 2$ and $n = 6$, a binary digit `1` beyond the units place makes $p_2(6, -1) = 0$. -/
example : (mryPoly 2 le_rfl 6).eval (-1) = 0 := by
  rw [mryPoly_eval_neg_one_eq_zero_iff_of_even le_rfl even_two]
  decide

/-- For $m = 2$ and $n = 6$, $e_2(6) - o_2(6) = 0$. -/
example : (mryEvenPartTotal 2 le_rfl 6 : ℤ) - (mryOddPartTotal 2 le_rfl 6 : ℤ) = 0 := by
  rw [← mryPoly_eval_neg_one_eq_even_sub_odd,
    (mryPoly_eval_neg_one_eq_zero_iff_of_even le_rfl even_two 6).mpr (by decide)]

end Papers.arxiv_2403_07477
