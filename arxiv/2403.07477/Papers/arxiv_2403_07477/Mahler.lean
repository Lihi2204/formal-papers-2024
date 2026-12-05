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

public import PaperLib.Computability.AutomaticSequence.Decimation
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2403_07477.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Generating Series $A_M(k, x)$, Mahler Equations, and $p$-Automaticity

This module formalizes Christol's Theorem (`\label{ThmChristol}`, Section 1) and the second part
of Section 6 of Błażej Żmija, "$M$-ary partition polynomials" (`arXiv:2403.07477`): generating
series $A_M(k, x)$ and $A_m(k, x)$, their functional equations, the Mahler equation for
$A_m(k, x)$ (with a counterexample to the printed exponent and its sharp repair), $p$-automaticity
of $(a_p(k, n) \bmod p)_{n=0}^{\infty}$ for prime $p$, and the open question for general $m$.

## Main declarations

- `Papers.«arxiv-2403.07477».maryCoeffSeries`, `Papers.«arxiv-2403.07477».mryCoeffSeries`,
  `Papers.«arxiv-2403.07477».maryCoeffSeries_sub_X_mul`,
  `Papers.«arxiv-2403.07477».mryCoeffSeries_sub_X_mul`: generating series $A_M(k, x)$ and
  $A_m(k, x)$ and their functional equations (`\label{RekurA_m(k,x)}`).
- `Papers.«arxiv-2403.07477».christol_theorem_iff`: Christol's Theorem (`\label{ThmChristol}`).
- `Papers.«arxiv-2403.07477».mahlerPaperP`, `Papers.«arxiv-2403.07477».mahlerQ`,
  `Papers.«arxiv-2403.07477».mahlerP`, `Papers.«arxiv-2403.07477».mahlerPaper_counterexample`,
  `Papers.«arxiv-2403.07477».mahlerPaper_ne_zero`,
  `Papers.«arxiv-2403.07477».mahler_equation_mryCoeffSeries`: printed/repaired Mahler coefficients,
  counterexample at $(2, 2)$, and sharp Mahler equation (`\label{ThmMahlerA_m}`).
- `Papers.«arxiv-2403.07477».isAutomatic_mryPartCount_mod_prime`,
  `Papers.«arxiv-2403.07477».problemMryPartCountModAutomatic`: prime-modulus $p$-automaticity
  and open question (`\label{ques}`).

## Formalization notes

In Theorem 6.5, the printed recurrence for $P_{k,j}(x)$ ($k \ge 1$, $1 \le j \le k - 1$) writes
$x^{m^k - m^j}$ (`mahlerPaperP`), which fails at $(m, k) = (2, 2)$ with $x^4$-coefficient
$1 \neq 0$ (`mahlerPaper_counterexample`, `mahlerPaper_ne_zero`). Replacing $m^k - m^j$ by
$m^{k-1} - m^j$ (`mahlerP`) yields the valid Mahler equation (`mahler_equation_mryCoeffSeries`).
-/

public section

open scoped Finset PowerSeries

namespace Papers.arxiv_2403_07477

/-! ### Generating Series $A_M(k, x)$ and $A_m(k, x)$ -/

/-- The formal power series $A_M(k, x) = \sum_{n=0}^{\infty} a_M(k, n) x^n \in \mathbb{Z}\llbracket
x \rrbracket$ for a fixed number of parts $k$. -/
noncomputable def maryCoeffSeries (M : MarySeq) (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (maryPartCount M k n : ℤ)

/-- Definitional unfolding of `maryCoeffSeries`. -/
theorem maryCoeffSeries_def (M : MarySeq) (k : ℕ) :
    maryCoeffSeries M k = PowerSeries.mk fun n ↦ (maryPartCount M k n : ℤ) :=
  (rfl)

/-- The $n$-th coefficient of `maryCoeffSeries M k` is $a_M(k, n)$. -/
@[simp, grind =]
theorem coeff_maryCoeffSeries (M : MarySeq) (k n : ℕ) :
    (maryCoeffSeries M k).coeff n = (maryPartCount M k n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The formal power series $A_m(k, x) = \sum_{n=0}^{\infty} a_m(k, n) x^n \in \mathbb{Z}\llbracket
x \rrbracket$ for constant multiplier $m \ge 2$. -/
noncomputable def mryCoeffSeries (m : ℕ) (hm : 2 ≤ m) (k : ℕ) : PowerSeries ℤ :=
  maryCoeffSeries (MarySeq.const m hm) k

/-- Definitional unfolding of `mryCoeffSeries`. -/
theorem mryCoeffSeries_def (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    mryCoeffSeries m hm k = maryCoeffSeries (MarySeq.const m hm) k :=
  (rfl)

/-- The $n$-th coefficient of `mryCoeffSeries m hm k` is $a_m(k, n)$. -/
@[simp, grind =]
theorem coeff_mryCoeffSeries (m : ℕ) (hm : 2 ≤ m) (k n : ℕ) :
    (mryCoeffSeries m hm k).coeff n = (mryPartCount m hm k n : ℤ) := by
  rw [mryCoeffSeries_def, coeff_maryCoeffSeries, mryPartCount_def]

/-- For $k = 0$, the generating series $A_M(0, x)$ equals $1$. -/
@[simp]
theorem maryCoeffSeries_zero (M : MarySeq) : maryCoeffSeries M 0 = 1 := by
  ext n
  cases n with
  | zero => rw [coeff_maryCoeffSeries, maryPartCount_zero_zero]; simp
  | succ n => simp [maryPartCount_zero_of_pos M (Nat.succ_pos n)]

/-- For $k = 0$ and $m \ge 2$, the generating series $A_m(0, x)$ equals $1$. -/
@[simp]
theorem mryCoeffSeries_zero (m : ℕ) (hm : 2 ≤ m) : mryCoeffSeries m hm 0 = 1 :=
  maryCoeffSeries_zero (MarySeq.const m hm)

/-- Functional equation $A_M(k, x) - x A_M(k - 1, x) = A_{M'}(k, x^{m_1})$ for every $k \ge 1$.
-/
theorem maryCoeffSeries_sub_X_mul (M : MarySeq) {k : ℕ} (hk : 1 ≤ k) :
    maryCoeffSeries M k - PowerSeries.X * maryCoeffSeries M (k - 1) =
      PowerSeries.expand (M.seq 1) M.seq_one_ne_zero (maryCoeffSeries M.tail k) := by
  ext n
  rw [map_sub, coeff_maryCoeffSeries, PowerSeries.coeff_expand]
  cases n with
  | zero => simp [maryPartCount_eq_zero_of_lt hk]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_maryCoeffSeries]
    split_ifs with hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ _ => exact Nat.succ_pos _
      rw [hq, Nat.mul_div_cancel_left _ (M.seq_pos 1), coeff_maryCoeffSeries]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, maryPartCount_succ_mul M k' hq1]
      have hsub : M.seq 1 * q - 1 = n := by omega
      rw [hsub, Nat.cast_add, add_sub_cancel_left]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, maryPartCount_succ_of_not_dvd M k' hdvd, sub_self]

/-- Functional equation $A_m(k, x) - x A_m(k - 1, x) = A_m(k, x^m)$ for every $m \ge 2$ and
$k \ge 1$. -/
theorem mryCoeffSeries_sub_X_mul (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    mryCoeffSeries m hm k - PowerSeries.X * mryCoeffSeries m hm (k - 1) =
      PowerSeries.expand m (by omega) (mryCoeffSeries m hm k) := by
  have h := maryCoeffSeries_sub_X_mul (MarySeq.const m hm) hk
  simpa [mryCoeffSeries_def] using h

/-! ### Christol's Theorem -/

/-- **Christol's Theorem** (`\label{ThmChristol}`): over a finite field $K$ (whose cardinality
$q = |K|$ is a prime power), a sequence $a : \mathbb{N} \to K$ is $q$-automatic if and only if
its generating power series $\sum_{n=0}^{\infty} a_n x^n \in K\llbracket x \rrbracket$ is
algebraic over $K[x]$ (equivalently over $K(x)$). -/
theorem christol_theorem_iff {K : Type*} [Field K] [Fintype K] (a : ℕ → K) :
    TauCeti.IsAutomatic (Fintype.card K) a ↔
      IsAlgebraic (Polynomial K) (PowerSeries.mk a) := by
  have h : (fun n ↦ PowerSeries.coeff n (PowerSeries.mk a)) = a :=
    funext fun n ↦ PowerSeries.coeff_mk n a
  have hc :=
    (PowerSeries.isAlgebraic_iff_isAutomatic_coeff (K := K) (f := PowerSeries.mk a)).symm
  rwa [h] at hc

/-! ### Mahler Functional Equation, Printed Exponent Counterexample, and Sharp Repair -/

/-- Polynomial coefficients $P_{k,j}^{\mathrm{paper}}(x)$ given by the printed recurrence with
exponent $m^k - m^j$ for $1 \le j \le k - 1$. -/
noncomputable def mahlerPaperP (m : ℕ) : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => Polynomial.X ^ (m ^ k - 1) * mahlerPaperP m k 0
  | k + 1, j + 1 =>
    if j + 1 < k + 1 then
      Polynomial.X ^ (m ^ (k + 1) - m ^ (j + 1)) * mahlerPaperP m k (j + 1) -
        Polynomial.X ^ (m ^ k - m ^ j) * mahlerPaperP m k j
    else if j + 1 = k + 1 then -mahlerPaperP m k k
    else 0

/-- Constant-term polynomial $Q_k(x)$ in the Mahler functional equation for $A_m(k, x)$. -/
noncomputable def mahlerQ (m : ℕ) : ℕ → Polynomial ℤ
  | 0 => -1
  | k + 1 => Polynomial.X ^ (m ^ k) * mahlerQ m k

/-- Corrected polynomial coefficients $P_{k,j}(x)$ in the Mahler functional equation for
$A_m(k, x)$, replacing the exponent $m^k - m^j$ by $m^{k-1} - m^j$. -/
noncomputable def mahlerP (m : ℕ) : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => Polynomial.X ^ (m ^ k - 1) * mahlerP m k 0
  | k + 1, j + 1 =>
    if j + 1 < k + 1 then
      Polynomial.X ^ (m ^ k - m ^ (j + 1)) * mahlerP m k (j + 1) -
        Polynomial.X ^ (m ^ k - m ^ j) * mahlerP m k j
    else if j + 1 = k + 1 then -mahlerP m k k
    else 0

/-- Base case $P_{0,0}^{\mathrm{paper}}(x) = 1$. -/
@[simp]
theorem mahlerPaperP_zero_zero (m : ℕ) : mahlerPaperP m 0 0 = 1 :=
  (rfl)

/-- Out-of-range base case $P_{0,j+1}^{\mathrm{paper}}(x) = 0$. -/
@[simp]
theorem mahlerPaperP_zero_succ (m j : ℕ) : mahlerPaperP m 0 (j + 1) = 0 :=
  (rfl)

/-- Step relation for $P_{k+1,0}^{\mathrm{paper}}(x)$. -/
@[simp]
theorem mahlerPaperP_succ_zero (m k : ℕ) :
    mahlerPaperP m (k + 1) 0 = Polynomial.X ^ (m ^ k - 1) * mahlerPaperP m k 0 :=
  (rfl)

/-- Step relation for $P_{k+1,j+1}^{\mathrm{paper}}(x)$. -/
theorem mahlerPaperP_succ_succ (m k j : ℕ) :
    mahlerPaperP m (k + 1) (j + 1) =
      if j + 1 < k + 1 then
        Polynomial.X ^ (m ^ (k + 1) - m ^ (j + 1)) * mahlerPaperP m k (j + 1) -
          Polynomial.X ^ (m ^ k - m ^ j) * mahlerPaperP m k j
      else if j + 1 = k + 1 then -mahlerPaperP m k k
      else 0 :=
  (rfl)

/-- Base case $Q_0(x) = -1$. -/
@[simp]
theorem mahlerQ_zero (m : ℕ) : mahlerQ m 0 = -1 :=
  (rfl)

/-- Step relation $Q_{k+1}(x) = x^{m^k} Q_k(x)$. -/
@[simp]
theorem mahlerQ_succ (m k : ℕ) : mahlerQ m (k + 1) = Polynomial.X ^ (m ^ k) * mahlerQ m k :=
  (rfl)

/-- Base case $P_{0,0}(x) = 1$. -/
theorem mahlerP_zero_zero (m : ℕ) : mahlerP m 0 0 = 1 :=
  (rfl)

/-- Out-of-range base case $P_{0,j+1}(x) = 0$. -/
@[simp]
theorem mahlerP_zero_succ (m j : ℕ) : mahlerP m 0 (j + 1) = 0 :=
  (rfl)

/-- Step relation $P_{k+1,0}(x) = x^{m^k - 1} P_{k,0}(x)$. -/
@[simp]
theorem mahlerP_succ_zero (m k : ℕ) :
    mahlerP m (k + 1) 0 = Polynomial.X ^ (m ^ k - 1) * mahlerP m k 0 :=
  (rfl)

/-- Step relation for $P_{k+1,j+1}(x)$. -/
theorem mahlerP_succ_succ (m k j : ℕ) :
    mahlerP m (k + 1) (j + 1) =
      if j + 1 < k + 1 then
        Polynomial.X ^ (m ^ k - m ^ (j + 1)) * mahlerP m k (j + 1) -
          Polynomial.X ^ (m ^ k - m ^ j) * mahlerP m k j
      else if j + 1 = k + 1 then -mahlerP m k k
      else 0 :=
  (rfl)

/-- Interior step relation for $P_{k+1,j+1}(x)$ when $j < k$. -/
theorem mahlerP_succ_succ_of_lt (m : ℕ) {k j : ℕ} (hjk : j < k) :
    mahlerP m (k + 1) (j + 1) =
      Polynomial.X ^ (m ^ k - m ^ (j + 1)) * mahlerP m k (j + 1) -
        Polynomial.X ^ (m ^ k - m ^ j) * mahlerP m k j := by
  rw [mahlerP_succ_succ]
  split_ifs <;> try omega
  rfl

/-- Diagonal entries of `mahlerP` satisfy $P_{k,k}(x) = (-1)^k$. -/
@[simp]
theorem mahlerP_diag (m k : ℕ) : mahlerP m k k = (-1 : Polynomial ℤ) ^ k := by
  induction k with
  | zero => simp [mahlerP_zero_zero]
  | succ k ih => rw [mahlerP_succ_succ]; simp [ih, pow_succ]

private theorem coeff_mryCoeffSeries_two_two (n : ℕ) (hn : n ≤ 4) :
    (mryCoeffSeries 2 le_rfl 2).coeff n = if n ≤ 1 then 0 else 1 := by
  rw [coeff_mryCoeffSeries]
  interval_cases n
  · simp [mryPartCount_eq_zero_of_lt]
  · simp [mryPartCount_eq_zero_of_lt]
  · simp [mryPartCount_self]
  · have hmul := mryPartCount_succ_mul 2 le_rfl 0 (n := 1) le_rfl
    norm_num at hmul
    rw [mryPartCount_zero_of_pos 2 le_rfl one_pos, zero_add] at hmul
    have h3 : mryPartCount 2 le_rfl 2 3 = 1 := by
      rw [mryPartCount_succ_of_not_dvd 2 le_rfl 1 (by decide), hmul]
    simp [h3]
  · have h4 : (mryPoly 2 le_rfl 4).coeff 2 = 1 := by
      rw [mryPoly_two_four]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [coeff_mryPoly] at h4
    have h4' : mryPartCount 2 le_rfl 2 4 = 1 := Int.ofNat.inj h4
    simp [h4']

/-- At $m = 2$ and $k = 2$, the printed Mahler recurrence produces a series whose
$x^4$-coefficient equals $1$ rather than $0$. -/
theorem mahlerPaper_counterexample :
    (∑ j ∈ Finset.range 3,
      (mahlerPaperP 2 2 j : PowerSeries ℤ) *
        PowerSeries.expand (2 ^ j) (by positivity) (mryCoeffSeries 2 le_rfl 2) +
      (mahlerQ 2 2 : PowerSeries ℤ)).coeff 4 = 1 := by
  have hp0 : mahlerPaperP 2 2 0 = Polynomial.X := by simp [mahlerPaperP_succ_zero]
  have hp1 : mahlerPaperP 2 2 1 = -Polynomial.X ^ 2 - Polynomial.X := by
    rw [mahlerPaperP_succ_succ]; split_ifs <;> try omega
    rw [mahlerPaperP_succ_succ]; split_ifs <;> try omega
    simp [mahlerPaperP_succ_zero]
  have hp2 : mahlerPaperP 2 2 2 = 1 := by
    rw [mahlerPaperP_succ_succ]; split_ifs <;> try omega
    rw [mahlerPaperP_succ_succ]; split_ifs <;> try omega
    simp [mahlerPaperP_zero_zero]
  have hq2 : mahlerQ 2 2 = -Polynomial.X ^ 3 := by simp [mahlerQ_succ, mahlerQ_zero]; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1, hp2, hq2]
  simp only [Polynomial.coe_X, Polynomial.coe_one, Polynomial.coe_neg, Polynomial.coe_sub,
    Polynomial.coe_pow, map_add, one_mul]
  have hc0 :
      (PowerSeries.X *
          PowerSeries.expand (2 ^ 0) (by positivity) (mryCoeffSeries 2 le_rfl 2)).coeff 4 =
        1 := by
    simp only [pow_zero, PowerSeries.expand_one, AlgHom.id_apply]
    rw [show (4 : ℕ) = 3 + 1 by rfl, PowerSeries.coeff_succ_X_mul,
      coeff_mryCoeffSeries_two_two 3 (by decide)]
    decide
  have hc1a :
      (-PowerSeries.X ^ 2 *
          PowerSeries.expand (2 ^ 1) (by positivity) (mryCoeffSeries 2 le_rfl 2)).coeff 4 =
        0 := by
    rw [neg_mul, map_neg]
    simp only [pow_one, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · rw [show (4 - 2 : ℕ) = 2 * 1 by decide, PowerSeries.coeff_expand_mul,
        coeff_mryCoeffSeries_two_two 1 (by decide)]
      decide
    · omega
  have hc1b :
      (PowerSeries.X *
          PowerSeries.expand (2 ^ 1) (by positivity) (mryCoeffSeries 2 le_rfl 2)).coeff 4 =
        0 := by
    simp only [pow_one]
    rw [show (4 : ℕ) = 3 + 1 by rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_expand_of_not_dvd 2 (by positivity) _ (by decide)]
  have hc1 :
      ((-PowerSeries.X ^ 2 - PowerSeries.X) *
          PowerSeries.expand (2 ^ 1) (by positivity) (mryCoeffSeries 2 le_rfl 2)).coeff 4 =
        0 := by
    rw [sub_mul, map_sub, hc1a, hc1b, sub_zero]
  have hc2 :
      (PowerSeries.expand (2 ^ 2) (by positivity) (mryCoeffSeries 2 le_rfl 2)).coeff 4 = 0 := by
    rw [show (4 : ℕ) = (2 ^ 2 : ℕ) * 1 by decide, PowerSeries.coeff_expand_mul,
      coeff_mryCoeffSeries_two_two 1 (by decide)]
    decide
  have hcq : ((-PowerSeries.X ^ 3 : PowerSeries ℤ)).coeff 4 = 0 := by
    rw [map_neg, PowerSeries.coeff_X_pow]; decide
  rw [hc0, hc1, hc2, hcq]; norm_num

/-- Counterexample showing that the printed Mahler recurrence does not annihilate
$A_2(2, x)$. -/
theorem mahlerPaper_ne_zero :
    ∑ j ∈ Finset.range 3,
      (mahlerPaperP 2 2 j : PowerSeries ℤ) *
        PowerSeries.expand (2 ^ j) (by positivity) (mryCoeffSeries 2 le_rfl 2) +
      (mahlerQ 2 2 : PowerSeries ℤ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 4) h
  rw [mahlerPaper_counterexample, map_zero] at this
  exact one_ne_zero this

private theorem expand_congr {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a = b) (f : PowerSeries R) :
    PowerSeries.expand a ha f = PowerSeries.expand b hb f := by
  subst h; rfl

private theorem expand_X_pow_mul_mryCoeffSeries (m : ℕ) (hm : 2 ≤ m) (k j : ℕ) :
    PowerSeries.X ^ (m ^ j) *
        PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega)) (mryCoeffSeries m hm k) =
      PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega)) (mryCoeffSeries m hm (k + 1)) -
        PowerSeries.expand (m ^ (j + 1)) (pow_ne_zero (j + 1) (by omega))
          (mryCoeffSeries m hm (k + 1)) := by
  have hsub := congrArg (PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega)))
    (mryCoeffSeries_sub_X_mul m hm (k := k + 1) (Nat.succ_pos k))
  rw [map_sub, map_mul, PowerSeries.expand_X, Nat.add_sub_cancel] at hsub
  have hexp :
      PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega))
          (PowerSeries.expand m (by omega) (mryCoeffSeries m hm (k + 1))) =
        PowerSeries.expand (m ^ (j + 1)) (pow_ne_zero (j + 1) (by omega))
          (mryCoeffSeries m hm (k + 1)) := by
    rw [← PowerSeries.expand_mul (m ^ j) (pow_ne_zero j (by omega)) m (by omega)]
    exact expand_congr _ _ (pow_succ m j).symm _
  rw [hexp] at hsub
  linear_combination -hsub

/-- **Mahler functional equation** for $A_m(k, x)$ (with the corrected exponent $m^{k-1} - m^j$
in $P_{k,j}$): for all $m \ge 2$ and $k \in \mathbb{N}$,
$\sum_{j=0}^k P_{k,j}(x) A_m(k, x^{m^j}) + Q_k(x) = 0$. -/
theorem mahler_equation_mryCoeffSeries (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (mahlerP m k j : PowerSeries ℤ) *
        PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega)) (mryCoeffSeries m hm k)) +
      (mahlerQ m k : PowerSeries ℤ) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let E : ℕ → PowerSeries ℤ := fun j ↦
      PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega)) (mryCoeffSeries m hm (k + 1))
    have hmul := congrArg ((PowerSeries.X : PowerSeries ℤ) ^ (m ^ k) * ·) ih
    rw [mul_zero, mul_add, Finset.mul_sum] at hmul
    have hterm :
        ∑ j ∈ Finset.range (k + 1),
          (PowerSeries.X : PowerSeries ℤ) ^ (m ^ k) *
            ((mahlerP m k j : PowerSeries ℤ) *
              PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega)) (mryCoeffSeries m hm k)) =
          ∑ j ∈ Finset.range (k + 1),
            ((Polynomial.X ^ (m ^ k - m ^ j) * mahlerP m k j : Polynomial ℤ) : PowerSeries ℤ) *
              (E j - E (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow_le : m ^ j ≤ m ^ k := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hj)
      have hX_split :
          (PowerSeries.X : PowerSeries ℤ) ^ (m ^ k) =
            (PowerSeries.X : PowerSeries ℤ) ^ (m ^ k - m ^ j) *
              (PowerSeries.X : PowerSeries ℤ) ^ (m ^ j) := by
        rw [← pow_add, Nat.sub_add_cancel hpow_le]
      rw [hX_split]
      calc (PowerSeries.X : PowerSeries ℤ) ^ (m ^ k - m ^ j) * (PowerSeries.X ^ (m ^ j)) *
            ((mahlerP m k j : PowerSeries ℤ) *
              PowerSeries.expand (m ^ j) (pow_ne_zero j (by omega)) (mryCoeffSeries m hm k))
          = ((PowerSeries.X : PowerSeries ℤ) ^ (m ^ k - m ^ j) *
              (mahlerP m k j : PowerSeries ℤ)) *
              (PowerSeries.X ^ (m ^ j) * PowerSeries.expand (m ^ j)
                (pow_ne_zero j (by omega)) (mryCoeffSeries m hm k)) := by ring
        _ = ((Polynomial.X ^ (m ^ k - m ^ j) * mahlerP m k j : Polynomial ℤ) : PowerSeries ℤ) *
              (E j - E (j + 1)) := by
            rw [expand_X_pow_mul_mryCoeffSeries m hm k j]
            simp only [E, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    have htele :
        ∑ j ∈ Finset.range (k + 1),
          ((Polynomial.X ^ (m ^ k - m ^ j) * mahlerP m k j : Polynomial ℤ) : PowerSeries ℤ) *
            (E j - E (j + 1)) =
          ∑ j ∈ Finset.range (k + 2), (mahlerP m (k + 1) j : PowerSeries ℤ) * E j := by
      let c : ℕ → PowerSeries ℤ := fun j ↦
        ((Polynomial.X ^ (m ^ k - m ^ j) * mahlerP m k j : Polynomial ℤ) : PowerSeries ℤ)
      have hsplit1 :
          ∑ j ∈ Finset.range (k + 1), c j * (E j - E (j + 1)) =
            (∑ j ∈ Finset.range (k + 1), c j * E j) -
              ∑ j ∈ Finset.range (k + 1), c j * E (j + 1) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsum1 :
          ∑ j ∈ Finset.range (k + 1), c j * E j =
            c 0 * E 0 + ∑ j ∈ Finset.range k, c (j + 1) * E (j + 1) := by
        rw [Finset.sum_range_succ']; ring
      have hsum2 :
          ∑ j ∈ Finset.range (k + 1), c j * E (j + 1) =
            (∑ j ∈ Finset.range k, c j * E (j + 1)) + c k * E (k + 1) :=
        Finset.sum_range_succ _ _
      have hrhs :
          ∑ j ∈ Finset.range (k + 2), (mahlerP m (k + 1) j : PowerSeries ℤ) * E j =
            (mahlerP m (k + 1) 0 : PowerSeries ℤ) * E 0 +
              (∑ j ∈ Finset.range k, (mahlerP m (k + 1) (j + 1) : PowerSeries ℤ) * E (j + 1)) +
              (mahlerP m (k + 1) (k + 1) : PowerSeries ℤ) * E (k + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring
      rw [hsplit1, hsum1, hsum2, hrhs]
      have h0 : c 0 = (mahlerP m (k + 1) 0 : PowerSeries ℤ) := by simp [c, mahlerP_succ_zero]
      have hk_last : -c k = (mahlerP m (k + 1) (k + 1) : PowerSeries ℤ) := by simp [c]; ring
      have hmid :
          ∑ j ∈ Finset.range k, c (j + 1) * E (j + 1) -
              ∑ j ∈ Finset.range k, c j * E (j + 1) =
            ∑ j ∈ Finset.range k,
              (mahlerP m (k + 1) (j + 1) : PowerSeries ℤ) * E (j + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [← sub_mul, mahlerP_succ_succ_of_lt m hj]
        simp [c]
      rw [← h0, ← hk_last]
      linear_combination hmid
    have hq :
        (PowerSeries.X : PowerSeries ℤ) ^ (m ^ k) * (mahlerQ m k : PowerSeries ℤ) =
          (mahlerQ m (k + 1) : PowerSeries ℤ) := by
      simp [mahlerQ_succ]
    rw [hterm, htele, hq] at hmul
    exact hmul

/-! ### Prime-Modulus $p$-Automaticity and Open Question -/

private theorem expand_pow_eq_pow_zmod {p : ℕ} [hp : Fact p.Prime] (j : ℕ)
    (f : PowerSeries (ZMod p)) :
    PowerSeries.expand (p ^ j) (pow_ne_zero j hp.out.ne_zero) f = f ^ (p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc PowerSeries.expand (p ^ (j + 1)) (pow_ne_zero (j + 1) hp.out.ne_zero) f
        = PowerSeries.expand (p * p ^ j)
            (mul_ne_zero hp.out.ne_zero (pow_ne_zero j hp.out.ne_zero)) f :=
          expand_congr _ _ (pow_succ' p j) f
      _ = PowerSeries.expand p hp.out.ne_zero
            (PowerSeries.expand (p ^ j) (pow_ne_zero j hp.out.ne_zero) f) :=
          PowerSeries.expand_mul p hp.out.ne_zero (p ^ j) (pow_ne_zero j hp.out.ne_zero) f
      _ = PowerSeries.expand p hp.out.ne_zero (f ^ p ^ j) := by rw [ih]
      _ = PowerSeries.expand (Fintype.card (ZMod p)) Fintype.card_ne_zero (f ^ p ^ j) :=
          expand_congr _ _ (ZMod.card p).symm _
      _ = (f ^ p ^ j) ^ Fintype.card (ZMod p) := FiniteField.PowerSeries.expand_card _
      _ = f ^ p ^ (j + 1) := by rw [ZMod.card, ← pow_mul, ← pow_succ]

/-- For every prime $p$ and every $k \in \mathbb{N}$, the sequence
$(a_p(k, n) \bmod p)_{n=0}^{\infty}$ is $p$-automatic. -/
theorem isAutomatic_mryPartCount_mod_prime {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    TauCeti.IsAutomatic p (fun n ↦ (mryPartCount p hp.out.two_le k n : ZMod p)) := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let f : PowerSeries (ZMod p) := PowerSeries.map φ (mryCoeffSeries p hp.out.two_le k)
  have hf_eq : f = PowerSeries.mk (fun n ↦ (mryPartCount p hp.out.two_le k n : ZMod p)) := by
    ext n; simp [f, φ]
  let Pz : ℕ → Polynomial (ZMod p) := fun j ↦ Polynomial.map φ (mahlerP p k j)
  let Qz : Polynomial (ZMod p) := Polynomial.map φ (mahlerQ p k)
  let R : Polynomial (Polynomial (ZMod p)) :=
    (∑ j ∈ Finset.range (k + 1), Polynomial.monomial (p ^ j) (Pz j)) + Polynomial.C Qz
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hc := congrArg (fun P : Polynomial (Polynomial (ZMod p)) ↦ P.coeff (p ^ k)) hR0
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.finsetSum_coeff] at hc
    have hC0 : (Polynomial.C Qz).coeff (p ^ k) = 0 := by
      rw [Polynomial.coeff_C]; simp [hp.out.ne_zero]
    have hsum_coeff :
        (∑ j ∈ Finset.range (k + 1), (Polynomial.monomial (p ^ j) (Pz j)).coeff (p ^ k)) =
          Pz k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hjk
        rw [Finset.mem_range] at hj
        have hlt : p ^ j < p ^ k := pow_lt_pow_right₀ hp.out.one_lt (by omega)
        simp [Polynomial.coeff_monomial, hlt.ne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
    rw [hC0, hsum_coeff, add_zero] at hc
    have hdiag : Pz k = (-1 : Polynomial (ZMod p)) ^ k := by simp [Pz, mahlerP_diag]
    rw [hdiag] at hc
    exact pow_ne_zero k (neg_ne_zero.mpr one_ne_zero) hc
  have hR_eval : Polynomial.aeval f R = 0 := by
    have hmap := congrArg (PowerSeries.map φ)
      (mahler_equation_mryCoeffSeries p hp.out.two_le k)
    rw [map_zero, map_add, map_sum] at hmap
    have hcoe_poly : ∀ P : Polynomial ℤ,
        PowerSeries.map φ (P : PowerSeries ℤ) =
          ((Polynomial.map φ P : Polynomial (ZMod p)) : PowerSeries (ZMod p)) := by
      intro P; ext n; simp
    have hexp_map : ∀ j : ℕ,
        PowerSeries.map φ
            (PowerSeries.expand (p ^ j) (pow_ne_zero j hp.out.ne_zero)
              (mryCoeffSeries p hp.out.two_le k)) =
          f ^ (p ^ j) := by
      intro j
      rw [← expand_pow_eq_pow_zmod j f]
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
      split_ifs
      · rw [PowerSeries.coeff_map]
      · simp
    rw [Polynomial.aeval_add, map_sum, Polynomial.aeval_C, PowerSeries.algebraMap_apply']
    simp_rw [Polynomial.aeval_monomial, PowerSeries.algebraMap_apply']
    calc (∑ j ∈ Finset.range (k + 1), (Pz j : PowerSeries (ZMod p)) * f ^ (p ^ j)) +
          (Qz : PowerSeries (ZMod p))
        = (∑ j ∈ Finset.range (k + 1),
            PowerSeries.map φ ((mahlerP p k j : PowerSeries ℤ) *
              PowerSeries.expand (p ^ j) (pow_ne_zero j hp.out.ne_zero)
                (mryCoeffSeries p hp.out.two_le k))) +
            PowerSeries.map φ (mahlerQ p k : PowerSeries ℤ) := by
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, hcoe_poly, hexp_map]
          · rw [hcoe_poly]
      _ = 0 := hmap
  have halg : IsAlgebraic (Polynomial (ZMod p))
      (PowerSeries.mk fun n ↦ (mryPartCount p hp.out.two_le k n : ZMod p)) :=
    ⟨R, hR_ne, hf_eq ▸ hR_eval⟩
  have haut := (christol_theorem_iff (K := ZMod p) _).mpr halg
  exact (TauCeti.isAutomatic_congr_base (ZMod.card p)).mp haut

/-- Open question (`\label{ques}`): for every integer $m \ge 2$ and every $k \in \mathbb{N}$,
is the sequence $(a_m(k, n) \bmod m)_{n=0}^{\infty}$ always $m$-automatic? -/
def problemMryPartCountModAutomatic : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) [NeZero m] (k : ℕ),
    TauCeti.IsAutomatic m (fun n ↦ (mryPartCount m hm k n : ZMod m))

/-- Definitional unfolding of `problemMryPartCountModAutomatic`. -/
theorem problemMryPartCountModAutomatic_def :
    problemMryPartCountModAutomatic ↔
      ∀ (m : ℕ) (hm : 2 ≤ m) [NeZero m] (k : ℕ),
        TauCeti.IsAutomatic m (fun n ↦ (mryPartCount m hm k n : ZMod m)) :=
  Iff.rfl

/-! ### Concrete Non-Vacuity Computations -/

/-- Explicit evaluation $P_{2,1}(x) = -1 - x$ of the repaired Mahler polynomial at $m = 2, k = 2$,
contrasting with $P_{2,1}^{\mathrm{paper}}(x) = -x^2 - x$. -/
example : mahlerP 2 2 1 = -1 - Polynomial.X := by
  rw [mahlerP_succ_succ_of_lt 2 Nat.zero_lt_one, mahlerP_diag, mahlerP_succ_zero,
    mahlerP_zero_zero]
  simp [pow_one]

/-- The repaired Mahler equation at $m = 2, k = 2$ has $x^4$-coefficient equal to $0$,
contrasting with `mahlerPaper_counterexample`. -/
example :
    (∑ j ∈ Finset.range 3,
      (mahlerP 2 2 j : PowerSeries ℤ) *
        PowerSeries.expand (2 ^ j) (by positivity) (mryCoeffSeries 2 le_rfl 2) +
      (mahlerQ 2 2 : PowerSeries ℤ)).coeff 4 = 0 := by
  rw [mahler_equation_mryCoeffSeries 2 le_rfl 2, map_zero]

/-- Instantiation of prime-modulus automaticity at $p = 2, k = 1$. -/
example : TauCeti.IsAutomatic 2 (fun n ↦ (mryPartCount 2 le_rfl 1 n : ZMod 2)) :=
  isAutomatic_mryPartCount_mod_prime (p := 2) 1

/-- Instantiation of Christol's Theorem at $K = \mathbb{F}_2$ for
$(a_2(1, n) \bmod 2)_{n=0}^{\infty}$. -/
example :
    IsAlgebraic (Polynomial (ZMod 2))
      (PowerSeries.mk fun n ↦ (mryPartCount 2 le_rfl 1 n : ZMod 2)) :=
  (christol_theorem_iff (K := ZMod 2) _).mp
    (isAutomatic_mryPartCount_mod_prime (p := 2) 1)

end Papers.arxiv_2403_07477
