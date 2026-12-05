module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, Steven J. Miller, Joshua M.
   Siktar, "Composite Numbers in an Arithmetic Progression", arXiv:2411.03330 (v1),
   https://arxiv.org/abs/2411.03330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Zero Density of Prime Numbers

This module formalizes Proposition 2.1 (`Prop: ZeroDense`) and its complete elementary proof in
Appendix A (`sec:proofpropzerodense`) of Hung Viet Chu, Steven J. Miller, and Joshua M. Siktar,
*Composite Numbers in an Arithmetic Progression* (`arXiv:2411.03330v1`), following Mercer's
central-binomial and dyadic-decomposition proof.

## Main declarations

- `Papers.«arxiv-2411.03330».choose_two_mul_lt_four_pow`: central binomial upper bound
  $\binom{2n}{n} < 4^n$ for all $n \ge 1$.
- `Papers.«arxiv-2411.03330».pow_primeCounting_sub_lt_choose`: prime-divisibility lower bound
  $n^{\pi(2n) - \pi(n)} < \binom{2n}{n}$ for all $n \ge 1$.
- `Papers.«arxiv-2411.03330».primeCounting_two_mul_sub_lt`: logarithmic interval bound
  $\pi(2n) - \pi(n) < \frac{n \ln 4}{\ln n}$ for all $n \ge 2$.
- `Papers.«arxiv-2411.03330».primeCounting_two_pow_sub_lt`: dyadic increment bound
  $\pi(2^k) - \pi(2^{k-1}) < \frac{2^k}{k - 1}$ for all $k \ge 2$.
- `Papers.«arxiv-2411.03330».primeCounting_four_pow_lt`: telescoping dyadic sum bound
  $\pi(4^m) < 1 + 2^{m+1} + \frac{2^{2m+1}}{m}$ for all $m \ge 1$.
- `Papers.«arxiv-2411.03330».primeCounting_div_lt`: explicit real-variable density bound
  $\frac{\pi(\lfloor x \rfloor)}{x} < \frac{1}{x} + \frac{4}{\sqrt{x}} + \frac{8}{\log_4 x}$ for
  all $x > 1$.
- `Papers.«arxiv-2411.03330».tendsto_primeCounting_div_atTop` and
  `Papers.«arxiv-2411.03330».tendsto_primeCounting_div_nat_atTop`: zero asymptotic density of the
  primes ($\lim_{x \to \infty} \pi(\lfloor x \rfloor) / x = 0$ and
  $\lim_{n \to \infty} \pi(n) / n = 0$).

## Source correspondence

- `main.tex` (`Prop: ZeroDense`, `Eq: ZeroDensity`,
  `sec:proofpropzerodense`, `Eq: coeffBound`, `Eq: piSubtract`).
-/

public section

open Filter Finset Real
open scoped Topology Nat

namespace Papers.arxiv_2411_03330

/-- For every positive integer $n \ge 1$, the central binomial coefficient satisfies
$\binom{2n}{n} < 4^n$. -/
theorem choose_two_mul_lt_four_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 * n).choose n < 4 ^ n := by
  have hsum : ∑ k ∈ range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose (2 * n), pow_mul]
    norm_num
  have hmem0 : 0 ∈ range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hmemn : n ∈ range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ n := by omega
  have hle : (2 * n).choose 0 + (2 * n).choose n ≤
      ∑ k ∈ range (2 * n + 1), (2 * n).choose k := by
    have hsub : ({0, n} : Finset ℕ) ⊆ range (2 * n + 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem0
      · rw [Finset.mem_singleton.mp hx']
        exact hmemn
    calc (2 * n).choose 0 + (2 * n).choose n
        = ∑ k ∈ ({0, n} : Finset ℕ), (2 * n).choose k := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ range (2 * n + 1), (2 * n).choose k :=
          Finset.sum_le_sum_of_subset hsub
  simp only [Nat.choose_zero_right] at hle
  omega

private lemma prime_dvd_choose_two_mul {n p : ℕ} (hp : p.Prime) (hnp : n < p)
    (hpn : p ≤ 2 * n) : p ∣ (2 * n).choose n := by
  have hdvd_num : p ∣ (2 * n)! := Nat.Prime.dvd_factorial hp |>.mpr hpn
  have hndvd_den : ¬ p ∣ n ! * n ! := by
    rw [hp.dvd_mul, or_self, Nat.Prime.dvd_factorial hp]
    omega
  have hmul : (2 * n).choose n * (n ! * n !) = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub, mul_assoc] at h
    exact h
  rw [← hmul] at hdvd_num
  exact (hp.dvd_mul.mp hdvd_num).resolve_right hndvd_den

private def primesInHalfOpen (n : ℕ) : Finset ℕ :=
  (Ioc n (2 * n)).filter Nat.Prime

private lemma card_primesInHalfOpen (n : ℕ) :
    #(primesInHalfOpen n) = Nat.primeCounting (2 * n) - Nat.primeCounting n := by
  have hsub : Nat.primesLE n ⊆ Nat.primesLE (2 * n) :=
    Nat.primesLE_mono (by omega)
  have hsdiff : Nat.primesLE (2 * n) \ Nat.primesLE n = primesInHalfOpen n := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, primesInHalfOpen, Finset.mem_filter,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, h1⟩, h2⟩
      by_contra hle
      exact h3 ⟨by omega, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun ⟨h4, _⟩ ↦ by omega⟩
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {m : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ m) :
    ∏ p ∈ S, p ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a S)
    have hS_dvd : ∏ p ∈ S, p ∣ m :=
      ih (fun p hp ↦ hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
      clear ih hS_dvd hdvd m
      induction S using Finset.induction_on with
      | empty => simp
      | @insert b S' hb ihS =>
        rw [Finset.prod_insert hb]
        have hb_prime : b.Prime := hprime b (Finset.mem_insert_of_mem (Finset.mem_insert_self b S'))
        have hne : a ≠ b := fun h ↦ ha (h ▸ Finset.mem_insert_self b S')
        exact Nat.Coprime.mul_right ((Nat.coprime_primes ha_prime hb_prime).mpr hne)
          (ihS (fun hmem ↦ ha (Finset.mem_insert_of_mem hmem))
            (fun p hp ↦ by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact ha_prime
              · exact hprime p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'))))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S)) hS_dvd

private lemma prod_primesInHalfOpen_dvd_choose (n : ℕ) :
    ∏ p ∈ primesInHalfOpen n, p ∣ (2 * n).choose n := by
  refine prod_primes_dvd_of_forall_dvd ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hprime⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hnp, hpn⟩
    exact prime_dvd_choose_two_mul hprime hnp hpn

private lemma two_le_choose_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ≤ (2 * n).choose n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hle : (2 * k).choose k ≤ (2 * (k + 1)).choose k :=
      Nat.choose_le_choose k (by omega)
    have hstep : (2 * (k + 1)).choose k ≤ (2 * (k + 1)).choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    omega

private lemma pow_card_lt_prod_of_gt {S : Finset ℕ} (hS : S.Nonempty) {n : ℕ} (hn : 1 ≤ n)
    (hgt : ∀ p ∈ S, n < p) : n ^ #S < ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    have ha_gt : n < a := hgt a (Finset.mem_insert_self a S)
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp [ha_gt]
    · have ih_lt : n ^ #S < ∏ p ∈ S, p :=
        ih hSne (fun p hp ↦ hgt p (Finset.mem_insert_of_mem hp))
      calc n * n ^ #S < n * ∏ p ∈ S, p := Nat.mul_lt_mul_of_pos_left ih_lt (by omega)
        _ ≤ a * ∏ p ∈ S, p := Nat.mul_le_mul_right _ ha_gt.le

/-- For every positive integer $n \ge 1$, the primes in $(n, 2n]$ divide $\binom{2n}{n}$, yielding
$n^{\pi(2n) - \pi(n)} < \binom{2n}{n}$. -/
theorem pow_primeCounting_sub_lt_choose {n : ℕ} (hn : 1 ≤ n) :
    n ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n) < (2 * n).choose n := by
  rw [← card_primesInHalfOpen n]
  by_cases hcard : #(primesInHalfOpen n) = 0
  · rw [hcard, pow_zero]
    have h2 : 2 ≤ (2 * n).choose n := two_le_choose_two_mul hn
    omega
  · have hne : (primesInHalfOpen n).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
    have hpow_lt_prod :
        n ^ #(primesInHalfOpen n) < ∏ p ∈ primesInHalfOpen n, p := by
      refine pow_card_lt_prod_of_gt hne hn fun p hp ↦ ?_
      have hIoc := (Finset.mem_filter.mp hp).1
      exact (Finset.mem_Ioc.mp hIoc).1
    have hprod_le : ∏ p ∈ primesInHalfOpen n, p ≤ (2 * n).choose n :=
      Nat.le_of_dvd (Nat.choose_pos (by omega)) (prod_primesInHalfOpen_dvd_choose n)
    exact lt_of_lt_of_le hpow_lt_prod hprod_le

/-- Logarithmic prime-counting increment bound: for every integer $n \ge 2$,
$\pi(2n) - \pi(n) < \frac{n \ln 4}{\ln n}$. -/
theorem primeCounting_two_mul_sub_lt {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.primeCounting (2 * n) - Nat.primeCounting n : ℕ) : ℝ) <
      (n : ℝ) * Real.log 4 / Real.log n := by
  have hn1 : 1 ≤ n := by omega
  have hnat : n ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n) < 4 ^ n :=
    lt_trans (pow_primeCounting_sub_lt_choose hn1) (choose_two_mul_lt_four_pow hn1)
  have hreal : ((n : ℝ) ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n)) < (4 : ℝ) ^ n := by
    exact_mod_cast hnat
  have hlog :
      Real.log ((n : ℝ) ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n)) <
        Real.log ((4 : ℝ) ^ n) :=
    Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  exact (lt_div_iff₀ hlogn_pos).mpr hlog

/-- Dyadic interval prime-counting bound: for every integer $k \ge 2$,
$\pi(2^k) - \pi(2^{k-1}) < \frac{2^k}{k - 1}$. -/
theorem primeCounting_two_pow_sub_lt {k : ℕ} (hk : 2 ≤ k) :
    ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ) <
      (2 : ℝ) ^ k / ((k : ℝ) - 1) := by
  have hpow_ge : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk_eq : 2 * 2 ^ (k - 1) = 2 ^ k := by
    calc 2 * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) := by rw [pow_succ']
      _ = 2 ^ k := by congr 1; omega
  have hbase := primeCounting_two_mul_sub_lt hpow_ge
  rw [hk_eq] at hbase
  have hlog_pow : Real.log ((2 ^ (k - 1) : ℕ) : ℝ) = ((k : ℝ) - 1) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one]
    norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrhs :
      ((2 ^ (k - 1) : ℕ) : ℝ) * Real.log 4 / Real.log ((2 ^ (k - 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ k / ((k : ℝ) - 1) := by
    rw [hlog_pow, hlog4, Nat.cast_pow]
    have hpow_real : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
      calc (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ (k - 1 + 1) := (pow_succ (2 : ℝ) (k - 1)).symm
        _ = (2 : ℝ) ^ k := by congr 1; omega
    calc (2 : ℝ) ^ (k - 1) * (2 * Real.log 2) / (((k : ℝ) - 1) * Real.log 2)
        = ((2 : ℝ) ^ (k - 1) * 2) * Real.log 2 / (((k : ℝ) - 1) * Real.log 2) := by ring
      _ = (2 : ℝ) ^ k * Real.log 2 / (((k : ℝ) - 1) * Real.log 2) := by rw [hpow_real]
      _ = (2 : ℝ) ^ k / ((k : ℝ) - 1) := mul_div_mul_right _ _ hlog2_ne
  rwa [hrhs] at hbase

private lemma sum_two_pow_Icc (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Icc a b, (2 : ℝ) ^ k = (2 : ℝ) ^ (b + 1) - (2 : ℝ) ^ a := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    ring
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

private lemma primeCounting_two_pow_telescope (N : ℕ) (hN : 1 ≤ N) :
    Nat.primeCounting (2 ^ N) =
      1 + ∑ k ∈ Icc 2 N, (Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1))) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih]
    have hmono : Nat.primeCounting (2 ^ m) ≤ Nat.primeCounting (2 ^ (m + 1)) :=
      Nat.monotone_primeCounting (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp only [Nat.add_sub_cancel]
    omega

/-- Dyadic prime-counting upper bound at powers of $4$: for every integer $m \ge 1$,
$\pi(4^m) < 1 + 2^{m+1} + \frac{2^{2m+1}}{m}$. -/
theorem primeCounting_four_pow_lt {m : ℕ} (hm : 1 ≤ m) :
    (Nat.primeCounting (4 ^ m) : ℝ) <
      1 + (2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (2 * m + 1) / (m : ℝ) := by
  have h4eq : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4eq, primeCounting_two_pow_telescope (2 * m) (by omega)]
  push_cast
  have hsplit :
      ∑ k ∈ Icc 2 (2 * m),
          ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ) =
        (∑ k ∈ Icc 2 m,
          ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ)) +
        (∑ k ∈ Icc (m + 1) (2 * m),
          ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ)) := by
    have hdisj : Disjoint (Icc 2 m) (Icc (m + 1) (2 * m)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (Finset.mem_Icc.mp hx1).2
      have := (Finset.mem_Icc.mp hx2).1
      omega
    have hunion : Icc 2 m ∪ Icc (m + 1) (2 * m) = Icc 2 (2 * m) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hsum1 :
      ∑ k ∈ Icc 2 m,
          ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ) <
        (2 : ℝ) ^ (m + 1) := by
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hm2 : 2 ≤ m := by omega
      calc ∑ k ∈ Icc 2 m,
              ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ)
          ≤ ∑ k ∈ Icc 2 m, (2 : ℝ) ^ k / ((k : ℝ) - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            exact (primeCounting_two_pow_sub_lt hk2).le
        _ ≤ ∑ k ∈ Icc 2 m, (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
              linarith
            exact div_le_self (by positivity) hk1
        _ = (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ 2 := sum_two_pow_Icc 2 m hm2
        _ < (2 : ℝ) ^ (m + 1) := by norm_num
  have hsum2 :
      ∑ k ∈ Icc (m + 1) (2 * m),
          ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ) <
        (2 : ℝ) ^ (2 * m + 1) / (m : ℝ) := by
    have hne : (Icc (m + 1) (2 * m)).Nonempty := ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc ∑ k ∈ Icc (m + 1) (2 * m),
              ((Nat.primeCounting (2 ^ k) - Nat.primeCounting (2 ^ (k - 1)) : ℕ) : ℝ)
        < ∑ k ∈ Icc (m + 1) (2 * m), (2 : ℝ) ^ k / ((k : ℝ) - 1) := by
          refine Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ ?_
          have hk2 : 2 ≤ k := by
            have := (Finset.mem_Icc.mp hk).1
            omega
          exact primeCounting_two_pow_sub_lt hk2
      _ ≤ ∑ k ∈ Icc (m + 1) (2 * m), (2 : ℝ) ^ k / (m : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hle : (m : ℝ) ≤ (k : ℝ) - 1 := by
            have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
            linarith
          exact div_le_div_of_nonneg_left (by positivity) hm_pos hle
      _ = (∑ k ∈ Icc (m + 1) (2 * m), (2 : ℝ) ^ k) / (m : ℝ) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ = ((2 : ℝ) ^ (2 * m + 1) - (2 : ℝ) ^ (m + 1)) / (m : ℝ) := by
          rw [sum_two_pow_Icc (m + 1) (2 * m) (by omega)]
      _ < (2 : ℝ) ^ (2 * m + 1) / (m : ℝ) := by
          refine div_lt_div_of_pos_right ?_ hm_pos
          have : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
          linarith
  linarith

private lemma exists_four_pow_sandwich {x : ℝ} (hx : 1 < x) :
    ∃ m : ℕ, 1 ≤ m ∧ (4 : ℝ) ^ (m - 1) < x ∧ x ≤ (4 : ℝ) ^ m := by
  let S : Finset ℕ := (Finset.range (⌈x⌉₊ + 1)).filter (fun n ↦ x ≤ (4 : ℝ) ^ n)
  have hS_ne : S.Nonempty := by
    refine ⟨⌈x⌉₊, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    calc x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      _ ≤ (4 : ℝ) ^ ⌈x⌉₊ := by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 4)).le
  let m := S.min' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  have hxm : x ≤ (4 : ℝ) ^ m := (Finset.mem_filter.mp hm_mem).2
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, pow_zero] at hxm
    linarith
  have hprev : (4 : ℝ) ^ (m - 1) < x := by
    by_contra hnot
    push Not at hnot
    have hsub_mem : m - 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hnot⟩
      have hm_lt : m < ⌈x⌉₊ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      omega
    have := Finset.min'_le S (m - 1) hsub_mem
    omega
  exact ⟨m, hm_pos, hprev, hxm⟩

/-- Explicit real-variable prime density upper bound: for every real number $x > 1$,
$\frac{\pi(\lfloor x \rfloor)}{x} < \frac{1}{x} + \frac{4}{\sqrt{x}} + \frac{8}{\log_4 x}$. -/
theorem primeCounting_div_lt {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) / x <
      1 / x + 4 / Real.sqrt x + 8 / Real.logb 4 x := by
  obtain ⟨m, hm, hlo, hhi⟩ := exists_four_pow_sandwich hx
  have hx_pos : 0 < x := by linarith
  have hfloor_le : ⌊x⌋₊ ≤ 4 ^ m := Nat.floor_le_of_le (by exact_mod_cast hhi)
  have hpi_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Nat.primeCounting (4 ^ m) : ℝ) :=
    Nat.cast_le.mpr (Nat.monotone_primeCounting hfloor_le)
  have hpi_bound := primeCounting_four_pow_lt hm
  have hlogb_pos : 0 < Real.logb 4 x := Real.logb_pos (by norm_num) hx
  have hlogb_le_m : Real.logb 4 x ≤ (m : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hx_pos]
    simpa [Real.rpow_natCast] using hhi
  have hm_lt_logb : (m : ℝ) < 1 + Real.logb 4 x := by
    have hlt : ((m - 1 : ℕ) : ℝ) < Real.logb 4 x := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx_pos]
      simpa [Real.rpow_natCast] using hlo
    rw [Nat.cast_sub hm, Nat.cast_one] at hlt
    linarith
  have hpow1 : (2 : ℝ) ^ (m + 1) < 4 * Real.sqrt x := by
    have hrpow : (2 : ℝ) ^ (m + 1) < (2 : ℝ) ^ (2 + Real.logb 4 x) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      push_cast
      linarith
    have h2id : (2 : ℝ) ^ (2 + Real.logb 4 x) = 4 * Real.sqrt x := by
      rw [Real.rpow_add (by norm_num), Real.rpow_two]
      have h4_2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hlog_eq : Real.logb 4 x = Real.logb 2 x / 2 := by
        rw [Real.logb, Real.logb, h4_2, Real.log_rpow (by norm_num)]
        ring
      rw [hlog_eq, div_eq_mul_inv, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
        (by norm_num) hx_pos, Real.sqrt_eq_rpow]
      norm_num
    linarith
  have hpow2 : (2 : ℝ) ^ (2 * m + 1) < 8 * x := by
    have h4pow : (4 : ℝ) ^ m = 4 * (4 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h2eq : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_succ', pow_mul]
      norm_num
    linarith
  have hterm2 : (2 : ℝ) ^ (2 * m + 1) / (m : ℝ) < 8 * x / Real.logb 4 x := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc (2 : ℝ) ^ (2 * m + 1) / (m : ℝ)
        < (8 * x) / (m : ℝ) := div_lt_div_of_pos_right hpow2 hm_pos
      _ ≤ (8 * x) / Real.logb 4 x :=
          div_le_div_of_nonneg_left (by positivity) hlogb_pos hlogb_le_m
  have hnum : (Nat.primeCounting ⌊x⌋₊ : ℝ) < 1 + 4 * Real.sqrt x + 8 * x / Real.logb 4 x := by
    linarith
  have hdiv := div_lt_div_of_pos_right hnum hx_pos
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hrewrite :
      (1 + 4 * Real.sqrt x + 8 * x / Real.logb 4 x) / x =
        1 / x + 4 / Real.sqrt x + 8 / Real.logb 4 x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    calc (1 + 4 * Real.sqrt x + 8 * x / Real.logb 4 x) / x
        = 1 / x + 4 * Real.sqrt x / (Real.sqrt x * Real.sqrt x) +
            (8 * x / Real.logb 4 x) / x := by
          rw [add_div, add_div, hsq]
      _ = 1 / x + 4 / Real.sqrt x + 8 / Real.logb 4 x := by
          rw [mul_div_mul_right _ _ hsqrt_ne, div_div, mul_comm (Real.logb 4 x) x, ← div_div,
            mul_div_cancel_right₀ _ hx_ne]
  rwa [hrewrite] at hdiv

/-- **Proposition 2.1 (`Prop: ZeroDense`)**: The set of prime numbers has asymptotic density zero,
i.e., $\lim_{x \to \infty} \frac{\pi(\lfloor x \rfloor)}{x} = 0$. -/
theorem tendsto_primeCounting_div_atTop :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ 1 / x + 4 / Real.sqrt x + 8 / Real.logb 4 x) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht2 : Tendsto (fun x : ℝ ↦ 4 / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have ht3 : Tendsto (fun x : ℝ ↦ 8 / Real.logb 4 x) atTop (𝓝 0) := by
      have hlogb : Tendsto (fun x : ℝ ↦ Real.logb 4 x) atTop atTop :=
        (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num)))
      exact tendsto_const_nhds.div_atTop hlogb
    simpa using (ht1.add ht2).add ht3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (primeCounting_div_lt hx).le

/-- Natural-number version of Proposition 2.1 (`Prop: ZeroDense`):
$\lim_{n \to \infty} \frac{\pi(n)}{n} = 0$. -/
theorem tendsto_primeCounting_div_nat_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hcomp := tendsto_primeCounting_div_atTop.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr fun n ↦ ?_
  simp

end Papers.arxiv_2411_03330
