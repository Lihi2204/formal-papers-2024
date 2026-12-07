module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pang Ern, "Finding Squares in a
   Product of Squares", arXiv:2411.00012, https://arxiv.org/abs/2411.00012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
public import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
public import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2411_00012.ValuationBounds

import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Analytic Number Theory Bounds for Shifted-Square Products

Formalization in Lean 4 under standard Lean axioms of Section 3 (`lines 260–492`) of Thang Pang
Ern, *Finding Squares in a Product involving Squares*, `arXiv:2411.00012v2`
(`main.tex`).

This module develops:
1. **Prime Number Theorem, Bertrand's postulate, and progression prime counts (`lines 262–288`)**:
   the rational Prime Number Theorem $\pi(n) \sim n / \log n$ and its $(1 + \varepsilon)$ upper
   bound (`Papers.«arxiv-2411.00012».tendsto_primeCounting_div_div_log`,
   `Papers.«arxiv-2411.00012».isEquivalent_primeCounting_div_log`,
   `Papers.«arxiv-2411.00012».exists_primeCounting_lt_one_add_mul_div_log`), strict Bertrand's
   postulate $n < p < 2 n$ for $n > 1$ (`Papers.«arxiv-2411.00012».exists_prime_lt_and_lt_two_mul`),
   the finite-interval identity for `Nat.primeCountingMod`
   (`Papers.«arxiv-2411.00012».primeCountingMod_natCast_eq`), the $n = 11$ sharpness example for
   the standing squareness assumption `IsSquare (sqPlusOneProd n)` in Eq. (38)
   (`Papers.«arxiv-2411.00012».sharpness_sum_padicValNat_factorial_mul_log_eleven`), and the
   inequality for $\sum_{p \le n,\, p \not\equiv 1 \pmod 4} v_p(n!) \log p$ when $P_n$ is
   a square (`Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt`,
   `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_le`).
2. **Combined prime-sum inequality and Chebyshev function bounds (`lines 350–457`)**:
   the bound on $(n - 1) \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \log p / (p - 1)$
   (`Papers.«arxiv-2411.00012».sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt`),
   von Mangoldt and Chebyshev inequalities (`Papers.«arxiv-2411.00012».vonMangoldt_eq_ite`,
   `Papers.«arxiv-2411.00012».theta_le_psi`,
   `Papers.«arxiv-2411.00012».theta_le_primeCounting_mul_log`,
   `Papers.«arxiv-2411.00012».sum_Ioo_prime_log_le_theta_two_mul_sub_one`), and both the
   asymptotic and explicit upper bounds on
   `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne` when $P_n$ is a square
   (`Papers.«arxiv-2411.00012».exists_sumLogDivPredNotModFourOne_lt_four_add_log_two_div_four_add`,
   `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge`).
3. **Asymptotic growth and divergence (`lines 460–492`)**:
   the Mertens-type estimate $\sum_{p \le n} \log p / (p - 1) = \log n + O(1)$
   (`Papers.«arxiv-2411.00012».sumLogDivPred_sub_mertensFirstSum_isBigO`,
   `Papers.«arxiv-2411.00012».sumLogDivPred_sub_log_isBigO`), divergence of
   $\sum_{p \le n} \log p / (p - 1)$ (`Papers.«arxiv-2411.00012».tendsto_sumLogDivPred_atTop`,
   `Papers.«arxiv-2411.00012».not_summable_prime_log_div_pred`), and divergence of the harmonic
   series (`Papers.«arxiv-2411.00012».tendsto_harmonic_sum_atTop`,
   `Papers.«arxiv-2411.00012».not_summable_one_div_natCast`).

## Main declarations

- **Prime Number Theorem, Bertrand's postulate, and progression counts**:
  - `Papers.«arxiv-2411.00012».tendsto_primeCounting_div_div_log`,
    `Papers.«arxiv-2411.00012».isEquivalent_primeCounting_div_log`,
    `Papers.«arxiv-2411.00012».exists_primeCounting_lt_one_add_mul_div_log`.
  - `Papers.«arxiv-2411.00012».exists_prime_lt_and_lt_two_mul`.
  - `Papers.«arxiv-2411.00012».primeCountingMod_natCast_eq`,
    `Papers.«arxiv-2411.00012».primeCounting_eq_primeCountingMod_one_add_card_not_mod_four_eq_one`.
  - `Papers.«arxiv-2411.00012».sharpness_sum_padicValNat_factorial_mul_log_eleven`,
    `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt`,
    `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_le`.
- **Combined inequality, Chebyshev functions, and restricted prime-sum upper bounds**:
  - `Papers.«arxiv-2411.00012».sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt`.
  - `Papers.«arxiv-2411.00012».vonMangoldt_eq_ite`, `Papers.«arxiv-2411.00012».theta_le_psi`,
    `Papers.«arxiv-2411.00012».theta_le_primeCounting_mul_log`,
    `Papers.«arxiv-2411.00012».sum_Ioo_prime_log_le_theta_two_mul_sub_one`.
  - `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne`,
    `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_def`,
    `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_zero`,
    `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_one`,
    `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_two`,
    `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_nonneg`,
    `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_mono`,
    `Papers.«arxiv-2411.00012».exists_sumLogDivPredNotModFourOne_lt_four_add_log_two_div_four_add`,
    `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge`.
- **Asymptotic $\log n + O(1)$ bound and divergence**:
  - `Papers.«arxiv-2411.00012».sumLogDivPred`, `Papers.«arxiv-2411.00012».sumLogDivPred_def`,
    `Papers.«arxiv-2411.00012».sumLogDivPred_zero`, `Papers.«arxiv-2411.00012».sumLogDivPred_one`,
    `Papers.«arxiv-2411.00012».sumLogDivPred_two`, `Papers.«arxiv-2411.00012».sumLogDivPred_nonneg`,
    `Papers.«arxiv-2411.00012».sumLogDivPred_mono`,
    `Papers.«arxiv-2411.00012».sumLogDivPred_sub_mertensFirstSum_isBigO`,
    `Papers.«arxiv-2411.00012».sumLogDivPred_sub_log_isBigO`,
    `Papers.«arxiv-2411.00012».tendsto_sumLogDivPred_atTop`,
    `Papers.«arxiv-2411.00012».not_summable_prime_log_div_pred`,
    `Papers.«arxiv-2411.00012».tendsto_harmonic_sum_atTop`,
    `Papers.«arxiv-2411.00012».not_summable_one_div_natCast`.

## Source correspondence

Corresponds to `main.tex` (`lines 260–492`):
- Prime counting function and Prime Number Theorem Eq. (37) (`lines 262–269`) and PNT upper
  bound Eq. (73) (`lines 426–430`):
  `Papers.«arxiv-2411.00012».tendsto_primeCounting_div_div_log`,
  `Papers.«arxiv-2411.00012».isEquivalent_primeCounting_div_log`,
  `Papers.«arxiv-2411.00012».exists_primeCounting_lt_one_add_mul_div_log`.
- Bertrand's postulate (`lines 270–272`, `\label{bertrand's postulate}`):
  `Papers.«arxiv-2411.00012».exists_prime_lt_and_lt_two_mul`.
- Modified prime counting function and Eq. (38) (`lines 274–288`, `\label{theorem will not prove}`):
  `Papers.«arxiv-2411.00012».primeCountingMod_natCast_eq`,
  `Papers.«arxiv-2411.00012».primeCounting_eq_primeCountingMod_one_add_card_not_mod_four_eq_one`,
  `Papers.«arxiv-2411.00012».sharpness_sum_padicValNat_factorial_mul_log_eleven`,
  `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt`,
  `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_le`.
- Combined prime-sum inequality Eqs. (62)–(66) (`lines 350–380`):
  `Papers.«arxiv-2411.00012».sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt`.
- Von Mangoldt and Chebyshev functions Eqs. (67)–(72) (`lines 381–425`,
  `\label{theta bounded by psi lemma}`): `Papers.«arxiv-2411.00012».vonMangoldt_eq_ite`,
  `Papers.«arxiv-2411.00012».theta_le_psi`,
  `Papers.«arxiv-2411.00012».theta_le_primeCounting_mul_log`,
  `Papers.«arxiv-2411.00012».sum_Ioo_prime_log_le_theta_two_mul_sub_one`.
- Upper bound on $\sum_{p \le n,\, p \not\equiv 1 \pmod 4} \log p / (p - 1)$ Eqs. (75)–(79)
  (`lines 431–451`, `\label{upper bound for logpp-1 p equiv 3 mod 4}`):
  `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne`,
  `Papers.«arxiv-2411.00012».exists_sumLogDivPredNotModFourOne_lt_four_add_log_two_div_four_add`,
  `Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge`.
- Big-O asymptotic Eq. (81) (`lines 460–477`, `\label{big o theorem}`), divergence Eq. (84)
  (`lines 478–483`, `\label{logpp-1 sum diverges}`), and harmonic series Eq. (85)
  (`lines 485–492`): `Papers.«arxiv-2411.00012».sumLogDivPred_sub_log_isBigO`,
  `Papers.«arxiv-2411.00012».tendsto_sumLogDivPred_atTop`,
  `Papers.«arxiv-2411.00012».not_summable_prime_log_div_pred`,
  `Papers.«arxiv-2411.00012».tendsto_harmonic_sum_atTop`,
  `Papers.«arxiv-2411.00012».not_summable_one_div_natCast`.
-/

@[expose] public section

open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2411_00012

/-! ### Prime Number Theorem, Bertrand's postulate, and progression counts -/

/-- **Prime Number Theorem** on $\mathbb{N}$: $\pi(n) / (n / \log n) \to 1$ as $n \to \infty$. -/
theorem tendsto_primeCounting_div_div_log :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hcomp := Nat.tendsto_primeCounting_floor_div_div_log.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr fun n ↦ ?_
  simp

/-- **Prime Number Theorem** in asymptotic equivalence form: $\pi(n) \sim n / \log n$. -/
theorem isEquivalent_primeCounting_div_log :
    (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) := by
  refine Asymptotics.isEquivalent_iff_tendsto_one ?_ |>.mpr tendsto_primeCounting_div_div_log
  refine (Filter.eventually_ge_atTop 2).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact (div_pos hn_pos hlog_pos).ne'

/-- For every $\varepsilon > 0$, $\pi(n) < (1 + \varepsilon) n / \log n$ for all sufficiently large
$n \in \mathbb{N}$. -/
theorem exists_primeCounting_lt_one_add_mul_div_log {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n : ℕ, M < n →
      (Nat.primeCounting n : ℝ) < (1 + ε) * ((n : ℝ) / Real.log (n : ℝ)) := by
  have htend := tendsto_primeCounting_div_div_log
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_of_lt ((le_max_left N 2).trans_lt hn)
  have hn2 : 2 < n := (le_max_right N 2).trans_lt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdiv_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  have hdist := hN n hnN
  rw [Real.dist_eq, abs_lt] at hdist
  have hlt : (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) < 1 + ε := by linarith
  exact (div_lt_iff₀ hdiv_pos).mp hlt

/-- **Bertrand's postulate** (strict upper bound): for every $n > 1$, there exists a prime $p$
such that $n < p < 2 n$. -/
theorem exists_prime_lt_and_lt_two_mul {n : ℕ} (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, hnp, lt_of_le_of_ne hp2n ?_⟩
  rintro rfl
  exact Nat.not_prime_mul (by omega : 2 ≠ 1) (by omega : n ≠ 1) hp

/-- On natural-number cutoffs $n \in \mathbb{N}$, `Nat.primeCountingMod (n : ℝ) b a` counts primes
$p \in [1, n]$ satisfying $p \equiv a \pmod b$. -/
theorem primeCountingMod_natCast_eq (n b : ℕ) (a : ℤ) :
    Nat.primeCountingMod (n : ℝ) b a =
      ((Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (b : ℤ)])).card := by
  rw [Nat.primeCountingMod_def, Nat.floor_natCast]

/-- Partition of $\pi(n)$ into primes $p \equiv 1 \pmod 4$ and primes $p \not\equiv 1 \pmod 4$. -/
theorem primeCounting_eq_primeCountingMod_one_add_card_not_mod_four_eq_one (n : ℕ) :
    Nat.primeCounting n =
      Nat.primeCountingMod (n : ℝ) 4 1 +
        ((Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1)).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one,
    primeCountingMod_natCast_eq]
  have hcongr :
      (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (1 : ℤ) [ZMOD (4 : ℕ)]) =
        (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 = 1) := by
    ext p
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
    · have hmod : p ≡ 1 [MOD 4] := Int.natCast_modEq_iff.mp h3
      exact hmod
    · exact Int.natCast_modEq_iff.mpr h3
  rw [hcongr]
  have hsum := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 n).filter Nat.Prime) (fun p : ℕ ↦ p % 4 = 1) (fun _ : ℕ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter] at hsum
  exact hsum.symm

private lemma padicValNat_prime_pow_mul_of_not_dvd {p k m : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    padicValNat p (p ^ k * m) = k := by
  have hm0 : m ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp,
    Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- Hypothesis-sharpness example at $n = 11$ ($P_{11}$ non-square) showing that the standing
squareness assumption `IsSquare (sqPlusOneProd n)` in Eq. (38) cannot be omitted. -/
theorem sharpness_sum_padicValNat_factorial_mul_log_eleven :
    (1 / 2 : ℝ) * (⌈(11 : ℝ) / 2⌉₊ : ℝ) * Real.log 2 +
        Real.log ((11 : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (11 : ℝ) 4 1 : ℝ) +
        (1 / 2 : ℝ) *
          ∑ p ∈ (Finset.Ioo 11 (2 * 11)).filter Nat.Prime,
            (padicValNat p (sqPlusOneProd 11) : ℝ) * Real.log p <
      ∑ p ∈ (Finset.Icc 1 11).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1),
        (padicValNat p (Nat.factorial 11) : ℝ) * Real.log p := by
  have h11 : sqPlusOneProd 11 = 2 ^ 6 * 5 ^ 5 * 13 ^ 2 * 17 * 37 * 41 * 61 * 101 := by
    norm_num [sqPlusOneProd_succ, sqPlusOneProd_zero]
  have hset_lhs :
      (Finset.Icc 1 11).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1) = {2, 3, 7, 11} := by
    decide
  have hset_rhs : (Finset.Ioo 11 (2 * 11)).filter Nat.Prime = {13, 17, 19} := by
    decide
  have hpi_mod : Nat.primeCountingMod ((11 : ℕ) : ℝ) 4 1 = 1 := by
    rw [primeCountingMod_natCast_eq]
    decide
  have hceil11 : ⌈(11 : ℝ) / 2⌉₊ = 6 := by
    refine (Nat.ceil_eq_iff (by norm_num)).mpr ?_
    norm_num
  have hfac11 : Nat.factorial 11 = 2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 * 11 := by
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  have hval_fac2 : padicValNat 2 (Nat.factorial 11) = 8 := by
    have heq : Nat.factorial 11 = 2 ^ 8 * (3 ^ 4 * 5 ^ 2 * 7 * 11) := by linarith [hfac11]
    rw [heq]
    exact padicValNat_prime_pow_mul_of_not_dvd Nat.prime_two (by decide)
  have hval_fac3 : padicValNat 3 (Nat.factorial 11) = 4 := by
    have heq : Nat.factorial 11 = 3 ^ 4 * (2 ^ 8 * 5 ^ 2 * 7 * 11) := by linarith [hfac11]
    rw [heq]
    exact padicValNat_prime_pow_mul_of_not_dvd Nat.prime_three (by decide)
  have hval_fac7 : padicValNat 7 (Nat.factorial 11) = 1 := by
    have heq : Nat.factorial 11 = 7 ^ 1 * (2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 11) := by linarith [hfac11]
    rw [heq]
    exact padicValNat_prime_pow_mul_of_not_dvd (by decide) (by decide)
  have hval_fac11 : padicValNat 11 (Nat.factorial 11) = 1 := by
    have heq : Nat.factorial 11 = 11 ^ 1 * (2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7) := by linarith [hfac11]
    rw [heq]
    exact padicValNat_prime_pow_mul_of_not_dvd (by decide) (by decide)
  have hval_p13 : padicValNat 13 (sqPlusOneProd 11) = 2 := by
    have heq : sqPlusOneProd 11 = 13 ^ 2 * (2 ^ 6 * 5 ^ 5 * 17 * 37 * 41 * 61 * 101) := by
      linarith [h11]
    rw [heq]
    exact padicValNat_prime_pow_mul_of_not_dvd (by decide) (by decide)
  have hval_p17 : padicValNat 17 (sqPlusOneProd 11) = 1 := by
    have heq : sqPlusOneProd 11 = 17 ^ 1 * (2 ^ 6 * 5 ^ 5 * 13 ^ 2 * 37 * 41 * 61 * 101) := by
      linarith [h11]
    rw [heq]
    exact padicValNat_prime_pow_mul_of_not_dvd (by decide) (by decide)
  have hval_p19 : padicValNat 19 (sqPlusOneProd 11) = 0 := by
    have hp19 : Nat.Prime 19 := by decide
    rw [h11, Nat.padicValNat_def, ← Nat.factorization_def _ hp19]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hlhs_eq :
      ∑ p ∈ (Finset.Icc 1 11).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1),
        (padicValNat p (Nat.factorial 11) : ℝ) * Real.log p =
      8 * Real.log 2 + 4 * Real.log 3 + Real.log 7 + Real.log 11 := by
    rw [hset_lhs]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hval_fac2, hval_fac3,
      hval_fac7, hval_fac11]
    push_cast
    ring
  have hrhs_eq :
      (1 / 2 : ℝ) * (⌈(11 : ℝ) / 2⌉₊ : ℝ) * Real.log 2 +
        Real.log ((11 : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (11 : ℝ) 4 1 : ℝ) +
        (1 / 2 : ℝ) *
          ∑ p ∈ (Finset.Ioo 11 (2 * 11)).filter Nat.Prime,
            (padicValNat p (sqPlusOneProd 11) : ℝ) * Real.log p =
      3 * Real.log 2 + Real.log 122 + Real.log 13 + (1 / 2 : ℝ) * Real.log 17 := by
    have hpi_mod' : Nat.primeCountingMod (11 : ℝ) 4 1 = 1 := by
      simpa only [Nat.cast_ofNat] using hpi_mod
    rw [hset_rhs, hpi_mod', hceil11]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hval_p13, hval_p17, hval_p19]
    push_cast
    norm_num
    ring
  rw [hlhs_eq, hrhs_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog17_lt : Real.log 17 < 2 * Real.log 5 := by
    have hpow : Real.log ((5 : ℝ) ^ (2 : ℕ)) = 2 * Real.log 5 := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [← hpow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlog_prod :
      Real.log 122 + Real.log 13 + Real.log 5 < 5 * Real.log 2 + 4 * Real.log 3 + Real.log 7 +
        Real.log 11 := by
    have h1 : Real.log 122 + Real.log 13 = Real.log (122 * 13) :=
      (Real.log_mul (by norm_num) (by norm_num)).symm
    have h2 : Real.log (122 * 13) + Real.log 5 = Real.log (122 * 13 * 5) :=
      (Real.log_mul (by norm_num) (by norm_num)).symm
    have h3 :
        5 * Real.log 2 + 4 * Real.log 3 + Real.log 7 + Real.log 11 =
          Real.log (2 ^ 5 * 3 ^ 4 * 7 * 11) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [h1, h2, h3]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Strict inequality underlying Eq. (38) when $P_n$ is a square and $n \ge 1$. -/
theorem sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt {n : ℕ} (hn : 1 ≤ n)
    (hsq : IsSquare (sqPlusOneProd n)) :
    ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1),
        (padicValNat p n.factorial : ℝ) * Real.log p <
      (1 / 2 : ℝ) * (⌈(n : ℝ) / 2⌉₊ : ℝ) * Real.log 2 +
        Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (n : ℝ) 4 1 : ℝ) +
        (1 / 2 : ℝ) *
          ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime,
            (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num [sqPlusOneProd_succ, sqPlusOneProd_zero] at hsq
    rcases hsq with ⟨_ | _ | m, hm⟩
    · simp at hm
    · simp at hm
    · simp only [Nat.add_mul, Nat.mul_add] at hm
      omega
  set P_le := (Finset.Icc 1 n).filter Nat.Prime
  set P_not1 := (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1)
  set P_1 := (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 = 1)
  set P_below := Nat.primesBelow (2 * n)
  set P_mid := (Finset.Ioo n (2 * n)).filter Nat.Prime
  let g : ℕ → ℝ := fun p ↦ (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p
  have hlog_main := sum_padicValNat_factorial_mul_log_lt hn hsq
  have hlhs_part :
      ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log p =
        (∑ p ∈ P_not1, (padicValNat p n.factorial : ℝ) * Real.log p) +
          (∑ p ∈ P_1, (padicValNat p n.factorial : ℝ) * Real.log p) := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    have hpart := Finset.sum_filter_add_sum_filter_not P_le (fun p : ℕ ↦ p % 4 ≠ 1)
      (fun p : ℕ ↦ (padicValNat p n.factorial : ℝ) * Real.log p)
    have hnot_eq : P_le.filter (fun p : ℕ ↦ ¬ p % 4 ≠ 1) = P_1 := by
      ext p
      simp only [P_le, P_1, Finset.mem_filter, ne_eq, not_not]
      tauto
    have hne_eq : P_le.filter (fun p : ℕ ↦ p % 4 ≠ 1) = P_not1 := by
      ext p
      simp only [P_le, P_not1, Finset.mem_filter]
      tauto
    rw [hne_eq, hnot_eq] at hpart
    exact hpart.symm
  have hrhs_part :
      ∑ p ∈ P_below, g p =
        g 2 + (∑ p ∈ P_1, g p) + (∑ p ∈ P_mid, g p) := by
    have h2_mem : 2 ∈ P_below := by
      dsimp only [P_below]
      exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
    have hsub1 : P_1 ⊆ P_below.erase 2 := by
      intro p hp
      simp only [P_1, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_erase, Nat.mem_primesBelow]
      exact ⟨by omega, by omega, hp.2.1⟩
    have hsub_mid : P_mid ⊆ (P_below.erase 2) \ P_1 := by
      intro p hp
      simp only [P_mid, Finset.mem_filter, Finset.mem_Ioo] at hp
      have hnp : n < p := hp.1.1
      rw [Finset.mem_sdiff, Finset.mem_erase, Nat.mem_primesBelow]
      refine ⟨⟨by omega, hp.1.2, hp.2⟩, ?_⟩
      simp only [P_1, Finset.mem_filter, Finset.mem_Icc]
      omega
    have hzero_rest : ∀ p ∈ ((P_below.erase 2) \ P_1) \ P_mid, g p = 0 := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_erase, P_1, P_mid,
        Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hp
      have hp_below := Nat.mem_primesBelow.mp hp.1.1.2
      have hp_prime : p.Prime := hp_below.2
      have hp2 : p ≠ 2 := hp.1.1.1
      have hp_le_n : p ≤ n := by
        by_contra! hgt
        exact hp.2 ⟨⟨hgt, hp_below.1⟩, hp_prime⟩
      have hmod_ne1 : p % 4 ≠ 1 := by
        intro h1
        exact hp.1.2 ⟨⟨hp_prime.one_le, hp_le_n⟩, hp_prime, h1⟩
      dsimp [g]
      rw [padicValNat_sqPlusOneProd_eq_zero_of_mod_four_ne_one hp_prime hp2 hmod_ne1]
      simp
    have h1 := Finset.add_sum_erase P_below g h2_mem
    have h2 := Finset.sum_sdiff (f := g) hsub1
    have h3 := Finset.sum_sdiff (f := g) hsub_mid
    rw [Finset.sum_eq_zero hzero_rest, zero_add] at h3
    linarith
  have hmod1_sum :
      ∑ p ∈ P_1,
        ((1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) -
          (padicValNat p n.factorial : ℝ)) * Real.log p ≤
      Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (n : ℝ) 4 1 : ℝ) := by
    have hcard_eq : P_1.card = Nat.primeCountingMod (n : ℝ) 4 1 := by
      rw [primeCountingMod_natCast_eq]
      congr 1
      ext p
      simp only [P_1, Finset.mem_filter]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, Int.natCast_modEq_iff.mpr h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, Int.natCast_modEq_iff.mp h3⟩⟩
    calc
      ∑ p ∈ P_1,
          ((1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) -
            (padicValNat p n.factorial : ℝ)) * Real.log p
          ≤ ∑ _ ∈ P_1, Real.log ((n : ℝ) ^ 2 + 1) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            simp only [P_1, Finset.mem_filter] at hp
            have hlogp_pos : 0 < Real.log (p : ℝ) :=
              Real.log_pos (by exact_mod_cast hp.2.1.one_lt)
            have hbound := half_padicValNat_sqPlusOneProd_sub_factorial_le_log_div
              (n := n) hp.2.1 hp.2.2
            have hmul := mul_le_mul_of_nonneg_right hbound hlogp_pos.le
            rwa [div_mul_cancel₀ _ hlogp_pos.ne'] at hmul
      _ = Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (n : ℝ) 4 1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hcard_eq]
  have h2_eq :
      (1 / 2 : ℝ) * g 2 = (1 / 2 : ℝ) * (⌈(n : ℝ) / 2⌉₊ : ℝ) * Real.log 2 := by
    dsimp [g]
    rw [padicValNat_two_sqPlusOneProd_eq_ceil_div_two]
    ring
  have hsplit_mod1 :
      ∑ p ∈ P_1,
        ((1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) -
          (padicValNat p n.factorial : ℝ)) * Real.log p =
      (1 / 2 : ℝ) * ∑ p ∈ P_1, g p -
        ∑ p ∈ P_1, (padicValNat p n.factorial : ℝ) * Real.log p := by
    dsimp [g]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  change _ < (1 / 2 : ℝ) * (⌈(n : ℝ) / 2⌉₊ : ℝ) * Real.log 2 +
    Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (n : ℝ) 4 1 : ℝ) +
    (1 / 2 : ℝ) * ∑ p ∈ P_mid, g p
  change _ < (1 / 2 : ℝ) * ∑ p ∈ P_below, g p at hlog_main
  rw [hlhs_part, hrhs_part] at hlog_main
  linarith

/-- Non-strict form matching Eq. (38) verbatim when $P_n$ is a square and $n \ge 1$. -/
theorem sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_le {n : ℕ} (hn : 1 ≤ n)
    (hsq : IsSquare (sqPlusOneProd n)) :
    ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1),
        (padicValNat p n.factorial : ℝ) * Real.log p ≤
      (1 / 2 : ℝ) * (⌈(n : ℝ) / 2⌉₊ : ℝ) * Real.log 2 +
        Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (n : ℝ) 4 1 : ℝ) +
        (1 / 2 : ℝ) *
          ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime,
            (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p :=
  (sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt hn hsq).le

/-! ### Combined prime-sum inequality and Chebyshev function bounds -/

/-- Combined prime-sum inequality of Section 3 (`lines 350–380`, Eq. (62)): if $n \ge 1$ and $P_n$
is a square, then
$(n - 1) \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1} <
  (n + 1)\frac{\log 2}{4} + \log(n^2 + 1)\pi(n) + \sum_{n < p < 2 n} \log p$. -/
theorem sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt {n : ℕ} (hn : 1 ≤ n)
    (hsq : IsSquare (sqPlusOneProd n)) :
    ((n : ℝ) - 1) *
        ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1),
          Real.log (p : ℝ) / ((p : ℝ) - 1) <
      ((n : ℝ) + 1) * (Real.log 2 / 4) +
        Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCounting n : ℝ) +
        ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) := by
  set P_not1 := (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1)
  set P_mid := (Finset.Ioo n (2 * n)).filter Nat.Prime
  have hmain := sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt hn hsq
  have hlhs_le :
      ((n : ℝ) - 1) * ∑ p ∈ P_not1, Real.log (p : ℝ) / ((p : ℝ) - 1) -
          Real.log ((n : ℝ) ^ 2 + 1) * (P_not1.card : ℝ) ≤
        ∑ p ∈ P_not1, (padicValNat p n.factorial : ℝ) * Real.log p := by
    have hconst :
        Real.log ((n : ℝ) ^ 2 + 1) * (P_not1.card : ℝ) =
          ∑ _ ∈ P_not1, Real.log ((n : ℝ) ^ 2 + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hrew :
        ((n : ℝ) - 1) * ∑ p ∈ P_not1, Real.log (p : ℝ) / ((p : ℝ) - 1) -
            Real.log ((n : ℝ) ^ 2 + 1) * (P_not1.card : ℝ) =
          ∑ p ∈ P_not1,
            (((n : ℝ) - 1) / ((p : ℝ) - 1) -
              Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum, hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [P_not1, Finset.mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.1.two_le
      have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hlogp_ne : Real.log (p : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.2.1.one_lt)).ne'
      field_simp
    rw [hrew]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [P_not1, Finset.mem_filter, Finset.mem_Icc] at hp
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.2.1.one_lt)
    exact mul_le_mul_of_nonneg_right
      (sub_one_div_sub_one_sub_log_sq_add_one_le_padicValNat_factorial hp.2.1 hp.1.2)
      hlogp_pos.le
  have hmid_le :
      (1 / 2 : ℝ) * ∑ p ∈ P_mid, (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p ≤
        ∑ p ∈ P_mid, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [P_mid, Finset.mem_filter, Finset.mem_Ioo] at hp
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.2.one_lt)
    have halpha : (padicValNat p (sqPlusOneProd n) : ℝ) ≤ 2 := by
      exact_mod_cast padicValNat_sqPlusOneProd_le_two_of_gt hp.2 hp.1.1
    nlinarith
  have hceil_le :
      (1 / 2 : ℝ) * (⌈(n : ℝ) / 2⌉₊ : ℝ) * Real.log 2 ≤ ((n : ℝ) + 1) * (Real.log 2 / 4) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hceil_nat : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
      rw [← padicValNat_two_sqPlusOneProd_eq_ceil_div_two, padicValNat_two_sqPlusOneProd]
    have hceil_real : (⌈(n : ℝ) / 2⌉₊ : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      rw [hceil_nat]
      have hdiv : ((n + 1) / 2 : ℕ) * 2 ≤ n + 1 := Nat.div_mul_le_self (n + 1) 2
      have hdiv_real : (((n + 1) / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) + 1 := by exact_mod_cast hdiv
      linarith
    nlinarith
  have hpi_comb :
      Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCountingMod (n : ℝ) 4 1 : ℝ) +
          Real.log ((n : ℝ) ^ 2 + 1) * (P_not1.card : ℝ) =
        Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCounting n : ℝ) := by
    have hpart := primeCounting_eq_primeCountingMod_one_add_card_not_mod_four_eq_one n
    have hpart_real :
        (Nat.primeCounting n : ℝ) =
          (Nat.primeCountingMod (n : ℝ) 4 1 : ℝ) + (P_not1.card : ℝ) := by
      exact_mod_cast hpart
    rw [hpart_real]
    ring
  linarith

/-- Piecewise evaluation of the von Mangoldt function $\Lambda(n)$ matching Eqs. (67)–(69). -/
theorem vonMangoldt_eq_ite (n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      if IsPrimePow n then Real.log (n.minFac : ℝ) else 0 :=
  ArithmeticFunction.vonMangoldt_apply

/-- Comparison between Chebyshev's first and second functions: $\vartheta(n) \le \psi(n)$. -/
theorem theta_le_psi (n : ℕ) :
    Chebyshev.theta (n : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
  Chebyshev.theta_le_psi (n : ℝ)

/-- Upper bound $\vartheta(n) \le \pi(n) \log n$ on Chebyshev's first function. -/
theorem theta_le_primeCounting_mul_log (n : ℕ) :
    Chebyshev.theta (n : ℝ) ≤ (Nat.primeCounting n : ℝ) * Real.log (n : ℝ) :=
  Chebyshev.theta_le_pi_mul_log n

/-- Upper bound $\sum_{n < p < 2 n} \log p \le \vartheta(2 n - 1)$. -/
theorem sum_Ioo_prime_log_le_theta_two_mul_sub_one (n : ℕ) :
    ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) ≤
      Chebyshev.theta ((2 * n - 1 : ℕ) : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ Real.log_natCast_nonneg p
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
  exact Nat.mem_primesLE.mpr ⟨by omega, hp.2⟩

/-! ### Restricted prime sum $\sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$ -/

/-- The partial sum $\sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$. -/
noncomputable def sumLogDivPredNotModFourOne (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1),
    Real.log (p : ℝ) / ((p : ℝ) - 1)

/-- Explicit unfolding of `sumLogDivPredNotModFourOne`. -/
theorem sumLogDivPredNotModFourOne_def (n : ℕ) :
    sumLogDivPredNotModFourOne n =
      ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1),
        Real.log (p : ℝ) / ((p : ℝ) - 1) :=
  rfl

@[simp, grind =]
theorem sumLogDivPredNotModFourOne_zero : sumLogDivPredNotModFourOne 0 = 0 := by
  simp [sumLogDivPredNotModFourOne]

@[simp, grind =]
theorem sumLogDivPredNotModFourOne_one : sumLogDivPredNotModFourOne 1 = 0 := by
  have hemp : (Finset.Icc 1 1).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1) = ∅ := by decide
  rw [sumLogDivPredNotModFourOne_def, hemp, Finset.sum_empty]

@[simp, grind =]
theorem sumLogDivPredNotModFourOne_two : sumLogDivPredNotModFourOne 2 = Real.log 2 := by
  have hset : (Finset.Icc 1 2).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1) = {2} := by decide
  rw [sumLogDivPredNotModFourOne_def, hset, Finset.sum_singleton]
  norm_num

/-- Nonnegativity of `sumLogDivPredNotModFourOne`. -/
theorem sumLogDivPredNotModFourOne_nonneg (n : ℕ) : 0 ≤ sumLogDivPredNotModFourOne n := by
  rw [sumLogDivPredNotModFourOne_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.1.two_le
  exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

/-- Monotonicity of `sumLogDivPredNotModFourOne` on $\mathbb{N}$. -/
theorem sumLogDivPredNotModFourOne_mono : Monotone sumLogDivPredNotModFourOne := by
  intro m n hmn
  rw [sumLogDivPredNotModFourOne_def, sumLogDivPredNotModFourOne_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦ ?_
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn)
  · simp only [Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.1.two_le
    exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

/-- Asymptotic Prime Number Theorem upper bound (`lines 438–450`, Eqs. (76)–(79)): for every
$\delta > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$, if $P_n$ is a
square, then $\sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1} <
  4 + \frac{\log 2}{4} + \delta$. -/
theorem exists_sumLogDivPredNotModFourOne_lt_four_add_log_two_div_four_add
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsSquare (sqPlusOneProd n) →
      sumLogDivPredNotModFourOne n < 4 + Real.log 2 / 4 + δ := by
  set ε : ℝ := min 1 (δ / 16)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le_one : ε ≤ 1 := min_le_left 1 (δ / 16)
  have hε_le_div : ε ≤ δ / 16 := min_le_right 1 (δ / 16)
  obtain ⟨M, hM⟩ := exists_primeCounting_lt_one_add_mul_div_log hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (max (100 : ℝ) (16 / δ)))
  refine ⟨max (max (M + 1) K) 100, fun n hn hsq ↦ ?_⟩
  have hnM : M < n :=
    lt_of_lt_of_le (Nat.lt_succ_self M)
      ((le_max_left (M + 1) K).trans ((le_max_left _ 100).trans hn))
  have hnK : K ≤ n := (le_max_right (M + 1) K).trans ((le_max_left _ 100).trans hn)
  have hn100 : 100 ≤ n := (le_max_right _ 100).trans hn
  have hn_real : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hn_gt_inv : 16 / δ < (n : ℝ) := (le_max_right 100 (16 / δ)).trans_lt (hK n hnK)
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have h2n_gt_M : M < 2 * n - 1 := by omega
  have hlog2n_pos : 0 < Real.log ((2 * n - 1 : ℕ) : ℝ) := by
    refine Real.log_pos ?_
    have : 2 ≤ 2 * n - 1 := by omega
    exact_mod_cast (by omega : 1 < 2 * n - 1)
  have hcomb := sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt (by omega : 1 ≤ n) hsq
  rw [← sumLogDivPredNotModFourOne_def] at hcomb
  have hpi_n :
      Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCounting n : ℝ) ≤
        (1 + ε) * (n : ℝ) * (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) := by
    have h1 := (hM n hnM).le
    have hlog_sq_nn : 0 ≤ Real.log ((n : ℝ) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hlog_sq_nn
    calc
      Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCounting n : ℝ)
          ≤ Real.log ((n : ℝ) ^ 2 + 1) * ((1 + ε) * ((n : ℝ) / Real.log (n : ℝ))) := h2
      _ = (1 + ε) * (n : ℝ) * (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) := by ring
  have hlog_ratio :
      Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ) ≤ 2 + 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    have hsq_eq : (n : ℝ) ^ 2 + 1 = (n : ℝ) ^ 2 * (1 + 1 / ((n : ℝ) ^ 2)) := by
      field_simp
    have hlog_split :
        Real.log ((n : ℝ) ^ 2 + 1) = 2 * Real.log (n : ℝ) + Real.log (1 + 1 / ((n : ℝ) ^ 2)) := by
      rw [hsq_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    have hlog_one_add : Real.log (1 + 1 / ((n : ℝ) ^ 2)) ≤ 1 / ((n : ℝ) ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((n : ℝ) ^ 2))]
    rw [hlog_split, add_div, mul_div_cancel_right₀ _ hlogn_pos.ne', ← div_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hlog_one_add hlogn_pos.le)
  have htheta_2n :
      ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) ≤
        (1 + ε) * ((2 * n - 1 : ℕ) : ℝ) := by
    calc
      ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, Real.log (p : ℝ)
          ≤ Chebyshev.theta ((2 * n - 1 : ℕ) : ℝ) := sum_Ioo_prime_log_le_theta_two_mul_sub_one n
      _ ≤ (Nat.primeCounting (2 * n - 1) : ℝ) * Real.log ((2 * n - 1 : ℕ) : ℝ) :=
            theta_le_primeCounting_mul_log (2 * n - 1)
      _ ≤ ((1 + ε) * (((2 * n - 1 : ℕ) : ℝ) / Real.log ((2 * n - 1 : ℕ) : ℝ))) *
            Real.log ((2 * n - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (hM (2 * n - 1) h2n_gt_M).le hlog2n_pos.le
      _ = (1 + ε) * ((2 * n - 1 : ℕ) : ℝ) := by
            rw [mul_assoc, div_mul_cancel₀ _ hlog2n_pos.ne']
  have hdiv_lt :
      sumLogDivPredNotModFourOne n <
        ((n : ℝ) + 1) / ((n : ℝ) - 1) * (Real.log 2 / 4) +
          (1 + ε) * ((n : ℝ) / ((n : ℝ) - 1)) * (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) +
          (1 + ε) * (((2 * n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) := by
    have hmul_rhs :
        ((n : ℝ) + 1) * (Real.log 2 / 4) +
            (1 + ε) * (n : ℝ) * (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) +
            (1 + ε) * ((2 * n - 1 : ℕ) : ℝ) =
          ((n : ℝ) - 1) *
            (((n : ℝ) + 1) / ((n : ℝ) - 1) * (Real.log 2 / 4) +
              (1 + ε) * ((n : ℝ) / ((n : ℝ) - 1)) *
                (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) +
              (1 + ε) * (((2 * n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1))) := by
      field_simp
    exact lt_of_mul_lt_mul_left (by linarith) hn_sub_pos.le
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogn_ge_1 : 1 ≤ Real.log (n : ℝ) := by
    have h4_le : (4 : ℝ) ≤ (n : ℝ) := by linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h : Real.log ((2 : ℝ) ^ (2 : ℕ)) = 2 * Real.log 2 := by
        rw [Real.log_pow, Nat.cast_ofNat]
      simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using h
    have hlog_le := Real.log_le_log (by norm_num) h4_le
    linarith
  have hterm1 :
      ((n : ℝ) + 1) / ((n : ℝ) - 1) * (Real.log 2 / 4) ≤
        Real.log 2 / 4 + (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1)) := by
    have hsplit : ((n : ℝ) + 1) / ((n : ℝ) - 1) = 1 + 2 / ((n : ℝ) - 1) := by
      field_simp
      ring
    rw [hsplit]
    have hpos : 0 < 2 / ((n : ℝ) - 1) := div_pos (by norm_num) hn_sub_pos
    have hdiv_eq : 2 / ((n : ℝ) - 1) * (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1)) := by
      ring
    nlinarith
  have hterm2 :
      (1 + ε) * ((n : ℝ) / ((n : ℝ) - 1)) * (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) ≤
        (1 + ε) * (2 + 4 * (1 / ((n : ℝ) - 1))) := by
    have hn_ratio : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by
      field_simp
      ring
    have hrem : 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ 1 / ((n : ℝ) - 1) := by
      refine one_div_le_one_div_of_le hn_sub_pos ?_
      nlinarith
    have h1 : 1 / ((n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hn_sub_pos]
      linarith
    have hratio_nn : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by positivity
    have hmul_log := mul_le_mul_of_nonneg_left hlog_ratio hratio_nn
    have h2 : 0 ≤ 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by positivity
    have hprod :
        ((n : ℝ) / ((n : ℝ) - 1)) * (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) ≤
          2 + 4 * (1 / ((n : ℝ) - 1)) := by
      rw [hn_ratio] at hmul_log
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1)) h2]
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1 + ε)
    linarith [show (1 + ε) * ((n : ℝ) / ((n : ℝ) - 1)) *
        (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ)) =
      (1 + ε) * (((n : ℝ) / ((n : ℝ) - 1)) *
        (Real.log ((n : ℝ) ^ 2 + 1) / Real.log (n : ℝ))) by ring]
  have hterm3 :
      (1 + ε) * (((2 * n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) =
        (1 + ε) * (2 + 1 / ((n : ℝ) - 1)) := by
    have hcast : (((2 * n - 1 : ℕ) : ℝ)) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    congr 1
    field_simp
    ring
  have h16 : 16 < δ * (n : ℝ) := by
    have h := (div_lt_iff₀ hδ).mp hn_gt_inv
    linarith [show (n : ℝ) * δ = δ * (n : ℝ) by ring]
  have hinv_lt : 1 / ((n : ℝ) - 1) < δ / 15 := by
    rw [div_lt_div_iff₀ hn_sub_pos (by norm_num : (0 : ℝ) < 15)]
    nlinarith
  have hinv_nn : 0 ≤ 1 / ((n : ℝ) - 1) := by positivity
  have hε_inv_le : ε * (1 / ((n : ℝ) - 1)) ≤ 1 * (1 / ((n : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right hε_le_one hinv_nn
  nlinarith

/-- Explicit upper bound for $n \ge 100$: if $P_n$ is a square, then
$\sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1} < \frac{55}{10}$. -/
theorem sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge {n : ℕ} (hn : 100 ≤ n)
    (hsq : IsSquare (sqPlusOneProd n)) :
    sumLogDivPredNotModFourOne n < 55 / 10 := by
  have hn_real : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hcomb := sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt (by omega : 1 ≤ n) hsq
  rw [← sumLogDivPredNotModFourOne_def] at hcomb
  have hlog2_le : Real.log 2 ≤ 4 / 5 := by
    have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    have h128 : Real.log (128 / 125 : ℝ) ≤ 3 / 125 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128 / 125)]
    have h2_eq : (2 : ℝ) = (5 / 4 : ℝ) ^ 3 * (128 / 125 : ℝ) := by norm_num
    have hlog2_eq : Real.log 2 = 3 * Real.log (5 / 4 : ℝ) + Real.log (128 / 125 : ℝ) := by
      rw [h2_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    linarith
  have hlog3_le : Real.log 3 ≤ 13 / 10 := by
    have hpow : (3 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 16 := by norm_num
    have hlog_pow : 10 * Real.log 3 ≤ 16 * Real.log 2 := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    linarith
  have hlog_sq_le : Real.log ((n : ℝ) ^ 2 + 1) ≤ (21 / 10 : ℝ) * Real.log (n : ℝ) := by
    have hpow : ((n : ℝ) ^ 2 + 1) ^ 10 ≤ (n : ℝ) ^ 21 := by
      have hstep : (n : ℝ) ^ 2 + 1 ≤ (101 / 100 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
      calc
        ((n : ℝ) ^ 2 + 1) ^ 10 ≤ ((101 / 100 : ℝ) * (n : ℝ) ^ 2) ^ 10 :=
          pow_le_pow_left₀ (by positivity) hstep 10
        _ = (101 / 100 : ℝ) ^ 10 * (n : ℝ) ^ 20 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 20 := by
          have hc : (101 / 100 : ℝ) ^ 10 ≤ 2 := by norm_num
          nlinarith [pow_pos (by linarith : (0 : ℝ) < (n : ℝ)) 20]
        _ = (n : ℝ) ^ 21 := by ring
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    linarith
  have hpi_le := Nat.primeCounting_le_125506_mul_div_log (by omega : 2 ≤ n)
  have hterm1 : ((n : ℝ) + 1) * (Real.log 2 / 4) ≤ (21 / 100 : ℝ) * ((n : ℝ) - 1) := by
    nlinarith
  have hterm2 :
      Real.log ((n : ℝ) ^ 2 + 1) * (Nat.primeCounting n : ℝ) ≤
        (267 / 100 : ℝ) * ((n : ℝ) - 1) := by
    have hsq_nn : 0 ≤ Real.log ((n : ℝ) ^ 2 + 1) := by
      refine Real.log_nonneg ?_
      have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      linarith
    have hdiv_nn : 0 ≤ (125506 / 100000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hpi_le hsq_nn
    have h2 := mul_le_mul_of_nonneg_right hlog_sq_le hdiv_nn
    have h3 :
        (21 / 10 : ℝ) * Real.log (n : ℝ) * ((125506 / 100000 : ℝ) * (n : ℝ) / Real.log (n : ℝ)) =
          (21 / 10 : ℝ) * (125506 / 100000 : ℝ) * (n : ℝ) := by
      field_simp
    nlinarith
  have hterm3 :
      ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) ≤
        (262 / 100 : ℝ) * ((n : ℝ) - 1) := by
    have h2n_nn : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2n_cast : (((2 * n - 1 : ℕ) : ℝ)) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hsub :
        ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) ≤
          (13 / 10 : ℝ) * ((2 * n - 1 : ℕ) : ℝ) := by
      calc
        ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, Real.log (p : ℝ)
            ≤ Chebyshev.theta ((2 * n - 1 : ℕ) : ℝ) :=
              sum_Ioo_prime_log_le_theta_two_mul_sub_one n
        _ ≤ Chebyshev.psi ((2 * n - 1 : ℕ) : ℝ) := theta_le_psi (2 * n - 1)
        _ ≤ Real.log 3 * ((2 * n - 1 : ℕ) : ℝ) := Chebyshev.psi_le_log_three_mul h2n_nn
        _ ≤ (13 / 10 : ℝ) * ((2 * n - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hlog3_le h2n_nn
    rw [h2n_cast] at hsub
    nlinarith
  have htot : ((n : ℝ) - 1) * sumLogDivPredNotModFourOne n < ((n : ℝ) - 1) * (55 / 10) := by
    linarith
  exact lt_of_mul_lt_mul_left htot hn_sub_pos.le

/-! ### Asymptotic $\log n + O(1)$ bound and divergence -/

/-- The partial sum $\sum_{p \le n} \frac{\log p}{p - 1}$ over all primes $p \le n$. -/
noncomputable def sumLogDivPred (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)

/-- Explicit unfolding of `sumLogDivPred`. -/
theorem sumLogDivPred_def (n : ℕ) :
    sumLogDivPred n =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) :=
  rfl

@[simp, grind =]
theorem sumLogDivPred_zero : sumLogDivPred 0 = 0 := by
  simp [sumLogDivPred]

@[simp, grind =]
theorem sumLogDivPred_one : sumLogDivPred 1 = 0 := by
  have hemp : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
  rw [sumLogDivPred_def, hemp, Finset.sum_empty]

@[simp, grind =]
theorem sumLogDivPred_two : sumLogDivPred 2 = Real.log 2 := by
  have hset : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
  rw [sumLogDivPred_def, hset, Finset.sum_singleton]
  norm_num

/-- Nonnegativity of `sumLogDivPred`. -/
theorem sumLogDivPred_nonneg (n : ℕ) : 0 ≤ sumLogDivPred n := by
  rw [sumLogDivPred_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
  exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

/-- Monotonicity of `sumLogDivPred` on $\mathbb{N}$. -/
theorem sumLogDivPred_mono : Monotone sumLogDivPred := by
  intro m n hmn
  rw [sumLogDivPred_def, sumLogDivPred_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦ ?_
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn)
  · simp only [Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

private lemma sum_primes_le_primePowerLogDefect (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ArithmeticFunction.primePowerLogDefect := by
  let g : ℕ → ℝ := fun p ↦ Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  let s : Finset Nat.Primes := (Finset.Icc 1 n).subtype Nat.Prime
  have hsum_eq :
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, g p = ∑ q ∈ s, g (q : ℕ) := by
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : Nat.Primes))
      (fun p hp ↦ Finset.mem_subtype.mpr (Finset.mem_filter.mp hp).1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun q hq ↦ ⟨(q : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hq, q.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  change ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, g p ≤ _
  rw [hsum_eq]
  refine ArithmeticFunction.summable_primePowerLogDefect.sum_le_tsum s fun q _ ↦ ?_
  have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.two_le
  exact div_nonneg (Real.log_natCast_nonneg (q : ℕ)) (by nlinarith)

/-- The difference $\sum_{p \le n} \frac{\log p}{p - 1} - \sum_{p \le n} \frac{\log p}{p}$ is
bounded by `ArithmeticFunction.primePowerLogDefect`, hence $O(1)$. -/
theorem sumLogDivPred_sub_mertensFirstSum_isBigO :
    (fun n : ℕ ↦ sumLogDivPred n - ArithmeticFunction.mertensFirstSum n) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ArithmeticFunction.primePowerLogDefect ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [sumLogDivPred_def, ArithmeticFunction.mertensFirstSum_def, ← Finset.sum_sub_distrib,
    Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one]
  have hterm :
      ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) - 1) - Real.log (p : ℝ) / (p : ℝ) =
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    rw [div_sub_div _ _ (by linarith) (by linarith), mul_comm ((p : ℝ) - 1) (p : ℝ)]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm]
  have hnonneg :
      0 ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    exact div_nonneg (Real.log_natCast_nonneg p) (by nlinarith)
  rw [abs_of_nonneg hnonneg]
  exact sum_primes_le_primePowerLogDefect n

private lemma log_factorial_ge_mul_log_sub {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * Real.log (k : ℝ) - ((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) - 1 ≤
        Real.log (k : ℝ) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hlog_ineq :
          Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
            (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Nat.cast_sub (by omega), Nat.cast_one] at hlog_ineq
      have hmul := mul_le_mul_of_nonneg_left hlog_ineq hk1_pos.le
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hmul ⊢
      have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
      have hdiv_simpl :
          ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1) - 1) = 1 := by
        rw [mul_sub, mul_div_cancel₀ _ (by linarith), mul_one]
        ring
      have hexp :
          ((k : ℝ) - 1) * (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) =
            (k : ℝ) * Real.log (k : ℝ) - ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) -
              Real.log (k : ℝ) := by
        ring
      linarith
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hs := hstep (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hs
    push_cast at hs ⊢
    linarith

private lemma log_sub_mertensFirstSum_le_of_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) - ArithmeticFunction.mertensFirstSum n ≤
      1 + ArithmeticFunction.primePowerLogDefect := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_eq :
      Real.log (n.factorial : ℝ) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
    rw [← Nat.primesLE_eq_filter_Icc_one]
    conv_lhs => rw [factorial_eq_prod_primesLE_padicValNat n]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      rw [Nat.cast_pow]
      exact pow_ne_zero _ hp_pos.ne'
  have hval_le :
      ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hp_prime : p.Prime := hp.2
    have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_real
    set A : ℕ := ⌊Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊
    rw [padicValNat_factorial_eq_sum hp_prime hn1, Nat.cast_sum]
    have hfloor_le :
        ∑ j ∈ Finset.Icc 1 A, (⌊(n : ℝ) / ((p : ℝ) ^ j)⌋₊ : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 A, (n : ℝ) / ((p : ℝ) ^ j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact Nat.floor_le (by positivity)
    have hpinv_ne1 : (p : ℝ)⁻¹ ≠ 1 := by
      rw [ne_eq, inv_eq_one_div, div_eq_iff hp_pos.ne', one_mul]
      exact hp_real.ne'.symm
    have hgeom :
        ∑ j ∈ Finset.Icc 1 A, (n : ℝ) / ((p : ℝ) ^ j) =
          (n : ℝ) / ((p : ℝ) - 1) - (n : ℝ) / ((p : ℝ) ^ A * ((p : ℝ) - 1)) := by
      have hrew :
          ∑ j ∈ Finset.Icc 1 A, (n : ℝ) / ((p : ℝ) ^ j) =
            (n : ℝ) * ∑ j ∈ Finset.Ico 1 (A + 1), ((p : ℝ)⁻¹) ^ j := by
        rw [Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inv_pow, div_eq_mul_inv]
      rw [hrew, geom_sum_Ico' hpinv_ne1 (by omega : 1 ≤ A + 1)]
      have hp_ne0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hsub_ne0 : (p : ℝ) - 1 ≠ 0 := hp_sub_pos.ne'
      have hpow_ne0 : (p : ℝ) ^ A ≠ 0 := pow_ne_zero A hp_ne0
      have hinv_pow : ((p : ℝ)⁻¹) ^ (A + 1) = ((p : ℝ) ^ A * (p : ℝ))⁻¹ := by
        rw [pow_succ, mul_inv, ← inv_pow]
      rw [pow_one, hinv_pow]
      field_simp
    have hrem_nn : 0 ≤ (n : ℝ) / ((p : ℝ) ^ A * ((p : ℝ) - 1)) := by positivity
    linarith
  have hfac_le :
      Real.log (n.factorial : ℝ) ≤ (n : ℝ) * sumLogDivPred n := by
    rw [hfac_eq, sumLogDivPred_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hmul := mul_le_mul_of_nonneg_right (hval_le p (Finset.mem_filter.mpr hp)) hlogp_nn
    linarith [show (n : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
      (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) by ring]
  have hstirling := log_factorial_ge_mul_log_sub hn1
  have hdiv := div_le_div_of_nonneg_right (hstirling.trans hfac_le) hn_pos.le
  have hlhs_div : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) / (n : ℝ) = Real.log (n : ℝ) - 1 := by
    field_simp
  have hrhs_div : ((n : ℝ) * sumLogDivPred n) / (n : ℝ) = sumLogDivPred n := by
    field_simp
  rw [hlhs_div, hrhs_div] at hdiv
  have hdiff_le :
      sumLogDivPred n - ArithmeticFunction.mertensFirstSum n ≤
        ArithmeticFunction.primePowerLogDefect := by
    rw [sumLogDivPred_def, ArithmeticFunction.mertensFirstSum_def, ← Finset.sum_sub_distrib]
    have hterm :
        ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) - 1) - Real.log (p : ℝ) / (p : ℝ) =
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
      rw [div_sub_div _ _ (by linarith) (by linarith), mul_comm ((p : ℝ) - 1) (p : ℝ)]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm]
    exact sum_primes_le_primePowerLogDefect n
  linarith

/-- **Mertens' first asymptotic (`\label{big o theorem}`, Eq. (81))**:
$\sum_{p \le n} \frac{\log p}{p - 1} = \log n + O(1)$ as $n \to \infty$. -/
theorem sumLogDivPred_sub_log_isBigO :
    (fun n : ℕ ↦ sumLogDivPred n - Real.log (n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hmertens :
      (fun n : ℕ ↦ ArithmeticFunction.mertensFirstSum n - Real.log (n : ℝ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (1 + ArithmeticFunction.primePowerLogDefect) ?_
    refine (Filter.eventually_ge_atTop 2).mono fun n hn ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one, abs_le]
    have hup := ArithmeticFunction.mertensFirstSum_le_log hn
    have hlo := log_sub_mertensFirstSum_le_of_ge hn
    have hpos := ArithmeticFunction.primePowerLogDefect_pos
    constructor <;> linarith
  have hdecomp :
      (fun n : ℕ ↦ sumLogDivPred n - Real.log (n : ℝ)) =
        (fun n : ℕ ↦
          (sumLogDivPred n - ArithmeticFunction.mertensFirstSum n) +
            (ArithmeticFunction.mertensFirstSum n - Real.log (n : ℝ))) := by
    funext n
    ring
  rw [hdecomp]
  exact sumLogDivPred_sub_mertensFirstSum_isBigO.add hmertens

/-- The partial sums $\sum_{p \le n} \frac{\log p}{p - 1}$ diverge to $+\infty$. -/
theorem tendsto_sumLogDivPred_atTop :
    Filter.Tendsto sumLogDivPred Filter.atTop Filter.atTop := by
  obtain ⟨C, hC⟩ := sumLogDivPred_sub_log_isBigO.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hlower : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) - C ≤ sumLogDivPred n := by
    refine (Filter.eventually_ge_atTop N).mono fun n hn ↦ ?_
    have h := hN n hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one, abs_le] at h
    linarith
  refine Filter.tendsto_atTop_mono' Filter.atTop hlower ?_
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add
    tendsto_const_nhds

/-- The prime series $\sum_{p} \frac{\log p}{p - 1}$ is not summable in $\mathbb{R}$. -/
theorem not_summable_prime_log_div_pred :
    ¬ Summable (fun p : Nat.Primes ↦ Real.log (p : ℕ) / (((p : ℕ) : ℝ) - 1)) := by
  intro hsum
  have hbdd : ∀ n : ℕ,
      sumLogDivPred n ≤ ∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) - 1) := by
    intro n
    rw [sumLogDivPred_def]
    let g : ℕ → ℝ := fun p ↦ Real.log (p : ℝ) / ((p : ℝ) - 1)
    let s : Finset Nat.Primes := (Finset.Icc 1 n).subtype Nat.Prime
    have hsum_eq :
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, g p = ∑ q ∈ s, g (q : ℕ) := by
      refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : Nat.Primes))
        (fun p hp ↦ Finset.mem_subtype.mpr (Finset.mem_filter.mp hp).1)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun q hq ↦ ⟨(q : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hq, q.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    change ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, g p ≤ _
    rw [hsum_eq]
    refine hsum.sum_le_tsum s fun q _ ↦ ?_
    have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.two_le
    exact div_nonneg (Real.log_natCast_nonneg (q : ℕ)) (by linarith)
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds
    (Filter.tendsto_atTop_mono hbdd tendsto_sumLogDivPred_atTop)

/-- Divergence of the harmonic partial sums $\sum_{k=1}^n \frac{1}{k} \to +\infty$. -/
theorem tendsto_harmonic_sum_atTop :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ))
      Filter.atTop Filter.atTop := by
  have hlower :
      ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    intro n
    have heq : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) = (harmonic n : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Rat.cast_inv, Rat.cast_natCast, one_div]
    rw [heq]
    exact log_add_one_le_harmonic n
  refine Filter.tendsto_atTop_mono hlower ?_
  have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  exact Real.tendsto_log_atTop.comp hnat

/-- The harmonic series $\sum_{n=0}^\infty \frac{1}{n}$ is not summable in $\mathbb{R}$. -/
theorem not_summable_one_div_natCast : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  intro hsum
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
  have hconv : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) Filter.atTop
      (𝓝 (∑' k : ℕ, (1 : ℝ) / (k : ℝ))) := by
    have hshift := hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    exact hshift.congr hpart
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_harmonic_sum_atTop _ hconv

end Papers.arxiv_2411_00012

end
