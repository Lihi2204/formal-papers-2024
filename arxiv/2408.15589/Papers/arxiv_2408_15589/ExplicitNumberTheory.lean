module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Aymone, "On the positivity of some
   weighted partial sums of a random multiplicative function", arXiv:2408.15589 (v3),
   https://arxiv.org/abs/2408.15589, DOI: https://doi.org/10.1007/s00209-025-03842-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Papers.arxiv_2408_15589.Defs
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Primorial

/-!
# Explicit Number-Theoretic Estimates for Weighted Rademacher Sums

This module formalizes the explicit elementary number-theoretic estimates in Section 3 of
`arXiv:2408.15589v3` (`sign_changes_III_revision.tex`), governing the partial sums and Dirichlet
tail moments of the multiplicative weight `g(n) = \mu(n)^2 (m - 1)^{\omega(n)}` for `m > 2`.

## Main declarations

- `Papers.arxiv_2408_15589.chebyshev_theta_le`: explicit Chebyshev bound
  `\sum_{p \le N} \log p \le (\log 4) N` derived from `primorial_le_four_pow`.
- `Papers.arxiv_2408_15589.wirsing_squarefree_omega_bound`: Wirsing-type partial-sum bound
  `\sum_{n \le x} \mu(n)^2 (m - 1)^{\omega(n)} \le c_3 m (x / \log x) \sum_{n \le x} g(n) / n`
  for `m > 2` and `x \ge \exp 1`.
- `Papers.arxiv_2408_15589.reciprocal_squarefree_omega_le_euler_prod`: Euler product and
  exponential upper bounds on `\sum_{n \le x} \mu(n)^2 (m - 1)^{\omega(n)} / n`.
- `Papers.arxiv_2408_15589.mertens_prime_reciprocal_bound` and
  `Papers.arxiv_2408_15589.reciprocal_squarefree_omega_bound`: explicit Mertens prime-reciprocal
  estimate `\sum_{p \le x} 1/p \le c_4 \log\log x + c_4'` and the resulting polylogarithmic bound
  on `\sum_{n \le x} g(n) / n`.
- `Papers.arxiv_2408_15589.lemma_explicite_estimate_partial_sum`: Lemma 3.1 on `x \ge \exp 1`,
  `\sum_{n \le x} \mu(n)^2 (m - 1)^{\omega(n)} \le c_3 m x (\log x)^{c_5 m}`.
- `Papers.arxiv_2408_15589.lemma_explicite_estimate_partial_sum_counterexample_two`: explicit
  counterexample at `x = 2` (with `m \ge 4`) showing why Lemma 3.1 requires `x \ge \exp 1` rather
  than `x \ge 2`.
- `Papers.arxiv_2408_15589.lemma_evaluacao_da_serie`: Lemma 3.2 on summability and explicit
  dyadic tail bounds for `\sum_{n > x} \mu(n)^2 (m - 1)^{\omega(n)} n^{-2\sigma}` for
  `\sigma \in (1/2, 1)`.

## Source correspondence

- `sign_changes_III_revision.tex` (`arXiv:2408.15589v3`), Section 3 (`Some explicit Number
  Theory`), Lemma 3.1 (Eq. (3)), and Lemma 3.2.

## Formalization notes

- In `sign_changes_III_revision.tex` Lemma 3.1, the range of `x` is stated as `x \ge 2` for
  `m \ge 4`. At `x = 2`, `\log 2 < 1`, so `(\log 2)^{c_5 m} \to 0` as `m \to \infty`, whereas
  `\sum_{n \le 2} \mu^2(n)(m-1)^{\omega(n)} = 1 + (m - 1) = m` grows linearly in `m`. Restricting
  to `x \ge \exp 1` ensures `\log x \ge 1` and repairs both Lemma 3.1 and Lemma 3.2; the failure
  at `x = 2` is formalized in `lemma_explicite_estimate_partial_sum_counterexample_two`.
-/

public section

namespace Papers.arxiv_2408_15589

open Finset
open scoped BigOperators

section ChebyshevAndWeightHelpers

/-- The multiplicative weight `g_m(n) = \mu(n)^2 (m - 1)^{\omega(n)}`. -/
private noncomputable def sqfOmegaWeight (m : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) ^ 2 * (m - 1) ^ ArithmeticFunction.cardDistinctFactors n

private lemma sqfOmegaWeight_nonneg {m : ℝ} (hm : 2 < m) (n : ℕ) :
    0 ≤ sqfOmegaWeight m n := by
  unfold sqfOmegaWeight
  have hm1 : 0 ≤ m - 1 := by linarith
  exact mul_nonneg (sq_nonneg _) (pow_nonneg hm1 _)

private lemma sqfOmegaWeight_one (m : ℝ) : sqfOmegaWeight m 1 = 1 := by
  simp [sqfOmegaWeight]

private lemma sqfOmegaWeight_prime {m : ℝ} {p : ℕ} (hp : p.Prime) :
    sqfOmegaWeight m p = m - 1 := by
  simp [sqfOmegaWeight, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.cardDistinctFactors_apply_prime hp]

private lemma sqfOmegaWeight_eq_zero_of_not_squarefree {m : ℝ} {n : ℕ} (hn : ¬ Squarefree n) :
    sqfOmegaWeight m n = 0 := by
  simp [sqfOmegaWeight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

private lemma sqfOmegaWeight_le_mul_of_dvd {m : ℝ} (hm : 2 < m) {d n : ℕ} (hd : d ∣ n) :
    sqfOmegaWeight m n ≤ sqfOmegaWeight m d * sqfOmegaWeight m (n / d) := by
  by_cases hsq : Squarefree n
  · have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    have hsq_prod : Squarefree (d * (n / d)) := hmul.symm ▸ hsq
    have hsq_d : Squarefree d := hsq_prod.of_mul_left
    have hsq_q : Squarefree (n / d) := hsq_prod.of_mul_right
    have hcop : Nat.Coprime d (n / d) := Nat.coprime_of_squarefree_mul hsq_prod
    have hμ_n : |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
    have hμ_d : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq_d
    have hμ_q : |(ArithmeticFunction.moebius (n / d) : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq_q
    have hω : ArithmeticFunction.cardDistinctFactors n =
        ArithmeticFunction.cardDistinctFactors d +
          ArithmeticFunction.cardDistinctFactors (n / d) := by
      conv_lhs => rw [← hmul]
      exact ArithmeticFunction.cardDistinctFactors_mul hcop
    rw [sqfOmegaWeight, sqfOmegaWeight, sqfOmegaWeight,
      ← sq_abs (ArithmeticFunction.moebius n : ℝ), hμ_n,
      ← sq_abs (ArithmeticFunction.moebius d : ℝ), hμ_d,
      ← sq_abs (ArithmeticFunction.moebius (n / d) : ℝ), hμ_q, hω, pow_add]
    ring_nf
    exact le_rfl
  · rw [sqfOmegaWeight_eq_zero_of_not_squarefree hsq]
    exact mul_nonneg (sqfOmegaWeight_nonneg hm d) (sqfOmegaWeight_nonneg hm (n / d))

private lemma sqfOmegaWeight_mul_vonMangoldt (m : ℝ) (d : ℕ) :
    sqfOmegaWeight m d * ArithmeticFunction.vonMangoldt d =
      if d.Prime then (m - 1) * Real.log d else 0 := by
  by_cases hd : d.Prime
  · simp [hd, sqfOmegaWeight_prime hd, ArithmeticFunction.vonMangoldt_apply_prime hd]
  · simp only [hd, ↓reduceIte]
    by_cases hpp : IsPrimePow d
    · obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp
      have hk_ne_one : k ≠ 1 := by
        rintro rfl
        rw [pow_one] at hd
        exact hd hp_nat
      have hk2 : 2 ≤ k := by omega
      have hnot_sq : ¬ Squarefree (p ^ k) := by
        intro hsq
        have hp_dvd_sq : p * p ∣ p ^ k := by
          rw [← sq]
          exact pow_dvd_pow p hk2
        exact hp_nat.not_isUnit (hsq p hp_dvd_sq)
      rw [sqfOmegaWeight_eq_zero_of_not_squarefree hnot_sq, zero_mul]
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]

private lemma filter_Icc_one_prime_eq_primesLE (N : ℕ) :
    (Finset.Icc 1 N).filter Nat.Prime = Nat.primesLE N := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, hpN⟩, hp⟩ => ⟨hpN, hp⟩, fun ⟨hpN, hp⟩ => ⟨⟨hp.pos, hpN⟩, hp⟩⟩

/-- Explicit Chebyshev prime-logarithm upper bound `\sum_{p \le N} \log p \le (\log 4) N`,
proved directly from `primorial_le_four_pow`. -/
theorem chebyshev_theta_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p ≤ Real.log 4 * (N : ℝ) := by
  rw [filter_Icc_one_prime_eq_primesLE]
  have hprim_eq : (∏ p ∈ Nat.primesLE N, (p : ℝ)) = (primorial N : ℝ) := by
    rw [primorial_eq_prod_primesLE, Nat.cast_prod]
  have hlog_sum :
      ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) = Real.log (primorial N : ℝ) := by
    rw [← hprim_eq, Real.log_prod fun p hp =>
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos).ne']
  have hprim_le : (primorial N : ℝ) ≤ (4 : ℝ) ^ N := by
    exact_mod_cast primorial_le_four_pow N
  rw [hlog_sum]
  calc Real.log (primorial N : ℝ)
      ≤ Real.log ((4 : ℝ) ^ N) := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos N)) hprim_le
    _ = (N : ℝ) * Real.log 4 := Real.log_pow 4 N
    _ = Real.log 4 * (N : ℝ) := mul_comm _ _

end ChebyshevAndWeightHelpers

section WirsingAndEulerProduct

/-- Logarithmic-weighted partial-sum bound via von Mangoldt convolution and Chebyshev's
estimate. -/
private lemma sum_sqfOmegaWeight_mul_log_le {m x : ℝ} (hm : 2 < m) (hx : Real.exp 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sqfOmegaWeight m n * Real.log n ≤
      Real.log 4 * m * x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sqfOmegaWeight m n / (n : ℝ) := by
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := (Real.exp_pos 1).le.trans hx
  have hstep1 :
      ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n * Real.log n ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          sqfOmegaWeight m (n / d) * (sqfOmegaWeight m d * ArithmeticFunction.vonMangoldt d) := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    calc sqfOmegaWeight m n * ArithmeticFunction.vonMangoldt d
        ≤ (sqfOmegaWeight m d * sqfOmegaWeight m (n / d)) * ArithmeticFunction.vonMangoldt d :=
          mul_le_mul_of_nonneg_right (sqfOmegaWeight_le_mul_of_dvd hm hd_dvd) hΛ
      _ = sqfOmegaWeight m (n / d) * (sqfOmegaWeight m d * ArithmeticFunction.vonMangoldt d) := by
          ring
  have hswap1 :
      (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
        sqfOmegaWeight m (n / d) * (sqfOmegaWeight m d * ArithmeticFunction.vonMangoldt d)) =
      ∑ d ∈ Finset.Icc 1 N,
        (sqfOmegaWeight m d * ArithmeticFunction.vonMangoldt d) *
          ∑ q ∈ Finset.Icc 1 (N / d), sqfOmegaWeight m q := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (Finset.Icc 1 N) Nat.divisors
          (fun p => sqfOmegaWeight m (p.1 / p.2) *
            (sqfOmegaWeight m p.2 * ArithmeticFunction.vonMangoldt p.2)),
      ← Finset.sum_sigma (Finset.Icc 1 N) (fun d => Finset.Icc 1 (N / d))
          (fun p => (sqfOmegaWeight m p.1 * ArithmeticFunction.vonMangoldt p.1) *
            sqfOmegaWeight m p.2)]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
      have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hd_dvd hn1
      have hd_le_n : p.2 ≤ p.1 := Nat.le_of_dvd hn1 hd_dvd
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le_n.trans hnN⟩, ?_⟩
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le_n hd_pos, Nat.div_le_div_right hnN⟩
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, hq⟩
      rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqN⟩
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hd1 hq1
      have hmul_le : p.1 * p.2 ≤ N := by
        have h := Nat.mul_le_mul_left p.1 hqN
        exact h.trans (Nat.mul_div_le N p.1)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩, ?_⟩
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.pos_iff_ne_zero.mp hmul_pos)⟩
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
      exact Sigma.ext (Nat.mul_div_cancel' hd_dvd) HEq.rfl
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, _⟩
      rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hd1))
    · intro p _
      exact mul_comm _ _
  have hprime_collapse :
      (∑ d ∈ Finset.Icc 1 N,
        (sqfOmegaWeight m d * ArithmeticFunction.vonMangoldt d) *
          ∑ q ∈ Finset.Icc 1 (N / d), sqfOmegaWeight m q) =
      (m - 1) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * ∑ q ∈ Finset.Icc 1 (N / p), sqfOmegaWeight m q := by
    simp_rw [sqfOmegaWeight_mul_vonMangoldt, ite_zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hswap2 :
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * ∑ q ∈ Finset.Icc 1 (N / p), sqfOmegaWeight m q) =
      ∑ q ∈ Finset.Icc 1 N,
        sqfOmegaWeight m q *
          ∑ p ∈ (Finset.Icc 1 (N / q)).filter Nat.Prime, Real.log p := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma ((Finset.Icc 1 N).filter Nat.Prime)
          (fun p => Finset.Icc 1 (N / p))
          (fun p => Real.log p.1 * sqfOmegaWeight m p.2),
      ← Finset.sum_sigma (Finset.Icc 1 N)
          (fun q => (Finset.Icc 1 (N / q)).filter Nat.Prime)
          (fun p => sqfOmegaWeight m p.1 * Real.log p.2)]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hpP, hq⟩
      rcases Finset.mem_filter.mp hpP with ⟨hpN, hp_prime⟩
      rcases Finset.mem_Icc.mp hpN with ⟨hp1, _⟩
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqNp⟩
      have hpq_le : p.1 * p.2 ≤ N :=
        (Nat.mul_le_mul_left p.1 hqNp).trans (Nat.mul_div_le N p.1)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqNp.trans (Nat.div_le_self N p.1)⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, ?_⟩, hp_prime⟩
      exact (Nat.le_div_iff_mul_le hq1).mpr (by simpa [mul_comm] using hpq_le)
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hq, hpP⟩
      rcases Finset.mem_Icc.mp hq with ⟨hq1, _⟩
      rcases Finset.mem_filter.mp hpP with ⟨hpNq, hp_prime⟩
      rcases Finset.mem_Icc.mp hpNq with ⟨hp1, hpNq_le⟩
      have hpq_le : p.1 * p.2 ≤ N :=
        (Nat.mul_le_mul_left p.1 hpNq_le).trans (Nat.mul_div_le N p.1)
      refine Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hpNq_le.trans (Nat.div_le_self N p.1)⟩,
          hp_prime⟩, ?_⟩
      refine Finset.mem_Icc.mpr ⟨hq1, ?_⟩
      exact (Nat.le_div_iff_mul_le hp1).mpr hpq_le
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; exact mul_comm _ _
  have hinner_cheb :
      (∑ q ∈ Finset.Icc 1 N,
        sqfOmegaWeight m q *
          ∑ p ∈ (Finset.Icc 1 (N / q)).filter Nat.Prime, Real.log p) ≤
      Real.log 4 * x * ∑ q ∈ Finset.Icc 1 N, sqfOmegaWeight m q / (q : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rcases Finset.mem_Icc.mp hq with ⟨hq1, _⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hcheb := chebyshev_theta_le (N / q)
    have hdiv_le : ((N / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
      calc ((N / q : ℕ) : ℝ)
          ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
        _ ≤ x / (q : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hx0) hq_pos.le
    calc sqfOmegaWeight m q *
            ∑ p ∈ (Finset.Icc 1 (N / q)).filter Nat.Prime, Real.log p
        ≤ sqfOmegaWeight m q * (Real.log 4 * (x / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hcheb.trans (mul_le_mul_of_nonneg_left hdiv_le (Real.log_nonneg (by norm_num))))
            (sqfOmegaWeight_nonneg hm q)
      _ = Real.log 4 * x * (sqfOmegaWeight m q / (q : ℝ)) := by ring
  have hm1_le : m - 1 ≤ m := by linarith
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 N, sqfOmegaWeight m q / (q : ℝ) :=
    Finset.sum_nonneg fun q _ => div_nonneg (sqfOmegaWeight_nonneg hm q) (Nat.cast_nonneg q)
  calc ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n * Real.log n
      ≤ (m - 1) * (Real.log 4 * x *
          ∑ q ∈ Finset.Icc 1 N, sqfOmegaWeight m q / (q : ℝ)) := by
        rw [hswap1, hprime_collapse, hswap2] at hstep1
        exact hstep1.trans (mul_le_mul_of_nonneg_left hinner_cheb hm1_nn)
    _ ≤ m * (Real.log 4 * x *
          ∑ q ∈ Finset.Icc 1 N, sqfOmegaWeight m q / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hm1_le (by positivity)
    _ = Real.log 4 * m * x * ∑ q ∈ Finset.Icc 1 N, sqfOmegaWeight m q / (q : ℝ) := by ring

/-- Wirsing-type elementary partial-sum upper bound for `\mu(n)^2 (m - 1)^{\omega(n)}` on
`x \ge \exp 1`, obtained by splitting at `\sqrt{x}` and applying `vonMangoldt_sum`. -/
theorem wirsing_squarefree_omega_bound :
    ∃ c₃ > 0, ∀ {m x : ℝ}, 2 < m → Real.exp 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n ≤
        c₃ * m * (x / Real.log x) *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.moebius n : ℝ) ^ 2 *
              (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) := by
  refine ⟨1 + 2 * Real.log 4, by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); linarith, ?_⟩
  intro m x hm hx
  change ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sqfOmegaWeight m n ≤
    (1 + 2 * Real.log 4) * m * (x / Real.log x) *
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sqfOmegaWeight m n / (n : ℝ)
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := (Real.exp_pos 1).le.trans hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans_le hlogx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) :=
    Finset.sum_nonneg fun n _ => div_nonneg (sqfOmegaWeight_nonneg hm n) (Nat.cast_nonneg n)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x)]
  have hsmall :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), sqfOmegaWeight m n) ≤
        1 * m * (x / Real.log x) * ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) := by
    have h1 :
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), sqfOmegaWeight m n) ≤
          Real.sqrt x *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x),
              sqfOmegaWeight m n / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hnI, hn_le⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hnI).1
      calc sqfOmegaWeight m n
          = (n : ℝ) * (sqfOmegaWeight m n / (n : ℝ)) := by field_simp
        _ ≤ Real.sqrt x * (sqfOmegaWeight m n / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_le
            (div_nonneg (sqfOmegaWeight_nonneg hm n) hn_pos.le)
    have hsub :
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x),
          sqfOmegaWeight m n / (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun n _ _ => div_nonneg (sqfOmegaWeight_nonneg hm n) (Nat.cast_nonneg n)
    have hlog_sqrt : Real.log x ≤ 2 * Real.sqrt x := by
      have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
      have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [← hsq]
        _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt x := by linarith
    have hsqrt_bound : Real.sqrt x ≤ 1 * m * (x / Real.log x) := by
      rw [one_mul, mul_div_assoc', le_div_iff₀ hlogx_pos]
      calc Real.sqrt x * Real.log x
          ≤ Real.sqrt x * (2 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hlog_sqrt hsqrt_pos.le
        _ = 2 * (Real.sqrt x ^ 2) := by ring
        _ = 2 * x := by rw [Real.sq_sqrt hx0]
        _ ≤ m * x := mul_le_mul_of_nonneg_right hm.le hx0
    calc (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), sqfOmegaWeight m n)
        ≤ Real.sqrt x * ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_left hsub hsqrt_pos.le)
      _ ≤ (1 * m * (x / Real.log x)) * ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_bound hsum_nn
  have hlarge :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), sqfOmegaWeight m n) ≤
        (2 * Real.log 4) * m * (x / Real.log x) *
          ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) := by
    have h1 :
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x),
          sqfOmegaWeight m n) ≤
        (2 / Real.log x) *
          ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n * Real.log n := by
      have hfilt :
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x),
            sqfOmegaWeight m n) ≤
          (2 / Real.log x) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x),
              sqfOmegaWeight m n * Real.log n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        rcases Finset.mem_filter.mp hn with ⟨_, hn_gt⟩
        push Not at hn_gt
        have hlog_lower : Real.log x ≤ 2 * Real.log (n : ℝ) := by
          have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
          calc Real.log x = 2 * Real.log (Real.sqrt x) := by
                rw [hsq, Real.log_pow]; norm_num
            _ ≤ 2 * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log hsqrt_pos hn_gt.le) (by norm_num)
        calc sqfOmegaWeight m n
            = (2 / Real.log x) * (sqfOmegaWeight m n * (Real.log x / 2)) := by field_simp
          _ ≤ (2 / Real.log x) * (sqfOmegaWeight m n * Real.log (n : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (by linarith) (sqfOmegaWeight_nonneg hm n)
      refine hfilt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
      exact mul_nonneg (sqfOmegaWeight_nonneg hm n) (Real.log_nonneg hn1)
    have hlog_bound := sum_sqfOmegaWeight_mul_log_le hm hx
    calc (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x),
            sqfOmegaWeight m n)
        ≤ (2 / Real.log x) *
            (Real.log 4 * m * x * ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hlog_bound (by positivity))
      _ = (2 * Real.log 4) * m * (x / Real.log x) *
            ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) := by ring
  calc (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), sqfOmegaWeight m n) +
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x),
            sqfOmegaWeight m n
      ≤ 1 * m * (x / Real.log x) * ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) +
          (2 * Real.log 4) * m * (x / Real.log x) *
            ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) :=
        add_le_add hsmall hlarge
    _ = (1 + 2 * Real.log 4) * m * (x / Real.log x) *
          ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) := by ring

/-- Upper bound for the reciprocal partial sum `\sum_{n \le x} \mu(n)^2 (m - 1)^{\omega(n)} / n`
by the truncated Euler product `\prod_{p \le x} (1 + (m - 1) / p)` and its exponential bound. -/
theorem reciprocal_squarefree_omega_le_euler_prod {m x : ℝ} (hm : 2 < m) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius n : ℝ) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ)) ≤
      ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 + (m - 1) / (p : ℝ)) ∧
    ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 + (m - 1) / (p : ℝ)) ≤
      Real.exp ((m - 1) *
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) := by
  let N := ⌊x⌋₊
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hm1_nn : 0 ≤ m - 1 := by linarith
  refine ⟨?_, ?_⟩
  · change ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) ≤
      ∏ p ∈ P, (1 + (m - 1) / (p : ℝ))
    have hfilter :
        ∑ n ∈ Finset.Icc 1 N, sqfOmegaWeight m n / (n : ℝ) =
          ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, sqfOmegaWeight m n / (n : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Squarefree]
      have hzero :
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Squarefree n),
            sqfOmegaWeight m n / (n : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [sqfOmegaWeight_eq_zero_of_not_squarefree (Finset.mem_filter.mp hn).2, zero_div]
      rw [hzero, add_zero]
    rw [hfilter, Finset.prod_one_add]
    have hinj : Set.InjOn Nat.primeFactors ((Finset.Icc 1 N).filter Squarefree : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hpf
      have hsq₁ : Squarefree n₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
      have hsq₂ : Squarefree n₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
      rw [← Nat.prod_primeFactors_of_squarefree hsq₁,
        ← Nat.prod_primeFactors_of_squarefree hsq₂, hpf]
    have hval :
        ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, sqfOmegaWeight m n / (n : ℝ) =
          ∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
            ∏ p ∈ n.primeFactors, (m - 1) / (p : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hsq : Squarefree n := (Finset.mem_filter.mp hn).2
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
      have hμ_sq : (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, hμ, one_pow]
      have hω : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := rfl
      have hnum : (m - 1) ^ ArithmeticFunction.cardDistinctFactors n =
          ∏ _ ∈ n.primeFactors, (m - 1) := by
        rw [hω, Finset.prod_const]
      have hden : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact Nat.cast_prod _ _
      rw [sqfOmegaWeight, hμ_sq, one_mul, hnum, hden, ← Finset.prod_div_distrib]
    have hsub :
        ((Finset.Icc 1 N).filter Squarefree).image Nat.primeFactors ⊆ P.powerset := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnI, _⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
      rw [Finset.mem_powerset]
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, (Nat.le_of_dvd hn1 hp_dvd).trans hnN⟩, hp_prime⟩
    have himg :
        ∑ S ∈ ((Finset.Icc 1 N).filter Squarefree).image Nat.primeFactors,
            ∏ p ∈ S, (m - 1) / (p : ℝ) =
          ∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
            ∏ p ∈ n.primeFactors, (m - 1) / (p : ℝ) :=
      Finset.sum_image hinj
    rw [hval, ← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
      Finset.prod_nonneg fun p _ => div_nonneg hm1_nn (Nat.cast_nonneg p)
  · calc ∏ p ∈ P, (1 + (m - 1) / (p : ℝ))
        ≤ Real.exp (∑ p ∈ P, (m - 1) / (p : ℝ)) :=
          Real.prod_one_add_le_exp_sum P fun p => div_nonneg hm1_nn (Nat.cast_nonneg p)
      _ = Real.exp ((m - 1) * ∑ p ∈ P, (1 / (p : ℝ))) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring

end WirsingAndEulerProduct

section MertensAndLemma31

/-- Explicit Mertens prime-reciprocal upper bound `\sum_{p \le x} 1/p \le c_4 \log\log x + c_4'`
valid for all `x \ge \exp 1`. -/
theorem mertens_prime_reciprocal_bound :
    ∃ c₄ > 0, ∃ c₄' > 0, ∀ {x : ℝ}, Real.exp 1 ≤ x →
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
        c₄ * Real.log (Real.log x) + c₄' := by
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 :=
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
  refine ⟨1, zero_lt_one, 23, by norm_num, fun {x} hx => ?_⟩
  have hm := Nat.abs_sum_primesLE_one_div_sub_log_log_le (h2_le_exp.trans hx)
  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))
      = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ)) := by rw [filter_Icc_one_prime_eq_primesLE]
    _ ≤ Real.log (Real.log x) + 23 :=
        le_add_of_sub_left_le ((le_abs_self _).trans hm)
    _ = 1 * Real.log (Real.log x) + 23 := by ring

/-- Polylogarithmic upper bound on `\sum_{n \le x} \mu(n)^2 (m - 1)^{\omega(n)} / n` for all
`m > 2` and `x \ge \exp 1`. -/
theorem reciprocal_squarefree_omega_bound {m : ℝ} (hm : 2 < m) :
    ∃ C₀ > 0, ∃ c₅ > 0, ∀ {x : ℝ}, Real.exp 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) ≤
        C₀ * (Real.log x) ^ (c₅ * m) := by
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 :=
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
  refine ⟨Real.exp (23 * m), Real.exp_pos _, 1, zero_lt_one, fun {x} hx => ?_⟩
  have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hm1_le : m - 1 ≤ m := by linarith
  obtain ⟨h1, h2⟩ := reciprocal_squarefree_omega_le_euler_prod hm
  have hm_raw := Nat.abs_sum_primesLE_one_div_sub_log_log_le (h2_le_exp.trans hx)
  have hsum_p :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
        Real.log (Real.log x) + 23 := by
    rw [filter_Icc_one_prime_eq_primesLE]
    exact le_add_of_sub_left_le ((le_abs_self _).trans hm_raw)
  have hexp_arg :
      (m - 1) * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
        23 * m + Real.log (Real.log x) * (1 * m) := by
    calc (m - 1) * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))
        ≤ m * (Real.log (Real.log x) + 23) :=
          mul_le_mul hm1_le hsum_p
            (Finset.sum_nonneg fun p _ => by positivity) (zero_lt_two.trans hm).le
      _ = 23 * m + Real.log (Real.log x) * (1 * m) := by ring
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.moebius n : ℝ) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ)
      ≤ Real.exp ((m - 1) *
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) := h1.trans h2
    _ ≤ Real.exp (23 * m + Real.log (Real.log x) * (1 * m)) :=
          Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (23 * m) * Real.exp (Real.log (Real.log x) * (1 * m)) :=
          Real.exp_add _ _
    _ = Real.exp (23 * m) * (Real.log x) ^ (1 * m) := by
          rw [← Real.rpow_def_of_pos (zero_lt_one.trans_le hlog1)]

/-- **Lemma 3.1** (`sign_changes_III_revision.tex`, Eq. (3)): there exist absolute
constants `c_3 > 0` and `c_5 > 0` such that for all `m > 2` (generalizing `m \ge 4`) and
`x \ge \exp 1`, `\sum_{n \le x} \mu(n)^2 (m - 1)^{\omega(n)} \le c_3 m x (\log x)^{c_5 m}`. -/
theorem lemma_explicite_estimate_partial_sum :
    ∃ c₃ > 0, ∃ c₅ > 0, ∀ {m x : ℝ}, 2 < m → Real.exp 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n ≤
        c₃ * m * x * (Real.log x) ^ (c₅ * m) := by
  obtain ⟨c₃, hc₃, hwirsing⟩ := wirsing_squarefree_omega_bound
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3_gt1 : 1 < Real.log 3 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt3
  have hL0 : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  let c₅ : ℝ := 1 + 23 / Real.log (Real.log 3)
  have hc₅ : 0 < c₅ := by positivity
  refine ⟨max 1 c₃, lt_of_lt_of_le zero_lt_one (le_max_left _ _), c₅, hc₅, fun {m x} hm hx => ?_⟩
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hrpow1 : 1 ≤ (Real.log x) ^ (c₅ * m) :=
    Real.one_le_rpow hlogx1 (by positivity)
  by_cases hx3 : x < 3
  · have hx2_gt : (2 : ℝ) < x := lt_of_lt_of_le (by linarith [Real.add_one_lt_exp one_ne_zero]) hx
    have hfloor2 : ⌊x⌋₊ = 2 := by
      rw [Nat.floor_eq_iff hx_pos.le]
      norm_num
      exact ⟨hx2_gt.le, hx3⟩
    have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    change ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sqfOmegaWeight m n ≤
      max 1 c₃ * m * x * (Real.log x) ^ (c₅ * m)
    rw [hfloor2, hIcc2, Finset.sum_pair (by norm_num), sqfOmegaWeight_one,
      sqfOmegaWeight_prime Nat.prime_two]
    have hsum_m : 1 + (m - 1) = m := by ring
    rw [hsum_m]
    calc m = 1 * m * 1 * 1 := by ring
      _ ≤ max 1 c₃ * m * x * (Real.log x) ^ (c₅ * m) := by
        gcongr
        · exact le_max_left 1 c₃
        · linarith
  · push Not at hx3
    have hloglog_le : Real.log (Real.log x) + 23 ≤ c₅ * Real.log (Real.log x) := by
      have hll : Real.log (Real.log 3) ≤ Real.log (Real.log x) :=
        Real.log_le_log (zero_lt_one.trans hlog3_gt1) (Real.log_le_log (by norm_num) hx3)
      have h23 : 23 ≤ (23 / Real.log (Real.log 3)) * Real.log (Real.log x) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
        linarith
      dsimp [c₅]
      linarith
    obtain ⟨h1, h2⟩ := reciprocal_squarefree_omega_le_euler_prod (m := m) (x := x) hm
    have hx2 : (2 : ℝ) ≤ x := by linarith
    have hm_raw := Nat.abs_sum_primesLE_one_div_sub_log_log_le hx2
    have hsum_p :
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
          Real.log (Real.log x) + 23 := by
      rw [filter_Icc_one_prime_eq_primesLE]
      exact le_add_of_sub_left_le ((le_abs_self _).trans hm_raw)
    have hm1_le : m - 1 ≤ m := by linarith
    have hrecip :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.moebius n : ℝ) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ)) ≤
        (Real.log x) ^ (c₅ * m) := by
      have hexp_arg :
          (m - 1) * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
            Real.log (Real.log x) * (c₅ * m) := by
        calc (m - 1) * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))
            ≤ m * (c₅ * Real.log (Real.log x)) :=
              mul_le_mul hm1_le (hsum_p.trans hloglog_le)
                (Finset.sum_nonneg fun p _ => by positivity) (by linarith)
          _ = Real.log (Real.log x) * (c₅ * m) := by ring
      calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (ArithmeticFunction.moebius n : ℝ) ^ 2 *
                (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ)
          ≤ Real.exp ((m - 1) *
              ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) := h1.trans h2
        _ ≤ Real.exp (Real.log (Real.log x) * (c₅ * m)) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.log x) ^ (c₅ * m) := by
            rw [← Real.rpow_def_of_pos (zero_lt_one.trans_le hlogx1)]
    have hdiv_le : x / Real.log x ≤ x := div_le_self hx_pos.le hlogx1
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.moebius n : ℝ) ^ 2 *
              (m - 1) ^ ArithmeticFunction.cardDistinctFactors n
        ≤ c₃ * m * (x / Real.log x) *
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (ArithmeticFunction.moebius n : ℝ) ^ 2 *
                (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) :=
          hwirsing hm hx
      _ ≤ c₃ * m * x * (Real.log x) ^ (c₅ * m) := by
          refine mul_le_mul ?_ hrecip
            (Finset.sum_nonneg fun n _ =>
              div_nonneg (sqfOmegaWeight_nonneg hm n) (Nat.cast_nonneg n))
            (by positivity)
          exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ ≤ max 1 c₃ * m * x * (Real.log x) ^ (c₅ * m) := by
          refine mul_le_mul_of_nonneg_right ?_ (zero_lt_one.trans_le hrpow1).le
          refine mul_le_mul_of_nonneg_right ?_ hx_pos.le
          exact mul_le_mul_of_nonneg_right (le_max_right 1 c₃) (by linarith)

/-- Explicit counterexample at `x = 2`: for any `c_3, c_5 > 0`, choosing `m \ge 4` sufficiently
large violates the paper's `x \ge 2` statement of Lemma 3.1 because `\log 2 < 1`. -/
theorem lemma_explicite_estimate_partial_sum_counterexample_two :
    ∀ {c₃ c₅ : ℝ}, 0 < c₃ → 0 < c₅ → ∃ m ≥ 4,
      c₃ * m * 2 * (Real.log 2) ^ (c₅ * m) <
        ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
          (ArithmeticFunction.moebius n : ℝ) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n := by
  intro c₃ c₅ hc₃ hc₅
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp one_ne_zero]
  let r : ℝ := (Real.log 2) ^ c₅
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hlog2_pos.le c₅
  have hr_lt1 : r < 1 := Real.rpow_lt_one hlog2_pos.le hlog2_lt1 hc₅
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1
  have hev : ∀ᶠ N : ℕ in Filter.atTop, r ^ N < (2 * c₃)⁻¹ :=
    htend.eventually (gt_mem_nhds (inv_pos.mpr (by positivity)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max N₀ 4
  have hN_ge4 : 4 ≤ N := le_max_right N₀ 4
  have hrN : r ^ N < (2 * c₃)⁻¹ := hN₀ N (le_max_left N₀ 4)
  let m : ℝ := (N : ℝ)
  have hm : 4 ≤ m := Nat.cast_le.mpr hN_ge4
  refine ⟨m, hm, ?_⟩
  have hfloor2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  change c₃ * m * 2 * (Real.log 2) ^ (c₅ * m) < ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, sqfOmegaWeight m n
  rw [hfloor2, hIcc2, Finset.sum_pair (by norm_num), sqfOmegaWeight_one,
    sqfOmegaWeight_prime Nat.prime_two]
  have hrpow_eq : (Real.log 2) ^ (c₅ * m) = r ^ N := by
    dsimp [r, m]
    rw [Real.rpow_mul hlog2_pos.le, Real.rpow_natCast]
  rw [hrpow_eq]
  have h2c₃ : 2 * c₃ * r ^ N < 1 := by
    rw [mul_comm (2 * c₃), ← lt_div_iff₀ (by positivity), one_div]
    exact hrN
  calc c₃ * m * 2 * r ^ N = (2 * c₃ * r ^ N) * m := by ring
    _ < 1 * m := mul_lt_mul_of_pos_right h2c₃ (by linarith)
    _ = 1 + (m - 1) := by ring

end MertensAndLemma31

section DyadicTailSeriesAndLemma32

/-- Elementary calculus bound `(k + 1)^A \exp(-k \delta) \le e (A / \delta)^A` for `A > 0`
and `0 < \delta < 1`. -/
private lemma rpow_succ_mul_exp_neg_le {A δ : ℝ} (hA : 0 < A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : ℕ) :
    ((k : ℝ) + 1) ^ A * Real.exp (-((k : ℝ) * δ)) ≤ Real.exp 1 * (A / δ) ^ A := by
  let u : ℝ := δ * ((k : ℝ) + 1) / A
  have hu_pos : 0 < u := by positivity
  have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hrpow : u ^ A ≤ (Real.exp u) ^ A := Real.rpow_le_rpow hu_pos.le hu_le_exp hA.le
  rw [← Real.exp_mul] at hrpow
  have huA : u * A = (k : ℝ) * δ + δ := by
    dsimp [u]
    field_simp
  have hu_div : u = ((k : ℝ) + 1) / (A / δ) := by
    dsimp [u]
    field_simp
  rw [huA, Real.exp_add, hu_div, Real.div_rpow (by positivity) (by positivity)] at hrpow
  have hfac_pos : 0 < (A / δ) ^ A * Real.exp (-((k : ℝ) * δ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrpow hfac_pos.le
  have hcancel1 :
      ((k : ℝ) + 1) ^ A / (A / δ) ^ A * ((A / δ) ^ A * Real.exp (-((k : ℝ) * δ))) =
        ((k : ℝ) + 1) ^ A * Real.exp (-((k : ℝ) * δ)) := by
    have hne : (A / δ) ^ A ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp
  have hcancel2 :
      Real.exp ((k : ℝ) * δ) * Real.exp δ * ((A / δ) ^ A * Real.exp (-((k : ℝ) * δ))) =
        Real.exp δ * (A / δ) ^ A := by
    calc Real.exp ((k : ℝ) * δ) * Real.exp δ * ((A / δ) ^ A * Real.exp (-((k : ℝ) * δ)))
        = (Real.exp ((k : ℝ) * δ) * Real.exp (-((k : ℝ) * δ))) * (Real.exp δ * (A / δ) ^ A) := by
          ring
      _ = Real.exp 0 * (Real.exp δ * (A / δ) ^ A) := by
          rw [← Real.exp_add, add_neg_cancel]
      _ = Real.exp δ * (A / δ) ^ A := by simp
  rw [hcancel1, hcancel2] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ1.le) (by positivity))

/-- Geometric-series denominator bound `(1 - \exp(-\delta))^{-1} \le 2 / \delta` for
`0 < \delta < 1`. -/
private lemma inv_one_sub_exp_neg_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - Real.exp (-δ))⁻¹ ≤ 2 / δ := by
  have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hexp_neg : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have hsub : δ / (1 + δ) ≤ 1 - Real.exp (-δ) := by
    have h_eq : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by
      have : (1 + δ : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  calc (1 - Real.exp (-δ))⁻¹
      ≤ (δ / (1 + δ))⁻¹ := inv_anti₀ (by positivity) hsub
    _ = (1 + δ) / δ := inv_div _ _
    _ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ0.le

/-- Dyadic block `\{n \in [1, \lfloor e^{k+1} x \rfloor] : e^k x < n\}`. -/
private noncomputable def dyadicBlock (x : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp ((k : ℝ) + 1) * x⌋₊).filter (fun n : ℕ => Real.exp (k : ℝ) * x < (n : ℝ))

private lemma dyadicBlock_disjoint (x : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (dyadicBlock x k₁) (dyadicBlock x k₂) := by
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rcases Finset.mem_filter.mp hn₁ with ⟨hn₁I, hn₁gt⟩
  rcases Finset.mem_filter.mp hn₂ with ⟨hn₂I, hn₂gt⟩
  have hx0 : 0 ≤ x := by
    by_contra! hneg
    have hfl : ⌊Real.exp ((k₁ : ℝ) + 1) * x⌋₊ = 0 :=
      Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg.le)
    have hle := (Finset.mem_Icc.mp hn₁I).2
    have hge := (Finset.mem_Icc.mp hn₁I).1
    linarith
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hn_le1 : (n : ℝ) ≤ Real.exp ((k₁ : ℝ) + 1) * x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn₁I).2).trans (Nat.floor_le (by positivity))
    have hexp_le : Real.exp ((k₁ : ℝ) + 1) * x ≤ Real.exp (k₂ : ℝ) * x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk_le) hx0
    linarith
  · have hk_le : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hn_le2 : (n : ℝ) ≤ Real.exp ((k₂ : ℝ) + 1) * x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn₂I).2).trans (Nat.floor_le (by positivity))
    have hexp_le : Real.exp ((k₂ : ℝ) + 1) * x ≤ Real.exp (k₁ : ℝ) * x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk_le) hx0
    linarith

private lemma range_tail_le_sum_dyadicBlocks {σ m x : ℝ} (hm : 2 < m) (hx : Real.exp 1 ≤ x)
    (N : ℕ) :
    (∑ n ∈ Finset.range N,
      if x < (n : ℝ) then sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ) else 0) ≤
    ∑ k ∈ Finset.range (N + 1),
      ∑ n ∈ dyadicBlock x k, sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ) := by
  have hx0 : 0 ≤ x := (Real.exp_pos 1).le.trans hx
  have h1_le_x : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  conv_lhs => rw [← Finset.sum_filter]
  have hsub :
      (Finset.range N).filter (fun n : ℕ => x < (n : ℝ)) ⊆
        (Finset.range (N + 1)).biUnion (dyadicBlock x) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnN, hxn⟩
    have hn_lt_N : n < N := Finset.mem_range.mp hnN
    have hn_pos : 1 ≤ n := by
      have : (0 : ℝ) < (n : ℝ) := hx0.trans_lt hxn
      exact Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp this).ne'
    have hex_N : n ≤ ⌊Real.exp ((N : ℝ) + 1) * x⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have hexp_ge : (N : ℝ) + 2 ≤ Real.exp ((N : ℝ) + 1) := by
        linarith [Real.add_one_le_exp ((N : ℝ) + 1)]
      have hn_le_N : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_lt_N.le
      nlinarith
    classical
    let P : ℕ → Prop := fun k => n ≤ ⌊Real.exp ((k : ℝ) + 1) * x⌋₊
    have hex_P : ∃ k, P k := ⟨N, hex_N⟩
    obtain ⟨k, hk_spec, hk_le_N, hk_min⟩ :
        ∃ k, P k ∧ k ≤ N ∧ ∀ j < k, ¬ P j :=
      ⟨Nat.find hex_P, Nat.find_spec hex_P, Nat.find_min' hex_P hex_N,
        fun _ hj => Nat.find_min hex_P hj⟩
    have hgt_ek : Real.exp (k : ℝ) * x < (n : ℝ) := by
      cases k with
      | zero => simpa using hxn
      | succ k' =>
        have hnot : ¬ (n ≤ ⌊Real.exp ((k' : ℝ) + 1) * x⌋₊) :=
          hk_min k' (Nat.lt_succ_self k')
        push Not at hnot
        have hlt_floor : (⌊Real.exp ((k' : ℝ) + 1) * x⌋₊ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnot
        have hnat_succ : ((k'.succ : ℕ) : ℝ) = (k' : ℝ) + 1 := Nat.cast_succ k'
        rw [hnat_succ]
        by_contra! hle
        have hnat_le : (n : ℝ) ≤ (⌊Real.exp ((k' : ℝ) + 1) * x⌋₊ : ℝ) := by
          exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr hle
        linarith
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_N), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hk_spec⟩, hgt_ek⟩
  have hsum_le :
      (∑ n ∈ (Finset.range N).filter (fun n : ℕ => x < (n : ℝ)),
        sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ)) ≤
      ∑ n ∈ (Finset.range (N + 1)).biUnion (dyadicBlock x),
        sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
      div_nonneg (sqfOmegaWeight_nonneg hm n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hk => dyadicBlock_disjoint x hk)] at hsum_le
  exact hsum_le

private lemma dyadicBlock_bound {c₃ c₅ σ m x : ℝ} (hc₃ : 0 < c₃) (hc₅ : 0 < c₅)
    (hpartial : ∀ {m x : ℝ}, 2 < m → Real.exp 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sqfOmegaWeight m n ≤ c₃ * m * x * (Real.log x) ^ (c₅ * m))
    (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hm : 2 < m) (hx : Real.exp 1 ≤ x) (k : ℕ) :
    (∑ n ∈ dyadicBlock x k, sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ)) ≤
      (c₃ * Real.exp 1 ^ 2 * m * ((2 * c₅) * m / (σ - 1 / 2)) ^ (c₅ * m) *
        ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1))) *
        (Real.exp (-(σ - 1 / 2))) ^ k := by
  let δ := σ - 1 / 2
  have hδ0 : 0 < δ := sub_pos.mpr hσ.1
  have hδ1 : δ < 1 := by
    have := hσ.2
    dsimp [δ]
    linarith
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans_le hlogx1
  have h2σ_pos : 0 < 2 * σ := by linarith [hσ.1]
  let y := Real.exp ((k : ℝ) + 1) * x
  have hy_ge : Real.exp 1 ≤ y := by
    have hexp_ge : Real.exp 1 ≤ Real.exp ((k : ℝ) + 1) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
    dsimp [y]
    nlinarith [Real.exp_pos 1]
  have hterm :
      (∑ n ∈ dyadicBlock x k, sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ)) ≤
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, sqfOmegaWeight m n) / (Real.exp (k : ℝ) * x) ^ (2 * σ) := by
    rw [Finset.sum_div]
    calc ∑ n ∈ dyadicBlock x k, sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ)
        ≤ ∑ n ∈ dyadicBlock x k, sqfOmegaWeight m n / (Real.exp (k : ℝ) * x) ^ (2 * σ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hgt : Real.exp (k : ℝ) * x < (n : ℝ) := (Finset.mem_filter.mp hn).2
          refine div_le_div_of_nonneg_left (sqfOmegaWeight_nonneg hm n)
            (Real.rpow_pos_of_pos (by positivity) _) ?_
          exact Real.rpow_le_rpow (by positivity) hgt.le h2σ_pos.le
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, sqfOmegaWeight m n / (Real.exp (k : ℝ) * x) ^ (2 * σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
            div_nonneg (sqfOmegaWeight_nonneg hm n) (Real.rpow_nonneg (by positivity) _)
  have hlogy : Real.log y ≤ ((k : ℝ) + 1) * (2 * Real.log x) := by
    dsimp [y]
    rw [Real.log_mul (Real.exp_pos _).ne' hx_pos.ne', Real.log_exp]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_le : (k : ℝ) * 1 ≤ (k : ℝ) * Real.log x := mul_le_mul_of_nonneg_left hlogx1 hk_nn
    rw [mul_one] at hk_le
    calc (k : ℝ) + 1 + Real.log x
        ≤ ((k : ℝ) * Real.log x + Real.log x) + Real.log x :=
          add_le_add (add_le_add hk_le hlogx1) le_rfl
      _ ≤ 2 * (((k : ℝ) + 1) * Real.log x) := by
          have : 0 ≤ (k : ℝ) * Real.log x := mul_nonneg hk_nn hlogx_pos.le
          linarith
      _ = ((k : ℝ) + 1) * (2 * Real.log x) := by ring
  have hlogy_rpow :
      (Real.log y) ^ (c₅ * m) ≤
        ((k : ℝ) + 1) ^ (c₅ * m) * ((2 : ℝ) ^ (c₅ * m) * (Real.log x) ^ (c₅ * m)) := by
    have hlogy_pos : 0 < Real.log y :=
      zero_lt_one.trans_le (by simpa using Real.log_le_log (Real.exp_pos 1) hy_ge)
    calc (Real.log y) ^ (c₅ * m)
        ≤ (((k : ℝ) + 1) * (2 * Real.log x)) ^ (c₅ * m) :=
          Real.rpow_le_rpow hlogy_pos.le hlogy (by positivity)
      _ = ((k : ℝ) + 1) ^ (c₅ * m) * (2 * Real.log x) ^ (c₅ * m) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = ((k : ℝ) + 1) ^ (c₅ * m) * ((2 : ℝ) ^ (c₅ * m) * (Real.log x) ^ (c₅ * m)) := by
          rw [Real.mul_rpow (by norm_num) hlogx_pos.le]
  have hexp_ident :
      y / (Real.exp (k : ℝ) * x) ^ (2 * σ) =
        Real.exp 1 * Real.exp (-((k : ℝ) * δ)) * Real.exp (-((k : ℝ) * δ)) / x ^ (2 * σ - 1) := by
    dsimp [y, δ]
    rw [Real.mul_rpow (Real.exp_pos _).le hx_pos.le, ← Real.exp_mul]
    have hexp_num : Real.exp ((k : ℝ) + 1) = Real.exp 1 * Real.exp (k : ℝ) := by
      rw [← Real.exp_add]; ring_nf
    have hx_pow : x / x ^ (2 * σ) = (x ^ (2 * σ - 1))⁻¹ := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx_pos, ← Real.rpow_neg hx_pos.le]
      congr 1
      ring
    have hexp_pow :
        Real.exp (k : ℝ) / Real.exp ((k : ℝ) * (2 * σ)) =
          Real.exp (-((k : ℝ) * (σ - 1 / 2))) * Real.exp (-((k : ℝ) * (σ - 1 / 2))) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp ((k : ℝ) + 1) * x / (Real.exp ((k : ℝ) * (2 * σ)) * x ^ (2 * σ))
        = Real.exp 1 * (Real.exp (k : ℝ) / Real.exp ((k : ℝ) * (2 * σ))) * (x / x ^ (2 * σ)) := by
          rw [hexp_num]; ring
      _ = Real.exp 1 * (Real.exp (-((k : ℝ) * (σ - 1 / 2))) * Real.exp (-((k : ℝ) * (σ - 1 / 2)))) *
            (x ^ (2 * σ - 1))⁻¹ := by
          rw [hexp_pow, hx_pow]
      _ = Real.exp 1 * Real.exp (-((k : ℝ) * (σ - 1 / 2))) * Real.exp (-((k : ℝ) * (σ - 1 / 2))) /
            x ^ (2 * σ - 1) := by
          ring
  have hcalc := rpow_succ_mul_exp_neg_le (A := c₅ * m) (δ := δ) (by positivity) hδ0 hδ1 k
  have hpow_k : Real.exp (-((k : ℝ) * δ)) = (Real.exp (-δ)) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2c5_pow :
      (2 : ℝ) ^ (c₅ * m) * (c₅ * m / δ) ^ (c₅ * m) = ((2 * c₅) * m / δ) ^ (c₅ * m) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    ring
  calc ∑ n ∈ dyadicBlock x k, sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ)
      ≤ (c₃ * m * y * (Real.log y) ^ (c₅ * m)) / (Real.exp (k : ℝ) * x) ^ (2 * σ) :=
        hterm.trans (div_le_div_of_nonneg_right (hpartial hm hy_ge)
          (Real.rpow_nonneg (by positivity) _))
    _ = c₃ * m * (y / (Real.exp (k : ℝ) * x) ^ (2 * σ)) * (Real.log y) ^ (c₅ * m) := by ring
    _ ≤ c₃ * m * (Real.exp 1 * Real.exp (-((k : ℝ) * δ)) * Real.exp (-((k : ℝ) * δ)) /
          x ^ (2 * σ - 1)) *
          (((k : ℝ) + 1) ^ (c₅ * m) * ((2 : ℝ) ^ (c₅ * m) * (Real.log x) ^ (c₅ * m))) := by
        rw [hexp_ident]
        refine mul_le_mul_of_nonneg_left hlogy_rpow ?_
        positivity
    _ = (c₃ * Real.exp 1 * m * (2 : ℝ) ^ (c₅ * m) *
          ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1)) * Real.exp (-((k : ℝ) * δ))) *
          (((k : ℝ) + 1) ^ (c₅ * m) * Real.exp (-((k : ℝ) * δ))) := by
        ring
    _ ≤ (c₃ * Real.exp 1 * m * (2 : ℝ) ^ (c₅ * m) *
          ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1)) * Real.exp (-((k : ℝ) * δ))) *
          (Real.exp 1 * (c₅ * m / δ) ^ (c₅ * m)) :=
        mul_le_mul_of_nonneg_left hcalc (by positivity)
    _ = (c₃ * Real.exp 1 ^ 2 * m * ((2 : ℝ) ^ (c₅ * m) * (c₅ * m / δ) ^ (c₅ * m)) *
          ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1))) * (Real.exp (-δ)) ^ k := by
        rw [← hpow_k]; ring
    _ = (c₃ * Real.exp 1 ^ 2 * m * ((2 * c₅) * m / δ) ^ (c₅ * m) *
          ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1))) * (Real.exp (-δ)) ^ k := by
        rw [h2c5_pow]

/-- **Lemma 3.2** (`sign_changes_III_revision.tex`, Section 3): for any `c_5 > 0` satisfying the
conclusion of Lemma 3.1, there exist absolute constants `c_7 > 0` and `c_8 > 0` such that for all
`\sigma \in (1/2, 1)`, `m > 2` (generalizing `m \ge 4`), and `x \ge \exp 1`, the tail series
converges and satisfies
`\sum_{n > x} \mu(n)^2 (m - 1)^{\omega(n)} n^{-2\sigma} \le
(c_7^m m^{c_5 m} / (\sigma - 1/2)^{c_8 m}) ((\log x)^{c_5 m} / x^{2\sigma - 1})`. -/
theorem lemma_evaluacao_da_serie {c₅ : ℝ} (hc₅ : 0 < c₅)
    (hpartial : ∃ c₃ > 0, ∀ {m x : ℝ}, 2 < m → Real.exp 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n ≤
        c₃ * m * x * (Real.log x) ^ (c₅ * m)) :
    ∃ c₇ > 0, ∃ c₈ > 0, ∀ {σ m x : ℝ},
      σ ∈ Set.Ioo (1 / 2 : ℝ) 1 → 2 < m → Real.exp 1 ≤ x →
        Summable (fun n : ℕ => if x < (n : ℝ) then
          (ArithmeticFunction.moebius n : ℝ) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) ^ (2 * σ) else 0) ∧
        (∑' n : ℕ, if x < (n : ℝ) then
          (ArithmeticFunction.moebius n : ℝ) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) ^ (2 * σ) else 0) ≤
          (c₇ ^ m * m ^ (c₅ * m) / (σ - 1 / 2) ^ (c₈ * m)) *
            ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1)) := by
  obtain ⟨c₃, hc₃, hpart⟩ := hpartial
  let c₇ : ℝ := (2 * c₃ * Real.exp 1 ^ 2 + 1) * 2 * (2 * c₅) ^ c₅
  let c₈ : ℝ := c₅ + 1
  have hc₇ : 0 < c₇ := by positivity
  have hc₈ : 0 < c₈ := by positivity
  refine ⟨c₇, hc₇, c₈, hc₈, ?_⟩
  intro σ m x hσ hm hx
  let δ := σ - 1 / 2
  have hδ0 : 0 < δ := sub_pos.mpr hσ.1
  have hδ1 : δ < 1 := by
    have := hσ.2
    dsimp [δ]
    linarith
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans_le hlogx1
  let A : ℝ := c₃ * Real.exp 1 ^ 2 * m * ((2 * c₅) * m / δ) ^ (c₅ * m) *
    ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1))
  have hA_nn : 0 ≤ A := by positivity
  let r : ℝ := Real.exp (-δ)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0)
  have hgeom : Summable (fun k : ℕ => A * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left A
  let f : ℕ → ℝ := fun n => if x < (n : ℝ) then sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ) else 0
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp [f]
    split_ifs
    · exact div_nonneg (sqfOmegaWeight_nonneg hm n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  have hrange_bound : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ ∑' k : ℕ, A * r ^ k := by
    intro N
    calc ∑ n ∈ Finset.range N, f n
        ≤ ∑ k ∈ Finset.range (N + 1),
            ∑ n ∈ dyadicBlock x k, sqfOmegaWeight m n / (n : ℝ) ^ (2 * σ) :=
          range_tail_le_sum_dyadicBlocks hm hx N
      _ ≤ ∑ k ∈ Finset.range (N + 1), A * r ^ k :=
          Finset.sum_le_sum fun k _ => dyadicBlock_bound hc₃ hc₅ hpart hσ hm hx k
      _ ≤ ∑' k : ℕ, A * r ^ k :=
          hgeom.sum_le_tsum (Finset.range (N + 1)) fun k _ => mul_nonneg hA_nn (pow_nonneg hr_nn k)
  have hsumm : Summable f := summable_of_sum_range_le hf_nn hrange_bound
  have htsum_le : ∑' n : ℕ, f n ≤ ∑' k : ℕ, A * r ^ k :=
    hsumm.tsum_le_of_sum_range_le hrange_bound
  have hgeom_val : ∑' k : ℕ, A * r ^ k = A * (1 - r)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
  have hinv := inv_one_sub_exp_neg_le hδ0 hδ1
  have hm_le_two_pow : m ≤ (2 : ℝ) ^ m := by
    have hnat_all : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        calc k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ k + 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
    let n := ⌊m⌋₊
    have hn_ge2 : 2 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hm.le)
    have hnat : n + 1 ≤ 2 ^ n := hnat_all n hn_ge2
    have hm_lt : m < (n : ℝ) + 1 := Nat.lt_floor_add_one m
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    have hrpow_n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
    calc m ≤ (n : ℝ) + 1 := hm_lt.le
      _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ n := hcast
      _ = (2 : ℝ) ^ (n : ℝ) := hrpow_n
      _ ≤ (2 : ℝ) ^ m :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  have hc3_pow : 2 * c₃ * Real.exp 1 ^ 2 ≤ (2 * c₃ * Real.exp 1 ^ 2 + 1) ^ m := by
    have hpos : 0 < 2 * c₃ * Real.exp 1 ^ 2 := by positivity
    have hb : 1 ≤ 2 * c₃ * Real.exp 1 ^ 2 + 1 := by linarith
    calc 2 * c₃ * Real.exp 1 ^ 2
        ≤ (2 * c₃ * Real.exp 1 ^ 2 + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ (2 * c₃ * Real.exp 1 ^ 2 + 1) ^ m :=
          Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have hc7_pow :
      (2 * c₃ * Real.exp 1 ^ 2) * m * (2 * c₅) ^ (c₅ * m) ≤ c₇ ^ m := by
    dsimp [c₇]
    conv_rhs =>
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact mul_le_mul hc3_pow hm_le_two_pow (by linarith) (by positivity)
  have hδ_pow : (δ ^ (c₅ * m + 1))⁻¹ ≤ (δ ^ (c₈ * m))⁻¹ := by
    refine inv_anti₀ (Real.rpow_pos_of_pos hδ0 _) ?_
    refine Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le ?_
    dsimp [c₈]
    nlinarith
  have hrpow_split :
      ((2 * c₅) * m / δ) ^ (c₅ * m) =
        (2 * c₅) ^ (c₅ * m) * m ^ (c₅ * m) * (δ ^ (c₅ * m))⁻¹ := by
    rw [Real.div_rpow (by positivity) hδ0.le, Real.mul_rpow (by positivity) (by linarith),
      div_eq_mul_inv]
  have hδ_split : (δ ^ (c₅ * m))⁻¹ * δ⁻¹ = (δ ^ (c₅ * m + 1))⁻¹ := by
    rw [← mul_inv, Real.rpow_add hδ0, Real.rpow_one]
  refine ⟨hsumm, ?_⟩
  calc ∑' n : ℕ, f n
      ≤ A * (1 - r)⁻¹ := htsum_le.trans_eq hgeom_val
    _ ≤ A * (2 / δ) := mul_le_mul_of_nonneg_left hinv hA_nn
    _ = ((2 * c₃ * Real.exp 1 ^ 2) * m * (2 * c₅) ^ (c₅ * m)) *
          ((δ ^ (c₅ * m))⁻¹ * δ⁻¹) * m ^ (c₅ * m) *
          ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1)) := by
        dsimp [A]
        rw [hrpow_split]
        ring
    _ ≤ c₇ ^ m * (δ ^ (c₈ * m))⁻¹ * m ^ (c₅ * m) *
          ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1)) := by
        rw [hδ_split]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hc7_pow hδ_pow (inv_nonneg.mpr (Real.rpow_nonneg hδ0.le _)) (by positivity)
    _ = (c₇ ^ m * m ^ (c₅ * m) / (σ - 1 / 2) ^ (c₈ * m)) *
          ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1)) := by
        dsimp [δ]
        ring

end DyadicTailSeriesAndLemma32

end Papers.arxiv_2408_15589
end
