module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Size2Enum
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential generating function and asymptotics for size-2 endhered patterns

This module formalizes Lemma 2.14 (Section 2.3) and all asymptotic results of Section 2.4 of
Biane, Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`):

* the bivariate exponential generating function
  `B(z, u) = ∑_{n ≥ 0} (∑_{k=0}^n b_{n,k} u^k) z^n / n! = exp(z(u - 1)) / √((1 - 2z)^3)`
  for `|z| < 1/2`, together with its row specialization `[u^k] B(z, u)`;
* Theorem 2.16: for every fixed `k : ℕ`,
  `a_{n,k} ~ (1 / (2^k * k!)) * (2 / e)^(n + 1/2) * n^n` as `n → ∞` (for both `21` and `12`);
* Corollary 2.18: the distribution of occurrences of `21` (resp. `12`)
  in a uniform random matching of size `n` converges to the Poisson distribution with parameter
  `1/2`: `a_{n,k} / (2n - 1)‼ → exp(-1/2) / (2^k * k!)`, i.e. the singleton mass of
  `ProbabilityTheory.poissonMeasure (1/2)`;
* Corollary 2.19: for every `k : ℕ`, `a_{n,k} / a_{n,k+1} → 2(k + 1)` as `n → ∞`.

## Main declarations

* `Papers.arxiv_2404_18802.hasSum_doubleFactorial_egf`:
  `∑ (2n + 1)‼ z^n / n! = 1 / √((1 - 2z)^3)` for `|z| < 1/2`.
* `Papers.arxiv_2404_18802.hasSum_egf_pattern21_zero`,
  `Papers.arxiv_2404_18802.hasSum_egf_pattern21`,
  `Papers.arxiv_2404_18802.hasSum_egf_pattern21_row`:
  Lemma 2.14.
* `Papers.arxiv_2404_18802.tendsto_patternDist_pattern21_div_doubleFactorial`,
  `Papers.arxiv_2404_18802.tendsto_patternDist_pattern21_poisson`:
  Corollary 2.18.
* `Papers.arxiv_2404_18802.isEquivalent_patternDist_pattern21`,
  `Papers.arxiv_2404_18802.isEquivalent_patternDist_pattern12`:
  Theorem 2.16.
* `Papers.arxiv_2404_18802.tendsto_patternDist_pattern21_ratio`:
  Corollary 2.19.

## Source correspondence

* Lemma 2.14
* Theorem 2.16
* Corollary 2.18
* Corollary 2.19 (unlabelled corollary after Corollary 2.18)

## Formalization Notes

None.
-/

public section

open scoped Nat Topology Asymptotics NNReal

namespace Papers.arxiv_2404_18802

section ExponentialGeneratingFunction

private theorem ring_choose_three_halves_mul_two_pow (n : ℕ) :
    Ring.choose ((3 : ℝ) / 2 + (n : ℝ) - 1) n * (2 : ℝ) ^ n = ((2 * n + 1)‼ : ℝ) / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hch : Ring.choose ((3 : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) =
        Ring.choose ((3 : ℝ) / 2 + (m : ℝ) - 1) m * ((3 : ℝ) / 2 + (m : ℝ)) / ((m : ℝ) + 1) := by
      have h1 : (3 : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) - 1 = ((3 : ℝ) / 2 + (m : ℝ) - 1) + 1 := by
        push_cast; ring
      rw [h1, Ring.choose_eq_smul, Ring.choose_eq_smul]
      simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hdp : (descPochhammer ℤ (m + 1)).smeval ((3 : ℝ) / 2 + (m : ℝ) - 1 + 1) =
          ((3 : ℝ) / 2 + (m : ℝ)) * (descPochhammer ℤ m).smeval ((3 : ℝ) / 2 + (m : ℝ) - 1) := by
        rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
          Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
        ring_nf
      rw [hdp]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m ! : ℝ) ≠ 0 := by positivity
      field_simp
    have hdf : (2 * (m + 1) + 1)‼ = (2 * m + 3) * (2 * m + 1)‼ := by
      change (2 * m + 1 + 2)‼ = _
      rw [Nat.doubleFactorial_add_two]
    rw [hch, pow_succ, hdf, Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m ! : ℝ) ≠ 0 := by positivity
    calc Ring.choose ((3 : ℝ) / 2 + (m : ℝ) - 1) m * ((3 : ℝ) / 2 + (m : ℝ)) / ((m : ℝ) + 1) *
          ((2 : ℝ) ^ m * 2)
        = (Ring.choose ((3 : ℝ) / 2 + (m : ℝ) - 1) m * (2 : ℝ) ^ m) *
            ((2 * (m : ℝ) + 3) / ((m : ℝ) + 1)) := by ring
      _ = (((2 * m + 1)‼ : ℝ) / (m ! : ℝ)) * ((2 * (m : ℝ) + 3) / ((m : ℝ) + 1)) := by rw [ih]
      _ = (2 * (m : ℝ) + 3) * ((2 * m + 1)‼ : ℝ) / (((m : ℝ) + 1) * (m ! : ℝ)) := by
          field_simp

/-- Standard binomial series `∑_{n ≥ 0} (2n + 1)‼ z^n / n! = 1 / √((1 - 2z)^3)` for `|z| < 1/2`. -/
theorem hasSum_doubleFactorial_egf {z : ℝ} (hz : |z| < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((2 * n + 1)‼ : ℝ) * (z ^ n / (n ! : ℝ)))
      (1 / Real.sqrt ((1 - 2 * z) ^ 3)) := by
  have h1m2z : 0 < 1 - 2 * z := by
    have : z < 1 / 2 := (abs_lt.mp hz).2
    linarith
  have h2z_mem : (2 * z : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    have hlt : ‖2 * z‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    exact_mod_cast hlt
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((3 : ℝ) / 2)).hasSum h2z_mem
  have hrhs : 1 / (1 - (0 + 2 * z)) ^ ((3 : ℝ) / 2) = 1 / Real.sqrt ((1 - 2 * z) ^ 3) := by
    rw [zero_add, Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - 2 * z) 3, ← Real.rpow_mul h1m2z.le]
    congr 2
    norm_num
  rw [hrhs] at hfps
  refine hfps.congr_fun fun n ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
  have hc := ring_choose_three_halves_mul_two_pow n
  calc ((2 * n + 1)‼ : ℝ) * (z ^ n / (n ! : ℝ))
      = (((2 * n + 1)‼ : ℝ) / (n ! : ℝ)) * z ^ n := by ring
    _ = (Ring.choose ((3 : ℝ) / 2 + (n : ℝ) - 1) n * (2 : ℝ) ^ n) * z ^ n := by rw [← hc]
    _ = Ring.choose (3 / 2 + (n : ℝ) - 1) n * (2 ^ n * z ^ n) := by ring

/-- Exponential generating function of the 0th shifted row `b_{n, 0}`:
`∑_{n ≥ 0} b_{n, 0} z^n / n! = exp(-z) / √((1 - 2z)^3)` for `|z| < 1/2`. -/
theorem hasSum_egf_pattern21_zero {z : ℝ} (hz : |z| < 1 / 2) :
    HasSum (fun n : ℕ ↦ (shiftedDist21 n 0 : ℝ) * (z ^ n / (n ! : ℝ)))
      (Real.exp (-z) / Real.sqrt ((1 - 2 * z) ^ 3)) := by
  let f : ℕ → ℝ := fun n ↦ (-z) ^ n / (n ! : ℝ)
  let g : ℕ → ℝ := fun n ↦ ((2 * n + 1)‼ : ℝ) * (z ^ n / (n ! : ℝ))
  have hf_sum : HasSum f (Real.exp (-z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-z)
  have hg_sum : HasSum g (1 / Real.sqrt ((1 - 2 * z) ^ 3)) := hasSum_doubleFactorial_egf hz
  have hf_norm : Summable fun n ↦ ‖f n‖ := by
    simpa [f, norm_div, norm_pow, Real.norm_eq_abs, abs_neg] using
      (Real.summable_pow_div_factorial |z|)
  have hg_norm : Summable fun n ↦ ‖g n‖ := by
    have hpos := hasSum_doubleFactorial_egf (z := |z|) (by rwa [abs_abs])
    refine hpos.summable.congr fun n ↦ ?_
    simp only [g, norm_mul, norm_div, norm_pow, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * n + 1)‼ : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ))]
  have hprod_eq : (∑' n, f n) * (∑' n, g n) =
      ∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  have hprod_summable : Summable fun n ↦ ∑ k ∈ Finset.range (n + 1), f k * g (n - k) :=
    (summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).of_norm
  have hterm : ∀ n : ℕ, (shiftedDist21 n 0 : ℝ) * (z ^ n / (n ! : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    intro n
    rw [shiftedDist21_def]
    have hsum_real : (patternDist pattern21 (n + 1) 0 : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) * ((2 * k + 1)‼ : ℝ) := by
      exact_mod_cast patternDist_pattern21_zeroth_row_sum n
    rw [hsum_real, Finset.sum_mul, ← Finset.sum_range_reflect (fun k ↦ f k * g (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := by omega
    rw [hsub1, hsub2]
    dsimp only [f, g]
    have hch : (Nat.choose n k : ℝ) * ((k ! : ℝ) * ((n - k)! : ℝ)) = (n ! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hkn
      have h' : Nat.choose n k * (k ! * (n - k)!) = n ! := by linarith
      exact_mod_cast h'
    have hfact_pos : (n ! : ℝ) ≠ 0 := by positivity
    have hk_pos : (k ! : ℝ) ≠ 0 := by positivity
    have hnk_pos : ((n - k)! : ℝ) ≠ 0 := by positivity
    have hch_div : (Nat.choose n k : ℝ) / (n ! : ℝ) = 1 / ((n - k)! : ℝ) / (k ! : ℝ) := by
      field_simp
      linarith
    have hneg_pow : (-z) ^ (n - k) = (-1 : ℝ) ^ (n - k) * z ^ (n - k) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hz_pow : z ^ (n - k) * z ^ k = z ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hneg_pow]
    calc (-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) * ((2 * k + 1)‼ : ℝ) * (z ^ n / (n ! : ℝ))
        = (-1 : ℝ) ^ (n - k) * ((2 * k + 1)‼ : ℝ) * z ^ n *
            ((Nat.choose n k : ℝ) / (n ! : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (n - k) * ((2 * k + 1)‼ : ℝ) * (z ^ (n - k) * z ^ k) *
            (1 / ((n - k)! : ℝ) / (k ! : ℝ)) := by rw [hz_pow, hch_div]
      _ = (-1 : ℝ) ^ (n - k) * z ^ (n - k) / ((n - k)! : ℝ) *
            (((2 * k + 1)‼ : ℝ) * (z ^ k / (k ! : ℝ))) := by ring
  have hhas := hprod_summable.hasSum
  rw [← hprod_eq, hf_sum.tsum_eq, hg_sum.tsum_eq, mul_one_div] at hhas
  exact hhas.congr_fun hterm

/-- For `|z| < 1 / 2` and any `u : ℝ`, the bivariate exponential generating function of the
shifted distribution `shiftedDist21 n k = patternDist pattern21 (n + 1) k` converges to
`exp(z * (u - 1)) / √((1 - 2 * z)^3)`. -/
theorem hasSum_egf_pattern21 {z : ℝ} (hz : |z| < 1 / 2) (u : ℝ) :
    HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (shiftedDist21 n k : ℝ) * u ^ k) *
        (z ^ n / (n ! : ℝ)))
      (Real.exp (z * (u - 1)) / Real.sqrt ((1 - 2 * z) ^ 3)) := by
  let f : ℕ → ℝ := fun n ↦ (shiftedDist21 n 0 : ℝ) * (z ^ n / (n ! : ℝ))
  let g : ℕ → ℝ := fun n ↦ (z * u) ^ n / (n ! : ℝ)
  have hf_sum : HasSum f (Real.exp (-z) / Real.sqrt ((1 - 2 * z) ^ 3)) :=
    hasSum_egf_pattern21_zero hz
  have hg_sum : HasSum g (Real.exp (z * u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (z * u)
  have hf_norm : Summable fun n ↦ ‖f n‖ := by
    have hpos := hasSum_doubleFactorial_egf (z := |z|) (by rwa [abs_abs])
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpos.summable
    simp only [f, norm_mul, norm_div, norm_pow, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (shiftedDist21 n 0 : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ))]
    gcongr
    have hle : shiftedDist21 n 0 ≤ (2 * n + 1)‼ := by
      rw [shiftedDist21_def, patternDist_def]
      calc (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * (n + 1))) ↦
              occurrenceCount μ pattern21 = 0).card
          ≤ (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * (n + 1))))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 * (n + 1) - 1)‼ := by
            rw [Finset.card_univ, card_perfectMatching_fin_two_mul]
        _ = (2 * n + 1)‼ := by congr 1
    exact_mod_cast hle
  have hg_norm : Summable fun n ↦ ‖g n‖ := by
    simpa [g, norm_div, norm_pow, Real.norm_eq_abs] using
      (Real.summable_pow_div_factorial |z * u|)
  have hprod_eq : (∑' n, f n) * (∑' n, g n) =
      ∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  have hprod_summable : Summable fun n ↦ ∑ k ∈ Finset.range (n + 1), f k * g (n - k) :=
    (summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).of_norm
  have hterm : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (shiftedDist21 n k : ℝ) * u ^ k) * (z ^ n / (n ! : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    intro n
    rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun k ↦ f k * g (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := by omega
    rw [hsub1, hsub2, shiftedDist21_def,
      patternDist_pattern21_eq_choose_mul (n := n + 1) (k := k) (by omega)]
    have hsub3 : n + 1 - k = (n - k) + 1 := by omega
    have hsub4 : n + 1 - 1 = n := by omega
    rw [hsub3, hsub4, ← shiftedDist21_def, Nat.cast_mul]
    dsimp only [f, g]
    have hch : (Nat.choose n k : ℝ) * ((k ! : ℝ) * ((n - k)! : ℝ)) = (n ! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hkn
      have h' : Nat.choose n k * (k ! * (n - k)!) = n ! := by linarith
      exact_mod_cast h'
    have hfact_pos : (n ! : ℝ) ≠ 0 := by positivity
    have hk_pos : (k ! : ℝ) ≠ 0 := by positivity
    have hnk_pos : ((n - k)! : ℝ) ≠ 0 := by positivity
    have hch_div : (Nat.choose n k : ℝ) / (n ! : ℝ) = 1 / ((n - k)! : ℝ) / (k ! : ℝ) := by
      field_simp
      linarith
    have hz_pow : z ^ (n - k) * z ^ k = z ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [mul_pow]
    calc (Nat.choose n k : ℝ) * (shiftedDist21 (n - k) 0 : ℝ) * u ^ k * (z ^ n / (n ! : ℝ))
        = (shiftedDist21 (n - k) 0 : ℝ) * u ^ k * z ^ n *
            ((Nat.choose n k : ℝ) / (n ! : ℝ)) := by ring
      _ = (shiftedDist21 (n - k) 0 : ℝ) * u ^ k * (z ^ (n - k) * z ^ k) *
            (1 / ((n - k)! : ℝ) / (k ! : ℝ)) := by rw [hz_pow, hch_div]
      _ = (shiftedDist21 (n - k) 0 : ℝ) * (z ^ (n - k) / ((n - k)! : ℝ)) *
            (z ^ k * u ^ k / (k ! : ℝ)) := by ring
  have hhas := hprod_summable.hasSum
  have hrhs : Real.exp (-z) / Real.sqrt ((1 - 2 * z) ^ 3) * Real.exp (z * u) =
      Real.exp (z * (u - 1)) / Real.sqrt ((1 - 2 * z) ^ 3) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  rw [← hprod_eq, hf_sum.tsum_eq, hg_sum.tsum_eq, hrhs] at hhas
  exact hhas.congr_fun hterm

/-- For `|z| < 1 / 2` and any `k : ℕ`, the exponential generating function of the shifted `k`-th
row `shiftedDist21 n k = patternDist pattern21 (n + 1) k` converges to
`(z^k / k!) * exp(-z) / √((1 - 2 * z)^3)`. -/
theorem hasSum_egf_pattern21_row (k : ℕ) {z : ℝ} (hz : |z| < 1 / 2) :
    HasSum (fun n : ℕ ↦ (shiftedDist21 n k : ℝ) * (z ^ n / (n ! : ℝ)))
      ((z ^ k / (k ! : ℝ)) * (Real.exp (-z) / Real.sqrt ((1 - 2 * z) ^ 3))) := by
  have h0 := (hasSum_egf_pattern21_zero hz).mul_left (z ^ k / (k ! : ℝ))
  rw [← hasSum_nat_add_iff' k]
  have hinit : ∑ i ∈ Finset.range k, (shiftedDist21 i k : ℝ) * (z ^ i / (i ! : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i + 1 ≤ k := Finset.mem_range.mp hi
    rw [shiftedDist21_def, patternDist_pattern21_eq_zero_of_le (by omega) hik]
    simp
  rw [hinit, sub_zero]
  refine h0.congr_fun fun m ↦ ?_
  rw [shiftedDist21_def, patternDist_pattern21_eq_choose_mul (n := m + k + 1) (k := k) (by omega)]
  have hsub1 : m + k + 1 - 1 = m + k := by omega
  have hsub2 : m + k + 1 - k = m + 1 := by omega
  rw [hsub1, hsub2, ← shiftedDist21_def, Nat.cast_mul]
  have hch : (Nat.choose (m + k) k : ℝ) * ((k ! : ℝ) * (m ! : ℝ)) = ((m + k)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := m + k) (k := k) (by omega)
    have hm : m + k - k = m := by omega
    rw [hm] at h
    have h' : Nat.choose (m + k) k * (k ! * m !) = (m + k)! := by linarith
    exact_mod_cast h'
  have hmk_pos : ((m + k)! : ℝ) ≠ 0 := by positivity
  have hk_pos : (k ! : ℝ) ≠ 0 := by positivity
  have hm_pos : (m ! : ℝ) ≠ 0 := by positivity
  have hch_div : (Nat.choose (m + k) k : ℝ) / ((m + k)! : ℝ) = 1 / (k ! : ℝ) / (m ! : ℝ) := by
    field_simp
    linarith
  rw [pow_add]
  calc (Nat.choose (m + k) k : ℝ) * (shiftedDist21 m 0 : ℝ) *
        (z ^ m * z ^ k / ((m + k)! : ℝ))
      = (shiftedDist21 m 0 : ℝ) * (z ^ m * z ^ k) *
          ((Nat.choose (m + k) k : ℝ) / ((m + k)! : ℝ)) := by ring
    _ = (shiftedDist21 m 0 : ℝ) * (z ^ m * z ^ k) * (1 / (k ! : ℝ) / (m ! : ℝ)) := by
        rw [hch_div]
    _ = z ^ k / (k ! : ℝ) * ((shiftedDist21 m 0 : ℝ) * (z ^ m / (m ! : ℝ))) := by ring

end ExponentialGeneratingFunction

section Asymptotics

private theorem descFactorial_div_doubleFactorial_eq (n j : ℕ) (hjn : j ≤ n) :
    (Nat.choose n j : ℝ) * ((2 * (n - j) + 1)‼ : ℝ) / ((2 * n + 1)‼ : ℝ) =
      (1 / (j ! : ℝ)) *
        ∏ i ∈ Finset.range j, ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ) := by
  induction j with
  | zero =>
    have hpos : ((2 * n + 1)‼ : ℝ) ≠ 0 := by positivity
    simp [div_self hpos]
  | succ m ih =>
    have hmn : m ≤ n := by omega
    have hprod_step :
        ∏ i ∈ Finset.range (m + 1), ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ) =
        (∏ i ∈ Finset.range m, ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ)) *
          (((n - m : ℕ) : ℝ) / ((2 * n + 1 - 2 * m : ℕ) : ℝ)) :=
      Finset.prod_range_succ _ m
    rw [hprod_step, Nat.factorial_succ]
    have hch : (Nat.choose n (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        (Nat.choose n m : ℝ) * ((n - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n m
    have hdf : (2 * (n - m) + 1)‼ = (2 * n + 1 - 2 * m) * (2 * (n - (m + 1)) + 1)‼ := by
      have h1 : 2 * (n - m) + 1 = (2 * (n - (m + 1)) + 1) + 2 := by omega
      have h2 : 2 * (n - (m + 1)) + 1 + 2 = 2 * n + 1 - 2 * m := by omega
      rw [h1, Nat.doubleFactorial_add_two, h2]
    have hih := ih hmn
    have hm1_pos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf_pos : (m ! : ℝ) ≠ 0 := by positivity
    have h2n_pos : ((2 * n + 1)‼ : ℝ) ≠ 0 := by positivity
    have hden_pos : ((2 * n + 1 - 2 * m : ℕ) : ℝ) ≠ 0 := by
      have : 0 < 2 * n + 1 - 2 * m := by omega
      positivity
    have hdfR : ((2 * (n - m) + 1)‼ : ℝ) =
        ((2 * n + 1 - 2 * m : ℕ) : ℝ) * ((2 * (n - (m + 1)) + 1)‼ : ℝ) := by
      exact_mod_cast hdf
    have hgoal_mul :
        (Nat.choose n (m + 1) : ℝ) * ((2 * (n - (m + 1)) + 1)‼ : ℝ) / ((2 * n + 1)‼ : ℝ) =
        ((Nat.choose n m : ℝ) * ((2 * (n - m) + 1)‼ : ℝ) / ((2 * n + 1)‼ : ℝ)) *
          (((n - m : ℕ) : ℝ) / ((2 * n + 1 - 2 * m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      rw [hdfR]
      have hch' : (Nat.choose n (m + 1) : ℝ) =
          (Nat.choose n m : ℝ) * ((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        field_simp
        linarith
      rw [hch']
      field_simp
    rw [hgoal_mul, hih]
    push_cast
    have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private theorem term_le_half_pow (n j : ℕ) (hjn : j ≤ n) :
    ∏ i ∈ Finset.range j, ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ]
    refine mul_le_mul (ih (by omega)) ?_ (by positivity) (by positivity)
    have hden : (0 : ℝ) < ((2 * n + 1 - 2 * m : ℕ) : ℝ) := by
      have : 0 < 2 * n + 1 - 2 * m := by omega
      positivity
    rw [div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 2)]
    have hineq : (n - m) * 2 ≤ 2 * n + 1 - 2 * m := by omega
    have hineqR : ((n - m : ℕ) : ℝ) * 2 ≤ ((2 * n + 1 - 2 * m : ℕ) : ℝ) := by exact_mod_cast hineq
    linarith

private theorem tendsto_prod_ratio_half (j : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.range j, ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ))
      Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ j)) := by
  induction j with
  | zero => simp
  | succ m ih =>
    have heq : (fun n : ℕ ↦
        ∏ i ∈ Finset.range (m + 1), ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ)) =
        (fun n : ℕ ↦
          (∏ i ∈ Finset.range m, ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ)) *
          (((n - m : ℕ) : ℝ) / ((2 * n + 1 - 2 * m : ℕ) : ℝ))) := by
      funext n; exact Finset.prod_range_succ _ m
    rw [heq, pow_succ]
    refine ih.mul ?_
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ((n - m : ℕ) : ℝ) / ((2 * n + 1 - 2 * m : ℕ) : ℝ) =
          (1 - (m : ℝ) / (n : ℝ)) / (2 + (1 - 2 * (m : ℝ)) / (n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (m + 1)] with n hn
      have hnm : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega)]
      have h2nm : ((2 * n + 1 - 2 * m : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - 2 * (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      rw [hnm, h2nm]
      field_simp
      ring
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 - (m : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (m : ℝ))
      rw [mul_zero, sub_zero] at h
      exact h.congr fun n ↦ by rw [mul_one_div]
    have hden :
        Filter.Tendsto (fun n : ℕ ↦ 2 + (1 - 2 * (m : ℝ)) / (n : ℝ)) Filter.atTop (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).add (hinv.const_mul (1 - 2 * (m : ℝ)))
      rw [mul_zero, add_zero] at h
      exact h.congr fun n ↦ by rw [mul_one_div]
    exact hnum.div hden (by norm_num)

/-- Key limit: `a_{n+1, 0} / (2n + 1)‼ → exp(-1/2)` as `n → ∞`. -/
theorem tendsto_shiftedDist21_zero_div_doubleFactorial :
    Filter.Tendsto
      (fun n : ℕ ↦ (shiftedDist21 n 0 : ℝ) / ((2 * n + 1)‼ : ℝ))
      Filter.atTop (𝓝 (Real.exp (-(1 : ℝ) / 2))) := by
  let g : ℕ → ℕ → ℝ := fun n j ↦
    if j ≤ n then
      (-1 : ℝ) ^ j * (1 / (j ! : ℝ)) *
        ∏ i ∈ Finset.range j, ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ)
    else 0
  let lim : ℕ → ℝ := fun j ↦ (-(1 : ℝ) / 2) ^ j / (j ! : ℝ)
  have hhasSum : HasSum lim (Real.exp (-(1 : ℝ) / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-(1 : ℝ) / 2)
  have htsum_eq : ∀ n : ℕ, (shiftedDist21 n 0 : ℝ) / ((2 * n + 1)‼ : ℝ) = ∑' j, g n j := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun j hj ↦ by
      have : ¬ (j ≤ n) := by
        simp only [Finset.mem_range, not_lt] at hj; omega
      simp [g, this])]
    rw [shiftedDist21_def]
    have hsum_real : (patternDist pattern21 (n + 1) 0 : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) * ((2 * k + 1)‼ : ℝ) := by
      exact_mod_cast patternDist_pattern21_zeroth_row_sum n
    rw [hsum_real, Finset.sum_div, ← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : n + 1 - 1 - j = n - j := by omega
    have hsub2 : n - (n - j) = j := by omega
    rw [hsub1, hsub2, Nat.choose_symm hjn]
    simp only [g, hjn, ↓reduceIte]
    rw [mul_assoc, mul_div_assoc, descFactorial_div_doubleFactorial_eq n j hjn, ← mul_assoc]
  have hbound : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j / (j ! : ℝ) := by
    simpa using (Real.summable_pow_div_factorial (1 / 2 : ℝ))
  have hle : ∀ n j : ℕ, ‖g n j‖ ≤ (1 / 2 : ℝ) ^ j / (j ! : ℝ) := by
    intro n j
    by_cases hjn : j ≤ n
    · simp only [g, hjn, ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_div]
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (j ! : ℝ)),
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity),
        one_div_mul_eq_div]
      gcongr
      exact term_le_half_pow n j hjn
    · simp only [g, hjn, ↓reduceIte, norm_zero]
      positivity
  have hpoint : ∀ j : ℕ, Filter.Tendsto (fun n ↦ g n j) Filter.atTop (𝓝 (lim j)) := by
    intro j
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        g n j = (-1 : ℝ) ^ j * (1 / (j ! : ℝ)) *
          ∏ i ∈ Finset.range j, ((n - i : ℕ) : ℝ) / ((2 * n + 1 - 2 * i : ℕ) : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop j] with n hn
      simp [g, hn]
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    have h := (tendsto_prod_ratio_half j).const_mul ((-1 : ℝ) ^ j * (1 / (j ! : ℝ)))
    have hlim_eq : (-1 : ℝ) ^ j * (1 / (j ! : ℝ)) * (1 / 2 : ℝ) ^ j = lim j := by
      dsimp only [lim]
      have hpow : (-(1 : ℝ) / 2) ^ j = (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by
        rw [show -(1 : ℝ) / 2 = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow]
      rw [hpow]
      ring
    rwa [hlim_eq] at h
  have htend := tendsto_tsum_of_dominated_convergence hbound hpoint
    (Filter.Eventually.of_forall hle)
  rw [hhasSum.tsum_eq] at htend
  exact htend.congr (fun n ↦ (htsum_eq n).symm)

/-- For every fixed `k : ℕ`, the fraction of size-`n` matchings with `k` occurrences of
`pattern21` converges to `exp(-1 / 2) / (2^k * k!)` as `n → ∞`. -/
theorem tendsto_patternDist_pattern21_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern21 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ k * (k ! : ℝ)))) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (patternDist pattern21 n k : ℝ) / ((2 * n - 1)‼ : ℝ) =
        ((shiftedDist21 (n - 1 - k) 0 : ℝ) / ((2 * (n - 1 - k) + 1)‼ : ℝ)) *
        ((1 / (k ! : ℝ)) *
          ∏ i ∈ Finset.range k, ((n - 1 - i : ℕ) : ℝ) / ((2 * (n - 1) + 1 - 2 * i : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have hkn : k < n := by omega
    rw [patternDist_pattern21_eq_choose_mul hkn, Nat.cast_mul]
    have hm_eq : n - k = (n - 1 - k) + 1 := by omega
    have h2n_eq : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [hm_eq, ← shiftedDist21_def, h2n_eq]
    have hdesc := descFactorial_div_doubleFactorial_eq (n - 1) k (by omega)
    rw [← hdesc]
    have hpos : ((2 * (n - 1 - k) + 1)‼ : ℝ) ≠ 0 := by positivity
    have hpos2 : ((2 * (n - 1) + 1)‼ : ℝ) ≠ 0 := by positivity
    field_simp
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  have hshift : Filter.Tendsto (fun n : ℕ ↦ n - 1 - k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + k + 1, fun n hn ↦ by omega⟩
  have h1 : Filter.Tendsto
      (fun n : ℕ ↦ (shiftedDist21 (n - 1 - k) 0 : ℝ) / ((2 * (n - 1 - k) + 1)‼ : ℝ))
      Filter.atTop (𝓝 (Real.exp (-(1 : ℝ) / 2))) :=
    tendsto_shiftedDist21_zero_div_doubleFactorial.comp hshift
  have hshift1 : Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + 1, fun n hn ↦ by omega⟩
  have h2 : Filter.Tendsto
      (fun n : ℕ ↦ (1 / (k ! : ℝ)) *
        ∏ i ∈ Finset.range k, ((n - 1 - i : ℕ) : ℝ) / ((2 * (n - 1) + 1 - 2 * i : ℕ) : ℝ))
      Filter.atTop (𝓝 ((1 / (k ! : ℝ)) * (1 / 2 : ℝ) ^ k)) :=
    ((tendsto_prod_ratio_half k).comp hshift1).const_mul (1 / (k ! : ℝ))
  have hmul := h1.mul h2
  have hlim : Real.exp (-(1 : ℝ) / 2) * ((1 / (k ! : ℝ)) * (1 / 2 : ℝ) ^ k) =
      Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ k * (k ! : ℝ)) := by
    rw [one_div_pow]
    ring
  rwa [hlim] at hmul

/-- In terms of Mathlib's `ProbabilityTheory.poissonMeasure`, the probability that a uniform
random matching of size `n` has `k` occurrences of `pattern21` converges to the Poisson(`1 / 2`)
probability mass `(ProbabilityTheory.poissonMeasure (1 / 2)).real {k}` as `n → ∞`. -/
theorem tendsto_patternDist_pattern21_poisson (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern21 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 ((ProbabilityTheory.poissonMeasure (⟨(1 : ℝ) / 2, by norm_num⟩ : ℝ≥0)).real
        {k})) := by
  let r : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  have heq : (ProbabilityTheory.poissonMeasure r).real {k} =
      Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ k * (k ! : ℝ)) := by
    rw [ProbabilityTheory.poissonMeasure_real_singleton r k]
    change Real.exp (-((1 : ℝ) / 2)) * ((1 : ℝ) / 2) ^ k / (k ! : ℝ) = _
    rw [one_div_pow, neg_div]
    ring
  change Filter.Tendsto _ _ (𝓝 ((ProbabilityTheory.poissonMeasure r).real {k}))
  rw [heq]
  exact tendsto_patternDist_pattern21_div_doubleFactorial k

/-- Stirling asymptotic for the odd double factorial:
`(2n - 1)‼ ~ √2 * (2 / e)^n * n^n` as `n → ∞`. -/
theorem isEquivalent_doubleFactorial_stirling :
    (fun n : ℕ ↦ ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt 2 * (2 / Real.exp 1) ^ n * (n : ℝ) ^ n) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n))
        Filter.atTop (𝓝 (Real.sqrt Real.pi)) :=
      hst.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have hratio : Filter.Tendsto
        (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n)
        Filter.atTop (𝓝 1) := by
      have h := h2.div hst (by positivity)
      rwa [div_self (by positivity)] at h
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ((2 * n - 1)‼ : ℝ) / (Real.sqrt 2 * (2 / Real.exp 1) ^ n * (n : ℝ) ^ n) =
          Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hfac : (2 * n)! = (2 * n)‼ * (2 * n - 1)‼ := by
        have h := Nat.factorial_eq_mul_doubleFactorial (2 * n - 1)
        have h1 : 2 * n - 1 + 1 = 2 * n := by omega
        rwa [h1] at h
      have h2n_even : (2 * n)‼ = 2 ^ n * n ! := Nat.doubleFactorial_two_mul n
      have hdf_eq : ((2 * n - 1)‼ : ℝ) = ((2 * n)! : ℝ) / ((2 : ℝ) ^ n * (n ! : ℝ)) := by
        have h : ((2 * n)! : ℝ) = ((2 : ℝ) ^ n * (n ! : ℝ)) * ((2 * n - 1)‼ : ℝ) := by
          rw [hfac, h2n_even]
          push_cast
          ring
        have hden : (2 : ℝ) ^ n * (n ! : ℝ) ≠ 0 := by positivity
        field_simp
        linarith
      rw [hdf_eq, Stirling.stirlingSeq, Stirling.stirlingSeq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsqrt_eq :
          Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
      have hpow_2n : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
          ((2 : ℝ) ^ n * (2 : ℝ) ^ n) *
            (((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ n) := by
        rw [← pow_add, ← pow_add, ← two_mul, ← mul_pow]
        congr 1
        push_cast
        ring
      rw [hsqrt_eq, hpow_2n]
      have h1 : Real.sqrt 2 ≠ 0 := by positivity
      have h2' : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
      have h3 : (n ! : ℝ) ≠ 0 := by positivity
      have h4 : Real.exp 1 ≠ 0 := by positivity
      have h5 : (n : ℝ) ^ n ≠ 0 := by positivity
      have h7 : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [div_pow, div_pow]
      field_simp
    exact hratio.congr' (Filter.EventuallyEq.symm hev)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < (n : ℝ) := by positivity
    positivity

/-- For every fixed `k : ℕ`, `patternDist pattern21 n k` is asymptotically equivalent to
`(1 / (2^k * k!)) * (2 / e)^(n + 1 / 2) * n^n` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern21 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern21 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 / ((2 : ℝ) ^ k * (k ! : ℝ))) *
        (2 / Real.exp 1) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n) := by
  let c : ℝ := Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ k * (k ! : ℝ))
  have hc_pos : 0 < c := by positivity
  have h1 := tendsto_patternDist_pattern21_div_doubleFactorial k
  have h2 := isEquivalent_doubleFactorial_stirling
  have h1_equiv : (fun n : ℕ ↦ (patternDist pattern21 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ c * ((2 * n - 1)‼ : ℝ)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h := h1.div_const c
    rw [div_self hc_pos.ne'] at h
    refine h.congr fun n ↦ ?_
    change (patternDist pattern21 n k : ℝ) / ((2 * n - 1)‼ : ℝ) / c =
      (patternDist pattern21 n k : ℝ) / (c * ((2 * n - 1)‼ : ℝ))
    rw [div_div, mul_comm]
  have hcomb : (fun n : ℕ ↦ (patternDist pattern21 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ c * (Real.sqrt 2 * (2 / Real.exp 1) ^ n * (n : ℝ) ^ n)) :=
    h1_equiv.trans
      (Asymptotics.IsEquivalent.mul (Asymptotics.IsEquivalent.refl (u := fun _ ↦ c)) h2)
  have heq : (fun n : ℕ ↦ c * (Real.sqrt 2 * (2 / Real.exp 1) ^ n * (n : ℝ) ^ n)) =
      (fun n : ℕ ↦ (1 / ((2 : ℝ) ^ k * (k ! : ℝ))) *
        (2 / Real.exp 1) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n) := by
    funext n
    have h2e_pos : 0 < (2 : ℝ) / Real.exp 1 := by positivity
    have hrpow : (2 / Real.exp 1) ^ ((n : ℝ) + 1 / 2) =
        (2 / Real.exp 1) ^ n * (Real.sqrt 2 * Real.exp (-(1 : ℝ) / 2)) := by
      rw [Real.rpow_add h2e_pos, Real.rpow_natCast, Real.div_rpow (by positivity) (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    rw [hrpow]
    dsimp only [c]
    ring
  rwa [heq] at hcomb

/-- For every fixed `k : ℕ`, `patternDist pattern12 n k` is asymptotically equivalent to
`(1 / (2^k * k!)) * (2 / e)^(n + 1 / 2) * n^n` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern12 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern12 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 / ((2 : ℝ) ^ k * (k ! : ℝ))) *
        (2 / Real.exp 1) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern12 n k : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern21 n k : ℝ)) := by
    funext n
    rw [patternDist_pattern21_eq_pattern12]
  rw [heq]
  exact isEquivalent_patternDist_pattern21 k

/-- For every fixed `k : ℕ`, the ratio
`patternDist pattern21 n k / patternDist pattern21 n (k + 1)` converges to `2 * (k + 1)` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern21_ratio (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern21 n k : ℝ) / (patternDist pattern21 n (k + 1) : ℝ))
      Filter.atTop (𝓝 (2 * ((k : ℝ) + 1))) := by
  have hnum := tendsto_patternDist_pattern21_div_doubleFactorial k
  have hden := tendsto_patternDist_pattern21_div_doubleFactorial (k + 1)
  have hden_pos : Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ (k + 1) * ((k + 1)! : ℝ)) ≠ 0 := by
    positivity
  have hdiv := hnum.div hden hden_pos
  have hlim : (Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ k * (k ! : ℝ))) /
      (Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ (k + 1) * ((k + 1)! : ℝ))) = 2 * ((k : ℝ) + 1) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have h1 : Real.exp (-(1 : ℝ) / 2) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h3 : (k ! : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hlim] at hdiv
  refine hdiv.congr fun n ↦ ?_
  have hdf : ((2 * n - 1)‼ : ℝ) ≠ 0 := by positivity
  change ((patternDist pattern21 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) /
      ((patternDist pattern21 n (k + 1) : ℝ) / ((2 * n - 1)‼ : ℝ)) =
    (patternDist pattern21 n k : ℝ) / (patternDist pattern21 n (k + 1) : ℝ)
  exact div_div_div_cancel_right₀ hdf _ _

/-- For every fixed `k : ℕ`, the fraction of size-`n` matchings with `k` occurrences of
`pattern12` converges to `exp(-1 / 2) / (2^k * k!)` as `n → ∞`. -/
theorem tendsto_patternDist_pattern12_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern12 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (Real.exp (-(1 : ℝ) / 2) / ((2 : ℝ) ^ k * (k ! : ℝ)))) := by
  simpa only [← patternDist_pattern21_eq_pattern12] using
    tendsto_patternDist_pattern21_div_doubleFactorial k

/-- The probability that a uniform random matching of size `n` has `k` occurrences of `pattern12`
converges to the Poisson(`1 / 2`) probability mass
`(ProbabilityTheory.poissonMeasure (1 / 2)).real {k}` as `n → ∞`. -/
theorem tendsto_patternDist_pattern12_poisson (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern12 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 ((ProbabilityTheory.poissonMeasure (⟨(1 : ℝ) / 2, by norm_num⟩ : ℝ≥0)).real
        {k})) := by
  simpa only [← patternDist_pattern21_eq_pattern12] using
    tendsto_patternDist_pattern21_poisson k

/-- For every fixed `k : ℕ`, the ratio
`patternDist pattern12 n k / patternDist pattern12 n (k + 1)` converges to `2 * (k + 1)` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern12_ratio (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern12 n k : ℝ) / (patternDist pattern12 n (k + 1) : ℝ))
      Filter.atTop (𝓝 (2 * ((k : ℝ) + 1))) := by
  simpa only [← patternDist_pattern21_eq_pattern12] using
    tendsto_patternDist_pattern21_ratio k

end Asymptotics

end Papers.arxiv_2404_18802
