module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16256.Defs

import PaperLib.Probability.Concentration.NormalApproximation
import PaperLib.Probability.GaussianTail.NormalComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2401_16256.LowerBound.LindebergError
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Almost-Sure Lower Bounds for Random Multiplicative Sums (`arXiv:2401.16256`)

This module completes the proof of the asymptotic almost-sure $\sqrt{\log N}$ lower bound for
the uniform maximum of normalized random trigonometric polynomials with Steinhaus or Rademacher
random multiplicative coefficients in Seth Hardy, *Bounds for exponential sums with random
multiplicative coefficients* (`arXiv:2401.16256`), proved under standard Lean axioms.

Conditioning on the small-prime realization $(f(q))_{q \le N^{6/7}}$ via product-measure
independence of small and large primes, the $N^{6/7}$-rough contribution over the filtered
rational frequency set $\tilde{\mathcal{A}} \subseteq \mathcal{A}$ becomes a real linear
combination of independent zero-mean prime variables $(f(p))_{N^{6/7} < p \le N}$. Identifying
its conditional covariance matrix and Lindeberg error sums, rescaling the approximating centered
multivariate Gaussian vector to unit diagonal variance via
`TauCeti.Probability.map_affine_multivariateGaussian`, and applying `normal_approximation_result`
and `normal_comparison_result` yields constants $4 / 29$ (Steinhaus) and $4 \sqrt{6} / (29 \pi)$
(Rademacher).

## Main declarations

- `Papers.arxiv_2401_16256.theorem_lower_bound_steinhaus`,
  `Papers.arxiv_2401_16256.theorem_lower_bound_rademacher`,
  `Papers.arxiv_2401_16256.theorem_lower_bound`: asymptotic probability-one lower bounds for
  Steinhaus, Rademacher, and combined random multiplicative functions.
- `Papers.arxiv_2401_16256.exists_steinhaus_lower_bound_witness`,
  `Papers.arxiv_2401_16256.exists_rademacher_lower_bound_witness`: intended-domain joint
  non-vacuity witnesses on `(Nat.Primes → ℂ)`.

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- `\label{T:lb}` (`main.tex:76-79`), Section 2.1 `\label{equ:2.2}` (`main.tex:185-205`), and
  Section 2.4 (`main.tex:263-274`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_16256

/-! ### 1. Deterministic rough-prime coefficients, conditional covariances, and Lindeberg sums -/

private noncomputable def innerSmoothSumLB (w : ℕ → ℂ) (N p : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (N / p), w k * CircleMethod.stdExp ((k : ℝ) * (p : ℝ) * θ)

private noncomputable def roughCoeffLB (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) {m : ℕ}
    (e : Fin m ≃ {p // p ∈ roughPrimesLB N}) (i : Fin m) (h : {θ : ℝ // θ ∈ S}) : ℂ :=
  ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * innerSmoothSumLB w N (e i).1 h.1

private lemma prime_of_mem_roughPrimesLB {N p : ℕ} (hp : p ∈ roughPrimesLB N) : p.Prime := by
  rw [roughPrimesLB_def] at hp; exact (Finset.mem_filter.mp hp).2.1

private lemma prime_of_mem_smallPrimesLB {N q : ℕ} (hq : q ∈ smallPrimesLB N) : q.Prime := by
  rw [smallPrimesLB_def] at hq; exact (Finset.mem_filter.mp hq).2.1

private lemma norm_roughCoeffLB (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) {m : ℕ}
    (e : Fin m ≃ {p // p ∈ roughPrimesLB N}) (i : Fin m) (h : {θ : ℝ // θ ∈ S}) :
    ‖roughCoeffLB w N S e i h‖ =
      (1 / Real.sqrt (N : ℝ)) * ‖innerSmoothSumLB w N (e i).1 h.1‖ := by
  dsimp [roughCoeffLB]; rw [norm_mul, Complex.norm_of_nonneg (by positivity)]

private lemma one_div_sqrt_mul_self (N : ℕ) :
    (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
  rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt (Nat.cast_nonneg N)]

private lemma reLinearCombCov_roughCoeffLB_steinhaus {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N : ℕ) (w : ℕ → ℂ) (S : Finset ℝ)
    {m : ℕ} (e : Fin m ≃ {p // p ∈ roughPrimesLB N}) (g h : {θ : ℝ // θ ∈ S}) :
    reLinearCombCov (roughCoeffLB w N S e) (fun i ω ↦ f (e i).1 ω) P g h =
      steinhausCondCov w N g.1 h.1 := by
  rw [reLinearCombCov_apply, steinhausCondCov_def]
  have hterm : ∀ i : Fin m, ∫ ω, (roughCoeffLB w N S e i g * f (e i).1 ω).re *
        (roughCoeffLB w N S e i h * f (e i).1 ω).re ∂P =
      (1 / (2 * (N : ℝ))) * (innerSmoothSumLB w N (e i).1 g.1 *
        starRingEnd ℂ (innerSmoothSumLB w N (e i).1 h.1)).re := fun i ↦ by
    rw [hf.integral_re_mul_re_prime (prime_of_mem_roughPrimesLB (e i).2)]; dsimp [roughCoeffLB]
    rw [show (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * innerSmoothSumLB w N (e i).1 g.1) *
        starRingEnd ℂ (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * innerSmoothSumLB w N (e i).1 h.1) =
      ((1 / (N : ℝ) : ℝ) : ℂ) * (innerSmoothSumLB w N (e i).1 g.1 *
        starRingEnd ℂ (innerSmoothSumLB w N (e i).1 h.1)) by
        rw [map_mul, Complex.conj_ofReal, ← one_div_sqrt_mul_self N]; push_cast; ring,
      Complex.re_ofReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  rw [Equiv.sum_comp e (fun p : {p // p ∈ roughPrimesLB N} ↦
    (innerSmoothSumLB w N p.1 g.1 * starRingEnd ℂ (innerSmoothSumLB w N p.1 h.1)).re)]
  exact Finset.sum_attach (roughPrimesLB N) fun p ↦
    (innerSmoothSumLB w N p g.1 * starRingEnd ℂ (innerSmoothSumLB w N p h.1)).re

private lemma reLinearCombCov_roughCoeffLB_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) (N : ℕ) (w : ℕ → ℂ) (S : Finset ℝ)
    {m : ℕ} (e : Fin m ≃ {p // p ∈ roughPrimesLB N}) (g h : {θ : ℝ // θ ∈ S}) :
    reLinearCombCov (roughCoeffLB w N S e) (fun i ω ↦ f (e i).1 ω) P g h =
      rademacherCondCov w N g.1 h.1 := by
  rw [reLinearCombCov_apply, rademacherCondCov_def]
  have hterm : ∀ i : Fin m, ∫ ω, (roughCoeffLB w N S e i g * f (e i).1 ω).re *
        (roughCoeffLB w N S e i h * f (e i).1 ω).re ∂P =
      (1 / (N : ℝ)) * ((innerSmoothSumLB w N (e i).1 g.1).re *
        (innerSmoothSumLB w N (e i).1 h.1).re) := fun i ↦ by
    rw [hf.integral_re_mul_re_prime (prime_of_mem_roughPrimesLB (e i).2)]; dsimp [roughCoeffLB]
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← one_div_sqrt_mul_self N]; ring
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  rw [Equiv.sum_comp e (fun p : {p // p ∈ roughPrimesLB N} ↦
    (innerSmoothSumLB w N p.1 g.1).re * (innerSmoothSumLB w N p.1 h.1).re)]
  exact Finset.sum_attach (roughPrimesLB N) fun p ↦
    (innerSmoothSumLB w N p g.1).re * (innerSmoothSumLB w N p h.1).re

private lemma lindebergErr1_roughCoeffLB_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) {m : ℕ} (e : Fin m ≃ {p // p ∈ roughPrimesLB N}) (η : ℝ) :
    30 * η⁻¹ ^ 3 * ∑ i : Fin m,
        (∫ ω, ‖f (e i).1 ω‖ ^ 3 ∂P) * (∑ h : {θ : ℝ // θ ∈ S}, ‖roughCoeffLB w N S e i h‖) ^ 3 =
      30 * lindebergErr1LB w N S η := by
  have hm3 : ∀ i : Fin m, ∫ ω, ‖f (e i).1 ω‖ ^ 3 ∂P = 1 := fun i ↦
    hf.elim (fun hr ↦ hr.integral_norm_pow_prime (prime_of_mem_roughPrimesLB (e i).2) 3)
      (fun hs ↦ hs.integral_norm_pow_prime (prime_of_mem_roughPrimesLB (e i).2) 3)
  have hsqrt3 : (Real.sqrt (N : ℝ)) ^ 3 = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ _) 3,
      ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
  have hinner : ∀ i : Fin m, ∑ h : {θ : ℝ // θ ∈ S}, ‖roughCoeffLB w N S e i h‖ =
      (1 / Real.sqrt (N : ℝ)) * ∑ θ ∈ S, ‖innerSmoothSumLB w N (e i).1 θ‖ := fun i ↦ by
    simp_rw [norm_roughCoeffLB, ← Finset.mul_sum]; congr 1
    exact Finset.sum_coe_sort S (fun θ ↦ ‖innerSmoothSumLB w N (e i).1 θ‖)
  simp_rw [hm3, one_mul, hinner, mul_pow, div_pow, one_pow, hsqrt3, ← Finset.mul_sum]
  rw [Equiv.sum_comp e (fun p : {p // p ∈ roughPrimesLB N} ↦
      (∑ θ ∈ S, ‖innerSmoothSumLB w N p.1 θ‖) ^ 3),
    Finset.sum_coe_sort (roughPrimesLB N) (fun p ↦ (∑ θ ∈ S, ‖innerSmoothSumLB w N p θ‖) ^ 3),
    lindebergErr1LB_def]; dsimp [innerSmoothSumLB]; ring

private lemma lindebergErr2_roughCoeffLB_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    (w : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) {m : ℕ} (e : Fin m ≃ {p // p ∈ roughPrimesLB N})
    (η : ℝ) :
    η⁻¹ ^ 2 * ∑ g : {θ : ℝ // θ ∈ S}, ∑ h : {θ : ℝ // θ ∈ S},
        Real.sqrt (∑ i : Fin m,
          ‖roughCoeffLB w N S e i g‖ ^ 2 * ‖roughCoeffLB w N S e i h‖ ^ 2 *
            ∫ ω, ‖f (e i).1 ω‖ ^ 4 ∂P) =
      lindebergErr2LB w N S η := by
  have hm4 : ∀ i : Fin m, ∫ ω, ‖f (e i).1 ω‖ ^ 4 ∂P = 1 := fun i ↦
    hf.elim (fun hr ↦ hr.integral_norm_pow_prime (prime_of_mem_roughPrimesLB (e i).2) 4)
      (fun hs ↦ hs.integral_norm_pow_prime (prime_of_mem_roughPrimesLB (e i).2) 4)
  have hsq : (1 / Real.sqrt (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hpair : ∀ g h : {θ : ℝ // θ ∈ S},
      Real.sqrt (∑ i : Fin m, ‖roughCoeffLB w N S e i g‖ ^ 2 *
          ‖roughCoeffLB w N S e i h‖ ^ 2 * ∫ ω, ‖f (e i).1 ω‖ ^ 4 ∂P) =
        (1 / (N : ℝ)) * Real.sqrt (∑ p ∈ roughPrimesLB N,
          ‖innerSmoothSumLB w N p g.1‖ ^ 2 * ‖innerSmoothSumLB w N p h.1‖ ^ 2) := fun g h ↦ by
    rw [show (∑ i : Fin m, ‖roughCoeffLB w N S e i g‖ ^ 2 *
        ‖roughCoeffLB w N S e i h‖ ^ 2 * ∫ ω, ‖f (e i).1 ω‖ ^ 4 ∂P) =
        (1 / (N : ℝ)) ^ 2 * ∑ p ∈ roughPrimesLB N,
          ‖innerSmoothSumLB w N p g.1‖ ^ 2 * ‖innerSmoothSumLB w N p h.1‖ ^ 2 by
      simp_rw [hm4, mul_one, norm_roughCoeffLB, mul_pow, hsq]
      rw [show (∑ i : Fin m, (1 / (N : ℝ) * ‖innerSmoothSumLB w N (e i).1 g.1‖ ^ 2) *
          (1 / (N : ℝ) * ‖innerSmoothSumLB w N (e i).1 h.1‖ ^ 2)) =
        (1 / (N : ℝ)) ^ 2 * ∑ i : Fin m,
          ‖innerSmoothSumLB w N (e i).1 g.1‖ ^ 2 * ‖innerSmoothSumLB w N (e i).1 h.1‖ ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      congr 1
      rw [Equiv.sum_comp e (fun p : {p // p ∈ roughPrimesLB N} ↦
        ‖innerSmoothSumLB w N p.1 g.1‖ ^ 2 * ‖innerSmoothSumLB w N p.1 h.1‖ ^ 2)]
      exact Finset.sum_attach (roughPrimesLB N) fun p ↦
        ‖innerSmoothSumLB w N p g.1‖ ^ 2 * ‖innerSmoothSumLB w N p h.1‖ ^ 2,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simp_rw [hpair, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort S (fun θ₁ ↦ ∑ h : {θ : ℝ // θ ∈ S}, Real.sqrt (∑ p ∈ roughPrimesLB N,
      ‖innerSmoothSumLB w N p θ₁‖ ^ 2 * ‖innerSmoothSumLB w N p h.1‖ ^ 2)),
    show (∑ θ₁ ∈ S, ∑ h : {θ : ℝ // θ ∈ S}, Real.sqrt (∑ p ∈ roughPrimesLB N,
        ‖innerSmoothSumLB w N p θ₁‖ ^ 2 * ‖innerSmoothSumLB w N p h.1‖ ^ 2)) =
      ∑ θ₁ ∈ S, ∑ θ₂ ∈ S, Real.sqrt (∑ p ∈ roughPrimesLB N,
        ‖innerSmoothSumLB w N p θ₁‖ ^ 2 * ‖innerSmoothSumLB w N p θ₂‖ ^ 2) from
      Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_coe_sort S fun θ₂ ↦
        Real.sqrt (∑ p ∈ roughPrimesLB N,
          ‖innerSmoothSumLB w N p θ₁‖ ^ 2 * ‖innerSmoothSumLB w N p θ₂‖ ^ 2),
    lindebergErr2LB_def]
  dsimp [innerSmoothSumLB]; ring

/-! ### 2. Gaussian variance normalization and deterministic slice comparison -/

private noncomputable def gaussTailBound (N : ℕ) : ℝ :=
  Real.exp (-(1 / 12 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) /
      Real.sqrt (Real.log (N : ℝ))) +
    ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (-(1 / 50 : ℝ))

private lemma tendsto_gaussTailBound_zero : Tendsto gaussTailBound atTop (nhds 0) := by
  have ht_rpow : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  have hterm2 : Tendsto
      (fun N : ℕ ↦ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (-(1 / 50 : ℝ))) atTop (nhds 0) := by
    have hpos : Tendsto (fun y : ℝ ↦ (y ^ (1 / 50 : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num))
    exact (hpos.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      exact (Real.rpow_neg hy (1 / 50 : ℝ)).symm)).comp ht_rpow
  have hterm1 : Tendsto (fun N : ℕ ↦ Real.exp
      (-(1 / 12 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) /
        Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) := by
    let c : ℝ := 12 / (1 / 2 : ℝ) ^ (1 / 2000 : ℝ)
    have hub : Tendsto (fun N : ℕ ↦ c * (Real.log (N : ℝ) / (N : ℝ) ^ (1 / 16000 : ℝ)))
        atTop (nhds 0) := by
      simpa using (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16000))
        |>.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop).const_mul c
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hub
    have ht_log : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0, ht_log.eventually_ge_atTop 1] with N hN0 hlog1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
    have hsq_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    set y : ℝ := (1 / 12 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) /
      Real.sqrt (Real.log (N : ℝ))
    have hexp_le : Real.exp (-y) ≤ 1 / y := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by dsimp [y]; positivity) (by linarith [Real.add_one_le_exp y])
    rw [show Real.exp (-(1 / 12 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) /
        Real.sqrt (Real.log (N : ℝ))) = Real.exp (-y) by dsimp [y]; ring_nf]
    refine hexp_le.trans ?_
    have hrpow : ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) =
        (1 / 2 : ℝ) ^ (1 / 2000 : ℝ) * (N : ℝ) ^ (1 / 16000 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN_pos.le]; norm_num
    have hsq_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log (N : ℝ)),
        Real.sqrt_nonneg (Real.log (N : ℝ))]
    rw [show 1 / y = c * (Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) ^ (1 / 16000 : ℝ)) by
      dsimp [y, c]; rw [hrpow]
      field_simp [(by positivity : (1 / 2 : ℝ) ^ (1 / 2000 : ℝ) ≠ 0),
        (by positivity : (N : ℝ) ^ (1 / 16000 : ℝ) ≠ 0), hsq_pos.ne']]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsq_le (by positivity)) (by dsimp [c]; positivity)
  have h0 := hterm1.add hterm2; rw [add_zero] at h0; exact h0

private lemma probReal_multivariateGaussian_le_of_cov_bounds {H : Type*} [Fintype H]
    [DecidableEq H] (hn : 2 ≤ Fintype.card H) {S_cov : Matrix H H ℝ} (hScov : S_cov.PosSemidef)
    {σ₀sq : ℝ} (hσ₀ : 0 < σ₀sq) (hdiag_lo : ∀ h : H, σ₀sq ≤ S_cov h h)
    (hoff_hi : ∀ g h : H, g ≠ h → |S_cov g h| ≤ σ₀sq * (1 / 10000 : ℝ))
    {t : ℝ} (ht_nn : 0 ≤ t) (ht_le : t / Real.sqrt σ₀sq ≤
      Real.sqrt ((2 - (1 / 100 : ℝ)) * Real.log (Fintype.card H : ℝ))) :
    (multivariateGaussian 0 S_cov).real {z | ∀ h : H, z h ≤ t} ≤
      Real.exp (-(1 / 12 : ℝ) * (Fintype.card H : ℝ) ^ ((1 / 100 : ℝ) / 20) /
          Real.sqrt (Real.log (Fintype.card H : ℝ))) +
        (Fintype.card H : ℝ) ^ (-((1 / 100 : ℝ) ^ 2 / (50 * (1 / 10000 : ℝ)))) := by
  let L : Matrix H H ℝ := Matrix.diagonal (fun h : H ↦ 1 / Real.sqrt (S_cov h h))
  let S_norm : Matrix H H ℝ := L * S_cov * L.transpose
  have hScov_pos : ∀ h : H, 0 < S_cov h h := fun h ↦ hσ₀.trans_le (hdiag_lo h)
  have hS_psd : S_norm.PosSemidef := by
    simpa only [S_norm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hScov.mul_mul_conjTranspose_same L
  have hS_entry : ∀ g h : H,
      S_norm g h = (1 / Real.sqrt (S_cov g g)) * S_cov g h * (1 / Real.sqrt (S_cov h h)) :=
    fun g h ↦ by
      simp [S_norm, L, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hS_diag : ∀ h : H, S_norm h h = 1 := fun h ↦ by
    rw [hS_entry, show (1 / Real.sqrt (S_cov h h)) * S_cov h h * (1 / Real.sqrt (S_cov h h)) =
      S_cov h h / (Real.sqrt (S_cov h h)) ^ 2 by ring,
      Real.sq_sqrt (hScov_pos h).le, div_self (hScov_pos h).ne']
  have hS_off : ∀ g h : H, g ≠ h → S_norm g h ≤ (1 / 10000 : ℝ) := fun g h hne ↦ by
    rw [hS_entry]
    have hprod_ge : σ₀sq ≤ Real.sqrt (S_cov g g) * Real.sqrt (S_cov h h) :=
      (Real.mul_self_sqrt hσ₀.le).symm.trans_le
        (mul_le_mul (Real.sqrt_le_sqrt (hdiag_lo g)) (Real.sqrt_le_sqrt (hdiag_lo h))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hcov_le : S_cov g h ≤
        (Real.sqrt (S_cov g g) * Real.sqrt (S_cov h h)) * (1 / 10000 : ℝ) :=
      (le_abs_self _).trans ((hoff_hi g h hne).trans
        (mul_le_mul_of_nonneg_right hprod_ge (by norm_num)))
    have hg_ne : Real.sqrt (S_cov g g) ≠ 0 := (Real.sqrt_pos.mpr (hScov_pos g)).ne'
    have hh_ne : Real.sqrt (S_cov h h) ≠ 0 := (Real.sqrt_pos.mpr (hScov_pos h)).ne'
    calc (1 / Real.sqrt (S_cov g g)) * S_cov g h * (1 / Real.sqrt (S_cov h h))
        = ((1 / Real.sqrt (S_cov g g)) * (1 / Real.sqrt (S_cov h h))) * S_cov g h := by ring
      _ ≤ ((1 / Real.sqrt (S_cov g g)) * (1 / Real.sqrt (S_cov h h))) *
            ((Real.sqrt (S_cov g g) * Real.sqrt (S_cov h h)) * (1 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcov_le (by positivity)
      _ = 1 / 10000 := by field_simp [hg_ne, hh_ne]
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ H) S_cov
  let X : EuclideanSpace ℝ H → EuclideanSpace ℝ H := fun z ↦ L.toEuclideanLin z
  have hX_meas : Measurable X := L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hX_law : HasLaw X (multivariateGaussian 0 S_norm) μ :=
    ⟨hX_meas.aemeasurable, by
      simpa [μ, X, S_norm] using
        TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ H) hScov L 0⟩
  have hX_apply : ∀ (z : EuclideanSpace ℝ H) (h : H),
      X z h = (1 / Real.sqrt (S_cov h h)) * z h := fun z h ↦ by
    simp [X, L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hsub : {z : EuclideanSpace ℝ H | ∀ h : H, z h ≤ t} ⊆
      {z : EuclideanSpace ℝ H | ∀ h : H,
        X z h ≤ Real.sqrt ((2 - (1 / 100 : ℝ)) * Real.log (Fintype.card H : ℝ))} :=
    fun z hz h ↦ by
      rw [hX_apply, one_div_mul_eq_div]
      exact ((div_le_div_of_nonneg_right (hz h) (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left ht_nn (Real.sqrt_pos.mpr hσ₀)
          (Real.sqrt_le_sqrt (hdiag_lo h)))).trans ht_le
  exact (measureReal_mono hsub).trans (normal_comparison_result hn
    (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num) (by norm_num) hS_psd hS_diag hS_off hX_law)

private lemma eventually_scale_and_threshold_bounds {σ₀sq c₀ : ℝ} (hσ₀ : 0 < σ₀sq)
    (hratio : c₀ / Real.sqrt σ₀sq = 4 * Real.sqrt 13 / 29) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ (0 : ℝ) < Real.log (N : ℝ) ∧
      ∀ S : Finset ℝ, S ⊆ freqSetA N →
        (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ (S.card : ℝ) →
          2 ≤ S.card ∧
            ((c₀ * Real.sqrt (Real.log (N : ℝ)) +
                (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) + 1) / Real.sqrt σ₀sq ≤
              Real.sqrt ((2 - (1 / 100 : ℝ)) * Real.log (S.card : ℝ))) ∧
            Real.exp (-(1 / 12 : ℝ) * (S.card : ℝ) ^ ((1 / 100 : ℝ) / 20) /
                Real.sqrt (Real.log (S.card : ℝ))) +
              (S.card : ℝ) ^ (-((1 / 100 : ℝ) ^ 2 / (50 * (1 / 10000 : ℝ)))) ≤
              gaussTailBound N := by
  have hgap : 4 * Real.sqrt 13 / 29 < (249 / 500 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set γ : ℝ := (249 / 500 : ℝ) - 4 * Real.sqrt 13 / 29
  have hγ_pos : 0 < γ := sub_pos.mpr hgap
  have ht_N18 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht_log : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_rem : Tendsto
      (fun N : ℕ ↦ ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ) + 1) /
        (Real.sqrt σ₀sq * Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ 1 / y ^ (2 / 5 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have h2 : Tendsto (fun y : ℝ ↦ 1 / Real.sqrt y) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h12 : Tendsto
        (fun y : ℝ ↦ (1 / Real.sqrt σ₀sq) * (1 / y ^ (2 / 5 : ℝ) + 1 / Real.sqrt y))
        atTop (nhds 0) := by simpa using (h1.add h2).const_mul (1 / Real.sqrt σ₀sq)
    have hev : (fun y : ℝ ↦ (1 / Real.sqrt σ₀sq) * (1 / y ^ (2 / 5 : ℝ) + 1 / Real.sqrt y))
        =ᶠ[atTop] fun y : ℝ ↦ (y ^ (1 / 10 : ℝ) + 1) / (Real.sqrt σ₀sq * Real.sqrt y) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [show Real.sqrt y = y ^ (1 / 10 : ℝ) * y ^ (2 / 5 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy]; norm_num]
      field_simp [(Real.rpow_pos_of_pos hy (1 / 10 : ℝ)).ne',
        (Real.rpow_pos_of_pos hy (2 / 5 : ℝ)).ne', (Real.sqrt_pos.mpr hσ₀).ne']
    exact (h12.congr' hev).comp ht_log
  filter_upwards [eventually_ge_atTop 4, ht_N18.eventually_ge_atTop 100,
    ht_log.eventually_ge_atTop (3000 * Real.log 2),
    ht_rem.eventually (gt_mem_nhds hγ_pos)] with N hN4 hN18 hlog_big hrem
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine ⟨hN4, hlog_pos, fun S hS_sub hS_card ↦ ?_⟩
  have hA_lo : (N : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ ((freqSetA N).card : ℝ) := by
    rw [card_freqSetA]; linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 8 : ℝ))]
  have hS_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) := by linarith
  have hS_ge2 : 2 ≤ S.card := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (S.card : ℝ))
  have hS_hi : (S.card : ℝ) ≤ (N : ℝ) := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hS_sub)).trans ?_
    rw [card_freqSetA]
    exact (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (by norm_num)).trans_eq (Real.rpow_one _))
  refine ⟨hS_ge2, ?_, ?_⟩
  · have hlhs : (c₀ * Real.sqrt (Real.log (N : ℝ)) +
        (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) + 1) / Real.sqrt σ₀sq ≤
        (249 / 500 : ℝ) * Real.sqrt (Real.log (N : ℝ)) := by
      have hrem_mul : ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ) + 1) / Real.sqrt σ₀sq ≤
          γ * Real.sqrt (Real.log (N : ℝ)) :=
        ((div_lt_iff₀ (Real.sqrt_pos.mpr hlog_pos)).mp (by simpa [div_div] using hrem)).le
      rw [show (c₀ * Real.sqrt (Real.log (N : ℝ)) +
          (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) + 1) / Real.sqrt σ₀sq =
        (c₀ / Real.sqrt σ₀sq) * Real.sqrt (Real.log (N : ℝ)) +
          ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ) + 1) / Real.sqrt σ₀sq by ring, hratio]
      dsimp [γ] at hrem_mul; linarith
    have hrhs : (249 / 500 : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤
        Real.sqrt ((2 - (1 / 100 : ℝ)) * Real.log (S.card : ℝ)) := by
      have hlog_lo : (1 / 8 : ℝ) * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (S.card : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hS_lo
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
          show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at h1
        linarith
      rw [Real.le_sqrt (by positivity) (by linarith [Real.log_pos one_lt_two]),
        mul_pow, Real.sq_sqrt hlog_pos.le]
      linarith [Real.log_pos one_lt_two]
    exact hlhs.trans hrhs
  · have hlogS_pos : 0 < Real.log (S.card : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < S.card))
    have hrpow_lo : ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) ≤
        (S.card : ℝ) ^ ((1 / 100 : ℝ) / 20) := by
      rw [show (1 / 100 : ℝ) / 20 = 1 / 2000 by norm_num]
      exact Real.rpow_le_rpow (by positivity) hS_lo (by norm_num)
    have hquot_ge : ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) /
        Real.sqrt (Real.log (N : ℝ)) ≤
        (S.card : ℝ) ^ ((1 / 100 : ℝ) / 20) / Real.sqrt (Real.log (S.card : ℝ)) :=
      (div_le_div_of_nonneg_right hrpow_lo (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hlogS_pos)
          (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) hS_hi)))
    have hexp_le : Real.exp (-(1 / 12 : ℝ) * (S.card : ℝ) ^ ((1 / 100 : ℝ) / 20) /
          Real.sqrt (Real.log (S.card : ℝ))) ≤
        Real.exp (-(1 / 12 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2000 : ℝ) /
          Real.sqrt (Real.log (N : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_; rw [mul_div_assoc, mul_div_assoc]; linarith
    have hpow_le : (S.card : ℝ) ^ (-((1 / 100 : ℝ) ^ 2 / (50 * (1 / 10000 : ℝ)))) ≤
        ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (-(1 / 50 : ℝ)) := by
      rw [show -((1 / 100 : ℝ) ^ 2 / (50 * (1 / 10000 : ℝ))) = -(1 / 50 : ℝ) by norm_num,
        Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hS_lo (by norm_num))
    dsimp [gaussTailBound]; exact add_le_add hexp_le hpow_le

/-! ### 3. Product-measure conditioning on small and rough primes -/

private noncomputable def roughReSumLB (w : ℕ → ℂ) (N : ℕ)
    (v : roughPrimesLB N → ℂ) (θ : ℝ) : ℝ :=
  (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    ∑ p ∈ (roughPrimesLB N).attach, v p * innerSmoothSumLB w N p.1 θ).re

private lemma continuous_innerSmoothSumLB_comp {N : ℕ} {wOf : (smallPrimesLB N → ℂ) → ℕ → ℂ}
    (hwOf_cont : ∀ n, Continuous (fun u ↦ wOf u n)) (p : ℕ) (θ : ℝ) :
    Continuous (fun u : smallPrimesLB N → ℂ ↦ innerSmoothSumLB (wOf u) N p θ) := by
  dsimp [innerSmoothSumLB]
  exact continuous_finsetSum _ fun k _ ↦ (hwOf_cont k).mul continuous_const

private lemma continuous_smoothTrigPolyLBOf_comp {N : ℕ} {wOf : (smallPrimesLB N → ℂ) → ℕ → ℂ}
    (hwOf_cont : ∀ n, Continuous (fun u ↦ wOf u n)) (θ : ℝ) :
    Continuous (fun u : smallPrimesLB N → ℂ ↦ smoothTrigPolyLBOf (wOf u) N θ) := by
  rw [show (fun u : smallPrimesLB N → ℂ ↦ smoothTrigPolyLBOf (wOf u) N θ) = fun u ↦
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)),
          wOf u n * CircleMethod.stdExp ((n : ℝ) * θ) from
    funext fun u ↦ smoothTrigPolyLBOf_def (wOf u) N θ]
  exact continuous_const.mul (continuous_finsetSum _ fun n _ ↦ (hwOf_cont n).mul continuous_const)

private lemma measurableSet_smooth_lt {N : ℕ} {wOf : (smallPrimesLB N → ℂ) → ℕ → ℂ}
    (hwOf_cont : ∀ n, Continuous (fun u ↦ wOf u n)) (θ : ℝ) :
    MeasurableSet {u : smallPrimesLB N → ℂ |
      ‖smoothTrigPolyLBOf (wOf u) N θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)} :=
  ((continuous_smoothTrigPolyLBOf_comp hwOf_cont θ).norm.measurable) measurableSet_Iio

private lemma continuous_roughReSumLB_prod {N : ℕ} {wOf : (smallPrimesLB N → ℂ) → ℕ → ℂ}
    (hwOf_cont : ∀ n, Continuous (fun u ↦ wOf u n)) (θ : ℝ) :
    Continuous (fun uv : (smallPrimesLB N → ℂ) × (roughPrimesLB N → ℂ) ↦
      roughReSumLB (wOf uv.1) N uv.2 θ) := by
  dsimp [roughReSumLB]
  refine Complex.continuous_re.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_))
  exact ((continuous_apply p).comp continuous_snd).mul
    ((continuous_innerSmoothSumLB_comp hwOf_cont p.1 θ).comp continuous_fst)

private lemma measurable_card_tildeFreqSetAOf {N : ℕ} {wOf : (smallPrimesLB N → ℂ) → ℕ → ℂ}
    (hwOf_cont : ∀ n, Continuous (fun u ↦ wOf u n)) :
    Measurable (fun u : smallPrimesLB N → ℂ ↦ ((tildeFreqSetAOf (wOf u) N).card : ℝ)) := by
  rw [show (fun u : smallPrimesLB N → ℂ ↦ ((tildeFreqSetAOf (wOf u) N).card : ℝ)) = fun u ↦
      ∑ θ ∈ freqSetA N, if ‖smoothTrigPolyLBOf (wOf u) N θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)
        then (1 : ℝ) else 0 from funext fun u ↦ by
    rw [tildeFreqSetAOf_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun θ _ ↦ by split_ifs <;> simp]
  exact Finset.measurable_sum _ fun θ _ ↦
    Measurable.ite (measurableSet_smooth_lt hwOf_cont θ) measurable_const measurable_const

private lemma measurable_lindebergErr1LB_tilde {N : ℕ} {wOf : (smallPrimesLB N → ℂ) → ℕ → ℂ}
    (hwOf_cont : ∀ n, Continuous (fun u ↦ wOf u n)) (η : ℝ) :
    Measurable (fun u : smallPrimesLB N → ℂ ↦
      lindebergErr1LB (wOf u) N (tildeFreqSetAOf (wOf u) N) η) := by
  rw [show (fun u : smallPrimesLB N → ℂ ↦
      lindebergErr1LB (wOf u) N (tildeFreqSetAOf (wOf u) N) η) = fun u ↦
      (1 / ((N : ℝ) ^ (3 / 2 : ℝ) * η ^ 3)) * ∑ p ∈ roughPrimesLB N, (∑ θ ∈ freqSetA N,
        if ‖smoothTrigPolyLBOf (wOf u) N θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) then
          ‖innerSmoothSumLB (wOf u) N p θ‖ else 0) ^ 3 from funext fun u ↦ by
    rw [lindebergErr1LB_def, tildeFreqSetAOf_def]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by congr 1; rw [Finset.sum_filter]; rfl]
  exact measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
    (continuous_pow 3).measurable.comp (Finset.measurable_sum _ fun θ _ ↦
      Measurable.ite (measurableSet_smooth_lt hwOf_cont θ)
        (continuous_innerSmoothSumLB_comp hwOf_cont p θ).norm.measurable measurable_const))

private lemma measurable_lindebergErr2LB_tilde {N : ℕ} {wOf : (smallPrimesLB N → ℂ) → ℕ → ℂ}
    (hwOf_cont : ∀ n, Continuous (fun u ↦ wOf u n)) (η : ℝ) :
    Measurable (fun u : smallPrimesLB N → ℂ ↦
      lindebergErr2LB (wOf u) N (tildeFreqSetAOf (wOf u) N) η) := by
  rw [show (fun u : smallPrimesLB N → ℂ ↦
      lindebergErr2LB (wOf u) N (tildeFreqSetAOf (wOf u) N) η) = fun u ↦
      (1 / ((N : ℝ) * η ^ 2)) * ∑ θ₁ ∈ freqSetA N,
        if ‖smoothTrigPolyLBOf (wOf u) N θ₁‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) then
          ∑ θ₂ ∈ freqSetA N,
            if ‖smoothTrigPolyLBOf (wOf u) N θ₂‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) then
              Real.sqrt (∑ p ∈ roughPrimesLB N,
                ‖innerSmoothSumLB (wOf u) N p θ₁‖ ^ 2 * ‖innerSmoothSumLB (wOf u) N p θ₂‖ ^ 2)
            else 0 else 0 from funext fun u ↦ by
    rw [lindebergErr2LB_def, tildeFreqSetAOf_def]; congr 1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
    split_ifs; · rw [Finset.sum_filter]; rfl
    · rfl]
  refine measurable_const.mul (Finset.measurable_sum _ fun θ₁ _ ↦
    Measurable.ite (measurableSet_smooth_lt hwOf_cont θ₁)
      (Finset.measurable_sum _ fun θ₂ _ ↦ Measurable.ite (measurableSet_smooth_lt hwOf_cont θ₂)
        (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun p _ ↦ ?_))
        measurable_const) measurable_const)
  exact (((continuous_pow 2).comp
    (continuous_innerSmoothSumLB_comp hwOf_cont p θ₁).norm).measurable).mul
    (((continuous_pow 2).comp (continuous_innerSmoothSumLB_comp hwOf_cont p θ₂).norm).measurable)

private theorem tendsto_probReal_maxRandomTrigPoly_ge_one_of_model {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ}
    (hf_or : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    (wOf : ∀ {N : ℕ}, (smallPrimesLB N → ℂ) → ℕ → ℂ) (ValidU : ∀ N : ℕ, Set (smallPrimesLB N → ℂ))
    (condCov : (ℕ → ℂ) → ℕ → ℝ → ℝ → ℝ) {σ₀sq c₀ : ℝ} (hσ₀ : 0 < σ₀sq) (hc₀ : 0 < c₀)
    (hratio : c₀ / Real.sqrt σ₀sq = 4 * Real.sqrt 13 / 29)
    (hwOf_cont : ∀ (N n : ℕ), Continuous (fun u : smallPrimesLB N → ℂ ↦ wOf u n))
    (hValid_meas : ∀ N, MeasurableSet (ValidU N))
    (hValid_ae : ∀ N, ∀ᵐ ω ∂P, (fun q : smallPrimesLB N ↦ f q.1 ω) ∈ ValidU N)
    (hwOf_rough : ∀ {N p m : ℕ}, p ∈ roughPrimesLB N → m ∈ Finset.Icc 1 (N / p) →
      ∀ ω : Ω, wOf (fun q : smallPrimesLB N ↦ f q.1 ω) m = f m ω)
    (htilde_eq : ∀ (N : ℕ) (ω : Ω),
      tildeFreqSetA f N ω = tildeFreqSetAOf (wOf (fun q : smallPrimesLB N ↦ f q.1 ω)) N)
    (herr1_eq : ∀ (N : ℕ) (S : Finset ℝ) (η : ℝ) (ω : Ω),
      lindebergErr1LB (fun m ↦ f m ω) N S η =
        lindebergErr1LB (wOf (fun q : smallPrimesLB N ↦ f q.1 ω)) N S η)
    (herr2_eq : ∀ (N : ℕ) (S : Finset ℝ) (η : ℝ) (ω : Ω),
      lindebergErr2LB (fun m ↦ f m ω) N S η =
        lindebergErr2LB (wOf (fun q : smallPrimesLB N ↦ f q.1 ω)) N S η)
    (hcov_id : ∀ (N : ℕ) (w : ℕ → ℂ) (S : Finset ℝ) {m : ℕ}
      (e : Fin m ≃ {p // p ∈ roughPrimesLB N}) (g h : {θ : ℝ // θ ∈ S}),
      reLinearCombCov (roughCoeffLB w N S e) (fun i ω ↦ f (e i).1 ω) P g h = condCov w N g.1 h.1)
    (hcov_diag : ∀ᶠ N : ℕ in atTop, ∀ u ∈ ValidU N, ∀ θ ∈ freqSetA N,
      σ₀sq ≤ condCov (wOf u) N θ θ)
    (hcov_off : ∀ᶠ N : ℕ in atTop, ∀ u ∈ ValidU N,
      ∀ θ₁ ∈ freqSetA N, ∀ θ₂ ∈ freqSetA N, θ₁ ≠ θ₂ →
        |condCov (wOf u) N θ₁ θ₂| ≤ σ₀sq * (1 / 10000 : ℝ)) :
    Tendsto
      (fun N : ℕ ↦ P.real {ω | c₀ * Real.sqrt (Real.log (N : ℝ)) ≤ maxRandomTrigPoly f N ω})
      atTop (nhds 1) := by
  classical
  have hf_meas : ∀ n, AEMeasurable (f n) P :=
    hf_or.elim (fun hr ↦ hr.aemeasurable) (fun hs ↦ hs.aemeasurable)
  have hf_memLp : ∀ n (q : ℝ≥0∞), MemLp (f n) q P :=
    hf_or.elim (fun hr ↦ hr.memLp) (fun hs ↦ hs.memLp)
  have hf_mean : ∀ {p : ℕ}, p.Prime → ∫ ω, f p ω ∂P = 0 := fun hp ↦
    hf_or.elim (fun hr ↦ hr.integral_prime hp) (fun hs ↦ hs.integral_prime hp)
  have htail_zero : Tendsto
      (fun N : ℕ ↦ P.real {ω | maxRandomTrigPoly f N ω < c₀ * Real.sqrt (Real.log (N : ℝ))})
      atTop (nhds 0) := by
    let B (N : ℕ) : ℝ := (gaussTailBound N + 31 / Real.log (N : ℝ)) +
      (1 - P.real {ω | (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ ((tildeFreqSetA f N ω).card : ℝ)}) +
      P.real {ω | 1 / Real.log (N : ℝ) <
        lindebergErr1LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) 1} +
      P.real {ω | 1 / Real.log (N : ℝ) <
        lindebergErr2LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) 1}
    have hB_tendsto : Tendsto B atTop (nhds 0) := by
      have hlog_inv : Tendsto (fun N : ℕ ↦ 31 / Real.log (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [B] using (((tendsto_gaussTailBound_zero.add hlog_inv).add
        (tendsto_probReal_card_tildeFreqSetA_lt_zero hf_or)).add
        (tendsto_probReal_lindebergErr1LB_gt_zero hf_or zero_lt_one)).add
        (tendsto_probReal_lindebergErr2LB_gt_zero hf_or zero_lt_one)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hB_tendsto
    filter_upwards [eventually_scale_and_threshold_bounds hσ₀ hratio,
      eventually_freqSetA_subset_Icc, hcov_diag, hcov_off] with N
      ⟨hN4, hlog_pos, hscale⟩ hA_Icc hdiagN hoffN
    let X_small : Ω → (smallPrimesLB N → ℂ) := fun ω q ↦ f q.1 ω
    let X_large : Ω → (roughPrimesLB N → ℂ) := fun ω p ↦ f p.1 ω
    have hXs_meas : AEMeasurable X_small P := AEMeasurable.of_eval fun q ↦ hf_meas q.1
    have hXl_meas : AEMeasurable X_large P := AEMeasurable.of_eval fun p ↦ hf_meas p.1
    have hindep_sl : IndepFun X_small X_large P := hf_or.elim
      (fun hr ↦ hr.indepFun_finset_primes (fun _ hq ↦ prime_of_mem_smallPrimesLB hq)
        (fun _ hp ↦ prime_of_mem_roughPrimesLB hp) (disjoint_smallPrimesLB_roughPrimesLB N))
      (fun hs ↦ hs.indepFun_finset_primes (fun _ hq ↦ prime_of_mem_smallPrimesLB hq)
        (fun _ hp ↦ prime_of_mem_roughPrimesLB hp) (disjoint_smallPrimesLB_roughPrimesLB N))
    have hmap_prod :
        P.map (fun ω ↦ (X_small ω, X_large ω)) = (P.map X_small).prod (P.map X_large) :=
      (indepFun_iff_map_prod_eq_prod_map_map hXs_meas hXl_meas).mp hindep_sl
    have _hprob_s : IsProbabilityMeasure (P.map X_small) :=
      (Measure.isProbabilityMeasure_map_iff hXs_meas).mpr inferInstance
    have _hprob_l : IsProbabilityMeasure (P.map X_large) :=
      (Measure.isProbabilityMeasure_map_iff hXl_meas).mpr inferInstance
    set u_th : ℝ := c₀ * Real.sqrt (Real.log (N : ℝ)) + (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)
    let GoodU : Set (smallPrimesLB N → ℂ) := ValidU N ∩
      {u | (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ ((tildeFreqSetAOf (wOf u) N).card : ℝ)} ∩
      {u | lindebergErr1LB (wOf u) N (tildeFreqSetAOf (wOf u) N) 1 ≤ 1 / Real.log (N : ℝ)} ∩
      {u | lindebergErr2LB (wOf u) N (tildeFreqSetAOf (wOf u) N) 1 ≤ 1 / Real.log (N : ℝ)}
    have hGoodU_meas : MeasurableSet GoodU :=
      (((hValid_meas N).inter
        ((measurable_card_tildeFreqSetAOf (hwOf_cont N)) measurableSet_Ici)).inter
        ((measurable_lindebergErr1LB_tilde (hwOf_cont N) 1) measurableSet_Iic)).inter
        ((measurable_lindebergErr2LB_tilde (hwOf_cont N) 1) measurableSet_Iic)
    let BadPair : Set ((smallPrimesLB N → ℂ) × (roughPrimesLB N → ℂ)) :=
      {uv | uv.1 ∈ GoodU ∧
        ∀ θ ∈ tildeFreqSetAOf (wOf uv.1) N, roughReSumLB (wOf uv.1) N uv.2 θ ≤ u_th}
    have hBadPair_eq : BadPair = (Prod.fst ⁻¹' GoodU) ∩ ⋂ θ ∈ freqSetA N,
        ({uv : (smallPrimesLB N → ℂ) × (roughPrimesLB N → ℂ) |
            ¬ ‖smoothTrigPolyLBOf (wOf uv.1) N θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)} ∪
          {uv | roughReSumLB (wOf uv.1) N uv.2 θ ≤ u_th}) := by
      ext uv
      simp only [BadPair, tildeFreqSetAOf_def, Finset.mem_filter, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hg, hall⟩ ↦ ⟨hg, fun θ hθ ↦ by
          by_cases hsm : ‖smoothTrigPolyLBOf (wOf uv.1) N θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)
          · exact Or.inr (hall θ ⟨hθ, hsm⟩)
          · exact Or.inl hsm⟩,
        fun ⟨hg, hall⟩ ↦ ⟨hg, fun θ ⟨hθ, hsm⟩ ↦ (hall θ hθ).resolve_left (not_not.mpr hsm)⟩⟩
    have hBadPair_meas : MeasurableSet BadPair := by
      rw [hBadPair_eq]
      refine (measurable_fst hGoodU_meas).inter (Finset.measurableSet_biInter _ fun θ _ ↦ ?_)
      exact (measurable_fst (measurableSet_smooth_lt (hwOf_cont N) θ)).compl.union
        (((continuous_roughReSumLB_prod (hwOf_cont N) θ).measurable) measurableSet_Iic)
    set B_slice : ℝ := gaussTailBound N + 31 / Real.log (N : ℝ)
    have hB_slice_nn : 0 ≤ B_slice := by dsimp [B_slice, gaussTailBound]; positivity
    have hslice_le : ∀ u : smallPrimesLB N → ℂ,
        (P.map X_large) (Prod.mk u ⁻¹' BadPair) ≤ ENNReal.ofReal B_slice := fun u ↦ by
      by_cases hu : u ∈ GoodU
      · rcases hu with ⟨⟨⟨hu_val, hu_card⟩, hu_e1⟩, hu_e2⟩
        have hu_mem : u ∈ GoodU := ⟨⟨⟨hu_val, hu_card⟩, hu_e1⟩, hu_e2⟩
        let S : Finset ℝ := tildeFreqSetAOf (wOf u) N
        have hS_sub : S ⊆ freqSetA N := tildeFreqSetAOf_subset (wOf u) N
        obtain ⟨hS_ge2, hth_le, hgt_le⟩ := hscale S hS_sub hu_card
        rw [Measure.map_apply_of_aemeasurable hXl_meas (measurable_prodMk_left hBadPair_meas),
          show X_large ⁻¹' (Prod.mk u ⁻¹' BadPair) =
            {ω : Ω | ∀ θ ∈ S, roughReSumLB (wOf u) N (X_large ω) θ ≤ u_th} by
              ext ω; simp [BadPair, hu_mem, S],
          ← ENNReal.ofReal_toReal (measure_ne_top P _)]
        refine ENNReal.ofReal_le_ofReal ?_
        change P.real {ω : Ω | ∀ θ ∈ S, roughReSumLB (wOf u) N (X_large ω) θ ≤ u_th} ≤ B_slice
        let m := Fintype.card {p // p ∈ roughPrimesLB N}
        let e : Fin m ≃ {p // p ∈ roughPrimesLB N} := (Fintype.equivFin _).symm
        let H := {θ : ℝ // θ ∈ S}
        have hH_card : Fintype.card H = S.card := Fintype.card_coe S
        let c := roughCoeffLB (wOf u) N S e
        let V : Fin m → Ω → ℂ := fun i ω ↦ f (e i).1 ω
        have hre_eq : ∀ (ω : Ω) (h : H),
            (∑ i : Fin m, c i h * V i ω).re = roughReSumLB (wOf u) N (X_large ω) h.1 :=
          fun ω h ↦ by
            dsimp [c, V, roughCoeffLB, roughReSumLB, X_large]
            congr 1; simp_rw [mul_assoc]; rw [← Finset.mul_sum]; congr 1
            rw [Equiv.sum_comp e (fun p : {p // p ∈ roughPrimesLB N} ↦
              innerSmoothSumLB (wOf u) N p.1 h.1 * f p.1 ω)]
            exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        rw [show {ω : Ω | ∀ θ ∈ S, roughReSumLB (wOf u) N (X_large ω) θ ≤ u_th} =
            {ω : Ω | ∀ h : H, (∑ i : Fin m, c i h * V i ω).re ≤ u_th} by
          ext ω; exact ⟨fun hall h ↦ (hre_eq ω h).trans_le (hall h.1 h.2),
            fun hall θ hθ ↦ (hre_eq ω ⟨θ, hθ⟩).symm.trans_le (hall ⟨θ, hθ⟩)⟩]
        have hV_indep : iIndepFun V P := by
          have hinj : Function.Injective (fun i : Fin m ↦ (e i).1) :=
            Subtype.val_injective.comp e.injective
          have hpr : ∀ i : Fin m, ((e i).1).Prime := fun i ↦ prime_of_mem_roughPrimesLB (e i).2
          exact hf_or.elim (fun hr ↦ hr.iIndepFun_of_injective hinj hpr)
            (fun hs ↦ hs.iIndepFun_of_injective hinj hpr)
        let S_cov := reLinearCombCov c V P
        have hScov_psd : S_cov.PosSemidef :=
          posSemidef_reLinearCombCov c (fun i ↦ hf_memLp (e i).1 2)
        have hZ_law : HasLaw (id : EuclideanSpace ℝ H → EuclideanSpace ℝ H)
            (multivariateGaussian 0 S_cov) (multivariateGaussian 0 S_cov) :=
          { aemeasurable := measurable_id.aemeasurable, map_eq := Measure.map_id }
        have hna := normal_approximation_result c (fun i ↦ hf_meas (e i).1) hV_indep
          (fun i ↦ hf_mean (prime_of_mem_roughPrimesLB (e i).2))
          (fun i ↦ hf_memLp (e i).1 3) hZ_law u_th zero_lt_one
        dsimp only [c] at hna
        rw [lindebergErr1_roughCoeffLB_eq hf_or (wOf u) N S e 1,
          lindebergErr2_roughCoeffLB_eq hf_or (wOf u) N S e 1] at hna
        have hScov_diag : ∀ h : H, σ₀sq ≤ S_cov h h := fun h ↦ by
          dsimp [S_cov]; rw [hcov_id N (wOf u) S e h h]; exact hdiagN u hu_val h.1 (hS_sub h.2)
        have hScov_off : ∀ g h : H, g ≠ h → |S_cov g h| ≤ σ₀sq * (1 / 10000 : ℝ) :=
          fun g h hne ↦ by
            dsimp [S_cov]; rw [hcov_id N (wOf u) S e g h]
            exact hoffN u hu_val g.1 (hS_sub g.2) h.1 (hS_sub h.2) (Subtype.coe_ne_coe.mpr hne)
        have hut1_nn : 0 ≤ u_th + 1 := by
          dsimp [u_th]
          have : 0 ≤ (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hlog_pos.le _
          positivity
        have hgauss_le : (multivariateGaussian 0 S_cov).real
            {z : EuclideanSpace ℝ H | ∀ h : H, z h ≤ u_th + 1} ≤ gaussTailBound N :=
          (probReal_multivariateGaussian_le_of_cov_bounds (by rwa [hH_card]) hScov_psd hσ₀
            hScov_diag hScov_off hut1_nn (by rwa [hH_card])).trans (by rwa [hH_card])
        dsimp [B_slice, c, V, H, S] at hna hgauss_le hu_e1 hu_e2 ⊢
        linarith [hna, hgauss_le, hu_e1, hu_e2,
          show 30 * (1 / Real.log (N : ℝ)) + 1 / Real.log (N : ℝ) = 31 / Real.log (N : ℝ) by ring]
      · rw [show Prod.mk u ⁻¹' BadPair = ∅ by ext v; simp [BadPair, hu]]; simp
    have hBad_prob : P.real {ω | (X_small ω, X_large ω) ∈ BadPair} ≤ B_slice := by
      have hprod_le : P {ω | (X_small ω, X_large ω) ∈ BadPair} ≤ ENNReal.ofReal B_slice := by
        rw [show P {ω | (X_small ω, X_large ω) ∈ BadPair} =
            (P.map (fun ω ↦ (X_small ω, X_large ω))) BadPair from
          (Measure.map_apply_of_aemeasurable (hXs_meas.prodMk hXl_meas) hBadPair_meas).symm,
          hmap_prod, Measure.prod_apply hBadPair_meas]
        exact (lintegral_mono hslice_le).trans_eq (by simp)
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
        (ENNReal.toReal_ofReal hB_slice_nn)
    let E_val : Set Ω := {ω | X_small ω ∉ ValidU N}
    let G_card : Set Ω :=
      {ω | (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ ((tildeFreqSetA f N ω).card : ℝ)}
    let E_err1 : Set Ω :=
      {ω | 1 / Real.log (N : ℝ) < lindebergErr1LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) 1}
    let E_err2 : Set Ω :=
      {ω | 1 / Real.log (N : ℝ) < lindebergErr2LB (fun m ↦ f m ω) N (tildeFreqSetA f N ω) 1}
    let E_bad : Set Ω := {ω | (X_small ω, X_large ω) ∈ BadPair}
    have hEval_zero : P.real E_val = 0 := by
      rw [measureReal_def, show P E_val = 0 from ae_iff.mp (hValid_ae N), ENNReal.toReal_zero]
    have hGcard_null : NullMeasurableSet G_card P := by
      rw [show G_card = X_small ⁻¹' {u |
          (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ ((tildeFreqSetAOf (wOf u) N).card : ℝ)} by
        ext ω; simp [G_card, htilde_eq N ω, X_small]]
      exact hXs_meas.nullMeasurable
        ((measurable_card_tildeFreqSetAOf (hwOf_cont N)) measurableSet_Ici)
    have hcover : {ω | maxRandomTrigPoly f N ω < c₀ * Real.sqrt (Real.log (N : ℝ))} ⊆
        E_bad ∪ E_val ∪ G_cardᶜ ∪ E_err1 ∪ E_err2 := fun ω hω ↦ by
      by_cases hval : ω ∈ E_val; · exact Or.inl (Or.inl (Or.inl (Or.inr hval)))
      by_cases hcard : ω ∈ G_cardᶜ; · exact Or.inl (Or.inl (Or.inr hcard))
      by_cases he1 : ω ∈ E_err1; · exact Or.inl (Or.inr he1)
      by_cases he2 : ω ∈ E_err2; · exact Or.inr he2
      refine Or.inl (Or.inl (Or.inl (Or.inl
        ⟨⟨⟨⟨not_not.mp hval, ?_⟩, ?_⟩, ?_⟩, fun θ hθ_sm ↦ ?_⟩)))
      · simpa [G_card, htilde_eq N ω, X_small] using not_not.mp hcard
      · dsimp [E_err1] at he1
        simpa [herr1_eq N _ 1 ω, htilde_eq N ω, X_small] using not_lt.mp he1
      · dsimp [E_err2] at he2
        simpa [herr2_eq N _ 1 ω, htilde_eq N ω, X_small] using not_lt.mp he2
      · have hθ_tilde : θ ∈ tildeFreqSetA f N ω := by rwa [htilde_eq N ω]
        rw [tildeFreqSetA_def] at hθ_tilde
        rcases Finset.mem_filter.mp hθ_tilde with ⟨hθA, hsm_lt⟩
        have hP_lt : ‖randomTrigPoly f N ω θ‖ < c₀ * Real.sqrt (Real.log (N : ℝ)) :=
          (norm_randomTrigPoly_le_maxRandomTrigPoly f N ω (hA_Icc hθA)).trans_lt hω
        have hrough_eq : roughReSumLB (wOf (X_small ω)) N (X_large ω) θ =
            (randomTrigPoly f N ω θ - smoothTrigPolyLB f N ω θ).re := by
          rw [randomTrigPoly_eq_rough_add_smooth hf_or hN4 ω θ, add_sub_cancel_right]
          dsimp [roughReSumLB, X_large, innerSmoothSumLB]; congr 2
          rw [Finset.sum_attach (roughPrimesLB N) (fun p ↦ f p ω * ∑ k ∈ Finset.Icc 1 (N / p),
            wOf (X_small ω) k * CircleMethod.stdExp ((k : ℝ) * (p : ℝ) * θ))]
          exact Finset.sum_congr rfl fun p hp ↦
            congrArg (f p ω * ·) (Finset.sum_congr rfl fun m hm ↦ by rw [hwOf_rough hp hm ω])
        rw [hrough_eq]
        exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (by dsimp [u_th]; linarith))
    have hunion_le : P.real (E_bad ∪ E_val ∪ G_cardᶜ ∪ E_err1 ∪ E_err2) ≤
        P.real E_bad + P.real E_val + P.real G_cardᶜ + P.real E_err1 + P.real E_err2 := by
      linarith [measureReal_union_le (μ := P) (E_bad ∪ E_val ∪ G_cardᶜ ∪ E_err1) E_err2,
        measureReal_union_le (μ := P) (E_bad ∪ E_val ∪ G_cardᶜ) E_err1,
        measureReal_union_le (μ := P) (E_bad ∪ E_val) G_cardᶜ,
        measureReal_union_le (μ := P) E_bad E_val]
    refine (measureReal_mono hcover).trans (hunion_le.trans ?_)
    rw [hEval_zero, probReal_compl_eq_one_sub₀ hGcard_null]
    dsimp [B, B_slice, E_bad, G_card, E_err1, E_err2] at hBad_prob ⊢; linarith [hBad_prob]
  have hcompl_eq : ∀ N : ℕ,
      P.real {ω | c₀ * Real.sqrt (Real.log (N : ℝ)) ≤ maxRandomTrigPoly f N ω} =
        1 - P.real {ω | maxRandomTrigPoly f N ω < c₀ * Real.sqrt (Real.log (N : ℝ))} := fun N ↦ by
    have hnull : NullMeasurableSet
        {ω | maxRandomTrigPoly f N ω < c₀ * Real.sqrt (Real.log (N : ℝ))} P :=
      (aemeasurable_maxRandomTrigPoly hf_meas N).nullMeasurable measurableSet_Iio
    rw [show {ω | c₀ * Real.sqrt (Real.log (N : ℝ)) ≤ maxRandomTrigPoly f N ω} =
      ({ω | maxRandomTrigPoly f N ω < c₀ * Real.sqrt (Real.log (N : ℝ))})ᶜ by ext ω; simp,
      probReal_compl_eq_one_sub₀ hnull]
  simp_rw [hcompl_eq]; simpa using tendsto_const_nhds.sub htail_zero

/-! ### 4. Main asymptotic lower bounds and intended-domain non-vacuity witnesses -/

/-- For any Steinhaus random multiplicative function $f$ on a probability space $(\Omega, P)$, the
uniform maximum $\max_{\theta \in [0, 1]} |P_N(\theta)|$ is at least $\frac{4}{29} \sqrt{\log N}$
with probability tending to $1$ as $N \to \infty$. -/
theorem theorem_lower_bound_steinhaus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    Filter.Tendsto
      (fun N : ℕ ↦ P.real {ω |
        (4 / 29 : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤ maxRandomTrigPoly f N ω})
      Filter.atTop (nhds 1) := by
  let ValidU (N : ℕ) : Set (smallPrimesLB N → ℂ) := {u | ∀ q : smallPrimesLB N, ‖u q‖ = 1}
  have hratio : (4 / 29 : ℝ) / Real.sqrt (1 / 13 : ℝ) = 4 * Real.sqrt 13 / 29 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h13 : Real.sqrt 13 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h13]
  have hValid_meas : ∀ N, MeasurableSet (ValidU N) := fun N ↦ by
    rw [show ValidU N = ⋂ q : smallPrimesLB N, {u | ‖u q‖ = 1} by ext u; simp [ValidU]]
    exact MeasurableSet.iInter fun q ↦
      ((continuous_norm.comp (continuous_apply q)).measurable) (measurableSet_singleton 1)
  have hValid_ae : ∀ N, ∀ᵐ ω ∂P, (fun q : smallPrimesLB N ↦ f q.1 ω) ∈ ValidU N := fun N ↦
    ae_all_iff.mpr fun q : smallPrimesLB N ↦
      hf.ae_norm_eq_one (prime_of_mem_smallPrimesLB q.2).one_le
  have hdiag : ∀ᶠ N : ℕ in atTop, ∀ u ∈ ValidU N, ∀ θ ∈ freqSetA N,
      (1 / 13 : ℝ) ≤ steinhausCondCov (steinhausSmoothSeq u) N θ θ := by
    filter_upwards [eventually_steinhausCondCov_self_ge] with N hN u hu θ hθ
    exact hN _ (fun m hm ↦ norm_steinhausSmoothSeq_eq_one hu (Finset.mem_Icc.mp hm).1) θ hθ
  have hoff : ∀ᶠ N : ℕ in atTop, ∀ u ∈ ValidU N,
      ∀ θ₁ ∈ freqSetA N, ∀ θ₂ ∈ freqSetA N, θ₁ ≠ θ₂ →
        |steinhausCondCov (steinhausSmoothSeq u) N θ₁ θ₂| ≤ (1 / 13 : ℝ) * (1 / 10000 : ℝ) := by
    filter_upwards [eventually_abs_steinhausCondCov_le
      (by norm_num : (0 : ℝ) < (1 / 13) * (1 / 10000))] with N hN u hu θ₁ hθ₁ θ₂ hθ₂ hne
    exact hN _ (fun m hm ↦ (norm_steinhausSmoothSeq_eq_one hu (Finset.mem_Icc.mp hm).1).le)
      θ₁ hθ₁ θ₂ hθ₂ hne
  exact tendsto_probReal_maxRandomTrigPoly_ge_one_of_model (Or.inr hf)
    (@steinhausSmoothSeq) ValidU steinhausCondCov (by norm_num) (by norm_num) hratio
    continuous_steinhausSmoothSeq hValid_meas hValid_ae
    (fun hp hm ω ↦ steinhausSmoothSeq_eq_of_roughPrime hf hp hm ω)
    (tildeFreqSetA_eq_of_steinhaus hf) (lindebergErr1LB_eq_of_steinhaus hf)
    (lindebergErr2LB_eq_of_steinhaus hf) (reLinearCombCov_roughCoeffLB_steinhaus hf) hdiag hoff

/-- For any Rademacher random multiplicative function $f$ on a probability space $(\Omega, P)$,
the uniform maximum $\max_{\theta \in [0, 1]} |P_N(\theta)|$ is at least
$\frac{4\sqrt{6}}{29\pi} \sqrt{\log N}$ with probability tending to $1$ as $N \to \infty$. -/
theorem theorem_lower_bound_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) :
    Filter.Tendsto
      (fun N : ℕ ↦ P.real {ω |
        (4 * Real.sqrt 6 / (29 * Real.pi)) * Real.sqrt (Real.log (N : ℝ)) ≤
          maxRandomTrigPoly f N ω})
      Filter.atTop (nhds 1) := by
  let ValidU (N : ℕ) : Set (smallPrimesLB N → ℂ) :=
    {u | ∀ q : smallPrimesLB N, u q = 1 ∨ u q = -1}
  have hσ₀ : 0 < 6 / (13 * Real.pi ^ 2) := by positivity
  have hc₀ : 0 < 4 * Real.sqrt 6 / (29 * Real.pi) := by positivity
  have hratio : (4 * Real.sqrt 6 / (29 * Real.pi)) / Real.sqrt (6 / (13 * Real.pi ^ 2)) =
      4 * Real.sqrt 13 / 29 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
    have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h13 : Real.sqrt 13 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h6, h13, Real.pi_ne_zero]
  have hValid_meas : ∀ N, MeasurableSet (ValidU N) := fun N ↦ by
    rw [show ValidU N = ⋂ q : smallPrimesLB N, ({u | u q = 1} ∪ {u | u q = -1}) by
      ext u; simp [ValidU]]
    exact MeasurableSet.iInter fun q ↦
      ((continuous_apply q).measurable (measurableSet_singleton 1)).union
        ((continuous_apply q).measurable (measurableSet_singleton (-1)))
  have hValid_ae : ∀ N, ∀ᵐ ω ∂P, (fun q : smallPrimesLB N ↦ f q.1 ω) ∈ ValidU N := fun N ↦
    ae_all_iff.mpr fun q ↦ by
      have hpm : MeasurableSet ({z : ℂ | z = 1 ∨ z = -1}) :=
        (measurableSet_singleton (1 : ℂ)).union (measurableSet_singleton (-1 : ℂ))
      have hae : ∀ᵐ z ∂P.map (f q.1), z ∈ ({z : ℂ | z = 1 ∨ z = -1}) := by
        rw [(hf.hasLaw_prime ⟨q.1, prime_of_mem_smallPrimesLB q.2⟩).map_eq]
        exact ae_mem_rademacherComplex
      exact (ae_map_iff (hf.aemeasurable q.1) hpm).mp hae
  have hdiag : ∀ᶠ N : ℕ in atTop, ∀ u ∈ ValidU N, ∀ θ ∈ freqSetA N,
      6 / (13 * Real.pi ^ 2) ≤ rademacherCondCov (rademacherSmoothSeq u) N θ θ := by
    filter_upwards [eventually_rademacherCondCov_self_ge] with N hN u hu θ hθ
    exact hN _ (fun m hm ↦ im_and_norm_rademacherSmoothSeq hu (Finset.mem_Icc.mp hm).1) θ hθ
  have hoff : ∀ᶠ N : ℕ in atTop, ∀ u ∈ ValidU N,
      ∀ θ₁ ∈ freqSetA N, ∀ θ₂ ∈ freqSetA N, θ₁ ≠ θ₂ →
        |rademacherCondCov (rademacherSmoothSeq u) N θ₁ θ₂| ≤
          (6 / (13 * Real.pi ^ 2)) * (1 / 10000 : ℝ) := by
    filter_upwards [eventually_abs_rademacherCondCov_le
      (mul_pos hσ₀ (by norm_num : (0 : ℝ) < 1 / 10000))] with N hN u hu θ₁ hθ₁ θ₂ hθ₂ hne
    exact hN _ (fun m hm ↦ by
      rw [(im_and_norm_rademacherSmoothSeq hu (Finset.mem_Icc.mp hm).1).2]
      split_ifs <;> norm_num) θ₁ hθ₁ θ₂ hθ₂ hne
  exact tendsto_probReal_maxRandomTrigPoly_ge_one_of_model (Or.inl hf)
    (@rademacherSmoothSeq) ValidU rademacherCondCov hσ₀ hc₀ hratio
    continuous_rademacherSmoothSeq hValid_meas hValid_ae
    (fun hp hm ω ↦ rademacherSmoothSeq_eq_of_roughPrime hf hp hm ω)
    (tildeFreqSetA_eq_of_rademacher hf) (lindebergErr1LB_eq_of_rademacher hf)
    (lindebergErr2LB_eq_of_rademacher hf) (reLinearCombCov_roughCoeffLB_rademacher hf) hdiag hoff

/-- For any Rademacher or Steinhaus random multiplicative function $f$ on a probability space
$(\Omega, P)$, there exists a positive constant $c > 0$ such that
$\max_{\theta \in [0, 1]} |P_N(\theta)| \ge c \sqrt{\log N}$ with probability tending to $1$ as
$N \to \infty$. -/
theorem theorem_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ}
    (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun N : ℕ ↦ P.real {ω |
          c * Real.sqrt (Real.log (N : ℝ)) ≤ maxRandomTrigPoly f N ω})
        Filter.atTop (nhds 1) := by
  rcases hf with hrad | hst
  · exact ⟨4 * Real.sqrt 6 / (29 * Real.pi), by positivity, theorem_lower_bound_rademacher hrad⟩
  · exact ⟨4 / 29, by norm_num, theorem_lower_bound_steinhaus hst⟩

/-- Joint non-vacuity witness instantiating the canonical Steinhaus random multiplicative function
on `Nat.Primes → ℂ` together with its explicit asymptotic lower bound. -/
theorem exists_steinhaus_lower_bound_witness :
    ∃ (f : ℕ → (Nat.Primes → ℂ) → ℂ) (P : Measure (Nat.Primes → ℂ)),
      IsProbabilityMeasure P ∧ IsSteinhausRMF f P ∧
        Filter.Tendsto
          (fun N : ℕ ↦ P.real {ω |
            (4 / 29 : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤ maxRandomTrigPoly f N ω})
          Filter.atTop (nhds 1) := by
  obtain ⟨f, P, hprob, hf⟩ := exists_isSteinhausRMF
  exact ⟨f, P, hprob, hf, theorem_lower_bound_steinhaus hf⟩

/-- Joint non-vacuity witness instantiating the canonical Rademacher random multiplicative
function on `Nat.Primes → ℂ` together with its explicit asymptotic lower bound. -/
theorem exists_rademacher_lower_bound_witness :
    ∃ (f : ℕ → (Nat.Primes → ℂ) → ℂ) (P : Measure (Nat.Primes → ℂ)),
      IsProbabilityMeasure P ∧ IsRademacherRMF f P ∧
        Filter.Tendsto
          (fun N : ℕ ↦ P.real {ω |
            (4 * Real.sqrt 6 / (29 * Real.pi)) * Real.sqrt (Real.log (N : ℝ)) ≤
              maxRandomTrigPoly f N ω})
          Filter.atTop (nhds 1) := by
  obtain ⟨f, P, hprob, hf⟩ := exists_isRademacherRMF
  exact ⟨f, P, hprob, hf, theorem_lower_bound_rademacher hf⟩

end Papers.arxiv_2401_16256
