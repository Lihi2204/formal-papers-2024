module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.StieltjesConstant
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.Complex.Laurent.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Laurent Coefficients, Residues, and Asymptotic Expansion Constants for Local Extrema of `ζ`

This module formalizes the local analytic machinery around `s = 1` for Hughes–Lugmayer–
Pearce-Crump's asymptotic expansion of the second moment of `ζ(1/2 + it)` at its local extrema.
Starting from `deriv_riemannZeta₁_one` (`Mathlib.NumberTheory.Harmonic.ZetaAsymp`) and
`Complex.riemannZeta_eq_sub_integral_fract`, we evaluate the second Taylor derivative of
`riemannZeta₁` at `s = 1` in terms of `Real.firstStieltjesConstant`, analyze `laurentIntegrand k`
and its regularized holomorphic factor `regIntegrand k`, compute `c_{k, 0}`, `c_{k, 1}`,
`c_{k, 2}`, evaluate the residues at `s = 1` for `A_k(x)` and `J_0`, prove uniform Cauchy growth
bounds on `c_{k, ℓ}`, and establish closed forms and the factorial growth bound
`|α_n| ≤ C * (n - 1)!` for the asymptotic expansion coefficients `α_n`.

## Main declarations

- `Papers.arxiv_2411_05573.deriv_riemannZeta₀_one`,
  `Papers.arxiv_2411_05573.deriv_deriv_riemannZeta₁_one`:
  `deriv riemannZeta₀ 1 = -γ₁` and `deriv (deriv riemannZeta₁) 1 = -2 * γ₁`.
- `Papers.arxiv_2411_05573.laurentIntegrand`, `Papers.arxiv_2411_05573.regIntegrand`,
  `Papers.arxiv_2411_05573.analyticAt_regIntegrand`,
  `Papers.arxiv_2411_05573.regIntegrand_eq_mul_laurentIntegrand`,
  `Papers.arxiv_2411_05573.regIntegrand_conj`:
  meromorphic Perron integrand, regularized holomorphic factor at `s = 1`, and Schwarz reflection.
- `Papers.arxiv_2411_05573.laurentCoeff`, `Papers.arxiv_2411_05573.ofReal_laurentCoeff`,
  `Papers.arxiv_2411_05573.hasSum_laurentIntegrand`,
  `Papers.arxiv_2411_05573.circleLaurentCoeff_laurentIntegrand_eq`: real Laurent coefficients
  `c_{k, ℓ}`.
- `Papers.arxiv_2411_05573.laurentCoeff_zero`, `Papers.arxiv_2411_05573.laurentCoeff_one`,
  `Papers.arxiv_2411_05573.laurentCoeff_two`: explicit formulas for `c_{k, 0}`, `c_{k, 1}`, `c_{k,
  2}`.
- `Papers.arxiv_2411_05573.circleIntegral_laurentIntegrand_mul_cpow`,
  `Papers.arxiv_2411_05573.circleIntegral_J0_integrand_mul_cpow`: exact residue evaluations at `s
  = 1`.
- `Papers.arxiv_2411_05573.exists_abs_laurentCoeff_le`, `Papers.arxiv_2411_05573.betaCoeff`,
  `Papers.arxiv_2411_05573.alphaCoeff`, `Papers.arxiv_2411_05573.summable_two_mul_betaCoeff`,
  `Papers.arxiv_2411_05573.alphaCoeff_neg_two`, `Papers.arxiv_2411_05573.alphaCoeff_neg_one`,
  `Papers.arxiv_2411_05573.alphaCoeff_zero`, `Papers.arxiv_2411_05573.alphaCoeff_pos`,
  `Papers.arxiv_2411_05573.exists_abs_alphaCoeff_le_factorial`: Cauchy growth bounds, `β_{k, n}`,
  `α_n`,
  closed forms, series formula, and factorial growth bound.

## Source correspondence

- `main.tex`, Equation:
  `Papers.arxiv_2411_05573.circleIntegral_J0_integrand_mul_cpow`.
- `main.tex`, Lemma and following Remark:
  `Papers.arxiv_2411_05573.laurentIntegrand`, `Papers.arxiv_2411_05573.regIntegrand`,
  `Papers.arxiv_2411_05573.laurentCoeff`, `Papers.arxiv_2411_05573.hasSum_laurentIntegrand`,
  `Papers.arxiv_2411_05573.laurentCoeff_zero`, `Papers.arxiv_2411_05573.laurentCoeff_one`,
  `Papers.arxiv_2411_05573.laurentCoeff_two`,
  `Papers.arxiv_2411_05573.circleIntegral_laurentIntegrand_mul_cpow`.
- `main.tex`, Lemma:
  `Papers.arxiv_2411_05573.betaCoeff`, `Papers.arxiv_2411_05573.betaCoeff_neg_two`,
  `Papers.arxiv_2411_05573.betaCoeff_neg_one`, `Papers.arxiv_2411_05573.betaCoeff_zero`,
  `Papers.arxiv_2411_05573.betaCoeff_of_le`, `Papers.arxiv_2411_05573.betaCoeff_of_lt`.
- `main.tex`, Theorem and Section 6:
  `Papers.arxiv_2411_05573.alphaCoeff`, `Papers.arxiv_2411_05573.summable_two_mul_betaCoeff`,
  `Papers.arxiv_2411_05573.alphaCoeff_neg_two`, `Papers.arxiv_2411_05573.alphaCoeff_neg_one`,
  `Papers.arxiv_2411_05573.alphaCoeff_zero`, `Papers.arxiv_2411_05573.alphaCoeff_pos`,
  `Papers.arxiv_2411_05573.exists_abs_laurentCoeff_le`,
  `Papers.arxiv_2411_05573.exists_abs_alphaCoeff_le_factorial`.

## Formalization Notes

None.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2411_05573

/-! ### 1. Second Taylor derivative of `riemannZeta₁` at `s = 1` -/

private lemma integrableOn_fract_mul_cpow_one :
    IntegrableOn (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((1 : ℂ) + 1)))
      (Ioi (1 : ℝ)) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(2 : ℝ)) < -1) zero_lt_one).mono'
    ((continuous_ofReal.measurable.comp measurable_fract).mul
      (measurable_ofReal.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
    norm_cpow_eq_rpow_re_of_pos ht0]
  simp only [neg_re, add_re, one_re]
  norm_num
  exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one t).le

private lemma hasDerivAt_integral_fract_mul_cpow_one :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t : ℝ in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
      (∫ t : ℝ in Ioi (1 : ℝ),
        ((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-((1 : ℂ) + 1)) * (-Complex.log t)))
      (1 : ℂ) := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
    (F' := fun z t ↦ ((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-(z + 1)) * (-Complex.log t)))
    (bound := fun t ↦ 4 * t ^ (-(5 / 4 : ℝ))) (s := ball (1 : ℂ) (1 / 2)) (x₀ := (1 : ℂ))
    (μ := volume.restrict (Ioi (1 : ℝ))) (ball_mem_nhds (1 : ℂ) (by norm_num))
    (Eventually.of_forall fun _ ↦ ((continuous_ofReal.measurable.comp measurable_fract).mul
      (measurable_ofReal.pow_const _)).aestronglyMeasurable)
    integrableOn_fract_mul_cpow_one
    ((continuous_ofReal.measurable.comp measurable_fract).mul
      ((measurable_ofReal.pow_const _).mul
        (Complex.measurable_log.comp measurable_ofReal).neg)).aestronglyMeasurable
    ?_ ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 4) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hre : (1 / 2 : ℝ) ≤ z.re := by
      have hdist : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre_diff : |z.re - 1| ≤ ‖z - 1‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (z - 1)
      linarith [(abs_le.mp (hre_diff.trans hdist.le)).1]
    have hlog_le : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
      have h1 : (1 / 4 : ℝ) * Real.log t ≤ Real.exp (Real.log t * (1 / 4)) := by
        rw [mul_comm (Real.log t)]; exact (Real.add_one_le_exp _).trans' (by linarith)
      rw [← Real.rpow_def_of_pos ht0] at h1; linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg t), norm_cpow_eq_rpow_re_of_pos ht0, norm_neg,
      ← ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg ht.le)]
    simp only [neg_re, add_re, one_re]
    calc Int.fract t * (t ^ (-(z.re + 1)) * Real.log t)
        ≤ 1 * (t ^ (-(3 / 2 : ℝ)) * (4 * t ^ (1 / 4 : ℝ))) :=
          mul_le_mul (Int.fract_lt_one t).le
            (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hlog_le
              (Real.log_nonneg ht.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht.le)) zero_le_one
      _ = 4 * (t ^ (-(3 / 2 : ℝ)) * t ^ (1 / 4 : ℝ)) := by ring
      _ = 4 * t ^ (-(5 / 4 : ℝ)) := by rw [← Real.rpow_add ht0]; congr 2; norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    have h2 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-(w + 1)))
        ((t : ℂ) ^ (-(z + 1)) * Complex.log (t : ℂ) * (-1)) z :=
      (((hasDerivAt_id' z).add_const (1 : ℂ)).neg).const_cpow
        (Or.inl (ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'))
    convert h2.const_mul ((Int.fract t : ℝ) : ℂ) using 1; ring

private lemma integrableOn_fract_log_div_sq :
    IntegrableOn (fun t : ℝ ↦ Int.fract t * Real.log t / t ^ 2) (Ioi (1 : ℝ)) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1)
    zero_lt_one).const_mul 2).mono'
    ((measurable_fract.mul Real.measurable_log).div
      (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_le : Real.log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
    have h1 : (1 / 2 : ℝ) * Real.log t ≤ Real.exp (Real.log t * (1 / 2)) := by
      rw [mul_comm (Real.log t)]; exact (Real.add_one_le_exp _).trans' (by linarith)
    rw [← Real.rpow_def_of_pos ht0] at h1; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
    (mul_nonneg (Int.fract_nonneg t) (Real.log_nonneg ht.le)) (sq_nonneg t))]
  calc Int.fract t * Real.log t / t ^ 2
      ≤ 1 * (2 * t ^ (1 / 2 : ℝ)) / t ^ 2 := by
        gcongr; exacts [Real.log_nonneg ht.le, (Int.fract_lt_one t).le]
    _ = 2 * (t ^ (1 / 2 : ℝ) * t ^ (-(2 : ℝ))) := by
        rw [one_mul, div_eq_mul_inv, Real.rpow_neg ht0.le, Real.rpow_two]; ring
    _ = 2 * t ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add ht0]; congr 2; norm_num

private lemma integrableOn_fract_div_sq :
    IntegrableOn (fun t : ℝ ↦ Int.fract t / t ^ 2) (Ioi (1 : ℝ)) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(2 : ℝ)) < -1) zero_lt_one).mono'
    (measurable_fract.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Int.fract_nonneg t) (sq_nonneg t)),
    Real.rpow_neg ht0.le, Real.rpow_two, ← one_div]
  exact div_le_div_of_nonneg_right (Int.fract_lt_one t).le (sq_nonneg t)

private lemma integrableOn_fract_log_sub_one_div_sq :
    IntegrableOn (fun t : ℝ ↦ Int.fract t * (Real.log t - 1) / t ^ 2) (Ioi (1 : ℝ)) :=
  (integrableOn_fract_log_div_sq.sub integrableOn_fract_div_sq).congr_fun
    (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi

private lemma intervalIntegral_fract_step {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Int.fract t * (Real.log t - 1) / t ^ 2) =
      -Real.log (n + 1 : ℕ) / (n + 1 : ℕ) +
        ((Real.log (n + 1 : ℕ)) ^ 2 - (Real.log n) ^ 2) / 2 := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hcongr :
      (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Int.fract t * (Real.log t - 1) / t ^ 2) =
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t - (n : ℝ)) * (Real.log t - 1) / t ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hfl : ⌊t⌋ = (n : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1.le, by exact_mod_cast ht.2⟩
    simp [Int.fract, hfl]
  rw [hcongr]
  let F : ℝ → ℝ := fun t ↦ -(t - (n : ℝ)) * (Real.log t / t) + (Real.log t) ^ 2 / 2
  have hpos : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), 0 < t := fun t ht ↦ by
    rw [uIcc_of_le hle] at ht; exact lt_of_lt_of_le (Nat.cast_pos.mpr hn) ht.1
  have hderiv : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt F ((t - (n : ℝ)) * (Real.log t - 1) / t ^ 2) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (hpos t ht).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x - (n : ℝ))) (-1) t :=
      ((hasDerivAt_id' t).sub_const (n : ℝ)).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log x / x) ((1 - Real.log t) / t ^ 2) t :=
      ((Real.hasDerivAt_log ht0).div (hasDerivAt_id' t) ht0).congr_deriv
        (by rw [inv_mul_cancel₀ ht0, mul_one])
    have h3 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (Real.log t / t) t :=
      (((Real.hasDerivAt_log ht0).pow 2).div_const 2).congr_deriv
        (by rw [pow_one]; push_cast; field_simp [ht0])
    exact ((h1.mul h2).add h3).congr_deriv (by field_simp [ht0]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t - (n : ℝ)) * (Real.log t - 1) / t ^ 2)
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      have ht0 : t ≠ 0 := (hpos t ht).ne'
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul
        ((Real.continuousAt_log ht0).continuousWithinAt.sub continuousWithinAt_const)).div
        (continuousWithinAt_id.pow 2) (pow_ne_zero 2 ht0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self, neg_zero, zero_mul,
    zero_add]; ring

private lemma intervalIntegral_fract_nat (M : ℕ) :
    (∫ t in (1 : ℝ)..((M + 1 : ℕ) : ℝ), Int.fract t * (Real.log t - 1) / t ^ 2) =
      -Real.weightedLogHarmonicDiscrepancy (M + 1) := by
  induction M with
  | zero => simp [Real.weightedLogHarmonicDiscrepancy_one]
  | succ M ih =>
    have hI1 : IntervalIntegrable (fun t : ℝ ↦ Int.fract t * (Real.log t - 1) / t ^ 2)
        volume (1 : ℝ) ((M + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by exact_mod_cast Nat.succ_pos M)).mpr
        (integrableOn_fract_log_sub_one_div_sq.mono_set Ioc_subset_Ioi_self)
    have hI2 : IntervalIntegrable (fun t : ℝ ↦ Int.fract t * (Real.log t - 1) / t ^ 2)
        volume ((M + 1 : ℕ) : ℝ) ((M + 2 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by exact_mod_cast Nat.le_succ (M + 1))).mpr
        (integrableOn_fract_log_sub_one_div_sq.mono_set fun _ ht ↦
          (by exact_mod_cast Nat.succ_pos M : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ)).trans_lt ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, ih,
      intervalIntegral_fract_step (Nat.succ_pos M), Real.weightedLogHarmonicDiscrepancy_def,
      Real.weightedLogHarmonicDiscrepancy_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (M + 1))]
    ring

private lemma integral_Ioi_fract_log_sub_one_div_sq :
    (∫ t : ℝ in Ioi (1 : ℝ), Int.fract t * (Real.log t - 1) / t ^ 2) =
      -Real.firstStieltjesConstant :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi (1 : ℝ) integrableOn_fract_log_sub_one_div_sq
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    (((Real.tendsto_weightedLogHarmonicDiscrepancy.comp (tendsto_add_atTop_nat 1)).neg).congr
      fun M ↦ (intervalIntegral_fract_nat M).symm)

/-- The first derivative of `riemannZeta₀` (the analytic completion of `ζ(s) - 1/(s - 1)`) at
`s = 1` equals `-γ₁`, where `γ₁` is `Real.firstStieltjesConstant`. -/
theorem deriv_riemannZeta₀_one :
    deriv riemannZeta₀ 1 = -(Real.firstStieltjesConstant : ℂ) := by
  set I : ℂ → ℂ := fun z ↦
    ∫ t : ℝ in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  set I'₁ : ℂ := ∫ t : ℝ in Ioi (1 : ℝ),
    ((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-((1 : ℂ) + 1)) * (-Complex.log t))
  have hg_deriv : HasDerivAt (fun z : ℂ ↦ 1 - z * I z) (-(I 1 + I'₁)) 1 :=
    (((hasDerivAt_id' (1 : ℂ)).mul hasDerivAt_integral_fract_mul_cpow_one).const_sub 1).congr_deriv
      (by ring)
  have heq_punct : riemannZeta₀ =ᶠ[𝓝[≠] (1 : ℂ)] (fun z ↦ 1 - z * I z) := by
    have hre_mem : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hre_mem, self_mem_nhdsWithin] with z hz hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [← add_right_inj ((z - 1)⁻¹), ← riemannZeta_eq_inv_sub_add hz1,
      Complex.riemannZeta_eq_sub_integral_fract hz hz1]
    field_simp [hz1']; ring
  have hval_one : riemannZeta₀ 1 = 1 - 1 * I 1 :=
    tendsto_nhds_unique
      (differentiable_riemannZeta₀.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_punct.symm)
  have heq_nhds : riemannZeta₀ =ᶠ[𝓝 (1 : ℂ)] (fun z ↦ 1 - z * I z) := by
    rw [eventuallyEq_nhdsWithin_iff] at heq_punct
    filter_upwards [heq_punct] with z hz
    rcases eq_or_ne z 1 with rfl | hne
    · exact hval_one
    · exact hz hne
  rw [heq_nhds.deriv_eq, hg_deriv.deriv]
  have hI1 : I 1 = ((∫ t : ℝ in Ioi (1 : ℝ), Int.fract t / t ^ 2 : ℝ) : ℂ) := by
    dsimp only [I]
    have hof : (∫ t : ℝ in Ioi (1 : ℝ), ((Int.fract t / t ^ 2 : ℝ) : ℂ)) =
        ((∫ t : ℝ in Ioi (1 : ℝ), Int.fract t / t ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [← hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [show -((1 : ℂ) + 1) = ((-2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow ht0.le,
      Real.rpow_neg ht0.le, Real.rpow_two]
    push_cast; rw [div_eq_mul_inv]
  have hI1' : I'₁ = -((∫ t : ℝ in Ioi (1 : ℝ), Int.fract t * Real.log t / t ^ 2 : ℝ) : ℂ) := by
    dsimp only [I'₁]
    have hof : (∫ t : ℝ in Ioi (1 : ℝ), ((-(Int.fract t * Real.log t / t ^ 2) : ℝ) : ℂ)) =
        ((∫ t : ℝ in Ioi (1 : ℝ), -(Int.fract t * Real.log t / t ^ 2) : ℝ) : ℂ) := integral_ofReal
    rw [← ofReal_neg, ← integral_neg, ← hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [show -((1 : ℂ) + 1) = ((-2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow ht0.le,
      ← ofReal_log ht0.le, Real.rpow_neg ht0.le, Real.rpow_two]
    push_cast; ring
  rw [hI1, hI1', ← ofReal_neg, ← ofReal_add, ← ofReal_neg, ← ofReal_neg,
    ← integral_Ioi_fract_log_sub_one_div_sq]
  congr 1
  rw [show -((∫ t : ℝ in Ioi (1 : ℝ), Int.fract t / t ^ 2) +
      -(∫ t : ℝ in Ioi (1 : ℝ), Int.fract t * Real.log t / t ^ 2)) =
      (∫ t : ℝ in Ioi (1 : ℝ), Int.fract t * Real.log t / t ^ 2) -
      ∫ t : ℝ in Ioi (1 : ℝ), Int.fract t / t ^ 2 by ring,
    ← integral_sub integrableOn_fract_log_div_sq integrableOn_fract_div_sq]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- The second derivative of `riemannZeta₁` (the analytic completion of `(s - 1) * ζ(s)`) at
`s = 1` equals `-2 * γ₁`, where `γ₁` is `Real.firstStieltjesConstant`. -/
theorem deriv_deriv_riemannZeta₁_one :
    deriv (deriv riemannZeta₁) 1 = -2 * (Real.firstStieltjesConstant : ℂ) := by
  have hderiv : deriv riemannZeta₁ =
      fun s : ℂ ↦ riemannZeta₀ s + (s - 1) * deriv riemannZeta₀ s := by
    funext s
    have hmul := ((hasDerivAt_id' s).sub_const 1).mul
      differentiable_riemannZeta₀.differentiableAt.hasDerivAt
    exact ((hmul.const_add 1).congr_deriv (by ring)).deriv
  rw [hderiv]
  have h2 : HasDerivAt (fun s : ℂ ↦ riemannZeta₀ s + (s - 1) * deriv riemannZeta₀ s)
      (deriv riemannZeta₀ 1 + (1 * deriv riemannZeta₀ 1 + (1 - 1) * deriv (deriv riemannZeta₀) 1))
      1 :=
    differentiable_riemannZeta₀.differentiableAt.hasDerivAt.add
      (((hasDerivAt_id' 1).sub_const 1).mul
        differentiable_riemannZeta₀.deriv.differentiableAt.hasDerivAt)
  rw [h2.deriv, deriv_riemannZeta₀_one]; ring

/-! ### 2. Meromorphic integrand, regularized factor, Schwarz reflection, and `laurentCoeff` -/

/-- The meromorphic Perron integrand
`(ζ'/ζ)'(s) * (-ζ'/ζ(s))^(k - 1) * ζ(s)^2 / s` whose Laurent expansion around `s = 1` defines the
coefficients `c_{k, ℓ}`. -/
noncomputable def laurentIntegrand (k : ℕ) (s : ℂ) : ℂ :=
  deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) * riemannZeta s ^ 2 / s

/-- Explicit defining formula for `laurentIntegrand`. -/
theorem laurentIntegrand_def (k : ℕ) (s : ℂ) :
    laurentIntegrand k s =
      deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) *
        riemannZeta s ^ 2 / s := by
  rfl

/-- The regularized factor `(s - 1)^(k + 3) * laurentIntegrand k s`, written explicitly in terms of
`riemannZeta₁` so that it is holomorphic on every open set avoiding `0` and the zeros of
`riemannZeta₁`. -/
noncomputable def regIntegrand (k : ℕ) (s : ℂ) : ℂ :=
  (1 + (s - 1) ^ 2 * deriv (logDeriv riemannZeta₁) s) *
    (1 - (s - 1) * logDeriv riemannZeta₁ s) ^ (k - 1) * riemannZeta₁ s ^ 2 / s

/-- Explicit defining formula for `regIntegrand`. -/
theorem regIntegrand_def (k : ℕ) (s : ℂ) :
    regIntegrand k s =
      (1 + (s - 1) ^ 2 * deriv (logDeriv riemannZeta₁) s) *
        (1 - (s - 1) * logDeriv riemannZeta₁ s) ^ (k - 1) * riemannZeta₁ s ^ 2 / s := by
  rfl

/-- There exists a positive radius `r₀ < 1` such that `riemannZeta₁` has no zeros on the closed
disk `Metric.closedBall 1 r₀`. -/
theorem exists_pos_radius_riemannZeta₁_ne_zero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ s ∈ closedBall (1 : ℂ) r₀, riemannZeta₁ s ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp riemannZeta₁_ne_zero_of_near_one
  refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun s hs ↦ hball ?_⟩
  rw [Metric.mem_ball]
  exact (Metric.mem_closedBall.mp hs).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))

private lemma exists_open_ball_of_closedBall_ne_zero {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hζ : ∀ s ∈ closedBall (1 : ℂ) r, riemannZeta₁ s ≠ 0) :
    ∃ R : ℝ, r < R ∧ R ≤ 1 ∧ ∀ s ∈ ball (1 : ℂ) R, riemannZeta₁ s ≠ 0 := by
  obtain ⟨ε, hε, hεsub⟩ := (isCompact_closedBall (1 : ℂ) r).exists_thickening_subset_open
    (isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const) hζ
  rw [thickening_closedBall hε hr.le] at hεsub
  refine ⟨min (ε + r) 1, lt_min (by linarith) hr1, min_le_right _ _, fun s hs ↦
    hεsub (ball_subset_ball (min_le_left _ _) hs)⟩

private lemma ne_zero_of_mem_ball_one {R : ℝ} (hR : R ≤ 1) {s : ℂ} (hs : s ∈ ball (1 : ℂ) R) :
    s ≠ 0 := by
  intro hs0
  have hlt : ‖(0 : ℂ) - 1‖ < R := by simpa [Metric.mem_ball, dist_eq_norm, hs0] using hs
  simp only [zero_sub, norm_neg, norm_one] at hlt
  linarith

/-- On any open set avoiding `0` and the zeros of `riemannZeta₁`, `regIntegrand k` is complex
differentiable. -/
theorem differentiableOn_regIntegrand {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ s ∈ U, s ≠ 0) (hζ : ∀ s ∈ U, riemannZeta₁ s ≠ 0) (k : ℕ) :
    DifferentiableOn ℂ (regIntegrand k) U := by
  have hlog : DifferentiableOn ℂ (logDeriv riemannZeta₁) U := fun s hs ↦ by
    simpa [logDeriv] using (differentiable_riemannZeta₁.deriv.differentiableAt.div
      differentiable_riemannZeta₁.differentiableAt (hζ s hs)).differentiableWithinAt
  have h1 : DifferentiableOn ℂ
      (fun s ↦ 1 + (s - 1) ^ 2 * deriv (logDeriv riemannZeta₁) s) U :=
    (differentiableOn_const 1).add (((differentiableOn_id.sub_const 1).pow 2).mul (hlog.deriv hU))
  have h2 : DifferentiableOn ℂ (fun s ↦ (1 - (s - 1) * logDeriv riemannZeta₁ s) ^ (k - 1)) U :=
    ((differentiableOn_const 1).sub ((differentiableOn_id.sub_const 1).mul hlog)).pow (k - 1)
  exact ((h1.mul h2).mul (differentiable_riemannZeta₁.differentiableOn.pow 2)).div
    differentiableOn_id h0

/-- The regularized integrand `regIntegrand k` is analytic at `s = 1`. -/
theorem analyticAt_regIntegrand (k : ℕ) : AnalyticAt ℂ (regIntegrand k) 1 := by
  obtain ⟨r₀, hr₀, hr₀1, hζ⟩ := exists_pos_radius_riemannZeta₁_ne_zero
  have hdiff := differentiableOn_regIntegrand isOpen_ball
    (fun _ hs ↦ ne_zero_of_mem_ball_one hr₀1.le hs)
    (fun s hs ↦ hζ s (ball_subset_closedBall hs)) k
  exact (hdiff.analyticOnNhd isOpen_ball) 1 (mem_ball_self hr₀)

/-- Pointwise relation between `regIntegrand k` and `laurentIntegrand k` away from `s = 1` and
zeros of `riemannZeta₁`. -/
theorem regIntegrand_eq_mul_laurentIntegrand_of_ne {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs1 : s ≠ 1) (hζ : riemannZeta₁ s ≠ 0) :
    regIntegrand k s = (s - 1) ^ (k + 3) * laurentIntegrand k s := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hlog_eq : logDeriv riemannZeta =ᶠ[𝓝 s]
      (fun z ↦ -(z - 1)⁻¹ + logDeriv riemannZeta₁ z) := by
    filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hs1,
      (isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const).mem_nhds hζ]
      with z hz1 hzζ
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [logDeriv_apply, riemannZeta_eq_inv_sub_mul hz1,
      deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1]
    field_simp [hz1', hzζ]
  have hdlog_eq : deriv (logDeriv riemannZeta) s =
      (s - 1)⁻¹ ^ 2 + deriv (logDeriv riemannZeta₁) s := by
    rw [hlog_eq.deriv_eq]
    have hinv : HasDerivAt (fun z : ℂ ↦ -(z - 1)⁻¹) ((s - 1)⁻¹ ^ 2) s :=
      (((hasDerivAt_id' s).sub_const 1).inv hs1').neg.congr_deriv (by rw [inv_pow]; ring)
    have hlog1 : DifferentiableAt ℂ (logDeriv riemannZeta₁) s := by
      simpa [logDeriv] using differentiable_riemannZeta₁.deriv.differentiableAt.div
        differentiable_riemannZeta₁.differentiableAt hζ
    exact (hinv.add hlog1.hasDerivAt).deriv
  rw [regIntegrand_def, laurentIntegrand_def, hdlog_eq, hlog_eq.self_of_nhds,
    riemannZeta_eq_inv_sub_mul hs1]
  have hpow : (s - 1) ^ (k + 3) = (s - 1) ^ 2 * (s - 1) ^ (k - 1) * (s - 1) ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h1 : (s - 1) ^ 2 * ((s - 1)⁻¹ ^ 2 + deriv (logDeriv riemannZeta₁) s) =
      1 + (s - 1) ^ 2 * deriv (logDeriv riemannZeta₁) s := by field_simp [hs1']
  have h2 : (s - 1) * -(-(s - 1)⁻¹ + logDeriv riemannZeta₁ s) =
      1 - (s - 1) * logDeriv riemannZeta₁ s := by field_simp [hs1']; ring
  have h3 : (s - 1) ^ 2 * ((s - 1)⁻¹ * riemannZeta₁ s) ^ 2 = riemannZeta₁ s ^ 2 := by
    field_simp [hs1']
  rw [← h1, ← h2, ← h3, mul_pow, hpow]; ring

/-- On a punctured neighborhood of `s = 1`,
`regIntegrand k s = (s - 1) ^ (k + 3) * laurentIntegrand k s`. -/
theorem regIntegrand_eq_mul_laurentIntegrand {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ), regIntegrand k s = (s - 1) ^ (k + 3) * laurentIntegrand k s := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds riemannZeta₁_ne_zero_of_near_one] with s hs1 hζ
  exact regIntegrand_eq_mul_laurentIntegrand_of_ne hk hs1 hζ

private lemma deriv_conj_of_conj {f : ℂ → ℂ} (hf : ∀ z, f (conj z) = conj (f z)) (s : ℂ) :
    deriv f (conj s) = conj (deriv f s) := by
  have hcomp : conj ∘ f ∘ conj = f := funext fun z ↦ by simp [hf z]
  have h := congrFun (deriv_conj_conj (f := f)) s
  rw [hcomp] at h
  simpa using (congrArg conj h).symm

private lemma iteratedDeriv_conj_of_conj {f : ℂ → ℂ} (hf : ∀ z, f (conj z) = conj (f z))
    (ℓ : ℕ) (s : ℂ) :
    iteratedDeriv ℓ f (conj s) = conj (iteratedDeriv ℓ f s) := by
  induction ℓ generalizing s with
  | zero => simpa using hf s
  | succ ℓ ih => rw [iteratedDeriv_succ]; exact deriv_conj_of_conj ih s

private lemma riemannZeta₁_conj (s : ℂ) : riemannZeta₁ (conj s) = conj (riemannZeta₁ s) := by
  have h0 : riemannZeta₀ (conj s) = conj (riemannZeta₀ s) := by
    by_cases hs : s = 1
    · subst hs; simp [riemannZeta₀]
    · have hcs : conj s ≠ 1 := fun h ↦ hs (by simpa using congrArg conj h)
      simp only [riemannZeta₀, hs, hcs, ↓reduceIte, riemannZeta_conj, map_sub, map_inv₀, map_one]
  simp only [riemannZeta₁, h0, map_add, map_one, map_mul, map_sub]

/-- Schwarz reflection symmetry for `regIntegrand k`:
`regIntegrand k (conj s) = conj (regIntegrand k s)`. -/
theorem regIntegrand_conj (k : ℕ) (s : ℂ) :
    regIntegrand k (conj s) = conj (regIntegrand k s) := by
  have hlog : ∀ z, logDeriv riemannZeta₁ (conj z) = conj (logDeriv riemannZeta₁ z) := fun z ↦ by
    simp only [logDeriv_apply, deriv_conj_of_conj riemannZeta₁_conj, riemannZeta₁_conj, map_div₀]
  simp only [regIntegrand_def, deriv_conj_of_conj hlog, hlog, riemannZeta₁_conj,
    map_div₀, map_mul, map_pow, map_add, map_sub, map_one]

/-- Every Taylor derivative of `regIntegrand k` at `s = 1` is real. -/
theorem iteratedDeriv_regIntegrand_one_im (k ℓ : ℕ) :
    (iteratedDeriv ℓ (regIntegrand k) 1).im = 0 := by
  have h := iteratedDeriv_conj_of_conj (regIntegrand_conj k) ℓ 1
  rw [map_one] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- The real Laurent coefficient `c_{k, ℓ}` of `laurentIntegrand k` at `s = 1`, i.e., the
coefficient of `(s - 1) ^ (-k - 3 + ℓ)`. -/
noncomputable def laurentCoeff (k ℓ : ℕ) : ℝ :=
  ((iteratedDeriv ℓ (regIntegrand k) 1) / (ℓ.factorial : ℂ)).re

/-- Explicit defining formula for `laurentCoeff`. -/
theorem laurentCoeff_def (k ℓ : ℕ) :
    laurentCoeff k ℓ = ((iteratedDeriv ℓ (regIntegrand k) 1) / (ℓ.factorial : ℂ)).re := by
  rfl

/-- Coercing `laurentCoeff k ℓ` to `ℂ` recovers the exact `ℓ`-th Taylor coefficient of
`regIntegrand k` at `s = 1`. -/
theorem ofReal_laurentCoeff (k ℓ : ℕ) :
    (laurentCoeff k ℓ : ℂ) = iteratedDeriv ℓ (regIntegrand k) 1 / (ℓ.factorial : ℂ) := by
  rw [laurentCoeff_def]
  apply Complex.ext
  · simp
  · simp only [ofReal_im]
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, mul_comm,
      Complex.im_ofReal_mul, iteratedDeriv_regIntegrand_one_im, mul_zero]

/-- On any small circle `C(1, r)` (`0 < r < 1`) enclosing no zeros of `riemannZeta₁`, the
`ℓ`-th circle Laurent coefficient of `regIntegrand k` equals `laurentCoeff k ℓ`. -/
theorem circleLaurentCoeff_regIntegrand_eq {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hζ : ∀ s ∈ closedBall (1 : ℂ) r, riemannZeta₁ s ≠ 0) (k ℓ : ℕ) :
    TauCeti.circleLaurentCoeff (regIntegrand k) 1 r (ℓ : ℤ) = (laurentCoeff k ℓ : ℂ) := by
  obtain ⟨R, hrR, hR1, hζR⟩ := exists_open_ball_of_closedBall_ne_zero hr hr1 hζ
  have hdiff : DifferentiableOn ℂ (regIntegrand k) (closedBall (1 : ℂ) r) :=
    (differentiableOn_regIntegrand isOpen_ball (fun _ hs ↦ ne_zero_of_mem_ball_one hR1 hs)
      hζR k).mono (closedBall_subset_ball hrR)
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr ℓ
  rw [TauCeti.circleLaurentCoeff_def, ofReal_laurentCoeff]
  have hcongr : (∮ z in C(1, r), (z - 1) ^ (-(ℓ : ℤ) - 1) • regIntegrand k z) =
      ∮ z in C(1, r), (1 / (z - 1) ^ (ℓ + 1)) • regIntegrand k z :=
    circleIntegral.integral_congr hr.le fun _ _ ↦ by
      simp only [smul_eq_mul, one_div, show -(ℓ : ℤ) - 1 = -((ℓ + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
  rw [hcongr, hcauchy, smul_eq_mul, smul_eq_mul]
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp [hpi]

/-- On any small circle `C(1, r)` (`0 < r < 1`) enclosing no zeros of `riemannZeta₁`, the
`(-(k : ℤ) - 3 + ℓ)`-th circle Laurent coefficient of `laurentIntegrand k` equals
`laurentCoeff k ℓ`. -/
theorem circleLaurentCoeff_laurentIntegrand_eq {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (hζ : ∀ s ∈ closedBall (1 : ℂ) r, riemannZeta₁ s ≠ 0) (ℓ : ℕ) :
    TauCeti.circleLaurentCoeff (laurentIntegrand k) 1 r (-(k : ℤ) - 3 + ℓ) =
      (laurentCoeff k ℓ : ℂ) := by
  rw [← circleLaurentCoeff_regIntegrand_eq hr hr1 hζ k ℓ]
  have hcongr : EqOn (laurentIntegrand k)
      (fun s ↦ (s - 1) ^ (-(k + 3 : ℤ)) • regIntegrand k s) (sphere (1 : ℂ) r) := fun s hs ↦ by
    have hs1 : s ≠ 1 := ne_of_mem_sphere hs hr.ne'
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only
    rw [smul_eq_mul, regIntegrand_eq_mul_laurentIntegrand_of_ne hk hs1
      (hζ s (sphere_subset_closedBall hs)), ← mul_assoc,
      show (s - 1) ^ (k + 3) = (s - 1) ^ ((k + 3 : ℕ) : ℤ) from (zpow_natCast _ _).symm,
      ← zpow_add₀ hs1', show -((k : ℤ) + 3) + ((k + 3 : ℕ) : ℤ) = 0 by omega, zpow_zero, one_mul]
  rw [TauCeti.circleLaurentCoeff_congr hr.le hcongr,
    TauCeti.circleLaurentCoeff_sub_zpow_smul_apply]
  congr 1; omega

/-- Convergent Laurent series expansion of `laurentIntegrand k` around `s = 1` on any punctured
disk `0 < ‖s - 1‖ < r₀` (`r₀ ≤ 1`) containing no zeros of `riemannZeta₁`. -/
theorem hasSum_laurentIntegrand {k : ℕ} (hk : 1 ≤ k) {r₀ : ℝ} (hr₀1 : r₀ ≤ 1)
    (hζ : ∀ z ∈ ball (1 : ℂ) r₀, riemannZeta₁ z ≠ 0) {s : ℂ} (hs0 : 0 < ‖s - 1‖)
    (hs : ‖s - 1‖ < r₀) :
    HasSum (fun ℓ : ℕ ↦ (laurentCoeff k ℓ : ℂ) * (s - 1) ^ (-(k : ℤ) - 3 + ℓ))
      (laurentIntegrand k s) := by
  let ρ : ℝ := (‖s - 1‖ + r₀) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hsρ : ‖s - 1‖ < ρ := by dsimp [ρ]; linarith
  have hρr₀ : ρ < r₀ := by dsimp [ρ]; linarith
  have hdiff : DifferentiableOn ℂ (regIntegrand k) (closedBall (1 : ℂ) ρ) :=
    (differentiableOn_regIntegrand isOpen_ball (fun _ hz ↦ ne_zero_of_mem_ball_one hr₀1 hz)
      hζ k).mono (closedBall_subset_ball hρr₀)
  have hs_ball : s ∈ ball (1 : ℂ) ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hsρ
  have hsum_reg : HasSum (fun ℓ : ℕ ↦ (s - 1) ^ ℓ • (laurentCoeff k ℓ : ℂ)) (regIntegrand k s) := by
    have h1 := TauCeti.hasSum_circleLaurentCoeff_natCast
      ((hdiff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hρ_pos.le) hs_ball
    have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty hs_ball hdiff.continuousOn
      (fun _ hz ↦ (hdiff.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz.1))
    rw [hcauchy, inv_smul_smul₀ (by simp [Real.pi_ne_zero, I_ne_zero])] at h1
    refine h1.congr_fun fun ℓ ↦ ?_
    rw [circleLaurentCoeff_regIntegrand_eq hρ_pos (hρr₀.trans_le hr₀1)
      (fun _ hz ↦ hζ _ (closedBall_subset_ball hρr₀ hz)) k ℓ]
  have hs1' : s - 1 ≠ 0 := norm_pos_iff.mp hs0
  have hmul := hsum_reg.mul_left ((s - 1) ^ (-(k : ℤ) - 3))
  have htarget : (s - 1) ^ (-(k : ℤ) - 3) * regIntegrand k s = laurentIntegrand k s := by
    rw [regIntegrand_eq_mul_laurentIntegrand_of_ne hk (sub_ne_zero.mp hs1')
      (hζ s (by simpa [Metric.mem_ball, dist_eq_norm] using hs)), ← mul_assoc,
      show (s - 1) ^ (k + 3) = (s - 1) ^ ((k + 3 : ℕ) : ℤ) from (zpow_natCast _ _).symm,
      ← zpow_add₀ hs1', show -(k : ℤ) - 3 + ((k + 3 : ℕ) : ℤ) = 0 by omega, zpow_zero, one_mul]
  rw [htarget] at hmul
  exact hmul.congr_fun fun ℓ ↦ by rw [smul_eq_mul, ← zpow_natCast (s - 1) ℓ, zpow_add₀ hs1']; ring

/-! ### 3. Explicit formulas for `c_{k, 0}`, `c_{k, 1}`, `c_{k, 2}` -/

private lemma deriv_mul_at_one {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (hg : AnalyticAt ℂ g 1) :
    deriv (fun s ↦ f s * g s) 1 = deriv f 1 * g 1 + f 1 * deriv g 1 :=
  (hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv

private lemma iteratedDeriv_two_mul_at_one {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 1) (hg : AnalyticAt ℂ g 1) :
    iteratedDeriv 2 (fun s ↦ f s * g s) 1 =
      iteratedDeriv 2 f 1 * g 1 + 2 * deriv f 1 * deriv g 1 + f 1 * iteratedDeriv 2 g 1 := by
  have h := iteratedDeriv_mul (n := 2) (x := (1 : ℂ)) (hf.contDiffAt.of_le le_top)
    (hg.contDiffAt.of_le le_top)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero,
    Nat.sub_self, show 2 - 1 = 1 by rfl, iteratedDeriv_zero, iteratedDeriv_one] at h
  change iteratedDeriv 2 (f * g) 1 = _
  rw [h]; ring

private lemma deriv_pow_at_one {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 1) (hu1 : u 1 = 1) (m : ℕ) :
    deriv (fun s ↦ u s ^ m) 1 = (m : ℂ) * deriv u 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (fun s ↦ u s ^ (m + 1)) = fun s ↦ u s * u s ^ m := funext fun _ ↦ pow_succ' _ _
    have hum : AnalyticAt ℂ (fun s ↦ u s ^ m) 1 := hu.pow m
    rw [hpow, deriv_mul_at_one hu hum, ih, hu1, one_pow, mul_one, one_mul]; push_cast; ring

private lemma iteratedDeriv_two_pow_at_one {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 1) (hu1 : u 1 = 1)
    (m : ℕ) :
    iteratedDeriv 2 (fun s ↦ u s ^ m) 1 =
      (m : ℂ) * ((m : ℂ) - 1) * (deriv u 1) ^ 2 + (m : ℂ) * iteratedDeriv 2 u 1 := by
  induction m with
  | zero => simp [iteratedDeriv_succ]
  | succ m ih =>
    have hpow : (fun s ↦ u s ^ (m + 1)) = fun s ↦ u s * u s ^ m := funext fun _ ↦ pow_succ' _ _
    have hum : AnalyticAt ℂ (fun s ↦ u s ^ m) 1 := hu.pow m
    rw [hpow, iteratedDeriv_two_mul_at_one hu hum, deriv_pow_at_one hu hu1 m, ih, hu1,
      one_pow, mul_one, one_mul]; push_cast; ring

private lemma analyticAt_logDeriv_riemannZeta₁ : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 := by
  obtain ⟨r₀, hr₀, _, hζ⟩ := exists_pos_radius_riemannZeta₁_ne_zero
  have hdiff : DifferentiableOn ℂ (logDeriv riemannZeta₁) (ball (1 : ℂ) r₀) := fun s hs ↦ by
    simpa [logDeriv] using (differentiable_riemannZeta₁.deriv.differentiableAt.div
      differentiable_riemannZeta₁.differentiableAt
      (hζ s (ball_subset_closedBall hs))).differentiableWithinAt
  exact (hdiff.analyticOnNhd isOpen_ball) 1 (mem_ball_self hr₀)

private lemma deriv_logDeriv_riemannZeta₁_one :
    deriv (logDeriv riemannZeta₁) 1 =
      -2 * (Real.firstStieltjesConstant : ℂ) - (Real.eulerMascheroniConstant : ℂ) ^ 2 := by
  have h := (differentiable_riemannZeta₁.deriv.differentiableAt (x := (1 : ℂ))).hasDerivAt.div
    (differentiable_riemannZeta₁.differentiableAt (x := (1 : ℂ))).hasDerivAt (by simp)
  have heq : deriv (logDeriv riemannZeta₁) 1 =
      (deriv (deriv riemannZeta₁) 1 * riemannZeta₁ 1 -
        deriv riemannZeta₁ 1 * deriv riemannZeta₁ 1) / riemannZeta₁ 1 ^ 2 := by
    simpa [logDeriv] using h.deriv
  rw [heq, deriv_deriv_riemannZeta₁_one, deriv_riemannZeta₁_one, riemannZeta₁_one]; ring

private lemma analyticAt_sub_one : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) 1 :=
  analyticAt_id.sub analyticAt_const

private lemma deriv_sub_one_mul_at_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) :
    deriv (fun s ↦ (s - 1) * g s) 1 = g 1 := by
  rw [deriv_mul_at_one analyticAt_sub_one hg]; simp

private lemma iteratedDeriv_two_sub_one_mul_at_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) :
    iteratedDeriv 2 (fun s ↦ (s - 1) * g s) 1 = 2 * deriv g 1 := by
  rw [iteratedDeriv_two_mul_at_one analyticAt_sub_one hg]
  have hd2 : iteratedDeriv 2 (fun s : ℂ ↦ s - 1) 1 = 0 := by simp [iteratedDeriv_succ]
  simp [hd2]

private lemma deriv_sub_one_sq_mul_at_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) :
    deriv (fun s ↦ (s - 1) ^ 2 * g s) 1 = 0 := by
  have hsq : AnalyticAt ℂ (fun s : ℂ ↦ (s - 1) ^ 2) 1 := analyticAt_sub_one.pow 2
  rw [deriv_mul_at_one hsq hg]
  have hd : deriv (fun s : ℂ ↦ (s - 1) ^ 2) 1 = 0 := by simp
  simp [hd]

private lemma iteratedDeriv_two_sub_one_sq_mul_at_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) :
    iteratedDeriv 2 (fun s ↦ (s - 1) ^ 2 * g s) 1 = 2 * g 1 := by
  have hsq : AnalyticAt ℂ (fun s : ℂ ↦ (s - 1) ^ 2) 1 := analyticAt_sub_one.pow 2
  rw [iteratedDeriv_two_mul_at_one hsq hg]
  have hd1 : deriv (fun s : ℂ ↦ (s - 1) ^ 2) 1 = 0 := by simp
  have hd2 : iteratedDeriv 2 (fun s : ℂ ↦ (s - 1) ^ 2) 1 = 2 := by
    have hfn : deriv (fun s : ℂ ↦ (s - 1) ^ 2) = fun s : ℂ ↦ 2 * (s - 1) :=
      funext fun _ ↦ by simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfn]; simp
  simp [hd1, hd2]

private lemma iteratedDeriv_two_inv_one : iteratedDeriv 2 (fun s : ℂ ↦ s⁻¹) 1 = 2 := by
  have hfn : deriv (fun s : ℂ ↦ s⁻¹) = fun s : ℂ ↦ -(s ^ 2)⁻¹ := funext fun _ ↦ by simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn]; simp

private lemma iteratedDeriv_two_add_at_one {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 1) (hg : AnalyticAt ℂ g 1) :
    iteratedDeriv 2 (fun s ↦ f s + g s) 1 = iteratedDeriv 2 f 1 + iteratedDeriv 2 g 1 :=
  iteratedDeriv_add (n := 2) (x := (1 : ℂ)) (hf.contDiffAt.of_le le_top)
    (hg.contDiffAt.of_le le_top)

private lemma iteratedDeriv_two_const_add_at_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) (c : ℂ) :
    iteratedDeriv 2 (fun s ↦ c + g s) 1 = iteratedDeriv 2 g 1 := by
  rw [iteratedDeriv_two_add_at_one analyticAt_const hg, iteratedDeriv_const]; simp

private lemma iteratedDeriv_two_const_sub_at_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) (c : ℂ) :
    iteratedDeriv 2 (fun s ↦ c - g s) 1 = -iteratedDeriv 2 g 1 := by
  have hfn : (fun s ↦ c - g s) = fun s ↦ c + (-g s) := funext fun _ ↦ sub_eq_add_neg _ _
  have hneg : AnalyticAt ℂ (fun s ↦ -g s) 1 := hg.neg
  rw [hfn, iteratedDeriv_two_const_add_at_one hneg c]
  exact iteratedDeriv_neg 2 g 1

private lemma deriv_and_iteratedDeriv_two_regIntegrand_one {k : ℕ} (hk : 1 ≤ k) :
    deriv (regIntegrand k) 1 =
        ((-1 - ((k : ℝ) - 3) * Real.eulerMascheroniConstant : ℝ) : ℂ) ∧
      iteratedDeriv 2 (regIntegrand k) 1 =
        2 * ((1 + ((k : ℝ) - 3) * Real.eulerMascheroniConstant +
          (1 / 2) * ((k : ℝ) - 1) * ((k : ℝ) - 4) * Real.eulerMascheroniConstant ^ 2 +
          2 * ((k : ℝ) - 3) * Real.firstStieltjesConstant : ℝ) : ℂ) := by
  let γ₀ : ℂ := (Real.eulerMascheroniConstant : ℂ)
  let γ₁ : ℂ := (Real.firstStieltjesConstant : ℂ)
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 := analyticAt_logDeriv_riemannZeta₁
  have hdlog : AnalyticAt ℂ (deriv (logDeriv riemannZeta₁)) 1 := hlog.deriv
  have hζ₁ : AnalyticAt ℂ riemannZeta₁ 1 :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ) 1 trivial
  let fA : ℂ → ℂ := fun s ↦ 1 + (s - 1) ^ 2 * deriv (logDeriv riemannZeta₁) s
  let u : ℂ → ℂ := fun s ↦ 1 - (s - 1) * logDeriv riemannZeta₁ s
  let fB : ℂ → ℂ := fun s ↦ u s ^ (k - 1)
  let fC : ℂ → ℂ := fun s ↦ riemannZeta₁ s ^ 2
  let fD : ℂ → ℂ := fun s ↦ s⁻¹
  have hfA : AnalyticAt ℂ fA 1 := analyticAt_const.add ((analyticAt_sub_one.pow 2).mul hdlog)
  have hu : AnalyticAt ℂ u 1 := analyticAt_const.sub (analyticAt_sub_one.mul hlog)
  have hfB : AnalyticAt ℂ fB 1 := hu.pow (k - 1)
  have hfC : AnalyticAt ℂ fC 1 := hζ₁.pow 2
  have hfD : AnalyticAt ℂ fD 1 := analyticAt_id.inv one_ne_zero
  have hfAB : AnalyticAt ℂ (fun s ↦ fA s * fB s) 1 := hfA.mul hfB
  have hfABC : AnalyticAt ℂ (fun s ↦ (fA s * fB s) * fC s) 1 := hfAB.mul hfC
  have hu1 : u 1 = 1 := by simp [u]
  have hdA : deriv fA 1 = 0 := by
    simp only [fA, deriv_const_add']; exact deriv_sub_one_sq_mul_at_one hdlog
  have hddA : iteratedDeriv 2 fA 1 = 2 * (-2 * γ₁ - γ₀ ^ 2) := by
    have hsq : AnalyticAt ℂ (fun s ↦ (s - 1) ^ 2 * deriv (logDeriv riemannZeta₁) s) 1 :=
      (analyticAt_sub_one.pow 2).mul hdlog
    rw [iteratedDeriv_two_const_add_at_one hsq 1,
      iteratedDeriv_two_sub_one_sq_mul_at_one hdlog, deriv_logDeriv_riemannZeta₁_one]
  have hdu : deriv u 1 = -γ₀ := by
    simp only [u, deriv_const_sub]
    rw [deriv_sub_one_mul_at_one hlog, logDeriv_apply, deriv_riemannZeta₁_one,
      riemannZeta₁_one, div_one]
  have hddu : iteratedDeriv 2 u 1 = -2 * (-2 * γ₁ - γ₀ ^ 2) := by
    have hlin : AnalyticAt ℂ (fun s ↦ (s - 1) * logDeriv riemannZeta₁ s) 1 :=
      analyticAt_sub_one.mul hlog
    rw [iteratedDeriv_two_const_sub_at_one hlin 1,
      iteratedDeriv_two_sub_one_mul_at_one hlog, deriv_logDeriv_riemannZeta₁_one]; ring
  have hdB : deriv fB 1 = -(((k - 1 : ℕ) : ℂ) * γ₀) := by
    rw [deriv_pow_at_one hu hu1 (k - 1), hdu]; ring
  have hddB : iteratedDeriv 2 fB 1 =
      ((k - 1 : ℕ) : ℂ) * (((k - 1 : ℕ) : ℂ) - 1) * γ₀ ^ 2 +
        ((k - 1 : ℕ) : ℂ) * (-2 * (-2 * γ₁ - γ₀ ^ 2)) := by
    rw [iteratedDeriv_two_pow_at_one hu hu1 (k - 1), hdu, hddu]; ring
  have hdC : deriv fC 1 = 2 * γ₀ := by
    rw [deriv_pow_at_one hζ₁ riemannZeta₁_one 2, deriv_riemannZeta₁_one]; norm_num; rfl
  have hddC : iteratedDeriv 2 fC 1 = 2 * γ₀ ^ 2 - 4 * γ₁ := by
    rw [iteratedDeriv_two_pow_at_one hζ₁ riemannZeta₁_one 2, deriv_riemannZeta₁_one,
      iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_riemannZeta₁_one]
    simp only [γ₀, γ₁]; norm_num; ring
  have hreg : regIntegrand k = fun s ↦ ((fA s * fB s) * fC s) * fD s :=
    funext fun _ ↦ by simp only [regIntegrand_def, fA, fB, u, fC, fD, div_eq_mul_inv]
  have hk_cast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [hreg, deriv_mul_at_one hfABC hfD, deriv_mul_at_one hfAB hfC, deriv_mul_at_one hfA hfB,
      hdA, hdB, hdC, show deriv fD 1 = -1 by simp [fD], hk_cast]
    simp only [fA, fB, fC, fD, hu1, riemannZeta₁_one, sub_self, zero_pow two_ne_zero, zero_mul,
      add_zero, one_pow, inv_one]; push_cast; ring
  · rw [hreg, iteratedDeriv_two_mul_at_one hfABC hfD, iteratedDeriv_two_mul_at_one hfAB hfC,
      iteratedDeriv_two_mul_at_one hfA hfB, deriv_mul_at_one hfAB hfC, deriv_mul_at_one hfA hfB,
      hdA, hddA, hdB, hddB, hdC, hddC, show deriv fD 1 = -1 by simp [fD],
      iteratedDeriv_two_inv_one, hk_cast]
    simp only [fA, fB, fC, fD, hu1, riemannZeta₁_one, sub_self, zero_pow two_ne_zero, zero_mul,
      add_zero, one_pow, inv_one]; push_cast; ring

/-- The leading Laurent coefficient satisfies `c_{k, 0} = 1` for every `k : ℕ`. -/
@[simp]
theorem laurentCoeff_zero (k : ℕ) : laurentCoeff k 0 = 1 := by
  simp [laurentCoeff_def, regIntegrand_def, riemannZeta₁_one]

/-- The subleading Laurent coefficient satisfies `c_{k, 1} = -1 - (k - 3) * γ₀` for `1 ≤ k`. -/
theorem laurentCoeff_one {k : ℕ} (hk : 1 ≤ k) :
    laurentCoeff k 1 = -1 - ((k : ℝ) - 3) * Real.eulerMascheroniConstant := by
  rw [laurentCoeff_def, iteratedDeriv_one, (deriv_and_iteratedDeriv_two_regIntegrand_one hk).1]
  simp

/-- The third Laurent coefficient satisfies
`c_{k, 2} = 1 + (k - 3) * γ₀ + (1/2) * (k - 1) * (k - 4) * γ₀^2 + 2 * (k - 3) * γ₁` for `1 ≤ k`. -/
theorem laurentCoeff_two {k : ℕ} (hk : 1 ≤ k) :
    laurentCoeff k 2 =
      1 + ((k : ℝ) - 3) * Real.eulerMascheroniConstant +
        (1 / 2) * ((k : ℝ) - 1) * ((k : ℝ) - 4) * Real.eulerMascheroniConstant ^ 2 +
        2 * ((k : ℝ) - 3) * Real.firstStieltjesConstant := by
  rw [laurentCoeff_def, (deriv_and_iteratedDeriv_two_regIntegrand_one hk).2, Nat.factorial_two,
    Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, ofReal_re]

/-! ### 4. Residue evaluations at `s = 1` -/

private lemma differentiable_cpow_of_pos {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) := fun _ ↦ by
  have hfn : (fun z : ℂ ↦ (x : ℂ) ^ z) = fun z : ℂ ↦ Complex.exp ((Real.log x : ℂ) * z) :=
    funext fun _ ↦ by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, mul_comm]
  rw [hfn]
  exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableAt

private lemma iteratedDeriv_cpow_one {x : ℝ} (hx : 0 < x) (m : ℕ) :
    iteratedDeriv m (fun s : ℂ ↦ (x : ℂ) ^ s) 1 = ((Real.log x : ℂ) ^ m) * (x : ℂ) := by
  have hfn : (fun s : ℂ ↦ (x : ℂ) ^ s) = fun s : ℂ ↦ Complex.exp ((Real.log x : ℂ) * s) :=
    funext fun _ ↦ by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, mul_comm]
  rw [hfn, iteratedDeriv_comp_const_mul Complex.contDiff_exp (Real.log x : ℂ),
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  dsimp only
  rw [mul_one, ← ofReal_exp, Real.exp_log hx]

private lemma two_pi_I_inv_mul_circleIntegral_div_pow {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hf : DifferentiableOn ℂ f (closedBall (1 : ℂ) r)) :
    (2 * (π : ℂ) * I)⁻¹ * ∮ s in C(1, r), (1 / (s - 1) ^ (n + 1)) • f s =
      iteratedDeriv n f 1 / (n.factorial : ℂ) := by
  rw [hf.circleIntegral_one_div_sub_center_pow_smul hr n, smul_eq_mul]
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp [hpi]

/-- Residue evaluation at `s = 1` for `laurentIntegrand k s * x ^ s` (`1 ≤ k`, `x > 0`),
on any circle `C(1, r)` (`0 < r < 1`) enclosing no zeros of `riemannZeta₁`. -/
theorem circleIntegral_laurentIntegrand_mul_cpow {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hζ : ∀ s ∈ closedBall (1 : ℂ) r, riemannZeta₁ s ≠ 0) :
    (2 * (π : ℂ) * I)⁻¹ * ∮ s in C(1, r), laurentIntegrand k s * (x : ℂ) ^ s =
      ((x * ∑ j ∈ Finset.range (k + 3),
        laurentCoeff k j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j) : ℝ) : ℂ) := by
  obtain ⟨R, hrR, hR1, hζR⟩ := exists_open_ball_of_closedBall_ne_zero hr hr1 hζ
  have hcpow_diff := differentiable_cpow_of_pos hx
  have hf_diff : DifferentiableOn ℂ (fun s ↦ regIntegrand k s * (x : ℂ) ^ s)
      (closedBall (1 : ℂ) r) :=
    ((differentiableOn_regIntegrand isOpen_ball (fun _ hs ↦ ne_zero_of_mem_ball_one hR1 hs)
      hζR k).mono (closedBall_subset_ball hrR)).mul hcpow_diff.differentiableOn
  have hcongr : (∮ s in C(1, r), laurentIntegrand k s * (x : ℂ) ^ s) =
      ∮ s in C(1, r), (1 / (s - 1) ^ ((k + 2) + 1)) • (regIntegrand k s * (x : ℂ) ^ s) :=
    circleIntegral.integral_congr hr.le fun s hs ↦ by
      have hs1 : s ≠ 1 := ne_of_mem_sphere hs hr.ne'
      rw [smul_eq_mul, regIntegrand_eq_mul_laurentIntegrand_of_ne hk hs1
        (hζ s (sphere_subset_closedBall hs))]
      field_simp [sub_ne_zero.mpr hs1]
  rw [hcongr, two_pi_I_inv_mul_circleIntegral_div_pow hr (k + 2) hf_diff]
  have hcpow_an : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 1 :=
    (hcpow_diff.differentiableOn.analyticOnNhd isOpen_univ) 1 trivial
  have hleib := iteratedDeriv_mul (n := k + 2) (x := (1 : ℂ))
    ((analyticAt_regIntegrand k).contDiffAt.of_le le_top) (hcpow_an.contDiffAt.of_le le_top)
  change iteratedDeriv (k + 2) (regIntegrand k * (fun s : ℂ ↦ (x : ℂ) ^ s)) 1 /
    ((k + 2).factorial : ℂ) = _
  rw [hleib, Finset.sum_div]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcoeff : iteratedDeriv j (regIntegrand k) 1 =
      (laurentCoeff k j : ℂ) * (j.factorial : ℂ) := by
    rw [ofReal_laurentCoeff, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  have hchoose : ((Nat.choose (k + 2) j : ℕ) : ℂ) * (j.factorial : ℂ) *
      ((k + 2 - j).factorial : ℂ) = ((k + 2).factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  rw [iteratedDeriv_cpow_one hx (k + 2 - j), hcoeff]
  have hf1 : ((k + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((k + 2 - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf1, hf2]
  linear_combination ((laurentCoeff k j : ℂ) * (Real.log x : ℂ) ^ (k + 2 - j) * (x : ℂ)) * hchoose

/-- Residue evaluation at `s = 1` for the `J_0` Perron integrand
`(ζ'/ζ)(s) * ζ(s)^2 * x^s / s` (`x > 0`) on any circle `C(1, r)` with `0 < r < 1`. -/
theorem circleIntegral_J0_integrand_mul_cpow {x : ℝ} (hx : 0 < x) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    (2 * (π : ℂ) * I)⁻¹ *
        ∮ s in C(1, r), logDeriv riemannZeta s * riemannZeta s ^ 2 * (x : ℂ) ^ s / s =
      ((x * (-(1 / 2) * (Real.log x) ^ 2 + (1 - Real.eulerMascheroniConstant) * Real.log x +
        (-1 + Real.eulerMascheroniConstant)) : ℝ) : ℂ) := by
  let num : ℂ → ℂ := fun s ↦
    -riemannZeta₁ s ^ 2 + (s - 1) * (riemannZeta₁ s * deriv riemannZeta₁ s)
  let j0Reg : ℂ → ℂ := fun s ↦ num s * s⁻¹
  have hcpow_diff := differentiable_cpow_of_pos hx
  have hnum_diff : Differentiable ℂ num :=
    (differentiable_riemannZeta₁.pow 2).neg.add
      ((differentiable_id.sub_const 1).mul
        (differentiable_riemannZeta₁.mul differentiable_riemannZeta₁.deriv))
  have hj0_diff : DifferentiableOn ℂ j0Reg (closedBall (1 : ℂ) r) :=
    hnum_diff.differentiableOn.mul (differentiableOn_id.inv fun _ hs hs0 ↦ by
      have hle : ‖(0 : ℂ) - 1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm, hs0] using hs
      simp only [zero_sub, norm_neg, norm_one] at hle; linarith)
  have hcongr : (∮ s in C(1, r), logDeriv riemannZeta s * riemannZeta s ^ 2 * (x : ℂ) ^ s / s) =
      ∮ s in C(1, r), (1 / (s - 1) ^ (2 + 1)) • (j0Reg s * (x : ℂ) ^ s) :=
    circleIntegral.integral_congr hr.le fun s hs ↦ by
      have hs1 : s ≠ 1 := ne_of_mem_sphere hs hr.ne'
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hprod : logDeriv riemannZeta s * riemannZeta s ^ 2 =
          deriv riemannZeta s * riemannZeta s := by
        simp only [logDeriv_apply]
        by_cases hζ0 : riemannZeta s = 0
        · simp [hζ0]
        · field_simp [hζ0]
      rw [hprod, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
      simp only [smul_eq_mul, j0Reg, num]; field_simp [hs1']; ring
  have hf_diff : DifferentiableOn ℂ (fun s ↦ j0Reg s * (x : ℂ) ^ s) (closedBall (1 : ℂ) r) :=
    hj0_diff.mul hcpow_diff.differentiableOn
  rw [hcongr, two_pi_I_inv_mul_circleIntegral_div_pow hr 2 hf_diff]
  have hζ₁_an : AnalyticAt ℂ riemannZeta₁ 1 :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ) 1 trivial
  have hnum_an : AnalyticAt ℂ num 1 :=
    (hnum_diff.differentiableOn.analyticOnNhd isOpen_univ) 1 trivial
  have hinv_an : AnalyticAt ℂ (fun s : ℂ ↦ s⁻¹) 1 := analyticAt_id.inv one_ne_zero
  have hj0_an : AnalyticAt ℂ j0Reg 1 := hnum_an.mul hinv_an
  have hcpow_an : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 1 :=
    (hcpow_diff.differentiableOn.analyticOnNhd isOpen_univ) 1 trivial
  have hprod_an : AnalyticAt ℂ (fun s ↦ riemannZeta₁ s * deriv riemannZeta₁ s) 1 :=
    hζ₁_an.mul hζ₁_an.deriv
  have hneg_sq_an : AnalyticAt ℂ (fun s ↦ -(riemannZeta₁ s ^ 2)) 1 := (hζ₁_an.pow 2).neg
  have hlin_an : AnalyticAt ℂ (fun s ↦ (s - 1) * (riemannZeta₁ s * deriv riemannZeta₁ s)) 1 :=
    analyticAt_sub_one.mul hprod_an
  have hnum1 : num 1 = -1 := by simp [num, riemannZeta₁_one]
  have hdnum : deriv num 1 = -(Real.eulerMascheroniConstant : ℂ) := by
    have hadd : deriv num 1 = deriv (fun s ↦ -(riemannZeta₁ s ^ 2)) 1 +
        deriv (fun s ↦ (s - 1) * (riemannZeta₁ s * deriv riemannZeta₁ s)) 1 :=
      deriv_add hneg_sq_an.differentiableAt hlin_an.differentiableAt
    have hneg : deriv (fun s ↦ -(riemannZeta₁ s ^ 2)) 1 = -deriv (fun s ↦ riemannZeta₁ s ^ 2) 1 :=
      deriv.neg
    rw [hadd, hneg, deriv_pow_at_one hζ₁_an riemannZeta₁_one 2,
      deriv_sub_one_mul_at_one hprod_an, riemannZeta₁_one, deriv_riemannZeta₁_one]
    norm_num; ring
  have hddnum : iteratedDeriv 2 num 1 = 0 := by
    have hneg2 : iteratedDeriv 2 (fun s ↦ -(riemannZeta₁ s ^ 2)) 1 =
        -iteratedDeriv 2 (fun s ↦ riemannZeta₁ s ^ 2) 1 :=
      iteratedDeriv_neg 2 (fun s ↦ riemannZeta₁ s ^ 2) 1
    rw [iteratedDeriv_two_add_at_one hneg_sq_an hlin_an, hneg2,
      iteratedDeriv_two_pow_at_one hζ₁_an riemannZeta₁_one 2,
      iteratedDeriv_two_sub_one_mul_at_one hprod_an, deriv_mul_at_one hζ₁_an hζ₁_an.deriv,
      iteratedDeriv_succ, iteratedDeriv_one, riemannZeta₁_one]
    norm_num; ring
  have hdj0 : deriv j0Reg 1 = 1 - (Real.eulerMascheroniConstant : ℂ) := by
    rw [deriv_mul_at_one hnum_an hinv_an, hnum1, hdnum, show deriv (fun s : ℂ ↦ s⁻¹) 1 = -1 by simp]
    simp; ring
  have hddj0 : iteratedDeriv 2 j0Reg 1 = 2 * (-1 + (Real.eulerMascheroniConstant : ℂ)) := by
    rw [iteratedDeriv_two_mul_at_one hnum_an hinv_an, hnum1, hdnum, hddnum,
      show deriv (fun s : ℂ ↦ s⁻¹) 1 = -1 by simp, iteratedDeriv_two_inv_one]
    simp; ring
  rw [iteratedDeriv_two_mul_at_one hj0_an hcpow_an, show j0Reg 1 = -1 by simp [j0Reg, hnum1],
    hdj0, hddj0, cpow_one,
    show deriv (fun s : ℂ ↦ (x : ℂ) ^ s) 1 = (Real.log x : ℂ) * (x : ℂ) by
      simpa [iteratedDeriv_one] using iteratedDeriv_cpow_one hx 1,
    iteratedDeriv_cpow_one hx 2, Nat.factorial_two]
  push_cast; ring

/-! ### 5. Cauchy growth bounds, `betaCoeff`, `alphaCoeff`, closed forms, and factorial growth -/

/-- Uniform Cauchy growth bound on the Laurent coefficients `c_{k, ℓ}`: there exist constants
`C₀, M, r₀ > 0` such that `|c_{k, ℓ}| ≤ C₀ * M ^ (k - 1) * r₀⁻¹ ^ ℓ` for all `k ≥ 1` and `ℓ`. -/
theorem exists_abs_laurentCoeff_le :
    ∃ C₀ M r₀ : ℝ, 0 < C₀ ∧ 0 < M ∧ 0 < r₀ ∧
      ∀ k, 1 ≤ k → ∀ ℓ, |laurentCoeff k ℓ| ≤ C₀ * M ^ (k - 1) * r₀⁻¹ ^ ℓ := by
  obtain ⟨r₀, hr₀, hr₀1, hζ⟩ := exists_pos_radius_riemannZeta₁_ne_zero
  obtain ⟨R, hr₀R, hR1, hζR⟩ := exists_open_ball_of_closedBall_ne_zero hr₀ hr₀1 hζ
  have hlog_diff : DifferentiableOn ℂ (logDeriv riemannZeta₁) (ball (1 : ℂ) R) := fun s hs ↦ by
    simpa [logDeriv] using (differentiable_riemannZeta₁.deriv.differentiableAt.div
      differentiable_riemannZeta₁.differentiableAt (hζR s hs)).differentiableWithinAt
  let fBase : ℂ → ℂ := fun s ↦
    (1 + (s - 1) ^ 2 * deriv (logDeriv riemannZeta₁) s) * riemannZeta₁ s ^ 2 / s
  let fStep : ℂ → ℂ := fun s ↦ 1 - (s - 1) * logDeriv riemannZeta₁ s
  have hfBase_cont : ContinuousOn fBase (closedBall (1 : ℂ) r₀) :=
    ((((((differentiableOn_const 1).add (((differentiableOn_id.sub_const 1).pow 2).mul
      (hlog_diff.deriv isOpen_ball))).mul (differentiable_riemannZeta₁.differentiableOn.pow 2)).div
      differentiableOn_id fun _ hs ↦ ne_zero_of_mem_ball_one hR1 hs).mono
      (closedBall_subset_ball hr₀R)).continuousOn)
  have hfStep_cont : ContinuousOn fStep (closedBall (1 : ℂ) r₀) :=
    (((differentiableOn_const 1).sub ((differentiableOn_id.sub_const 1).mul hlog_diff)).mono
      (closedBall_subset_ball hr₀R)).continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (1 : ℂ) r₀).exists_bound_of_continuousOn hfBase_cont
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (1 : ℂ) r₀).exists_bound_of_continuousOn hfStep_cont
  let C₀ : ℝ := max C₁ 1
  let M : ℝ := max M₁ 1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₀, M, r₀, hC₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hr₀, fun k _ ℓ ↦ ?_⟩
  have hdiff_k : DifferentiableOn ℂ (regIntegrand k) (closedBall (1 : ℂ) r₀) :=
    (differentiableOn_regIntegrand isOpen_ball (fun _ hs ↦ ne_zero_of_mem_ball_one hR1 hs)
      hζR k).mono (closedBall_subset_ball hr₀R)
  have hbound : ∀ z ∈ sphere (1 : ℂ) r₀, ‖regIntegrand k z‖ ≤ C₀ * M ^ (k - 1) := fun z hz ↦ by
    have hz' : z ∈ closedBall (1 : ℂ) r₀ := sphere_subset_closedBall hz
    have hsplit : regIntegrand k z = fBase z * fStep z ^ (k - 1) := by
      simp only [regIntegrand_def, fBase, fStep]; ring
    rw [hsplit, norm_mul, norm_pow]
    exact mul_le_mul ((hC₁ z hz').trans (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg _) ((hM₁ z hz').trans (le_max_left _ _)) _)
      (pow_nonneg (norm_nonneg _) _) hC₀.le
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le ℓ hr₀
    ((hdiff_k.mono closure_ball_subset_closedBall).diffContOnCl) hbound
  have hnorm : |laurentCoeff k ℓ| = ‖iteratedDeriv ℓ (regIntegrand k) 1‖ / (ℓ.factorial : ℝ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_laurentCoeff, norm_div,
      Complex.norm_natCast]
  rw [hnorm, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))]
  calc ‖iteratedDeriv ℓ (regIntegrand k) 1‖
      ≤ (ℓ.factorial : ℝ) * (C₀ * M ^ (k - 1)) / r₀ ^ ℓ := hcauchy
    _ = C₀ * M ^ (k - 1) / r₀ ^ ℓ * (ℓ.factorial : ℝ) := by ring

/-- The asymptotic expansion coefficient `β_{k, n}` of `J_k` multiplying `L ^ (-n)` for `n ≥ -2`,
extended by `0` for `n < -2`. -/
noncomputable def betaCoeff (k : ℕ) (n : ℤ) : ℝ :=
  if n = -2 then 2 ^ k / ((k + 2).factorial : ℝ)
  else if n = -1 then
    2 ^ k / ((k + 2).factorial : ℝ) *
      (-2 - ((k : ℝ) + 2) * ((k : ℝ) - 3) * Real.eulerMascheroniConstant)
  else if n = 0 then
    2 ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1) * laurentCoeff k 2 -
      (k : ℝ) * laurentCoeff k 0 + (k : ℝ) * ((k : ℝ) + 2) * laurentCoeff k 1) /
      ((k + 2).factorial : ℝ)
  else if 1 ≤ n then
    let m := n.toNat
    (if m ≤ k then 2 ^ k * laurentCoeff k (m + 2) / ((k - m).factorial : ℝ) else 0) +
      (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
        ∑ j ∈ Finset.range (min k (m - 1) + 1), (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)
  else 0

/-- Explicit defining formula for `betaCoeff`. -/
theorem betaCoeff_def (k : ℕ) (n : ℤ) :
    betaCoeff k n =
      if n = -2 then 2 ^ k / ((k + 2).factorial : ℝ)
      else if n = -1 then
        2 ^ k / ((k + 2).factorial : ℝ) *
          (-2 - ((k : ℝ) + 2) * ((k : ℝ) - 3) * Real.eulerMascheroniConstant)
      else if n = 0 then
        2 ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1) * laurentCoeff k 2 -
          (k : ℝ) * laurentCoeff k 0 + (k : ℝ) * ((k : ℝ) + 2) * laurentCoeff k 1) /
          ((k + 2).factorial : ℝ)
      else if 1 ≤ n then
        let m := n.toNat
        (if m ≤ k then 2 ^ k * laurentCoeff k (m + 2) / ((k - m).factorial : ℝ) else 0) +
          (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
            ∑ j ∈ Finset.range (min k (m - 1) + 1), (Nat.choose k j : ℝ) * laurentCoeff k (j + 2)
      else 0 := by rfl

/-- Leading coefficient `β_{k, -2} = 2^k / (k + 2)!`. -/
@[simp]
theorem betaCoeff_neg_two (k : ℕ) : betaCoeff k (-2) = 2 ^ k / ((k + 2).factorial : ℝ) := by
  simp [betaCoeff_def]

/-- Subleading coefficient `β_{k, -1} = 2^k / (k + 2)! * (-2 - (k + 2)(k - 3)γ₀)`. -/
@[simp]
theorem betaCoeff_neg_one (k : ℕ) :
    betaCoeff k (-1) = 2 ^ k / ((k + 2).factorial : ℝ) *
      (-2 - ((k : ℝ) + 2) * ((k : ℝ) - 3) * Real.eulerMascheroniConstant) := by
  simp [betaCoeff_def]

/-- Expression of `β_{k, -1}` in terms of `c_{k, 0}` and `c_{k, 1}` for `1 ≤ k`. -/
theorem betaCoeff_neg_one_eq_laurentCoeff {k : ℕ} (hk : 1 ≤ k) :
    betaCoeff k (-1) = 2 ^ k * laurentCoeff k 1 / ((k + 1).factorial : ℝ) +
      (k : ℝ) * 2 ^ k * laurentCoeff k 0 / ((k + 2).factorial : ℝ) := by
  rw [betaCoeff_neg_one, laurentCoeff_zero, laurentCoeff_one hk, Nat.factorial_succ (k + 1)]
  push_cast
  have h1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h1, h2]; ring

/-- Constant-term coefficient `β_{k, 0}`. -/
@[simp]
theorem betaCoeff_zero (k : ℕ) :
    betaCoeff k 0 = 2 ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1) * laurentCoeff k 2 -
      (k : ℝ) * laurentCoeff k 0 + (k : ℝ) * ((k : ℝ) + 2) * laurentCoeff k 1) /
      ((k + 2).factorial : ℝ) := by
  simp [betaCoeff_def]

/-- Positive-index formula for `β_{k, m}` (`1 ≤ m`). -/
theorem betaCoeff_pos {k m : ℕ} (hm : 1 ≤ m) :
    betaCoeff k (m : ℤ) =
      (if m ≤ k then 2 ^ k * laurentCoeff k (m + 2) / ((k - m).factorial : ℝ) else 0) +
        (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
          ∑ j ∈ Finset.range (min k (m - 1) + 1),
            (Nat.choose k j : ℝ) * laurentCoeff k (j + 2) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hne2 : (m : ℤ) ≠ -2 := by omega
  have hne1 : (m : ℤ) ≠ -1 := by omega
  simp [betaCoeff_def, hne2, hne1, hm0, hm1]

/-- Formula for `β_{k, n}` in the range `1 ≤ n ≤ k`. -/
theorem betaCoeff_of_le {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    betaCoeff k (n : ℤ) = 2 ^ k * laurentCoeff k (n + 2) / ((k - n).factorial : ℝ) +
      (2 ^ k * ((n - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
        ∑ j ∈ Finset.range n, (Nat.choose k j : ℝ) * laurentCoeff k (j + 2) := by
  rw [betaCoeff_pos hn, ite_eq_left hnk, show min k (n - 1) + 1 = n by omega]

/-- Formula for `β_{k, n}` in the range `k < n`. -/
theorem betaCoeff_of_lt {k n : ℕ} (hkn : k < n) :
    betaCoeff k (n : ℤ) = (2 ^ k * ((n - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * laurentCoeff k (j + 2) := by
  rw [betaCoeff_pos (by omega), ite_eq_right (not_le.mpr hkn), zero_add,
    show min k (n - 1) + 1 = k + 1 by omega]

/-- For `n < -2`, `betaCoeff k n = 0`. -/
theorem betaCoeff_of_lt_neg_two {k : ℕ} {n : ℤ} (hn : n < -2) : betaCoeff k n = 0 := by
  have h1 : n ≠ -2 := by omega
  have h2 : n ≠ -1 := by omega
  have h3 : n ≠ 0 := by omega
  have h4 : ¬ (1 : ℤ) ≤ n := by omega
  simp [betaCoeff_def, h1, h2, h3, h4]

/-- The asymptotic expansion coefficient `α_n = ∑_{k=1}^∞ 2 β_{k, n}` multiplying `L ^ (-n)` in
the full second-moment asymptotic expansion. -/
noncomputable def alphaCoeff (n : ℤ) : ℝ := ∑' k : ℕ, 2 * betaCoeff (k + 1) n

/-- Explicit defining series for `alphaCoeff`. -/
theorem alphaCoeff_def (n : ℤ) : alphaCoeff n = ∑' k : ℕ, 2 * betaCoeff (k + 1) n := by rfl

private lemma hasSum_exp_div (a : ℝ) :
    HasSum (fun k : ℕ ↦ a ^ k / (k.factorial : ℝ)) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp a

private lemma hasSum_two_pow_shift (d : ℕ) :
    HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (k + d) / ((k + d).factorial : ℝ))
      (Real.exp 2 - ∑ i ∈ Finset.range d, (2 : ℝ) ^ i / (i.factorial : ℝ)) :=
  (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (2 : ℝ) ^ k / (k.factorial : ℝ)) d).mpr (hasSum_exp_div 2)

private lemma hasSum_two_pow_add_two_div_add_three_fac :
    HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) / ((k + 3).factorial : ℝ)) ((Real.exp 2 - 5) / 2) := by
  have hshift := hasSum_two_pow_shift 3
  rw [show ∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (i.factorial : ℝ) = 5 by
    norm_num [Finset.sum_range_succ, Nat.factorial]] at hshift
  exact (hshift.div_const 2).congr_fun fun _ ↦ by rw [pow_succ]; ring

private lemma hasSum_two_pow_add_two_mul_sub_two_div_add_two_fac :
    HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) * ((k : ℝ) - 2) / ((k + 2).factorial : ℝ))
      (10 - 2 * Real.exp 2) := by
  have h1 : HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp 2 - 1) := by
    simpa [Finset.sum_range_succ] using hasSum_two_pow_shift 1
  have h2 : HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp 2 - 3) := by
    simpa [Finset.sum_range_succ, Nat.factorial, show (1 : ℝ) + 2 = 3 by norm_num] using
      hasSum_two_pow_shift 2
  have hsum := (h1.mul_left 2).add (h2.mul_left (-4))
  rw [show 2 * (Real.exp 2 - 1) + -4 * (Real.exp 2 - 3) = 10 - 2 * Real.exp 2 by ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [Nat.factorial_succ (k + 1), pow_succ (2 : ℝ) (k + 1)]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)),
    (by positivity : ((k : ℝ) + 2) ≠ 0)]; ring

private lemma hasSum_two_mul_betaCoeff_neg_two :
    HasSum (fun k : ℕ ↦ 2 * betaCoeff (k + 1) (-2)) ((Real.exp 2 - 5) / 2) :=
  hasSum_two_pow_add_two_div_add_three_fac.congr_fun fun _ ↦ by
    simp [betaCoeff_neg_two, pow_succ]; ring

private lemma hasSum_two_mul_betaCoeff_neg_one :
    HasSum (fun k : ℕ ↦ 2 * betaCoeff (k + 1) (-1))
      (5 - Real.exp 2 - 10 * Real.eulerMascheroniConstant +
        2 * Real.exp 2 * Real.eulerMascheroniConstant) := by
  have hsum := (hasSum_two_pow_add_two_div_add_three_fac.mul_left (-2)).add
    (hasSum_two_pow_add_two_mul_sub_two_div_add_two_fac.mul_left (-Real.eulerMascheroniConstant))
  rw [show -2 * ((Real.exp 2 - 5) / 2) + -Real.eulerMascheroniConstant * (10 - 2 * Real.exp 2) =
      5 - Real.exp 2 - 10 * Real.eulerMascheroniConstant +
        2 * Real.exp 2 * Real.eulerMascheroniConstant by ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp only [betaCoeff_neg_one, Nat.cast_add, Nat.cast_one]
  rw [show k + 1 + 2 = k + 3 by omega, Nat.factorial_succ (k + 2), pow_succ (2 : ℝ) (k + 1)]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 2)),
    (by positivity : ((k : ℝ) + 3) ≠ 0)]; ring

private lemma hasSum_two_mul_betaCoeff_zero :
    HasSum (fun k : ℕ ↦ 2 * betaCoeff (k + 1) 0)
      (12 * Real.firstStieltjesConstant - 4 * Real.exp 2 * Real.firstStieltjesConstant - 5 +
        Real.exp 2 + 10 * Real.eulerMascheroniConstant -
        2 * Real.exp 2 * Real.eulerMascheroniConstant -
        4 * Real.eulerMascheroniConstant ^ 2) := by
  set γ₀ : ℝ := Real.eulerMascheroniConstant
  set γ₁ : ℝ := Real.firstStieltjesConstant
  have hshift1 : HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (Real.exp 2 - 1) := by simpa [Finset.sum_range_succ] using hasSum_two_pow_shift 1
  have h3a : HasSum
      (fun k : ℕ ↦ (if k = 0 then 0 else (2 : ℝ) ^ (k + 1) / ((k - 1).factorial : ℝ)) * γ₀ ^ 2)
      (4 * γ₀ ^ 2 * Real.exp 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
    exact ((hasSum_exp_div 2).mul_left (4 * γ₀ ^ 2)).congr_fun fun _ ↦ by simp [pow_add]; ring
  have h3 : HasSum
      (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * ((k : ℝ) * ((k : ℝ) - 3)) /
        ((k + 1).factorial : ℝ) * γ₀ ^ 2) (-4 * γ₀ ^ 2) := by
    have hsum := (h3a.add ((hasSum_exp_div 2).mul_left (-8 * γ₀ ^ 2))).add
      (hshift1.mul_left (4 * γ₀ ^ 2))
    rw [show 4 * γ₀ ^ 2 * Real.exp 2 + -8 * γ₀ ^ 2 * Real.exp 2 + 4 * γ₀ ^ 2 * (Real.exp 2 - 1) =
        -4 * γ₀ ^ 2 by ring] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    cases k with
    | zero => simp; ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, pow_succ (2 : ℝ) (m + 1),
        pow_succ (2 : ℝ) m]; push_cast
      have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hf, hm1, hm2]; ring
  have h4 : HasSum
      (fun k : ℕ ↦ 4 * (2 : ℝ) ^ (k + 1) * ((k : ℝ) - 2) / ((k + 1).factorial : ℝ) * γ₁)
      (12 * γ₁ - 4 * Real.exp 2 * γ₁) := by
    have hsum := ((hasSum_exp_div 2).mul_left (8 * γ₁)).add (hshift1.mul_left (-12 * γ₁))
    rw [show 8 * γ₁ * Real.exp 2 + -12 * γ₁ * (Real.exp 2 - 1) =
        12 * γ₁ - 4 * Real.exp 2 * γ₁ by ring] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    rw [Nat.factorial_succ k, pow_succ (2 : ℝ) k]; push_cast
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hf, hk1]; ring
  have htot := (((hasSum_two_pow_add_two_div_add_three_fac.mul_left 2).add
    (hasSum_two_pow_add_two_mul_sub_two_div_add_two_fac.mul_left γ₀)).add h3).add h4
  rw [show 2 * ((Real.exp 2 - 5) / 2) + γ₀ * (10 - 2 * Real.exp 2) + -4 * γ₀ ^ 2 +
      (12 * γ₁ - 4 * Real.exp 2 * γ₁) =
      12 * γ₁ - 4 * Real.exp 2 * γ₁ - 5 + Real.exp 2 + 10 * γ₀ - 2 * Real.exp 2 * γ₀ -
        4 * γ₀ ^ 2 by ring] at htot
  refine htot.congr_fun fun k ↦ ?_
  simp only [betaCoeff_zero, laurentCoeff_zero, laurentCoeff_one (Nat.succ_pos k),
    laurentCoeff_two (Nat.succ_pos k), Nat.cast_add, Nat.cast_one]
  rw [show k + 1 + 2 = k + 3 by omega, Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1),
    pow_succ (2 : ℝ) (k + 1)]; push_cast
  have hf : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hf, hk2, hk3]; ring

private lemma abs_alpha_pos_first_term_le {C₀ M r₀ : ℝ}
    (hbound : ∀ k, 1 ≤ k → ∀ ℓ, |laurentCoeff k ℓ| ≤ C₀ * M ^ (k - 1) * r₀⁻¹ ^ ℓ)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    |(2 : ℝ) ^ (n + m + 1) * laurentCoeff (n + m) (n + 2) / (m.factorial : ℝ)| ≤
      4 * C₀ * r₀⁻¹ ^ 3 * (2 * M * r₀⁻¹) ^ (n - 1) * ((2 * M) ^ m / (m.factorial : ℝ)) := by
  rw [abs_div, abs_mul, abs_pow, abs_of_pos two_pos, Nat.abs_cast]
  have hc := hbound (n + m) (by omega) (n + 2)
  have h1 : n + m + 1 = 2 + (n - 1) + m := by omega
  have h2 : n + m - 1 = (n - 1) + m := by omega
  have h3 : n + 2 = 3 + (n - 1) := by omega
  calc (2 : ℝ) ^ (n + m + 1) * |laurentCoeff (n + m) (n + 2)| / (m.factorial : ℝ)
      ≤ (2 : ℝ) ^ (n + m + 1) * (C₀ * M ^ (n + m - 1) * r₀⁻¹ ^ (n + 2)) /
          (m.factorial : ℝ) := by gcongr
    _ = 4 * C₀ * r₀⁻¹ ^ 3 * (2 * M * r₀⁻¹) ^ (n - 1) * ((2 * M) ^ m / (m.factorial : ℝ)) := by
        rw [h1, h2, h3, pow_add, pow_add, pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring

private lemma abs_alpha_pos_second_term_le {C₀ M r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ k, 1 ≤ k → ∀ ℓ, |laurentCoeff k ℓ| ≤ C₀ * M ^ (k - 1) * r₀⁻¹ ^ ℓ)
    (n k : ℕ) :
    |((2 : ℝ) ^ (k + 2) / (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
          (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)| ≤
      4 * C₀ * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) * ((2 * M * (1 + r₀⁻¹)) ^ k / (k.factorial : ℝ)) := by
  have hR : 0 < r₀⁻¹ := inv_pos.mpr hr₀
  rw [abs_mul, abs_of_pos (div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)))]
  have hsum_le : |∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
      (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)| ≤
      C₀ * M ^ k * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) ^ (k + 1) := by
    calc |∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
          (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)|
        ≤ ∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
          |(Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 2),
          |(Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) (fun _ _ _ ↦ abs_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) * (C₀ * M ^ k * r₀⁻¹ ^ (j + 2)) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hbound (k + 1) (Nat.succ_pos k) (j + 2))
              (Nat.cast_nonneg _)
      _ = C₀ * M ^ k * r₀⁻¹ ^ 2 * ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) * r₀⁻¹ ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
      _ = C₀ * M ^ k * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) ^ (k + 1) := by
          congr 1; rw [add_comm 1 r₀⁻¹, add_pow]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  calc (2 : ℝ) ^ (k + 2) / (k.factorial : ℝ) *
        |∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
          (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)|
      ≤ (2 : ℝ) ^ (k + 2) / (k.factorial : ℝ) *
          (C₀ * M ^ k * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) ^ (k + 1)) := by gcongr
    _ = 4 * C₀ * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) * ((2 * M * (1 + r₀⁻¹)) ^ k / (k.factorial : ℝ)) := by
        rw [pow_add (2 : ℝ) k 2, pow_succ (1 + r₀⁻¹) k, mul_pow, mul_pow]; ring

private lemma summable_alpha_pos_first (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (n + m + 1) * laurentCoeff (n + m) (n + 2) /
      (m.factorial : ℝ)) := by
  obtain ⟨C₀, M, r₀, _, _, _, hbound⟩ := exists_abs_laurentCoeff_le
  exact Summable.of_norm_bounded
    ((hasSum_exp_div (2 * M)).summable.mul_left (4 * C₀ * r₀⁻¹ ^ 3 * (2 * M * r₀⁻¹) ^ (n - 1)))
    fun m ↦ by rw [Real.norm_eq_abs]; exact abs_alpha_pos_first_term_le hbound hn m

private lemma summable_alpha_pos_second (n : ℕ) :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (k + 2) / (k.factorial : ℝ)) *
      ∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
        (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)) := by
  obtain ⟨C₀, M, r₀, _, _, hr₀, hbound⟩ := exists_abs_laurentCoeff_le
  exact Summable.of_norm_bounded
    ((hasSum_exp_div (2 * M * (1 + r₀⁻¹))).summable.mul_left (4 * C₀ * r₀⁻¹ ^ 2 * (1 + r₀⁻¹)))
    fun k ↦ by rw [Real.norm_eq_abs]; exact abs_alpha_pos_second_term_le hr₀ hbound n k

private lemma summable_alpha_pos_shifted_first (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦
      if n ≤ k + 1 then
        (2 : ℝ) ^ (k + 2) * laurentCoeff (k + 1) (n + 2) / ((k + 1 - n).factorial : ℝ)
      else 0) := by
  rw [← summable_nat_add_iff (n - 1)]
  refine (summable_alpha_pos_first n hn).congr fun m ↦ ?_
  have hle : n ≤ m + (n - 1) + 1 := by omega
  rw [ite_eq_left hle, show m + (n - 1) + 2 = n + m + 1 by omega,
    show m + (n - 1) + 1 = n + m by omega, show n + m - n = m by omega]

private lemma two_mul_betaCoeff_pos_eq (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    2 * betaCoeff (k + 1) (n : ℤ) =
      (if n ≤ k + 1 then
        (2 : ℝ) ^ (k + 2) * laurentCoeff (k + 1) (n + 2) / ((k + 1 - n).factorial : ℝ)
      else 0) +
      ((n - 1).factorial : ℝ) * (((2 : ℝ) ^ (k + 2) / (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
          (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)) := by
  rw [betaCoeff_pos hn]
  simp only [Nat.add_sub_cancel, mul_add]
  congr 1
  · split_ifs
    · rw [pow_succ (2 : ℝ) (k + 1)]; ring
    · simp
  · rw [pow_succ (2 : ℝ) (k + 1)]; ring

/-- For every integer `n`, the defining series `∑' k, 2 * betaCoeff (k + 1) n` of `alphaCoeff n`
is summable. -/
theorem summable_two_mul_betaCoeff (n : ℤ) :
    Summable (fun k : ℕ ↦ 2 * betaCoeff (k + 1) n) := by
  by_cases hn2 : n = -2
  · subst hn2; exact hasSum_two_mul_betaCoeff_neg_two.summable
  · by_cases hn1 : n = -1
    · subst hn1; exact hasSum_two_mul_betaCoeff_neg_one.summable
    · by_cases hn0 : n = 0
      · subst hn0; exact hasSum_two_mul_betaCoeff_zero.summable
      · by_cases hpos : 1 ≤ n
        · let m : ℕ := n.toNat
          have hm : 1 ≤ m := by omega
          have hnm : n = (m : ℤ) := by omega
          rw [hnm]
          exact ((summable_alpha_pos_shifted_first m hm).add
            ((summable_alpha_pos_second m).mul_left ((m - 1).factorial : ℝ))).congr
            fun k ↦ (two_mul_betaCoeff_pos_eq m hm k).symm
        · simp_rw [betaCoeff_of_lt_neg_two (by omega : n < -2), mul_zero]
          exact summable_zero

/-- Exact closed form for the leading asymptotic coefficient `α_{-2} = (e^2 - 5) / 2`. -/
theorem alphaCoeff_neg_two : alphaCoeff (-2) = (Real.exp 2 - 5) / 2 :=
  hasSum_two_mul_betaCoeff_neg_two.tsum_eq

/-- Exact closed form for the subleading asymptotic coefficient
`α_{-1} = 5 - e^2 - 10 * γ₀ + 2 * e^2 * γ₀`. -/
theorem alphaCoeff_neg_one :
    alphaCoeff (-1) =
      5 - Real.exp 2 - 10 * Real.eulerMascheroniConstant +
        2 * Real.exp 2 * Real.eulerMascheroniConstant :=
  hasSum_two_mul_betaCoeff_neg_one.tsum_eq

/-- Exact closed form for the constant-order asymptotic coefficient
`α_0 = 12γ₁ - 4e^2γ₁ - 5 + e^2 + 10γ₀ - 2e^2γ₀ - 4γ₀^2`. -/
theorem alphaCoeff_zero :
    alphaCoeff 0 =
      12 * Real.firstStieltjesConstant - 4 * Real.exp 2 * Real.firstStieltjesConstant - 5 +
        Real.exp 2 + 10 * Real.eulerMascheroniConstant -
        2 * Real.exp 2 * Real.eulerMascheroniConstant -
        4 * Real.eulerMascheroniConstant ^ 2 :=
  hasSum_two_mul_betaCoeff_zero.tsum_eq

/-- Explicit two-series representation of `α_n` for `n ≥ 1`. -/
theorem alphaCoeff_pos (n : ℕ) (hn : 1 ≤ n) :
    alphaCoeff (n : ℤ) =
      (∑' m : ℕ, 2 ^ (n + m + 1) * laurentCoeff (n + m) (n + 2) / (m.factorial : ℝ)) +
        ((n - 1).factorial : ℝ) * ∑' k : ℕ, (2 ^ (k + 2) / (k.factorial : ℝ)) *
          ∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
            (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2) := by
  have hf₁ := summable_alpha_pos_shifted_first n hn
  have hf₂ := (summable_alpha_pos_second n).mul_left ((n - 1).factorial : ℝ)
  rw [alphaCoeff_def, funext (two_mul_betaCoeff_pos_eq n hn), hf₁.tsum_add hf₂, ← tsum_mul_left]
  congr 1
  rw [← hf₁.sum_add_tsum_nat_add (n - 1)]
  have hzero : ∑ i ∈ Finset.range (n - 1),
      (if n ≤ i + 1 then
        (2 : ℝ) ^ (i + 2) * laurentCoeff (i + 1) (n + 2) / ((i + 1 - n).factorial : ℝ)
      else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)
  rw [hzero, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hle : n ≤ m + (n - 1) + 1 := by omega
  rw [ite_eq_left hle, show m + (n - 1) + 2 = n + m + 1 by omega,
    show m + (n - 1) + 1 = n + m by omega, show n + m - n = m by omega]

/-- Factorial growth bound `|α_n| ≤ C * (n - 1)!` for all `n ≥ 1`. -/
theorem exists_abs_alphaCoeff_le_factorial :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |alphaCoeff n| ≤ C * ((n - 1).factorial : ℝ) := by
  obtain ⟨C₀, M, r₀, hC₀, hM, hr₀, hbound⟩ := exists_abs_laurentCoeff_le
  have hR : 0 < r₀⁻¹ := inv_pos.mpr hr₀
  let C₁ : ℝ := 4 * C₀ * r₀⁻¹ ^ 3 * Real.exp (2 * M) * Real.exp (2 * M * r₀⁻¹)
  let C₂ : ℝ := 4 * C₀ * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) * Real.exp (2 * M * (1 + r₀⁻¹))
  refine ⟨C₁ + C₂, by positivity, fun n hn ↦ ?_⟩
  rw [alphaCoeff_pos n hn]
  set S₁ : ℝ := ∑' m : ℕ, (2 : ℝ) ^ (n + m + 1) * laurentCoeff (n + m) (n + 2) / (m.factorial : ℝ)
  set S₂ : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ (k + 2) / (k.factorial : ℝ)) *
    ∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
      (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)
  have hS1 : |S₁| ≤ C₁ * ((n - 1).factorial : ℝ) := by
    have hmaj := (hasSum_exp_div (2 * M)).mul_left (4 * C₀ * r₀⁻¹ ^ 3 * (2 * M * r₀⁻¹) ^ (n - 1))
    have hpow : (2 * M * r₀⁻¹) ^ (n - 1) ≤ Real.exp (2 * M * r₀⁻¹) * ((n - 1).factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp
        (Real.pow_div_factorial_le_exp (2 * M * r₀⁻¹) (by positivity) (n - 1))
    calc |S₁| ≤ ∑' m : ℕ, |(2 : ℝ) ^ (n + m + 1) * laurentCoeff (n + m) (n + 2) /
            (m.factorial : ℝ)| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (summable_alpha_pos_first n hn).norm
      _ ≤ ∑' m : ℕ, 4 * C₀ * r₀⁻¹ ^ 3 * (2 * M * r₀⁻¹) ^ (n - 1) *
            ((2 * M) ^ m / (m.factorial : ℝ)) :=
          (summable_alpha_pos_first n hn).abs.tsum_le_tsum
            (abs_alpha_pos_first_term_le hbound hn) hmaj.summable
      _ = 4 * C₀ * r₀⁻¹ ^ 3 * (2 * M * r₀⁻¹) ^ (n - 1) * Real.exp (2 * M) := hmaj.tsum_eq
      _ ≤ 4 * C₀ * r₀⁻¹ ^ 3 * (Real.exp (2 * M * r₀⁻¹) * ((n - 1).factorial : ℝ)) *
            Real.exp (2 * M) := by gcongr
      _ = C₁ * ((n - 1).factorial : ℝ) := by simp only [C₁]; ring
  have hS2 : |S₂| ≤ C₂ := by
    have hmaj : HasSum (fun k : ℕ ↦ 4 * C₀ * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) *
        ((2 * M * (1 + r₀⁻¹)) ^ k / (k.factorial : ℝ))) C₂ :=
      (hasSum_exp_div (2 * M * (1 + r₀⁻¹))).mul_left _
    calc |S₂| ≤ ∑' k : ℕ, |((2 : ℝ) ^ (k + 2) / (k.factorial : ℝ)) *
          ∑ j ∈ Finset.range (min (k + 1) (n - 1) + 1),
            (Nat.choose (k + 1) j : ℝ) * laurentCoeff (k + 1) (j + 2)| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (summable_alpha_pos_second n).norm
      _ ≤ ∑' k : ℕ, 4 * C₀ * r₀⁻¹ ^ 2 * (1 + r₀⁻¹) *
            ((2 * M * (1 + r₀⁻¹)) ^ k / (k.factorial : ℝ)) :=
          (summable_alpha_pos_second n).abs.tsum_le_tsum
            (abs_alpha_pos_second_term_le hr₀ hbound n) hmaj.summable
      _ = C₂ := hmaj.tsum_eq
  calc |S₁ + ((n - 1).factorial : ℝ) * S₂|
      ≤ |S₁| + |((n - 1).factorial : ℝ) * S₂| := abs_add_le _ _
    _ = |S₁| + ((n - 1).factorial : ℝ) * |S₂| := by rw [abs_mul, Nat.abs_cast]
    _ ≤ C₁ * ((n - 1).factorial : ℝ) + ((n - 1).factorial : ℝ) * C₂ := by gcongr
    _ = (C₁ + C₂) * ((n - 1).factorial : ℝ) := by ring

end Papers.arxiv_2411_05573
