module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v3), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import Papers.arxiv_2401_00749.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Half-Integer Recursion, Exact Sampling, and CDF Evaluation for the GIG Distribution

This module formalizes Section 3, Appendix A.1 (Propositions 4 and 5), and Appendix A.2
(Algorithms 2 and 3) of Peña and Jauch (`arXiv:2401.00749v3`), working under standard Lean axioms.

## Main declarations

* `gigMixWeight`, `gigMixWeight_def`, `gigMixWeight_pos`, `gigMixWeight_lt_one`: the mixture
  weight `w = K_{p - 2}(√(a * b)) / K_p(√(a * b))` lying in `(0, 1)` for `p > 1`.
* `gigMixPDFReal`, `gigMixPDFReal_def`, `gigMixPDFReal_of_pos`, `gigMixMeasure`,
  `gigMixMeasure_def`, `isProbabilityMeasure_gigMixMeasure`: the two-component GIG mixture density
  and probability law mixing `GIG(p - 2, a, b)` and `GIG(p - 1, a, b)`.
* `eq_integral_truncExp_of_monotoneRatio`, `gigPDFReal_eq_integral_truncExp`: general
  monotone-ratio truncated-exponential mixture identity and its GIG specialization for all `p : ℝ`.
* `gigMeasure_eq_map_add_expMeasure`, `hasLaw_add_exp_of_gigMix`: additive convolution
  decomposition `X =_d Y + E` with `Y ~ gigMixMeasure p a b` and `E ~ Exp(a / 2)` for `p > 1`.
* `gigCdfRecurrenceTerm`, `gigCdfRecurrenceTerm_def`, `cdf_gigMeasure_recurrence`,
  `cdf_gigMeasure_halfInt_recurrence`: upper-incomplete-gamma CDF recurrence holding for all
  `p : ℝ` and `0 < x`, together with its half-integer specialization.
* `cdf_gigMeasure_reciprocity`, `cdf_gigMeasure_neg_one_half`, `cdf_gigMeasure_one_half`: GIG CDF
  reciprocity and inverse Gaussian base cases.
* `rgigHalfMeasure`, `rgigHalfMeasure_eq_gigMeasure`, `pgigHalf`, `pgigHalf_eq_cdf`: exact
  recursive half-integer sampler measure and bottom-up dynamic-programming CDF evaluator, with
  concrete witnesses `gigMixWeight_three_halves`, `gigMixWeight_three_halves_two_two`, and
  `rgigHalfMeasure_one_two_two_eq`.

## Source correspondence

* Section 3 (`sec:half`, lines 185–209) and Appendix A.1 (lines 513–590):
  - `prop:mixt2`: `gigMixWeight`, `gigMixPDFReal`, `gigMixMeasure`,
    `isProbabilityMeasure_gigMixMeasure`, `eq_integral_truncExp_of_monotoneRatio`,
    `gigPDFReal_eq_integral_truncExp`, `gigMeasure_eq_map_add_expMeasure`,
    `hasLaw_add_exp_of_gigMix`.
  - `prop:CDF`: `gigCdfRecurrenceTerm`, `cdf_gigMeasure_recurrence`,
    `cdf_gigMeasure_halfInt_recurrence`.
* Appendix A.2 (lines 626–676): `alg:rgig.half` (`rgigHalfMeasure`, `rgigHalfMeasure_eq_gigMeasure`)
  and `alg:CDF` (`pgigHalf`, `pgigHalf_eq_cdf`).

## Formalization notes

* In Appendix A.2 (`alg:CDF`, line 659 of `arXiv:2401.00749v3`), the `p = 1/2` base case prints
  `P[InvGauss(√(a/b), b) > 1/x]`, using shape parameter `b` instead of `a`. By parameter
  reciprocity `GIG(1/2, a, b) = (GIG(-1/2, b, a))⁻¹ = (InvGauss(√(a/b), a))⁻¹` (matching
  `alg:rgig.half`, line 633), the required shape parameter is `a`; `pgigHalf` uses the repaired
  base case `1 - cdf (inverseGaussianMeasure √(a / b) a) (1 / x)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2401_00749

/-! ### Mixture weight, mixing density, and mixing measure -/

/-- Mixture weight `K_{p - 2}(√(a * b)) / K_p(√(a * b))` for the recursive GIG representation. -/
@[expose] def gigMixWeight (p a b : ℝ) : ℝ :=
  Real.besselK (p - 2) (Real.sqrt (a * b)) / Real.besselK p (Real.sqrt (a * b))

/-- Definitional unfolding of `gigMixWeight`. -/
theorem gigMixWeight_def (p a b : ℝ) :
    gigMixWeight p a b =
      Real.besselK (p - 2) (Real.sqrt (a * b)) / Real.besselK p (Real.sqrt (a * b)) := rfl

/-- Strict positivity of `gigMixWeight p a b` for `0 < a` and `0 < b`. -/
theorem gigMixWeight_pos {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gigMixWeight p a b := by
  have hz : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [gigMixWeight_def]
  exact div_pos (Real.besselK_pos _ hz) (Real.besselK_pos _ hz)

/-- For `1 < p`, `0 < a`, and `0 < b`, `gigMixWeight p a b` is strictly less than `1`. -/
theorem gigMixWeight_lt_one {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) :
    gigMixWeight p a b < 1 := by
  have hz : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (p - 1) hz
  rw [show p - 1 + 1 = p by ring, show p - 1 - 1 = p - 2 by ring] at hrec
  have hdiff : 0 < Real.besselK p (Real.sqrt (a * b)) -
      Real.besselK (p - 2) (Real.sqrt (a * b)) := by
    rw [hrec]
    exact mul_pos (div_pos (mul_pos two_pos (sub_pos.mpr hp)) hz) (Real.besselK_pos _ hz)
  rw [gigMixWeight_def, div_lt_one (Real.besselK_pos p hz)]
  linarith

/-- For `1 < p`, `0 < a`, and `0 < b`, `1 - gigMixWeight p a b` is strictly positive. -/
theorem one_sub_gigMixWeight_pos {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) :
    0 < 1 - gigMixWeight p a b := sub_pos.mpr (gigMixWeight_lt_one hp ha hb)

private lemma one_sub_gigMixWeight_eq (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - gigMixWeight p a b =
      (2 * (p - 1) / Real.sqrt (a * b)) *
        (Real.besselK (p - 1) (Real.sqrt (a * b)) / Real.besselK p (Real.sqrt (a * b))) := by
  have hz : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (p - 1) hz
  rw [show p - 1 + 1 = p by ring, show p - 1 - 1 = p - 2 by ring] at hrec
  rw [gigMixWeight_def, one_sub_div (Real.besselK_pos p hz).ne', hrec]
  ring

/-- Real-valued two-component GIG mixing density `w * f_{p - 2} + (1 - w) * f_{p - 1}`. -/
@[expose] def gigMixPDFReal (p a b y : ℝ) : ℝ :=
  gigMixWeight p a b * ProbabilityTheory.gigPDFReal (p - 2) a b y +
    (1 - gigMixWeight p a b) * ProbabilityTheory.gigPDFReal (p - 1) a b y

/-- Definitional unfolding of `gigMixPDFReal`. -/
theorem gigMixPDFReal_def (p a b y : ℝ) :
    gigMixPDFReal p a b y =
      gigMixWeight p a b * ProbabilityTheory.gigPDFReal (p - 2) a b y +
        (1 - gigMixWeight p a b) * ProbabilityTheory.gigPDFReal (p - 1) a b y := rfl

/-- `gigMixPDFReal p a b y` vanishes for `y ≤ 0`. -/
theorem gigMixPDFReal_of_nonpos (p a b : ℝ) {y : ℝ} (hy : y ≤ 0) : gigMixPDFReal p a b y = 0 := by
  rw [gigMixPDFReal_def, ProbabilityTheory.gigPDFReal_of_nonpos _ _ _ hy,
    ProbabilityTheory.gigPDFReal_of_nonpos _ _ _ hy, mul_zero, mul_zero, add_zero]

/-- For `1 < p`, `0 < a`, and `0 < b`, `gigMixPDFReal p a b y` is nonnegative everywhere. -/
theorem gigMixPDFReal_nonneg {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    0 ≤ gigMixPDFReal p a b y := by
  rw [gigMixPDFReal_def]
  exact add_nonneg
    (mul_nonneg (gigMixWeight_pos ha hb).le (ProbabilityTheory.gigPDFReal_nonneg _ _ _ _))
    (mul_nonneg (one_sub_gigMixWeight_pos hp ha hb).le
      (ProbabilityTheory.gigPDFReal_nonneg _ _ _ _))

/-- `gigMixPDFReal p a b` is Lebesgue integrable on `ℝ` for all parameters. -/
theorem integrable_gigMixPDFReal (p a b : ℝ) : Integrable (gigMixPDFReal p a b) := by
  rw [show gigMixPDFReal p a b = fun y ↦
      gigMixWeight p a b * ProbabilityTheory.gigPDFReal (p - 2) a b y +
        (1 - gigMixWeight p a b) * ProbabilityTheory.gigPDFReal (p - 1) a b y
      from funext (gigMixPDFReal_def p a b)]
  exact ((ProbabilityTheory.integrable_gigPDFReal (p - 2) a b).const_mul _).add
    ((ProbabilityTheory.integrable_gigPDFReal (p - 1) a b).const_mul _)

/-- Closed-form expression for `gigMixPDFReal p a b y` on `0 < y`, valid for all `p : ℝ`. -/
theorem gigMixPDFReal_of_pos (p : ℝ) {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    gigMixPDFReal p a b y =
      (a ^ (p / 2 - 1) / (b ^ (p / 2) * Real.besselK p (Real.sqrt (a * b)))) *
        ((b / 2) * y ^ (p - 3) + (p - 1) * y ^ (p - 2)) *
          Real.exp (-(a * y + b / y) / 2) := by
  have hz : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hK2 : Real.besselK (p - 2) (Real.sqrt (a * b)) ≠ 0 := (Real.besselK_pos _ hz).ne'
  have hK1 : Real.besselK (p - 1) (Real.sqrt (a * b)) ≠ 0 := (Real.besselK_pos _ hz).ne'
  have hKp : Real.besselK p (Real.sqrt (a * b)) ≠ 0 := (Real.besselK_pos _ hz).ne'
  have ha1 : a ^ (p / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hb1 : b ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hnorm2 : (b / a) ^ ((p - 2) / 2) = b ^ (p / 2) / (b * a ^ (p / 2 - 1)) := by
    rw [Real.div_rpow hb.le ha.le, show (p - 2) / 2 = p / 2 - 1 by ring,
      Real.rpow_sub hb, Real.rpow_one]
    field_simp [ha1, hb1, hb.ne']
  have hnorm1 : (b / a) ^ ((p - 1) / 2) * Real.sqrt (a * b) = b ^ (p / 2) / a ^ (p / 2 - 1) := by
    rw [Real.div_rpow hb.le ha.le, Real.sqrt_mul ha.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have h1 : b ^ ((p - 1) / 2) * b ^ (1 / 2 : ℝ) = b ^ (p / 2) := by
      rw [← Real.rpow_add hb]; congr 1; ring
    have h2 : a ^ ((p - 1) / 2) / a ^ (1 / 2 : ℝ) = a ^ (p / 2 - 1) := by
      rw [← Real.rpow_sub ha]; congr 1; ring
    rw [← h1, ← h2]
    field_simp [(Real.rpow_pos_of_pos ha ((p - 1) / 2)).ne',
      (Real.rpow_pos_of_pos ha (1 / 2 : ℝ)).ne']
  have hnorm1' : (b / a) ^ ((p - 1) / 2) = b ^ (p / 2) / (a ^ (p / 2 - 1) * Real.sqrt (a * b)) := by
    calc
      (b / a) ^ ((p - 1) / 2)
        = ((b / a) ^ ((p - 1) / 2) * Real.sqrt (a * b)) / Real.sqrt (a * b) := by
            field_simp [hz.ne']
      _ = (b ^ (p / 2) / a ^ (p / 2 - 1)) / Real.sqrt (a * b) := by rw [hnorm1]
      _ = b ^ (p / 2) / (a ^ (p / 2 - 1) * Real.sqrt (a * b)) := by
            field_simp [ha1, hz.ne']
  rw [gigMixPDFReal_def, one_sub_gigMixWeight_eq p ha hb, gigMixWeight_def,
    ProbabilityTheory.gigPDFReal_of_pos (p - 2) ha hb hy,
    ProbabilityTheory.gigPDFReal_of_pos (p - 1) ha hb hy,
    ProbabilityTheory.gigNormConst_def, ProbabilityTheory.gigNormConst_def,
    hnorm2, hnorm1', show p - 2 - 1 = p - 3 by ring, show p - 1 - 1 = p - 2 by ring]
  field_simp [hK2, hK1, hKp, hz.ne', ha1, hb1, hb.ne']

/-- Two-component GIG mixing measure `w • GIG(p - 2, a, b) + (1 - w) • GIG(p - 1, a, b)`. -/
@[expose] def gigMixMeasure (p a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (gigMixWeight p a b) • ProbabilityTheory.gigMeasure (p - 2) a b +
    ENNReal.ofReal (1 - gigMixWeight p a b) • ProbabilityTheory.gigMeasure (p - 1) a b

/-- Definitional unfolding of `gigMixMeasure`. -/
theorem gigMixMeasure_def (p a b : ℝ) :
    gigMixMeasure p a b =
      ENNReal.ofReal (gigMixWeight p a b) • ProbabilityTheory.gigMeasure (p - 2) a b +
        ENNReal.ofReal (1 - gigMixWeight p a b) •
          ProbabilityTheory.gigMeasure (p - 1) a b := rfl

/-- `gigMixMeasure p a b` assigns zero mass to `(-∞, 0]`. -/
theorem gigMixMeasure_Iic_zero (p a b : ℝ) : gigMixMeasure p a b (Iic 0) = 0 := by
  rw [gigMixMeasure_def]; simp [ProbabilityTheory.gigMeasure_Iic_zero]

/-- Samples from `gigMixMeasure p a b` are almost surely strictly positive. -/
theorem ae_pos_gigMixMeasure (p a b : ℝ) : ∀ᵐ y ∂gigMixMeasure p a b, 0 < y := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using gigMixMeasure_Iic_zero p a b

/-- For `1 < p`, `0 < a`, and `0 < b`, `gigMixMeasure p a b` is a probability measure. -/
theorem isProbabilityMeasure_gigMixMeasure {p a b : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) : IsProbabilityMeasure (gigMixMeasure p a b) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gigMeasure (p - 2) ha hb
  have _ := ProbabilityTheory.isProbabilityMeasure_gigMeasure (p - 1) ha hb
  constructor
  rw [gigMixMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (gigMixWeight_pos ha hb).le (one_sub_gigMixWeight_pos hp ha hb).le,
    add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_gigMixMeasure_eq {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bound : ∃ C, ∀ y, |g y| ≤ C) :
    ∫ y, g y ∂gigMixMeasure p a b = ∫ y, gigMixPDFReal p a b y * g y := by
  obtain ⟨C, hC⟩ := hg_bound
  have hg_int (q : ℝ) : Integrable g (ProbabilityTheory.gigMeasure q a b) := by
    have _ : IsFiniteMeasure (ProbabilityTheory.gigMeasure q a b) := inferInstance
    exact Integrable.of_mem_Icc (-C) C hg_meas.aemeasurable (ae_of_all _ fun y ↦ abs_le.mp (hC y))
  have hpdf_int (q : ℝ) : Integrable (fun y ↦ ProbabilityTheory.gigPDFReal q a b y * g y) :=
    ((ProbabilityTheory.integrable_gigMeasure_iff q a b).mp (hg_int q)).congr
      (ae_of_all _ fun _ ↦ smul_eq_mul _ _)
  rw [gigMixMeasure_def, integral_add_measure ((hg_int (p - 2)).smul_measure ENNReal.ofReal_ne_top)
      ((hg_int (p - 1)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (gigMixWeight_pos ha hb).le,
    ENNReal.toReal_ofReal (one_sub_gigMixWeight_pos hp ha hb).le,
    ProbabilityTheory.integral_gigMeasure_eq, ProbabilityTheory.integral_gigMeasure_eq]
  simp only [smul_eq_mul, ← integral_const_mul]
  rw [← integral_add ((hpdf_int (p - 2)).const_mul _) ((hpdf_int (p - 1)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [gigMixPDFReal_def]
  ring

/-! ### Truncated-exponential mixture representation -/

private lemma continuousOn_update_zero {g : ℝ → ℝ} {x : ℝ}
    (hg : ∀ y ∈ Ioi (0 : ℝ), ContinuousAt g y) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (Function.update g 0 0) (Icc 0 x) := by
  intro y hy
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [ContinuousWithinAt, Function.update_self, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg0 ε hε
    refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hε
    · simpa [Function.update_of_ne ht0.ne', Real.dist_eq] using
        hδ_lim ht0 (by simpa [Real.dist_eq] using htd)
  · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 hy0.symm
    have hcongr : Function.update g 0 0 =ᶠ[𝓝 y] g := by
      filter_upwards [Ioi_mem_nhds hy_pos] with t ht
      exact Function.update_of_ne ht.ne' _ _
    exact ((hg y hy_pos).congr_of_eventuallyEq hcongr).continuousWithinAt

private lemma integrableOn_of_continuousOn_Ioc_tendsto {g : ℝ → ℝ} {x : ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    IntegrableOn g (Ioc 0 x) :=
  ((continuousOn_update_zero (fun _ hy ↦ hg_cont.continuousAt (Ioi_mem_nhds hy))
      hg_zero).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun _ hy ↦ Function.update_of_ne hy.1.ne' _ _) measurableSet_Ioc

private lemma truncExpMixture_core {r r' f S : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hr_deriv : ∀ y ∈ Ioo 0 x, HasDerivAt r (r' y) y) (hr_cont : ContinuousAt r x)
    (hr_zero : Tendsto r (𝓝[>] 0) (𝓝 0)) (hr'_int : IntegrableOn r' (Ioc 0 x))
    (hS : ∀ y ∈ Ioc 0 x, S y ≠ 0) :
    f x * r x = ∫ y in Ioi (0 : ℝ), (if y ≤ x then f x / S y else 0) * (r' y * S y) := by
  have hint_iv : IntervalIntegrable r' volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr hr'_int
  have hftc : ∫ y in Ioc 0 x, r' y = r x := by
    rw [← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx hr_deriv hint_iv hr_zero
        (hr_cont.mono_left nhdsWithin_le_nhds), sub_zero]
  have hcongr : EqOn (fun y ↦ (if y ≤ x then f x / S y else 0) * (r' y * S y))
      ((Ioc 0 x).indicator fun y ↦ f x * r' y) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    by_cases hyx : y ≤ x
    · rw [ite_eq_left hyx, indicator_of_mem (mem_Ioc.mpr ⟨hy, hyx⟩)]
      field_simp [hS y (mem_Ioc.mpr ⟨hy, hyx⟩)]
    · rw [ite_eq_right hyx, zero_mul, indicator_of_notMem fun h ↦ hyx (mem_Ioc.mp h).2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self, integral_const_mul, hftc]

/-- General truncated-exponential mixture identity (Jauch et al., 2021, Theorem 2.4) for a
differentiable monotone non-decreasing ratio `r = g / f` on `(0, ∞)` vanishing at `0⁺`. -/
theorem eq_integral_truncExp_of_monotoneRatio {r r' f S : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hr_deriv : ∀ y, 0 < y → HasDerivAt r (r' y) y) (hr_nonneg : ∀ y, 0 < y → 0 ≤ r' y)
    (hr_zero : Tendsto r (𝓝[>] 0) (𝓝 0)) (hS : ∀ y, 0 < y → S y ≠ 0) :
    f x * r x = ∫ y in Ioi (0 : ℝ), (if y ≤ x then f x / S y else 0) * (r' y * S y) := by
  have hR_cont : ContinuousOn (Function.update r 0 0) (Icc 0 x) :=
    continuousOn_update_zero (fun y hy ↦ (hr_deriv y hy).continuousAt) hr_zero
  have hR_deriv : ∀ y ∈ Ioo 0 x, HasDerivAt (Function.update r 0 0) (r' y) y := fun y hy ↦ by
    have hcongr : Function.update r 0 0 =ᶠ[𝓝 y] r := by
      filter_upwards [Ioi_mem_nhds hy.1] with t ht
      exact Function.update_of_ne ht.ne' _ _
    exact (hr_deriv y hy.1).congr_of_eventuallyEq hcongr
  have hr'_int : IntegrableOn r' (Ioc 0 x) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hR_cont hR_deriv fun y hy ↦ hr_nonneg y hy.1
  exact truncExpMixture_core hx (fun y hy ↦ hr_deriv y hy.1)
    (hr_deriv x hx).continuousAt hr_zero hr'_int fun y hy ↦ hS y hy.1

private lemma tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ y ^ s * Real.exp (-c / y)) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) c hc).comp
    tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  dsimp only [Function.comp_def]
  rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg, ← div_eq_mul_inv, neg_div]

private lemma hasDerivAt_rpow_mul_exp_neg_div (p : ℝ) {b y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ u ^ (p - 1) * Real.exp (-b / (2 * u)))
      (((b / 2) * y ^ (p - 3) + (p - 1) * y ^ (p - 2)) * Real.exp (-b / (2 * y))) y := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * y ^ (p - 2)) y := by
    simpa [show p - 1 - 1 = p - 2 by ring] using
      Real.hasDerivAt_rpow_const (x := y) (p := p - 1) (Or.inl hy.ne')
  have hfun : (fun u : ℝ ↦ (-b / 2) * u⁻¹) = fun u ↦ -b / (2 * u) := funext fun u ↦ by ring
  have hd_arg : HasDerivAt (fun u : ℝ ↦ -b / (2 * u)) (b / (2 * y ^ 2)) y := by
    rw [← hfun]
    exact ((hasDerivAt_inv hy.ne').const_mul (-b / 2)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-b / (2 * u)))
      (Real.exp (-b / (2 * y)) * (b / (2 * y ^ 2))) y :=
    (Real.hasDerivAt_exp _).comp y hd_arg
  refine (hd1.mul hd2).congr_deriv ?_
  have hpow : y ^ (p - 1) / y ^ 2 = y ^ (p - 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
    congr 1; norm_num; ring
  calc
    (p - 1) * y ^ (p - 2) * Real.exp (-b / (2 * y)) +
        y ^ (p - 1) * (Real.exp (-b / (2 * y)) * (b / (2 * y ^ 2)))
      = ((b / 2) * (y ^ (p - 1) / y ^ 2) + (p - 1) * y ^ (p - 2)) * Real.exp (-b / (2 * y)) := by
          ring
    _ = ((b / 2) * y ^ (p - 3) + (p - 1) * y ^ (p - 2)) * Real.exp (-b / (2 * y)) := by rw [hpow]

/-- Truncated-exponential mixture identity for the GIG density, holding for all `p : ℝ`, `0 < a`,
`0 < b`, and `0 < x`. -/
theorem gigPDFReal_eq_integral_truncExp {p a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.gigPDFReal p a b x =
      ∫ y in Set.Ioi (0 : ℝ),
        (if y ≤ x then (a / 2) * Real.exp (-(a / 2) * (x - y)) else 0) *
          gigMixPDFReal p a b y := by
  have hz : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hKp : Real.besselK p (Real.sqrt (a * b)) ≠ 0 := (Real.besselK_pos p hz).ne'
  set C : ℝ := a ^ (p / 2 - 1) / (b ^ (p / 2) * Real.besselK p (Real.sqrt (a * b)))
  let r : ℝ → ℝ := fun y ↦ C * (y ^ (p - 1) * Real.exp (-b / (2 * y)))
  let r' : ℝ → ℝ := fun y ↦
    C * (((b / 2) * y ^ (p - 3) + (p - 1) * y ^ (p - 2)) * Real.exp (-b / (2 * y)))
  let f : ℝ → ℝ := fun u ↦ (a / 2) * Real.exp (-(a / 2) * u)
  let S : ℝ → ℝ := fun u ↦ Real.exp (-(a / 2) * u)
  have hr_zero : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (p - 1) (half_pos hb)).const_mul C
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    dsimp only [r]; ring_nf
  have hr'_cont : ContinuousOn r' (Ioi 0) := fun y (hy : 0 < y) ↦ by
    have h1 := Real.continuousAt_rpow_const y (p - 3) (Or.inl hy.ne')
    have h2 := Real.continuousAt_rpow_const y (p - 2) (Or.inl hy.ne')
    have h3 : ContinuousAt (fun u : ℝ ↦ Real.exp (-b / (2 * u))) y :=
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero two_ne_zero hy.ne')).rexp
    exact (((((h1.const_mul (b / 2)).add (h2.const_mul (p - 1))).mul h3).const_mul
      C)).continuousWithinAt
  have hr'_zero : Tendsto r' (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (p - 3) (half_pos hb)).const_mul (b / 2)
    have h2 := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (p - 2) (half_pos hb)).const_mul (p - 1)
    have hsum : Tendsto r' (𝓝[>] 0) (𝓝 (C * (b / 2 * 0 + (p - 1) * 0))) :=
      ((h1.add h2).const_mul C).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y _; dsimp only [r']; ring_nf)
    simpa [mul_zero, add_zero] using hsum
  have hr'_int : IntegrableOn r' (Ioc 0 x) :=
    integrableOn_of_continuousOn_Ioc_tendsto hr'_cont hr'_zero
  have hcore := truncExpMixture_core (r := r) (r' := r') (f := f) (S := S) hx
    (fun y hy ↦ (hasDerivAt_rpow_mul_exp_neg_div p hy.1).const_mul C)
    ((hasDerivAt_rpow_mul_exp_neg_div p hx).const_mul C).continuousAt
    hr_zero hr'_int (fun _ _ ↦ Real.exp_ne_zero _)
  have hlhs : f x * r x = ProbabilityTheory.gigPDFReal p a b x := by
    rw [ProbabilityTheory.gigPDFReal_of_pos p ha hb hx, ProbabilityTheory.gigNormConst_def,
      Real.div_rpow hb.le ha.le]
    have ha_pow : a * a ^ (p / 2 - 1) = a ^ (p / 2) := by
      nth_rw 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha]; congr 1; ring
    have hexp : Real.exp (-(a / 2) * x) * Real.exp (-b / (2 * x)) =
        Real.exp (-(a * x + b / x) / 2) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [f, r, C]
    calc
      a / 2 * Real.exp (-(a / 2) * x) *
          (a ^ (p / 2 - 1) / (b ^ (p / 2) * Real.besselK p (Real.sqrt (a * b))) *
            (x ^ (p - 1) * Real.exp (-b / (2 * x))))
        = (a * a ^ (p / 2 - 1)) / (2 * b ^ (p / 2) * Real.besselK p (Real.sqrt (a * b))) *
            x ^ (p - 1) * (Real.exp (-(a / 2) * x) * Real.exp (-b / (2 * x))) := by ring
      _ = x ^ (p - 1) * Real.exp (-(a * x + b / x) / 2) /
            (2 * (b ^ (p / 2) / a ^ (p / 2)) * Real.besselK p (Real.sqrt (a * b))) := by
          rw [ha_pow, hexp]
          field_simp [hKp, (Real.rpow_pos_of_pos ha (p / 2)).ne',
            (Real.rpow_pos_of_pos hb (p / 2)).ne']
  rw [hlhs] at hcore
  rw [hcore]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  by_cases hyx : y ≤ x
  · rw [ite_eq_left hyx, ite_eq_left hyx]
    have hexp1 : f x / S y = (a / 2) * Real.exp (-(a / 2) * (x - y)) := by
      dsimp only [f, S]; rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    have hexp2 : r' y * S y = gigMixPDFReal p a b y := by
      rw [gigMixPDFReal_of_pos p ha hb hy]
      dsimp only [r', S, C]
      have hexp : Real.exp (-b / (2 * y)) * Real.exp (-(a / 2) * y) =
          Real.exp (-(a * y + b / y) / 2) := by rw [← Real.exp_add]; congr 1; ring
      linear_combination (C * ((b / 2) * y ^ (p - 3) + (p - 1) * y ^ (p - 2))) * hexp
    rw [hexp1, hexp2]
  · rw [ite_eq_right hyx, ite_eq_right hyx, zero_mul, zero_mul]

/-! ### CDF integration, recurrence, and additive convolution law -/

/-- The GIG CDF vanishes on the nonpositive half-line. -/
theorem cdf_gigMeasure_of_nonpos (q : ℝ) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 0) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure q a b) x = 0 := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gigMeasure q ha hb
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    measure_mono_null (Iic_subset_Iic.mpr hx) (ProbabilityTheory.gigMeasure_Iic_zero q a b),
    ENNReal.toReal_zero]

private lemma cdf_gigMeasure_eq_integral_Ioc (q : ℝ) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure q a b) x =
      ∫ t in Ioc 0 x, ProbabilityTheory.gigPDFReal q a b t := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gigMeasure q ha hb
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, ProbabilityTheory.gigMeasure_eq_withDensity,
    funext (ProbabilityTheory.gigPDF_eq_ofReal q a b),
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal
      (ProbabilityTheory.integrable_gigPDFReal q a b).integrableOn
      (ae_of_all _ (ProbabilityTheory.gigPDFReal_nonneg q a b)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦
      ProbabilityTheory.gigPDFReal_nonneg q a b t)]
  have hint : IntegrableOn (ProbabilityTheory.gigPDFReal q a b) (Iic x) :=
    (ProbabilityTheory.integrable_gigPDFReal q a b).integrableOn
  rw [← Iic_union_Ioc_eq_Iic hx.le, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (hint.mono_set (Iic_subset_Iic.mpr hx.le)) (hint.mono_set Ioc_subset_Iic_self),
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      ProbabilityTheory.gigPDFReal_of_nonpos q a b ht, zero_add]

private lemma integrableOn_exp_mul_of_integrable {g : ℝ → ℝ} (hg : Integrable g) (a x : ℝ) :
    IntegrableOn (fun y ↦ Real.exp (a * y / 2) * g y) (Ioc 0 x) := by
  refine (hg.integrableOn (s := Ioc 0 x)).bdd_mul (c := Real.exp (|a| * |x| / 2))
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ zero_le_two)
  calc
    a * y ≤ |a * y| := le_abs_self _
    _ = |a| * |y| := abs_mul a y
    _ ≤ |a| * |x| := mul_le_mul_of_nonneg_left
        (by rw [abs_of_pos hy.1]; exact hy.2.trans (le_abs_self x)) (abs_nonneg a)

private lemma integrableOn_exp_trunc_mul_gigMix (p : ℝ) {a b x : ℝ}
    (ha : 0 < a) :
    Integrable
      (Function.uncurry fun t y : ℝ ↦
        (if y ≤ t then (a / 2) * Real.exp (-(a / 2) * (t - y)) else 0) *
          gigMixPDFReal p a b y)
      ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioi 0))) := by
  have hmeas_mix : Measurable (gigMixPDFReal p a b) := by
    rw [show gigMixPDFReal p a b = fun y ↦
        gigMixWeight p a b * ProbabilityTheory.gigPDFReal (p - 2) a b y +
          (1 - gigMixWeight p a b) * ProbabilityTheory.gigPDFReal (p - 1) a b y
        from funext (gigMixPDFReal_def p a b)]
    exact ((ProbabilityTheory.measurable_gigPDFReal (p - 2) a b).const_mul _).add
      ((ProbabilityTheory.measurable_gigPDFReal (p - 1) a b).const_mul _)
  have hmeas : Measurable (Function.uncurry fun t y : ℝ ↦
      (if y ≤ t then (a / 2) * Real.exp (-(a / 2) * (t - y)) else 0) *
        gigMixPDFReal p a b y) := by
    refine Measurable.mul ?_ (hmeas_mix.comp measurable_snd)
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact measurable_const.mul ((measurable_const.mul (measurable_fst.sub measurable_snd)).exp)
  have hB : Integrable (fun _ : ℝ ↦ a / 2) (volume.restrict (Ioc 0 x)) := integrable_const (a / 2)
  have hG : Integrable (fun y : ℝ ↦ |gigMixPDFReal p a b y|) (volume.restrict (Ioi 0)) :=
    (integrable_gigMixPDFReal p a b).norm.integrableOn
  refine (hB.mul_prod hG).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
  by_cases hyz : z.2 ≤ z.1
  · rw [ite_eq_left hyz, abs_of_pos (mul_pos (half_pos ha) (Real.exp_pos _))]
    have hexp : Real.exp (-(a / 2) * (z.1 - z.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (half_pos ha).le) (sub_nonneg.mpr hyz))
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (half_pos ha).le)
      (abs_nonneg _)
  · rw [ite_eq_right hyz, abs_zero, zero_mul]
    exact mul_nonneg (half_pos ha).le (abs_nonneg _)

private lemma integral_Ioc_exp_trunc_eq {a y x : ℝ} (hyx : y ≤ x) :
    ∫ t in Ioc y x, (a / 2) * Real.exp (-(a / 2) * (t - y)) =
      1 - Real.exp (-(a / 2) * (x - y)) := by
  have hd : ∀ t ∈ uIcc y x,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-(a / 2) * (u - y)))
        ((a / 2) * Real.exp (-(a / 2) * (t - y))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(a / 2) * (u - y)) (-(a / 2)) t := by
      simpa using ((hasDerivAt_id' t).sub_const y).const_mul (-(a / 2))
    exact ((Real.hasDerivAt_exp _).comp t hlin).neg.congr_deriv (by ring)
  rw [← intervalIntegral.integral_of_le hyx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable y x)]
  simp; ring

private lemma cdf_gigMeasure_eq_integral_gigMix (p : ℝ) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure p a b) x =
      ∫ y in Ioi (0 : ℝ),
        (if y ≤ x then 1 - Real.exp (-(a / 2) * (x - y)) else 0) * gigMixPDFReal p a b y := by
  rw [cdf_gigMeasure_eq_integral_Ioc p ha hb hx,
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ gigPDFReal_eq_integral_truncExp ha hb ht.1,
    integral_integral_swap (integrableOn_exp_trunc_mul_gigMix p ha)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  by_cases hyx : y ≤ x
  · rw [ite_eq_left hyx]
    have hne : ∀ᵐ t ∂(volume.restrict (Ioc 0 x)), t ≠ y :=
      ae_restrict_of_ae (ae_iff.mpr (by
        simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]))
    have hae : (fun t : ℝ ↦
          (if y ≤ t then (a / 2) * Real.exp (-(a / 2) * (t - y)) else 0) *
            gigMixPDFReal p a b y) =ᵐ[volume.restrict (Ioc 0 x)]
        (Ioc y x).indicator
          (fun t ↦ (a / 2) * Real.exp (-(a / 2) * (t - y)) * gigMixPDFReal p a b y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht hty
      by_cases hyt : y ≤ t
      · rw [ite_eq_left hyt, indicator_of_mem (s := Ioc y x) ⟨lt_of_le_of_ne hyt hty.symm, ht.2⟩]
      · rw [ite_eq_right hyt, zero_mul, indicator_of_notMem (s := Ioc y x) fun h ↦ hyt h.1.le]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc,
      show Ioc 0 x ∩ Ioc y x = Ioc y x by
        ext t; simp only [mem_inter_iff, mem_Ioc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hy.trans h.1, h.2⟩, h⟩⟩,
      integral_mul_const, integral_Ioc_exp_trunc_eq hyx]
  · rw [ite_eq_right hyx, zero_mul]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [ite_eq_right fun h ↦ hyx (h.trans ht.2), zero_mul]

private lemma integral_Ioc_exp_mul_gigPDFReal (q : ℝ) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ∫ y in Ioc 0 x, Real.exp (a * y / 2) * ProbabilityTheory.gigPDFReal q a b y =
      ((a * b) ^ (q / 2) / (2 ^ (q + 1) * Real.besselK q (Real.sqrt (a * b)))) *
        Real.upperIncompleteGamma (-q) (b / (2 * x)) := by
  let c : ℝ := b / (2 * x)
  have hc : 0 < c := div_pos hb (mul_pos two_pos hx)
  let φ : ℝ → ℝ := fun t ↦ b / (2 * t)
  have himg : φ '' Ioi c = Ioo 0 x := by
    ext y; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : 0 < t := hc.trans ht
      refine ⟨div_pos hb (mul_pos two_pos ht0), (div_lt_iff₀ (mul_pos two_pos ht0)).mpr ?_⟩
      have h1 : b / (2 * x) * (2 * x) = b := div_mul_cancel₀ b (mul_pos two_pos hx).ne'
      nlinarith
    · intro hy
      refine ⟨b / (2 * y), div_lt_div_of_pos_left hb (mul_pos two_pos hy.1)
        (mul_lt_mul_of_pos_left hy.2 two_pos), by field_simp [hb.ne', hy.1.ne']⟩
  have hderiv : ∀ t ∈ Ioi c, HasDerivWithinAt φ (-(b / (2 * t ^ 2))) (Ioi c) t := by
    intro t ht
    have hfun : (fun u : ℝ ↦ (b / 2) * u⁻¹) = φ := funext fun u ↦ by dsimp [φ]; ring
    have hd := (hasDerivAt_inv (hc.trans ht).ne').const_mul (b / 2)
    rw [hfun] at hd
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn φ (Ioi c) := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    have h1 := (hc.trans ht₁).ne'
    have h2 := (hc.trans ht₂).ne'
    dsimp only [φ] at hEq
    field_simp [hb.ne', h1, h2] at hEq
    linarith
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun y ↦ Real.exp (a * y / 2) * ProbabilityTheory.gigPDFReal q a b y)
  rw [himg] at hsub
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, hsub]
  have hz : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hKq : Real.besselK q (Real.sqrt (a * b)) ≠ 0 := (Real.besselK_pos q hz).ne'
  set K : ℝ := (a * b) ^ (q / 2) / (2 ^ (q + 1) * Real.besselK q (Real.sqrt (a * b)))
  have hcongr : EqOn
      (fun t ↦ |-(b / (2 * t ^ 2))| •
        (Real.exp (a * φ t / 2) * ProbabilityTheory.gigPDFReal q a b (φ t)))
      (fun t ↦ K * (t ^ (-q - 1) * Real.exp (-t))) (Ioi c) := by
    intro t (ht : c < t)
    have ht0 : 0 < t := hc.trans ht
    have hφ_pos : 0 < φ t := div_pos hb (mul_pos two_pos ht0)
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hb (mul_pos two_pos (sq_pos_of_pos ht0))),
      ProbabilityTheory.gigPDFReal_of_pos q ha hb hφ_pos, ProbabilityTheory.gigNormConst_def]
    have hexp : Real.exp (a * φ t / 2) * Real.exp (-(a * φ t + b / φ t) / 2) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; dsimp only [φ]; field_simp [ht0.ne']; ring
    have hpow : (b / (2 * t ^ 2)) * (b / (2 * t)) ^ (q - 1) = (b / 2) ^ q * t ^ (-q - 1) := by
      have hbt : (b / (2 * t)) ^ (q - 1) = (b / 2) ^ (q - 1) * t ^ (1 - q) := by
        rw [show b / (2 * t) = (b / 2) / t by ring, Real.div_rpow (half_pos hb).le ht0.le,
          div_eq_mul_inv, ← Real.rpow_neg ht0.le, show -(q - 1) = 1 - q by ring]
      have ht2 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le]; norm_num
      have h1 : (b / 2) * (b / 2) ^ (q - 1) = (b / 2) ^ q := by
        nth_rw 1 [← Real.rpow_one (b / 2)]; rw [← Real.rpow_add (half_pos hb)]; congr 1; ring
      have h2 : t ^ (-2 : ℝ) * t ^ (1 - q) = t ^ (-q - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      calc
        (b / (2 * t ^ 2)) * (b / (2 * t)) ^ (q - 1)
          = ((b / 2) * (b / 2) ^ (q - 1)) * (t ^ (-2 : ℝ) * t ^ (1 - q)) := by
              rw [hbt, ← ht2]; ring
        _ = (b / 2) ^ q * t ^ (-q - 1) := by rw [h1, h2]
    have hconst : (b / 2) ^ q / (2 * (b / a) ^ (q / 2) * Real.besselK q (Real.sqrt (a * b))) =
        K := by
      rw [Real.div_rpow hb.le zero_le_two, Real.div_rpow hb.le ha.le]
      have h2q : (2 : ℝ) * (2 : ℝ) ^ q = (2 : ℝ) ^ (q + 1) := by
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]; rw [← Real.rpow_add two_pos, add_comm]
      have hbq : b ^ q / b ^ (q / 2) = b ^ (q / 2) := by
        rw [← Real.rpow_sub hb]; congr 1; ring
      have hbq2 : (b ^ (q / 2)) ^ 2 = b ^ q := by
        rw [← Real.rpow_natCast (b ^ (q / 2)) 2, ← Real.rpow_mul hb.le]; congr 1; ring
      dsimp only [K]
      rw [Real.mul_rpow ha.le hb.le, ← h2q, ← hbq]
      field_simp [hKq, (Real.rpow_pos_of_pos two_pos q).ne',
        (Real.rpow_pos_of_pos ha (q / 2)).ne', (Real.rpow_pos_of_pos hb (q / 2)).ne']
      exact hbq2
    calc
      b / (2 * t ^ 2) * (Real.exp (a * φ t / 2) *
          ((φ t) ^ (q - 1) * Real.exp (-(a * φ t + b / φ t) / 2) /
            (2 * (b / a) ^ (q / 2) * Real.besselK q (Real.sqrt (a * b)))))
        = (b / (2 * t ^ 2) * (b / (2 * t)) ^ (q - 1)) /
            (2 * (b / a) ^ (q / 2) * Real.besselK q (Real.sqrt (a * b))) *
            (Real.exp (a * φ t / 2) * Real.exp (-(a * φ t + b / φ t) / 2)) := by
              dsimp only [φ]; ring
      _ = K * (t ^ (-q - 1) * Real.exp (-t)) := by rw [hpow, hexp, ← hconst]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    ← Real.upperIncompleteGamma_eq_integral hc.le]

/-- Upper-incomplete-gamma correction term `I_p(x)` in the GIG CDF recurrence. -/
@[expose] def gigCdfRecurrenceTerm (p a b x : ℝ) : ℝ :=
  let w := gigMixWeight p a b
  (w * (a * b) ^ ((p - 2) / 2) / (2 ^ (p - 1) * Real.besselK (p - 2) (Real.sqrt (a * b)))) *
      Real.upperIncompleteGamma (2 - p) (b / (2 * x)) +
    ((1 - w) * (a * b) ^ ((p - 1) / 2) /
        (2 ^ p * Real.besselK (p - 1) (Real.sqrt (a * b)))) *
      Real.upperIncompleteGamma (1 - p) (b / (2 * x))

/-- Definitional unfolding of `gigCdfRecurrenceTerm`. -/
theorem gigCdfRecurrenceTerm_def (p a b x : ℝ) :
    gigCdfRecurrenceTerm p a b x =
      (gigMixWeight p a b * (a * b) ^ ((p - 2) / 2) /
          (2 ^ (p - 1) * Real.besselK (p - 2) (Real.sqrt (a * b)))) *
        Real.upperIncompleteGamma (2 - p) (b / (2 * x)) +
      ((1 - gigMixWeight p a b) * (a * b) ^ ((p - 1) / 2) /
          (2 ^ p * Real.besselK (p - 1) (Real.sqrt (a * b)))) *
        Real.upperIncompleteGamma (1 - p) (b / (2 * x)) := rfl

/-- Exact CDF recurrence for `ProbabilityTheory.gigMeasure p a b`, holding for all `p : ℝ`,
`0 < a`, `0 < b`, and `0 < x`. -/
theorem cdf_gigMeasure_recurrence {p a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure p a b) x =
      gigMixWeight p a b * ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure (p - 2) a b) x +
        (1 - gigMixWeight p a b) *
          ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure (p - 1) a b) x -
        Real.exp (-a * x / 2) * gigCdfRecurrenceTerm p a b x := by
  rw [cdf_gigMeasure_eq_integral_gigMix p ha hb hx]
  have hint_mix : IntegrableOn (gigMixPDFReal p a b) (Ioc 0 x) :=
    (integrable_gigMixPDFReal p a b).integrableOn
  have hint_exp_mix : IntegrableOn (fun y ↦ Real.exp (-a * x / 2) *
      (Real.exp (a * y / 2) * gigMixPDFReal p a b y)) (Ioc 0 x) :=
    (integrableOn_exp_mul_of_integrable (integrable_gigMixPDFReal p a b) a x).const_mul _
  have hcongr : EqOn
      (fun y ↦ (if y ≤ x then 1 - Real.exp (-(a / 2) * (x - y)) else 0) * gigMixPDFReal p a b y)
      ((Ioc 0 x).indicator fun y ↦ gigMixPDFReal p a b y - Real.exp (-a * x / 2) *
        (Real.exp (a * y / 2) * gigMixPDFReal p a b y)) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    by_cases hyx : y ≤ x
    · rw [ite_eq_left hyx, indicator_of_mem (mem_Ioc.mpr ⟨hy, hyx⟩)]
      have hexp : Real.exp (-(a / 2) * (x - y)) = Real.exp (-a * x / 2) * Real.exp (a * y / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    · rw [ite_eq_right hyx, zero_mul, indicator_of_notMem fun h ↦ hyx (mem_Ioc.mp h).2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self, integral_sub hint_mix hint_exp_mix, integral_const_mul]
  have h1 : ∫ y in Ioc 0 x, gigMixPDFReal p a b y =
      gigMixWeight p a b * ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure (p - 2) a b) x +
        (1 - gigMixWeight p a b) *
          ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure (p - 1) a b) x := by
    have hi2 := (ProbabilityTheory.integrable_gigPDFReal (p - 2) a b).integrableOn (s := Ioc 0 x)
    have hi1 := (ProbabilityTheory.integrable_gigPDFReal (p - 1) a b).integrableOn (s := Ioc 0 x)
    rw [setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ gigMixPDFReal_def p a b y,
      integral_add (hi2.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul,
      ← cdf_gigMeasure_eq_integral_Ioc (p - 2) ha hb hx,
      ← cdf_gigMeasure_eq_integral_Ioc (p - 1) ha hb hx]
  have h2 : ∫ y in Ioc 0 x, Real.exp (a * y / 2) * gigMixPDFReal p a b y =
      gigCdfRecurrenceTerm p a b x := by
    have hi2 :=
      integrableOn_exp_mul_of_integrable (ProbabilityTheory.integrable_gigPDFReal (p - 2) a b) a x
    have hi1 :=
      integrableOn_exp_mul_of_integrable (ProbabilityTheory.integrable_gigPDFReal (p - 1) a b) a x
    rw [setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
        rw [gigMixPDFReal_def, mul_add, ← mul_assoc, ← mul_assoc,
          mul_comm (Real.exp (a * y / 2)) (gigMixWeight p a b),
          mul_comm (Real.exp (a * y / 2)) (1 - gigMixWeight p a b), mul_assoc, mul_assoc],
      integral_add (hi2.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioc_exp_mul_gigPDFReal (p - 2) ha hb hx,
      integral_Ioc_exp_mul_gigPDFReal (p - 1) ha hb hx, gigCdfRecurrenceTerm_def,
      show -(p - 2) = 2 - p by ring, show -(p - 1) = 1 - p by ring,
      show p - 2 + 1 = p - 1 by ring, show p - 1 + 1 = p by ring]
    ring
  rw [h1, h2]

/-- Half-integer specialization of `cdf_gigMeasure_recurrence` at `p = (k : ℝ) + 1 / 2`. -/
theorem cdf_gigMeasure_halfInt_recurrence (k : ℤ) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure ((k : ℝ) + 1 / 2) a b) x =
      gigMixWeight ((k : ℝ) + 1 / 2) a b *
          ProbabilityTheory.cdf
            (ProbabilityTheory.gigMeasure (((k - 2 : ℤ) : ℝ) + 1 / 2) a b) x +
        (1 - gigMixWeight ((k : ℝ) + 1 / 2) a b) *
          ProbabilityTheory.cdf
            (ProbabilityTheory.gigMeasure (((k - 1 : ℤ) : ℝ) + 1 / 2) a b) x -
        Real.exp (-a * x / 2) * gigCdfRecurrenceTerm ((k : ℝ) + 1 / 2) a b x := by
  have h := cdf_gigMeasure_recurrence (p := (k : ℝ) + 1 / 2) ha hb hx
  push_cast
  simpa only [show (k : ℝ) + 1 / 2 - 2 = (k : ℝ) - 2 + 1 / 2 by ring,
    show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 + 1 / 2 by ring] using h

/-- Additive convolution decomposition of `GIG(p, a, b)` for `p > 1`: `gigMeasure p a b` is the
law of `Y + E` where `Y ~ gigMixMeasure p a b` and `E ~ Exp(a / 2)` independently. -/
theorem gigMeasure_eq_map_add_expMeasure {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.gigMeasure p a b =
      ((gigMixMeasure p a b).prod (ProbabilityTheory.expMeasure (a / 2))).map
        (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gigMeasure p ha hb
  have _ := isProbabilityMeasure_gigMixMeasure hp ha hb
  have _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (half_pos ha)
  change ProbabilityTheory.gigMeasure p a b =
    gigMixMeasure p a b ∗ ProbabilityTheory.expMeasure (a / 2)
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_conv]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_gigMeasure_of_nonpos p ha hb hx]
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_pos_gigMixMeasure p a b] with y hy
    change (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (a / 2)) : ℝ → ℝ) (x - y) = 0
    rw [ProbabilityTheory.cdf_expMeasure_eq (half_pos ha), ite_eq_right (not_le.mpr (by linarith))]
  · rw [cdf_gigMeasure_eq_integral_gigMix p ha hb hx]
    have hmeas : Measurable (fun y : ℝ ↦
        ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (a / 2)) (x - y)) :=
      (ProbabilityTheory.monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)
    have hbound : ∃ C, ∀ y,
        |ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (a / 2)) (x - y)| ≤ C :=
      ⟨1, fun y ↦ abs_le.mpr ⟨by
          have h0 := ProbabilityTheory.cdf_nonneg (ProbabilityTheory.expMeasure (a / 2)) (x - y)
          linarith,
        ProbabilityTheory.cdf_le_one _ _⟩⟩
    rw [integral_gigMixMeasure_eq hp ha hb hmeas hbound]
    have hzero : ∀ y ∉ Ioi (0 : ℝ),
        gigMixPDFReal p a b y *
          ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (a / 2)) (x - y) = 0 :=
      fun y hy ↦ by rw [gigMixPDFReal_of_nonpos p a b (not_lt.mp hy), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) hzero]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (_ : y ∈ Ioi (0 : ℝ)) ↦ ?_
    rw [ProbabilityTheory.cdf_expMeasure_eq (half_pos ha)]
    by_cases hyx : y ≤ x
    · rw [ite_eq_left (sub_nonneg.mpr hyx), ite_eq_left hyx, mul_comm, neg_mul]
    · rw [ite_eq_right (not_le.mpr (sub_neg.mpr (not_le.mp hyx))), ite_eq_right hyx, mul_zero,
        zero_mul]

/-- Random-variable form of the `p > 1` additive decomposition: if `Y ~ gigMixMeasure p a b` and
`E ~ Exp(a / 2)` are independent, then `Y + E ~ GIG(p, a, b)`. -/
theorem hasLaw_add_exp_of_gigMix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y E : Ω → ℝ} {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (hY : ProbabilityTheory.HasLaw Y (gigMixMeasure p a b) P)
    (hE : ProbabilityTheory.HasLaw E (ProbabilityTheory.expMeasure (a / 2)) P)
    (hIndep : ProbabilityTheory.IndepFun Y E P) :
    ProbabilityTheory.HasLaw (fun ω ↦ Y ω + E ω) (ProbabilityTheory.gigMeasure p a b) P := by
  have _ := isProbabilityMeasure_gigMixMeasure hp ha hb
  have _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (half_pos ha)
  have hsum : ProbabilityTheory.HasLaw (Y + E)
      (gigMixMeasure p a b ∗ ProbabilityTheory.expMeasure (a / 2)) P :=
    hIndep.hasLaw_add hY hE
  have hconv : gigMixMeasure p a b ∗ ProbabilityTheory.expMeasure (a / 2) =
      ProbabilityTheory.gigMeasure p a b :=
    (gigMeasure_eq_map_add_expMeasure hp ha hb).symm
  rw [hconv] at hsum
  simpa only [Pi.add_def] using hsum

/-! ### CDF reciprocity and inverse Gaussian base cases -/

/-- Reciprocity for the GIG CDF: `G_{q, a, b}(x) = 1 - G_{-q, b, a}(1 / x)` for `0 < x`. -/
theorem cdf_gigMeasure_reciprocity (q : ℝ) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure q a b) x =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure (-q) b a) (1 / x) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gigMeasure (-q) hb ha
  have hmap : ProbabilityTheory.gigMeasure q a b =
      (ProbabilityTheory.gigMeasure (-q) b a).map Inv.inv := by
    simpa only [neg_neg] using (ProbabilityTheory.map_inv_gigMeasure (-q) b a).symm
  rw [hmap, Measure.cdf_map _ Inv.inv measurable_inv.aemeasurable x]
  have hpre : Inv.inv ⁻¹' Iic x ∩ Ioi 0 = Ici (1 / x) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ici, one_div]
    constructor
    · intro ⟨hyx, hy0⟩; exact (inv_le_comm₀ hy0 hx).mp hyx
    · intro hy; have hy0 : 0 < y := lt_of_lt_of_le (inv_pos.mpr hx) hy
      exact ⟨(inv_le_comm₀ hx hy0).mp hy, hy0⟩
  have h1 : (Inv.inv ⁻¹' Iic x : Set ℝ) =ᵐ[ProbabilityTheory.gigMeasure (-q) b a]
      (Inv.inv ⁻¹' Iic x ∩ Ioi 0 : Set ℝ) := by
    filter_upwards [ProbabilityTheory.ae_pos_gigMeasure (-q) b a] with y hy
    exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
  rw [measureReal_congr (h1.trans (hpre ▸ Ioi_ae_eq_Ici.symm)),
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Closed-form CDF of `GIG(-1/2, a, b)`. -/
theorem cdf_gigMeasure_neg_one_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure (-1 / 2) a b) x =
      ProbabilityTheory.cdf
        (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (b / a)) b) x := by
  rw [gigMeasure_neg_one_half ha hb]

/-- Closed-form CDF of `GIG(1/2, a, b)` for `0 < x`. -/
theorem cdf_gigMeasure_one_half {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure (1 / 2) a b) x =
      1 - ProbabilityTheory.cdf
        (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (a / b)) a) (1 / x) := by
  rw [cdf_gigMeasure_reciprocity (1 / 2) ha hb hx, show -(1 / 2 : ℝ) = -1 / 2 by ring,
    gigMeasure_neg_one_half hb ha]

/-! ### Exact half-integer sampling measure and bottom-up CDF evaluation -/

private def rgigHalfNat : ℕ → ℝ → ℝ → Measure ℝ
  | 0, a, b => (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (a / b)) a).map Inv.inv
  | 1, a, b =>
    let w := gigMixWeight ((1 : ℕ) + 1 / 2) a b
    let mix := ENNReal.ofReal w •
        ((TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (b / a)) b).map Inv.inv).map
          Inv.inv +
      ENNReal.ofReal (1 - w) • rgigHalfNat 0 a b
    (mix.prod (ProbabilityTheory.expMeasure (a / 2))).map (fun z : ℝ × ℝ ↦ z.1 + z.2)
  | m + 2, a, b =>
    let w := gigMixWeight ((m + 2 : ℕ) + 1 / 2) a b
    let mix := ENNReal.ofReal w • rgigHalfNat m a b +
      ENNReal.ofReal (1 - w) • rgigHalfNat (m + 1) a b
    (mix.prod (ProbabilityTheory.expMeasure (a / 2))).map (fun z : ℝ × ℝ ↦ z.1 + z.2)

/-- Recursive probability measure corresponding to exact sampling from `GIG(k + 1 / 2, a, b)`
for `k : ℤ`. -/
def rgigHalfMeasure (k : ℤ) (a b : ℝ) : Measure ℝ :=
  if 0 ≤ k then rgigHalfNat k.toNat a b else (rgigHalfNat (-k - 1).toNat b a).map Inv.inv

/-- Negative half-integer recursion for `rgigHalfMeasure`. -/
theorem rgigHalfMeasure_neg {k : ℤ} (hk : k < 0) (a b : ℝ) :
    rgigHalfMeasure k a b = (rgigHalfMeasure (-k - 1) b a).map Inv.inv := by
  rw [rgigHalfMeasure, rgigHalfMeasure, ite_eq_right (not_le.mpr hk),
    ite_eq_left (by omega : 0 ≤ -k - 1)]

/-- Base case `k = 0` (`p = 1/2`) for `rgigHalfMeasure`. -/
theorem rgigHalfMeasure_zero (a b : ℝ) :
    rgigHalfMeasure 0 a b =
      (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (a / b)) a).map Inv.inv := by
  rw [rgigHalfMeasure, ite_eq_left le_rfl, Int.toNat_zero, rgigHalfNat]

/-- Positive-step recursion for `rgigHalfMeasure` at `k = (n : ℤ) + 1`. -/
theorem rgigHalfMeasure_succ_nat (n : ℕ) (a b : ℝ) :
    rgigHalfMeasure ((n : ℤ) + 1) a b =
      ((ENNReal.ofReal (gigMixWeight ((n + 1 : ℕ) + 1 / 2) a b) •
          rgigHalfMeasure ((n : ℤ) - 1) a b +
        ENNReal.ofReal (1 - gigMixWeight ((n + 1 : ℕ) + 1 / 2) a b) •
          rgigHalfMeasure n a b).prod
        (ProbabilityTheory.expMeasure (a / 2))).map (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_add, zero_sub]
    rw [rgigHalfMeasure, ite_eq_left (by omega : (0 : ℤ) ≤ 1),
      show (1 : ℤ).toNat = 1 by rfl, rgigHalfNat,
      rgigHalfMeasure, ite_eq_right (by omega : ¬ ((0 : ℤ) ≤ -1)),
      show (-(-1 : ℤ) - 1).toNat = 0 by rfl, rgigHalfMeasure,
      ite_eq_left (by omega : (0 : ℤ) ≤ 0), Int.toNat_zero, rgigHalfNat]
    rfl
  · rw [rgigHalfMeasure, ite_eq_left (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + 1),
      show (((m + 1 : ℕ) : ℤ) + 1).toNat = m + 2 by omega, rgigHalfNat,
      rgigHalfMeasure, ite_eq_left (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1),
      show (((m + 1 : ℕ) : ℤ) - 1).toNat = m by omega,
      rgigHalfMeasure, ite_eq_left (by omega : (0 : ℤ) ≤ (m + 1 : ℕ)),
      show ((m + 1 : ℕ) : ℤ).toNat = m + 1 by omega]

private lemma rgigHalfNat_eq_gigMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ n : ℕ, rgigHalfNat n a b = ProbabilityTheory.gigMeasure ((n : ℝ) + 1 / 2) a b
  | 0 => by rw [rgigHalfNat, Nat.cast_zero, zero_add, gigMeasure_one_half ha hb]
  | 1 => by
    have hp : (1 : ℝ) < ((1 : ℕ) : ℝ) + 1 / 2 := by norm_num
    have hinv_inv :
        ((TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (b / a)) b).map Inv.inv).map
          Inv.inv = ProbabilityTheory.gigMeasure (-1 / 2) a b := by
      rw [Measure.map_map measurable_inv measurable_inv,
        show Inv.inv ∘ (Inv.inv : ℝ → ℝ) = id from funext inv_inv, Measure.map_id,
        gigMeasure_neg_one_half ha hb]
    have hbase := rgigHalfNat_eq_gigMeasure ha hb 0
    have hmix : ENNReal.ofReal (gigMixWeight ((1 : ℕ) + 1 / 2) a b) •
          ((TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (b / a)) b).map Inv.inv).map
            Inv.inv +
          ENNReal.ofReal (1 - gigMixWeight ((1 : ℕ) + 1 / 2) a b) • rgigHalfNat 0 a b =
          gigMixMeasure ((1 : ℕ) + 1 / 2) a b := by
      rw [hinv_inv, hbase, gigMixMeasure_def]; norm_num
    rw [rgigHalfNat, hmix, ← gigMeasure_eq_map_add_expMeasure hp ha hb]
  | m + 2 => by
    have hm := rgigHalfNat_eq_gigMeasure ha hb m
    have hm1 := rgigHalfNat_eq_gigMeasure ha hb (m + 1)
    have hp : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
    have hmix : ENNReal.ofReal (gigMixWeight ((m + 2 : ℕ) + 1 / 2) a b) • rgigHalfNat m a b +
          ENNReal.ofReal (1 - gigMixWeight ((m + 2 : ℕ) + 1 / 2) a b) •
            rgigHalfNat (m + 1) a b = gigMixMeasure ((m + 2 : ℕ) + 1 / 2) a b := by
      rw [hm, hm1, gigMixMeasure_def]; push_cast
      rw [show (m : ℝ) + 2 + 1 / 2 - 2 = (m : ℝ) + 1 / 2 by ring,
        show (m : ℝ) + 2 + 1 / 2 - 1 = (m : ℝ) + 1 + 1 / 2 by ring]
    rw [rgigHalfNat, hmix, ← gigMeasure_eq_map_add_expMeasure hp ha hb]

/-- Exact correctness of `rgigHalfMeasure`: for all `0 < a`, `0 < b`, and `k : ℤ`,
`rgigHalfMeasure k a b = ProbabilityTheory.gigMeasure ((k : ℝ) + 1 / 2) a b`. -/
theorem rgigHalfMeasure_eq_gigMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℤ) :
    rgigHalfMeasure k a b = ProbabilityTheory.gigMeasure ((k : ℝ) + 1 / 2) a b := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [rgigHalfMeasure, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]
    exact rgigHalfNat_eq_gigMeasure ha hb k
  · rw [rgigHalfMeasure, ite_eq_right hk, rgigHalfNat_eq_gigMeasure hb ha (-k - 1).toNat,
      ProbabilityTheory.map_inv_gigMeasure]
    have hcast : ((-k - 1).toNat : ℝ) = -(k : ℝ) - 1 := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -k - 1))
    rw [hcast, show -(-((k : ℝ)) - 1 + 1 / 2) = (k : ℝ) + 1 / 2 by ring]

private def pgigHalfBase (x a b : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf
    (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (a / b)) a) (1 / x)

private def pgigStep (x a b : ℝ) (j : ℕ) (st : ℝ × ℝ) : ℝ × ℝ :=
  let p : ℝ := (j + 1 : ℕ) + 1 / 2
  let w : ℝ := gigMixWeight p a b
  (st.2, w * st.1 + (1 - w) * st.2 - Real.exp (-a * x / 2) * gigCdfRecurrenceTerm p a b x)

private def pgigLoop (x a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1 - pgigHalfBase (1 / x) b a, pgigHalfBase x a b)
  | j + 1 => pgigStep x a b j (pgigLoop x a b j)

/-- Bottom-up dynamic-programming evaluator for the half-integer GIG CDF `G_{k + 1 / 2}(x)`,
using the repaired `p = 1/2` inverse Gaussian base case `1 - cdf (InvGauss(√(a/b), a)) (1 / x)`. -/
def pgigHalf (x : ℝ) (k : ℤ) (a b : ℝ) : ℝ :=
  if k < 0 then 1 - (pgigLoop (1 / x) b a (-k - 1).toNat).2 else (pgigLoop x a b k.toNat).2

private lemma pgigLoop_eq_cdf {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    ∀ n : ℕ, pgigLoop x a b n =
      (ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure ((n : ℝ) - 1 / 2) a b) x,
        ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure ((n : ℝ) + 1 / 2) a b) x)
  | 0 => by
    rw [pgigLoop, Nat.cast_zero, zero_sub, zero_add, pgigHalfBase, pgigHalfBase,
      cdf_gigMeasure_one_half ha hb hx, show (1 : ℝ) / (1 / x) = x by field_simp [hx.ne'],
      sub_sub_cancel, show -(1 / 2 : ℝ) = -1 / 2 by ring, cdf_gigMeasure_neg_one_half ha hb x]
  | j + 1 => by
    have ih := pgigLoop_eq_cdf hx ha hb j
    rw [pgigLoop, ih, pgigStep]
    congr 1
    · push_cast; ring_nf
    · have hrec := cdf_gigMeasure_recurrence (p := ((j + 1 : ℕ) : ℝ) + 1 / 2) ha hb hx
      push_cast at hrec ⊢
      rw [show (j : ℝ) + 1 + 1 / 2 - 2 = (j : ℝ) - 1 / 2 by ring,
        show (j : ℝ) + 1 + 1 / 2 - 1 = (j : ℝ) + 1 / 2 by ring] at hrec
      exact hrec.symm

/-- Exact correctness of `pgigHalf`: for all `0 < x`, `0 < a`, `0 < b`, and `k : ℤ`,
`pgigHalf x k a b = ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure ((k : ℝ) + 1 / 2) a b) x`.
-/
theorem pgigHalf_eq_cdf {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (k : ℤ) :
    pgigHalf x k a b =
      ProbabilityTheory.cdf (ProbabilityTheory.gigMeasure ((k : ℝ) + 1 / 2) a b) x := by
  by_cases hk : k < 0
  · rw [pgigHalf, ite_eq_left hk, pgigLoop_eq_cdf (one_div_pos.mpr hx) hb ha (-k - 1).toNat]
    have hcast : ((-k - 1).toNat : ℝ) = -(k : ℝ) - 1 := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -k - 1))
    rw [hcast, show -(k : ℝ) - 1 + 1 / 2 = -((k : ℝ) + 1 / 2) by ring,
      ← cdf_gigMeasure_reciprocity ((k : ℝ) + 1 / 2) ha hb hx]
  · have hk0 : 0 ≤ k := not_lt.mp hk
    lift k to ℕ using hk0
    rw [pgigHalf, ite_eq_right (not_lt.mpr (Int.natCast_nonneg k)), Int.toNat_natCast,
      pgigLoop_eq_cdf hx ha hb k]
    simp

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Closed form for the `p = 3/2` mixture weight: `w = √(a * b) / (1 + √(a * b))`. -/
theorem gigMixWeight_three_halves {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigMixWeight (3 / 2) a b = Real.sqrt (a * b) / (1 + Real.sqrt (a * b)) := by
  have hz : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [gigMixWeight_def, show (3 / 2 : ℝ) - 2 = -(1 / 2) by ring,
    Real.besselK_neg_left, Real.besselK_one_half hz, Real.besselK_three_halves hz]
  have hpos : Real.sqrt (π / (2 * Real.sqrt (a * b))) * Real.exp (-Real.sqrt (a * b)) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_ne_zero _)
  field_simp [hpos, hz.ne']; ring

/-- Concrete mixture weight evaluation at `a = 2, b = 2`: `gigMixWeight (3 / 2) 2 2 = 2 / 3`. -/
theorem gigMixWeight_three_halves_two_two : gigMixWeight (3 / 2) 2 2 = 2 / 3 := by
  rw [gigMixWeight_three_halves two_pos two_pos,
    show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

/-- Concrete probability witness `IsProbabilityMeasure (gigMixMeasure (3 / 2) 2 2)`. -/
theorem isProbabilityMeasure_gigMixMeasure_three_halves_two_two :
    IsProbabilityMeasure (gigMixMeasure (3 / 2) 2 2) :=
  isProbabilityMeasure_gigMixMeasure (by norm_num) two_pos two_pos

/-- Concrete sampler witness at `k = 1, a = 2, b = 2`: `rgigHalfMeasure 1 2 2 = GIG(3/2, 2, 2)`.
-/
theorem rgigHalfMeasure_one_two_two_eq :
    rgigHalfMeasure 1 2 2 = ProbabilityTheory.gigMeasure (3 / 2) 2 2 := by
  have h := rgigHalfMeasure_eq_gigMeasure two_pos two_pos 1
  rwa [show ((1 : ℤ) : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h

end Papers.arxiv_2401_00749

end
