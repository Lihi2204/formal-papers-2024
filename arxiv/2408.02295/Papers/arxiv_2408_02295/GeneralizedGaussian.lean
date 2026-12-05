module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyeon Kim, Joonhun Lee, Namhoon Cho,
   Sungjun Han, Wooseop Hwang, "Generalized Gaussian Temporal Difference Error for
   Uncertainty-aware Reinforcement Learning", arXiv:2408.02295 (v1),
   https://arxiv.org/abs/2408.02295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic
public import TauCeti.Probability.Distributions.GeneralizedNormal.Moments
public import TauCeti.Probability.Distributions.GeneralizedNormal.Relations

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Generalized Gaussian Distribution: Exact NLL, Moments, and CDF Symmetry

This module builds on the canonical generalized normal density and law
`TauCeti.Probability.generalizedNormalPDFReal` and `TauCeti.Probability.generalizedNormalMeasure`
(which already provide integrability, normalization, probability-measure instances, moments, and
identifications with `TauCeti.Probability.laplaceMeasure` at $\beta = 1$ and
`ProbabilityTheory.gaussianReal` at $\beta = 2$) to define the paper's exact negative
log-likelihood, closed-form variance and excess kurtosis, fourth central moment, finite-$L^p$
membership, and symmetric CDF identities from Section 3.1 (`ssec:ggd`), Theorem 1 (`thm:ggd-nll`),
and Appendix D (`apdx:impl`) of `arXiv:2408.02295v1`.

## Main declarations

* `ggdNLL`, `ggdNLL_eq`, `ggdNLL_zero_one`: exact negative log-likelihood
  $-\log p_{\mathrm{GGD}}(\delta; \mu, \alpha, \beta)$ and its finite closed form for all
  $\alpha > 0$, $\beta > 0$, and $\delta \in \mathbb{R}$.
* `ggdVariance`, `ggdExcessKurtosis`: closed-form variance
  $\alpha^2 \Gamma(3/\beta)/\Gamma(1/\beta)$ and excess kurtosis
  $\Gamma(5/\beta)\Gamma(1/\beta)/\Gamma(3/\beta)^2 - 3$, with Gaussian ($\beta = 2$) and
  Laplace ($\beta = 1$) evaluations.
* `variance_id_generalizedNormalMeasure_eq_ggdVariance`,
  `centralMoment_four_generalizedNormalMeasure`, `excessKurtosis_generalizedNormalMeasure`,
  `memLp_id_generalizedNormalMeasure`: moment and $L^p$ bridges on
  `TauCeti.Probability.generalizedNormalMeasure`.
* `cdf_generalizedNormalMeasure_eq_integral`, `cdf_generalizedNormalMeasure_zero_neg`,
  `cdf_generalizedNormalMeasure_zero_at_zero`: symmetric CDF identities for Theorem 2.

## Source correspondence

* `main.tex` (`arXiv:2408.02295v1`):
  - Section 3.1 (`\label{ssec:ggd}`): GGD PDF, excess kurtosis $\kappa$, variance $\sigma^2$.
  - Theorem 1 (`\label{thm:ggd-nll}`, normalization & finite NLL part) and Appendix C.1
    (`\label{apdx:proof:ggd-nll}`).
  - Appendix D (`\label{apdx:impl}`): exact unit-scale NLL formula.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2408_02295

/-! ### Exact Negative Log-Likelihood -/

/-- Exact negative log-likelihood $-\log p_{\mathrm{GGD}}(\delta; \mu, \alpha, \beta)$ of a
residual $\delta \in \mathbb{R}$ under `TauCeti.Probability.generalizedNormalPDFReal`. -/
@[expose] def ggdNLL (μ α β δ : ℝ) : ℝ :=
  -Real.log (TauCeti.Probability.generalizedNormalPDFReal μ α β δ)

lemma ggdNLL_def (μ α β δ : ℝ) :
    ggdNLL μ α β δ = -Real.log (TauCeti.Probability.generalizedNormalPDFReal μ α β δ) := rfl

/-- **Theorem 1 (Finite NLL part, `thm:ggd-nll`)**: for every $\mu \in \mathbb{R}$,
$\alpha > 0$, $\beta > 0$, and finite residual $\delta \in \mathbb{R}$, the exact negative
log-likelihood is finite and equals
$(|\delta - \mu|/\alpha)^\beta - \log\beta + \log(2\alpha) + \log\Gamma(1/\beta)$. -/
theorem ggdNLL_eq (μ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ : ℝ) :
    ggdNLL μ α β δ =
      (|δ - μ| / α) ^ β - Real.log β + Real.log (2 * α) + Real.log (Real.Gamma (1 / β)) := by
  have hγ : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)
  have hpref : 0 < β / (2 * α * Real.Gamma β⁻¹) := by
    rw [one_div] at hγ
    positivity
  have hexp : 0 < Real.exp (-|(δ - μ) / α| ^ β) := Real.exp_pos _
  rw [ggdNLL_def, TauCeti.Probability.generalizedNormalPDFReal_of_pos hα hβ,
    Real.log_mul hpref.ne' hexp.ne', Real.log_div hβ.ne' (by positivity),
    Real.log_mul (by positivity) (by rw [← one_div]; exact hγ.ne'),
    Real.log_exp, abs_div, abs_of_pos hα, one_div]
  ring

/-- Unit-scale zero-location GGD NLL formula from Appendix D (`apdx:impl`). -/
theorem ggdNLL_zero_one {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    ggdNLL 0 1 β δ = |δ| ^ β - Real.log β + Real.log 2 + Real.log (Real.Gamma (1 / β)) := by
  simpa using ggdNLL_eq 0 zero_lt_one hβ δ

/-! ### Symmetry and Cumulative Distribution Function -/

/-- Normalization of the generalized normal PDF: its integral over `ℝ` is `1`. -/
theorem integral_generalizedNormalPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) :
    ∫ t : ℝ, TauCeti.Probability.generalizedNormalPDFReal μ α β t = 1 := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hα hβ μ
  have h1 : (TauCeti.Probability.generalizedNormalMeasure μ α β) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.generalizedNormalMeasure_eq_withDensity,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  simp_rw [TauCeti.Probability.generalizedNormalPDF_eq_ofReal] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.Probability.integrable_generalizedNormalPDFReal μ α β)
      (.of_forall fun t ↦ TauCeti.Probability.generalizedNormalPDFReal_nonneg μ α β t)] at h1
  have hnonneg : 0 ≤ ∫ t : ℝ, TauCeti.Probability.generalizedNormalPDFReal μ α β t :=
    integral_nonneg fun t ↦ TauCeti.Probability.generalizedNormalPDFReal_nonneg μ α β t
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_one] at h2

lemma generalizedNormalPDFReal_zero_neg (α β x : ℝ) :
    TauCeti.Probability.generalizedNormalPDFReal 0 α β (-x) =
      TauCeti.Probability.generalizedNormalPDFReal 0 α β x := by
  by_cases h : 0 < α ∧ 0 < β
  · simp [TauCeti.Probability.generalizedNormalPDFReal_of_pos h.1 h.2, neg_div]
  · simp [TauCeti.Probability.generalizedNormalPDFReal_of_not_pos h]

theorem cdf_generalizedNormalMeasure_eq_integral (μ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure μ α β) x =
      ∫ t in Iic x, TauCeti.Probability.generalizedNormalPDFReal μ α β t := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hα hβ μ
  rw [ProbabilityTheory.cdf_eq_real, TauCeti.Probability.generalizedNormalMeasure_eq_withDensity,
    measureReal_def, withDensity_apply _ measurableSet_Iic]
  simp_rw [TauCeti.Probability.generalizedNormalPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.Probability.integrable_generalizedNormalPDFReal μ α β).integrableOn
      (.of_forall fun t ↦ TauCeti.Probability.generalizedNormalPDFReal_nonneg μ α β t),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦
      TauCeti.Probability.generalizedNormalPDFReal_nonneg μ α β t)]

/-- Symmetry of the zero-mean GGD cumulative distribution function: $F(-x) = 1 - F(x)$. -/
theorem cdf_generalizedNormalMeasure_zero_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure 0 α β) (-x) =
      1 - ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure 0 α β) x := by
  have hint := TauCeti.Probability.integrable_generalizedNormalPDFReal 0 α β
  rw [cdf_generalizedNormalMeasure_eq_integral 0 hα hβ (-x),
    cdf_generalizedNormalMeasure_eq_integral 0 hα hβ x]
  have hneg_pre : Neg.neg ⁻¹' Iio (-x) = Ioi x := by ext t; simp
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (TauCeti.Probability.generalizedNormalPDFReal 0 α β) (Iio (-x))
  rw [hneg_pre] at hmp
  have hIio :
      ∫ t in Ioi x, TauCeti.Probability.generalizedNormalPDFReal 0 α β t =
        ∫ t in Iic (-x), TauCeti.Probability.generalizedNormalPDFReal 0 α β t := by
    rw [integral_Iic_eq_integral_Iio, ← hmp]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (generalizedNormalPDFReal_zero_neg α β t).symm
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := x)
  rw [integral_generalizedNormalPDFReal_eq_one hα hβ 0] at hsplit
  linarith

/-- At $x = 0$, the zero-mean GGD cumulative distribution function equals $1 / 2$ for every
$\alpha > 0$ and $\beta > 0$. -/
theorem cdf_generalizedNormalMeasure_zero_at_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure 0 α β) 0 = 1 / 2 := by
  have h := cdf_generalizedNormalMeasure_zero_neg hα hβ 0
  rw [neg_zero] at h
  linarith

/-! ### Closed-Form Variance, Excess Kurtosis, and Moment Bridges -/

/-- Closed-form variance $\sigma^2(\alpha, \beta) = \alpha^2 \Gamma(3/\beta) / \Gamma(1/\beta)$
of $\mathrm{GGD}(0, \alpha, \beta)$ (Section 3.1 / Remarks 2–3). -/
@[expose] def ggdVariance (α β : ℝ) : ℝ :=
  α ^ 2 * (Real.Gamma (3 / β) / Real.Gamma (1 / β))

lemma ggdVariance_def (α β : ℝ) :
    ggdVariance α β = α ^ 2 * (Real.Gamma (3 / β) / Real.Gamma (1 / β)) := rfl

lemma ggdVariance_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < ggdVariance α β := by
  have h1 : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)
  have h3 : 0 < Real.Gamma (3 / β) := Real.Gamma_pos_of_pos (div_pos (by norm_num) hβ)
  rw [ggdVariance_def]
  positivity

/-- Closed-form excess kurtosis
$\kappa(\beta) = \frac{\Gamma(5/\beta)\Gamma(1/\beta)}{\Gamma(3/\beta)^2} - 3$
of $\mathrm{GGD}(0, \alpha, \beta)$ (Section 3.1). -/
@[expose] def ggdExcessKurtosis (β : ℝ) : ℝ :=
  Real.Gamma (5 / β) * Real.Gamma (1 / β) / Real.Gamma (3 / β) ^ 2 - 3

lemma ggdExcessKurtosis_def (β : ℝ) :
    ggdExcessKurtosis β =
      Real.Gamma (5 / β) * Real.Gamma (1 / β) / Real.Gamma (3 / β) ^ 2 - 3 := rfl

/-- Every finite $L^p$ norm of `id` under `TauCeti.Probability.generalizedNormalMeasure 0 α β` is
finite for $\alpha > 0$ and $\beta > 0$. -/
theorem memLp_id_generalizedNormalMeasure {p : ℝ≥0∞} (hp : p ≠ ⊤) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    MemLp (id : ℝ → ℝ) p (TauCeti.Probability.generalizedNormalMeasure 0 α β) := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hα hβ 0
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp aestronglyMeasurable_id]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hint : Integrable (fun x : ℝ ↦ |x| ^ p.toReal)
        (TauCeti.Probability.generalizedNormalMeasure 0 α β) := by
      simpa using (TauCeti.Probability.integrable_rpow_abs_sub_generalizedNormalMeasure_iff
        (q := p.toReal) hα hβ 0).mpr (by linarith)
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)] at hfin
    refine hfin.trans_eq' (lintegral_congr fun x ↦ ?_)
    rw [id_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by positivity)]

/-- Bridge rewriting `TauCeti.Probability.variance_id_generalizedNormalMeasure` into
`ggdVariance α β`. -/
theorem variance_id_generalizedNormalMeasure_eq_ggdVariance (μ : ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.variance id (TauCeti.Probability.generalizedNormalMeasure μ α β) =
      ggdVariance α β := by
  rw [TauCeti.Probability.variance_id_generalizedNormalMeasure hα hβ μ,
    ggdVariance_def, one_div, mul_div_assoc]

/-- Fourth central moment of $X \sim \mathrm{GGD}(\mu, \alpha, \beta)$ equals
$\alpha^4 \Gamma(5/\beta) / \Gamma(1/\beta)$. -/
theorem centralMoment_four_generalizedNormalMeasure (μ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.centralMoment id 4 (TauCeti.Probability.generalizedNormalMeasure μ α β) =
      α ^ 4 * (Real.Gamma (5 / β) / Real.Gamma (1 / β)) := by
  have hev := TauCeti.Probability.integral_pow_sub_generalizedNormalMeasure_of_even
    (n := 4) hα hβ (by decide) μ
  simp only [ProbabilityTheory.centralMoment,
    TauCeti.Probability.integral_id_generalizedNormalMeasure hα hβ μ, Pi.pow_apply, Pi.sub_apply,
    id_eq]
  norm_num at hev
  rw [hev, one_div, mul_div_assoc]

/-- Scale invariance of excess kurtosis: for every $\mu \in \mathbb{R}$, $\alpha > 0$, and
$\beta > 0$, the excess kurtosis $\mu_4 / \sigma^4 - 3$ of
`TauCeti.Probability.generalizedNormalMeasure μ α β` equals `ggdExcessKurtosis β`. -/
theorem excessKurtosis_generalizedNormalMeasure (μ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.centralMoment id 4 (TauCeti.Probability.generalizedNormalMeasure μ α β) /
        ProbabilityTheory.variance id (TauCeti.Probability.generalizedNormalMeasure μ α β) ^ 2 - 3 =
      ggdExcessKurtosis β := by
  rw [centralMoment_four_generalizedNormalMeasure μ hα hβ,
    variance_id_generalizedNormalMeasure_eq_ggdVariance μ hα hβ, ggdVariance_def,
    ggdExcessKurtosis_def]
  have h1 : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)).ne'
  have h3 : Real.Gamma (3 / β) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos (by norm_num) hβ)).ne'
  field_simp [hα.ne', h1, h3]

/-- Gaussian specialization ($\beta = 2$): variance is $\alpha^2 / 2$
and excess kurtosis is $0$. -/
@[simp]
theorem ggdVariance_two (α : ℝ) : ggdVariance α 2 = α ^ 2 / 2 := by
  rw [ggdVariance_def, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  have hγ : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hγ]

@[simp]
theorem ggdExcessKurtosis_two : ggdExcessKurtosis 2 = 0 := by
  rw [ggdExcessKurtosis_def,
    show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hγ : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hγ]
  ring

/-- Laplace specialization ($\beta = 1$): variance is $2 \alpha^2$
and excess kurtosis is $3$. -/
@[simp]
theorem ggdVariance_one (α : ℝ) : ggdVariance α 1 = 2 * α ^ 2 := by
  rw [ggdVariance_def, div_one, div_one, Real.Gamma_one, div_one,
    show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num; ring

@[simp]
theorem ggdExcessKurtosis_one : ggdExcessKurtosis 1 = 3 := by
  rw [ggdExcessKurtosis_def, div_one, div_one, div_one, Real.Gamma_one,
    show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

end Papers.arxiv_2408_02295
