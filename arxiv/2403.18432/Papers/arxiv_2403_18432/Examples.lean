module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Reuter, Rainer Schwabe, "Poisson
   Regression in one Covariate on Massive Data", arXiv:2403.18432,
   https://arxiv.org/abs/2403.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18432.Efficiency
public import Papers.arxiv_2403_18432.SupportCharacterization

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Exponential and Uniform Examples and $D$-Efficiency Asymptotics

This module formalizes Section 3 Example 3.1 (exponentially distributed covariate), Section 3
Example 3.2 (uniformly distributed covariate), Section 4 Example 4.1 ($D$-efficiency scale
invariance, asymptotic efficiency as $\beta_1 \to -\infty$, and parameter misspecification),
and non-vacuous joint-hypothesis benchmarks for univariate Poisson regression subsampling.

## Source correspondence

From `ManuskriptPoisson.tex`:

- Section 3, Example 3.1 (`\label{example:Exp}`, lines 399–550): `expDensity`,
  `isCovariateDensity_expDensity`, `hasFiniteTiltMoment_expDensity`, `covariateCdf_expDensity`,
  `covariateQuantile_expDensity`, `expTailMoment`, `integral_Ioi_expDensity_eq_expTailMoment`,
  `designMoment_exp_twoInterval`, `designMoment_exp_oneInterval`,
  `isLocallyDOptimalSubsampling_exp_scale`.
- Section 3, Example 3.2 (`\label{example:Unif}`, lines 552–675): `unifDensity`,
  `isCovariateDensity_unifDensity`, `hasFiniteTiltMoment_unifDensity`, `covariateCdf_unifDensity`,
  `covariateQuantile_unifDensity`, `unifAntiderivMoment`,
  `integral_Icc_unifDensity_eq_unifAntiderivMoment`, `designMoment_unif_twoInterval`,
  `designMoment_unif_oneInterval`, `isLocallyDOptimalSubsampling_unif_posSlope_of_negSlope`,
  `isLocallyDOptimalSubsampling_unif_affine`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2403_18432

/-! ### 1. Example 3.1: Exponentially Distributed Covariate -/

/-- Lebesgue density $f_X(x) = \lambda \exp(-\lambda x) \mathbf{1}_{[0, \infty)}(x)$ of an
exponentially distributed covariate with rate $\lambda > 0$ (Example 3.1, line 401). -/
def expDensity (lam : ℝ) : ℝ → ℝ :=
  fun x ↦ if 0 ≤ x then lam * Real.exp (-lam * x) else 0

theorem expDensity_def (lam : ℝ) :
    expDensity lam = fun x ↦ if 0 ≤ x then lam * Real.exp (-lam * x) else 0 := by
  funext x; rw [expDensity]

@[simp, grind =]
theorem expDensity_apply (lam x : ℝ) :
    expDensity lam x = if 0 ≤ x then lam * Real.exp (-lam * x) else 0 := by
  rw [expDensity_def]

theorem expDensity_of_nonneg (lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    expDensity lam x = lam * Real.exp (-lam * x) := by
  rw [expDensity_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem expDensity_of_neg (lam : ℝ) {x : ℝ} (hx : x < 0) :
    expDensity lam x = 0 := by
  rw [expDensity_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

@[fun_prop]
theorem measurable_expDensity (lam : ℝ) : Measurable (expDensity lam) := by
  rw [expDensity_def]
  exact (measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))).ite measurableSet_Ici
    measurable_const

private theorem designOfDensity_expDensity (lam : ℝ) :
    designOfDensity (expDensity lam) = ProbabilityTheory.expMeasure lam := by
  rw [designOfDensity_def, TauCeti.Probability.expMeasure_eq_withDensity]
  congr 1; ext x; rw [exponentialPDF_eq, expDensity_apply, neg_mul]

theorem isCovariateDensity_expDensity {lam : ℝ} (hlam : 0 < lam) :
    IsCovariateDensity (expDensity lam) := by
  have hprob : IsProbabilityMeasure (designOfDensity (expDensity lam)) := by
    rw [designOfDensity_expDensity]; exact ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have hnn : ∀ x : ℝ, 0 ≤ expDensity lam x := fun x ↦ by
    rw [expDensity_apply]; split_ifs
    · exact mul_nonneg hlam.le (Real.exp_nonneg _)
    · exact le_rfl
  rw [isCovariateDensity_def]
  refine ⟨measurable_expDensity lam, hnn, ?_⟩
  have huniv := hprob.measure_univ
  have hlint_ne : (∫⁻ x : ℝ, ENNReal.ofReal (expDensity lam x)) ≠ ⊤ := by
    have h1 := hprob.measure_univ
    rw [designOfDensity_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [h1]; exact ENNReal.one_ne_top
  have hint : Integrable (expDensity lam) :=
    ⟨(measurable_expDensity lam).aestronglyMeasurable,
      by simpa [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)] using hlint_ne.lt_top⟩
  rw [designOfDensity_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

theorem covariateCdf_expDensity {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    covariateCdf (expDensity lam) x = if x < 0 then 0 else 1 - Real.exp (-lam * x) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have hioi := Measure.measureReal_Ioi_eq_one_sub_cdf (ProbabilityTheory.expMeasure lam) x
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hlam x] at hioi
  rw [covariateCdf_def, designOfDensity_expDensity lam]
  split_ifs at hioi ⊢ with hx1 hx2
  · linarith
  · linarith
  · rw [neg_mul]; linarith
  · rw [neg_mul]; linarith

theorem covariateQuantile_expDensity {lam α : ℝ} (hlam : 0 < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    covariateQuantile (expDensity lam) α = -Real.log (1 - α) / lam := by
  have hf : IsCovariateDensity (expDensity lam) := isCovariateDensity_expDensity hlam
  have hprob := hf.isProbabilityMeasure
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hle : ∀ z : ℝ,
      covariateQuantile (expDensity lam) α ≤ z ↔ -Real.log (1 - α) / lam ≤ z := by
    intro z
    rw [covariateQuantile_def, Measure.quantile_le_iff _ hα.1 hα.2, ← covariateCdf_def,
      covariateCdf_expDensity hlam]
    split_ifs with hz
    · refine ⟨fun h ↦ by linarith [hα.1], fun h ↦ ?_⟩
      have hlog : Real.log (1 - α) < 0 := Real.log_neg h1α (by linarith [hα.1])
      have hpos : 0 < -Real.log (1 - α) / lam := div_pos (neg_pos.mpr hlog) hlam
      linarith
    · push Not at hz
      have h1 : α ≤ 1 - Real.exp (-lam * z) ↔ Real.exp (-lam * z) ≤ 1 - α := by
        constructor <;> intro h <;> linarith
      rw [h1]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hlog := Real.log_le_log (Real.exp_pos _) h
        rw [Real.log_exp] at hlog; rw [div_le_iff₀ hlam]; linarith
      · rw [div_le_iff₀ hlam] at h
        have hexp := Real.exp_le_exp.mpr (by linarith : -lam * z ≤ Real.log (1 - α))
        rwa [Real.exp_log h1α] at hexp
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Closed-form exponential tail moments $g_k(t) = \int_t^\infty x^k \exp(\beta_1 x) f_X(x)\,dx$
for $k \in \{0, 1, 2\}$, $t \ge 0$, and $\beta_1 < \lambda$ (Example 3.1, lines 405–412). -/
def expTailMoment (lam β₁ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ (lam / (lam - β₁)) * Real.exp (-(lam - β₁) * t)
  | 1 => fun t ↦ (t + 1 / (lam - β₁)) * expTailMoment lam β₁ 0 t
  | _ + 2 => fun t ↦
      t ^ 2 * expTailMoment lam β₁ 0 t + (2 / (lam - β₁)) * expTailMoment lam β₁ 1 t

theorem expTailMoment_zero (lam β₁ t : ℝ) :
    expTailMoment lam β₁ 0 t = (lam / (lam - β₁)) * Real.exp (-(lam - β₁) * t) := by
  conv_lhs => rw [expTailMoment]

theorem expTailMoment_one (lam β₁ t : ℝ) :
    expTailMoment lam β₁ 1 t = (t + 1 / (lam - β₁)) * expTailMoment lam β₁ 0 t := by
  conv_lhs => rw [expTailMoment]

theorem expTailMoment_two (lam β₁ t : ℝ) :
    expTailMoment lam β₁ 2 t =
      t ^ 2 * expTailMoment lam β₁ 0 t + (2 / (lam - β₁)) * expTailMoment lam β₁ 1 t := by
  conv_lhs => rw [expTailMoment]

private lemma hasDerivAt_neg_expTailMoment {lam β₁ : ℝ} (hβ₁ : β₁ < lam)
    {k : ℕ} (hk : k ≤ 2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -expTailMoment lam β₁ k t)
      (x ^ k * Real.exp (β₁ * x) * (lam * Real.exp (-lam * x))) x := by
  have hr : lam - β₁ ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ -(lam - β₁) * t) (-(lam - β₁)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(lam - β₁))
  have hexp := (Real.hasDerivAt_exp (-(lam - β₁) * x)).comp x hlin
  have hexp_split : Real.exp (-(lam - β₁) * x) = Real.exp (β₁ * x) * Real.exp (-lam * x) := by
    rw [← Real.exp_add]; ring_nf
  have hd0 : HasDerivAt (fun t : ℝ ↦ expTailMoment lam β₁ 0 t)
      (-Real.exp (β₁ * x) * (lam * Real.exp (-lam * x))) x := by
    refine ((hexp.const_mul (lam / (lam - β₁))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [expTailMoment_zero])).congr_deriv ?_
    rw [hexp_split]; field_simp [hr]
  have hd1 : HasDerivAt (fun t : ℝ ↦ expTailMoment lam β₁ 1 t)
      (-(x * Real.exp (β₁ * x) * (lam * Real.exp (-lam * x)))) x := by
    refine ((((hasDerivAt_id x).add_const (1 / (lam - β₁))).mul hd0).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [expTailMoment_one])).congr_deriv ?_
    simp only [expTailMoment_zero, id_eq]; rw [hexp_split]; field_simp [hr]; ring
  interval_cases k
  · convert hd0.neg using 1; ring
  · convert hd1.neg using 1; ring
  · have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine ((((hsq.mul hd0).add (hd1.const_mul (2 / (lam - β₁)))).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [expTailMoment_two])).congr_deriv ?_
    simp only [expTailMoment_zero]; rw [hexp_split]; field_simp [hr]; ring

private lemma continuous_expTailMoment (lam β₁ : ℝ) {k : ℕ} (hk : k ≤ 2) :
    Continuous (expTailMoment lam β₁ k) := by
  have hc0 : Continuous (expTailMoment lam β₁ 0) := by
    rw [funext (expTailMoment_zero lam β₁)]; fun_prop
  have hc1 : Continuous (expTailMoment lam β₁ 1) := by
    rw [funext (expTailMoment_one lam β₁)]; fun_prop
  interval_cases k
  · exact hc0
  · exact hc1
  · rw [funext (expTailMoment_two lam β₁)]; fun_prop

private lemma tendsto_expTailMoment_atTop {lam β₁ : ℝ} (hβ₁ : β₁ < lam)
    {k : ℕ} (hk : k ≤ 2) :
    Tendsto (expTailMoment lam β₁ k) atTop (𝓝 0) := by
  let r : ℝ := lam - β₁
  have hr : 0 < r := sub_pos.mpr hβ₁
  have hr_ne : r ≠ 0 := hr.ne'
  have ht0 : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have ht1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-r * t)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hr)).const_mul r⁻¹
    rw [mul_zero] at h
    refine h.congr fun t ↦ ?_
    dsimp only [Function.comp_def, id_eq]; rw [pow_one]; field_simp [hr_ne]
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (-r * t)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hr)).const_mul ((r ^ 2)⁻¹)
    rw [mul_zero] at h
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    refine h.congr fun t ↦ ?_
    dsimp only [Function.comp_def, id_eq]; field_simp [hr2]
  have hg0 : Tendsto (expTailMoment lam β₁ 0) atTop (𝓝 0) := by
    rw [show expTailMoment lam β₁ 0 = fun t ↦ (lam / r) * Real.exp (-r * t) from
      funext (expTailMoment_zero lam β₁)]
    simpa using ht0.const_mul (lam / r)
  have hg1 : Tendsto (expTailMoment lam β₁ 1) atTop (𝓝 0) := by
    rw [show expTailMoment lam β₁ 1 =
      fun t ↦ (lam / r) * (t * Real.exp (-r * t)) + (1 / r) * (lam / r) * Real.exp (-r * t) by
        ext t; rw [expTailMoment_one, expTailMoment_zero]; dsimp [r]; ring]
    simpa using (ht1.const_mul (lam / r)).add (ht0.const_mul ((1 / r) * (lam / r)))
  interval_cases k
  · exact hg0
  · exact hg1
  · rw [show expTailMoment lam β₁ 2 =
      fun t ↦ (lam / r) * (t ^ 2 * Real.exp (-r * t)) + (2 / r) * expTailMoment lam β₁ 1 t by
        ext t; rw [expTailMoment_two, expTailMoment_zero]; dsimp [r]; ring]
    simpa using (ht2.const_mul (lam / r)).add (hg1.const_mul (2 / r))

private lemma tendsto_neg_expTailMoment_atTop {lam β₁ : ℝ} (hβ₁ : β₁ < lam)
    {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun t : ℝ ↦ -expTailMoment lam β₁ k t) atTop (𝓝 0) := by
  simpa using (tendsto_expTailMoment_atTop hβ₁ hk).neg

private lemma integrableOn_Ioi_expDensity {lam β₁ t : ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 2) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * (lam * Real.exp (-lam * x)))
      (Set.Ioi t) :=
  integrableOn_Ioi_deriv_of_nonneg
    (continuous_expTailMoment lam β₁ hk).neg.continuousWithinAt
    (fun x _ ↦ hasDerivAt_neg_expTailMoment hβ₁ hk x)
    (fun _ hx ↦ mul_nonneg (mul_nonneg (pow_nonneg (ht.trans hx.le) k) (Real.exp_nonneg _))
      (mul_nonneg hlam.le (Real.exp_nonneg _)))
    (tendsto_neg_expTailMoment_atTop hβ₁ hk)

theorem hasFiniteTiltMoment_expDensity {lam β₁ : ℝ} (hlam : 0 < lam) (hβ₁ : β₁ < lam) :
    HasFiniteTiltMoment (expDensity lam) β₁ := by
  rw [hasFiniteTiltMoment_def]
  have heq : (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * expDensity lam x) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * (lam * Real.exp (-lam * x))) := by
    ext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, expDensity_of_nonneg lam hx.le]
    · push Not at hx
      rw [Set.indicator_of_notMem (not_lt.mpr hx)]
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp
      · rw [expDensity_of_neg lam hlt, mul_zero]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_Ioi_expDensity hlam hβ₁ le_rfl (by decide)

/-- Closed-form tail integral $\int_t^\infty x^k \exp(\beta_1 x) f_X(x)\,dx = g_k(t)$ for
$t \ge 0$, $\beta_1 < \lambda$, and $k \le 2$ (Example 3.1, line 413). -/
theorem integral_Ioi_expDensity_eq_expTailMoment {lam β₁ t : ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 2) :
    ∫ x in Set.Ioi t, x ^ k * Real.exp (β₁ * x) * expDensity lam x =
      expTailMoment lam β₁ k t := by
  have hcongr : ∫ x in Set.Ioi t, x ^ k * Real.exp (β₁ * x) * expDensity lam x =
      ∫ x in Set.Ioi t, x ^ k * Real.exp (β₁ * x) * (lam * Real.exp (-lam * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ by
      rw [expDensity_of_nonneg lam (ht.trans hx.le)]
  rw [hcongr, integral_Ioi_of_hasDerivAt_of_tendsto
    (continuous_expTailMoment lam β₁ hk).neg.continuousWithinAt
    (fun x _ ↦ hasDerivAt_neg_expTailMoment hβ₁ hk x)
    (integrableOn_Ioi_expDensity hlam hβ₁ ht hk)
    (tendsto_neg_expTailMoment_atTop hβ₁ hk)]
  simp only [Pi.neg_apply, sub_neg_eq_add, zero_add]

theorem designMoment_expDensity {lam β₁ : ℝ} (hlam : 0 < lam) (hβ₁ : β₁ < lam)
    {k : ℕ} (hk : k ≤ 2) :
    designMoment (expDensity lam) β₁ k = expTailMoment lam β₁ k 0 := by
  rw [designMoment_def]
  have hae : (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * expDensity lam x) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * expDensity lam x) := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton 0
    refine hne.mono fun x hx0 ↦ ?_
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx]
    · push Not at hx; dsimp only
      rw [Set.indicator_of_notMem (not_lt.mpr hx),
        expDensity_of_neg lam (lt_of_le_of_ne hx hx0), mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi,
    integral_Ioi_expDensity_eq_expTailMoment hlam hβ₁ le_rfl hk]

private lemma integrableOn_expDensity {lam β₁ : ℝ} (hlam : 0 < lam) (hβ₁ : β₁ < lam)
    {k : ℕ} (hk : k ≤ 2) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * expDensity lam x) s :=
  ((hasFiniteTiltMoment_expDensity hlam hβ₁).integrable_pow_mul
    (isCovariateDensity_expDensity hlam) hk).integrableOn

private lemma setIntegral_Ioc_expDensity_eq_sub {lam β₁ a b : ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (ha : 0 ≤ a) (hab : a ≤ b) {k : ℕ} (hk : k ≤ 2) :
    ∫ x in Set.Ioc a b, x ^ k * Real.exp (β₁ * x) * expDensity lam x =
      expTailMoment lam β₁ k a - expTailMoment lam β₁ k b := by
  have hint := integrableOn_expDensity hlam hβ₁ hk
  have hsplit : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
  have hioia := integral_Ioi_expDensity_eq_expTailMoment hlam hβ₁ ha hk
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi (hint _) (hint _),
    integral_Ioi_expDensity_eq_expTailMoment hlam hβ₁ (ha.trans hab) hk] at hioia
  linarith

private lemma setIntegral_Iic_zero_expDensity_eq_zero {lam β₁ : ℝ} (k : ℕ) :
    ∫ x in Set.Iic (0 : ℝ), x ^ k * Real.exp (β₁ * x) * expDensity lam x = 0 := by
  refine integral_eq_zero_of_ae ?_
  change ∀ᵐ x ∂volume.restrict (Set.Iic 0), x ^ k * Real.exp (β₁ * x) * expDensity lam x = 0
  rw [ae_restrict_iff' measurableSet_Iic]
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton 0
  refine hne.mono fun x hx0 hxle ↦ ?_
  rw [expDensity_of_neg lam (lt_of_le_of_ne hxle hx0), mul_zero]

/-- Closed-form design moments $m_k(\xi^*, \beta_1) = g_k(0) - g_k(a_1) + g_k(a_2) - g_k(a_3)$
in scenario (i) for an exponential covariate with $0 \le a_1 < a_2 \le a_3$ (line 416). -/
theorem designMoment_exp_twoInterval {lam β₁ a₁ a₂ a₃ : ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (ha₁ : 0 ≤ a₁) (h12 : a₁ < a₂) (h23 : a₂ ≤ a₃)
    {k : ℕ} (hk : k ≤ 2) {f_ξ : ℝ → ℝ}
    (hae : f_ξ =ᵐ[volume] indicatorDesign (expDensity lam) (Set.Iic a₁ ∪ Set.Icc a₂ a₃)) :
    designMoment f_ξ β₁ k =
      expTailMoment lam β₁ k 0 - expTailMoment lam β₁ k a₁ +
        expTailMoment lam β₁ k a₂ - expTailMoment lam β₁ k a₃ := by
  have hint := integrableOn_expDensity hlam hβ₁ hk
  let S : Set ℝ := Set.Iic a₁ ∪ Set.Icc a₂ a₃
  rw [designMoment_def]
  have hae1 : (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * f_ξ x) =ᵐ[volume]
      S.indicator (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * expDensity lam x) := by
    refine hae.mono fun x hx ↦ ?_
    dsimp only; rw [hx, indicatorDesign_apply]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, mul_zero]
  rw [integral_congr_ae hae1, integral_indicator (measurableSet_Iic.union measurableSet_Icc)]
  have hdisj : Disjoint (Set.Iic a₁) (Set.Icc a₂ a₃) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_le.mpr (lt_of_le_of_lt hx1 h12) hx2.1
  rw [setIntegral_union hdisj measurableSet_Icc (hint _) (hint _)]
  have hleft : ∫ x in Set.Iic a₁, x ^ k * Real.exp (β₁ * x) * expDensity lam x =
      ∫ x in Set.Ioc 0 a₁, x ^ k * Real.exp (β₁ * x) * expDensity lam x := by
    have hsplit : Set.Iic a₁ = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 a₁ := (Set.Iic_union_Ioc_eq_Iic ha₁).symm
    have hdisj0 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 a₁) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2.1
    rw [hsplit, setIntegral_union hdisj0 measurableSet_Ioc (hint _) (hint _),
      setIntegral_Iic_zero_expDensity_eq_zero k, zero_add]
  have hright : ∫ x in Set.Icc a₂ a₃, x ^ k * Real.exp (β₁ * x) * expDensity lam x =
      ∫ x in Set.Ioc a₂ a₃, x ^ k * Real.exp (β₁ * x) * expDensity lam x := by
    rw [← Set.Ioc_union_left h23, setIntegral_union
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_singleton_iff] at hx1 hx2; linarith)
      (measurableSet_singleton a₂) (hint _) (hint _)]
    simp
  rw [hleft, hright, setIntegral_Ioc_expDensity_eq_sub hlam hβ₁ le_rfl ha₁ hk,
    setIntegral_Ioc_expDensity_eq_sub hlam hβ₁ (ha₁.trans h12.le) h23 hk]
  ring

/-- Closed-form design moments $m_k(\xi^*, \beta_1) = g_k(0) - g_k(q_\alpha)$ in scenario (ii)
for an exponential covariate with $\alpha \in (0, 1)$ (line 421). -/
theorem designMoment_exp_oneInterval {lam β₁ α : ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ 2) {f_ξ : ℝ → ℝ}
    (hae : f_ξ =ᵐ[volume]
      indicatorDesign (expDensity lam) (Set.Iic (covariateQuantile (expDensity lam) α))) :
    designMoment f_ξ β₁ k =
      expTailMoment lam β₁ k 0 -
        expTailMoment lam β₁ k (covariateQuantile (expDensity lam) α) := by
  have hint := integrableOn_expDensity hlam hβ₁ hk
  set q := covariateQuantile (expDensity lam) α
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]; rw [covariateQuantile_expDensity hlam hα]
    have hlog : Real.log (1 - α) < 0 := Real.log_neg (sub_pos.mpr hα.2) (by linarith [hα.1])
    exact (div_pos (neg_pos.mpr hlog) hlam).le
  rw [designMoment_def]
  have hae1 : (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * f_ξ x) =ᵐ[volume]
      (Set.Iic q).indicator (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * expDensity lam x) := by
    refine hae.mono fun x hx ↦ ?_
    dsimp only; rw [hx, indicatorDesign_apply]
    by_cases hxq : x ∈ Set.Iic q <;>
      simp only [hxq, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        mul_zero]
  rw [integral_congr_ae hae1, integral_indicator measurableSet_Iic]
  have hsplit : Set.Iic q = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 q :=
    (Set.Iic_union_Ioc_eq_Iic hq_nonneg).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 q) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2.1
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc (hint _) (hint _),
    setIntegral_Iic_zero_expDensity_eq_zero k, zero_add,
    setIntegral_Ioc_expDensity_eq_sub hlam hβ₁ le_rfl hq_nonneg hk]

theorem affineDensity_expDensity_one {lam : ℝ} (hlam : 0 < lam) :
    affineDensity (1 / lam) 0 (expDensity 1) = expDensity lam := by
  ext z
  have hinv : |(1 / lam)|⁻¹ = lam := by rw [abs_of_pos (one_div_pos.mpr hlam), one_div, inv_inv]
  have harg : (z - 0) / (1 / lam) = lam * z := by field_simp [hlam.ne']; ring
  rw [affineDensity_apply, hinv, harg, expDensity_apply, expDensity_apply]
  by_cases hz : 0 ≤ z
  · have hlz : 0 ≤ lam * z := mul_nonneg hlam.le hz
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlz h), ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
    ring_nf
  · have hlz : ¬ (0 ≤ lam * z) := fun h ↦ hz (nonneg_of_mul_nonneg_right h hlam)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlz), ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      mul_zero]

/-- Scale equivariance for exponential covariates (Example 3.1, lines 477–479). -/
theorem isLocallyDOptimalSubsampling_exp_scale {lam α β₀ β₁ : ℝ}
    (hlam : 0 < lam) (hβ₁ : β₁ < lam) (hα : 0 < α) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalSubsampling (expDensity 1) α ![β₀, β₁ / lam] f_ξ_star ↔
      IsLocallyDOptimalSubsampling (expDensity lam) α ![β₀, β₁]
        (affineDensity (1 / lam) 0 f_ξ_star) := by
  have ha : 1 / lam ≠ 0 := (one_div_pos.mpr hlam).ne'
  have hratio : β₁ / lam < 1 := (div_lt_one hlam).mpr hβ₁
  have hparam : affineParam (1 / lam) 0 ![β₀, β₁ / lam] = ![β₀, β₁] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, affineParam_zero, Matrix.cons_val_zero, mul_zero,
        zero_div, sub_zero]
    · simp only [Fin.mk_one, Fin.isValue, affineParam_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hlam.ne']
  have h := isLocallyDOptimalSubsampling_affine 0 ha ![β₀, β₁ / lam]
    (isCovariateDensity_expDensity zero_lt_one)
    (hasFiniteTiltMoment_expDensity zero_lt_one hratio) hα f_ξ_star
  rwa [affineDensity_expDensity_one hlam, hparam] at h

/-! ### 2. Example 3.2: Uniformly Distributed Covariate -/

/-- Lebesgue density $f_X(x) = (x_{\max} - x_{\min})^{-1} \mathbf{1}_{[x_{\min}, x_{\max}]}(x)$
of a uniformly distributed covariate on $[x_{\min}, x_{\max}]$ (Example 3.2, line 554). -/
def unifDensity (xmin xmax : ℝ) : ℝ → ℝ :=
  (Set.Icc xmin xmax).indicator (fun _ ↦ (xmax - xmin)⁻¹)

theorem unifDensity_def (xmin xmax : ℝ) :
    unifDensity xmin xmax = (Set.Icc xmin xmax).indicator (fun _ ↦ (xmax - xmin)⁻¹) :=
  funext fun x ↦ by rw [unifDensity]

@[simp, grind =]
theorem unifDensity_apply (xmin xmax x : ℝ) :
    unifDensity xmin xmax x = (Set.Icc xmin xmax).indicator (fun _ ↦ (xmax - xmin)⁻¹) x := by
  rw [unifDensity_def]

@[fun_prop]
theorem measurable_unifDensity (xmin xmax : ℝ) : Measurable (unifDensity xmin xmax) := by
  rw [unifDensity_def]; exact measurable_const.indicator measurableSet_Icc

private theorem designOfDensity_unifDensity (xmin xmax : ℝ) :
    designOfDensity (unifDensity xmin xmax) = TauCeti.Probability.uniformMeasure xmin xmax := by
  rw [designOfDensity_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ xmin := by
    rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton xmin
  refine hne.mono fun x hx ↦ ?_; dsimp only
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, unifDensity_apply]
  by_cases hmem : x ∈ Set.Ioc xmin xmax
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hmem,
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hmem.1.le, hmem.2⟩)]
  · have hmem' : x ∉ Set.Icc xmin xmax := fun h ↦ hmem ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩
    rw [TauCeti.Probability.uniformPDFReal_of_notMem hmem, Set.indicator_of_notMem hmem',
      ENNReal.ofReal_zero]

theorem isCovariateDensity_unifDensity {xmin xmax : ℝ} (h : xmin < xmax) :
    IsCovariateDensity (unifDensity xmin xmax) := by
  rw [isCovariateDensity_def]
  refine ⟨measurable_unifDensity xmin xmax, fun x ↦ ?_, ?_⟩
  · rw [unifDensity_apply]
    exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (sub_nonneg.mpr h.le)) x
  · rw [unifDensity_def, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h.le), smul_eq_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr h.ne')]

theorem hasFiniteTiltMoment_unifDensity (xmin xmax β₁ : ℝ) :
    HasFiniteTiltMoment (unifDensity xmin xmax) β₁ := by
  rw [hasFiniteTiltMoment_def]
  have heq : (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * unifDensity xmin xmax x) =
      (Set.Icc xmin xmax).indicator (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * (xmax - xmin)⁻¹) := by
    ext x; rw [unifDensity_apply]; by_cases hx : x ∈ Set.Icc xmin xmax <;> simp [hx]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun x : ℝ ↦
    x ^ 2 * Real.exp (β₁ * x) * (xmax - xmin)⁻¹).integrableOn_Icc

theorem covariateCdf_unifDensity {xmin xmax : ℝ} (h : xmin < xmax) (x : ℝ) :
    covariateCdf (unifDensity xmin xmax) x =
      if x ≤ xmin then 0 else if xmax ≤ x then 1 else (x - xmin) / (xmax - xmin) := by
  rw [covariateCdf_def, designOfDensity_unifDensity, TauCeti.Probability.cdf_uniformMeasure h x]

theorem covariateQuantile_unifDensity {xmin xmax α : ℝ}
    (h : xmin < xmax) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    covariateQuantile (unifDensity xmin xmax) α = (1 - α) * xmin + α * xmax := by
  have hf := isCovariateDensity_unifDensity h
  have hprob := hf.isProbabilityMeasure
  have hlen : 0 < xmax - xmin := sub_pos.mpr h
  have hle : ∀ z : ℝ,
      covariateQuantile (unifDensity xmin xmax) α ≤ z ↔ (1 - α) * xmin + α * xmax ≤ z := by
    intro z
    rw [covariateQuantile_def, Measure.quantile_le_iff _ hα.1 hα.2, ← covariateCdf_def,
      covariateCdf_unifDensity h]
    split_ifs with hz1 hz2
    · exact ⟨fun h0 ↦ by linarith [hα.1], fun hz ↦ by nlinarith [hα.1]⟩
    · exact ⟨fun _ ↦ by nlinarith [hα.2], fun _ ↦ hα.2.le⟩
    · push Not at hz1 hz2; rw [le_div_iff₀ hlen]; constructor <;> intro hlin <;> nlinarith
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Closed-form antiderivative $g_k(t)$ satisfying $g_k(a) - g_k(b) = \int_a^b x^k \exp(\beta_1 x)
f_X(x)\,dx$ for a uniform covariate on $[x_{\min}, x_{\max}]$ with $\beta_1 < 0$ (Example 3.2,
lines 559–566). -/
def unifAntiderivMoment (xmin xmax β₁ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ Real.exp (β₁ * t) / (|β₁| * (xmax - xmin))
  | 1 => fun t ↦ (t + 1 / |β₁|) * unifAntiderivMoment xmin xmax β₁ 0 t
  | _ + 2 => fun t ↦
      t ^ 2 * unifAntiderivMoment xmin xmax β₁ 0 t +
        (2 / |β₁|) * unifAntiderivMoment xmin xmax β₁ 1 t

theorem unifAntiderivMoment_zero (xmin xmax β₁ t : ℝ) :
    unifAntiderivMoment xmin xmax β₁ 0 t = Real.exp (β₁ * t) / (|β₁| * (xmax - xmin)) := by
  conv_lhs => rw [unifAntiderivMoment]

theorem unifAntiderivMoment_one (xmin xmax β₁ t : ℝ) :
    unifAntiderivMoment xmin xmax β₁ 1 t =
      (t + 1 / |β₁|) * unifAntiderivMoment xmin xmax β₁ 0 t := by
  conv_lhs => rw [unifAntiderivMoment]

theorem unifAntiderivMoment_two (xmin xmax β₁ t : ℝ) :
    unifAntiderivMoment xmin xmax β₁ 2 t =
      t ^ 2 * unifAntiderivMoment xmin xmax β₁ 0 t +
        (2 / |β₁|) * unifAntiderivMoment xmin xmax β₁ 1 t := by
  conv_lhs => rw [unifAntiderivMoment]

private lemma hasDerivAt_neg_unifAntiderivMoment {xmin xmax β₁ : ℝ}
    (h : xmin < xmax) (hβ₁ : β₁ < 0) {k : ℕ} (hk : k ≤ 2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -unifAntiderivMoment xmin xmax β₁ k t)
      (x ^ k * Real.exp (β₁ * x) * (xmax - xmin)⁻¹) x := by
  have habs : |β₁| = -β₁ := abs_of_neg hβ₁
  have hβ_ne : β₁ ≠ 0 := hβ₁.ne
  have hlen_ne : xmax - xmin ≠ 0 := (sub_pos.mpr h).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ β₁ * t) β₁ x := by
    simpa using (hasDerivAt_id x).const_mul β₁
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (β₁ * t)) (Real.exp (β₁ * x) * β₁) x :=
    (Real.hasDerivAt_exp (β₁ * x)).comp x hlin
  have hd0 : HasDerivAt (fun t : ℝ ↦ unifAntiderivMoment xmin xmax β₁ 0 t)
      (-(Real.exp (β₁ * x) * (xmax - xmin)⁻¹)) x := by
    refine ((hexp.const_mul ((|β₁| * (xmax - xmin))⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [unifAntiderivMoment_zero, div_eq_inv_mul])).congr_deriv
      ?_
    rw [habs]; field_simp [hβ_ne, hlen_ne]
  have hd1 : HasDerivAt (fun t : ℝ ↦ unifAntiderivMoment xmin xmax β₁ 1 t)
      (-(x * Real.exp (β₁ * x) * (xmax - xmin)⁻¹)) x := by
    refine ((((hasDerivAt_id x).add_const (1 / |β₁|)).mul hd0).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [unifAntiderivMoment_one])).congr_deriv ?_
    rw [unifAntiderivMoment_zero, habs]; simp only [id_eq]; field_simp [hβ_ne, hlen_ne]; ring
  interval_cases k
  · convert hd0.neg using 1; ring
  · convert hd1.neg using 1; ring
  · have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine ((((hsq.mul hd0).add (hd1.const_mul (2 / |β₁|))).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [unifAntiderivMoment_two])).congr_deriv ?_
    rw [unifAntiderivMoment_zero, habs]; field_simp [hβ_ne, hlen_ne]; ring

/-- Closed-form interval integral $\int_a^b x^k \exp(\beta_1 x) f_X(x)\,dx = g_k(a) - g_k(b)$
for a uniform covariate on $[x_{\min}, x_{\max}]$ with $x_{\min} \le a \le b \le x_{\max}$,
$\beta_1 < 0$, and $k \le 2$ (Example 3.2, line 571). -/
theorem integral_Icc_unifDensity_eq_unifAntiderivMoment {xmin xmax a b β₁ : ℝ}
    (h : xmin < xmax) (ha : xmin ≤ a) (hab : a ≤ b) (hb : b ≤ xmax)
    (hβ₁ : β₁ < 0) {k : ℕ} (hk : k ≤ 2) :
    ∫ x in Set.Icc a b, x ^ k * Real.exp (β₁ * x) * unifDensity xmin xmax x =
      unifAntiderivMoment xmin xmax β₁ k a - unifAntiderivMoment xmin xmax β₁ k b := by
  let g' : ℝ → ℝ := fun x ↦ x ^ k * Real.exp (β₁ * x) * (xmax - xmin)⁻¹
  have hg'_cont : Continuous g' := by dsimp [g']; fun_prop
  have hcongr : ∫ x in Set.Icc a b, x ^ k * Real.exp (β₁ * x) * unifDensity xmin xmax x =
      ∫ x in Set.Icc a b, g' x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    dsimp [g']
    rw [unifDensity_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha.trans hx.1, hx.2.trans hb⟩)]
  have hIcc_Ioc : ∫ x in Set.Icc a b, g' x = ∫ x in Set.Ioc a b, g' x := by
    rw [← Set.Ioc_union_left hab, setIntegral_union
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_singleton_iff] at hx1 hx2; linarith)
      (measurableSet_singleton a) hg'_cont.integrableOn_Ioc
      (integrableOn_singleton (hx := by simp))]
    simp
  rw [hcongr, hIcc_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_neg_unifAntiderivMoment h hβ₁ hk x)
      (hg'_cont.intervalIntegrable a b)]
  ring

/-- Closed-form design moments $m_k(\xi^*, \beta_1) = g_k(x_{\min}) - g_k(a_1) + g_k(a_2) -
g_k(\min(a_3, x_{\max}))$ in scenario (i) for a uniform covariate with
$x_{\min} \le a_1 < a_2 \le \min(a_3, x_{\max})$ (line 571). -/
theorem designMoment_unif_twoInterval {xmin xmax a₁ a₂ a₃ β₁ : ℝ}
    (h : xmin < xmax) (ha₁ : xmin ≤ a₁) (h12 : a₁ < a₂) (h23 : a₂ ≤ min a₃ xmax)
    (hβ₁ : β₁ < 0) {k : ℕ} (hk : k ≤ 2) {f_ξ : ℝ → ℝ}
    (hae : f_ξ =ᵐ[volume] indicatorDesign (unifDensity xmin xmax) (Set.Iic a₁ ∪ Set.Icc a₂ a₃)) :
    designMoment f_ξ β₁ k =
      unifAntiderivMoment xmin xmax β₁ k xmin - unifAntiderivMoment xmin xmax β₁ k a₁ +
        unifAntiderivMoment xmin xmax β₁ k a₂ -
        unifAntiderivMoment xmin xmax β₁ k (min a₃ xmax) := by
  have hf := isCovariateDensity_unifDensity h
  have hm := hasFiniteTiltMoment_unifDensity xmin xmax β₁
  have hint : ∀ s : Set ℝ,
      IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * unifDensity xmin xmax x) s :=
    fun s ↦ (hm.integrable_pow_mul hf hk).integrableOn
  let S : Set ℝ := Set.Iic a₁ ∪ Set.Icc a₂ a₃
  let T : Set ℝ := Set.Icc xmin a₁ ∪ Set.Icc a₂ (min a₃ xmax)
  rw [designMoment_def]
  have hae1 : (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * f_ξ x) =ᵐ[volume]
      T.indicator (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * unifDensity xmin xmax x) := by
    refine hae.mono fun x hx ↦ ?_
    dsimp only; rw [hx, indicatorDesign_apply]
    by_cases hxI : x ∈ Set.Icc xmin xmax
    · have hiff : x ∈ S ↔ x ∈ T := by
        simp only [S, T, Set.mem_union, Set.mem_Iic, Set.mem_Icc, le_min_iff]
        exact ⟨fun c ↦ c.elim (fun h1 ↦ Or.inl ⟨hxI.1, h1⟩)
            (fun ⟨h2, h3⟩ ↦ Or.inr ⟨h2, h3, hxI.2⟩),
          fun c ↦ c.elim (fun ⟨_, h1⟩ ↦ Or.inl h1)
            (fun ⟨h2, h3, _⟩ ↦ Or.inr ⟨h2, h3⟩)⟩
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem (hiff.mp hxS)]
      · have hxT : x ∉ T := fun hT ↦ hxS (hiff.mpr hT)
        rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxT, mul_zero]
    · have hxT : x ∉ T := by
        simp only [T, Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hxI ⊢
        rcases hxI with hlt | hgt
        · exact ⟨Or.inl hlt, Or.inl (lt_of_lt_of_le hlt (ha₁.trans h12.le))⟩
        · exact ⟨Or.inr (lt_of_le_of_lt (h12.le.trans (h23.trans (min_le_right _ _))) hgt),
            Or.inr (lt_of_le_of_lt (min_le_right _ _) hgt)⟩
      rw [Set.indicator_of_notMem hxT, Set.indicator_apply_eq_zero.mpr fun _ ↦ by
        rw [unifDensity_apply, Set.indicator_of_notMem hxI], mul_zero]
  rw [integral_congr_ae hae1, integral_indicator (measurableSet_Icc.union measurableSet_Icc)]
  have hdisj : Disjoint (Set.Icc xmin a₁) (Set.Icc a₂ (min a₃ xmax)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_le.mpr (lt_of_le_of_lt hx1.2 h12) hx2.1
  rw [setIntegral_union hdisj measurableSet_Icc (hint _) (hint _),
    integral_Icc_unifDensity_eq_unifAntiderivMoment h le_rfl ha₁
      (h12.le.trans (h23.trans (min_le_right _ _))) hβ₁ hk,
    integral_Icc_unifDensity_eq_unifAntiderivMoment h (ha₁.trans h12.le) h23
      (min_le_right _ _) hβ₁ hk]
  ring

/-- Closed-form design moments $m_k(\xi^*, \beta_1) = g_k(x_{\min}) - g_k(q_\alpha)$ in
scenario (ii) for a uniform covariate with $\alpha \in (0, 1)$ (line 576). -/
theorem designMoment_unif_oneInterval {xmin xmax α β₁ : ℝ}
    (h : xmin < xmax) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ₁ : β₁ < 0) {k : ℕ} (hk : k ≤ 2)
    {f_ξ : ℝ → ℝ}
    (hae : f_ξ =ᵐ[volume] indicatorDesign (unifDensity xmin xmax)
      (Set.Iic (covariateQuantile (unifDensity xmin xmax) α))) :
    designMoment f_ξ β₁ k =
      unifAntiderivMoment xmin xmax β₁ k xmin -
        unifAntiderivMoment xmin xmax β₁ k (covariateQuantile (unifDensity xmin xmax) α) := by
  set q := covariateQuantile (unifDensity xmin xmax) α
  have hq_mem : q ∈ Set.Icc xmin xmax := by
    dsimp [q]; rw [covariateQuantile_unifDensity h hα]; constructor <;> nlinarith [hα.1, hα.2]
  rw [designMoment_def]
  have hae1 : (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * f_ξ x) =ᵐ[volume] (Set.Icc xmin q).indicator
      (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * unifDensity xmin xmax x) := by
    refine hae.mono fun x hx ↦ ?_
    dsimp only; rw [hx, indicatorDesign_apply]
    by_cases hxI : x ∈ Set.Icc xmin xmax
    · have hiff : x ≤ q ↔ x ∈ Set.Icc xmin q := ⟨fun hq ↦ ⟨hxI.1, hq⟩, fun hq ↦ hq.2⟩
      by_cases hxq : x ≤ q
      · rw [Set.indicator_of_mem hxq, Set.indicator_of_mem (hiff.mp hxq)]
      · have hxq' : x ∉ Set.Icc xmin q := fun hq ↦ hxq (hiff.mpr hq)
        rw [Set.indicator_of_notMem hxq, Set.indicator_of_notMem hxq', mul_zero]
    · have hxq' : x ∉ Set.Icc xmin q := fun hq ↦ hxI ⟨hq.1, hq.2.trans hq_mem.2⟩
      rw [Set.indicator_of_notMem hxq', Set.indicator_apply_eq_zero.mpr fun _ ↦ by
        rw [unifDensity_apply, Set.indicator_of_notMem hxI], mul_zero]
  rw [integral_congr_ae hae1, integral_indicator measurableSet_Icc,
    integral_Icc_unifDensity_eq_unifAntiderivMoment h le_rfl hq_mem.1 hq_mem.2 hβ₁ hk]

theorem affineDensity_unifDensity_reflect (xmin xmax : ℝ) :
    affineDensity (-1) (xmin + xmax) (unifDensity xmin xmax) = unifDensity xmin xmax := by
  ext z
  rw [affineDensity_apply, unifDensity_apply, unifDensity_apply]
  rw [show |(-1 : ℝ)|⁻¹ = 1 by simp, show (z - (xmin + xmax)) / (-1) = xmin + xmax - z by ring,
    one_mul]
  have hiff : xmin + xmax - z ∈ Set.Icc xmin xmax ↔ z ∈ Set.Icc xmin xmax := by
    simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hz : z ∈ Set.Icc xmin xmax
  · simp [hz, hiff.mpr hz]
  · have hz' : xmin + xmax - z ∉ Set.Icc xmin xmax := fun h ↦ hz (hiff.mp h); simp [hz, hz']

/-- Symmetry equivariance for uniform covariates (Example 3.2, line 671). -/
theorem isLocallyDOptimalSubsampling_unif_posSlope_of_negSlope {xmin xmax α β₀ β₁ : ℝ}
    (h : xmin < xmax) (hα : 0 < α) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalSubsampling (unifDensity xmin xmax) α ![β₀, -β₁] f_ξ_star ↔
      IsLocallyDOptimalSubsampling (unifDensity xmin xmax) α
        ![β₀ - β₁ * (xmin + xmax), β₁]
        (affineDensity (-1) (xmin + xmax) f_ξ_star) := by
  have hparam : affineParam (-1) (xmin + xmax) ![β₀, -β₁] = ![β₀ - β₁ * (xmin + xmax), β₁] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, affineParam_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    · simp only [Fin.mk_one, Fin.isValue, affineParam_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
  have hopt := isLocallyDOptimalSubsampling_affine (xmin + xmax) (by norm_num : (-1 : ℝ) ≠ 0)
    ![β₀, -β₁] (isCovariateDensity_unifDensity h)
    (hasFiniteTiltMoment_unifDensity xmin xmax (-β₁)) hα f_ξ_star
  rwa [affineDensity_unifDensity_reflect xmin xmax, hparam] at hopt

theorem affineDensity_unifDensity_unit {xmin xmax : ℝ} (h : xmin < xmax) :
    affineDensity (xmax - xmin) xmin (unifDensity 0 1) = unifDensity xmin xmax := by
  ext z
  have hlen : 0 < xmax - xmin := sub_pos.mpr h
  rw [affineDensity_apply, unifDensity_apply, unifDensity_apply, abs_of_pos hlen]
  have hiff : (z - xmin) / (xmax - xmin) ∈ Set.Icc (0 : ℝ) 1 ↔ z ∈ Set.Icc xmin xmax := by
    simp only [Set.mem_Icc, le_div_iff₀ hlen, div_le_iff₀ hlen]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hz : z ∈ Set.Icc xmin xmax
  · simp [hz, hiff.mpr hz]
  · have hz' : (z - xmin) / (xmax - xmin) ∉ Set.Icc (0 : ℝ) 1 := fun h0 ↦ hz (hiff.mp h0)
    simp [hz, hz']

/-- Location-scale equivariance for uniform covariates (Example 3.2, line 674). -/
theorem isLocallyDOptimalSubsampling_unif_affine {xmin xmax α : ℝ}
    (h : xmin < xmax) (β : Fin 2 → ℝ) (hα : 0 < α) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalSubsampling (unifDensity 0 1) α β f_ξ_star ↔
      IsLocallyDOptimalSubsampling (unifDensity xmin xmax) α
        (affineParam (xmax - xmin) xmin β)
        (affineDensity (xmax - xmin) xmin f_ξ_star) := by
  have hopt := isLocallyDOptimalSubsampling_affine xmin (sub_pos.mpr h).ne' β
    (isCovariateDensity_unifDensity zero_lt_one)
    (hasFiniteTiltMoment_unifDensity 0 1 (β 1)) hα f_ξ_star
  rwa [affineDensity_unifDensity_unit h] at hopt


end Papers.arxiv_2403_18432
