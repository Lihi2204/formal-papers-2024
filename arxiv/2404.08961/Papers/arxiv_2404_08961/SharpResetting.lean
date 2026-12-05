module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reshmi Roy, Arup Biswas, Arnab Pal, "Queues
   with resetting: a perspective", arXiv:2404.08961 (v1), https://arxiv.org/abs/2404.08961, DOI:
   https://doi.org/10.1088/2632-072X/ad3e5a. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08961.RenewalProperties
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Sharp (Deterministic) Service Resetting and Dominance over Stochastic Resetting

This module formalizes Section 7 and Appendix D of Roy, Biswas, and Pal (`arXiv:2404.08961v1`),
deriving the survival probability formula for log-normal service times, the exact first and second
moments and Pollaczek–Khinchin mean queue length under deterministic (sharp) resetting at period
$\tau$, and the dominance theorem showing that optimal sharp resetting achieves a mean service time
with overheads no larger than that of any stochastic resetting distribution (including Poisson
resetting).

## Main declarations

* `Papers.arxiv_2404_08961.serviceSurvival`,
  `Papers.arxiv_2404_08961.sharpResetServiceLaw`,
  `Papers.arxiv_2404_08961.sharpMeanService`,
  `Papers.arxiv_2404_08961.sharpSecondMomentService`,
  `Papers.arxiv_2404_08961.sharpMeanQueueLength`:
  survival function $q_S(t) = \Pr(S > t)$, sharp resetting service law
  $\mu_{S_\tau} = \mathrm{resetServiceLaw}(\mu_S, \delta_\tau, \mu_{On})$, closed-form mean and
  second moment $\langle S_\tau \rangle, \langle S_\tau^2 \rangle$, and $M/G/1$ mean queue length
  $\langle N_\tau \rangle$.
* `Papers.arxiv_2404_08961.serviceSurvival_logNormalMeasure`:
  exact error-function survival probability for a log-normal service-time distribution.
* `Papers.arxiv_2404_08961.integral_min_dirac`,
  `Papers.arxiv_2404_08961.probReal_lt_dirac`,
  `Papers.arxiv_2404_08961.integral_min_sq_dirac`,
  `Papers.arxiv_2404_08961.setIntegral_snd_le_dirac`:
  Appendix D moment and probability identities for deterministic resetting $R \sim \delta_\tau$.
* `Papers.arxiv_2404_08961.serviceMean_sharpResetServiceLaw`,
  `Papers.arxiv_2404_08961.serviceSecondMoment_sharpResetServiceLaw`,
  `Papers.arxiv_2404_08961.sharpMeanQueueLength_eq_pk`:
  exact first two moments and Pollaczek–Khinchin queue-length formula for `sharpResetServiceLaw`.
* `Papers.arxiv_2404_08961.sInf_sharp_le_serviceMean_resetServiceLaw`,
  `Papers.arxiv_2404_08961.sInf_sharpMeanService_le_poisson`,
  `Papers.arxiv_2404_08961.sharpMeanService_le_poisson_of_isMinOn`:
  dominance of sharp resetting over arbitrary resetting laws $\mu_R$ and over Poisson resetting
  $\mathrm{Exp}(r)$.

## Source correspondence

Corresponds to Section `\label{Discussion}` (Section 7, and the sharp-vs-Poisson dominance
discussion) and Appendix `\label{appd}` in `queue_main.tex` (`arXiv:2404.08961v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open ProbabilityTheory (cdf_eq_real expMeasure isProbabilityMeasure_expMeasure
  mg1TrafficIntensity serviceLaplace serviceLaplace_apply)
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_08961

/-! ### 1. Survival Function, Sharp Resetting Service Law, and Moments -/

/-- Survival probability $q_S(t) = \Pr(S > t) = \mu_S((t, \infty))$ of a service-time
distribution $\mu_S$. -/
def serviceSurvival (μS : Measure ℝ) (t : ℝ) : ℝ :=
  μS.real (Ioi t)

/-- Definitional unfolding of `serviceSurvival`. -/
lemma serviceSurvival_def (μS : Measure ℝ) :
    serviceSurvival μS = fun t ↦ μS.real (Ioi t) := by rfl

/-- Evaluation of `serviceSurvival` at time `t`. -/
@[simp, grind =]
lemma serviceSurvival_apply (μS : Measure ℝ) (t : ℝ) :
    serviceSurvival μS t = μS.real (Ioi t) := by rfl

/-- Service-time distribution $\mu_{S_\tau}$ under sharp (deterministic) resetting after a fixed
time interval $\tau$, modeled by resetting law $\mu_R = \delta_\tau$. -/
def sharpResetServiceLaw (μS μOn : Measure ℝ) (τ : ℝ) : Measure ℝ :=
  resetServiceLaw μS (Measure.dirac τ) μOn

/-- Definitional unfolding of `sharpResetServiceLaw`. -/
lemma sharpResetServiceLaw_def (μS μOn : Measure ℝ) (τ : ℝ) :
    sharpResetServiceLaw μS μOn τ = resetServiceLaw μS (Measure.dirac τ) μOn := by rfl

/-- Mean service time $\langle S_\tau \rangle = \frac{\int_0^\tau q_S(t)\,\mathrm{d}t +
\langle S_{on} \rangle}{1 - q_S(\tau)}$ under sharp resetting at deterministic period $\tau$. -/
def sharpMeanService (μS μOn : Measure ℝ) (τ : ℝ) : ℝ :=
  ((∫ t in (0 : ℝ)..τ, serviceSurvival μS t) + serviceMean μOn) / (1 - serviceSurvival μS τ)

/-- Definitional unfolding of `sharpMeanService`. -/
lemma sharpMeanService_def (μS μOn : Measure ℝ) (τ : ℝ) :
    sharpMeanService μS μOn τ =
      ((∫ t in (0 : ℝ)..τ, serviceSurvival μS t) + serviceMean μOn) /
        (1 - serviceSurvival μS τ) := by rfl

/-- Second moment $\langle S_\tau^2 \rangle = \frac{2\int_0^\tau t q_S(t)\,\mathrm{d}t +
2\langle S_{on} \rangle \int_0^\tau q_S(t)\,\mathrm{d}t + \langle S_{on}^2 \rangle}{1 - q_S(\tau)}
+ \frac{2 q_S(\tau)(\tau + \langle S_{on} \rangle)(\int_0^\tau q_S(t)\,\mathrm{d}t +
\langle S_{on} \rangle)}{(1 - q_S(\tau))^2}$ under sharp resetting at period $\tau$. -/
def sharpSecondMomentService (μS μOn : Measure ℝ) (τ : ℝ) : ℝ :=
  (2 * (∫ t in (0 : ℝ)..τ, t * serviceSurvival μS t) +
      2 * serviceMean μOn * (∫ t in (0 : ℝ)..τ, serviceSurvival μS t) +
      serviceSecondMoment μOn) /
    (1 - serviceSurvival μS τ) +
    2 * serviceSurvival μS τ * (τ + serviceMean μOn) *
      ((∫ t in (0 : ℝ)..τ, serviceSurvival μS t) + serviceMean μOn) /
      (1 - serviceSurvival μS τ) ^ 2

/-- Definitional unfolding of `sharpSecondMomentService`. -/
lemma sharpSecondMomentService_def (μS μOn : Measure ℝ) (τ : ℝ) :
    sharpSecondMomentService μS μOn τ =
      (2 * (∫ t in (0 : ℝ)..τ, t * serviceSurvival μS t) +
          2 * serviceMean μOn * (∫ t in (0 : ℝ)..τ, serviceSurvival μS t) +
          serviceSecondMoment μOn) /
        (1 - serviceSurvival μS τ) +
        2 * serviceSurvival μS τ * (τ + serviceMean μOn) *
          ((∫ t in (0 : ℝ)..τ, serviceSurvival μS t) + serviceMean μOn) /
          (1 - serviceSurvival μS τ) ^ 2 := by rfl

/-- Stationary mean queue length $\langle N_\tau \rangle$ of an $M/G/1$ queue under sharp
resetting at deterministic period $\tau$. -/
def sharpMeanQueueLength (lam : ℝ) (μS μOn : Measure ℝ) (τ : ℝ) : ℝ :=
  mg1MeanQueueLength lam (sharpResetServiceLaw μS μOn τ)

/-- Definitional unfolding of `sharpMeanQueueLength`. -/
lemma sharpMeanQueueLength_def (lam : ℝ) (μS μOn : Measure ℝ) (τ : ℝ) :
    sharpMeanQueueLength lam μS μOn τ =
      mg1MeanQueueLength lam (sharpResetServiceLaw μS μOn τ) := by rfl

/-! ### 2. Survival Probability for Log-Normal Service Times -/

/-- For a log-normal service-time distribution $\mu_S = \mathrm{LogNormal}(m, v)$ with $v \ne 0$,
the survival probability at $t > 0$ is
$q_S(t) = \frac{1}{2}\left(1 + \mathrm{erf}\!\left(\frac{m - \log t}{\sqrt{2v}}\right)\right)$. -/
theorem serviceSurvival_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    serviceSurvival (TauCeti.Probability.logNormalMeasure m v) t =
      (1 + TauCeti.Real.erf ((m - Real.log t) / √(2 * (v : ℝ)))) / 2 := by
  have hcompl : Ioi t = (Iic t)ᶜ := compl_Iic.symm
  rw [serviceSurvival_apply, hcompl, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, TauCeti.Probability.cdf_logNormalMeasure_eq m hv t,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr ht h))]
  have hneg : (m - Real.log t) / √(2 * (v : ℝ)) = -((Real.log t - m) / √(2 * (v : ℝ))) := by
    ring
  rw [hneg, TauCeti.Real.erf_neg]
  ring

/-! ### 3. Appendix D Identities for Deterministic Resetting $\mu_R = \delta_\tau$ -/

private lemma ae_nonneg_of_Iio_zero' {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ not_le.mp hx) hμ

private lemma ae_ne_const (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬ t ≠ c} ⊆ {c} := fun t ht ↦ by
    simp only [ne_eq, Decidable.not_not, mem_ofPred_eq] at ht
    exact ht
  exact measure_mono_null hsub (measure_singleton c)

/-- Appendix D completion probability before sharp reset:
$(\mu_S \otimes \delta_\tau)(\{(s, r) \mid s < r\}) = \mu_S((-\infty, \tau))$. -/
theorem probReal_lt_dirac (μS : Measure ℝ) [SFinite μS] (τ : ℝ) :
    (μS.prod (Measure.dirac τ)).real {q : ℝ × ℝ | q.1 < q.2} = μS.real (Iio τ) := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hpre : (fun s : ℝ ↦ (s, τ)) ⁻¹' {q : ℝ × ℝ | q.1 < q.2} = Iio τ := rfl
  rw [Measure.real, Measure.real, Measure.prod_dirac,
    Measure.map_apply (by fun_prop : Measurable fun s : ℝ ↦ (s, τ)) hmeas, hpre]

/-- When $\mu_S(\{\tau\}) = 0$, the completion probability before sharp reset equals
$1 - q_S(\tau)$. -/
theorem probReal_lt_dirac_eq_one_sub_serviceSurvival {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {τ : ℝ} (hτ : μS {τ} = 0) :
    (μS.prod (Measure.dirac τ)).real {q : ℝ × ℝ | q.1 < q.2} = 1 - serviceSurvival μS τ := by
  rw [probReal_lt_dirac, serviceSurvival_apply]
  have hcompl : Ioi τ = (Iic τ)ᶜ := compl_Iic.symm
  have hunion : Iio τ ∪ {τ} = Iic τ := Iio_union_right
  have hdisj : Disjoint (Iio τ) {τ} := disjoint_singleton_right.mpr (lt_irrefl τ)
  have hreal_iic : μS.real (Iic τ) = μS.real (Iio τ) := by
    rw [← hunion, measureReal_union hdisj (measurableSet_singleton τ)]
    have h0 : μS.real {τ} = 0 := by simp [Measure.real, hτ]
    linarith
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic, hreal_iic]
  ring

private lemma integrable_min_const {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun s : ℝ ↦ min s τ) μS := by
  refine Integrable.of_bound (by fun_prop) (C := τ) ?_
  filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
  rw [Real.norm_of_nonneg (le_min hs hτ)]
  exact min_le_right s τ

private lemma integrable_min_sq_const {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun s : ℝ ↦ (min s τ) ^ 2) μS := by
  refine Integrable.of_bound (by fun_prop) (C := τ ^ 2) ?_
  filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (le_min hs hτ), abs_of_nonneg hτ]
    exact min_le_right s τ)

/-- Appendix D first-moment numerator for sharp resetting:
$\langle \min(S, \tau) \rangle = \int_0^\tau q_S(t)\,\mathrm{d}t$. -/
theorem integral_min_dirac {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod (Measure.dirac τ)) =
      ∫ t in (0 : ℝ)..τ, serviceSurvival μS t := by
  have hint_s : Integrable (fun s : ℝ ↦ min s τ) μS := integrable_min_const hS0 hτ
  rw [Measure.prod_dirac, integral_map (by fun_prop) (by fun_prop)]
  have hnn : 0 ≤ᵐ[μS] fun s : ℝ ↦ min s τ := by
    filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
    exact le_min hs hτ
  rw [hint_s.integral_eq_integral_meas_lt hnn, intervalIntegral.integral_of_le hτ]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 τ ∪ Ioi τ := (Ioc_union_Ioi_eq_Ioi hτ).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) τ) (Ioi τ) := Ioc_disjoint_Ioi_same
  have hanti : Antitone (fun t : ℝ ↦ μS.real {s : ℝ | t < min s τ}) :=
    fun a b hab ↦ measureReal_mono fun s hs ↦ lt_of_le_of_lt hab hs
  have hint_ioc : IntegrableOn (fun t : ℝ ↦ μS.real {s : ℝ | t < min s τ}) (Ioc 0 τ) :=
    IntegrableOn.of_bound measure_Ioc_lt_top hanti.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hzero_on_tail : ∀ t ∈ Ioi τ, μS.real {s : ℝ | t < min s τ} = 0 := by
    intro t (ht : τ < t)
    have hemp : {s : ℝ | t < min s τ} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, lt_min_iff, not_and]
      intro _
      exact not_lt.mpr ht.le
    rw [hemp, measureReal_empty]
  have htail : ∫ t in Ioi τ, μS.real {s : ℝ | t < min s τ} = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hzero_on_tail
  have hint_ioi : IntegrableOn (fun t : ℝ ↦ μS.real {s : ℝ | t < min s τ}) (Ioi τ) :=
    integrableOn_zero.congr_fun (fun t ht ↦ (hzero_on_tail t ht).symm) measurableSet_Ioi
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi, htail, add_zero]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_const τ] with t hne_t ht
  have hlt : t < τ := lt_of_le_of_ne ht.2 hne_t
  have hset : {s : ℝ | t < min s τ} = Ioi t := by
    ext s
    simp [lt_min_iff, hlt]
  rw [hset, serviceSurvival_apply]

/-- Appendix D second-moment expectation of $\min(S, R)^2$ for sharp resetting:
$\langle \min(S, \tau)^2 \rangle = 2 \int_0^\tau t q_S(t)\,\mathrm{d}t$. -/
theorem integral_min_sq_dirac {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ q : ℝ × ℝ, (min q.1 q.2) ^ 2 ∂(μS.prod (Measure.dirac τ)) =
      2 * ∫ t in (0 : ℝ)..τ, t * serviceSurvival μS t := by
  have hint_s : Integrable (fun s : ℝ ↦ (min s τ) ^ 2) μS := integrable_min_sq_const hS0 hτ
  rw [Measure.prod_dirac, integral_map (by fun_prop) (by fun_prop)]
  have hnn : 0 ≤ᵐ[μS] fun s : ℝ ↦ (min s τ) ^ 2 :=
    Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  rw [hint_s.integral_eq_integral_meas_lt hnn]
  let f : ℝ → ℝ := fun u ↦ μS.real {s : ℝ | u < (min s τ) ^ 2}
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (τ ^ 2) ∪ Ioi (τ ^ 2) :=
    (Ioc_union_Ioi_eq_Ioi (sq_nonneg τ)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (τ ^ 2)) (Ioi (τ ^ 2)) := Ioc_disjoint_Ioi_same
  have hanti : Antitone f := fun a b hab ↦ measureReal_mono fun s hs ↦ lt_of_le_of_lt hab hs
  have hint_ioc : IntegrableOn f (Ioc 0 (τ ^ 2)) :=
    IntegrableOn.of_bound measure_Ioc_lt_top hanti.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hzero_on_tail : ∀ u ∈ Ioi (τ ^ 2), f u = 0 := by
    intro u (hu : τ ^ 2 < u)
    have hsub : {s : ℝ | u < (min s τ) ^ 2} ⊆ Iio 0 := by
      intro s (hs : u < (min s τ) ^ 2)
      by_contra h0
      have hs0 : 0 ≤ s := not_lt.mp h0
      have hle : (min s τ) ^ 2 ≤ τ ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (le_min hs0 hτ), abs_of_nonneg hτ]
        exact min_le_right s τ)
      linarith
    have hnull : μS {s : ℝ | u < (min s τ) ^ 2} = 0 := measure_mono_null hsub hS0
    simp [f, Measure.real, hnull]
  have hint_ioi : IntegrableOn f (Ioi (τ ^ 2)) :=
    integrableOn_zero.congr_fun (fun u hu ↦ (hzero_on_tail u hu).symm) measurableSet_Ioi
  have htail : ∫ u in Ioi (τ ^ 2), f u = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hzero_on_tail
  have hsub_var : (∫ t in (0 : ℝ)..τ, (f ∘ fun t : ℝ ↦ t ^ 2) t * (2 * t)) =
      ∫ u in (0 : ℝ)..(τ ^ 2), f u := by
    have hder : ∀ t ∈ Ioo (min (0 : ℝ) τ) (max (0 : ℝ) τ),
        HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      intro t _
      convert hasDerivAt_pow 2 t using 1
      norm_num
    have hnonneg : ∀ t ∈ Ioo (min (0 : ℝ) τ) (max (0 : ℝ) τ), 0 ≤ 2 * t := by
      intro t ht
      rw [min_eq_left hτ, max_eq_right hτ] at ht
      linarith [ht.1]
    simpa using intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).continuousOn hder hnonneg
  have hcongr_lhs : (∫ t in (0 : ℝ)..τ, (f ∘ fun t : ℝ ↦ t ^ 2) t * (2 * t)) =
      ∫ t in (0 : ℝ)..τ, 2 * (t * serviceSurvival μS t) := by
    rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_ne_const 0, ae_ne_const τ] with t ht0 htτ ht
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < τ := lt_of_le_of_ne ht.2 htτ
    have hset_eq : μS.real {s : ℝ | t ^ 2 < (min s τ) ^ 2} = μS.real (Ioi t) := by
      have hae_set : {s : ℝ | t ^ 2 < (min s τ) ^ 2} =ᵐ[μS] (Ioi t : Set ℝ) := by
        filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
        simp only [mem_Ioi]
        have hmin_nn : 0 ≤ min s τ := le_min hs hτ
        rw [sq_lt_sq, abs_of_nonneg ht_pos.le, abs_of_nonneg hmin_nn, lt_min_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht_lt⟩⟩
      exact measureReal_congr hae_set
    simp only [Function.comp_apply, f, serviceSurvival_apply]
    rw [hset_eq]
    ring
  calc ∫ u in Ioi (0 : ℝ), f u
      = (∫ u in Ioc 0 (τ ^ 2), f u) + ∫ u in Ioi (τ ^ 2), f u := by
          rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi]
    _ = ∫ u in (0 : ℝ)..(τ ^ 2), f u := by
          rw [htail, add_zero, intervalIntegral.integral_of_le (sq_nonneg τ)]
    _ = ∫ t in (0 : ℝ)..τ, (f ∘ fun t : ℝ ↦ t ^ 2) t * (2 * t) := hsub_var.symm
    _ = ∫ t in (0 : ℝ)..τ, 2 * (t * serviceSurvival μS t) := hcongr_lhs
    _ = 2 * ∫ t in (0 : ℝ)..τ, t * serviceSurvival μS t :=
          intervalIntegral.integral_const_mul 2 _

/-- Appendix D conditional reset-time expectation numerator for sharp resetting:
$\int_{\{r \le s\}} r\,\mathrm{d}(\mu_S \otimes \delta_\tau)(s, r) = \tau \mu_S([\tau, \infty))$. -/
theorem setIntegral_snd_le_dirac (μS : Measure ℝ) [SFinite μS] (τ : ℝ) :
    ∫ q : ℝ × ℝ in {q : ℝ × ℝ | q.2 ≤ q.1}, q.2 ∂(μS.prod (Measure.dirac τ)) =
      τ * μS.real (Ici τ) := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  rw [← integral_indicator hmeas, Measure.prod_dirac,
    integral_map (by fun_prop : Measurable fun s : ℝ ↦ (s, τ)).aemeasurable
      (Measurable.indicator measurable_snd hmeas).aestronglyMeasurable]
  have hrew : (fun s : ℝ ↦ {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ q.2) (s, τ)) =
      (Ici τ).indicator (fun _ ↦ τ) := by
    ext s
    by_cases hle : τ ≤ s
    · rw [Set.indicator_of_mem (show (s, τ) ∈ {q : ℝ × ℝ | q.2 ≤ q.1} from hle),
        Set.indicator_of_mem (show s ∈ Ici τ from hle)]
    · rw [Set.indicator_of_notMem (show (s, τ) ∉ {q : ℝ × ℝ | q.2 ≤ q.1} from hle),
        Set.indicator_of_notMem (show s ∉ Ici τ from hle)]
  rw [hrew, integral_indicator_const τ measurableSet_Ici, smul_eq_mul, mul_comm]

/-- When $\mu_S(\{\tau\}) = 0$, the conditional reset-time expectation numerator equals
$\tau q_S(\tau)$. -/
theorem setIntegral_snd_le_dirac_eq_mul_serviceSurvival (μS : Measure ℝ) [IsFiniteMeasure μS]
    {τ : ℝ} (hτ : μS {τ} = 0) :
    ∫ q : ℝ × ℝ in {q : ℝ × ℝ | q.2 ≤ q.1}, q.2 ∂(μS.prod (Measure.dirac τ)) =
      τ * serviceSurvival μS τ := by
  rw [setIntegral_snd_le_dirac, serviceSurvival_apply]
  have hunion : {τ} ∪ Ioi τ = Ici τ := by ext x; simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({τ} : Set ℝ) (Ioi τ) := disjoint_singleton_left.mpr (lt_irrefl τ)
  rw [← hunion, measureReal_union hdisj measurableSet_Ioi]
  have h0 : μS.real {τ} = 0 := by simp [Measure.real, hτ]
  rw [h0, zero_add]

/-! ### 4. First Two Moments and Pollaczek–Khinchin Formula under Sharp Resetting -/

private lemma memLp_two_dirac (τ : ℝ) : MemLp id 2 (Measure.dirac τ) := by
  refine MemLp.of_bound (by fun_prop) (C := |τ|) ?_
  simp only [id_eq]
  rw [ae_dirac_iff (measurableSet_le measurable_norm measurable_const)]
  exact le_rfl

private lemma prod_dirac_lt_pos {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {τ : ℝ} (hτ_atom : μS {τ} = 0) (hsurv : serviceSurvival μS τ < 1) :
    0 < (μS.prod (Measure.dirac τ)) {q : ℝ × ℝ | q.1 < q.2} := by
  have hreal : 0 < (μS.prod (Measure.dirac τ)).real {q : ℝ × ℝ | q.1 < q.2} := by
    rw [probReal_lt_dirac_eq_one_sub_serviceSurvival hτ_atom]
    linarith
  exact (ENNReal.toReal_pos_iff.mp hreal).1

/-- Mean service time under sharp resetting at deterministic period $\tau > 0$:
$\langle S_\tau \rangle = \frac{\int_0^\tau q_S(t)\,\mathrm{d}t + \langle S_{on} \rangle}
{1 - q_S(\tau)}$. -/
theorem serviceMean_sharpResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_atom : μS {τ} = 0) (hsurv : serviceSurvival μS τ < 1) :
    serviceMean (sharpResetServiceLaw μS μOn τ) = sharpMeanService μS μOn τ := by
  have hpos := prod_dirac_lt_pos hτ_atom hsurv
  rw [sharpResetServiceLaw_def,
    serviceMean_resetServiceLaw hS2 (memLp_two_dirac τ) hOn2 hpos,
    integral_min_dirac hS0 hτ_pos.le,
    probReal_lt_dirac_eq_one_sub_serviceSurvival hτ_atom,
    sharpMeanService_def]

/-- Second moment of service time under sharp resetting at deterministic period $\tau > 0$:
$\langle S_\tau^2 \rangle = \frac{2\int_0^\tau t q_S(t)\,\mathrm{d}t +
2\langle S_{on} \rangle \int_0^\tau q_S(t)\,\mathrm{d}t + \langle S_{on}^2 \rangle}{1 - q_S(\tau)}
+ \frac{2 q_S(\tau)(\tau + \langle S_{on} \rangle)(\int_0^\tau q_S(t)\,\mathrm{d}t +
\langle S_{on} \rangle)}{(1 - q_S(\tau))^2}$. -/
theorem serviceSecondMoment_sharpResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_atom : μS {τ} = 0) (hsurv : serviceSurvival μS τ < 1) :
    serviceSecondMoment (sharpResetServiceLaw μS μOn τ) = sharpSecondMomentService μS μOn τ := by
  have hpos := prod_dirac_lt_pos hτ_atom hsurv
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  have hOnsq : Integrable (fun x : ℝ ↦ x ^ 2) μOn :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hOn2
  let μSR0 := μS.prod (Measure.dirac τ)
  have hmin1 : Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2) μSR0 := by
    change Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2) (μS.prod (Measure.dirac τ))
    rw [Measure.prod_dirac]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      (integrable_min_const hS0 hτ_pos.le)
  have hminsq : Integrable (fun q : ℝ × ℝ ↦ (min q.1 q.2) ^ 2) μSR0 := by
    change Integrable (fun q : ℝ × ℝ ↦ (min q.1 q.2) ^ 2) (μS.prod (Measure.dirac τ))
    rw [Measure.prod_dirac]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      (integrable_min_sq_const hS0 hτ_pos.le)
  have hexp_sq :
      (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂(μSR0.prod μOn)) =
        (∫ q : ℝ × ℝ, (min q.1 q.2) ^ 2 ∂μSR0) +
          2 * (∫ q : ℝ × ℝ, min q.1 q.2 ∂μSR0) * serviceMean μOn +
          serviceSecondMoment μOn := by
    have hrew : ∀ z : (ℝ × ℝ) × ℝ,
        (min z.1.1 z.1.2 + z.2) ^ 2 =
          (min z.1.1 z.1.2) ^ 2 + 2 * (min z.1.1 z.1.2 * z.2) + z.2 ^ 2 := fun z ↦ by ring
    simp_rw [hrew]
    have ha : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ (min z.1.1 z.1.2) ^ 2) (μSR0.prod μOn) :=
      hminsq.comp_fst μOn
    have hab : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ 2 * (min z.1.1 z.1.2 * z.2)) (μSR0.prod μOn) :=
      (hmin1.mul_prod hOn1).const_mul 2
    have hb : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ z.2 ^ 2) (μSR0.prod μOn) :=
      hOnsq.comp_snd μSR0
    have hsplit1 :
        ∫ z : (ℝ × ℝ) × ℝ,
          ((min z.1.1 z.1.2) ^ 2 + 2 * (min z.1.1 z.1.2 * z.2) + z.2 ^ 2) ∂(μSR0.prod μOn) =
        (∫ z : (ℝ × ℝ) × ℝ,
          ((min z.1.1 z.1.2) ^ 2 + 2 * (min z.1.1 z.1.2 * z.2)) ∂(μSR0.prod μOn)) +
        ∫ z : (ℝ × ℝ) × ℝ, z.2 ^ 2 ∂(μSR0.prod μOn) :=
      integral_add (ha.add hab) hb
    have hsplit2 :
        ∫ z : (ℝ × ℝ) × ℝ,
          ((min z.1.1 z.1.2) ^ 2 + 2 * (min z.1.1 z.1.2 * z.2)) ∂(μSR0.prod μOn) =
        (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2) ^ 2 ∂(μSR0.prod μOn)) +
        ∫ z : (ℝ × ℝ) × ℝ, 2 * (min z.1.1 z.1.2 * z.2) ∂(μSR0.prod μOn) :=
      integral_add ha hab
    rw [hsplit1, hsplit2,
      integral_fun_fst (fun q : ℝ × ℝ ↦ (min q.1 q.2) ^ 2),
      integral_fun_snd (fun x : ℝ ↦ x ^ 2),
      integral_const_mul, integral_prod_mul (fun q : ℝ × ℝ ↦ min q.1 q.2) (fun x : ℝ ↦ x)]
    simp only [serviceMean_def, serviceSecondMoment_def, probReal_univ]
    ring
  have hcompl : {q : ℝ × ℝ | q.2 ≤ q.1} = {q : ℝ × ℝ | q.1 < q.2}ᶜ := by
    ext q; simp [not_lt]
  have hpFail : μSR0.real {q : ℝ × ℝ | q.2 ≤ q.1} = serviceSurvival μS τ := by
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_fst measurable_snd),
      probReal_lt_dirac_eq_one_sub_serviceSurvival hτ_atom]
    ring
  rw [sharpResetServiceLaw_def,
    serviceSecondMoment_resetServiceLaw hS2 (memLp_two_dirac τ) hOn2 hpos,
    hexp_sq, hpFail, integral_min_sq_dirac hS0 hτ_pos.le,
    integral_min_dirac hS0 hτ_pos.le,
    probReal_lt_dirac_eq_one_sub_serviceSurvival hτ_atom,
    setIntegral_snd_le_dirac_eq_mul_serviceSurvival μS hτ_atom,
    sharpSecondMomentService_def]
  ring

/-- Pollaczek–Khinchin mean queue-length formula for an $M/G/1$ queue under sharp resetting at
period $\tau$. -/
theorem sharpMeanQueueLength_eq_pk {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_atom : μS {τ} = 0) (hsurv : serviceSurvival μS τ < 1)
    (hmean : sharpMeanService μS μOn τ ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam (sharpResetServiceLaw μS μOn τ) < 1) :
    sharpMeanQueueLength lam μS μOn τ =
      pkQueueLength (mg1TrafficIntensity lam (sharpResetServiceLaw μS μOn τ))
        (serviceCVSq (sharpResetServiceLaw μS μOn τ)) := by
  have hpos := prod_dirac_lt_pos hτ_atom hsurv
  have hmean' : serviceMean (sharpResetServiceLaw μS μOn τ) ≠ 0 := by
    rwa [serviceMean_sharpResetServiceLaw hS0 hS2 hOn2 hτ_pos hτ_atom hsurv]
  rw [sharpMeanQueueLength_def, sharpResetServiceLaw_def]
  exact mg1MeanQueueLength_resetServiceLaw_eq_pk hS2 (memLp_two_dirac τ) hOn2 hpos hmean' hlam hrho

/-! ### 5. Dominance of Sharp Resetting over General and Poisson Resetting -/

private lemma probReal_lt_eq_integral_Iio (μS μR : Measure ℝ)
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] :
    (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} = ∫ r : ℝ, μS.real (Iio r) ∂μR := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hint : Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator (fun _ ↦ (1 : ℝ))) (μS.prod μR) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have h1 : (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} =
      ∫ q : ℝ × ℝ, {q : ℝ × ℝ | q.1 < q.2}.indicator (fun _ ↦ (1 : ℝ)) q ∂(μS.prod μR) := by
    rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  rw [h1, integral_prod_symm _ hint]
  have hinner : ∀ r : ℝ,
      (∫ s : ℝ, {q : ℝ × ℝ | q.1 < q.2}.indicator (fun _ ↦ (1 : ℝ)) (s, r) ∂μS) =
        μS.real (Iio r) := by
    intro r
    have hrew : (fun s : ℝ ↦ {q : ℝ × ℝ | q.1 < q.2}.indicator (fun _ ↦ (1 : ℝ)) (s, r)) =
        (Iio r).indicator (fun _ ↦ (1 : ℝ)) := by
      ext s
      by_cases hs : s < r
      · rw [Set.indicator_of_mem (show (s, r) ∈ {q : ℝ × ℝ | q.1 < q.2} from hs),
          Set.indicator_of_mem (show s ∈ Iio r from hs)]
      · rw [Set.indicator_of_notMem (show (s, r) ∉ {q : ℝ × ℝ | q.1 < q.2} from hs),
          Set.indicator_of_notMem (show s ∉ Iio r from hs)]
    rw [hrew, integral_indicator_const (1 : ℝ) measurableSet_Iio, smul_eq_mul, mul_one]
  simp_rw [hinner]

/-- Sharp resetting dominance theorem: for any stochastic resetting distribution $\mu_R$ on
$[0, \infty)$ with $\Pr(S < R) > 0$, the infimum of the sharp resetting mean service times over
all positive periods $\tau > 0$ with $\Pr(S < \tau) > 0$ is at most the mean service time
$\langle S_R \rangle$ under $\mu_R$. -/
theorem sInf_sharp_le_serviceMean_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hR0 : μR (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn)
    (hpos : 0 < (μS.prod μR) {q : ℝ × ℝ | q.1 < q.2}) :
    let M := {m : ℝ | ∃ τ : ℝ, 0 < τ ∧ 0 < μS.real (Iio τ) ∧
      m = ((∫ s : ℝ, min s τ ∂μS) + serviceMean μOn) / μS.real (Iio τ)}
    Nonempty M ∧ BddBelow M ∧ sInf M ≤ serviceMean (resetServiceLaw μS μR μOn) := by
  intro M
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hR1 : Integrable id μR := memLp_one_iff_integrable.mp (hR2.mono_exponent one_le_two)
  have hprob : 0 < (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hOn_nonneg : 0 ≤ serviceMean μOn := by
    rw [serviceMean_def]
    exact integral_nonneg_of_ae (ae_nonneg_of_Iio_zero' hOn0)
  have hmin_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ ∫ s : ℝ, min s r ∂μS := by
    intro r hr
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
    exact le_min hs hr
  have hex_pos : ∃ τ : ℝ, 0 < τ ∧ 0 < μS.real (Iio τ) := by
    by_contra! hall
    have hae_zero : ∀ᵐ r ∂μR, μS.real (Iio r) = 0 := by
      filter_upwards [ae_nonneg_of_Iio_zero' hR0] with r hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [Measure.real, hS0]
      · exact le_antisymm (hall r hr_pos) measureReal_nonneg
    have hzero : (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} = 0 := by
      rw [probReal_lt_eq_integral_Iio, integral_congr_ae hae_zero, integral_zero]
    linarith
  have hne : Nonempty M := by
    obtain ⟨τ, hτ_pos, hτ_prob⟩ := hex_pos
    exact ⟨_, τ, hτ_pos, hτ_prob, rfl⟩
  have hbdd : BddBelow M := by
    refine ⟨0, ?_⟩
    rintro m ⟨τ, hτ_pos, hτ_prob, rfl⟩
    exact div_nonneg (add_nonneg (hmin_nonneg τ hτ_pos.le) hOn_nonneg) hτ_prob.le
  refine ⟨hne, hbdd, ?_⟩
  by_contra! hlt
  set c := serviceMean (resetServiceLaw μS μR μOn)
  have hmin_prod : Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2) (μS.prod μR) := by
    refine Integrable.mono' ((hS1.comp_fst μR).norm.add (hR1.comp_snd μS).norm) (by fun_prop) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs]
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl
  let g1 : ℝ → ℝ := fun r ↦ ∫ s : ℝ, min s r ∂μS
  let g2 : ℝ → ℝ := fun _ ↦ serviceMean μOn
  let g3 : ℝ → ℝ := fun r ↦ c * μS.real (Iio r)
  let Δ : ℝ → ℝ := fun r ↦ (g1 r + g2 r) - g3 r
  have hg1_int : Integrable g1 μR := hmin_prod.integral_prod_right
  have hg2_int : Integrable g2 μR := integrable_const _
  have hg3_int : Integrable g3 μR := by
    have hmono : Monotone (fun r : ℝ ↦ μS.real (Iio r)) :=
      fun a b hab ↦ measureReal_mono (Iio_subset_Iio hab)
    refine Integrable.const_mul ?_ c
    refine Integrable.of_bound hmono.measurable.aestronglyMeasurable (C := 1) ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hΔ_int : Integrable Δ μR := (hg1_int.add hg2_int).sub hg3_int
  have hΔ_nonneg : 0 ≤ᵐ[μR] Δ := by
    filter_upwards [ae_nonneg_of_Iio_zero' hR0] with r hr
    by_cases hcase : 0 < r ∧ 0 < μS.real (Iio r)
    · have hm_mem : ((∫ s : ℝ, min s r ∂μS) + serviceMean μOn) / μS.real (Iio r) ∈ M :=
        ⟨r, hcase.1, hcase.2, rfl⟩
      have hle_m : c < ((∫ s : ℝ, min s r ∂μS) + serviceMean μOn) / μS.real (Iio r) :=
        lt_of_lt_of_le hlt (csInf_le hbdd hm_mem)
      have hmul := (lt_div_iff₀ hcase.2).mp hle_m
      simp only [Pi.zero_apply, Δ, g1, g2, g3]
      linarith
    · have hiio0 : μS.real (Iio r) = 0 := by
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · simp [Measure.real, hS0]
        · push Not at hcase
          exact le_antisymm (hcase hr_pos) measureReal_nonneg
      simp only [Pi.zero_apply, Δ, g1, g2, g3, hiio0, mul_zero, sub_zero]
      exact add_nonneg (hmin_nonneg r hr) hOn_nonneg
  have hsupp_pos : 0 < μR (Function.support Δ) := by
    by_contra! hsupp0
    have hsupp_eq : μR (Function.support Δ) = 0 := le_bot_iff.mp hsupp0
    have hae_supp : ∀ᵐ r ∂μR, r ∉ Function.support Δ := by
      have hset : {r : ℝ | ¬ r ∉ Function.support Δ} = Function.support Δ := by
        ext r; simp
      rw [ae_iff, hset]
      exact hsupp_eq
    have hae_iio : ∀ᵐ r ∂μR, μS.real (Iio r) = 0 := by
      filter_upwards [ae_nonneg_of_Iio_zero' hR0, hae_supp] with r hr hnot
      by_cases hcase : 0 < r ∧ 0 < μS.real (Iio r)
      · exfalso
        apply hnot
        rw [Function.mem_support]
        have hm_mem : ((∫ s : ℝ, min s r ∂μS) + serviceMean μOn) / μS.real (Iio r) ∈ M :=
          ⟨r, hcase.1, hcase.2, rfl⟩
        have hle_m : c < ((∫ s : ℝ, min s r ∂μS) + serviceMean μOn) / μS.real (Iio r) :=
          lt_of_lt_of_le hlt (csInf_le hbdd hm_mem)
        have hmul := (lt_div_iff₀ hcase.2).mp hle_m
        simp only [Δ, g1, g2, g3]
        linarith
      · rcases eq_or_lt_of_le hr with rfl | hr_pos
        · simp [Measure.real, hS0]
        · push Not at hcase
          exact le_antisymm (hcase hr_pos) measureReal_nonneg
    have hzero : (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} = 0 := by
      rw [probReal_lt_eq_integral_Iio, integral_congr_ae hae_iio, integral_zero]
    linarith
  have hΔ_pos : 0 < ∫ r : ℝ, Δ r ∂μR :=
    (integral_pos_iff_support_of_nonneg_ae hΔ_nonneg hΔ_int).mpr hsupp_pos
  have hΔ_zero : ∫ r : ℝ, Δ r ∂μR = 0 := by
    have h1 : ∫ r : ℝ, g1 r ∂μR = ∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR) :=
      (integral_prod_symm _ hmin_prod).symm
    have h2 : ∫ r : ℝ, g2 r ∂μR = serviceMean μOn := by
      simp [g2]
    have h3 : ∫ r : ℝ, g3 r ∂μR = c * (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} := by
      simp only [g3]
      rw [integral_const_mul, probReal_lt_eq_integral_Iio]
    have hc_eq : c * (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} =
        (∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)) + serviceMean μOn := by
      simp only [c]
      rw [serviceMean_resetServiceLaw hS2 hR2 hOn2 hpos]
      exact div_mul_cancel₀ _ hprob.ne'
    have hsub_int : ∫ r : ℝ, ((g1 r + g2 r) - g3 r) ∂μR =
        (∫ r : ℝ, (g1 r + g2 r) ∂μR) - ∫ r : ℝ, g3 r ∂μR :=
      integral_sub (hg1_int.add hg2_int) hg3_int
    have hadd_int : ∫ r : ℝ, (g1 r + g2 r) ∂μR = (∫ r : ℝ, g1 r ∂μR) + ∫ r : ℝ, g2 r ∂μR :=
      integral_add hg1_int hg2_int
    simp only [Δ]
    rw [hsub_int, hadd_int, h1, h2, h3]
    linarith
  linarith

/-- For a continuous service-time distribution ($\forall \tau, \mu_S(\{\tau\}) = 0$), the infimum
of `sharpMeanService μS μOn τ` over $\{\tau > 0 \mid q_S(\tau) < 1\}$ is at most
`serviceMean (resetServiceLaw μS μR μOn)` for any nonnegative $L^2$ resetting law $\mu_R$. -/
theorem sInf_sharpMeanService_le_serviceMean_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hR0 : μR (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hcont : ∀ τ : ℝ, μS {τ} = 0)
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn)
    (hpos : 0 < (μS.prod μR) {q : ℝ × ℝ | q.1 < q.2}) :
    sInf (sharpMeanService μS μOn '' {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1}) ≤
      serviceMean (resetServiceLaw μS μR μOn) := by
  have hdom := (sInf_sharp_le_serviceMean_resetServiceLaw hS0 hR0 hOn0 hS2 hR2 hOn2 hpos).2.2
  have hset_eq :
      {m : ℝ | ∃ τ : ℝ, 0 < τ ∧ 0 < μS.real (Iio τ) ∧
        m = ((∫ s : ℝ, min s τ ∂μS) + serviceMean μOn) / μS.real (Iio τ)} =
      sharpMeanService μS μOn '' {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1} := by
    ext m
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨τ, hτ_pos, hτ_prob, rfl⟩
      have hreal : μS.real (Iio τ) = 1 - serviceSurvival μS τ := by
        rw [← probReal_lt_dirac, probReal_lt_dirac_eq_one_sub_serviceSurvival (hcont τ)]
      have hmin : (∫ s : ℝ, min s τ ∂μS) = ∫ t in (0 : ℝ)..τ, serviceSurvival μS t := by
        have h := integral_min_dirac hS0 hτ_pos.le
        rwa [Measure.prod_dirac, integral_map (by fun_prop) (by fun_prop)] at h
      refine ⟨τ, ⟨hτ_pos, by linarith⟩, ?_⟩
      rw [sharpMeanService_def, hmin, hreal]
    · rintro ⟨τ, ⟨hτ_pos, hsurv⟩, rfl⟩
      have hreal : μS.real (Iio τ) = 1 - serviceSurvival μS τ := by
        rw [← probReal_lt_dirac, probReal_lt_dirac_eq_one_sub_serviceSurvival (hcont τ)]
      have hmin : (∫ s : ℝ, min s τ ∂μS) = ∫ t in (0 : ℝ)..τ, serviceSurvival μS t := by
        have h := integral_min_dirac hS0 hτ_pos.le
        rwa [Measure.prod_dirac, integral_map (by fun_prop) (by fun_prop)] at h
      refine ⟨τ, hτ_pos, by linarith, ?_⟩
      rw [sharpMeanService_def, hmin, hreal]
  rwa [← hset_eq]

private lemma expMeasure_Iio_zero (r : ℝ) : (expMeasure r) (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | ¬ 0 < x} := fun x hx ↦ not_lt.mpr (le_of_lt hx)
  exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

private lemma integral_min_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ t : ℝ, min s t ∂(expMeasure r) = (1 - Real.exp (-(r * s))) / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint : Integrable (fun t : ℝ ↦ min s t) (expMeasure r) := by
    refine Integrable.of_bound (by fun_prop) (C := s) ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with t ht
    rw [Real.norm_of_nonneg (le_min hs ht.le)]
    exact min_le_left s t
  have hnn : 0 ≤ᵐ[expMeasure r] fun t : ℝ ↦ min s t := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with t ht
    exact le_min hs ht.le
  rw [hint.integral_eq_integral_meas_lt hnn]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioi s) := Ioc_disjoint_Ioi_same
  have hanti : Antitone (fun u : ℝ ↦ (expMeasure r).real {t : ℝ | u < min s t}) :=
    fun a b hab ↦ measureReal_mono fun t ht ↦ lt_of_le_of_lt hab ht
  have hint_ioc :
      IntegrableOn (fun u : ℝ ↦ (expMeasure r).real {t : ℝ | u < min s t}) (Ioc 0 s) :=
    IntegrableOn.of_bound measure_Ioc_lt_top hanti.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hzero_on_tail : ∀ u ∈ Ioi s, (expMeasure r).real {t : ℝ | u < min s t} = 0 := by
    intro u (hu : s < u)
    have hemp : {t : ℝ | u < min s t} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, lt_min_iff, not_and]
      intro hlt
      exact False.elim (not_lt.mpr hu.le hlt)
    rw [hemp, measureReal_empty]
  have hint_ioi :
      IntegrableOn (fun u : ℝ ↦ (expMeasure r).real {t : ℝ | u < min s t}) (Ioi s) :=
    integrableOn_zero.congr_fun (fun u hu ↦ (hzero_on_tail u hu).symm) measurableSet_Ioi
  have htail : ∫ u in Ioi s, (expMeasure r).real {t : ℝ | u < min s t} = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hzero_on_tail
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi, htail, add_zero]
  have hcongr : ∫ u in Ioc (0 : ℝ) s, (expMeasure r).real {t : ℝ | u < min s t} =
      ∫ u in Ioc (0 : ℝ) s, Real.exp (-(r * u)) := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_ne_const s] with u hne hu
    have hlt : u < s := lt_of_le_of_ne hu.2 hne
    have hset : {t : ℝ | u < min s t} = Ioi u := by
      ext t
      simp [lt_min_iff, hlt]
    rw [hset, TauCeti.Probability.measureReal_Ioi_expMeasure hr u,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu.1.le))]
  rw [hcongr, ← intervalIntegral.integral_of_le hs]
  have hder : ∀ u ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun x : ℝ ↦ -(Real.exp (-(r * x)) / r)) (Real.exp (-(r * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(r * x)) (-r) u := by
      have h0 := ((hasDerivAt_id u).const_mul r).neg
      convert h0 using 1
      · ext x; simp
      · simp
    have h2 : HasDerivAt (fun x : ℝ ↦ -(Real.exp (-(r * x)) / r))
        (-(Real.exp (-(r * u)) * (-r) / r)) u :=
      (h1.exp.div_const r).neg
    convert h2 using 1
    field_simp [hr.ne']
  have hcont_exp : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-(r * x))) volume 0 s :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(r * x))).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_exp]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma probReal_lt_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2} = serviceLaplace μS r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hint : Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator (fun _ ↦ (1 : ℝ)))
      (μS.prod (expMeasure r)) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have h1 : (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2} =
      ∫ q : ℝ × ℝ, {q : ℝ × ℝ | q.1 < q.2}.indicator (fun _ ↦ (1 : ℝ)) q
        ∂(μS.prod (expMeasure r)) := by
    rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  rw [h1, integral_prod _ hint, serviceLaplace_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
  have hrew : (fun t : ℝ ↦ {q : ℝ × ℝ | q.1 < q.2}.indicator (fun _ ↦ (1 : ℝ)) (s, t)) =
      (Ioi s).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases ht : s < t
    · rw [Set.indicator_of_mem (show (s, t) ∈ {q : ℝ × ℝ | q.1 < q.2} from ht),
        Set.indicator_of_mem (show t ∈ Ioi s from ht)]
    · rw [Set.indicator_of_notMem (show (s, t) ∉ {q : ℝ × ℝ | q.1 < q.2} from ht),
        Set.indicator_of_notMem (show t ∉ Ioi s from ht)]
  rw [hrew, integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr s,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs))]

/-- Mean service time under Poisson resetting at rate $r > 0$:
$\langle S_r \rangle = \frac{1 - \widetilde{S}(r) + r \langle S_{on} \rangle}
{r \widetilde{S}(r)}$. -/
theorem serviceMean_resetServiceLaw_expMeasure {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) :
    serviceMean (resetServiceLaw μS (expMeasure r) μOn) =
      (1 - serviceLaplace μS r + r * serviceMean μOn) / (r * serviceLaplace μS r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hR2 : MemLp id 2 (expMeasure r) := TauCeti.Probability.memLp_id_expMeasure hr
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hR1 : Integrable id (expMeasure r) :=
    memLp_one_iff_integrable.mp (hR2.mono_exponent one_le_two)
  have hprob_eq := probReal_lt_expMeasure hS0 hr
  have hlap_pos : 0 < serviceLaplace μS r := (serviceLaplace_pos_of_Iio_zero hS0 hr.le).1
  have hpos : 0 < (μS.prod (expMeasure r)) {q : ℝ × ℝ | q.1 < q.2} := by
    have hreal : 0 < (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2} := by
      rwa [hprob_eq]
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hmin_prod : Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2) (μS.prod (expMeasure r)) := by
    refine Integrable.mono'
      ((hS1.comp_fst (expMeasure r)).norm.add (hR1.comp_snd μS).norm) (by fun_prop) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs]
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl
  have hmin_eq : ∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod (expMeasure r)) =
      (1 - serviceLaplace μS r) / r := by
    rw [integral_prod _ hmin_prod]
    have hae : (fun s : ℝ ↦ ∫ t : ℝ, min s t ∂(expMeasure r)) =ᵐ[μS]
        fun s : ℝ ↦ (1 - Real.exp (-(r * s))) / r := by
      filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
      exact integral_min_expMeasure hr hs
    have hexp_int := integrable_exp_neg_of_Iio_zero hS0 hr.le
    rw [integral_congr_ae hae, integral_div,
      integral_sub (integrable_const 1) hexp_int,
      integral_const, probReal_univ, one_smul, serviceLaplace_apply]
  rw [serviceMean_resetServiceLaw hS2 hR2 hOn2 hpos, hmin_eq, hprob_eq]
  field_simp [hr.ne', hlap_pos.ne']

/-- Dominance of sharp resetting over Poisson resetting: for any continuous nonnegative $L^2$
service-time law $\mu_S$ ($\forall \tau, \mu_S(\{\tau\}) = 0$) and any Poisson resetting rate
$r > 0$,
$\inf_{\tau > 0,\, q_S(\tau) < 1} \langle S_\tau \rangle \le
\frac{1 - \widetilde{S}(r) + r \langle S_{on} \rangle}{r \widetilde{S}(r)}$. -/
theorem sInf_sharpMeanService_le_poisson {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hcont : ∀ τ : ℝ, μS {τ} = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) :
    sInf (sharpMeanService μS μOn '' {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1}) ≤
      (1 - serviceLaplace μS r + r * serviceMean μOn) / (r * serviceLaplace μS r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hR2 : MemLp id 2 (expMeasure r) := TauCeti.Probability.memLp_id_expMeasure hr
  have hlap_pos : 0 < serviceLaplace μS r := (serviceLaplace_pos_of_Iio_zero hS0 hr.le).1
  have hpos : 0 < (μS.prod (expMeasure r)) {q : ℝ × ℝ | q.1 < q.2} := by
    have hreal : 0 < (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2} := by
      rw [probReal_lt_expMeasure hS0 hr]
      exact hlap_pos
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  rw [← serviceMean_resetServiceLaw_expMeasure hS0 hS2 hOn2 hr]
  exact sInf_sharpMeanService_le_serviceMean_resetServiceLaw
    hS0 (expMeasure_Iio_zero r) hOn0 hcont hS2 hR2 hOn2 hpos

/-- Pointwise dominance when an optimal sharp resetting period $\tau^*$ exists:
$\langle S_{\tau^*} \rangle \le \langle S_r \rangle$ for every Poisson resetting rate $r > 0$. -/
theorem sharpMeanService_le_poisson_of_isMinOn {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hcont : ∀ τ : ℝ, μS {τ} = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {τStar : ℝ} (hτStar : τStar ∈ {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1})
    (hmin : IsMinOn (sharpMeanService μS μOn) {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1} τStar)
    {r : ℝ} (hr : 0 < r) :
    sharpMeanService μS μOn τStar ≤
      (1 - serviceLaplace μS r + r * serviceMean μOn) / (r * serviceLaplace μS r) := by
  have hle_sInf : sharpMeanService μS μOn τStar ≤
      sInf (sharpMeanService μS μOn '' {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1}) := by
    refine le_csInf ⟨sharpMeanService μS μOn τStar, mem_image_of_mem _ hτStar⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hmin hτ
  exact hle_sInf.trans (sInf_sharpMeanService_le_poisson hS0 hOn0 hcont hS2 hOn2 hr)

end Papers.arxiv_2404_08961

end
