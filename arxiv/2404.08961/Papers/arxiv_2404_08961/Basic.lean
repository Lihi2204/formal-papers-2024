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

public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preliminaries and General Renewal Theory for Queues with Resetting

This module formalizes Sections 2–3 and Appendix A of Roy, Biswas, and Pal (`arXiv:2404.08961v1`),
establishing the stationary $M/G/1$ queue length and waiting-time formulas together with the renewal
distribution, Laplace transform, and first two moments of a service time under general resetting
with overhead time.

## Main declarations

* `Papers.arxiv_2404_08961.serviceMean`, `Papers.arxiv_2404_08961.serviceSecondMoment`,
  `Papers.arxiv_2404_08961.serviceVariance`, `Papers.arxiv_2404_08961.serviceCVSq`:
  mean, second moment, variance, and squared coefficient of variation of a service-time law.
* `Papers.arxiv_2404_08961.mg1MeanQueueLength`,
  `Papers.arxiv_2404_08961.mg1MeanQueueLength_eq_pk`,
  `Papers.arxiv_2404_08961.mg1MeanResponseTime_eq_pk`:
  Little's law and Pollaczek–Khinchin mean queue-length and mean waiting-time formulas.
* `Papers.arxiv_2404_08961.underlyingServiceLaw`,
  `Papers.arxiv_2404_08961.serviceCVSq_underlyingServiceLaw`:
  total underlying service time $S_u = S + S_{on}$ and its squared coefficient of variation.
* `Papers.arxiv_2404_08961.IsResetServiceLaw`,
  `Papers.arxiv_2404_08961.resetServiceLaw`,
  `Papers.arxiv_2404_08961.isResetServiceLaw_resetServiceLaw`,
  `Papers.arxiv_2404_08961.resetServiceLaw_Iio_zero`,
  `Papers.arxiv_2404_08961.memLp_two_resetServiceLaw`:
  renewal equation for the compound service time $S_R$, constructive existence of a nonnegative
  $L^2$ probability solution.
* `Papers.arxiv_2404_08961.serviceLaplace_of_isResetServiceLaw`,
  `Papers.arxiv_2404_08961.serviceMean_of_isResetServiceLaw`,
  `Papers.arxiv_2404_08961.serviceSecondMoment_of_isResetServiceLaw`:
  Laplace transform (moment generating function), mean, and second moment of $S_R$.

## Source correspondence

Corresponds to Sections `\label{model}`, and Appendix `\label{appa}`
(`\label{ren2}`–`\label{srn}`) in
`queue_main.tex` (`arXiv:2404.08961v1`).

## Formalization Notes

None in the results formalized in this module (in Appendix `\label{appa}`, the intermediate display
in line 540 swaps the indicator subscripts $I(R \le S)$ and $I(S < R)$ before recovering the
correct expression in the next step).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_08961

/-! ### 1. Service Moments, Coefficient of Variation, and Pollaczek–Khinchin Formulas -/

/-- Mean $\langle X \rangle = \int x\,\mu(\mathrm{d}x)$ of a nonnegative random variable with law
$\mu$. -/
def serviceMean (μ : Measure ℝ) : ℝ :=
  ∫ x, x ∂μ

/-- Definitional unfolding of `serviceMean`. -/
lemma serviceMean_def (μ : Measure ℝ) : serviceMean μ = ∫ x, x ∂μ := by rfl

/-- Second moment $\langle X^2 \rangle = \int x^2\,\mu(\mathrm{d}x)$ of a random variable with law
$\mu$. -/
def serviceSecondMoment (μ : Measure ℝ) : ℝ :=
  ∫ x, x ^ 2 ∂μ

/-- Definitional unfolding of `serviceSecondMoment`. -/
lemma serviceSecondMoment_def (μ : Measure ℝ) : serviceSecondMoment μ = ∫ x, x ^ 2 ∂μ := by rfl

/-- Variance $\sigma^2(X) = \mathrm{Var}[\mathrm{id}; \mu]$ of a random variable with law $\mu$. -/
def serviceVariance (μ : Measure ℝ) : ℝ :=
  variance id μ

/-- Definitional unfolding of `serviceVariance`. -/
lemma serviceVariance_def (μ : Measure ℝ) : serviceVariance μ = variance id μ := by rfl

/-- Squared coefficient of variation $CV_X^2 = \sigma^2(X) / \langle X \rangle^2$ of a random
variable with law $\mu$. -/
def serviceCVSq (μ : Measure ℝ) : ℝ :=
  serviceVariance μ / (serviceMean μ) ^ 2

/-- Definitional unfolding of `serviceCVSq`. -/
lemma serviceCVSq_def (μ : Measure ℝ) :
    serviceCVSq μ = serviceVariance μ / (serviceMean μ) ^ 2 := by rfl

/-- Stationary mean number of jobs $\langle N \rangle = \lambda \langle T \rangle$ in an $M/G/1$
queue by Little's law. -/
def mg1MeanQueueLength (lam : ℝ) (μS : Measure ℝ) : ℝ :=
  lam * mg1MeanResponseTime lam μS

/-- Definitional unfolding of `mg1MeanQueueLength`. -/
lemma mg1MeanQueueLength_def (lam : ℝ) (μS : Measure ℝ) :
    mg1MeanQueueLength lam μS = lam * mg1MeanResponseTime lam μS := by rfl

/-- Variance identity $\sigma^2(X) = \langle X^2 \rangle - \langle X \rangle^2$ for $X \in L^2(\mu)$
under a probability measure $\mu$. -/
theorem serviceVariance_eq_sub_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    serviceVariance μ = serviceSecondMoment μ - (serviceMean μ) ^ 2 := by
  rw [serviceVariance_def, variance_eq_sub hμ2, serviceSecondMoment_def, serviceMean_def]
  simp [Pi.pow_apply]

/-- Relation between squared coefficient of variation and the first two moments:
$CV_X^2 = \langle X^2 \rangle / \langle X \rangle^2 - 1$ when $\langle X \rangle \ne 0$. -/
theorem serviceCVSq_eq_sub_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (hmean : serviceMean μ ≠ 0) :
    serviceCVSq μ = serviceSecondMoment μ / (serviceMean μ) ^ 2 - 1 := by
  rw [serviceCVSq_def, serviceVariance_eq_sub_sq hμ2]
  field_simp

/-- Pollaczek–Khinchin mean queue-length formula: for arrival rate $\lambda > 0$, service law
$\mu_S \in L^2$ with $\langle S_u \rangle \ne 0$, and subcritical utilization
$\rho = \lambda \langle S_u \rangle < 1$,
$\langle N \rangle = \frac{\rho}{1 - \rho} + \frac{\rho^2}{2(1 - \rho)}(CV_u^2 - 1)$. -/
theorem mg1MeanQueueLength_eq_pk {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : serviceMean μS ≠ 0) {lam : ℝ} (_hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    mg1MeanQueueLength lam μS =
      mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) +
        (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
          (serviceCVSq μS - 1) := by
  have h1m : 1 - mg1TrafficIntensity lam μS ≠ 0 := sub_ne_zero.mpr hrho.ne'
  have hmean' : ∫ s, s ∂μS ≠ 0 := by simpa [serviceMean_def] using hmean
  rw [mg1MeanQueueLength_def, mg1MeanResponseTime_def, mg1MeanWaitFormula_def,
    mg1TrafficIntensity_def, serviceCVSq_eq_sub_one hS2 hmean,
    serviceSecondMoment_def, serviceMean_def]
  rw [mg1TrafficIntensity_def] at h1m
  field_simp [h1m, hmean']
  ring

/-- Pollaczek–Khinchin mean waiting-time formula: with effective service rate
$\eta = \langle S_u \rangle^{-1}$ and utilization
$\rho = \lambda / \eta = \lambda \langle S_u \rangle$,
$\langle T \rangle = \frac{1/\eta}{1 - \rho} + \frac{\rho/\eta}{2(1 - \rho)}(CV_u^2 - 1)$. -/
theorem mg1MeanResponseTime_eq_pk {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : serviceMean μS ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    let eta := (serviceMean μS)⁻¹
    let rho := lam / eta
    mg1MeanResponseTime lam μS =
      (1 / eta) / (1 - rho) + (rho / eta) / (2 * (1 - rho)) * (serviceCVSq μS - 1) := by
  intro eta rho
  have hrho_eq : rho = mg1TrafficIntensity lam μS := by
    simp [rho, eta, mg1TrafficIntensity_def, serviceMean_def, div_eq_mul_inv]
  have hpk := mg1MeanQueueLength_eq_pk hS2 hmean hlam hrho
  rw [mg1MeanQueueLength_def] at hpk
  have hresp : mg1MeanResponseTime lam μS = lam⁻¹ * (lam * mg1MeanResponseTime lam μS) := by
    field_simp [hlam.ne']
  rw [hresp, hpk, ← hrho_eq]
  have h1m : 1 - rho ≠ 0 := by rw [hrho_eq]; exact sub_ne_zero.mpr hrho.ne'
  have heta : eta ≠ 0 := inv_ne_zero hmean
  have hlam_eq : lam = rho * eta := by
    simp [rho, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ heta]
  field_simp [hlam.ne', heta, h1m]
  rw [hlam_eq]
  ring

/-- Stationary $M/G/1$ sojourn-time Pollaczek–Khinchin identity connecting the Lindley stationary
waiting-time distribution `mg1StationaryWait` to the mean response-time formula for nonnegative
service laws. -/
theorem mg1StationaryMeanResponseTime_eq_pk {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS2 : MemLp id 2 μS) (hmean : serviceMean μS ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) (hrho : mg1TrafficIntensity lam μS < 1) :
    let eta := (serviceMean μS)⁻¹
    let rho := lam / eta
    (∫ w, w ∂(mg1StationaryWait lam μS)) + serviceMean μS =
      (1 / eta) / (1 - rho) + (rho / eta) / (2 * (1 - rho)) * (serviceCVSq μS - 1) := by
  rw [serviceMean_def, integral_id_add_mg1StationaryWait hsupp hlam hS2 hrho]
  exact mg1MeanResponseTime_eq_pk hS2 hmean hlam hrho

/-- Stationary $M/G/1$ Little's law and Pollaczek–Khinchin formula connecting the stationary waiting
time `mg1StationaryWait` to `mg1MeanQueueLength`. -/
theorem mg1StationaryMeanQueueLength_eq_pk {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS2 : MemLp id 2 μS) (hmean : serviceMean μS ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) (hrho : mg1TrafficIntensity lam μS < 1) :
    lam * ((∫ w, w ∂(mg1StationaryWait lam μS)) + serviceMean μS) =
      mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) +
        (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
          (serviceCVSq μS - 1) := by
  rw [serviceMean_def, integral_id_add_mg1StationaryWait hsupp hlam hS2 hrho,
    ← mg1MeanQueueLength_def]
  exact mg1MeanQueueLength_eq_pk hS2 hmean hlam hrho

/-! ### 2. Underlying Service Time with Overhead $S_u = S + S_{on}$ -/

/-- Distribution of the total underlying service time $S_u = S + S_{on}$ for independent service
time $S \sim \mu_S$ and overhead time $S_{on} \sim \mu_{On}$. -/
def underlyingServiceLaw (μS μOn : Measure ℝ) : Measure ℝ :=
  (μS.prod μOn).map (fun p : ℝ × ℝ ↦ p.1 + p.2)

/-- Definitional unfolding of `underlyingServiceLaw`. -/
lemma underlyingServiceLaw_def (μS μOn : Measure ℝ) :
    underlyingServiceLaw μS μOn = (μS.prod μOn).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by rfl

/-- Evaluation of `underlyingServiceLaw` on a measurable set. -/
@[simp, grind =]
lemma underlyingServiceLaw_apply (μS μOn : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    underlyingServiceLaw μS μOn s =
      (μS.prod μOn) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) := by
  rw [underlyingServiceLaw_def,
    Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) hs]

/-- If $\mu_S$ and $\mu_{On}$ are probability measures, then `underlyingServiceLaw μS μOn` is a
probability measure. -/
theorem isProbabilityMeasure_underlyingServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn] :
    IsProbabilityMeasure (underlyingServiceLaw μS μOn) := by
  rw [underlyingServiceLaw_def]
  infer_instance

/-- Additivity of means $\langle S_u \rangle = \langle S \rangle + \langle S_{on} \rangle$. -/
theorem serviceMean_underlyingServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS : Integrable id μS) (hOn : Integrable id μOn) :
    serviceMean (underlyingServiceLaw μS μOn) = serviceMean μS + serviceMean μOn := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μS.prod μOn) := hS.comp_fst μOn
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μS.prod μOn) := hOn.comp_snd μS
  have hmap := integral_map (μ := μS.prod μOn) (φ := fun p : ℝ × ℝ ↦ p.1 + p.2)
    (f := fun z : ℝ ↦ z) (by fun_prop) aestronglyMeasurable_id
  rw [serviceMean_def, underlyingServiceLaw_def, hmap, integral_add h1 h2,
    integral_prod _ h1, integral_prod _ h2, serviceMean_def, serviceMean_def]
  simp

/-- Second moment of $S_u = S + S_{on}$ for independent $S, S_{on} \in L^2$. -/
theorem serviceSecondMoment_underlyingServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn) :
    serviceSecondMoment (underlyingServiceLaw μS μOn) =
      serviceSecondMoment μS + 2 * serviceMean μS * serviceMean μOn +
        serviceSecondMoment μOn := by
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  have hSsq : Integrable (fun x : ℝ ↦ x ^ 2) μS :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hS2
  have hOnsq : Integrable (fun x : ℝ ↦ x ^ 2) μOn :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hOn2
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μS.prod μOn) := hSsq.comp_fst μOn
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μS.prod μOn) := hOnsq.comp_snd μS
  have h12 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (μS.prod μOn) :=
    (hS1.mul_prod hOn1).const_mul 2
  have hmap := integral_map (μ := μS.prod μOn) (φ := fun p : ℝ × ℝ ↦ p.1 + p.2)
    (f := fun z : ℝ ↦ z ^ 2) (by fun_prop) (by fun_prop)
  rw [serviceSecondMoment_def, underlyingServiceLaw_def, hmap]
  have hrew : ∀ p : ℝ × ℝ, (p.1 + p.2) ^ 2 = p.1 ^ 2 + 2 * (p.1 * p.2) + p.2 ^ 2 := by
    intro p; ring
  simp_rw [hrew]
  have h1_12 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 2 * (p.1 * p.2)) (μS.prod μOn) := h1.add h12
  rw [integral_add h1_12 h2, integral_add h1 h12,
    integral_prod _ h1, integral_prod _ h2, integral_const_mul,
    integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  simp only [integral_const, probReal_univ, one_smul, serviceSecondMoment_def,
    serviceMean_def]
  ring

/-- Additivity of variances $\sigma^2(S_u) = \sigma^2(S) + \sigma^2(S_{on})$ and squared
coefficient of variation formula
$CV_u^2 = \frac{\sigma^2(S) + \sigma^2(S_{on})}{\langle S + S_{on} \rangle^2}$. -/
theorem serviceCVSq_underlyingServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn) :
    serviceCVSq (underlyingServiceLaw μS μOn) =
      (serviceVariance μS + serviceVariance μOn) /
        (serviceMean (underlyingServiceLaw μS μOn)) ^ 2 := by
  have _ : IsProbabilityMeasure (underlyingServiceLaw μS μOn) :=
    isProbabilityMeasure_underlyingServiceLaw
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  have hSu2 : MemLp id 2 (underlyingServiceLaw μS μOn) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μS.prod μOn) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable.aestronglyMeasurable
    rw [underlyingServiceLaw_def,
      memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact (hS2.comp_fst μOn).add (hOn2.comp_snd μS)
  rw [serviceCVSq_def, serviceVariance_eq_sub_sq hSu2,
    serviceSecondMoment_underlyingServiceLaw hS2 hOn2,
    serviceMean_underlyingServiceLaw hS1 hOn1,
    serviceVariance_eq_sub_sq hS2, serviceVariance_eq_sub_sq hOn2]
  ring_nf

/-! ### 3. Renewal Structure of Service Time under General Resetting -/

/-- Single-cycle renewal map $S_R = S_{on} + \min(S, R) + I(R \le S) S_R'$ applied to
$(S, R, S_{on}, S_R')$. -/
def resetRenewalStep (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  p.2.2.1 + min p.1 p.2.1 + if p.2.1 ≤ p.1 then p.2.2.2 else 0

/-- Definitional unfolding of `resetRenewalStep`. -/
lemma resetRenewalStep_def (p : ℝ × ℝ × ℝ × ℝ) :
    resetRenewalStep p = p.2.2.1 + min p.1 p.2.1 + if p.2.1 ≤ p.1 then p.2.2.2 else 0 := by
  rfl

@[fun_prop]
private lemma measurable_resetRenewalStep : Measurable resetRenewalStep := by
  unfold resetRenewalStep
  refine ((measurable_fst.comp (measurable_snd.comp measurable_snd)).add
    (measurable_fst.min (measurable_fst.comp measurable_snd))).add ?_
  exact Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_const

/-- Renewal equation predicate: $\mu_{S_R}$ is the law of
$S_{on} + \min(S, R) + I(R \le S) S_R'$ where $(S, R, S_{on}, S_R') \sim
\mu_S \otimes \mu_R \otimes \mu_{On} \otimes \mu_{S_R}$. -/
def IsResetServiceLaw (μS μR μOn μSR : Measure ℝ) : Prop :=
  μSR = (μS.prod (μR.prod (μOn.prod μSR))).map resetRenewalStep

/-- Definitional unfolding of `IsResetServiceLaw`. -/
lemma isResetServiceLaw_def (μS μR μOn μSR : Measure ℝ) :
    IsResetServiceLaw μS μR μOn μSR ↔
      μSR = (μS.prod (μR.prod (μOn.prod μSR))).map resetRenewalStep := by
  rfl

private def resetSuccessMeasure (μS μR μOn : Measure ℝ) : Measure ℝ :=
  ((μS.prod (μR.prod μOn)).restrict {p : ℝ × ℝ × ℝ | p.1 < p.2.1}).map
    (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.1)

private def resetFailMeasure (μS μR μOn : Measure ℝ) : Measure ℝ :=
  ((μS.prod (μR.prod μOn)).restrict {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1}).map
    (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1)

private def convMeasure (μ ν : Measure ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)

private def failIterMeasure (μS μR μOn : Measure ℝ) : ℕ → Measure ℝ
  | 0 => resetSuccessMeasure μS μR μOn
  | n + 1 => convMeasure (resetFailMeasure μS μR μOn) (failIterMeasure μS μR μOn n)

/-- Constructive renewal service-time measure $\mu_{S_R} = \sum_{n=0}^\infty \beta^{*n} * \alpha$
summing over $n$ failed service cycles prior to completion before reset. -/
def resetServiceLaw (μS μR μOn : Measure ℝ) : Measure ℝ :=
  Measure.sum (failIterMeasure μS μR μOn)

private lemma prod_assoc_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    ((μ.prod ν).prod ρ).map (fun q : (α × β) × γ ↦ (q.1.1, (q.1.2, q.2))) =
      μ.prod (ν.prod ρ) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hm : Measurable (fun q : (α × β) × γ ↦ (q.1.1, (q.1.2, q.2))) := by fun_prop
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun q : (α × β) × γ ↦ (q.1.1, (q.1.2, q.2))) ⁻¹' (s ×ˢ t) =
      {q : (α × β) × γ | q.1.1 ∈ s ∧ (q.1.2, q.2) ∈ t} := rfl
  have hset : MeasurableSet {q : (α × β) × γ | q.1.1 ∈ s ∧ (q.1.2, q.2) ∈ t} :=
    (hs.preimage (measurable_fst.comp measurable_fst)).inter
      (ht.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [hpre, Measure.prod_apply hset]
  have hslice : ∀ ab : α × β,
      ρ (Prod.mk ab ⁻¹' {q : (α × β) × γ | q.1.1 ∈ s ∧ (q.1.2, q.2) ∈ t}) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ab.1 * ρ (Prod.mk ab.2 ⁻¹' t) := by
    intro ⟨a, b⟩
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, one_mul]
      congr 1; ext c; simp [ha]
    · rw [Set.indicator_of_notMem ha, zero_mul]
      have h0 : Prod.mk (a, b) ⁻¹' {q : (α × β) × γ | q.1.1 ∈ s ∧ (q.1.2, q.2) ∈ t} = ∅ := by
        ext c; simp [ha]
      rw [h0, measure_empty]
  simp_rw [hslice]
  have hmeas_g : Measurable (fun b : β ↦ ρ (Prod.mk b ⁻¹' t)) := measurable_measure_prodMk_left ht
  have hmeas_f : Measurable (fun a : α ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a) :=
    Measurable.indicator measurable_const hs
  have hmeas_fg : AEMeasurable
      (fun q : α × β ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 * ρ (Prod.mk q.2 ⁻¹' t))
      (μ.prod ν) :=
    ((hmeas_f.comp measurable_fst).mul (hmeas_g.comp measurable_snd)).aemeasurable
  rw [MeasureTheory.lintegral_prod _ hmeas_fg]
  simp_rw [MeasureTheory.lintegral_const_mul _ hmeas_g]
  rw [MeasureTheory.lintegral_mul_const _ hmeas_f,
    MeasureTheory.lintegral_indicator_const hs, one_mul, Measure.prod_apply ht]

private lemma prod_four_assoc_31 (μS μR μOn ν : Measure ℝ)
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    [IsProbabilityMeasure μOn] [IsFiniteMeasure ν] :
    ((μS.prod (μR.prod μOn)).prod ν).map
        (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2.1, q.1.2.2, q.2)) =
      μS.prod (μR.prod (μOn.prod ν)) := by
  have h1 : ((μS.prod (μR.prod μOn)).prod ν).map
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) = μS.prod ((μR.prod μOn).prod ν) :=
    prod_assoc_eq μS (μR.prod μOn) ν
  have h2 : ((μR.prod μOn).prod ν).map (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) =
      μR.prod (μOn.prod ν) := prod_assoc_eq μR μOn ν
  calc ((μS.prod (μR.prod μOn)).prod ν).map
        (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2.1, q.1.2.2, q.2))
      = (μS.prod ((μR.prod μOn).prod ν)).map
          (Prod.map id (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2)))) := by
          rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
          rfl
    _ = μS.prod (μR.prod (μOn.prod ν)) := by
          rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, h2]

private lemma prod_four_assoc_22 (μS μR μOn ν : Measure ℝ)
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    [IsProbabilityMeasure μOn] [IsFiniteMeasure ν] :
    ((μS.prod μR).prod (μOn.prod ν)).map
        (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (z.1.1, z.1.2, z.2.1, z.2.2)) =
      μS.prod (μR.prod (μOn.prod ν)) :=
  prod_assoc_eq μS μR (μOn.prod ν)

private lemma resetStep_decompose {μS μR μOn ν : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    [IsProbabilityMeasure μOn] [IsFiniteMeasure ν] :
    (μS.prod (μR.prod (μOn.prod ν))).map resetRenewalStep =
      (ν univ) • resetSuccessMeasure μS μR μOn +
        convMeasure (resetFailMeasure μS μR μOn) ν := by
  ext E hE
  have hmeas_sr : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < p.2.1} :=
    measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
  have hmeas_rs : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} :=
    measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
  rw [Measure.map_apply measurable_resetRenewalStep hE, add_apply, smul_apply,
    smul_eq_mul, resetSuccessMeasure,
    Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.1) hE,
    Measure.restrict_apply (hE.preimage (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.1)),
    convMeasure, Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) hE,
    resetFailMeasure]
  have hmap_prod :
      (((μS.prod (μR.prod μOn)).restrict {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1}).map
        (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1)).prod ν =
      (((μS.prod (μR.prod μOn)).prod ν).restrict
        ({p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} ×ˢ univ)).map
        (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.2.2 + q.1.2.1, q.2)) := by
    have hpm : Prod.map (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1) (id : ℝ → ℝ) =
        fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.2.2 + q.1.2.1, q.2) := by
      ext ⟨p, y⟩ <;> rfl
    conv_lhs => rw [← Measure.map_id (μ := ν)]
    rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.restrict_prod_eq_prod_univ, hpm]
  rw [hmap_prod, Measure.map_apply (by fun_prop) (hE.preimage (by fun_prop)),
    Measure.restrict_apply ((hE.preimage (by fun_prop)).preimage (by fun_prop))]
  rw [← prod_four_assoc_31 μS μR μOn ν,
    Measure.map_apply (by fun_prop) (hE.preimage measurable_resetRenewalStep)]
  set P := (μS.prod (μR.prod μOn)).prod ν
  have hA2 : MeasurableSet ({p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} ×ˢ (univ : Set ℝ)) :=
    hmeas_rs.prod MeasurableSet.univ
  have hdisj : Disjoint ({p : ℝ × ℝ × ℝ | p.1 < p.2.1} ×ˢ (univ : Set ℝ))
      ({p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} ×ˢ (univ : Set ℝ)) := by
    rw [Set.disjoint_left]
    rintro ⟨⟨s, r, on⟩, sr⟩ ⟨h1, _⟩ ⟨h2, _⟩
    simp only [mem_ofPred_eq] at h1 h2
    exact not_lt.mpr h2 h1
  have hunion : ({p : ℝ × ℝ × ℝ | p.1 < p.2.1} ×ˢ (univ : Set ℝ)) ∪
      ({p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} ×ˢ (univ : Set ℝ)) = univ := by
    ext ⟨⟨s, r, on⟩, sr⟩
    simp [lt_or_ge]
  set S0 := (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2.1, q.1.2.2, q.2)) ⁻¹'
    (resetRenewalStep ⁻¹' E)
  have hsplit : P S0 =
      P (S0 ∩ ({p : ℝ × ℝ × ℝ | p.1 < p.2.1} ×ˢ univ)) +
        P (S0 ∩ ({p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} ×ˢ univ)) := by
    rw [← measure_union (hdisj.mono inter_subset_right inter_subset_right)
      (((hE.preimage measurable_resetRenewalStep).preimage (by fun_prop)).inter hA2),
      ← inter_union_distrib_left, hunion, inter_univ]
  rw [hsplit]
  congr 1
  · have heq1 : S0 ∩ ({p : ℝ × ℝ × ℝ | p.1 < p.2.1} ×ˢ univ) =
        (((fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.1) ⁻¹' E) ∩ {p | p.1 < p.2.1}) ×ˢ univ := by
      ext ⟨⟨s, r, on⟩, sr⟩
      simp only [S0, mem_inter_iff, mem_preimage, resetRenewalStep, mem_prod, mem_ofPred_eq,
        mem_univ, and_true]
      constructor
      · rintro ⟨hE', hlt⟩
        have hnot : ¬ (r ≤ s) := not_le.mpr hlt
        simpa [hnot, min_eq_left hlt.le] using And.intro hE' hlt
      · rintro ⟨hE', hlt⟩
        have hnot : ¬ (r ≤ s) := not_le.mpr hlt
        refine ⟨?_, hlt⟩
        simpa [hnot, min_eq_left hlt.le] using hE'
    rw [heq1, Measure.prod_prod, mul_comm]
  · have heq2 : S0 ∩ ({p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} ×ˢ univ) =
        ((fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.2.2 + q.1.2.1, q.2)) ⁻¹'
          ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' E)) ∩
        ({p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} ×ˢ univ) := by
      ext ⟨⟨s, r, on⟩, sr⟩
      simp only [S0, mem_inter_iff, mem_preimage, resetRenewalStep, mem_prod, mem_ofPred_eq,
        mem_univ, and_true]
      constructor
      · rintro ⟨hE', hle⟩
        refine ⟨?_, hle⟩
        simpa [hle, min_eq_right hle, add_assoc] using hE'
      · rintro ⟨hE', hle⟩
        refine ⟨?_, hle⟩
        simpa [hle, min_eq_right hle, add_assoc] using hE'
    rw [heq2]

private lemma failIterMeasure_univ {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn] (n : ℕ) :
    failIterMeasure μS μR μOn n univ =
      ((μS.prod μR) {p : ℝ × ℝ | p.2 ≤ p.1}) ^ n *
        (μS.prod μR) {p : ℝ × ℝ | p.1 < p.2} := by
  have hm_assoc : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) := by fun_prop
  induction n with
  | zero =>
    simp only [failIterMeasure, pow_zero, one_mul, resetSuccessMeasure]
    have hset : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < p.2.1} :=
      measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ← prod_assoc_eq μS μR μOn, Measure.map_apply hm_assoc hset]
    have hpre : (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
        {p : ℝ × ℝ × ℝ | p.1 < p.2.1} = {p : ℝ × ℝ | p.1 < p.2} ×ˢ univ := by
      ext ⟨⟨s, r⟩, on⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  | succ n ih =>
    simp only [failIterMeasure, convMeasure]
    have hfin_fail : IsFiniteMeasure (resetFailMeasure μS μR μOn) := by
      unfold resetFailMeasure; infer_instance
    have hfin_iter : IsFiniteMeasure (failIterMeasure μS μR μOn n) := by
      refine ⟨?_⟩
      rw [ih]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (measure_lt_top _ _))
        (measure_lt_top _ _)
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, ih]
    have hfail_univ : resetFailMeasure μS μR μOn univ = (μS.prod μR) {p : ℝ × ℝ | p.2 ≤ p.1} := by
      unfold resetFailMeasure
      have hset : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} :=
        measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter,
        ← prod_assoc_eq μS μR μOn, Measure.map_apply hm_assoc hset]
      have hpre : (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
          {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} = {p : ℝ × ℝ | p.2 ≤ p.1} ×ˢ univ := by
        ext ⟨⟨s, r⟩, on⟩; simp
      rw [hpre, Measure.prod_prod, measure_univ, mul_one]
    rw [hfail_univ, pow_succ', mul_assoc]

private lemma isFiniteMeasure_failIterMeasure {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn] (n : ℕ) :
    IsFiniteMeasure (failIterMeasure μS μR μOn n) := by
  refine ⟨?_⟩
  rw [failIterMeasure_univ]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (measure_lt_top _ _)) (measure_lt_top _ _)

/-- Under $\Pr(S < R) > 0$, the constructive renewal service-time measure `resetServiceLaw` is a
probability measure. -/
theorem isProbabilityMeasure_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hpos : 0 < (μS.prod μR) {p : ℝ × ℝ | p.1 < p.2}) :
    IsProbabilityMeasure (resetServiceLaw μS μR μOn) := by
  refine ⟨?_⟩
  unfold resetServiceLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [failIterMeasure_univ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hcompl : {p : ℝ × ℝ | p.2 ≤ p.1} = {p : ℝ × ℝ | p.1 < p.2}ᶜ := by
    ext p; simp [not_lt]
  have hsum : (μS.prod μR) {p : ℝ × ℝ | p.2 ≤ p.1} + (μS.prod μR) {p : ℝ × ℝ | p.1 < p.2} = 1 := by
    rw [hcompl, measure_compl (measurableSet_lt measurable_fst measurable_snd)
      (measure_ne_top _ _), measure_univ]
    exact tsub_add_cancel_of_le prob_le_one
  have hsub : 1 - (μS.prod μR) {p : ℝ × ℝ | p.2 ≤ p.1} =
      (μS.prod μR) {p : ℝ × ℝ | p.1 < p.2} :=
    ENNReal.sub_eq_of_eq_add_rev (measure_ne_top _ _) hsum.symm
  rw [hsub]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)

private lemma ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

/-- The constructive measure `resetServiceLaw μS μR μOn` satisfies the renewal equation
`IsResetServiceLaw`. -/
theorem isResetServiceLaw_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hpos : 0 < (μS.prod μR) {p : ℝ × ℝ | p.1 < p.2}) :
    IsResetServiceLaw μS μR μOn (resetServiceLaw μS μR μOn) := by
  have _ : IsProbabilityMeasure (resetServiceLaw μS μR μOn) :=
    isProbabilityMeasure_resetServiceLaw hpos
  rw [isResetServiceLaw_def, resetStep_decompose, measure_univ, one_smul]
  refine Measure.ext fun E hE ↦ ?_
  have hm_add : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  have hfin_fail : IsFiniteMeasure (resetFailMeasure μS μR μOn) := by
    unfold resetFailMeasure; infer_instance
  have hfin_iter : ∀ n, SFinite (failIterMeasure μS μR μOn n) := fun n ↦
    let _ := isFiniteMeasure_failIterMeasure (μS := μS) (μR := μR) (μOn := μOn) n
    inferInstance
  have hprod_sum : (resetFailMeasure μS μR μOn).prod (resetServiceLaw μS μR μOn) =
      Measure.sum fun n ↦ (resetFailMeasure μS μR μOn).prod (failIterMeasure μS μR μOn n) := by
    rw [resetServiceLaw, Measure.prod_sum_right]
  have hconv : convMeasure (resetFailMeasure μS μR μOn) (resetServiceLaw μS μR μOn) E =
      ∑' n : ℕ, failIterMeasure μS μR μOn (n + 1) E := by
    rw [convMeasure, Measure.map_apply hm_add hE, hprod_sum,
      Measure.sum_apply _ (hE.preimage hm_add)]
    refine tsum_congr fun n ↦ ?_
    rw [failIterMeasure, convMeasure, Measure.map_apply hm_add hE]
  have hsum : resetServiceLaw μS μR μOn E =
      resetSuccessMeasure μS μR μOn E + ∑' n : ℕ, failIterMeasure μS μR μOn (n + 1) E := by
    rw [resetServiceLaw, Measure.sum_apply _ hE, ennreal_tsum_zero_add, failIterMeasure]
  rw [add_apply, hconv, hsum]

/-! ### 4. Laplace Transform and Moments of $S_R$ -/

/-- Exact Laplace transform (moment generating function) of $S_R$:
$\widetilde{S}_R(p) = \frac{\Pr(S < R)\widetilde{S}_{\min}(p)\widetilde{S}_{on}(p)}
{1 - \Pr(R \le S)\widetilde{R}_{\min}(p)\widetilde{S}_{on}(p)}$, written in terms of the
restricted expectations $\int_{\{S < R\}} e^{-p S}\,\mathrm{d}(\mu_S \otimes \mu_R) =
\Pr(S < R)\widetilde{S}_{\min}(p)$ and $\int_{\{R \le S\}} e^{-p R}\,\mathrm{d}(\mu_S \otimes \mu_R)
= \Pr(R \le S)\widetilde{R}_{\min}(p)$. -/
theorem serviceLaplace_of_isResetServiceLaw {μS μR μOn μSR : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    [IsProbabilityMeasure μOn] [IsProbabilityMeasure μSR]
    (hren : IsResetServiceLaw μS μR μOn μSR) {p : ℝ}
    (hOn_int : Integrable (fun x : ℝ ↦ Real.exp (-(p * x))) μOn)
    (hSR_int : Integrable (fun x : ℝ ↦ Real.exp (-(p * x))) μSR)
    (hS_int : Integrable (fun x : ℝ ↦ Real.exp (-(p * x))) μS)
    (hR_int : Integrable (fun x : ℝ ↦ Real.exp (-(p * x))) μR)
    (hpos : 0 < (μS.prod μR) {q : ℝ × ℝ | q.1 < q.2}) :
    let succLap := ∫ q : ℝ × ℝ in {q | q.1 < q.2}, Real.exp (-(p * q.1)) ∂(μS.prod μR)
    let failLap := ∫ q : ℝ × ℝ in {q | q.2 ≤ q.1}, Real.exp (-(p * q.2)) ∂(μS.prod μR)
    serviceLaplace μSR p =
      (succLap * serviceLaplace μOn p) / (1 - failLap * serviceLaplace μOn p) ∧
      1 - failLap * serviceLaplace μOn p ≠ 0 := by
  intro succLap failLap
  have hmeas_lt : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hmeas_le : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hS_prod : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.1))) (μS.prod μR) :=
    hS_int.comp_fst μR
  have hR_prod : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.2))) (μS.prod μR) :=
    hR_int.comp_snd μS
  let f1 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦
    {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q ↦ Real.exp (-(p * q.1))) z.1 *
      Real.exp (-(p * z.2.1))
  let f2 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦
    {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ Real.exp (-(p * q.2))) z.1 *
      (Real.exp (-(p * z.2.1)) * Real.exp (-(p * z.2.2)))
  have hf1_int : Integrable f1 ((μS.prod μR).prod (μOn.prod μSR)) :=
    (hS_prod.indicator hmeas_lt).mul_prod (hOn_int.comp_fst μSR)
  have hf2_int : Integrable f2 ((μS.prod μR).prod (μOn.prod μSR)) :=
    (hR_prod.indicator hmeas_le).mul_prod (hOn_int.mul_prod hSR_int)
  have hstep_eq : (fun z : (ℝ × ℝ) × ℝ × ℝ ↦
      Real.exp (-(p * resetRenewalStep (z.1.1, z.1.2, z.2.1, z.2.2)))) =
      f1 + f2 := by
    ext ⟨⟨s, r⟩, ⟨on, sr⟩⟩
    simp only [Pi.add_apply, resetRenewalStep, f1, f2]
    by_cases hle : r ≤ s
    · have hnot : ¬ (s < r) := not_lt.mpr hle
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hle,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)), min_eq_right hle]
      simp only [zero_mul, zero_add, ← Real.exp_add]
      congr 1; ring
    · have hlt : s < r := lt_of_not_ge hle
      rw [Set.indicator_of_mem hlt, Set.indicator_of_notMem hle,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)), min_eq_left hlt.le]
      simp only [zero_mul, add_zero, ← Real.exp_add]
      congr 1; ring
  have hlap : serviceLaplace μSR p =
      succLap * serviceLaplace μOn p +
        failLap * (serviceLaplace μOn p * serviceLaplace μSR p) := by
    calc serviceLaplace μSR p
        = ∫ x, Real.exp (-(p * x)) ∂((μS.prod (μR.prod (μOn.prod μSR))).map resetRenewalStep) := by
            rw [serviceLaplace_apply, ← (isResetServiceLaw_def _ _ _ _).mp hren]
      _ = ∫ w, Real.exp (-(p * resetRenewalStep w)) ∂(μS.prod (μR.prod (μOn.prod μSR))) :=
            integral_map measurable_resetRenewalStep.aemeasurable (by fun_prop)
      _ = ∫ z : (ℝ × ℝ) × ℝ × ℝ,
            Real.exp (-(p * resetRenewalStep (z.1.1, z.1.2, z.2.1, z.2.2)))
            ∂((μS.prod μR).prod (μOn.prod μSR)) := by
            rw [← prod_four_assoc_22 μS μR μOn μSR]
            exact integral_map (by fun_prop) (by fun_prop)
      _ = ∫ z, (f1 + f2) z ∂((μS.prod μR).prod (μOn.prod μSR)) := by rw [hstep_eq]
      _ = (∫ z, f1 z ∂((μS.prod μR).prod (μOn.prod μSR))) +
            (∫ z, f2 z ∂((μS.prod μR).prod (μOn.prod μSR))) := integral_add hf1_int hf2_int
      _ = succLap * serviceLaplace μOn p +
            failLap * (serviceLaplace μOn p * serviceLaplace μSR p) := by
            have hI1 : ∫ z, f1 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                (∫ x, {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q ↦ Real.exp (-(p * q.1))) x
                  ∂(μS.prod μR)) *
                (∫ y : ℝ × ℝ, Real.exp (-(p * y.1)) ∂(μOn.prod μSR)) :=
              integral_prod_mul ({q : ℝ × ℝ | q.1 < q.2}.indicator (fun q ↦ Real.exp (-(p * q.1))))
                (fun y : ℝ × ℝ ↦ Real.exp (-(p * y.1)))
            have hI2 : ∫ z, f2 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                (∫ x, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ Real.exp (-(p * q.2))) x
                  ∂(μS.prod μR)) *
                (∫ y : ℝ × ℝ, Real.exp (-(p * y.1)) * Real.exp (-(p * y.2)) ∂(μOn.prod μSR)) :=
              integral_prod_mul ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ Real.exp (-(p * q.2))))
                (fun y : ℝ × ℝ ↦ Real.exp (-(p * y.1)) * Real.exp (-(p * y.2)))
            rw [hI1, hI2,
              integral_prod_mul (fun x : ℝ ↦ Real.exp (-(p * x))) (fun y : ℝ ↦ Real.exp (-(p * y))),
              integral_indicator hmeas_lt, integral_indicator hmeas_le,
              integral_fun_fst (fun x : ℝ ↦ Real.exp (-(p * x)))]
            simp [succLap, failLap, serviceLaplace_apply]
  have hlin : serviceLaplace μSR p * (1 - failLap * serviceLaplace μOn p) =
      succLap * serviceLaplace μOn p := by
    linarith
  have hsucc_pos : 0 < succLap := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hS_prod.integrableOn]
    have hsupp : Function.support (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.1))) = univ := by
      ext q; simp
    rw [hsupp, univ_inter]
    exact hpos
  have hOn_pos : 0 < serviceLaplace μOn p := by
    rw [serviceLaplace_apply, integral_pos_iff_support_of_nonneg
      (fun x ↦ (Real.exp_pos _).le) hOn_int]
    have hsupp : Function.support (fun x : ℝ ↦ Real.exp (-(p * x))) = univ := by
      ext x; simp
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hne : 1 - failLap * serviceLaplace μOn p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlin
    exact (mul_pos hsucc_pos hOn_pos).ne' hlin.symm
  exact ⟨eq_div_of_mul_eq hne hlin, hne⟩

/-- First moment of service time under general resetting:
$\langle S_R \rangle = \frac{\langle \min(S, R) \rangle + \langle S_{on} \rangle}{\Pr(S < R)}$. -/
theorem serviceMean_of_isResetServiceLaw {μS μR μOn μSR : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    [IsProbabilityMeasure μOn] [IsProbabilityMeasure μSR]
    (hren : IsResetServiceLaw μS μR μOn μSR)
    (hS : Integrable id μS) (hR : Integrable id μR)
    (hOn : Integrable id μOn) (hSR : Integrable id μSR)
    (hprob : 0 < (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2}) :
    serviceMean μSR =
      ((∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)) + serviceMean μOn) /
        (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} := by
  have hmeas_le : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hmin_int : Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2) (μS.prod μR) := by
    refine Integrable.mono' ((hS.comp_fst μR).norm.add (hR.comp_snd μS).norm) (by fun_prop) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs]
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl
  let g1 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦ z.2.1 + min z.1.1 z.1.2
  let g2 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦
    {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) z.1 * z.2.2
  have hg1_int : Integrable g1 ((μS.prod μR).prod (μOn.prod μSR)) :=
    (hOn.comp_fst μSR).comp_snd (μS.prod μR) |>.add (hmin_int.comp_fst (μOn.prod μSR))
  have hg2_int : Integrable g2 ((μS.prod μR).prod (μOn.prod μSR)) :=
    ((integrable_const (1 : ℝ)).indicator hmeas_le).mul_prod (hSR.comp_snd μOn)
  have hstep_eq : (fun z : (ℝ × ℝ) × ℝ × ℝ ↦
      resetRenewalStep (z.1.1, z.1.2, z.2.1, z.2.2)) = g1 + g2 := by
    ext ⟨⟨s, r⟩, ⟨on, sr⟩⟩
    simp only [Pi.add_apply, resetRenewalStep, g1, g2]
    by_cases hle : r ≤ s
    · rw [Set.indicator_of_mem hle, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)), one_mul]
    · rw [Set.indicator_of_notMem hle, ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)), zero_mul]
  have hmean_eq : serviceMean μSR =
      serviceMean μOn + (∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)) +
        (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1} * serviceMean μSR := by
    calc serviceMean μSR
        = ∫ x, x ∂((μS.prod (μR.prod (μOn.prod μSR))).map resetRenewalStep) := by
            rw [serviceMean_def, ← (isResetServiceLaw_def _ _ _ _).mp hren]
      _ = ∫ w, resetRenewalStep w ∂(μS.prod (μR.prod (μOn.prod μSR))) :=
            integral_map measurable_resetRenewalStep.aemeasurable aestronglyMeasurable_id
      _ = ∫ z : (ℝ × ℝ) × ℝ × ℝ, resetRenewalStep (z.1.1, z.1.2, z.2.1, z.2.2)
            ∂((μS.prod μR).prod (μOn.prod μSR)) := by
            rw [← prod_four_assoc_22 μS μR μOn μSR]
            exact integral_map (by fun_prop) measurable_resetRenewalStep.aestronglyMeasurable
      _ = ∫ z, (g1 + g2) z ∂((μS.prod μR).prod (μOn.prod μSR)) := by rw [hstep_eq]
      _ = (∫ z, g1 z ∂((μS.prod μR).prod (μOn.prod μSR))) +
            (∫ z, g2 z ∂((μS.prod μR).prod (μOn.prod μSR))) := integral_add hg1_int hg2_int
      _ = serviceMean μOn + (∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)) +
            (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1} * serviceMean μSR := by
            have hg1_val : ∫ z, g1 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                serviceMean μOn + ∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR) := by
              simp only [g1]
              have hg1a : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ ↦ w.2.1)
                  ((μS.prod μR).prod (μOn.prod μSR)) := (hOn.comp_fst μSR).comp_snd (μS.prod μR)
              rw [integral_add hg1a (hmin_int.comp_fst (μOn.prod μSR)),
                integral_fun_snd (fun y : ℝ × ℝ ↦ y.1),
                integral_fun_fst (fun x : ℝ × ℝ ↦ min x.1 x.2),
                integral_fun_fst (fun x : ℝ ↦ x)]
              simp [serviceMean_def]
            have hg2_val : ∫ z, g2 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1} * serviceMean μSR := by
              rw [integral_prod_mul ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)))
                  (fun y : ℝ × ℝ ↦ y.2),
                integral_indicator_const 1 hmeas_le,
                integral_fun_snd (fun y : ℝ ↦ y)]
              simp [serviceMean_def]
            rw [hg1_val, hg2_val]
  have hcompl : {q : ℝ × ℝ | q.2 ≤ q.1} = {q : ℝ × ℝ | q.1 < q.2}ᶜ := by
    ext q; simp [not_lt]
  have hsum : (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1} +
      (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} = 1 := by
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_fst measurable_snd)]
    ring
  have hlin : serviceMean μSR * (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} =
      (∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)) + serviceMean μOn := by
    have : 1 - (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1} =
        (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} := by linarith
    calc serviceMean μSR * (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2}
        = serviceMean μSR * (1 - (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1}) := by rw [this]
      _ = serviceMean μSR - (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1} * serviceMean μSR := by ring
      _ = (∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)) + serviceMean μOn := by linarith
  exact eq_div_of_mul_eq hprob.ne' hlin

/-- Second moment of service time under general resetting:
$\langle S_R^2 \rangle = \frac{\langle (\min(S, R) + S_{on})^2 \rangle}{\Pr(S < R)} +
\frac{2(\mathbb{E}[R \cdot \mathbf{1}_{R \le S}] + \Pr(R \le S)\langle S_{on} \rangle)
(\langle \min(S, R) \rangle + \langle S_{on} \rangle)}{\Pr(S < R)^2}$, where
$\mathbb{E}[R \cdot \mathbf{1}_{R \le S}] = \Pr(R \le S)\langle R_{\min} \rangle$. -/
theorem serviceSecondMoment_of_isResetServiceLaw {μS μR μOn μSR : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR]
    [IsProbabilityMeasure μOn] [IsProbabilityMeasure μSR]
    (hren : IsResetServiceLaw μS μR μOn μSR)
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR)
    (hOn2 : MemLp id 2 μOn) (hSR2 : MemLp id 2 μSR)
    (hprob : 0 < (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2}) :
    let pSucc := (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2}
    let pFail := (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1}
    let minMean := ∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)
    let rFailMean := ∫ q : ℝ × ℝ in {q | q.2 ≤ q.1}, q.2 ∂(μS.prod μR)
    serviceSecondMoment μSR =
      (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn)) / pSucc +
        2 * (rFailMean + pFail * serviceMean μOn) * (minMean + serviceMean μOn) / pSucc ^ 2 := by
  intro pSucc pFail minMean rFailMean
  have hmeas_le : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hR1 : Integrable id μR := memLp_one_iff_integrable.mp (hR2.mono_exponent one_le_two)
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  have hSR1 : Integrable id μSR := memLp_one_iff_integrable.mp (hSR2.mono_exponent one_le_two)
  have hSRsq : Integrable (fun x : ℝ ↦ x ^ 2) μSR :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hSR2
  have hmin2 : MemLp (fun q : ℝ × ℝ ↦ min q.1 q.2) 2 (μS.prod μR) := by
    refine MemLp.mono' ((hS2.comp_fst μR).norm.add (hR2.comp_snd μS).norm) (by fun_prop) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs]
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl
  have hA2 : MemLp (fun z : (ℝ × ℝ) × ℝ ↦ min z.1.1 z.1.2 + z.2) 2 ((μS.prod μR).prod μOn) :=
    (hmin2.comp_fst μOn).add (hOn2.comp_snd (μS.prod μR))
  have hAsq : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ (min z.1.1 z.1.2 + z.2) ^ 2)
      ((μS.prod μR).prod μOn) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp hA2
  let k1 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦ (min z.1.1 z.1.2 + z.2.1) ^ 2
  let k2 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦
    2 * ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ q.2) z.1 * z.2.2)
  let k3 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦
    2 * (({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) z.1) * (z.2.1 * z.2.2))
  let k4 : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun z ↦
    {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) z.1 * z.2.2 ^ 2
  have hmap_proj : ((μS.prod μR).prod (μOn.prod μSR)).map
      (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (z.1, z.2.1)) = (μS.prod μR).prod μOn := by
    have hid : (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (z.1, z.2.1)) =
        Prod.map (id : ℝ × ℝ → ℝ × ℝ) (Prod.fst : ℝ × ℝ → ℝ) := by
      ext ⟨x, y⟩ <;> rfl
    rw [hid, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hk1_int : Integrable k1 ((μS.prod μR).prod (μOn.prod μSR)) := by
    have hAsq' : Integrable (fun w : (ℝ × ℝ) × ℝ ↦ (min w.1.1 w.1.2 + w.2) ^ 2)
        (((μS.prod μR).prod (μOn.prod μSR)).map (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (z.1, z.2.1))) := by
      rwa [hmap_proj]
    exact (integrable_map_measure hAsq'.aestronglyMeasurable (by fun_prop)).mp hAsq'
  have hk2_int : Integrable k2 ((μS.prod μR).prod (μOn.prod μSR)) :=
    (((hR1.comp_snd μS).indicator hmeas_le).mul_prod (hSR1.comp_snd μOn)).const_mul 2
  have hk3_int : Integrable k3 ((μS.prod μR).prod (μOn.prod μSR)) :=
    (((integrable_const (1 : ℝ)).indicator hmeas_le).mul_prod (hOn1.mul_prod hSR1)).const_mul 2
  have hk4_int : Integrable k4 ((μS.prod μR).prod (μOn.prod μSR)) :=
    ((integrable_const (1 : ℝ)).indicator hmeas_le).mul_prod (hSRsq.comp_snd μOn)
  have hstep_sq : ∀ z : (ℝ × ℝ) × ℝ × ℝ,
      (resetRenewalStep (z.1.1, z.1.2, z.2.1, z.2.2)) ^ 2 =
      (k1 z + k2 z) + (k3 z + k4 z) := by
    rintro ⟨⟨s, r⟩, ⟨on, sr⟩⟩
    simp only [resetRenewalStep, k1, k2, k3, k4]
    by_cases hle : r ≤ s
    · rw [Set.indicator_of_mem hle, Set.indicator_of_mem hle,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)), min_eq_right hle]
      ring
    · rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem hle,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]
      ring
  have hsec_eq : serviceSecondMoment μSR =
      (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn)) +
        2 * (rFailMean + pFail * serviceMean μOn) * serviceMean μSR +
        pFail * serviceSecondMoment μSR := by
    calc serviceSecondMoment μSR
        = ∫ x, x ^ 2 ∂((μS.prod (μR.prod (μOn.prod μSR))).map resetRenewalStep) := by
            rw [serviceSecondMoment_def, ← (isResetServiceLaw_def _ _ _ _).mp hren]
      _ = ∫ w, (resetRenewalStep w) ^ 2 ∂(μS.prod (μR.prod (μOn.prod μSR))) :=
            integral_map measurable_resetRenewalStep.aemeasurable (by fun_prop)
      _ = ∫ z : (ℝ × ℝ) × ℝ × ℝ, (resetRenewalStep (z.1.1, z.1.2, z.2.1, z.2.2)) ^ 2
            ∂((μS.prod μR).prod (μOn.prod μSR)) := by
            rw [← prod_four_assoc_22 μS μR μOn μSR]
            exact integral_map (by fun_prop)
              (measurable_resetRenewalStep.pow_const 2).aestronglyMeasurable
      _ = ∫ z, ((k1 z + k2 z) + (k3 z + k4 z)) ∂((μS.prod μR).prod (μOn.prod μSR)) := by
            simp_rw [hstep_sq]
      _ = ((∫ z, k1 z ∂((μS.prod μR).prod (μOn.prod μSR))) +
            (∫ z, k2 z ∂((μS.prod μR).prod (μOn.prod μSR)))) +
          ((∫ z, k3 z ∂((μS.prod μR).prod (μOn.prod μSR))) +
            (∫ z, k4 z ∂((μS.prod μR).prod (μOn.prod μSR)))) := by
            have hk12_int : Integrable (fun z ↦ k1 z + k2 z)
                ((μS.prod μR).prod (μOn.prod μSR)) := hk1_int.add hk2_int
            have hk34_int : Integrable (fun z ↦ k3 z + k4 z)
                ((μS.prod μR).prod (μOn.prod μSR)) := hk3_int.add hk4_int
            rw [integral_add hk12_int hk34_int,
              integral_add hk1_int hk2_int, integral_add hk3_int hk4_int]
      _ = (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn)) +
            2 * (rFailMean + pFail * serviceMean μOn) * serviceMean μSR +
            pFail * serviceSecondMoment μSR := by
            have hk1_v : ∫ z, k1 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                ∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn) := by
              rw [← hmap_proj, integral_map (by fun_prop) (by fun_prop)]
            have hk2_v : ∫ z, k2 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                2 * rFailMean * serviceMean μSR := by
              rw [integral_const_mul,
                integral_prod_mul ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ q.2))
                  (fun y : ℝ × ℝ ↦ y.2),
                integral_indicator hmeas_le, integral_fun_snd (fun y : ℝ ↦ y)]
              simp [rFailMean, serviceMean_def, mul_assoc]
            have hk3_v : ∫ z, k3 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                2 * (pFail * serviceMean μOn) * serviceMean μSR := by
              rw [integral_const_mul,
                integral_prod_mul ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)))
                  (fun y : ℝ × ℝ ↦ y.1 * y.2),
                integral_indicator_const 1 hmeas_le,
                integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
              simp [pFail, serviceMean_def]
              ring
            have hk4_v : ∫ z, k4 z ∂((μS.prod μR).prod (μOn.prod μSR)) =
                pFail * serviceSecondMoment μSR := by
              rw [integral_prod_mul ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)))
                  (fun y : ℝ × ℝ ↦ y.2 ^ 2),
                integral_indicator_const 1 hmeas_le,
                integral_fun_snd (fun y : ℝ ↦ y ^ 2)]
              simp [pFail, serviceSecondMoment_def]
            rw [hk1_v, hk2_v, hk3_v, hk4_v]
            ring
  have hcompl : {q : ℝ × ℝ | q.2 ≤ q.1} = {q : ℝ × ℝ | q.1 < q.2}ᶜ := by
    ext q; simp [not_lt]
  have hsum : pFail + pSucc = 1 := by
    simp only [pFail, pSucc]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_fst measurable_snd)]
    ring
  have hmean := serviceMean_of_isResetServiceLaw hren hS1 hR1 hOn1 hSR1 hprob
  have h1m : 1 - pFail = pSucc := by linarith
  have hlin : serviceSecondMoment μSR * pSucc =
      (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn)) +
        2 * (rFailMean + pFail * serviceMean μOn) *
          ((minMean + serviceMean μOn) / pSucc) := by
    calc serviceSecondMoment μSR * pSucc
        = serviceSecondMoment μSR * (1 - pFail) := by rw [h1m]
      _ = serviceSecondMoment μSR - pFail * serviceSecondMoment μSR := by ring
      _ = (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn)) +
            2 * (rFailMean + pFail * serviceMean μOn) * serviceMean μSR := by linarith
      _ = (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn)) +
            2 * (rFailMean + pFail * serviceMean μOn) *
              ((minMean + serviceMean μOn) / pSucc) := by rw [hmean]
  have hp : pSucc ≠ 0 := hprob.ne'
  rw [eq_div_of_mul_eq hp hlin]
  dsimp only [pSucc]
  field_simp [hp]

/-! ### 5. Nonnegativity and $L^2$ Inhabitation of `resetServiceLaw` -/

private lemma prod_Iio_zero_eq_zero {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) (Iio 0) = 0 := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    rintro ⟨a, b⟩ hab
    simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at hab ⊢
    by_contra! h
    linarith
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, hμ, zero_mul]
  · rw [Measure.prod_prod, hν, mul_zero]

/-- If $S, R, S_{on}$ are nonnegative a.e. ($\mu((-\infty, 0)) = 0$), then the constructive
renewal service-time distribution `resetServiceLaw μS μR μOn` is supported on $[0, \infty)$. -/
theorem resetServiceLaw_Iio_zero {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hR0 : μR (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0) :
    resetServiceLaw μS μR μOn (Iio 0) = 0 := by
  have hsucc0 : resetSuccessMeasure μS μR μOn (Iio 0) = 0 := by
    unfold resetSuccessMeasure
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio,
      Measure.restrict_apply (measurableSet_Iio.preimage (by fun_prop))]
    refine measure_mono_null (inter_subset_left) ?_
    have hsub : (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.1) ⁻¹' Iio 0 ⊆
        (Iio 0 ×ˢ univ) ∪ (univ ×ˢ (univ ×ˢ Iio 0)) := by
      rintro ⟨s, r, on⟩ h
      simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at h ⊢
      by_contra! hnonneg
      linarith
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hS0, zero_mul]
    · rw [Measure.prod_prod, Measure.prod_prod, hOn0, mul_zero, mul_zero]
  have hfail0 : resetFailMeasure μS μR μOn (Iio 0) = 0 := by
    unfold resetFailMeasure
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio,
      Measure.restrict_apply (measurableSet_Iio.preimage (by fun_prop))]
    refine measure_mono_null inter_subset_left ?_
    have hsub : (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1) ⁻¹' Iio 0 ⊆
        (univ ×ˢ (Iio 0 ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ Iio 0)) := by
      rintro ⟨s, r, on⟩ h
      simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at h ⊢
      by_contra! hnonneg
      linarith
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, Measure.prod_prod, hR0, zero_mul, mul_zero]
    · rw [Measure.prod_prod, Measure.prod_prod, hOn0, mul_zero, mul_zero]
  have hfin_fail : IsFiniteMeasure (resetFailMeasure μS μR μOn) := by
    unfold resetFailMeasure; infer_instance
  have hiter0 : ∀ n : ℕ, failIterMeasure μS μR μOn n (Iio 0) = 0 := by
    intro n
    induction n with
    | zero => exact hsucc0
    | succ n ih =>
      have hfin_iter : IsFiniteMeasure (failIterMeasure μS μR μOn n) :=
        isFiniteMeasure_failIterMeasure n
      exact prod_Iio_zero_eq_zero hfail0 ih
  unfold resetServiceLaw
  rw [Measure.sum_apply _ measurableSet_Iio]
  simp [hiter0]

private lemma memLp_two_resetSuccessMeasure {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn) :
    MemLp id 2 (resetSuccessMeasure μS μR μOn) := by
  let P3 := μS.prod (μR.prod μOn)
  have hOn3 : MemLp (fun p : ℝ × ℝ × ℝ ↦ p.2.2) 2 P3 := (hOn2.comp_snd μR).comp_snd μS
  have hS3 : MemLp (fun p : ℝ × ℝ × ℝ ↦ p.1) 2 P3 := hS2.comp_fst (μR.prod μOn)
  have hsum : MemLp (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.1) 2
      (P3.restrict {p : ℝ × ℝ × ℝ | p.1 < p.2.1}) := (hOn3.add hS3).restrict _
  unfold resetSuccessMeasure
  have hm : AEMeasurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.1)
      (P3.restrict {p : ℝ × ℝ × ℝ | p.1 < p.2.1}) := (by fun_prop)
  exact (memLp_map_measure_iff measurable_id'.aestronglyMeasurable hm).mpr hsum

private lemma memLp_two_resetFailMeasure {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn) :
    MemLp id 2 (resetFailMeasure μS μR μOn) := by
  let P3 := μS.prod (μR.prod μOn)
  have hOn3 : MemLp (fun p : ℝ × ℝ × ℝ ↦ p.2.2) 2 P3 := (hOn2.comp_snd μR).comp_snd μS
  have hR3 : MemLp (fun p : ℝ × ℝ × ℝ ↦ p.2.1) 2 P3 := (hR2.comp_fst μOn).comp_snd μS
  have hsum : MemLp (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1) 2
      (P3.restrict {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1}) := (hOn3.add hR3).restrict _
  unfold resetFailMeasure
  have hm : AEMeasurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1)
      (P3.restrict {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1}) := (by fun_prop)
  exact (memLp_map_measure_iff measurable_id'.aestronglyMeasurable hm).mpr hsum

private lemma convMeasure_moments {β ν : Measure ℝ} [IsFiniteMeasure β] [IsFiniteMeasure ν]
    (hβ2 : MemLp id 2 β) (hν2 : MemLp id 2 ν) :
    MemLp id 2 (convMeasure β ν) ∧
      ∫ x, |x| ∂convMeasure β ν ≤
        (∫ x, |x| ∂β) * ν.real univ + β.real univ * ∫ y, |y| ∂ν ∧
      ∫ x, x ^ 2 ∂convMeasure β ν ≤
        (∫ x, x ^ 2 ∂β) * ν.real univ +
          2 * (∫ x, |x| ∂β) * (∫ y, |y| ∂ν) +
          β.real univ * ∫ y, y ^ 2 ∂ν := by
  have hm_conv : MemLp id 2 (convMeasure β ν) := by
    unfold convMeasure
    have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (β.prod ν) := (by fun_prop)
    exact (memLp_map_measure_iff measurable_id'.aestronglyMeasurable hm).mpr
      ((hβ2.comp_fst ν).add (hν2.comp_snd β))
  have _ : IsFiniteMeasure (convMeasure β ν) := by unfold convMeasure; infer_instance
  have hβ1 : Integrable (fun x : ℝ ↦ |x|) β :=
    (memLp_one_iff_integrable.mp (hβ2.mono_exponent one_le_two)).norm
  have hν1 : Integrable (fun y : ℝ ↦ |y|) ν :=
    (memLp_one_iff_integrable.mp (hν2.mono_exponent one_le_two)).norm
  have hβsq : Integrable (fun x : ℝ ↦ x ^ 2) β :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hβ2
  have hνsq : Integrable (fun y : ℝ ↦ y ^ 2) ν :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hν2
  have hconv_abs : Integrable (fun x : ℝ ↦ |x|) (convMeasure β ν) :=
    (memLp_one_iff_integrable.mp (hm_conv.mono_exponent one_le_two)).norm
  have hconv_sq : Integrable (fun x : ℝ ↦ x ^ 2) (convMeasure β ν) :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hm_conv
  have h1 : ∫ x, |x| ∂convMeasure β ν ≤
      (∫ x, |x| ∂β) * ν.real univ + β.real univ * ∫ y, |y| ∂ν := by
    have hmap := integral_map (μ := β.prod ν) (φ := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (f := fun z : ℝ ↦ |z|) (by fun_prop) (by fun_prop)
    have ha : Integrable (fun p : ℝ × ℝ ↦ |p.1|) (β.prod ν) := hβ1.comp_fst ν
    have hb : Integrable (fun p : ℝ × ℝ ↦ |p.2|) (β.prod ν) := hν1.comp_snd β
    have hle : ∫ p : ℝ × ℝ, |p.1 + p.2| ∂(β.prod ν) ≤
        ∫ p : ℝ × ℝ, (|p.1| + |p.2|) ∂(β.prod ν) := by
      refine integral_mono ?_ (ha.add hb) (fun p ↦ abs_add_le p.1 p.2)
      have hae : AEStronglyMeasurable (fun z : ℝ ↦ |z|) (convMeasure β ν) := by fun_prop
      have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (β.prod ν) := (by fun_prop)
      exact (integrable_map_measure hae hm).mp hconv_abs
    calc ∫ x, |x| ∂convMeasure β ν
        = ∫ p : ℝ × ℝ, |p.1 + p.2| ∂(β.prod ν) := hmap
      _ ≤ ∫ p : ℝ × ℝ, (|p.1| + |p.2|) ∂(β.prod ν) := hle
      _ = (∫ x, |x| ∂β) * ν.real univ + β.real univ * ∫ y, |y| ∂ν := by
          rw [integral_add ha hb, integral_fun_fst (fun x : ℝ ↦ |x|),
            integral_fun_snd (fun y : ℝ ↦ |y|)]
          simp [smul_eq_mul, mul_comm]
  have h2 : ∫ x, x ^ 2 ∂convMeasure β ν ≤
      (∫ x, x ^ 2 ∂β) * ν.real univ +
        2 * (∫ x, |x| ∂β) * (∫ y, |y| ∂ν) +
        β.real univ * ∫ y, y ^ 2 ∂ν := by
    have hmap := integral_map (μ := β.prod ν) (φ := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (f := fun z : ℝ ↦ z ^ 2) (by fun_prop) (by fun_prop)
    have ha : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (β.prod ν) := hβsq.comp_fst ν
    have hb : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (β.prod ν) := hνsq.comp_snd β
    have hab : Integrable (fun p : ℝ × ℝ ↦ 2 * (|p.1| * |p.2|)) (β.prod ν) :=
      (hβ1.mul_prod hν1).const_mul 2
    have hsum_int : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 2 * (|p.1| * |p.2|)) (β.prod ν) :=
      ha.add hab
    have hle : ∫ p : ℝ × ℝ, (p.1 + p.2) ^ 2 ∂(β.prod ν) ≤
        ∫ p : ℝ × ℝ, (p.1 ^ 2 + 2 * (|p.1| * |p.2|) + p.2 ^ 2) ∂(β.prod ν) := by
      refine integral_mono ?_ (hsum_int.add hb) fun p ↦ ?_
      · have hae : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) (convMeasure β ν) :=
          (measurable_id'.pow_const 2).aestronglyMeasurable
        have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (β.prod ν) := (by fun_prop)
        exact (integrable_map_measure hae hm).mp hconv_sq
      · have hmul : p.1 * p.2 ≤ |p.1| * |p.2| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith [show (p.1 + p.2) ^ 2 = p.1 ^ 2 + 2 * (p.1 * p.2) + p.2 ^ 2 by ring]
    calc ∫ x, x ^ 2 ∂convMeasure β ν
        = ∫ p : ℝ × ℝ, (p.1 + p.2) ^ 2 ∂(β.prod ν) := hmap
      _ ≤ ∫ p : ℝ × ℝ, (p.1 ^ 2 + 2 * (|p.1| * |p.2|) + p.2 ^ 2) ∂(β.prod ν) := hle
      _ = (∫ x, x ^ 2 ∂β) * ν.real univ +
            2 * (∫ x, |x| ∂β) * (∫ y, |y| ∂ν) +
            β.real univ * ∫ y, y ^ 2 ∂ν := by
          rw [integral_add hsum_int hb, integral_add ha hab,
            integral_fun_fst (fun x : ℝ ↦ x ^ 2), integral_fun_snd (fun y : ℝ ↦ y ^ 2),
            integral_const_mul, integral_prod_mul (fun x : ℝ ↦ |x|) (fun y : ℝ ↦ |y|)]
          simp only [smul_eq_mul]
          ring
  exact ⟨hm_conv, h1, h2⟩

/-- Under $\Pr(S < R) > 0$, if $S, R, S_{on} \in L^2$, then the constructive renewal service-time
law `resetServiceLaw μS μR μOn` lies in $L^2$. -/
theorem memLp_two_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn)
    (hpos : 0 < (μS.prod μR) {p : ℝ × ℝ | p.1 < p.2}) :
    MemLp id 2 (resetServiceLaw μS μR μOn) := by
  have _ : IsProbabilityMeasure (resetServiceLaw μS μR μOn) :=
    isProbabilityMeasure_resetServiceLaw hpos
  have hα2 : MemLp id 2 (resetSuccessMeasure μS μR μOn) := memLp_two_resetSuccessMeasure hS2 hOn2
  have hβ2 : MemLp id 2 (resetFailMeasure μS μR μOn) := memLp_two_resetFailMeasure hR2 hOn2
  have hfin_α : IsFiniteMeasure (resetSuccessMeasure μS μR μOn) := by
    unfold resetSuccessMeasure; infer_instance
  have hfin_β : IsFiniteMeasure (resetFailMeasure μS μR μOn) := by
    unfold resetFailMeasure; infer_instance
  let β := resetFailMeasure μS μR μOn
  let q : ℝ := β.real univ
  have hβ_univ : β univ = (μS.prod μR) {p : ℝ × ℝ | p.2 ≤ p.1} := by
    unfold β resetFailMeasure
    have hset : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} :=
      measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
    have hm_assoc : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) := by fun_prop
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ← prod_assoc_eq μS μR μOn, Measure.map_apply hm_assoc hset]
    have hpre : (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
        {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.1} = {p : ℝ × ℝ | p.2 ≤ p.1} ×ˢ univ := by
      ext ⟨⟨s, r⟩, on⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hcompl : {p : ℝ × ℝ | p.2 ≤ p.1} = {p : ℝ × ℝ | p.1 < p.2}ᶜ := by
    ext p; simp [not_lt]
  have hp_real : 0 < (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hq_nonneg : 0 ≤ q := measureReal_nonneg
  have hq_lt_one : q < 1 := by
    have hsum : q + (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2} = 1 := by
      simp only [q, Measure.real, hβ_univ, hcompl]
      rw [← measureReal_def, ← measureReal_def,
        probReal_compl_eq_one_sub (measurableSet_lt measurable_fst measurable_snd)]
      ring
    linarith
  have hw_le : ∀ n : ℕ, (failIterMeasure μS μR μOn n).real univ ≤ q ^ n := by
    intro n
    have hle1 : (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2} ≤ 1 :=
      (measureReal_mono (subset_univ {p : ℝ × ℝ | p.1 < p.2})).trans_eq probReal_univ
    have hpow : (failIterMeasure μS μR μOn n).real univ =
        q ^ n * (μS.prod μR).real {p : ℝ × ℝ | p.1 < p.2} := by
      simp only [Measure.real, failIterMeasure_univ, ENNReal.toReal_mul, ENNReal.toReal_pow, q,
        hβ_univ]
    rw [hpow]
    exact mul_le_of_le_one_right (pow_nonneg hq_nonneg n) hle1
  have hmem_iter : ∀ n : ℕ, MemLp id 2 (failIterMeasure μS μR μOn n) := by
    intro n
    induction n with
    | zero => exact hα2
    | succ n ih =>
      have _ : IsFiniteMeasure (failIterMeasure μS μR μOn n) := isFiniteMeasure_failIterMeasure n
      exact (convMeasure_moments hβ2 ih).1
  have hint_sq : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ 2) (failIterMeasure μS μR μOn n) := fun n ↦
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp (hmem_iter n)
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ x : ℝ, ‖x ^ 2‖ ∂failIterMeasure μS μR μOn n) := by
    have hnorm_eq : ∀ n : ℕ,
        ∫ x : ℝ, ‖x ^ 2‖ ∂failIterMeasure μS μR μOn n =
          ∫ x : ℝ, x ^ 2 ∂failIterMeasure μS μR μOn n := by
      intro n
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_sq]
    simp_rw [hnorm_eq]
    by_cases hq0 : q = 0
    · have hβ_zero : β = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        have hq' : (β univ).toReal = 0 := hq0
        rwa [ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top β univ)] at hq'
      have hrf : resetFailMeasure μS μR μOn = 0 := hβ_zero
      have hsucc_zero : ∀ n : ℕ, failIterMeasure μS μR μOn (n + 1) = 0 := by
        intro n
        rw [failIterMeasure, convMeasure, hrf, Measure.zero_prod, Measure.map_zero]
      rw [← summable_nat_add_iff 1]
      simp [hsucc_zero]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
      let mα := ∫ x, |x| ∂resetSuccessMeasure μS μR μOn
      let sα := ∫ x, x ^ 2 ∂resetSuccessMeasure μS μR μOn
      let mβ := ∫ x, |x| ∂β
      let sβ := ∫ x, x ^ 2 ∂β
      let C1 := max mα (mβ / q)
      let C2 := max sα ((sβ + 2 * mβ * C1) / q)
      have hC1_α : mα ≤ C1 := le_max_left _ _
      have hC1_β : mβ ≤ C1 * q := (div_le_iff₀ hq_pos).mp (le_max_right _ _)
      have hC1_nn : 0 ≤ C1 := le_trans (integral_nonneg fun _ ↦ abs_nonneg _) hC1_α
      have hC2_α : sα ≤ C2 := le_max_left _ _
      have hC2_β : sβ + 2 * mβ * C1 ≤ C2 * q := (div_le_iff₀ hq_pos).mp (le_max_right _ _)
      have hmβ_nn : 0 ≤ mβ := integral_nonneg fun _ ↦ abs_nonneg _
      have hsβ_nn : 0 ≤ sβ := integral_nonneg fun x ↦ sq_nonneg x
      have hC2_nn : 0 ≤ C2 := le_trans (integral_nonneg fun x ↦ sq_nonneg x) hC2_α
      have hbd : ∀ n : ℕ,
          ∫ x, |x| ∂failIterMeasure μS μR μOn n ≤ C1 * ((n : ℝ) + 1) * q ^ n ∧
          ∫ x, x ^ 2 ∂failIterMeasure μS μR μOn n ≤ C2 * ((n : ℝ) + 1) ^ 2 * q ^ n := by
        intro n
        induction n with
        | zero =>
          simp only [failIterMeasure, Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
          exact ⟨hC1_α, hC2_α⟩
        | succ n ih =>
          rcases ih with ⟨ih1, ih2⟩
          have _ : IsFiniteMeasure (failIterMeasure μS μR μOn n) :=
            isFiniteMeasure_failIterMeasure n
          have hcm := convMeasure_moments hβ2 (hmem_iter n)
          have hwn := hw_le n
          have h1 : ∫ x, |x| ∂failIterMeasure μS μR μOn (n + 1) ≤
              C1 * ((n : ℝ) + 1 + 1) * q ^ (n + 1) := by
            calc ∫ x, |x| ∂failIterMeasure μS μR μOn (n + 1)
                ≤ mβ * (failIterMeasure μS μR μOn n).real univ +
                    q * ∫ y, |y| ∂failIterMeasure μS μR μOn n := hcm.2.1
              _ ≤ mβ * q ^ n + q * (C1 * ((n : ℝ) + 1) * q ^ n) := by
                  gcongr
              _ ≤ (C1 * q) * q ^ n + q * (C1 * ((n : ℝ) + 1) * q ^ n) := by
                  gcongr
              _ = C1 * ((n : ℝ) + 1 + 1) * q ^ (n + 1) := by
                  rw [pow_succ]; ring
          have h2 : ∫ x, x ^ 2 ∂failIterMeasure μS μR μOn (n + 1) ≤
              C2 * ((n : ℝ) + 1 + 1) ^ 2 * q ^ (n + 1) := by
            have hm_term : 2 * mβ * ∫ y, |y| ∂failIterMeasure μS μR μOn n ≤
                (2 * mβ * C1) * ((n : ℝ) + 1) * q ^ n := by
              calc 2 * mβ * ∫ y, |y| ∂failIterMeasure μS μR μOn n
                  ≤ 2 * mβ * (C1 * ((n : ℝ) + 1) * q ^ n) := by gcongr
                _ = (2 * mβ * C1) * ((n : ℝ) + 1) * q ^ n := by ring
            have hpoly : C2 * (1 + ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2) * q ^ (n + 1) ≤
                C2 * ((n : ℝ) + 1 + 1) ^ 2 * q ^ (n + 1) := by
              have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              have hle_p : 1 + ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1 + 1) ^ 2 := by
                nlinarith
              gcongr
            calc ∫ x, x ^ 2 ∂failIterMeasure μS μR μOn (n + 1)
                ≤ sβ * (failIterMeasure μS μR μOn n).real univ +
                    2 * mβ * ∫ y, |y| ∂failIterMeasure μS μR μOn n +
                    q * ∫ y, y ^ 2 ∂failIterMeasure μS μR μOn n := hcm.2.2
              _ ≤ sβ * q ^ n + (2 * mβ * C1) * ((n : ℝ) + 1) * q ^ n +
                    q * (C2 * ((n : ℝ) + 1) ^ 2 * q ^ n) := by
                  gcongr
              _ ≤ sβ * (((n : ℝ) + 1) * q ^ n) + (2 * mβ * C1) * ((n : ℝ) + 1) * q ^ n +
                    q * (C2 * ((n : ℝ) + 1) ^ 2 * q ^ n) := by
                  have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
                  have hle_s : sβ * q ^ n ≤ sβ * (((n : ℝ) + 1) * q ^ n) := by
                    calc sβ * q ^ n = sβ * (1 * q ^ n) := by ring
                      _ ≤ sβ * (((n : ℝ) + 1) * q ^ n) := by gcongr
                  linarith
              _ = (sβ + 2 * mβ * C1) * ((n : ℝ) + 1) * q ^ n +
                    C2 * ((n : ℝ) + 1) ^ 2 * q ^ (n + 1) := by
                  rw [pow_succ]; ring
              _ ≤ (C2 * q) * ((n : ℝ) + 1) * q ^ n + C2 * ((n : ℝ) + 1) ^ 2 * q ^ (n + 1) := by
                  gcongr
              _ = C2 * (0 + ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2) * q ^ (n + 1) := by
                  rw [pow_succ]; ring
              _ ≤ C2 * (1 + ((n : ℝ) + 1) + ((n : ℝ) + 1) ^ 2) * q ^ (n + 1) := by
                  gcongr; norm_num
              _ ≤ C2 * ((n : ℝ) + 1 + 1) ^ 2 * q ^ (n + 1) := hpoly
          exact ⟨by simpa [Nat.cast_add, Nat.cast_one] using h1,
            by simpa [Nat.cast_add, Nat.cast_one] using h2⟩
      have hnorm_q : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq_nonneg]
      have hs0 : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq_nonneg hq_lt_one
      have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
      have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * q ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one 2 hnorm_q
      have hmaj : Summable (fun n : ℕ ↦ C2 * ((n : ℝ) + 1) ^ 2 * q ^ n) := by
        have heq : (fun n : ℕ ↦ C2 * ((n : ℝ) + 1) ^ 2 * q ^ n) =
            fun n : ℕ ↦ C2 * ((n : ℝ) ^ 2 * q ^ n) + 2 * C2 * ((n : ℝ) * q ^ n) +
              C2 * (q ^ n) := by
          ext n; ring
        rw [heq]
        exact ((hs2.mul_left C2).add (hs1.mul_left (2 * C2))).add (hs0.mul_left C2)
      refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun x ↦ sq_nonneg x)
        (fun n ↦ (hbd n).2) hmaj
  have hsq_sum : Integrable (fun x : ℝ ↦ x ^ 2) (resetServiceLaw μS μR μOn) := by
    unfold resetServiceLaw
    exact MeasureTheory.integrable_sum_measure hint_sq hnorm_sum
  exact (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr hsq_sum

/-- Under $\Pr(S < R) > 0$, if $S, R, S_{on} \in L^2$, then the constructive renewal service-time
law `resetServiceLaw μS μR μOn` is integrable. -/
theorem integrable_id_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn)
    (hpos : 0 < (μS.prod μR) {p : ℝ × ℝ | p.1 < p.2}) :
    Integrable id (resetServiceLaw μS μR μOn) := by
  have _ : IsProbabilityMeasure (resetServiceLaw μS μR μOn) :=
    isProbabilityMeasure_resetServiceLaw hpos
  exact memLp_one_iff_integrable.mp ((memLp_two_resetServiceLaw hS2 hR2 hOn2 hpos).mono_exponent
    one_le_two)

end Papers.arxiv_2404_08961

end
