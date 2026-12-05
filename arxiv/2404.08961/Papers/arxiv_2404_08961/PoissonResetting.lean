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
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# M/G/1 Queues with Poissonian Service Resetting

This module formalizes Section 4 and Appendix B of Roy, Biswas, and Pal (`arXiv:2404.08961v1`),
specializing the general renewal service-time theory of `Papers.arxiv_2404_08961.Basic` and
`Papers.arxiv_2404_08961.RenewalProperties` to exponential resetting times
$R \sim \mathrm{Exp}(r)$ with resetting rate $r > 0$.

## Main declarations

* `Papers.arxiv_2404_08961.poissonResetServiceLaw`,
  `Papers.arxiv_2404_08961.poissonMeanService`,
  `Papers.arxiv_2404_08961.poissonSecondMomentService`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength`:
  renewal service-time law $S_r$, closed-form mean $\langle S_r \rangle$, closed-form second
  moment $\langle S_r^2 \rangle$, and mean queue length $\langle N_r \rangle$ under Poisson
  resetting at rate $r$.
* `Papers.arxiv_2404_08961.probReal_lt_expMeasure`,
  `Papers.arxiv_2404_08961.probReal_min_le_expMeasure`,
  `Papers.arxiv_2404_08961.minExpMeasure_eq_withDensity`:
  completion probability $\Pr(S < R) = \widetilde{S}(r)$, cumulative distribution function
  $\Pr(\min(S, R) \le t) = 1 - \Pr(S > t) e^{-rt}$, and probability density function of
  $\min(S, R)$.
* `Papers.arxiv_2404_08961.integral_min_expMeasure`,
  `Papers.arxiv_2404_08961.integral_min_sq_expMeasure`,
  `Papers.arxiv_2404_08961.setIntegral_snd_le_expMeasure`,
  `Papers.arxiv_2404_08961.condMean_snd_le_expMeasure`:
  first and second moments of $\min(S, R)$ and conditional mean restart time $\langle R_{\min}
  \rangle$ prior to service completion.
* `Papers.arxiv_2404_08961.serviceLaplace_poissonResetServiceLaw`,
  `Papers.arxiv_2404_08961.serviceMean_poissonResetServiceLaw`,
  `Papers.arxiv_2404_08961.serviceSecondMoment_poissonResetServiceLaw`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_eq_pk`:
  Laplace transform, first two moments, and Pollaczek–Khinchin mean queue length and waiting-time
  formulas under Poissonian resetting.

## Source correspondence

Corresponds to Section `\label{poisson resetting sec}` and Appendix `\label{appb}` in
`queue_main.tex` (`arXiv:2404.08961v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_08961

/-! ### 1. Definitions for Poissonian Service Resetting -/

/-- Compound service-time distribution $S_r$ under Poissonian service resetting at rate $r$,
obtained by specializing `resetServiceLaw` to `expMeasure r`. -/
def poissonResetServiceLaw (μS μOn : Measure ℝ) (r : ℝ) : Measure ℝ :=
  resetServiceLaw μS (expMeasure r) μOn

/-- Definitional unfolding of `poissonResetServiceLaw`. -/
lemma poissonResetServiceLaw_def (μS μOn : Measure ℝ) (r : ℝ) :
    poissonResetServiceLaw μS μOn r = resetServiceLaw μS (expMeasure r) μOn := by rfl

/-- Closed-form mean service time under Poissonian resetting at rate $r > 0$:
$\langle S_r \rangle = \frac{1 - \widetilde{S}(r) + r \langle S_{on} \rangle}{r \widetilde{S}(r)}$.
-/
def poissonMeanService (μS μOn : Measure ℝ) (r : ℝ) : ℝ :=
  (1 - serviceLaplace μS r + r * serviceMean μOn) / (r * serviceLaplace μS r)

/-- Definitional unfolding of `poissonMeanService`. -/
lemma poissonMeanService_def (μS μOn : Measure ℝ) (r : ℝ) :
    poissonMeanService μS μOn r =
      (1 - serviceLaplace μS r + r * serviceMean μOn) / (r * serviceLaplace μS r) := by rfl

/-- Closed-form second moment of the service time under Poissonian resetting at rate $r > 0$:
$\langle S_r^2 \rangle = \frac{2 r \frac{d\widetilde{S}(r)}{dr}(1 + r\langle S_{on}\rangle) +
2(1 - \widetilde{S}(r))(1 + r\langle S_{on}\rangle)^2 + r^2 \widetilde{S}(r)\langle S_{on}^2\rangle}
{r^2 \widetilde{S}(r)^2}$. -/
def poissonSecondMomentService (μS μOn : Measure ℝ) (r : ℝ) : ℝ :=
  (2 * r * deriv (serviceLaplace μS) r * (1 + r * serviceMean μOn) +
    2 * (1 - serviceLaplace μS r) * (1 + r * serviceMean μOn) ^ 2 +
    r ^ 2 * serviceLaplace μS r * serviceSecondMoment μOn) /
    (r ^ 2 * (serviceLaplace μS r) ^ 2)

/-- Definitional unfolding of `poissonSecondMomentService`. -/
lemma poissonSecondMomentService_def (μS μOn : Measure ℝ) (r : ℝ) :
    poissonSecondMomentService μS μOn r =
      (2 * r * deriv (serviceLaplace μS) r * (1 + r * serviceMean μOn) +
        2 * (1 - serviceLaplace μS r) * (1 + r * serviceMean μOn) ^ 2 +
        r ^ 2 * serviceLaplace μS r * serviceSecondMoment μOn) /
        (r ^ 2 * (serviceLaplace μS r) ^ 2) := by rfl

/-- Mean queue length $\langle N_r \rangle = \lambda \langle T_r \rangle$ of an $M/G/1$ queue with
arrival rate $\lambda$ under Poissonian service resetting at rate $r$. -/
def poissonMeanQueueLength (lam : ℝ) (μS μOn : Measure ℝ) (r : ℝ) : ℝ :=
  mg1MeanQueueLength lam (poissonResetServiceLaw μS μOn r)

/-- Definitional unfolding of `poissonMeanQueueLength`. -/
lemma poissonMeanQueueLength_def (lam : ℝ) (μS μOn : Measure ℝ) (r : ℝ) :
    poissonMeanQueueLength lam μS μOn r =
      mg1MeanQueueLength lam (poissonResetServiceLaw μS μOn r) := by rfl

/-! ### 2. Completion Probability, CDF, and Density of $\min(S, R)$ -/

private lemma ae_nonneg_of_Iio_zero' {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ not_le.mp hx) hμ

/-- Under Poissonian resetting at rate $r > 0$, the probability that service completes before a
reset occurs equals the Laplace transform $\Pr(S < R) = \widetilde{S}(r)$. -/
theorem probReal_lt_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2} = serviceLaplace μS r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hint_ind : Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator (1 : ℝ × ℝ → ℝ))
      (μS.prod (expMeasure r)) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  calc (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2}
      = ∫ q : ℝ × ℝ, {q : ℝ × ℝ | q.1 < q.2}.indicator (1 : ℝ × ℝ → ℝ) q
          ∂(μS.prod (expMeasure r)) := (integral_indicator_one hmeas).symm
    _ = ∫ s : ℝ, ∫ x : ℝ, {q : ℝ × ℝ | q.1 < q.2}.indicator (1 : ℝ × ℝ → ℝ) (s, x)
          ∂(expMeasure r) ∂μS := integral_prod _ hint_ind
    _ = ∫ s : ℝ, (expMeasure r).real (Ioi s) ∂μS := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          have hslice : (fun x : ℝ ↦ {q : ℝ × ℝ | q.1 < q.2}.indicator (1 : ℝ × ℝ → ℝ) (s, x)) =
              (Ioi s).indicator (1 : ℝ → ℝ) := by
            ext x; simp [Set.indicator]
          simp only [hslice, integral_indicator_one measurableSet_Ioi]
    _ = ∫ s : ℝ, Real.exp (-(r * s)) ∂μS := by
          refine integral_congr_ae ?_
          filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
          rw [measureReal_Ioi_expMeasure hr s, ite_eq_left hs]
    _ = serviceLaplace μS r := (serviceLaplace_apply μS r).symm

/-- Strict positivity $\Pr(S < R) > 0$ under Poissonian resetting at rate $r > 0$ for any
nonnegative service-time distribution. -/
theorem pos_lt_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    0 < (μS.prod (expMeasure r)) {q : ℝ × ℝ | q.1 < q.2} := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hreal_pos : 0 < (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2} := by
    rw [probReal_lt_expMeasure hS0 hr]
    exact (serviceLaplace_pos_of_Iio_zero hS0 hr.le).1
  exact (ENNReal.toReal_pos_iff.mp hreal_pos).1

/-- Probability that resetting occurs before service completes:
$\Pr(R \le S) = 1 - \widetilde{S}(r)$. -/
theorem probReal_le_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.2 ≤ q.1} = 1 - serviceLaplace μS r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcompl : {q : ℝ × ℝ | q.2 ≤ q.1} = {q : ℝ × ℝ | q.1 < q.2}ᶜ := by
    ext q; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_fst measurable_snd),
    probReal_lt_expMeasure hS0 hr]

/-- Survival probability of $\min(S, R)$ under Poissonian resetting at rate $r > 0$:
$\Pr(\min(S, R) > t) = \Pr(S > t) e^{-rt}$ for $t \ge 0$. -/
theorem probReal_Ioi_min_expMeasure (μS : Measure ℝ)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (μS.prod (expMeasure r)).real {q : ℝ × ℝ | t < min q.1 q.2} =
      μS.real (Ioi t) * Real.exp (-(r * t)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hset : {q : ℝ × ℝ | t < min q.1 q.2} = Ioi t ×ˢ Ioi t := by
    ext q; simp [lt_min_iff]
  rw [hset, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, measureReal_Ioi_expMeasure hr t, ite_eq_left ht]

/-- Cumulative distribution function of $\min(S, R)$ under Poissonian resetting at rate $r > 0$:
$\Pr(\min(S, R) \le t) = 1 - \Pr(S > t) e^{-rt}$ for $t \ge 0$. -/
theorem probReal_min_le_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (μS.prod (expMeasure r)).real {q : ℝ × ℝ | min q.1 q.2 ≤ t} =
      1 - μS.real (Ioi t) * Real.exp (-(r * t)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcompl : {q : ℝ × ℝ | min q.1 q.2 ≤ t} = {q : ℝ × ℝ | t < min q.1 q.2}ᶜ := by
    ext q; exact (not_lt (a := t) (b := min q.1 q.2)).symm
  rw [hcompl,
    probReal_compl_eq_one_sub
      (measurableSet_lt measurable_const (measurable_fst.min measurable_snd)),
    probReal_Ioi_min_expMeasure μS hr ht]

private lemma integral_Ioc_exp_rate {r a s : ℝ} (_hr : 0 < r) (has : a ≤ s) :
    ∫ t in Ioc a s, r * Real.exp (-(r * t)) = Real.exp (-(r * a)) - Real.exp (-(r * s)) := by
  rw [← intervalIntegral.integral_of_le has]
  have hderiv : ∀ x ∈ uIcc a s,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-(r * t))) (r * Real.exp (-(r * x))) x := by
    intro x _
    have hd := ((hasDerivAt_id x).const_mul r).neg.exp.neg
    refine hd.congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a s)]
  ring

/-- Probability density function of $\min(S, R)$ when $S$ has density $f_S$ on $[0, \infty)$ and
$R \sim \mathrm{Exp}(r)$:
$f_{\min(S, R)}(t) = e^{-rt} f_S(t) + r e^{-rt} \Pr(S > t)$ for $t \ge 0$. -/
theorem minExpMeasure_eq_withDensity {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {fS : ℝ → ℝ} (hfS_meas : Measurable fS) (hfS_nn : ∀ t, 0 ≤ fS t)
    (hμS : μS = volume.withDensity (fun t ↦ ENNReal.ofReal (fS t)))
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ((μS.prod (expMeasure r)).map (fun q : ℝ × ℝ ↦ min q.1 q.2)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        (if 0 ≤ t then
          Real.exp (-(r * t)) * fS t + r * Real.exp (-(r * t)) * μS.real (Ioi t)
        else 0)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let g : ℝ → ℝ := fun t ↦
    if 0 ≤ t then Real.exp (-(r * t)) * fS t + r * Real.exp (-(r * t)) * μS.real (Ioi t) else 0
  have hg_nn : ∀ t, 0 ≤ g t := by
    intro t
    dsimp only [g]
    split_ifs
    · exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hfS_nn t))
        (mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) measureReal_nonneg)
    · exact le_rfl
  have hsurv_meas : Measurable (fun t : ℝ ↦ μS.real (Ioi t)) :=
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (measurableSet_lt measurable_fst measurable_snd))
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ici
      (((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(r * t))).mul hfS_meas).add
        (((by fun_prop : Measurable fun t : ℝ ↦ r * Real.exp (-(r * t))).mul hsurv_meas)))
      measurable_const
  let ν1 : Measure ℝ := (μS.prod (expMeasure r)).map (fun q : ℝ × ℝ ↦ min q.1 q.2)
  let ν2 : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (g t))
  have hν1_prob : IsProbabilityMeasure ν1 :=
    ⟨by dsimp only [ν1]
        rw [Measure.map_apply (measurable_fst.min measurable_snd) MeasurableSet.univ,
          preimage_univ, measure_univ]⟩
  have hfS_int : Integrable fS volume := by
    have hfin : ∫⁻ t : ℝ, ENNReal.ofReal (fS t) ≠ ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμS]
      exact measure_ne_top μS univ
    refine ⟨hfS_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hfS_nn)]
    exact hfin.lt_top
  have hIoi_nonneg : ∀ a : ℝ, 0 ≤ a →
      IntegrableOn g (Ioi a) ∧ ∫ t in Ioi a, g t = μS.real (Ioi a) * Real.exp (-(r * a)) := by
    intro a ha
    have hcongr_fn : EqOn g (fun t : ℝ ↦
        Real.exp (-(r * t)) * fS t + r * Real.exp (-(r * t)) * μS.real (Ioi t)) (Ioi a) := by
      intro t ht
      have ht0 : 0 ≤ t := ha.trans (le_of_lt ht)
      simp [g, ht0]
    have hterm1_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * fS t) (Ioi a) := by
      refine hfS_int.integrableOn.bdd_mul (c := 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(r * t))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := ha.trans (le_of_lt ht)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le ht0))
    have hterm2_int :
        IntegrableOn (fun t : ℝ ↦ r * Real.exp (-(r * t)) * μS.real (Ioi t)) (Ioi a) := by
      have hexp_int : IntegrableOn (fun t : ℝ ↦ r * Real.exp (-(r * t))) (Ioi a) := by
        have h1 : IntegrableOn (fun t : ℝ ↦ r * Real.exp (-(r * t))) (Ioi 0) := by
          simpa using (integrable_expMeasure_iff_integrableOn_Ioi hr (fun _ ↦ (1 : ℝ))).mp
            (integrable_const (1 : ℝ))
        exact h1.mono_set (Ioi_subset_Ioi ha)
      have hmul :
          IntegrableOn (fun t : ℝ ↦ μS.real (Ioi t) * (r * Real.exp (-(r * t)))) (Ioi a) := by
        refine hexp_int.bdd_mul (c := 1) hsurv_meas.aestronglyMeasurable ?_
        filter_upwards with t
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      exact hmul.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
    have hsurv_eq : ∀ t : ℝ, μS.real (Ioi t) = ∫ s in Ioi t, fS s := by
      intro t
      rw [hμS, measureReal_def, withDensity_apply _ measurableSet_Ioi,
        ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfS_nn)
          hfS_meas.aestronglyMeasurable]
    let Φ : ℝ × ℝ → ℝ := fun p ↦
      {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ r * Real.exp (-(r * p.1)) * fS p.2) p
    have hΦ_meas : Measurable Φ :=
      (((by fun_prop : Measurable fun p : ℝ × ℝ ↦ r * Real.exp (-(r * p.1))).mul
        (hfS_meas.comp measurable_snd))).indicator (measurableSet_lt measurable_fst measurable_snd)
    have hΦ_int : Integrable Φ ((volume.restrict (Ioi a)).prod (volume.restrict (Ioi a))) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (r * Real.exp (-(r * p.1))) * fS p.2)
          ((volume.restrict (Ioi a)).prod (volume.restrict (Ioi a))) := by
        have h1 : Integrable (fun t : ℝ ↦ r * Real.exp (-(r * t))) (volume.restrict (Ioi a)) := by
          have h0 : IntegrableOn (fun t : ℝ ↦ r * Real.exp (-(r * t))) (Ioi 0) := by
            simpa using (integrable_expMeasure_iff_integrableOn_Ioi hr (fun _ ↦ (1 : ℝ))).mp
              (integrable_const (1 : ℝ))
          exact h0.mono_set (Ioi_subset_Ioi ha)
        exact h1.mul_prod hfS_int.integrableOn
      refine hdom.mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      dsimp only [Φ]
      by_cases hlt : p.1 < p.2
      · rw [Set.indicator_of_mem hlt, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) (hfS_nn p.2))]
      · rw [Set.indicator_of_notMem hlt, norm_zero]
        exact mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) (hfS_nn p.2)
    have hfub : ∫ t in Ioi a, r * Real.exp (-(r * t)) * μS.real (Ioi t) =
        ∫ s in Ioi a, (Real.exp (-(r * a)) - Real.exp (-(r * s))) * fS s := by
      have hL : ∫ t in Ioi a, r * Real.exp (-(r * t)) * μS.real (Ioi t) =
          ∫ t in Ioi a, ∫ s in Ioi a, Φ (t, s) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [hsurv_eq t, ← integral_const_mul, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioi]
        congr 1; ext s
        dsimp only [Φ]
        by_cases hts : t < s
        · have hs_mem : s ∈ Ioi a := lt_trans (Set.mem_Ioi.mp ht) hts
          simp [hts, hs_mem, mul_assoc]
        · have hnot : (t, s) ∉ {p : ℝ × ℝ | p.1 < p.2} := hts
          rw [Set.indicator_of_notMem (show s ∉ Ioi t from hts)]
          symm
          rw [Set.indicator_apply_eq_zero]
          intro _
          exact Set.indicator_of_notMem hnot _
      have hR : ∫ s in Ioi a, ∫ t in Ioi a, Φ (t, s) =
          ∫ s in Ioi a, (Real.exp (-(r * a)) - Real.exp (-(r * s))) * fS s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have has : a ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
        have hslice : ∫ t in Ioi a, Φ (t, s) =
            (∫ t in Ioo a s, r * Real.exp (-(r * t))) * fS s := by
          rw [← integral_mul_const, ← integral_indicator measurableSet_Ioo,
            ← integral_indicator measurableSet_Ioi]
          congr 1; ext t
          dsimp only [Φ]
          by_cases hta : a < t
          · by_cases hts : t < s
            · have hmem : t ∈ Ioo a s := ⟨hta, hts⟩
              simp [hta, hts, hmem]
            · have hnot : t ∉ Ioo a s := fun h ↦ hts h.2
              simp [hta, hts, hnot]
          · simp [hta]
        rw [hslice, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_Ioc_exp_rate hr has]
      rw [hL, integral_integral_swap hΦ_int, hR]
    have hsub_int : IntegrableOn (fun s : ℝ ↦
        (Real.exp (-(r * a)) - Real.exp (-(r * s))) * fS s) (Ioi a) := by
      refine hfS_int.integrableOn.bdd_mul (c := 2)
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp (-(r * a)) - Real.exp (-(r * s))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := ha.trans (le_of_lt hs)
      have h1 : Real.exp (-(r * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hs0))
      have h2 : Real.exp (-(r * a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le ha))
      calc ‖Real.exp (-(r * a)) - Real.exp (-(r * s))‖
          ≤ ‖Real.exp (-(r * a))‖ + ‖Real.exp (-(r * s))‖ := norm_sub_le _ _
        _ = Real.exp (-(r * a)) + Real.exp (-(r * s)) := by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ 2 := by linarith
    refine ⟨(hterm1_int.add hterm2_int).congr_fun hcongr_fn.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
      integral_add hterm1_int hterm2_int, hfub, ← integral_add hterm1_int hsub_int]
    have hsum_fn : ∫ s in Ioi a, (Real.exp (-(r * s)) * fS s +
        (Real.exp (-(r * a)) - Real.exp (-(r * s))) * fS s) =
        ∫ s in Ioi a, Real.exp (-(r * a)) * fS s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      ring
    rw [hsum_fn, integral_const_mul, ← hsurv_eq a, mul_comm]
  have hIoi_all : ∀ a : ℝ, ν1 (Ioi a) = ν2 (Ioi a) := by
    intro a
    have hν1_val : ν1 (Ioi a) =
        ENNReal.ofReal (μS.real (Ioi a) * (if 0 ≤ a then Real.exp (-(r * a)) else 1)) := by
      dsimp only [ν1]
      rw [Measure.map_apply (measurable_fst.min measurable_snd) measurableSet_Ioi]
      have hpre : (fun q : ℝ × ℝ ↦ min q.1 q.2) ⁻¹' Ioi a = Ioi a ×ˢ Ioi a := by
        ext q; simp [lt_min_iff]
      rw [hpre, Measure.prod_prod, measure_Ioi_expMeasure hr a,
        ← ENNReal.ofReal_toReal (measure_ne_top μS (Ioi a)), ← measureReal_def,
        ← ENNReal.ofReal_mul measureReal_nonneg]
    by_cases ha : 0 ≤ a
    · rw [hν1_val, ite_eq_left ha]
      dsimp only [ν2]
      obtain ⟨hg_int_a, hg_eq_a⟩ := hIoi_nonneg a ha
      rw [withDensity_apply _ measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal hg_int_a
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hg_nn t),
        hg_eq_a]
    · push Not at ha
      have hμS_a : μS (Ioi a) = 1 := by
        have hsub : Ioi a ∪ Iio 0 = univ := by
          ext x
          simp only [mem_union, mem_Ioi, mem_Iio, mem_univ, iff_true]
          rcases lt_or_ge x 0 with hx | hx
          · exact Or.inr hx
          · exact Or.inl (lt_of_lt_of_le ha hx)
        have h1 : μS univ ≤ μS (Ioi a) + μS (Iio 0) := by
          rw [← hsub]; exact measure_union_le _ _
        rw [measure_univ, hS0, add_zero] at h1
        exact le_antisymm prob_le_one h1
      have hμS_real_a : μS.real (Ioi a) = 1 := by simp [Measure.real, hμS_a]
      rw [hν1_val, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr ha h)),
        hμS_real_a, mul_one, ENNReal.ofReal_one]
      dsimp only [ν2]
      obtain ⟨hg_int_0, hg_eq_0⟩ := hIoi_nonneg 0 le_rfl
      have hsplit_set : Ioi a = Ioc a 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi ha.le).symm
      have hdisj : Disjoint (Ioc a 0) (Ioi 0) := Ioc_disjoint_Ioi_same
      have hg_int_a0 : IntegrableOn g (Ioc a 0) := by
        have hzero : EqOn g 0 (Ioo a 0) := fun t ht ↦ by simp [g, not_le.mpr ht.2]
        have hcongr : IntegrableOn g (Ioo a 0) :=
          integrableOn_zero.congr_fun hzero.symm measurableSet_Ioo
        rw [← Ioo_union_right ha, integrableOn_union]
        exact ⟨hcongr, integrableOn_singleton (hx := by simp)⟩
      have hg_int_a : IntegrableOn g (Ioi a) := by
        rw [hsplit_set]
        exact hg_int_a0.union hg_int_0
      have hint_a0 : ∫ t in Ioc a 0, g t = 0 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        simp [g, not_le.mpr ht.2]
      have hμS_0 : μS.real (Ioi 0) = 1 := by
        have hnull0 : μS {0} = 0 := by
          rw [hμS, withDensity_apply _ (MeasurableSet.singleton 0)]
          simp
        have hsub0 : Ioi (0 : ℝ) ∪ ({0} ∪ Iio 0) = univ := by
          ext x
          simp only [mem_union, mem_Ioi, mem_singleton_iff, mem_Iio, mem_univ, iff_true]
          rcases lt_trichotomy x 0 with hx | rfl | hx
          · exact Or.inr (Or.inr hx)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hx
        have h1 : μS univ ≤ μS (Ioi 0) + μS ({0} ∪ Iio 0) := by
          rw [← hsub0]; exact measure_union_le _ _
        have h2 : μS ({0} ∪ Iio 0) = 0 := measure_union_null hnull0 hS0
        rw [measure_univ, h2, add_zero] at h1
        have hprob0 : μS (Ioi 0) = 1 := le_antisymm prob_le_one h1
        simp [Measure.real, hprob0]
      rw [withDensity_apply _ measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal hg_int_a
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hg_nn t),
        hsplit_set, setIntegral_union hdisj measurableSet_Ioi hg_int_a0 hg_int_0,
        hint_a0, zero_add, hg_eq_0, hμS_0]
      simp
  have hν2_prob : IsProbabilityMeasure ν2 := by
    refine ⟨?_⟩
    have huniv : (univ : Set ℝ) = ⋃ n : ℕ, Ioi (-(n : ℝ)) := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_Ioi, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    rw [huniv]
    have h1 := tendsto_measure_iUnion_atTop (μ := ν1) (s := fun n : ℕ ↦ Ioi (-(n : ℝ)))
      (fun _ _ hij ↦ Ioi_subset_Ioi (by gcongr))
    have h2 := tendsto_measure_iUnion_atTop (μ := ν2) (s := fun n : ℕ ↦ Ioi (-(n : ℝ)))
      (fun _ _ hij ↦ Ioi_subset_Ioi (by gcongr))
    have h2' := h2.congr fun n ↦ (hIoi_all _).symm
    rw [← huniv, measure_univ] at h1
    exact tendsto_nhds_unique h2' h1
  refine Measure.ext_of_Iic ν1 ν2 fun a ↦ ?_
  have hcompl : Iic a = (Ioi a)ᶜ := compl_Ioi.symm
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, hIoi_all a]

/-! ### 3. Moments of $\min(S, R)$ and Conditional Restart Time -/

private lemma integral_zero_to_s_exp_mul {r s : ℝ} (hr : 0 < r) (_hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..s, r * Real.exp (-(r * x)) * x =
      (1 - Real.exp (-(r * s)) - r * s * Real.exp (-(r * s))) / r := by
  let F : ℝ → ℝ := fun x ↦ -(x + 1 / r) * Real.exp (-(r * x))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) s,
      HasDerivAt F (r * Real.exp (-(r * x)) * x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1 / r)) (-1) x :=
      ((hasDerivAt_id x).add_const (1 / r)).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(r * t))) (-r * Real.exp (-(r * x))) x := by
      have hd := ((hasDerivAt_id x).const_mul r).neg.exp
      refine hd.congr_deriv ?_
      simp; ring
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    field_simp [hr.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 s)]
  dsimp only [F]
  simp only [zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one]
  field_simp [hr.ne']
  ring

private lemma integral_zero_to_s_exp_mul_sq {r s : ℝ} (hr : 0 < r) (_hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..s, r * Real.exp (-(r * x)) * x ^ 2 =
      (2 - (r ^ 2 * s ^ 2 + 2 * r * s + 2) * Real.exp (-(r * s))) / r ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ -(x ^ 2 + 2 * x / r + 2 / r ^ 2) * Real.exp (-(r * x))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) s,
      HasDerivAt F (r * Real.exp (-(r * x)) * x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * t / r + 2 / r ^ 2)) (-(2 * x + 2 / r)) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hl : HasDerivAt (fun t : ℝ ↦ 2 * t / r) (2 / r) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const r
      exact ((hp.add hl).add_const (2 / r ^ 2)).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(r * t))) (-r * Real.exp (-(r * x))) x := by
      have hd := ((hasDerivAt_id x).const_mul r).neg.exp
      refine hd.congr_deriv ?_
      simp; ring
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    field_simp [hr.ne', hr2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 s)]
  dsimp only [F]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    zero_add, neg_zero, Real.exp_zero, mul_one]
  field_simp [hr.ne', hr2]
  ring

private lemma integral_min_expMeasure_slice {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x : ℝ, min s x ∂(expMeasure r) = (1 - Real.exp (-(r * s))) / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [integral_expMeasure_eq_integral_Ioi hr]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioi s) := Ioc_disjoint_Ioi_same
  have hint_all : IntegrableOn (fun x : ℝ ↦ (r * Real.exp (-(r * x))) • min s x) (Ioi 0) := by
    rw [← integrable_expMeasure_iff_integrableOn_Ioi hr]
    have hR : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
      simpa using integrable_pow_expMeasure hr 1
    refine Integrable.mono' ((integrable_const s).norm.add hR.norm) (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    rcases le_total s x with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hs))]
  have h1 : ∫ x in Ioc (0 : ℝ) s, (r * Real.exp (-(r * x))) • min s x =
      ∫ x in (0 : ℝ)..s, r * Real.exp (-(r * x)) * x := by
    rw [← intervalIntegral.integral_of_le hs]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hs] at hx
    rw [smul_eq_mul, min_eq_right hx.2]
  have h2 : ∫ x in Ioi s, (r * Real.exp (-(r * x))) • min s x = s * Real.exp (-(r * s)) := by
    have hcongr : ∫ x in Ioi s, (r * Real.exp (-(r * x))) • min s x =
        ∫ x in Ioi s, (r * Real.exp (-(r * x))) • s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [min_eq_left (le_of_lt (Set.mem_Ioi.mp hx))]
    have hIoi_sub : Ioi s ∩ Ioi 0 = Ioi s :=
      Set.inter_eq_left.mpr (Ioi_subset_Ioi hs)
    have hmeas_s : (expMeasure r).real (Ioi s) =
        ∫ x in Ioi s, r * Real.exp (-(r * x)) := by
      rw [← integral_indicator_one measurableSet_Ioi, integral_expMeasure_eq_integral_Ioi hr]
      have hcongr_ind : ∫ x in Ioi (0 : ℝ), (r * Real.exp (-(r * x))) • (Ioi s).indicator 1 x =
          ∫ x in Ioi (0 : ℝ), (Ioi s).indicator (fun x : ℝ ↦ r * Real.exp (-(r * x))) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        by_cases hx : x ∈ Ioi s <;> simp [hx]
      rw [hcongr_ind, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hIoi_sub]
    rw [hcongr]
    simp_rw [smul_eq_mul]
    rw [integral_mul_const, ← hmeas_s, measureReal_Ioi_expMeasure hr s, ite_eq_left hs]
    ring
  rw [h1, h2, integral_zero_to_s_exp_mul hr hs]
  field_simp [hr.ne']
  ring

private lemma integral_min_sq_expMeasure_slice {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x : ℝ, (min s x) ^ 2 ∂(expMeasure r) =
      (2 - 2 * Real.exp (-(r * s)) - 2 * r * s * Real.exp (-(r * s))) / r ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [integral_expMeasure_eq_integral_Ioi hr]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioi s) := Ioc_disjoint_Ioi_same
  have hint_all : IntegrableOn (fun x : ℝ ↦ (r * Real.exp (-(r * x))) • (min s x) ^ 2) (Ioi 0) := by
    rw [← integrable_expMeasure_iff_integrableOn_Ioi hr]
    have hR2 : Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure r) := integrable_pow_expMeasure hr 2
    refine Integrable.mono' ((integrable_const (s ^ 2)).add hR2) (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total s x with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg le_rfl (sq_nonneg x)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (sq_nonneg s) le_rfl
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hs))]
  have h1 : ∫ x in Ioc (0 : ℝ) s, (r * Real.exp (-(r * x))) • (min s x) ^ 2 =
      ∫ x in (0 : ℝ)..s, r * Real.exp (-(r * x)) * x ^ 2 := by
    rw [← intervalIntegral.integral_of_le hs]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hs] at hx
    rw [smul_eq_mul, min_eq_right hx.2]
  have h2 : ∫ x in Ioi s, (r * Real.exp (-(r * x))) • (min s x) ^ 2 =
      s ^ 2 * Real.exp (-(r * s)) := by
    have hcongr : ∫ x in Ioi s, (r * Real.exp (-(r * x))) • (min s x) ^ 2 =
        ∫ x in Ioi s, (r * Real.exp (-(r * x))) • (s ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [min_eq_left (le_of_lt (Set.mem_Ioi.mp hx))]
    have hIoi_sub : Ioi s ∩ Ioi 0 = Ioi s :=
      Set.inter_eq_left.mpr (Ioi_subset_Ioi hs)
    have hmeas_s : (expMeasure r).real (Ioi s) =
        ∫ x in Ioi s, r * Real.exp (-(r * x)) := by
      rw [← integral_indicator_one measurableSet_Ioi, integral_expMeasure_eq_integral_Ioi hr]
      have hcongr_ind : ∫ x in Ioi (0 : ℝ), (r * Real.exp (-(r * x))) • (Ioi s).indicator 1 x =
          ∫ x in Ioi (0 : ℝ), (Ioi s).indicator (fun x : ℝ ↦ r * Real.exp (-(r * x))) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        by_cases hx : x ∈ Ioi s <;> simp [hx]
      rw [hcongr_ind, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hIoi_sub]
    rw [hcongr]
    simp_rw [smul_eq_mul]
    rw [integral_mul_const, ← hmeas_s, measureReal_Ioi_expMeasure hr s, ite_eq_left hs]
    ring
  rw [h1, h2, integral_zero_to_s_exp_mul_sq hr hs]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  field_simp [hr.ne', hr2]
  ring

private lemma setIntegral_Iic_expMeasure_slice {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x : ℝ in Iic s, x ∂(expMeasure r) =
      (1 - Real.exp (-(r * s)) - r * s * Real.exp (-(r * s))) / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← integral_indicator measurableSet_Iic, integral_expMeasure_eq_integral_Ioi hr]
  have hcongr : ∫ x in Ioi (0 : ℝ),
      (r * Real.exp (-(r * x))) • (Iic s).indicator (fun x : ℝ ↦ x) x =
      ∫ x in Ioi (0 : ℝ), (Ioc 0 s).indicator (fun x : ℝ ↦ r * Real.exp (-(r * x)) * x) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    by_cases hxs : x ≤ s
    · have hmem : x ∈ Ioc 0 s := ⟨hx0, hxs⟩
      simp [hxs, hmem, smul_eq_mul]
    · have hnot : x ∉ Ioc 0 s := fun h ↦ hxs h.2
      simp [hxs, hnot]
  rw [hcongr, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hs, integral_zero_to_s_exp_mul hr hs]

/-- Mean of $\min(S, R)$ under Poissonian resetting at rate $r > 0$:
$\langle \min(S, R) \rangle = \frac{1 - \widetilde{S}(r)}{r}$. -/
theorem integral_min_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod (expMeasure r)) =
      (1 - serviceLaplace μS r) / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hR1 : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa using integrable_pow_expMeasure hr 1
  have hmin_int : Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2) (μS.prod (expMeasure r)) := by
    refine (hR1.comp_snd μS).mono' (by fun_prop) ?_
    have hq1 : ∀ᵐ q : ℝ × ℝ ∂(μS.prod (expMeasure r)), 0 ≤ q.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μS) (ν := expMeasure r)).ae
        (ae_nonneg_of_Iio_zero' hS0)
    have hq2 : ∀ᵐ q : ℝ × ℝ ∂(μS.prod (expMeasure r)), 0 < q.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μS) (ν := expMeasure r)).ae
        (ae_pos_expMeasure r)
    filter_upwards [hq1, hq2] with q h1 h2
    have hnn : 0 ≤ min q.1 q.2 := le_min h1 h2.le
    rw [Real.norm_of_nonneg hnn]
    exact min_le_right q.1 q.2
  rw [integral_prod _ hmin_int]
  have hcongr : ∫ s : ℝ, ∫ x : ℝ, min s x ∂(expMeasure r) ∂μS =
      ∫ s : ℝ, (1 - Real.exp (-(r * s))) / r ∂μS := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
    exact integral_min_expMeasure_slice hr hs
  have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-(r * s))) μS :=
    integrable_exp_neg_of_Iio_zero hS0 hr.le
  rw [hcongr, integral_div, integral_sub (integrable_const 1) hexp_int,
    integral_const, probReal_univ, one_smul, serviceLaplace_apply]

/-- Second moment of $\min(S, R)$ under Poissonian resetting at rate $r > 0$:
$\langle \min(S, R)^2 \rangle = \frac{2 r \frac{d\widetilde{S}(r)}{dr} - 2\widetilde{S}(r) + 2}
{r^2}$. -/
theorem integral_min_sq_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ q : ℝ × ℝ, (min q.1 q.2) ^ 2 ∂(μS.prod (expMeasure r)) =
      (2 * r * deriv (serviceLaplace μS) r - 2 * serviceLaplace μS r + 2) / r ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hR2 : Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure r) := integrable_pow_expMeasure hr 2
  have hmin_sq_int : Integrable (fun q : ℝ × ℝ ↦ (min q.1 q.2) ^ 2) (μS.prod (expMeasure r)) := by
    refine (hR2.comp_snd μS).mono' (by fun_prop) ?_
    have hq1 : ∀ᵐ q : ℝ × ℝ ∂(μS.prod (expMeasure r)), 0 ≤ q.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μS) (ν := expMeasure r)).ae
        (ae_nonneg_of_Iio_zero' hS0)
    have hq2 : ∀ᵐ q : ℝ × ℝ ∂(μS.prod (expMeasure r)), 0 < q.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μS) (ν := expMeasure r)).ae
        (ae_pos_expMeasure r)
    filter_upwards [hq1, hq2] with q h1 h2
    have hnn : 0 ≤ min q.1 q.2 := le_min h1 h2.le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg h2.le]; exact min_le_right q.1 q.2)
  rw [integral_prod _ hmin_sq_int]
  have hcongr : ∫ s : ℝ, ∫ x : ℝ, (min s x) ^ 2 ∂(expMeasure r) ∂μS =
      ∫ s : ℝ, (2 - 2 * Real.exp (-(r * s)) - 2 * r * s * Real.exp (-(r * s))) / r ^ 2 ∂μS := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
    exact integral_min_sq_expMeasure_slice hr hs
  have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-(r * s))) μS :=
    integrable_exp_neg_of_Iio_zero hS0 hr.le
  have hsexp_int : Integrable (fun s : ℝ ↦ s * Real.exp (-(r * s))) μS := by
    simpa using integrable_pow_mul_exp_neg_of_pos hS0 hr 1
  have hderiv : deriv (serviceLaplace μS) r = - ∫ s : ℝ, s * Real.exp (-(r * s)) ∂μS :=
    (hasDerivAt_serviceLaplace_of_pos hS0 hr).deriv
  have hsub1 : Integrable (fun s : ℝ ↦ (2 : ℝ) - 2 * Real.exp (-(r * s))) μS :=
    (integrable_const (2 : ℝ)).sub (hexp_int.const_mul 2)
  have hsub2 : Integrable (fun s : ℝ ↦ (2 * r) * (s * Real.exp (-(r * s)))) μS :=
    hsexp_int.const_mul (2 * r)
  have hrew : (fun s : ℝ ↦
      (2 - 2 * Real.exp (-(r * s)) - 2 * r * s * Real.exp (-(r * s))) / r ^ 2) =
      fun s : ℝ ↦
        ((2 : ℝ) - 2 * Real.exp (-(r * s)) - (2 * r) * (s * Real.exp (-(r * s)))) / r ^ 2 := by
    ext s; ring
  rw [hcongr, hrew, integral_div, integral_sub hsub1 hsub2,
    integral_sub (integrable_const (2 : ℝ)) (hexp_int.const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, serviceLaplace_apply]
  rw [hderiv]
  ring

/-- Restricted expectation $\mathbb{E}[R \cdot \mathbf{1}_{R \le S}]$ under Poissonian resetting at
rate $r > 0$:
$\int_{\{R \le S\}} R\,\mathrm{d}(\mu_S \otimes \mathrm{Exp}(r)) =
\frac{r \frac{d\widetilde{S}(r)}{dr} - \widetilde{S}(r) + 1}{r}$. -/
theorem setIntegral_snd_le_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ q : ℝ × ℝ in {q | q.2 ≤ q.1}, q.2 ∂(μS.prod (expMeasure r)) =
      (r * deriv (serviceLaplace μS) r - serviceLaplace μS r + 1) / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmeas_le : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hR1 : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa using integrable_pow_expMeasure hr 1
  have hind_int : Integrable ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ q.2))
      (μS.prod (expMeasure r)) :=
    (hR1.comp_snd μS).indicator hmeas_le
  rw [← integral_indicator hmeas_le, integral_prod _ hind_int]
  have hcongr : ∫ s : ℝ, ∫ x : ℝ, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ q.2) (s, x)
      ∂(expMeasure r) ∂μS =
      ∫ s : ℝ, (1 - Real.exp (-(r * s)) - r * s * Real.exp (-(r * s))) / r ∂μS := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
    have hslice : (fun x : ℝ ↦ {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ q.2) (s, x)) =
        (Iic s).indicator (fun x : ℝ ↦ x) := by
      ext x; simp [Set.indicator]
    rw [hslice, integral_indicator measurableSet_Iic, setIntegral_Iic_expMeasure_slice hr hs]
  have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-(r * s))) μS :=
    integrable_exp_neg_of_Iio_zero hS0 hr.le
  have hsexp_int : Integrable (fun s : ℝ ↦ s * Real.exp (-(r * s))) μS := by
    simpa using integrable_pow_mul_exp_neg_of_pos hS0 hr 1
  have hderiv : deriv (serviceLaplace μS) r = - ∫ s : ℝ, s * Real.exp (-(r * s)) ∂μS :=
    (hasDerivAt_serviceLaplace_of_pos hS0 hr).deriv
  have hsub1 : Integrable (fun s : ℝ ↦ (1 : ℝ) - Real.exp (-(r * s))) μS :=
    (integrable_const (1 : ℝ)).sub hexp_int
  have hsub2 : Integrable (fun s : ℝ ↦ r * (s * Real.exp (-(r * s)))) μS :=
    hsexp_int.const_mul r
  have hrew : (fun s : ℝ ↦ (1 - Real.exp (-(r * s)) - r * s * Real.exp (-(r * s))) / r) =
      fun s : ℝ ↦ ((1 : ℝ) - Real.exp (-(r * s)) - r * (s * Real.exp (-(r * s)))) / r := by
    ext s; ring
  rw [hcongr, hrew, integral_div, integral_sub hsub1 hsub2,
    integral_sub (integrable_const (1 : ℝ)) hexp_int,
    integral_const, probReal_univ, one_smul, integral_const_mul, serviceLaplace_apply]
  rw [hderiv]
  ring

/-- Conditional mean restart time $\langle R_{\min} \rangle = \mathbb{E}[R \mid R \le S]$ under
Poissonian resetting at rate $r > 0$ when $\widetilde{S}(r) < 1$:
$\langle R_{\min} \rangle = \frac{r \frac{d\widetilde{S}(r)}{dr} - \widetilde{S}(r) + 1}
{r(1 - \widetilde{S}(r))}$. -/
theorem condMean_snd_le_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) (hlt : serviceLaplace μS r < 1) :
    (∫ q : ℝ × ℝ in {q | q.2 ≤ q.1}, q.2 ∂(μS.prod (expMeasure r))) /
        (μS.prod (expMeasure r)).real {q : ℝ × ℝ | q.2 ≤ q.1} =
      (r * deriv (serviceLaplace μS) r - serviceLaplace μS r + 1) /
        (r * (1 - serviceLaplace μS r)) := by
  rw [setIntegral_snd_le_expMeasure hS0 hr, probReal_le_expMeasure hS0 hr]
  have h1m : 1 - serviceLaplace μS r ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp [hr.ne', h1m]

/-! ### 4. Distribution, Laplace Transform, and Moments of $S_r$ -/

/-- For any nonnegative service-time law $\mu_S$, overhead law $\mu_{On}$, and rate $r > 0$,
`poissonResetServiceLaw μS μOn r` is a probability measure. -/
theorem isProbabilityMeasure_poissonResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (poissonResetServiceLaw μS μOn r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [poissonResetServiceLaw_def]
  exact isProbabilityMeasure_resetServiceLaw (pos_lt_expMeasure hS0 hr)

/-- If $S$ and $S_{on}$ are nonnegative a.e. ($\mu((-\infty, 0)) = 0$), then
`poissonResetServiceLaw μS μOn r` is supported on $[0, \infty)$. -/
theorem poissonResetServiceLaw_Iio_zero {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    poissonResetServiceLaw μS μOn r (Iio 0) = 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hR0 : (expMeasure r) (Iio 0) = 0 :=
    measure_mono_null (fun x hx ↦ not_lt.mpr (le_of_lt hx)) (ae_iff.mp (ae_pos_expMeasure r))
  rw [poissonResetServiceLaw_def]
  exact resetServiceLaw_Iio_zero hS0 hR0 hOn0

/-- Square-integrability $S_r \in L^2$ under Poissonian resetting at rate $r > 0$ whenever
$S, S_{on} \in L^2$ and $S \ge 0$ a.e. -/
theorem memLp_two_poissonResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) :
    MemLp id 2 (poissonResetServiceLaw μS μOn r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [poissonResetServiceLaw_def]
  exact memLp_two_resetServiceLaw hS2 (memLp_id_expMeasure hr) hOn2 (pos_lt_expMeasure hS0 hr)

/-- Laplace transform of $S_r$ under Poissonian resetting at rate $r > 0$ for all $p \ge 0$:
$\widetilde{S}_r(p) = \frac{(p + r)\widetilde{S}(p + r)\widetilde{S}_{on}(p)}
{p + r - r(1 - \widetilde{S}(p + r))\widetilde{S}_{on}(p)}$. -/
theorem serviceLaplace_poissonResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    serviceLaplace (poissonResetServiceLaw μS μOn r) p =
      ((p + r) * serviceLaplace μS (p + r) * serviceLaplace μOn p) /
        (p + r - r * (1 - serviceLaplace μS (p + r)) * serviceLaplace μOn p) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hR0 : (expMeasure r) (Iio 0) = 0 :=
    measure_mono_null (fun x hx ↦ not_lt.mpr (le_of_lt hx)) (ae_iff.mp (ae_pos_expMeasure r))
  have hpos := pos_lt_expMeasure hS0 hr
  have hbase := serviceLaplace_resetServiceLaw (μOn := μOn) hS0 hR0 hOn0 hpos hp
  have hpr : 0 < p + r := by linarith
  have hsucc : ∫ q : ℝ × ℝ in {q | q.1 < q.2}, Real.exp (-(p * q.1))
      ∂(μS.prod (expMeasure r)) = serviceLaplace μS (p + r) := by
    have hmeas_lt : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hint : Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator
        (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.1)))) (μS.prod (expMeasure r)) :=
      ((integrable_exp_neg_of_Iio_zero hS0 hp).comp_fst (expMeasure r)).indicator hmeas_lt
    rw [← integral_indicator hmeas_lt, integral_prod _ hint]
    have hcongr : ∫ s : ℝ, ∫ x : ℝ,
        {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.1))) (s, x)
        ∂(expMeasure r) ∂μS =
        ∫ s : ℝ, Real.exp (-((p + r) * s)) ∂μS := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
      have hslice : (fun x : ℝ ↦
          {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.1))) (s, x)) =
          (Ioi s).indicator (fun _ : ℝ ↦ Real.exp (-(p * s))) := by
        ext x; simp [Set.indicator]
      rw [hslice, integral_indicator_const _ measurableSet_Ioi,
        measureReal_Ioi_expMeasure hr s, ite_eq_left hs, smul_eq_mul, ← Real.exp_add]
      congr 1; ring
    rw [hcongr, serviceLaplace_apply]
  have hfail : ∫ q : ℝ × ℝ in {q | q.2 ≤ q.1}, Real.exp (-(p * q.2))
      ∂(μS.prod (expMeasure r)) = (r / (p + r)) * (1 - serviceLaplace μS (p + r)) := by
    have hmeas_le : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hint : Integrable ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator
        (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.2)))) (μS.prod (expMeasure r)) :=
      ((integrable_exp_neg_of_Iio_zero hR0 hp).comp_snd μS).indicator hmeas_le
    rw [← integral_indicator hmeas_le, integral_prod _ hint]
    have hslice_val : ∀ s : ℝ, 0 ≤ s →
        ∫ x : ℝ, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.2))) (s, x)
          ∂(expMeasure r) = (r / (p + r)) * (1 - Real.exp (-((p + r) * s))) := by
      intro s hs
      have hslice : (fun x : ℝ ↦
          {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.2))) (s, x)) =
          (Iic s).indicator (fun x : ℝ ↦ Real.exp (-(p * x))) := by
        ext x; simp [Set.indicator]
      rw [hslice, integral_indicator measurableSet_Iic,
        ← integral_indicator measurableSet_Iic, integral_expMeasure_eq_integral_Ioi hr]
      have hcongr2 : ∫ x in Ioi (0 : ℝ),
          (r * Real.exp (-(r * x))) • (Iic s).indicator (fun x : ℝ ↦ Real.exp (-(p * x))) x =
          ∫ x in Ioi (0 : ℝ),
            (Ioc 0 s).indicator (fun x : ℝ ↦ r * Real.exp (-((p + r) * x))) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        by_cases hxs : x ≤ s
        · have hmem : x ∈ Ioc 0 s := ⟨hx0, hxs⟩
          rw [Set.indicator_of_mem (show x ∈ Iic s from hxs),
            Set.indicator_of_mem hmem, smul_eq_mul, mul_assoc, ← Real.exp_add]
          congr 2; ring
        · have hnot : x ∉ Ioc 0 s := fun h ↦ hxs h.2
          simp [hxs, hnot]
      rw [hcongr2, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Ioc_subset_Ioi_self]
      have hpull : ∫ x in Ioc (0 : ℝ) s, r * Real.exp (-((p + r) * x)) =
          (r / (p + r)) * ∫ x in Ioc (0 : ℝ) s, (p + r) * Real.exp (-((p + r) * x)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
        field_simp [hpr.ne']
      rw [hpull, integral_Ioc_exp_rate hpr hs, mul_zero, neg_zero, Real.exp_zero]
    have hcongr : ∫ s : ℝ, ∫ x : ℝ,
        {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ Real.exp (-(p * q.2))) (s, x)
        ∂(expMeasure r) ∂μS =
        ∫ s : ℝ, (r / (p + r)) * (1 - Real.exp (-((p + r) * s))) ∂μS := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_of_Iio_zero' hS0] with s hs
      exact hslice_val s hs
    have hexp_pr : Integrable (fun s : ℝ ↦ Real.exp (-((p + r) * s))) μS :=
      integrable_exp_neg_of_Iio_zero hS0 hpr.le
    rw [hcongr, integral_const_mul, integral_sub (integrable_const 1) hexp_pr,
      integral_const, probReal_univ, one_smul, serviceLaplace_apply]
  rw [poissonResetServiceLaw_def, hbase.1, hsucc, hfail]
  field_simp [hpr.ne']

/-- Mean service time under Poissonian resetting at rate $r > 0$:
$\langle S_r \rangle = \frac{1 - \widetilde{S}(r) + r \langle S_{on} \rangle}{r \widetilde{S}(r)}$.
-/
theorem serviceMean_poissonResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) :
    serviceMean (poissonResetServiceLaw μS μOn r) = poissonMeanService μS μOn r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpos := pos_lt_expMeasure hS0 hr
  rw [poissonResetServiceLaw_def,
    serviceMean_resetServiceLaw hS2 (memLp_id_expMeasure hr) hOn2 hpos,
    integral_min_expMeasure hS0 hr, probReal_lt_expMeasure hS0 hr, poissonMeanService_def]
  have hlap_ne : serviceLaplace μS r ≠ 0 :=
    (serviceLaplace_pos_of_Iio_zero hS0 hr.le).1.ne'
  field_simp [hr.ne', hlap_ne]

/-- Zero-overhead specialization ($S_{on} = 0$) of the mean service time under Poissonian
resetting at rate $r > 0$:
$\langle S_r \rangle = \frac{1 - \widetilde{S}(r)}{r \widetilde{S}(r)}$. -/
theorem serviceMean_poissonResetServiceLaw_dirac_zero {μS : Measure ℝ}
    [IsProbabilityMeasure μS] (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS)
    {r : ℝ} (hr : 0 < r) :
    serviceMean (poissonResetServiceLaw μS (Measure.dirac 0) r) =
      (1 - serviceLaplace μS r) / (r * serviceLaplace μS r) := by
  rw [serviceMean_poissonResetServiceLaw hS0 hS2 (memLp_dirac (by norm_num)) hr,
    poissonMeanService_def, serviceMean_def, integral_dirac]
  simp

/-- Second moment of the service time under Poissonian resetting at rate $r > 0$:
$\langle S_r^2 \rangle = \frac{2 r \frac{d\widetilde{S}(r)}{dr}(1 + r\langle S_{on}\rangle) +
2(1 - \widetilde{S}(r))(1 + r\langle S_{on}\rangle)^2 + r^2 \widetilde{S}(r)\langle S_{on}^2\rangle}
{r^2 \widetilde{S}(r)^2}$. -/
theorem serviceSecondMoment_poissonResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) :
    serviceSecondMoment (poissonResetServiceLaw μS μOn r) =
      poissonSecondMomentService μS μOn r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpos := pos_lt_expMeasure hS0 hr
  have hR2 : MemLp id 2 (expMeasure r) := memLp_id_expMeasure hr
  have hmin2 : MemLp (fun q : ℝ × ℝ ↦ min q.1 q.2) 2 (μS.prod (expMeasure r)) := by
    refine MemLp.mono' ((hS2.comp_fst (expMeasure r)).norm.add (hR2.comp_snd μS).norm)
      (by fun_prop) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs]
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl
  have hmin1 : Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2) (μS.prod (expMeasure r)) :=
    memLp_one_iff_integrable.mp (hmin2.mono_exponent one_le_two)
  have hmin_sq : Integrable (fun q : ℝ × ℝ ↦ (min q.1 q.2) ^ 2) (μS.prod (expMeasure r)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp hmin2
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  have hOn_sq : Integrable (fun x : ℝ ↦ x ^ 2) μOn :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hOn2
  have hcross : ∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2
      ∂((μS.prod (expMeasure r)).prod μOn) =
      (∫ q : ℝ × ℝ, (min q.1 q.2) ^ 2 ∂(μS.prod (expMeasure r))) +
        2 * (∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod (expMeasure r))) * serviceMean μOn +
        serviceSecondMoment μOn := by
    have h1 : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ (min z.1.1 z.1.2) ^ 2)
        ((μS.prod (expMeasure r)).prod μOn) := hmin_sq.comp_fst μOn
    have h2 : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ 2 * (min z.1.1 z.1.2 * z.2))
        ((μS.prod (expMeasure r)).prod μOn) := (hmin1.mul_prod hOn1).const_mul 2
    have h3 : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ z.2 ^ 2)
        ((μS.prod (expMeasure r)).prod μOn) := hOn_sq.comp_snd (μS.prod (expMeasure r))
    have h12 : Integrable (fun z : (ℝ × ℝ) × ℝ ↦
        (min z.1.1 z.1.2) ^ 2 + 2 * (min z.1.1 z.1.2 * z.2))
        ((μS.prod (expMeasure r)).prod μOn) := h1.add h2
    have hrew : (fun z : (ℝ × ℝ) × ℝ ↦ (min z.1.1 z.1.2 + z.2) ^ 2) =
        fun z : (ℝ × ℝ) × ℝ ↦ ((min z.1.1 z.1.2) ^ 2 + 2 * (min z.1.1 z.1.2 * z.2)) + z.2 ^ 2 := by
      ext z; ring
    rw [hrew, integral_add h12 h3, integral_add h1 h2,
      integral_fun_fst (fun q : ℝ × ℝ ↦ (min q.1 q.2) ^ 2),
      integral_fun_snd (fun y : ℝ ↦ y ^ 2),
      integral_const_mul, integral_prod_mul (fun q : ℝ × ℝ ↦ min q.1 q.2) (fun y : ℝ ↦ y)]
    simp [serviceMean_def, serviceSecondMoment_def, mul_assoc]
  rw [poissonResetServiceLaw_def,
    serviceSecondMoment_resetServiceLaw hS2 hR2 hOn2 hpos,
    hcross, integral_min_sq_expMeasure hS0 hr, integral_min_expMeasure hS0 hr,
    setIntegral_snd_le_expMeasure hS0 hr, probReal_lt_expMeasure hS0 hr,
    probReal_le_expMeasure hS0 hr, poissonSecondMomentService_def]
  have hlap_ne : serviceLaplace μS r ≠ 0 :=
    (serviceLaplace_pos_of_Iio_zero hS0 hr.le).1.ne'
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  field_simp [hr.ne', hr2, hlap_ne]
  ring

/-! ### 5. Pollaczek–Khinchin Queue Length and Little's Law under Poisson Resetting -/

/-- Effective utilization $\rho_r = \lambda \langle S_r \rangle$ under Poissonian service
resetting at rate $r > 0$. -/
theorem mg1TrafficIntensity_poissonResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) (lam : ℝ) :
    mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn r) =
      lam * poissonMeanService μS μOn r := by
  rw [mg1TrafficIntensity_def, ← serviceMean_def,
    serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr]

/-- Squared coefficient of variation $CV_r^2 = \langle S_r^2 \rangle / \langle S_r \rangle^2 - 1$
of the service time under Poissonian resetting at rate $r > 0$. -/
theorem serviceCVSq_poissonResetServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) (hmean : poissonMeanService μS μOn r ≠ 0) :
    serviceCVSq (poissonResetServiceLaw μS μOn r) =
      poissonSecondMomentService μS μOn r / (poissonMeanService μS μOn r) ^ 2 - 1 := by
  have _ : IsProbabilityMeasure (poissonResetServiceLaw μS μOn r) :=
    isProbabilityMeasure_poissonResetServiceLaw hS0 hr
  have hmean' : serviceMean (poissonResetServiceLaw μS μOn r) ≠ 0 := by
    rwa [serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr]
  rw [serviceCVSq_eq_sub_one (memLp_two_poissonResetServiceLaw hS0 hS2 hOn2 hr) hmean',
    serviceSecondMoment_poissonResetServiceLaw hS0 hS2 hOn2 hr,
    serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr]

private lemma serviceMean_poissonResetServiceLaw_ne_zero {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) (hmean : poissonMeanService μS μOn r ≠ 0) :
    serviceMean (poissonResetServiceLaw μS μOn r) ≠ 0 := by
  rwa [serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr]

private lemma mg1TrafficIntensity_poissonResetServiceLaw_lt_one {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) {lam : ℝ} (hrho : lam * poissonMeanService μS μOn r < 1) :
    mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn r) < 1 := by
  rwa [mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hr lam]

/-- Pollaczek–Khinchin mean queue-length formula under Poissonian service resetting at rate
$r > 0$: with $\rho_r = \lambda \langle S_r \rangle < 1$ and
$CV_r^2 = \langle S_r^2 \rangle / \langle S_r \rangle^2 - 1$,
$\langle N_r \rangle = \frac{\rho_r}{1 - \rho_r} + \frac{\rho_r^2}{2(1 - \rho_r)}(CV_r^2 - 1)$. -/
theorem poissonMeanQueueLength_eq_pk {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) (hmean : poissonMeanService μS μOn r ≠ 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * poissonMeanService μS μOn r < 1) :
    let rho_r := lam * poissonMeanService μS μOn r
    let cvSq_r := poissonSecondMomentService μS μOn r / (poissonMeanService μS μOn r) ^ 2 - 1
    poissonMeanQueueLength lam μS μOn r =
      rho_r / (1 - rho_r) + rho_r ^ 2 / (2 * (1 - rho_r)) * (cvSq_r - 1) := by
  intro rho_r cvSq_r
  have _ := isProbabilityMeasure_poissonResetServiceLaw (μOn := μOn) hS0 hr
  rw [poissonMeanQueueLength_def,
    mg1MeanQueueLength_eq_pk (memLp_two_poissonResetServiceLaw hS0 hS2 hOn2 hr)
      (serviceMean_poissonResetServiceLaw_ne_zero hS0 hS2 hOn2 hr hmean) hlam
      (mg1TrafficIntensity_poissonResetServiceLaw_lt_one hS0 hS2 hOn2 hr hrho),
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hr lam,
    serviceCVSq_poissonResetServiceLaw hS0 hS2 hOn2 hr hmean]

/-- Stationary $M/G/1$ Lindley mean queue-length identity under Poissonian service resetting at
rate $r > 0$. -/
theorem mg1StationaryMeanQueueLength_poissonResetServiceLaw_eq_pk {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) (hmean : poissonMeanService μS μOn r ≠ 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * poissonMeanService μS μOn r < 1) :
    let rho_r := lam * poissonMeanService μS μOn r
    let cvSq_r := poissonSecondMomentService μS μOn r / (poissonMeanService μS μOn r) ^ 2 - 1
    lam * ((∫ w, w ∂(mg1StationaryWait lam (poissonResetServiceLaw μS μOn r))) +
        poissonMeanService μS μOn r) =
      rho_r / (1 - rho_r) + rho_r ^ 2 / (2 * (1 - rho_r)) * (cvSq_r - 1) := by
  intro rho_r cvSq_r
  have _ := isProbabilityMeasure_poissonResetServiceLaw (μOn := μOn) hS0 hr
  rw [← serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr,
    mg1StationaryMeanQueueLength_eq_pk
      (poissonResetServiceLaw_Iio_zero hS0 hOn0 hr)
      (memLp_two_poissonResetServiceLaw hS0 hS2 hOn2 hr)
      (serviceMean_poissonResetServiceLaw_ne_zero hS0 hS2 hOn2 hr hmean) hlam
      (mg1TrafficIntensity_poissonResetServiceLaw_lt_one hS0 hS2 hOn2 hr hrho),
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hr lam,
    serviceCVSq_poissonResetServiceLaw hS0 hS2 hOn2 hr hmean]

/-- Little's law and Pollaczek–Khinchin mean response time $\langle T_r \rangle = \lambda^{-1}
\langle N_r \rangle$ under Poissonian service resetting at rate $r > 0$. -/
theorem mg1MeanResponseTime_poissonResetServiceLaw_eq_pk {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r : ℝ} (hr : 0 < r) (hmean : poissonMeanService μS μOn r ≠ 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * poissonMeanService μS μOn r < 1) :
    let eta_r := (poissonMeanService μS μOn r)⁻¹
    let rho_r := lam / eta_r
    let cvSq_r := poissonSecondMomentService μS μOn r / (poissonMeanService μS μOn r) ^ 2 - 1
    mg1MeanResponseTime lam (poissonResetServiceLaw μS μOn r) =
      (1 / eta_r) / (1 - rho_r) + (rho_r / eta_r) / (2 * (1 - rho_r)) * (cvSq_r - 1) := by
  intro eta_r rho_r cvSq_r
  have _ := isProbabilityMeasure_poissonResetServiceLaw (μOn := μOn) hS0 hr
  have hres := mg1MeanResponseTime_eq_pk
    (memLp_two_poissonResetServiceLaw hS0 hS2 hOn2 hr)
    (serviceMean_poissonResetServiceLaw_ne_zero hS0 hS2 hOn2 hr hmean) hlam
    (mg1TrafficIntensity_poissonResetServiceLaw_lt_one hS0 hS2 hOn2 hr hrho)
  simpa only [serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr,
    serviceCVSq_poissonResetServiceLaw hS0 hS2 hOn2 hr hmean] using hres

end Papers.arxiv_2404_08961

end
