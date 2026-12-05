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

public import Papers.arxiv_2404_08961.PoissonResetting

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Optimal Poissonian Service Resetting and Overhead Variability Regimes

This module formalizes Section 5 and Appendix C of
Roy, Biswas, and Pal (`arXiv:2404.08961v1`) under standard Lean axioms, establishing the
first-order criticality equation for the optimal Poisson resetting rate $r^*$, the universal
coefficient-of-variation identity at criticality, the right-hand derivative at $r \to 0^+$ and
resulting resetting-induced efficiency criterion for global minimizer existence on $(0, \infty)$,
and the Pollaczek–Khinchin queue-length comparisons across the three overhead variability regimes
($CV_{on} < 1$, $CV_{on} = 1$, and $CV_{on} > 1$).

## Main declarations

* `Papers.arxiv_2404_08961.hasDerivAt_poissonMeanService`,
  `Papers.arxiv_2404_08961.poissonMeanService_crit_eq_zero`:
  differentiability of $\langle S_r \rangle$ on $(0, \infty)$ and the first-order optimality
  condition $\widetilde{S}(r^*)(\widetilde{S}(r^*) - 1) - r^* \widetilde{S}'(r^*)(1 + r^* \langle
  S_{on} \rangle) = 0$.
* `Papers.arxiv_2404_08961.serviceCVSq_poisson_of_crit`,
  `Papers.arxiv_2404_08961.serviceCV_poisson_of_crit`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_of_crit`:
  universal variability relation for $CV_{r^*}^2$ and $CV_{r^*}$ and Pollaczek–Khinchin mean
  queue length $\langle N_{r^*} \rangle$ at any critical resetting rate $r^* > 0$.
* `Papers.arxiv_2404_08961.efficiency_criterion_iff`,
  `Papers.arxiv_2404_08961.tendsto_poissonMeanService_sub_underlying_div`,
  `Papers.arxiv_2404_08961.exists_poissonMeanService_lt_underlying`,
  `Papers.arxiv_2404_08961.exists_globalMin_poissonMeanService`:
  algebraic equivalence between $CV_S^2 > 1 + 2\langle S_{on} \rangle / \langle S \rangle$ and
  $CV_u^2 > 1 + (\langle S_{on} \rangle / \langle S_u \rangle)^2 (CV_{on}^2 - 1)$, right-hand
  derivative of $\langle S_r \rangle - \langle S_u \rangle$ at $r = 0^+$, strict mean reduction
  for small positive $r$, and compactness proof of global minimizer existence on $(0, \infty)$.
* `Papers.arxiv_2404_08961.serviceCVSq_poisson_dirac_zero_of_crit`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_dirac_zero_of_crit`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_hierarchical_of_cvSq_lt_one`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_hierarchical_of_cvSq_eq_one`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_lt_underlying_of_cvSq_gt_one`:
  queue-length reduction theorems in Subsections 5.1–5.4 for zero overhead ($S_{on} = 0$),
  narrowly dispersed overhead ($CV_{on} < 1$), marginally dispersed overhead ($CV_{on} = 1$), and
  broadly dispersed overhead ($CV_{on} > 1$).

## Source correspondence

Corresponds to Section `\label{Service at ORR}`, Subsections 5.1–5.4, and Appendix
`\label{appc}` in `queue_main.tex`
(`arXiv:2404.08961v1`).

## Formalization Notes

* In Subsection 5.1 (line 279), the zero-overhead specialization of $\langle S_r^2 \rangle$ omits
  the factor of $2$ in the last two numerator terms, printing $-\widetilde{S}(r) + 1$ in place of
  $-2\widetilde{S}(r) + 2$; `poissonSecondMomentService_dirac_zero` formalizes the exact formula
  matching Eq. and Appendix B.
* In Appendix C.2 and C.3, the discussion remarks that
  $\langle N_{r^*} \rangle < \langle N \rangle$ holds "only when $CV_u > 1$", whereas $CV_u > 1$ is
  a sufficient condition (via `\label{con1}`, and `\label{cvon_cr}`) rather than
  necessary. Here we formalize the true sufficiency theorems and exact threshold inequalities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2404_08961

/-! ### 1. Differentiability of $\langle S_r \rangle$ and First-Order Criticality Condition -/

/-- Derivative of the Poisson-resetting mean service time $\langle S_r \rangle$ at any $r > 0$
for a nonnegative service-time probability law $\mu_S$:
$\frac{d\langle S_r \rangle}{dr} = \frac{\widetilde{S}(r)(\widetilde{S}(r) - 1) -
r \widetilde{S}'(r)(1 + r\langle S_{on} \rangle)}{r^2 \widetilde{S}(r)^2}$. -/
theorem hasDerivAt_poissonMeanService {μS μOn : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (poissonMeanService μS μOn)
      ((serviceLaplace μS r * (serviceLaplace μS r - 1) -
          r * deriv (serviceLaplace μS) r * (1 + r * serviceMean μOn)) /
        (r ^ 2 * (serviceLaplace μS r) ^ 2)) r := by
  have hS_deriv : HasDerivAt (serviceLaplace μS) (deriv (serviceLaplace μS) r) r :=
    (hasDerivAt_serviceLaplace_of_pos hS0 hr).differentiableAt.hasDerivAt
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 - serviceLaplace μS s + s * serviceMean μOn)
      (-deriv (serviceLaplace μS) r + serviceMean μOn) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - serviceLaplace μS s) (-deriv (serviceLaplace μS) r) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub hS_deriv).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * serviceMean μOn) (serviceMean μOn) r := by
      simpa using (hasDerivAt_id r).mul_const (serviceMean μOn)
    exact h1.add h2
  have hden : HasDerivAt (fun s : ℝ ↦ s * serviceLaplace μS s)
      (serviceLaplace μS r + r * deriv (serviceLaplace μS) r) r := by
    have hm := (hasDerivAt_id r).mul hS_deriv
    refine hm.congr_deriv ?_
    simp only [id_eq]
    ring
  have hlap_pos : 0 < serviceLaplace μS r := (serviceLaplace_pos_of_Iio_zero hS0 hr.le).1
  have hden_ne : r * serviceLaplace μS r ≠ 0 := mul_ne_zero hr.ne' hlap_pos.ne'
  have hdiv := hnum.div hden hden_ne
  have hfn_eq : poissonMeanService μS μOn =
      fun s : ℝ ↦ (1 - serviceLaplace μS s + s * serviceMean μOn) / (s * serviceLaplace μS s) := by
    ext s; exact poissonMeanService_def μS μOn s
  rw [hfn_eq]
  refine hdiv.congr_deriv ?_
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hl2 : (serviceLaplace μS r) ^ 2 ≠ 0 := pow_ne_zero 2 hlap_pos.ne'
  field_simp [hr.ne', hr2, hlap_pos.ne', hl2]
  ring

/-- Continuity of $r \mapsto \langle S_r \rangle$ on $(0, \infty)$ for any nonnegative
service-time probability law $\mu_S$. -/
theorem continuousOn_poissonMeanService {μS μOn : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) :
    ContinuousOn (poissonMeanService μS μOn) (Ioi 0) :=
  fun _ hr ↦ (hasDerivAt_poissonMeanService hS0 hr).continuousAt.continuousWithinAt

/-- First-order criticality condition: at any local minimizer $r^* > 0$
of $\langle S_r \rangle$,
$\widetilde{S}(r^*)(\widetilde{S}(r^*) - 1) - r^* \widetilde{S}'(r^*)(1 + r^*\langle S_{on} \rangle)
= 0$. -/
theorem poissonMeanService_crit_eq_zero {μS μOn : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {rStar : ℝ} (hrStar : 0 < rStar)
    (hmin : IsLocalMin (poissonMeanService μS μOn) rStar) :
    serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0 := by
  have hd0 := hmin.hasDerivAt_eq_zero (hasDerivAt_poissonMeanService hS0 hrStar)
  have hlap_pos : 0 < serviceLaplace μS rStar := (serviceLaplace_pos_of_Iio_zero hS0 hrStar.le).1
  have hden_ne : rStar ^ 2 * (serviceLaplace μS rStar) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hrStar.ne') (pow_ne_zero 2 hlap_pos.ne')
  exact (div_eq_zero_iff.mp hd0).resolve_right hden_ne

/-- Any global minimizer $r^* > 0$ of $\langle S_r \rangle$ on $(0, \infty)$ satisfies the
first-order optimality condition. -/
theorem poissonMeanService_crit_of_isMinOn {μS μOn : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {rStar : ℝ} (hrStar : 0 < rStar)
    (hmin : IsMinOn (poissonMeanService μS μOn) (Ioi 0) rStar) :
    serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0 :=
  poissonMeanService_crit_eq_zero hS0 hrStar (hmin.isLocalMin (isOpen_Ioi.mem_nhds hrStar))

/-! ### 2. Universal Variability Relation and Queue Length at Criticality -/

private lemma ae_nonneg_of_Iio_zero'' {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ not_le.mp hx) hμ

private lemma serviceMean_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    0 ≤ serviceMean μ := by
  rw [serviceMean_def]
  exact integral_nonneg_of_ae (ae_nonneg_of_Iio_zero'' hμ)

private lemma serviceMean_sq_mul_serviceCVSq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (h2 : MemLp id 2 μ) :
    (serviceMean μ) ^ 2 * serviceCVSq μ = serviceVariance μ := by
  by_cases hm : serviceMean μ = 0
  · have hno_pos : ¬ (0 < serviceMean μ) := by linarith
    have hIoi0 : ¬ (0 < μ (Ioi 0)) := fun hpos ↦
      hno_pos (by
        rw [serviceMean_def, integral_pos_iff_support_of_nonneg_ae
          (ae_nonneg_of_Iio_zero'' h0)
          (memLp_one_iff_integrable.mp (h2.mono_exponent one_le_two))]
        have hsub : Ioi (0 : ℝ) ⊆ Function.support id := fun x hx ↦ ne_of_gt hx
        exact lt_of_lt_of_le hpos (measure_mono hsub))
    have hnull_Ioi : μ (Ioi 0) = 0 := le_antisymm (not_lt.mp hIoi0) (by positivity)
    have hae_zero : id =ᵐ[μ] (0 : ℝ → ℝ) := by
      have hae_le : ∀ᵐ x ∂μ, x ≤ 0 := by
        rw [ae_iff]
        exact measure_mono_null (fun x hx ↦ not_le.mp hx) hnull_Ioi
      filter_upwards [hae_le, ae_nonneg_of_Iio_zero'' h0] with x h1 h2'
      exact le_antisymm h1 h2'
    have hvar0 : serviceVariance μ = 0 := by
      rw [serviceVariance_def, variance_congr hae_zero, variance_zero]
    simp [hm, hvar0]
  · rw [serviceCVSq_def]
    field_simp [hm]

/-- Strict positivity $\langle S_r \rangle > 0$ at any rate $r > 0$ when
$\langle S_{on} \rangle \ge 0$ and either $\langle S_{on} \rangle > 0$ or
$\Pr(S > 0) > 0$. -/
theorem poissonMeanService_pos {μS μOn : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) {r : ℝ} (hr : 0 < r)
    (hOn_nn : 0 ≤ serviceMean μOn)
    (hpos : 0 < serviceMean μOn ∨ 0 < μS (Ioi 0)) :
    0 < poissonMeanService μS μOn r := by
  rw [poissonMeanService_def]
  obtain ⟨hlap_pos, hlap_le⟩ := serviceLaplace_pos_of_Iio_zero hS0 hr.le
  refine div_pos ?_ (mul_pos hr hlap_pos)
  rcases hpos with hOn_pos | hS_pos
  · have h1 : 0 ≤ 1 - serviceLaplace μS r := sub_nonneg.mpr hlap_le
    have h2 : 0 < r * serviceMean μOn := mul_pos hr hOn_pos
    linarith
  · have hlt : serviceLaplace μS r < 1 := serviceLaplace_lt_one_of_pos hS0 hS_pos hr
    have h1 : 0 < 1 - serviceLaplace μS r := sub_pos.mpr hlt
    have h2 : 0 ≤ r * serviceMean μOn := mul_nonneg hr.le hOn_nn
    linarith

private lemma serviceCVSq_poisson_of_crit_core {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hmean : poissonMeanService μS μOn rStar ≠ 0)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0) :
    serviceCVSq (poissonResetServiceLaw μS μOn rStar) =
      1 + (serviceMean μOn) ^ 2 /
        (serviceLaplace μS rStar * (poissonMeanService μS μOn rStar) ^ 2) *
        (serviceCVSq μOn - 1) := by
  rw [serviceCVSq_poissonResetServiceLaw hS0 hS2 hOn2 hrStar hmean,
    poissonSecondMomentService_def, poissonMeanService_def]
  have hlap_pos : 0 < serviceLaplace μS rStar := (serviceLaplace_pos_of_Iio_zero hS0 hrStar.le).1
  have hlap_ne : serviceLaplace μS rStar ≠ 0 := hlap_pos.ne'
  have hr_ne : rStar ≠ 0 := hrStar.ne'
  have hnum_ne : 1 - serviceLaplace μS rStar + rStar * serviceMean μOn ≠ 0 := by
    intro h0
    apply hmean
    rw [poissonMeanService_def, h0, zero_div]
  have hderiv_rel :
      2 * rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) =
        2 * (serviceLaplace μS rStar * (serviceLaplace μS rStar - 1)) := by
    linarith
  have hOn_sq : serviceSecondMoment μOn =
      (serviceMean μOn) ^ 2 * serviceCVSq μOn + (serviceMean μOn) ^ 2 := by
    have hv := serviceVariance_eq_sub_sq hOn2
    have hvc := serviceMean_sq_mul_serviceCVSq hOn0 hOn2
    linarith
  have hr2 : rStar ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  have hl2 : (serviceLaplace μS rStar) ^ 2 ≠ 0 := pow_ne_zero 2 hlap_ne
  have hnum2 : (1 - serviceLaplace μS rStar + rStar * serviceMean μOn) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hnum_ne
  rw [hderiv_rel, hOn_sq]
  field_simp [hr_ne, hr2, hlap_ne, hl2, hnum_ne, hnum2]
  ring

/-- Universal squared coefficient of variation relation at a critical resetting
rate $r^* > 0$:
$CV_{r^*}^2 = 1 + \frac{\langle S_{on} \rangle^2}{\widetilde{S}(r^*) \langle S_{r^*} \rangle^2}
(CV_{on}^2 - 1)$. -/
theorem serviceCVSq_poisson_of_crit {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn) {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0) :
    serviceCVSq (poissonResetServiceLaw μS μOn rStar) =
      1 + (serviceMean μOn) ^ 2 /
        (serviceLaplace μS rStar * (poissonMeanService μS μOn rStar) ^ 2) *
        (serviceCVSq μOn - 1) := by
  have hmean : poissonMeanService μS μOn rStar ≠ 0 :=
    (poissonMeanService_pos hS0 hrStar hOn_pos.le (Or.inl hOn_pos)).ne'
  exact serviceCVSq_poisson_of_crit_core hS0 hOn0 hS2 hOn2 hrStar hmean hcrit

/-- Universal coefficient of variation relation in square-root form at a
critical resetting rate $r^* > 0$. -/
theorem serviceCV_poisson_of_crit {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn) {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0) :
    Real.sqrt (serviceCVSq (poissonResetServiceLaw μS μOn rStar)) =
      Real.sqrt (1 + (serviceMean μOn) ^ 2 /
        (serviceLaplace μS rStar * (poissonMeanService μS μOn rStar) ^ 2) *
        (serviceCVSq μOn - 1)) := by
  rw [serviceCVSq_poisson_of_crit hS0 hOn0 hS2 hOn2 hOn_pos hrStar hcrit]

/-- Pollaczek–Khinchin mean queue length at a critical resetting rate $r^* > 0$:
$\langle N_{r^*} \rangle = \frac{\rho_{r^*}}{1 - \rho_{r^*}} +
\frac{\lambda^2}{2(1 - \rho_{r^*})} \frac{\langle S_{on} \rangle^2}{\widetilde{S}(r^*)}
(CV_{on}^2 - 1)$. -/
theorem poissonMeanQueueLength_of_crit {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn) {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn rStar) < 1) :
    let rhoStar := mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn rStar)
    poissonMeanQueueLength lam μS μOn rStar =
      rhoStar / (1 - rhoStar) +
        lam ^ 2 / (2 * (1 - rhoStar)) *
          ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) := by
  intro rhoStar
  have _ : IsProbabilityMeasure (poissonResetServiceLaw μS μOn rStar) :=
    isProbabilityMeasure_poissonResetServiceLaw hS0 hrStar
  have hmean_pos : 0 < poissonMeanService μS μOn rStar :=
    poissonMeanService_pos hS0 hrStar hOn_pos.le (Or.inl hOn_pos)
  have hmean_SR : serviceMean (poissonResetServiceLaw μS μOn rStar) ≠ 0 := by
    rw [serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hrStar]
    exact hmean_pos.ne'
  have hrho_eq : rhoStar = lam * poissonMeanService μS μOn rStar :=
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hrStar lam
  rw [poissonMeanQueueLength_def,
    mg1MeanQueueLength_eq_pk (memLp_two_poissonResetServiceLaw hS0 hS2 hOn2 hrStar)
      hmean_SR hlam hrho,
    serviceCVSq_poisson_of_crit hS0 hOn0 hS2 hOn2 hOn_pos hrStar hcrit]
  have h1m : 1 - rhoStar ≠ 0 := sub_ne_zero.mpr hrho.ne'
  have hlap_ne : serviceLaplace μS rStar ≠ 0 := (serviceLaplace_pos_of_Iio_zero hS0 hrStar.le).1.ne'
  have hm_ne : poissonMeanService μS μOn rStar ≠ 0 := hmean_pos.ne'
  have hm2_ne : (poissonMeanService μS μOn rStar) ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  change rhoStar / (1 - rhoStar) + rhoStar ^ 2 / (2 * (1 - rhoStar)) *
      (1 + (serviceMean μOn) ^ 2 /
        (serviceLaplace μS rStar * (poissonMeanService μS μOn rStar) ^ 2) *
        (serviceCVSq μOn - 1) - 1) =
    rhoStar / (1 - rhoStar) +
      lam ^ 2 / (2 * (1 - rhoStar)) *
        ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1)
  rw [hrho_eq]
  rw [hrho_eq] at h1m
  field_simp [h1m, hlap_ne, hm_ne, hm2_ne]
  ring

/-! ### 3. Resetting-Induced Efficiency Criterion and Global Minimizer Existence -/

/-- Algebraic equivalence (`\label{cvu_cond}` and Appendix C `\label{cvu_crt}`):
$CV_S^2 > 1 + \frac{2\langle S_{on} \rangle}{\langle S \rangle} \iff
CV_u^2 > 1 + \left(\frac{\langle S_{on} \rangle}{\langle S_u \rangle}\right)^2 (CV_{on}^2 - 1)$. -/
theorem efficiency_criterion_iff {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hOn0 : μOn (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hS_pos : 0 < serviceMean μS) (hOn_nn : 0 ≤ serviceMean μOn) :
    serviceCVSq μS > 1 + 2 * serviceMean μOn / serviceMean μS ↔
      serviceCVSq (underlyingServiceLaw μS μOn) >
        1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
          (serviceCVSq μOn - 1) := by
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  have hSu_mean : serviceMean (underlyingServiceLaw μS μOn) = serviceMean μS + serviceMean μOn :=
    serviceMean_underlyingServiceLaw hS1 hOn1
  have hSu_pos : 0 < serviceMean (underlyingServiceLaw μS μOn) := by linarith
  have hSu2_pos : 0 < (serviceMean (underlyingServiceLaw μS μOn)) ^ 2 := sq_pos_of_pos hSu_pos
  have hS2_pos : 0 < (serviceMean μS) ^ 2 := sq_pos_of_pos hS_pos
  have hOn_rel : (serviceMean μOn) ^ 2 * serviceCVSq μOn = serviceVariance μOn :=
    serviceMean_sq_mul_serviceCVSq hOn0 hOn2
  rw [serviceCVSq_underlyingServiceLaw hS2 hOn2, serviceCVSq_def]
  have hiff1 :
      serviceVariance μS / (serviceMean μS) ^ 2 > 1 + 2 * serviceMean μOn / serviceMean μS ↔
        serviceVariance μS > (serviceMean μS) ^ 2 + 2 * serviceMean μS * serviceMean μOn := by
    rw [gt_iff_lt, gt_iff_lt, lt_div_iff₀ hS2_pos]
    constructor <;> intro h
    · have hmul : (1 + 2 * serviceMean μOn / serviceMean μS) * (serviceMean μS) ^ 2 =
          (serviceMean μS) ^ 2 + 2 * serviceMean μS * serviceMean μOn := by
        field_simp [hS_pos.ne']
      linarith
    · have hmul : (1 + 2 * serviceMean μOn / serviceMean μS) * (serviceMean μS) ^ 2 =
          (serviceMean μS) ^ 2 + 2 * serviceMean μS * serviceMean μOn := by
        field_simp [hS_pos.ne']
      linarith
  have hiff2 :
      (serviceVariance μS + serviceVariance μOn) / (serviceMean (underlyingServiceLaw μS μOn)) ^ 2 >
        1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
          (serviceCVSq μOn - 1) ↔
        serviceVariance μS > (serviceMean μS) ^ 2 + 2 * serviceMean μS * serviceMean μOn := by
    rw [gt_iff_lt, gt_iff_lt, lt_div_iff₀ hSu2_pos]
    have hmul :
        (1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
          (serviceCVSq μOn - 1)) * (serviceMean (underlyingServiceLaw μS μOn)) ^ 2 =
        (serviceMean μS) ^ 2 + 2 * serviceMean μS * serviceMean μOn + serviceVariance μOn := by
      have hSu_ne : serviceMean (underlyingServiceLaw μS μOn) ≠ 0 := hSu_pos.ne'
      have hSu2_ne : (serviceMean (underlyingServiceLaw μS μOn)) ^ 2 ≠ 0 := hSu2_pos.ne'
      calc (1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
              (serviceCVSq μOn - 1)) * (serviceMean (underlyingServiceLaw μS μOn)) ^ 2
          = (serviceMean (underlyingServiceLaw μS μOn)) ^ 2 +
              (serviceMean μOn) ^ 2 * serviceCVSq μOn - (serviceMean μOn) ^ 2 := by
            field_simp [hSu_ne, hSu2_ne]
            ring
        _ = (serviceMean μS + serviceMean μOn) ^ 2 + serviceVariance μOn -
              (serviceMean μOn) ^ 2 := by
            rw [hSu_mean, hOn_rel]
        _ = (serviceMean μS) ^ 2 + 2 * serviceMean μS * serviceMean μOn + serviceVariance μOn := by
            ring
    rw [hmul]
    constructor <;> intro h <;> linarith
  exact hiff1.trans hiff2.symm

/-- Right-hand limit $\lim_{r \to 0^+} \langle S_r \rangle = \langle S_u \rangle$ for any $L^1$
nonnegative service-time distribution $\mu_S$. -/
theorem tendsto_poissonMeanService_nhdsGT_zero {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS1 : Integrable id μS) (hOn1 : Integrable id μOn) :
    Tendsto (poissonMeanService μS μOn) (𝓝[>] 0)
      (𝓝 (serviceMean (underlyingServiceLaw μS μOn))) := by
  have h1 := tendsto_one_sub_serviceLaplace_div hS0 hS1
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlap1 : Tendsto (serviceLaplace μS) (𝓝[>] 0) (𝓝 1) := by
    have hmul := hid.mul h1
    rw [zero_mul] at hmul
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    field_simp [hr.ne']
    ring
  have hnum : Tendsto (fun r : ℝ ↦ (1 - serviceLaplace μS r) / r + serviceMean μOn)
      (𝓝[>] 0) (𝓝 (serviceMean μS + serviceMean μOn)) :=
    h1.add tendsto_const_nhds
  have hdiv := hnum.div hlap1 one_ne_zero
  rw [div_one, ← serviceMean_underlyingServiceLaw hS1 hOn1] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  dsimp only [Pi.div_apply]
  rw [poissonMeanService_def]
  field_simp [hr.ne']

/-- Right-hand derivative of $\langle S_r \rangle$ at $r = 0^+$ (Appendix C):
$\lim_{r \to 0^+} \frac{\langle S_r \rangle - \langle S_u \rangle}{r} =
\frac{\langle S \rangle^2}{2}\left(1 + \frac{2\langle S_{on} \rangle}{\langle S \rangle} -
CV_S^2\right)$. -/
theorem tendsto_poissonMeanService_sub_underlying_div {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn1 : Integrable id μOn)
    (hS_pos : 0 < serviceMean μS) :
    Tendsto
      (fun r ↦ (poissonMeanService μS μOn r - serviceMean (underlyingServiceLaw μS μOn)) / r)
      (𝓝[>] 0)
      (𝓝 ((serviceMean μS) ^ 2 *
        (1 + 2 * serviceMean μOn / serviceMean μS - serviceCVSq μS) / 2)) := by
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have h1 := tendsto_one_sub_serviceLaplace_div hS0 hS1
  have h2 := tendsto_serviceLaplace_taylor2 hS0 hS2
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlap1 : Tendsto (serviceLaplace μS) (𝓝[>] 0) (𝓝 1) := by
    have hmul := hid.mul h1
    rw [zero_mul] at hmul
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    field_simp [hr.ne']
    ring
  have hnum : Tendsto (fun r : ℝ ↦
      -((serviceLaplace μS r - 1 + r * serviceMean μS) / r ^ 2) +
        (serviceMean μS + serviceMean μOn) * ((1 - serviceLaplace μS r) / r))
      (𝓝[>] 0)
      (𝓝 (-(serviceSecondMoment μS / 2) +
        (serviceMean μS + serviceMean μOn) * serviceMean μS)) :=
    h2.neg.add (tendsto_const_nhds.mul h1)
  have hdiv := hnum.div hlap1 one_ne_zero
  rw [div_one] at hdiv
  have hlim_eq :
      -(serviceSecondMoment μS / 2) + (serviceMean μS + serviceMean μOn) * serviceMean μS =
        (serviceMean μS) ^ 2 *
          (1 + 2 * serviceMean μOn / serviceMean μS - serviceCVSq μS) / 2 := by
    have hS2_eq : serviceSecondMoment μS =
        (serviceMean μS) ^ 2 * (serviceCVSq μS + 1) := by
      have hcv := serviceCVSq_eq_sub_one hS2 hS_pos.ne'
      have hS2_ne : (serviceMean μS) ^ 2 ≠ 0 := pow_ne_zero 2 hS_pos.ne'
      field_simp [hS_pos.ne', hS2_ne] at hcv
      linarith
    rw [hS2_eq]
    field_simp [hS_pos.ne']
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  dsimp only [Pi.div_apply]
  rw [poissonMeanService_def, serviceMean_underlyingServiceLaw hS1 hOn1]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hlap_ne : serviceLaplace μS r ≠ 0 := (serviceLaplace_pos_of_Iio_zero hS0 hr.le).1.ne'
  field_simp [hr.ne', hr2, hlap_ne]
  ring

/-- Under the resetting-induced efficiency criterion, there exists a positive
resetting rate $r > 0$ with $\langle S_r \rangle < \langle S_u \rangle$. -/
theorem exists_poissonMeanService_lt_underlying {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hS_pos : 0 < serviceMean μS) (hOn_nn : 0 ≤ serviceMean μOn)
    (heff : serviceCVSq (underlyingServiceLaw μS μOn) >
      1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
        (serviceCVSq μOn - 1)) :
    ∃ r > 0, poissonMeanService μS μOn r < serviceMean (underlyingServiceLaw μS μOn) := by
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  have hcrit_S := (efficiency_criterion_iff hOn0 hS2 hOn2 hS_pos hOn_nn).mpr heff
  have hlim_neg :
      (serviceMean μS) ^ 2 *
        (1 + 2 * serviceMean μOn / serviceMean μS - serviceCVSq μS) / 2 < 0 := by
    have hsub_neg : 1 + 2 * serviceMean μOn / serviceMean μS - serviceCVSq μS < 0 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hS_pos) hsub_neg) two_pos
  have htend := tendsto_poissonMeanService_sub_underlying_div hS0 hS2 hOn1 hS_pos
  have hev_neg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (poissonMeanService μS μOn r - serviceMean (underlyingServiceLaw μS μOn)) / r < 0 :=
    (tendsto_order.mp htend).2 0 hlim_neg
  have hself : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hboth : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi (0 : ℝ) ∧
      (poissonMeanService μS μOn r - serviceMean (underlyingServiceLaw μS μOn)) / r < 0 :=
    hself.and hev_neg
  obtain ⟨r, hr_pos, hr_neg⟩ := hboth.exists
  refine ⟨r, hr_pos, ?_⟩
  by_contra hle
  push Not at hle
  have hnn : 0 ≤
      (poissonMeanService μS μOn r - serviceMean (underlyingServiceLaw μS μOn)) / r :=
    div_nonneg (sub_nonneg.mpr hle) (le_of_lt hr_pos)
  linarith

/-- If $\mu$ is supported on $[0, \infty)$ with no atom at $0$ ($\mu(\{0\}) = 0$), then
$\lim_{r \to \infty} \widetilde{Z}(r) = 0$. -/
theorem tendsto_serviceLaplace_atTop_of_singleton_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (h0 : μ {0} = 0) :
    Tendsto (serviceLaplace μ) atTop (𝓝 0) := by
  have hfn : serviceLaplace μ = fun r : ℝ ↦ ∫ x, Real.exp (-(r * x)) ∂μ := by
    ext r; exact serviceLaplace_apply μ r
  rw [hfn]
  have hzero_int : (0 : ℝ) = ∫ _, (0 : ℝ) ∂μ := by simp
  rw [hzero_int]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (Eventually.of_forall fun r ↦ by fun_prop) ?_ (integrable_const 1) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    filter_upwards [ae_nonneg_of_Iio_zero'' hμ] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hx))
  · have hae_pos : ∀ᵐ x ∂μ, 0 < x := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ (0 < x)} ⊆ Iio 0 ∪ {0} := by
        intro x hx
        rcases lt_trichotomy x 0 with h | rfl | h
        · exact Or.inl h
        · exact Or.inr rfl
        · exact False.elim (hx h)
      exact measure_mono_null hsub (measure_union_null hμ h0)
    filter_upwards [hae_pos] with x hx
    have hmul : Tendsto (fun r : ℝ ↦ r * x) atTop atTop :=
      tendsto_id.atTop_mul_const hx
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)

/-- When $\mu_S(\{0\}) = 0$ and $\langle S_{on} \rangle > 0$, $\langle S_r \rangle \to +\infty$
as $r \to +\infty$. -/
theorem tendsto_poissonMeanService_atTop_of_mean_pos {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] (hS0 : μS (Iio 0) = 0) (hzero : μS {0} = 0)
    (hOn_pos : 0 < serviceMean μOn) :
    Tendsto (poissonMeanService μS μOn) atTop atTop := by
  have hlap0 := tendsto_serviceLaplace_atTop_of_singleton_zero hS0 hzero
  have hlap_gt : Tendsto (serviceLaplace μS) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlap0, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (serviceLaplace_pos_of_Iio_zero hS0 hr).1
  have hdiv : Tendsto (fun r : ℝ ↦ serviceMean μOn * (serviceLaplace μS r)⁻¹) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hOn_pos (tendsto_inv_nhdsGT_zero.comp hlap_gt)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := by linarith
  obtain ⟨hlap_pos, hlap_le⟩ := serviceLaplace_pos_of_Iio_zero hS0 hr_pos.le
  rw [poissonMeanService_def]
  have hdecomp :
      (1 - serviceLaplace μS r + r * serviceMean μOn) / (r * serviceLaplace μS r) =
        (1 - serviceLaplace μS r) / (r * serviceLaplace μS r) +
          serviceMean μOn * (serviceLaplace μS r)⁻¹ := by
    field_simp [hr_pos.ne', hlap_pos.ne']
  rw [hdecomp]
  have hnonneg : 0 ≤ (1 - serviceLaplace μS r) / (r * serviceLaplace μS r) :=
    div_nonneg (sub_nonneg.mpr hlap_le) (mul_nonneg hr_pos.le hlap_pos.le)
  linarith

/-- When $\widetilde{S}(r) \to 0$ and $r \widetilde{S}(r) \to 0$ as $r \to \infty$ (covering zero
overhead $\langle S_{on} \rangle = 0$ whenever $\widetilde{S}(r) = o(r^{-1})$),
$\langle S_r \rangle \to +\infty$ as $r \to +\infty$. -/
theorem tendsto_poissonMeanService_atTop_of_tendsto_mul_zero {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] (hS0 : μS (Iio 0) = 0) (hOn_nn : 0 ≤ serviceMean μOn)
    (hlap0 : Tendsto (serviceLaplace μS) atTop (𝓝 0))
    (hmul0 : Tendsto (fun r ↦ r * serviceLaplace μS r) atTop (𝓝 0)) :
    Tendsto (poissonMeanService μS μOn) atTop atTop := by
  have hmul_gt : Tendsto (fun r ↦ r * serviceLaplace μS r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hmul0, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := by linarith
    exact mul_pos hr_pos (serviceLaplace_pos_of_Iio_zero hS0 hr_pos.le).1
  have hdiv : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * (r * serviceLaplace μS r)⁻¹) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hmul_gt)
  have hev_half : ∀ᶠ r : ℝ in atTop, 1 / 2 ≤ 1 - serviceLaplace μS r := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlap0
    rw [sub_zero] at hsub
    exact ((tendsto_order.mp hsub).1 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_half] with r hr hhalf
  have hr_pos : 0 < r := by linarith
  have hlap_pos : 0 < serviceLaplace μS r := (serviceLaplace_pos_of_Iio_zero hS0 hr_pos.le).1
  rw [poissonMeanService_def]
  have hdecomp :
      (1 - serviceLaplace μS r + r * serviceMean μOn) / (r * serviceLaplace μS r) =
        (1 - serviceLaplace μS r) * (r * serviceLaplace μS r)⁻¹ +
          serviceMean μOn / serviceLaplace μS r := by
    field_simp [hr_pos.ne', hlap_pos.ne']
  rw [hdecomp]
  have h1 : (1 / 2 : ℝ) * (r * serviceLaplace μS r)⁻¹ ≤
      (1 - serviceLaplace μS r) * (r * serviceLaplace μS r)⁻¹ :=
    mul_le_mul_of_nonneg_right hhalf (inv_nonneg.mpr (mul_nonneg hr_pos.le hlap_pos.le))
  have h2 : 0 ≤ serviceMean μOn / serviceLaplace μS r := div_nonneg hOn_nn hlap_pos.le
  linarith

/-- Global minimizer existence on $(0, \infty)$: whenever the efficiency criterion
(`\label{cvu_cond}` / `\label{cvu_crt}`) holds and $\langle S_r \rangle \to +\infty$ as
$r \to +\infty$, there exists $r^* > 0$ globally minimizing $\langle S_r \rangle$ on $(0, \infty)$
with $\langle S_{r^*} \rangle < \langle S_u \rangle$ and satisfying the first-order optimality
condition. -/
theorem exists_globalMin_poissonMeanService {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hS_pos : 0 < serviceMean μS) (hOn_nn : 0 ≤ serviceMean μOn)
    (hatTop : Tendsto (poissonMeanService μS μOn) atTop atTop)
    (heff : serviceCVSq (underlyingServiceLaw μS μOn) >
      1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
        (serviceCVSq μOn - 1)) :
    ∃ rStar > 0,
      IsMinOn (poissonMeanService μS μOn) (Ioi 0) rStar ∧
      poissonMeanService μS μOn rStar < serviceMean (underlyingServiceLaw μS μOn) ∧
      (serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
        rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0) := by
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ :=
    exists_poissonMeanService_lt_underlying hS0 hOn0 hS2 hOn2 hS_pos hOn_nn heff
  set su := serviceMean (underlyingServiceLaw μS μOn)
  set mid := (poissonMeanService μS μOn r₀ + su) / 2
  have hmid_gt : poissonMeanService μS μOn r₀ < mid := by dsimp only [mid]; linarith
  have hmid_lt : mid < su := by dsimp only [mid]; linarith
  have h0_lim := tendsto_poissonMeanService_nhdsGT_zero hS0 hS1 hOn1
  have hev_zero : ∀ᶠ r : ℝ in 𝓝[>] 0, mid < poissonMeanService μS μOn r :=
    (tendsto_order.mp h0_lim).1 mid hmid_lt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_zero
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev_zero
  set a := min (r₀ / 2) (δ / 2)
  have ha_pos : 0 < a := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
  have ha_lt_r₀ : a < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  have ha_lt_δ : a < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hleft : ∀ r : ℝ, 0 < r → r < a →
      poissonMeanService μS μOn r₀ ≤ poissonMeanService μS μOn r := by
    intro r hr_pos hr_lt
    have hdist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact hr_lt.trans ha_lt_δ
    exact (hmid_gt.trans (hδ_ball hdist hr_pos)).le
  have hev_top : ∀ᶠ r : ℝ in atTop, poissonMeanService μS μOn r₀ ≤ poissonMeanService μS μOn r :=
    tendsto_atTop.mp hatTop (poissonMeanService μS μOn r₀)
  rw [eventually_atTop] at hev_top
  obtain ⟨B, hB⟩ := hev_top
  set b := max (r₀ + 1) B
  have hr₀_lt_b : r₀ < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hright : ∀ r : ℝ, b < r → poissonMeanService μS μOn r₀ ≤ poissonMeanService μS μOn r := by
    intro r hr_gt
    exact hB r ((le_max_right (r₀ + 1) B).trans hr_gt.le)
  have hcont_Icc : ContinuousOn (poissonMeanService μS μOn) (Icc a b) :=
    (continuousOn_poissonMeanService hS0).mono (fun x hx ↦ lt_of_lt_of_le ha_pos hx.1)
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨r₀, ⟨ha_lt_r₀.le, hr₀_lt_b.le⟩⟩ hcont_Icc
  have hrStar_pos : 0 < rStar := lt_of_lt_of_le ha_pos hrStar_mem.1
  have hrStar_le_r₀ : poissonMeanService μS μOn rStar ≤ poissonMeanService μS μOn r₀ :=
    hrStar_min ⟨ha_lt_r₀.le, hr₀_lt_b.le⟩
  have hmin_Ioi : IsMinOn (poissonMeanService μS μOn) (Ioi 0) rStar := by
    intro r hr
    by_cases hlt_a : r < a
    · exact hrStar_le_r₀.trans (hleft r hr hlt_a)
    · push Not at hlt_a
      by_cases hle_b : r ≤ b
      · exact hrStar_min ⟨hlt_a, hle_b⟩
      · push Not at hle_b
        exact hrStar_le_r₀.trans (hright r hle_b)
  exact ⟨rStar, hrStar_pos, hmin_Ioi, hrStar_le_r₀.trans_lt hr₀_lt,
    poissonMeanService_crit_of_isMinOn hS0 hrStar_pos hmin_Ioi⟩

/-- Global minimizer existence on $(0, \infty)$ under the efficiency criterion whenever $\mu_S$
has no atom at $0$ ($\mu_S(\{0\}) = 0$) and $\langle S_{on} \rangle > 0$. -/
theorem exists_globalMin_poissonMeanService_of_singleton_zero {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0) (hzero : μS {0} = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hS_pos : 0 < serviceMean μS) (hOn_pos : 0 < serviceMean μOn)
    (heff : serviceCVSq (underlyingServiceLaw μS μOn) >
      1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
        (serviceCVSq μOn - 1)) :
    ∃ rStar > 0,
      IsMinOn (poissonMeanService μS μOn) (Ioi 0) rStar ∧
      poissonMeanService μS μOn rStar < serviceMean (underlyingServiceLaw μS μOn) ∧
      (serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
        rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0) :=
  exists_globalMin_poissonMeanService hS0 hOn0 hS2 hOn2 hS_pos hOn_pos.le
    (tendsto_poissonMeanService_atTop_of_mean_pos hS0 hzero hOn_pos) heff

/-! ### 4. Subsections 5.1–5.4 and Appendix C Overhead Variability Regimes -/

/-- Subsection 5.1 specialization ($S_{on} = 0$, $\mu_{On} = \delta_0$) of the mean service time:
$\langle S_r \rangle = \frac{1 - \widetilde{S}(r)}{r \widetilde{S}(r)}$. -/
theorem poissonMeanService_dirac_zero (μS : Measure ℝ) (r : ℝ) :
    poissonMeanService μS (Measure.dirac 0) r =
      (1 - serviceLaplace μS r) / (r * serviceLaplace μS r) := by
  rw [poissonMeanService_def, serviceMean_def, integral_dirac]
  simp

/-- Subsection 5.1 specialization ($S_{on} = 0$, $\mu_{On} = \delta_0$) of the second moment:
$\langle S_r^2 \rangle = \frac{2 r \frac{d\widetilde{S}(r)}{dr} - 2\widetilde{S}(r) + 2}
{r^2 \widetilde{S}(r)^2}$. -/
theorem poissonSecondMomentService_dirac_zero (μS : Measure ℝ) (r : ℝ) :
    poissonSecondMomentService μS (Measure.dirac 0) r =
      (2 * r * deriv (serviceLaplace μS) r - 2 * serviceLaplace μS r + 2) /
        (r ^ 2 * (serviceLaplace μS r) ^ 2) := by
  rw [poissonSecondMomentService_def, serviceMean_def, serviceSecondMoment_def,
    integral_dirac, integral_dirac]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- Subsection 5.1: without overhead ($\mu_{On} = \delta_0$), the squared coefficient of variation
at any critical resetting rate $r^* > 0$ equals unity ($CV_{r^*}^2 = 1$). -/
theorem serviceCVSq_poisson_dirac_zero_of_crit {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hS_pos : 0 < serviceMean μS)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar *
        (1 + rStar * serviceMean (Measure.dirac 0)) = 0) :
    serviceCVSq (poissonResetServiceLaw μS (Measure.dirac 0) rStar) = 1 := by
  have hIoi : 0 < μS (Ioi 0) := pos_Ioi_zero_of_mean_pos hS0 hS_pos
  have hmean0 : serviceMean (Measure.dirac (0 : ℝ)) = 0 := by
    rw [serviceMean_def, integral_dirac]
  have hmean_pos : 0 < poissonMeanService μS (Measure.dirac 0) rStar :=
    poissonMeanService_pos hS0 hrStar hmean0.ge (Or.inr hIoi)
  have hOn0 : (Measure.dirac (0 : ℝ)) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hOn2 : MemLp id 2 (Measure.dirac (0 : ℝ)) := memLp_dirac (by norm_num)
  rw [serviceCVSq_poisson_of_crit_core hS0 hOn0 hS2 hOn2 hrStar hmean_pos.ne' hcrit, hmean0]
  simp

/-- Subsection 5.1: without overhead ($\mu_{On} = \delta_0$), at a critical rate $r^* > 0$ with
$\langle S_{r^*} \rangle < \langle S \rangle$ and $CV_S^2 > 1$, the stationary queue length reduces
to the $M/M/1$ expression $\rho_{r^*} / (1 - \rho_{r^*})$ and strictly improves upon the unreset
$M/G/1$ queue length $\langle N \rangle$. -/
theorem poissonMeanQueueLength_dirac_zero_of_crit {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hS_pos : 0 < serviceMean μS)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar *
        (1 + rStar * serviceMean (Measure.dirac 0)) = 0)
    (hopt : poissonMeanService μS (Measure.dirac 0) rStar < serviceMean μS)
    {lam : ℝ} (hlam : 0 < lam) (hrho : mg1TrafficIntensity lam μS < 1)
    (hcv : 1 < serviceCVSq μS) :
    let rhoStar := mg1TrafficIntensity lam (poissonResetServiceLaw μS (Measure.dirac 0) rStar)
    poissonMeanQueueLength lam μS (Measure.dirac 0) rStar = rhoStar / (1 - rhoStar) ∧
      poissonMeanQueueLength lam μS (Measure.dirac 0) rStar < mg1MeanQueueLength lam μS := by
  intro rhoStar
  have _ : IsProbabilityMeasure (poissonResetServiceLaw μS (Measure.dirac 0) rStar) :=
    isProbabilityMeasure_poissonResetServiceLaw hS0 hrStar
  have hOn2 : MemLp id 2 (Measure.dirac (0 : ℝ)) := memLp_dirac (by norm_num)
  have hIoi : 0 < μS (Ioi 0) := pos_Ioi_zero_of_mean_pos hS0 hS_pos
  have hmean0 : serviceMean (Measure.dirac (0 : ℝ)) = 0 := by
    rw [serviceMean_def, integral_dirac]
  have hmean_pos : 0 < poissonMeanService μS (Measure.dirac 0) rStar :=
    poissonMeanService_pos hS0 hrStar hmean0.ge (Or.inr hIoi)
  have hrhoStar_eq : rhoStar = lam * poissonMeanService μS (Measure.dirac 0) rStar :=
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hrStar lam
  have hrho_eq : mg1TrafficIntensity lam μS = lam * serviceMean μS := by
    rw [mg1TrafficIntensity_def, serviceMean_def]
  have hrhoStar_pos : 0 < rhoStar := by
    rw [hrhoStar_eq]; exact mul_pos hlam hmean_pos
  have hrhoStar_lt : rhoStar < mg1TrafficIntensity lam μS := by
    rw [hrhoStar_eq, hrho_eq]; exact mul_lt_mul_of_pos_left hopt hlam
  have hrhoStar_lt1 : rhoStar < 1 := hrhoStar_lt.trans hrho
  have hmean_SR : serviceMean (poissonResetServiceLaw μS (Measure.dirac 0) rStar) ≠ 0 := by
    rw [serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hrStar]
    exact hmean_pos.ne'
  have heq_mm1 :
      poissonMeanQueueLength lam μS (Measure.dirac 0) rStar = rhoStar / (1 - rhoStar) := by
    rw [poissonMeanQueueLength_def,
      mg1MeanQueueLength_eq_pk (memLp_two_poissonResetServiceLaw hS0 hS2 hOn2 hrStar)
        hmean_SR hlam hrhoStar_lt1,
      serviceCVSq_poisson_dirac_zero_of_crit hS0 hS2 hS_pos hrStar hcrit]
    change rhoStar / (1 - rhoStar) + rhoStar ^ 2 / (2 * (1 - rhoStar)) * (1 - 1) =
      rhoStar / (1 - rhoStar)
    ring
  refine ⟨heq_mm1, ?_⟩
  rw [heq_mm1]
  have h1m_star : 0 < 1 - rhoStar := sub_pos.mpr hrhoStar_lt1
  have h1m : 0 < 1 - mg1TrafficIntensity lam μS := sub_pos.mpr hrho
  have hmono : rhoStar / (1 - rhoStar) <
      mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) := by
    rw [div_lt_div_iff₀ h1m_star h1m]
    nlinarith
  have hrho_pos : 0 < mg1TrafficIntensity lam μS := hrhoStar_pos.trans hrhoStar_lt
  exact hmono.trans (mm1_lt_mg1MeanQueueLength_of_one_lt_cvSq hS2 hS_pos.ne' hlam hrho_pos hrho hcv)

private lemma memLp_two_underlyingServiceLaw {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn) :
    MemLp id 2 (underlyingServiceLaw μS μOn) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μS.prod μOn) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable.aestronglyMeasurable
  rw [underlyingServiceLaw_def, memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
  exact (hS2.comp_fst μOn).add (hOn2.comp_snd μS)

private lemma serviceMean_underlyingServiceLaw_pos {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn) :
    0 < serviceMean (underlyingServiceLaw μS μOn) := by
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id μOn := memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  rw [serviceMean_underlyingServiceLaw hS1 hOn1]
  have hS_nn : 0 ≤ serviceMean μS := serviceMean_nonneg_of_Iio_zero hS0
  linarith

private lemma mm1_le_mg1MeanQueueLength_underlying {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn)
    (hcv_u : 1 ≤ serviceCVSq (underlyingServiceLaw μS μOn))
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam (underlyingServiceLaw μS μOn) < 1) :
    let rho := mg1TrafficIntensity lam (underlyingServiceLaw μS μOn)
    rho / (1 - rho) ≤ mg1MeanQueueLength lam (underlyingServiceLaw μS μOn) := by
  intro rho
  have _ : IsProbabilityMeasure (underlyingServiceLaw μS μOn) :=
    isProbabilityMeasure_underlyingServiceLaw
  have hSu_pos := serviceMean_underlyingServiceLaw_pos hS0 hS2 hOn2 hOn_pos
  have hSu2 := memLp_two_underlyingServiceLaw hS2 hOn2
  rw [mg1MeanQueueLength_eq_pk hSu2 hSu_pos.ne' hlam hrho]
  have hcoef : 0 ≤ rho ^ 2 / (2 * (1 - rho)) := div_nonneg (sq_nonneg rho) (by linarith)
  have hnn : 0 ≤ rho ^ 2 / (2 * (1 - rho)) * (serviceCVSq (underlyingServiceLaw μS μOn) - 1) :=
    mul_nonneg hcoef (sub_nonneg.mpr hcv_u)
  change rho / (1 - rho) ≤
    rho / (1 - rho) + rho ^ 2 / (2 * (1 - rho)) * (serviceCVSq (underlyingServiceLaw μS μOn) - 1)
  linarith

/-- Subsection 5.2: when $CV_{on} < 1$, at any critical rate
$r^* > 0$ with $\langle S_{r^*} \rangle < \langle S_u \rangle$ and $CV_u^2 \ge 1$ (in particular
whenever $CV_u > 1$), the hierarchical strict inequality
$\langle N_{r^*}^I \rangle < \frac{\rho_{r^*}}{1 - \rho_{r^*}} < \frac{\rho}{1 - \rho} \le
\langle N \rangle$ holds. -/
theorem poissonMeanQueueLength_hierarchical_of_cvSq_lt_one {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn) (hcv_on : serviceCVSq μOn < 1)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0)
    (hopt : poissonMeanService μS μOn rStar < serviceMean (underlyingServiceLaw μS μOn))
    (hcv_u : 1 ≤ serviceCVSq (underlyingServiceLaw μS μOn))
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam (underlyingServiceLaw μS μOn) < 1) :
    let rhoStar := mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn rStar)
    let rho := mg1TrafficIntensity lam (underlyingServiceLaw μS μOn)
    poissonMeanQueueLength lam μS μOn rStar < rhoStar / (1 - rhoStar) ∧
      rhoStar / (1 - rhoStar) < rho / (1 - rho) ∧
      rho / (1 - rho) ≤ mg1MeanQueueLength lam (underlyingServiceLaw μS μOn) := by
  intro rhoStar rho
  have hmean_pos := poissonMeanService_pos hS0 hrStar hOn_pos.le (Or.inl hOn_pos)
  have hrhoStar_eq : rhoStar = lam * poissonMeanService μS μOn rStar :=
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hrStar lam
  have hrho_eq : rho = lam * serviceMean (underlyingServiceLaw μS μOn) := by
    dsimp only [rho]; rw [mg1TrafficIntensity_def, serviceMean_def]
  have hrhoStar_pos : 0 < rhoStar := by rw [hrhoStar_eq]; exact mul_pos hlam hmean_pos
  have hrhoStar_lt : rhoStar < rho := by
    rw [hrhoStar_eq, hrho_eq]; exact mul_lt_mul_of_pos_left hopt hlam
  have hrhoStar_lt1 : rhoStar < 1 := hrhoStar_lt.trans hrho
  have h1m_star : 0 < 1 - rhoStar := sub_pos.mpr hrhoStar_lt1
  have h1m : 0 < 1 - rho := sub_pos.mpr hrho
  have hlap_pos : 0 < serviceLaplace μS rStar := (serviceLaplace_pos_of_Iio_zero hS0 hrStar.le).1
  refine ⟨?_, ?_, mm1_le_mg1MeanQueueLength_underlying hS0 hS2 hOn2 hOn_pos hcv_u hlam hrho⟩
  · rw [poissonMeanQueueLength_of_crit hS0 hOn0 hS2 hOn2 hOn_pos hrStar hcrit hlam hrhoStar_lt1]
    have hcoef : 0 < lam ^ 2 / (2 * (1 - rhoStar)) *
        ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) :=
      mul_pos (div_pos (sq_pos_of_pos hlam) (by linarith))
        (div_pos (sq_pos_of_pos hOn_pos) hlap_pos)
    have hneg : lam ^ 2 / (2 * (1 - rhoStar)) *
        ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) < 0 :=
      mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hcv_on)
    change rhoStar / (1 - rhoStar) + lam ^ 2 / (2 * (1 - rhoStar)) *
        ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) <
      rhoStar / (1 - rhoStar)
    linarith
  · rw [div_lt_div_iff₀ h1m_star h1m]
    nlinarith

/-- Subsection 5.3: when $CV_{on} = 1$, at any critical rate
$r^* > 0$ with $\langle S_{r^*} \rangle \le \langle S_u \rangle$ and $CV_u^2 \ge 1$, the
hierarchical inequality
$\langle N_{r^*}^{II} \rangle = \frac{\rho_{r^*}}{1 - \rho_{r^*}} \le \frac{\rho}{1 - \rho} \le
\langle N \rangle$ holds. -/
theorem poissonMeanQueueLength_hierarchical_of_cvSq_eq_one {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn) (hcv_on : serviceCVSq μOn = 1)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0)
    (hopt : poissonMeanService μS μOn rStar ≤ serviceMean (underlyingServiceLaw μS μOn))
    (hcv_u : 1 ≤ serviceCVSq (underlyingServiceLaw μS μOn))
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam (underlyingServiceLaw μS μOn) < 1) :
    let rhoStar := mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn rStar)
    let rho := mg1TrafficIntensity lam (underlyingServiceLaw μS μOn)
    poissonMeanQueueLength lam μS μOn rStar = rhoStar / (1 - rhoStar) ∧
      rhoStar / (1 - rhoStar) ≤ rho / (1 - rho) ∧
      rho / (1 - rho) ≤ mg1MeanQueueLength lam (underlyingServiceLaw μS μOn) := by
  intro rhoStar rho
  have hrhoStar_eq : rhoStar = lam * poissonMeanService μS μOn rStar :=
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hrStar lam
  have hrho_eq : rho = lam * serviceMean (underlyingServiceLaw μS μOn) := by
    dsimp only [rho]; rw [mg1TrafficIntensity_def, serviceMean_def]
  have hrhoStar_le : rhoStar ≤ rho := by
    rw [hrhoStar_eq, hrho_eq]; exact mul_le_mul_of_nonneg_left hopt hlam.le
  have hrhoStar_lt1 : rhoStar < 1 := hrhoStar_le.trans_lt hrho
  have h1m_star : 0 < 1 - rhoStar := sub_pos.mpr hrhoStar_lt1
  have h1m : 0 < 1 - rho := sub_pos.mpr hrho
  refine ⟨?_, ?_, mm1_le_mg1MeanQueueLength_underlying hS0 hS2 hOn2 hOn_pos hcv_u hlam hrho⟩
  · rw [poissonMeanQueueLength_of_crit hS0 hOn0 hS2 hOn2 hOn_pos hrStar hcrit hlam hrhoStar_lt1,
      hcv_on]
    change rhoStar / (1 - rhoStar) + lam ^ 2 / (2 * (1 - rhoStar)) *
        ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (1 - 1) =
      rhoStar / (1 - rhoStar)
    ring
  · rw [div_le_div_iff₀ h1m_star h1m]
    nlinarith

/-- Subsection 5.4 and Appendix C:
when $CV_{on} > 1$, at any critical rate $r^* > 0$ with $\langle S_{r^*} \rangle < \langle S_u
\rangle$, the modified variability criterion
$CV_u^2 > 1 + \left(\frac{\langle S_{on} \rangle}{\langle S_u \rangle}\right)^2
\frac{1}{\widetilde{S}(r^*)}(CV_{on}^2 - 1)$
is sufficient to guarantee strict queue-length reduction $\langle N_{r^*}^{III} \rangle <
\langle N \rangle$. -/
theorem poissonMeanQueueLength_lt_underlying_of_cvSq_gt_one {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    (hOn_pos : 0 < serviceMean μOn) (hcv_on : 1 < serviceCVSq μOn)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hcrit : serviceLaplace μS rStar * (serviceLaplace μS rStar - 1) -
      rStar * deriv (serviceLaplace μS) rStar * (1 + rStar * serviceMean μOn) = 0)
    (hopt : poissonMeanService μS μOn rStar < serviceMean (underlyingServiceLaw μS μOn))
    (hcv_cond : serviceCVSq (underlyingServiceLaw μS μOn) >
      1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
        (1 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1))
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam (underlyingServiceLaw μS μOn) < 1) :
    poissonMeanQueueLength lam μS μOn rStar <
      mg1MeanQueueLength lam (underlyingServiceLaw μS μOn) := by
  have _ : IsProbabilityMeasure (underlyingServiceLaw μS μOn) :=
    isProbabilityMeasure_underlyingServiceLaw
  have hSu_pos := serviceMean_underlyingServiceLaw_pos hS0 hS2 hOn2 hOn_pos
  have hSu2 := memLp_two_underlyingServiceLaw hS2 hOn2
  set rhoStar := mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn rStar)
  set rho := mg1TrafficIntensity lam (underlyingServiceLaw μS μOn)
  have hmean_pos := poissonMeanService_pos hS0 hrStar hOn_pos.le (Or.inl hOn_pos)
  have hrhoStar_eq : rhoStar = lam * poissonMeanService μS μOn rStar :=
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hrStar lam
  have hrho_eq : rho = lam * serviceMean (underlyingServiceLaw μS μOn) := by
    dsimp only [rho]; rw [mg1TrafficIntensity_def, serviceMean_def]
  have hrhoStar_pos : 0 < rhoStar := by rw [hrhoStar_eq]; exact mul_pos hlam hmean_pos
  have hrhoStar_lt : rhoStar < rho := by
    rw [hrhoStar_eq, hrho_eq]; exact mul_lt_mul_of_pos_left hopt hlam
  have hrho_pos : 0 < rho := hrhoStar_pos.trans hrhoStar_lt
  have hrhoStar_lt1 : rhoStar < 1 := hrhoStar_lt.trans hrho
  have h1m_star : 0 < 1 - rhoStar := sub_pos.mpr hrhoStar_lt1
  have h1m : 0 < 1 - rho := sub_pos.mpr hrho
  have hlap_pos : 0 < serviceLaplace μS rStar := (serviceLaplace_pos_of_Iio_zero hS0 hrStar.le).1
  rw [poissonMeanQueueLength_of_crit hS0 hOn0 hS2 hOn2 hOn_pos hrStar hcrit hlam hrhoStar_lt1,
    mg1MeanQueueLength_eq_pk hSu2 hSu_pos.ne' hlam hrho]
  have hpart1 : rhoStar / (1 - rhoStar) < rho / (1 - rho) := by
    rw [div_lt_div_iff₀ h1m_star h1m]
    nlinarith
  have hnum_lt :
      lam ^ 2 * ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) <
        rho ^ 2 * (serviceCVSq (underlyingServiceLaw μS μOn) - 1) := by
    have hmul := mul_lt_mul_of_pos_left (gt_iff_lt.mp hcv_cond) (sq_pos_of_pos hrho_pos)
    have hrhs_eq :
        rho ^ 2 * (1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
          (1 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1)) - rho ^ 2 =
        lam ^ 2 * ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) := by
      rw [hrho_eq]
      have hSu_ne : serviceMean (underlyingServiceLaw μS μOn) ≠ 0 := hSu_pos.ne'
      have hSu2_ne : (serviceMean (underlyingServiceLaw μS μOn)) ^ 2 ≠ 0 := pow_ne_zero 2 hSu_ne
      field_simp [hSu_ne, hSu2_ne, hlap_pos.ne']
      ring
    linarith
  have hnum_pos :
      0 < lam ^ 2 * ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) := by
    exact mul_pos (mul_pos (sq_pos_of_pos hlam) (div_pos (sq_pos_of_pos hOn_pos) hlap_pos))
      (sub_pos.mpr hcv_on)
  have hden_lt : 2 * (1 - rho) < 2 * (1 - rhoStar) := by linarith
  have hpart2 :
      lam ^ 2 / (2 * (1 - rhoStar)) *
          ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) <
        rho ^ 2 / (2 * (1 - rho)) * (serviceCVSq (underlyingServiceLaw μS μOn) - 1) := by
    have hrew_l :
        lam ^ 2 / (2 * (1 - rhoStar)) *
            ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) =
          (lam ^ 2 * ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1)) /
            (2 * (1 - rhoStar)) := by
      ring
    have hrew_r :
        rho ^ 2 / (2 * (1 - rho)) * (serviceCVSq (underlyingServiceLaw μS μOn) - 1) =
          (rho ^ 2 * (serviceCVSq (underlyingServiceLaw μS μOn) - 1)) / (2 * (1 - rho)) := by
      ring
    rw [hrew_l, hrew_r]
    calc (lam ^ 2 * ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1)) /
            (2 * (1 - rhoStar))
        < (rho ^ 2 * (serviceCVSq (underlyingServiceLaw μS μOn) - 1)) / (2 * (1 - rhoStar)) :=
          div_lt_div_of_pos_right hnum_lt (by linarith)
      _ < (rho ^ 2 * (serviceCVSq (underlyingServiceLaw μS μOn) - 1)) / (2 * (1 - rho)) :=
          div_lt_div_of_pos_left (hnum_pos.trans hnum_lt) (by linarith) hden_lt
  change rhoStar / (1 - rhoStar) + lam ^ 2 / (2 * (1 - rhoStar)) *
      ((serviceMean μOn) ^ 2 / serviceLaplace μS rStar) * (serviceCVSq μOn - 1) <
    rho / (1 - rho) + rho ^ 2 / (2 * (1 - rho)) * (serviceCVSq (underlyingServiceLaw μS μOn) - 1)
  linarith

/-- Appendix C.1: when $CV_{on} < 1$ and $\langle S_{on} \rangle > 0$, the
right-hand side of the efficiency threshold is strictly less than $1$. -/
theorem efficiency_threshold_lt_one_of_cvSq_lt_one {μS μOn : Measure ℝ}
    (hOn_pos : 0 < serviceMean μOn) (hSu_pos : 0 < serviceMean (underlyingServiceLaw μS μOn))
    (hcv_on : serviceCVSq μOn < 1) :
    1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
      (serviceCVSq μOn - 1) < 1 := by
  have hsq : 0 < (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 :=
    sq_pos_of_pos (div_pos hOn_pos hSu_pos)
  have hneg := mul_neg_of_pos_of_neg hsq (sub_neg.mpr hcv_on)
  linarith

/-- Appendix C.2: when $CV_{on} = 1$, the right-hand side of the efficiency
threshold equals $1$. -/
theorem efficiency_threshold_eq_one_of_cvSq_eq_one (μS μOn : Measure ℝ)
    (hcv_on : serviceCVSq μOn = 1) :
    1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
      (serviceCVSq μOn - 1) = 1 := by
  rw [hcv_on]
  ring

/-- Appendix C.3: when $CV_{on} > 1$ and $\langle S_{on} \rangle > 0$, the
right-hand side of the efficiency threshold is strictly greater than $1$. -/
theorem efficiency_threshold_gt_one_of_cvSq_gt_one {μS μOn : Measure ℝ}
    (hOn_pos : 0 < serviceMean μOn) (hSu_pos : 0 < serviceMean (underlyingServiceLaw μS μOn))
    (hcv_on : 1 < serviceCVSq μOn) :
    1 < 1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
      (serviceCVSq μOn - 1) := by
  have hsq : 0 < (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 :=
    sq_pos_of_pos (div_pos hOn_pos hSu_pos)
  have hpos := mul_pos hsq (sub_pos.mpr hcv_on)
  linarith

end Papers.arxiv_2404_08961

end
