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

public import Papers.arxiv_2404_08961.Applications
public import Papers.arxiv_2404_08961.OptimalResetting
public import Papers.arxiv_2404_08961.SharpResetting

/-!
# Resetting Regime Reversal, Sharp-vs-Poisson Comparison, and Source Discrepancy Witnesses

This module completes the formalization of Roy, Biswas, and Pal (`arXiv:2404.08961v1`) by
establishing:
1. The resetting-induced order reversal across overhead variability regimes in Subsection 6.4
   (`\label{fig2}`, lines 427–433): when $CV_{on}^I < 1 = CV_{on}^{II} < CV_{on}^{III}$ and the
   optimal reset mean service times satisfy $\langle S_{r^*_I} \rangle \le
   \langle S_{r^*_{II}} \rangle \le \langle S_{r^*_{III}} \rangle$, the stationary queue lengths
   satisfy $\langle N_{r^*}^I \rangle < \langle N_{r^*}^{II} \rangle < \langle N_{r^*}^{III}
   \rangle$, reversing the unreset ordering even when $\langle S_{on}^I \rangle >
   \langle S_{on}^{II} \rangle > \langle S_{on}^{III} \rangle$.
2. The Pollaczek–Khinchin decomposition and utilization inequality comparing optimal sharp
   resetting against optimal Poissonian resetting in Section 7 (`\label{fig4}`, lines 482–492).
3. Concrete non-vacuity and source-discrepancy witnesses on genuine probability measures:
   - An explicit exponential-service zero-overhead witness showing that the printed formula in
     Subsection 5.1 (line 279, omitting the factor of $2$ in $-2\widetilde{S}(r) + 2$) evaluates
     to $3/2 \ne 2 = \langle S_r^2 \rangle$.
   - A concrete parameter witness in Appendix C.3 (`\label{cvg1}`, line 682) where $CV_{on} > 1$
     and $CV_u > 1$, yet the resetting efficiency threshold is not satisfied.

## Main declarations

* `Papers.arxiv_2404_08961.poissonMeanQueueLength_reset_reversal_general`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_reset_reversal_three_cases`:
  resetting-regime queue-length reversal $\langle N_{r^*>0}^I \rangle <
  \langle N_{r^*>0}^{II} \rangle < \langle N_{r^*>0}^{III} \rangle$ across narrowly, marginally,
  and broadly dispersed overhead distributions.
* `Papers.arxiv_2404_08961.sharpTrafficIntensity_le_poisson_of_isMinOn`,
  `Papers.arxiv_2404_08961.poissonMeanQueueLength_sub_sharpMeanQueueLength_eq`,
  `Papers.arxiv_2404_08961.sharpMeanQueueLength_lt_poissonMeanQueueLength`:
  utilization bound and Pollaczek–Khinchin queue-length comparison between optimal sharp resetting
  and optimal Poissonian resetting.
* `Papers.arxiv_2404_08961.serviceLaplace_expMeasure`,
  `Papers.arxiv_2404_08961.deriv_serviceLaplace_expMeasure`,
  `Papers.arxiv_2404_08961.errata_zero_overhead_second_moment_counterexample`,
  `Papers.arxiv_2404_08961.errata_cvg1_insufficiency_witness`:
  exact Laplace transform and derivative of `expMeasure` and compiling witnesses for the source
  discrepancies in Subsection 5.1 and Appendix C.3.

## Source correspondence

Corresponds to Subsection 6.4 (`\label{fig2}`, lines 427–433), Section 7 (`\label{fig4}`, lines
482–492), Subsection 5.1 (line 279), and Appendix C.3 (`\label{cvg1}`, line 682) in
`queue_main.tex` (`arXiv:2404.08961v1`).

## Formalization Notes

* Subsection 5.1 (line 279): `errata_zero_overhead_second_moment_counterexample` proves that for
  $S \sim \mathrm{Exp}(1)$ and $S_{on} = 0$ at $r = 2$, the printed numerator
  $2 r \widetilde{S}'(r) - \widetilde{S}(r) + 1$ yields $\langle S_r^2 \rangle_{\mathrm{printed}} =
  3/2$, whereas the true second moment is $2$.
* Appendix C.3 (`\label{cvg1}`, line 682): `errata_cvg1_insufficiency_witness` proves that for
  $CV_{on}^2 > 1$, the condition $CV_u > 1$ is necessary rather than sufficient for the efficiency
  threshold.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2404_08961

/-! ### 1. Resetting-Regime Queue-Length Reversal Across Overhead Variability (Subsection 6.4) -/

private lemma div_one_sub_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    x / (1 - x) ≤ y / (1 - y) := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith

/-- General queue-length reversal across overhead variability regimes (`\label{fig2}`,
Subsection 6.4): when three queues operate at critical Poisson resetting rates $r^*_1, r^*_2,
r^*_3 > 0$ with overhead variabilities $CV_{on,1}^2 < 1$, $CV_{on,2}^2 = 1$, $CV_{on,3}^2 > 1$,
positive mean overheads, and ordered optimal mean service times
$\langle S_{r^*_1} \rangle \le \langle S_{r^*_2} \rangle \le \langle S_{r^*_3} \rangle$, the
stationary queue lengths satisfy
$\langle N_{r^*}^I \rangle < \langle N_{r^*}^{II} \rangle < \langle N_{r^*}^{III} \rangle$. -/
theorem poissonMeanQueueLength_reset_reversal_general
    {μS₁ μOn₁ μS₂ μOn₂ μS₃ μOn₃ : Measure ℝ}
    [IsProbabilityMeasure μS₁] [IsProbabilityMeasure μOn₁]
    [IsProbabilityMeasure μS₂] [IsProbabilityMeasure μOn₂]
    [IsProbabilityMeasure μS₃] [IsProbabilityMeasure μOn₃]
    (hS₁0 : μS₁ (Iio 0) = 0) (hOn₁0 : μOn₁ (Iio 0) = 0)
    (hS₂0 : μS₂ (Iio 0) = 0) (hOn₂0 : μOn₂ (Iio 0) = 0)
    (hS₃0 : μS₃ (Iio 0) = 0) (hOn₃0 : μOn₃ (Iio 0) = 0)
    (hS₁2 : MemLp id 2 μS₁) (hOn₁2 : MemLp id 2 μOn₁)
    (hS₂2 : MemLp id 2 μS₂) (hOn₂2 : MemLp id 2 μOn₂)
    (hS₃2 : MemLp id 2 μS₃) (hOn₃2 : MemLp id 2 μOn₃)
    (hOn₁_pos : 0 < serviceMean μOn₁)
    (hOn₂_pos : 0 < serviceMean μOn₂)
    (hOn₃_pos : 0 < serviceMean μOn₃)
    (hcv₁ : serviceCVSq μOn₁ < 1)
    (hcv₂ : serviceCVSq μOn₂ = 1)
    (hcv₃ : 1 < serviceCVSq μOn₃)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hcrit₁ : serviceLaplace μS₁ r₁ * (serviceLaplace μS₁ r₁ - 1) -
      r₁ * deriv (serviceLaplace μS₁) r₁ * (1 + r₁ * serviceMean μOn₁) = 0)
    (hcrit₂ : serviceLaplace μS₂ r₂ * (serviceLaplace μS₂ r₂ - 1) -
      r₂ * deriv (serviceLaplace μS₂) r₂ * (1 + r₂ * serviceMean μOn₂) = 0)
    (hcrit₃ : serviceLaplace μS₃ r₃ * (serviceLaplace μS₃ r₃ - 1) -
      r₃ * deriv (serviceLaplace μS₃) r₃ * (1 + r₃ * serviceMean μOn₃) = 0)
    (hmean₁₂ : poissonMeanService μS₁ μOn₁ r₁ ≤ poissonMeanService μS₂ μOn₂ r₂)
    (hmean₂₃ : poissonMeanService μS₂ μOn₂ r₂ ≤ poissonMeanService μS₃ μOn₃ r₃)
    {lam : ℝ} (hlam : 0 < lam)
    (hrho₃ : mg1TrafficIntensity lam (poissonResetServiceLaw μS₃ μOn₃ r₃) < 1) :
    poissonMeanQueueLength lam μS₁ μOn₁ r₁ < poissonMeanQueueLength lam μS₂ μOn₂ r₂ ∧
      poissonMeanQueueLength lam μS₂ μOn₂ r₂ < poissonMeanQueueLength lam μS₃ μOn₃ r₃ := by
  set rho₁ := mg1TrafficIntensity lam (poissonResetServiceLaw μS₁ μOn₁ r₁)
  set rho₂ := mg1TrafficIntensity lam (poissonResetServiceLaw μS₂ μOn₂ r₂)
  set rho₃ := mg1TrafficIntensity lam (poissonResetServiceLaw μS₃ μOn₃ r₃)
  have hrho₁_eq : rho₁ = lam * poissonMeanService μS₁ μOn₁ r₁ :=
    mg1TrafficIntensity_poissonResetServiceLaw hS₁0 hS₁2 hOn₁2 hr₁ lam
  have hrho₂_eq : rho₂ = lam * poissonMeanService μS₂ μOn₂ r₂ :=
    mg1TrafficIntensity_poissonResetServiceLaw hS₂0 hS₂2 hOn₂2 hr₂ lam
  have hrho₃_eq : rho₃ = lam * poissonMeanService μS₃ μOn₃ r₃ :=
    mg1TrafficIntensity_poissonResetServiceLaw hS₃0 hS₃2 hOn₃2 hr₃ lam
  have hrho₁₂ : rho₁ ≤ rho₂ := by
    rw [hrho₁_eq, hrho₂_eq]; exact mul_le_mul_of_nonneg_left hmean₁₂ hlam.le
  have hrho₂₃ : rho₂ ≤ rho₃ := by
    rw [hrho₂_eq, hrho₃_eq]; exact mul_le_mul_of_nonneg_left hmean₂₃ hlam.le
  have hrho₂_lt1 : rho₂ < 1 := lt_of_le_of_lt hrho₂₃ hrho₃
  have hrho₁_lt1 : rho₁ < 1 := lt_of_le_of_lt hrho₁₂ hrho₂_lt1
  have h1m₁ : 0 < 1 - rho₁ := sub_pos.mpr hrho₁_lt1
  have h1m₃ : 0 < 1 - rho₃ := sub_pos.mpr hrho₃
  have hlap₁_pos : 0 < serviceLaplace μS₁ r₁ := (serviceLaplace_pos_of_Iio_zero hS₁0 hr₁.le).1
  have hlap₃_pos : 0 < serviceLaplace μS₃ r₃ := (serviceLaplace_pos_of_Iio_zero hS₃0 hr₃.le).1
  have hN₁ : poissonMeanQueueLength lam μS₁ μOn₁ r₁ < rho₁ / (1 - rho₁) := by
    rw [poissonMeanQueueLength_of_crit hS₁0 hOn₁0 hS₁2 hOn₁2 hOn₁_pos hr₁ hcrit₁ hlam hrho₁_lt1]
    have hcoef : 0 < lam ^ 2 / (2 * (1 - rho₁)) *
        ((serviceMean μOn₁) ^ 2 / serviceLaplace μS₁ r₁) :=
      mul_pos (div_pos (sq_pos_of_pos hlam) (by linarith))
        (div_pos (sq_pos_of_pos hOn₁_pos) hlap₁_pos)
    have hneg : lam ^ 2 / (2 * (1 - rho₁)) *
        ((serviceMean μOn₁) ^ 2 / serviceLaplace μS₁ r₁) * (serviceCVSq μOn₁ - 1) < 0 :=
      mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hcv₁)
    change rho₁ / (1 - rho₁) + lam ^ 2 / (2 * (1 - rho₁)) *
        ((serviceMean μOn₁) ^ 2 / serviceLaplace μS₁ r₁) * (serviceCVSq μOn₁ - 1) <
      rho₁ / (1 - rho₁)
    linarith
  have hN₂ : poissonMeanQueueLength lam μS₂ μOn₂ r₂ = rho₂ / (1 - rho₂) := by
    rw [poissonMeanQueueLength_of_crit hS₂0 hOn₂0 hS₂2 hOn₂2 hOn₂_pos hr₂ hcrit₂ hlam hrho₂_lt1,
      hcv₂]
    change rho₂ / (1 - rho₂) + lam ^ 2 / (2 * (1 - rho₂)) *
        ((serviceMean μOn₂) ^ 2 / serviceLaplace μS₂ r₂) * (1 - 1) =
      rho₂ / (1 - rho₂)
    ring
  have hN₃ : rho₃ / (1 - rho₃) < poissonMeanQueueLength lam μS₃ μOn₃ r₃ := by
    rw [poissonMeanQueueLength_of_crit hS₃0 hOn₃0 hS₃2 hOn₃2 hOn₃_pos hr₃ hcrit₃ hlam hrho₃]
    have hcoef : 0 < lam ^ 2 / (2 * (1 - rho₃)) *
        ((serviceMean μOn₃) ^ 2 / serviceLaplace μS₃ r₃) :=
      mul_pos (div_pos (sq_pos_of_pos hlam) (by linarith))
        (div_pos (sq_pos_of_pos hOn₃_pos) hlap₃_pos)
    have hpos : 0 < lam ^ 2 / (2 * (1 - rho₃)) *
        ((serviceMean μOn₃) ^ 2 / serviceLaplace μS₃ r₃) * (serviceCVSq μOn₃ - 1) :=
      mul_pos hcoef (sub_pos.mpr hcv₃)
    change rho₃ / (1 - rho₃) <
      rho₃ / (1 - rho₃) + lam ^ 2 / (2 * (1 - rho₃)) *
        ((serviceMean μOn₃) ^ 2 / serviceLaplace μS₃ r₃) * (serviceCVSq μOn₃ - 1)
    linarith
  refine ⟨?_, ?_⟩
  · exact hN₁.trans_le ((div_one_sub_mono hrho₁₂ hrho₂_lt1).trans_eq hN₂.symm)
  · exact (hN₂.trans_le (div_one_sub_mono hrho₂₃ hrho₃)).trans_lt hN₃

private lemma logNormalMeasure_Iio_zero (m : ℝ) (v : ℝ≥0) :
    logNormalMeasure m v (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | ¬ 0 < x} := fun x hx ↦ not_lt.mpr (le_of_lt hx)
  exact measure_mono_null hsub (ae_iff.mp (ae_pos_logNormalMeasure m v))

private lemma weibullMeasure_Iio_zero (k ν : ℝ) :
    weibullMeasure k ν (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | ¬ 0 < x} := fun x hx ↦ not_lt.mpr (le_of_lt hx)
  exact measure_mono_null hsub (ae_iff.mp (ae_pos_weibullMeasure k ν))

private lemma expMeasure_Iio_zero_comp (r : ℝ) : (expMeasure r) (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | ¬ 0 < x} := fun x hx ↦ not_lt.mpr (le_of_lt hx)
  exact measure_mono_null hsub (ae_iff.mp (ae_pos_expMeasure r))

/-- Specialization of the resetting-regime queue-length reversal (`\label{fig2}`, Subsection 6.4)
to unit-mean log-normal service distributions paired with deterministic ($\delta_{s_{on,1}}$),
exponential ($\mathrm{Exp}(\gamma_2)$), and Weibull ($\mathrm{Weibull}(7/10, \nu_3)$) overhead
distributions: even when $\langle S_{on}^I \rangle > \langle S_{on}^{II} \rangle >
\langle S_{on}^{III} \rangle > 0$, optimal Poisson resetting satisfies
$\langle N_{r^*>0}^I \rangle < \langle N_{r^*>0}^{II} \rangle < \langle N_{r^*>0}^{III} \rangle$
whenever the optimal mean service times are ordered
$\langle S_{r^*_I} \rangle \le \langle S_{r^*_{II}} \rangle \le \langle S_{r^*_{III}} \rangle$. -/
theorem poissonMeanQueueLength_reset_reversal_three_cases
    {α₁ α₂ α₃ sOn₁ γ₂ ν₃ r₁ r₂ r₃ lam : ℝ}
    (hsOn₁ : 0 < sOn₁) (hγ₂ : 0 < γ₂) (hν₃ : 0 < ν₃)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hlam : 0 < lam)
    (hmean_ord₁₂ : 1 / γ₂ < sOn₁)
    (hmean_ord₂₃ : ν₃ * Real.Gamma (1 + 1 / (7 / 10)) < 1 / γ₂)
    (hcrit₁ :
      let μS₁ := logNormalMeasure (-(α₁ ^ 2 / 2)) (Real.toNNReal (α₁ ^ 2))
      serviceLaplace μS₁ r₁ * (serviceLaplace μS₁ r₁ - 1) -
        r₁ * deriv (serviceLaplace μS₁) r₁ * (1 + r₁ * serviceMean (Measure.dirac sOn₁)) = 0)
    (hcrit₂ :
      let μS₂ := logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2))
      serviceLaplace μS₂ r₂ * (serviceLaplace μS₂ r₂ - 1) -
        r₂ * deriv (serviceLaplace μS₂) r₂ * (1 + r₂ * serviceMean (expMeasure γ₂)) = 0)
    (hcrit₃ :
      let μS₃ := logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2))
      serviceLaplace μS₃ r₃ * (serviceLaplace μS₃ r₃ - 1) -
        r₃ * deriv (serviceLaplace μS₃) r₃ *
          (1 + r₃ * serviceMean (weibullMeasure (7 / 10) ν₃)) = 0)
    (hopt₁₂ :
      poissonMeanService (logNormalMeasure (-(α₁ ^ 2 / 2)) (Real.toNNReal (α₁ ^ 2)))
          (Measure.dirac sOn₁) r₁ ≤
        poissonMeanService (logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2)))
          (expMeasure γ₂) r₂)
    (hopt₂₃ :
      poissonMeanService (logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2)))
          (expMeasure γ₂) r₂ ≤
        poissonMeanService (logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2)))
          (weibullMeasure (7 / 10) ν₃) r₃)
    (hrho₃ :
      mg1TrafficIntensity lam
        (poissonResetServiceLaw
          (logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2)))
          (weibullMeasure (7 / 10) ν₃) r₃) < 1) :
    let μS₁ := logNormalMeasure (-(α₁ ^ 2 / 2)) (Real.toNNReal (α₁ ^ 2))
    let μS₂ := logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2))
    let μS₃ := logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2))
    serviceMean (weibullMeasure (7 / 10) ν₃) < serviceMean (expMeasure γ₂) ∧
      serviceMean (expMeasure γ₂) < serviceMean (Measure.dirac sOn₁) ∧
      poissonMeanQueueLength lam μS₁ (Measure.dirac sOn₁) r₁ <
        poissonMeanQueueLength lam μS₂ (expMeasure γ₂) r₂ ∧
      poissonMeanQueueLength lam μS₂ (expMeasure γ₂) r₂ <
        poissonMeanQueueLength lam μS₃ (weibullMeasure (7 / 10) ν₃) r₃ := by
  intro μS₁ μS₂ μS₃
  have hk0 : (0 : ℝ) < 7 / 10 := by norm_num
  have hk1 : (7 / 10 : ℝ) < 1 := by norm_num
  have _ : IsProbabilityMeasure (expMeasure γ₂) := isProbabilityMeasure_expMeasure hγ₂
  have _ : IsProbabilityMeasure (weibullMeasure (7 / 10) ν₃) :=
    isProbabilityMeasure_weibullMeasure hk0 hν₃
  have hOn₁0 : (Measure.dirac sOn₁) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [not_lt.mpr hsOn₁.le]
  have hOn₁_mean : serviceMean (Measure.dirac sOn₁) = sOn₁ := serviceMean_dirac sOn₁
  have hOn₂_mean : serviceMean (expMeasure γ₂) = 1 / γ₂ := serviceMean_expMeasure hγ₂
  have hOn₃_mean : serviceMean (weibullMeasure (7 / 10) ν₃) =
      ν₃ * Real.Gamma (1 + 1 / (7 / 10)) := serviceMean_weibullMeasure hk0 hν₃
  have hOn₃_pos : 0 < serviceMean (weibullMeasure (7 / 10) ν₃) := by
    rw [hOn₃_mean]
    exact mul_pos hν₃ (Real.Gamma_pos_of_pos (by norm_num))
  have hOn₂_pos : 0 < serviceMean (expMeasure γ₂) := by
    rw [hOn₂_mean]; exact one_div_pos.mpr hγ₂
  have hOn₁_pos : 0 < serviceMean (Measure.dirac sOn₁) := by
    rw [hOn₁_mean]; exact hsOn₁
  have hrev := poissonMeanQueueLength_reset_reversal_general
    (logNormalMeasure_Iio_zero _ _) hOn₁0
    (logNormalMeasure_Iio_zero _ _) (expMeasure_Iio_zero_comp γ₂)
    (logNormalMeasure_Iio_zero _ _) (weibullMeasure_Iio_zero _ _)
    (memLp_two_logNormalMeasure _ _) (memLp_dirac (by simp))
    (memLp_two_logNormalMeasure _ _) (memLp_id_expMeasure hγ₂)
    (memLp_two_logNormalMeasure _ _) (memLp_two_weibullMeasure _ _)
    hOn₁_pos hOn₂_pos hOn₃_pos
    (serviceCVSq_dirac_lt_one sOn₁)
    (serviceCVSq_expMeasure hγ₂)
    (one_lt_serviceCVSq_weibullMeasure hk0 hk1 hν₃)
    hr₁ hr₂ hr₃ hcrit₁ hcrit₂ hcrit₃ hopt₁₂ hopt₂₃ hlam hrho₃
  refine ⟨?_, ?_, hrev.1, hrev.2⟩
  · rw [hOn₃_mean, hOn₂_mean]; exact hmean_ord₂₃
  · rw [hOn₂_mean, hOn₁_mean]; exact hmean_ord₁₂

/-! ### 2. Sharp vs. Poisson Queue-Length Comparison (Section 7, `Fig. 4`) -/

/-- Optimal sharp resetting achieves an effective traffic intensity no larger than that of
Poissonian resetting at any rate $r > 0$: $\rho_{\tau^*} \le \rho_r$. -/
theorem sharpTrafficIntensity_le_poisson_of_isMinOn {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hcont : ∀ τ : ℝ, μS {τ} = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {τStar : ℝ} (hτStar : τStar ∈ {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1})
    (hmin : IsMinOn (sharpMeanService μS μOn) {τ : ℝ | 0 < τ ∧ serviceSurvival μS τ < 1} τStar)
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    mg1TrafficIntensity lam (sharpResetServiceLaw μS μOn τStar) ≤
      mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn r) := by
  have hmean_tau : serviceMean (sharpResetServiceLaw μS μOn τStar) =
      sharpMeanService μS μOn τStar :=
    serviceMean_sharpResetServiceLaw hS0 hS2 hOn2 hτStar.1 (hcont τStar) hτStar.2
  have hmean_pois : serviceMean (poissonResetServiceLaw μS μOn r) =
      poissonMeanService μS μOn r :=
    serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr
  have hdom : sharpMeanService μS μOn τStar ≤ poissonMeanService μS μOn r := by
    rw [poissonMeanService_def]
    exact sharpMeanService_le_poisson_of_isMinOn hS0 hOn0 hcont hS2 hOn2 hτStar hmin hr
  rw [mg1TrafficIntensity_def, mg1TrafficIntensity_def, ← serviceMean_def, ← serviceMean_def,
    hmean_tau, hmean_pois]
  exact mul_le_mul_of_nonneg_left hdom hlam.le

/-- Exact Pollaczek–Khinchin decomposition of the queue-length difference
$\langle N_r \rangle - \langle N_\tau \rangle$ (`\label{fig4}`, Section 7) between Poissonian
resetting at rate $r > 0$ and sharp resetting at period $\tau > 0$. -/
theorem poissonMeanQueueLength_sub_sharpMeanQueueLength_eq {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r τ lam : ℝ} (hr : 0 < r) (hτ_pos : 0 < τ) (hτ_atom : μS {τ} = 0)
    (hsurv : serviceSurvival μS τ < 1)
    (hmean_r : poissonMeanService μS μOn r ≠ 0)
    (hmean_tau : sharpMeanService μS μOn τ ≠ 0)
    (hlam : 0 < lam)
    (hrho_r : mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn r) < 1)
    (hrho_tau : mg1TrafficIntensity lam (sharpResetServiceLaw μS μOn τ) < 1) :
    let rho_r := mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn r)
    let rho_tau := mg1TrafficIntensity lam (sharpResetServiceLaw μS μOn τ)
    let cv_r := serviceCVSq (poissonResetServiceLaw μS μOn r)
    let cv_tau := serviceCVSq (sharpResetServiceLaw μS μOn τ)
    poissonMeanQueueLength lam μS μOn r - sharpMeanQueueLength lam μS μOn τ =
      (pkQueueLength rho_r cv_r - pkQueueLength rho_tau cv_r) +
        rho_tau ^ 2 / (2 * (1 - rho_tau)) * (cv_r - cv_tau) := by
  intro rho_r rho_tau cv_r cv_tau
  have hpos_tau : 0 < (μS.prod (Measure.dirac τ)) {q : ℝ × ℝ | q.1 < q.2} := by
    have hreal : 0 < (μS.prod (Measure.dirac τ)).real {q : ℝ × ℝ | q.1 < q.2} := by
      rw [probReal_lt_dirac_eq_one_sub_serviceSurvival hτ_atom]
      linarith
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hmean_r' : serviceMean (poissonResetServiceLaw μS μOn r) ≠ 0 := by
    rwa [serviceMean_poissonResetServiceLaw hS0 hS2 hOn2 hr]
  have hmean_tau' : serviceMean (sharpResetServiceLaw μS μOn τ) ≠ 0 := by
    rwa [serviceMean_sharpResetServiceLaw hS0 hS2 hOn2 hτ_pos hτ_atom hsurv]
  have _ := isProbabilityMeasure_poissonResetServiceLaw (μOn := μOn) hS0 hr
  have _ : IsProbabilityMeasure (sharpResetServiceLaw μS μOn τ) := by
    rw [sharpResetServiceLaw_def]
    exact isProbabilityMeasure_resetServiceLaw hpos_tau
  have hdirac2 : MemLp id 2 (Measure.dirac τ) := by
    refine MemLp.of_bound (by fun_prop) (C := |τ|) ?_
    simp only [id_eq]
    rw [ae_dirac_iff (measurableSet_le measurable_norm measurable_const)]
    exact le_rfl
  rw [poissonMeanQueueLength_def, sharpMeanQueueLength_def,
    mg1MeanQueueLength_eq_pkQueueLength
      (memLp_two_poissonResetServiceLaw hS0 hS2 hOn2 hr) hmean_r' hlam hrho_r,
    mg1MeanQueueLength_eq_pkQueueLength
      (by rw [sharpResetServiceLaw_def]; exact memLp_two_resetServiceLaw hS2 hdirac2 hOn2 hpos_tau)
      hmean_tau' hlam hrho_tau]
  change pkQueueLength rho_r cv_r - pkQueueLength rho_tau cv_tau =
    (pkQueueLength rho_r cv_r - pkQueueLength rho_tau cv_r) +
      rho_tau ^ 2 / (2 * (1 - rho_tau)) * (cv_r - cv_tau)
  simp only [pkQueueLength_def]
  ring

/-- Sharp resetting strictly outperforms Poissonian resetting in mean queue length
($\langle N_{\tau^*} \rangle < \langle N_{r^*} \rangle$, Section 7) whenever
optimal sharp resetting achieves strictly smaller mean service time
$\langle S_{\tau^*} \rangle < \langle S_{r^*} \rangle$ and does not increase the squared
coefficient of variation ($CV_{\tau^*}^2 \le CV_{r^*}^2$). -/
theorem sharpMeanQueueLength_lt_poissonMeanQueueLength {μS μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0)
    (hS2 : MemLp id 2 μS) (hOn2 : MemLp id 2 μOn)
    {r τ lam : ℝ} (hr : 0 < r) (hτ_pos : 0 < τ) (hτ_atom : μS {τ} = 0)
    (hsurv : serviceSurvival μS τ < 1)
    (hmean_tau_pos : 0 < sharpMeanService μS μOn τ)
    (hmean_lt : sharpMeanService μS μOn τ < poissonMeanService μS μOn r)
    (hcv_le : serviceCVSq (sharpResetServiceLaw μS μOn τ) ≤
      serviceCVSq (poissonResetServiceLaw μS μOn r))
    (hlam : 0 < lam)
    (hrho_r : mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn r) < 1) :
    sharpMeanQueueLength lam μS μOn τ < poissonMeanQueueLength lam μS μOn r := by
  have hmean_r_pos : 0 < poissonMeanService μS μOn r := hmean_tau_pos.trans hmean_lt
  set rho_r := mg1TrafficIntensity lam (poissonResetServiceLaw μS μOn r)
  set rho_tau := mg1TrafficIntensity lam (sharpResetServiceLaw μS μOn τ)
  set cv_r := serviceCVSq (poissonResetServiceLaw μS μOn r)
  set cv_tau := serviceCVSq (sharpResetServiceLaw μS μOn τ)
  have hrho_tau_eq : rho_tau = lam * sharpMeanService μS μOn τ := by
    dsimp only [rho_tau]
    rw [mg1TrafficIntensity_def, ← serviceMean_def,
      serviceMean_sharpResetServiceLaw hS0 hS2 hOn2 hτ_pos hτ_atom hsurv]
  have hrho_r_eq : rho_r = lam * poissonMeanService μS μOn r :=
    mg1TrafficIntensity_poissonResetServiceLaw hS0 hS2 hOn2 hr lam
  have hrho_tau_nn : 0 ≤ rho_tau := by
    rw [hrho_tau_eq]; exact mul_nonneg hlam.le hmean_tau_pos.le
  have hrho_lt : rho_tau < rho_r := by
    rw [hrho_tau_eq, hrho_r_eq]; exact mul_lt_mul_of_pos_left hmean_lt hlam
  have hrho_tau_lt1 : rho_tau < 1 := hrho_lt.trans hrho_r
  have hrho_r_nn : 0 ≤ rho_r := hrho_tau_nn.trans hrho_lt.le
  have _ := isProbabilityMeasure_poissonResetServiceLaw (μOn := μOn) hS0 hr
  have hcv_r_nn : 0 ≤ cv_r := by
    dsimp only [cv_r]
    rw [serviceCVSq_def, serviceVariance_def]
    exact div_nonneg (variance_nonneg id _) (sq_nonneg _)
  have hdecomp := poissonMeanQueueLength_sub_sharpMeanQueueLength_eq
    hS0 hS2 hOn2 hr hτ_pos hτ_atom hsurv hmean_r_pos.ne' hmean_tau_pos.ne' hlam hrho_r hrho_tau_lt1
  have hpart1 : 0 < pkQueueLength rho_r cv_r - pkQueueLength rho_tau cv_r :=
    sub_pos.mpr (pkQueueLength_strictMonoOn hcv_r_nn ⟨hrho_tau_nn, hrho_tau_lt1⟩
      ⟨hrho_r_nn, hrho_r⟩ hrho_lt)
  have hpart2 : 0 ≤ rho_tau ^ 2 / (2 * (1 - rho_tau)) * (cv_r - cv_tau) :=
    mul_nonneg (div_nonneg (sq_nonneg rho_tau) (by linarith)) (sub_nonneg.mpr hcv_le)
  linarith

/-! ### 3. Concrete Non-Vacuity and Source Discrepancy Witnesses -/

/-- Exact Laplace transform of the exponential distribution $\mathrm{Exp}(\mu)$ ($\mu > 0$) at
any $r \ge 0$: $\widetilde{S}(r) = \frac{\mu}{\mu + r}$. -/
theorem serviceLaplace_expMeasure {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) :
    serviceLaplace (expMeasure μ) r = μ / (μ + r) := by
  rw [serviceLaplace_eq_mgf_neg, mgf_id_expMeasure hμ (by linarith), sub_neg_eq_add]

/-- First derivative of the Laplace transform of $\mathrm{Exp}(\mu)$ ($\mu > 0$) at any $r > 0$:
$\widetilde{S}'(r) = -\frac{\mu}{(\mu + r)^2}$. -/
theorem deriv_serviceLaplace_expMeasure {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    deriv (serviceLaplace (expMeasure μ)) r = -μ / (μ + r) ^ 2 := by
  have hev : serviceLaplace (expMeasure μ) =ᶠ[𝓝 r] fun s : ℝ ↦ μ / (μ + s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
    exact serviceLaplace_expMeasure hμ hs.le
  have hden : HasDerivAt (fun s : ℝ ↦ μ + s) 1 r := by
    simpa using (hasDerivAt_id r).const_add μ
  have hdiv : HasDerivAt (fun s : ℝ ↦ μ / (μ + s)) ((0 * (μ + r) - μ * 1) / (μ + r) ^ 2) r :=
    (hasDerivAt_const r μ).div hden (by linarith)
  rw [hev.deriv_eq, hdiv.deriv]
  ring

/-- Compiling counterexample for Subsection 5.1 (line 279): for $S \sim \mathrm{Exp}(1)$ and
zero overhead $S_{on} = 0$ ($\mu_{On} = \delta_0$) at resetting rate $r = 2$, the printed
zero-overhead second-moment formula
$\frac{2 r \widetilde{S}'(r) - \widetilde{S}(r) + 1}{r^2 \widetilde{S}(r)^2}$ evaluates to $1/2$,
whereas the true second moment `serviceSecondMoment (poissonResetServiceLaw (expMeasure 1)
(Measure.dirac 0) 2)` equals $2$. -/
theorem errata_zero_overhead_second_moment_counterexample :
    let μS := expMeasure (1 : ℝ)
    let r : ℝ := 2
    let printed :=
      (2 * r * deriv (serviceLaplace μS) r - serviceLaplace μS r + 1) /
        (r ^ 2 * (serviceLaplace μS r) ^ 2)
    printed = 1 / 2 ∧
      serviceSecondMoment (poissonResetServiceLaw μS (Measure.dirac 0) r) = 2 ∧
      printed ≠ serviceSecondMoment (poissonResetServiceLaw μS (Measure.dirac 0) r) := by
  intro μS r printed
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hlap : serviceLaplace μS r = 1 / 3 := by
    dsimp only [μS, r]
    rw [serviceLaplace_expMeasure zero_lt_one (by norm_num)]
    norm_num
  have hderiv : deriv (serviceLaplace μS) r = -1 / 9 := by
    dsimp only [μS, r]
    rw [deriv_serviceLaplace_expMeasure zero_lt_one (by norm_num)]
    norm_num
  have hprinted : printed = 1 / 2 := by
    dsimp only [printed, r]
    rw [hlap, hderiv]
    norm_num
  have htrue : serviceSecondMoment (poissonResetServiceLaw μS (Measure.dirac 0) r) = 2 := by
    dsimp only [μS, r]
    rw [serviceSecondMoment_poissonResetServiceLaw
        (expMeasure_Iio_zero_comp 1) (memLp_id_expMeasure zero_lt_one)
        (memLp_dirac (by norm_num)) (by norm_num),
      poissonSecondMomentService_dirac_zero,
      serviceLaplace_expMeasure zero_lt_one (by norm_num),
      deriv_serviceLaplace_expMeasure zero_lt_one (by norm_num)]
    norm_num
  refine ⟨hprinted, htrue, ?_⟩
  rw [hprinted, htrue]
  norm_num

/-- Compiling witness for Appendix C.3 (`\label{cvg1}`, line 682): for $S \sim \mathrm{LogNormal}
(-\alpha^2 / 2, \alpha^2)$ with $\alpha = 1$ ($\langle S \rangle = 1$, $CV_S^2 = e - 1$) and
broadly dispersed overhead $S_{on} \sim \mathrm{Weibull}(1/2, 1/4)$ ($\langle S_{on} \rangle =
1/2$, $CV_{on}^2 = 5$), we have $CV_{on}^2 > 1$ and $CV_u^2 > 1$, yet $CV_u^2$ lies strictly
below the resetting-induced efficiency threshold
$1 + (\langle S_{on} \rangle / \langle S_u \rangle)^2 (CV_{on}^2 - 1)$. -/
theorem errata_cvg1_insufficiency_witness :
    let μS := logNormalMeasure (-((1 : ℝ) ^ 2 / 2)) (Real.toNNReal ((1 : ℝ) ^ 2))
    let μOn := weibullMeasure (1 / 2) (1 / 4)
    1 < serviceCVSq μOn ∧
      1 < serviceCVSq (underlyingServiceLaw μS μOn) ∧
      ¬ (serviceCVSq (underlyingServiceLaw μS μOn) >
        1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
          (serviceCVSq μOn - 1)) := by
  intro μS μOn
  have hk0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hν : (0 : ℝ) < 1 / 4 := by norm_num
  have _ : IsProbabilityMeasure μOn := isProbabilityMeasure_weibullMeasure hk0 hν
  have hS2 : MemLp id 2 μS := memLp_two_logNormalMeasure _ _
  have hOn2 : MemLp id 2 μOn := memLp_two_weibullMeasure _ _
  have hS_pos : 0 < serviceMean μS := by
    dsimp only [μS]
    rw [serviceMean_logNormalMeasure_unitMean]
    exact zero_lt_one
  have hOn_mean : serviceMean μOn = 1 / 2 := by
    dsimp only [μOn]
    rw [serviceMean_weibullMeasure hk0 hν]
    have hg3 : Real.Gamma (1 + 1 / (1 / 2 : ℝ)) = 2 := by
      have harg : (1 + 1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) + 1 := by norm_num
      rw [harg, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hg3]
    norm_num
  have hOn_pos : 0 < serviceMean μOn := by linarith
  have hcv_on_eq : serviceCVSq μOn = 5 := by
    dsimp only [μOn]
    rw [serviceCVSq_weibullMeasure hk0 hν]
    have hg3 : Real.Gamma (1 + 1 / (1 / 2 : ℝ)) = 2 := by
      have harg : (1 + 1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) + 1 := by norm_num
      rw [harg, Real.Gamma_nat_eq_factorial]
      norm_num
    have hg5 : Real.Gamma (1 + 2 / (1 / 2 : ℝ)) = 24 := by
      have harg : (1 + 2 / (1 / 2 : ℝ)) = ((4 : ℕ) : ℝ) + 1 := by norm_num
      rw [harg, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hg3, hg5]
    norm_num
  have hcv_on : 1 < serviceCVSq μOn := by linarith
  have hcv_S : serviceCVSq μS = Real.exp 1 - 1 := by
    dsimp only [μS]
    rw [serviceCVSq_logNormalMeasure]
    norm_num
  have hSu_mean : serviceMean (underlyingServiceLaw μS μOn) = 3 / 2 := by
    rw [serviceMean_underlyingServiceLaw
        (memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two))
        (memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)),
      serviceMean_logNormalMeasure_unitMean, hOn_mean]
    norm_num
  have hcv_u_gt1 : 1 < serviceCVSq (underlyingServiceLaw μS μOn) := by
    rw [serviceCVSq_underlyingServiceLaw hS2 hOn2, hSu_mean]
    have hvarS : serviceVariance μS = Real.exp 1 - 1 := by
      dsimp only [μS]
      rw [serviceVariance_logNormalMeasure_unitMean]
      norm_num
    have hvarOn : serviceVariance μOn = 5 / 4 := by
      have hvc : (serviceMean μOn) ^ 2 * serviceCVSq μOn = serviceVariance μOn := by
        rw [serviceCVSq_def]
        field_simp [hOn_pos.ne']
      rw [← hvc, hOn_mean, hcv_on_eq]
      norm_num
    rw [hvarS, hvarOn, lt_div_iff₀ (by norm_num)]
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    linarith
  have hnot_crit : ¬ (serviceCVSq (underlyingServiceLaw μS μOn) >
      1 + (serviceMean μOn / serviceMean (underlyingServiceLaw μS μOn)) ^ 2 *
        (serviceCVSq μOn - 1)) := by
    rw [← efficiency_criterion_iff (weibullMeasure_Iio_zero _ _) hS2 hOn2 hS_pos hOn_pos.le,
      hcv_S,
      show serviceMean μS = 1 by dsimp only [μS]; exact serviceMean_logNormalMeasure_unitMean 1,
      hOn_mean, div_one]
    have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    linarith
  exact ⟨hcv_on, hcv_u_gt1, hnot_crit⟩

end Papers.arxiv_2404_08961

end
