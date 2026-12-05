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
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Beta

/-!
# Log-Normal Service Time Applications and Overhead Variability Regimes

This module formalizes Section 6 (Subsections 6.1–6.3, and the unreset queue-length comparison
of Subsection 6.4) of Roy, Biswas, and Pal (`arXiv:2404.08961v1`), specializing the $M/G/1$ queue
with overhead to a log-normal service-time distribution paired with deterministic ($CV_{on} = 0$),
exponential ($CV_{on} = 1$), and Weibull ($CV_{on} > 1$) overhead distributions.

## Main declarations

* `Papers.arxiv_2404_08961.logNormalServiceDensity_eq`,
  `Papers.arxiv_2404_08961.serviceMean_logNormalMeasure`,
  `Papers.arxiv_2404_08961.serviceVariance_logNormalMeasure`,
  `Papers.arxiv_2404_08961.serviceCVSq_logNormalMeasure`:
  density, mean, variance, and $\mu$-independent squared coefficient of variation of the log-normal
  service law, together with its unit-mean specialization $\mu = -\alpha^2 / 2$.
* `Papers.arxiv_2404_08961.serviceCVSq_dirac`,
  `Papers.arxiv_2404_08961.serviceCVSq_underlying_logNormal_dirac`:
  Case I ($CV_{on} = 0 < 1$) deterministic overhead and resulting $CV_u^2$.
* `Papers.arxiv_2404_08961.serviceCVSq_expMeasure`,
  `Papers.arxiv_2404_08961.serviceCVSq_underlying_logNormal_exp`:
  Case II ($CV_{on} = 1$) exponential overhead and resulting $CV_u^2$.
* `Papers.arxiv_2404_08961.serviceMean_weibullMeasure`,
  `Papers.arxiv_2404_08961.serviceVariance_weibullMeasure`,
  `Papers.arxiv_2404_08961.serviceCVSq_weibullMeasure`,
  `Papers.arxiv_2404_08961.one_lt_serviceCVSq_weibullMeasure`,
  `Papers.arxiv_2404_08961.serviceCVSq_underlying_logNormal_weibull_sevenTenths`:
  Case III ($CV_{on} > 1$) Weibull overhead moments, proof that $CV_{on}^2 > 1$ for all
  shape parameters $0 < k < 1$ via the Euler Beta integral, and specialization to $k = 7/10$.
* `Papers.arxiv_2404_08961.pkQueueLength_strictMono_mean`,
  `Papers.arxiv_2404_08961.mg1MeanQueueLength_strictMono_of_underlying`,
  `Papers.arxiv_2404_08961.mg1MeanQueueLength_unreset_order_three_cases`:
  strict monotonicity of the unreset Pollaczek–Khinchin mean queue length in the mean overhead
  time at fixed $CV_u^2$, establishing $\langle N_{r^*=0}^I \rangle >
  \langle N_{r^*=0}^{II} \rangle > \langle N_{r^*=0}^{III} \rangle$ when
  $\langle S_{on}^I \rangle > \langle S_{on}^{II} \rangle > \langle S_{on}^{III} \rangle$.

## Source correspondence

Corresponds to Section 6 (Eqs. (27)–(30)), Subsections 6.1–6.3 (Eqs. (31), (32), (35)), and the
unreset comparison (Fig. 3, Eq. (36)) in Subsection 6.4 of `queue_main.tex` (`arXiv:2404.08961v1`).

## Notation notes

In Eq. (29), the source paper writes $\sigma(S) = (e^{\alpha^2} - 1) e^{2\mu + \alpha^2}$ for
the variance $\sigma^2(S)$; and in Eq. (35), the source displays decimal approximations
$1.2658 \approx \Gamma(1 + 1/0.7)$ and $3.4268 \approx \Gamma(1 + 2/0.7) - \Gamma(1 + 1/0.7)^2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2404_08961

/-! ### 1. Log-Normal Service-Time Distribution -/

/-- The log-normal probability density function on $(0, \infty)$ with log-mean $\mu \in \mathbb{R}$
and log-standard-deviation $\alpha > 0$:
$f_S(t) = \frac{1}{\sqrt{2\pi}\alpha t} \exp\!\left(-\frac{(\ln t - \mu)^2}{2\alpha^2}\right)$. -/
theorem logNormalServiceDensity_eq (μ : ℝ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    logNormalPDFReal μ (Real.toNNReal (α ^ 2)) t =
      (Real.sqrt (2 * Real.pi) * α * t)⁻¹ *
        Real.exp (-((Real.log t - μ) ^ 2 / (2 * α ^ 2))) := by
  rw [logNormalPDFReal_of_pos ht, Real.coe_toNNReal (α ^ 2) (sq_nonneg α)]
  have hsqrt : Real.sqrt (2 * Real.pi * α ^ 2) = Real.sqrt (2 * Real.pi) * α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
  rw [hsqrt]
  have hfac : t * (Real.sqrt (2 * Real.pi) * α) = Real.sqrt (2 * Real.pi) * α * t := by ring
  rw [hfac, neg_div]

/-- Every log-normal measure has finite second moment (`MemLp id 2`). -/
theorem memLp_two_logNormalMeasure (μ : ℝ) (v : ℝ≥0) :
    MemLp id 2 (logNormalMeasure μ v) := by
  refine (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr ?_
  simpa using integrable_pow_logNormalMeasure μ v 2

/-- Mean of the log-normal service law with log-mean $\mu$ and log-variance $\alpha^2$:
$\langle S \rangle = e^{\mu + \alpha^2 / 2}$. -/
theorem serviceMean_logNormalMeasure (μ α : ℝ) :
    serviceMean (logNormalMeasure μ (Real.toNNReal (α ^ 2))) =
      Real.exp (μ + α ^ 2 / 2) := by
  rw [serviceMean_def, integral_id_logNormalMeasure, Real.coe_toNNReal (α ^ 2) (sq_nonneg α)]

/-- Variance of the log-normal service law with log-mean $\mu$ and log-variance $\alpha^2$:
$\sigma^2(S) = (e^{\alpha^2} - 1) e^{2\mu + \alpha^2}$. -/
theorem serviceVariance_logNormalMeasure (μ α : ℝ) :
    serviceVariance (logNormalMeasure μ (Real.toNNReal (α ^ 2))) =
      (Real.exp (α ^ 2) - 1) * Real.exp (2 * μ + α ^ 2) := by
  rw [serviceVariance_def, variance_id_logNormalMeasure, Real.coe_toNNReal (α ^ 2) (sq_nonneg α)]

/-- Squared coefficient of variation of the log-normal service law:
$CV^2 = e^{\alpha^2} - 1$, which is independent of the location parameter $\mu$. -/
theorem serviceCVSq_logNormalMeasure (μ α : ℝ) :
    serviceCVSq (logNormalMeasure μ (Real.toNNReal (α ^ 2))) = Real.exp (α ^ 2) - 1 := by
  rw [serviceCVSq_def, serviceVariance_logNormalMeasure, serviceMean_logNormalMeasure,
    ← Real.exp_nat_mul]
  have hexp : (2 : ℕ) * (μ + α ^ 2 / 2) = 2 * μ + α ^ 2 := by push_cast; ring
  rw [hexp]
  field_simp [Real.exp_ne_zero]

/-- Unit-mean specialization $\mu = -\alpha^2 / 2$ of the log-normal service law:
$\langle S \rangle = 1$. -/
theorem serviceMean_logNormalMeasure_unitMean (α : ℝ) :
    serviceMean (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) = 1 := by
  rw [serviceMean_logNormalMeasure]
  simp

/-- Variance of the unit-mean ($\mu = -\alpha^2 / 2$) log-normal service law:
$\sigma^2(S) = e^{\alpha^2} - 1$. -/
theorem serviceVariance_logNormalMeasure_unitMean (α : ℝ) :
    serviceVariance (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) =
      Real.exp (α ^ 2) - 1 := by
  rw [serviceVariance_logNormalMeasure]
  have hexp : 2 * -(α ^ 2 / 2) + α ^ 2 = 0 := by ring
  rw [hexp, Real.exp_zero, mul_one]

/-! ### 2. Case I: Deterministic Overhead ($CV_{on} = 0 < 1$) -/

/-- Mean of a deterministic overhead distribution $\delta_{s_{on}}$:
$\langle S_{on} \rangle = s_{on}$. -/
theorem serviceMean_dirac (sOn : ℝ) : serviceMean (Measure.dirac sOn) = sOn := by
  rw [serviceMean_def, integral_dirac]

/-- Variance of a deterministic overhead distribution $\delta_{s_{on}}$:
$\sigma^2(S_{on}) = 0$. -/
theorem serviceVariance_dirac (sOn : ℝ) : serviceVariance (Measure.dirac sOn) = 0 := by
  rw [serviceVariance_def, variance_dirac]

/-- Squared coefficient of variation of a deterministic overhead distribution:
$CV_{on}^2 = 0$. -/
theorem serviceCVSq_dirac (sOn : ℝ) : serviceCVSq (Measure.dirac sOn) = 0 := by
  rw [serviceCVSq_def, serviceVariance_dirac, zero_div]

/-- A deterministic overhead law satisfies $CV_{on}^2 < 1$. -/
theorem serviceCVSq_dirac_lt_one (sOn : ℝ) : serviceCVSq (Measure.dirac sOn) < 1 := by
  rw [serviceCVSq_dirac]
  exact zero_lt_one

/-- Underlying squared coefficient of variation for unit-mean log-normal service
($\mu = -\alpha^2 / 2$) and deterministic overhead $\delta_{s_{on}}$:
$CV_u^2 = \frac{e^{\alpha^2} - 1}{(1 + s_{on})^2}$. -/
theorem serviceCVSq_underlying_logNormal_dirac (α sOn : ℝ) :
    serviceCVSq
        (underlyingServiceLaw
          (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2)))
          (Measure.dirac sOn)) =
      (Real.exp (α ^ 2) - 1) / (1 + sOn) ^ 2 := by
  have hS2 : MemLp id 2 (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) :=
    memLp_two_logNormalMeasure _ _
  have hOn2 : MemLp id 2 (Measure.dirac sOn) := memLp_dirac (by simp)
  have hS1 : Integrable id (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) :=
    memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id (Measure.dirac sOn) :=
    memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  rw [serviceCVSq_underlyingServiceLaw hS2 hOn2,
    serviceVariance_logNormalMeasure_unitMean, serviceVariance_dirac,
    serviceMean_underlyingServiceLaw hS1 hOn1,
    serviceMean_logNormalMeasure_unitMean, serviceMean_dirac, add_zero]

/-! ### 3. Case II: Exponential Overhead ($CV_{on} = 1$) -/

/-- Mean of an exponential overhead distribution with rate $\gamma > 0$:
$\langle S_{on} \rangle = 1 / \gamma$. -/
theorem serviceMean_expMeasure {γ : ℝ} (hγ : 0 < γ) :
    serviceMean (expMeasure γ) = 1 / γ := by
  rw [serviceMean_def, integral_id_expMeasure hγ, one_div]

/-- Variance of an exponential overhead distribution with rate $\gamma > 0$:
$\sigma^2(S_{on}) = 1 / \gamma^2$. -/
theorem serviceVariance_expMeasure {γ : ℝ} (hγ : 0 < γ) :
    serviceVariance (expMeasure γ) = 1 / γ ^ 2 := by
  rw [serviceVariance_def, variance_id_expMeasure hγ, one_div]

/-- Squared coefficient of variation of an exponential overhead distribution with rate $\gamma > 0$:
$CV_{on}^2 = 1$. -/
theorem serviceCVSq_expMeasure {γ : ℝ} (hγ : 0 < γ) :
    serviceCVSq (expMeasure γ) = 1 := by
  rw [serviceCVSq_def, serviceVariance_expMeasure hγ, serviceMean_expMeasure hγ]
  field_simp [hγ.ne']

/-- Underlying squared coefficient of variation for unit-mean log-normal service
($\mu = -\alpha^2 / 2$) and exponential overhead with rate $\gamma > 0$:
$CV_u^2 = \frac{e^{\alpha^2} - 1 + 1/\gamma^2}{(1 + 1/\gamma)^2}$. -/
theorem serviceCVSq_underlying_logNormal_exp (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    serviceCVSq
        (underlyingServiceLaw
          (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2)))
          (expMeasure γ)) =
      (Real.exp (α ^ 2) - 1 + 1 / γ ^ 2) / (1 + 1 / γ) ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hS2 : MemLp id 2 (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) :=
    memLp_two_logNormalMeasure _ _
  have hOn2 : MemLp id 2 (expMeasure γ) := memLp_id_expMeasure hγ
  have hS1 : Integrable id (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) :=
    memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id (expMeasure γ) :=
    memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  rw [serviceCVSq_underlyingServiceLaw hS2 hOn2,
    serviceVariance_logNormalMeasure_unitMean, serviceVariance_expMeasure hγ,
    serviceMean_underlyingServiceLaw hS1 hOn1,
    serviceMean_logNormalMeasure_unitMean, serviceMean_expMeasure hγ]

/-! ### 4. Case III: Weibull Overhead ($CV_{on} > 1$) -/

/-- Density of the Weibull overhead distribution on $(0, \infty)$ with shape $k > 0$ and scale
$\nu > 0$: $f_{S_{on}}(t) = \frac{k}{\nu} \left(\frac{t}{\nu}\right)^{k - 1}
\exp\!\left(-\left(\frac{t}{\nu}\right)^k\right)$. -/
theorem weibullServiceDensity_eq {k ν t : ℝ} (hk : 0 < k) (hν : 0 < ν) (ht : 0 < t) :
    weibullPDFReal k ν t = (k / ν) * (t / ν) ^ (k - 1) * Real.exp (-(t / ν) ^ k) :=
  weibullPDFReal_of_pos hk hν ht

/-- Every Weibull measure has finite second moment (`MemLp id 2`). -/
theorem memLp_two_weibullMeasure (k ν : ℝ) : MemLp id 2 (weibullMeasure k ν) := by
  refine (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr ?_
  simpa using integrable_pow_weibullMeasure k ν 2

/-- Mean of a Weibull overhead distribution with shape $k > 0$ and scale $\nu > 0$:
$\langle S_{on} \rangle = \nu \, \Gamma(1 + 1/k)$. -/
theorem serviceMean_weibullMeasure {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) :
    serviceMean (weibullMeasure k ν) = ν * Real.Gamma (1 + 1 / k) := by
  rw [serviceMean_def, integral_id_weibullMeasure hk hν]

/-- Variance of a Weibull overhead distribution with shape $k > 0$ and scale $\nu > 0$:
$\sigma^2(S_{on}) = \nu^2 \left[\Gamma(1 + 2/k) - \Gamma(1 + 1/k)^2\right]$. -/
theorem serviceVariance_weibullMeasure {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) :
    serviceVariance (weibullMeasure k ν) =
      ν ^ 2 * (Real.Gamma (1 + 2 / k) - Real.Gamma (1 + 1 / k) ^ 2) := by
  rw [serviceVariance_def, variance_id_weibullMeasure hk hν]

/-- Squared coefficient of variation of a Weibull overhead distribution with shape $k > 0$ and
scale $\nu > 0$:
$CV_{on}^2 = \frac{\Gamma(1 + 2/k)}{\Gamma(1 + 1/k)^2} - 1$, independent of $\nu$. -/
theorem serviceCVSq_weibullMeasure {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) :
    serviceCVSq (weibullMeasure k ν) =
      Real.Gamma (1 + 2 / k) / Real.Gamma (1 + 1 / k) ^ 2 - 1 := by
  have hg1 : 0 < Real.Gamma (1 + 1 / k) := Real.Gamma_pos_of_pos (by positivity)
  rw [serviceCVSq_def, serviceVariance_weibullMeasure hk hν, serviceMean_weibullMeasure hk hν]
  field_simp [hν.ne', hg1.ne']

private lemma beta_one_add_self_eq_integral {p : ℝ} (hp : 0 < p) :
    ProbabilityTheory.beta (1 + p) (1 + p) = ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ p := by
  have hp1 : 0 < 1 + p := by linarith
  rw [ProbabilityTheory.beta_eq_betaIntegralReal (1 + p) (1 + p) hp1 hp1,
    Complex.betaIntegral]
  have hcongr :
      (Ioo (0 : ℝ) 1).EqOn
        (fun x : ℝ ↦
          (x : ℂ) ^ (((1 + p : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 + p : ℝ) : ℂ) - 1))
        (fun x : ℝ ↦ ((x ^ p * (1 - x) ^ p : ℝ) : ℂ)) := by
    intro x hx
    dsimp only
    have hsub : ((1 + p : ℝ) : ℂ) - 1 = (p : ℂ) := by push_cast; ring
    rw [hsub, ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le), Complex.ofReal_mul]
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hcongr,
    intervalIntegral.integral_ofReal, Complex.ofReal_re]

private lemma intervalIntegral_mul_one_sub :
    ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x ^ 3 / 3
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (x * (1 - x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      simpa using ((hasDerivAt_pow 3 x).div_const 3)
    have hsub : x - x ^ 2 = x * (1 - x) := by ring
    simpa [F, hsub] using h1.fun_sub h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (1 - x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]
  norm_num

private lemma one_lt_log_four : 1 < Real.log 4 := by
  have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

/-- For every shape parameter $0 < k < 1$ and scale parameter $\nu > 0$, a Weibull overhead
distribution has squared coefficient of variation strictly greater than $1$. -/
theorem one_lt_serviceCVSq_weibullMeasure {k ν : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hν : 0 < ν) :
    1 < serviceCVSq (weibullMeasure k ν) := by
  rw [serviceCVSq_weibullMeasure hk0 hν]
  set p : ℝ := 1 / k
  have hp1 : 1 < p := one_lt_one_div hk0 hk1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2k : 2 / k = 2 * p := by simp [p]; ring
  rw [h2k]
  have hg1 : 0 < Real.Gamma (1 + p) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (1 + 2 * p) := Real.Gamma_pos_of_pos (by positivity)
  suffices hbeta : Real.Gamma (1 + p) ^ 2 / Real.Gamma (1 + 2 * p) < 1 / 2 by
    have h1 : Real.Gamma (1 + p) ^ 2 * 2 < Real.Gamma (1 + 2 * p) := by
      rw [div_lt_div_iff₀ hg2 zero_lt_two] at hbeta
      simpa using hbeta
    rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ (sq_pos_of_pos hg1)]
    linarith
  have hgamma_rec : Real.Gamma ((1 + p) + (1 + p)) = (1 + 2 * p) * Real.Gamma (1 + 2 * p) := by
    have hadd : (1 + p) + (1 + p) = (1 + 2 * p) + 1 := by ring
    rw [hadd, Real.Gamma_add_one (by positivity)]
  have hrel :
      Real.Gamma (1 + p) ^ 2 / Real.Gamma (1 + 2 * p) =
        (1 + 2 * p) * ProbabilityTheory.beta (1 + p) (1 + p) := by
    rw [ProbabilityTheory.beta, hgamma_rec, sq]
    field_simp [(by positivity : (1 + 2 * p) ≠ 0), hg2.ne']
  rw [hrel, beta_one_add_self_eq_integral hp0]
  have hpt :
      ∀ x ∈ Icc (0 : ℝ) 1,
        x ^ p * (1 - x) ^ p ≤ (x * (1 - x)) * (1 / 4 : ℝ) ^ (p - 1) := by
    intro x hx
    have hx_nn : 0 ≤ x := hx.1
    have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hprod_nn : 0 ≤ x * (1 - x) := mul_nonneg hx_nn h1x_nn
    have hprod_le : x * (1 - x) ≤ 1 / 4 := by
      have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
      linarith
    calc x ^ p * (1 - x) ^ p = (x * (1 - x)) ^ p := (Real.mul_rpow hx_nn h1x_nn).symm
      _ = (x * (1 - x)) ^ (1 + (p - 1)) := by ring_nf
      _ = (x * (1 - x)) ^ (1 : ℝ) * (x * (1 - x)) ^ (p - 1) :=
          Real.rpow_add' hprod_nn (by positivity)
      _ = (x * (1 - x)) * (x * (1 - x)) ^ (p - 1) := by rw [Real.rpow_one]
      _ ≤ (x * (1 - x)) * (1 / 4 : ℝ) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hprod_nn hprod_le (sub_nonneg.mpr hp1.le))
            hprod_nn
  have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ x ^ p * (1 - x) ^ p) volume 0 1 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p * (1 - x) ^ p) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine (ContinuousOn.rpow_const continuousOn_id (fun _ _ ↦ Or.inr hp0.le)).mul ?_
      exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun _ _ ↦ Or.inr hp0.le)
    exact hcont.intervalIntegrable
  have hint_rhs :
      IntervalIntegrable (fun x : ℝ ↦ (x * (1 - x)) * (1 / 4 : ℝ) ^ (p - 1)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_le :
      ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ p ≤
        (1 / 6) * (1 / 4 : ℝ) ^ (p - 1) := by
    calc ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ p
      _ ≤ ∫ x in (0 : ℝ)..1, (x * (1 - x)) * (1 / 4 : ℝ) ^ (p - 1) :=
          intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hpt
      _ = (∫ x in (0 : ℝ)..1, x * (1 - x)) * (1 / 4 : ℝ) ^ (p - 1) :=
          intervalIntegral.integral_mul_const _ _
      _ = (1 / 6) * (1 / 4 : ℝ) ^ (p - 1) := by rw [intervalIntegral_mul_one_sub]
  have hfour_pow : (1 / 4 : ℝ) ^ (p - 1) = ((4 : ℝ) ^ (p - 1))⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
  have hgrowth : 1 + 2 * p < 3 * (4 : ℝ) ^ (p - 1) := by
    have hexp_lb : 1 + (p - 1) * Real.log 4 ≤ (4 : ℝ) ^ (p - 1) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [Real.add_one_le_exp (Real.log 4 * (p - 1))]
    have hlog_mul : p - 1 < (p - 1) * Real.log 4 :=
      lt_mul_of_one_lt_right (sub_pos.mpr hp1) one_lt_log_four
    linarith
  have hpos_den : 0 < 6 * (4 : ℝ) ^ (p - 1) := by positivity
  calc (1 + 2 * p) * ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ p
    _ ≤ (1 + 2 * p) * ((1 / 6) * (1 / 4 : ℝ) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (1 + 2 * p) / (6 * (4 : ℝ) ^ (p - 1)) := by
        rw [hfour_pow]; ring
    _ < 1 / 2 := by
        rw [div_lt_div_iff₀ hpos_den zero_lt_two]
        linarith

/-- Underlying squared coefficient of variation for unit-mean log-normal service
($\mu = -\alpha^2 / 2$) and Weibull overhead with shape $k > 0$ and scale $\nu > 0$:
$CV_u^2 = \frac{e^{\alpha^2} - 1 + \nu^2[\Gamma(1 + 2/k) - \Gamma(1 + 1/k)^2]}
{(1 + \nu\Gamma(1 + 1/k))^2}$. -/
theorem serviceCVSq_underlying_logNormal_weibull (α : ℝ) {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) :
    serviceCVSq
        (underlyingServiceLaw
          (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2)))
          (weibullMeasure k ν)) =
      (Real.exp (α ^ 2) - 1 + ν ^ 2 * (Real.Gamma (1 + 2 / k) - Real.Gamma (1 + 1 / k) ^ 2)) /
        (1 + ν * Real.Gamma (1 + 1 / k)) ^ 2 := by
  have _ : IsProbabilityMeasure (weibullMeasure k ν) :=
    isProbabilityMeasure_weibullMeasure hk hν
  have hS2 : MemLp id 2 (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) :=
    memLp_two_logNormalMeasure _ _
  have hOn2 : MemLp id 2 (weibullMeasure k ν) := memLp_two_weibullMeasure k ν
  have hS1 : Integrable id (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2))) :=
    memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn1 : Integrable id (weibullMeasure k ν) :=
    memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two)
  rw [serviceCVSq_underlyingServiceLaw hS2 hOn2,
    serviceVariance_logNormalMeasure_unitMean, serviceVariance_weibullMeasure hk hν,
    serviceMean_underlyingServiceLaw hS1 hOn1,
    serviceMean_logNormalMeasure_unitMean, serviceMean_weibullMeasure hk hν]

/-- Specialization of Case III to shape parameter $k = 0.7 = 7 / 10$, confirming $CV_{on}^2 > 1$
and giving the exact Gamma-function expression for $CV_u^2$. -/
theorem serviceCVSq_underlying_logNormal_weibull_sevenTenths (α : ℝ) {ν : ℝ} (hν : 0 < ν) :
    1 < serviceCVSq (weibullMeasure (7 / 10) ν) ∧
      serviceCVSq
          (underlyingServiceLaw
            (logNormalMeasure (-(α ^ 2 / 2)) (Real.toNNReal (α ^ 2)))
            (weibullMeasure (7 / 10) ν)) =
        (Real.exp (α ^ 2) - 1 +
            ν ^ 2 * (Real.Gamma (1 + 2 / (7 / 10)) - Real.Gamma (1 + 1 / (7 / 10)) ^ 2)) /
          (1 + ν * Real.Gamma (1 + 1 / (7 / 10))) ^ 2 :=
  ⟨one_lt_serviceCVSq_weibullMeasure (by norm_num) (by norm_num) hν,
    serviceCVSq_underlying_logNormal_weibull α (by norm_num) hν⟩

/-! ### 5. Unreset Queue-Length Comparison Across Overhead Regimes (Subsection 6.4) -/

/-- For fixed arrival rate $\lambda > 0$ and fixed squared coefficient of variation $CV_u^2 \ge 0$,
the Pollaczek–Khinchin mean queue length `pkQueueLength (lam * m) cvSq` is strictly increasing in
the mean underlying service time $m$ throughout the subcritical regime $0 < m < 1/\lambda$. -/
theorem pkQueueLength_strictMono_mean {lam cvSq m₁ m₂ : ℝ} (hlam : 0 < lam) (hcv : 0 ≤ cvSq)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hrho₂ : lam * m₂ < 1) :
    pkQueueLength (lam * m₁) cvSq < pkQueueLength (lam * m₂) cvSq := by
  have hm₂ : 0 < m₂ := hm₁.trans hm₁₂
  have hr₁_nn : 0 ≤ lam * m₁ := mul_nonneg hlam.le hm₁.le
  have hr₂_nn : 0 ≤ lam * m₂ := mul_nonneg hlam.le hm₂.le
  have hr_lt : lam * m₁ < lam * m₂ := mul_lt_mul_of_pos_left hm₁₂ hlam
  have hrho₁ : lam * m₁ < 1 := hr_lt.trans hrho₂
  exact pkQueueLength_strictMonoOn hcv ⟨hr₁_nn, hrho₁⟩ ⟨hr₂_nn, hrho₂⟩ hr_lt

/-- Without resetting ($r^* = 0$), when two $M/G/1$ queues share the same service distribution
$\mu_S$ with $\langle S \rangle > 0$ and have overhead laws $\mu_{On,1}, \mu_{On,2}$ tuned so that
both underlying service laws share the same $CV_u^2$, a strictly larger mean overhead
$\langle S_{on,1} \rangle < \langle S_{on,2} \rangle$ produces a strictly longer stationary mean
queue length $\langle N_1 \rangle < \langle N_2 \rangle$. -/
theorem mg1MeanQueueLength_strictMono_of_underlying {μS μOn₁ μOn₂ : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μOn₁] [IsProbabilityMeasure μOn₂]
    (hS2 : MemLp id 2 μS) (hOn₁2 : MemLp id 2 μOn₁) (hOn₂2 : MemLp id 2 μOn₂)
    (hSmean : 0 < serviceMean μS) (hOn₁mean : 0 ≤ serviceMean μOn₁)
    (hOn_lt : serviceMean μOn₁ < serviceMean μOn₂)
    (hcv_eq : serviceCVSq (underlyingServiceLaw μS μOn₁) =
      serviceCVSq (underlyingServiceLaw μS μOn₂))
    {lam : ℝ} (hlam : 0 < lam)
    (hrho₂ : mg1TrafficIntensity lam (underlyingServiceLaw μS μOn₂) < 1) :
    mg1MeanQueueLength lam (underlyingServiceLaw μS μOn₁) <
      mg1MeanQueueLength lam (underlyingServiceLaw μS μOn₂) := by
  have _ : IsProbabilityMeasure (underlyingServiceLaw μS μOn₁) :=
    isProbabilityMeasure_underlyingServiceLaw
  have _ : IsProbabilityMeasure (underlyingServiceLaw μS μOn₂) :=
    isProbabilityMeasure_underlyingServiceLaw
  have hS1 : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hOn₁1 : Integrable id μOn₁ := memLp_one_iff_integrable.mp (hOn₁2.mono_exponent one_le_two)
  have hOn₂1 : Integrable id μOn₂ := memLp_one_iff_integrable.mp (hOn₂2.mono_exponent one_le_two)
  have hSu₁2 : MemLp id 2 (underlyingServiceLaw μS μOn₁) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μS.prod μOn₁) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable.aestronglyMeasurable
    rw [underlyingServiceLaw_def, memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact (hS2.comp_fst μOn₁).add (hOn₁2.comp_snd μS)
  have hSu₂2 : MemLp id 2 (underlyingServiceLaw μS μOn₂) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μS.prod μOn₂) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable.aestronglyMeasurable
    rw [underlyingServiceLaw_def, memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact (hS2.comp_fst μOn₂).add (hOn₂2.comp_snd μS)
  have hm₁_eq : serviceMean (underlyingServiceLaw μS μOn₁) =
      serviceMean μS + serviceMean μOn₁ := serviceMean_underlyingServiceLaw hS1 hOn₁1
  have hm₂_eq : serviceMean (underlyingServiceLaw μS μOn₂) =
      serviceMean μS + serviceMean μOn₂ := serviceMean_underlyingServiceLaw hS1 hOn₂1
  have hm₁_pos : 0 < serviceMean (underlyingServiceLaw μS μOn₁) := by linarith
  have hm₁₂ : serviceMean (underlyingServiceLaw μS μOn₁) <
      serviceMean (underlyingServiceLaw μS μOn₂) := by linarith
  have hrho₂_mul : lam * serviceMean (underlyingServiceLaw μS μOn₂) < 1 := by
    simpa [mg1TrafficIntensity_def, serviceMean_def] using hrho₂
  have hrho₁_mul : lam * serviceMean (underlyingServiceLaw μS μOn₁) < 1 :=
    (mul_lt_mul_of_pos_left hm₁₂ hlam).trans hrho₂_mul
  have hrho₁ : mg1TrafficIntensity lam (underlyingServiceLaw μS μOn₁) < 1 := by
    simpa [mg1TrafficIntensity_def, serviceMean_def] using hrho₁_mul
  have hcv_nn : 0 ≤ serviceCVSq (underlyingServiceLaw μS μOn₁) := by
    rw [serviceCVSq_def, serviceVariance_def]
    exact div_nonneg (variance_nonneg id _) (sq_nonneg _)
  rw [mg1MeanQueueLength_eq_pkQueueLength hSu₁2 hm₁_pos.ne' hlam hrho₁,
    mg1MeanQueueLength_eq_pkQueueLength hSu₂2 (hm₁_pos.trans hm₁₂).ne' hlam hrho₂,
    mg1TrafficIntensity_def, mg1TrafficIntensity_def, ← serviceMean_def, ← serviceMean_def,
    ← hcv_eq]
  exact pkQueueLength_strictMono_mean hlam hcv_nn hm₁_pos hm₁₂ hrho₂_mul

/-- Unreset ordering $\langle N_{r^*=0}^I \rangle > \langle N_{r^*=0}^{II} \rangle >
\langle N_{r^*=0}^{III} \rangle$ across deterministic (Case I), exponential (Case II), and
Weibull ($k = 7/10$, Case III) overhead distributions paired with unit-mean log-normal service
times tuned to a common $CV_u^2$ whenever $\langle S_{on}^I \rangle > \langle S_{on}^{II} \rangle
> \langle S_{on}^{III} \rangle > 0$. -/
theorem mg1MeanQueueLength_unreset_order_three_cases
    {α₁ α₂ α₃ sOn₁ γ₂ ν₃ lam : ℝ} (hγ₂ : 0 < γ₂) (hν₃ : 0 < ν₃) (hlam : 0 < lam)
    (hmean_ord₁₂ : 1 / γ₂ < sOn₁)
    (hmean_ord₂₃ : ν₃ * Real.Gamma (1 + 1 / (7 / 10)) < 1 / γ₂)
    (hcv₁₂ :
      serviceCVSq
          (underlyingServiceLaw
            (logNormalMeasure (-(α₁ ^ 2 / 2)) (Real.toNNReal (α₁ ^ 2)))
            (Measure.dirac sOn₁)) =
        serviceCVSq
          (underlyingServiceLaw
            (logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2)))
            (expMeasure γ₂)))
    (hcv₂₃ :
      serviceCVSq
          (underlyingServiceLaw
            (logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2)))
            (expMeasure γ₂)) =
        serviceCVSq
          (underlyingServiceLaw
            (logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2)))
            (weibullMeasure (7 / 10) ν₃)))
    (hrho₁ : lam * (1 + sOn₁) < 1) :
    let μSu₁ := underlyingServiceLaw
      (logNormalMeasure (-(α₁ ^ 2 / 2)) (Real.toNNReal (α₁ ^ 2))) (Measure.dirac sOn₁)
    let μSu₂ := underlyingServiceLaw
      (logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2))) (expMeasure γ₂)
    let μSu₃ := underlyingServiceLaw
      (logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2))) (weibullMeasure (7 / 10) ν₃)
    mg1MeanQueueLength lam μSu₃ < mg1MeanQueueLength lam μSu₂ ∧
      mg1MeanQueueLength lam μSu₂ < mg1MeanQueueLength lam μSu₁ := by
  intro μSu₁ μSu₂ μSu₃
  have hk0 : (0 : ℝ) < 7 / 10 := by norm_num
  have _ : IsProbabilityMeasure (expMeasure γ₂) := isProbabilityMeasure_expMeasure hγ₂
  have _ : IsProbabilityMeasure (weibullMeasure (7 / 10) ν₃) :=
    isProbabilityMeasure_weibullMeasure hk0 hν₃
  have _ : IsProbabilityMeasure μSu₁ := isProbabilityMeasure_underlyingServiceLaw
  have _ : IsProbabilityMeasure μSu₂ := isProbabilityMeasure_underlyingServiceLaw
  have _ : IsProbabilityMeasure μSu₃ := isProbabilityMeasure_underlyingServiceLaw
  have hS₁2 : MemLp id 2 (logNormalMeasure (-(α₁ ^ 2 / 2)) (Real.toNNReal (α₁ ^ 2))) :=
    memLp_two_logNormalMeasure _ _
  have hS₂2 : MemLp id 2 (logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2))) :=
    memLp_two_logNormalMeasure _ _
  have hS₃2 : MemLp id 2 (logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2))) :=
    memLp_two_logNormalMeasure _ _
  have hOn₁2 : MemLp id 2 (Measure.dirac sOn₁) := memLp_dirac (by simp)
  have hOn₂2 : MemLp id 2 (expMeasure γ₂) := memLp_id_expMeasure hγ₂
  have hOn₃2 : MemLp id 2 (weibullMeasure (7 / 10) ν₃) := memLp_two_weibullMeasure _ _
  have hSu₁2 : MemLp id 2 μSu₁ := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2)
        ((logNormalMeasure (-(α₁ ^ 2 / 2)) (Real.toNNReal (α₁ ^ 2))).prod
          (Measure.dirac sOn₁)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable.aestronglyMeasurable
    dsimp only [μSu₁]
    rw [underlyingServiceLaw_def, memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact (hS₁2.comp_fst _).add (hOn₁2.comp_snd _)
  have hSu₂2 : MemLp id 2 μSu₂ := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2)
        ((logNormalMeasure (-(α₂ ^ 2 / 2)) (Real.toNNReal (α₂ ^ 2))).prod
          (expMeasure γ₂)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable.aestronglyMeasurable
    dsimp only [μSu₂]
    rw [underlyingServiceLaw_def, memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact (hS₂2.comp_fst _).add (hOn₂2.comp_snd _)
  have hSu₃2 : MemLp id 2 μSu₃ := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2)
        ((logNormalMeasure (-(α₃ ^ 2 / 2)) (Real.toNNReal (α₃ ^ 2))).prod
          (weibullMeasure (7 / 10) ν₃)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable.aestronglyMeasurable
    dsimp only [μSu₃]
    rw [underlyingServiceLaw_def, memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact (hS₃2.comp_fst _).add (hOn₃2.comp_snd _)
  have hm₁ : serviceMean μSu₁ = 1 + sOn₁ := by
    dsimp only [μSu₁]
    rw [serviceMean_underlyingServiceLaw
        (memLp_one_iff_integrable.mp (hS₁2.mono_exponent one_le_two))
        (memLp_one_iff_integrable.mp (hOn₁2.mono_exponent one_le_two)),
      serviceMean_logNormalMeasure_unitMean, serviceMean_dirac]
  have hm₂ : serviceMean μSu₂ = 1 + 1 / γ₂ := by
    dsimp only [μSu₂]
    rw [serviceMean_underlyingServiceLaw
        (memLp_one_iff_integrable.mp (hS₂2.mono_exponent one_le_two))
        (memLp_one_iff_integrable.mp (hOn₂2.mono_exponent one_le_two)),
      serviceMean_logNormalMeasure_unitMean, serviceMean_expMeasure hγ₂]
  have hm₃ : serviceMean μSu₃ = 1 + ν₃ * Real.Gamma (1 + 1 / (7 / 10)) := by
    dsimp only [μSu₃]
    rw [serviceMean_underlyingServiceLaw
        (memLp_one_iff_integrable.mp (hS₃2.mono_exponent one_le_two))
        (memLp_one_iff_integrable.mp (hOn₃2.mono_exponent one_le_two)),
      serviceMean_logNormalMeasure_unitMean, serviceMean_weibullMeasure hk0 hν₃]
  have hm₃_pos : 0 < serviceMean μSu₃ := by
    have hg : 0 < Real.Gamma (1 + 1 / (7 / 10)) := Real.Gamma_pos_of_pos (by norm_num)
    linarith [mul_pos hν₃ hg]
  have hm₃₂ : serviceMean μSu₃ < serviceMean μSu₂ := by linarith
  have hm₂₁ : serviceMean μSu₂ < serviceMean μSu₁ := by linarith
  have hrho₁_mul : lam * serviceMean μSu₁ < 1 := by simpa [hm₁] using hrho₁
  have hrho₂_mul : lam * serviceMean μSu₂ < 1 :=
    (mul_lt_mul_of_pos_left hm₂₁ hlam).trans hrho₁_mul
  have hrho₃_mul : lam * serviceMean μSu₃ < 1 :=
    (mul_lt_mul_of_pos_left hm₃₂ hlam).trans hrho₂_mul
  have hrho₁' : mg1TrafficIntensity lam μSu₁ < 1 := by
    simpa [mg1TrafficIntensity_def, serviceMean_def] using hrho₁_mul
  have hrho₂' : mg1TrafficIntensity lam μSu₂ < 1 := by
    simpa [mg1TrafficIntensity_def, serviceMean_def] using hrho₂_mul
  have hrho₃' : mg1TrafficIntensity lam μSu₃ < 1 := by
    simpa [mg1TrafficIntensity_def, serviceMean_def] using hrho₃_mul
  have hcv₃_nn : 0 ≤ serviceCVSq μSu₃ := by
    rw [serviceCVSq_def, serviceVariance_def]
    exact div_nonneg (variance_nonneg id _) (sq_nonneg _)
  have hcv₂_nn : 0 ≤ serviceCVSq μSu₂ := by
    rw [serviceCVSq_def, serviceVariance_def]
    exact div_nonneg (variance_nonneg id _) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [mg1MeanQueueLength_eq_pkQueueLength hSu₃2 hm₃_pos.ne' hlam hrho₃',
      mg1MeanQueueLength_eq_pkQueueLength hSu₂2 (hm₃_pos.trans hm₃₂).ne' hlam hrho₂',
      mg1TrafficIntensity_def, mg1TrafficIntensity_def, ← serviceMean_def, ← serviceMean_def]
    have hcv_eq : serviceCVSq μSu₃ = serviceCVSq μSu₂ := hcv₂₃.symm
    rw [← hcv_eq]
    exact pkQueueLength_strictMono_mean hlam hcv₃_nn hm₃_pos hm₃₂ hrho₂_mul
  · rw [mg1MeanQueueLength_eq_pkQueueLength hSu₂2 (hm₃_pos.trans hm₃₂).ne' hlam hrho₂',
      mg1MeanQueueLength_eq_pkQueueLength hSu₁2 ((hm₃_pos.trans hm₃₂).trans hm₂₁).ne' hlam hrho₁',
      mg1TrafficIntensity_def, mg1TrafficIntensity_def, ← serviceMean_def, ← serviceMean_def]
    have hcv_eq : serviceCVSq μSu₂ = serviceCVSq μSu₁ := hcv₁₂.symm
    rw [← hcv_eq]
    exact pkQueueLength_strictMono_mean hlam hcv₂_nn (hm₃_pos.trans hm₃₂) hm₂₁ hrho₁_mul

end Papers.arxiv_2404_08961
