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

public import Papers.arxiv_2404_08961.Basic
public import Mathlib.Probability.Moments.MGFAnalytic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pollaczek–Khinchin Monotonicity, Laplace Asymptotics, and Moment Identities

This module extends `Papers.arxiv_2404_08961.Basic` with the Section 2 Pollaczek–Khinchin
behavioral properties (strict monotonicity in utilization $\rho$, divergence as $\rho \to 1^-$,
and sign of the variability contribution $CV_u^2 - 1$), constructive $L^2$ and nonnegative Laplace
properties of `resetServiceLaw`, universal positive-rate Laplace derivatives and right-hand Taylor
asymptotics at $r \to 0^+$ for arbitrary $L^2$ nonnegative service laws, and the Appendix A higher
moment formula via iterated derivatives of the Laplace transform.

## Main declarations

* `Papers.arxiv_2404_08961.pkQueueLength`,
  `Papers.arxiv_2404_08961.pkQueueLength_strictMonoOn`,
  `Papers.arxiv_2404_08961.tendsto_pkQueueLength_atTop`:
  Pollaczek–Khinchin mean queue-length functional, strict monotonicity on $[0, 1)$, and divergence
  as $\rho \to 1^-$.
* `Papers.arxiv_2404_08961.serviceLaplace_resetServiceLaw`,
  `Papers.arxiv_2404_08961.serviceMean_resetServiceLaw`,
  `Papers.arxiv_2404_08961.serviceSecondMoment_resetServiceLaw`,
  `Papers.arxiv_2404_08961.mg1MeanQueueLength_resetServiceLaw_eq_pk`:
  Laplace transform, first two moments, and Pollaczek–Khinchin queue length directly on the
  constructive measure `resetServiceLaw`.
* `Papers.arxiv_2404_08961.hasDerivAt_serviceLaplace_of_pos`,
  `Papers.arxiv_2404_08961.hasDerivAt_deriv_serviceLaplace_of_pos`,
  `Papers.arxiv_2404_08961.tendsto_one_sub_serviceLaplace_div`,
  `Papers.arxiv_2404_08961.tendsto_serviceLaplace_taylor2`:
  smoothness of $\widetilde{S}(r)$ on $(0, \infty)$ for nonnegative laws and $O(r^2)$ right-hand
  expansion at $r \to 0^+$ under $L^2$ without requiring negative-argument exponential moments.
* `Papers.arxiv_2404_08961.iteratedDeriv_serviceLaplace_zero`:
  Appendix A moment formula $\langle Z^n \rangle = (-1)^n \widetilde{Z}^{(n)}(0)$.

## Source correspondence

Corresponds to Section `\label{model}` remarks following `\label{PK-1}`, Section `\label{Sec 3}`,
and Appendix `\label{appa}` in `queue_main.tex`
(`arXiv:2404.08961v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2404_08961

/-! ### 1. Pollaczek–Khinchin Monotonicity, Divergence, and Variability Sign -/

/-- Pollaczek–Khinchin queue-length functional
$\mathrm{PK}(\rho, CV^2) = \frac{\rho}{1 - \rho} + \frac{\rho^2}{2(1 - \rho)}(CV^2 - 1)$. -/
def pkQueueLength (rho cvSq : ℝ) : ℝ :=
  rho / (1 - rho) + rho ^ 2 / (2 * (1 - rho)) * (cvSq - 1)

/-- Definitional unfolding of `pkQueueLength`. -/
lemma pkQueueLength_def (rho cvSq : ℝ) :
    pkQueueLength rho cvSq = rho / (1 - rho) + rho ^ 2 / (2 * (1 - rho)) * (cvSq - 1) := by
  rfl

/-- Connection between `mg1MeanQueueLength` and `pkQueueLength`. -/
theorem mg1MeanQueueLength_eq_pkQueueLength {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : serviceMean μS ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    mg1MeanQueueLength lam μS =
      pkQueueLength (mg1TrafficIntensity lam μS) (serviceCVSq μS) := by
  rw [pkQueueLength_def]
  exact mg1MeanQueueLength_eq_pk hS2 hmean hlam hrho

/-- For any squared coefficient of variation $CV^2 \ge 0$, the Pollaczek–Khinchin mean queue length
`pkQueueLength ρ cvSq` is strictly increasing in utilization $\rho \in [0, 1)$. -/
theorem pkQueueLength_strictMonoOn {cvSq : ℝ} (hcv : 0 ≤ cvSq) :
    StrictMonoOn (fun rho ↦ pkQueueLength rho cvSq) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1m1 : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
  have h1m2 : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
  have hle1 : 1 - r₁ ≤ 1 := sub_le_self 1 hr₁.1
  have hle2 : 1 - r₂ ≤ 1 := sub_le_self 1 hr₂.1
  have hprod_pos : 0 < (1 - r₁) * (1 - r₂) := mul_pos h1m1 h1m2
  have hprod_le : (1 - r₁) * (1 - r₂) ≤ 1 := by nlinarith
  have hmix_nn : 0 ≤ r₁ + r₂ - r₁ * r₂ := by
    have heq : r₁ + r₂ - r₁ * r₂ = 1 - (1 - r₁) * (1 - r₂) := by ring
    linarith
  have hmix_lt : r₁ + r₂ - r₁ * r₂ < 1 := by
    have heq : r₁ + r₂ - r₁ * r₂ = 1 - (1 - r₁) * (1 - r₂) := by ring
    linarith
  have hnum_pos : 0 < 2 + (cvSq - 1) * (r₁ + r₂ - r₁ * r₂) := by
    have h1 : -1 * (r₁ + r₂ - r₁ * r₂) ≤ (cvSq - 1) * (r₁ + r₂ - r₁ * r₂) :=
      mul_le_mul_of_nonneg_right (by linarith) hmix_nn
    linarith
  have hdiff : pkQueueLength r₂ cvSq - pkQueueLength r₁ cvSq =
      (r₂ - r₁) * (2 + (cvSq - 1) * (r₁ + r₂ - r₁ * r₂)) / (2 * (1 - r₁) * (1 - r₂)) := by
    simp only [pkQueueLength_def]
    field_simp [h1m1.ne', h1m2.ne']
    ring
  have hpos_diff : 0 < pkQueueLength r₂ cvSq - pkQueueLength r₁ cvSq := by
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr hlt) hnum_pos) (by positivity)
  linarith

/-- For fixed service distribution with $\langle S_u \rangle > 0$, the stationary mean queue length
increases strictly with arrival rate $\lambda$ throughout the subcritical regime $\rho < 1$. -/
theorem mg1MeanQueueLength_strictMono_lam {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : 0 < serviceMean μS) {lam₁ lam₂ : ℝ}
    (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) (hrho₂ : mg1TrafficIntensity lam₂ μS < 1) :
    mg1MeanQueueLength lam₁ μS < mg1MeanQueueLength lam₂ μS := by
  have hlam₂ : 0 < lam₂ := h1.trans h12
  have hr₁_nn : 0 ≤ mg1TrafficIntensity lam₁ μS := by
    rw [mg1TrafficIntensity_def, ← serviceMean_def]
    exact mul_nonneg h1.le hmean.le
  have hr₂_nn : 0 ≤ mg1TrafficIntensity lam₂ μS := by
    rw [mg1TrafficIntensity_def, ← serviceMean_def]
    exact mul_nonneg hlam₂.le hmean.le
  have hr_lt : mg1TrafficIntensity lam₁ μS < mg1TrafficIntensity lam₂ μS := by
    rw [mg1TrafficIntensity_def, mg1TrafficIntensity_def, ← serviceMean_def]
    exact mul_lt_mul_of_pos_right h12 hmean
  have hrho₁ : mg1TrafficIntensity lam₁ μS < 1 := hr_lt.trans hrho₂
  have hcv : 0 ≤ serviceCVSq μS := by
    rw [serviceCVSq_def, serviceVariance_def]
    exact div_nonneg (variance_nonneg id μS) (sq_nonneg _)
  rw [mg1MeanQueueLength_eq_pkQueueLength hS2 hmean.ne' h1 hrho₁,
    mg1MeanQueueLength_eq_pkQueueLength hS2 hmean.ne' hlam₂ hrho₂]
  exact pkQueueLength_strictMonoOn hcv ⟨hr₁_nn, hrho₁⟩ ⟨hr₂_nn, hrho₂⟩ hr_lt

/-- Divergence of the Pollaczek–Khinchin mean queue length as $\rho \to 1^-$ for any
$CV^2 \ge 0$. -/
theorem tendsto_pkQueueLength_atTop {cvSq : ℝ} (hcv : 0 ≤ cvSq) :
    Tendsto (fun rho ↦ pkQueueLength rho cvSq) (𝓝[<] 1) atTop := by
  have hdiv : Tendsto (fun rho : ℝ ↦ 1 / (4 * (1 - rho))) (𝓝[<] 1) atTop := by
    have hid_lt : Tendsto (fun rho : ℝ ↦ rho) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1m : Tendsto (fun rho : ℝ ↦ 1 - rho) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid_lt
      · filter_upwards [self_mem_nhdsWithin] with rho hlt
        exact sub_pos.mpr hlt
    have hmul : Tendsto (fun rho : ℝ ↦ 4 * (1 - rho)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
          (tendsto_nhdsWithin_iff.mp h1m).1
      · filter_upwards [self_mem_nhdsWithin] with rho hlt
        exact mul_pos (by norm_num) (sub_pos.mpr hlt)
    have hcomp := tendsto_inv_nhdsGT_zero.comp hmul
    refine hcomp.congr fun rho ↦ ?_
    simp [one_div]
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hdiv
  have hmem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Ioi (1 / 2), isOpen_Ioi.mem_nhds (by norm_num), ?_⟩
    intro x hx
    exact ⟨hx.1, hx.2⟩
  filter_upwards [hmem] with rho hrho
  have hr_half : 1 / 2 < rho := hrho.1
  have hr_lt1 : rho < 1 := hrho.2
  have h1m : 0 < 1 - rho := sub_pos.mpr hr_lt1
  have hfac : 1 ≤ 2 + (cvSq - 1) * rho := by
    have : -1 * rho ≤ (cvSq - 1) * rho := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hpk : pkQueueLength rho cvSq = rho * (2 + (cvSq - 1) * rho) / (2 * (1 - rho)) := by
    rw [pkQueueLength_def]
    field_simp [h1m.ne']
  rw [hpk]
  have hnum : 1 / 2 ≤ rho * (2 + (cvSq - 1) * rho) := by
    calc (1 / 2 : ℝ) ≤ rho := hr_half.le
      _ = rho * 1 := (mul_one rho).symm
      _ ≤ rho * (2 + (cvSq - 1) * rho) := mul_le_mul_of_nonneg_left hfac (by linarith)
  have hquarter : 1 / (4 * (1 - rho)) = (1 / 2) / (2 * (1 - rho)) := by
    field_simp [h1m.ne']
    norm_num
  calc 1 / (4 * (1 - rho)) = (1 / 2) / (2 * (1 - rho)) := hquarter
    _ ≤ rho * (2 + (cvSq - 1) * rho) / (2 * (1 - rho)) :=
        div_le_div_of_nonneg_right hnum (by positivity)

/-- When $CV_u < 1$ and $0 < \rho < 1$, fluctuations strictly shorten the queue relative to the
baseline $\rho / (1 - \rho)$. -/
theorem mg1MeanQueueLength_lt_mm1_of_cvSq_lt_one {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : serviceMean μS ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hrho_pos : 0 < mg1TrafficIntensity lam μS) (hrho : mg1TrafficIntensity lam μS < 1)
    (hcv : serviceCVSq μS < 1) :
    mg1MeanQueueLength lam μS <
      mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) := by
  rw [mg1MeanQueueLength_eq_pk hS2 hmean hlam hrho]
  have hcoef : 0 < (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) :=
    div_pos (sq_pos_of_pos hrho_pos) (mul_pos two_pos (sub_pos.mpr hrho))
  have hneg : (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
      (serviceCVSq μS - 1) < 0 :=
    mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hcv)
  linarith

/-- When $CV_u > 1$ and $0 < \rho < 1$, fluctuations strictly lengthen the queue relative to the
baseline $\rho / (1 - \rho)$. -/
theorem mm1_lt_mg1MeanQueueLength_of_one_lt_cvSq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : serviceMean μS ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hrho_pos : 0 < mg1TrafficIntensity lam μS) (hrho : mg1TrafficIntensity lam μS < 1)
    (hcv : 1 < serviceCVSq μS) :
    mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) <
      mg1MeanQueueLength lam μS := by
  rw [mg1MeanQueueLength_eq_pk hS2 hmean hlam hrho]
  have hcoef : 0 < (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) :=
    div_pos (sq_pos_of_pos hrho_pos) (mul_pos two_pos (sub_pos.mpr hrho))
  have hpos_term : 0 < (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
      (serviceCVSq μS - 1) :=
    mul_pos hcoef (sub_pos.mpr hcv)
  linarith

/-! ### 2. Nonnegative Laplace Integrability and Constructive `resetServiceLaw` Corollaries -/

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ not_le.mp hx) hμ

/-- Any finite measure supported on $[0, \infty)$ integrates $x \mapsto e^{-px}$ for all
$p \ge 0$. -/
theorem integrable_exp_neg_of_Iio_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ℝ ↦ Real.exp (-(p * x))) μ := by
  refine Integrable.of_bound (by fun_prop) (C := 1) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp hx))

/-- For a probability measure on $[0, \infty)$ and $p \ge 0$, $0 < \widetilde{Z}(p) \le 1$. -/
theorem serviceLaplace_pos_of_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {p : ℝ} (hp : 0 ≤ p) :
    0 < serviceLaplace μ p ∧ serviceLaplace μ p ≤ 1 := by
  have hint := integrable_exp_neg_of_Iio_zero hμ hp
  have hpos : 0 < serviceLaplace μ p := by
    rw [serviceLaplace_apply, integral_pos_iff_support_of_nonneg
      (fun x ↦ (Real.exp_pos _).le) hint]
    have hsupp : Function.support (fun x : ℝ ↦ Real.exp (-(p * x))) = univ := by
      ext x; simp
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hle : serviceLaplace μ p ≤ 1 := by
    rw [serviceLaplace_apply]
    have hae : ∀ᵐ x ∂μ, Real.exp (-(p * x)) ≤ (1 : ℝ) := by
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp hx))
    calc ∫ x, Real.exp (-(p * x)) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
          integral_mono_ae hint (integrable_const 1) hae
      _ = 1 := by simp
  exact ⟨hpos, hle⟩

/-- If $Z \ge 0$ a.e. and $\Pr(Z > 0) > 0$, then $\widetilde{Z}(p) < 1$ for every $p > 0$. -/
theorem serviceLaplace_lt_one_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hpos_tail : 0 < μ (Ioi 0)) {p : ℝ} (hp : 0 < p) :
    serviceLaplace μ p < 1 := by
  have hint := integrable_exp_neg_of_Iio_zero hμ hp.le
  have hsub : Integrable (fun x : ℝ ↦ 1 - Real.exp (-(p * x))) μ :=
    (integrable_const 1).sub hint
  have hdiff_pos : 0 < ∫ x, (1 - Real.exp (-(p * x))) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsub_set : Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ ↦ 1 - Real.exp (-(p * x))) := by
        intro x hx
        simp only [Function.mem_support, ne_eq, sub_eq_zero]
        have hexp : Real.exp (-(p * x)) < 1 :=
          Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hp hx))
        exact hexp.ne'
      exact lt_of_lt_of_le hpos_tail (measure_mono hsub_set)
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hx)))
    · exact hsub
  have heq : ∫ x, (1 - Real.exp (-(p * x))) ∂μ = 1 - serviceLaplace μ p := by
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul,
      serviceLaplace_apply]
  linarith

/-- A nonnegative random variable with positive mean satisfies $\Pr(Z > 0) > 0$. -/
theorem pos_Ioi_zero_of_mean_pos {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hmean : 0 < serviceMean μ) :
    0 < μ (Ioi 0) := by
  by_contra h0
  have hnull : μ (Ioi 0) = 0 := le_antisymm (not_lt.mp h0) (by positivity)
  have hae_nonpos : ∀ᵐ x ∂μ, x ≤ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ not_le.mp hx) hnull
  have hae_zero : ∀ᵐ x ∂μ, x = 0 := by
    filter_upwards [hae_nonpos, ae_nonneg_of_Iio_zero hμ] with x h1 h2
    exact le_antisymm h1 h2
  have hmean0 : serviceMean μ = 0 := by
    rw [serviceMean_def, integral_congr_ae hae_zero, integral_zero]
  exact hmean.ne' hmean0

/-- Laplace transform of the constructive renewal law `resetServiceLaw μS μR μOn` for any $p \ge 0$
when $S, R, S_{on}$ are nonnegative a.e. and $\Pr(S < R) > 0$. -/
theorem serviceLaplace_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS0 : μS (Iio 0) = 0) (hR0 : μR (Iio 0) = 0) (hOn0 : μOn (Iio 0) = 0)
    (hpos : 0 < (μS.prod μR) {q : ℝ × ℝ | q.1 < q.2}) {p : ℝ} (hp : 0 ≤ p) :
    let succLap := ∫ q : ℝ × ℝ in {q | q.1 < q.2}, Real.exp (-(p * q.1)) ∂(μS.prod μR)
    let failLap := ∫ q : ℝ × ℝ in {q | q.2 ≤ q.1}, Real.exp (-(p * q.2)) ∂(μS.prod μR)
    serviceLaplace (resetServiceLaw μS μR μOn) p =
      (succLap * serviceLaplace μOn p) / (1 - failLap * serviceLaplace μOn p) ∧
      1 - failLap * serviceLaplace μOn p ≠ 0 := by
  have _ : IsProbabilityMeasure (resetServiceLaw μS μR μOn) :=
    isProbabilityMeasure_resetServiceLaw hpos
  have hSR0 : resetServiceLaw μS μR μOn (Iio 0) = 0 := resetServiceLaw_Iio_zero hS0 hR0 hOn0
  exact serviceLaplace_of_isResetServiceLaw (isResetServiceLaw_resetServiceLaw hpos)
    (integrable_exp_neg_of_Iio_zero hOn0 hp)
    (integrable_exp_neg_of_Iio_zero hSR0 hp)
    (integrable_exp_neg_of_Iio_zero hS0 hp)
    (integrable_exp_neg_of_Iio_zero hR0 hp)
    hpos

/-- First moment of `resetServiceLaw μS μR μOn` directly from $L^2$ hypotheses on $S, R, S_{on}$
and $\Pr(S < R) > 0$. -/
theorem serviceMean_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn)
    (hpos : 0 < (μS.prod μR) {q : ℝ × ℝ | q.1 < q.2}) :
    serviceMean (resetServiceLaw μS μR μOn) =
      ((∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)) + serviceMean μOn) /
        (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} := by
  have _ : IsProbabilityMeasure (resetServiceLaw μS μR μOn) :=
    isProbabilityMeasure_resetServiceLaw hpos
  have hprob : 0 < (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  exact serviceMean_of_isResetServiceLaw (isResetServiceLaw_resetServiceLaw hpos)
    (memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two))
    (memLp_one_iff_integrable.mp (hR2.mono_exponent one_le_two))
    (memLp_one_iff_integrable.mp (hOn2.mono_exponent one_le_two))
    (integrable_id_resetServiceLaw hS2 hR2 hOn2 hpos) hprob

/-- Second moment of `resetServiceLaw μS μR μOn` directly from $L^2$ hypotheses on $S, R, S_{on}$
and $\Pr(S < R) > 0$. -/
theorem serviceSecondMoment_resetServiceLaw {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn)
    (hpos : 0 < (μS.prod μR) {q : ℝ × ℝ | q.1 < q.2}) :
    let pSucc := (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2}
    let pFail := (μS.prod μR).real {q : ℝ × ℝ | q.2 ≤ q.1}
    let minMean := ∫ q : ℝ × ℝ, min q.1 q.2 ∂(μS.prod μR)
    let rFailMean := ∫ q : ℝ × ℝ in {q | q.2 ≤ q.1}, q.2 ∂(μS.prod μR)
    serviceSecondMoment (resetServiceLaw μS μR μOn) =
      (∫ z : (ℝ × ℝ) × ℝ, (min z.1.1 z.1.2 + z.2) ^ 2 ∂((μS.prod μR).prod μOn)) / pSucc +
        2 * (rFailMean + pFail * serviceMean μOn) * (minMean + serviceMean μOn) / pSucc ^ 2 := by
  have _ : IsProbabilityMeasure (resetServiceLaw μS μR μOn) :=
    isProbabilityMeasure_resetServiceLaw hpos
  have hprob : 0 < (μS.prod μR).real {q : ℝ × ℝ | q.1 < q.2} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  exact serviceSecondMoment_of_isResetServiceLaw (isResetServiceLaw_resetServiceLaw hpos)
    hS2 hR2 hOn2 (memLp_two_resetServiceLaw hS2 hR2 hOn2 hpos) hprob

/-- Pollaczek–Khinchin formula directly on the constructive renewal service-time distribution
`resetServiceLaw μS μR μOn`. -/
theorem mg1MeanQueueLength_resetServiceLaw_eq_pk {μS μR μOn : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μR] [IsProbabilityMeasure μOn]
    (hS2 : MemLp id 2 μS) (hR2 : MemLp id 2 μR) (hOn2 : MemLp id 2 μOn)
    (hpos : 0 < (μS.prod μR) {q : ℝ × ℝ | q.1 < q.2})
    (hmean : serviceMean (resetServiceLaw μS μR μOn) ≠ 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hrho : mg1TrafficIntensity lam (resetServiceLaw μS μR μOn) < 1) :
    mg1MeanQueueLength lam (resetServiceLaw μS μR μOn) =
      pkQueueLength (mg1TrafficIntensity lam (resetServiceLaw μS μR μOn))
        (serviceCVSq (resetServiceLaw μS μR μOn)) := by
  have _ : IsProbabilityMeasure (resetServiceLaw μS μR μOn) :=
    isProbabilityMeasure_resetServiceLaw hpos
  exact mg1MeanQueueLength_eq_pkQueueLength (memLp_two_resetServiceLaw hS2 hR2 hOn2 hpos)
    hmean hlam hrho

/-! ### 3. Laplace Derivatives on $(0, \infty)$, Right Asymptotics at $0^+$, and Appendix A -/

private lemma pow_mul_exp_neg_le_const {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-(r * x)) ≤ (k.factorial : ℝ) / r ^ k := by
  have hexp := Real.pow_div_factorial_le_exp (r * x) (mul_nonneg hr.le hx) k
  have hpos_fac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpos_rk : 0 < r ^ k := pow_pos hr k
  have hmul : (r * x) ^ k ≤ (k.factorial : ℝ) * Real.exp (r * x) := by
    rwa [div_le_iff₀ hpos_fac, mul_comm (Real.exp (r * x)) _] at hexp
  have hmul2 : r ^ k * x ^ k ≤ (k.factorial : ℝ) * Real.exp (r * x) := by
    rwa [mul_pow] at hmul
  rw [le_div_iff₀ hpos_rk]
  calc x ^ k * Real.exp (-(r * x)) * r ^ k
      = (r ^ k * x ^ k) * Real.exp (-(r * x)) := by ring
    _ ≤ ((k.factorial : ℝ) * Real.exp (r * x)) * Real.exp (-(r * x)) :=
        mul_le_mul_of_nonneg_right hmul2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Any finite measure supported on $[0, \infty)$ integrates $x \mapsto x^k e^{-rx}$ for all $r > 0$
and $k \in \mathbb{N}$. -/
theorem integrable_pow_mul_exp_neg_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-(r * x))) μ := by
  refine Integrable.of_bound (by fun_prop) (C := (k.factorial : ℝ) / r ^ k) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  have hnn : 0 ≤ x ^ k * Real.exp (-(r * x)) :=
    mul_nonneg (pow_nonneg hx k) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  exact pow_mul_exp_neg_le_const hr hx k

/-- For any finite measure $\mu$ on $[0, \infty)$, $\widetilde{Z}(r)$ is differentiable on
$(0, \infty)$ with derivative $-\int x e^{-rx}\,\mu(\mathrm{d}x)$. -/
theorem hasDerivAt_serviceLaplace_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (serviceLaplace μ) (- ∫ x, x * Real.exp (-(r * x)) ∂μ) r := by
  have hF_eq : serviceLaplace μ = fun s : ℝ ↦ ∫ x, Real.exp (-(s * x)) ∂μ := by
    ext s; exact serviceLaplace_apply μ s
  rw [hF_eq]
  have hs_mem : Ioo (r / 2) (3 * r / 2) ∈ 𝓝 r :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(s * x))) μ :=
    Eventually.of_forall fun s ↦ by fun_prop
  have hF_int : Integrable (fun x : ℝ ↦ Real.exp (-(r * x))) μ :=
    integrable_exp_neg_of_Iio_zero hμ hr.le
  let F' : ℝ → ℝ → ℝ := fun s x ↦ -(x * Real.exp (-(s * x)))
  have hF'_meas : AEStronglyMeasurable (F' r) μ := by fun_prop
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ) / (r / 2)) μ := integrable_const _
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Ioo (r / 2) (3 * r / 2), ‖F' s x‖ ≤ (1 : ℝ) / (r / 2) := by
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx s hs
    have hs_pos : r / 2 < s := hs.1
    have hnn : 0 ≤ x * Real.exp (-(s * x)) := mul_nonneg hx (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
    calc x * Real.exp (-(s * x))
        ≤ x * Real.exp (-((r / 2) * x)) := by gcongr
      _ = x ^ 1 * Real.exp (-((r / 2) * x)) := by ring
      _ ≤ ((1 : ℕ).factorial : ℝ) / (r / 2) ^ 1 :=
          pow_mul_exp_neg_le_const (by linarith) hx 1
      _ = (1 : ℝ) / (r / 2) := by norm_num
  have hderiv : ∀ᵐ x ∂μ, ∀ s ∈ Ioo (r / 2) (3 * r / 2),
      HasDerivAt (fun s' : ℝ ↦ Real.exp (-(s' * x))) (F' s x) s := by
    filter_upwards with x s _
    have hid : HasDerivAt (fun s' : ℝ ↦ -(s' * x)) (-x) s := by
      have hid0 := ((hasDerivAt_id s).mul_const x).neg
      convert hid0 using 1
      · ext t; simp
      · simp
    simpa [F', mul_comm] using hid.exp
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int hF'_meas
    hbound hbound_int hderiv
  simpa [F', integral_neg] using hres.2

/-- For any finite measure $\mu$ on $[0, \infty)$, $r \mapsto \int x e^{-rx}\,\mu(\mathrm{d}x)$
has derivative $-\int x^2 e^{-rx}\,\mu(\mathrm{d}x)$ on $(0, \infty)$. -/
theorem hasDerivAt_integral_mul_exp_neg_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, x * Real.exp (-(s * x)) ∂μ)
      (- ∫ x, x ^ 2 * Real.exp (-(r * x)) ∂μ) r := by
  have hs_mem : Ioo (r / 2) (3 * r / 2) ∈ 𝓝 r :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ s in 𝓝 r,
      AEStronglyMeasurable (fun x : ℝ ↦ x * Real.exp (-(s * x))) μ :=
    Eventually.of_forall fun s ↦ by fun_prop
  have hF_int : Integrable (fun x : ℝ ↦ x * Real.exp (-(r * x))) μ := by
    simpa using integrable_pow_mul_exp_neg_of_pos hμ hr 1
  let F' : ℝ → ℝ → ℝ := fun s x ↦ -(x ^ 2 * Real.exp (-(s * x)))
  have hF'_meas : AEStronglyMeasurable (F' r) μ := by fun_prop
  have hbound_int : Integrable (fun _ : ℝ ↦ (2 : ℝ) / (r / 2) ^ 2) μ := integrable_const _
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Ioo (r / 2) (3 * r / 2), ‖F' s x‖ ≤ (2 : ℝ) / (r / 2) ^ 2 := by
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx s hs
    have hs_pos : r / 2 < s := hs.1
    have hnn : 0 ≤ x ^ 2 * Real.exp (-(s * x)) := mul_nonneg (sq_nonneg x) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
    calc x ^ 2 * Real.exp (-(s * x))
        ≤ x ^ 2 * Real.exp (-((r / 2) * x)) := by gcongr
      _ ≤ ((2 : ℕ).factorial : ℝ) / (r / 2) ^ 2 :=
          pow_mul_exp_neg_le_const (by linarith) hx 2
      _ = (2 : ℝ) / (r / 2) ^ 2 := by norm_num
  have hderiv : ∀ᵐ x ∂μ, ∀ s ∈ Ioo (r / 2) (3 * r / 2),
      HasDerivAt (fun s' : ℝ ↦ x * Real.exp (-(s' * x))) (F' s x) s := by
    filter_upwards with x s _
    have hid : HasDerivAt (fun s' : ℝ ↦ -(s' * x)) (-x) s := by
      have hid0 := ((hasDerivAt_id s).mul_const x).neg
      convert hid0 using 1
      · ext t; simp
      · simp
    have hmul := (hid.exp).const_mul x
    convert hmul using 1
    simp [F']; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int hF'_meas
    hbound hbound_int hderiv
  simpa [F', integral_neg] using hres.2

/-- Second derivative of the Laplace transform on $(0, \infty)$:
$\widetilde{Z}''(r) = \int x^2 e^{-rx}\,\mu(\mathrm{d}x)$. -/
theorem hasDerivAt_deriv_serviceLaplace_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (serviceLaplace μ)) (∫ x, x ^ 2 * Real.exp (-(r * x)) ∂μ) r := by
  have hev : deriv (serviceLaplace μ) =ᶠ[𝓝 r]
      fun s : ℝ ↦ - ∫ x, x * Real.exp (-(s * x)) ∂μ := by
    have hIoi : Ioi (0 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr
    filter_upwards [hIoi] with s hs
    exact (hasDerivAt_serviceLaplace_of_pos hμ hs).deriv
  have hd := (hasDerivAt_integral_mul_exp_neg_of_pos hμ hr).neg
  simp only [neg_neg] at hd
  exact hd.congr_of_eventuallyEq hev

private lemma exp_neg_sub_one_add_le {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ Real.exp (-w) - (1 - w) ∧ Real.exp (-w) - (1 - w) ≤ w ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (Real.one_sub_le_exp_neg w), ?_⟩
  let g : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t + t ^ 2 / 2).sub
        (by fun_prop)).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun t : ℝ ↦ 1 - t + t ^ 2 / 2).sub
        (by fun_prop)).differentiableOn
    · intro x _
      have hd : HasDerivAt g (-1 + x + Real.exp (-x)) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + x) x := by
          have h1' := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2)
          convert h1' using 1
          · ext t; simp
          · norm_num
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id x).neg.exp
        convert h1.sub h2 using 1
        ring
      rw [hd.deriv]
      linarith [Real.one_sub_le_exp_neg x]
  have hle : g 0 ≤ g w := hmono (le_refl 0) hw hw
  rw [hg0] at hle
  simp only [g] at hle
  linarith

/-- First-order right-hand asymptotic of the Laplace transform at $0^+$ for any $L^1$ nonnegative
probability law: $\lim_{r \to 0^+} \frac{1 - \widetilde{S}(r)}{r} = \langle S \rangle$. -/
theorem tendsto_one_sub_serviceLaplace_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hint : Integrable id μ) :
    Tendsto (fun r : ℝ ↦ (1 - serviceLaplace μ r) / r) (𝓝[>] 0) (𝓝 (serviceMean μ)) := by
  have heq : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 - serviceLaplace μ r) / r = ∫ x, (1 - Real.exp (-(r * x))) / r ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hexp_int := integrable_exp_neg_of_Iio_zero hμ hr.le
    rw [serviceLaplace_apply, integral_div, integral_sub (integrable_const 1) hexp_int,
      integral_const, probReal_univ, one_smul]
  have hdom : Tendsto (fun r : ℝ ↦ ∫ x, (1 - Real.exp (-(r * x))) / r ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ |x|)
      (Eventually.of_forall fun r ↦ by fun_prop) ?_ hint.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      have hsub_nn : 0 ≤ 1 - Real.exp (-(r * x)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hx)))
      rw [Real.norm_of_nonneg (div_nonneg hsub_nn hr.le), div_le_iff₀ hr]
      calc 1 - Real.exp (-(r * x)) ≤ r * x := by linarith [Real.one_sub_le_exp_neg (r * x)]
        _ = x * r := by ring
        _ ≤ |x| * r := mul_le_mul_of_nonneg_right (le_abs_self x) hr.le
    · filter_upwards with x
      have hd : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-(r * x))) x 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -(r * x)) (-x) 0 := by
          have hid0 := ((hasDerivAt_id (0 : ℝ)).mul_const x).neg
          convert hid0 using 1
          · ext t; simp
          · simp
        have h2 : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) - Real.exp (-(r * x)))
            (0 - Real.exp (-(0 * x)) * (-x)) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
        convert h2 using 1
        simp
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hr)
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
      simp [slope, div_eq_inv_mul]
  rw [serviceMean_def]
  exact hdom.congr' (heq.mono fun _ h ↦ h.symm)

/-- Second-order right-hand asymptotic of the Laplace transform at $0^+$ for any $L^2$ nonnegative
probability law:
$\lim_{r \to 0^+} \frac{\widetilde{S}(r) - 1 + r\langle S \rangle}{r^2}
  = \frac{1}{2}\langle S^2 \rangle$. -/
theorem tendsto_serviceLaplace_taylor2 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (h2 : MemLp id 2 μ) :
    Tendsto (fun r : ℝ ↦ (serviceLaplace μ r - 1 + r * serviceMean μ) / r ^ 2)
      (𝓝[>] 0) (𝓝 (serviceSecondMoment μ / 2)) := by
  have h1 : Integrable id μ := memLp_one_iff_integrable.mp (h2.mono_exponent one_le_two)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp h2
  have heq : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (serviceLaplace μ r - 1 + r * serviceMean μ) / r ^ 2 =
        ∫ x, (Real.exp (-(r * x)) - (1 - r * x)) / r ^ 2 ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hexp_int := integrable_exp_neg_of_Iio_zero hμ hr.le
    have hrx_int : Integrable (fun x : ℝ ↦ r * x) μ := h1.const_mul r
    have hlin_int : Integrable (fun x : ℝ ↦ 1 - r * x) μ :=
      (integrable_const 1).sub hrx_int
    rw [serviceLaplace_apply, serviceMean_def, integral_div, integral_sub hexp_int hlin_int,
      integral_sub (integrable_const 1) hrx_int, integral_const, probReal_univ,
      one_smul, integral_const_mul]
    ring
  have hdom : Tendsto (fun r : ℝ ↦ ∫ x, (Real.exp (-(r * x)) - (1 - r * x)) / r ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, x ^ 2 / 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ x ^ 2 / 2)
      (Eventually.of_forall fun r ↦ by fun_prop) ?_ (hsq.div_const 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      have hrx : 0 ≤ r * x := mul_nonneg hr.le hx
      have hsub := exp_neg_sub_one_add_le hrx
      rw [Real.norm_of_nonneg (div_nonneg hsub.1 (sq_nonneg r)), div_le_iff₀ (sq_pos_of_pos hr)]
      calc Real.exp (-(r * x)) - (1 - r * x) ≤ (r * x) ^ 2 / 2 := hsub.2
        _ = x ^ 2 / 2 * r ^ 2 := by ring
    · filter_upwards with x
      by_cases hx0 : x = 0
      · simp [hx0]
      · let φ : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t)
        have hφ_lim : Tendsto (fun t : ℝ ↦ φ t / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
          have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t) + 1) 1 0 := by
            have h1' : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) 1 0 := by
              have h0 := (hasDerivAt_id (0 : ℝ)).neg.exp.neg
              convert h0 using 1
              · ext t; simp
              · simp
            convert h1'.add (hasDerivAt_const (0 : ℝ) (1 : ℝ)) using 1
            simp
          have hsl := hasDerivAt_iff_tendsto_slope.mp hd1
          have hlim_g : Tendsto (fun t : ℝ ↦ (-Real.exp (-t) + 1) / t) (𝓝[≠] 0) (𝓝 1) := by
            refine hsl.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
            simp [slope, div_eq_inv_mul]
          have hφ_der : ∀ t : ℝ, HasDerivAt φ (-Real.exp (-t) + 1) t := by
            intro t
            have h1' : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
              simpa using (hasDerivAt_id t).neg.exp
            have h2' : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1) t := by
              have h2'' := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
              convert h2'' using 1
              · ext s; simp
              · simp
            convert h1'.sub h2' using 1
            ring
          have hsq_der : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
            intro s
            convert hasDerivAt_pow 2 s using 1
            norm_num
          have hmvt : ∀ t : ℝ, t ≠ 0 → ∃ c ∈ Ioo (min 0 t) (max 0 t),
              φ t / t ^ 2 = (-Real.exp (-c) + 1) / (2 * c) ∧ c ≠ 0 := by
            intro t ht
            rcases lt_or_gt_of_ne ht with hneg | hpos
            · obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
                φ (fun s : ℝ ↦ -Real.exp (-s) + 1) hneg
                (fun s _ ↦ (hφ_der s).continuousAt.continuousWithinAt)
                (fun s _ ↦ hφ_der s)
                (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
                (fun s _ ↦ (hsq_der s).continuousAt.continuousWithinAt)
                (fun s _ ↦ hsq_der s)
              have hc0 : c ≠ 0 := hc.2.ne
              have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
              refine ⟨c, by simpa [min_eq_right hneg.le, max_eq_left hneg.le] using hc, ?_, hc0⟩
              simp only [φ, Real.exp_zero, neg_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow, sub_zero] at hce
              field_simp [ht2, hc0] at hce ⊢
              linarith
            · obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
                φ (fun s : ℝ ↦ -Real.exp (-s) + 1) hpos
                (fun s _ ↦ (hφ_der s).continuousAt.continuousWithinAt)
                (fun s _ ↦ hφ_der s)
                (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
                (fun s _ ↦ (hsq_der s).continuousAt.continuousWithinAt)
                (fun s _ ↦ hsq_der s)
              have hc0 : c ≠ 0 := hc.1.ne'
              have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
              refine ⟨c, by simpa [min_eq_left hpos.le, max_eq_right hpos.le] using hc, ?_, hc0⟩
              simp only [φ, Real.exp_zero, neg_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow, sub_zero] at hce
              field_simp [ht2, hc0] at hce ⊢
              linarith
          rw [Metric.tendsto_nhdsWithin_nhds] at hlim_g ⊢
          intro ε hε
          obtain ⟨δ, hδ, hball⟩ := hlim_g (2 * ε) (by positivity)
          refine ⟨δ, hδ, fun t ht_ne ht_lt ↦ ?_⟩
          obtain ⟨c, hc_mem, hrat, hc0⟩ := hmvt t ht_ne
          have hc_lt : dist c 0 < δ := by
            rw [Real.dist_eq, sub_zero] at ht_lt ⊢
            rcases lt_or_gt_of_ne ht_ne with hneg | hpos
            · rw [min_eq_right hneg.le, max_eq_left hneg.le] at hc_mem
              rw [abs_of_neg hc_mem.2]
              rw [abs_of_neg hneg] at ht_lt
              linarith [hc_mem.1]
            · rw [min_eq_left hpos.le, max_eq_right hpos.le] at hc_mem
              rw [abs_of_pos hc_mem.1]
              rw [abs_of_pos hpos] at ht_lt
              linarith [hc_mem.2]
          have hg_dist := hball hc0 hc_lt
          rw [Real.dist_eq] at hg_dist ⊢
          have heq_half : φ t / t ^ 2 - 1 / 2 = ((-Real.exp (-c) + 1) / c - 1) / 2 := by
            rw [hrat]; field_simp [hc0]
          rw [heq_half, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
            div_lt_iff₀ (two_pos : (0 : ℝ) < 2)]
          linarith
        have hid_gt : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hmul_tendsto : Tendsto (fun r : ℝ ↦ r * x) (𝓝[>] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa using hid_gt.mul_const x
          · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
            exact mul_ne_zero hr.ne' hx0
        have hcomp := (hφ_lim.comp hmul_tendsto).mul_const (x ^ 2)
        have hlim_val : (1 / 2 : ℝ) * x ^ 2 = x ^ 2 / 2 := by ring
        rw [hlim_val] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp only [Function.comp_apply, φ]
        field_simp [hr.ne', hx0]
  have hint_div : ∫ x, x ^ 2 / 2 ∂μ = (∫ x, x ^ 2 ∂μ) / 2 := integral_div 2 (fun x : ℝ ↦ x ^ 2)
  rw [serviceSecondMoment_def, ← hint_div]
  exact hdom.congr' (heq.mono fun _ h ↦ h.symm)

/-- Connection between `serviceLaplace` and Mathlib's `mgf`: $\widetilde{Z}(p) = M_Z(-p)$. -/
theorem serviceLaplace_eq_mgf_neg (μ : Measure ℝ) (p : ℝ) :
    serviceLaplace μ p = mgf id μ (-p) := by
  rw [serviceLaplace_apply, mgf]
  congr 1; ext x; simp [neg_mul]

/-- Appendix A higher-moment identity: when $0$ lies in the interior of the MGF integrability set
of $Z$, $\langle Z^n \rangle = (-1)^n \widetilde{Z}^{(n)}(0)$ for all $n \in \mathbb{N}$. -/
theorem iteratedDeriv_serviceLaplace_zero {μ : Measure ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (n : ℕ) :
    (-1 : ℝ) ^ n * iteratedDeriv n (serviceLaplace μ) 0 = ∫ x, x ^ n ∂μ := by
  have heq : serviceLaplace μ = fun p : ℝ ↦ mgf id μ (-p) := by
    ext p; exact serviceLaplace_eq_mgf_neg μ p
  rw [heq, iteratedDeriv_comp_neg n (mgf id μ) 0, neg_zero, smul_eq_mul,
    iteratedDeriv_mgf_zero h0 n, ← mul_assoc, ← mul_pow]
  norm_num [Pi.pow_apply]

end Papers.arxiv_2404_08961

end
