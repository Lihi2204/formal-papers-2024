module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Omar Shaikh Omar, Peter
   Richtárik, "MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random
   Worker Compute Times", arXiv:2410.04285, https://arxiv.org/abs/2410.04285. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04285.Basic
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Single-Device Analysis, Skewness, and Multi-Worker Lower Bound

Single-device Rennala SGD vs. MindFlayer SGD, Infinite-Bernoulli delay laws, iteration and time
complexity comparisons, skewness and lognormal separation, and the Section 7 / Appendix D
multi-worker Rennala SGD step-time lower bound for `arXiv:2410.04285v2`.

## Main declarations

* `Papers.arxiv_2410_04285.infBernoulli`, `Papers.arxiv_2410_04285.lintegral_id_infBernoulli`,
  `Papers.arxiv_2410_04285.pi_infBernoulli_all_top`,
  `Papers.arxiv_2410_04285.mindFlayerSingleTrialENNReal`.
* `Papers.arxiv_2410_04285.rennalaStepTime`, `Papers.arxiv_2410_04285.mindFlayerStepTime`,
  `Papers.arxiv_2410_04285.integral_rennalaStepTime_eq`,
  `Papers.arxiv_2410_04285.integral_mindFlayerSingleTrial_eq`,
  `Papers.arxiv_2410_04285.integral_mindFlayerStepTime_le`.
* `Papers.arxiv_2410_04285.proposition_iterations_formula`,
  `Papers.arxiv_2410_04285.singleDeviceMindFlayer_isStochasticGradABC_sharp`,
  `Papers.arxiv_2410_04285.proposition_iterations_single_device_convergence`.
* `Papers.arxiv_2410_04285.mindFlayer_faster_of_cond`,
  `Papers.arxiv_2410_04285.le_mean_of_faster_cond`,
  `Papers.arxiv_2410_04285.argmin_time_iff_ratio`.
* `Papers.arxiv_2410_04285.skewnessCoeff`, `Papers.arxiv_2410_04285.proposition_median_faster`,
  `Papers.arxiv_2410_04285.proposition_median_ratio`,
  `Papers.arxiv_2410_04285.median_logNormalMeasure`,
  `Papers.arxiv_2410_04285.skewnessCoeff_logNormalMeasure`,
  `Papers.arxiv_2410_04285.exists_logNormal_ratio_ge`.
* `Papers.arxiv_2410_04285.rennalaMultiBatchTime`,
  `Papers.arxiv_2410_04285.rennalaMultiWorkerTime`,
  `Papers.arxiv_2410_04285.rennalaMultiBatchTime_ge_min_first`,
  `Papers.arxiv_2410_04285.lintegral_min_infBernoulli_eq_top`.

## Source correspondence

From `paper.tex`: `\label{eq:0_infinity}`, and `\label{sec:comparison}`.

## Formalization Notes

None for the mathematical results in this module; in `\label{eq:time_mindflayer}`,
$\mathbb{E}[\tau \mid \tau \le t]$ is a typographical slip for $\mathbb{E}[\eta \mid \eta \le t]$.
-/

public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_04285

/-! ### Infinite-Bernoulli delay law -/

section InfiniteBernoulli

/-- Infinite-Bernoulli compute-delay measure on `ℝ≥0∞`: `(1 - q) * δ_0 + q * δ_∞`. -/
def infBernoulli (q : ℝ) : Measure ℝ≥0∞ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac ⊤
theorem infBernoulli_def (q : ℝ) : infBernoulli q =
    ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac ⊤ := by rfl
/-- `infBernoulli q` is always a finite measure. -/
instance instIsFiniteMeasureInfBernoulli (q : ℝ) : IsFiniteMeasure (infBernoulli q) where
  measure_univ_lt_top := by
    rw [infBernoulli_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
/-- For `0 ≤ q ≤ 1`, `infBernoulli q` is a probability measure on `ℝ≥0∞`. -/
theorem isProbabilityMeasure_infBernoulli {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (infBernoulli q) where
  measure_univ := by
    rw [infBernoulli_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 hq1) hq0]
    norm_num
/-- Mass assigned to `{0}` by `infBernoulli q`. -/
theorem infBernoulli_zero_eq (q : ℝ) : infBernoulli q {0} = ENNReal.ofReal (1 - q) := by
  rw [infBernoulli_def]; simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0∞))]
/-- Mass assigned to `{⊤}` by `infBernoulli q` (`P(η = ∞) = q`). -/
theorem infBernoulli_top_eq (q : ℝ) : infBernoulli q {⊤} = ENNReal.ofReal q := by
  rw [infBernoulli_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton (⊤ : ℝ≥0∞)), ENNReal.zero_ne_top]
/-- For `0 < q`, an Infinite-Bernoulli delay has infinite expected value `∫⁻ η, η = ⊤`. -/
theorem lintegral_id_infBernoulli {q : ℝ} (hq0 : 0 < q) : ∫⁻ η, η ∂infBernoulli q = ⊤ := by
  rw [infBernoulli_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac 0 fun x ↦ x, lintegral_dirac ⊤ fun x ↦ x]
  simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 hq0).ne']
/-- Under `n` independent `infBernoulli q` trials, all `n` stall at `⊤` with probability `q ^ n`. -/
theorem pi_infBernoulli_all_top (n : ℕ) (q : ℝ) :
    (Measure.pi fun _ : Fin n ↦ infBernoulli q) {fun _ ↦ ⊤} = (ENNReal.ofReal q) ^ n := by
  rw [Measure.pi_singleton]; simp [infBernoulli_top_eq]

/-- With `n ≥ 1` independent `infBernoulli q` workers, the probability that the minimum delay
across all workers equals `⊤` (so waiting for a single gradient never completes) is `q ^ n`. -/
theorem pi_infBernoulli_min_eq_top (n : ℕ) [NeZero n] (q : ℝ) :
    (Measure.pi fun _ : Fin n ↦ infBernoulli q)
      {ω : Fin n → ℝ≥0∞ | (Finset.univ.inf' Finset.univ_nonempty ω) = ⊤} =
      (ENNReal.ofReal q) ^ n := by
  have hset : {ω : Fin n → ℝ≥0∞ | (Finset.univ.inf' Finset.univ_nonempty ω) = ⊤} =
      {fun _ ↦ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    refine ⟨fun h i ↦ top_unique (h ▸ Finset.inf'_le ω (Finset.mem_univ i)), ?_⟩
    intro h
    exact le_antisymm le_top (Finset.le_inf' _ _ fun i _ ↦ (h i).ge)
  rw [hset, pi_infBernoulli_all_top]

/-- Extended-nonnegative single-trial compute time of MindFlayer SGD with budget `τ + t`. -/
def mindFlayerSingleTrialENNReal (τ t : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ :=
  min (ENNReal.ofReal τ + η) (ENNReal.ofReal (τ + t))
theorem mindFlayerSingleTrialENNReal_def (τ t : ℝ) (η : ℝ≥0∞) : mindFlayerSingleTrialENNReal τ t η =
    min (ENNReal.ofReal τ + η) (ENNReal.ofReal (τ + t)) := by rfl
@[simp] theorem mindFlayerSingleTrialENNReal_apply (τ t : ℝ) (η : ℝ≥0∞) :
    mindFlayerSingleTrialENNReal τ t η = min (ENNReal.ofReal τ + η) (ENNReal.ofReal (τ + t)) := by
  rfl
/-- Every truncated MindFlayer trial takes at most `ENNReal.ofReal (τ + t)` time. -/
theorem mindFlayerSingleTrialENNReal_le (τ t : ℝ) (η : ℝ≥0∞) :
    mindFlayerSingleTrialENNReal τ t η ≤ ENNReal.ofReal (τ + t) := min_le_right _ _
/-- Expected extended-real MindFlayer trial duration under `infBernoulli q` is `τ + q * t`. -/
theorem lintegral_mindFlayerSingleTrialENNReal_infBernoulli {τ t q : ℝ} (hτ : 0 ≤ τ)
    (ht : 0 ≤ t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫⁻ η, mindFlayerSingleTrialENNReal τ t η ∂infBernoulli q = ENNReal.ofReal (τ + q * t) := by
  have hm : Measurable (mindFlayerSingleTrialENNReal τ t) := by
    rw [show mindFlayerSingleTrialENNReal τ t =
        fun η ↦ min (ENNReal.ofReal τ + η) (ENNReal.ofReal (τ + t)) from
      funext (mindFlayerSingleTrialENNReal_apply τ t)]
    exact ((measurable_const : Measurable fun _ : ℝ≥0∞ ↦ ENNReal.ofReal τ).add
      measurable_id).min measurable_const
  rw [infBernoulli_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm, mindFlayerSingleTrialENNReal_apply, add_zero,
    min_eq_left (ENNReal.ofReal_le_ofReal (by linarith)), mindFlayerSingleTrialENNReal_apply,
    add_top, min_eq_right le_top]
  simp only [smul_eq_mul, ← ENNReal.ofReal_mul (sub_nonneg.2 hq1), ← ENNReal.ofReal_mul hq0]
  rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hq1) hτ) (mul_nonneg hq0 (by linarith))]
  congr 1; ring
/-- At `t = 0`, the expected MindFlayer trial duration under `infBernoulli q` equals `τ`. -/
theorem lintegral_mindFlayerSingleTrialENNReal_infBernoulli_zero {τ q : ℝ} (hτ : 0 ≤ τ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫⁻ η, mindFlayerSingleTrialENNReal τ 0 η ∂infBernoulli q = ENNReal.ofReal τ := by
  simpa using lintegral_mindFlayerSingleTrialENNReal_infBernoulli hτ le_rfl hq0 hq1
/-- The expected MindFlayer trial duration under `infBernoulli q` is at most `τ + t`. -/
theorem lintegral_mindFlayerSingleTrialENNReal_infBernoulli_le {τ t q : ℝ} (hτ : 0 ≤ τ)
    (ht : 0 ≤ t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫⁻ η, mindFlayerSingleTrialENNReal τ t η ∂infBernoulli q ≤ ENNReal.ofReal (τ + t) := by
  rw [lintegral_mindFlayerSingleTrialENNReal_infBernoulli hτ ht hq0 hq1]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end InfiniteBernoulli

/-! ### Single-device step times and expectations -/

section SingleDeviceStepTime

/-- Single-trial compute time `τ + η` of Rennala SGD on a single device. -/
def rennalaTrialTime (τ η : ℝ) : ℝ := workerComputeTimeReal τ η
theorem rennalaTrialTime_def (τ η : ℝ) : rennalaTrialTime τ η = workerComputeTimeReal τ η := by rfl
@[simp] theorem rennalaTrialTime_apply (τ η : ℝ) : rennalaTrialTime τ η = τ + η :=
  workerComputeTimeReal_apply τ η
/-- One-step compute time `T_B = ∑ j, (τ + η_j)` of single-device Rennala SGD with batch `B`. -/
def rennalaStepTime {B : ℕ} (τ : ℝ) (η : Fin B → ℝ) : ℝ := ∑ j : Fin B, rennalaTrialTime τ (η j)
theorem rennalaStepTime_def {B : ℕ} (τ : ℝ) (η : Fin B → ℝ) :
    rennalaStepTime τ η = ∑ j : Fin B, rennalaTrialTime τ (η j) := by rfl
@[simp] theorem rennalaStepTime_apply {B : ℕ} (τ : ℝ) (η : Fin B → ℝ) :
    rennalaStepTime τ η = ∑ j : Fin B, (τ + η j) := by
  simp only [rennalaStepTime_def, rennalaTrialTime_apply]

/-- Single-trial compute time `T^j(t)` of MindFlayer SGD with threshold `t`. -/
def mindFlayerSingleTrial (τ t η : ℝ) : ℝ := if η ≤ t then τ + η else τ + t
theorem mindFlayerSingleTrial_def (τ t η : ℝ) :
    mindFlayerSingleTrial τ t η = if η ≤ t then τ + η else τ + t := by rfl
@[simp] theorem mindFlayerSingleTrial_apply (τ t η : ℝ) :
    mindFlayerSingleTrial τ t η = if η ≤ t then τ + η else τ + t := by rfl
/-- Minimum characterization `mindFlayerSingleTrial τ t η = min (τ + η) (τ + t)`. -/
theorem mindFlayerSingleTrial_eq_min (τ t η : ℝ) :
    mindFlayerSingleTrial τ t η = min (τ + η) (τ + t) := by
  rw [mindFlayerSingleTrial_apply]; split_ifs with h
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm
/-- Every single-trial MindFlayer duration is bounded above by `τ + t`. -/
theorem mindFlayerSingleTrial_le (τ t η : ℝ) : mindFlayerSingleTrial τ t η ≤ τ + t := by
  rw [mindFlayerSingleTrial_eq_min]; exact min_le_right _ _

/-- One-step compute time `\tilde{T}_B(t) = ∑ j, T^j(t)` of single-device MindFlayer SGD. -/
def mindFlayerStepTime {B : ℕ} (τ t : ℝ) (η : Fin B → ℝ) : ℝ :=
  ∑ j : Fin B, mindFlayerSingleTrial τ t (η j)
theorem mindFlayerStepTime_def {B : ℕ} (τ t : ℝ) (η : Fin B → ℝ) :
    mindFlayerStepTime τ t η = ∑ j : Fin B, mindFlayerSingleTrial τ t (η j) := by rfl
@[simp] theorem mindFlayerStepTime_apply {B : ℕ} (τ t : ℝ) (η : Fin B → ℝ) :
    mindFlayerStepTime τ t η = ∑ j : Fin B, mindFlayerSingleTrial τ t (η j) := by rfl
/-- Every single-device MindFlayer step takes at most `B * (τ + t)` time. -/
theorem mindFlayerStepTime_le {B : ℕ} (τ t : ℝ) (η : Fin B → ℝ) :
    mindFlayerStepTime τ t η ≤ (B : ℝ) * (τ + t) := by
  rw [mindFlayerStepTime_apply]
  exact (Finset.sum_le_sum fun j _ ↦ mindFlayerSingleTrial_le τ t (η j)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Total expected runtime `K * B * (τ + E[η])` of single-device Rennala SGD. -/
def singleDeviceRennalaTotalTime (K B τ Eη : ℝ) : ℝ := K * B * (τ + Eη)
theorem singleDeviceRennalaTotalTime_def (K B τ Eη : ℝ) :
    singleDeviceRennalaTotalTime K B τ Eη = K * B * (τ + Eη) := by rfl
@[simp] theorem singleDeviceRennalaTotalTime_apply (K B τ Eη : ℝ) :
    singleDeviceRennalaTotalTime K B τ Eη = K * B * (τ + Eη) := by rfl
/-- Upper bound `(K / p) * B * (τ + t)` on single-device MindFlayer SGD runtime. -/
def singleDeviceMindFlayerTimeBound (K B τ t p : ℝ) : ℝ := (K / p) * B * (τ + t)
theorem singleDeviceMindFlayerTimeBound_def (K B τ t p : ℝ) :
    singleDeviceMindFlayerTimeBound K B τ t p = (K / p) * B * (τ + t) := by rfl
@[simp] theorem singleDeviceMindFlayerTimeBound_apply (K B τ t p : ℝ) :
    singleDeviceMindFlayerTimeBound K B τ t p = (K / p) * B * (τ + t) := by rfl

/-- Expected one-step time `E[T_B] = B * (τ + E[η])` of single-device Rennala SGD. -/
theorem integral_rennalaStepTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {B : ℕ} (τ : ℝ) {η : Fin B → Ω → ℝ}
    (hη : ∀ j, AEMeasurable (η j) P) (hmap : ∀ j, P.map (η j) = ν) (hint : Integrable id ν) :
    ∫ ω, rennalaStepTime τ (fun j ↦ η j ω) ∂P = (B : ℝ) * (τ + ∫ x, x ∂ν) := by
  have hηj : ∀ j : Fin B, Integrable (η j) P := fun j ↦
    (integrable_map_measure aestronglyMeasurable_id (hη j)).1 (hmap j ▸ hint)
  have hadd : ∀ j : Fin B, Integrable (fun ω ↦ τ + η j ω) P := fun j ↦
    (integrable_const τ).add (hηj j)
  have hj_eq : ∀ j : Fin B, ∫ ω, (τ + η j ω) ∂P = τ + ∫ x, x ∂ν := fun j ↦ by
    rw [integral_add (integrable_const τ) (hηj j), integral_const, probReal_univ, one_smul]
    have hm : ∫ y : ℝ, y ∂(P.map (η j)) = ∫ ω, η j ω ∂P :=
      integral_map (hη j) measurable_id.aestronglyMeasurable
    rw [hmap j] at hm; rw [hm]
  simp_rw [rennalaStepTime_apply]; rw [integral_finsetSum _ fun j _ ↦ hadd j]
  simp only [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma measurable_mindFlayerSingleTrial (τ t : ℝ) :
    Measurable (mindFlayerSingleTrial τ t) := by
  rw [show mindFlayerSingleTrial τ t = fun x ↦ if x ≤ t then τ + x else τ + t from
    funext (mindFlayerSingleTrial_apply τ t)]
  exact Measurable.ite measurableSet_Iic (measurable_const.add measurable_id) measurable_const

private lemma mindFlayerSingleTrial_decomp (τ t : ℝ) : mindFlayerSingleTrial τ t =
    fun x ↦ (τ + (Ioi t).indicator (fun _ ↦ t) x) + (Iic t).indicator id x := by
  ext x
  rw [mindFlayerSingleTrial_apply]
  by_cases hx : x ≤ t
  · simp [hx, not_lt.2 hx]
  · simp [hx, lt_of_not_ge hx]

/-- Integrability of `mindFlayerSingleTrial τ t ∘ η` from `IntegrableOn id (Iic t) ν`. -/
theorem integrable_mindFlayerSingleTrial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {η : Ω → ℝ} (hη : AEMeasurable η P)
    (hmap : P.map η = ν) (t : ℝ) (hint : IntegrableOn id (Iic t) ν) (τ : ℝ) :
    Integrable (fun ω ↦ mindFlayerSingleTrial τ t (η ω)) P := by
  have : IsProbabilityMeasure ν := hmap ▸ (Measure.isProbabilityMeasure_map_iff hη).2 inferInstance
  have h12 : Integrable (fun x : ℝ ↦ τ + (Ioi t).indicator (fun _ ↦ t) x) ν :=
    (integrable_const τ).add ((integrable_const t).indicator measurableSet_Ioi)
  have h_ν : Integrable (mindFlayerSingleTrial τ t) ν := by
    rw [mindFlayerSingleTrial_decomp]
    exact h12.add ((integrable_indicator_iff measurableSet_Iic).2 hint)
  exact (integrable_map_measure (measurable_mindFlayerSingleTrial τ t).aestronglyMeasurable
    hη).1 (hmap ▸ h_ν)

/-- Exact expectation of one MindFlayer trial: `τ + (1 - p) * t + ∫ x in Iic t, x ∂ν`. -/
theorem integral_mindFlayerSingleTrial_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {η : Ω → ℝ} (hη : AEMeasurable η P)
    (hmap : P.map η = ν) (t : ℝ) (hint : IntegrableOn id (Iic t) ν) (τ : ℝ) :
    ∫ ω, mindFlayerSingleTrial τ t (η ω) ∂P = τ + (1 - cdf ν t) * t + ∫ x in Iic t, x ∂ν := by
  have : IsProbabilityMeasure ν := hmap ▸ (Measure.isProbabilityMeasure_map_iff hη).2 inferInstance
  have h1 : Integrable (fun _ : ℝ ↦ τ) ν := integrable_const τ
  have h2 : Integrable ((Ioi t).indicator (fun _ ↦ t)) ν :=
    (integrable_const t).indicator measurableSet_Ioi
  have h12 : Integrable (fun x : ℝ ↦ τ + (Ioi t).indicator (fun _ ↦ t) x) ν := h1.add h2
  have h3 : Integrable ((Iic t).indicator (id : ℝ → ℝ)) ν :=
    (integrable_indicator_iff measurableSet_Iic).2 hint
  rw [← integral_map hη (measurable_mindFlayerSingleTrial τ t).aestronglyMeasurable, hmap,
    mindFlayerSingleTrial_decomp, integral_add h12 h3, integral_add h1 h2, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
    Measure.measureReal_Ioi_eq_one_sub_cdf ν t]
  rfl

/-- Factorization `p * E[η | η ≤ t] = ∫ x in Iic t, x ∂ν` via `ProbabilityTheory.cond`. -/
theorem cdf_mul_integral_cond_Iic (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    cdf ν t * ∫ x, x ∂(ProbabilityTheory.cond ν (Iic t)) = ∫ x in Iic t, x ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, cdf_eq_real]
  by_cases h0 : ν (Iic t) = 0
  · simp [Measure.real, h0, Measure.restrict_eq_zero.2 h0]
  · rw [Measure.real, ENNReal.toReal_inv,
      mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top ν (Iic t)⟩)]
/-- Conditional-expectation form of `integral_mindFlayerSingleTrial_eq`. -/
theorem integral_mindFlayerSingleTrial_eq_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {η : Ω → ℝ} (hη : AEMeasurable η P)
    (hmap : P.map η = ν) (t : ℝ) (hint : IntegrableOn id (Iic t) ν) (τ : ℝ) :
    ∫ ω, mindFlayerSingleTrial τ t (η ω) ∂P =
      τ + (1 - cdf ν t) * t + cdf ν t * ∫ x, x ∂(ProbabilityTheory.cond ν (Iic t)) := by
  have : IsProbabilityMeasure ν := hmap ▸ (Measure.isProbabilityMeasure_map_iff hη).2 inferInstance
  rw [integral_mindFlayerSingleTrial_eq hη hmap t hint τ, cdf_mul_integral_cond_Iic ν t]
/-- Multi-trial conditional-expectation identity for single-device MindFlayer step time:
`E[\tilde{T}_B(t)] = B * (τ + (1 - p) * t + p * E[η | η ≤ t])`. -/
theorem integral_mindFlayerStepTime_eq_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {B : ℕ} (τ t : ℝ) {η : Fin B → Ω → ℝ}
    (hη : ∀ j, AEMeasurable (η j) P) (hmap : ∀ j, P.map (η j) = ν)
    (hint : IntegrableOn id (Iic t) ν) :
    ∫ ω, mindFlayerStepTime τ t (fun j ↦ η j ω) ∂P =
      (B : ℝ) * (τ + (1 - cdf ν t) * t +
        cdf ν t * ∫ x, x ∂(ProbabilityTheory.cond ν (Iic t))) := by
  simp_rw [mindFlayerStepTime_apply]
  rw [integral_finsetSum _ fun j _ ↦ integrable_mindFlayerSingleTrial (hη j) (hmap j) t hint τ]
  simp only [fun j ↦ integral_mindFlayerSingleTrial_eq_cond (hη j) (hmap j) t hint τ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- Expected single-device MindFlayer step time bound `E[\tilde{T}_B(t)] ≤ B * (τ + t)`. -/
theorem integral_mindFlayerStepTime_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ} (τ t : ℝ) {η : Fin B → Ω → ℝ}
    (hint : ∀ j, Integrable (fun ω ↦ mindFlayerSingleTrial τ t (η j ω)) P) :
    ∫ ω, mindFlayerStepTime τ t (fun j ↦ η j ω) ∂P ≤ (B : ℝ) * (τ + t) := by
  have hsum : Integrable (fun ω ↦ mindFlayerStepTime τ t (fun j ↦ η j ω)) P := by
    simp_rw [mindFlayerStepTime_apply]; exact integrable_finsetSum Finset.univ fun j _ ↦ hint j
  exact (integral_mono hsum (integrable_const _) fun _ ↦ mindFlayerStepTime_le τ t _).trans_eq
    (by simp)

end SingleDeviceStepTime

/-! ### Iteration complexity proposition -/

section SingleDeviceIterations

/-- Exact iteration ratio `K_M = K_R / p` in the small-accuracy regime `ε ≤ σ² / B`. -/
theorem proposition_iterations_formula {ε B p σSq L Δ : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hsmall : ε ≤ σSq / B) :
    max 1 (σSq / (ε * (p * B))) * (8 * L * Δ / ε) =
      (max 1 (σSq / (ε * B)) * (8 * L * Δ / ε)) / p := by
  have h1 : 1 ≤ σSq / (ε * B) := (one_le_div (mul_pos hε hB)).2 ((le_div_iff₀ hB).1 hsmall)
  have h2 : 1 ≤ σSq / (ε * (p * B)) :=
    (one_le_div (mul_pos hε (mul_pos hp0 hB))).2
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB.le hp1) hε.le).trans
        ((le_div_iff₀ hB).1 hsmall))
  rw [max_eq_right h1, max_eq_right h2]; field_simp [hε.ne', hB.ne', hp0.ne']

/-- Minibatch SGD gradient estimator of single-device Rennala SGD with batch size `B`. -/
def singleDeviceRennalaGrad {E Ωs : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → Ωs → E) (B : ℕ) (x : E) (z : Fin B → Ωs) : E := (B : ℝ)⁻¹ • ∑ j : Fin B, g x (z j)
theorem singleDeviceRennalaGrad_def {E Ωs : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → Ωs → E) (B : ℕ) (x : E) (z : Fin B → Ωs) :
    singleDeviceRennalaGrad g B x z = (B : ℝ)⁻¹ • ∑ j : Fin B, g x (z j) := by rfl
@[simp] theorem singleDeviceRennalaGrad_apply {E Ωs : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → Ωs → E) (B : ℕ) (x : E) (z : Fin B → Ωs) :
    singleDeviceRennalaGrad g B x z = (B : ℝ)⁻¹ • ∑ j : Fin B, g x (z j) := by rfl
/-- Single-device MindFlayer gradient estimator with `B` thresholded trials at cutoff `t`. -/
def singleDeviceMindFlayerGrad {E Ωs : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → Ωs → E) (B : ℕ) (p t : ℝ) (x : E) (z : Fin B → ℝ × Ωs) : E :=
  (p * (B : ℝ))⁻¹ • ∑ j : Fin B, if (z j).1 ≤ t then g x (z j).2 else 0
theorem singleDeviceMindFlayerGrad_def {E Ωs : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → Ωs → E) (B : ℕ) (p t : ℝ) (x : E) (z : Fin B → ℝ × Ωs) :
    singleDeviceMindFlayerGrad g B p t x z =
      (p * (B : ℝ))⁻¹ • ∑ j : Fin B, if (z j).1 ≤ t then g x (z j).2 else 0 := by rfl
@[simp] theorem singleDeviceMindFlayerGrad_apply {E Ωs : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : E → Ωs → E) (B : ℕ) (p t : ℝ) (x : E) (z : Fin B → ℝ × Ωs) :
    singleDeviceMindFlayerGrad g B p t x z =
      (p * (B : ℝ))⁻¹ • ∑ j : Fin B, if (z j).1 ≤ t then g x (z j).2 else 0 := by rfl

private lemma stronglyMeasurable_singleDeviceRennalaGrad {E Ωs : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Ωs] {g : E → Ωs → E} (hg : StronglyMeasurable (Function.uncurry g)) (B : ℕ) :
    StronglyMeasurable (Function.uncurry (singleDeviceRennalaGrad g B)) := by
  let f : Fin B → E × (Fin B → Ωs) → E := fun j q ↦ g q.1 (q.2 j)
  have hsum : StronglyMeasurable (fun q ↦ ∑ j : Fin B, f j q) := by
    rw [show (fun q ↦ ∑ j : Fin B, f j q) = ∑ j : Fin B, f j from
      funext fun q ↦ (Finset.sum_apply q Finset.univ f).symm]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      hg.comp_measurable (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  rw [show Function.uncurry (singleDeviceRennalaGrad g B) =
      fun q ↦ (B : ℝ)⁻¹ • ∑ j : Fin B, f j q from
    funext fun q ↦ singleDeviceRennalaGrad_apply g B q.1 q.2]
  exact hsum.const_smul (B : ℝ)⁻¹

private lemma stronglyMeasurable_singleDeviceMindFlayerGrad {E Ωs : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Ωs] {g : E → Ωs → E} (hg : StronglyMeasurable (Function.uncurry g))
    (B : ℕ) (p t : ℝ) :
    StronglyMeasurable (Function.uncurry (singleDeviceMindFlayerGrad g B p t)) := by
  let f : Fin B → E × (Fin B → ℝ × Ωs) → E :=
    fun j q ↦ if (q.2 j).1 ≤ t then g q.1 (q.2 j).2 else 0
  have hsum : StronglyMeasurable (fun q ↦ ∑ j : Fin B, f j q) := by
    rw [show (fun q ↦ ∑ j : Fin B, f j q) = ∑ j : Fin B, f j from
      funext fun q ↦ (Finset.sum_apply q Finset.univ f).symm]
    refine Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
    have hm1 : Measurable (fun q : E × (Fin B → ℝ × Ωs) ↦ (q.2 j).1) :=
      measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
    have hm2 : Measurable (fun q : E × (Fin B → ℝ × Ωs) ↦ (q.1, (q.2 j).2)) :=
      measurable_fst.prodMk (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
    exact (hg.comp_measurable hm2).ite (measurableSet_Iic.preimage hm1) stronglyMeasurable_const
  rw [show Function.uncurry (singleDeviceMindFlayerGrad g B p t) =
      fun q ↦ (p * (B : ℝ))⁻¹ • ∑ j : Fin B, f j q from
    funext fun q ↦ singleDeviceMindFlayerGrad_apply g B p t q.1 q.2]
  exact hsum.const_smul (p * (B : ℝ))⁻¹

private lemma integral_eval_pi {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {B : ℕ} (ν : Measure α) [IsProbabilityMeasure ν] (j : Fin B)
    (φ : α → F) (hφ : AEStronglyMeasurable φ ν) :
    ∫ z : Fin B → α, φ (z j) ∂(Measure.pi fun _ : Fin B ↦ ν) = ∫ u : α, φ u ∂ν := by
  have hmp := measurePreserving_eval (fun _ : Fin B ↦ ν) j
  exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hφ)).symm.trans
    (by rw [hmp.map_eq])

private lemma isStochasticGradABC_pi_avg_sharp {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace α] {f : E → ℝ} {gradf : E → E} {ψ : E → α → E} {ν' : Measure α}
    [IsProbabilityMeasure ν'] {fInf p c₁ σSq : ℝ} {B : ℕ}
    (hp_pos : 0 < p) (hc1_le : c₁ ≤ p) (hσ : 0 ≤ σSq) (hB : 1 ≤ B)
    (hψ_sm : ∀ x : E, StronglyMeasurable (ψ x)) (hψ_L2 : ∀ x : E, MemLp (ψ x) 2 ν')
    (hψ_mean : ∀ x : E, ∫ u : α, ψ x u ∂ν' = p • gradf x)
    (hψ_var : ∀ x : E,
      ∫ u : α, ‖ψ x u‖ ^ 2 ∂ν' - ‖p • gradf x‖ ^ 2 ≤ c₁ * ‖gradf x‖ ^ 2 + p * σSq) :
    Optimization.IsStochasticGradABC f gradf fInf 0 (1 + (p * (B : ℝ))⁻¹) (σSq / (p * (B : ℝ)))
      (fun x (z : Fin B → α) ↦ (p * (B : ℝ))⁻¹ • ∑ j : Fin B, ψ x (z j))
      (Measure.pi fun _ : Fin B ↦ ν') := by
  let μM : Measure (Fin B → α) := Measure.pi fun _ : Fin B ↦ ν'
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hpB_pos : 0 < p * (B : ℝ) := mul_pos hp_pos hB_pos
  have hmp : ∀ j : Fin B, MeasurePreserving (fun z : Fin B → α ↦ z j) μM ν' := fun j ↦
    measurePreserving_eval (fun _ : Fin B ↦ ν') j
  have hmean : ∀ x : E, ∀ j : Fin B, ∫ z : Fin B → α, ψ x (z j) ∂μM = p • gradf x := fun x j ↦ by
    rw [integral_eval_pi ν' j (ψ x) (hψ_L2 x).aestronglyMeasurable, hψ_mean x]
  rw [Optimization.isStochasticGradABC_iff]
  refine ⟨le_rfl, by positivity, div_nonneg hσ hpB_pos.le, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hsum : MemLp (fun z : Fin B → α ↦ ∑ j : Fin B, ψ x (z j)) 2 μM := by
      rw [show (fun z : Fin B → α ↦ ∑ j : Fin B, ψ x (z j)) =
          ∑ j ∈ (Finset.univ : Finset (Fin B)), fun z ↦ ψ x (z j) by ext z; simp]
      exact memLp_finsetSum' Finset.univ fun j _ ↦ (hψ_L2 x).comp_measurePreserving (hmp j)
    exact hsum.const_smul _
  · have hint : ∀ j : Fin B, Integrable (fun z : Fin B → α ↦ ψ x (z j)) μM := fun j ↦
      ((hψ_L2 x).comp_measurePreserving (hmp j)).integrable one_le_two
    rw [integral_smul, integral_finsetSum _ fun j _ ↦ hint j]
    simp only [hmean x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ B, smul_smul, mul_comm (B : ℝ) p, inv_mul_cancel₀ hpB_pos.ne',
      one_smul]
  · have hind : Pairwise fun i j : Fin B ↦
        IndepFun (fun z : Fin B → α ↦ ψ x (z i)) (fun z ↦ ψ x (z j)) μM := fun _ _ hij ↦
      (iIndepFun_pi (μ := fun _ : Fin B ↦ ν') (X := fun _ u ↦ ψ x u)
        fun _ ↦ (hψ_sm x).measurable.aemeasurable).indepFun hij
    have hvar_j : ∀ j : Fin B,
        ∫ z : Fin B → α, ‖ψ x (z j)‖ ^ 2 ∂μM - ‖∫ z : Fin B → α, ψ x (z j) ∂μM‖ ^ 2 ≤
          c₁ * ‖gradf x‖ ^ 2 + p * σSq := fun j ↦ by
      rw [hmean x j, integral_eval_pi ν' j (fun u ↦ ‖ψ x u‖ ^ 2)
        ((hψ_L2 x).integrable_norm_pow (by norm_num)).aestronglyMeasurable]
      exact hψ_var x
    have hsum_le : ∫ z : Fin B → α, ‖∑ j : Fin B, ψ x (z j)‖ ^ 2 ∂μM ≤
        ((p * (B : ℝ)) ^ 2 + p * (B : ℝ)) * ‖gradf x‖ ^ 2 + p * (B : ℝ) * σSq := by
      rw [Optimization.integral_norm_sum_sq_of_indepFun hind
        (fun j ↦ (hψ_L2 x).comp_measurePreserving (hmp j))]
      have hfst : ‖∑ j : Fin B, ∫ z : Fin B → α, ψ x (z j) ∂μM‖ ^ 2 =
          (p * (B : ℝ)) ^ 2 * ‖gradf x‖ ^ 2 := by
        simp only [hmean x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ B, smul_smul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg B) hp_pos.le), mul_pow]; ring
      have htail : ∑ j : Fin B,
          (∫ z : Fin B → α, ‖ψ x (z j)‖ ^ 2 ∂μM - ‖∫ z : Fin B → α, ψ x (z j) ∂μM‖ ^ 2) ≤
            (B : ℝ) * (c₁ * ‖gradf x‖ ^ 2 + p * σSq) :=
        (Finset.sum_le_sum fun j _ ↦ hvar_j j).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hc1 : (B : ℝ) * c₁ * ‖gradf x‖ ^ 2 ≤ p * (B : ℝ) * ‖gradf x‖ ^ 2 := by
        rw [mul_comm (B : ℝ) c₁]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1_le hB_pos.le) (sq_nonneg _)
      linarith
    have hnorm : ∀ z : Fin B → α, ‖(p * (B : ℝ))⁻¹ • ∑ j : Fin B, ψ x (z j)‖ ^ 2 =
        ((p * (B : ℝ))⁻¹) ^ 2 * ‖∑ j : Fin B, ψ x (z j)‖ ^ 2 := fun _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    simp_rw [hnorm, integral_const_mul]
    calc ((p * (B : ℝ))⁻¹) ^ 2 * ∫ z : Fin B → α, ‖∑ j : Fin B, ψ x (z j)‖ ^ 2 ∂μM
        ≤ ((p * (B : ℝ))⁻¹) ^ 2 *
            (((p * (B : ℝ)) ^ 2 + p * (B : ℝ)) * ‖gradf x‖ ^ 2 + p * (B : ℝ) * σSq) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = 2 * 0 * (f x - fInf) + (1 + (p * (B : ℝ))⁻¹) * ‖gradf x‖ ^ 2 + σSq / (p * (B : ℝ)) := by
          field_simp [hp_pos.ne', hB_pos.ne']; ring

private lemma isStochasticGradABC_of_sharp_of_one_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {f : E → ℝ} {gradf : E → E} {G : E → Ω → E}
    {μ : Measure Ω} {fInf M C : ℝ}
    (h : Optimization.IsStochasticGradABC f gradf fInf 0 (1 + M⁻¹) C G μ) (hM : 1 ≤ M) :
    Optimization.IsStochasticGradABC f gradf fInf 0 2 C G μ := by
  rw [Optimization.isStochasticGradABC_iff] at h ⊢
  rcases h with ⟨_, _, hC, hL2, hmean, hsq⟩
  refine ⟨le_rfl, by norm_num, hC, hL2, hmean, fun x ↦ (hsq x).trans ?_⟩
  have hinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  nlinarith [sq_nonneg ‖gradf x‖]

/-- Single-device Rennala minibatch estimator satisfies `(0, 2, σ² / B)` expected smoothness. -/
theorem singleDeviceRennala_isStochasticGradABC {E Ωs : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ωs] {f : E → ℝ} {gradf : E → E} {g : E → Ωs → E} {μ : Measure Ωs}
    [IsProbabilityMeasure μ] {σSq : ℝ} (hvar : IsUnbiasedVarianceBounded gradf g μ σSq)
    (hg : StronglyMeasurable (Function.uncurry g)) (fInf : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    Optimization.IsStochasticGradABC f gradf fInf 0 2 (σSq / (B : ℝ))
      (singleDeviceRennalaGrad g B) (Measure.pi fun _ : Fin B ↦ μ) := by
  have h1B : (1 : ℝ) ≤ 1 * (B : ℝ) := by rw [one_mul]; exact_mod_cast hB
  have hsharp := isStochasticGradABC_pi_avg_sharp (f := f) (gradf := gradf) (ψ := g) (ν' := μ)
    (fInf := fInf) (p := 1) (c₁ := 0) (σSq := σSq) (B := B) zero_lt_one zero_le_one
    hvar.nonneg hB (fun x ↦ hg.comp_measurable (measurable_const.prodMk measurable_id))
    hvar.memLp (fun x ↦ by simpa using hvar.integral_eq x) fun x ↦ by
      have hd := Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance (hvar.memLp x)
      rw [hvar.integral_eq x] at hd; simp only [one_smul, zero_mul, zero_add, one_mul]
      linarith [hvar.variance_le x]
  have hcore := isStochasticGradABC_of_sharp_of_one_le hsharp h1B
  rw [show singleDeviceRennalaGrad g B =
      fun x (z : Fin B → Ωs) ↦ ((1 : ℝ) * (B : ℝ))⁻¹ • ∑ j : Fin B, g x (z j) by
    ext x z; simp [singleDeviceRennalaGrad_apply]]
  simpa only [one_mul] using hcore

/-- Single-device MindFlayer estimator satisfies sharp `(0, 1 + (p * B)⁻¹, σ² / (p * B))` expected
smoothness for every `1 ≤ B` and `0 < p`. -/
theorem singleDeviceMindFlayer_isStochasticGradABC_sharp {E Ωs : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ωs] {f : E → ℝ} {gradf : E → E} {g : E → Ωs → E} {μ : Measure Ωs}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν] {σSq : ℝ}
    (hvar : IsUnbiasedVarianceBounded gradf g μ σSq)
    (hg : StronglyMeasurable (Function.uncurry g)) (fInf : ℝ) {B : ℕ} {t : ℝ}
    (hB : 1 ≤ B) (hp : 0 < cdf ν t) :
    Optimization.IsStochasticGradABC f gradf fInf 0
      (1 + (cdf ν t * (B : ℝ))⁻¹) (σSq / (cdf ν t * (B : ℝ)))
      (singleDeviceMindFlayerGrad g B (cdf ν t) t) (Measure.pi fun _ : Fin B ↦ ν.prod μ) := by
  let p : ℝ := cdf ν t
  let μTrial : Measure (ℝ × Ωs) := ν.prod μ
  let b0 : E → ℝ × Ωs → E := fun x u ↦ if u.1 ≤ t then g x u.2 else 0
  have hb0_sm : ∀ x : E, StronglyMeasurable (b0 x) := fun x ↦
    ((hg.comp_measurable (measurable_const.prodMk measurable_id)).comp_measurable
      measurable_snd).ite (measurableSet_Iic.preimage measurable_fst) stronglyMeasurable_const
  have hb0_L2 : ∀ x : E, MemLp (b0 x) 2 μTrial := fun x ↦ by
    refine (((hvar.memLp x).comp_measurePreserving measurePreserving_snd).norm).mono'
      (hb0_sm x).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    dsimp only [b0]; split_ifs <;> simp
  have hb0_mean : ∀ x : E, ∫ u : ℝ × Ωs, b0 x u ∂μTrial = p • gradf x := fun x ↦ by
    rw [integral_prod (b0 x) ((hb0_L2 x).integrable one_le_two)]
    have hinner : ∀ r : ℝ,
        (∫ s : Ωs, b0 x (r, s) ∂μ) = (Iic t).indicator (fun _ ↦ gradf x) r := fun r ↦ by
      dsimp only [b0]; by_cases hr : r ≤ t <;> simp [hr, hvar.integral_eq x]
    simp_rw [hinner]; rw [integral_indicator measurableSet_Iic, setIntegral_const, ← cdf_eq_real]
  have hb0_var : ∀ x : E,
      ∫ u : ℝ × Ωs, ‖b0 x u‖ ^ 2 ∂μTrial - ‖p • gradf x‖ ^ 2 ≤ p * ‖gradf x‖ ^ 2 + p * σSq :=
    fun x ↦ by
      rw [integral_prod _ ((hb0_L2 x).integrable_norm_pow (by norm_num))]
      have hinner : ∀ r : ℝ, (∫ s : Ωs, ‖b0 x (r, s)‖ ^ 2 ∂μ) =
          (Iic t).indicator (fun _ ↦ ∫ s : Ωs, ‖g x s‖ ^ 2 ∂μ) r := fun r ↦ by
        dsimp only [b0]; by_cases hr : r ≤ t <;> simp [hr]
      simp_rw [hinner]
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, ← cdf_eq_real]
      have hd := Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance (hvar.memLp x)
      rw [hvar.integral_eq x] at hd
      have hle := mul_le_mul_of_nonneg_left (show ∫ s : Ωs, ‖g x s‖ ^ 2 ∂μ ≤ ‖gradf x‖ ^ 2 + σSq
        by linarith [hvar.variance_le x]) (cdf_nonneg ν t)
      linarith [sq_nonneg ‖p • gradf x‖]
  exact isStochasticGradABC_pi_avg_sharp hp le_rfl hvar.nonneg hB hb0_sm hb0_L2
    hb0_mean hb0_var

/-- Single-device MindFlayer estimator satisfies `(0, 2, σ² / (p * B))` expected smoothness when
`1 ≤ p * B`. -/
theorem singleDeviceMindFlayer_isStochasticGradABC {E Ωs : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ωs] {f : E → ℝ} {gradf : E → E} {g : E → Ωs → E} {μ : Measure Ωs}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν] {σSq : ℝ}
    (hvar : IsUnbiasedVarianceBounded gradf g μ σSq)
    (hg : StronglyMeasurable (Function.uncurry g)) (fInf : ℝ) {B : ℕ} {t : ℝ}
    (hpB : 1 ≤ cdf ν t * (B : ℝ)) :
    Optimization.IsStochasticGradABC f gradf fInf 0 2 (σSq / (cdf ν t * (B : ℝ)))
      (singleDeviceMindFlayerGrad g B (cdf ν t) t) (Measure.pi fun _ : Fin B ↦ ν.prod μ) := by
  have hp : 0 < cdf ν t := lt_of_le_of_ne (cdf_nonneg ν t) fun h0 ↦ by
    rw [← h0, zero_mul] at hpB; linarith
  have hB : 1 ≤ B := by
    by_contra h; rw [show B = 0 by omega, Nat.cast_zero, mul_zero] at hpB; linarith
  exact isStochasticGradABC_of_sharp_of_one_le
    (singleDeviceMindFlayer_isStochasticGradABC_sharp hvar hg fInf hB hp) hpB

/-- Ergodic gradient convergence of single-device Rennala SGD and MindFlayer SGD in the
small-accuracy regime `ε ≤ σ² / B`, for any batch size `1 ≤ B` and completion probability
`0 < cdf ν t`. -/
theorem proposition_iterations_single_device_convergence {E Ωs : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ωs] {f : E → ℝ} {gradf : E → E} {g : E → Ωs → E} {μ : Measure Ωs}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {L fInf σSq ε t : ℝ} {B K_R K_M : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hvar : IsUnbiasedVarianceBounded gradf g μ σSq) (hg : StronglyMeasurable (Function.uncurry g))
    (hL : 0 < L) (hε : 0 < ε) (x₀ : E)
    (hB : 1 ≤ B) (hp : 0 < cdf ν t) (hsmall : ε ≤ σSq / (B : ℝ)) (hKR1 : 1 ≤ K_R)
    (hKR : (8 * L * initialGap f fInf x₀ / ε) * max 1 (σSq / (ε * (B : ℝ))) ≤ K_R)
    (hKM : (K_R : ℝ) / cdf ν t ≤ K_M) :
    ((K_R : ℝ)⁻¹ * ∑ k ∈ Finset.range K_R,
      ∫ ω : ℕ → Fin B → Ωs,
        ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀) (singleDeviceRennalaGrad g B)
          (Optimization.sgdStepSize L 0 2 (σSq / (B : ℝ)) ε K_R)
          (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ Measure.pi fun _ : Fin B ↦ μ)) ≤ ε) ∧
    ((K_M : ℝ)⁻¹ * ∑ k ∈ Finset.range K_M,
      ∫ ω : ℕ → Fin B → ℝ × Ωs,
        ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀)
          (singleDeviceMindFlayerGrad g B (cdf ν t) t)
          (Optimization.sgdStepSize L 0 2 (σSq / (cdf ν t * (B : ℝ))) ε K_M)
          (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ Measure.pi fun _ : Fin B ↦ ν.prod μ)) ≤ ε) := by
  let p : ℝ := cdf ν t
  have hp1 : p ≤ 1 := cdf_le_one ν t
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hpB_pos : 0 < p * (B : ℝ) := mul_pos hp hBpos
  have hσ_pos : 0 < σSq := (mul_pos hε hBpos).trans_le ((le_div_iff₀ hBpos).1 hsmall)
  let Bsharp : ℝ := 1 + (p * (B : ℝ))⁻¹
  let CM : ℝ := σSq / (p * (B : ℝ))
  have hBsharp_pos : 0 < Bsharp := by dsimp [Bsharp]; positivity
  have hCM_pos : 0 < CM := div_pos hσ_pos hpB_pos
  have h1_le_ratio : 1 ≤ σSq / (ε * (B : ℝ)) :=
    (one_le_div (mul_pos hε hBpos)).2 ((le_div_iff₀ hBpos).1 hsmall)
  have h2p_le : 2 / p ≤ 2 * CM / ε := by
    have hmul := mul_le_mul_of_nonneg_left h1_le_ratio (div_pos two_pos hp).le
    calc 2 / p = (2 / p) * 1 := (mul_one _).symm
      _ ≤ (2 / p) * (σSq / (ε * (B : ℝ))) := hmul
      _ = 2 * CM / ε := by dsimp [CM]; field_simp [hp.ne', hBpos.ne', hε.ne']
  have hBsharp_le : Bsharp ≤ 2 * CM / ε := by
    have hBinv : (B : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    have hle2p : Bsharp ≤ 2 / p := by
      rw [le_div_iff₀ hp]
      have h1 : Bsharp * p = p + (B : ℝ)⁻¹ := by
        dsimp [Bsharp]; rw [add_mul, one_mul, mul_inv, mul_comm p⁻¹, mul_assoc,
          inv_mul_cancel₀ hp.ne', mul_one]
      linarith
    exact hle2p.trans h2p_le
  have h2_le : 2 ≤ 2 * CM / ε :=
    (le_div_self zero_le_two hp hp1).trans h2p_le
  have hstep_eq :
      Optimization.sgdStepSize L 0 2 CM ε K_M = Optimization.sgdStepSize L 0 Bsharp CM ε K_M := by
    have hLC : 0 < L * CM := mul_pos hL hCM_pos
    simp only [Optimization.sgdStepSize_A_zero, hLC, ↓reduceIte]
    have hstep_le : ∀ {M : ℝ}, 0 < M → M ≤ 2 * CM / ε → ε / (2 * L * CM) ≤ (L * M)⁻¹ :=
      fun {M} hM hM_le ↦ by
        rw [div_le_iff₀ (mul_pos (mul_pos two_pos hL) hCM_pos)]
        have h1 : M * ε ≤ 2 * CM := (le_div_iff₀ hε).1 hM_le
        calc ε = (M * ε) * (L * M)⁻¹ * L := by field_simp [hL.ne', hM.ne']
          _ ≤ (2 * CM) * (L * M)⁻¹ * L :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (mul_pos hL hM).le)) hL.le
          _ = (L * M)⁻¹ * (2 * L * CM) := by ring
    rw [min_eq_right (hstep_le two_pos h2_le), min_eq_right (hstep_le hBsharp_pos hBsharp_le)]
  have hmax_eq : ∀ M : ℝ, max (2 : ℝ) (2 * (σSq / M) / ε) = 2 * max 1 (σSq / (ε * M)) :=
    fun M ↦ by rw [mul_max_of_nonneg _ _ zero_le_two, mul_one]; congr 1; ring
  have hKR_abc : (4 * initialGap f fInf x₀ * L / ε) * max 2 (2 * (σSq / (B : ℝ)) / ε) ≤ K_R := by
    rw [hmax_eq (B : ℝ)]
    linarith [show (4 * initialGap f fInf x₀ * L / ε) * (2 * max 1 (σSq / (ε * (B : ℝ)))) =
        (8 * L * initialGap f fInf x₀ / ε) * max 1 (σSq / (ε * (B : ℝ))) by ring]
  have hKM1 : 1 ≤ K_M := by
    have h1 : (1 : ℝ) ≤ K_R := by exact_mod_cast hKR1
    exact_mod_cast (h1.trans (le_div_self (by positivity) hp hp1)).trans hKM
  have hKM_abc :
      (4 * initialGap f fInf x₀ * L / ε) * max Bsharp (2 * CM / ε) ≤ K_M := by
    rw [max_eq_right hBsharp_le, ← max_eq_right h2_le, hmax_eq (p * (B : ℝ)),
      show (4 * initialGap f fInf x₀ * L / ε) * (2 * max 1 (σSq / (ε * (p * (B : ℝ))))) =
        max 1 (σSq / (ε * (p * (B : ℝ)))) * (8 * L * initialGap f fInf x₀ / ε) by ring,
      proposition_iterations_formula hε hBpos hp hp1 hsmall]
    exact ((div_le_div_iff_of_pos_right hp).2
      (by linarith [show max 1 (σSq / (ε * (B : ℝ))) * (8 * L * initialGap f fInf x₀ / ε) =
        (8 * L * initialGap f fInf x₀ / ε) * max 1 (σSq / (ε * (B : ℝ))) by ring])).trans hKM
  refine ⟨classical_sgd_bc_avg_convergence_infinitePi hf hlow
      (singleDeviceRennala_isStochasticGradABC hvar hg fInf hB)
      (stronglyMeasurable_singleDeviceRennalaGrad hg B) hL two_pos hε x₀ hKR1 hKR_abc, ?_⟩
  change (K_M : ℝ)⁻¹ * ∑ k ∈ Finset.range K_M,
    ∫ ω : ℕ → Fin B → ℝ × Ωs,
      ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀)
        (singleDeviceMindFlayerGrad g B p t)
        (Optimization.sgdStepSize L 0 2 CM ε K_M)
        (fun m ω ↦ ω m) k ω)‖ ^ 2
        ∂(Measure.infinitePi (fun _ ↦ Measure.pi fun _ : Fin B ↦ ν.prod μ)) ≤ ε
  rw [hstep_eq]
  exact classical_sgd_bc_avg_convergence_infinitePi hf hlow
    (singleDeviceMindFlayer_isStochasticGradABC_sharp hvar hg fInf hB hp)
    (stronglyMeasurable_singleDeviceMindFlayerGrad hg B p t)
    hL hBsharp_pos hε x₀ hKM1 hKM_abc

end SingleDeviceIterations

/-! ### Threshold choice and optimality -/

section ThresholdChoice

/-- If `p ≥ (τ + t) / (τ + E[η])`, MindFlayer's single-device runtime bound is at most Rennala's
runtime. -/
theorem mindFlayer_faster_of_cond {K B τ t Eη p : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hE : 0 < τ + Eη) (hp : 0 < p) (hcond : (τ + t) / (τ + Eη) ≤ p) :
    singleDeviceMindFlayerTimeBound K B τ t p ≤ singleDeviceRennalaTotalTime K B τ Eη := by
  simp only [singleDeviceMindFlayerTimeBound_apply, singleDeviceRennalaTotalTime_apply]
  have h2 : (τ + t) / p ≤ τ + Eη := (div_le_iff₀ hp).2 (by linarith [(div_le_iff₀ hE).1 hcond])
  linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hB),
    show (K / p) * B * (τ + t) = (K * B) * ((τ + t) / p) by ring]
/-- Strict version of `mindFlayer_faster_of_cond` when `0 < K`, `0 < B`, and
`(τ + t) / (τ + E[η]) < p`. -/
theorem mindFlayer_strictly_faster_of_cond {K B τ t Eη p : ℝ} (hK : 0 < K) (hB : 0 < B)
    (hE : 0 < τ + Eη) (hp : 0 < p) (hcond : (τ + t) / (τ + Eη) < p) :
    singleDeviceMindFlayerTimeBound K B τ t p < singleDeviceRennalaTotalTime K B τ Eη := by
  simp only [singleDeviceMindFlayerTimeBound_apply, singleDeviceRennalaTotalTime_apply]
  have h2 : (τ + t) / p < τ + Eη := (div_lt_iff₀ hp).2 (by linarith [(div_lt_iff₀ hE).1 hcond])
  linarith [mul_lt_mul_of_pos_left h2 (mul_pos hK hB),
    show (K / p) * B * (τ + t) = (K * B) * ((τ + t) / p) by ring]
/-- Any threshold `t` satisfying `(τ + t) / (τ + E[η]) ≤ p` with `p ≤ 1` and `0 < τ + E[η]` obeys
`t ≤ E[η]`. -/
theorem le_mean_of_faster_cond {τ t Eη p : ℝ} (hp1 : p ≤ 1) (hE : 0 < τ + Eη)
    (hcond : (τ + t) / (τ + Eη) ≤ p) : t ≤ Eη := by
  linarith [(div_le_one hE).1 (hcond.trans hp1)]
/-- Order-equivalence between `singleDeviceMindFlayerTimeBound` and `(τ + t) / cdf ν t`. -/
theorem singleDeviceMindFlayerTimeBound_le_iff_ratio {ν : Measure ℝ} {K B τ t₁ t₂ : ℝ}
    (hKB : 0 < K * B) :
    singleDeviceMindFlayerTimeBound K B τ t₁ (cdf ν t₁) ≤
        singleDeviceMindFlayerTimeBound K B τ t₂ (cdf ν t₂) ↔
      (τ + t₁) / cdf ν t₁ ≤ (τ + t₂) / cdf ν t₂ := by
  simp only [singleDeviceMindFlayerTimeBound_apply]
  rw [show (K / cdf ν t₁) * B * (τ + t₁) = (K * B) * ((τ + t₁) / cdf ν t₁) by ring,
    show (K / cdf ν t₂) * B * (τ + t₂) = (K * B) * ((τ + t₂) / cdf ν t₂) by ring]
  exact mul_le_mul_iff_right₀ hKB
/-- Minimizing `singleDeviceMindFlayerTimeBound K B τ t (cdf ν t)` over `S` is equivalent to
minimizing `(τ + t) / cdf ν t` over `S`. -/
theorem argmin_time_iff_ratio {ν : Measure ℝ} {K B τ : ℝ} (hKB : 0 < K * B) (S : Set ℝ) (t₀ : ℝ) :
    IsMinOn (fun t ↦ singleDeviceMindFlayerTimeBound K B τ t (cdf ν t)) S t₀ ↔
      IsMinOn (fun t ↦ (τ + t) / cdf ν t) S t₀ :=
  ⟨fun h _ ht ↦ (singleDeviceMindFlayerTimeBound_le_iff_ratio hKB).1 (h ht),
   fun h _ ht ↦ (singleDeviceMindFlayerTimeBound_le_iff_ratio hKB).2 (h ht)⟩

end ThresholdChoice

/-! ### Skewness, median threshold speedup, and lognormal separation -/

section SkewnessAndLogNormal

/-- Skewness coefficient `s = E[η] - Med[η]` of a real distribution `ν`. -/
def skewnessCoeff (ν : Measure ℝ) : ℝ := (∫ x, x ∂ν) - ν.quantile (1 / 2)
theorem skewnessCoeff_def (ν : Measure ℝ) : skewnessCoeff ν = (∫ x, x ∂ν) - ν.quantile (1 / 2) := by
  rfl
@[simp] theorem skewnessCoeff_apply (ν : Measure ℝ) :
    skewnessCoeff ν = (∫ x, x ∂ν) - ν.quantile (1 / 2) := by rfl
/-- For every real measure `ν`, `1 / 2 ≤ cdf ν (ν.quantile (1 / 2))`. -/
theorem one_half_le_cdf_quantile (ν : Measure ℝ) : (1 / 2 : ℝ) ≤ cdf ν (ν.quantile (1 / 2)) :=
  Measure.le_cdf_quantile ν (by norm_num)
/-- At the median `m = ν.quantile (1 / 2)`, MindFlayer's time bound is at most
`2 * K * B * (τ + m)`. -/
theorem mindFlayer_median_time_le {K B τ : ℝ} (ν : Measure ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hτm : 0 ≤ τ + ν.quantile (1 / 2)) :
    singleDeviceMindFlayerTimeBound K B τ (ν.quantile (1 / 2)) (cdf ν (ν.quantile (1 / 2))) ≤
      2 * K * B * (τ + ν.quantile (1 / 2)) := by
  rw [singleDeviceMindFlayerTimeBound_apply]
  have hinv : (cdf ν (ν.quantile (1 / 2)))⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (one_half_le_cdf_quantile ν)
    norm_num at h; exact h
  linarith [mul_le_mul_of_nonneg_right hinv (mul_nonneg (mul_nonneg hK hB) hτm),
    show (K / cdf ν (ν.quantile (1 / 2))) * B * (τ + ν.quantile (1 / 2)) =
      (cdf ν (ν.quantile (1 / 2)))⁻¹ * (K * B * (τ + ν.quantile (1 / 2))) by ring]
/-- If the skewness coefficient satisfies `τ + Med[η] < skewnessCoeff ν`, MindFlayer at the median
threshold is strictly faster than single-device Rennala SGD. -/
theorem proposition_median_faster {K B τ : ℝ} (ν : Measure ℝ) (hK : 0 < K) (hB : 0 < B)
    (hτm : 0 ≤ τ + ν.quantile (1 / 2)) (hskew : τ + ν.quantile (1 / 2) < skewnessCoeff ν) :
    singleDeviceMindFlayerTimeBound K B τ (ν.quantile (1 / 2)) (cdf ν (ν.quantile (1 / 2))) <
      singleDeviceRennalaTotalTime K B τ (∫ x, x ∂ν) := by
  rw [singleDeviceRennalaTotalTime_apply]; rw [skewnessCoeff_apply] at hskew
  have hlt : (K * B) * (2 * (τ + ν.quantile (1 / 2))) < (K * B) * (τ + ∫ x, x ∂ν) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos hK hB)
  linarith [mindFlayer_median_time_le ν hK.le hB.le hτm]
/-- If `skewnessCoeff ν = (τ + Med[η]) * (2 * α - 1)` with `α > 0`, the runtime ratio of
single-device Rennala SGD over MindFlayer SGD at the median threshold is at least `α`. -/
theorem proposition_median_ratio {K B τ α : ℝ} (ν : Measure ℝ) (hK : 0 < K) (hB : 0 < B)
    (hτm : 0 < τ + ν.quantile (1 / 2)) (hα : 0 < α)
    (hskew : skewnessCoeff ν = (τ + ν.quantile (1 / 2)) * (2 * α - 1)) :
    α ≤ singleDeviceRennalaTotalTime K B τ (∫ x, x ∂ν) /
      singleDeviceMindFlayerTimeBound K B τ (ν.quantile (1 / 2))
        (cdf ν (ν.quantile (1 / 2))) := by
  have hpos_mf : 0 < singleDeviceMindFlayerTimeBound K B τ (ν.quantile (1 / 2))
      (cdf ν (ν.quantile (1 / 2))) := by
    rw [singleDeviceMindFlayerTimeBound_apply]
    exact mul_pos (mul_pos (div_pos hK
      (lt_of_lt_of_le (by norm_num) (one_half_le_cdf_quantile ν))) hB) hτm
  have hmean : τ + ∫ x, x ∂ν = 2 * α * (τ + ν.quantile (1 / 2)) := by
    rw [skewnessCoeff_apply] at hskew; linarith
  have hnum_nn : 0 ≤ singleDeviceRennalaTotalTime K B τ (∫ x, x ∂ν) := by
    rw [singleDeviceRennalaTotalTime_apply, hmean]; positivity
  calc α = singleDeviceRennalaTotalTime K B τ (∫ x, x ∂ν) /
        (2 * K * B * (τ + ν.quantile (1 / 2))) := by
          rw [singleDeviceRennalaTotalTime_apply, hmean]; field_simp [hK.ne', hB.ne', hτm.ne']
    _ ≤ singleDeviceRennalaTotalTime K B τ (∫ x, x ∂ν) /
          singleDeviceMindFlayerTimeBound K B τ (ν.quantile (1 / 2))
            (cdf ν (ν.quantile (1 / 2))) :=
        div_le_div_of_nonneg_left hnum_nn hpos_mf (mindFlayer_median_time_le ν hK.le hB.le hτm.le)

/-- Exact median of `logNormalMeasure m v` is `Real.exp m` for all `m` and `v ≥ 0`. -/
theorem median_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    (TauCeti.Probability.logNormalMeasure m v).quantile (1 / 2) = Real.exp m := by
  by_cases hv : v = 0
  · subst hv
    rw [Measure.quantile_def,
      show {x : ℝ | (1 / 2 : ℝ) ≤ cdf (TauCeti.Probability.logNormalMeasure m 0) x} =
          Ici (Real.exp m) by
        ext x
        simp only [mem_ofPred_eq, Set.mem_Ici, TauCeti.Probability.cdf_logNormalMeasure_zero_var]
        split_ifs with hx <;> norm_num [hx],
      csInf_Ici]
  · have hcdf : cdf (TauCeti.Probability.logNormalMeasure m v) (Real.exp m) = 1 / 2 := by
      simp only [TauCeti.Probability.cdf_logNormalMeasure_eq m hv (Real.exp m),
        not_le.2 (Real.exp_pos m), ↓reduceIte, Real.log_exp, sub_self, zero_div,
        TauCeti.Real.erf_zero, add_zero]
    have hsub : cdf (TauCeti.Probability.logNormalMeasure m v) ⁻¹' Ioo 0 1 ⊆ Ici 0 := by
      intro x hx; by_contra hle
      have hx0 : x ≤ 0 := le_of_not_ge (by simpa [Set.mem_Ici] using hle)
      have h0 : cdf (TauCeti.Probability.logNormalMeasure m v) x = 0 := by
        simp only [TauCeti.Probability.cdf_logNormalMeasure_eq m hv x, hx0, ↓reduceIte]
      exact (h0 ▸ hx.1).false
    have hmono := (Measure.strictMonoOn_cdf_of_subset_support
      (TauCeti.Probability.logNormalMeasure m v) ordConnected_Ici
      (by rw [TauCeti.Probability.support_logNormalMeasure m hv])).mono hsub
    exact Measure.quantile_eq_of_cdf_eq _ hmono hcdf (by norm_num)
/-- Exact skewness coefficient of `logNormalMeasure m v`: `exp (m + v / 2) - exp m`. -/
theorem skewnessCoeff_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    skewnessCoeff (TauCeti.Probability.logNormalMeasure m v) =
      Real.exp (m + (v : ℝ) / 2) - Real.exp m := by
  rw [skewnessCoeff_def, TauCeti.Probability.integral_id_logNormalMeasure, median_logNormalMeasure]
/-- Lognormal speedup ratio over Rennala grows without bound as variance `v` increases. -/
theorem exists_logNormal_ratio_ge {K B τ : ℝ} (hK : 0 < K) (hB : 0 < B) (hτ : 0 ≤ τ) (M : ℝ) :
    ∃ v : ℝ≥0, M ≤ singleDeviceRennalaTotalTime K B τ
        (∫ x, x ∂TauCeti.Probability.logNormalMeasure 0 v) /
      singleDeviceMindFlayerTimeBound K B τ 1
        (cdf (TauCeti.Probability.logNormalMeasure 0 v) 1) := by
  let α : ℝ := max 1 M
  let target : ℝ := 1 + (τ + 1) * (2 * α - 1)
  have htarget1 : 1 ≤ target := by
    have : 0 ≤ (τ + 1) * (2 * α - 1) := mul_nonneg (by linarith) (by linarith [le_max_left 1 M])
    dsimp [target]; linarith
  let v : ℝ≥0 := ⟨2 * Real.log target, mul_nonneg zero_le_two (Real.log_nonneg htarget1)⟩
  have hv_coe : (v : ℝ) = 2 * Real.log target := rfl
  refine ⟨v, ?_⟩
  have hmed : (TauCeti.Probability.logNormalMeasure 0 v).quantile (1 / 2) = 1 := by
    rw [median_logNormalMeasure, Real.exp_zero]
  have hskew : skewnessCoeff (TauCeti.Probability.logNormalMeasure 0 v) =
      (τ + (TauCeti.Probability.logNormalMeasure 0 v).quantile (1 / 2)) * (2 * α - 1) := by
    rw [skewnessCoeff_logNormalMeasure, hmed, Real.exp_zero, zero_add, hv_coe,
      show 2 * Real.log target / 2 = Real.log target by ring,
      Real.exp_log (lt_of_lt_of_le zero_lt_one htarget1)]
    dsimp [target]; ring
  have hratio := proposition_median_ratio (TauCeti.Probability.logNormalMeasure 0 v) hK hB
    (by rw [hmed]; linarith) (lt_of_lt_of_le zero_lt_one (le_max_left 1 M)) hskew
  rw [hmed] at hratio; exact (le_max_right 1 M).trans hratio

/-- General-location lognormal speedup: for any location `m : ℝ`, `0 < K`, `0 < B`, `0 ≤ τ`, and
target ratio `M`, some log-variance `v : ℝ≥0` achieves runtime ratio `≥ M` at the median threshold
`t = Med[η] = exp m`. -/
theorem exists_logNormal_median_ratio_ge {K B τ : ℝ} (m : ℝ) (hK : 0 < K) (hB : 0 < B)
    (hτ : 0 ≤ τ) (M : ℝ) :
    ∃ v : ℝ≥0,
      let ν := TauCeti.Probability.logNormalMeasure m v
      let med := ν.quantile (1 / 2)
      M ≤ singleDeviceRennalaTotalTime K B τ (∫ x, x ∂ν) /
        singleDeviceMindFlayerTimeBound K B τ med (cdf ν med) := by
  let α : ℝ := max 1 M
  let target : ℝ := 1 + ((τ + Real.exp m) * (2 * α - 1)) / Real.exp m
  have htarget1 : 1 ≤ target := by
    have hnum : 0 ≤ (τ + Real.exp m) * (2 * α - 1) :=
      mul_nonneg (by linarith [Real.exp_pos m]) (by linarith [le_max_left 1 M])
    dsimp [target]
    linarith [div_nonneg hnum (Real.exp_pos m).le]
  let v : ℝ≥0 := ⟨2 * Real.log target, mul_nonneg zero_le_two (Real.log_nonneg htarget1)⟩
  have hv_coe : (v : ℝ) = 2 * Real.log target := rfl
  refine ⟨v, ?_⟩
  let ν := TauCeti.Probability.logNormalMeasure m v
  have hmed : ν.quantile (1 / 2) = Real.exp m := median_logNormalMeasure m v
  have hexp_pos : 0 < Real.exp m := Real.exp_pos m
  have hskew : skewnessCoeff ν = (τ + ν.quantile (1 / 2)) * (2 * α - 1) := by
    rw [skewnessCoeff_logNormalMeasure, hmed, hv_coe,
      show m + 2 * Real.log target / 2 = m + Real.log target by ring,
      Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one htarget1)]
    dsimp [target]
    field_simp [hexp_pos.ne']
    ring
  have hratio := proposition_median_ratio ν hK hB
    (by rw [hmed]; linarith) (lt_of_lt_of_le zero_lt_one (le_max_left 1 M)) hskew
  exact (le_max_right 1 M).trans hratio

/-- Direct expectation-level form of `proposition_median_faster`: when
`τ + Med[η] < skewnessCoeff ν`, MindFlayer's actual expected total runtime
`(K / p) * E[\tilde{T}_B(Med[η])]` is strictly smaller than Rennala's runtime `K * E[T_B]`. -/
theorem proposition_median_actual_faster {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {B : ℕ} {K τ : ℝ} {η : Fin B → Ω → ℝ}
    (hK : 0 < K) (hB : 1 ≤ B) (hη : ∀ j, AEMeasurable (η j) P) (hmap : ∀ j, P.map (η j) = ν)
    (hint : Integrable id ν) (hτm : 0 ≤ τ + ν.quantile (1 / 2))
    (hskew : τ + ν.quantile (1 / 2) < skewnessCoeff ν) :
    let m := ν.quantile (1 / 2)
    (K / cdf ν m) * ∫ ω, mindFlayerStepTime τ m (fun j ↦ η j ω) ∂P <
      K * ∫ ω, rennalaStepTime τ (fun j ↦ η j ω) ∂P := by
  intro m
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hp_pos : 0 < cdf ν m := lt_of_lt_of_le (by norm_num) (one_half_le_cdf_quantile ν)
  have hint_m : ∀ j : Fin B, Integrable (fun ω ↦ mindFlayerSingleTrial τ m (η j ω)) P :=
    fun j ↦ integrable_mindFlayerSingleTrial (hη j) (hmap j) m hint.integrableOn τ
  have hmf_le : (K / cdf ν m) * ∫ ω, mindFlayerStepTime τ m (fun j ↦ η j ω) ∂P ≤
      singleDeviceMindFlayerTimeBound K (B : ℝ) τ m (cdf ν m) := by
    rw [singleDeviceMindFlayerTimeBound_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_mindFlayerStepTime_le τ m hint_m)
      (div_pos hK hp_pos).le
  have hren_eq : K * ∫ ω, rennalaStepTime τ (fun j ↦ η j ω) ∂P =
      singleDeviceRennalaTotalTime K (B : ℝ) τ (∫ x, x ∂ν) := by
    rw [integral_rennalaStepTime_eq τ hη hmap hint, singleDeviceRennalaTotalTime_apply, mul_assoc]
  rw [hren_eq]
  exact hmf_le.trans_lt (proposition_median_faster ν hK hB_pos hτm hskew)

end SkewnessAndLogNormal

/-! ### Section 7 and Appendix D multi-worker Rennala SGD lower bound -/

section MultiWorkerRennalaLowerBound

/-- Compute time `max_i (b_i * τ_i + ∑_{j < b_i} η_i^j)` of multi-worker Rennala SGD for batch
allocation `b : Fin n → ℕ`. -/
def rennalaMultiBatchTime {n : ℕ} [NeZero n] (τ : Fin n → ℝ) (η : Fin n → ℕ → ℝ) (b : Fin n → ℕ) :
    ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
  (b i : ℝ) * τ i + ∑ j ∈ Finset.range (b i), η i j
theorem rennalaMultiBatchTime_def {n : ℕ} [NeZero n] (τ : Fin n → ℝ) (η : Fin n → ℕ → ℝ)
    (b : Fin n → ℕ) : rennalaMultiBatchTime τ η b =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (b i : ℝ) * τ i + ∑ j ∈ Finset.range (b i), η i j := by rfl
@[simp] theorem rennalaMultiBatchTime_apply {n : ℕ} [NeZero n] (τ : Fin n → ℝ) (η : Fin n → ℕ → ℝ)
    (b : Fin n → ℕ) : rennalaMultiBatchTime τ η b =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (b i : ℝ) * τ i + ∑ j ∈ Finset.range (b i), η i j := by rfl
/-- Optimal multi-worker Rennala step time `T_B = inf_{∑ b_i = B} rennalaMultiBatchTime τ η b`. -/
def rennalaMultiWorkerTime {n : ℕ} [NeZero n] (B : ℕ) (τ : Fin n → ℝ) (η : Fin n → ℕ → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ b : Fin n → ℕ, (∑ i : Fin n, b i = B) ∧ t = rennalaMultiBatchTime τ η b}
theorem rennalaMultiWorkerTime_def {n : ℕ} [NeZero n] (B : ℕ) (τ : Fin n → ℝ) (η : Fin n → ℕ → ℝ) :
    rennalaMultiWorkerTime B τ η =
      sInf {t : ℝ | ∃ b : Fin n → ℕ, (∑ i : Fin n, b i = B) ∧ t = rennalaMultiBatchTime τ η b} :=
  by rfl

private lemma rennalaMultiBatchTime_ge_inf_first {n B : ℕ} [NeZero n] {τ : Fin n → ℝ}
    {η : Fin n → ℕ → ℝ} {b : Fin n → ℕ} (hB : 1 ≤ B) (hsum : ∑ i : Fin n, b i = B)
    (hτ : ∀ i, 0 ≤ τ i) (hη : ∀ i j, 0 ≤ η i j) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ τ i + η i 0) ≤ rennalaMultiBatchTime τ η b := by
  have hex : ∃ i₀ : Fin n, 1 ≤ b i₀ := by
    by_contra hnone; push Not at hnone
    have : ∑ i : Fin n, b i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.1 (hnone i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ τ i + η i 0) ≤ τ i₀ + η i₀ 0 :=
    Finset.inf'_le _ (Finset.mem_univ i₀)
  have hτ_le : τ i₀ ≤ (b i₀ : ℝ) * τ i₀ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 hi₀) (hτ i₀)
  have hη_le : η i₀ 0 ≤ ∑ j ∈ Finset.range (b i₀), η i₀ j :=
    Finset.single_le_sum (fun j _ ↦ hη i₀ j) (Finset.mem_range.2 (by omega))
  have hsup : (b i₀ : ℝ) * τ i₀ + ∑ j ∈ Finset.range (b i₀), η i₀ j ≤
      rennalaMultiBatchTime τ η b := by
    rw [rennalaMultiBatchTime_apply]
    exact Finset.le_sup' (fun i ↦ (b i : ℝ) * τ i + ∑ j ∈ Finset.range (b i), η i j)
      (Finset.mem_univ i₀)
  linarith

/-- For `B = 1` and nonnegative `τ`, `η`, the multi-worker Rennala step time equals the minimum
first-trial completion time `min_i (τ_i + η_i^0)`. -/
theorem rennalaMultiWorkerTime_one_eq {n : ℕ} [NeZero n] {τ : Fin n → ℝ} {η : Fin n → ℕ → ℝ}
    (hτ : ∀ i, 0 ≤ τ i) (hη : ∀ i j, 0 ≤ η i j) :
    rennalaMultiWorkerTime 1 τ η =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ τ i + η i 0) := by
  rw [rennalaMultiWorkerTime_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ τ i + η i 0)
    rw [hi₀]
    let b₀ : Fin n → ℕ := fun i ↦ if i = i₀ then 1 else 0
    have hmem : rennalaMultiBatchTime τ η b₀ ∈
        {t : ℝ | ∃ b : Fin n → ℕ, (∑ i : Fin n, b i = 1) ∧ t = rennalaMultiBatchTime τ η b} :=
      ⟨b₀, by simp [b₀], rfl⟩
    have hbdd : BddBelow
        {t : ℝ | ∃ b : Fin n → ℕ, (∑ i : Fin n, b i = 1) ∧ t = rennalaMultiBatchTime τ η b} :=
      ⟨0, fun _ ⟨b, _, ht⟩ ↦ ht ▸ Finset.le_sup'_of_le
        (f := fun i ↦ (b i : ℝ) * τ i + ∑ j ∈ Finset.range (b i), η i j)
        (Finset.mem_univ 0)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hτ 0))
          (Finset.sum_nonneg fun j _ ↦ hη 0 j))⟩
    refine (csInf_le hbdd hmem).trans ?_
    rw [rennalaMultiBatchTime_apply]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [b₀]
    · simp only [b₀, hi, ↓reduceIte, Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty,
        add_zero]
      exact add_nonneg (hτ i₀) (hη i₀ 0)
  · refine le_csInf ⟨_, fun i ↦ if i = 0 then 1 else 0, by simp, rfl⟩ ?_
    rintro t ⟨b, hsum, rfl⟩
    exact rennalaMultiBatchTime_ge_inf_first le_rfl hsum hτ hη

/-- For `1 ≤ B` and nonnegative `τ`, `η`, `T_1 ≤ T_B` (`rennalaMultiWorkerTime 1 τ η ≤
rennalaMultiWorkerTime B τ η`). -/
theorem rennalaMultiWorkerTime_ge_one {n B : ℕ} [NeZero n] {τ : Fin n → ℝ} {η : Fin n → ℕ → ℝ}
    (hB : 1 ≤ B) (hτ : ∀ i, 0 ≤ τ i) (hη : ∀ i j, 0 ≤ η i j) :
    rennalaMultiWorkerTime 1 τ η ≤ rennalaMultiWorkerTime B τ η := by
  rw [rennalaMultiWorkerTime_one_eq hτ hη, rennalaMultiWorkerTime_def]
  refine le_csInf ⟨_, fun i ↦ if i = 0 then B else 0, by simp, rfl⟩ ?_
  rintro t ⟨b, hsum, rfl⟩
  exact rennalaMultiBatchTime_ge_inf_first hB hsum hτ hη

/-- Pointwise lower bound: for any feasible batch split `∑ b_i = B ≥ 1`,
`min_i τ_i + min_i η_i^0 ≤ rennalaMultiBatchTime τ η b`. -/
theorem rennalaMultiBatchTime_ge_min_first {n B : ℕ} [NeZero n] {τ : Fin n → ℝ}
    {η : Fin n → ℕ → ℝ} {b : Fin n → ℕ} (hB : 1 ≤ B) (hsum : ∑ i : Fin n, b i = B)
    (hτ : ∀ i, 0 ≤ τ i) (hη : ∀ i j, 0 ≤ η i j) :
    Finset.univ.inf' Finset.univ_nonempty τ +
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ η i 0) ≤
      rennalaMultiBatchTime τ η b := by
  refine (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_).trans
    (rennalaMultiBatchTime_ge_inf_first hB hsum hτ hη)
  exact add_le_add (Finset.inf'_le _ (Finset.mem_univ i))
    (Finset.inf'_le (fun j ↦ η j 0) (Finset.mem_univ i))
/-- Multi-worker Rennala step time `T_B` satisfies `τ_min + min_i η_i^0 ≤ T_B` for `B ≥ 1`. -/
theorem rennalaMultiWorkerTime_ge_min_first {n B : ℕ} [NeZero n] {τ : Fin n → ℝ}
    {η : Fin n → ℕ → ℝ} (hB : 1 ≤ B) (hτ : ∀ i, 0 ≤ τ i) (hη : ∀ i j, 0 ≤ η i j) :
    Finset.univ.inf' Finset.univ_nonempty τ +
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ η i 0) ≤
      rennalaMultiWorkerTime B τ η := by
  rw [rennalaMultiWorkerTime_def]
  refine le_csInf ⟨_, fun i ↦ if i = 0 then B else 0, by simp, rfl⟩ ?_
  rintro t ⟨b, hsum, rfl⟩; exact rennalaMultiBatchTime_ge_min_first hB hsum hτ hη
/-- Expected multi-worker Rennala step time lower bound: `E[T_B] ≥ τ_min + E[min_i η_i^0]`. -/
theorem integral_rennalaMultiBatchTime_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} [NeZero n] (τ : Fin n → ℝ) (η : Fin n → ℕ → Ω → ℝ)
    (b : Ω → Fin n → ℕ) (hB : 1 ≤ B) (hsum : ∀ ω, ∑ i : Fin n, b ω i = B)
    (hτ : ∀ i, 0 ≤ τ i) (hη : ∀ i j ω, 0 ≤ η i j ω)
    (hint_min : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ η i 0 ω) P)
    (hint_T : Integrable (fun ω ↦ rennalaMultiBatchTime τ (fun i j ↦ η i j ω) (b ω)) P) :
    Finset.univ.inf' Finset.univ_nonempty τ +
        ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ η i 0 ω) ∂P ≤
      ∫ ω, rennalaMultiBatchTime τ (fun i j ↦ η i j ω) (b ω) ∂P := by
  have hint_lhs : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty τ +
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ η i 0 ω) P := (integrable_const _).add hint_min
  have hmono := integral_mono hint_lhs hint_T fun ω ↦
    rennalaMultiBatchTime_ge_min_first hB (hsum ω) hτ fun i j ↦ hη i j ω
  rwa [integral_add (integrable_const _) hint_min, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hmono
/-- Expectation lower bound for `rennalaMultiWorkerTime`: `E[T_B] ≥ τ_min + E[min_i η_i^0]`. -/
theorem integral_rennalaMultiWorkerTime_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} [NeZero n] (τ : Fin n → ℝ) (η : Fin n → ℕ → Ω → ℝ)
    (hB : 1 ≤ B) (hτ : ∀ i, 0 ≤ τ i) (hη : ∀ i j ω, 0 ≤ η i j ω)
    (hint_min : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ η i 0 ω) P)
    (hint_T : Integrable (fun ω ↦ rennalaMultiWorkerTime B τ (fun i j ↦ η i j ω)) P) :
    Finset.univ.inf' Finset.univ_nonempty τ +
        ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ η i 0 ω) ∂P ≤
      ∫ ω, rennalaMultiWorkerTime B τ (fun i j ↦ η i j ω) ∂P := by
  have hint_lhs : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty τ +
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ η i 0 ω) P := (integrable_const _).add hint_min
  have hmono := integral_mono hint_lhs hint_T fun ω ↦
    rennalaMultiWorkerTime_ge_min_first hB hτ fun i j ↦ hη i j ω
  rwa [integral_add (integrable_const _) hint_min, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hmono
/-- With `n ≥ 1` independent `infBernoulli q` workers (`0 < q`), the expected minimum delay
`E[min_i η_i]` equals `⊤`, showing Rennala SGD's expected step time is infinite. -/
theorem lintegral_min_infBernoulli_eq_top (n : ℕ) [NeZero n] {q : ℝ} (hq0 : 0 < q) :
    ∫⁻ ω : Fin n → ℝ≥0∞, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ω i)
        ∂(Measure.pi fun _ : Fin n ↦ infBernoulli q) = ⊤ := by
  let topVec : Fin n → ℝ≥0∞ := fun _ ↦ ⊤
  let P : Measure (Fin n → ℝ≥0∞) := Measure.pi fun _ : Fin n ↦ infBernoulli q
  have htop_min : (Finset.univ.inf' Finset.univ_nonempty fun i ↦ topVec i) = ⊤ :=
    le_antisymm le_top (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  have hmeas_pos : P {topVec} ≠ 0 := by
    rw [show P {topVec} = (ENNReal.ofReal q) ^ n from pi_infBernoulli_all_top n q]
    exact pow_ne_zero n (ENNReal.ofReal_pos.2 hq0).ne'
  have hind_le : ({topVec} : Set (Fin n → ℝ≥0∞)).indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ≤
      fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ω i := fun ω ↦ by
    by_cases h : ω = topVec
    · subst h; simp [htop_min]
    · simp [Set.indicator_of_notMem, h]
  exact top_unique <| calc (⊤ : ℝ≥0∞) = ⊤ * P {topVec} := (ENNReal.top_mul hmeas_pos).symm
    _ = ∫⁻ ω, ({topVec} : Set (Fin n → ℝ≥0∞)).indicator (fun _ ↦ ⊤) ω ∂P := by
        rw [lintegral_indicator (measurableSet_singleton topVec), setLIntegral_const]
    _ ≤ ∫⁻ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ω i) ∂P := lintegral_mono hind_le

end MultiWorkerRennalaLowerBound

/-! ### Joint non-vacuity witness for single-device iterations and lognormal median speedup -/

section SingleDeviceWitness

/-- Concrete joint-hypothesis non-vacuity witness for
`proposition_iterations_single_device_convergence` and `proposition_median_faster`: on `quadObj 1`
(`L = 1`, `x₀ = 0`, `quadGrad 1 0 ≠ 0`) with Gaussian gradient noise `quadNoiseMeasure 1 1`
(`σ² = 1`), lognormal delay `logNormalMeasure 0 4` (`Med[η] = 1`, `s = exp 2 - 1 > 2 = τ + Med[η]`
for `τ = 1`), batch size `B = 1`, and accuracy `ε = 1 / 2 ≤ σ² / B`, both single-device Rennala SGD
(`K_R = 2`) and single-device MindFlayer SGD (`K_M = 4`) achieve `ε`-stationarity while MindFlayer
at the median threshold is strictly faster than Rennala. -/
theorem nonvacuity_single_device_iterations_and_median :
    let d : ℕ := 1
    let μ := quadNoiseMeasure d 1
    let ν := TauCeti.Probability.logNormalMeasure 0 4
    let τ : ℝ := 1
    let t : ℝ := ν.quantile (1 / 2)
    let B : ℕ := 1
    let ε : ℝ := 1 / 2
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    let K_R : ℕ := 2
    let K_M : ℕ := 4
    quadGrad d x₀ ≠ 0 ∧
      0 < cdf ν t ∧
      τ + t < skewnessCoeff ν ∧
      singleDeviceMindFlayerTimeBound (K_R : ℝ) (B : ℝ) τ t (cdf ν t) <
        singleDeviceRennalaTotalTime (K_R : ℝ) (B : ℝ) τ (∫ x, x ∂ν) ∧
      ((K_R : ℝ)⁻¹ * ∑ k ∈ Finset.range K_R,
        ∫ ω : ℕ → Fin B → (Fin d → ℝ),
          ‖quadGrad d (Optimization.sgdIterates (fun _ ↦ x₀)
            (singleDeviceRennalaGrad (quadStochGrad d) B)
            (Optimization.sgdStepSize 1 0 2 (1 / (B : ℝ)) ε K_R)
            (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi (fun _ ↦ Measure.pi fun _ : Fin B ↦ μ)) ≤ ε) ∧
      ((K_M : ℝ)⁻¹ * ∑ k ∈ Finset.range K_M,
        ∫ ω : ℕ → Fin B → ℝ × (Fin d → ℝ),
          ‖quadGrad d (Optimization.sgdIterates (fun _ ↦ x₀)
            (singleDeviceMindFlayerGrad (quadStochGrad d) B (cdf ν t) t)
            (Optimization.sgdStepSize 1 0 2 (1 / (cdf ν t * (B : ℝ))) ε K_M)
            (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi (fun _ ↦ Measure.pi fun _ : Fin B ↦ ν.prod μ)) ≤ ε) := by
  intro d μ ν τ t B ε x₀ K_R K_M
  have ht : t = 1 := by
    dsimp [t, ν]
    rw [median_logNormalMeasure, Real.exp_zero]
  have hp_ge : (1 / 2 : ℝ) ≤ cdf ν t := one_half_le_cdf_quantile ν
  have hp_pos : 0 < cdf ν t := lt_of_lt_of_le (by norm_num) hp_ge
  have hskew : τ + t < skewnessCoeff ν := by
    dsimp [ν, τ]
    rw [ht, skewnessCoeff_logNormalMeasure]
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    have hcoe : ((4 : ℝ≥0) : ℝ) = 4 := rfl
    rw [hcoe, show (0 : ℝ) + 4 / 2 = 2 by ring, Real.exp_zero]
    linarith
  have hfaster : singleDeviceMindFlayerTimeBound (K_R : ℝ) (B : ℝ) τ t (cdf ν t) <
      singleDeviceRennalaTotalTime (K_R : ℝ) (B : ℝ) τ (∫ x, x ∂ν) :=
    proposition_median_faster ν (by norm_num [K_R]) (by norm_num [B])
      (by change 0 ≤ τ + t; rw [ht]; norm_num [τ]) hskew
  have hvar : IsUnbiasedVarianceBounded (quadGrad d) (quadStochGrad d) μ 1 := by
    simpa [d] using quadStochGrad_isUnbiasedVarianceBounded 1 1
  have hgap : initialGap (quadObj d) (quadObj d (quadMinimizer d)) x₀ = 1 / 16 := by
    dsimp [d, x₀]
    rw [initialGap_quadObj_zero]
    norm_num
  have hKR : (8 * 1 * initialGap (quadObj d) (quadObj d (quadMinimizer d)) x₀ / ε) *
      max 1 (1 / (ε * (B : ℝ))) ≤ K_R := by
    rw [hgap]
    norm_num [ε, B, K_R]
  have hKM : (K_R : ℝ) / cdf ν t ≤ K_M := by
    have hdiv : (K_R : ℝ) / cdf ν t ≤ (K_R : ℝ) / (1 / 2) :=
      div_le_div_of_nonneg_left (by norm_num [K_R]) (by norm_num) hp_ge
    refine hdiv.trans ?_
    norm_num [K_R, K_M]
  have hconv := proposition_iterations_single_device_convergence
    (quadObj_hasLipschitzGrad d) (quadMinimizer_isMin d) hvar
    (quadStochGrad_stronglyMeasurable d) zero_lt_one (by norm_num [ε]) x₀
    (by norm_num [B]) hp_pos (by norm_num [ε, B]) (by norm_num [K_R]) hKR hKM
  exact ⟨quadGrad_zero_ne_zero (by omega : 0 < d), hp_pos, hskew, hfaster, hconv.1, hconv.2⟩

end SingleDeviceWitness

end Papers.arxiv_2410_04285

end
