module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and Jianfeng Ren,
"Pattern based learning and optimisation through pricing for bin packing problem",
arXiv:2409.04456, https://arxiv.org/abs/2409.04456.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical formulations, algorithms, and results formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Online Distribution Estimation and Uncertainty Triggers for CGPP

Formalization of the online distribution estimation and uncertainty-handling mechanisms of
Column Generation Plan-and-Pack (CGPP) for the one-dimensional online bin packing problem:

1. **Gaussian kernel density estimation and Gaussian mixtures**: the standard Gaussian kernel
   `stdGaussianKernel`, rescaling to arbitrary shared bandwidth $\sigma > 0$, the sliding-window
   estimator `windowGaussianKDE`, shared-bandwidth mixtures `gaussianMixtureDensity`, positivity and
   unit-integral properties, and induced discrete item-type distributions `discretePMFOfPosWeights`
   and `kdeItemPMF`.
2. **KL divergence drift criterion and Pinsker guarantees**: the discrete relative entropy `pmfKL`
   via `PMF.toMeasure`, finite log-sum representation, mixture convexity `pmfKL_mix_le`, the drift
   trigger `klTrigger`, self non-triggering, and Pinsker event/atom bounds whenever the trigger
   does not fire.
3. **Expected remaining demands and uncertainty triggers**: expected remaining demand
   `expectedRemainingDemand`, expected remaining total item size `expectedRemainingSize`, the
   underestimation tolerance trigger `underestimateTriggered`, the combined planning trigger
   `replanTriggered`, and the overestimation risk ratio trigger `overestimateTriggered` (guarded at
   zero remaining size), together with concrete `Fin 2` consistency witnesses.

## Main declarations

- `Papers.«arxiv_2409_04456».stdGaussianKernel`,
  `Papers.«arxiv_2409_04456».isDensityKernel_stdGaussianKernel`,
  `Papers.«arxiv_2409_04456».scaledKernel_stdGaussianKernel_eq`,
  `Papers.«arxiv_2409_04456».windowGaussianKDE`,
  `Papers.«arxiv_2409_04456».gaussianMixtureDensity`,
  `Papers.«arxiv_2409_04456».windowGaussianKDE_eq_gaussianMixtureDensity`,
  `Papers.«arxiv_2409_04456».gaussianMixtureDensity_pos`,
  `Papers.«arxiv_2409_04456».integral_gaussianMixtureDensity_eq_one`,
  `Papers.«arxiv_2409_04456».discretePMFOfPosWeights`,
  `Papers.«arxiv_2409_04456».kdeItemPMF`, `Papers.«arxiv_2409_04456».kdeItemPMF_pos`,
  `Papers.«arxiv_2409_04456».sum_toReal_kdeItemPMF_eq_one`.
- `Papers.«arxiv_2409_04456».pmfKL`, `Papers.«arxiv_2409_04456».pmfKL_eq_ofReal_sum_log`,
  `Papers.«arxiv_2409_04456».mixPMF`, `Papers.«arxiv_2409_04456».pmfKL_mix_le`,
  `Papers.«arxiv_2409_04456».klTrigger`, `Papers.«arxiv_2409_04456».klTrigger_self_iff`,
  `Papers.«arxiv_2409_04456».not_klTrigger_self_of_pos`,
  `Papers.«arxiv_2409_04456».two_mul_sq_measureReal_sub_le_pmfKL`,
  `Papers.«arxiv_2409_04456».two_mul_sq_measureReal_sub_lt_of_not_klTrigger`.
- `Papers.«arxiv_2409_04456».expectedRemainingDemand`,
  `Papers.«arxiv_2409_04456».sum_expectedRemainingDemand`,
  `Papers.«arxiv_2409_04456».expectedRemainingSize`,
  `Papers.«arxiv_2409_04456».expectedRemainingSize_eq_sum_sizes`,
  `Papers.«arxiv_2409_04456».expectedRemainingSize_pos`,
  `Papers.«arxiv_2409_04456».underestimateTriggered`,
  `Papers.«arxiv_2409_04456».replanTriggered`,
  `Papers.«arxiv_2409_04456».overestimateTriggered`,
  `Papers.«arxiv_2409_04456».overestimateTriggered_iff_div`.

## Source correspondence

From `main.tex`:

- Section 4.3 (`\label{sec:planning}`, L560): shared-bandwidth Gaussian mixture KDE
  (`stdGaussianKernel`, `windowGaussianKDE`, `gaussianMixtureDensity`, `kdeItemPMF`) and expected
  remaining item demand $q_t = D(t)(L - i)$ (`expectedRemainingDemand`).
- Algorithm 1 (`\label{algo:planning}`, L577–580, L597): distribution drift check
  $\mathrm{KL}(D' \Vert D) \ge \theta_{kl}$ (`klTrigger`), underestimation tolerance check
  $\exists t,\, \mathcal{T}_t \ge \theta_u$ (`underestimateTriggered`), combined replanning
  condition (`replanTriggered`), and tolerance table reset
  (`not_underestimateTriggered_zero_table`).
- Section 4.4 (`\label{sec:packing}`, Algorithm 2 `\label{algo:packing}`, L627–629): expected
  remaining size $e = (L - i) \sum_t s_t D(t)$ (`expectedRemainingSize`) and overestimation risk
  trigger $w / e \ge \theta_o$ (`overestimateTriggered`).
- Section 4.5 (`\label{sec:uncertainty}`, L646–676) & Section 5.1 (`\label{sec:model-setup}`,
  L706): KL drift monitoring, underestimation/overestimation tolerance thresholds, and default
  parameter values ($\theta_{kl} = 0.1$, $\theta_u = 5$, $\theta_o = 0.8$, $L = 1000$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.«arxiv_2409_04456»

/-! ### Gaussian kernel and shared-bandwidth Gaussian mixture KDE -/

/-- The standard univariate Gaussian probability density kernel $\mathcal{N}(0, 1)$ on
$\mathbb{R}$. -/
def stdGaussianKernel (u : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 u

/-- Unfolding lemma for `stdGaussianKernel`. -/
lemma stdGaussianKernel_def :
    stdGaussianKernel = ProbabilityTheory.gaussianPDFReal 0 1 := rfl

/-- Pointwise evaluation of `stdGaussianKernel`. -/
@[simp, grind =] lemma stdGaussianKernel_apply (u : ℝ) :
    stdGaussianKernel u = ProbabilityTheory.gaussianPDFReal 0 1 u := rfl

/-- The standard Gaussian kernel is strictly positive everywhere on $\mathbb{R}$. -/
lemma stdGaussianKernel_pos (u : ℝ) : 0 < stdGaussianKernel u :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero

/-- The standard Gaussian kernel is nonnegative everywhere on $\mathbb{R}$. -/
lemma stdGaussianKernel_nonneg (u : ℝ) : 0 ≤ stdGaussianKernel u :=
  ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u

/-- Borel measurability of `stdGaussianKernel`. -/
lemma measurable_stdGaussianKernel : Measurable stdGaussianKernel :=
  ProbabilityTheory.measurable_gaussianPDFReal 0 1

/-- Lebesgue integrability of `stdGaussianKernel`. -/
lemma integrable_stdGaussianKernel : Integrable stdGaussianKernel volume :=
  ProbabilityTheory.integrable_gaussianPDFReal 0 1

/-- The standard Gaussian density is a probability density kernel. -/
theorem isDensityKernel_stdGaussianKernel :
    ProbabilityTheory.IsDensityKernel stdGaussianKernel := by
  rw [ProbabilityTheory.isDensityKernel_iff]
  exact ⟨integrable_stdGaussianKernel, stdGaussianKernel_nonneg,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- Rescaling the standard Gaussian kernel by bandwidth $\sigma > 0$ centered at $\mu$ recovers
the univariate Gaussian density with mean $\mu$ and variance $\sigma^2$. -/
theorem scaledKernel_stdGaussianKernel_eq {σ : ℝ} (hσ : 0 < σ) (μ t : ℝ) :
    ProbabilityTheory.scaledKernel stdGaussianKernel σ (t - μ) =
      ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ t := by
  rw [ProbabilityTheory.scaledKernel_apply, stdGaussianKernel_apply, div_eq_inv_mul,
    ProbabilityTheory.gaussianPDFReal_inv_mul hσ.ne' (t - μ), abs_of_pos hσ, mul_zero, mul_one,
    ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  have hsub := ProbabilityTheory.gaussianPDFReal_sub (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩) t μ
  rw [zero_add] at hsub
  exact hsub

/-- The sliding-window Parzen–Rosenblatt Gaussian kernel density estimator over $k$ observed item
sizes with bandwidth $\sigma$. -/
def windowGaussianKDE {k : ℕ} (σ : ℝ) (samples : Fin k → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.parzenRosenblattKDE stdGaussianKernel σ samples t

/-- Unfolding lemma for `windowGaussianKDE`. -/
lemma windowGaussianKDE_def {k : ℕ} (σ : ℝ) (samples : Fin k → ℝ) :
    windowGaussianKDE σ samples =
      ProbabilityTheory.parzenRosenblattKDE stdGaussianKernel σ samples := rfl

/-- Pointwise evaluation of `windowGaussianKDE`. -/
@[simp, grind =] lemma windowGaussianKDE_apply {k : ℕ} (σ : ℝ) (samples : Fin k → ℝ) (t : ℝ) :
    windowGaussianKDE σ samples t =
      ProbabilityTheory.parzenRosenblattKDE stdGaussianKernel σ samples t := rfl

/-- For bandwidth $\sigma > 0$, `windowGaussianKDE σ samples` is nonnegative everywhere. -/
lemma windowGaussianKDE_nonneg {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (samples : Fin k → ℝ) (t : ℝ) :
    0 ≤ windowGaussianKDE σ samples t :=
  ProbabilityTheory.parzenRosenblattKDE_nonneg isDensityKernel_stdGaussianKernel hσ samples t

/-- For bandwidth $\sigma > 0$, `windowGaussianKDE σ samples` is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_windowGaussianKDE {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (samples : Fin k → ℝ) :
    Integrable (windowGaussianKDE σ samples) volume :=
  ProbabilityTheory.integrable_parzenRosenblattKDE integrable_stdGaussianKernel hσ samples

/-- On a nonempty memory window ($k > 0$) with bandwidth $\sigma > 0$, `windowGaussianKDE`
integrates to $1$ over $\mathbb{R}$. -/
theorem integral_windowGaussianKDE_eq_one {k : ℕ} (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ)
    (samples : Fin k → ℝ) : ∫ t, windowGaussianKDE σ samples t = 1 := by
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  exact isDensityKernel_stdGaussianKernel.integral_parzenRosenblattKDE_eq_one hσ samples

/-- Weighting Lebesgue measure by `windowGaussianKDE` on a nonempty window ($k > 0$) with
$\sigma > 0$ yields a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_withDensity_windowGaussianKDE {k : ℕ} (hk : 0 < k) {σ : ℝ}
    (hσ : 0 < σ) (samples : Fin k → ℝ) :
    IsProbabilityMeasure
      (volume.withDensity fun t ↦ ENNReal.ofReal (windowGaussianKDE σ samples t)) := by
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  exact isDensityKernel_stdGaussianKernel.isProbabilityMeasure_withDensity_parzenRosenblattKDE
    hσ samples

/-- A shared-bandwidth mixture of $m$ univariate Gaussian components with weights $w_j$, means
$\mu_j$, and common standard deviation $\sigma$ (variance $\sigma^2$). -/
def gaussianMixtureDensity {m : ℕ} (σ : ℝ) (w μ : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ j, w j * ProbabilityTheory.gaussianPDFReal (μ j) ⟨σ ^ 2, sq_nonneg σ⟩ t

/-- Unfolding lemma for `gaussianMixtureDensity`. -/
lemma gaussianMixtureDensity_def {m : ℕ} (σ : ℝ) (w μ : Fin m → ℝ) :
    gaussianMixtureDensity σ w μ =
      fun t ↦ ∑ j, w j * ProbabilityTheory.gaussianPDFReal (μ j) ⟨σ ^ 2, sq_nonneg σ⟩ t := rfl

/-- Pointwise evaluation of `gaussianMixtureDensity`. -/
@[simp, grind =] lemma gaussianMixtureDensity_apply {m : ℕ} (σ : ℝ) (w μ : Fin m → ℝ) (t : ℝ) :
    gaussianMixtureDensity σ w μ t =
      ∑ j, w j * ProbabilityTheory.gaussianPDFReal (μ j) ⟨σ ^ 2, sq_nonneg σ⟩ t := rfl

/-- For bandwidth $\sigma > 0$, the sliding-window Gaussian KDE coincides with the uniformly
weighted shared-bandwidth Gaussian mixture centered at the samples. -/
theorem windowGaussianKDE_eq_gaussianMixtureDensity {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (samples : Fin k → ℝ) :
    windowGaussianKDE σ samples = gaussianMixtureDensity σ (fun _ ↦ (k : ℝ)⁻¹) samples := by
  ext t
  rw [windowGaussianKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin,
    Finset.mul_sum, gaussianMixtureDensity_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledKernel_stdGaussianKernel_eq hσ (samples j) t]

/-- A Gaussian mixture with nonnegative weights is nonnegative everywhere on $\mathbb{R}$. -/
lemma gaussianMixtureDensity_nonneg {m : ℕ} (σ : ℝ) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j)
    (μ : Fin m → ℝ) (t : ℝ) : 0 ≤ gaussianMixtureDensity σ w μ t :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hw j) (ProbabilityTheory.gaussianPDFReal_nonneg (μ j) _ t)

/-- A shared-bandwidth Gaussian mixture with $\sigma > 0$, nonnegative weights, and at least one
strictly positive weight is strictly positive everywhere on $\mathbb{R}$. -/
theorem gaussianMixtureDensity_pos {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {w : Fin m → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j) (μ : Fin m → ℝ) (t : ℝ) :
    0 < gaussianMixtureDensity σ w μ t := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hs : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hs)
  obtain ⟨j₀, hj₀⟩ := hw_pos
  have hle : w j₀ * ProbabilityTheory.gaussianPDFReal (μ j₀) ⟨σ ^ 2, sq_nonneg σ⟩ t ≤
      gaussianMixtureDensity σ w μ t :=
    Finset.single_le_sum (fun j _ ↦
      mul_nonneg (hw_nonneg j) (ProbabilityTheory.gaussianPDFReal_nonneg (μ j) _ t))
      (Finset.mem_univ j₀)
  exact lt_of_lt_of_le (mul_pos hj₀ (ProbabilityTheory.gaussianPDFReal_pos (μ j₀) _ t hv)) hle

/-- Borel measurability of `gaussianMixtureDensity`. -/
lemma measurable_gaussianMixtureDensity {m : ℕ} (σ : ℝ) (w μ : Fin m → ℝ) :
    Measurable (gaussianMixtureDensity σ w μ) :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (ProbabilityTheory.measurable_gaussianPDFReal (μ j) _)

/-- Lebesgue integrability of `gaussianMixtureDensity`. -/
lemma integrable_gaussianMixtureDensity {m : ℕ} (σ : ℝ) (w μ : Fin m → ℝ) :
    Integrable (gaussianMixtureDensity σ w μ) volume :=
  integrable_finsetSum Finset.univ fun j _ ↦
    (ProbabilityTheory.integrable_gaussianPDFReal (μ j) _).const_mul (w j)

/-- A shared-bandwidth Gaussian mixture with $\sigma > 0$ and weights summing to $1$ integrates to
$1$ over $\mathbb{R}$. -/
theorem integral_gaussianMixtureDensity_eq_one {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {w : Fin m → ℝ}
    (hw : ∑ j, w j = 1) (μ : Fin m → ℝ) : ∫ t, gaussianMixtureDensity σ w μ t = 1 := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hs : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hs)
  simp only [gaussianMixtureDensity_def]
  rw [integral_finsetSum Finset.univ
    (f := fun j t ↦ w j * ProbabilityTheory.gaussianPDFReal (μ j) ⟨σ ^ 2, sq_nonneg σ⟩ t)
    fun j _ ↦ (ProbabilityTheory.integrable_gaussianPDFReal (μ j)
      ⟨σ ^ 2, sq_nonneg σ⟩).const_mul (w j)]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ∫ t, w j * ProbabilityTheory.gaussianPDFReal (μ j) ⟨σ ^ 2, sq_nonneg σ⟩ t = w j := by
    intro j _
    rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ j) hv, mul_one]
  rw [Finset.sum_congr rfl hterm, hw]

/-- A shared-bandwidth Gaussian mixture with $\sigma > 0$, nonnegative weights, and weights
summing to $1$ is a probability density kernel. -/
theorem isDensityKernel_gaussianMixtureDensity {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {w : Fin m → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (μ : Fin m → ℝ) :
    ProbabilityTheory.IsDensityKernel (gaussianMixtureDensity σ w μ) := by
  rw [ProbabilityTheory.isDensityKernel_iff]
  exact ⟨integrable_gaussianMixtureDensity σ w μ, gaussianMixtureDensity_nonneg σ hw_nonneg μ,
    integral_gaussianMixtureDensity_eq_one hσ hw_sum μ⟩

/-! ### Discrete item-type distribution induced by positive weights and KDE -/

/-- Any `PMF` on a finite type has real probabilities summing to $1$. -/
theorem sum_toReal_pmf_eq_one {ι : Type*} [Fintype ι] (D : PMF ι) :
    ∑ t, (D t).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun t _ ↦ D.apply_ne_top t)]
  have hsum : ∑ t, D t = 1 := by
    rw [← D.tsum_coe, tsum_eq_sum fun t ht ↦ (ht (Finset.mem_univ t)).elim]
  rw [hsum, ENNReal.toReal_one]

/-- The discrete probability mass function on a nonempty finite type induced by normalizing
strictly positive weights `w : ι → ℝ`. -/
def discretePMFOfPosWeights {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ t, 0 < w t) : PMF ι :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (w t / ∑ u, w u)) <| by
    have hsum_pos : 0 < ∑ u, w u :=
      Finset.sum_pos (fun u _ ↦ hw u) Finset.univ_nonempty
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ div_nonneg (hw t).le hsum_pos.le),
      ← Finset.sum_div, div_self hsum_pos.ne', ENNReal.ofReal_one]

/-- Unfolding lemma for `discretePMFOfPosWeights`. -/
lemma discretePMFOfPosWeights_def {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ t, 0 < w t) (t : ι) :
    discretePMFOfPosWeights w hw t = ENNReal.ofReal (w t / ∑ u, w u) := rfl

/-- Pointwise `ENNReal` evaluation of `discretePMFOfPosWeights`. -/
@[simp, grind =] lemma discretePMFOfPosWeights_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ t, 0 < w t) (t : ι) :
    discretePMFOfPosWeights w hw t = ENNReal.ofReal (w t / ∑ u, w u) := rfl

/-- Pointwise real probability evaluation of `discretePMFOfPosWeights`. -/
@[grind =] lemma discretePMFOfPosWeights_toReal {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ t, 0 < w t) (t : ι) :
    (discretePMFOfPosWeights w hw t).toReal = w t / ∑ u, w u := by
  have hsum_pos : 0 < ∑ u, w u := Finset.sum_pos (fun u _ ↦ hw u) Finset.univ_nonempty
  rw [discretePMFOfPosWeights_apply, ENNReal.toReal_ofReal (div_nonneg (hw t).le hsum_pos.le)]

/-- Every atom carries strictly positive mass under `discretePMFOfPosWeights`. -/
lemma discretePMFOfPosWeights_pos {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ t, 0 < w t) (t : ι) : 0 < discretePMFOfPosWeights w hw t := by
  have hsum_pos : 0 < ∑ u, w u := Finset.sum_pos (fun u _ ↦ hw u) Finset.univ_nonempty
  rw [discretePMFOfPosWeights_apply, ENNReal.ofReal_pos]
  exact div_pos (hw t) hsum_pos

/-- Every atom carries nonzero mass under `discretePMFOfPosWeights`. -/
lemma discretePMFOfPosWeights_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ t, 0 < w t) (t : ι) : discretePMFOfPosWeights w hw t ≠ 0 :=
  (discretePMFOfPosWeights_pos w hw t).ne'

/-- The discrete item-type distribution obtained by evaluating a strictly positive shared-bandwidth
Gaussian mixture density at the item sizes `s : ι → ℝ` and normalizing over `ι`. -/
def kdeItemPMF {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (w μ : Fin m → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (s : ι → ℝ) : PMF ι :=
  discretePMFOfPosWeights (fun t ↦ gaussianMixtureDensity σ w μ (s t))
    (fun t ↦ gaussianMixtureDensity_pos hσ hw_nonneg hw_pos μ (s t))

/-- Unfolding lemma for `kdeItemPMF`. -/
lemma kdeItemPMF_def {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (w μ : Fin m → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (s : ι → ℝ) (t : ι) :
    kdeItemPMF σ hσ w μ hw_nonneg hw_pos s t =
      ENNReal.ofReal (gaussianMixtureDensity σ w μ (s t) /
        ∑ u, gaussianMixtureDensity σ w μ (s u)) := rfl

/-- Pointwise `ENNReal` evaluation of `kdeItemPMF`. -/
@[simp, grind =] lemma kdeItemPMF_apply {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (σ : ℝ) (hσ : 0 < σ) (w μ : Fin m → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (s : ι → ℝ) (t : ι) :
    kdeItemPMF σ hσ w μ hw_nonneg hw_pos s t =
      ENNReal.ofReal (gaussianMixtureDensity σ w μ (s t) /
        ∑ u, gaussianMixtureDensity σ w μ (s u)) := rfl

/-- Pointwise real probability evaluation of `kdeItemPMF`. -/
@[grind =] lemma kdeItemPMF_toReal {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (σ : ℝ) (hσ : 0 < σ) (w μ : Fin m → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (s : ι → ℝ) (t : ι) :
    (kdeItemPMF σ hσ w μ hw_nonneg hw_pos s t).toReal =
      gaussianMixtureDensity σ w μ (s t) / ∑ u, gaussianMixtureDensity σ w μ (s u) :=
  discretePMFOfPosWeights_toReal (fun u ↦ gaussianMixtureDensity σ w μ (s u))
    (fun u ↦ gaussianMixtureDensity_pos hσ hw_nonneg hw_pos μ (s u)) t

/-- Every item type has strictly positive probability under `kdeItemPMF`. -/
theorem kdeItemPMF_pos {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (w μ : Fin m → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (s : ι → ℝ) (t : ι) : 0 < kdeItemPMF σ hσ w μ hw_nonneg hw_pos s t :=
  discretePMFOfPosWeights_pos (fun u ↦ gaussianMixtureDensity σ w μ (s u))
    (fun u ↦ gaussianMixtureDensity_pos hσ hw_nonneg hw_pos μ (s u)) t

/-- Every item type has nonzero probability under `kdeItemPMF`. -/
lemma kdeItemPMF_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (w μ : Fin m → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (s : ι → ℝ) (t : ι) : kdeItemPMF σ hσ w μ hw_nonneg hw_pos s t ≠ 0 :=
  (kdeItemPMF_pos σ hσ w μ hw_nonneg hw_pos s t).ne'

/-- The real item-type probabilities induced by `kdeItemPMF` sum to $1$. -/
theorem sum_toReal_kdeItemPMF_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (σ : ℝ) (hσ : 0 < σ) (w μ : Fin m → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (s : ι → ℝ) :
    ∑ t, (kdeItemPMF σ hσ w μ hw_nonneg hw_pos s t).toReal = 1 :=
  sum_toReal_pmf_eq_one (kdeItemPMF σ hσ w μ hw_nonneg hw_pos s)

/-- On a nonempty window ($k > 0$) with $\sigma > 0$, evaluating `windowGaussianKDE` on item sizes
`s` and normalizing agrees with `kdeItemPMF` with uniform weights $k^{-1}$. -/
theorem kdeItemPMF_uniform_eq_windowGaussianKDE {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ}
    (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ) (samples : Fin k → ℝ) (s : ι → ℝ) :
    kdeItemPMF σ hσ (fun _ ↦ (k : ℝ)⁻¹) samples (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k))
      ⟨⟨0, hk⟩, inv_pos.mpr (Nat.cast_pos.mpr hk)⟩ s =
      discretePMFOfPosWeights (fun t ↦ windowGaussianKDE σ samples (s t))
        (fun t ↦ by
          rw [windowGaussianKDE_eq_gaussianMixtureDensity hσ samples]
          exact gaussianMixtureDensity_pos hσ (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k))
            ⟨⟨0, hk⟩, inv_pos.mpr (Nat.cast_pos.mpr hk)⟩ samples (s t)) := by
  ext t
  simp only [kdeItemPMF_apply, discretePMFOfPosWeights_apply,
    windowGaussianKDE_eq_gaussianMixtureDensity hσ samples]

/-! ### KL divergence drift trigger, mixture convexity, and Pinsker guarantees -/

/-- The Kullback–Leibler divergence $D_{\mathrm{KL}}(D' \Vert D)$ between two discrete item-type
distributions, defined via their induced probability measures `D'.toMeasure` and
`D.toMeasure`. -/
def pmfKL {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) : ℝ≥0∞ :=
  InformationTheory.klDiv D'.toMeasure D.toMeasure

/-- Unfolding lemma for `pmfKL`. -/
lemma pmfKL_def {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) :
    pmfKL D' D = InformationTheory.klDiv D'.toMeasure D.toMeasure := rfl

/-- The KL divergence from any item-type distribution to itself vanishes. -/
@[simp, grind =] theorem pmfKL_self {ι : Type*} [MeasurableSpace ι] (D : PMF ι) :
    pmfKL D D = 0 :=
  InformationTheory.klDiv_self D.toMeasure

/-- On a discrete measurable space, `pmfKL D' D = 0` if and only if `D' = D`. -/
@[simp, grind =] theorem pmfKL_eq_zero_iff {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {D' D : PMF ι} :
    pmfKL D' D = 0 ↔ D' = D := by
  rw [pmfKL_def, InformationTheory.klDiv_eq_zero_iff, PMF.toMeasure_inj]

/-- On a finite type with measurable singletons, when the reference distribution `D` has full
support (`∀ t, D t ≠ 0`), `pmfKL D' D` equals the extended nonnegative real corresponding to the
log-ratio sum $\sum_t D'(t) \log(D'(t) / D(t))$. -/
theorem pmfKL_eq_ofReal_sum_log {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {D' D : PMF ι} (hD : ∀ t, D t ≠ 0) :
    pmfKL D' D =
      ENNReal.ofReal (∑ t, (D' t).toReal * Real.log ((D' t).toReal / (D t).toReal)) := by
  have hν : ∀ t : ι, D.toMeasure {t} ≠ 0 := by
    intro t
    rw [PMF.toMeasure_apply_singleton D t (measurableSet_singleton t)]
    exact hD t
  rw [pmfKL_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hν,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [Measure.real, Measure.real,
    PMF.toMeasure_apply_singleton D' t (measurableSet_singleton t),
    PMF.toMeasure_apply_singleton D t (measurableSet_singleton t)]

/-- Two-component convex mixture of discrete probability mass functions with nonnegative weights
$a + b = 1$. -/
def mixPMF {ι : Type*} (a b : ℝ≥0) (hab : a + b = 1) (p q : PMF ι) : PMF ι :=
  ⟨fun x ↦ (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * q x, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe, mul_one, mul_one, ← ENNReal.coe_add, hab,
      ENNReal.coe_one]⟩

/-- Pointwise evaluation of `mixPMF`. -/
@[simp, grind =] lemma mixPMF_apply {ι : Type*} (a b : ℝ≥0) (hab : a + b = 1) (p q : PMF ι)
    (x : ι) : mixPMF a b hab p q x = (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * q x := rfl

/-- The measure associated with `mixPMF` is the corresponding convex combination of measures. -/
lemma toMeasure_mixPMF {ι : Type*} [MeasurableSpace ι] (a b : ℝ≥0) (hab : a + b = 1)
    (p q : PMF ι) :
    (mixPMF a b hab p q).toMeasure = a • p.toMeasure + b • q.toMeasure := by
  ext s hs
  rw [PMF.toMeasure_apply _ hs, add_apply, smul_apply, smul_apply,
    PMF.toMeasure_apply _ hs, PMF.toMeasure_apply _ hs, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Joint convexity of KL divergence on PMFs**: for any convex weights $a + b = 1$,
$D_{\mathrm{KL}}(a D_1' + b D_2' \Vert a D_1 + b D_2) \le
a D_{\mathrm{KL}}(D_1' \Vert D_1) + b D_{\mathrm{KL}}(D_2' \Vert D_2)$. -/
theorem pmfKL_mix_le {ι : Type*} [MeasurableSpace ι] {a b : ℝ≥0} (hab : a + b = 1)
    (D₁' D₂' D₁ D₂ : PMF ι) :
    pmfKL (mixPMF a b hab D₁' D₂') (mixPMF a b hab D₁ D₂) ≤
      a * pmfKL D₁' D₁ + b * pmfKL D₂' D₂ := by
  rw [pmfKL_def, pmfKL_def, pmfKL_def, toMeasure_mixPMF, toMeasure_mixPMF]
  exact InformationTheory.klDiv_smul_add_smul_le_add hab

/-- The KL divergence distribution-drift trigger: `ENNReal.ofReal θkl ≤ pmfKL D' D`. -/
def klTrigger {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) (θkl : ℝ) : Prop :=
  ENNReal.ofReal θkl ≤ pmfKL D' D

/-- Unfolding lemma for `klTrigger`. -/
lemma klTrigger_def {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) (θkl : ℝ) :
    klTrigger D' D θkl = (ENNReal.ofReal θkl ≤ pmfKL D' D) := rfl

/-- Characterization of `klTrigger`. -/
@[simp, grind =] lemma klTrigger_iff {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) (θkl : ℝ) :
    klTrigger D' D θkl ↔ ENNReal.ofReal θkl ≤ pmfKL D' D := Iff.rfl

/-- Comparing a distribution against itself triggers KL drift if and only if $\theta_{kl} \le 0$. -/
@[grind =] theorem klTrigger_self_iff {ι : Type*} [MeasurableSpace ι] (D : PMF ι)
    (θkl : ℝ) : klTrigger D D θkl ↔ θkl ≤ 0 := by
  rw [klTrigger_iff, pmfKL_self, le_zero_iff, ENNReal.ofReal_eq_zero]

/-- Under any strictly positive drift threshold $\theta_{kl} > 0$, identical distributions never
trigger KL drift. -/
theorem not_klTrigger_self_of_pos {ι : Type*} [MeasurableSpace ι] (D : PMF ι) {θkl : ℝ}
    (hθ : 0 < θkl) : ¬ klTrigger D D θkl := by
  rw [klTrigger_self_iff]
  exact not_le.mpr hθ

/-- Any nonpositive threshold $\theta_{kl} \le 0$ triggers `klTrigger` vacuously. -/
lemma klTrigger_of_nonpos {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) {θkl : ℝ}
    (hθ : θkl ≤ 0) : klTrigger D' D θkl := by
  rw [klTrigger_iff, ENNReal.ofReal_of_nonpos hθ]
  exact bot_le

/-- **Event-level Pinsker bound for `pmfKL`**: for every measurable event $S \subseteq \iota$,
$2 (D'(S) - D(S))^2 \le D_{\mathrm{KL}}(D' \Vert D)$. -/
theorem two_mul_sq_measureReal_sub_le_pmfKL {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι)
    {S : Set ι} (hS : MeasurableSet S) :
    ENNReal.ofReal (2 * (D'.toMeasure.real S - D.toMeasure.real S) ^ 2) ≤ pmfKL D' D :=
  TauCeti.two_mul_sq_measureReal_sub_le_klDiv hS

/-- Whenever the KL drift trigger does not fire under threshold $\theta_{kl} > 0$, every
measurable event $S$ satisfies $2 (D'(S) - D(S))^2 < \theta_{kl}$. -/
theorem two_mul_sq_measureReal_sub_lt_of_not_klTrigger {ι : Type*} [MeasurableSpace ι]
    {D' D : PMF ι} {θkl : ℝ} (hnt : ¬ klTrigger D' D θkl) (hθ : 0 < θkl)
    {S : Set ι} (hS : MeasurableSet S) :
    2 * (D'.toMeasure.real S - D.toMeasure.real S) ^ 2 < θkl := by
  rw [klTrigger_iff, not_le] at hnt
  have hlt : ENNReal.ofReal (2 * (D'.toMeasure.real S - D.toMeasure.real S) ^ 2) <
      ENNReal.ofReal θkl :=
    lt_of_le_of_lt (two_mul_sq_measureReal_sub_le_pmfKL D' D hS) hnt
  exact (ENNReal.ofReal_lt_ofReal_iff hθ).mp hlt

/-- Atom-level Pinsker bound: when the KL drift trigger does not fire under $\theta_{kl} > 0$,
each item type $t$ satisfies $2 ((D'(t))_{\mathbb{R}} - (D(t))_{\mathbb{R}})^2 < \theta_{kl}$. -/
theorem two_mul_sq_toReal_sub_lt_of_not_klTrigger {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {D' D : PMF ι} {θkl : ℝ} (hnt : ¬ klTrigger D' D θkl)
    (hθ : 0 < θkl) (t : ι) : 2 * ((D' t).toReal - (D t).toReal) ^ 2 < θkl := by
  have h := two_mul_sq_measureReal_sub_lt_of_not_klTrigger hnt hθ (measurableSet_singleton t)
  rwa [Measure.real, Measure.real,
    PMF.toMeasure_apply_singleton D' t (measurableSet_singleton t),
    PMF.toMeasure_apply_singleton D t (measurableSet_singleton t)] at h

/-! ### Expected remaining demand, remaining size, and uncertainty triggers -/

/-- Expected remaining demand $q_t = D(t)(L - i)$ of item type $t$ after packing step $i$ in a
section of length $L$ (with truncated subtraction $L - i = 0$ for $L \le i$). -/
def expectedRemainingDemand {ι : Type*} (D : PMF ι) (L i : ℕ) (t : ι) : ℝ :=
  (D t).toReal * ((L - i : ℕ) : ℝ)

/-- Unfolding lemma for `expectedRemainingDemand`. -/
lemma expectedRemainingDemand_def {ι : Type*} (D : PMF ι) (L i : ℕ) (t : ι) :
    expectedRemainingDemand D L i t = (D t).toReal * ((L - i : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `expectedRemainingDemand`. -/
@[simp, grind =] lemma expectedRemainingDemand_apply {ι : Type*} (D : PMF ι) (L i : ℕ)
    (t : ι) : expectedRemainingDemand D L i t = (D t).toReal * ((L - i : ℕ) : ℝ) := rfl

/-- Expected remaining demand is always nonnegative. -/
lemma expectedRemainingDemand_nonneg {ι : Type*} (D : PMF ι) (L i : ℕ) (t : ι) :
    0 ≤ expectedRemainingDemand D L i t :=
  mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- At or past the end of a section ($L \le i$), expected remaining demand is $0$. -/
lemma expectedRemainingDemand_eq_zero_of_le {ι : Type*} (D : PMF ι) {L i : ℕ} (hLi : L ≤ i)
    (t : ι) : expectedRemainingDemand D L i t = 0 := by
  simp [expectedRemainingDemand_apply, Nat.sub_eq_zero_of_le hLi]

/-- When $i \le L$, `expectedRemainingDemand` expands with real subtraction `(L : ℝ) - (i : ℝ)`. -/
lemma expectedRemainingDemand_eq_sub {ι : Type*} (D : PMF ι) {L i : ℕ} (hiL : i ≤ L) (t : ι) :
    expectedRemainingDemand D L i t = (D t).toReal * ((L : ℝ) - (i : ℝ)) := by
  rw [expectedRemainingDemand_apply, Nat.cast_sub hiL]

/-- Summing `expectedRemainingDemand` over all item types recovers the remaining section length
$L - i$. -/
theorem sum_expectedRemainingDemand {ι : Type*} [Fintype ι] (D : PMF ι) (L i : ℕ) :
    ∑ t, expectedRemainingDemand D L i t = ((L - i : ℕ) : ℝ) := by
  simp only [expectedRemainingDemand_apply, ← Finset.sum_mul, sum_toReal_pmf_eq_one, one_mul]

/-- Expected total size $e = (L - i) \sum_t s_t D(t)$ of the remaining items in a section of
length $L$ after step $i$. -/
def expectedRemainingSize {ι : Type*} [Fintype ι] (s : ι → ℝ) (D : PMF ι) (L i : ℕ) : ℝ :=
  ((L - i : ℕ) : ℝ) * ∑ t, s t * (D t).toReal

/-- Unfolding lemma for `expectedRemainingSize`. -/
lemma expectedRemainingSize_def {ι : Type*} [Fintype ι] (s : ι → ℝ) (D : PMF ι) (L i : ℕ) :
    expectedRemainingSize s D L i = ((L - i : ℕ) : ℝ) * ∑ t, s t * (D t).toReal := rfl

/-- Pointwise evaluation of `expectedRemainingSize`. -/
@[simp, grind =] lemma expectedRemainingSize_apply {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (D : PMF ι) (L i : ℕ) :
    expectedRemainingSize s D L i = ((L - i : ℕ) : ℝ) * ∑ t, s t * (D t).toReal := rfl

/-- Expected remaining total size equals the size-weighted sum of expected remaining demands:
$e = \sum_t s_t q_t$. -/
theorem expectedRemainingSize_eq_sum_sizes {ι : Type*} [Fintype ι] (s : ι → ℝ) (D : PMF ι)
    (L i : ℕ) : expectedRemainingSize s D L i = ∑ t, s t * expectedRemainingDemand D L i t := by
  rw [expectedRemainingSize_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [expectedRemainingDemand_apply]
  ring

/-- At or past the end of a section ($L \le i$), expected remaining total size is $0$. -/
lemma expectedRemainingSize_eq_zero_of_le {ι : Type*} [Fintype ι] (s : ι → ℝ) (D : PMF ι)
    {L i : ℕ} (hLi : L ≤ i) : expectedRemainingSize s D L i = 0 := by
  simp [expectedRemainingSize_apply, Nat.sub_eq_zero_of_le hLi]

/-- If all item sizes are nonnegative, then `expectedRemainingSize` is nonnegative. -/
lemma expectedRemainingSize_nonneg {ι : Type*} [Fintype ι] {s : ι → ℝ} (hs : ∀ t, 0 ≤ s t)
    (D : PMF ι) (L i : ℕ) : 0 ≤ expectedRemainingSize s D L i :=
  mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hs t) ENNReal.toReal_nonneg)

/-- Before the end of a section ($i < L$), if every item type has strictly positive size, then
`expectedRemainingSize` is strictly positive. -/
theorem expectedRemainingSize_pos {ι : Type*} [Fintype ι] {s : ι → ℝ} (D : PMF ι) {L i : ℕ}
    (hiL : i < L) (hs : ∀ t, 0 < s t) : 0 < expectedRemainingSize s D L i := by
  have hrem_pos : 0 < ((L - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hiL)
  obtain ⟨t₀, ht₀⟩ := D.support_nonempty
  have hD_pos : 0 < (D t₀).toReal :=
    ENNReal.toReal_pos ((D.mem_support_iff t₀).mp ht₀) (D.apply_ne_top t₀)
  have hsum_pos : 0 < ∑ t, s t * (D t).toReal :=
    lt_of_lt_of_le (mul_pos (hs t₀) hD_pos)
      (Finset.single_le_sum (fun t _ ↦ mul_nonneg (hs t).le ENNReal.toReal_nonneg)
        (Finset.mem_univ t₀))
  exact mul_pos hrem_pos hsum_pos

/-- Upper bound on `expectedRemainingSize` when all item sizes are bounded above by $B$ (for
instance, the bin capacity). -/
theorem expectedRemainingSize_le_mul_bound {ι : Type*} [Fintype ι] {s : ι → ℝ} {B : ℝ}
    (hs : ∀ t, s t ≤ B) (D : PMF ι) (L i : ℕ) :
    expectedRemainingSize s D L i ≤ B * ((L - i : ℕ) : ℝ) := by
  have hsum : ∑ t, s t * (D t).toReal ≤ B := by
    calc ∑ t, s t * (D t).toReal
        ≤ ∑ t, B * (D t).toReal :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hs t) ENNReal.toReal_nonneg
      _ = B * ∑ t, (D t).toReal := (Finset.mul_sum _ _ _).symm
      _ = B := by rw [sum_toReal_pmf_eq_one, mul_one]
  rw [expectedRemainingSize_apply, mul_comm B]
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

/-- The underestimation tolerance trigger: at least one item type has accumulated excluded count
$\mathcal{T}_t \ge \theta_u$. -/
def underestimateTriggered {ι : Type*} (T : ι → ℕ) (θu : ℕ) : Prop :=
  ∃ t, θu ≤ T t

/-- Unfolding lemma for `underestimateTriggered`. -/
lemma underestimateTriggered_def {ι : Type*} (T : ι → ℕ) (θu : ℕ) :
    underestimateTriggered T θu = (∃ t, θu ≤ T t) := rfl

/-- Characterization of `underestimateTriggered`. -/
@[simp, grind =] lemma underestimateTriggered_iff {ι : Type*} (T : ι → ℕ) (θu : ℕ) :
    underestimateTriggered T θu ↔ ∃ t, θu ≤ T t := Iff.rfl

/-- Negation characterization of `underestimateTriggered`. -/
lemma not_underestimateTriggered_iff {ι : Type*} (T : ι → ℕ) (θu : ℕ) :
    ¬ underestimateTriggered T θu ↔ ∀ t, T t < θu := by
  simp [underestimateTriggered_iff]

/-- A cleared tolerance table (all zeros) never triggers underestimation under a positive
threshold $\theta_u > 0$. -/
lemma not_underestimateTriggered_zero_table {ι : Type*} {θu : ℕ} (hθ : 0 < θu) :
    ¬ underestimateTriggered (fun _ : ι ↦ 0) θu := by
  rw [not_underestimateTriggered_iff]
  intro t
  exact hθ

/-- Combined planning-stage replanning trigger: either KL divergence drift or underestimation
tolerance is triggered. -/
def replanTriggered {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) (θkl : ℝ)
    (T : ι → ℕ) (θu : ℕ) : Prop :=
  klTrigger D' D θkl ∨ underestimateTriggered T θu

/-- Unfolding lemma for `replanTriggered`. -/
lemma replanTriggered_def {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι) (θkl : ℝ)
    (T : ι → ℕ) (θu : ℕ) :
    replanTriggered D' D θkl T θu = (klTrigger D' D θkl ∨ underestimateTriggered T θu) := rfl

/-- Characterization of `replanTriggered`. -/
@[simp, grind =] lemma replanTriggered_iff {ι : Type*} [MeasurableSpace ι] (D' D : PMF ι)
    (θkl : ℝ) (T : ι → ℕ) (θu : ℕ) :
    replanTriggered D' D θkl T θu ↔ klTrigger D' D θkl ∨ underestimateTriggered T θu := Iff.rfl

/-- Immediately after clearing the tolerance table with matching distributions ($D' = D$) and
positive thresholds $\theta_{kl} > 0$, $\theta_u > 0$, `replanTriggered` does not hold. -/
theorem not_replanTriggered_self_zero_table {ι : Type*} [MeasurableSpace ι] (D : PMF ι)
    {θkl : ℝ} (hkl : 0 < θkl) {θu : ℕ} (hθu : 0 < θu) :
    ¬ replanTriggered D D θkl (fun _ ↦ 0) θu := by
  rw [replanTriggered_iff, not_or]
  exact ⟨not_klTrigger_self_of_pos D hkl, not_underestimateTriggered_zero_table hθu⟩

/-- The overestimation risk ratio trigger: either the expected remaining size satisfies $e \le 0$
(no positive remaining demand to fill empty bin space) or the empty space $w$ satisfies
$\theta_o e \le w$ (equivalently $w / e \ge \theta_o$ when $e > 0$). -/
def overestimateTriggered (w e θo : ℝ) : Prop :=
  e ≤ 0 ∨ θo * e ≤ w

/-- Unfolding lemma for `overestimateTriggered`. -/
lemma overestimateTriggered_def (w e θo : ℝ) :
    overestimateTriggered w e θo = (e ≤ 0 ∨ θo * e ≤ w) := rfl

/-- Characterization of `overestimateTriggered`. -/
@[simp, grind =] lemma overestimateTriggered_iff (w e θo : ℝ) :
    overestimateTriggered w e θo ↔ e ≤ 0 ∨ θo * e ≤ w := Iff.rfl

/-- When the expected remaining size $e$ is strictly positive, `overestimateTriggered` is
equivalent to the risk ratio inequality $\theta_o \le w / e$. -/
theorem overestimateTriggered_iff_div {w e θo : ℝ} (he : 0 < e) :
    overestimateTriggered w e θo ↔ θo ≤ w / e := by
  rw [overestimateTriggered_iff, or_iff_right (not_le.mpr he), le_div_iff₀ he]

/-- Any nonpositive expected remaining size $e \le 0$ triggers the fallback strategy. -/
lemma overestimateTriggered_of_nonpos {w e θo : ℝ} (he : e ≤ 0) :
    overestimateTriggered w e θo :=
  Or.inl he

/-- When $e > 0$, the overestimation trigger fails if and only if $w / e < \theta_o$. -/
lemma not_overestimateTriggered_iff_div {w e θo : ℝ} (he : 0 < e) :
    ¬ overestimateTriggered w e θo ↔ w / e < θo := by
  rw [overestimateTriggered_iff_div he, not_le]

/-- With strictly positive item sizes before the end of a section ($i < L$), the overestimation
trigger against `expectedRemainingSize` reduces to the exact risk ratio condition
$\theta_o \le w / e$. -/
theorem overestimateTriggered_expectedRemainingSize_iff {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (D : PMF ι) {L i : ℕ} (hiL : i < L) (hs : ∀ t, 0 < s t) (w θo : ℝ) :
    overestimateTriggered w (expectedRemainingSize s D L i) θo ↔
      θo ≤ w / expectedRemainingSize s D L i :=
  overestimateTriggered_iff_div (expectedRemainingSize_pos D hiL hs)

/-! ### Concrete non-vacuity and separation witnesses -/

/-- Auxiliary two-type discrete probability distribution on `Fin 2` assigning probability `p` to
type `0` and `1 - p` to type `1`. -/
def fin2PMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun j : Fin 2 ↦ if j = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Evaluation of `fin2PMF p` at index `0`. -/
@[simp] lemma fin2PMF_toReal_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (fin2PMF p hp0 hp1 0).toReal = p := by
  simp [fin2PMF, ENNReal.toReal_ofReal hp0]

/-- Evaluation of `fin2PMF p` at index `1`. -/
@[simp] lemma fin2PMF_toReal_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (fin2PMF p hp0 hp1 1).toReal = 1 - p := by
  simp [fin2PMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Concrete uniform reference distribution `(1/2, 1/2)` on two item types. -/
def uniformFin2PMF : PMF (Fin 2) :=
  fin2PMF (1 / 2) (by norm_num) (by norm_num)

/-- Concrete drifted distribution `(4/5, 1/5)` on two item types. -/
def driftedFin2PMF : PMF (Fin 2) :=
  fin2PMF (4 / 5) (by norm_num) (by norm_num)

/-- Concrete nearby distribution `(11/20, 9/20)` on two item types. -/
def nearbyFin2PMF : PMF (Fin 2) :=
  fin2PMF (11 / 20) (by norm_num) (by norm_num)

/-- Concrete pair of item sizes `(30, 50)` for `Fin 2` witnesses. -/
def sampleSizesFin2 : Fin 2 → ℝ := ![30, 50]

/-- Concrete Gaussian KDE witness with bandwidth $\sigma = 1$ on `![30, 50]` matching the
uniformly weighted two-component Gaussian mixture. -/
theorem windowGaussianKDE_fin2_unitBandwidth :
    windowGaussianKDE 1 sampleSizesFin2 =
      gaussianMixtureDensity 1 (fun _ ↦ (2 : ℝ)⁻¹) sampleSizesFin2 :=
  windowGaussianKDE_eq_gaussianMixtureDensity one_pos sampleSizesFin2

/-- The concrete bandwidth-$1$ Gaussian KDE on `![30, 50]` integrates to $1$. -/
theorem integral_windowGaussianKDE_fin2_unitBandwidth :
    ∫ t, windowGaussianKDE 1 sampleSizesFin2 t = 1 :=
  integral_windowGaussianKDE_eq_one (by norm_num) one_pos sampleSizesFin2

/-- Concrete discrete item-type distribution induced by the bandwidth-$1$ Gaussian mixture on
`![30, 50]`. -/
def kdeFin2WitnessPMF : PMF (Fin 2) :=
  kdeItemPMF 1 one_pos (fun _ ↦ (2 : ℝ)⁻¹) sampleSizesFin2
    (fun _ ↦ by norm_num) ⟨0, by norm_num⟩ sampleSizesFin2

/-- Every atom of `kdeFin2WitnessPMF` has strictly positive probability. -/
theorem kdeFin2WitnessPMF_pos (t : Fin 2) : 0 < kdeFin2WitnessPMF t :=
  kdeItemPMF_pos 1 one_pos (fun _ ↦ (2 : ℝ)⁻¹) sampleSizesFin2
    (fun _ ↦ by norm_num) ⟨0, by norm_num⟩ sampleSizesFin2 t

/-- The real probabilities of `kdeFin2WitnessPMF` sum to $1$. -/
theorem sum_toReal_kdeFin2WitnessPMF_eq_one : ∑ t, (kdeFin2WitnessPMF t).toReal = 1 :=
  sum_toReal_kdeItemPMF_eq_one 1 one_pos (fun _ ↦ (2 : ℝ)⁻¹) sampleSizesFin2
    (fun _ ↦ by norm_num) ⟨0, by norm_num⟩ sampleSizesFin2

/-- Self-comparison does not fire the KL drift trigger at threshold $\theta_{kl} = 0.1$. -/
theorem not_klTrigger_uniformFin2PMF_self :
    ¬ klTrigger uniformFin2PMF uniformFin2PMF (1 / 10) :=
  not_klTrigger_self_of_pos uniformFin2PMF (by norm_num)

/-- A large shift from `(1/2, 1/2)` to `(4/5, 1/5)` fires the KL drift trigger at threshold
$\theta_{kl} = 0.1$ (verified via Pinsker's inequality). -/
theorem klTrigger_driftedFin2PMF :
    klTrigger driftedFin2PMF uniformFin2PMF (1 / 10) := by
  rw [klTrigger_iff]
  have hp := two_mul_sq_measureReal_sub_le_pmfKL driftedFin2PMF uniformFin2PMF
    (measurableSet_singleton (0 : Fin 2))
  have hreal1 : driftedFin2PMF.toMeasure.real ({0} : Set (Fin 2)) = 4 / 5 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
    exact fin2PMF_toReal_zero (by norm_num) (by norm_num)
  have hreal2 : uniformFin2PMF.toMeasure.real ({0} : Set (Fin 2)) = 1 / 2 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
    exact fin2PMF_toReal_zero (by norm_num) (by norm_num)
  rw [hreal1, hreal2] at hp
  have hnum : (1 / 10 : ℝ) ≤ 2 * (4 / 5 - 1 / 2) ^ 2 := by norm_num
  exact (ENNReal.ofReal_le_ofReal hnum).trans hp

/-- A small shift from `(1/2, 1/2)` to `(11/20, 9/20)` does not fire the KL drift trigger at
threshold $\theta_{kl} = 0.1$. -/
theorem not_klTrigger_nearbyFin2PMF :
    ¬ klTrigger nearbyFin2PMF uniformFin2PMF (1 / 10) := by
  have hsupp : ∀ t : Fin 2, uniformFin2PMF t ≠ 0 := by
    intro t
    fin_cases t
    · simp only [Fin.zero_eta, Fin.isValue, uniformFin2PMF, fin2PMF, PMF.ofFintype_apply,
        ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, uniformFin2PMF, fin2PMF, PMF.ofFintype_apply,
        Fin.reduceEq, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      norm_num
  rw [klTrigger_iff, pmfKL_eq_ofReal_sum_log hsupp, not_le,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  rw [Fin.sum_univ_two]
  have hn0 : (nearbyFin2PMF 0).toReal = 11 / 20 := fin2PMF_toReal_zero (by norm_num) (by norm_num)
  have hn1 : (nearbyFin2PMF 1).toReal = 9 / 20 := by
    rw [nearbyFin2PMF, fin2PMF_toReal_one]; norm_num
  have hu0 : (uniformFin2PMF 0).toReal = 1 / 2 := fin2PMF_toReal_zero (by norm_num) (by norm_num)
  have hu1 : (uniformFin2PMF 1).toReal = 1 / 2 := by
    rw [uniformFin2PMF, fin2PMF_toReal_one]; norm_num
  rw [hn0, hn1, hu0, hu1]
  have hlog0 : Real.log ((11 / 20 : ℝ) / (1 / 2)) ≤ 11 / 10 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
    linarith [show (11 / 20 : ℝ) / (1 / 2) = 11 / 10 by norm_num]
  have hlog1 : Real.log ((9 / 20 : ℝ) / (1 / 2)) ≤ 9 / 10 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    linarith [show (9 / 20 : ℝ) / (1 / 2) = 9 / 10 by norm_num]
  nlinarith

/-- Concrete evaluation of `expectedRemainingSize` at `L = 1000`, `i = 900`, `s = ![30, 50]`,
and `D = uniformFin2PMF`. -/
theorem expectedRemainingSize_uniformFin2PMF :
    expectedRemainingSize sampleSizesFin2 uniformFin2PMF 1000 900 = 4000 := by
  rw [expectedRemainingSize_apply, Fin.sum_univ_two]
  have hu0 : (uniformFin2PMF 0).toReal = 1 / 2 := fin2PMF_toReal_zero (by norm_num) (by norm_num)
  have hu1 : (uniformFin2PMF 1).toReal = 1 / 2 := by
    rw [uniformFin2PMF, fin2PMF_toReal_one]; norm_num
  have hs0 : sampleSizesFin2 0 = 30 := rfl
  have hs1 : sampleSizesFin2 1 = 50 := rfl
  rw [hu0, hu1, hs0, hs1]
  norm_num

/-- Positive underestimation trigger witness at $\theta_u = 5$. -/
theorem underestimateTriggered_witness : underestimateTriggered ![2, 5] 5 :=
  ⟨1, by decide⟩

/-- Negative underestimation trigger witness at $\theta_u = 5$. -/
theorem not_underestimateTriggered_witness : ¬ underestimateTriggered ![2, 4] 5 := by
  rw [not_underestimateTriggered_iff]
  intro t
  fin_cases t <;> decide

/-- Positive overestimation trigger witness (`w = 3500`, `e = 4000`, `θo = 0.8`). -/
theorem overestimateTriggered_pos_witness :
    overestimateTriggered 3500 (expectedRemainingSize sampleSizesFin2 uniformFin2PMF 1000 900)
      (4 / 5) := by
  rw [expectedRemainingSize_uniformFin2PMF, overestimateTriggered_iff]
  right
  norm_num

/-- Negative overestimation trigger witness (`w = 2000`, `e = 4000`, `θo = 0.8`). -/
theorem overestimateTriggered_neg_witness :
    ¬ overestimateTriggered 2000 (expectedRemainingSize sampleSizesFin2 uniformFin2PMF 1000 900)
      (4 / 5) := by
  rw [expectedRemainingSize_uniformFin2PMF, overestimateTriggered_iff]
  push Not
  constructor <;> norm_num

/-- End-of-section boundary witness (`i = L`, `e = 0`) triggers fallback even with positive empty
space `w = 10`. -/
theorem overestimateTriggered_end_witness :
    overestimateTriggered 10 (expectedRemainingSize sampleSizesFin2 uniformFin2PMF 1000 1000)
      (4 / 5) :=
  overestimateTriggered_of_nonpos (le_of_eq (expectedRemainingSize_eq_zero_of_le _ _ le_rfl))

end Papers.«arxiv_2409_04456»

end
