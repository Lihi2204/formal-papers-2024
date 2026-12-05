module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.Admissibility.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Order.IsLUB

/-!
# Bayesian Density Models, HPD/MAP, and Decision-Theoretic Foundations

Measure-theoretic foundations for Bayesian density models, highest posterior density (HPD) credible
regions and maximum a posteriori (MAP) estimation, and Bayesian decision rules and lowest posterior
loss credible regions, proved under standard Lean axioms.

## Main declarations

- **Bayesian density models**: `densityMeasure`, `priorPredictiveDensity`, `posteriorDensity`,
  `samplingKernel`, `integral_posteriorDensity`, `isProbabilityMeasure_posteriorDensity`,
  `priorPredictiveDensity_eq_of_marginal`, `map_densityMeasure_posteriorDensity`.
- **HPD regions and MAP estimation**: `hpdThreshold`, `hpdRegion`, `hpdTailProb`, `IsMAPEstimate`,
  `IsUniqueMAPEstimate`, `hpdThresholdSet_nonempty`, `hpdThresholdSet_bddAbove`,
  `hpdThreshold_pos`, `le_measureReal_hpdRegion`, `hpdRegion_volume_le`,
  `exists_smooth_reparam_not_isMAPEstimate`.
- **Bayesian decision theory and lowest posterior loss regions**: `posteriorRiskENNReal`,
  `posteriorRisk`, `IsPointwiseBayesRule`, `isBayesEstimator_of_ae_posteriorRiskENNReal_le`,
  `isBayesEstimator_samplingKernel_of_lintegral_le`,
  `isBayesEstimator_samplingKernel_of_posteriorDensity_integral_le`,
  `lowestPosteriorLossThreshold`, `lowestPosteriorLossRegion`,
  `le_measureReal_lowestPosteriorLossRegion`.

## Source correspondence

Corresponds to Sections 1, 2.1, and 2.2 (lines 62–301) of `arXiv:2406.08732v1`:
- Section 1 (lines 64–82): prior predictive density $m(x)$, posterior density $\pi(\theta \mid x)$,
  and marginal parameter model $(\{m(\cdot \mid \psi)\}, \pi_\Psi, x)$.
- Section 2.1, Eq. (1) (lines 224–258): HPD region $H_\gamma(x)$, tail probability, MAP estimation,
  volume minimization among $\gamma$-credible regions, and non-invariance of MAP estimates under
  smooth bijective reparameterizations.
- Section 2.2, Eq. (2) (lines 259–301): prior risk $r(\delta)$, posterior risk $r(\delta \mid x)$,
  Bayes rules, and $\gamma$-lowest posterior loss credible regions $D_\gamma(x)$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

/-! ### Section 1: Bayesian Sampling and Marginal Density Framework -/

section DensityModel

variable {Θ 𝓧 E : Type*} [MeasurableSpace Θ]

/-- Measure with real-valued density $\pi$ with respect to a reference measure $\nu$. -/
noncomputable def densityMeasure (ν : Measure Θ) (π : Θ → ℝ) : Measure Θ :=
  ν.withDensity (fun θ ↦ ENNReal.ofReal (π θ))

/-- Definitional unfolding of `densityMeasure`. -/
lemma densityMeasure_def (ν : Measure Θ) (π : Θ → ℝ) :
    densityMeasure ν π = ν.withDensity (fun θ ↦ ENNReal.ofReal (π θ)) := by rfl

/-- The zero density induces the zero measure. -/
@[simp, grind =]
lemma densityMeasure_zero (ν : Measure Θ) : densityMeasure ν 0 = 0 := by simp [densityMeasure]

/-- Evaluation of `densityMeasure` on a measurable set as a Lebesgue set integral. -/
lemma densityMeasure_apply (ν : Measure Θ) (π : Θ → ℝ) {s : Set Θ} (hs : MeasurableSet s) :
    densityMeasure ν π s = ∫⁻ θ in s, ENNReal.ofReal (π θ) ∂ν := withDensity_apply _ hs

/-- On a measurable set $s$, `densityMeasure` of a nonnegative integrable density equals
`ENNReal.ofReal` of its Bochner set integral. -/
lemma densityMeasure_apply_eq_ofReal_integral {ν : Measure Θ} {π : Θ → ℝ} {s : Set Θ}
    (hs : MeasurableSet s) (hπ_nn : 0 ≤ᵐ[ν.restrict s] π) (hπ_int : IntegrableOn π s ν) :
    densityMeasure ν π s = ENNReal.ofReal (∫ θ in s, π θ ∂ν) := by
  rw [densityMeasure_apply ν π hs, ← ofReal_integral_eq_lintegral_ofReal hπ_int hπ_nn]

/-- Real-valued `densityMeasure` on a measurable set equals the Bochner set integral. -/
lemma densityMeasure_real_apply {ν : Measure Θ} {π : Θ → ℝ} {s : Set Θ} (hs : MeasurableSet s)
    (hπ_nn : 0 ≤ᵐ[ν.restrict s] π) (hπ_int : IntegrableOn π s ν) :
    (densityMeasure ν π).real s = ∫ θ in s, π θ ∂ν := by
  rw [measureReal_def, densityMeasure_apply_eq_ofReal_integral hs hπ_nn hπ_int,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict hπ_nn)]

/-- Lebesgue integral against `densityMeasure` for measurable density and integrand. -/
lemma lintegral_densityMeasure {ν : Measure Θ} {π : Θ → ℝ} (hπ : Measurable π)
    {g : Θ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, g θ ∂densityMeasure ν π = ∫⁻ θ, ENNReal.ofReal (π θ) * g θ ∂ν :=
  lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg

/-- Bochner integral against `densityMeasure` for an a.e. nonnegative, a.e. measurable density. -/
lemma integral_densityMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure Θ} {π : Θ → ℝ} (hπ_meas : AEMeasurable π ν) (hπ_nn : 0 ≤ᵐ[ν] π) (g : Θ → F) :
    ∫ θ, g θ ∂densityMeasure ν π = ∫ θ, π θ • g θ ∂ν := by
  change ∫ θ, g θ ∂ν.withDensity (ENNReal.ofReal ∘ π) = ∫ θ, π θ • g θ ∂ν
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hπ_meas)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hπ_nn] with θ (hθ : 0 ≤ π θ) using by simp [ENNReal.toReal_ofReal hθ]

/-- Real-valued Bochner integral against `densityMeasure`. -/
lemma integral_densityMeasure_real {ν : Measure Θ} {π : Θ → ℝ} (hπ_meas : AEMeasurable π ν)
    (hπ_nn : 0 ≤ᵐ[ν] π) (g : Θ → ℝ) :
    ∫ θ, g θ ∂densityMeasure ν π = ∫ θ, π θ * g θ ∂ν := by
  simpa [smul_eq_mul] using integral_densityMeasure hπ_meas hπ_nn g

/-- Real-valued Bochner set integral against `densityMeasure`. -/
lemma setIntegral_densityMeasure_real {ν : Measure Θ} {π : Θ → ℝ} {s : Set Θ}
    (hs : MeasurableSet s) (hπ_meas : AEMeasurable π ν) (hπ_nn : 0 ≤ᵐ[ν] π) (g : Θ → ℝ) :
    ∫ θ in s, g θ ∂densityMeasure ν π = ∫ θ in s, π θ * g θ ∂ν := by
  rw [densityMeasure, restrict_withDensity hs]
  exact integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hπ_meas.restrict)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g |>.trans <|
    integral_congr_ae ((ae_restrict_iff' hs).mpr <| by
      filter_upwards [hπ_nn] with θ hθ _ using by simp [ENNReal.toReal_ofReal hθ])

/-- An a.e. nonnegative density integrating to $1$ defines a probability measure. -/
lemma isProbabilityMeasure_densityMeasure_ae {ν : Measure Θ} {π : Θ → ℝ}
    (hπ_nn : 0 ≤ᵐ[ν] π) (hπ_int : ∫ θ, π θ ∂ν = 1) :
    IsProbabilityMeasure (densityMeasure ν π) := by
  have hint : Integrable π ν := by
    by_contra h; rw [integral_undef h] at hπ_int; exact zero_ne_one hπ_int
  refine ⟨?_⟩
  rw [densityMeasure_apply ν π MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hπ_nn, hπ_int, ENNReal.ofReal_one]

/-- A nonnegative density integrating to $1$ defines a probability measure. -/
lemma isProbabilityMeasure_densityMeasure {ν : Measure Θ} {π : Θ → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int : ∫ θ, π θ ∂ν = 1) :
    IsProbabilityMeasure (densityMeasure ν π) :=
  isProbabilityMeasure_densityMeasure_ae (Eventually.of_forall hπ_nn) hπ_int

/-- Singleton mass of `densityMeasure` with respect to counting measure. -/
@[simp, grind =]
lemma densityMeasure_count_singleton [MeasurableSingletonClass Θ] (π : Θ → ℝ) (θ : Θ) :
    densityMeasure Measure.count π {θ} = ENNReal.ofReal (π θ) := by
  rw [densityMeasure_apply _ _ (measurableSet_singleton θ), lintegral_singleton,
    Measure.count_singleton, mul_one]

/-- Real-valued singleton mass of `densityMeasure` with respect to counting measure. -/
@[simp, grind =]
lemma densityMeasure_real_count_singleton [MeasurableSingletonClass Θ] {π : Θ → ℝ} {θ : Θ}
    (hπ : 0 ≤ π θ) : (densityMeasure Measure.count π).real {θ} = π θ := by
  rw [measureReal_def, densityMeasure_count_singleton, ENNReal.toReal_ofReal hπ]

/-- Prior predictive density
$m(x) = \int_\Theta \pi(\theta) f(x \mid \theta)\,\nu(\mathrm{d}\theta)$. -/
noncomputable def priorPredictiveDensity (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) (x : 𝓧) : ℝ :=
  ∫ θ, π θ * f θ x ∂ν

/-- Definitional unfolding of `priorPredictiveDensity`. -/
lemma priorPredictiveDensity_def (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) :
    priorPredictiveDensity ν π f = fun x ↦ ∫ θ, π θ * f θ x ∂ν := by rfl

/-- Evaluation of `priorPredictiveDensity` at $x$. -/
@[simp, grind =]
lemma priorPredictiveDensity_apply (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) (x : 𝓧) :
    priorPredictiveDensity ν π f x = ∫ θ, π θ * f θ x ∂ν := by rfl

/-- Nonnegativity of `priorPredictiveDensity` under nonnegative prior and sampling densities. -/
lemma priorPredictiveDensity_nonneg {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ} {x : 𝓧}
    (hπ : ∀ θ, 0 ≤ π θ) (hf : ∀ θ, 0 ≤ f θ x) : 0 ≤ priorPredictiveDensity ν π f x :=
  integral_nonneg fun θ ↦ mul_nonneg (hπ θ) (hf θ)

/-- Posterior density $\pi(\theta \mid x) = \pi(\theta) f(x \mid \theta) / m(x)$. -/
noncomputable def posteriorDensity (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) (θ : Θ) (x : 𝓧) :
    ℝ := π θ * f θ x / priorPredictiveDensity ν π f x

/-- Definitional unfolding of `posteriorDensity`. -/
lemma posteriorDensity_def (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) :
    posteriorDensity ν π f = fun θ x ↦ π θ * f θ x / priorPredictiveDensity ν π f x := by rfl

/-- Evaluation of `posteriorDensity` at $(\theta, x)$. -/
@[simp, grind =]
lemma posteriorDensity_apply (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) (θ : Θ) (x : 𝓧) :
    posteriorDensity ν π f θ x = π θ * f θ x / priorPredictiveDensity ν π f x := by rfl

/-- Nonnegativity of `posteriorDensity` when $\pi \ge 0$ and $f(\cdot, x) \ge 0$. -/
lemma posteriorDensity_nonneg {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ} {θ : Θ} {x : 𝓧}
    (hπ : ∀ ζ, 0 ≤ π ζ) (hf : ∀ ζ, 0 ≤ f ζ x) : 0 ≤ posteriorDensity ν π f θ x :=
  div_nonneg (mul_nonneg (hπ θ) (hf θ)) (priorPredictiveDensity_nonneg hπ hf)

/-- Bayes product identity $\pi(\theta \mid x) m(x) = \pi(\theta) f(x \mid \theta)$ when
$m(x) \ne 0$. -/
lemma posteriorDensity_mul_priorPredictiveDensity {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ}
    (θ : Θ) {x : 𝓧} (hm : priorPredictiveDensity ν π f x ≠ 0) :
    posteriorDensity ν π f θ x * priorPredictiveDensity ν π f x = π θ * f θ x :=
  div_mul_cancel₀ _ hm

/-- When $m(x) > 0$, the posterior density integrates to $1$ with respect to $\nu$. -/
theorem integral_posteriorDensity {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ} {x : 𝓧}
    (hm : 0 < priorPredictiveDensity ν π f x) : ∫ θ, posteriorDensity ν π f θ x ∂ν = 1 := by
  simp only [posteriorDensity_apply]
  rw [integral_div, ← priorPredictiveDensity_apply, div_self hm.ne']

/-- When $m(x) > 0$ and $\pi, f(\cdot, x) \ge 0$, `posteriorDensity` induces a probability
measure. -/
theorem isProbabilityMeasure_posteriorDensity {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ} {x : 𝓧}
    (hm : 0 < priorPredictiveDensity ν π f x) (hπ : ∀ θ, 0 ≤ π θ) (hf : ∀ θ, 0 ≤ f θ x) :
    IsProbabilityMeasure (densityMeasure ν (fun θ ↦ posteriorDensity ν π f θ x)) :=
  isProbabilityMeasure_densityMeasure (fun _ ↦ posteriorDensity_nonneg hπ hf)
    (integral_posteriorDensity hm)

section SamplingKernel

variable [MeasurableSpace 𝓧]

/-- Sampling kernel $\theta \mapsto f(\cdot \mid \theta)\,\mu$ associated with an s-finite support
measure $\mu$ on $\mathcal{X}$ and a jointly measurable family of densities $f$. -/
noncomputable def samplingKernel (μ : Measure 𝓧) [SFinite μ] (f : Θ → 𝓧 → ℝ)
    (hf : Measurable (Function.uncurry f)) : Kernel Θ 𝓧 where
  toFun θ := densityMeasure μ (f θ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [densityMeasure_apply μ _ hs]
    have hmeas : Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (f θ x)) :=
      ENNReal.measurable_ofReal.comp hf
    exact hmeas.lintegral_prod_right

/-- Evaluation of `samplingKernel` at parameter $\theta$. -/
@[simp, grind =]
lemma samplingKernel_apply (μ : Measure 𝓧) [SFinite μ] (f : Θ → 𝓧 → ℝ)
    (hf : Measurable (Function.uncurry f)) (θ : Θ) :
    samplingKernel μ f hf θ = densityMeasure μ (f θ) := by rfl

/-- `samplingKernel` is an s-finite kernel whenever $\mu$ is s-finite. -/
instance isSFiniteKernel_samplingKernel (μ : Measure 𝓧) [SFinite μ] (f : Θ → 𝓧 → ℝ)
    (hf : Measurable (Function.uncurry f)) : IsSFiniteKernel (samplingKernel μ f hf) := by
  have heq : samplingKernel μ f hf =
      Kernel.withDensity (Kernel.const Θ μ) (fun θ x ↦ ENNReal.ofReal (f θ x)) := by
    ext θ : 1
    have hm : Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (f θ x)) :=
      ENNReal.measurable_ofReal.comp hf
    rw [samplingKernel_apply, Kernel.withDensity_apply _ hm, Kernel.const_apply, densityMeasure]
  rw [heq]
  exact Kernel.IsSFiniteKernel.withDensity (Kernel.const Θ μ) fun _ _ ↦ ENNReal.ofReal_ne_top

/-- When every $f(\theta, \cdot)$ is a nonnegative normalized density with respect to $\mu$,
`samplingKernel μ f hf` is a Markov kernel. -/
lemma isMarkovKernel_samplingKernel (μ : Measure 𝓧) [SFinite μ] {f : Θ → 𝓧 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) : IsMarkovKernel (samplingKernel μ f hf) :=
  ⟨fun θ ↦ isProbabilityMeasure_densityMeasure (hf_nn θ) (hf_int θ)⟩

end SamplingKernel

section MarginalModel

variable [MeasurableSpace E]

/-- Marginal prior predictive invariance: under the marginal set-integral relation, the marginal
model $(\nu_\Psi, \pi_\Psi, m(\cdot \mid \psi))$ has the same prior predictive density $m(x)$. -/
theorem priorPredictiveDensity_eq_of_marginal {ν : Measure Θ} {νΨ : Measure E} {Ψ : Θ → E}
    {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ} {πΨ : E → ℝ} {mCond : E → 𝓧 → ℝ} {x : 𝓧}
    (hmarg : ∀ A : Set E, MeasurableSet A →
      ∫ ψ in A, πΨ ψ * mCond ψ x ∂νΨ = ∫ θ in Ψ ⁻¹' A, π θ * f θ x ∂ν) :
    priorPredictiveDensity νΨ πΨ mCond x = priorPredictiveDensity ν π f x := by
  simpa [priorPredictiveDensity_apply] using hmarg Set.univ MeasurableSet.univ

/-- Marginal posterior pushforward identity: pushing the full posterior measure forward along
$\Psi$ yields the marginal posterior measure with density $\pi_\Psi(\psi \mid x)$. -/
theorem map_densityMeasure_posteriorDensity {ν : Measure Θ} {νΨ : Measure E} {Ψ : Θ → E}
    (hΨ : Measurable Ψ) {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ} {πΨ : E → ℝ} {mCond : E → 𝓧 → ℝ} {x : 𝓧}
    (hπ : ∀ θ, 0 ≤ π θ) (hf : ∀ θ, 0 ≤ f θ x) (hπΨ : ∀ ψ, 0 ≤ πΨ ψ)
    (hmCond : ∀ ψ, 0 ≤ mCond ψ x) (hint : Integrable (fun θ ↦ π θ * f θ x) ν)
    (hintΨ : Integrable (fun ψ ↦ πΨ ψ * mCond ψ x) νΨ)
    (hmarg : ∀ A : Set E, MeasurableSet A →
      ∫ ψ in A, πΨ ψ * mCond ψ x ∂νΨ = ∫ θ in Ψ ⁻¹' A, π θ * f θ x ∂ν) :
    (densityMeasure ν (fun θ ↦ posteriorDensity ν π f θ x)).map Ψ =
      densityMeasure νΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) := by
  have hm_eq : priorPredictiveDensity νΨ πΨ mCond x = priorPredictiveDensity ν π f x :=
    priorPredictiveDensity_eq_of_marginal hmarg
  ext A hA
  rw [Measure.map_apply hΨ hA,
    densityMeasure_apply_eq_ofReal_integral (hΨ hA)
      (Eventually.of_forall fun _ ↦ posteriorDensity_nonneg hπ hf) (hint.div_const _).integrableOn,
    densityMeasure_apply_eq_ofReal_integral hA
      (Eventually.of_forall fun _ ↦ posteriorDensity_nonneg hπΨ hmCond)
      (hintΨ.div_const _).integrableOn]
  congr 1; simp only [posteriorDensity_apply, hm_eq]
  rw [integral_div, integral_div, hmarg A hA]

end MarginalModel

end DensityModel

/-! ### Quantile Helper Lemmas -/

section QuantileHelpers

lemma upperThresholdSet_bddAbove {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [IsFiniteMeasure μ₀] {g : E → ℝ} (hg : Measurable g) {γ : ℝ} (hγ : 0 < γ) :
    BddAbove {k : ℝ | γ ≤ μ₀.real {ψ | k ≤ g ψ}} := by
  let S : ℕ → Set E := fun n ↦ {ψ | (n : ℝ) ≤ g ψ}
  have hS_meas : ∀ n, NullMeasurableSet (S n) μ₀ :=
    fun n ↦ (measurableSet_le measurable_const hg).nullMeasurableSet
  have hS_anti : Antitone S := fun m n hmn ψ (hψ : (n : ℝ) ≤ g ψ) ↦
    le_trans (Nat.cast_le.mpr hmn) hψ
  have hS_inter : (⋂ n, S n) = ∅ := by ext ψ; simp [S, exists_nat_gt (g ψ)]
  have htend : Tendsto (μ₀ ∘ S) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ₀ (S 0)⟩
    rwa [hS_inter, measure_empty] at h
  have htend_real : Tendsto (fun n ↦ μ₀.real (S n)) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨N, hN⟩ := (htend_real.eventually (gt_mem_nhds hγ)).exists
  refine ⟨N, fun k hk ↦ ?_⟩
  by_contra! hlt
  have hle : μ₀.real {ψ | k ≤ g ψ} ≤ μ₀.real (S N) :=
    measureReal_mono fun ψ (hψ : k ≤ g ψ) ↦ le_trans hlt.le hψ
  linarith [show γ ≤ μ₀.real {ψ | k ≤ g ψ} from hk]

lemma le_measureReal_sSup_superlevel {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [IsFiniteMeasure μ₀] {g : E → ℝ} (hg : Measurable g) {γ : ℝ}
    (hne : {k : ℝ | γ ≤ μ₀.real {ψ | k ≤ g ψ}}.Nonempty)
    (hbdd : BddAbove {k : ℝ | γ ≤ μ₀.real {ψ | k ≤ g ψ}}) :
    γ ≤ μ₀.real {ψ | sSup {k : ℝ | γ ≤ μ₀.real {ψ | k ≤ g ψ}} ≤ g ψ} := by
  obtain ⟨u, hu_mono, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hne hbdd
  let S : ℕ → Set E := fun n ↦ {ψ | u n ≤ g ψ}
  have hS_meas : ∀ n, NullMeasurableSet (S n) μ₀ :=
    fun n ↦ (measurableSet_le measurable_const hg).nullMeasurableSet
  have hS_anti : Antitone S := fun m n hmn ψ (hψ : u n ≤ g ψ) ↦ le_trans (hu_mono hmn) hψ
  have hS_inter : (⋂ n, S n) = {ψ | sSup {k : ℝ | γ ≤ μ₀.real {ψ | k ≤ g ψ}} ≤ g ψ} := by
    ext ψ; simp only [mem_iInter, mem_ofPred_eq, S]
    exact ⟨fun h ↦ le_of_tendsto hu_tend (Eventually.of_forall h),
      fun h n ↦ le_trans (le_csSup hbdd (hu_mem n)) h⟩
  have htend := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ₀ (S 0)⟩
  rw [hS_inter] at htend
  have htend_real : Tendsto (fun n ↦ μ₀.real (S n)) atTop
      (𝓝 (μ₀.real {ψ | sSup {k : ℝ | γ ≤ μ₀.real {ψ | k ≤ g ψ}} ≤ g ψ})) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ₀ _)).comp htend
  exact ge_of_tendsto htend_real (Eventually.of_forall fun n ↦ hu_mem n)

lemma sublevelSet_bddBelow_zero {E : Type*} [MeasurableSpace E] (μ₀ : Measure E)
    {g : E → ℝ} (hg_nn : ∀ ψ, 0 ≤ g ψ) {α : ℝ} (hα : 0 < α) :
    BddBelow {k : ℝ | α ≤ μ₀.real {ψ | g ψ ≤ k}} := by
  refine ⟨0, fun k hk ↦ ?_⟩
  by_contra! hk_neg
  have hemp : {ψ : E | g ψ ≤ k} = ∅ := by
    ext ψ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hk_neg.trans_le (hg_nn ψ)
  have hzero : μ₀.real {ψ | g ψ ≤ k} = 0 := by simp [hemp]
  linarith [show α ≤ μ₀.real {ψ | g ψ ≤ k} from hk]

lemma sublevelSet_nonempty_of_lt_one {E : Type*} [MeasurableSpace E] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (g : E → ℝ) {α : ℝ} (hα : α < 1) :
    {k : ℝ | α ≤ μ₀.real {ψ | g ψ ≤ k}}.Nonempty := by
  let S : ℕ → Set E := fun n ↦ {ψ | g ψ ≤ n}
  have hS_mono : Monotone S := fun m n hmn ψ (hψ : g ψ ≤ m) ↦ le_trans hψ (Nat.cast_le.mpr hmn)
  have hS_union : (⋃ n, S n) = Set.univ := by
    ext ψ; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, S]
    obtain ⟨N, hN⟩ := exists_nat_gt (g ψ); exact ⟨N, hN.le⟩
  have htend := tendsto_measure_iUnion_atTop (μ := μ₀) hS_mono
  rw [hS_union, measure_univ] at htend
  have htend_real : Tendsto (fun n ↦ μ₀.real (S n)) atTop (𝓝 1) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
  obtain ⟨N, hN⟩ := (htend_real.eventually (lt_mem_nhds hα)).exists
  exact ⟨N, hN.le⟩

lemma le_measureReal_sInf_sublevel {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [IsFiniteMeasure μ₀] {g : E → ℝ} (hg : Measurable g) {α : ℝ}
    (hne : {k : ℝ | α ≤ μ₀.real {ψ | g ψ ≤ k}}.Nonempty)
    (hbdd : BddBelow {k : ℝ | α ≤ μ₀.real {ψ | g ψ ≤ k}}) :
    α ≤ μ₀.real {ψ | g ψ ≤ sInf {k : ℝ | α ≤ μ₀.real {ψ | g ψ ≤ k}}} := by
  obtain ⟨u, hu_anti, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
  let S : ℕ → Set E := fun n ↦ {ψ | g ψ ≤ u n}
  have hS_meas : ∀ n, NullMeasurableSet (S n) μ₀ :=
    fun n ↦ (measurableSet_le hg measurable_const).nullMeasurableSet
  have hS_anti : Antitone S := fun m n hmn ψ (hψ : g ψ ≤ u n) ↦ le_trans hψ (hu_anti hmn)
  have hS_inter : (⋂ n, S n) = {ψ | g ψ ≤ sInf {k : ℝ | α ≤ μ₀.real {ψ | g ψ ≤ k}}} := by
    ext ψ; simp only [mem_iInter, mem_ofPred_eq, S]
    exact ⟨fun h ↦ ge_of_tendsto hu_tend (Eventually.of_forall h),
      fun h n ↦ le_trans h (csInf_le hbdd (hu_mem n))⟩
  have htend := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ₀ (S 0)⟩
  rw [hS_inter] at htend
  have htend_real : Tendsto (fun n ↦ μ₀.real (S n)) atTop
      (𝓝 (μ₀.real {ψ | g ψ ≤ sInf {k : ℝ | α ≤ μ₀.real {ψ | g ψ ≤ k}}})) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ₀ _)).comp htend
  exact ge_of_tendsto htend_real (Eventually.of_forall fun n ↦ hu_mem n)

end QuantileHelpers

/-! ### Section 2.1: HPD Credible Regions and MAP Estimation -/

section HPDAndMAP

variable {E : Type*} [MeasurableSpace E]

/-- Highest posterior density (HPD) level threshold
$h_\gamma(x) = \sup\{k : \Pi_\Psi(\{\psi : \pi_\Psi(\psi \mid x) \ge k\} \mid x) \ge \gamma\}$. -/
noncomputable def hpdThreshold (νΨ : Measure E) (πPost : E → ℝ) (γ : ℝ) : ℝ :=
  sSup {k : ℝ | γ ≤ (densityMeasure νΨ πPost).real {ψ | k ≤ πPost ψ}}

/-- Definitional unfolding of `hpdThreshold`. -/
lemma hpdThreshold_def (νΨ : Measure E) (πPost : E → ℝ) (γ : ℝ) :
    hpdThreshold νΨ πPost γ =
      sSup {k : ℝ | γ ≤ (densityMeasure νΨ πPost).real {ψ | k ≤ πPost ψ}} := by rfl

/-- Highest posterior density $\gamma$-credible region
$H_\gamma(x) = \{\psi : \pi_\Psi(\psi \mid x) \ge h_\gamma(x)\}$. -/
noncomputable def hpdRegion (νΨ : Measure E) (πPost : E → ℝ) (γ : ℝ) : Set E :=
  {ψ | hpdThreshold νΨ πPost γ ≤ πPost ψ}

/-- Definitional unfolding of `hpdRegion`. -/
lemma hpdRegion_def (νΨ : Measure E) (πPost : E → ℝ) (γ : ℝ) :
    hpdRegion νΨ πPost γ = {ψ | hpdThreshold νΨ πPost γ ≤ πPost ψ} := by rfl

/-- Membership characterization for `hpdRegion`. -/
@[simp, grind =]
lemma mem_hpdRegion_iff {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ} {ψ : E} :
    ψ ∈ hpdRegion νΨ πPost γ ↔ hpdThreshold νΨ πPost γ ≤ πPost ψ := by rfl

/-- HPD tail probability $1 - \inf\{\gamma \in (0, 1] : \psi_0 \in H_\gamma(x)\}$. -/
noncomputable def hpdTailProb (νΨ : Measure E) (πPost : E → ℝ) (ψ₀ : E) : ℝ :=
  1 - sInf {γ : ℝ | γ ∈ Set.Ioc 0 1 ∧ ψ₀ ∈ hpdRegion νΨ πPost γ}

/-- Definitional unfolding of `hpdTailProb`. -/
lemma hpdTailProb_def (νΨ : Measure E) (πPost : E → ℝ) (ψ₀ : E) :
    hpdTailProb νΨ πPost ψ₀ =
      1 - sInf {γ : ℝ | γ ∈ Set.Ioc 0 1 ∧ ψ₀ ∈ hpdRegion νΨ πPost γ} := by rfl

/-- Maximum a posteriori (MAP) estimate predicate. -/
def IsMAPEstimate {E : Type*} (πPost : E → ℝ) (ψHat : E) : Prop :=
  ∀ ψ : E, πPost ψ ≤ πPost ψHat

/-- Definitional unfolding of `IsMAPEstimate`. -/
lemma isMAPEstimate_def {E : Type*} (πPost : E → ℝ) (ψHat : E) :
    IsMAPEstimate πPost ψHat = ∀ ψ : E, πPost ψ ≤ πPost ψHat := by rfl

/-- Pointwise characterization of `IsMAPEstimate`. -/
@[grind =]
lemma isMAPEstimate_iff {E : Type*} {πPost : E → ℝ} {ψHat : E} :
    IsMAPEstimate πPost ψHat ↔ ∀ ψ : E, πPost ψ ≤ πPost ψHat := by rfl

/-- Strict (unique) MAP estimate predicate. -/
def IsUniqueMAPEstimate {E : Type*} (πPost : E → ℝ) (ψHat : E) : Prop :=
  IsMAPEstimate πPost ψHat ∧ ∀ ψ : E, ψ ≠ ψHat → πPost ψ < πPost ψHat

/-- Definitional unfolding of `IsUniqueMAPEstimate`. -/
lemma isUniqueMAPEstimate_def {E : Type*} (πPost : E → ℝ) (ψHat : E) :
    IsUniqueMAPEstimate πPost ψHat =
      (IsMAPEstimate πPost ψHat ∧ ∀ ψ : E, ψ ≠ ψHat → πPost ψ < πPost ψHat) := by rfl

/-- Characterization of `IsUniqueMAPEstimate`. -/
@[grind =]
lemma isUniqueMAPEstimate_iff {E : Type*} {πPost : E → ℝ} {ψHat : E} :
    IsUniqueMAPEstimate πPost ψHat ↔
      IsMAPEstimate πPost ψHat ∧ ∀ ψ : E, ψ ≠ ψHat → πPost ψ < πPost ψHat := by rfl

/-- Nonemptiness of the threshold set of `hpdThreshold` (containing $0$) when $\gamma \le 1$. -/
lemma hpdThresholdSet_nonempty {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (hγ : γ ≤ 1) (hπ : ∀ ψ, 0 ≤ πPost ψ) :
    {k : ℝ | γ ≤ (densityMeasure νΨ πPost).real {ψ | k ≤ πPost ψ}}.Nonempty := by
  refine ⟨0, ?_⟩
  have huniv : {ψ : E | 0 ≤ πPost ψ} = Set.univ := Set.eq_univ_of_forall hπ
  change γ ≤ (densityMeasure νΨ πPost).real {ψ | 0 ≤ πPost ψ}
  rw [huniv, probReal_univ]; exact hγ

/-- Upper boundedness of the threshold set of `hpdThreshold` when $\gamma > 0$. -/
lemma hpdThresholdSet_bddAbove {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost) (hγ : 0 < γ) :
    BddAbove {k : ℝ | γ ≤ (densityMeasure νΨ πPost).real {ψ | k ≤ πPost ψ}} :=
  upperThresholdSet_bddAbove hπ_meas hγ

/-- Nonnegativity of `hpdThreshold` for $\gamma \in (0, 1]$ when $\pi_\Psi(\cdot \mid x) \ge 0$. -/
lemma hpdThreshold_nonneg {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost)
    (hπ : ∀ ψ, 0 ≤ πPost ψ) (hγ : γ ∈ Set.Ioc 0 1) :
    0 ≤ hpdThreshold νΨ πPost γ := by
  refine le_csSup (hpdThresholdSet_bddAbove hπ_meas hγ.1) ?_
  have huniv : {ψ : E | 0 ≤ πPost ψ} = Set.univ := Set.eq_univ_of_forall hπ
  change γ ≤ (densityMeasure νΨ πPost).real {ψ | 0 ≤ πPost ψ}
  rw [huniv, probReal_univ]; exact hγ.2

/-- Posterior coverage guarantee: for $\gamma \in (0, 1]$, $H_\gamma(x)$ has posterior probability
at least $\gamma$. -/
theorem le_measureReal_hpdRegion {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost)
    (hπ : ∀ ψ, 0 ≤ πPost ψ) (hγ : γ ∈ Set.Ioc 0 1) :
    γ ≤ (densityMeasure νΨ πPost).real (hpdRegion νΨ πPost γ) :=
  le_measureReal_sSup_superlevel hπ_meas (hpdThresholdSet_nonempty hγ.2 hπ)
    (hpdThresholdSet_bddAbove hπ_meas hγ.1)

/-- `hpdThreshold` is antitone in $\gamma \in (0, 1]$. -/
lemma hpdThreshold_anti {νΨ : Measure E} {πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost)
    (hπ : ∀ ψ, 0 ≤ πPost ψ) {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioc 0 1) (hγ₂ : γ₂ ∈ Set.Ioc 0 1)
    (hle : γ₁ ≤ γ₂) : hpdThreshold νΨ πPost γ₂ ≤ hpdThreshold νΨ πPost γ₁ :=
  csSup_le_csSup (hpdThresholdSet_bddAbove hπ_meas hγ₁.1)
    (hpdThresholdSet_nonempty hγ₂.2 hπ) fun _ hk ↦ le_trans hle hk

/-- `hpdRegion` is monotone in $\gamma \in (0, 1]$. -/
lemma hpdRegion_mono {νΨ : Measure E} {πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost)
    (hπ : ∀ ψ, 0 ≤ πPost ψ) {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioc 0 1) (hγ₂ : γ₂ ∈ Set.Ioc 0 1)
    (hle : γ₁ ≤ γ₂) : hpdRegion νΨ πPost γ₁ ⊆ hpdRegion νΨ πPost γ₂ :=
  fun _ hψ ↦ le_trans (hpdThreshold_anti hπ_meas hπ hγ₁ hγ₂ hle) hψ

/-- Positivity of `hpdThreshold` for $\gamma \in (0, 1)$ under a posterior probability measure. -/
theorem hpdThreshold_pos {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost)
    (hγ : γ ∈ Set.Ioo 0 1) : 0 < hpdThreshold νΨ πPost γ := by
  let μPost := densityMeasure νΨ πPost
  have hzero_le : μPost {ψ | πPost ψ ≤ 0} = 0 := by
    rw [densityMeasure_apply νΨ πPost (measurableSet_le hπ_meas measurable_const)]
    exact setLIntegral_eq_zero (measurableSet_le hπ_meas measurable_const) fun ψ hψ ↦
      ENNReal.ofReal_eq_zero.mpr hψ
  have hpos_eq_compl : {ψ : E | 0 < πPost ψ} = {ψ : E | πPost ψ ≤ 0}ᶜ := by
    ext ψ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hpos_prob : μPost.real {ψ | 0 < πPost ψ} = 1 := by
    have hsum := measureReal_add_measureReal_compl (μ := μPost)
      (measurableSet_le hπ_meas (measurable_const (a := (0 : ℝ))))
    rw [probReal_univ, ← hpos_eq_compl, measureReal_def, hzero_le, ENNReal.toReal_zero,
      zero_add] at hsum
    exact hsum
  let S : ℕ → Set E := fun n ↦ {ψ | 1 / ((n : ℝ) + 1) ≤ πPost ψ}
  have hS_mono : Monotone S := fun m n hmn ψ (hψ : 1 / ((m : ℝ) + 1) ≤ πPost ψ) ↦
    le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hψ
  have hS_iUnion : (⋃ n, S n) = {ψ | 0 < πPost ψ} := by
    ext ψ; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn, fun hpos ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, hn.le⟩
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μPost) hS_mono
  rw [hS_iUnion] at htend
  have htend_real :
      Tendsto (fun n ↦ μPost.real (S n)) atTop (𝓝 (μPost.real {ψ | 0 < πPost ψ})) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μPost _)).comp htend
  rw [hpos_prob] at htend_real
  obtain ⟨N, hN⟩ := (htend_real.eventually (lt_mem_nhds hγ.2)).exists
  have hN_mem : 1 / ((N : ℝ) + 1) ∈ {k : ℝ | γ ≤ μPost.real {ψ | k ≤ πPost ψ}} := le_of_lt hN
  exact lt_of_lt_of_le (by positivity) (le_csSup (hpdThresholdSet_bddAbove hπ_meas hγ.1) hN_mem)

private lemma hpdRegion_volume_le_of_pos {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost)
    (hthresh : 0 < hpdThreshold νΨ πPost γ)
    (hexact : (densityMeasure νΨ πPost).real (hpdRegion νΨ πPost γ) = γ)
    {B : Set E} (hB_meas : MeasurableSet B) (hB_cov : γ ≤ (densityMeasure νΨ πPost).real B) :
    νΨ (hpdRegion νΨ πPost γ) ≤ νΨ B := by
  set H := hpdRegion νΨ πPost γ
  set k := hpdThreshold νΨ πPost γ
  set μPost := densityMeasure νΨ πPost
  have hH_meas : MeasurableSet H := measurableSet_le measurable_const hπ_meas
  have hHB : μPost.real H ≤ μPost.real B := hexact.symm ▸ hB_cov
  have hdiff_real : μPost.real (H \ B) ≤ μPost.real (B \ H) := by
    have h1 := measureReal_inter_add_sdiff (μ := μPost) hB_meas (s := H)
    have h2 := measureReal_inter_add_sdiff (μ := μPost) hH_meas (s := B)
    rw [Set.inter_comm] at h2; linarith
  have hdiff : μPost (H \ B) ≤ μPost (B \ H) := by
    rw [← ofReal_measureReal (μ := μPost) (s := H \ B),
      ← ofReal_measureReal (μ := μPost) (s := B \ H)]
    exact ENNReal.ofReal_le_ofReal hdiff_real
  have h_lower : ENNReal.ofReal k * νΨ (H \ B) ≤ μPost (H \ B) := by
    rw [densityMeasure_apply νΨ πPost (hH_meas.diff hB_meas), ← setLIntegral_const]
    exact setLIntegral_mono' (hH_meas.diff hB_meas) fun ψ hψ ↦ ENNReal.ofReal_le_ofReal hψ.1
  have h_upper : μPost (B \ H) ≤ ENNReal.ofReal k * νΨ (B \ H) := by
    rw [densityMeasure_apply νΨ πPost (hB_meas.diff hH_meas), ← setLIntegral_const]
    exact setLIntegral_mono' (hB_meas.diff hH_meas) fun ψ hψ ↦
      ENNReal.ofReal_le_ofReal (not_le.mp hψ.2).le
  have hk_pos : (0 : ℝ≥0∞) < ENNReal.ofReal k := ENNReal.ofReal_pos.mpr hthresh
  have h_nu_diff : νΨ (H \ B) ≤ νΨ (B \ H) :=
    (ENNReal.mul_le_mul_iff_right hk_pos.ne' ENNReal.ofReal_ne_top).mp
      (h_lower.trans (hdiff.trans h_upper))
  calc
    νΨ H = νΨ (H ∩ B) + νΨ (H \ B) := (measure_inter_add_sdiff H hB_meas).symm
    _ ≤ νΨ (B ∩ H) + νΨ (B \ H) := by rw [Set.inter_comm]; gcongr
    _ = νΨ B := measure_inter_add_sdiff B hH_meas

/-- HPD volume minimization: for $\gamma \in (0, 1)$, when $H_\gamma(x)$ has exact posterior
probability $\gamma$, $H_\gamma(x)$ minimizes reference measure $\nu_\Psi$ among all measurable
sets $B$ with posterior probability at least $\gamma$. -/
theorem hpdRegion_volume_le {νΨ : Measure E} {πPost : E → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (hπ_meas : Measurable πPost)
    (hγ : γ ∈ Set.Ioo 0 1)
    (hexact : (densityMeasure νΨ πPost).real (hpdRegion νΨ πPost γ) = γ)
    {B : Set E} (hB_meas : MeasurableSet B) (hB_cov : γ ≤ (densityMeasure νΨ πPost).real B) :
    νΨ (hpdRegion νΨ πPost γ) ≤ νΨ B :=
  hpdRegion_volume_le_of_pos hπ_meas (hpdThreshold_pos hπ_meas hγ) hexact hB_meas hB_cov

private noncomputable def mapCounterexampleHomeomorph : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ (4 : ℝ) (by norm_num)).trans Real.sinhHomeomorph

/-- Non-invariance of MAP estimation under smooth bijective reparameterizations: there exist a
smooth strictly increasing homeomorphism $\Upsilon : \mathbb{R} \simeq_t \mathbb{R}$ with smooth
inverse and positive Jacobian, a continuous positive probability density $\pi_{\mathrm{post}}$ on
$\mathbb{R}$, and a unique MAP estimate $\psi_0$ of $\pi_{\mathrm{post}}$ such that
$\Upsilon(\psi_0)$ is not a MAP estimate of the pushforward posterior density
$\tau \mapsto \pi_{\mathrm{post}}(\Upsilon^{-1}(\tau))\,|(\Upsilon^{-1})'(\tau)|$. -/
theorem exists_smooth_reparam_not_isMAPEstimate :
    ∃ (Υ : ℝ ≃ₜ ℝ) (πPost : ℝ → ℝ) (ψ₀ : ℝ),
      StrictMono Υ ∧ ContDiff ℝ ⊤ Υ ∧ ContDiff ℝ ⊤ Υ.symm ∧ (∀ τ : ℝ, 0 < deriv Υ.symm τ) ∧
      Continuous πPost ∧ (∀ ψ : ℝ, 0 < πPost ψ) ∧ ∫ ψ : ℝ, πPost ψ = 1 ∧
      IsProbabilityMeasure (densityMeasure volume πPost) ∧ IsUniqueMAPEstimate πPost ψ₀ ∧
      (let πTau : ℝ → ℝ := fun τ ↦ πPost (Υ.symm τ) * |deriv Υ.symm τ|
       (densityMeasure volume πPost).map Υ = densityMeasure volume πTau ∧
       ¬ IsMAPEstimate πTau (Υ ψ₀)) := by
  let Υ : ℝ ≃ₜ ℝ := mapCounterexampleHomeomorph
  let πPost : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 1 1
  have hfn : (Υ : ℝ → ℝ) = fun x ↦ Real.sinh (4 * x) := rfl
  have hsymm_fn : (Υ.symm : ℝ → ℝ) = fun y ↦ (4 : ℝ)⁻¹ * Real.arsinh y := rfl
  have hderiv_at : ∀ τ : ℝ, HasDerivAt Υ.symm ((4 : ℝ)⁻¹ * (√(1 + τ ^ 2))⁻¹) τ := fun τ ↦ by
    rw [hsymm_fn]; exact (Real.hasDerivAt_arsinh τ).const_mul (4 : ℝ)⁻¹
  refine ⟨Υ, πPost, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; change Real.sinh (4 * a) < Real.sinh (4 * b)
    exact Real.sinh_lt_sinh.mpr (by linarith)
  · rw [hfn]; exact Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)
  · rw [hsymm_fn]; exact contDiff_const.mul Real.contDiff_arsinh
  · intro τ; rw [(hderiv_at τ).deriv]; positivity
  · unfold πPost ProbabilityTheory.gaussianPDFReal; fun_prop
  · exact fun ψ ↦ ProbabilityTheory.gaussianPDFReal_pos 1 1 ψ one_ne_zero
  · exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 one_ne_zero
  · exact isProbabilityMeasure_densityMeasure (ProbabilityTheory.gaussianPDFReal_nonneg 1 1)
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 one_ne_zero)
  · refine ⟨fun ψ ↦ ?_, fun ψ hne ↦ ?_⟩
    · simp only [πPost, ProbabilityTheory.gaussianPDFReal, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, NNReal.coe_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ψ - 1)]))
    · simp only [πPost, ProbabilityTheory.gaussianPDFReal, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, NNReal.coe_one]
      exact mul_lt_of_lt_one_right (by positivity)
        (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]))
  · dsimp only
    let Υm : ℝ ≃ᵐ ℝ := Υ.toMeasurableEquiv
    have hderiv_symm : ∀ τ : ℝ, HasDerivAt Υm.symm (deriv Υ.symm τ) τ := fun τ ↦ by
      have hd : HasDerivAt Υm.symm ((4 : ℝ)⁻¹ * (√(1 + τ ^ 2))⁻¹) τ := hderiv_at τ
      rwa [(hderiv_at τ).deriv]
    constructor
    · ext s hs
      have hmap_eq : (densityMeasure volume πPost).map Υ s =
          (volume.withDensity (fun x ↦ ENNReal.ofReal (πPost x))).map Υm.symm.symm s := rfl
      rw [hmap_eq, MeasurableEquiv.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul'
        Υm.symm hs hderiv_symm (Eventually.of_forall (ProbabilityTheory.gaussianPDFReal_nonneg 1 1))
        (ProbabilityTheory.integrable_gaussianPDFReal 1 1)]
      have hπTau_int : IntegrableOn (fun τ ↦ πPost (Υ.symm τ) * |deriv Υ.symm τ|) s volume := by
        have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
          (fun τ _ ↦ (hderiv_symm τ).hasDerivWithinAt) Υm.symm.injective.injOn πPost
        rw [Set.image_univ, Υm.symm.surjective.range_eq, integrableOn_univ] at hiff
        exact (hiff.mp (ProbabilityTheory.integrable_gaussianPDFReal 1 1)).mono_set
          (Set.subset_univ s) |>.congr_fun (fun τ _ ↦ by
            change |deriv Υ.symm τ| * πPost (Υ.symm τ) = πPost (Υ.symm τ) * |deriv Υ.symm τ|
            exact mul_comm _ _) hs
      rw [densityMeasure_apply_eq_ofReal_integral hs
        (Eventually.of_forall fun τ ↦ mul_nonneg
          (ProbabilityTheory.gaussianPDFReal_nonneg 1 1 _) (abs_nonneg _)) hπTau_int]
      exact congrArg ENNReal.ofReal (setIntegral_congr_fun hs fun _ _ ↦ mul_comm _ _)
    · intro hmap
      have hcmp : πPost (Υ.symm 0) * |deriv Υ.symm 0| ≤
          πPost (Υ.symm (Υ 1)) * |deriv Υ.symm (Υ 1)| := hmap 0
      have hd0 : deriv Υ.symm 0 = (4 : ℝ)⁻¹ := by rw [(hderiv_at 0).deriv]; simp
      have hd1 : deriv Υ.symm (Υ 1) = (4 * Real.cosh 4)⁻¹ := by
        have hval := (hderiv_at (Real.sinh 4)).deriv
        have hcosh : √(1 + Real.sinh 4 ^ 2) = Real.cosh 4 := by
          rw [← Real.cosh_arsinh, Real.arsinh_sinh]
        change deriv Υ.symm (Real.sinh (4 * 1)) = _
        rw [mul_one, hval, hcosh, mul_inv]
      have hsymm0 : Υ.symm 0 = 0 := by rw [hsymm_fn]; simp
      rw [hsymm0, Υ.symm_apply_apply 1, hd0, hd1] at hcmp
      have hpos_c : 0 < (√(2 * Real.pi))⁻¹ := by positivity
      simp only [πPost, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, zero_sub,
        neg_sq, one_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero] at hcmp
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹),
        abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.cosh_pos 4)))] at hcmp
      have hle : Real.exp (-1 / 2 : ℝ) * (4 : ℝ)⁻¹ ≤ (4 * Real.cosh 4)⁻¹ :=
        le_of_mul_le_mul_left (by rwa [← mul_assoc]) hpos_c
      have hcosh_gt : Real.exp (1 / 2 : ℝ) < Real.cosh 4 := by
        have h1 : Real.exp 4 / 2 < Real.cosh 4 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-4)]
        have h2 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
        have hexp1 : Real.exp (1 / 2 : ℝ) ≤ (Real.exp (-1 / 2 : ℝ))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]; norm_num
        have hexp3 : (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        linarith
      have heq : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hmul : 1 < Real.exp (-1 / 2 : ℝ) * Real.cosh 4 := by
        nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
      have hcosh_pos : 0 < 4 * Real.cosh 4 := mul_pos (by norm_num) (Real.cosh_pos 4)
      have := mul_le_mul_of_nonneg_right hle hcosh_pos.le
      field_simp at this; linarith

end HPDAndMAP

/-! ### Section 2.2: Bayesian Decision Theory and Lowest Posterior Loss Regions -/

section DecisionTheory

variable {Θ 𝓧 E : Type*} [MeasurableSpace E]

/-- Extended-nonnegative posterior expected loss
$r(d \mid x) = \int L(\psi, d)\,\Pi_{\mathrm{post}}(\mathrm{d}\psi)$. -/
noncomputable def posteriorRiskENNReal (μPost : Measure E) (L : E → E → ℝ≥0∞) (d : E) : ℝ≥0∞ :=
  ∫⁻ ψ, L ψ d ∂μPost

/-- Definitional unfolding of `posteriorRiskENNReal`. -/
lemma posteriorRiskENNReal_def (μPost : Measure E) (L : E → E → ℝ≥0∞) :
    posteriorRiskENNReal μPost L = fun d ↦ ∫⁻ ψ, L ψ d ∂μPost := by rfl

/-- Evaluation of `posteriorRiskENNReal` at action $d$. -/
@[simp, grind =]
lemma posteriorRiskENNReal_apply (μPost : Measure E) (L : E → E → ℝ≥0∞) (d : E) :
    posteriorRiskENNReal μPost L d = ∫⁻ ψ, L ψ d ∂μPost := by rfl

/-- Real-valued posterior expected loss
$r(d \mid x) = \int L(\psi, d)\,\Pi_{\mathrm{post}}(\mathrm{d}\psi)$. -/
noncomputable def posteriorRisk (μPost : Measure E) (L : E → E → ℝ) (d : E) : ℝ :=
  ∫ ψ, L ψ d ∂μPost

/-- Definitional unfolding of `posteriorRisk`. -/
lemma posteriorRisk_def (μPost : Measure E) (L : E → E → ℝ) :
    posteriorRisk μPost L = fun d ↦ ∫ ψ, L ψ d ∂μPost := by rfl

/-- Evaluation of `posteriorRisk` at action $d$. -/
@[simp, grind =]
lemma posteriorRisk_apply (μPost : Measure E) (L : E → E → ℝ) (d : E) :
    posteriorRisk μPost L d = ∫ ψ, L ψ d ∂μPost := by rfl

/-- Compatibility between `posteriorRiskENNReal` and `posteriorRisk` for nonnegative integrable
losses. -/
lemma posteriorRiskENNReal_ofReal_eq {μPost : Measure E} {L : E → E → ℝ} {d : E}
    (hL_nn : 0 ≤ᵐ[μPost] fun ψ ↦ L ψ d) (hL_int : Integrable (fun ψ ↦ L ψ d) μPost) :
    posteriorRiskENNReal μPost (fun ψ d' ↦ ENNReal.ofReal (L ψ d')) d =
      ENNReal.ofReal (posteriorRisk μPost L d) := by
  rw [posteriorRiskENNReal_apply, posteriorRisk_apply,
    ofReal_integral_eq_lintegral_ofReal hL_int hL_nn]

/-- A decision function $\delta : \mathcal{X} \to E$ is a pointwise Bayes rule if $\delta(x)$
minimizes posterior risk at every $x \in \mathcal{X}$. -/
def IsPointwiseBayesRule (μPost : 𝓧 → Measure E) (L : E → E → ℝ≥0∞) (δ : 𝓧 → E) : Prop :=
  ∀ x : 𝓧, ∀ d : E, posteriorRiskENNReal (μPost x) L (δ x) ≤ posteriorRiskENNReal (μPost x) L d

/-- Definitional unfolding of `IsPointwiseBayesRule`. -/
lemma isPointwiseBayesRule_def (μPost : 𝓧 → Measure E) (L : E → E → ℝ≥0∞) (δ : 𝓧 → E) :
    IsPointwiseBayesRule μPost L δ =
      ∀ x : 𝓧, ∀ d : E,
        posteriorRiskENNReal (μPost x) L (δ x) ≤ posteriorRiskENNReal (μPost x) L d := by rfl

/-- Characterization of `IsPointwiseBayesRule`. -/
@[grind =]
lemma isPointwiseBayesRule_iff {μPost : 𝓧 → Measure E} {L : E → E → ℝ≥0∞} {δ : 𝓧 → E} :
    IsPointwiseBayesRule μPost L δ ↔
      ∀ x : 𝓧, ∀ d : E,
        posteriorRiskENNReal (μPost x) L (δ x) ≤ posteriorRiskENNReal (μPost x) L d := by rfl

section BayesEstimatorBridge

variable [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Bridge to `ProbabilityTheory.IsBayesEstimator` on standard Borel parameter spaces. -/
theorem isBayesEstimator_of_ae_posteriorRiskENNReal_le [StandardBorelSpace Θ] [Nonempty Θ]
    {ℓ : Θ → E → ℝ≥0∞} (hℓ : Measurable (Function.uncurry ℓ))
    (P : Kernel Θ 𝓧) [IsFiniteKernel P] (μ₀ : Measure Θ) [IsFiniteMeasure μ₀]
    {δ : 𝓧 → E} (hδ : Measurable δ)
    (hopt : ∀ᵐ x ∂(P ∘ₘ μ₀), ∀ d : E, ∫⁻ θ, ℓ θ (δ x) ∂(P†μ₀) x ≤ ∫⁻ θ, ℓ θ d ∂(P†μ₀) x) :
    IsBayesEstimator ℓ P (Kernel.deterministic δ hδ) μ₀ := by
  have harg : IsArgminEstimator ℓ P μ₀ δ := ⟨hδ, by
    filter_upwards [hopt] with x hx using le_antisymm (le_iInf hx) (iInf_le _ (δ x))⟩
  exact harg.isBayesEstimator hℓ

/-- Pointwise Bayes rules with respect to `P†μ₀` are Bayes estimators. -/
theorem isBayesEstimator_of_isPointwiseBayesRule [StandardBorelSpace E] [Nonempty E]
    {L : E → E → ℝ≥0∞} (hL : Measurable (Function.uncurry L))
    (P : Kernel E 𝓧) [IsFiniteKernel P] (μ₀ : Measure E) [IsFiniteMeasure μ₀]
    {δ : 𝓧 → E} (hδ : Measurable δ) (hrule : IsPointwiseBayesRule (fun x ↦ (P†μ₀) x) L δ) :
    IsBayesEstimator L P (Kernel.deterministic δ hδ) μ₀ :=
  isBayesEstimator_of_ae_posteriorRiskENNReal_le hL P μ₀ hδ (Eventually.of_forall hrule)

/-- Tonelli/Fubini identity for `ProbabilityTheory.avgRisk` in density models, valid on arbitrary
measurable spaces with s-finite reference measures without `StandardBorelSpace`. -/
theorem avgRisk_samplingKernel_eq {μ : Measure 𝓧} [SFinite μ] {ν : Measure Θ} [SFinite ν]
    {π : Θ → ℝ} (hπ : Measurable π) {f : Θ → 𝓧 → ℝ} (hf : Measurable (Function.uncurry f))
    {ℓ : Θ → E → ℝ≥0∞} (hℓ : Measurable (Function.uncurry ℓ))
    (κ : Kernel 𝓧 E) [IsSFiniteKernel κ] :
    avgRisk ℓ (samplingKernel μ f hf) κ (densityMeasure ν π) =
      ∫⁻ x, ∫⁻ d, ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ d ∂ν ∂(κ x) ∂μ := by
  rw [avgRisk, lintegral_densityMeasure hπ hℓ.lintegral_kernel_prod_right]
  have hstep1 : ∀ θ,
      ENNReal.ofReal (π θ) * ∫⁻ d, ℓ θ d ∂((κ ∘ₖ samplingKernel μ f hf) θ) =
        ∫⁻ x, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * (∫⁻ d, ℓ θ d ∂κ x) ∂μ := fun θ ↦ by
    have hℓθ : Measurable (ℓ θ) := hℓ.comp measurable_prodMk_left
    have hfθ : Measurable (f θ) := hf.comp measurable_prodMk_left
    rw [Kernel.lintegral_comp _ _ _ hℓθ, samplingKernel_apply,
      lintegral_densityMeasure hfθ hℓθ.lintegral_kernel, ← lintegral_const_mul _ (by fun_prop)]
    congr with x; rw [mul_assoc]
  simp_rw [hstep1]
  have hjoint1 : Measurable (Function.uncurry fun θ x ↦
      ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ∫⁻ d, ℓ θ d ∂κ x) := by
    have h1 : Measurable fun p : Θ × 𝓧 ↦ ENNReal.ofReal (π p.1) * ENNReal.ofReal (f p.1 p.2) :=
      (ENNReal.measurable_ofReal.comp (hπ.comp measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp hf)
    have h2 : Measurable fun p : Θ × 𝓧 ↦ ∫⁻ d, ℓ p.1 d ∂κ p.2 := by
      simpa [Kernel.prodMkLeft_apply] using
        (Measurable.lintegral_kernel_prod_right (κ := κ.prodMkLeft Θ)
          (f := fun (p : Θ × 𝓧) d ↦ ℓ p.1 d) (hℓ.comp (measurable_fst.fst.prodMk measurable_snd)))
    exact h1.mul h2
  rw [lintegral_lintegral_swap hjoint1.aemeasurable]
  congr with x
  have hfx : Measurable fun θ ↦ f θ x := hf.comp measurable_prodMk_right
  have hjoint2 : Measurable (Function.uncurry fun θ d ↦
      ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ d) :=
    (((ENNReal.measurable_ofReal.comp hπ).mul (ENNReal.measurable_ofReal.comp hfx)).comp
      measurable_fst).mul hℓ
  calc
    ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * (∫⁻ d, ℓ θ d ∂κ x) ∂ν
      = ∫⁻ θ, ∫⁻ d, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ d ∂κ x ∂ν := by
        congr with θ
        have hℓθ : Measurable (fun d ↦ ℓ θ d) := hℓ.comp measurable_prodMk_left
        exact (lintegral_const_mul _ hℓθ).symm
    _ = ∫⁻ d, ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ d ∂ν ∂κ x :=
        lintegral_lintegral_swap hjoint2.aemeasurable

/-- Density-model Bayes-optimality criterion (Lebesgue integral form) without
`StandardBorelSpace`. -/
theorem isBayesEstimator_samplingKernel_of_lintegral_le {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ : Measurable π)
    {f : Θ → 𝓧 → ℝ} (hf : Measurable (Function.uncurry f))
    {ℓ : Θ → E → ℝ≥0∞} (hℓ : Measurable (Function.uncurry ℓ)) {δ : 𝓧 → E} (hδ : Measurable δ)
    (hopt : ∀ᵐ x ∂μ, ∀ d : E,
      ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ (δ x) ∂ν ≤
        ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ d ∂ν) :
    IsBayesEstimator ℓ (samplingKernel μ f hf) (Kernel.deterministic δ hδ)
      (densityMeasure ν π) := by
  refine le_antisymm (le_iInf₂ fun κ hκ ↦ ?_) (bayesRisk_le_avgRisk _ _ _ _)
  rw [avgRisk_samplingKernel_eq hπ hf hℓ (Kernel.deterministic δ hδ),
    avgRisk_samplingKernel_eq hπ hf hℓ κ]
  refine lintegral_mono_ae ?_
  filter_upwards [hopt] with x hx
  have hfx : Measurable fun θ ↦ f θ x := hf.comp measurable_prodMk_right
  have hjoint : Measurable (Function.uncurry fun d θ ↦
      ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ d) :=
    (((ENNReal.measurable_ofReal.comp hπ).mul (ENNReal.measurable_ofReal.comp hfx)).comp
      measurable_snd).mul (hℓ.comp measurable_swap)
  rw [Kernel.lintegral_deterministic' _ hjoint.lintegral_prod_right]
  calc
    ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ (δ x) ∂ν
      = ∫⁻ _ : E, (∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ (δ x) ∂ν) ∂κ x := by
        simp
    _ ≤ ∫⁻ d, ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ℓ θ d ∂ν ∂κ x :=
        lintegral_mono hx

/-- Under normalized nonnegative prior and sampling densities, $\theta \mapsto \pi(\theta)
f(x \mid \theta)$ is $\nu$-integrable for $\mu$-almost every $x$. -/
lemma ae_integrable_mul_sampling {μ : Measure 𝓧} [SFinite μ] {ν : Measure Θ} [SFinite ν]
    {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int : ∫ θ, π θ ∂ν = 1)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) : ∀ᵐ x ∂μ, Integrable (fun θ ↦ π θ * f θ x) ν := by
  have hπ_integrable : Integrable π ν := by
    by_contra h; rw [integral_undef h] at hπ_int; exact zero_ne_one hπ_int
  have hf_integrable : ∀ θ, Integrable (f θ) μ := fun θ ↦ by
    by_contra h; have h1 := hf_int θ; rw [integral_undef h] at h1; exact zero_ne_one h1
  have hjoint : Measurable (Function.uncurry fun x θ ↦ ENNReal.ofReal (π θ * f θ x)) :=
    ENNReal.measurable_ofReal.comp
      ((hπ_meas.comp measurable_snd).mul (hf_meas.comp measurable_swap))
  have hswap : ∫⁻ x, ∫⁻ θ, ENNReal.ofReal (π θ * f θ x) ∂ν ∂μ = 1 := by
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    have hinner : ∀ θ, ∫⁻ x, ENNReal.ofReal (π θ * f θ x) ∂μ = ENNReal.ofReal (π θ) := fun θ ↦ by
      simp_rw [ENNReal.ofReal_mul (hπ_nn θ)]
      have hfθ_meas : Measurable (fun x ↦ ENNReal.ofReal (f θ x)) :=
        ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_prodMk_left)
      rw [lintegral_const_mul _ hfθ_meas, ← ofReal_integral_eq_lintegral_ofReal (hf_integrable θ)
        (Eventually.of_forall (hf_nn θ)), hf_int θ, ENNReal.ofReal_one, mul_one]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hπ_integrable (Eventually.of_forall hπ_nn),
      hπ_int, ENNReal.ofReal_one]
  filter_upwards [ae_lt_top hjoint.lintegral_prod_right (by rw [hswap]; exact ENNReal.one_ne_top)]
    with x hx
  refine ⟨(hπ_meas.mul (hf_meas.comp measurable_prodMk_right)).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (mul_nonneg (hπ_nn _) (hf_nn _ _))] using hx

/-- Measurability of `priorPredictiveDensity` when $\nu$ is s-finite and $\pi, f \ge 0$ are
measurable. -/
lemma measurable_priorPredictiveDensity {ν : Measure Θ} [SFinite ν]
    {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x) :
    Measurable (priorPredictiveDensity ν π f) := by
  have hjoint : Measurable (Function.uncurry fun x θ ↦ ENNReal.ofReal (π θ * f θ x)) :=
    ENNReal.measurable_ofReal.comp
      ((hπ_meas.comp measurable_snd).mul (hf_meas.comp measurable_swap))
  have heq : priorPredictiveDensity ν π f =
      fun x ↦ (∫⁻ θ, ENNReal.ofReal (π θ * f θ x) ∂ν).toReal := by
    ext x
    rw [priorPredictiveDensity_apply]
    have hfx_meas : Measurable (fun θ ↦ π θ * f θ x) :=
      hπ_meas.mul (hf_meas.comp measurable_prodMk_right)
    have hnn : ∀ θ, 0 ≤ π θ * f θ x := fun θ ↦ mul_nonneg (hπ_nn θ) (hf_nn θ x)
    by_cases hlt : (∫⁻ θ, ENNReal.ofReal (π θ * f θ x) ∂ν) < ⊤
    · have hint : Integrable (fun θ ↦ π θ * f θ x) ν :=
        ⟨hfx_meas.aestronglyMeasurable, by
          simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnn _)] using hlt⟩
      exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
        hint.aestronglyMeasurable
    · have htop : (∫⁻ θ, ENNReal.ofReal (π θ * f θ x) ∂ν) = ⊤ := top_unique (not_lt.mp hlt)
      have hnint : ¬ Integrable (fun θ ↦ π θ * f θ x) ν := fun hint ↦ hlt (by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnn _)] using hint.hasFiniteIntegral)
      rw [integral_undef hnint, htop, ENNReal.toReal_top]
  rw [heq]
  exact ENNReal.measurable_toReal.comp hjoint.lintegral_prod_right

/-- If `densityMeasure ν π` is a probability measure for a measurable nonnegative density $\pi$,
then $\int \pi\,\mathrm{d}\nu = 1$. -/
lemma integral_eq_one_of_isProbabilityMeasure_densityMeasure {ν : Measure Θ} {π : Θ → ℝ}
    [IsProbabilityMeasure (densityMeasure ν π)] (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ, 0 ≤ π θ) : ∫ θ, π θ ∂ν = 1 := by
  have hlint : ∫⁻ θ, ENNReal.ofReal (π θ) ∂ν = 1 := by
    simpa [densityMeasure_apply ν π MeasurableSet.univ] using
      measure_univ (μ := densityMeasure ν π)
  have hint : Integrable π ν := ⟨hπ_meas.aestronglyMeasurable, by
    simp [HasFiniteIntegral, Real.eNorm_eq_ofReal (hπ_nn _), hlint]⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hπ_nn) hint.aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-- Under normalized nonnegative prior and sampling densities, `priorPredictiveDensity` integrates
to $1$ with respect to $\mu$. -/
lemma integral_priorPredictiveDensity_eq_one {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int : ∫ θ, π θ ∂ν = 1) {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) :
    ∫ x, priorPredictiveDensity ν π f x ∂μ = 1 := by
  have hπ_integrable : Integrable π ν := by
    by_contra h; rw [integral_undef h] at hπ_int; exact zero_ne_one hπ_int
  have hf_integrable : ∀ θ, Integrable (f θ) μ := fun θ ↦ by
    by_contra h; have h1 := hf_int θ; rw [integral_undef h] at h1; exact zero_ne_one h1
  have hjoint : Measurable (Function.uncurry fun x θ ↦ ENNReal.ofReal (π θ * f θ x)) :=
    ENNReal.measurable_ofReal.comp
      ((hπ_meas.comp measurable_snd).mul (hf_meas.comp measurable_swap))
  have hswap : ∫⁻ x, ∫⁻ θ, ENNReal.ofReal (π θ * f θ x) ∂ν ∂μ = 1 := by
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    have hinner : ∀ θ, ∫⁻ x, ENNReal.ofReal (π θ * f θ x) ∂μ = ENNReal.ofReal (π θ) := fun θ ↦ by
      simp_rw [ENNReal.ofReal_mul (hπ_nn θ)]
      have hfθ_meas : Measurable (fun x ↦ ENNReal.ofReal (f θ x)) :=
        ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_prodMk_left)
      rw [lintegral_const_mul _ hfθ_meas, ← ofReal_integral_eq_lintegral_ofReal
        (hf_integrable θ) (Eventually.of_forall (hf_nn θ)), hf_int θ, ENNReal.ofReal_one,
        mul_one]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hπ_integrable (Eventually.of_forall hπ_nn),
      hπ_int, ENNReal.ofReal_one]
  have hm_meas := measurable_priorPredictiveDensity (ν := ν) hπ_meas hπ_nn hf_meas hf_nn
  have hm_nn : ∀ x, 0 ≤ priorPredictiveDensity ν π f x :=
    fun x ↦ priorPredictiveDensity_nonneg hπ_nn (hf_nn · x)
  have hae_eq : (fun x ↦ ENNReal.ofReal (priorPredictiveDensity ν π f x)) =ᵐ[μ]
      fun x ↦ ∫⁻ θ, ENNReal.ofReal (π θ * f θ x) ∂ν := by
    filter_upwards [ae_integrable_mul_sampling hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int]
      with x hx
    exact ofReal_integral_eq_lintegral_ofReal hx
      (Eventually.of_forall fun θ ↦ mul_nonneg (hπ_nn θ) (hf_nn θ x))
  have hlint_m : ∫⁻ x, ENNReal.ofReal (priorPredictiveDensity ν π f x) ∂μ = 1 :=
    (lintegral_congr_ae hae_eq).trans hswap
  have hm_int : Integrable (priorPredictiveDensity ν π f) μ :=
    ⟨hm_meas.aestronglyMeasurable, by
      rw [HasFiniteIntegral]; simp_rw [Real.eNorm_eq_ofReal (hm_nn _)]
      exact hlint_m ▸ ENNReal.one_lt_top⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hm_nn) hm_int.aestronglyMeasurable,
    hlint_m, ENNReal.toReal_one]

/-- Density-model Bayes-optimality criterion (Bochner posterior-density form) without
`StandardBorelSpace`: if $\delta(x)$ minimizes $\int_\Theta L(\theta, d)\,\pi(\theta \mid x)\,
\nu(\mathrm{d}\theta)$ whenever $m(x) > 0$, then `Kernel.deterministic δ hδ` is a Bayes estimator
for `ENNReal.ofReal (L θ d)`. -/
theorem isBayesEstimator_samplingKernel_of_posteriorDensity_integral_le {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    (hpred_int : ∀ᵐ x ∂μ, Integrable (fun θ ↦ π θ * f θ x) ν)
    {L : Θ → E → ℝ} (hL_meas : Measurable (Function.uncurry L)) (hL_nn : ∀ θ d, 0 ≤ L θ d)
    {δ : 𝓧 → E} (hδ : Measurable δ)
    (hloss_int : ∀ x d, 0 < priorPredictiveDensity ν π f x →
      Integrable (fun θ ↦ L θ d * posteriorDensity ν π f θ x) ν)
    (hopt : ∀ x d, 0 < priorPredictiveDensity ν π f x →
      ∫ θ, L θ (δ x) * posteriorDensity ν π f θ x ∂ν ≤
        ∫ θ, L θ d * posteriorDensity ν π f θ x ∂ν) :
    IsBayesEstimator (fun θ d ↦ ENNReal.ofReal (L θ d)) (samplingKernel μ f hf_meas)
      (Kernel.deterministic δ hδ) (densityMeasure ν π) := by
  have hL_enn : Measurable (Function.uncurry fun θ d ↦ ENNReal.ofReal (L θ d)) :=
    ENNReal.measurable_ofReal.comp hL_meas
  refine isBayesEstimator_samplingKernel_of_lintegral_le hπ_meas hf_meas hL_enn hδ ?_
  filter_upwards [hpred_int] with x hx_int d
  have hfx : Measurable fun θ ↦ f θ x := hf_meas.comp measurable_prodMk_right
  by_cases hm : 0 < priorPredictiveDensity ν π f x
  · have hrewrite : ∀ d' : E,
        ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ENNReal.ofReal (L θ d') ∂ν =
          ENNReal.ofReal (priorPredictiveDensity ν π f x) *
            ENNReal.ofReal (∫ θ, L θ d' * posteriorDensity ν π f θ x ∂ν) := fun d' ↦ by
      have hLd : Measurable fun θ ↦ L θ d' := hL_meas.comp measurable_prodMk_right
      have hmeas_prod : Measurable fun θ ↦
          ENNReal.ofReal (L θ d' * posteriorDensity ν π f θ x) :=
        ENNReal.measurable_ofReal.comp (hLd.mul ((hπ_meas.mul hfx).div_const _))
      calc
        ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ENNReal.ofReal (L θ d') ∂ν
          = ∫⁻ θ, ENNReal.ofReal (priorPredictiveDensity ν π f x) *
              ENNReal.ofReal (L θ d' * posteriorDensity ν π f θ x) ∂ν := by
            congr with θ
            rw [← ENNReal.ofReal_mul (hπ_nn θ),
              ← ENNReal.ofReal_mul (mul_nonneg (hπ_nn θ) (hf_nn θ x)),
              ← ENNReal.ofReal_mul hm.le]
            congr 1; simp only [posteriorDensity_apply]; field_simp [hm.ne']
        _ = ENNReal.ofReal (priorPredictiveDensity ν π f x) *
              ∫⁻ θ, ENNReal.ofReal (L θ d' * posteriorDensity ν π f θ x) ∂ν :=
            lintegral_const_mul _ hmeas_prod
        _ = ENNReal.ofReal (priorPredictiveDensity ν π f x) *
              ENNReal.ofReal (∫ θ, L θ d' * posteriorDensity ν π f θ x ∂ν) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hloss_int x d' hm)
              (Eventually.of_forall fun θ ↦
                mul_nonneg (hL_nn θ d') (posteriorDensity_nonneg hπ_nn (hf_nn · x)))]
    rw [hrewrite (δ x), hrewrite d]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hopt x d hm)) _
  · have hm_zero : ∫ θ, π θ * f θ x ∂ν = 0 :=
      le_antisymm (not_lt.mp hm) (priorPredictiveDensity_nonneg hπ_nn (hf_nn · x))
    have hae_zero : (fun θ ↦ π θ * f θ x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun θ ↦ mul_nonneg (hπ_nn θ) (hf_nn θ x)) hx_int).mp hm_zero
    have hzero_lint : ∀ d' : E,
        ∫⁻ θ, ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ENNReal.ofReal (L θ d') ∂ν = 0 := by
      intro d'
      have hLd : Measurable fun θ ↦ L θ d' := hL_meas.comp measurable_prodMk_right
      have hm_prod : Measurable fun θ ↦
          ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ENNReal.ofReal (L θ d') :=
        ((ENNReal.measurable_ofReal.comp hπ_meas).mul
          (ENNReal.measurable_ofReal.comp hfx)).mul (ENNReal.measurable_ofReal.comp hLd)
      refine (lintegral_eq_zero_iff' hm_prod.aemeasurable).mpr ?_
      filter_upwards [hae_zero] with θ (hθ : π θ * f θ x = 0)
      change ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ENNReal.ofReal (L θ d') = 0
      rw [← ENNReal.ofReal_mul (hπ_nn θ), hθ, ENNReal.ofReal_zero, zero_mul]
    rw [hzero_lint (δ x), hzero_lint d]

end BayesEstimatorBridge

/-- Threshold $d_\gamma(x) = \inf\{k : \Pi_{\mathrm{post}}(\{\psi : r(\psi \mid x) \le k\}) \ge
\gamma\}$ for a $\gamma$-lowest posterior loss credible region. -/
noncomputable def lowestPosteriorLossThreshold (μPost : Measure E) (L : E → E → ℝ) (γ : ℝ) : ℝ :=
  sInf {k : ℝ | γ ≤ μPost.real {ψ | posteriorRisk μPost L ψ ≤ k}}

/-- Definitional unfolding of `lowestPosteriorLossThreshold`. -/
lemma lowestPosteriorLossThreshold_def (μPost : Measure E) (L : E → E → ℝ) (γ : ℝ) :
    lowestPosteriorLossThreshold μPost L γ =
      sInf {k : ℝ | γ ≤ μPost.real {ψ | posteriorRisk μPost L ψ ≤ k}} := by rfl

/-- Lowest posterior loss $\gamma$-credible region
$D_\gamma(x) = \{\psi : r(\psi \mid x) \le d_\gamma(x)\}$. -/
noncomputable def lowestPosteriorLossRegion (μPost : Measure E) (L : E → E → ℝ) (γ : ℝ) : Set E :=
  {ψ | posteriorRisk μPost L ψ ≤ lowestPosteriorLossThreshold μPost L γ}

/-- Definitional unfolding of `lowestPosteriorLossRegion`. -/
lemma lowestPosteriorLossRegion_def (μPost : Measure E) (L : E → E → ℝ) (γ : ℝ) :
    lowestPosteriorLossRegion μPost L γ =
      {ψ | posteriorRisk μPost L ψ ≤ lowestPosteriorLossThreshold μPost L γ} := by rfl

/-- Membership characterization for `lowestPosteriorLossRegion`. -/
@[simp, grind =]
lemma mem_lowestPosteriorLossRegion_iff {μPost : Measure E} {L : E → E → ℝ} {γ : ℝ} {ψ : E} :
    ψ ∈ lowestPosteriorLossRegion μPost L γ ↔
      posteriorRisk μPost L ψ ≤ lowestPosteriorLossThreshold μPost L γ := by rfl

/-- For $\gamma > 0$ and $L \ge 0$, the defining set of `lowestPosteriorLossThreshold` is bounded
below by $0$. -/
lemma lowestPosteriorLossSet_bddBelow {μPost : Measure E} {L : E → E → ℝ} {γ : ℝ}
    (hL : ∀ ψ d, 0 ≤ L ψ d) (hγ : 0 < γ) :
    BddBelow {k : ℝ | γ ≤ μPost.real {ψ | posteriorRisk μPost L ψ ≤ k}} :=
  sublevelSet_bddBelow_zero μPost (fun ψ ↦ integral_nonneg fun ζ ↦ hL ζ ψ) hγ

/-- For $\gamma < 1$ and a probability posterior, the defining set of
`lowestPosteriorLossThreshold` is nonempty. -/
lemma lowestPosteriorLossSet_nonempty_of_lt_one {μPost : Measure E} [IsProbabilityMeasure μPost]
    (L : E → E → ℝ) {γ : ℝ} (hγ : γ < 1) :
    {k : ℝ | γ ≤ μPost.real {ψ | posteriorRisk μPost L ψ ≤ k}}.Nonempty :=
  sublevelSet_nonempty_of_lt_one μPost (posteriorRisk μPost L) hγ

/-- When `posteriorRisk` is bounded above and $\gamma \le 1$, the threshold set is nonempty. -/
lemma lowestPosteriorLossSet_nonempty_of_bddAbove {μPost : Measure E} [IsProbabilityMeasure μPost]
    {L : E → E → ℝ} (hbdd : BddAbove (Set.range (posteriorRisk μPost L))) {γ : ℝ} (hγ : γ ≤ 1) :
    {k : ℝ | γ ≤ μPost.real {ψ | posteriorRisk μPost L ψ ≤ k}}.Nonempty := by
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  have huniv : {ψ : E | posteriorRisk μPost L ψ ≤ B} = Set.univ :=
    Set.eq_univ_of_forall fun ψ ↦ hB ⟨ψ, rfl⟩
  change γ ≤ μPost.real {ψ | posteriorRisk μPost L ψ ≤ B}
  rw [huniv, probReal_univ]; exact hγ

/-- Posterior coverage guarantee for `lowestPosteriorLossRegion`. -/
theorem le_measureReal_lowestPosteriorLossRegion {μPost : Measure E} [IsFiniteMeasure μPost]
    {L : E → E → ℝ} (hL_nn : ∀ ψ d, 0 ≤ L ψ d) (hrisk_meas : Measurable (posteriorRisk μPost L))
    {γ : ℝ} (hγ : 0 < γ)
    (hne : {k : ℝ | γ ≤ μPost.real {ψ | posteriorRisk μPost L ψ ≤ k}}.Nonempty) :
    γ ≤ μPost.real (lowestPosteriorLossRegion μPost L γ) :=
  le_measureReal_sInf_sublevel hrisk_meas hne (lowestPosteriorLossSet_bddBelow hL_nn hγ)

/-- Posterior coverage guarantee for `lowestPosteriorLossRegion` for all $\gamma \in (0, 1)$. -/
theorem le_measureReal_lowestPosteriorLossRegion_of_mem_Ioo {μPost : Measure E}
    [IsProbabilityMeasure μPost] {L : E → E → ℝ} (hL_nn : ∀ ψ d, 0 ≤ L ψ d)
    (hrisk_meas : Measurable (posteriorRisk μPost L)) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    γ ≤ μPost.real (lowestPosteriorLossRegion μPost L γ) :=
  le_measureReal_lowestPosteriorLossRegion hL_nn hrisk_meas hγ.1
    (lowestPosteriorLossSet_nonempty_of_lt_one L hγ.2)

end DecisionTheory

end Papers.arxiv_2406_08732
