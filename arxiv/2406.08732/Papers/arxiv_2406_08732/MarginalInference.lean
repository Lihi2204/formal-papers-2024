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

public import Papers.arxiv_2406_08732.ContinuousEstimation

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Full-Parameter Marginal Lifts and Discrete Relative Belief Prediction

Formalization of the full-parameter marginal inference reductions for $\Psi : \Theta \to E$ in
Sections 1, 3, and 4 of `arXiv:2406.08732v1` together with the joint three-level discrete
predictive relative belief framework at the end of Section 3, proved under standard Lean axioms.

## Main declarations

- **Canonical discrete marginal model (`Section 1`, lines 73–82)**: `discreteMarginalPrior`,
  `discreteMarginalSampling`, `map_densityMeasure_eq_discreteMarginalPrior`,
  `tsum_discreteMarginalPrior_eq_one`, `integral_discreteMarginalSampling_eq_one`,
  `priorPredictiveDensity_discreteMarginal_eq`, `avgRisk_samplingKernel_marginal_eq`,
  `isBayesEstimator_marginal_iff`.
- **Full-parameter discrete estimation lifts (`Theorems 1, 2, 5`)**:
  `isBayesEstimator_rbEstimator_of_marginal_finite`, `priorRisk_rbLoss_marginal_eq_sum_errorProb`,
  `isBayesEstimator_mapEstimator_of_marginal_finite`,
  `priorRisk_mapDiscreteLoss_marginal_le_rbLoss`, `isBayesEstimator_rbTruncLoss_of_marginal_le`,
  `isBayesianUnbiased_marginal_iff`, `isBayesianUnbiased_rbEstimator_of_marginal_countable`.
- **Full-parameter continuous estimation lifts (`Theorem 6`)**:
  `exists_bayesAction_discretizedRBTruncLoss_of_map`,
  `tendsto_bayesRule_discretizedRBTruncLoss_of_map`,
  `exists_uniform_schedule_tendsto_bayesRule_of_map`.
- **Connected discrete prediction (`Section 3`, lines 589–604)**: `predPriorPredictive`,
  `predPosteriorPredictive`, `predRelativeBeliefRatio`, `jointPredictiveRisk`,
  `mul_predPosteriorPredictive_eq`, `tsum_predPosteriorPredictive_eq_one`,
  `posteriorRisk_predRBLoss_le_iff`, `jointPredictiveRisk_predRBEstimator_le_of_finite`,
  `exists_bayesAction_predRBTruncLoss`, `tendsto_bayesRule_predRBTruncLoss_eq_predRB`.

## Source correspondence

- Section 1 (lines 73–82) and Section 3, Theorem 1, Theorem 2, and Theorem 5 (lines 453–588,
  1092–1151): marginal reduction from $(\Theta, \nu, \pi, f)$ along $\Psi : \Theta \to E$ to
  $(E, \nu_\Psi, \pi_\Psi, m(\cdot \mid \psi))$.
- Section 3 (lines 589–604): prior predictive $q(y)$, posterior predictive $q(y \mid x)$,
  predictive relative belief ratio $RB_Y(y \mid x)$, finite-space predictive Bayes optimality, and
  countable-space predictive limiting-Bayes convergence.
- Section 4, Theorem 6 (lines 802–822, 1153–1205): full-parameter discretized truncated loss
  convergence along $\Psi : \Theta \to E$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

/-! ### Canonical Discrete Marginal Model and Full-Parameter Risk Reduction -/

section DiscreteMarginalModel

private lemma measurable_uncurry_of_countable {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ] {g : α → β → γ}
    (hg : ∀ a, Measurable (g a)) : Measurable (Function.uncurry g) := by
  intro s hs
  have heq : Function.uncurry g ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ (g a ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hg a hs)

variable {Θ E 𝓧 : Type*} [MeasurableSpace Θ]

/-- Canonical marginal prior mass $\pi_\Psi(\psi) = \Pi(\Psi^{-1}\{\psi\})$ on a discrete space $E$
induced by $(\nu, \pi)$ along $\Psi : \Theta \to E$. -/
noncomputable def discreteMarginalPrior (ν : Measure Θ) (π : Θ → ℝ) (Ψ : Θ → E) (ψ : E) : ℝ :=
  (densityMeasure ν π).real (Ψ ⁻¹' {ψ})

/-- Definitional unfolding of `discreteMarginalPrior`. -/
lemma discreteMarginalPrior_def (ν : Measure Θ) (π : Θ → ℝ) (Ψ : Θ → E) :
    discreteMarginalPrior ν π Ψ = fun ψ ↦ (densityMeasure ν π).real (Ψ ⁻¹' {ψ}) := by rfl

/-- Evaluation of `discreteMarginalPrior` at $\psi$. -/
@[simp, grind =]
lemma discreteMarginalPrior_apply (ν : Measure Θ) (π : Θ → ℝ) (Ψ : Θ → E) (ψ : E) :
    discreteMarginalPrior ν π Ψ ψ = (densityMeasure ν π).real (Ψ ⁻¹' {ψ}) := by rfl

/-- Nonnegativity of `discreteMarginalPrior`. -/
lemma discreteMarginalPrior_nonneg (ν : Measure Θ) (π : Θ → ℝ) (Ψ : Θ → E) (ψ : E) :
    0 ≤ discreteMarginalPrior ν π Ψ ψ := measureReal_nonneg

/-- Canonical conditional prior predictive density
$m(x \mid \psi) = \frac{1}{\pi_\Psi(\psi)} \int_{\Psi^{-1}\{\psi\}} \pi(\theta) f(\theta, x)\,
\nu(\mathrm{d}\theta)$ on a discrete space $E$. -/
noncomputable def discreteMarginalSampling (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ)
    (Ψ : Θ → E) (ψ : E) (x : 𝓧) : ℝ :=
  (∫ θ in Ψ ⁻¹' {ψ}, π θ * f θ x ∂ν) / discreteMarginalPrior ν π Ψ ψ

/-- Definitional unfolding of `discreteMarginalSampling`. -/
lemma discreteMarginalSampling_def (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) (Ψ : Θ → E) :
    discreteMarginalSampling ν π f Ψ =
      fun ψ x ↦ (∫ θ in Ψ ⁻¹' {ψ}, π θ * f θ x ∂ν) / discreteMarginalPrior ν π Ψ ψ := by rfl

/-- Evaluation of `discreteMarginalSampling` at $(\psi, x)$. -/
@[simp, grind =]
lemma discreteMarginalSampling_apply (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝓧 → ℝ) (Ψ : Θ → E)
    (ψ : E) (x : 𝓧) :
    discreteMarginalSampling ν π f Ψ ψ x =
      (∫ θ in Ψ ⁻¹' {ψ}, π θ * f θ x ∂ν) / discreteMarginalPrior ν π Ψ ψ := by rfl

/-- Nonnegativity of `discreteMarginalSampling` when $\pi \ge 0$ and $f \ge 0$. -/
lemma discreteMarginalSampling_nonneg {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hf : ∀ θ x, 0 ≤ f θ x) (Ψ : Θ → E) (ψ : E) (x : 𝓧) :
    0 ≤ discreteMarginalSampling ν π f Ψ ψ x :=
  div_nonneg (integral_nonneg fun θ ↦ mul_nonneg (hπ θ) (hf θ x)) measureReal_nonneg

variable [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

/-- Pushing `densityMeasure ν π` forward along $\Psi : \Theta \to E$ onto a countable discrete
space yields `densityMeasure Measure.count (discreteMarginalPrior ν π Ψ)`. -/
theorem map_densityMeasure_eq_discreteMarginalPrior {ν : Measure Θ} {π : Θ → ℝ}
    [IsFiniteMeasure (densityMeasure ν π)] {Ψ : Θ → E} (hΨ : Measurable Ψ) :
    (densityMeasure ν π).map Ψ = densityMeasure Measure.count (discreteMarginalPrior ν π Ψ) := by
  refine Measure.ext_of_singleton fun ψ ↦ ?_
  rw [Measure.map_apply hΨ (measurableSet_singleton ψ), densityMeasure_count_singleton,
    discreteMarginalPrior_apply, ofReal_measureReal]

/-- Under a probability prior `densityMeasure ν π`, `discreteMarginalPrior ν π Ψ` sums to $1$. -/
theorem tsum_discreteMarginalPrior_eq_one {ν : Measure Θ} {π : Θ → ℝ}
    [IsProbabilityMeasure (densityMeasure ν π)] {Ψ : Θ → E} (hΨ : Measurable Ψ) :
    ∑' ψ : E, discreteMarginalPrior ν π Ψ ψ = 1 := by
  have _ : IsProbabilityMeasure ((densityMeasure ν π).map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  have hmap := map_densityMeasure_eq_discreteMarginalPrior (ν := ν) (π := π) hΨ
  have huniv : densityMeasure Measure.count (discreteMarginalPrior ν π Ψ) Set.univ = 1 := by
    rw [← hmap]; exact measure_univ
  rw [densityMeasure_apply _ _ MeasurableSet.univ, setLIntegral_univ, lintegral_countable'] at huniv
  simp_rw [Measure.count_singleton, mul_one] at huniv
  have hsum : Summable (discreteMarginalPrior ν π Ψ) :=
    (ENNReal.summable_toReal (huniv ▸ ENNReal.one_ne_top)).congr fun ψ ↦
      ENNReal.toReal_ofReal (discreteMarginalPrior_nonneg ν π Ψ ψ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (discreteMarginalPrior_nonneg ν π Ψ) hsum] at huniv
  have htr := congrArg ENNReal.toReal huniv
  rwa [ENNReal.toReal_ofReal (tsum_nonneg (discreteMarginalPrior_nonneg ν π Ψ)),
    ENNReal.toReal_one] at htr

variable [MeasurableSpace 𝓧]

/-- Joint measurability of `discreteMarginalSampling` on $E \times \mathcal{X}$. -/
lemma measurable_uncurry_discreteMarginalSampling {ν : Measure Θ} [SFinite ν]
    {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    (Ψ : Θ → E) : Measurable (Function.uncurry (discreteMarginalSampling ν π f Ψ)) := by
  refine measurable_uncurry_of_countable fun ψ ↦ ?_
  have heq : discreteMarginalSampling ν π f Ψ ψ =
      fun x ↦ priorPredictiveDensity (ν.restrict (Ψ ⁻¹' {ψ})) π f x /
        discreteMarginalPrior ν π Ψ ψ := by
    ext x; rw [discreteMarginalSampling_apply, priorPredictiveDensity_apply]
  rw [heq]
  exact (measurable_priorPredictiveDensity (ν := ν.restrict (Ψ ⁻¹' {ψ}))
    hπ_meas hπ_nn hf_meas hf_nn).div_const _

omit [Countable E] in
/-- When $\pi_\Psi(\psi) > 0$ and each $f(\theta, \cdot)$ integrates to $1$, the conditional
prior predictive density `discreteMarginalSampling ν π f Ψ ψ` integrates to $1$. -/
theorem integral_discreteMarginalSampling_eq_one {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} [IsFiniteMeasure (densityMeasure ν π)]
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E} (hΨ : Measurable Ψ) {ψ : E}
    (hpos : 0 < discreteMarginalPrior ν π Ψ ψ) :
    ∫ x, discreteMarginalSampling ν π f Ψ ψ x ∂μ = 1 := by
  let c := discreteMarginalPrior ν π Ψ ψ
  let νψ := ν.restrict (Ψ ⁻¹' {ψ})
  have hS : MeasurableSet (Ψ ⁻¹' {ψ}) := hΨ (measurableSet_singleton ψ)
  have hlint_lt : ∫⁻ θ, ENNReal.ofReal (π θ) ∂νψ < ⊤ := by
    rw [← densityMeasure_apply ν π hS]; exact measure_lt_top _ _
  have hπ_int_S : Integrable π νψ := ⟨hπ_meas.aestronglyMeasurable, by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hπ_nn _)] using hlint_lt⟩
  have hc_eq : ∫ θ, π θ ∂νψ = c :=
    (densityMeasure_real_apply hS (Eventually.of_forall hπ_nn) hπ_int_S).symm
  let π' : Θ → ℝ := fun θ ↦ π θ / c
  have hπ'_int : ∫ θ, π' θ ∂νψ = 1 := by
    simp only [π']; rw [integral_div, hc_eq, div_self hpos.ne']
  have h1 := integral_priorPredictiveDensity_eq_one (ν := νψ) (hπ_meas.div_const c)
    (fun θ ↦ div_nonneg (hπ_nn θ) hpos.le) hπ'_int hf_meas hf_nn hf_int
  have heq : priorPredictiveDensity νψ π' f = discreteMarginalSampling ν π f Ψ ψ := by
    ext x; rw [priorPredictiveDensity_apply, discreteMarginalSampling_apply]
    simp only [π', div_mul_eq_mul_div, integral_div, νψ, c]
  rwa [heq] at h1

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [MeasurableSpace 𝓧] in
/-- Pointwise Lebesgue-integral fiber identity for `(discreteMarginalPrior,
discreteMarginalSampling)` when $\pi_\Psi > 0$ and $\theta \mapsto \pi(\theta) f(\theta, x)$ is
$\nu$-integrable. -/
lemma lintegral_fiber_eq_discreteMarginal {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hf_nn : ∀ θ x, 0 ≤ f θ x) {Ψ : Θ → E}
    (hpos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ) {x : 𝓧}
    (hx_int : Integrable (fun θ ↦ π θ * f θ x) ν) (ψ : E) :
    ∫⁻ θ in Ψ ⁻¹' {ψ}, ENNReal.ofReal (π θ * f θ x) ∂ν =
      ENNReal.ofReal (discreteMarginalPrior ν π Ψ ψ * discreteMarginalSampling ν π f Ψ ψ x) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hx_int.integrableOn
    (Eventually.of_forall fun θ ↦ mul_nonneg (hπ_nn θ) (hf_nn θ x)),
    discreteMarginalSampling_apply, mul_div_cancel₀ _ (hpos ψ).ne']

omit [MeasurableSpace 𝓧] in
/-- Prior predictive density coincidence between the full model $(\nu, \pi, f)$ and the discrete
marginal model when $\pi_\Psi > 0$ and $\theta \mapsto \pi(\theta) f(\theta, x)$ is integrable. -/
theorem priorPredictiveDensity_discreteMarginal_eq {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hf_nn : ∀ θ x, 0 ≤ f θ x) {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (hpos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ) {x : 𝓧}
    (hx_int : Integrable (fun θ ↦ π θ * f θ x) ν) :
    priorPredictiveDensity Measure.count (discreteMarginalPrior ν π Ψ)
      (discreteMarginalSampling ν π f Ψ) x = priorPredictiveDensity ν π f x := by
  have hmeas_part : ∀ ψ : E, MeasurableSet (Ψ ⁻¹' {ψ}) := fun ψ ↦ hΨ (measurableSet_singleton ψ)
  have hdisj : Pairwise (Function.onFun Disjoint fun ψ : E ↦ Ψ ⁻¹' {ψ}) :=
    fun ψ₁ ψ₂ hne ↦ Set.disjoint_left.mpr fun θ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hunion : (⋃ ψ : E, Ψ ⁻¹' {ψ}) = Set.univ := by ext θ; simp
  have hterm : ∀ ψ : E, discreteMarginalPrior ν π Ψ ψ * discreteMarginalSampling ν π f Ψ ψ x =
      ∫ θ in Ψ ⁻¹' {ψ}, π θ * f θ x ∂ν :=
    fun ψ ↦ mul_div_cancel₀ _ (hpos ψ).ne'
  have hsum_enn : ∑' ψ : E,
      ENNReal.ofReal (discreteMarginalPrior ν π Ψ ψ * discreteMarginalSampling ν π f Ψ ψ x) < ⊤ :=
    by
      simp_rw [← lintegral_fiber_eq_discreteMarginal hπ_nn hf_nn hpos hx_int]
      rw [← lintegral_iUnion hmeas_part hdisj, hunion, Measure.restrict_univ]
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (mul_nonneg (hπ_nn _) (hf_nn _ x))] using
        hx_int.hasFiniteIntegral
  have hsum : Summable (fun ψ : E ↦
      discreteMarginalPrior ν π Ψ ψ * discreteMarginalSampling ν π f Ψ ψ x) :=
    (ENNReal.summable_toReal hsum_enn.ne).congr fun ψ ↦
      ENNReal.toReal_ofReal (mul_nonneg (discreteMarginalPrior_nonneg _ _ _ _)
        (discreteMarginalSampling_nonneg hπ_nn hf_nn _ _ _))
  have hint_count : Integrable (fun ψ : E ↦
      discreteMarginalPrior ν π Ψ ψ * discreteMarginalSampling ν π f Ψ ψ x) Measure.count := by
    rw [integrable_count_iff]
    exact hsum.congr fun ψ ↦ (Real.norm_of_nonneg
      (mul_nonneg (discreteMarginalPrior_nonneg _ _ _ _)
        (discreteMarginalSampling_nonneg hπ_nn hf_nn _ _ _))).symm
  rw [priorPredictiveDensity_apply, integral_countable hint_count]
  simp_rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
    hterm]
  rw [← integral_iUnion hmeas_part hdisj hx_int.integrableOn, hunion, setIntegral_univ,
    priorPredictiveDensity_apply]

/-- Full-parameter risk reduction: for any loss $L : E \to E \to \mathbb{R}$ and any s-finite
decision kernel $\kappa : \mathrm{Kernel}\,\mathcal{X}\,E$, the Bayes average risk on
$(\Theta, \nu, \pi, f)$ under $(\theta, d) \mapsto L(\Psi(\theta), d)$ equals the average risk on
the discrete marginal model $(E, \mathrm{Measure.count}, \pi_\Psi, m(\cdot \mid \psi))$. -/
theorem avgRisk_samplingKernel_marginal_eq {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {Ψ : Θ → E} (hΨ : Measurable Ψ) {πΨ : E → ℝ} (hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmarg : ∀ᵐ x ∂μ, ∀ ψ : E,
      ∫⁻ θ in Ψ ⁻¹' {ψ}, ENNReal.ofReal (π θ * f θ x) ∂ν = ENNReal.ofReal (πΨ ψ * mCond ψ x))
    (L : E → E → ℝ) (κ : Kernel 𝓧 E) [IsSFiniteKernel κ] :
    avgRisk (fun θ d ↦ ENNReal.ofReal (L (Ψ θ) d)) (samplingKernel μ f hf_meas) κ
        (densityMeasure ν π) =
      avgRisk (fun ψ d ↦ ENNReal.ofReal (L ψ d)) (samplingKernel μ mCond hmCond_meas) κ
        (densityMeasure Measure.count πΨ) := by
  have hL_meas : Measurable (Function.uncurry fun ψ d : E ↦ ENNReal.ofReal (L ψ d)) :=
    Measurable.of_discrete
  have hLΘ_meas : Measurable (Function.uncurry fun (θ : Θ) (d : E) ↦ ENNReal.ofReal (L (Ψ θ) d)) :=
    hL_meas.comp (hΨ.prodMap measurable_id)
  rw [avgRisk_samplingKernel_eq hπ_meas hf_meas hLΘ_meas κ,
    avgRisk_samplingKernel_eq Measurable.of_discrete hmCond_meas hL_meas κ]
  have hmeas_part : ∀ ψ : E, MeasurableSet (Ψ ⁻¹' {ψ}) := fun ψ ↦ hΨ (measurableSet_singleton ψ)
  have hdisj : Pairwise (Function.onFun Disjoint fun ψ : E ↦ Ψ ⁻¹' {ψ}) :=
    fun ψ₁ ψ₂ hne ↦ Set.disjoint_left.mpr fun θ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hunion : (⋃ ψ : E, Ψ ⁻¹' {ψ}) = Set.univ := by ext θ; simp
  refine lintegral_congr_ae ?_
  filter_upwards [hmarg] with x hx
  congr with d
  have hpx_meas : Measurable (fun θ ↦ ENNReal.ofReal (π θ * f θ x)) :=
    ENNReal.measurable_ofReal.comp (hπ_meas.mul (hf_meas.comp measurable_prodMk_right))
  rw [← Measure.restrict_univ (μ := ν), ← hunion,
    lintegral_iUnion hmeas_part hdisj _, lintegral_countable']
  refine tsum_congr fun ψ ↦ ?_
  have h_on : ∀ θ ∈ Ψ ⁻¹' {ψ},
      ENNReal.ofReal (π θ) * ENNReal.ofReal (f θ x) * ENNReal.ofReal (L (Ψ θ) d) =
        ENNReal.ofReal (π θ * f θ x) * ENNReal.ofReal (L ψ d) := fun θ hθ ↦ by
    change Ψ θ = ψ at hθ; rw [hθ, ENNReal.ofReal_mul (hπ_nn θ)]
  rw [setLIntegral_congr_fun (hmeas_part ψ) h_on,
    lintegral_mul_const _ hpx_meas, hx ψ, ENNReal.ofReal_mul (hπΨ_nn ψ),
    Measure.count_singleton, mul_one]

/-- Equivalence of `IsBayesEstimator` between the full parameter model $(\Theta, \nu, \pi, f)$ and
the discrete marginal model $(E, \mathrm{Measure.count}, \pi_\Psi, m(\cdot \mid \psi))$. -/
theorem isBayesEstimator_marginal_iff {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {Ψ : Θ → E} (hΨ : Measurable Ψ) {πΨ : E → ℝ} (hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmarg : ∀ᵐ x ∂μ, ∀ ψ : E,
      ∫⁻ θ in Ψ ⁻¹' {ψ}, ENNReal.ofReal (π θ * f θ x) ∂ν = ENNReal.ofReal (πΨ ψ * mCond ψ x))
    (L : E → E → ℝ) (κ : Kernel 𝓧 E) [IsSFiniteKernel κ] :
    IsBayesEstimator (fun θ d ↦ ENNReal.ofReal (L (Ψ θ) d)) (samplingKernel μ f hf_meas) κ
        (densityMeasure ν π) ↔
      IsBayesEstimator (fun ψ d ↦ ENNReal.ofReal (L ψ d)) (samplingKernel μ mCond hmCond_meas) κ
        (densityMeasure Measure.count πΨ) := by
  have havg : ∀ κ' : Kernel 𝓧 E, [IsSFiniteKernel κ'] →
      avgRisk (fun θ d ↦ ENNReal.ofReal (L (Ψ θ) d)) (samplingKernel μ f hf_meas) κ'
          (densityMeasure ν π) =
        avgRisk (fun ψ d ↦ ENNReal.ofReal (L ψ d)) (samplingKernel μ mCond hmCond_meas) κ'
          (densityMeasure Measure.count πΨ) :=
    fun κ' _ ↦ avgRisk_samplingKernel_marginal_eq hπ_meas hπ_nn hf_meas hΨ hπΨ_nn
      hmCond_meas hmarg L κ'
  have hbr : bayesRisk (fun θ d ↦ ENNReal.ofReal (L (Ψ θ) d)) (samplingKernel μ f hf_meas)
        (densityMeasure ν π) =
      bayesRisk (fun ψ d ↦ ENNReal.ofReal (L ψ d)) (samplingKernel μ mCond hmCond_meas)
        (densityMeasure Measure.count πΨ) :=
    le_antisymm
      (le_iInf₂ fun κ' hκ' ↦ by
        have _ := hκ'; exact (@havg κ' inferInstance).symm ▸ bayesRisk_le_avgRisk _ _ _ _)
      (le_iInf₂ fun κ' hκ' ↦ by
        have _ := hκ'; exact (@havg κ' inferInstance) ▸ bayesRisk_le_avgRisk _ _ _ _)
  simp only [IsBayesEstimator, havg κ, hbr]

end DiscreteMarginalModel

/-! ### Full-Parameter Lifts of Discrete Estimation Theorems (Theorems 1, 2, and 5) -/

section FullParameterDiscreteTheorems

variable {Θ E 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace 𝓧]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem ae_lintegral_fiber_eq_discreteMarginal {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int : ∫ θ, π θ ∂ν = 1) {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E}
    (hπΨ_pos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ) :
    ∀ᵐ x ∂μ, ∀ ψ : E, ∫⁻ θ in Ψ ⁻¹' {ψ}, ENNReal.ofReal (π θ * f θ x) ∂ν =
      ENNReal.ofReal (discreteMarginalPrior ν π Ψ ψ * discreteMarginalSampling ν π f Ψ ψ x) := by
  filter_upwards [ae_integrable_mul_sampling hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int] with x hx
  exact lintegral_fiber_eq_discreteMarginal hπ_nn hf_nn hπΨ_pos hx

/-- Full-parameter finite-range relative belief Bayes optimality (`rbLoss Ψ πΨ` on general $\Theta$
with finite $E = \Psi(\Theta)$). -/
theorem isBayesEstimator_rbEstimator_of_marginal_finite [Finite E] {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int : ∫ θ, π θ ∂ν = 1) {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (hπΨ_pos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ) {ψRB : 𝓧 → E}
    (hψRB_meas : Measurable ψRB)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (discreteMarginalPrior ν π Ψ)
        (discreteMarginalSampling ν π f Ψ) x →
      IsRelativeBeliefEstimate (discreteMarginalPrior ν π Ψ)
        (fun ψ ↦ posteriorDensity Measure.count (discreteMarginalPrior ν π Ψ)
          (discreteMarginalSampling ν π f Ψ) ψ x) (ψRB x)) :
    IsBayesEstimator (fun θ d ↦ ENNReal.ofReal (rbLoss Ψ (discreteMarginalPrior ν π Ψ) θ d))
      (samplingKernel μ f hf_meas) (Kernel.deterministic ψRB hψRB_meas)
      (densityMeasure ν π) := by
  have _ : Countable E := Finite.to_countable
  have hmCond_meas := measurable_uncurry_discreteMarginalSampling (ν := ν)
    hπ_meas hπ_nn hf_meas hf_nn Ψ
  have hloss_eq : (fun θ d ↦ ENNReal.ofReal (rbLoss Ψ (discreteMarginalPrior ν π Ψ) θ d)) =
      fun θ d ↦ ENNReal.ofReal (rbLoss id (discreteMarginalPrior ν π Ψ) (Ψ θ) d) := by
    ext θ d; classical simp [rbLoss_apply]
  rw [hloss_eq, isBayesEstimator_marginal_iff hπ_meas hπ_nn hf_meas hΨ
    (discreteMarginalPrior_nonneg ν π Ψ) hmCond_meas
    (ae_lintegral_fiber_eq_discreteMarginal hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int hπΨ_pos)]
  exact isBayesEstimator_rbEstimator_of_finite hπΨ_pos hmCond_meas
    (discreteMarginalSampling_nonneg hπ_nn hf_nn Ψ) hψRB_meas hRB

/-- Full-parameter finite-range prior risk formula for `rbLoss Ψ πΨ` as the unweighted sum of
marginal conditional misclassification probabilities. -/
theorem priorRisk_rbLoss_marginal_eq_sum_errorProb [Finite E] [Countable E]
    {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int : ∫ θ, π θ ∂ν = 1) {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (hπΨ_pos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ) {δ : 𝓧 → E} (hδ : Measurable δ) :
    avgRisk (fun θ d ↦ ENNReal.ofReal (rbLoss Ψ (discreteMarginalPrior ν π Ψ) θ d))
        (samplingKernel μ f hf_meas) (Kernel.deterministic δ hδ) (densityMeasure ν π) =
      ∑' ψ : E, samplingKernel μ (discreteMarginalSampling ν π f Ψ)
        (measurable_uncurry_discreteMarginalSampling (ν := ν) hπ_meas hπ_nn hf_meas hf_nn Ψ)
        ψ {x | δ x ≠ ψ} := by
  let hmCond := measurable_uncurry_discreteMarginalSampling (ν := ν) hπ_meas hπ_nn hf_meas hf_nn Ψ
  have hloss_eq : (fun θ d ↦ ENNReal.ofReal (rbLoss Ψ (discreteMarginalPrior ν π Ψ) θ d)) =
      fun θ d ↦ ENNReal.ofReal (rbLoss id (discreteMarginalPrior ν π Ψ) (Ψ θ) d) := by
    ext θ d; classical simp [rbLoss_apply]
  rw [hloss_eq, avgRisk_samplingKernel_marginal_eq hπ_meas hπ_nn hf_meas hΨ
    (discreteMarginalPrior_nonneg ν π Ψ) hmCond
    (ae_lintegral_fiber_eq_discreteMarginal hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int hπΨ_pos)]
  exact priorRisk_rbLoss_eq_sum_errorProb hπΨ_pos hmCond hδ

/-- Full-parameter finite-range MAP Bayes optimality (`mapDiscreteLoss Ψ` on general $\Theta$). -/
theorem isBayesEstimator_mapEstimator_of_marginal_finite [Finite E] {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int : ∫ θ, π θ ∂ν = 1) {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (hπΨ_pos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ)
    {ψMAP : 𝓧 → E} (hψMAP_meas : Measurable ψMAP)
    (hMAP : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (discreteMarginalPrior ν π Ψ)
        (discreteMarginalSampling ν π f Ψ) x →
      IsMAPEstimate (fun ψ ↦ posteriorDensity Measure.count (discreteMarginalPrior ν π Ψ)
        (discreteMarginalSampling ν π f Ψ) ψ x) (ψMAP x)) :
    IsBayesEstimator (fun θ d ↦ ENNReal.ofReal (mapDiscreteLoss Ψ θ d))
      (samplingKernel μ f hf_meas) (Kernel.deterministic ψMAP hψMAP_meas)
      (densityMeasure ν π) := by
  have _ : Countable E := Finite.to_countable
  have hmCond_meas := measurable_uncurry_discreteMarginalSampling (ν := ν)
    hπ_meas hπ_nn hf_meas hf_nn Ψ
  have hloss_eq : (fun θ d ↦ ENNReal.ofReal (mapDiscreteLoss Ψ θ d)) =
      fun θ d ↦ ENNReal.ofReal (mapDiscreteLoss id (Ψ θ) d) := by
    ext θ d; classical simp [mapDiscreteLoss_apply]
  rw [hloss_eq, isBayesEstimator_marginal_iff hπ_meas hπ_nn hf_meas hΨ
    (discreteMarginalPrior_nonneg ν π Ψ) hmCond_meas
    (ae_lintegral_fiber_eq_discreteMarginal hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int hπΨ_pos)]
  exact isBayesEstimator_mapEstimator_of_finite hπΨ_pos hmCond_meas
    (discreteMarginalSampling_nonneg hπ_nn hf_nn Ψ) hψMAP_meas hMAP

omit [MeasurableSingletonClass E] in
/-- Full-parameter prior risk comparison between `mapDiscreteLoss Ψ` and `rbLoss Ψ πΨ`. -/
theorem priorRisk_mapDiscreteLoss_marginal_le_rbLoss {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} {π : Θ → ℝ} {Ψ : Θ → E} {πΨ : E → ℝ}
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_le : ∀ ψ, πΨ ψ ≤ 1)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) {δ : 𝓧 → E} (hδ : Measurable δ) :
    avgRisk (fun θ d ↦ ENNReal.ofReal (mapDiscreteLoss Ψ θ d))
        (samplingKernel μ f hf_meas) (Kernel.deterministic δ hδ) (densityMeasure ν π) ≤
      avgRisk (fun θ d ↦ ENNReal.ofReal (rbLoss Ψ πΨ θ d))
        (samplingKernel μ f hf_meas) (Kernel.deterministic δ hδ) (densityMeasure ν π) :=
  avgRisk_mono fun θ d ↦ ENNReal.ofReal_le_ofReal (mapDiscreteLoss_le_rbLoss hπΨ_pos hπΨ_le θ d)

/-- Full-parameter countable-range truncated Bayes optimality (`rbTruncLoss η Ψ πΨ`). -/
theorem isBayesEstimator_rbTruncLoss_of_marginal_le [Countable E] {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int : ∫ θ, π θ ∂ν = 1) {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (hπΨ_pos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ)
    {ψRB : 𝓧 → E} (hψRB_meas : Measurable ψRB)
    (huniq : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (discreteMarginalPrior ν π Ψ)
        (discreteMarginalSampling ν π f Ψ) x →
      IsUniqueRelativeBeliefEstimate (discreteMarginalPrior ν π Ψ)
        (fun ψ ↦ posteriorDensity Measure.count (discreteMarginalPrior ν π Ψ)
          (discreteMarginalSampling ν π f Ψ) ψ x) (ψRB x))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (discreteMarginalPrior ν π Ψ)
        (discreteMarginalSampling ν π f Ψ) x → η ≤ discreteMarginalPrior ν π Ψ (ψRB x)) :
    IsBayesEstimator (fun θ d ↦ ENNReal.ofReal (rbTruncLoss η Ψ (discreteMarginalPrior ν π Ψ) θ d))
      (samplingKernel μ f hf_meas) (Kernel.deterministic ψRB hψRB_meas)
      (densityMeasure ν π) := by
  have _ : IsProbabilityMeasure (densityMeasure ν π) := isProbabilityMeasure_densityMeasure hπ_nn
    hπ_int
  have hmCond_meas := measurable_uncurry_discreteMarginalSampling (ν := ν)
    hπ_meas hπ_nn hf_meas hf_nn Ψ
  have hloss_eq :
      (fun θ d ↦ ENNReal.ofReal (rbTruncLoss η Ψ (discreteMarginalPrior ν π Ψ) θ d)) =
      fun θ d ↦ ENNReal.ofReal (rbTruncLoss η id (discreteMarginalPrior ν π Ψ) (Ψ θ) d) := by
    ext θ d; classical simp [rbTruncLoss_apply]
  rw [hloss_eq, isBayesEstimator_marginal_iff hπ_meas hπ_nn hf_meas hΨ
    (discreteMarginalPrior_nonneg ν π Ψ) hmCond_meas
    (ae_lintegral_fiber_eq_discreteMarginal hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int hπΨ_pos)]
  exact isBayesEstimator_rbTruncLoss_of_le hπΨ_pos (tsum_discreteMarginalPrior_eq_one hΨ)
    hmCond_meas (discreteMarginalSampling_nonneg hπ_nn hf_nn Ψ)
    (fun ψ ↦ integral_discreteMarginalSampling_eq_one hπ_meas hπ_nn hf_meas hf_nn hf_int hΨ
      (hπΨ_pos ψ)) hψRB_meas huniq hη_pos hη_le

/-- Equivalence of `IsBayesianUnbiased` under `weightedZeroOneLoss Ψ h` on $(\Theta, \nu, \pi, f)$
and `weightedZeroOneLoss id h` on the discrete marginal model. -/
theorem isBayesianUnbiased_marginal_iff [Countable E] {μ : Measure 𝓧} [SFinite μ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int : ∫ θ, π θ ∂ν = 1) {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (hπΨ_pos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ)
    {h : E → ℝ} (hh_nn : ∀ ψ, 0 ≤ h ψ) {δ : 𝓧 → E} (hδ : Measurable δ) :
    IsBayesianUnbiased (densityMeasure ν π) (samplingKernel μ f hf_meas)
        (weightedZeroOneLoss Ψ h) δ ↔
      IsBayesianUnbiased (densityMeasure Measure.count (discreteMarginalPrior ν π Ψ))
        (samplingKernel μ (discreteMarginalSampling ν π f Ψ)
          (measurable_uncurry_discreteMarginalSampling (ν := ν) hπ_meas hπ_nn hf_meas hf_nn Ψ))
        (weightedZeroOneLoss id h) δ := by
  classical
  let hmCond := measurable_uncurry_discreteMarginalSampling (ν := ν) hπ_meas hπ_nn hf_meas hf_nn Ψ
  let πΨ := discreteMarginalPrior ν π Ψ
  let mCond := discreteMarginalSampling ν π f Ψ
  let prior0 := densityMeasure ν π
  let priorΨ := densityMeasure Measure.count πΨ
  let F := samplingKernel μ f hf_meas
  let FΨ := samplingKernel μ mCond hmCond
  have _ : IsProbabilityMeasure prior0 := isProbabilityMeasure_densityMeasure hπ_nn hπ_int
  have hmap : prior0.map Ψ = priorΨ := map_densityMeasure_eq_discreteMarginalPrior hΨ
  have hF_prob : ∀ θ, IsProbabilityMeasure (F θ) := fun θ ↦ by
    rw [show F θ = samplingKernel μ f hf_meas θ from rfl, samplingKernel_apply]
    exact isProbabilityMeasure_densityMeasure (hf_nn θ) (hf_int θ)
  have hFΨ_prob : ∀ ψ, IsProbabilityMeasure (FΨ ψ) := fun ψ ↦ by
    rw [show FΨ ψ = samplingKernel μ mCond hmCond ψ from rfl, samplingKernel_apply]
    exact isProbabilityMeasure_densityMeasure
      (discreteMarginalSampling_nonneg hπ_nn hf_nn Ψ ψ)
      (integral_discreteMarginalSampling_eq_one hπ_meas hπ_nn hf_meas hf_nn hf_int hΨ (hπΨ_pos ψ))
  have h_inner_F : ∀ (ψ' : E) (θ : Θ),
      ∫ x, weightedZeroOneLoss id h ψ' (δ x) ∂(F θ) =
        h ψ' * (F θ).real {x | δ x ≠ ψ'} := fun ψ' θ ↦ by
    have _ := hF_prob θ
    have hS : MeasurableSet {x : 𝓧 | δ x ≠ ψ'} := hδ (measurableSet_singleton ψ').compl
    have heq : (fun x ↦ weightedZeroOneLoss id h ψ' (δ x)) =
        {x : 𝓧 | δ x ≠ ψ'}.indicator (fun _ ↦ h ψ') := by
      ext x; by_cases hx : δ x = ψ' <;> simp [weightedZeroOneLoss_apply, hx, Ne.symm]
    rw [heq, integral_indicator_const _ hS, smul_eq_mul, mul_comm]
  have h_inner_FΨ : ∀ (ψ' ψ : E),
      ∫ x, weightedZeroOneLoss id h ψ' (δ x) ∂(FΨ ψ) =
        h ψ' * (FΨ ψ).real {x | δ x ≠ ψ'} := fun ψ' ψ ↦ by
    have _ := hFΨ_prob ψ
    have hS : MeasurableSet {x : 𝓧 | δ x ≠ ψ'} := hδ (measurableSet_singleton ψ').compl
    have heq : (fun x ↦ weightedZeroOneLoss id h ψ' (δ x)) =
        {x : 𝓧 | δ x ≠ ψ'}.indicator (fun _ ↦ h ψ') := by
      ext x; by_cases hx : δ x = ψ' <;> simp [weightedZeroOneLoss_apply, hx, Ne.symm]
    rw [heq, integral_indicator_const _ hS, smul_eq_mul, mul_comm]
  have h_fiber : ∀ {S : Set 𝓧}, MeasurableSet S → ∀ ψ : E,
      ∫⁻ θ in Ψ ⁻¹' {ψ}, F θ S ∂prior0 = ENNReal.ofReal (πΨ ψ) * FΨ ψ S := fun {S} hS ψ ↦ by
    have hA : MeasurableSet (Ψ ⁻¹' {ψ}) := hΨ (measurableSet_singleton ψ)
    have hFS_meas : Measurable (fun θ ↦ F θ S) := F.measurable_coe hS
    have hrest : prior0.restrict (Ψ ⁻¹' {ψ}) = densityMeasure (ν.restrict (Ψ ⁻¹' {ψ})) π := by
      simp only [prior0, densityMeasure_def, restrict_withDensity hA]
    rw [hrest, lintegral_densityMeasure hπ_meas hFS_meas]
    have hstep : ∀ θ, ENNReal.ofReal (π θ) * F θ S =
        ∫⁻ x in S, ENNReal.ofReal (π θ * f θ x) ∂μ := fun θ ↦ by
      have hfx : Measurable (fun x ↦ ENNReal.ofReal (f θ x)) :=
        ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_prodMk_left)
      rw [show F θ = samplingKernel μ f hf_meas θ from rfl, samplingKernel_apply,
        densityMeasure_apply _ _ hS, ← lintegral_const_mul _ hfx]
      exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hπ_nn θ)).symm
    simp_rw [hstep]
    have hj : Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (π θ * f θ x)) :=
      ENNReal.measurable_ofReal.comp ((hπ_meas.comp measurable_fst).mul hf_meas)
    rw [lintegral_lintegral_swap hj.aemeasurable]
    have hae : ∀ᵐ x ∂μ.restrict S, ∫⁻ θ in Ψ ⁻¹' {ψ}, ENNReal.ofReal (π θ * f θ x) ∂ν =
        ENNReal.ofReal (πΨ ψ) * ENNReal.ofReal (mCond ψ x) := by
      filter_upwards [ae_restrict_of_ae
        (ae_integrable_mul_sampling hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int)] with x hx
      rw [lintegral_fiber_eq_discreteMarginal hπ_nn hf_nn hπΨ_pos hx ψ,
        ENNReal.ofReal_mul (discreteMarginalPrior_nonneg ν π Ψ ψ)]
    have hmx : Measurable (fun x ↦ ENNReal.ofReal (mCond ψ x)) :=
      ENNReal.measurable_ofReal.comp (hmCond.comp measurable_prodMk_left)
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hmx,
      ← densityMeasure_apply μ (mCond ψ) hS,
      ← show FΨ ψ = samplingKernel μ mCond hmCond ψ from rfl, samplingKernel_apply,
      densityMeasure_apply μ (mCond ψ) hS]
  have hmeas_part : ∀ ψ : E, MeasurableSet (Ψ ⁻¹' {ψ}) := fun ψ ↦ hΨ (measurableSet_singleton ψ)
  have hdisj : Pairwise (Function.onFun Disjoint fun ψ : E ↦ Ψ ⁻¹' {ψ}) :=
    fun ψ₁ ψ₂ hne ↦ Set.disjoint_left.mpr fun θ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hunion : (⋃ ψ : E, Ψ ⁻¹' {ψ}) = Set.univ := by ext θ; simp
  have h_lhs : (∫ θ, ∫ x, weightedZeroOneLoss Ψ h θ (δ x) ∂(F θ) ∂prior0) =
      ∫ ψ, ∫ x, weightedZeroOneLoss id h ψ (δ x) ∂(FΨ ψ) ∂priorΨ := by
    have heq1 : (fun θ ↦ ∫ x, weightedZeroOneLoss Ψ h θ (δ x) ∂(F θ)) =
        fun θ ↦ h (Ψ θ) * (F θ).real {x | δ x ≠ Ψ θ} := by
      ext θ
      have hw : weightedZeroOneLoss Ψ h θ = weightedZeroOneLoss id h (Ψ θ) := by
        ext d; simp [weightedZeroOneLoss_apply]
      rw [hw, h_inner_F]
    have heq2 : (fun ψ ↦ ∫ x, weightedZeroOneLoss id h ψ (δ x) ∂(FΨ ψ)) =
        fun ψ ↦ h ψ * (FΨ ψ).real {x | δ x ≠ ψ} := funext fun ψ ↦ h_inner_FΨ ψ ψ
    rw [heq1, heq2]
    have hg1_meas : Measurable (fun θ ↦ h (Ψ θ) * (F θ).real {x | δ x ≠ Ψ θ}) := by
      have hp_meas : Measurable (fun θ ↦ F θ {x | δ x ≠ Ψ θ}) := by
        have h_eq : (fun θ ↦ F θ {x | δ x ≠ Ψ θ}) =
            fun θ ↦ ∫⁻ x, {p : Θ × 𝓧 | δ p.2 ≠ Ψ p.1}.indicator 1 (θ, x) ∂(F θ) := by
          ext θ
          have hset : MeasurableSet {x : 𝓧 | δ x ≠ Ψ θ} := hδ (measurableSet_singleton (Ψ θ)).compl
          exact (lintegral_indicator_one hset).symm
        rw [h_eq]
        have hG : MeasurableSet {p : Θ × 𝓧 | δ p.2 ≠ Ψ p.1} := by
          have hdiag : MeasurableSet {q : E × E | q.1 ≠ q.2} :=
            ({q : E × E | q.1 ≠ q.2}.to_countable).measurableSet
          exact ((hδ.comp measurable_snd).prodMk (hΨ.comp measurable_fst)) hdiag
        exact (measurable_const.indicator hG).lintegral_kernel_prod_right'
      exact (Measurable.of_discrete.comp hΨ).mul (ENNReal.measurable_toReal.comp hp_meas)
    have hg1_nn : ∀ θ, 0 ≤ h (Ψ θ) * (F θ).real {x | δ x ≠ Ψ θ} :=
      fun θ ↦ mul_nonneg (hh_nn _) measureReal_nonneg
    have hg2_nn : ∀ ψ, 0 ≤ h ψ * (FΨ ψ).real {x | δ x ≠ ψ} :=
      fun ψ ↦ mul_nonneg (hh_nn _) measureReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg1_nn)
        hg1_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg2_nn)
        Measurable.of_discrete.aestronglyMeasurable]
    congr 1
    rw [← Measure.restrict_univ (μ := prior0), ← hunion,
      lintegral_iUnion hmeas_part hdisj _,
      lintegral_densityMeasure Measurable.of_discrete Measurable.of_discrete, lintegral_countable']
    refine tsum_congr fun ψ ↦ ?_
    have hF_lt : ∀ θ, F θ {x | δ x ≠ ψ} < ⊤ := fun θ ↦ by
      have _ := hF_prob θ; exact measure_lt_top _ _
    have hFΨ_lt : FΨ ψ {x | δ x ≠ ψ} < ⊤ := by
      have _ := hFΨ_prob ψ; exact measure_lt_top _ _
    have h_on : ∀ θ ∈ Ψ ⁻¹' {ψ},
        ENNReal.ofReal (h (Ψ θ) * (F θ).real {x | δ x ≠ Ψ θ}) =
          ENNReal.ofReal (h ψ) * F θ {x | δ x ≠ ψ} := fun θ hθ ↦ by
      change Ψ θ = ψ at hθ
      rw [hθ, ENNReal.ofReal_mul (hh_nn ψ), measureReal_def, ENNReal.ofReal_toReal (hF_lt θ).ne]
    have hS : MeasurableSet {x : 𝓧 | δ x ≠ ψ} := hδ (measurableSet_singleton ψ).compl
    have hF_set_meas : Measurable (fun θ ↦ F θ {x | δ x ≠ ψ}) := F.measurable_coe hS
    rw [setLIntegral_congr_fun (hmeas_part ψ) h_on,
      lintegral_const_mul _ hF_set_meas,
      h_fiber hS ψ, ENNReal.ofReal_mul (hh_nn ψ),
      measureReal_def, ENNReal.ofReal_toReal hFΨ_lt.ne, Measure.count_singleton, mul_one]
    ring
  have h_prob_eq : ∀ ψ' : E,
      ∫ θ, (F θ).real {x | δ x ≠ ψ'} ∂prior0 = ∫ ψ, (FΨ ψ).real {x | δ x ≠ ψ'} ∂priorΨ :=
    fun ψ' ↦ by
      have hS : MeasurableSet {x : 𝓧 | δ x ≠ ψ'} := hδ (measurableSet_singleton ψ').compl
      have hF_lt : ∀ θ, F θ {x | δ x ≠ ψ'} < ⊤ := fun θ ↦ by
        have _ := hF_prob θ; exact measure_lt_top _ _
      have hFΨ_lt : ∀ ψ, FΨ ψ {x | δ x ≠ ψ'} < ⊤ := fun ψ ↦ by
        have _ := hFΨ_prob ψ; exact measure_lt_top _ _
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
          (ENNReal.measurable_toReal.comp (F.measurable_coe hS)).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
          Measurable.of_discrete.aestronglyMeasurable]
      congr 1
      have h1 : (fun θ ↦ ENNReal.ofReal ((F θ).real {x | δ x ≠ ψ'})) =
          fun θ ↦ F θ {x | δ x ≠ ψ'} :=
        funext fun θ ↦ ENNReal.ofReal_toReal (hF_lt θ).ne
      have h2 : (fun ψ ↦ ENNReal.ofReal ((FΨ ψ).real {x | δ x ≠ ψ'})) =
          fun ψ ↦ FΨ ψ {x | δ x ≠ ψ'} :=
        funext fun ψ ↦ ENNReal.ofReal_toReal (hFΨ_lt ψ).ne
      rw [h1, h2, ← Measure.restrict_univ (μ := prior0), ← hunion,
        lintegral_iUnion hmeas_part hdisj _,
        lintegral_densityMeasure Measurable.of_discrete Measurable.of_discrete,
        lintegral_countable']
      refine tsum_congr fun ψ ↦ ?_
      rw [h_fiber hS ψ, Measure.count_singleton, mul_one]
  have h_rhs : (∫ θ', ∫ θ, ∫ x, weightedZeroOneLoss Ψ h θ' (δ x) ∂(F θ) ∂prior0 ∂prior0) =
      ∫ ψ', ∫ ψ, ∫ x, weightedZeroOneLoss id h ψ' (δ x) ∂(FΨ ψ) ∂priorΨ ∂priorΨ := by
    have h_in1 : ∀ θ', ∫ θ, ∫ x, weightedZeroOneLoss Ψ h θ' (δ x) ∂(F θ) ∂prior0 =
        h (Ψ θ') * ∫ ψ, (FΨ ψ).real {x | δ x ≠ Ψ θ'} ∂priorΨ := fun θ' ↦ by
      have hw : weightedZeroOneLoss Ψ h θ' = weightedZeroOneLoss id h (Ψ θ') := by
        ext d; simp [weightedZeroOneLoss_apply]
      simp_rw [hw, h_inner_F (Ψ θ')]
      rw [integral_const_mul, h_prob_eq (Ψ θ')]
    have h_in2 : ∀ ψ', ∫ ψ, ∫ x, weightedZeroOneLoss id h ψ' (δ x) ∂(FΨ ψ) ∂priorΨ =
        h ψ' * ∫ ψ, (FΨ ψ).real {x | δ x ≠ ψ'} ∂priorΨ := fun ψ' ↦ by
      simp_rw [h_inner_FΨ ψ']; rw [integral_const_mul]
    simp_rw [h_in1, h_in2]
    rw [← hmap, integral_map hΨ.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [isBayesianUnbiased_def, isBayesianUnbiased_def]
  exact ⟨fun hle ↦ h_lhs ▸ h_rhs ▸ hle, fun hle ↦ h_lhs.symm ▸ h_rhs.symm ▸ hle⟩

/-- Full-parameter countable-range Bayesian unbiasedness: on an arbitrary parameter space
$(\Theta, \nu, \pi, f)$ with countable $\Psi : \Theta \to E$ and nonnegative $\Pi$-integrable
weight $h \circ \Psi$, any relative belief estimator $\psi_{RB}$ is Bayesian unbiased under
`weightedZeroOneLoss Ψ h`. -/
theorem isBayesianUnbiased_rbEstimator_of_marginal_countable [Countable E]
    {μ : Measure 𝓧} [SFinite μ] {ν : Measure Θ} [SFinite ν]
    {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int : ∫ θ, π θ ∂ν = 1)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1) {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (hπΨ_pos : ∀ ψ : E, 0 < discreteMarginalPrior ν π Ψ ψ)
    {h : E → ℝ} (hh_nn : ∀ ψ, 0 ≤ h ψ)
    (hh_int : Integrable (fun θ ↦ h (Ψ θ)) (densityMeasure ν π))
    {ψRB : 𝓧 → E} (hψRB : Measurable ψRB)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (discreteMarginalPrior ν π Ψ)
        (discreteMarginalSampling ν π f Ψ) x →
      IsRelativeBeliefEstimate (discreteMarginalPrior ν π Ψ)
        (fun ψ ↦ posteriorDensity Measure.count (discreteMarginalPrior ν π Ψ)
          (discreteMarginalSampling ν π f Ψ) ψ x) (ψRB x)) :
    IsBayesianUnbiased (densityMeasure ν π) (samplingKernel μ f hf_meas)
      (weightedZeroOneLoss Ψ h) ψRB := by
  have _ : IsProbabilityMeasure (densityMeasure ν π) := isProbabilityMeasure_densityMeasure hπ_nn
    hπ_int
  have hmap := map_densityMeasure_eq_discreteMarginalPrior (ν := ν) (π := π) hΨ
  have hh_map : Integrable h (densityMeasure Measure.count (discreteMarginalPrior ν π Ψ)) := by
    rw [← hmap, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hΨ.aemeasurable]
    exact hh_int
  have hh_count : Integrable (fun ψ ↦ discreteMarginalPrior ν π Ψ ψ * h ψ) Measure.count := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ ψ, ‖h ψ‖ₑ ∂densityMeasure Measure.count (discreteMarginalPrior ν π Ψ) < ⊤ :=
      hh_map.hasFiniteIntegral
    rw [lintegral_densityMeasure Measurable.of_discrete Measurable.of_discrete] at hfin
    refine lt_of_eq_of_lt (lintegral_congr fun ψ ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal (mul_nonneg (discreteMarginalPrior_nonneg _ _ _ _) (hh_nn ψ)),
      Real.eNorm_eq_ofReal (hh_nn ψ), ENNReal.ofReal_mul (discreteMarginalPrior_nonneg _ _ _ _)]
  rw [isBayesianUnbiased_marginal_iff hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int hΨ hπΨ_pos hh_nn
    hψRB]
  exact isBayesianUnbiased_rbEstimator_of_countable hπΨ_pos (tsum_discreteMarginalPrior_eq_one hΨ)
    (measurable_uncurry_discreteMarginalSampling (ν := ν) hπ_meas hπ_nn hf_meas hf_nn Ψ)
    (discreteMarginalSampling_nonneg hπ_nn hf_nn Ψ)
    (fun ψ ↦ integral_discreteMarginalSampling_eq_one hπ_meas hπ_nn hf_meas hf_nn hf_int hΨ
      (hπΨ_pos ψ)) hh_nn hh_count hψRB hRB

end FullParameterDiscreteTheorems

/-! ### Full-Parameter Lifts of Continuous Discretized Estimation (Theorem 6) -/

section FullParameterContinuousTheorems

variable {Θ E : Type*} [MeasurableSpace Θ] [PseudoMetricSpace E] [MeasurableSpace E]
  {νΨ : Measure E} {πΨ : E → ℝ}

/-- Existence of a Bayes action minimizing posterior expected `discretizedRBTruncLoss D lam η Ψ`
on an arbitrary full parameter space $\Theta$ when $\mu_{\mathrm{post},\Theta} \circ \Psi^{-1} =
\mathrm{densityMeasure}\,\nu_\Psi\,\pi_{\mathrm{post}}$. -/
theorem exists_bayesAction_discretizedRBTruncLoss_of_map (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) {μPostΘ : Measure Θ} {Ψ : Θ → E}
    (hΨ : Measurable Ψ) {πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hmap : μPostΘ.map Ψ = densityMeasure νΨ πPost) :
    ∃ u₀ : D.DiscretizedSpace lam, ∀ u : D.DiscretizedSpace lam,
      ∫ θ, discretizedRBTruncLoss D lam η Ψ θ u₀ ∂μPostΘ ≤
        ∫ θ, discretizedRBTruncLoss D lam η Ψ θ u ∂μPostΘ := by
  obtain ⟨u₀, hu₀⟩ := exists_bayesAction_discretizedRBTruncLoss D hlam hη (πPost := πPost)
  refine ⟨u₀, fun u ↦ ?_⟩
  rw [integral_discretizedRBTruncLoss_of_map_eq D hlam η hΨ hmap u₀,
    integral_discretizedRBTruncLoss_of_map_eq D hlam η hΨ hmap u]
  exact hu₀ u

/-- Pointwise limiting-Bayes convergence for `discretizedRBTruncLoss D lam (η lam) Ψ` on a full
parameter space $\Theta$ along a measurable parameter of interest $\Psi : \Theta \to E$. -/
theorem tendsto_bayesRule_discretizedRBTruncLoss_of_map (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {μPostΘ : Measure Θ} {Ψ : Θ → E} (hΨ : Measurable Ψ)
    {πPost : E → ℝ} [IsFiniteMeasure (densityMeasure νΨ πPost)]
    (hmap : μPostΘ.map Ψ = densityMeasure νΨ πPost) (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} (hcont : ContinuousAt πPost ψRB) (huniq : IsUniqueRelativeBeliefEstimate πΨ πPost ψRB)
    (hsup : ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ ψRB}.Nonempty →
      sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB) :
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ : (lam : ℝ) → D.DiscretizedSpace lam,
        (∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
          ∫ θ, discretizedRBTruncLoss D lam (η lam) Ψ θ (δ lam) ∂μPostΘ ≤
            ∫ θ, discretizedRBTruncLoss D lam (η lam) Ψ θ u ∂μPostΘ) →
        Tendsto (fun lam ↦ (δ lam : E)) (𝓝[>] 0) (𝓝 ψRB) := by
  obtain ⟨η, hη_pos, hη_tend, hconv⟩ :=
    tendsto_bayesRule_discretizedRBTruncLoss D hπΨ_pos hπPost_nn hcont huniq hsup
  refine ⟨η, hη_pos, hη_tend, fun δ hδ ↦ hconv δ fun {lam} hlam u ↦ ?_⟩
  rw [← integral_discretizedRBTruncLoss_of_map_eq D hlam (η lam) hΨ hmap (δ lam),
    ← integral_discretizedRBTruncLoss_of_map_eq D hlam (η lam) hΨ hmap u]
  exact hδ hlam u

/-- Uniform-$x$ limiting-Bayes convergence for `discretizedRBTruncLoss D lam (η lam) Ψ` on a
locally finite regular discretization across a full parameter space $\Theta$. -/
theorem exists_uniform_schedule_tendsto_bayesRule_of_map {𝓧 : Type*} [Nonempty E]
    {D : RegularDiscretization νΨ πΨ} (hLF : IsLocallyFiniteDiscretization D)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {Ψ : Θ → E} (hΨ : Measurable Ψ) :
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ (μPostΘ : 𝓧 → Measure Θ) (πPost : 𝓧 → E → ℝ)
        [∀ x, IsFiniteMeasure (densityMeasure νΨ (πPost x))] (ψRB : 𝓧 → E),
        (∀ x, (μPostΘ x).map Ψ = densityMeasure νΨ (πPost x)) →
        (∀ x ψ, 0 ≤ πPost x ψ) → (∀ x, ContinuousAt (πPost x) (ψRB x)) →
        (∀ x, IsUniqueRelativeBeliefEstimate πΨ (πPost x) (ψRB x)) →
        (∀ x, ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ (ψRB x)}.Nonempty →
          sSup (relativeBeliefRatio πΨ (πPost x) '' {ψ : E | ε ≤ dist ψ (ψRB x)}) <
            relativeBeliefRatio πΨ (πPost x) (ψRB x)) →
        ∀ δ : 𝓧 → (lam : ℝ) → D.DiscretizedSpace lam,
          (∀ x : 𝓧, ∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
            ∫ θ, discretizedRBTruncLoss D lam (η lam) Ψ θ (δ x lam) ∂(μPostΘ x) ≤
              ∫ θ, discretizedRBTruncLoss D lam (η lam) Ψ θ u ∂(μPostΘ x)) →
          ∀ x : 𝓧, Tendsto (fun lam ↦ (δ x lam : E)) (𝓝[>] 0) (𝓝 (ψRB x)) := by
  obtain ⟨η, hη_pos, hη_tend, hconv⟩ :=
    exists_uniform_schedule_tendsto_bayesRule (𝓧 := 𝓧) hLF hπΨ_pos
  refine ⟨η, hη_pos, hη_tend,
    fun μPostΘ πPost _ ψRB hmap hπPost_nn hcont huniq hsup δ hδ x ↦
      hconv πPost ψRB hπPost_nn hcont huniq hsup δ (fun z {lam} hlam u ↦ ?_) x⟩
  rw [← integral_discretizedRBTruncLoss_of_map_eq D hlam (η lam) hΨ (hmap z) (δ z lam),
    ← integral_discretizedRBTruncLoss_of_map_eq D hlam (η lam) hΨ (hmap z) u]
  exact hδ z hlam u

end FullParameterContinuousTheorems

/-! ### Connected Three-Level Discrete Relative Belief Prediction -/

section DiscretePrediction

variable {Θ 𝓧 Y : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Prior predictive density $q(y) = \int_\Theta \int_{\mathcal{X}} \pi(\theta) f(\theta, x)
g(\theta, x, y)\,\mu(\mathrm{d}x)\,\nu(\mathrm{d}\theta)$ of a future observation $y \in Y$. -/
noncomputable def predPriorPredictive (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (y : Y) : ℝ :=
  ∫ θ, ∫ x, π θ * f θ x * g θ x y ∂μ ∂ν

/-- Definitional unfolding of `predPriorPredictive`. -/
lemma predPriorPredictive_def (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) :
    predPriorPredictive ν μ π f g = fun y ↦ ∫ θ, ∫ x, π θ * f θ x * g θ x y ∂μ ∂ν := by rfl

/-- Evaluation of `predPriorPredictive` at $y$. -/
@[simp, grind =]
lemma predPriorPredictive_apply (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (y : Y) :
    predPriorPredictive ν μ π f g y = ∫ θ, ∫ x, π θ * f θ x * g θ x y ∂μ ∂ν := by rfl

/-- Posterior predictive density $q(y \mid x) = \int_\Theta \pi(\theta \mid x) g(\theta, x, y)\,
\nu(\mathrm{d}\theta)$ of a future observation $y \in Y$ given data $x \in \mathcal{X}$. -/
noncomputable def predPosteriorPredictive (ν : Measure Θ) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (y : Y) (x : 𝓧) : ℝ :=
  ∫ θ, posteriorDensity ν π f θ x * g θ x y ∂ν

omit [MeasurableSpace 𝓧] in
/-- Definitional unfolding of `predPosteriorPredictive`. -/
lemma predPosteriorPredictive_def (ν : Measure Θ) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) :
    predPosteriorPredictive ν π f g =
      fun y x ↦ ∫ θ, posteriorDensity ν π f θ x * g θ x y ∂ν := by rfl

omit [MeasurableSpace 𝓧] in
/-- Evaluation of `predPosteriorPredictive` at $(y, x)$. -/
@[simp, grind =]
lemma predPosteriorPredictive_apply (ν : Measure Θ) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (y : Y) (x : 𝓧) :
    predPosteriorPredictive ν π f g y x = ∫ θ, posteriorDensity ν π f θ x * g θ x y ∂ν := by rfl

omit [MeasurableSpace 𝓧] in
/-- Nonnegativity of `predPosteriorPredictive` when $\pi, f, g \ge 0$. -/
lemma predPosteriorPredictive_nonneg {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ}
    {g : Θ → 𝓧 → Y → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hf : ∀ θ x, 0 ≤ f θ x)
    (hg : ∀ θ x y, 0 ≤ g θ x y) (y : Y) (x : 𝓧) :
    0 ≤ predPosteriorPredictive ν π f g y x :=
  integral_nonneg fun θ ↦ mul_nonneg (posteriorDensity_nonneg hπ (hf · x)) (hg θ x y)

/-- Predictive relative belief ratio $RB_Y(y \mid x) = q(y \mid x) / q(y)$ in the joint model
$(\theta, x, y) \sim \pi(\theta) f(\theta, x) g(\theta, x, y)$. -/
noncomputable def predRelativeBeliefRatio (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (x : 𝓧) (y : Y) : ℝ :=
  relativeBeliefRatio (predPriorPredictive ν μ π f g)
    (fun z ↦ predPosteriorPredictive ν π f g z x) y

/-- Definitional unfolding of `predRelativeBeliefRatio`. -/
lemma predRelativeBeliefRatio_def (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (x : 𝓧) :
    predRelativeBeliefRatio ν μ π f g x =
      relativeBeliefRatio (predPriorPredictive ν μ π f g)
        (fun z ↦ predPosteriorPredictive ν π f g z x) := by rfl

/-- Evaluation of `predRelativeBeliefRatio` at $y$. -/
@[simp, grind =]
lemma predRelativeBeliefRatio_apply (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (x : 𝓧) (y : Y) :
    predRelativeBeliefRatio ν μ π f g x y =
      predPosteriorPredictive ν π f g y x / predPriorPredictive ν μ π f g y := by
  simp [predRelativeBeliefRatio]

/-- Joint predictive risk $\int_\Theta \int_{\mathcal{X}} \sum_{y \in Y} \pi(\theta) f(\theta, x)
g(\theta, x, y)\,L(y, \delta(x))\,\mu(\mathrm{d}x)\,\nu(\mathrm{d}\theta)$ of a predictor
$\delta : \mathcal{X} \to Y$ under a predictive loss $L : Y \to Y \to \mathbb{R}$. -/
noncomputable def jointPredictiveRisk (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (L : Y → Y → ℝ) (δ : 𝓧 → Y) : ℝ≥0∞ :=
  ∫⁻ θ, ∫⁻ x, ∑' y : Y,
    ENNReal.ofReal (π θ * f θ x * g θ x y) * ENNReal.ofReal (L y (δ x)) ∂μ ∂ν

/-- Definitional unfolding of `jointPredictiveRisk`. -/
lemma jointPredictiveRisk_def (ν : Measure Θ) (μ : Measure 𝓧) (π : Θ → ℝ)
    (f : Θ → 𝓧 → ℝ) (g : Θ → 𝓧 → Y → ℝ) (L : Y → Y → ℝ) (δ : 𝓧 → Y) :
    jointPredictiveRisk ν μ π f g L δ = ∫⁻ θ, ∫⁻ x, ∑' y : Y,
      ENNReal.ofReal (π θ * f θ x * g θ x y) * ENNReal.ofReal (L y (δ x)) ∂μ ∂ν := by rfl

omit [MeasurableSpace 𝓧] in
/-- Predictive Bayes product identity: whenever $m(x) \ne 0$,
$m(x)\,q(y \mid x) = \int_\Theta \pi(\theta) f(\theta, x) g(\theta, x, y)\,\nu(\mathrm{d}\theta)$.
-/
theorem mul_predPosteriorPredictive_eq {ν : Measure Θ} {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ}
    (g : Θ → 𝓧 → Y → ℝ) {x : 𝓧} (hm : priorPredictiveDensity ν π f x ≠ 0) (y : Y) :
    priorPredictiveDensity ν π f x * predPosteriorPredictive ν π f g y x =
      ∫ θ, π θ * f θ x * g θ x y ∂ν := by
  rw [predPosteriorPredictive_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [posteriorDensity_apply]; field_simp [hm]

/-- Normalization of `predPosteriorPredictive` on a countable future space $Y$ whenever $m(x) > 0$
and each $g(\theta, x, \cdot)$ sums to $1$. -/
theorem tsum_predPosteriorPredictive_eq_one [Countable Y] {ν : Measure Θ} {π : Θ → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) {f : Θ → 𝓧 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    {g : Θ → 𝓧 → Y → ℝ} (hg_meas : ∀ x y, Measurable (fun θ ↦ g θ x y))
    (hg_nn : ∀ θ x y, 0 ≤ g θ x y) (hg_sum : ∀ θ x, ∑' y : Y, g θ x y = 1)
    {x : 𝓧} (hm : 0 < priorPredictiveDensity ν π f x) :
    ∑' y : Y, predPosteriorPredictive ν π f g y x = 1 := by
  have hpost_int : Integrable (fun θ ↦ posteriorDensity ν π f θ x) ν := by
    by_contra h
    have hi := integral_posteriorDensity hm
    rw [integral_undef h] at hi; exact zero_ne_one hi
  have hpost_meas : Measurable (fun θ ↦ posteriorDensity ν π f θ x) := by
    have heq : (fun θ ↦ posteriorDensity ν π f θ x) =
        fun θ ↦ (π θ * f θ x) / priorPredictiveDensity ν π f x :=
      funext fun θ ↦ posteriorDensity_apply _ _ _ _ _
    rw [heq]; exact (hπ_meas.mul (hf_meas.comp measurable_prodMk_right)).div_const _
  have hpost_nn : ∀ θ, 0 ≤ posteriorDensity ν π f θ x :=
    fun θ ↦ posteriorDensity_nonneg hπ_nn (hf_nn · x)
  have hg_le_one : ∀ θ y, g θ x y ≤ 1 := fun θ y ↦ by
    have hsum_g : Summable (g θ x) := by
      by_contra hns
      have h0 : ∑' z : Y, g θ x z = 0 := tsum_eq_zero_of_not_summable hns
      linarith [hg_sum θ x]
    exact (hsum_g.le_tsum y fun z _ ↦ hg_nn θ x z).trans_eq (hg_sum θ x)
  have hterm_enn : ∀ y : Y, ENNReal.ofReal (predPosteriorPredictive ν π f g y x) =
      ∫⁻ θ, ENNReal.ofReal (posteriorDensity ν π f θ x) * ENNReal.ofReal (g θ x y) ∂ν := fun y ↦ by
    have hint_y : Integrable (fun θ ↦ posteriorDensity ν π f θ x * g θ x y) ν :=
      hpost_int.mono' (hpost_meas.mul (hg_meas x y)).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hpost_nn θ) (hg_nn θ x y))]
          exact mul_le_of_le_one_right (hpost_nn θ) (hg_le_one θ y))
    rw [predPosteriorPredictive_apply, ofReal_integral_eq_lintegral_ofReal hint_y
      (Eventually.of_forall fun θ ↦ mul_nonneg (hpost_nn θ) (hg_nn θ x y))]
    exact lintegral_congr fun θ ↦ ENNReal.ofReal_mul (hpost_nn θ)
  have htsum_enn : ∑' y : Y, ENNReal.ofReal (predPosteriorPredictive ν π f g y x) = 1 := by
    simp_rw [hterm_enn]
    rw [← lintegral_tsum (f := fun y θ ↦
      ENNReal.ofReal (posteriorDensity ν π f θ x) * ENNReal.ofReal (g θ x y)) fun y ↦
        ((ENNReal.measurable_ofReal.comp hpost_meas).mul
          (ENNReal.measurable_ofReal.comp (hg_meas x y))).aemeasurable]
    have h_in : ∀ θ, (∑' y : Y, ENNReal.ofReal (posteriorDensity ν π f θ x) *
        ENNReal.ofReal (g θ x y)) = ENNReal.ofReal (posteriorDensity ν π f θ x) := fun θ ↦ by
      have hsum_g : Summable (g θ x) := by
        by_contra hns
        have h0 : ∑' z : Y, g θ x z = 0 := tsum_eq_zero_of_not_summable hns
        linarith [hg_sum θ x]
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (hg_nn θ x) hsum_g,
        hg_sum θ x, ENNReal.ofReal_one, mul_one]
    simp_rw [h_in]
    rw [← ofReal_integral_eq_lintegral_ofReal hpost_int (Eventually.of_forall hpost_nn),
      integral_posteriorDensity hm, ENNReal.ofReal_one]
  have hsum_q : Summable (fun y : Y ↦ predPosteriorPredictive ν π f g y x) :=
    (ENNReal.summable_toReal (htsum_enn ▸ ENNReal.one_ne_top)).congr fun y ↦
      ENNReal.toReal_ofReal (predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x) hsum_q] at htsum_enn
  have htr := congrArg ENNReal.toReal htsum_enn
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun y ↦
    predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x), ENNReal.toReal_one] at htr

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- On a finite discrete future space $Y$, minimizing posterior predictive risk under
`rbLoss id (predPriorPredictive ν μ π f g)` at $x$ is equivalent to maximizing
`predRelativeBeliefRatio ν μ π f g x`. -/
theorem posteriorRisk_predRBLoss_le_iff [Finite Y] {ν : Measure Θ} (μ : Measure 𝓧)
    {π : Θ → ℝ} {f : Θ → 𝓧 → ℝ} {g : Θ → 𝓧 → Y → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hf : ∀ θ x, 0 ≤ f θ x) (hg : ∀ θ x y, 0 ≤ g θ x y)
    (x : 𝓧) (d₁ d₂ : Y) :
    posteriorRisk (densityMeasure Measure.count (fun y ↦ predPosteriorPredictive ν π f g y x))
        (rbLoss id (predPriorPredictive ν μ π f g)) d₁ ≤
      posteriorRisk (densityMeasure Measure.count (fun y ↦ predPosteriorPredictive ν π f g y x))
        (rbLoss id (predPriorPredictive ν μ π f g)) d₂ ↔
      predRelativeBeliefRatio ν μ π f g x d₂ ≤ predRelativeBeliefRatio ν μ π f g x d₁ :=
  posteriorRisk_rbLoss_le_iff (fun y ↦ predPosteriorPredictive_nonneg hπ hf hg y x) d₁ d₂

/-- Finite-space predictive Bayes optimality in the three-level joint model: when $Y$ is finite with
$q(y) > 0$ for all $y \in Y$, any measurable relative belief predictor $y_{RB} : \mathcal{X} \to Y$
maximizing `predRelativeBeliefRatio ν μ π f g x` whenever $m(x) > 0$ minimizes `jointPredictiveRisk`
under $L_{RB}(y, y') = I_{\{y\}^c}(y') / q(y)$ among all measurable predictors $\delta : \mathcal{X}
\to Y$. -/
theorem jointPredictiveRisk_predRBEstimator_le_of_finite [Finite Y]
    {μ : Measure 𝓧} [SFinite μ] {ν : Measure Θ} [SFinite ν]
    {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int : ∫ θ, π θ ∂ν = 1)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1)
    {g : Θ → 𝓧 → Y → ℝ} (hg_meas : ∀ y, Measurable (Function.uncurry fun θ x ↦ g θ x y))
    (hg_nn : ∀ θ x y, 0 ≤ g θ x y) (hg_le : ∀ θ x y, g θ x y ≤ 1)
    (hq_pos : ∀ y : Y, 0 < predPriorPredictive ν μ π f g y)
    {yRB : 𝓧 → Y} (hyRB_meas : Measurable yRB)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity ν π f x →
      IsRelativeBeliefEstimate (predPriorPredictive ν μ π f g)
        (fun y ↦ predPosteriorPredictive ν π f g y x) (yRB x))
    {δ : 𝓧 → Y} (hδ_meas : Measurable δ) :
    jointPredictiveRisk ν μ π f g (rbLoss id (predPriorPredictive ν μ π f g)) yRB ≤
      jointPredictiveRisk ν μ π f g (rbLoss id (predPriorPredictive ν μ π f g)) δ := by
  have _ : Fintype Y := Fintype.ofFinite Y
  let q := predPriorPredictive ν μ π f g
  let L := rbLoss id q
  have hL_nn : ∀ y d : Y, 0 ≤ L y d := rbLoss_nonneg (fun y ↦ (hq_pos y).le)
  have hswap : ∀ {δ' : 𝓧 → Y}, Measurable δ' →
      jointPredictiveRisk ν μ π f g L δ' =
        ∫⁻ x, ∑ y : Y, (∫⁻ θ, ENNReal.ofReal (π θ * f θ x * g θ x y) ∂ν) *
          ENNReal.ofReal (L y (δ' x)) ∂μ := fun {δ'} hδ' ↦ by
    rw [jointPredictiveRisk_def]
    simp_rw [tsum_fintype]
    have hj : Measurable (Function.uncurry fun θ x ↦ ∑ y : Y,
        ENNReal.ofReal (π θ * f θ x * g θ x y) * ENNReal.ofReal (L y (δ' x))) :=
      Finset.univ.measurable_fun_sum fun y _ ↦
        (ENNReal.measurable_ofReal.comp
          (((hπ_meas.comp measurable_fst).mul hf_meas).mul (hg_meas y))).mul
          (ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp (hδ'.comp measurable_snd)))
    rw [lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_finsetSum Finset.univ (f := fun y θ ↦
      ENNReal.ofReal (π θ * f θ x * g θ x y) * ENNReal.ofReal (L y (δ' x))) fun y _ ↦
        (ENNReal.measurable_ofReal.comp
          ((hπ_meas.mul (hf_meas.comp measurable_prodMk_right)).mul
            ((hg_meas y).comp measurable_prodMk_right))).mul measurable_const]
    exact Finset.sum_congr rfl fun y _ ↦ lintegral_mul_const _
      (ENNReal.measurable_ofReal.comp ((hπ_meas.mul (hf_meas.comp measurable_prodMk_right)).mul
        ((hg_meas y).comp measurable_prodMk_right)))
  rw [hswap hyRB_meas, hswap hδ_meas]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_integrable_mul_sampling hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int] with x hx
  by_cases hm_pos : 0 < priorPredictiveDensity ν π f x
  · have hterm_eq : ∀ d : Y, ∑ y : Y, (∫⁻ θ, ENNReal.ofReal (π θ * f θ x * g θ x y) ∂ν) *
        ENNReal.ofReal (L y d) =
        ENNReal.ofReal (priorPredictiveDensity ν π f x) *
          ENNReal.ofReal (posteriorRisk
            (densityMeasure Measure.count (fun y ↦ predPosteriorPredictive ν π f g y x)) L d) :=
      fun d ↦ by
        have hint_g : ∀ y : Y, Integrable (fun θ ↦ π θ * f θ x * g θ x y) ν := fun y ↦
          hx.mono' ((hπ_meas.mul (hf_meas.comp measurable_prodMk_right)).mul
            ((hg_meas y).comp measurable_prodMk_right)).aestronglyMeasurable
            (Eventually.of_forall fun θ ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hπ_nn θ) (hf_nn θ x)) (hg_nn θ x y))]
              exact mul_le_of_le_one_right (mul_nonneg (hπ_nn θ) (hf_nn θ x)) (hg_le θ x y))
        have h1 : ∀ y : Y, ∫⁻ θ, ENNReal.ofReal (π θ * f θ x * g θ x y) ∂ν =
            ENNReal.ofReal (priorPredictiveDensity ν π f x) *
              ENNReal.ofReal (predPosteriorPredictive ν π f g y x) := fun y ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_g y)
            (Eventually.of_forall fun θ ↦
              mul_nonneg (mul_nonneg (hπ_nn θ) (hf_nn θ x)) (hg_nn θ x y)),
            ← mul_predPosteriorPredictive_eq g hm_pos.ne' y, ENNReal.ofReal_mul hm_pos.le]
        simp_rw [h1, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [posteriorRisk_apply, integral_densityMeasure_real Measurable.of_discrete.aemeasurable
          (Eventually.of_forall fun y ↦ predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x),
          integral_fintype Integrable.of_finite]
        simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
        rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
          mul_nonneg (predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x) (hL_nn y d)]
        exact Finset.sum_congr rfl fun y _ ↦
          (ENNReal.ofReal_mul (predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x)).symm
    rw [hterm_eq (yRB x), hterm_eq (δ x)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    exact (posteriorRisk_predRBLoss_le_iff μ hπ_nn hf_nn hg_nn x (yRB x) (δ x)).mpr
      ((isRelativeBeliefEstimate_iff.mp (hRB x hm_pos)) (δ x))
  · have hm_le : priorPredictiveDensity ν π f x ≤ 0 := not_lt.mp hm_pos
    have hm_zero : ∫ θ, π θ * f θ x ∂ν = 0 := by
      rw [← priorPredictiveDensity_apply]
      exact le_antisymm hm_le (priorPredictiveDensity_nonneg hπ_nn (hf_nn · x))
    have hae0 : (fun θ ↦ π θ * f θ x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun θ ↦ mul_nonneg (hπ_nn θ) (hf_nn θ x)) hx).mp hm_zero
    have hlint0 : ∀ y : Y, ∫⁻ θ, ENNReal.ofReal (π θ * f θ x * g θ x y) ∂ν = 0 := fun y ↦ by
      refine lintegral_eq_zero_iff
        (ENNReal.measurable_ofReal.comp ((hπ_meas.mul (hf_meas.comp measurable_prodMk_right)).mul
          ((hg_meas y).comp measurable_prodMk_right))) |>.mpr ?_
      filter_upwards [hae0] with θ hθ
      change ENNReal.ofReal ((π θ * f θ x) * g θ x y) = 0
      rw [show π θ * f θ x = 0 from hθ, zero_mul, ENNReal.ofReal_zero]
    simp [hlint0]

/-- Existence of a predictive Bayes action on a nonempty countable future space $Y$ under
`rbTruncLoss η id (predPriorPredictive ν μ π f g)` for every $\eta > 0$ when $m(x) > 0$. -/
theorem exists_bayesAction_predRBTruncLoss [Nonempty Y] [Countable Y]
    {ν : Measure Θ} (μ : Measure 𝓧) {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    {g : Θ → 𝓧 → Y → ℝ} (hg_meas : ∀ x y, Measurable (fun θ ↦ g θ x y))
    (hg_nn : ∀ θ x y, 0 ≤ g θ x y) (hg_sum : ∀ θ x, ∑' y : Y, g θ x y = 1)
    {x : 𝓧} (hm : 0 < priorPredictiveDensity ν π f x) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : Y, ∀ d : Y,
      posteriorRisk (densityMeasure Measure.count (fun y ↦ predPosteriorPredictive ν π f g y x))
        (rbTruncLoss η id (predPriorPredictive ν μ π f g)) d₀ ≤
      posteriorRisk (densityMeasure Measure.count (fun y ↦ predPosteriorPredictive ν π f g y x))
        (rbTruncLoss η id (predPriorPredictive ν μ π f g)) d := by
  have hnorm := tsum_predPosteriorPredictive_eq_one hπ_meas hπ_nn hf_meas hf_nn hg_meas hg_nn
    hg_sum hm
  have hsum : Summable (fun y : Y ↦ predPosteriorPredictive ν π f g y x) := by
    by_contra hns
    have h0 : ∑' y : Y, predPosteriorPredictive ν π f g y x = 0 :=
      tsum_eq_zero_of_not_summable hns
    linarith
  exact exists_bayesAction_rbTruncLoss hη
    (fun y ↦ predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x) hsum

/-- Countable-space predictive limiting-Bayes convergence: in the joint model $(\theta, x, y)$ with
countable $Y$, $q(y) > 0$, $m(x) > 0$, and unique relative belief predictor $y_{RB}(x)$ maximizing
`predRelativeBeliefRatio ν μ π f g x`, any family of predictive Bayes actions $\delta_\eta$ under
`rbTruncLoss η id (predPriorPredictive ν μ π f g)` equals $y_{RB}(x)$ for all
$0 < \eta \le q(y_{RB}(x))$ and converges to $y_{RB}(x)$ as $\eta \to 0^+$. -/
theorem tendsto_bayesRule_predRBTruncLoss_eq_predRB [Countable Y] [TopologicalSpace Y]
    {ν : Measure Θ} {μ : Measure 𝓧} {π : Θ → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ θ x, 0 ≤ f θ x)
    {g : Θ → 𝓧 → Y → ℝ} (hg_meas : ∀ x y, Measurable (fun θ ↦ g θ x y))
    (hg_nn : ∀ θ x y, 0 ≤ g θ x y) (hg_sum : ∀ θ x, ∑' y : Y, g θ x y = 1)
    (hq_pos : ∀ y : Y, 0 < predPriorPredictive ν μ π f g y)
    {x : 𝓧} (hm : 0 < priorPredictiveDensity ν π f x) {yRB : Y}
    (huniq : IsUniqueRelativeBeliefEstimate (predPriorPredictive ν μ π f g)
      (fun y ↦ predPosteriorPredictive ν π f g y x) yRB)
    (δ : ℝ → Y)
    (hδ : ∀ η : ℝ, 0 < η → ∀ d' : Y,
      posteriorRisk (densityMeasure Measure.count (fun y ↦ predPosteriorPredictive ν π f g y x))
        (rbTruncLoss η id (predPriorPredictive ν μ π f g)) (δ η) ≤
      posteriorRisk (densityMeasure Measure.count (fun y ↦ predPosteriorPredictive ν π f g y x))
        (rbTruncLoss η id (predPriorPredictive ν μ π f g)) d') :
    (∀ η : ℝ, 0 < η → η ≤ predPriorPredictive ν μ π f g yRB → δ η = yRB) ∧
      Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 yRB) := by
  have hnorm := tsum_predPosteriorPredictive_eq_one hπ_meas hπ_nn hf_meas hf_nn hg_meas hg_nn
    hg_sum hm
  have hsum : Summable (fun y : Y ↦ predPosteriorPredictive ν π f g y x) := by
    by_contra hns
    have h0 : ∑' y : Y, predPosteriorPredictive ν π f g y x = 0 :=
      tsum_eq_zero_of_not_summable hns
    linarith
  have heq : ∀ η : ℝ, 0 < η → η ≤ predPriorPredictive ν μ π f g yRB → δ η = yRB :=
    fun η hη_pos hη_le ↦ by
      by_contra hd
      exact (posteriorRisk_rbTruncLoss_strict_min_of_le hη_pos hq_pos
        (fun y ↦ predPosteriorPredictive_nonneg hπ_nn hf_nn hg_nn y x) hsum huniq hη_le
        hd).not_ge (hδ η hη_pos yRB)
  refine ⟨heq, tendsto_nhds.mpr fun s _ hyRB ↦ ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (hq_pos yRB)] with η ⟨hη_pos, hη_le⟩
  change δ η ∈ s
  rwa [heq η hη_pos hη_le]

end DiscretePrediction

end Papers.arxiv_2406_08732
