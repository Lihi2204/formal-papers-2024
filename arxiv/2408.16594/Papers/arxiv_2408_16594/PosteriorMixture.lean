module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Flock, Y Dong, F Uribe, O Zahm,
   "Continuous Gaussian mixture solution for linear Bayesian inversion with application to
   Laplace priors", arXiv:2408.16594, https://arxiv.org/abs/2408.16594, DOI:
   https://doi.org/10.1088/1361-6420/add6cf. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.MixtureHellinger
public import PaperLib.Probability.Distributions.GaussianMixture.Laplace
public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
public import TauCeti.Probability.Distributions.StudentT.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# General and Gaussian Posterior Mixtures

This module formalizes Sections 2.1–2.2, Examples 1–3, Propositions 1–3, and Appendix A.1–A.3
of Flock, Dong, Uribe, and Zahm (`arXiv:2408.16594v7`) under standard Lean axioms:

1. **General posterior mixture (`Section 2.1`, `Appendix A.1`)**: `mixtureDensity`
   (`Definition 1`), `CondIndepDataMixing` (`Assumption 1`), `jointDensity_eq_prod`,
   `posteriorComponentDensity`, `posteriorMixingDensity`, normalization, proportionality, and
   `posterior_eq_posteriorMixture` (`Proposition 1`).
2. **Certified Hellinger contraction (`Proposition 2`, `Appendix A.2`)**:
   `posteriorMixture_densityHellingerSq_le` and `posteriorMixture_measureHellingerSq_le`.
3. **Gaussian mixtures, examples, and linear-Gaussian conjugacy (`Section 2.2`, `Appendix A.3`)**:
   `gaussianMixtureComponentPDF`, `IsGaussianScaleMixtureComponent` (`Definition 2`), finite
   GMM (`Example 1`), Laplace scale mixture (`Example 2`), Student-$t$ scale mixture
   (`Example 3`), and conjugate Gaussian posterior component and mixing densities
   (`Proposition 3`).

In `Example 1`, the multivariate Gaussian mixture normalization factor is formalized as
$((2\pi)^d \det \Sigma_i)^{-1/2}$ (rather than $(2\pi \det \Sigma_i)^{-1/2}$ without the dimension
exponent $d$); both the normalized identity `finiteGMMDensity_eq_multivariateGaussianMixturePDFReal`
and the two-dimensional counterexample `fin_two_gmmPrintedFormula_integral_ne_one` are included.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2408_16594

/-! ### Section 2.1: General Posterior Mixture and Appendix A.1–A.2 -/

section ConditionalIndependence

variable {W X Y : Type*}

/-- **Assumption 1 (`\label{ass:gen_pos_mix_ass,eq:gen_pos_mix_ass}`)**: Conditional independence
of the data `y` and mixing variable `w` given the parameter `x`, i.e.
$\pi(y, w \mid x) = \pi(y \mid x)\,\pi(w \mid x)$. -/
def CondIndepDataMixing
    (πYW_X : X → Y → W → ℝ) (πY_X : X → Y → ℝ) (πW_X : X → W → ℝ) : Prop :=
  ∀ x y w, πYW_X x y w = πY_X x y * πW_X x w

/-- Characterization of `CondIndepDataMixing`. -/
@[simp]
theorem condIndepDataMixing_iff
    (πYW_X : X → Y → W → ℝ) (πY_X : X → Y → ℝ) (πW_X : X → W → ℝ) :
    CondIndepDataMixing πYW_X πY_X πW_X ↔ ∀ x y w, πYW_X x y w = πY_X x y * πW_X x w :=
  Iff.rfl

/-- **Joint density factorization (Section 2.1, line 330)**: Under `CondIndepDataMixing`,
$\pi(x, y, w) = \pi(y \mid x)\,\pi(x \mid w)\,\pi(w)$. -/
theorem jointDensity_eq_prod
    {πXYW πYW_X : X → Y → W → ℝ} {πY_X : X → Y → ℝ} {πW_X : X → W → ℝ}
    {πX_W : W → X → ℝ} {πX : X → ℝ} {πW : W → ℝ}
    (h_chain : ∀ x y w, πXYW x y w = πYW_X x y w * πX x)
    (h_ci : CondIndepDataMixing πYW_X πY_X πW_X)
    (h_bayes : ∀ x w, πW_X x w * πX x = πX_W w x * πW w) :
    ∀ x y w, πXYW x y w = πY_X x y * πX_W w x * πW w := by
  intro x y w
  rw [h_chain, h_ci x y w, mul_assoc, h_bayes x w, mul_assoc]

end ConditionalIndependence

section GeneralPosteriorMixture

variable {W X : Type*} [MeasurableSpace W]

/-- **Definition 1 (`\label{def:mix,eq:mix_model}`)**: Mixture density
$\pi(x) = \int \pi(x \mid w)\,\pi(w)\,\mathrm{d}\psi_0(w)$. -/
def mixtureDensity (ψ₀ : Measure W) (πXW : W → X → ℝ) (πW : W → ℝ) (x : X) : ℝ :=
  ∫ w, πXW w x * πW w ∂ψ₀

/-- Unfolding equation for `mixtureDensity`. -/
theorem mixtureDensity_def (ψ₀ : Measure W) (πXW : W → X → ℝ) (πW : W → ℝ) :
    mixtureDensity ψ₀ πXW πW = fun x ↦ ∫ w, πXW w x * πW w ∂ψ₀ := by rfl

/-- Pointwise evaluation of `mixtureDensity`. -/
@[simp]
theorem mixtureDensity_apply (ψ₀ : Measure W) (πXW : W → X → ℝ) (πW : W → ℝ) (x : X) :
    mixtureDensity ψ₀ πXW πW x = ∫ w, πXW w x * πW w ∂ψ₀ := by rfl

/-- `mixtureDensity` coincides pointwise with `ProbabilityTheory.kernelMixtureDensity`. -/
theorem mixtureDensity_eq_kernelMixtureDensity
    (ψ₀ : Measure W) (πXW : W → X → ℝ) (πW : W → ℝ) (x : X) :
    mixtureDensity ψ₀ πXW πW x = ProbabilityTheory.kernelMixtureDensity ψ₀ πXW πW x := by
  rw [mixtureDensity_apply, ProbabilityTheory.kernelMixtureDensity_apply]

end GeneralPosteriorMixture

section PosteriorComponentDefs

variable {W X : Type*} [MeasurableSpace X]

/-- **Posterior component density (`\label{eq:gen_pos_mix_1}`)**:
$\pi(x \mid w, y) = \frac{\pi(y \mid x)\,\pi(x \mid w)}{\int \pi(y \mid x')\,\pi(x' \mid w)\,
\mathrm{d}\mu_0(x')}$. -/
def posteriorComponentDensity
    (μ₀ : Measure X) (πY_X : X → ℝ) (πX_W : W → X → ℝ) (w : W) (x : X) : ℝ :=
  (πY_X x * πX_W w x) / ∫ x', πY_X x' * πX_W w x' ∂μ₀

/-- Pointwise evaluation of `posteriorComponentDensity`. -/
@[simp]
theorem posteriorComponentDensity_apply
    (μ₀ : Measure X) (πY_X : X → ℝ) (πX_W : W → X → ℝ) (w : W) (x : X) :
    posteriorComponentDensity μ₀ πY_X πX_W w x =
      (πY_X x * πX_W w x) / ∫ x', πY_X x' * πX_W w x' ∂μ₀ := by rfl

/-- **Proposition 1 (`\label{eq:gen_pos_mix_1}`)**: `posteriorComponentDensity` is proportional to
$x \mapsto \pi(y \mid x)\,\pi(x \mid w)$ whenever the component evidence is positive. -/
theorem posteriorComponentDensity_proportional
    {μ₀ : Measure X} {πY_X : X → ℝ} {πX_W : W → X → ℝ} {w : W}
    (hZw : 0 < ∫ x', πY_X x' * πX_W w x' ∂μ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ x,
      posteriorComponentDensity μ₀ πY_X πX_W w x = c * (πY_X x * πX_W w x) := by
  refine ⟨(∫ x', πY_X x' * πX_W w x' ∂μ₀)⁻¹, inv_pos.mpr hZw, fun x ↦ ?_⟩
  simp only [posteriorComponentDensity_apply, div_eq_inv_mul]

/-- `posteriorComponentDensity` integrates to `1` over `μ₀` when its normalizer is nonzero. -/
theorem integral_posteriorComponentDensity_eq_one
    {μ₀ : Measure X} {πY_X : X → ℝ} {πX_W : W → X → ℝ} {w : W}
    (hZw : ∫ x', πY_X x' * πX_W w x' ∂μ₀ ≠ 0) :
    ∫ x, posteriorComponentDensity μ₀ πY_X πX_W w x ∂μ₀ = 1 := by
  simp only [posteriorComponentDensity_apply]
  rw [integral_div, div_self hZw]

end PosteriorComponentDefs

section PosteriorMixingAndHellinger

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]

/-- **Posterior mixing density (`\label{eq:gen_pos_mix_2}`)**:
$\pi(w \mid y) = \frac{\pi(w)\int \pi(y \mid x')\,\pi(x' \mid w)\,\mathrm{d}\mu_0(x')}
{\int \pi(y \mid x')\,\pi(x')\,\mathrm{d}\mu_0(x')}$. -/
def posteriorMixingDensity
    (μ₀ : Measure X) (ψ₀ : Measure W)
    (πY_X : X → ℝ) (πX_W : W → X → ℝ) (πW : W → ℝ) (w : W) : ℝ :=
  (πW w * ∫ x', πY_X x' * πX_W w x' ∂μ₀) /
    ∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀

/-- Pointwise evaluation of `posteriorMixingDensity`. -/
@[simp]
theorem posteriorMixingDensity_apply
    (μ₀ : Measure X) (ψ₀ : Measure W)
    (πY_X : X → ℝ) (πX_W : W → X → ℝ) (πW : W → ℝ) (w : W) :
    posteriorMixingDensity μ₀ ψ₀ πY_X πX_W πW w =
      (πW w * ∫ x', πY_X x' * πX_W w x' ∂μ₀) /
        ∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀ := by rfl

/-- **Proposition 1 (`\label{eq:gen_pos_mix_2}`)**: `posteriorMixingDensity` is proportional to
$w \mapsto \pi(w)\int \pi(y \mid x')\,\pi(x' \mid w)\,\mathrm{d}\mu_0(x')$ when evidence is
positive. -/
theorem posteriorMixingDensity_proportional
    {μ₀ : Measure X} {ψ₀ : Measure W}
    {πY_X : X → ℝ} {πX_W : W → X → ℝ} {πW : W → ℝ}
    (hZ : 0 < ∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ w,
      posteriorMixingDensity μ₀ ψ₀ πY_X πX_W πW w =
        c * (πW w * ∫ x', πY_X x' * πX_W w x' ∂μ₀) := by
  refine ⟨(∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀)⁻¹, inv_pos.mpr hZ, fun w ↦ ?_⟩
  simp only [posteriorMixingDensity_apply, div_eq_inv_mul]

/-- `posteriorMixingDensity` integrates to `1` over `ψ₀` under Fubini integrability and
nonzero model evidence. -/
theorem integral_posteriorMixingDensity_eq_one
    {μ₀ : Measure X} {ψ₀ : Measure W} [SFinite μ₀] [SFinite ψ₀]
    {πY_X : X → ℝ} {πX_W : W → X → ℝ} {πW : W → ℝ}
    (hint : Integrable (fun z : X × W ↦ πY_X z.1 * (πX_W z.2 z.1 * πW z.2)) (μ₀.prod ψ₀))
    (hZ : ∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀ ≠ 0) :
    ∫ w, posteriorMixingDensity μ₀ ψ₀ πY_X πX_W πW w ∂ψ₀ = 1 := by
  simp only [posteriorMixingDensity_apply]
  rw [integral_div]
  have hnum :
      (∫ w, πW w * ∫ x', πY_X x' * πX_W w x' ∂μ₀ ∂ψ₀) =
        ∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀ := by
    have hinner1 : ∀ w,
        πW w * ∫ x', πY_X x' * πX_W w x' ∂μ₀ =
          ∫ x', πY_X x' * (πX_W w x' * πW w) ∂μ₀ := fun w ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x' ↦ by ring)
    simp_rw [hinner1]
    rw [← integral_integral_swap hint]
    refine integral_congr_ae (.of_forall fun x' ↦ ?_)
    dsimp only
    rw [mixtureDensity_apply, integral_const_mul]
  rw [hnum, div_self hZ]

/-- **Proposition 1 (`\label{prop:pos_mix,eq:gen_pos_mix}`, Appendix A.1 `\label{proof:pos_mix}`)**:
The Bayesian posterior $\pi(x \mid y) = \pi(y \mid x)\,\pi(x) / \pi(y)$ decomposes as the
posterior mixture $\int \pi(x \mid w, y)\,\pi(w \mid y)\,\mathrm{d}\psi_0(w)$. -/
theorem posterior_eq_posteriorMixture
    {μ₀ : Measure X} {ψ₀ : Measure W}
    {πY_X : X → ℝ} {πX_W : W → X → ℝ} {πW : W → ℝ}
    (hZw : ∀ w, πW w ≠ 0 → ∫ x', πY_X x' * πX_W w x' ∂μ₀ ≠ 0) (x : X) :
    (πY_X x * mixtureDensity ψ₀ πX_W πW x) /
        ∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀ =
      ∫ w, posteriorComponentDensity μ₀ πY_X πX_W w x *
        posteriorMixingDensity μ₀ ψ₀ πY_X πX_W πW w ∂ψ₀ := by
  set Z := ∫ x', πY_X x' * mixtureDensity ψ₀ πX_W πW x' ∂μ₀
  have hpt : ∀ w,
      posteriorComponentDensity μ₀ πY_X πX_W w x *
        posteriorMixingDensity μ₀ ψ₀ πY_X πX_W πW w =
      (πY_X x * (πX_W w x * πW w)) / Z := by
    intro w
    by_cases hπw : πW w = 0
    · simp [posteriorComponentDensity_apply, posteriorMixingDensity_apply, hπw]
    · have hZw_ne := hZw w hπw
      simp only [posteriorComponentDensity_apply, posteriorMixingDensity_apply]
      dsimp only [Z]
      field_simp [hZw_ne]
  simp_rw [hpt]
  rw [integral_div, mixtureDensity_apply, integral_const_mul]

/-- **Proposition 2 (`\label{prop:bound_pos_mix,eq:Hell_pos_mix}`, Appendix A.2
`\label{proof:hell_bound}` — density form)**: Squared Hellinger contraction under posterior
component mixing. -/
theorem posteriorMixture_densityHellingerSq_le
    {ψ₀ : Measure W} {μ₀ : Measure X} [SigmaFinite ψ₀] [SigmaFinite μ₀]
    {πX_WY : W → X → ℝ} {πW_post πW_tilde : W → ℝ} {ε : ℝ}
    (hk_meas : Measurable πX_WY.uncurry) (hk_nn : ∀ w x, 0 ≤ πX_WY w x)
    (hk_int_one : ∀ w, ∫ x, πX_WY w x ∂μ₀ = 1)
    (hp_meas : Measurable πW_post) (hq_meas : Measurable πW_tilde)
    (hp_nn : ∀ w, 0 ≤ πW_post w) (hq_nn : ∀ w, 0 ≤ πW_tilde w)
    (hp_int_one : ∫ w, πW_post w ∂ψ₀ = 1) (hq_int_one : ∫ w, πW_tilde w ∂ψ₀ = 1)
    (hε : ProbabilityTheory.densityHellingerSq ψ₀ πW_post πW_tilde ≤ ε) :
    ProbabilityTheory.densityHellingerSq μ₀
        (mixtureDensity ψ₀ πX_WY πW_post) (mixtureDensity ψ₀ πX_WY πW_tilde) ≤ ε := by
  simpa only [mixtureDensity_def] using
    (ProbabilityTheory.densityHellingerSq_mixture_le
      hk_meas hk_nn hk_int_one hp_meas hq_meas hp_nn hq_nn hp_int_one hq_int_one).trans hε

/-- **Proposition 2 (`\label{prop:bound_pos_mix,eq:Hell_pos_mix}` — measure-level form)**:
Squared Hellinger contraction under Giry monad pushforward along `K : W → Measure X`. -/
theorem posteriorMixture_measureHellingerSq_le
    (ν_post ν_tilde : Measure W) [IsProbabilityMeasure ν_post] [IsProbabilityMeasure ν_tilde]
    {K : W → Measure X} (hK : Measurable K) (hK_prob : ∀ w, IsProbabilityMeasure (K w))
    {ε : ℝ} (hε : InformationTheory.hellingerSq ν_post ν_tilde ≤ ε) :
    InformationTheory.hellingerSq (ν_post.bind K) (ν_tilde.bind K) ≤ ε :=
  (InformationTheory.hellingerSq_bind_le ν_post ν_tilde hK hK_prob).trans hε

end PosteriorMixingAndHellinger

/-! ### Section 2.2: Gaussian Mixtures and Examples 1–3 -/

section ScaleMixturePredicate

variable {W ι : Type*}

/-- **Definition 2 (Gaussian scale mixture)**: A Gaussian mixture is a Gaussian scale mixture
when every component mean vanishes ($\mu_0(w) = 0$). -/
def IsGaussianScaleMixtureComponent (μ₀ : W → EuclideanSpace ℝ ι) : Prop :=
  ∀ w, μ₀ w = 0

/-- Characterization of `IsGaussianScaleMixtureComponent`. -/
@[simp]
theorem isGaussianScaleMixtureComponent_iff (μ₀ : W → EuclideanSpace ℝ ι) :
    IsGaussianScaleMixtureComponent μ₀ ↔ ∀ w, μ₀ w = 0 :=
  Iff.rfl

end ScaleMixturePredicate

section GaussianMixturesAndExamples

variable {W ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Definition 2 (`\label{def:gauss_mix,eq:gauss_mix_model}`)**: Multivariate Gaussian component
density $\pi(x \mid w) = \mathcal{N}(x \mid \mu_0(w), \Sigma_0(w))$ on `EuclideanSpace ℝ ι`. -/
def gaussianMixtureComponentPDF
    (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ)
    (w : W) (x : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (μ₀ w) (Sigma0 w) x

/-- Pointwise evaluation of `gaussianMixtureComponentPDF`. -/
@[simp]
theorem gaussianMixtureComponentPDF_apply
    (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ)
    (w : W) (x : EuclideanSpace ℝ ι) :
    gaussianMixtureComponentPDF μ₀ Sigma0 w x =
      TauCeti.Probability.multivariateGaussianPDFReal (μ₀ w) (Sigma0 w) x := by rfl

/-- Continuous Gaussian mixture density (`Definition 2`). -/
def gaussianMixtureDensity [MeasurableSpace W]
    (ψ₀ : Measure W) (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ)
    (πW : W → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  mixtureDensity ψ₀ (gaussianMixtureComponentPDF μ₀ Sigma0) πW x

/-- Pointwise evaluation of `gaussianMixtureDensity`. -/
@[simp]
theorem gaussianMixtureDensity_apply [MeasurableSpace W]
    (ψ₀ : Measure W) (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ)
    (πW : W → ℝ) (x : EuclideanSpace ℝ ι) :
    gaussianMixtureDensity ψ₀ μ₀ Sigma0 πW x =
      mixtureDensity ψ₀ (gaussianMixtureComponentPDF μ₀ Sigma0) πW x := by rfl

/-- **Example 1 (`\label{ex:GMM}`)**: A finite discrete Gaussian mixture over counting measure
coincides pointwise with `TauCeti.Probability.multivariateGaussianMixturePDFReal`. -/
theorem finiteGMMDensity_eq_multivariateGaussianMixturePDFReal
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (hS : ∀ k, 0 < p.weights k → (S k).PosDef) (x : EuclideanSpace ℝ ι) :
    gaussianMixtureDensity (Measure.count : Measure κ) m S (fun k ↦ (p.weights k : ℝ)) x =
      TauCeti.Probability.multivariateGaussianMixturePDFReal p m S x := by
  simp only [gaussianMixtureDensity_apply, mixtureDensity_apply,
    gaussianMixtureComponentPDF_apply]
  rw [integral_fintype Integrable.of_finite,
    TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef hS x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, mul_comm]

/-- The unnormalized GMM expression printed in `Example 1` (`\label{ex:GMM}`, line 381), which
uses $(2\pi \det \Sigma_i)^{-1/2}$ instead of $((2\pi)^d \det \Sigma_i)^{-1/2}$. -/
def gmmPrintedFormula [Fintype κ]
    (p : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, (1 / Real.sqrt (2 * Real.pi * (S i).det)) *
    Real.exp (-(1 / 2) * ⟪x - m i, (S i)⁻¹.toEuclideanLin (x - m i)⟫) * (p.weights i : ℝ)

/-- **Erratum counterexample for Example 1 (`\label{ex:GMM}`, line 381)**: In dimension $d = 2$,
a symmetric two-component standard-normal GMM has `gmmPrintedFormula` integrating to
$\sqrt{2\pi} \ne 1$, whereas `gaussianMixtureDensity` integrates to `1`. -/
theorem fin_two_gmmPrintedFormula_integral_ne_one :
    ∃ (p : StdSimplex ℝ≥0 (Fin 2)) (m : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (S i).PosDef) ∧
      (∫ x : EuclideanSpace ℝ (Fin 2),
        gaussianMixtureDensity (Measure.count : Measure (Fin 2)) m S
          (fun i ↦ (p.weights i : ℝ)) x = 1) ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), gmmPrintedFormula p m S x ≠ 1) := by
  let w : Fin 2 →₀ ℝ≥0 := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1 / 2)
  have hw_eval : ∀ i : Fin 2, w i = 1 / 2 := fun _ ↦ rfl
  have hw_sum : (w.sum fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp only [hw_eval]; norm_num
  let p : StdSimplex ℝ≥0 (Fin 2) := ⟨w, zero_le (a := w), hw_sum⟩
  let m : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hS : ∀ i, (S i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hstd_int : ∫ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) x = 1 := by
    have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.Probability.multivariateGaussianPDF 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) x = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
        measure_univ]
    rw [integral_eq_lintegral_of_nonneg_ae
        (.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1))
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable]
    simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
    rw [hlint, ENNReal.toReal_one]
  have htrue : ∀ x,
      gaussianMixtureDensity (Measure.count : Measure (Fin 2)) m S
        (fun i ↦ (p.weights i : ℝ)) x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) x := by
    intro x
    rw [finiteGMMDensity_eq_multivariateGaussianMixturePDFReal p m S (fun i _ ↦ hS i) x,
      TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun i _ ↦ hS i) x,
      Fin.sum_univ_two]
    dsimp only [p, m, S]
    simp only [hw_eval, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
  have hprinted : ∀ x,
      gmmPrintedFormula p m S x =
        Real.sqrt (2 * Real.pi) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) x := by
    intro x
    dsimp only [gmmPrintedFormula, p, m, S]
    rw [Fin.sum_univ_two, TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Matrix.det_one, mul_one, inv_one, Fintype.card_fin, Nat.cast_ofNat, sub_zero,
      hw_eval, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hpow2 : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      have : -(2 : ℝ) / 2 = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
    have hsq : Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 / Real.sqrt (2 * Real.pi) := by
      have hpos : 0 < 2 * Real.pi := by positivity
      calc Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹
          = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
        _ = 1 / Real.sqrt (2 * Real.pi) := by field_simp [Real.sqrt_ne_zero'.mpr hpos]
    rw [hpow2, Real.one_rpow, mul_one, ← hsq]; ring_nf
  refine ⟨p, m, S, hS, ?_, ?_⟩
  · simp_rw [htrue]; exact hstd_int
  · simp_rw [hprinted]
    rw [integral_const_mul, hstd_int, mul_one]
    intro h_eq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h_eq
    rw [Real.sq_sqrt (by positivity), one_pow] at hsq
    linarith [Real.two_le_pi]

/-- **Example 2 (`\label{ex:Laplace,eq:un_lap_mix}`)**: Univariate centered Laplace density and
measure as an exponential Gaussian scale mixture with rate $\lambda = \delta^2 / 2$. -/
theorem laplace_gaussianScaleMixture_example {δ : ℝ} (hδ : 0 < δ) :
    (∀ x : ℝ,
      TauCeti.Probability.laplacePDFReal 0 δ⁻¹ x =
        ∫ w in Ioi (0 : ℝ),
          (1 / Real.sqrt (2 * Real.pi * w)) * Real.exp (-x ^ 2 / (2 * w)) *
            (δ ^ 2 / 2 * Real.exp (-(δ ^ 2 / 2) * w))) ∧
    ProbabilityTheory.IsGaussianMixture (TauCeti.Probability.laplaceMeasure 0 δ⁻¹) := by
  refine ⟨fun x ↦ ?_, ProbabilityTheory.isGaussianMixture_laplaceMeasure (inv_pos.mpr hδ)⟩
  rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hδ),
    ← ProbabilityTheory.laplace_eq_integral_gaussian_exp hδ x]
  simp only [sub_zero, div_inv_eq_mul]
  congr 1
  · field_simp [hδ.ne']
  · congr 1; ring

/-- **Example 3 (`\label{ex:Student}`)**: Univariate Student-$t$ density with $\nu > 0$ degrees
of freedom as a Gaussian scale mixture with `inverseGammaPDFReal (ν / 2) (ν / 2)`. -/
theorem studentT_gaussianScaleMixture_example {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    TauCeti.Probability.studentTPDFReal ν x =
      ∫ w : ℝ,
        ((1 / Real.sqrt (2 * Real.pi * w)) * Real.exp (-x ^ 2 / (2 * w))) *
          TauCeti.Probability.inverseGammaPDFReal (ν / 2) (ν / 2) w := by
  let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ x)
  have hnorm_sq : ‖xVec - 0‖ ^ 2 = x ^ 2 := by
    simp only [sub_zero, EuclideanSpace.norm_sq_eq, xVec, Real.norm_eq_abs, sq_abs]
    simp
  have hiso :
      ProbabilityTheory.isoStudentTPDFReal (ν / 2) (ν / 2) 0 xVec =
        TauCeti.Probability.studentTPDFReal ν x := by
    rw [ProbabilityTheory.isoStudentTPDFReal_def, ProbabilityTheory.isoStudentTConst_def,
      TauCeti.Probability.studentTPDFReal_of_pos hν x, Fintype.card_fin, Nat.cast_one]
    have h1 : ν / 2 + 1 / 2 = (ν + 1) / 2 := by ring
    have h2 : (2 * Real.pi * (ν / 2)) ^ ((1 : ℝ) / 2) = Real.sqrt (ν * Real.pi) := by
      rw [show 2 * Real.pi * (ν / 2) = ν * Real.pi by ring, Real.sqrt_eq_rpow]
    have h3 : ‖xVec - 0‖ ^ 2 / (2 * (ν / 2)) = x ^ 2 / ν := by
      rw [hnorm_sq]; field_simp [hν.ne']
    rw [h1, h2, h3, mul_comm (Real.Gamma (ν / 2))]
  rw [← hiso,
    ← ProbabilityTheory.integral_inverseGammaPDFReal_mul_isoGaussian
      (by positivity : 0 < ν / 2) (by positivity : 0 < ν / 2) 0 xVec]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [mul_comm]
  rcases le_or_gt w 0 with hw | hw
  · rw [TauCeti.Probability.inverseGammaPDFReal_of_nonpos hw, mul_zero, mul_zero]
  · congr 1
    rw [Fintype.card_fin, Nat.cast_one, hnorm_sq,
      show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi * w),
      ← Real.sqrt_eq_rpow, one_div]

end GaussianMixturesAndExamples

/-! ### Section 2.2 & Appendix A.3: Gaussian Posterior Mixture (Proposition 3) -/

section GaussianPosteriorMixture

variable {W ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Posterior precision matrix (`\label{eq:conpo_sig}`)**:
$\Sigma(w)^{-1} = A^{\mathsf{T}} \Sigma_{\mathrm{obs}}^{-1} A + \Sigma_0(w)^{-1}$. -/
def gaussPosteriorPrecision
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ)
    (Sigma0 : W → Matrix ι ι ℝ) (w : W) : Matrix ι ι ℝ :=
  Aᵀ * SigmaObs⁻¹ * A + (Sigma0 w)⁻¹

@[simp]
theorem gaussPosteriorPrecision_apply
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ) (Sigma0 : W → Matrix ι ι ℝ) (w : W) :
    gaussPosteriorPrecision A SigmaObs Sigma0 w = Aᵀ * SigmaObs⁻¹ * A + (Sigma0 w)⁻¹ := by rfl

/-- **Posterior covariance matrix (`\label{eq:conpo_sig}`)**:
$\Sigma(w) = (A^{\mathsf{T}} \Sigma_{\mathrm{obs}}^{-1} A + \Sigma_0(w)^{-1})^{-1}$. -/
def gaussPosteriorCov
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ)
    (Sigma0 : W → Matrix ι ι ℝ) (w : W) : Matrix ι ι ℝ :=
  (gaussPosteriorPrecision A SigmaObs Sigma0 w)⁻¹

@[simp]
theorem gaussPosteriorCov_apply
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ) (Sigma0 : W → Matrix ι ι ℝ) (w : W) :
    gaussPosteriorCov A SigmaObs Sigma0 w = (gaussPosteriorPrecision A SigmaObs Sigma0 w)⁻¹ := by
  rfl

/-- **Posterior component mean (`\label{eq:conpo_mean}`)**:
$\mu(w, y) = \Sigma(w)\bigl(A^{\mathsf{T}} \Sigma_{\mathrm{obs}}^{-1} y +
\Sigma_0(w)^{-1} \mu_0(w)\bigr)$. -/
def gaussPosteriorMean
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ) (w : W) : EuclideanSpace ℝ ι :=
  (gaussPosteriorCov A SigmaObs Sigma0 w).toEuclideanLin
    (Aᵀ.toEuclideanLin (SigmaObs⁻¹.toEuclideanLin y) + (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w))

@[simp]
theorem gaussPosteriorMean_apply
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ) (w : W) :
    gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w =
      (gaussPosteriorCov A SigmaObs Sigma0 w).toEuclideanLin
        (Aᵀ.toEuclideanLin (SigmaObs⁻¹.toEuclideanLin y) + (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)) := by
  rfl

/-- **Marginal component likelihood factor (`\label{eq:pos_mixing_like}`)**:
$\sqrt{\frac{\det \Sigma(w)}{\det \Sigma_0(w)}} \exp\!\left(
\frac{1}{2}\|\mu(w, y)\|_{\Sigma(w)^{-1}}^2 -
\frac{1}{2}\|\mu_0(w)\|_{\Sigma_0(w)^{-1}}^2\right)$. -/
def gaussPosteriorMixingLike
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ) (w : W) : ℝ :=
  Real.sqrt ((gaussPosteriorCov A SigmaObs Sigma0 w).det / (Sigma0 w).det) *
    Real.exp ((1 / 2) *
        ⟪gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w,
          (gaussPosteriorPrecision A SigmaObs Sigma0 w).toEuclideanLin
            (gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w)⟫ -
      (1 / 2) * ⟪μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫)

@[simp]
theorem gaussPosteriorMixingLike_apply
    (A : Matrix κ ι ℝ) (SigmaObs : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (μ₀ : W → EuclideanSpace ℝ ι) (Sigma0 : W → Matrix ι ι ℝ) (w : W) :
    gaussPosteriorMixingLike A SigmaObs y μ₀ Sigma0 w =
      Real.sqrt ((gaussPosteriorCov A SigmaObs Sigma0 w).det / (Sigma0 w).det) *
        Real.exp ((1 / 2) *
            ⟪gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w,
              (gaussPosteriorPrecision A SigmaObs Sigma0 w).toEuclideanLin
                (gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w)⟫ -
          (1 / 2) * ⟪μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫) := by rfl

/-- Positive definiteness of `gaussPosteriorPrecision`. -/
theorem gaussPosteriorPrecision_posDef
    {A : Matrix κ ι ℝ} {SigmaObs : Matrix κ κ ℝ} {Sigma0 : W → Matrix ι ι ℝ} {w : W}
    (hSigmaObs : SigmaObs.PosDef) (hSigma0w : (Sigma0 w).PosDef) :
    (gaussPosteriorPrecision A SigmaObs Sigma0 w).PosDef := by
  rw [gaussPosteriorPrecision_apply]
  have h1 : (Aᵀ * SigmaObs⁻¹ * A).PosSemidef := by
    simpa using hSigmaObs.inv.posSemidef.conjTranspose_mul_mul_same A
  exact hSigma0w.inv.posSemidef_add h1

/-- Positive definiteness of `gaussPosteriorCov`. -/
theorem gaussPosteriorCov_posDef
    {A : Matrix κ ι ℝ} {SigmaObs : Matrix κ κ ℝ} {Sigma0 : W → Matrix ι ι ℝ} {w : W}
    (hSigmaObs : SigmaObs.PosDef) (hSigma0w : (Sigma0 w).PosDef) :
    (gaussPosteriorCov A SigmaObs Sigma0 w).PosDef :=
  (gaussPosteriorPrecision_posDef hSigmaObs hSigma0w).inv

section PrivateGaussHelpers

private lemma toEuclideanLin_coord
    {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (v : EuclideanSpace ℝ β) (i : α) :
    (M.toEuclideanLin v).ofLp i = ∑ j, M i j * v.ofLp j := rfl

private lemma inner_toEuclideanLin_symm
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪v, M.toEuclideanLin u⟫ := by
  have h1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M u, v⟫ =
      ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) M).adjoint v⟫ :=
    ContinuousLinearMap.adjoint_inner_right _ u v |>.symm
  rw [Matrix.adjoint_toEuclideanCLM, hM.eq, Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply, real_inner_comm] at h1
  exact h1.symm

private lemma quad_sub_expand
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, M.toEuclideanLin (u - v)⟫ =
      ⟪u, M.toEuclideanLin u⟫ - 2 * ⟪u, M.toEuclideanLin v⟫ + ⟪v, M.toEuclideanLin v⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_toEuclideanLin_symm hM v u]
  ring

private lemma inner_toEuclideanLin_transpose
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ κ) :
    ⟪A.toEuclideanLin x, z⟫ = ⟪x, Aᵀ.toEuclideanLin z⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma toEuclideanLin_mul_apply
    {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (v : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i
  simp only [toEuclideanLin_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanLin_add_apply
    (M N : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (M + N).toEuclideanLin v = M.toEuclideanLin v + N.toEuclideanLin v := by
  ext i
  simp only [PiLp.add_apply, toEuclideanLin_coord, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  ext i
  simp

end PrivateGaussHelpers

/-- **Appendix A.3 quadratic completion of squares (lines 1144–1146)**. -/
theorem gaussian_likelihood_mul_prior_completion_of_squares
    {A : Matrix κ ι ℝ} {SigmaObs : Matrix κ κ ℝ} {Sigma0 : W → Matrix ι ι ℝ} {w : W}
    (hSigmaObs : SigmaObs.PosDef) (hSigma0w : (Sigma0 w).PosDef)
    (y : EuclideanSpace ℝ κ) (μ₀ : W → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    -(1 / 2) * ⟪A.toEuclideanLin x - y, SigmaObs⁻¹.toEuclideanLin (A.toEuclideanLin x - y)⟫ -
        (1 / 2) * ⟪x - μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (x - μ₀ w)⟫ =
      -(1 / 2) * ⟪x - gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w,
          (gaussPosteriorPrecision A SigmaObs Sigma0 w).toEuclideanLin
            (x - gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w)⟫ +
        (1 / 2) * ⟪gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w,
          (gaussPosteriorPrecision A SigmaObs Sigma0 w).toEuclideanLin
            (gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w)⟫ -
        (1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫ -
        (1 / 2) * ⟪μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫ := by
  set P := gaussPosteriorPrecision A SigmaObs Sigma0 w
  set μ := gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w
  have hP : P.PosDef := gaussPosteriorPrecision_posDef hSigmaObs hSigma0w
  have hPμ : P.toEuclideanLin μ =
      Aᵀ.toEuclideanLin (SigmaObs⁻¹.toEuclideanLin y) + (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w) := by
    dsimp only [μ, gaussPosteriorMean, gaussPosteriorCov]
    rw [← toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv P hP.det_pos.ne'.isUnit, toEuclideanLin_one_apply]
  have hquad1 :
      ⟪A.toEuclideanLin x - y, SigmaObs⁻¹.toEuclideanLin (A.toEuclideanLin x - y)⟫ =
        ⟪x, (Aᵀ * SigmaObs⁻¹ * A).toEuclideanLin x⟫ -
          2 * ⟪x, Aᵀ.toEuclideanLin (SigmaObs⁻¹.toEuclideanLin y)⟫ +
          ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫ := by
    rw [quad_sub_expand hSigmaObs.inv.isHermitian,
      inner_toEuclideanLin_transpose A x (SigmaObs⁻¹.toEuclideanLin y)]
    have hconj : ⟪A.toEuclideanLin x, SigmaObs⁻¹.toEuclideanLin (A.toEuclideanLin x)⟫ =
        ⟪x, (Aᵀ * SigmaObs⁻¹ * A).toEuclideanLin x⟫ := by
      simpa using Matrix.inner_toEuclideanLin_toEuclideanLin A SigmaObs⁻¹ x
    rw [hconj]
  have hquad2 :
      ⟪x - μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (x - μ₀ w)⟫ =
        ⟪x, (Sigma0 w)⁻¹.toEuclideanLin x⟫ - 2 * ⟪x, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫ +
          ⟪μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫ :=
    quad_sub_expand hSigma0w.inv.isHermitian x (μ₀ w)
  have hquadP :
      ⟪x - μ, P.toEuclideanLin (x - μ)⟫ =
        ⟪x, (Aᵀ * SigmaObs⁻¹ * A).toEuclideanLin x⟫ + ⟪x, (Sigma0 w)⁻¹.toEuclideanLin x⟫ -
          2 * (⟪x, Aᵀ.toEuclideanLin (SigmaObs⁻¹.toEuclideanLin y)⟫ +
            ⟪x, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫) +
          ⟪μ, P.toEuclideanLin μ⟫ := by
    rw [quad_sub_expand hP.isHermitian x μ, hPμ, inner_add_right]
    have hPx : ⟪x, P.toEuclideanLin x⟫ =
        ⟪x, (Aᵀ * SigmaObs⁻¹ * A).toEuclideanLin x⟫ + ⟪x, (Sigma0 w)⁻¹.toEuclideanLin x⟫ := by
      dsimp only [P, gaussPosteriorPrecision]
      rw [toEuclideanLin_add_apply, inner_add_right]
    rw [hPx]
  rw [hquad1, hquad2, hquadP]; ring

/-- **Pointwise Gaussian likelihood × prior factorization (Appendix A.3)**. -/
theorem gaussian_likelihood_mul_prior_eq
    {A : Matrix κ ι ℝ} {SigmaObs : Matrix κ κ ℝ} {Sigma0 : W → Matrix ι ι ℝ} {w : W}
    (hSigmaObs : SigmaObs.PosDef) (hSigma0w : (Sigma0 w).PosDef)
    (y : EuclideanSpace ℝ κ) (μ₀ : W → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) SigmaObs y *
        TauCeti.Probability.multivariateGaussianPDFReal (μ₀ w) (Sigma0 w) x =
      ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫) *
          gaussPosteriorMixingLike A SigmaObs y μ₀ Sigma0 w) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w)
          (gaussPosteriorCov A SigmaObs Sigma0 w) x := by
  set P := gaussPosteriorPrecision A SigmaObs Sigma0 w
  set Sigma := gaussPosteriorCov A SigmaObs Sigma0 w
  set μ := gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w
  have hP : P.PosDef := gaussPosteriorPrecision_posDef hSigmaObs hSigma0w
  have hSigma : Sigma.PosDef := gaussPosteriorCov_posDef hSigmaObs hSigma0w
  have hSigmainv : Sigma⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hP.det_pos.ne'.isUnit
  have hinner_symm :
      ⟪y - A.toEuclideanLin x, SigmaObs⁻¹.toEuclideanLin (y - A.toEuclideanLin x)⟫ =
        ⟪A.toEuclideanLin x - y, SigmaObs⁻¹.toEuclideanLin (A.toEuclideanLin x - y)⟫ := by
    rw [show y - A.toEuclideanLin x = -(A.toEuclideanLin x - y) by abel,
      map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hdet_fac :
      Real.sqrt (Sigma.det / (Sigma0 w).det) * Sigma.det ^ (-(1 : ℝ) / 2) =
        (Sigma0 w).det ^ (-(1 : ℝ) / 2) := by
    have h1 : 0 < Sigma.det := hSigma.det_pos
    have h2 : 0 < (Sigma0 w).det := hSigma0w.det_pos
    rw [Real.sqrt_div h1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      div_eq_mul_inv, ← Real.rpow_neg h2.le]
    have hpow : Sigma.det ^ ((1 : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h1]; norm_num
    calc (Sigma.det ^ ((1 : ℝ) / 2) * (Sigma0 w).det ^ (-((1 : ℝ) / 2))) *
            Sigma.det ^ (-(1 : ℝ) / 2)
        = (Sigma.det ^ ((1 : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2)) *
            (Sigma0 w).det ^ (-((1 : ℝ) / 2)) := by ring
      _ = (Sigma0 w).det ^ (-(1 : ℝ) / 2) := by rw [hpow, one_mul]; congr 1; ring
  have hexp_fac :
      Real.exp
          (-⟪y - A.toEuclideanLin x, SigmaObs⁻¹.toEuclideanLin (y - A.toEuclideanLin x)⟫ / 2) *
          Real.exp (-⟪x - μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (x - μ₀ w)⟫ / 2) =
        Real.exp (-(1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫) *
          Real.exp ((1 / 2) * ⟪μ, P.toEuclideanLin μ⟫ -
            (1 / 2) * ⟪μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫) *
          Real.exp (-⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hinner_symm, hSigmainv]
    have hcs :=
      gaussian_likelihood_mul_prior_completion_of_squares (A := A) hSigmaObs hSigma0w y μ₀ x
    linarith
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, gaussPosteriorMixingLike_apply]
  change ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2) *
      Real.exp
        (-⟪y - A.toEuclideanLin x, SigmaObs⁻¹.toEuclideanLin (y - A.toEuclideanLin x)⟫ / 2)) *
    ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Sigma0 w).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x - μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (x - μ₀ w)⟫ / 2)) =
    ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫) *
      (Real.sqrt (Sigma.det / (Sigma0 w).det) *
        Real.exp ((1 / 2) * ⟪μ, P.toEuclideanLin μ⟫ -
          (1 / 2) * ⟪μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫))) *
    ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ / 2))
  calc _ = ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2)) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Sigma0 w).det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-⟪y - A.toEuclideanLin x,
              SigmaObs⁻¹.toEuclideanLin (y - A.toEuclideanLin x)⟫ / 2) *
            Real.exp (-⟪x - μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (x - μ₀ w)⟫ / 2)) := by ring
    _ = ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2)) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (Real.sqrt (Sigma.det / (Sigma0 w).det) * Sigma.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫) *
            Real.exp ((1 / 2) * ⟪μ, P.toEuclideanLin μ⟫ -
              (1 / 2) * ⟪μ₀ w, (Sigma0 w)⁻¹.toEuclideanLin (μ₀ w)⟫) *
            Real.exp (-⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ / 2)) := by
          rw [hdet_fac, hexp_fac]
    _ = _ := by ring

/-- **Closed-form component marginal likelihood (Appendix A.3, lines 1150–1156)**. -/
theorem integral_gaussian_likelihood_mul_prior_eq
    {A : Matrix κ ι ℝ} {SigmaObs : Matrix κ κ ℝ} {Sigma0 : W → Matrix ι ι ℝ} {w : W}
    (hSigmaObs : SigmaObs.PosDef) (hSigma0w : (Sigma0 w).PosDef)
    (y : EuclideanSpace ℝ κ) (μ₀ : W → EuclideanSpace ℝ ι) :
    (∫ x : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) SigmaObs y *
          TauCeti.Probability.multivariateGaussianPDFReal (μ₀ w) (Sigma0 w) x) =
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫) *
        gaussPosteriorMixingLike A SigmaObs y μ₀ Sigma0 w := by
  set μ := gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w
  set Sigma := gaussPosteriorCov A SigmaObs Sigma0 w
  have hSigma : Sigma.PosDef := gaussPosteriorCov_posDef hSigmaObs hSigma0w
  have hlint : ∫⁻ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDF μ Sigma x = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hSigma μ, measure_univ]
  have hint_one : ∫ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal μ Sigma x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ Sigma))
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ Sigma).aestronglyMeasurable]
    simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
    rw [hlint, ENNReal.toReal_one]
  simp_rw [gaussian_likelihood_mul_prior_eq hSigmaObs hSigma0w y μ₀]
  rw [integral_const_mul, hint_one, mul_one]

/-- **Proposition 3 (`\label{prop:Gauss_pos_mix,eq:pos_comp}` — posterior component density)**. -/
theorem gaussianPosteriorComponent_eq
    {A : Matrix κ ι ℝ} {SigmaObs : Matrix κ κ ℝ} {Sigma0 : W → Matrix ι ι ℝ} {w : W}
    (hSigmaObs : SigmaObs.PosDef) (hSigma0w : (Sigma0 w).PosDef)
    (y : EuclideanSpace ℝ κ) (μ₀ : W → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    posteriorComponentDensity volume
        (fun x' ↦
          TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x') SigmaObs y)
        (gaussianMixtureComponentPDF μ₀ Sigma0) w x =
      TauCeti.Probability.multivariateGaussianPDFReal
        (gaussPosteriorMean A SigmaObs y μ₀ Sigma0 w)
        (gaussPosteriorCov A SigmaObs Sigma0 w) x := by
  have hSigma : (gaussPosteriorCov A SigmaObs Sigma0 w).PosDef :=
    gaussPosteriorCov_posDef hSigmaObs hSigma0w
  have hlike_pos : 0 < gaussPosteriorMixingLike A SigmaObs y μ₀ Sigma0 w := by
    rw [gaussPosteriorMixingLike_apply]
    have hdet : 0 < (gaussPosteriorCov A SigmaObs Sigma0 w).det / (Sigma0 w).det :=
      div_pos hSigma.det_pos hSigma0w.det_pos
    positivity
  have hC_pos :
      0 < (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫) *
        gaussPosteriorMixingLike A SigmaObs y μ₀ Sigma0 w := by
    have hdet_obs : 0 < SigmaObs.det := hSigmaObs.det_pos
    positivity
  simp only [posteriorComponentDensity_apply, gaussianMixtureComponentPDF_apply]
  rw [gaussian_likelihood_mul_prior_eq hSigmaObs hSigma0w y μ₀ x,
    integral_gaussian_likelihood_mul_prior_eq hSigmaObs hSigma0w y μ₀,
    mul_div_cancel_left₀ _ hC_pos.ne']

/-- **Proposition 3 (`\label{prop:Gauss_pos_mix,eq:pos_mixing,eq:pos_mixing_like}` — posterior
mixing density)**. -/
theorem gaussianPosteriorMixing_eq
    [MeasurableSpace W] {ψ₀ : Measure W}
    {A : Matrix κ ι ℝ} {SigmaObs : Matrix κ κ ℝ} {Sigma0 : W → Matrix ι ι ℝ}
    (hSigmaObs : SigmaObs.PosDef) (hSigma0 : ∀ w, (Sigma0 w).PosDef)
    (y : EuclideanSpace ℝ κ) (μ₀ : W → EuclideanSpace ℝ ι) (πW : W → ℝ)
    (hZ : 0 < ∫ x',
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x') SigmaObs y *
        gaussianMixtureDensity ψ₀ μ₀ Sigma0 πW x') :
    ∃ c : ℝ, 0 < c ∧ ∀ w,
      posteriorMixingDensity volume ψ₀
          (fun x' ↦
            TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x') SigmaObs y)
          (gaussianMixtureComponentPDF μ₀ Sigma0) πW w =
        c * (gaussPosteriorMixingLike A SigmaObs y μ₀ Sigma0 w * πW w) := by
  set C₀ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * SigmaObs.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * ⟪y, SigmaObs⁻¹.toEuclideanLin y⟫)
  set Z := ∫ x',
    TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x') SigmaObs y *
      gaussianMixtureDensity ψ₀ μ₀ Sigma0 πW x'
  have hdet_obs : 0 < SigmaObs.det := hSigmaObs.det_pos
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ / Z, div_pos hC₀_pos hZ, fun w ↦ ?_⟩
  simp only [posteriorMixingDensity_apply, gaussianMixtureComponentPDF_apply]
  have hint := integral_gaussian_likelihood_mul_prior_eq (A := A) hSigmaObs (hSigma0 w) y μ₀
  dsimp only [Z]
  simp_rw [gaussianMixtureDensity_apply]
  rw [hint]
  dsimp only [C₀]
  ring

end GaussianPosteriorMixture

end Papers.arxiv_2408_16594
