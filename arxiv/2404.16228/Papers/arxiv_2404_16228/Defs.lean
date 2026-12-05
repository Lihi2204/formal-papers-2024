module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryan Martin,
"Which statistical hypotheses are afflicted with false confidence?",
arXiv:2404.16228 (v1), https://arxiv.org/abs/2404.16228.
Original paper copyright (c) 2024 Ryan Martin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2404_16228/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Formal Bayes Posteriors, Co-Convex Superlevel Hypotheses, and Noloco Geometry

This module develops the measure-theoretic, convex-analytic, and Euclidean geometric foundations for
Ryan Martin, *Which statistical hypotheses are afflicted with false confidence?*
(arXiv:2404.16228v1, https://arxiv.org/abs/2404.16228):

1. **Formal Bayes and flat-prior Gaussian posteriors**: normalized density-weighted posterior
   measures `bayesPosteriorMeasure`, their real-valued integral ratio representation, the
   unnormalized Gaussian likelihood kernel `gaussianLikelihoodKernel`, the flat-prior multivariate
   Gaussian posterior `gaussianPosteriorIM`, and the exact identity identifying the flat-prior Bayes
   posterior under `volume` with `gaussianPosteriorIM`.
2. **Co-convex superlevel hypotheses and strict Jensen inequality**: strict superlevel hypotheses
   `superlevelHyp`, real affine maps `IsAffineFn`, global continuity and Riesz subgradient existence
   for finite-dimensional convex functions on `Set.univ`, strict Jensen inequality for non-affine
   convex functions under positive-definite multivariate Gaussian measures, and strictly positive
   Gaussian probability of hitting a non-affine convex superlevel hypothesis.
3. **Supporting half-spaces and $\vartheta$-noloco geometry**: closed supporting half-spaces
   `supportingHalfSpace`, complementary open linear half-space hypotheses `linearHalfSpaceHyp`,
   supporting normal vectors `IsSupportingNormalAt`, non-linear local convexity (`IsNolocoAt`),
   infinite Lebesgue volume of supporting half-spaces, supporting normal existence at boundary
   points of convex sets, and the bounded convex $\vartheta$-noloco criterion.

## Main declarations

All declarations below lie in the `Papers.arxiv_2404_16228` namespace:

- `bayesPosteriorMeasure`, `isProbabilityMeasure_bayesPosteriorMeasure`,
  `bayesPosteriorMeasure_real_eq_div_integral`
- `gaussianLikelihoodKernel`, `gaussianPosteriorIM`,
  `isProbabilityMeasure_gaussianPosteriorIM`,
  `bayesPosteriorMeasure_volume_gaussianLikelihoodKernel_eq`
- `superlevelHyp`, `convex_compl_superlevelHyp`, `IsAffineFn`, `IsAffineFn.convexOn_univ`,
  `continuous_of_convexOn_univ`, `exists_riesz_subgradient_of_convexOn_univ`,
  `isOpen_superlevelHyp`, `measurableSet_superlevelHyp`, `strict_jensen_multivariateGaussian`,
  `multivariateGaussian_superlevelHyp_pos`
- `supportingHalfSpace`, `linearHalfSpaceHyp`, `IsSupportingNormalAt`, `IsNolocoAt`,
  `mem_frontier_of_mem_of_isSupportingNormalAt`, `IsNolocoAt.of_isSupportingNormalAt`,
  `volume_supportingHalfSpace_eq_top`, `exists_isSupportingNormalAt_of_convex_of_mem_frontier`,
  `isNolocoAt_of_convex_of_isBounded`

## Source correspondence

- Equation (1) (`imfc.tex:208-211`) — `bayesPosteriorMeasure`,
  `bayesPosteriorMeasure_real_eq_div_integral`
- Equation (3) (`imfc.tex:241-247`) — `gaussianLikelihoodKernel`,
  `gaussianPosteriorIM`, `bayesPosteriorMeasure_volume_gaussianLikelihoodKernel_eq`
- Equation (4) and Section 3 strict Jensen argument (`imfc.tex:250-255`) —
  `superlevelHyp`, `convex_compl_superlevelHyp`, `IsAffineFn`, `continuous_of_convexOn_univ`,
  `exists_riesz_subgradient_of_convexOn_univ`, `strict_jensen_multivariateGaussian`,
  `multivariateGaussian_superlevelHyp_pos`
- Section 3 $\vartheta$-noloco definition and supporting half-spaces (`imfc.tex:257`,
  `imfc.tex:279-280`) — `supportingHalfSpace`, `linearHalfSpaceHyp`, `IsSupportingNormalAt`,
  `IsNolocoAt`, `volume_supportingHalfSpace_eq_top`,
  `exists_isSupportingNormalAt_of_convex_of_mem_frontier`, `isNolocoAt_of_convex_of_isBounded`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2404_16228

/-! ### Formal Bayes posterior and flat-prior Gaussian posterior -/

section BayesPosterior

variable {Sample Param : Type*} [MeasurableSpace Param]

/-- The formal Bayes posterior measure $\Pi_x$ obtained by weighting a default prior measure `prior`
by a nonnegative extended-real likelihood $L_x$ and normalizing by
`prior.withDensity (L x) Set.univ` on the whole parameter space. -/
noncomputable def bayesPosteriorMeasure (prior : Measure Param) (L : Sample → Param → ℝ≥0∞)
    (x : Sample) : Measure Param :=
  (prior.withDensity (L x) Set.univ)⁻¹ • prior.withDensity (L x)

lemma bayesPosteriorMeasure_def (prior : Measure Param) (L : Sample → Param → ℝ≥0∞) (x : Sample) :
    bayesPosteriorMeasure prior L x =
      (prior.withDensity (L x) Set.univ)⁻¹ • prior.withDensity (L x) := rfl

@[simp, grind =]
lemma bayesPosteriorMeasure_apply (prior : Measure Param) (L : Sample → Param → ℝ≥0∞)
    (x : Sample) (H : Set Param) :
    bayesPosteriorMeasure prior L x H =
      (prior.withDensity (L x) Set.univ)⁻¹ * prior.withDensity (L x) H := by
  simp [bayesPosteriorMeasure_def]

/-- When the marginal likelihood mass $\int L_x \, d\Pi$ is nonzero and finite, the formal Bayes
posterior `bayesPosteriorMeasure prior L x` is a probability measure. -/
theorem isProbabilityMeasure_bayesPosteriorMeasure {prior : Measure Param}
    {L : Sample → Param → ℝ≥0∞} {x : Sample}
    (h₀ : prior.withDensity (L x) Set.univ ≠ 0) (htop : prior.withDensity (L x) Set.univ ≠ ⊤) :
    IsProbabilityMeasure (bayesPosteriorMeasure prior L x) :=
  ⟨by rw [bayesPosteriorMeasure_apply, ENNReal.inv_mul_cancel h₀ htop]⟩

/-- Real-valued integral ratio formula for `bayesPosteriorMeasure` driven by a nonnegative
integrable likelihood $l_x$ with strictly positive marginal integral. -/
theorem bayesPosteriorMeasure_real_eq_div_integral {prior : Measure Param}
    {l : Sample → Param → ℝ} {x : Sample} {H : Set Param}
    (hl_nonneg : ∀ θ, 0 ≤ l x θ) (hl_int : Integrable (l x) prior)
    (hl_pos : 0 < ∫ θ, l x θ ∂prior) (hH : MeasurableSet H) :
    (bayesPosteriorMeasure prior (fun y θ ↦ ENNReal.ofReal (l y θ)) x).real H =
      (∫ θ in H, l x θ ∂prior) / ∫ θ, l x θ ∂prior := by
  have h_univ : prior.withDensity (fun θ ↦ ENNReal.ofReal (l x θ)) Set.univ =
      ENNReal.ofReal (∫ θ, l x θ ∂prior) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hl_int (.of_forall hl_nonneg)]
  have h_set : prior.withDensity (fun θ ↦ ENNReal.ofReal (l x θ)) H =
      ENNReal.ofReal (∫ θ in H, l x θ ∂prior) := by
    rw [withDensity_apply _ hH,
      ← ofReal_integral_eq_lintegral_ofReal hl_int.integrableOn (.of_forall hl_nonneg)]
  have hH_nonneg : 0 ≤ ∫ θ in H, l x θ ∂prior :=
    setIntegral_nonneg hH (fun θ _ ↦ hl_nonneg θ)
  rw [Measure.real, bayesPosteriorMeasure_apply, h_univ, h_set,
    ← ENNReal.ofReal_inv_of_pos hl_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hl_pos.le),
    inv_mul_eq_div, ENNReal.toReal_ofReal (div_nonneg hH_nonneg hl_pos.le)]

end BayesPosterior

section GaussianPosterior

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unnormalized Gaussian likelihood kernel
$\theta \mapsto \exp(-\frac{1}{2}\langle x - \theta, S^{-1}(x - \theta)\rangle)$ on
`EuclideanSpace ℝ ι` for a fixed covariance matrix $S$. -/
noncomputable def gaussianLikelihoodKernel (S : Matrix ι ι ℝ)
    (x θ : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫ / 2)

lemma gaussianLikelihoodKernel_def (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) :
    gaussianLikelihoodKernel S x θ = Real.exp (-⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫ / 2) := rfl

/-- The unnormalized Gaussian likelihood kernel is everywhere strictly positive. -/
theorem gaussianLikelihoodKernel_pos (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) :
    0 < gaussianLikelihoodKernel S x θ :=
  Real.exp_pos _

/-- The unnormalized Gaussian likelihood kernel is everywhere nonnegative. -/
theorem gaussianLikelihoodKernel_nonneg (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) :
    0 ≤ gaussianLikelihoodKernel S x θ :=
  (gaussianLikelihoodKernel_pos S x θ).le

/-- The flat-prior Gaussian posterior inferential model $\Pi_x = \mathsf{N}(x, S)$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def gaussianPosteriorIM (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian x S

lemma gaussianPosteriorIM_def (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gaussianPosteriorIM S x = multivariateGaussian x S := rfl

/-- For every covariance parameter $S$ and observation $x$, `gaussianPosteriorIM S x` is a
probability measure. -/
instance isProbabilityMeasure_gaussianPosteriorIM (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : IsProbabilityMeasure (gaussianPosteriorIM S x) := by
  rw [gaussianPosteriorIM_def]
  infer_instance

/-- Updating Lebesgue `volume` on `EuclideanSpace ℝ ι` by `gaussianLikelihoodKernel S` via formal
Bayes's rule yields `gaussianPosteriorIM S x` whenever $S$ is positive definite. -/
theorem bayesPosteriorMeasure_volume_gaussianLikelihoodKernel_eq {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    bayesPosteriorMeasure volume (fun y θ ↦ ENNReal.ofReal (gaussianLikelihoodKernel S y θ)) x =
      gaussianPosteriorIM S x := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hdet : 0 < S.det := hS.det_pos
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  let c₀ : ℝ≥0∞ := ENNReal.ofReal c
  have hc₀_ne_zero : c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc₀_ne_top : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  let K : EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun θ ↦ ENNReal.ofReal (gaussianLikelihoodKernel S x θ)
  have hpdf : TauCeti.Probability.multivariateGaussianPDF x S = fun θ ↦ c₀ * K θ := by
    ext θ
    have hsymm : ⟪θ - x, S⁻¹.toEuclideanLin (θ - x)⟫ =
        ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫ := by
      have hneg : θ - x = -(x - θ) := (neg_sub x θ).symm
      rw [hneg, map_neg, inner_neg_neg]
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDF_def x S) θ,
      congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def x S) θ,
      hsymm, ← ENNReal.ofReal_mul hc_pos.le]
    rfl
  have hwd : multivariateGaussian x S = c₀ • volume.withDensity K := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS x, hpdf]
    exact withDensity_smul' (μ := volume) c₀ K hc₀_ne_top
  have huniv : c₀ * volume.withDensity K Set.univ = 1 := by
    have h1 : (multivariateGaussian x S) Set.univ = 1 := measure_univ
    rwa [hwd, smul_apply, smul_eq_mul] at h1
  have hZ : volume.withDensity K Set.univ = c₀⁻¹ := by
    calc
      volume.withDensity K Set.univ
          = (c₀⁻¹ * c₀) * volume.withDensity K Set.univ := by
            rw [ENNReal.inv_mul_cancel hc₀_ne_zero hc₀_ne_top, one_mul]
      _ = c₀⁻¹ * (c₀ * volume.withDensity K Set.univ) := mul_assoc _ _ _
      _ = c₀⁻¹ := by rw [huniv, mul_one]
  rw [bayesPosteriorMeasure_def, gaussianPosteriorIM_def, hwd]
  change (volume.withDensity K Set.univ)⁻¹ • volume.withDensity K = c₀ • volume.withDensity K
  rw [hZ, inv_inv]

end GaussianPosterior

/-! ### Co-convex superlevel hypotheses and strict Jensen inequality -/

section SuperlevelHyp

/-- The strict superlevel hypothesis $H_\varphi = \{\theta \mid \varphi(\Theta) < \varphi(\theta)\}$
associated with a scalar functional $\varphi$ at parameter value $\Theta$. -/
def superlevelHyp {Param : Type*} (φ : Param → ℝ) (Θ : Param) : Set Param :=
  {θ : Param | φ Θ < φ θ}

lemma superlevelHyp_def {Param : Type*} (φ : Param → ℝ) (Θ : Param) :
    superlevelHyp φ Θ = {θ : Param | φ Θ < φ θ} := rfl

@[simp, grind =]
lemma mem_superlevelHyp_iff {Param : Type*} {φ : Param → ℝ} {Θ θ : Param} :
    θ ∈ superlevelHyp φ Θ ↔ φ Θ < φ θ := Iff.rfl

/-- The true parameter $\Theta$ never belongs to its own strict superlevel hypothesis
`superlevelHyp φ Θ`. -/
@[grind .]
theorem notMem_superlevelHyp_self {Param : Type*} (φ : Param → ℝ) (Θ : Param) :
    Θ ∉ superlevelHyp φ Θ := by
  simp

/-- The complement of `superlevelHyp φ Θ` is the sublevel set $\{\theta \mid \varphi(\theta) \le
\varphi(\Theta)\}$. -/
theorem compl_superlevelHyp_eq {Param : Type*} (φ : Param → ℝ) (Θ : Param) :
    (superlevelHyp φ Θ)ᶜ = {θ : Param | φ θ ≤ φ Θ} := by
  ext θ
  simp

/-- When $\varphi$ is convex on the whole space, `superlevelHyp φ Θ` is co-convex: its complement
is a convex set. -/
theorem convex_compl_superlevelHyp {Param : Type*} [AddCommMonoid Param] [SMul ℝ Param]
    {φ : Param → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (Θ : Param) :
    Convex ℝ (superlevelHyp φ Θ)ᶜ := by
  simpa [compl_superlevelHyp_eq] using hφ.convex_le (φ Θ)

end SuperlevelHyp

section AffineAndSubgradient

/-- Predicate stating that $\varphi : E \to \mathbb{R}$ is an affine functional, i.e., a real-linear
form plus a constant offset. -/
def IsAffineFn {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E → ℝ) : Prop :=
  ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, φ x = L x + c

lemma isAffineFn_def {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E → ℝ) :
    IsAffineFn φ = ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, φ x = L x + c := rfl

@[simp, grind =]
lemma isAffineFn_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {φ : E → ℝ} :
    IsAffineFn φ ↔ ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, φ x = L x + c := Iff.rfl

/-- Every real-valued affine functional on a real module is convex on `Set.univ`. -/
theorem IsAffineFn.convexOn_univ {E : Type*} [AddCommGroup E] [Module ℝ E] {φ : E → ℝ}
    (hφ : IsAffineFn φ) : ConvexOn ℝ Set.univ φ := by
  rcases hφ with ⟨L, c, hL⟩
  have hfun : φ = (L : E → ℝ) + fun _ ↦ c := funext hL
  rw [hfun]
  exact (L.convexOn convex_univ).add_const c

/-- Every real-valued function convex on all of a finite-dimensional real normed space is globally
continuous. -/
theorem continuous_of_convexOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Continuous φ :=
  continuousOn_univ.mp (by simpa using hφ.continuousOn_interior)

/-- On a finite-dimensional real normed space, the superlevel hypothesis `superlevelHyp φ Θ` of a
globally convex functional $\varphi$ is open. -/
theorem isOpen_superlevelHyp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (Θ : E) :
    IsOpen (superlevelHyp φ Θ) :=
  isOpen_lt continuous_const (continuous_of_convexOn_univ hφ)

/-- On an opens-measurable finite-dimensional real normed space, `superlevelHyp φ Θ` is measurable
whenever $\varphi$ is globally convex. -/
theorem measurableSet_superlevelHyp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (Θ : E) :
    MeasurableSet (superlevelHyp φ Θ) :=
  (isOpen_superlevelHyp hφ Θ).measurableSet

/-- Every real-valued function convex on all of a finite-dimensional real inner product space admits
a global Riesz subgradient at every point $x_0$. -/
theorem exists_riesz_subgradient_of_convexOn_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x₀ : E) :
    ∃ g : E, ∀ x : E, φ x₀ + ⟪g, x - x₀⟫ ≤ φ x := by
  let S : Set (E × ℝ) := {p : E × ℝ | φ p.1 < p.2}
  have hS_conv : Convex ℝ S := by
    simpa [S] using hφ.convex_strict_epigraph
  have hφ_cont : Continuous φ := continuous_of_convexOn_univ hφ
  have hS_open : IsOpen S := isOpen_lt (hφ_cont.comp continuous_fst) continuous_snd
  have hx₀ : (x₀, φ x₀) ∉ S := by simp [S]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hS_conv hS_open hx₀
  have hdecomp : ∀ x : E, ∀ r : ℝ, f (x, r) = f (x, 0) + r * f (0, 1) := by
    intro x r
    have hpair : (x, r) = (x, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul]
  let α : ℝ := f (0, 1)
  have hα_pos : 0 < α := by
    have h1 : (x₀, φ x₀ + 1) ∈ S := by simp [S]
    have hlt := hf (x₀, φ x₀ + 1) h1
    rw [hdecomp x₀ (φ x₀), hdecomp x₀ (φ x₀ + 1)] at hlt
    dsimp [α]
    linarith
  have hsep : ∀ x : E, f (x₀, 0) + φ x₀ * α ≤ f (x, 0) + φ x * α := by
    intro x
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hmem : (x, φ x + δ / α) ∈ S := by
      simp only [S, Set.mem_ofPred_eq, lt_add_iff_pos_right]
      exact div_pos hδ hα_pos
    have hlt := hf (x, φ x + δ / α) hmem
    rw [hdecomp x₀ (φ x₀), hdecomp x (φ x + δ / α)] at hlt
    have hmul : (φ x + δ / α) * α = φ x * α + δ := by
      rw [add_mul, div_mul_cancel₀ _ hα_pos.ne']
    dsimp [α] at hlt
    linarith
  let L : StrongDual ℝ E := (-α⁻¹) • f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L, fun x ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have hL : L (x - x₀) = -α⁻¹ * (f (x, 0) - f (x₀, 0)) := by
    simp [L, ContinuousLinearMap.inl_apply, sub_eq_add_neg, ← map_neg, ← map_add]
  rw [hL]
  have hdiv : (f (x₀, 0) - f (x, 0)) / α ≤ φ x - φ x₀ := by
    rw [div_le_iff₀ hα_pos]
    linarith [hsep x]
  linarith [div_eq_mul_inv (f (x₀, 0) - f (x, 0)) α]

end AffineAndSubgradient

section StrictJensen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isOpenPosMeasure_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) :
    (multivariateGaussian Θ S).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS Θ,
    withDensity_apply _ hU.measurableSet]
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDF Θ S
  rw [← pos_iff_ne_zero, setLIntegral_pos_iff hmeas]
  have hsupp_all : Function.support (TauCeti.Probability.multivariateGaussianPDF Θ S) =
      Set.univ := by
    ext x
    simp [(TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos Θ x).ne']
  rw [hsupp_all, Set.univ_inter]
  exact hU.measure_pos volume hUne

/-- **Strict Jensen inequality for multivariate Gaussian laws**: if $S$ is positive definite and
$\varphi$ is convex on `EuclideanSpace ℝ ι`, non-affine, and integrable under
`multivariateGaussian Θ S`, then $\varphi(\Theta) < \int \varphi \, d\mathsf{N}(\Theta, S)$. -/
theorem strict_jensen_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hlin : ¬ IsAffineFn φ)
    (hint : Integrable φ (multivariateGaussian Θ S)) :
    φ Θ < ∫ x, φ x ∂multivariateGaussian Θ S := by
  let μ := multivariateGaussian Θ S
  have _ : μ.IsOpenPosMeasure := isOpenPosMeasure_multivariateGaussian hS Θ
  obtain ⟨g, hg⟩ := exists_riesz_subgradient_of_convexOn_univ hφ Θ
  let ψ : EuclideanSpace ℝ ι → ℝ := fun x ↦ φ Θ + ⟪g, x - Θ⟫
  have h_id : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) μ := IsGaussian.integrable_id
  have h_id_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ x - Θ) μ :=
    h_id.sub (integrable_const Θ)
  have h_lin_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪g, x - Θ⟫) μ :=
    (innerSL ℝ g).integrable_comp h_id_int
  have hψ_int : Integrable ψ μ := (integrable_const (φ Θ)).add h_lin_int
  have hψ_integral : ∫ x, ψ x ∂μ = φ Θ := by
    have h_zero : ∫ x, ⟪g, x - Θ⟫ ∂μ = 0 := by
      change ∫ x, (innerSL ℝ g) (x - Θ) ∂μ = 0
      rw [(innerSL ℝ g).integral_comp_comm h_id_int,
        integral_sub h_id (integrable_const Θ),
        integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self,
        map_zero]
    rw [integral_add (integrable_const (φ Θ)) h_lin_int, integral_const, probReal_univ, one_smul,
      h_zero, add_zero]
  let h : EuclideanSpace ℝ ι → ℝ := fun x ↦ φ x - ψ x
  have hh_nonneg : 0 ≤ h := fun x ↦ sub_nonneg.mpr (hg x)
  have hh_cont : Continuous h := (continuous_of_convexOn_univ hφ).sub (by fun_prop)
  have hh_int : Integrable h μ := hint.sub hψ_int
  have hh_exists_ne : ∃ x₁ : EuclideanSpace ℝ ι, h x₁ ≠ 0 := by
    by_contra! hh0
    apply hlin
    refine ⟨(innerSL ℝ g).toLinearMap, φ Θ - ⟪g, Θ⟫, fun x ↦ ?_⟩
    have hx : φ x - ψ x = 0 := hh0 x
    have hφx : φ x = φ Θ + ⟪g, x - Θ⟫ := sub_eq_zero.mp hx
    rw [hφx, inner_sub_right]
    change φ Θ + (⟪g, x⟫ - ⟪g, Θ⟫) = ⟪g, x⟫ + (φ Θ - ⟪g, Θ⟫)
    ring
  obtain ⟨x₁, hx₁⟩ := hh_exists_ne
  have hh_pos : 0 < ∫ x, h x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hh_cont hh_int hh_nonneg hx₁
  rw [integral_sub hint hψ_int, hψ_integral, sub_pos] at hh_pos
  exact hh_pos

/-- Under a positive-definite Gaussian sampling distribution $\mathsf{N}(\Theta, S)$, every
non-affine globally convex functional $\varphi$ gives a strict superlevel hypothesis
`superlevelHyp φ Θ` with strictly positive probability. -/
theorem multivariateGaussian_superlevelHyp_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hlin : ¬ IsAffineFn φ) :
    0 < (multivariateGaussian Θ S).real (superlevelHyp φ Θ) := by
  let μ := multivariateGaussian Θ S
  have _ : μ.IsOpenPosMeasure := isOpenPosMeasure_multivariateGaussian hS Θ
  have hopen : IsOpen (superlevelHyp φ Θ) := isOpen_superlevelHyp hφ Θ
  have hne : (superlevelHyp φ Θ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ x : EuclideanSpace ℝ ι, φ x ≤ φ Θ := by
      intro x
      by_contra hgt
      have hmem : x ∈ superlevelHyp φ Θ := not_le.mp hgt
      rw [hemp] at hmem
      exact hmem
    have hconst : ∀ x : EuclideanSpace ℝ ι, φ x = φ Θ := by
      intro x
      apply le_antisymm (hle x)
      have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • Θ - x) = Θ := by
        module
      have hconv := hφ.2 (Set.mem_univ x) (Set.mem_univ ((2 : ℝ) • Θ - x))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hmid] at hconv
      simp only [smul_eq_mul] at hconv
      linarith [hle ((2 : ℝ) • Θ - x)]
    exact hlin ⟨0, φ Θ, fun x ↦ by simp [hconst x]⟩
  have hμ_pos : 0 < μ (superlevelHyp φ Θ) := hopen.measure_pos μ hne
  exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)

end StrictJensen

/-! ### Supporting half-spaces and $\vartheta$-noloco geometry -/

section HalfSpaceDefs

variable {E : Type*} [AddCommGroup E] [Inner ℝ E]

/-- The closed supporting half-space $\{\theta \in E \mid \langle g, \theta - \vartheta \rangle \le
0\}$ at basepoint $\vartheta$ with outward normal vector $g$. -/
def supportingHalfSpace (g ϑ : E) : Set E :=
  {θ : E | ⟪g, θ - ϑ⟫ ≤ 0}

lemma supportingHalfSpace_def (g ϑ : E) :
    supportingHalfSpace g ϑ = {θ : E | ⟪g, θ - ϑ⟫ ≤ 0} := rfl

@[simp, grind =]
lemma mem_supportingHalfSpace_iff {g ϑ θ : E} :
    θ ∈ supportingHalfSpace g ϑ ↔ ⟪g, θ - ϑ⟫ ≤ 0 := Iff.rfl

/-- The complementary open linear half-space hypothesis
$\{\theta \in E \mid 0 < \langle g, \theta - \vartheta \rangle\}$ at basepoint $\vartheta$ with
normal vector $g$. -/
def linearHalfSpaceHyp (g ϑ : E) : Set E :=
  {θ : E | 0 < ⟪g, θ - ϑ⟫}

lemma linearHalfSpaceHyp_def (g ϑ : E) :
    linearHalfSpaceHyp g ϑ = {θ : E | 0 < ⟪g, θ - ϑ⟫} := rfl

@[simp, grind =]
lemma mem_linearHalfSpaceHyp_iff {g ϑ θ : E} :
    θ ∈ linearHalfSpaceHyp g ϑ ↔ 0 < ⟪g, θ - ϑ⟫ := Iff.rfl

@[simp, grind =]
lemma compl_supportingHalfSpace (g ϑ : E) :
    (supportingHalfSpace g ϑ)ᶜ = linearHalfSpaceHyp g ϑ := by
  ext θ
  simp

@[simp, grind =]
lemma compl_linearHalfSpaceHyp (g ϑ : E) :
    (linearHalfSpaceHyp g ϑ)ᶜ = supportingHalfSpace g ϑ := by
  ext θ
  simp

/-- Predicate stating that $g$ is a nonzero outward supporting normal vector for $G \subseteq E$ at
$\vartheta$, meaning $g \ne 0$ and $G \subseteq \{\theta \mid \langle g, \theta - \vartheta \rangle
\le 0\}$. -/
def IsSupportingNormalAt (G : Set E) (ϑ g : E) : Prop :=
  g ≠ 0 ∧ G ⊆ supportingHalfSpace g ϑ

lemma isSupportingNormalAt_def (G : Set E) (ϑ g : E) :
    IsSupportingNormalAt G ϑ g = (g ≠ 0 ∧ G ⊆ supportingHalfSpace g ϑ) := rfl

@[simp, grind =]
lemma isSupportingNormalAt_iff {G : Set E} {ϑ g : E} :
    IsSupportingNormalAt G ϑ g ↔ g ≠ 0 ∧ G ⊆ supportingHalfSpace g ϑ := Iff.rfl

end HalfSpaceDefs

section HalfSpaceTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every supporting half-space in a real normed inner product space is closed. -/
theorem isClosed_supportingHalfSpace (g ϑ : E) :
    IsClosed (supportingHalfSpace g ϑ) :=
  isClosed_le (by fun_prop) continuous_const

/-- Every open linear half-space hypothesis in a real normed inner product space is open. -/
theorem isOpen_linearHalfSpaceHyp (g ϑ : E) :
    IsOpen (linearHalfSpaceHyp g ϑ) :=
  isOpen_lt continuous_const (by fun_prop)

/-- Any point $\vartheta \in G$ admitting a supporting normal vector for $G$ at $\vartheta$ lies in
`frontier G`. -/
theorem mem_frontier_of_mem_of_isSupportingNormalAt {G : Set E} {ϑ g : E}
    (hmem : ϑ ∈ G) (hg : IsSupportingNormalAt G ϑ g) :
    ϑ ∈ frontier G := by
  refine ⟨subset_closure hmem, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg.1
  let t : ℝ := (ε / 2) / ‖g‖
  have ht : 0 < t := div_pos (half_pos hε) hgnorm
  let y : E := ϑ + t • g
  have hy_ball : y ∈ Metric.ball ϑ ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      div_mul_cancel₀ _ hgnorm.ne']
    linarith
  have hy_half : ⟪g, y - ϑ⟫ ≤ 0 := hg.2 (hball hy_ball)
  have hy_pos : 0 < ⟪g, y - ϑ⟫ := by
    dsimp [y]
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  exact hy_pos.not_ge hy_half

end HalfSpaceTopology

section HalfSpaceMeasurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Supporting half-spaces in an opens-measurable real inner product space are measurable. -/
theorem measurableSet_supportingHalfSpace (g ϑ : E) :
    MeasurableSet (supportingHalfSpace g ϑ) :=
  (isClosed_supportingHalfSpace g ϑ).measurableSet

/-- Linear half-space hypotheses in an opens-measurable real inner product space are measurable. -/
theorem measurableSet_linearHalfSpaceHyp (g ϑ : E) :
    MeasurableSet (linearHalfSpaceHyp g ϑ) :=
  (isOpen_linearHalfSpaceHyp g ϑ).measurableSet

end HalfSpaceMeasurable

section Noloco

/-- A subset $G \subseteq \mathbb{R}^D$ is *non-linear locally convex at $\vartheta$*
($\vartheta$-noloco) if $\vartheta \in G \cap \partial G$ and there exists a supporting normal
vector $g$ for $G$ at $\vartheta$ such that $G^c \cap \{\theta \mid \langle g, \theta - \vartheta
\rangle \le 0\}$ has nonzero Lebesgue measure. -/
def IsNolocoAt {ι : Type*} [Fintype ι] (G : Set (EuclideanSpace ℝ ι))
    (ϑ : EuclideanSpace ℝ ι) : Prop :=
  ϑ ∈ G ∧ ϑ ∈ frontier G ∧
    ∃ g : EuclideanSpace ℝ ι, IsSupportingNormalAt G ϑ g ∧
      volume (Gᶜ ∩ supportingHalfSpace g ϑ) ≠ 0

lemma isNolocoAt_def {ι : Type*} [Fintype ι] (G : Set (EuclideanSpace ℝ ι))
    (ϑ : EuclideanSpace ℝ ι) :
    IsNolocoAt G ϑ = (ϑ ∈ G ∧ ϑ ∈ frontier G ∧
      ∃ g : EuclideanSpace ℝ ι, IsSupportingNormalAt G ϑ g ∧
        volume (Gᶜ ∩ supportingHalfSpace g ϑ) ≠ 0) := rfl

@[simp, grind =]
lemma isNolocoAt_iff {ι : Type*} [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {ϑ : EuclideanSpace ℝ ι} :
    IsNolocoAt G ϑ ↔ ϑ ∈ G ∧ ϑ ∈ frontier G ∧
      ∃ g : EuclideanSpace ℝ ι, IsSupportingNormalAt G ϑ g ∧
        volume (Gᶜ ∩ supportingHalfSpace g ϑ) ≠ 0 := Iff.rfl

/-- Every set that is $\vartheta$-noloco contains $\vartheta$. -/
theorem IsNolocoAt.mem {ι : Type*} [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {ϑ : EuclideanSpace ℝ ι} (h : IsNolocoAt G ϑ) : ϑ ∈ G :=
  h.1

/-- Every set that is $\vartheta$-noloco contains $\vartheta$ in its topological frontier. -/
theorem IsNolocoAt.mem_frontier {ι : Type*} [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {ϑ : EuclideanSpace ℝ ι} (h : IsNolocoAt G ϑ) : ϑ ∈ frontier G :=
  h.2.1

/-- If $G$ is $\vartheta$-noloco, then $\vartheta$ does not belong to the complementary hypothesis
$H = G^c$. -/
theorem IsNolocoAt.notMem_compl {ι : Type*} [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {ϑ : EuclideanSpace ℝ ι} (h : IsNolocoAt G ϑ) : ϑ ∉ Gᶜ :=
  Set.notMem_compl_iff.mpr h.mem

/-- Constructor for `IsNolocoAt` deriving $\vartheta \in \partial G$ automatically from
$\vartheta \in G$ and `IsSupportingNormalAt G ϑ g`. -/
theorem IsNolocoAt.of_isSupportingNormalAt {ι : Type*} [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {ϑ g : EuclideanSpace ℝ ι}
    (hmem : ϑ ∈ G) (hg : IsSupportingNormalAt G ϑ g)
    (hvol : volume (Gᶜ ∩ supportingHalfSpace g ϑ) ≠ 0) :
    IsNolocoAt G ϑ :=
  ⟨hmem, mem_frontier_of_mem_of_isSupportingNormalAt hmem hg, g, hg, hvol⟩

/-- Every supporting half-space in `EuclideanSpace ℝ ι` with nonzero normal vector $g$ has infinite
Lebesgue volume. -/
theorem volume_supportingHalfSpace_eq_top {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (ϑ : EuclideanSpace ℝ ι) :
    volume (supportingHalfSpace g ϑ) = ⊤ := by
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let u : EuclideanSpace ℝ ι := -(‖g‖⁻¹ • g)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hgnorm.ne']
  have hgu : ⟪g, u⟫ = -‖g‖ := by
    dsimp [u]
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  let c : ℕ → EuclideanSpace ℝ ι := fun n ↦ ϑ + (3 * (n : ℝ) + 2) • u
  let B : ℕ → Set (EuclideanSpace ℝ ι) := fun n ↦ Metric.ball (c n) 1
  have hB_sub : ∀ n : ℕ, B n ⊆ supportingHalfSpace g ϑ := by
    intro n θ hθ
    rw [mem_supportingHalfSpace_iff]
    have hdist : ‖θ - c n‖ < 1 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hθ
    have hsplit : θ - ϑ = (3 * (n : ℝ) + 2) • u + (θ - c n) := by
      dsimp [c]
      abel
    rw [hsplit, inner_add_right, inner_smul_right, hgu]
    have hcs : ⟪g, θ - c n⟫ ≤ ‖g‖ * ‖θ - c n‖ := real_inner_le_norm g (θ - c n)
    have hlt : ‖g‖ * ‖θ - c n‖ < ‖g‖ * 1 := mul_lt_mul_of_pos_left hdist hgnorm
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hB_disj : Pairwise fun m n ↦ Disjoint (B m) (B n) := by
    intro m n hmn
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hdiff : c m - c n = (3 * ((m : ℝ) - (n : ℝ))) • u := by
      dsimp [c]
      module
    rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_three]
    have hmn_int : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    linarith
  have hball_pos : (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hB_vol : ∀ n : ℕ, volume (B n) = volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1) :=
    fun n ↦ Measure.addHaar_ball_center volume (c n) 1
  have hiUnion_sub : (⋃ n : ℕ, B n) ⊆ supportingHalfSpace g ϑ := Set.iUnion_subset hB_sub
  rw [← top_le_iff]
  calc
    (⊤ : ℝ≥0∞) = ∑' _ : ℕ, volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero hball_pos).symm
    _ = ∑' n : ℕ, volume (B n) := by simp_rw [hB_vol]
    _ = volume (⋃ n : ℕ, B n) :=
      (measure_iUnion hB_disj fun _ ↦ Metric.isOpen_ball.measurableSet).symm
    _ ≤ volume (supportingHalfSpace g ϑ) := measure_mono hiUnion_sub

/-- Every boundary point $\vartheta \in \partial G$ of a convex set $G$ in a nontrivial
finite-dimensional Euclidean space admits a nonzero outward supporting normal vector. -/
theorem exists_isSupportingNormalAt_of_convex_of_mem_frontier {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : Set (EuclideanSpace ℝ ι)} (hG : Convex ℝ G) {ϑ : EuclideanSpace ℝ ι}
    (hfr : ϑ ∈ frontier G) :
    ∃ g : EuclideanSpace ℝ ι, IsSupportingNormalAt G ϑ g := by
  have _ : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  rcases ne_or_eq (affineSpan ℝ G) ⊤ with hspan | hspan
  · have hϑ_span : ϑ ∈ affineSpan ℝ G :=
      (closure_minimal (subset_affineSpan ℝ G) (affineSpan ℝ G).isClosed_of_finiteDimensional) hfr.1
    set W : Submodule ℝ (EuclideanSpace ℝ ι) := (affineSpan ℝ G).direction with hW_def
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      apply hspan
      rw [← AffineSubspace.mk'_eq hϑ_span, ← hW_def, htop, AffineSubspace.mk'_top]
    have hWorth_ne_bot : Wᗮ ≠ ⊥ := by
      intro hbot
      apply hW_ne_top
      rw [← W.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
    obtain ⟨g, hgW, hg_ne⟩ := Wᗮ.exists_mem_ne_zero_of_ne_bot hWorth_ne_bot
    refine ⟨g, hg_ne, fun θ hθ ↦ ?_⟩
    rw [mem_supportingHalfSpace_iff]
    have hdiff : θ - ϑ ∈ W := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ G hθ) hϑ_span
    rw [(Submodule.mem_orthogonal' W g).mp hgW (θ - ϑ) hdiff]
  · have hGint : (interior G).Nonempty := hG.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
    obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hG hfr.2 hGint
    let g : EuclideanSpace ℝ ι := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm f
    have hg_ne : g ≠ 0 := by
      simpa [g] using hf_ne
    refine ⟨g, hg_ne, fun θ hθ ↦ ?_⟩
    rw [mem_supportingHalfSpace_iff]
    have hinner : ⟪g, θ - ϑ⟫ = f θ - f ϑ := by
      rw [← map_sub, InnerProductSpace.toDual_symm_apply]
    linarith [hf_le θ hθ]

/-- Every bounded convex set $G$ in a nontrivial finite-dimensional Euclidean space is
$\vartheta$-noloco at every point $\vartheta \in G \cap \partial G$. -/
theorem isNolocoAt_of_convex_of_isBounded {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : Set (EuclideanSpace ℝ ι)} (hG : Convex ℝ G) (hbdd : Bornology.IsBounded G)
    {ϑ : EuclideanSpace ℝ ι} (hmem : ϑ ∈ G) (hfr : ϑ ∈ frontier G) :
    IsNolocoAt G ϑ := by
  obtain ⟨g, hg⟩ := exists_isSupportingNormalAt_of_convex_of_mem_frontier hG hfr
  refine ⟨hmem, hfr, g, hg, fun hzero ↦ ?_⟩
  have hcov : supportingHalfSpace g ϑ ⊆ G ∪ (Gᶜ ∩ supportingHalfSpace g ϑ) := by
    intro θ hθ
    by_cases hθG : θ ∈ G
    · exact Or.inl hθG
    · exact Or.inr ⟨hθG, hθ⟩
  have htop : (⊤ : ℝ≥0∞) ≤ volume G := by
    calc
      (⊤ : ℝ≥0∞) = volume (supportingHalfSpace g ϑ) :=
        (volume_supportingHalfSpace_eq_top hg.1 ϑ).symm
      _ ≤ volume (G ∪ (Gᶜ ∩ supportingHalfSpace g ϑ)) := measure_mono hcov
      _ ≤ volume G + volume (Gᶜ ∩ supportingHalfSpace g ϑ) := measure_union_le _ _
      _ = volume G := by rw [hzero, add_zero]
  exact (hbdd.measure_lt_top (μ := volume)).not_ge htop

end Noloco

end Papers.arxiv_2404_16228
