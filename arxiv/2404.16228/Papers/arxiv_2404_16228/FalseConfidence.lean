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

public import PaperLib.Statistics.InferentialModel.FalseConfidence
public import Papers.arxiv_2404_16228.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Quantile

/-!
# False Confidence of $\vartheta$-Noloco and Co-Convex Hypotheses in Gaussian Models

This module formalizes the main false-confidence theory of Section 3 of Ryan Martin,
*Which statistical hypotheses are afflicted with false confidence?*
(arXiv:2404.16228v1, https://arxiv.org/abs/2404.16228):

1. **Closed-form linear half-space posterior and linear safety**: for a known positive-definite
   covariance matrix $S$ and nonzero normal vector $g$, the flat-prior Gaussian posterior
   probability `(gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ)` is given in closed form by
   $1 - \Phi(-\langle g, x - \Theta \rangle / \sqrt{\langle g, S g \rangle})$, has exact law
   `TauCeti.Probability.uniformMeasure 0 1` under $X \sim \mathsf{N}(\Theta, S)$, satisfies exact
   frequentist tail calibration at every $\alpha \in (0, 1)$, and is immune to false confidence at
   $\Theta$.
2. **Continuity and strict posterior lower bound**: for every subset $H \subseteq \mathbb{R}^D$,
   $x \mapsto \Pi_x(H)$ is continuous on `EuclideanSpace ℝ ι`, and whenever $G$ lies in a
   supporting half-space at $\Theta$ whose intersection with $G^c$ has positive Lebesgue measure,
   $\Pi_x(H_{\mathrm{lin}}) < \Pi_x(G^c)$ holds at every observation $x$.
3. **$\Theta$-noloco false confidence**: whenever $G$ is $\Theta$-noloco (`IsNolocoAt G Θ`), the
   pushforward sampling distribution of $\Pi_X(G^c)$ under $X \sim \mathsf{N}(\Theta, S)$ has
   cumulative distribution function strictly below $t$ at every $t \in (0, 1)$, strictly
   first-order stochastically dominates $\mathrm{Unif}(0, 1)$, violates frequentist tail
   calibration at every $\alpha \in (0, 1)$, and exhibits false confidence at $\Theta$.
4. **Sharp co-convexity criteria and boundary counterexamples**: strict convexity of
   $\varphi : \mathbb{R}^D \to \mathbb{R}$ implies that $(H_\varphi)^c$ is $\Theta$-noloco (and
   hence $H_\varphi$ has false confidence at $\Theta$) either when $D \ge 2$ or when $\varphi$ is
   coercive in $D \ge 1$; companion counterexamples `expCoordZero` (in dimensions $1$ and $2$) and
   `flatBottomQuadFn` establish sharpness of each hypothesis.

## Main declarations

All declarations below lie in the `Papers.arxiv_2404_16228` namespace:

- `gaussianPosterior_linearHalfSpaceHyp_eq`,
  `hasLaw_gaussianPosterior_linearHalfSpaceHyp_uniform`,
  `measureReal_gaussianPosterior_linearHalfSpaceHyp_ge_eq`,
  `not_hasFalseConfidenceAt_linearHalfSpaceHyp`
- `continuous_gaussianPosterior_real`,
  `gaussianPosterior_linearHalfSpaceHyp_lt`
- `cdf_gaussianPosterior_compl_lt_of_isNolocoAt`,
  `strictStochasticallyLt_uniform_gaussianPosterior_compl_of_isNolocoAt`,
  `alpha_lt_measureReal_gaussianPosterior_compl_ge_of_isNolocoAt`,
  `hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt`,
  `hasFalseConfidence_gaussianPosterior_compl_of_isNolocoAt`
- `isNolocoAt_compl_superlevelHyp_of_two_le_card_of_strictConvexOn`,
  `hasFalseConfidenceAt_superlevelHyp_of_two_le_card_of_strictConvexOn`,
  `isNolocoAt_compl_superlevelHyp_of_strictConvexOn_of_coercive`,
  `hasFalseConfidenceAt_superlevelHyp_of_strictConvexOn_of_coercive`
- `expCoordZero`,
  `superlevelHyp_expCoordZero_eq_linearHalfSpaceHyp`,
  `strictConvexOn_expCoordZero_fin_one`,
  `not_isAffineFn_expCoordZero_fin_one`,
  `not_isNolocoAt_compl_superlevelHyp_expCoordZero_fin_one`,
  `not_hasFalseConfidenceAt_superlevelHyp_expCoordZero_fin_one`,
  `convexOn_expCoordZero_fin_two`,
  `not_isAffineFn_expCoordZero_fin_two`,
  `not_isNolocoAt_compl_superlevelHyp_expCoordZero_fin_two`,
  `not_hasFalseConfidenceAt_superlevelHyp_expCoordZero_fin_two`,
  `flatBottomQuadFn`,
  `convexOn_flatBottomQuadFn`,
  `not_isAffineFn_flatBottomQuadFn`,
  `zero_mem_interior_compl_superlevelHyp_flatBottomQuadFn`,
  `not_isNolocoAt_compl_superlevelHyp_flatBottomQuadFn_zero`

## Source correspondence

- Linear hypothesis safety (`imfc.tex:188`) and Equation (5) (`imfc.tex:282-286`) —
  `gaussianPosterior_linearHalfSpaceHyp_eq`, `hasLaw_gaussianPosterior_linearHalfSpaceHyp_uniform`,
  `measureReal_gaussianPosterior_linearHalfSpaceHyp_ge_eq`,
  `not_hasFalseConfidenceAt_linearHalfSpaceHyp`
- Strict posterior lower bound (`imfc.tex:281`) — `continuous_gaussianPosterior_real`,
  `gaussianPosterior_linearHalfSpaceHyp_lt`
- Proposition 1 (`imfc.tex:273-287`) — `cdf_gaussianPosterior_compl_lt_of_isNolocoAt`,
  `strictStochasticallyLt_uniform_gaussianPosterior_compl_of_isNolocoAt`,
  `alpha_lt_measureReal_gaussianPosterior_compl_ge_of_isNolocoAt`,
  `hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt`,
  `hasFalseConfidence_gaussianPosterior_compl_of_isNolocoAt`
- Section 3 co-convexity remark (`imfc.tex:257`) —
  `isNolocoAt_compl_superlevelHyp_of_two_le_card_of_strictConvexOn`,
  `hasFalseConfidenceAt_superlevelHyp_of_two_le_card_of_strictConvexOn`,
  `isNolocoAt_compl_superlevelHyp_of_strictConvexOn_of_coercive`,
  `hasFalseConfidenceAt_superlevelHyp_of_strictConvexOn_of_coercive`,
  `expCoordZero`, `flatBottomQuadFn` (see `README.md` for boundary notes)
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_16228

/-! ### Closed-form linear half-space posterior and linear safety -/

section LinearHalfSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (S : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) :
    ⟪g, S.toEuclideanLin g⟫ = g.ofLp ⬝ᵥ S *ᵥ g.ofLp := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

private lemma inner_toEuclideanLin_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    0 < ⟪g, S.toEuclideanLin g⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  have hg' : g.ofLp ≠ 0 := fun h0 ↦ hg (WithLp.ofLp_injective 2 h0)
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hg'

private lemma map_innerSL_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (g m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).map (innerSL ℝ g) =
      gaussianReal ⟪g, m⟫ (⟪g, S.toEuclideanLin g⟫).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ g)]
  have hmean : (multivariateGaussian m S)[innerSL ℝ g] = ⟪g, m⟫ := by
    rw [(innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, innerSL_apply_apply]
  have hvar : Var[innerSL ℝ g; multivariateGaussian m S] = ⟪g, S.toEuclideanLin g⟫ := by
    change Var[fun u ↦ ⟪g, u⟫; multivariateGaussian m S] = ⟪g, S.toEuclideanLin g⟫
    rw [← covarianceBilin_self IsGaussian.memLp_two_id g,
      covarianceBilin_multivariateGaussian hS g g, inner_toEuclideanLin_eq_dotProduct_mulVec]
  rw [hmean, hvar]

/-- Closed-form expression for the flat-prior Gaussian posterior probability of an open linear
half-space hypothesis: for positive-definite covariance $S$ and nonzero normal vector $g$,
$\Pi_x(\{\theta \mid \langle g, \theta - \Theta \rangle > 0\}) =
1 - \Phi(-\langle g, x - \Theta \rangle / \sqrt{\langle g, S g \rangle})$. -/
theorem gaussianPosterior_linearHalfSpaceHyp_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (Θ x : EuclideanSpace ℝ ι) :
    (gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ) =
      1 - cdf (gaussianReal 0 1) (-⟪g, x - Θ⟫ / √⟪g, S.toEuclideanLin g⟫) := by
  have hpos : 0 < ⟪g, S.toEuclideanLin g⟫ := inner_toEuclideanLin_pos hS hg
  set v : ℝ≥0 := (⟪g, S.toEuclideanLin g⟫).toNNReal
  have hv_coe : (v : ℝ) = ⟪g, S.toEuclideanLin g⟫ := Real.coe_toNNReal _ hpos.le
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (hv_coe.trans_ne hpos.ne')
  have hset : linearHalfSpaceHyp g Θ = (innerSL ℝ g) ⁻¹' Ioi ⟪g, Θ⟫ := by
    ext θ
    simp [inner_sub_right, sub_pos]
  rw [gaussianPosteriorIM_def, hset,
    ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    map_innerSL_multivariateGaussian hS.posSemidef g x,
    Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one ⟪g, x⟫ hv_ne ⟪g, Θ⟫, hv_coe]
  have hnum : ⟪g, Θ⟫ - ⟪g, x⟫ = -⟪g, x - Θ⟫ := by
    rw [inner_sub_right]
    ring
  rw [hnum]

/-- Under the Gaussian sampling distribution $X \sim \mathsf{N}(\Theta, S)$ with positive-definite
covariance $S$, the flat-prior posterior probability of an open linear half-space hypothesis with
nonzero normal vector $g$ at $\Theta$ has exact law $\mathrm{Unif}(0, 1)$. -/
theorem hasLaw_gaussianPosterior_linearHalfSpaceHyp_uniform {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (Θ : EuclideanSpace ℝ ι) :
    HasLaw (fun x ↦ (gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ))
      (TauCeti.Probability.uniformMeasure 0 1) (multivariateGaussian Θ S) := by
  have hpos : 0 < ⟪g, S.toEuclideanLin g⟫ := inner_toEuclideanLin_pos hS hg
  let σ : ℝ := √⟪g, S.toEuclideanLin g⟫
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
  let v : ℝ≥0 := (⟪g, S.toEuclideanLin g⟫).toNNReal
  have hv_coe : (v : ℝ) = ⟪g, S.toEuclideanLin g⟫ := Real.coe_toNNReal _ hpos.le
  let Z : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪g, x - Θ⟫ / σ
  have hZ_meas : Measurable Z := by fun_prop
  have hfun : (fun x ↦ (gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ)) =
      cdf (gaussianReal 0 1) ∘ Z := by
    ext x
    rw [Function.comp_apply, gaussianPosterior_linearHalfSpaceHyp_eq hS hg Θ x]
    change 1 - cdf (gaussianReal 0 1) (-⟪g, x - Θ⟫ / σ) = cdf (gaussianReal 0 1) (Z x)
    have hneg : -⟪g, x - Θ⟫ / σ = -(Z x) := neg_div _ _
    rw [hneg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  have hZ_eq : Z = (fun y : ℝ ↦ -⟪g, Θ⟫ / σ + σ⁻¹ * y) ∘ (innerSL ℝ g) := by
    ext x
    simp only [Z, Function.comp_apply, innerSL_apply_apply, inner_sub_right]
    ring
  have hZ_map : (multivariateGaussian Θ S).map Z = gaussianReal 0 1 := by
    rw [hZ_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_innerSL_multivariateGaussian hS.posSemidef g Θ,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    have hm0 : -⟪g, Θ⟫ / σ + σ⁻¹ * ⟪g, Θ⟫ = 0 := by
      field_simp [hσ_pos.ne']
      ring
    have hv1 : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg _) * v = 1 := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hv_coe]
      have hsq : σ ^ 2 = ⟪g, S.toEuclideanLin g⟫ := Real.sq_sqrt hpos.le
      rw [inv_pow, ← hsq, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
    rw [hm0, hv1]
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  refine ⟨by rw [hfun]; exact hcdf_meas.comp hZ_meas |>.aemeasurable, ?_⟩
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [hfun, ← Measure.map_map hcdf_meas hZ_meas, hZ_map,
    Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1),
    TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num [restrict_Ioc_eq_restrict_Icc]

/-- Exact frequentist calibration of open linear half-space hypotheses: for every $\alpha \in
(0, 1)$, the sampling probability under $\mathsf{N}(\Theta, S)$ that the posterior probability of
`linearHalfSpaceHyp g Θ` is at least $1 - \alpha$ equals $\alpha$. -/
theorem measureReal_gaussianPosterior_linearHalfSpaceHyp_ge_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (Θ : EuclideanSpace ℝ ι)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (multivariateGaussian Θ S).real
      {x | 1 - α ≤ (gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ)} = α := by
  have hlaw := hasLaw_gaussianPosterior_linearHalfSpaceHyp_uniform hS hg Θ
  rw [hlaw.measureReal_eq (p := fun y : ℝ ↦ 1 - α ≤ y) measurableSet_Ici,
    Measure.real, show {x : ℝ | 1 - α ≤ x} = Ici (1 - α) from rfl,
    TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith [hα.2])]
  have hsimp : (1 - (1 - α)) / (1 - 0) = α := by ring
  rw [hsimp, ENNReal.toReal_ofReal hα.1.le]

/-- Open linear half-space hypotheses at the true parameter $\Theta$ are immune to false confidence
under the flat-prior multivariate Gaussian inferential model. -/
theorem not_hasFalseConfidenceAt_linearHalfSpaceHyp {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (Θ : EuclideanSpace ℝ ι) :
    ¬ HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H) (linearHalfSpaceHyp g Θ) Θ := by
  rw [hasFalseConfidenceAt_iff]
  rintro ⟨_, α, hα, hgt⟩
  rw [measureReal_gaussianPosterior_linearHalfSpaceHyp_ge_eq hS hg Θ hα] at hgt
  exact lt_irrefl α hgt

end LinearHalfSpace

/-! ### Continuity of posterior probability and pointwise strict lower bound -/

section ContinuityAndStrictLowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma lintegral_multivariateGaussianPDF_eq_one {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ ι) :
    ∫⁻ θ, TauCeti.Probability.multivariateGaussianPDF y S θ ∂volume = 1 := by
  have h1 : (multivariateGaussian y S) univ = 1 := measure_univ
  rwa [TauCeti.Probability.multivariateGaussian_eq_withDensity hS y,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1

private lemma integrable_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ ι) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal y S) volume := by
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal y S
  have hnonneg := TauCeti.Probability.multivariateGaussianPDFReal_nonneg y S
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have heq : (fun θ ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal y S θ‖ₑ) =
      TauCeti.Probability.multivariateGaussianPDF y S := by
    ext θ
    rw [Real.eNorm_eq_ofReal (hnonneg θ),
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def y S) θ]
  rw [heq, lintegral_multivariateGaussianPDF_eq_one hS y]
  exact ENNReal.one_lt_top

private lemma integral_multivariateGaussianPDFReal_eq_one {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ ι) :
    ∫ θ, TauCeti.Probability.multivariateGaussianPDFReal y S θ ∂volume = 1 := by
  have hint := integrable_multivariateGaussianPDFReal hS y
  have hnonneg : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal y S :=
    Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg y S)
  have hof : ENNReal.ofReal
      (∫ θ, TauCeti.Probability.multivariateGaussianPDFReal y S θ ∂volume) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    have heq : (fun θ ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y S θ)) =
        TauCeti.Probability.multivariateGaussianPDF y S :=
      (TauCeti.Probability.multivariateGaussianPDF_def y S).symm
    rw [heq, lintegral_multivariateGaussianPDF_eq_one hS y]
  have hint_nonneg : 0 ≤ ∫ θ, TauCeti.Probability.multivariateGaussianPDFReal y S θ ∂volume :=
    integral_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg y S)
  simpa [ENNReal.toReal_ofReal hint_nonneg] using congrArg ENNReal.toReal hof

private lemma gaussianPosteriorIM_real_eq_setIntegral {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ ι) {B : Set (EuclideanSpace ℝ ι)} (hB : MeasurableSet B) :
    (gaussianPosteriorIM S y).real B =
      ∫ θ in B, TauCeti.Probability.multivariateGaussianPDFReal y S θ ∂volume := by
  have hint := (integrable_multivariateGaussianPDFReal hS y).integrableOn (s := B)
  have hnonneg_pt := TauCeti.Probability.multivariateGaussianPDFReal_nonneg y S
  have hnonneg : 0 ≤ᵐ[volume.restrict B] TauCeti.Probability.multivariateGaussianPDFReal y S :=
    Eventually.of_forall hnonneg_pt
  rw [Measure.real, gaussianPosteriorIM_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS y, withDensity_apply _ hB,
    TauCeti.Probability.multivariateGaussianPDF_def,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun θ _ ↦ hnonneg_pt θ)]

/-- For any positive-definite covariance matrix $S$ and any subset $H \subseteq \mathbb{R}^D$
(without requiring measurability of $H$), the posterior probability map
$x \mapsto \Pi_x(H)$ is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_gaussianPosterior_real {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (H : Set (EuclideanSpace ℝ ι)) :
    Continuous fun x ↦ (gaussianPosteriorIM S x).real H := by
  rw [continuous_iff_continuousAt]
  intro x
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun y θ ↦ TauCeti.Probability.multivariateGaussianPDFReal y S θ
  have hf_int : ∀ y, Integrable (f y) volume := integrable_multivariateGaussianPDFReal hS
  have hf_nonneg : ∀ y, 0 ≤ᵐ[volume] f y :=
    fun y ↦ Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg y S)
  have hf_cont : ∀ θ, Continuous fun y ↦ f y θ := fun θ ↦ by
    have hfun : (fun y ↦ f y θ) = fun y ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        S.det ^ (-(1 : ℝ) / 2) * Real.exp (-⟪θ - y, S⁻¹.toEuclideanLin (θ - y)⟫ / 2) :=
      funext fun y ↦ congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def y S) θ
    rw [hfun]
    fun_prop
  have hL1 : Tendsto (fun x' ↦ ∫ θ, ‖f x' θ - f x θ‖ ∂volume) (𝓝 x) (𝓝 0) :=
    MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral hf_int (hf_int x) hf_nonneg
      (Eventually.of_forall fun θ ↦ (hf_cont θ).tendsto x)
      (by simp_rw [f, integral_multivariateGaussianPDFReal_eq_one hS]; exact tendsto_const_nhds)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x' ↦ ?_) hL1
  let μ := gaussianPosteriorIM S x
  let μ' := gaussianPosteriorIM S x'
  let B := toMeasurable μ H ∩ toMeasurable μ' H
  have hB_meas : MeasurableSet B :=
    (measurableSet_toMeasurable μ H).inter (measurableSet_toMeasurable μ' H)
  have hHB : H ⊆ B := subset_inter (subset_toMeasurable μ H) (subset_toMeasurable μ' H)
  have hμB : μ B = μ H :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable H))
      (measure_mono hHB)
  have hμ'B : μ' B = μ' H :=
    le_antisymm ((measure_mono inter_subset_right).trans_eq (measure_toMeasurable H))
      (measure_mono hHB)
  have hreal : μ.real H = μ.real B := by simp [Measure.real, hμB]
  have hreal' : μ'.real H = μ'.real B := by simp [Measure.real, hμ'B]
  change ‖μ'.real H - μ.real H‖ ≤ ∫ θ, ‖f x' θ - f x θ‖ ∂volume
  rw [hreal, hreal', gaussianPosteriorIM_real_eq_setIntegral hS x' hB_meas,
    gaussianPosteriorIM_real_eq_setIntegral hS x hB_meas,
    ← integral_sub (hf_int x').integrableOn (hf_int x).integrableOn]
  calc
    ‖∫ θ in B, (f x' θ - f x θ) ∂volume‖
        ≤ ∫ θ in B, ‖f x' θ - f x θ‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, ‖f x' θ - f x θ‖ ∂volume :=
      setIntegral_le_integral ((hf_int x').sub (hf_int x)).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- Pointwise strict posterior lower bound: when $G$ is contained in `supportingHalfSpace g Θ` and
$G^c \cap \mathrm{supportingHalfSpace}\,g\,\Theta$ has nonzero Lebesgue measure, the flat-prior
Gaussian posterior assigns strictly greater probability to $G^c$ than to `linearHalfSpaceHyp g Θ`
at every observation $x$. -/
theorem gaussianPosterior_linearHalfSpaceHyp_lt {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {G : Set (EuclideanSpace ℝ ι)} {Θ g : EuclideanSpace ℝ ι}
    (hsub : G ⊆ supportingHalfSpace g Θ) (hvol : volume (Gᶜ ∩ supportingHalfSpace g Θ) ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    (gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ) <
      (gaussianPosteriorIM S x).real Gᶜ := by
  let μ := gaussianPosteriorIM S x
  have hsplit : μ.real (Gᶜ ∩ linearHalfSpaceHyp g Θ) + μ.real (Gᶜ \ linearHalfSpaceHyp g Θ) =
      μ.real Gᶜ :=
    measureReal_inter_add_sdiff (measurableSet_linearHalfSpaceHyp g Θ)
  have hinter : Gᶜ ∩ linearHalfSpaceHyp g Θ = linearHalfSpaceHyp g Θ := by
    refine inter_eq_right.mpr ?_
    rw [← compl_supportingHalfSpace]
    exact compl_subset_compl.mpr hsub
  have hsdiff : Gᶜ \ linearHalfSpaceHyp g Θ = Gᶜ ∩ supportingHalfSpace g Θ := by
    rw [sdiff_eq, compl_linearHalfSpaceHyp]
  have hpos_enn : μ (Gᶜ ∩ supportingHalfSpace g Θ) ≠ 0 := by
    intro hzero
    let B := toMeasurable μ (Gᶜ ∩ supportingHalfSpace g Θ)
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ _
    have hB_sub : Gᶜ ∩ supportingHalfSpace g Θ ⊆ B := subset_toMeasurable μ _
    have hμB : μ B = 0 := by rw [measure_toMeasurable, hzero]
    rw [show μ = gaussianPosteriorIM S x from rfl, gaussianPosteriorIM_def,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS x,
      withDensity_apply _ hB_meas] at hμB
    have hnotpos : ¬ 0 < ∫⁻ θ in B, TauCeti.Probability.multivariateGaussianPDF x S θ ∂volume := by
      rw [hμB]
      exact lt_irrefl 0
    rw [setLIntegral_pos_iff (TauCeti.Probability.measurable_multivariateGaussianPDF x S)]
      at hnotpos
    have hsupp : Function.support (TauCeti.Probability.multivariateGaussianPDF x S) = univ := by
      ext θ
      simp [(TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos x θ).ne']
    rw [hsupp, univ_inter, pos_iff_ne_zero, not_not] at hnotpos
    exact hvol (measure_mono_null hB_sub hnotpos)
  have hpos : 0 < μ.real (Gᶜ ∩ supportingHalfSpace g Θ) :=
    ENNReal.toReal_pos hpos_enn (measure_ne_top μ _)
  rw [hinter, hsdiff] at hsplit
  change μ.real (linearHalfSpaceHyp g Θ) < μ.real Gᶜ
  linarith

end ContinuityAndStrictLowerBound

/-! ### False confidence and strict stochastic dominance for $\Theta$-noloco sets -/

section NolocoFalseConfidence

private lemma nonempty_ball_inter_inner_lt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r) {g : E} (hg : g ≠ 0) :
    (Metric.ball c r ∩ {y : E | ⟪g, y - c⟫ < 0}).Nonempty := by
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let step : ℝ := r / (2 * ‖g‖)
  have hstep_pos : 0 < step := div_pos hr (mul_pos zero_lt_two hgnorm)
  refine ⟨c - step • g, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hstep_pos.le]
    have hcalc : step * ‖g‖ = r / 2 := by
      dsimp [step]
      field_simp [hgnorm.ne']
    rw [hcalc]
    linarith
  · rw [mem_ofPred_eq, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    nlinarith [mul_pos hstep_pos (sq_pos_of_pos hgnorm)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isOpenPosMeasure_multivariateGaussian' {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) :
    (multivariateGaussian Θ S).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS Θ,
    withDensity_apply _ hU.measurableSet]
  rw [← pos_iff_ne_zero,
    setLIntegral_pos_iff (TauCeti.Probability.measurable_multivariateGaussianPDF Θ S)]
  have hsupp : Function.support (TauCeti.Probability.multivariateGaussianPDF Θ S) = univ := by
    ext x
    simp [(TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos Θ x).ne']
  rw [hsupp, univ_inter]
  exact hU.measure_pos volume hUne

/-- If $S$ is positive definite and $G$ is $\Theta$-noloco, then at every interior threshold
$t \in (0, 1)$, the cumulative distribution function of $\Pi_X(G^c)$ under
$X \sim \mathsf{N}(\Theta, S)$ is strictly less than $t$. -/
theorem cdf_gaussianPosterior_compl_lt_of_isNolocoAt {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) {G : Set (EuclideanSpace ℝ ι)} (hG : IsNolocoAt G Θ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cdf ((multivariateGaussian Θ S).map fun x ↦ (gaussianPosteriorIM S x).real Gᶜ) t < t := by
  obtain ⟨_, _, g, hg_supp, hvol⟩ := isNolocoAt_iff.mp hG
  obtain ⟨hg, hsub⟩ := isSupportingNormalAt_iff.mp hg_supp
  let P := multivariateGaussian Θ S
  have _ : P.IsOpenPosMeasure := isOpenPosMeasure_multivariateGaussian' hS Θ
  let U : EuclideanSpace ℝ ι → ℝ := fun x ↦ (gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ)
  let Y : EuclideanSpace ℝ ι → ℝ := fun x ↦ (gaussianPosteriorIM S x).real Gᶜ
  have hU_cont : Continuous U := continuous_gaussianPosterior_real hS (linearHalfSpaceHyp g Θ)
  have hY_cont : Continuous Y := continuous_gaussianPosterior_real hS Gᶜ
  have hpos : 0 < ⟪g, S.toEuclideanLin g⟫ := inner_toEuclideanLin_pos hS hg
  let σ : ℝ := √⟪g, S.toEuclideanLin g⟫
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
  have hU_eq : ∀ x, U x = cdf (gaussianReal 0 1) (⟪g, x - Θ⟫ / σ) := fun x ↦ by
    dsimp [U, σ]
    rw [gaussianPosterior_linearHalfSpaceHyp_eq hS hg Θ x, neg_div,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let q : ℝ := (gaussianReal 0 1).quantile t
  have hcdf_q : cdf (gaussianReal 0 1) q = t :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) ht.1 ht.2
  have hgnorm_sq : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  let x₀ : EuclideanSpace ℝ ι := Θ + ((q * σ) / ‖g‖ ^ 2) • g
  have hx₀_arg : ⟪g, x₀ - Θ⟫ / σ = q := by
    dsimp [x₀]
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgnorm_sq.ne', hσ_pos.ne']
  have hUx₀ : U x₀ = t := by rw [hU_eq x₀, hx₀_arg, hcdf_q]
  have htx₀ : t < Y x₀ := hUx₀ ▸ gaussianPosterior_linearHalfSpaceHyp_lt hS hsub hvol x₀
  have hopen_Y : IsOpen {x : EuclideanSpace ℝ ι | t < Y x} :=
    isOpen_lt continuous_const hY_cont
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen_Y x₀ htx₀
  let W : Set (EuclideanSpace ℝ ι) := Metric.ball x₀ r ∩ {x | ⟪g, x - x₀⟫ < 0}
  have hW_open : IsOpen W := Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
  have hW_ne : W.Nonempty := nonempty_ball_inter_inner_lt_zero x₀ hr_pos hg
  have hW_pos : 0 < P.real W :=
    ENNReal.toReal_pos (hW_open.measure_pos P hW_ne).ne' (measure_ne_top P _)
  have hdisj : Disjoint (Y ⁻¹' Iic t) W :=
    disjoint_left.mpr fun x hxY hxW ↦ not_lt_of_ge hxY (hr_ball hxW.1)
  have hunion_sub : (Y ⁻¹' Iic t) ∪ W ⊆ U ⁻¹' Iic t := by
    rintro x (hxY | hxW)
    · exact ((gaussianPosterior_linearHalfSpaceHyp_lt hS hsub hvol x).le).trans hxY
    · rw [mem_preimage, mem_Iic, hU_eq x, ← hUx₀, hU_eq x₀]
      apply monotone_cdf (gaussianReal 0 1)
      apply div_le_div_of_nonneg_right _ hσ_pos.le
      have hsplit : x - Θ = (x - x₀) + (x₀ - Θ) := by abel
      rw [hsplit, inner_add_right]
      linarith [mem_ofPred_eq.mp hxW.2]
  have hsum_le : P.real (Y ⁻¹' Iic t) + P.real W ≤ P.real (U ⁻¹' Iic t) := by
    rw [← measureReal_union hdisj hW_open.measurableSet]
    exact measureReal_mono hunion_sub
  have hPU_eq : P.real (U ⁻¹' Iic t) = t := by
    have hlaw := hasLaw_gaussianPosterior_linearHalfSpaceHyp_uniform hS hg Θ
    rw [← Measure.cdf_map P U hU_cont.measurable.aemeasurable t, hlaw.map_eq,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one t, ite_eq_right (not_le.mpr ht.1),
      ite_eq_right (not_le.mpr ht.2)]
    ring
  change cdf (P.map Y) t < t
  rw [Measure.cdf_map P Y hY_cont.measurable.aemeasurable t]
  linarith

/-- Whenever $S$ is positive definite and $G$ is $\Theta$-noloco, the sampling distribution of the
flat-prior Gaussian posterior probability $\Pi_X(G^c)$ under $X \sim \mathsf{N}(\Theta, S)$
strictly first-order stochastically dominates $\mathrm{Unif}(0, 1)$. -/
theorem strictStochasticallyLt_uniform_gaussianPosterior_compl_of_isNolocoAt
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (Θ : EuclideanSpace ℝ ι)
    {G : Set (EuclideanSpace ℝ ι)} (hG : IsNolocoAt G Θ) :
    StrictStochasticallyLt (TauCeti.Probability.uniformMeasure 0 1)
      ((multivariateGaussian Θ S).map fun x ↦ (gaussianPosteriorIM S x).real Gᶜ) := by
  obtain ⟨_, _, g, hg_supp, hvol⟩ := isNolocoAt_iff.mp hG
  obtain ⟨hg, hsub⟩ := isSupportingNormalAt_iff.mp hg_supp
  let P := multivariateGaussian Θ S
  let U : EuclideanSpace ℝ ι → ℝ := fun x ↦ (gaussianPosteriorIM S x).real (linearHalfSpaceHyp g Θ)
  let Y : EuclideanSpace ℝ ι → ℝ := fun x ↦ (gaussianPosteriorIM S x).real Gᶜ
  have hU_meas : Measurable U := (continuous_gaussianPosterior_real hS _).measurable
  have hY_meas : Measurable Y := (continuous_gaussianPosterior_real hS _).measurable
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have hlaw := hasLaw_gaussianPosterior_linearHalfSpaceHyp_uniform hS hg Θ
  rw [strictStochasticallyLt_iff_stochasticallyLe_and_exists_cdf_lt]
  refine ⟨stochasticallyLe_iff.mpr fun z ↦ ?_, 1 / 2, ?_⟩
  · rw [← hlaw.map_eq, Measure.map_apply hU_meas measurableSet_Ici,
      Measure.map_apply hY_meas measurableSet_Ici]
    exact measure_mono fun x hx ↦ mem_Ici.mpr
      ((mem_Ici.mp hx).trans (gaussianPosterior_linearHalfSpaceHyp_lt hS hsub hvol x).le)
  · have hlt := cdf_gaussianPosterior_compl_lt_of_isNolocoAt hS Θ hG
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hunif : cdf (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 1 / 2 := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
      norm_num
    rw [hunif]
    exact hlt

/-- Whenever $S$ is positive definite and $G$ is $\Theta$-noloco, at every significance level
$\alpha \in (0, 1)$ the sampling probability under $\mathsf{N}(\Theta, S)$ that
$\Pi_X(G^c) \ge 1 - \alpha$ strictly exceeds $\alpha$. -/
theorem alpha_lt_measureReal_gaussianPosterior_compl_ge_of_isNolocoAt
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (Θ : EuclideanSpace ℝ ι)
    {G : Set (EuclideanSpace ℝ ι)} (hG : IsNolocoAt G Θ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    α < (multivariateGaussian Θ S).real {x | 1 - α ≤ (gaussianPosteriorIM S x).real Gᶜ} :=
  alpha_lt_measureReal_ge_of_cdf_lt
    (continuous_gaussianPosterior_real hS Gᶜ).measurable.aemeasurable
    (cdf_gaussianPosterior_compl_lt_of_isNolocoAt hS Θ hG ⟨by linarith [hα.2], by linarith [hα.1]⟩)

/-- **$\Theta$-Noloco Pointwise False Confidence**: for any positive-definite covariance matrix $S$
and parameter $\Theta$, if $G$ is $\Theta$-noloco, then the complementary hypothesis $H = G^c$ has
false confidence at $\Theta$ under the flat-prior Gaussian posterior inferential model. -/
theorem hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (Θ : EuclideanSpace ℝ ι)
    {G : Set (EuclideanSpace ℝ ι)} (hG : IsNolocoAt G Θ) :
    HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H) Gᶜ Θ :=
  hasFalseConfidenceAt_of_strictStochasticallyLt_uniform hG.notMem_compl
    (continuous_gaussianPosterior_real hS Gᶜ).measurable.aemeasurable
    (strictStochasticallyLt_uniform_gaussianPosterior_compl_of_isNolocoAt hS Θ hG)

/-- **$\Theta$-Noloco False Confidence**: for any positive-definite covariance matrix $S$, if $G$
is $\Theta$-noloco for some $\Theta$, then $G^c$ is afflicted with false confidence under the
flat-prior Gaussian posterior inferential model. -/
theorem hasFalseConfidence_gaussianPosterior_compl_of_isNolocoAt
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (Θ : EuclideanSpace ℝ ι)
    {G : Set (EuclideanSpace ℝ ι)} (hG : IsNolocoAt G Θ) :
    HasFalseConfidence (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H) Gᶜ :=
  (hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt hS Θ hG).hasFalseConfidence

end NolocoFalseConfidence

/-! ### Sharp co-convexity theorems -/

section SharpCoConvexity

private lemma compl_superlevelHyp_eq_singleton_of_forall_le {ι : Type*}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : StrictConvexOn ℝ univ φ) {Θ : EuclideanSpace ℝ ι}
    (hmin : ∀ θ, φ Θ ≤ φ θ) :
    (superlevelHyp φ Θ)ᶜ = {Θ} := by
  ext θ
  rw [compl_superlevelHyp_eq, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hle ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hlt := hφ.2 (mem_univ θ) (mem_univ Θ) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  linarith [hmin ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • Θ)]

private lemma mem_frontier_singleton_euclidean {ι : Type*} [Finite ι] [Nonempty ι]
    (Θ : EuclideanSpace ℝ ι) :
    Θ ∈ frontier ({Θ} : Set (EuclideanSpace ℝ ι)) := by
  cases nonempty_fintype ι
  have _ : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  refine ⟨subset_closure (mem_singleton Θ), ?_⟩
  rw [interior_singleton]
  exact notMem_empty Θ

private lemma exists_subgradient_supportingNormalAt_compl_superlevelHyp {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ConvexOn ℝ univ φ) {Θ θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : φ θ₀ < φ Θ) :
    ∃ g : EuclideanSpace ℝ ι, IsSupportingNormalAt (superlevelHyp φ Θ)ᶜ Θ g ∧
      ∀ θ, φ Θ + ⟪g, θ - Θ⟫ ≤ φ θ := by
  obtain ⟨g, hg⟩ := exists_riesz_subgradient_of_convexOn_univ hφ Θ
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h0 := hg θ₀
    rw [hg0, inner_zero_left, add_zero] at h0
    exact hθ₀.not_ge h0
  have hsupp : (superlevelHyp φ Θ)ᶜ ⊆ supportingHalfSpace g Θ := by
    intro θ hθ
    rw [compl_superlevelHyp_eq, mem_ofPred_eq] at hθ
    rw [mem_supportingHalfSpace_iff]
    linarith [hg θ]
  exact ⟨g, isSupportingNormalAt_iff.mpr ⟨hg_ne, hsupp⟩, hg⟩

/-- **Sharp Co-Convexity $\Theta$-Noloco Theorem in Dimension $D \ge 2$**: on any Euclidean space
of dimension at least $2$, for every globally strictly convex function $\varphi$ and every
parameter $\Theta$, the sublevel complement `(superlevelHyp φ Θ)ᶜ` is $\Theta$-noloco. -/
theorem isNolocoAt_compl_superlevelHyp_of_two_le_card_of_strictConvexOn
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (Θ : EuclideanSpace ℝ ι) :
    IsNolocoAt (superlevelHyp φ Θ)ᶜ Θ := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hmem : Θ ∈ (superlevelHyp φ Θ)ᶜ := notMem_compl_iff.mp (by simp)
  by_cases hmin : ∀ θ, φ Θ ≤ φ θ
  · have hsing := compl_superlevelHyp_eq_singleton_of_forall_le hφ hmin
    rw [hsing]
    exact isNolocoAt_of_convex_of_isBounded (convex_singleton Θ) Bornology.isBounded_singleton
      (mem_singleton Θ) (mem_frontier_singleton_euclidean Θ)
  · push Not at hmin
    obtain ⟨θ₀, hθ₀⟩ := hmin
    obtain ⟨g, hg_norm, _⟩ :=
      exists_subgradient_supportingNormalAt_compl_superlevelHyp hφ.convexOn hθ₀
    have hg_ne : g ≠ 0 := (isSupportingNormalAt_iff.mp hg_norm).1
    refine IsNolocoAt.of_isSupportingNormalAt hmem hg_norm ?_
    rw [compl_compl]
    let K : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ g
    have hK_rank : Module.finrank ℝ K = 1 := finrank_span_singleton hg_ne
    have horth_rank : 1 ≤ Module.finrank ℝ Kᗮ := by
      have hsum := K.finrank_add_finrank_orthogonal
      rw [hK_rank, finrank_euclideanSpace] at hsum
      omega
    have horth_ne_bot : Kᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at horth_rank
      omega
    obtain ⟨v, hvK, hv_ne⟩ := Kᗮ.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    have hgv : ⟪g, v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' K v).mp hvK g (Submodule.mem_span_singleton_self g)
    have hpm_ne : Θ + v ≠ Θ - v := by
      intro heq
      have h2v : (2 : ℝ) • v = 0 := by
        calc (2 : ℝ) • v = (Θ + v) - (Θ - v) := by module
          _ = 0 := sub_eq_zero.mpr heq
      exact hv_ne ((smul_eq_zero.mp h2v).resolve_left two_ne_zero)
    have hmid : (1 / 2 : ℝ) • (Θ + v) + (1 / 2 : ℝ) • (Θ - v) = Θ := by module
    have hstrict := hφ.2 (mem_univ (Θ + v)) (mem_univ (Θ - v)) hpm_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hmid] at hstrict
    simp only [smul_eq_mul] at hstrict
    have hex_w : ∃ w : EuclideanSpace ℝ ι, φ Θ < φ w ∧ ⟪g, w - Θ⟫ = 0 := by
      rcases lt_or_ge (φ Θ) (φ (Θ + v)) with hlt | hge
      · exact ⟨Θ + v, hlt, by rw [add_sub_cancel_left, hgv]⟩
      · refine ⟨Θ - v, by linarith, ?_⟩
        rw [sub_sub_cancel_left, inner_neg_right, hgv, neg_zero]
    obtain ⟨w, hw_gt, hw_orth⟩ := hex_w
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp (isOpen_superlevelHyp hφ.convexOn Θ) w hw_gt
    let W : Set (EuclideanSpace ℝ ι) := Metric.ball w r ∩ {θ | ⟪g, θ - w⟫ < 0}
    have hW_open : IsOpen W := Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
    have hW_ne : W.Nonempty := nonempty_ball_inter_inner_lt_zero w hr_pos hg_ne
    have hW_sub : W ⊆ superlevelHyp φ Θ ∩ supportingHalfSpace g Θ := by
      rintro θ ⟨hθ_ball, hθ_lt⟩
      refine ⟨hr_ball hθ_ball, ?_⟩
      rw [mem_supportingHalfSpace_iff]
      have hsplit : θ - Θ = (θ - w) + (w - Θ) := by abel
      rw [hsplit, inner_add_right, hw_orth, add_zero]
      exact (mem_ofPred_eq.mp hθ_lt).le
    exact ((hW_open.measure_pos volume hW_ne).trans_le (measure_mono hW_sub)).ne'

/-- **Sharp Co-Convexity False Confidence Theorem in Dimension $D \ge 2$**: for $D \ge 2$, a
positive-definite covariance matrix $S$, a globally strictly convex function $\varphi$, and any
true parameter $\Theta$, the co-convex superlevel hypothesis `superlevelHyp φ Θ` has false
confidence at $\Theta$. -/
theorem hasFalseConfidenceAt_superlevelHyp_of_two_le_card_of_strictConvexOn
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (Θ : EuclideanSpace ℝ ι) :
    HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H) (superlevelHyp φ Θ) Θ := by
  simpa only [compl_compl] using hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt hS Θ
    (isNolocoAt_compl_superlevelHyp_of_two_le_card_of_strictConvexOn hcard hφ Θ)

/-- **Sharp Co-Convexity $\Theta$-Noloco Theorem for Coercive Strictly Convex Functions**: on any
nontrivial finite-dimensional Euclidean space, if $\varphi$ is strictly convex on `Set.univ` and
coercive ($\varphi(\theta) \to +\infty$ along the cocompact filter), then `(superlevelHyp φ Θ)ᶜ`
is $\Theta$-noloco at every parameter $\Theta$. -/
theorem isNolocoAt_compl_superlevelHyp_of_strictConvexOn_of_coercive
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (hcoerc : Tendsto φ (cocompact (EuclideanSpace ℝ ι)) atTop)
    (Θ : EuclideanSpace ℝ ι) :
    IsNolocoAt (superlevelHyp φ Θ)ᶜ Θ := by
  let G := (superlevelHyp φ Θ)ᶜ
  have hmem : Θ ∈ G := by simp [G]
  have hconv : Convex ℝ G := convex_compl_superlevelHyp hφ.convexOn Θ
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp (hcoerc (Ioi_mem_atTop (φ Θ)))
  have hbdd : Bornology.IsBounded G := by
    refine hK_comp.isBounded.subset fun θ hθ ↦ ?_
    by_contra hθK
    have hgt : φ Θ < φ θ := hK_sub hθK
    rw [show G = (superlevelHyp φ Θ)ᶜ from rfl, compl_superlevelHyp_eq, mem_ofPred_eq] at hθ
    exact hgt.not_ge hθ
  have hfr : Θ ∈ frontier G := by
    by_cases hmin : ∀ θ, φ Θ ≤ φ θ
    · rw [show G = (superlevelHyp φ Θ)ᶜ from rfl,
        compl_superlevelHyp_eq_singleton_of_forall_le hφ hmin]
      exact mem_frontier_singleton_euclidean Θ
    · push Not at hmin
      obtain ⟨θ₀, hθ₀⟩ := hmin
      obtain ⟨g, hg_norm, _⟩ :=
        exists_subgradient_supportingNormalAt_compl_superlevelHyp hφ.convexOn hθ₀
      exact mem_frontier_of_mem_of_isSupportingNormalAt hmem hg_norm
  exact isNolocoAt_of_convex_of_isBounded hconv hbdd hmem hfr

/-- **Sharp Co-Convexity False Confidence Theorem for Coercive Strictly Convex Functions**: on any
nontrivial finite-dimensional Euclidean space with positive-definite covariance $S$, if $\varphi$
is globally strictly convex and coercive, then `superlevelHyp φ Θ` has false confidence at every
parameter $\Theta$. -/
theorem hasFalseConfidenceAt_superlevelHyp_of_strictConvexOn_of_coercive
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (hcoerc : Tendsto φ (cocompact (EuclideanSpace ℝ ι)) atTop)
    (Θ : EuclideanSpace ℝ ι) :
    HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H) (superlevelHyp φ Θ) Θ := by
  simpa only [compl_compl] using hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt hS Θ
    (isNolocoAt_compl_superlevelHyp_of_strictConvexOn_of_coercive hφ hcoerc Θ)

end SharpCoConvexity

/-! ### Boundary counterexamples for unrestricted non-affine convex functions -/

section Counterexamples

/-- The smooth coordinate-exponential functional $\theta \mapsto \exp(\theta_0)$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def expCoordZero {ι : Type*} [Zero ι] (θ : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (θ 0)

lemma expCoordZero_def {ι : Type*} [Zero ι] (θ : EuclideanSpace ℝ ι) :
    expCoordZero θ = Real.exp (θ 0) := rfl

@[simp, grind =]
lemma expCoordZero_apply {ι : Type*} [Zero ι] (θ : EuclideanSpace ℝ ι) :
    expCoordZero θ = Real.exp (θ 0) := rfl

/-- The superlevel hypothesis of `expCoordZero` at $\Theta$ coincides with the open linear
half-space hypothesis in direction `EuclideanSpace.single 0 1`. -/
theorem superlevelHyp_expCoordZero_eq_linearHalfSpaceHyp
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι] (Θ : EuclideanSpace ℝ ι) :
    superlevelHyp (expCoordZero (ι := ι)) Θ =
      linearHalfSpaceHyp (EuclideanSpace.single (0 : ι) (1 : ℝ)) Θ := by
  ext θ
  simp [PiLp.inner_apply, Real.exp_lt_exp, sub_pos]

private lemma single_zero_one_ne_zero {ι : Type*} [DecidableEq ι] [Zero ι] :
    (EuclideanSpace.single (0 : ι) (1 : ℝ)) ≠ 0 := by
  intro h
  have h0 : (EuclideanSpace.single (0 : ι) (1 : ℝ)) 0 = (0 : EuclideanSpace ℝ ι) 0 :=
    congrArg (fun v : EuclideanSpace ℝ ι ↦ v 0) h
  simp at h0

private lemma not_isAffineFn_expCoordZero {ι : Type*} [Zero ι] :
    ¬ IsAffineFn (expCoordZero (ι := ι)) := by
  classical
  rw [isAffineFn_iff]
  rintro ⟨L, c, hL⟩
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single 0 1
  have he0 : e 0 = 1 := by simp [e]
  have h0 := hL 0
  have h1 := hL e
  have h2 := hL ((2 : ℝ) • e)
  simp only [expCoordZero_apply, PiLp.zero_apply, Real.exp_zero, map_zero, zero_add,
    PiLp.smul_apply, smul_eq_mul, he0, mul_one, map_smul] at h0 h1 h2
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  nlinarith [sq_pos_of_pos (sub_pos.mpr hgt)]

/-- In dimension $1$, `expCoordZero` is globally strictly convex on `EuclideanSpace ℝ (Fin 1)`. -/
theorem strictConvexOn_expCoordZero_fin_one :
    StrictConvexOn ℝ univ (expCoordZero (ι := Fin 1)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hx0y0 : x 0 ≠ y 0 := by
    intro h0
    apply hxy
    ext i
    rw [Fin.eq_zero i]
    exact h0
  simpa [expCoordZero_apply] using
    strictConvexOn_exp.2 (mem_univ (x 0)) (mem_univ (y 0)) hx0y0 ha hb hab

/-- In dimension $1$, `expCoordZero` is not an affine functional. -/
theorem not_isAffineFn_expCoordZero_fin_one :
    ¬ IsAffineFn (expCoordZero (ι := Fin 1)) :=
  not_isAffineFn_expCoordZero

/-- In dimension $1$, for every positive-definite covariance matrix $S$ and parameter $\Theta$,
`superlevelHyp expCoordZero Θ` does not exhibit false confidence at $\Theta$. -/
theorem not_hasFalseConfidenceAt_superlevelHyp_expCoordZero_fin_one
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef) (Θ : EuclideanSpace ℝ (Fin 1)) :
    ¬ HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H)
      (superlevelHyp (expCoordZero (ι := Fin 1)) Θ) Θ := by
  rw [superlevelHyp_expCoordZero_eq_linearHalfSpaceHyp]
  exact not_hasFalseConfidenceAt_linearHalfSpaceHyp hS single_zero_one_ne_zero Θ

/-- In dimension $1$, `(superlevelHyp expCoordZero Θ)ᶜ` is never $\Theta$-noloco, even though
`expCoordZero` is smooth, non-affine, and strictly convex on all of `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_isNolocoAt_compl_superlevelHyp_expCoordZero_fin_one
    (Θ : EuclideanSpace ℝ (Fin 1)) :
    ¬ IsNolocoAt (superlevelHyp (expCoordZero (ι := Fin 1)) Θ)ᶜ Θ := by
  intro hnoloco
  have hfc := hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt
    (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one Θ hnoloco
  rw [compl_compl] at hfc
  exact not_hasFalseConfidenceAt_superlevelHyp_expCoordZero_fin_one Matrix.PosDef.one Θ hfc

/-- In dimension $2$, `expCoordZero` is globally convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_expCoordZero_fin_two :
    ConvexOn ℝ univ (expCoordZero (ι := Fin 2)) :=
  convexOn_exp.comp_linearMap (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap

/-- In dimension $2$, `expCoordZero` is not an affine functional. -/
theorem not_isAffineFn_expCoordZero_fin_two :
    ¬ IsAffineFn (expCoordZero (ι := Fin 2)) :=
  not_isAffineFn_expCoordZero

/-- In dimension $2$, for every positive-definite covariance matrix $S$ and parameter $\Theta$,
`superlevelHyp expCoordZero Θ` does not exhibit false confidence at $\Theta$. -/
theorem not_hasFalseConfidenceAt_superlevelHyp_expCoordZero_fin_two
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (Θ : EuclideanSpace ℝ (Fin 2)) :
    ¬ HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H)
      (superlevelHyp (expCoordZero (ι := Fin 2)) Θ) Θ := by
  rw [superlevelHyp_expCoordZero_eq_linearHalfSpaceHyp]
  exact not_hasFalseConfidenceAt_linearHalfSpaceHyp hS single_zero_one_ne_zero Θ

/-- In dimension $2$, `(superlevelHyp expCoordZero Θ)ᶜ` is never $\Theta$-noloco, showing that
plain convexity without strict convexity fails in higher dimensions as well. -/
theorem not_isNolocoAt_compl_superlevelHyp_expCoordZero_fin_two
    (Θ : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsNolocoAt (superlevelHyp (expCoordZero (ι := Fin 2)) Θ)ᶜ Θ := by
  intro hnoloco
  have hfc := hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt
    (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosDef.one Θ hnoloco
  rw [compl_compl] at hfc
  exact not_hasFalseConfidenceAt_superlevelHyp_expCoordZero_fin_two Matrix.PosDef.one Θ hfc

/-- The flat-bottomed quadratic functional $\theta \mapsto \max(0, \|\theta\|^2 - 1)$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def flatBottomQuadFn {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) : ℝ :=
  max 0 (‖θ‖ ^ 2 - 1)

lemma flatBottomQuadFn_def {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    flatBottomQuadFn θ = max 0 (‖θ‖ ^ 2 - 1) := rfl

@[simp, grind =]
lemma flatBottomQuadFn_apply {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    flatBottomQuadFn θ = max 0 (‖θ‖ ^ 2 - 1) := rfl

/-- The flat-bottomed quadratic functional `flatBottomQuadFn` is convex on all of
`EuclideanSpace ℝ ι`. -/
theorem convexOn_flatBottomQuadFn {ι : Type*} [Fintype ι] :
    ConvexOn ℝ univ (flatBottomQuadFn (ι := ι)) := by
  have hquad : ConvexOn ℝ univ (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2 - 1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  exact (convexOn_const 0 convex_univ).sup hquad

/-- On any nonempty index type $\iota$, `flatBottomQuadFn` is not an affine functional. -/
theorem not_isAffineFn_flatBottomQuadFn {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ IsAffineFn (flatBottomQuadFn (ι := ι)) := by
  classical
  rw [isAffineFn_iff]
  rintro ⟨L, c, hL⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have h2e_norm : ‖(2 : ℝ) • e‖ = 2 := by simp [norm_smul, he_norm]
  have h0 := hL 0
  have h1 := hL e
  have h2 := hL ((2 : ℝ) • e)
  simp only [flatBottomQuadFn_apply, norm_zero, he_norm, h2e_norm, map_zero, map_smul,
    smul_eq_mul] at h0 h1 h2
  norm_num at h0 h1 h2
  linarith

/-- The origin lies in the topological interior of `(superlevelHyp flatBottomQuadFn 0)ᶜ`. -/
theorem zero_mem_interior_compl_superlevelHyp_flatBottomQuadFn {ι : Type*} [Fintype ι] :
    (0 : EuclideanSpace ℝ ι) ∈ interior (superlevelHyp (flatBottomQuadFn (ι := ι)) 0)ᶜ := by
  refine mem_interior.mpr ⟨Metric.ball 0 1, fun θ hθ ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩
  rw [Metric.mem_ball, dist_zero_right] at hθ
  rw [compl_superlevelHyp_eq, mem_ofPred_eq, flatBottomQuadFn_apply, flatBottomQuadFn_apply,
    norm_zero]
  have hle : ‖θ‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg θ]
  simp [max_eq_left hle]

/-- At $\Theta = 0$, `(superlevelHyp flatBottomQuadFn 0)ᶜ` is not $0$-noloco because $0$ lies in
its interior rather than on its boundary. -/
theorem not_isNolocoAt_compl_superlevelHyp_flatBottomQuadFn_zero {ι : Type*} [Fintype ι] :
    ¬ IsNolocoAt (superlevelHyp (flatBottomQuadFn (ι := ι)) 0)ᶜ 0 :=
  fun h ↦ h.mem_frontier.2 zero_mem_interior_compl_superlevelHyp_flatBottomQuadFn

end Counterexamples

end Papers.arxiv_2404_16228
