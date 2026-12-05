module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2407_00650.Framework
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multivariate Squared Error, Dawid–Sebastiani Score, and Variogram Score

This module formalizes the moment-based multivariate scoring rules and variogram score (using
`TauCeti.covMatrix` and `ProbabilityTheory.variance`), together with their expected score
decompositions and propriety characterizations, from Pic, Dombry, Naveau, and Taillardat, *Proper
Scoring Rules for Multivariate Probabilistic Forecasts based on Aggregation and Transformation*
(`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.meanVec`, `Papers.arxiv_2407_00650.coordProj`,
  `Papers.arxiv_2407_00650.variance_map_coordProj`,
  `Papers.arxiv_2407_00650.trace_covMatrix_eq_sum_variance`,
  `Papers.arxiv_2407_00650.multivariateSE`,
  `Papers.arxiv_2407_00650.multivariateSE_eq_sum_transform_univariateSE`,
  `Papers.arxiv_2407_00650.multivariateSE_eq_aggregateTransformScoringRule`,
  `Papers.arxiv_2407_00650.expectedScore_multivariateSE`,
  `Papers.arxiv_2407_00650.scoreDivergence_multivariateSE`,
  `Papers.arxiv_2407_00650.isProperScoringRule_multivariateSE`, and
  `Papers.arxiv_2407_00650.not_isStrictlyProperScoringRule_multivariateSE`.
* `Papers.arxiv_2407_00650.multivariateDSS`,
  `Papers.arxiv_2407_00650.expectedScore_multivariateDSS`,
  `Papers.arxiv_2407_00650.scoreEntropy_multivariateDSS`,
  `Papers.arxiv_2407_00650.scoreDivergence_multivariateDSS_eq_two_mul_klDiv`,
  `Papers.arxiv_2407_00650.isProperScoringRule_multivariateDSS_posDef`,
  `Papers.arxiv_2407_00650.expectedScore_multivariateDSS_eq_self_iff`, and
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_multivariateDSS_of_moment_inj`.
* `Papers.arxiv_2407_00650.variogramTransform`, `Papers.arxiv_2407_00650.variogramScore`,
  `Papers.arxiv_2407_00650.variogramScore_eq_sum_transform_univariateSE`,
  `Papers.arxiv_2407_00650.expectedScore_variogramScore`,
  `Papers.arxiv_2407_00650.scoreDivergence_variogramScore`,
  `Papers.arxiv_2407_00650.isProperScoringRule_variogramScore`,
  `Papers.arxiv_2407_00650.not_isStrictlyProperScoringRule_variogramScore`,
  `Papers.arxiv_2407_00650.constDiag`,
  `Papers.arxiv_2407_00650.variogramScore_map_add_constDiag`, and
  `Papers.arxiv_2407_00650.exists_variogramScore_line460_exponent_counterexample`.

## Source correspondence

* Section 2.3, Eq. (12) (`\label{eq:ES_multivariate}`, line 216), Section 4.1 (lines 398–402),
  and Appendix B.1 (lines 950–966): `meanVec`, `TauCeti.covMatrix`, `coordProj`,
  `variance_map_coordProj`, `trace_covMatrix_eq_sum_variance`, `multivariateSE`,
  `multivariateSE_eq_sum_transform_univariateSE`,
  `multivariateSE_eq_aggregateTransformScoringRule`, `expectedScore_multivariateSE`,
  `scoreEntropy_multivariateSE`, `scoreDivergence_multivariateSE`,
  `isProperScoringRule_multivariateSE`, `not_isStrictlyProperScoringRule_multivariateSE`.
* Section 2.3 (lines 219–222) and Appendix B.2 (lines 968–974): `multivariateDSS`,
  `expectedScore_multivariateDSS`, `scoreEntropy_multivariateDSS`,
  `scoreDivergence_multivariateDSS_eq_two_mul_klDiv`,
  `isProperScoringRule_multivariateDSS_posDef`, `expectedScore_multivariateDSS_eq_self_iff`,
  `isStrictlyProperScoringRule_multivariateDSS_of_moment_inj`.
* Section 1 (lines 95–101), Section 2.3, Eq. (14) (`\label{eq:VS}`, lines 231–234), Section 4.2
  (lines 455–461), and Appendix B.4 (lines 983–998): `variogramTransform`, `variogramScore`,
  `variogramScore_eq_sum_transform_univariateSE`, `expectedScore_variogramScore`,
  `scoreDivergence_variogramScore`, `isProperScoringRule_variogramScore`,
  `not_isStrictlyProperScoringRule_variogramScore`, `constDiag`,
  `variogramScore_map_add_constDiag`, `exists_variogramScore_line460_exponent_counterexample`.

## Formalization Notes

* Section 4.2 (line 460) writes $\mathrm{VS}_p(F, \bm{y}) = \sum_{i,j=1}^d w_{ij}
  \mathrm{SE}_{\gamma_{ij}^p}(F, \bm{y}) = \sum_{i,j=1}^d w_{ij}(\mathbb{E}_F[|X_i - X_j|^p] -
  |y_i - y_j|)^2$, omitting the exponent $p$ on $|y_i - y_j|^p$ in the rightmost display (whereas
  Eq. (14) on line 232 and Appendix B.4 on line 994 write $|y_i - y_j|^p$). Both
  `variogramScore` and `variogramScore_eq_sum_transform_univariateSE` use $|y_i - y_j|^p$, and
  `exists_variogramScore_line460_exponent_counterexample` exhibits a concrete counterexample for
  $d = 2$ and $p = 2$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2407_00650

/-! ### Section 2.3 (Eq. (12)), Section 4.1 & Appendix B.1: Multivariate Squared Error -/

section MultivariateSquaredError

variable {d : ℕ}

/-- The mean vector $\bm{\mu}_F \in \mathbb{R}^d$ of a measure `F` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def meanVec (F : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∫ x, x i ∂F)

/-- Unfolding lemma for `meanVec`. -/
theorem meanVec_def (F : Measure (EuclideanSpace ℝ (Fin d))) :
    meanVec F = WithLp.toLp 2 (fun i ↦ ∫ x, x i ∂F) := by rfl

/-- Coordinate evaluation of `meanVec`. -/
@[simp, grind =]
theorem meanVec_apply (F : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    meanVec F i = ∫ x, x i ∂F := by rfl

/-- When `id` is `F`-integrable, `meanVec F` agrees with the Bochner integral `∫ x, x ∂F`. -/
theorem meanVec_eq_integral {F : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) F) :
    meanVec F = ∫ x, x ∂F := by
  ext i
  have hcoord : ∀ j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) F := fun j ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hF
  exact (eval_integral_piLp (q := 2) hcoord i).symm

/-- For `F` with finite second moment under a finite measure, `meanVec F = ∫ x, x ∂F`. -/
theorem meanVec_eq_integral_of_memLp_two {F : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure F] (hF : MemLp id 2 F) : meanVec F = ∫ x, x ∂F :=
  meanVec_eq_integral (hF.integrable one_le_two)

/-- The mean vector of a Dirac measure at `x` is `x`. -/
@[simp, grind =]
theorem meanVec_dirac (x : EuclideanSpace ℝ (Fin d)) : meanVec (Measure.dirac x) = x := by
  ext i; simp [meanVec_apply, integral_dirac]

/-- The mean vector of `multivariateGaussian m S` is `m`. -/
@[simp, grind =]
theorem meanVec_multivariateGaussian (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : meanVec (multivariateGaussian m S) = m := by
  ext i; exact TauCeti.Probability.integral_eval_multivariateGaussian m S i

/-- The $i$-th coordinate projection $T_i : \mathbb{R}^d \to \mathbb{R}$ sending $\bm{x}$ to
$x_i$. -/
noncomputable def coordProj (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := x i

/-- Unfolding lemma for `coordProj`. -/
theorem coordProj_def (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj i x = x i := by rfl

/-- Evaluation of `coordProj`. -/
@[simp, grind =]
theorem coordProj_apply (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj i x = x i := by rfl

/-- Each coordinate projection `coordProj i` is continuous. -/
theorem continuous_coordProj (i : Fin d) : Continuous (coordProj i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Each coordinate projection `coordProj i` is measurable. -/
theorem measurable_coordProj (i : Fin d) : Measurable (coordProj i) :=
  (continuous_coordProj i).measurable

/-- The 1D mean of `F.map (coordProj i)` equals `meanVec F i`. -/
@[simp, grind =]
theorem mean1D_map_coordProj (i : Fin d) (F : Measure (EuclideanSpace ℝ (Fin d))) :
    mean1D (F.map (coordProj i)) = meanVec F i := by
  rw [mean1D_def, meanVec_apply]
  simpa using integral_map (measurable_coordProj i).aemeasurable aestronglyMeasurable_id

/-- The 1D variance of `F.map (coordProj i)` equals `TauCeti.covMatrix F i i`. -/
@[simp, grind =]
theorem variance_map_coordProj (i : Fin d) (F : Measure (EuclideanSpace ℝ (Fin d))) :
    variance id (F.map (coordProj i)) = TauCeti.covMatrix F i i := by
  rw [variance_id_map (measurable_coordProj i).aemeasurable,
    ← covariance_self (measurable_coordProj i).aemeasurable, TauCeti.covMatrix_apply]
  rfl

/-- The trace of `TauCeti.covMatrix F` equals the sum of the marginal variances
`variance id (F.map (coordProj i))`. -/
theorem trace_covMatrix_eq_sum_variance (F : Measure (EuclideanSpace ℝ (Fin d))) :
    (TauCeti.covMatrix F).trace = ∑ i : Fin d, variance id (F.map (coordProj i)) := by
  simp [Matrix.trace, Matrix.diag_apply, variance_map_coordProj]

/-- If `F` has finite $p$-th moment on `EuclideanSpace ℝ (Fin d)`, then each 1D marginal
`F.map (coordProj i)` has finite $p$-th moment on `ℝ`. -/
theorem memLp_map_coordProj_of_memLp (i : Fin d) {p : ℝ≥0∞}
    {F : Measure (EuclideanSpace ℝ (Fin d))} (hF : MemLp id p F) :
    MemLp id p (F.map (coordProj i)) := by
  rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_coordProj i).aemeasurable]
  change MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) x) p F
  exact hF.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

/-- The multivariate squared error scoring rule
$\mathrm{SE}(F, \bm{y}) = \|\bm{\mu}_F - \bm{y}\|_2^2$. -/
noncomputable def multivariateSE (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖meanVec F - y‖ ^ 2

/-- Unfolding lemma for `multivariateSE`. -/
theorem multivariateSE_def (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : multivariateSE F y = ‖meanVec F - y‖ ^ 2 := by rfl

/-- Pointwise evaluation of `multivariateSE`. -/
@[simp, grind =]
theorem multivariateSE_apply (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : multivariateSE F y = ‖meanVec F - y‖ ^ 2 := by rfl

/-- `multivariateSE` is everywhere nonnegative. -/
theorem multivariateSE_nonneg (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ multivariateSE F y := sq_nonneg _

/-- **Marginal Sum Decomposition of Multivariate Squared Error**:
$\mathrm{SE}(F, \bm{y}) = \sum_{i=1}^d \mathrm{SE}_{T_i}(F, \bm{y})$. -/
theorem multivariateSE_eq_sum_transform_univariateSE
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    multivariateSE F y =
      ∑ i : Fin d, transformScoringRule univariateSE (coordProj i) F y := by
  rw [multivariateSE_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transformScoringRule_apply, univariateSE_apply, mean1D_map_coordProj, coordProj_apply,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Representation of `multivariateSE` via `aggregateTransformScoringRule` with unit weights. -/
theorem multivariateSE_eq_aggregateTransformScoringRule
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    multivariateSE F y =
      aggregateTransformScoringRule Finset.univ (fun _ ↦ 1) coordProj univariateSE F y := by
  rw [multivariateSE_eq_sum_transform_univariateSE, aggregateTransformScoringRule_def,
    aggregateScoringRule_def]
  simp

/-- For any forecast `F` and any probability measure `G` with finite second moment,
`multivariateSE F` is `G`-integrable. -/
theorem integrable_multivariateSE (F : Measure (EuclideanSpace ℝ (Fin d)))
    {G : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure G] (hG : MemLp id 2 G) :
    Integrable (multivariateSE F) G := by
  have hsub : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ meanVec F - y) 2 G :=
    (memLp_const (meanVec F)).sub hG
  exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub

/-- Expected multivariate squared error identity under `MemLp id 2 G`. -/
theorem expectedScore_multivariateSE_of_memLp (F : Measure (EuclideanSpace ℝ (Fin d)))
    {G : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure G] (hG : MemLp id 2 G) :
    expectedScore multivariateSE F G =
      ‖meanVec F - meanVec G‖ ^ 2 + (TauCeti.covMatrix G).trace := by
  rw [expectedScore_def]
  have hnorm : (fun y : EuclideanSpace ℝ (Fin d) ↦ multivariateSE F y) =
      fun y ↦ ‖y - meanVec F‖ ^ 2 := funext fun y ↦ by rw [multivariateSE_def, norm_sub_rev]
  rw [hnorm, TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix G hG
    (meanVec F), ← meanVec_eq_integral_of_memLp_two hG,
    norm_sub_rev (meanVec G) (meanVec F)]

/-- **Expected Multivariate Squared Error Identity**:
$\mathbb{E}_G[\mathrm{SE}(F, \bm{Y})] = \|\bm{\mu}_F - \bm{\mu}_G\|_2^2 +
\mathrm{tr}(\Sigma_G)$ for `G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))`. -/
theorem expectedScore_multivariateSE (F : Measure (EuclideanSpace ℝ (Fin d)))
    {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))) :
    expectedScore multivariateSE F G =
      ‖meanVec F - meanVec G‖ ^ 2 + (TauCeti.covMatrix G).trace := by
  have : IsProbabilityMeasure G := hG.1
  exact expectedScore_multivariateSE_of_memLp F hG.2

/-- The entropy of `multivariateSE` under `G ∈ probMomentClass 2` is $\mathrm{tr}(\Sigma_G)$. -/
@[simp, grind =]
theorem scoreEntropy_multivariateSE {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))) :
    scoreEntropy multivariateSE G = (TauCeti.covMatrix G).trace := by
  rw [scoreEntropy_def, expectedScore_multivariateSE G hG, sub_self, norm_zero, sq, zero_mul,
    zero_add]

/-- The score divergence of `multivariateSE` under `G ∈ probMomentClass 2` is
$\|\bm{\mu}_F - \bm{\mu}_G\|_2^2$. -/
theorem scoreDivergence_multivariateSE (F : Measure (EuclideanSpace ℝ (Fin d)))
    {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))) :
    scoreDivergence multivariateSE F G = ‖meanVec F - meanVec G‖ ^ 2 := by
  rw [scoreDivergence_def, expectedScore_multivariateSE F hG, scoreEntropy_multivariateSE hG,
    add_sub_cancel_right]

/-- The multivariate squared error `multivariateSE` is proper relative to
$\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem isProperScoringRule_multivariateSE :
    IsProperScoringRule (multivariateSE (d := d))
      (probMomentClass 2 (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun F _ G hG ↦ ?_, fun F _ G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG.1
    exact integrable_multivariateSE F hG.2
  · rw [expectedScore_multivariateSE G hG, expectedScore_multivariateSE F hG, sub_self,
      norm_zero]
    linarith [sq_nonneg ‖meanVec F - meanVec G‖]

/-- For positive dimension `0 < d`, `multivariateSE` is not strictly proper on
$\mathcal{P}_2(\mathbb{R}^d)$, since distinct multivariate Gaussian distributions with equal mean
vectors achieve the same expected squared error. -/
theorem not_isStrictlyProperScoringRule_multivariateSE (hd : 0 < d) :
    ¬ IsStrictlyProperScoringRule (multivariateSE (d := d))
        (probMomentClass 2 (EuclideanSpace ℝ (Fin d))) := by
  intro hstrict
  let F : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 0
  let G : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 1
  have hF : F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)) :=
    ⟨inferInstance, IsGaussian.memLp_two_id⟩
  have hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)) :=
    ⟨inferInstance, IsGaussian.memLp_two_id⟩
  have heq : expectedScore multivariateSE G G = expectedScore multivariateSE F G := by
    rw [expectedScore_multivariateSE G hG, expectedScore_multivariateSE F hG]
    dsimp only [F, G]
    rw [meanVec_multivariateGaussian, meanVec_multivariateGaussian]
  have hcov : TauCeti.covMatrix F = TauCeti.covMatrix G :=
    congr_arg TauCeti.covMatrix ((hstrict.expectedScore_eq_iff hF hG).mp heq)
  dsimp only [F, G] at hcov
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.zero,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef] at hcov
  have hentry := congr_fun (congr_fun hcov ⟨0, hd⟩) ⟨0, hd⟩
  simp at hentry

end MultivariateSquaredError

/-! ### Section 2.3 (line 220) & Appendix B.2: Multivariate Dawid–Sebastiani Score -/

section MultivariateDawidSebastiani

variable {d : ℕ}

/-- The multivariate Dawid–Sebastiani score:
$\mathrm{DSS}(F, \bm{y}) = \log(\det \Sigma_F) +
(\bm{\mu}_F - \bm{y})^\top \Sigma_F^{-1} (\bm{\mu}_F - \bm{y})$. -/
noncomputable def multivariateDSS (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (TauCeti.covMatrix F).det +
    dotProduct (meanVec F - y).ofLp ((TauCeti.covMatrix F)⁻¹.mulVec (meanVec F - y).ofLp)

/-- Unfolding lemma for `multivariateDSS`. -/
theorem multivariateDSS_def (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    multivariateDSS F y = Real.log (TauCeti.covMatrix F).det +
      dotProduct (meanVec F - y).ofLp ((TauCeti.covMatrix F)⁻¹.mulVec (meanVec F - y).ofLp) := by
  rfl

/-- Pointwise evaluation of `multivariateDSS`. -/
@[simp, grind =]
theorem multivariateDSS_apply (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    multivariateDSS F y = Real.log (TauCeti.covMatrix F).det +
      dotProduct (meanVec F - y).ofLp ((TauCeti.covMatrix F)⁻¹.mulVec (meanVec F - y).ofLp) := by
  rfl

private theorem dotProduct_ofLp_mulVec_eq_inner (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp (A.mulVec v.ofLp) = ⟪v, A.toEuclideanLin v⟫ := by
  have hmul : (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hmul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Representation of `multivariateDSS` via the Euclidean inner product. -/
theorem multivariateDSS_eq_log_det_add_inner (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    multivariateDSS F y = Real.log (TauCeti.covMatrix F).det +
      ⟪y - meanVec F, (TauCeti.covMatrix F)⁻¹.toEuclideanLin (y - meanVec F)⟫ := by
  rw [multivariateDSS_def, dotProduct_ofLp_mulVec_eq_inner]
  have hneg : meanVec F - y = -(y - meanVec F) := by abel
  rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- For `F, G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))` with positive-definite covariance
matrix `(TauCeti.covMatrix F).PosDef`, `multivariateDSS F` is `G`-integrable. -/
theorem integrable_multivariateDSS {F : Measure (EuclideanSpace ℝ (Fin d))}
    (_hF : F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)))
    (_hCovF : (TauCeti.covMatrix F).PosDef)
    {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))) :
    Integrable (multivariateDSS F) G := by
  have : IsProbabilityMeasure G := hG.1
  rw [funext (multivariateDSS_eq_log_det_add_inner F)]
  exact (integrable_const _).add
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      hG.2 (TauCeti.covMatrix F)⁻¹ (meanVec F))

/-- **Expected Multivariate Dawid–Sebastiani Score Identity**: for
$F, G \in \mathcal{P}_2(\mathbb{R}^d)$ with $\Sigma_F \succ 0$,
$\mathbb{E}_G[\mathrm{DSS}(F, \bm{Y})] = \log(\det \Sigma_F) +
(\bm{\mu}_F - \bm{\mu}_G)^\top \Sigma_F^{-1} (\bm{\mu}_F - \bm{\mu}_G) +
\mathrm{tr}(\Sigma_G \Sigma_F^{-1})$. -/
theorem expectedScore_multivariateDSS {F : Measure (EuclideanSpace ℝ (Fin d))}
    (_hF : F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)))
    (hCovF : (TauCeti.covMatrix F).PosDef)
    {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))) :
    expectedScore multivariateDSS F G =
      Real.log (TauCeti.covMatrix F).det +
        dotProduct (meanVec F - meanVec G).ofLp
          ((TauCeti.covMatrix F)⁻¹.mulVec (meanVec F - meanVec G).ofLp) +
        (TauCeti.covMatrix G * (TauCeti.covMatrix F)⁻¹).trace := by
  have : IsProbabilityMeasure G := hG.1
  rw [expectedScore_def]
  simp_rw [multivariateDSS_eq_log_det_add_inner]
  have hint := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
    hG.2 (TauCeti.covMatrix F)⁻¹ (meanVec F)
  have hsym : (TauCeti.covMatrix F)⁻¹.IsHermitian := hCovF.isHermitian.inv
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hG.2 hsym (meanVec F),
    ← meanVec_eq_integral_of_memLp_two hG.2,
    Matrix.trace_mul_comm ((TauCeti.covMatrix F)⁻¹) (TauCeti.covMatrix G),
    dotProduct_ofLp_mulVec_eq_inner]
  have hneg : meanVec G - meanVec F = -(meanVec F - meanVec G) := by abel
  rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]; ring

/-- **Entropy of the Multivariate Dawid–Sebastiani Score**: for `G ∈ probMomentClass 2` with
invertible covariance matrix, $e_{\mathrm{DSS}}(G) = \log(\det \Sigma_G) + d$. -/
theorem scoreEntropy_multivariateDSS {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)))
    (hdet : IsUnit (TauCeti.covMatrix G).det) :
    scoreEntropy multivariateDSS G = Real.log (TauCeti.covMatrix G).det + (d : ℝ) := by
  have : IsProbabilityMeasure G := hG.1
  have hpsd := TauCeti.posSemidef_covMatrix G hG.2
  have hCovG : (TauCeti.covMatrix G).PosDef :=
    hpsd.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hdet)
  rw [scoreEntropy_def, expectedScore_multivariateDSS hG hCovG hG, sub_self, WithLp.ofLp_zero,
    Matrix.mulVec_zero, dotProduct_zero, add_zero, Matrix.mul_nonsing_inv _ hdet,
    Matrix.trace_one, Fintype.card_fin]

/-- Bridge between the score divergence of `multivariateDSS` and twice the Kullback–Leibler
divergence between the moment-matched multivariate Gaussians. -/
theorem scoreDivergence_multivariateDSS_eq_two_mul_klDiv
    {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)))
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)))
    (hCovF : (TauCeti.covMatrix F).PosDef) (hCovG : (TauCeti.covMatrix G).PosDef) :
    scoreDivergence multivariateDSS F G =
      2 * (InformationTheory.klDiv (multivariateGaussian (meanVec G) (TauCeti.covMatrix G))
        (multivariateGaussian (meanVec F) (TauCeti.covMatrix F))).toReal := by
  have hdetG : IsUnit (TauCeti.covMatrix G).det := isUnit_iff_ne_zero.mpr hCovG.det_pos.ne'
  rw [scoreDivergence_def, expectedScore_multivariateDSS hF hCovF hG,
    scoreEntropy_multivariateDSS hG hdetG,
    InformationTheory.toReal_klDiv_multivariateGaussian (meanVec G) (meanVec F) hCovG hCovF,
    Real.log_div hCovF.det_pos.ne' hCovG.det_pos.ne', Fintype.card_fin,
    dotProduct_ofLp_mulVec_eq_inner,
    Matrix.trace_mul_comm (TauCeti.covMatrix G) (TauCeti.covMatrix F)⁻¹]
  ring

/-- The multivariate Dawid–Sebastiani score is proper on the class of probability measures in
$\mathcal{P}_2(\mathbb{R}^d)$ with positive-definite covariance matrix. -/
theorem isProperScoringRule_multivariateDSS_posDef :
    IsProperScoringRule (multivariateDSS (d := d))
      {F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)) | (TauCeti.covMatrix F).PosDef} := by
  refine ⟨fun F hF G hG ↦ integrable_multivariateDSS hF.1 hF.2 hG.1, fun F hF G hG ↦ ?_⟩
  rw [← sub_nonneg, ← scoreEntropy_def, ← scoreDivergence_def,
    scoreDivergence_multivariateDSS_eq_two_mul_klDiv hF.1 hG.1 hF.2 hG.2]
  positivity

/-- Equality characterization for `multivariateDSS`: for `F, G ∈ probMomentClass 2` with
positive-definite covariance matrices, $\mathbb{E}_G[\mathrm{DSS}(G, \bm{Y})] =
\mathbb{E}_G[\mathrm{DSS}(F, \bm{Y})]$ holds iff $\bm{\mu}_F = \bm{\mu}_G$ and
$\Sigma_F = \Sigma_G$. -/
theorem expectedScore_multivariateDSS_eq_self_iff
    {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)))
    (hG : G ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)))
    (hCovF : (TauCeti.covMatrix F).PosDef) (hCovG : (TauCeti.covMatrix G).PosDef) :
    expectedScore multivariateDSS G G = expectedScore multivariateDSS F G ↔
      meanVec F = meanVec G ∧ TauCeti.covMatrix F = TauCeti.covMatrix G := by
  have hfin := InformationTheory.klDiv_multivariateGaussian_ne_top
    (m₁ := meanVec G) (m₂ := meanVec F) hCovG hCovF
  have hdiv : (expectedScore multivariateDSS G G = expectedScore multivariateDSS F G) ↔
      scoreDivergence multivariateDSS F G = 0 := by
    rw [scoreDivergence_def, scoreEntropy_def, sub_eq_zero, eq_comm]
  rw [hdiv, scoreDivergence_multivariateDSS_eq_two_mul_klDiv hF hG hCovF hCovG, mul_eq_zero,
    or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    InformationTheory.klDiv_eq_zero_iff]
  constructor
  · intro hEq
    have hm : meanVec F = meanVec G := by simpa using (congr_arg meanVec hEq).symm
    have hcov : TauCeti.covMatrix F = TauCeti.covMatrix G := by
      rw [← TauCeti.Probability.covMatrix_multivariateGaussian (meanVec F) hCovF.posSemidef,
        ← hEq, TauCeti.Probability.covMatrix_multivariateGaussian (meanVec G) hCovG.posSemidef]
    exact ⟨hm, hcov⟩
  · rintro ⟨hm, hcov⟩; rw [hm, hcov]

/-- **Strict Propriety of Multivariate Dawid–Sebastiani Score on Moment-Characterized
Classes**: on any subclass `ℱ` of positive-definite-covariance measures in
$\mathcal{P}_2(\mathbb{R}^d)$ whose members are uniquely determined by their mean vector and
covariance matrix, `multivariateDSS` is strictly proper. -/
theorem isStrictlyProperScoringRule_multivariateDSS_of_moment_inj
    {ℱ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hsub : ℱ ⊆
      {F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d)) | (TauCeti.covMatrix F).PosDef})
    (hinj : ∀ F ∈ ℱ, ∀ G ∈ ℱ,
      meanVec F = meanVec G → TauCeti.covMatrix F = TauCeti.covMatrix G → F = G) :
    IsStrictlyProperScoringRule multivariateDSS ℱ := by
  refine ⟨isProperScoringRule_multivariateDSS_posDef.mono hsub, fun F hF G hG ↦ ?_⟩
  rw [expectedScore_multivariateDSS_eq_self_iff (hsub hF).1 (hsub hG).1 (hsub hF).2 (hsub hG).2]
  exact ⟨fun ⟨hm, hcov⟩ ↦ hinj F hF G hG hm hcov, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

end MultivariateDawidSebastiani

/-! ### Section 1 (line 95), Section 2.3 (Eq. (14)), Section 4.2 & Appendix B.4: Variogram Score -/

section VariogramScoreSection

variable {d : ℕ}

private theorem integrable_norm_rpow_of_memLp {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {β : ℝ} (hβ : 0 < β) {μ : Measure E} {g : E → F}
    (hg : MemLp g (ENNReal.ofReal β) μ) : Integrable (fun x : E ↦ ‖g x‖ ^ β) μ := by
  have h0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
  have htop : ENNReal.ofReal β ≠ ∞ := ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hβ.le] using hg.integrable_norm_rpow h0 htop


/-- The variogram transformation $\gamma_{i,j}^p(\bm{x}) = |x_i - x_j|^p$ of order `p : ℝ`. -/
noncomputable def variogramTransform (p : ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := |x i - x j| ^ p

/-- Unfolding lemma for `variogramTransform`. -/
theorem variogramTransform_def (p : ℝ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    variogramTransform p i j x = |x i - x j| ^ p := by rfl

/-- Pointwise evaluation of `variogramTransform`. -/
@[simp, grind =]
theorem variogramTransform_apply (p : ℝ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    variogramTransform p i j x = |x i - x j| ^ p := by rfl

/-- `variogramTransform p i j` is measurable for every `p : ℝ` and `i, j : Fin d`. -/
theorem measurable_variogramTransform (p : ℝ) (i j : Fin d) :
    Measurable (variogramTransform p i j) := by
  rw [funext (variogramTransform_def p i j)]; fun_prop

/-- The variogram score of order `p : ℝ` with weight matrix `w : Fin d → Fin d → ℝ`:
$\mathrm{VS}_p(F, \bm{y}) = \sum_{i,j=1}^d w_{ij} (\mathbb{E}_F[|X_i - X_j|^p] -
|y_i - y_j|^p)^2$. -/
noncomputable def variogramScore (p : ℝ) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, w i j * ((∫ x, |x i - x j| ^ p ∂F) - |y i - y j| ^ p) ^ 2

/-- Unfolding lemma for `variogramScore`. -/
theorem variogramScore_def (p : ℝ) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    variogramScore p w F y =
      ∑ i : Fin d, ∑ j : Fin d, w i j * ((∫ x, |x i - x j| ^ p ∂F) - |y i - y j| ^ p) ^ 2 := by
  rfl

/-- Pointwise evaluation of `variogramScore`. -/
@[simp, grind =]
theorem variogramScore_apply (p : ℝ) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    variogramScore p w F y =
      ∑ i : Fin d, ∑ j : Fin d, w i j * ((∫ x, |x i - x j| ^ p ∂F) - |y i - y j| ^ p) ^ 2 := by
  rfl

/-- **Aggregation-and-Transformation Representation of the Variogram Score**:
$\mathrm{VS}_p(F, \bm{y}) = \sum_{i,j=1}^d w_{ij}
\mathrm{SE}(\gamma_{i,j}^p(F), \gamma_{i,j}^p(\bm{y}))$. -/
theorem variogramScore_eq_sum_transform_univariateSE (p : ℝ) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    variogramScore p w F y =
      ∑ i : Fin d, ∑ j : Fin d,
        w i j * transformScoringRule univariateSE (variogramTransform p i j) F y := by
  rw [variogramScore_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmean : mean1D (F.map (variogramTransform p i j)) = ∫ x, |x i - x j| ^ p ∂F := by
    simpa [mean1D_def, variogramTransform_apply] using
      integral_map (μ := F) (f := fun u : ℝ ↦ u)
        (measurable_variogramTransform p i j).aemeasurable aestronglyMeasurable_id
  rw [transformScoringRule_apply, univariateSE_apply, hmean, variogramTransform_apply]

/-- If `0 < q` and `G ∈ probMomentClass (ENNReal.ofReal q) (EuclideanSpace ℝ (Fin d))`, then
`fun y ↦ |y i - y j| ^ q` is `G`-integrable. -/
theorem integrable_variogramTransform {q : ℝ} (hq : 0 < q) (i j : Fin d)
    {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass (ENNReal.ofReal q) (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ |y i - y j| ^ q) G := by
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 ^ q) * ‖y‖ ^ q) G :=
    (integrable_norm_rpow_of_memLp hq hG.2).const_mul (2 ^ q)
  refine hint.mono' (measurable_variogramTransform q i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  have hle : |y i - y j| ≤ 2 * ‖y‖ := by
    calc |y i - y j| ≤ |y i| + |y j| := abs_sub _ _
      _ ≤ ‖y‖ + ‖y‖ := add_le_add (PiLp.norm_apply_le y i) (PiLp.norm_apply_le y j)
      _ = 2 * ‖y‖ := by ring
  calc |y i - y j| ^ q ≤ (2 * ‖y‖) ^ q := Real.rpow_le_rpow (abs_nonneg _) hle hq.le
    _ = 2 ^ q * ‖y‖ ^ q := Real.mul_rpow zero_le_two (norm_nonneg y)

private theorem variogram_term_expand (p : ℝ) (i j : Fin d)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    ((∫ x, |x i - x j| ^ p ∂F) - |y i - y j| ^ p) ^ 2 =
      ((∫ x, |x i - x j| ^ p ∂F) ^ 2 -
        2 * (∫ x, |x i - x j| ^ p ∂F) * |y i - y j| ^ p) + |y i - y j| ^ (2 * p) := by
  have hsq : (|y i - y j| ^ p) ^ 2 = |y i - y j| ^ (2 * p) := by
    rw [← Real.rpow_natCast (|y i - y j| ^ p) 2, ← Real.rpow_mul (abs_nonneg _)]
    exact congr_arg _ (by push_cast; ring)
  calc ((∫ x, |x i - x j| ^ p ∂F) - |y i - y j| ^ p) ^ 2
      = ((∫ x, |x i - x j| ^ p ∂F) ^ 2 -
          2 * (∫ x, |x i - x j| ^ p ∂F) * |y i - y j| ^ p) + (|y i - y j| ^ p) ^ 2 := by ring
    _ = ((∫ x, |x i - x j| ^ p ∂F) ^ 2 -
          2 * (∫ x, |x i - x j| ^ p ∂F) * |y i - y j| ^ p) + |y i - y j| ^ (2 * p) := by rw [hsq]

/-- For `0 < p`, any forecast `F`, and any `G ∈ probMomentClass (ENNReal.ofReal (2 * p))`,
`variogramScore p w F` is `G`-integrable. -/
theorem integrable_variogramScore {p : ℝ} (hp : 0 < p) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Fin d))) :
    Integrable (variogramScore p w F) G := by
  have : IsProbabilityMeasure G := hG.1
  have hp2 : 0 < 2 * p := by positivity
  have hGp : G ∈ probMomentClass (ENNReal.ofReal p) (EuclideanSpace ℝ (Fin d)) :=
    probMomentClass_anti _ (ENNReal.ofReal_le_ofReal (by linarith)) hG
  rw [funext (variogramScore_def p w F)]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  refine Integrable.const_mul ?_ (w i j)
  simp_rw [variogram_term_expand p i j F]
  exact ((integrable_const _).sub
    ((integrable_variogramTransform hp i j hGp).const_mul _)).add
    (integrable_variogramTransform hp2 i j hG)

/-- **Expected Variogram Score Identity**: for `0 < p`, any forecast `F`, and
`G ∈ probMomentClass (ENNReal.ofReal (2 * p))`,
$\mathbb{E}_G[\mathrm{VS}_p(F, \bm{Y})] = \sum_{i,j=1}^d w_{ij}(\mathbb{E}_F[|X_i - X_j|^p]^2 -
2\,\mathbb{E}_F[|X_i - X_j|^p]\,\mathbb{E}_G[|Y_i - Y_j|^p] + \mathbb{E}_G[|Y_i - Y_j|^{2p}])$. -/
theorem expectedScore_variogramScore {p : ℝ} (hp : 0 < p) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Fin d))) :
    expectedScore (variogramScore p w) F G =
      ∑ i : Fin d, ∑ j : Fin d,
        w i j * ((∫ x, |x i - x j| ^ p ∂F) ^ 2 -
          2 * (∫ x, |x i - x j| ^ p ∂F) * (∫ y, |y i - y j| ^ p ∂G) +
          ∫ y, |y i - y j| ^ (2 * p) ∂G) := by
  have : IsProbabilityMeasure G := hG.1
  have hp2 : 0 < 2 * p := by positivity
  have hGp : G ∈ probMomentClass (ENNReal.ofReal p) (EuclideanSpace ℝ (Fin d)) :=
    probMomentClass_anti _ (ENNReal.ofReal_le_ofReal (by linarith)) hG
  have hterm_int : ∀ i j : Fin d, Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        w i j * ((∫ x, |x i - x j| ^ p ∂F) - |y i - y j| ^ p) ^ 2) G := fun i j ↦ by
    refine Integrable.const_mul ?_ (w i j)
    simp_rw [variogram_term_expand p i j F]
    exact ((integrable_const _).sub
      ((integrable_variogramTransform hp i j hGp).const_mul _)).add
      (integrable_variogramTransform hp2 i j hG)
  rw [expectedScore_def]; simp_rw [variogramScore_def]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hterm_int i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]; congr 1
  simp_rw [variogram_term_expand p i j F]
  have hint1 : Integrable
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (∫ x, |x i - x j| ^ p ∂F) ^ 2) G := integrable_const _
  have hint2 : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (2 * ∫ x, |x i - x j| ^ p ∂F) * |y i - y j| ^ p) G :=
    (integrable_variogramTransform hp i j hGp).const_mul _
  have hint3 : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ |y i - y j| ^ (2 * p)) G :=
    integrable_variogramTransform hp2 i j hG
  rw [integral_add
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦
        (∫ x, |x i - x j| ^ p ∂F) ^ 2 - (2 * ∫ x, |x i - x j| ^ p ∂F) * |y i - y j| ^ p)
      (hint1.sub hint2) hint3,
    integral_sub (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (∫ x, |x i - x j| ^ p ∂F) ^ 2)
      hint1 hint2,
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Closed-form score divergence for the variogram score of order `0 < p`:
$d_{\mathrm{VS}_p}(F, G) = \sum_{i,j=1}^d w_{ij} (\mathbb{E}_F[|X_i - X_j|^p] -
\mathbb{E}_G[|Y_i - Y_j|^p])^2$. -/
theorem scoreDivergence_variogramScore {p : ℝ} (hp : 0 < p) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) {G : Measure (EuclideanSpace ℝ (Fin d))}
    (hG : G ∈ probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Fin d))) :
    scoreDivergence (variogramScore p w) F G =
      ∑ i : Fin d, ∑ j : Fin d,
        w i j * ((∫ x, |x i - x j| ^ p ∂F) - (∫ y, |y i - y j| ^ p ∂G)) ^ 2 := by
  rw [scoreDivergence_def, scoreEntropy_def, expectedScore_variogramScore hp w F hG,
    expectedScore_variogramScore hp w G hG, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Propriety of the Variogram Score**: for `0 < p` and nonnegative weights
`∀ i j, 0 ≤ w i j`, `variogramScore p w` is proper relative to
$\mathcal{P}_{2p}(\mathbb{R}^d)$. -/
theorem isProperScoringRule_variogramScore {p : ℝ} (hp : 0 < p) {w : Fin d → Fin d → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) :
    IsProperScoringRule (variogramScore p w)
      (probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun F _ G hG ↦ integrable_variogramScore hp w F hG, fun F _ G hG ↦ ?_⟩
  rw [← sub_nonneg, ← scoreEntropy_def, ← scoreDivergence_def,
    scoreDivergence_variogramScore hp w F hG]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hw i j) (sq_nonneg _)

/-- The constant diagonal vector $(c, \dots, c) \in \mathbb{R}^d$. -/
noncomputable def constDiag (c : ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ c)

/-- Unfolding lemma for `constDiag`. -/
theorem constDiag_def (c : ℝ) :
    constDiag (d := d) c = WithLp.toLp 2 (fun _ ↦ c) := by rfl

/-- Coordinate evaluation of `constDiag`. -/
@[simp, grind =]
theorem constDiag_apply (c : ℝ) (i : Fin d) : constDiag (d := d) c i = c := by rfl

/-- Shifting a vector by `constDiag c` leaves every variogram transformation invariant. -/
@[grind =]
theorem variogramTransform_add_constDiag (p : ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    variogramTransform p i j (x + constDiag c) = variogramTransform p i j x := by
  simp [variogramTransform_apply, add_sub_add_right_eq_sub]

/-- **Equal-Bias Invariance of the Variogram Score (Observation Shift)**: shifting the
observation vector by a common constant across all coordinates leaves `variogramScore`
unchanged. -/
@[grind =]
theorem variogramScore_add_constDiag_right (p : ℝ) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    variogramScore p w F (y + constDiag c) = variogramScore p w F y := by
  simp [variogramScore_apply, add_sub_add_right_eq_sub]

/-- **Equal-Bias Invariance of the Variogram Score (Forecast Shift)**: shifting a forecast
distribution by a common additive constant across all coordinates leaves `variogramScore`
unchanged. -/
theorem variogramScore_map_add_constDiag (p : ℝ) (w : Fin d → Fin d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    variogramScore p w (F.map fun x ↦ x + constDiag c) y = variogramScore p w F y := by
  have hmeas_shift : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x + constDiag c) :=
    measurable_id.add measurable_const
  rw [variogramScore_def, variogramScore_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ |x i - x j| ^ p)
      (F.map fun x ↦ x + constDiag c) :=
    (measurable_variogramTransform p i j).aestronglyMeasurable
  rw [integral_map hmeas_shift.aemeasurable hfun]; simp [add_sub_add_right_eq_sub]

private theorem dirac_mem_probMomentClass (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    Measure.dirac x ∈ probMomentClass q (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, (memLp_const x).ae_eq ?_⟩
  rw [Filter.EventuallyEq, ae_dirac_iff]
  · rfl
  · convert measurableSet_singleton x using 1
    ext y; simp [eq_comm]

/-- For positive dimension `0 < d`, `variogramScore p w` is not strictly proper on
$\mathcal{P}_{2p}(\mathbb{R}^d)$, because shifting a distribution by `constDiag 1` preserves the
variogram score everywhere while changing the distribution. -/
theorem not_isStrictlyProperScoringRule_variogramScore (hd : 0 < d) (p : ℝ)
    (w : Fin d → Fin d → ℝ) :
    ¬ IsStrictlyProperScoringRule (variogramScore (d := d) p w)
        (probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Fin d))) := by
  intro hstrict
  let F : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac 0
  let G : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac (constDiag 1)
  have hF : F ∈ probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Fin d)) :=
    dirac_mem_probMomentClass _ 0
  have hG : G ∈ probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Fin d)) :=
    dirac_mem_probMomentClass _ (constDiag 1)
  have hG_map : G = F.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x + constDiag 1) := by
    dsimp only [F, G]
    rw [Measure.map_dirac' (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x + constDiag 1) (by fun_prop),
      zero_add]
  have heq : expectedScore (variogramScore p w) G G =
      expectedScore (variogramScore p w) F G := by
    rw [expectedScore_def, expectedScore_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [hG_map, variogramScore_map_add_constDiag]
  have hFG : F = G := (hstrict.expectedScore_eq_iff hF hG).mp heq
  have hm := congr_arg (fun μ ↦ meanVec μ ⟨0, hd⟩) hFG
  simp [F, G] at hm

/-- **Counterexample to the Unexponentiated Display Formula for $\mathrm{VS}_p$**: for $d = 2$,
$p = 2$, unit weights $w_{ij} = 1$, observation $\bm{y} = (0, 2)$, and deterministic forecast
$F = \delta_{\bm{y}}$, `variogramScore 2 w F y = 0` whereas the printed formula omitting the
exponent $p$ on $|y_i - y_j|$ evaluates to a strictly positive value. -/
theorem exists_variogramScore_line460_exponent_counterexample :
    ∃ (w : Fin 2 → Fin 2 → ℝ) (F : Measure (EuclideanSpace ℝ (Fin 2)))
      (y : EuclideanSpace ℝ (Fin 2)),
      (∀ i j, 0 < w i j) ∧
      F ∈ probMomentClass (ENNReal.ofReal (2 * 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      variogramScore 2 w F y = 0 ∧
      variogramScore 2 w F y ≠
        ∑ i : Fin 2, ∑ j : Fin 2,
          w i j * ((∫ x, |x i - x j| ^ (2 : ℝ) ∂F) - |y i - y j|) ^ 2 := by
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let F : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac y
  have hvs0 : variogramScore 2 w F y = 0 := by
    rw [variogramScore_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [w, F]
    rw [integral_dirac, sub_self, zero_pow two_ne_zero, mul_zero]
  refine ⟨w, F, y, fun _ _ ↦ zero_lt_one, dirac_mem_probMomentClass _ y, hvs0, ?_⟩
  rw [hvs0]
  have hrhs_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2,
      w i j * ((∫ x, |x i - x j| ^ (2 : ℝ) ∂F) - |y i - y j|) ^ 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [w, F, y]
    simp only [integral_dirac, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.rpow_two]
    norm_num
  exact hrhs_pos.ne

end VariogramScoreSection

end Papers.arxiv_2407_00650
