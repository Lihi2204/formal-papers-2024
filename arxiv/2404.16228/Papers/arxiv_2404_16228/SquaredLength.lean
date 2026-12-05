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

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2404_16228.FalseConfidence
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import PaperLib.Analysis.Convex.SublevelCoercivity
import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

/-!
# Squared-Length Hypotheses, Universal Lower Bounds, and Non-Convex Noloco Witnesses

This module formalizes Section 4, Example 1 (`imfc.tex:295-298`), together
with concrete non-convex $\vartheta$-noloco (Figure 1, `imfc.tex:259-271`) and
correlated-covariance witnesses for Ryan Martin, *Which statistical hypotheses are afflicted with
false confidence?* (arXiv:2404.16228v1, https://arxiv.org/abs/2404.16228):

1. **Squared-length superlevel hypothesis and false confidence**:
   `sqNormFn` defines $\varphi(\theta) = \|\theta\|^2$ on `EuclideanSpace ℝ ι`. Its strict
   superlevel hypothesis `superlevelHyp sqNormFn Θ` has closed-ball complement
   `Metric.closedBall 0 ‖Θ‖`, is co-convex, has $\Theta$-noloco complement on every nontrivial
   finite-dimensional Euclidean space, satisfies strict Jensen inequality under
   $\mathsf{N}(\Theta, S)$, and suffers from strict stochastic dominance over $\mathrm{Unif}(0, 1)$
   and false confidence at $\Theta$.
2. **Exact noncentral chi-squared representation and universal $> 0.6$ lower bound in $D = 2$**:
   under identity covariance $S = 1$, `(gaussianPosteriorIM 1 x).real (superlevelHyp sqNormFn Θ)`
   equals $1 - F_{\chi^2_D(\|x\|^2)}(\|\Theta\|^2)$, attaining its global minimum over $x$ at
   $x = 0$. In dimension $D = 2$ with $\|\Theta\| = 1$, this minimum equals $e^{-1/2} > 3/5$, so
   $\Pi_x(H_\varphi) > 0.6$ holds for every observation $x \in \mathbb{R}^2$.
3. **Valid Mahalanobis chi-squared consonant inferential model comparison**:
   `mahalanobisContour` defines the pivotal chi-squared plausibility contour
   $\pi_x(\theta) = 1 - F_{\chi^2_D}(\langle x - \theta, S^{-1}(x - \theta) \rangle)$, which has
   exact sampling law $\mathrm{Unif}(0, 1)$ under $X \sim \mathsf{N}(\theta, S)$ and induces a
   frequentist-calibrated consonant belief function `contourBelief (mahalanobisContour S)` immune
   to false confidence across all hypotheses (assigning zero belief to `superlevelHyp sqNormFn Θ`
   whenever $\|x\| \le \|\Theta\|$ under $S = 1$).
4. **Non-convex $\vartheta$-noloco and correlated-covariance joint witness**:
   `twoDiskUnion` constructs a genuinely non-convex planar set that is $\vartheta$-noloco at
   `twoDiskBoundaryPt`, and `corrCovTwo` constructs a non-diagonal positive-definite $2 \times 2$
   covariance matrix, jointly instantiating the $\Theta$-noloco false-confidence theorem beyond
   convex complements and isotropic covariances.

## Main declarations

All declarations below lie in the `Papers.arxiv_2404_16228` namespace:

- `sqNormFn`, `strictConvexOn_sqNormFn`, `not_isAffineFn_sqNormFn`,
  `compl_superlevelHyp_sqNormFn_eq_closedBall`, `convex_compl_superlevelHyp_sqNormFn`,
  `tendsto_sqNormFn_cocompact_atTop`, `isNolocoAt_compl_superlevelHyp_sqNormFn`,
  `cdf_gaussianPosterior_superlevelHyp_sqNormFn_lt`,
  `strictStochasticallyLt_uniform_gaussianPosterior_superlevelHyp_sqNormFn`,
  `hasFalseConfidenceAt_superlevelHyp_sqNormFn`, `hasFalseConfidence_superlevelHyp_sqNormFn`,
  `sqNormFn_lt_integral_multivariateGaussian`
- `gaussianPosterior_one_superlevelHyp_sqNormFn_eq`,
  `gaussianPosterior_one_zero_le_superlevelHyp_sqNormFn`,
  `gaussianPosterior_one_zero_superlevelHyp_sqNormFn_fin_two`,
  `exp_neg_half_le_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two`,
  `three_fifths_lt_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two`,
  `cdf_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two_eq_zero`
- `mahalanobisContour`, `mahalanobisContour_nonneg`, `mahalanobisContour_le_one`,
  `mahalanobisContour_self`, `map_mahalanobisSub_multivariateGaussian`,
  `hasLaw_mahalanobisContour_uniform`, `measureReal_mahalanobisContour_le_eq`,
  `isCalibratedLowerProbIM_contourBelief_mahalanobisContour`,
  `not_hasFalseConfidence_contourBelief_mahalanobisContour`,
  `not_hasFalseConfidence_contourBelief_mahalanobisContour_superlevelHyp_sqNormFn`,
  `contourBelief_mahalanobisContour_one_superlevelHyp_sqNormFn_eq`,
  `contourBelief_mahalanobisContour_one_superlevelHyp_sqNormFn_eq_zero_of_norm_le`
- `twoDiskUnion`, `twoDiskBoundaryPt`, `not_convex_twoDiskUnion`, `isNolocoAt_twoDiskUnion`,
  `corrCovTwo`, `not_isDiag_corrCovTwo`, `posDef_corrCovTwo`,
  `strictStochasticallyLt_uniform_compl_twoDiskUnion_corrCovTwo`,
  `hasFalseConfidenceAt_compl_twoDiskUnion_corrCovTwo`,
  `exists_nonconvex_isNolocoAt_nondiag_hasFalseConfidenceAt`

## Source correspondence

- Example 1 (`imfc.tex:295-298`) and Section 3 strict Jensen discussion
  (`imfc.tex:255`) — `sqNormFn`, `strictConvexOn_sqNormFn`, `not_isAffineFn_sqNormFn`,
  `compl_superlevelHyp_sqNormFn_eq_closedBall`, `convex_compl_superlevelHyp_sqNormFn`,
  `isNolocoAt_compl_superlevelHyp_sqNormFn`,
  `strictStochasticallyLt_uniform_gaussianPosterior_superlevelHyp_sqNormFn`,
  `hasFalseConfidenceAt_superlevelHyp_sqNormFn`, `sqNormFn_lt_integral_multivariateGaussian`
- Example 1 and Figure 2(a) universal $> 0.6$ lower bound in $D = 2$,
  $\|\Theta\| = 1$ (`imfc.tex:297`, `imfc.tex:300-307`) —
  `gaussianPosterior_one_superlevelHyp_sqNormFn_eq`,
  `gaussianPosterior_one_zero_superlevelHyp_sqNormFn_fin_two`,
  `exp_neg_half_le_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two`,
  `three_fifths_lt_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two`,
  `cdf_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two_eq_zero`
- Example 1, Equation (2), and Figure 2(a) valid consonant
  inferential model comparison (`imfc.tex:231-235`, `imfc.tex:297-298`) — `mahalanobisContour`,
  `hasLaw_mahalanobisContour_uniform`,
  `isCalibratedLowerProbIM_contourBelief_mahalanobisContour`,
  `not_hasFalseConfidence_contourBelief_mahalanobisContour`,
  `contourBelief_mahalanobisContour_one_superlevelHyp_sqNormFn_eq`
- Figure 1 (`imfc.tex:259-271`) and Proposition 1 (`imfc.tex:273-287`) —
  `twoDiskUnion`, `twoDiskBoundaryPt`, `not_convex_twoDiskUnion`, `isNolocoAt_twoDiskUnion`,
  `corrCovTwo`, `posDef_corrCovTwo`, `not_isDiag_corrCovTwo`,
  `hasFalseConfidenceAt_compl_twoDiskUnion_corrCovTwo`
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_16228

/-! ### Squared-length functional, co-convexity, and false confidence -/

section SquaredLength

/-- The squared Euclidean norm functional $\varphi(\theta) = \|\theta\|^2$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def sqNormFn {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) : ℝ :=
  ‖θ‖ ^ 2

lemma sqNormFn_def {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    sqNormFn θ = ‖θ‖ ^ 2 := rfl

@[simp, grind =]
lemma sqNormFn_apply {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    sqNormFn θ = ‖θ‖ ^ 2 := rfl

/-- The squared Euclidean norm functional `sqNormFn` is globally strictly convex on
`EuclideanSpace ℝ ι`. -/
theorem strictConvexOn_sqNormFn {ι : Type*} [Fintype ι] :
    StrictConvexOn ℝ univ (sqNormFn (ι := ι)) :=
  Convex.strictConvexOn_univ_norm_sq

/-- On any nonempty coordinate type $\iota$, `sqNormFn` is not an affine functional. -/
theorem not_isAffineFn_sqNormFn {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ IsAffineFn (sqNormFn (ι := ι)) := by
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
  simp only [sqNormFn_apply, norm_zero, he_norm, h2e_norm, map_zero, map_smul,
    smul_eq_mul] at h0 h1 h2
  norm_num at h0 h1 h2
  linarith

/-- The complement of the squared-length superlevel hypothesis `superlevelHyp sqNormFn Θ` is the
closed Euclidean ball centered at the origin of radius $\|\Theta\|$. -/
theorem compl_superlevelHyp_sqNormFn_eq_closedBall {ι : Type*} [Fintype ι]
    (Θ : EuclideanSpace ℝ ι) :
    (superlevelHyp sqNormFn Θ)ᶜ = Metric.closedBall 0 ‖Θ‖ := by
  ext θ
  rw [compl_superlevelHyp_eq, mem_ofPred_eq, sqNormFn_apply, sqNormFn_apply,
    Metric.mem_closedBall, dist_zero_right, sq_le_sq₀ (norm_nonneg θ) (norm_nonneg Θ)]

/-- The squared-length hypothesis `superlevelHyp sqNormFn Θ` is co-convex: its complement is a
convex set. -/
theorem convex_compl_superlevelHyp_sqNormFn {ι : Type*} [Fintype ι]
    (Θ : EuclideanSpace ℝ ι) :
    Convex ℝ (superlevelHyp sqNormFn Θ)ᶜ :=
  convex_compl_superlevelHyp strictConvexOn_sqNormFn.convexOn Θ

/-- The squared Euclidean norm functional `sqNormFn` is coercive along the cocompact filter on
`EuclideanSpace ℝ ι`. -/
theorem tendsto_sqNormFn_cocompact_atTop {ι : Type*} [Fintype ι] :
    Tendsto (sqNormFn (ι := ι)) (cocompact (EuclideanSpace ℝ ι)) atTop :=
  (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop

/-- On any nontrivial finite-dimensional Euclidean space, the complement of
`superlevelHyp sqNormFn Θ` is $\Theta$-noloco at every parameter $\Theta$. -/
theorem isNolocoAt_compl_superlevelHyp_sqNormFn {ι : Type*} [Fintype ι] [Nonempty ι]
    (Θ : EuclideanSpace ℝ ι) :
    IsNolocoAt (superlevelHyp sqNormFn Θ)ᶜ Θ :=
  isNolocoAt_compl_superlevelHyp_of_strictConvexOn_of_coercive
    strictConvexOn_sqNormFn tendsto_sqNormFn_cocompact_atTop Θ

/-- For any positive-definite covariance matrix $S$ on a nontrivial finite-dimensional Euclidean
space, the cumulative distribution function of $\Pi_X(H_{\|\cdot\|^2})$ under
$X \sim \mathsf{N}(\Theta, S)$ lies strictly below $t$ at every $t \in (0, 1)$. -/
theorem cdf_gaussianPosterior_superlevelHyp_sqNormFn_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cdf ((multivariateGaussian Θ S).map fun x ↦
      (gaussianPosteriorIM S x).real (superlevelHyp sqNormFn Θ)) t < t := by
  simpa only [compl_compl] using
    cdf_gaussianPosterior_compl_lt_of_isNolocoAt hS Θ
      (isNolocoAt_compl_superlevelHyp_sqNormFn Θ) ht

/-- Under $X \sim \mathsf{N}(\Theta, S)$ with positive-definite covariance $S$ on a nontrivial
finite-dimensional Euclidean space, the flat-prior posterior probability of
`superlevelHyp sqNormFn Θ` strictly first-order stochastically dominates $\mathrm{Unif}(0, 1)$. -/
theorem strictStochasticallyLt_uniform_gaussianPosterior_superlevelHyp_sqNormFn
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) :
    StrictStochasticallyLt (TauCeti.Probability.uniformMeasure 0 1)
      ((multivariateGaussian Θ S).map fun x ↦
        (gaussianPosteriorIM S x).real (superlevelHyp sqNormFn Θ)) := by
  simpa only [compl_compl] using
    strictStochasticallyLt_uniform_gaussianPosterior_compl_of_isNolocoAt hS Θ
      (isNolocoAt_compl_superlevelHyp_sqNormFn Θ)

/-- For any positive-definite covariance matrix $S$ on a nontrivial finite-dimensional Euclidean
space and any true parameter $\Theta$, the squared-length hypothesis `superlevelHyp sqNormFn Θ`
is afflicted with false confidence at $\Theta$ under the flat-prior Gaussian posterior inferential
model. -/
theorem hasFalseConfidenceAt_superlevelHyp_sqNormFn
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) :
    HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H) (superlevelHyp sqNormFn Θ) Θ := by
  simpa only [compl_compl] using
    hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt hS Θ
      (isNolocoAt_compl_superlevelHyp_sqNormFn Θ)

/-- For any positive-definite covariance matrix $S$ on a nontrivial finite-dimensional Euclidean
space and any parameter $\Theta$, `superlevelHyp sqNormFn Θ` is afflicted with false confidence
under the flat-prior Gaussian posterior inferential model. -/
theorem hasFalseConfidence_superlevelHyp_sqNormFn
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) :
    HasFalseConfidence (fun θ ↦ multivariateGaussian θ S)
      (fun x H ↦ (gaussianPosteriorIM S x).real H) (superlevelHyp sqNormFn Θ) :=
  (hasFalseConfidenceAt_superlevelHyp_sqNormFn hS Θ).hasFalseConfidence

/-- Strict Jensen inequality for the squared Euclidean norm under a positive-definite Gaussian
law: $\|\Theta\|^2 < \int \|x\|^2 \, d\mathsf{N}(\Theta, S)$. -/
theorem sqNormFn_lt_integral_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (Θ : EuclideanSpace ℝ ι) :
    sqNormFn Θ < ∫ x, sqNormFn x ∂multivariateGaussian Θ S := by
  refine strict_jensen_multivariateGaussian hS Θ strictConvexOn_sqNormFn.convexOn
    not_isAffineFn_sqNormFn ?_
  rw [funext sqNormFn_def]
  exact (IsGaussian.memLp_two_id (μ := multivariateGaussian Θ S)).integrable_norm_pow two_ne_zero

end SquaredLength

/-! ### Noncentral chi-squared posterior and universal $> 0.6$ lower bound in $D = 2$ -/

section PlanarUniversalLowerBound

/-- Exact noncentral chi-squared representation of the flat-prior posterior probability of
`superlevelHyp sqNormFn Θ` under identity covariance $S = 1$:
$\Pi_x(\{\theta \mid \|\theta\|^2 > \|\Theta\|^2\}) = 1 - F_{\chi^2_D(\|x\|^2)}(\|\Theta\|^2)$. -/
theorem gaussianPosterior_one_superlevelHyp_sqNormFn_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Θ x : EuclideanSpace ℝ ι) :
    (gaussianPosteriorIM (1 : Matrix ι ι ℝ) x).real (superlevelHyp sqNormFn Θ) =
      1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure (Fintype.card ι) (‖x‖₊ ^ 2))
        (‖Θ‖ ^ 2) := by
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.noncentralChiSquaredMeasure (Fintype.card ι) (‖x‖₊ ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg _) _
  have hset : superlevelHyp sqNormFn Θ =
      (fun θ : EuclideanSpace ℝ ι ↦ ‖θ‖ ^ 2) ⁻¹' Ioi (‖Θ‖ ^ 2) := by
    ext θ
    simp
  rw [gaussianPosteriorIM_def, hset,
    ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Under identity covariance $S = 1$, the flat-prior posterior probability of
`superlevelHyp sqNormFn Θ` attains its global minimum over all observations $x$ at the origin
$x = 0$. -/
theorem gaussianPosterior_one_zero_le_superlevelHyp_sqNormFn
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Θ x : EuclideanSpace ℝ ι) :
    (gaussianPosteriorIM (1 : Matrix ι ι ℝ) 0).real (superlevelHyp sqNormFn Θ) ≤
      (gaussianPosteriorIM (1 : Matrix ι ι ℝ) x).real (superlevelHyp sqNormFn Θ) := by
  rw [gaussianPosterior_one_superlevelHyp_sqNormFn_eq,
    gaussianPosterior_one_superlevelHyp_sqNormFn_eq]
  have h0 : (‖(0 : EuclideanSpace ℝ ι)‖₊ ^ 2 : ℝ≥0) = 0 := by simp
  rw [h0]
  exact sub_le_sub_left
    (TauCeti.Probability.cdf_noncentralChiSquaredMeasure_le (Nat.cast_nonneg _) le_rfl
      zero_le (‖Θ‖ ^ 2)) 1

/-- In dimension $D = 2$ with $\|\Theta\| = 1$ and identity covariance $S = 1$, the flat-prior
posterior probability of `superlevelHyp sqNormFn Θ` at $x = 0$ equals $e^{-1/2}$. -/
theorem gaussianPosterior_one_zero_superlevelHyp_sqNormFn_fin_two
    {Θ : EuclideanSpace ℝ (Fin 2)} (hΘ : ‖Θ‖ = 1) :
    (gaussianPosteriorIM (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).real (superlevelHyp sqNormFn Θ) =
      Real.exp (-1 / 2) := by
  rw [gaussianPosterior_one_superlevelHyp_sqNormFn_eq, hΘ]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have h0 : (‖(0 : EuclideanSpace ℝ (Fin 2))‖₊ ^ 2 : ℝ≥0) = 0 := by simp
  rw [hcard, h0, one_pow, TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq two_pos, div_self two_ne_zero,
    TauCeti.regularizedGamma_one (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring_nf

/-- In dimension $D = 2$ with $\|\Theta\| = 1$ and identity covariance $S = 1$, the flat-prior
posterior probability of `superlevelHyp sqNormFn Θ` is bounded below by $e^{-1/2}$ at every
observation $x \in \mathbb{R}^2$. -/
theorem exp_neg_half_le_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two
    {Θ : EuclideanSpace ℝ (Fin 2)} (hΘ : ‖Θ‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-1 / 2) ≤
      (gaussianPosteriorIM (1 : Matrix (Fin 2) (Fin 2) ℝ) x).real (superlevelHyp sqNormFn Θ) := by
  rw [← gaussianPosterior_one_zero_superlevelHyp_sqNormFn_fin_two hΘ]
  exact gaussianPosterior_one_zero_le_superlevelHyp_sqNormFn Θ x

private lemma three_fifths_lt_exp_neg_half : (3 / 5 : ℝ) < Real.exp (-1 / 2) := by
  have hsq : Real.exp (1 / 2) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
    have hexp : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [hexp]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlt : Real.exp (1 / 2) < 5 / 3 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hinv : (5 / 3 : ℝ)⁻¹ < (Real.exp (1 / 2))⁻¹ :=
    inv_strictAnti₀ (Real.exp_pos _) hlt
  have hneg : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  rw [hneg]
  linarith

/-- In dimension $D = 2$ with $\|\Theta\| = 1$ and identity covariance $S = 1$, the flat-prior
posterior probability $\Pi_x(H_{\|\cdot\|^2})$ strictly exceeds $3 / 5 = 0.6$ at every observation
$x \in \mathbb{R}^2$, even though $\Theta \notin H_{\|\cdot\|^2}$. -/
theorem three_fifths_lt_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two
    {Θ : EuclideanSpace ℝ (Fin 2)} (hΘ : ‖Θ‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (3 / 5 : ℝ) <
      (gaussianPosteriorIM (1 : Matrix (Fin 2) (Fin 2) ℝ) x).real (superlevelHyp sqNormFn Θ) :=
  three_fifths_lt_exp_neg_half.trans_le
    (exp_neg_half_le_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two hΘ x)

/-- In dimension $D = 2$ with $\|\Theta\| = 1$ and identity covariance $S = 1$, the sampling
cumulative distribution function of $\Pi_X(H_{\|\cdot\|^2})$ vanishes identically for every
cutoff $\pi < e^{-1/2}$ (in particular for all $\pi \le 3 / 5$). -/
theorem cdf_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two_eq_zero
    {Θ : EuclideanSpace ℝ (Fin 2)} (hΘ : ‖Θ‖ = 1) {π : ℝ} (hπ : π < Real.exp (-1 / 2)) :
    cdf ((multivariateGaussian Θ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map fun x ↦
      (gaussianPosteriorIM (1 : Matrix (Fin 2) (Fin 2) ℝ) x).real (superlevelHyp sqNormFn Θ))
      π = 0 := by
  let Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (gaussianPosteriorIM (1 : Matrix (Fin 2) (Fin 2) ℝ) x).real (superlevelHyp sqNormFn Θ)
  have hY_meas : AEMeasurable Y (multivariateGaussian Θ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    (continuous_gaussianPosterior_real Matrix.PosDef.one _).measurable.aemeasurable
  change cdf ((multivariateGaussian Θ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Y) π = 0
  rw [Measure.cdf_map _ Y hY_meas π]
  have hempty : Y ⁻¹' Iic π = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hge := exp_neg_half_le_gaussianPosterior_one_superlevelHyp_sqNormFn_fin_two hΘ x
    exact not_lt_of_ge (mem_Iic.mp hx) (hπ.trans_le hge)
  rw [hempty, measureReal_empty]

end PlanarUniversalLowerBound

/-! ### Valid Mahalanobis chi-squared consonant inferential model comparison -/

section MahalanobisConsonantIM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pivotal Mahalanobis chi-squared plausibility contour
$\pi_x(\theta) = 1 - F_{\chi^2_D}(\langle x - \theta, S^{-1}(x - \theta) \rangle)$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def mahalanobisContour (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) : ℝ :=
  1 - cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι))
    ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫

lemma mahalanobisContour_def (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) :
    mahalanobisContour S x θ =
      1 - cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι))
        ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫ := rfl

@[simp, grind =]
lemma mahalanobisContour_apply (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) :
    mahalanobisContour S x θ =
      1 - cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι))
        ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫ := rfl

/-- The Mahalanobis plausibility contour `mahalanobisContour` takes nonnegative values everywhere.
-/
theorem mahalanobisContour_nonneg (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) :
    0 ≤ mahalanobisContour S x θ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  exact sub_nonneg.mpr (cdf_le_one _ _)

/-- The Mahalanobis plausibility contour `mahalanobisContour` is bounded above by $1$ everywhere. -/
theorem mahalanobisContour_le_one (S : Matrix ι ι ℝ) (x θ : EuclideanSpace ℝ ι) :
    mahalanobisContour S x θ ≤ 1 :=
  sub_le_self 1 (cdf_nonneg _ _)

/-- On a nonempty coordinate type $\iota$, `mahalanobisContour S x x = 1` at the observed mode
$\theta = x$. -/
theorem mahalanobisContour_self [Nonempty ι] (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    mahalanobisContour S x x = 1 := by
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [mahalanobisContour_apply, sub_self, map_zero, inner_zero_left,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq hk, zero_div,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero]

/-- Under $X \sim \mathsf{N}(\theta, S)$ with positive-definite covariance $S$, the centered
Mahalanobis quadratic form $\langle X - \theta, S^{-1}(X - \theta) \rangle$ has exact central
chi-squared law `chiSquaredMeasure (Fintype.card ι)`. -/
theorem map_mahalanobisSub_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ ι) :
    (multivariateGaussian θ S).map (fun x ↦ ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫) =
      TauCeti.Probability.chiSquaredMeasure (Fintype.card ι) := by
  have hshift : (multivariateGaussian θ S).map (fun x ↦ x - θ) = multivariateGaussian 0 S := by
    simpa [sub_eq_add_neg] using
      TauCeti.Probability.map_affine_multivariateGaussian θ hS.posSemidef (1 : Matrix ι ι ℝ) (-θ)
  have hmeas_form : Measurable (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]
    fun_prop
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫) =
      mahalanobisForm S ∘ fun x ↦ x - θ := by
    ext x
    simp [mahalanobisForm_def]
  rw [hcomp, ← Measure.map_map hmeas_form (by fun_prop), hshift,
    map_mahalanobisForm_multivariateGaussian_zero hS]

/-- Under $X \sim \mathsf{N}(\theta, S)$ with positive-definite covariance $S$ on a nontrivial
finite-dimensional Euclidean space, the Mahalanobis plausibility contour
$x \mapsto \pi_x(\theta)$ has exact law $\mathrm{Unif}(0, 1)$. -/
theorem hasLaw_mahalanobisContour_uniform [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ ι) :
    HasLaw (fun x ↦ mahalanobisContour S x θ) (TauCeti.Probability.uniformMeasure 0 1)
      (multivariateGaussian θ S) := by
  let μ := TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have _ : NullSingletonClass μ := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk
  let Q : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫
  have hQ_meas : Measurable Q := by
    have hcomp : Q = mahalanobisForm S ∘ fun x ↦ x - θ := funext fun _ ↦ rfl
    rw [hcomp, funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]
    fun_prop
  have hcdf_meas : Measurable (cdf μ) := (cdf μ).mono.measurable
  let U : EuclideanSpace ℝ ι → ℝ := cdf μ ∘ Q
  have hU_meas : Measurable U := hcdf_meas.comp hQ_meas
  have hU_map : (multivariateGaussian θ S).map U = TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show U = cdf μ ∘ Q from rfl, ← Measure.map_map hcdf_meas hQ_meas,
      show Q = fun x ↦ ⟪x - θ, S⁻¹.toEuclideanLin (x - θ)⟫ from rfl,
      map_mahalanobisSub_multivariateGaussian hS θ, Measure.cdf_map_eq_volume_restrict μ,
      TauCeti.Probability.uniformMeasure_eq_smul]
    norm_num [restrict_Ioc_eq_restrict_Icc]
  have hU_law : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) (multivariateGaussian θ S) :=
    ⟨hU_meas.aemeasurable, hU_map⟩
  have hπ_eq : (fun x ↦ mahalanobisContour S x θ) = (fun u : ℝ ↦ 1 - u) ∘ U := by
    ext x
    rfl
  have hπ_meas : Measurable (fun x ↦ mahalanobisContour S x θ) := by
    rw [hπ_eq]
    exact (measurable_const.sub measurable_id).comp hU_meas
  refine ⟨hπ_meas.aemeasurable, ?_⟩
  have _ : IsProbabilityMeasure
      ((multivariateGaussian θ S).map fun x ↦ mahalanobisContour S x θ) :=
    (Measure.isProbabilityMeasure_map_iff hπ_meas.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext t
  rw [Measure.cdf_map _ _ hπ_meas.aemeasurable t,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
  have hpre : (fun x ↦ mahalanobisContour S x θ) ⁻¹' Iic t = {x | 1 - t ≤ U x} := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, hπ_eq, Function.comp_apply]
    constructor <;> intro h <;> linarith
  rw [hpre, hU_law.measureReal_eq (p := fun u : ℝ ↦ 1 - t ≤ u) measurableSet_Ici]
  change (TauCeti.Probability.uniformMeasure 0 1).real (Ici (1 - t)) = _
  split_ifs with ht0 ht1
  · rw [Measure.real, TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith),
      ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero]
  · have hsub : Ioc (0 : ℝ) 1 ⊆ Ici (1 - t) :=
      fun s hs ↦ mem_Ici.mpr (by linarith [hs.1])
    have h1 : TauCeti.Probability.uniformMeasure 0 1 (Ici (1 - t)) = 1 := by
      rw [TauCeti.Probability.uniformMeasure_apply, inter_eq_right.mpr hsub, Real.volume_Ioc,
        sub_zero, ENNReal.inv_mul_cancel (by simp) (by simp)]
    rw [Measure.real, h1, ENNReal.toReal_one]
  · rw [Measure.real, TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring

/-- Exact frequentist pivot calibration of `mahalanobisContour`: for every $\alpha \in (0, 1)$ and
parameter $\theta$, $\mathsf{P}_\theta(\pi_X(\theta) \le \alpha) = \alpha$. -/
theorem measureReal_mahalanobisContour_le_eq [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ ι) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (multivariateGaussian θ S).real {x | mahalanobisContour S x θ ≤ α} = α := by
  have hlaw := hasLaw_mahalanobisContour_uniform hS θ
  rw [hlaw.measureReal_eq (p := fun u : ℝ ↦ u ≤ α) measurableSet_Iic]
  change (TauCeti.Probability.uniformMeasure 0 1).real (Iic α) = α
  rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one α,
    ite_eq_right (not_le.mpr hα.1), ite_eq_right (not_le.mpr hα.2)]
  ring

/-- **Frequentist Validity of the Mahalanobis Consonant Inferential Model**: for any
positive-definite covariance matrix $S$ on a nontrivial finite-dimensional Euclidean space,
`contourBelief (mahalanobisContour S)` is a frequentist-calibrated lower-probability inferential
model under $X \sim \mathsf{N}(\theta, S)$. -/
theorem isCalibratedLowerProbIM_contourBelief_mahalanobisContour [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsCalibratedLowerProbIM (fun θ ↦ multivariateGaussian θ S)
      (contourBelief (mahalanobisContour S)) :=
  isCalibratedLowerProbIM_contourBelief (mahalanobisContour_le_one S) fun θ _ hα ↦
    (measureReal_mahalanobisContour_le_eq hS θ hα).le

/-- **Universal Immunity of the Mahalanobis Consonant Inferential Model to False Confidence**: for
any positive-definite covariance matrix $S$ on a nontrivial finite-dimensional Euclidean space, no
hypothesis $H \subseteq \mathbb{R}^D$ suffers from false confidence under
`contourBelief (mahalanobisContour S)`. -/
theorem not_hasFalseConfidence_contourBelief_mahalanobisContour [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (H : Set (EuclideanSpace ℝ ι)) :
    ¬ HasFalseConfidence (fun θ ↦ multivariateGaussian θ S)
      (contourBelief (mahalanobisContour S)) H :=
  (isCalibratedLowerProbIM_contourBelief_mahalanobisContour hS).not_hasFalseConfidence H

/-- In contrast with `hasFalseConfidenceAt_superlevelHyp_sqNormFn`, the squared-length hypothesis
`superlevelHyp sqNormFn Θ` is completely free of false confidence under the Mahalanobis consonant
inferential model `contourBelief (mahalanobisContour S)`. -/
theorem not_hasFalseConfidence_contourBelief_mahalanobisContour_superlevelHyp_sqNormFn
    [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) (Θ : EuclideanSpace ℝ ι) :
    ¬ HasFalseConfidence (fun θ ↦ multivariateGaussian θ S)
      (contourBelief (mahalanobisContour S)) (superlevelHyp sqNormFn Θ) :=
  not_hasFalseConfidence_contourBelief_mahalanobisContour hS (superlevelHyp sqNormFn Θ)

/-- Exact closed-form consonant belief assigned by `mahalanobisContour 1` to the squared-length
hypothesis `superlevelHyp sqNormFn Θ`:
$\underline{\Pi}_x(H_{\|\cdot\|^2}) = F_{\chi^2_D}(\max(0, \|x\| - \|\Theta\|)^2)$. -/
theorem contourBelief_mahalanobisContour_one_superlevelHyp_sqNormFn_eq [Nonempty ι]
    (Θ x : EuclideanSpace ℝ ι) :
    contourBelief (mahalanobisContour (1 : Matrix ι ι ℝ)) x (superlevelHyp sqNormFn Θ) =
      cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι))
        (max 0 (‖x‖ - ‖Θ‖) ^ 2) := by
  let μ := TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ θ : EuclideanSpace ℝ ι,
      mahalanobisContour (1 : Matrix ι ι ℝ) x θ = 1 - cdf μ (‖x - θ‖ ^ 2) := fun θ ↦ by
    simp [μ, mahalanobisContour_apply]
  have hbdd : BddAbove (mahalanobisContour (1 : Matrix ι ι ℝ) x '' (superlevelHyp sqNormFn Θ)ᶜ) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact mahalanobisContour_le_one _ x θ⟩
  rcases le_or_gt ‖x‖ ‖Θ‖ with hx | hx
  · have hx_mem : x ∈ (superlevelHyp sqNormFn Θ)ᶜ := by
      rw [compl_superlevelHyp_sqNormFn_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
      exact hx
    have hpl_ge : 1 ≤
        contourPlausibility (mahalanobisContour (1 : Matrix ι ι ℝ)) x
          (superlevelHyp sqNormFn Θ)ᶜ := by
      rw [← mahalanobisContour_self (1 : Matrix ι ι ℝ) x]
      exact le_contourPlausibility hx_mem hbdd
    have hpl_le :
        contourPlausibility (mahalanobisContour (1 : Matrix ι ι ℝ)) x
          (superlevelHyp sqNormFn Θ)ᶜ ≤ 1 :=
      contourPlausibility_le_of_forall_le zero_le_one fun θ _ ↦ mahalanobisContour_le_one _ x θ
    have hpl :
        contourPlausibility (mahalanobisContour (1 : Matrix ι ι ℝ)) x
          (superlevelHyp sqNormFn Θ)ᶜ = 1 :=
      le_antisymm hpl_le hpl_ge
    rw [contourBelief_def, hpl, sub_self, max_eq_left (sub_nonpos.mpr hx), zero_pow two_ne_zero,
      TauCeti.Probability.cdf_chiSquaredMeasure_eq hk, zero_div,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
  · have hx_pos : 0 < ‖x‖ := (norm_nonneg Θ).trans_lt hx
    let θ_star : EuclideanSpace ℝ ι := (‖Θ‖ / ‖x‖) • x
    have hθ_star_mem : θ_star ∈ (superlevelHyp sqNormFn Θ)ᶜ := by
      rw [compl_superlevelHyp_sqNormFn_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
      dsimp [θ_star]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg Θ) hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    have hdist_star : ‖x - θ_star‖ = ‖x‖ - ‖Θ‖ := by
      have hdiff : x - θ_star = ((‖x‖ - ‖Θ‖) / ‖x‖) • x := by
        dsimp [θ_star]
        rw [sub_div, div_self hx_pos.ne', sub_smul, one_smul]
      rw [hdiff, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_pos.mpr hx).le hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    have hpl_ge : 1 - cdf μ ((‖x‖ - ‖Θ‖) ^ 2) ≤
        contourPlausibility (mahalanobisContour (1 : Matrix ι ι ℝ)) x
          (superlevelHyp sqNormFn Θ)ᶜ := by
      have hval : mahalanobisContour (1 : Matrix ι ι ℝ) x θ_star =
          1 - cdf μ ((‖x‖ - ‖Θ‖) ^ 2) := by
        rw [hpt θ_star, hdist_star]
      rw [← hval]
      exact le_contourPlausibility hθ_star_mem hbdd
    have hpl_le :
        contourPlausibility (mahalanobisContour (1 : Matrix ι ι ℝ)) x
          (superlevelHyp sqNormFn Θ)ᶜ ≤ 1 - cdf μ ((‖x‖ - ‖Θ‖) ^ 2) := by
      refine contourPlausibility_le_of_forall_le ?_ fun θ hθ ↦ ?_
      · have h0 := mahalanobisContour_nonneg (1 : Matrix ι ι ℝ) x θ_star
        rwa [hpt θ_star, hdist_star] at h0
      · rw [compl_superlevelHyp_sqNormFn_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
          at hθ
        have htri : ‖x‖ - ‖Θ‖ ≤ ‖x - θ‖ := by
          linarith [norm_sub_norm_le x θ, hθ]
        have hsq : (‖x‖ - ‖Θ‖) ^ 2 ≤ ‖x - θ‖ ^ 2 :=
          pow_le_pow_left₀ (sub_pos.mpr hx).le htri 2
        rw [hpt θ]
        exact sub_le_sub_left (monotone_cdf μ hsq) 1
    have hpl :
        contourPlausibility (mahalanobisContour (1 : Matrix ι ι ℝ)) x
          (superlevelHyp sqNormFn Θ)ᶜ = 1 - cdf μ ((‖x‖ - ‖Θ‖) ^ 2) :=
      le_antisymm hpl_le hpl_ge
    rw [contourBelief_def, hpl, max_eq_right (sub_pos.mpr hx).le]
    ring

/-- Whenever $\|x\| \le \|\Theta\|$, the Mahalanobis consonant inferential model under $S = 1$
assigns zero support to the false squared-length hypothesis `superlevelHyp sqNormFn Θ`. -/
theorem contourBelief_mahalanobisContour_one_superlevelHyp_sqNormFn_eq_zero_of_norm_le
    [Nonempty ι] {Θ x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ ‖Θ‖) :
    contourBelief (mahalanobisContour (1 : Matrix ι ι ℝ)) x (superlevelHyp sqNormFn Θ) = 0 := by
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [contourBelief_mahalanobisContour_one_superlevelHyp_sqNormFn_eq,
    max_eq_left (sub_nonpos.mpr hx), zero_pow two_ne_zero,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq hk, zero_div,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]

end MahalanobisConsonantIM

/-! ### Non-convex $\vartheta$-noloco witness and correlated-covariance joint instantiation -/

section NonConvexAndCorrelatedWitness

/-- The union of the closed unit disks centered at $(0, 0)$ and $(2, 0)$ in
`EuclideanSpace ℝ (Fin 2)`, providing a genuinely non-convex $\vartheta$-noloco witness. -/
noncomputable def twoDiskUnion : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1 ∪ Metric.closedBall (EuclideanSpace.single 0 2) 1

lemma twoDiskUnion_def :
    twoDiskUnion = Metric.closedBall 0 1 ∪ Metric.closedBall (EuclideanSpace.single 0 2) 1 := rfl

@[simp, grind =]
lemma mem_twoDiskUnion_iff {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ twoDiskUnion ↔
      θ ∈ Metric.closedBall 0 1 ∪ Metric.closedBall (EuclideanSpace.single 0 2) 1 := Iff.rfl

/-- The upper boundary point $\vartheta = (0, 1)$ of the left unit disk in `twoDiskUnion`. -/
noncomputable def twoDiskBoundaryPt : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

lemma twoDiskBoundaryPt_def :
    twoDiskBoundaryPt = EuclideanSpace.single 1 1 := rfl

/-- The planar set `twoDiskUnion` is not convex: $(0, 1)$ and $(2, 1)$ belong to `twoDiskUnion`,
whereas their midpoint $(1, 1)$ has distance $\sqrt{2} > 1$ from both disk centers. -/
theorem not_convex_twoDiskUnion : ¬ Convex ℝ twoDiskUnion := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let c₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let q : EuclideanSpace ℝ (Fin 2) := c₂ + p
  have hp : p ∈ twoDiskUnion := Or.inl (by simp [p])
  have hq : q ∈ twoDiskUnion := Or.inr (by simp [q, c₂, p, dist_eq_norm])
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm : m ∈ twoDiskUnion :=
    hconv hp hq (by norm_num) (by norm_num) (by norm_num)
  have hm0 : m 0 = 1 := by
    simp [m, p, q, c₂]
  have hm1 : m 1 = 1 := by
    simp [m, p, q, c₂]
    norm_num
  rcases hm with hm_left | hm_right
  · rw [Metric.mem_closedBall, dist_zero_right] at hm_left
    have hsq_le : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
    have hsq_eq : ‖m‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hm0, hm1]
      norm_num
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm] at hm_right
    have hsq_le : ‖m - c₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (m - c₂)]
    have hdiff0 : (m - c₂) 0 = -1 := by
      simp [c₂, hm0]
      norm_num
    have hdiff1 : (m - c₂) 1 = 1 := by
      simp [c₂, hm1]
    have hsq_eq : ‖m - c₂‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hdiff0, hdiff1]
      norm_num
    linarith

/-- Despite being non-convex, `twoDiskUnion` is $\vartheta$-noloco at `twoDiskBoundaryPt` with
outward supporting normal vector $(0, 1)$. -/
theorem isNolocoAt_twoDiskUnion : IsNolocoAt twoDiskUnion twoDiskBoundaryPt := by
  let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hmem : twoDiskBoundaryPt ∈ twoDiskUnion := by
    rw [twoDiskBoundaryPt_def]
    exact Or.inl (by simp)
  have hg_ne : g ≠ 0 := by
    intro h0
    have h1 : g 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v ↦ v 1) h0
    simp [g] at h1
  have hsupp : IsSupportingNormalAt twoDiskUnion twoDiskBoundaryPt g := by
    refine isSupportingNormalAt_iff.mpr ⟨hg_ne, fun θ hθ ↦ ?_⟩
    rw [mem_supportingHalfSpace_iff, twoDiskBoundaryPt_def]
    have hinner : ⟪g, θ - EuclideanSpace.single 1 1⟫ = θ 1 - 1 := by
      simp [g, PiLp.inner_apply]
    rw [hinner]
    have hcoord_le : θ 1 ≤ 1 := by
      rcases hθ with h_left | h_right
      · rw [Metric.mem_closedBall, dist_zero_right] at h_left
        have h1 : |θ 1| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 1
        exact (le_abs_self (θ 1)).trans (h1.trans h_left)
      · let d : EuclideanSpace ℝ (Fin 2) := θ - EuclideanSpace.single 0 2
        rw [Metric.mem_closedBall, dist_eq_norm] at h_right
        have h1 : |d 1| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d 1
        have hsub1 : d 1 = θ 1 := by simp [d]
        rw [hsub1] at h1
        exact (le_abs_self (θ 1)).trans (h1.trans h_right)
    linarith
  refine IsNolocoAt.of_isSupportingNormalAt hmem hsupp fun hzero ↦ ?_
  have hbdd : Bornology.IsBounded twoDiskUnion :=
    Metric.isBounded_closedBall.union Metric.isBounded_closedBall
  have hcov : supportingHalfSpace g twoDiskBoundaryPt ⊆
      twoDiskUnion ∪ (twoDiskUnionᶜ ∩ supportingHalfSpace g twoDiskBoundaryPt) := fun θ hθ ↦ by
    by_cases hθG : θ ∈ twoDiskUnion
    · exact Or.inl hθG
    · exact Or.inr ⟨hθG, hθ⟩
  have htop : (⊤ : ℝ≥0∞) ≤ volume twoDiskUnion := by
    calc
      (⊤ : ℝ≥0∞) = volume (supportingHalfSpace g twoDiskBoundaryPt) :=
        (volume_supportingHalfSpace_eq_top hg_ne twoDiskBoundaryPt).symm
      _ ≤ volume (twoDiskUnion ∪ (twoDiskUnionᶜ ∩ supportingHalfSpace g twoDiskBoundaryPt)) :=
        measure_mono hcov
      _ ≤ volume twoDiskUnion +
            volume (twoDiskUnionᶜ ∩ supportingHalfSpace g twoDiskBoundaryPt) :=
        measure_union_le _ _
      _ = volume twoDiskUnion := by rw [hzero, add_zero]
  exact (hbdd.measure_lt_top (μ := volume)).not_ge htop

/-- The correlated (non-diagonal) $2 \times 2$ covariance matrix
$\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def corrCovTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

lemma corrCovTwo_def :
    corrCovTwo = Matrix.of fun i j ↦ if i = j then 2 else 1 := rfl

@[simp, grind =]
lemma corrCovTwo_apply (i j : Fin 2) :
    corrCovTwo i j = if i = j then 2 else 1 := rfl

/-- The covariance matrix `corrCovTwo` is not diagonal. -/
theorem not_isDiag_corrCovTwo : ¬ Matrix.IsDiag corrCovTwo := by
  intro hdiag
  have h01 : corrCovTwo 0 1 = 0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
  simp at h01

/-- The correlated covariance matrix `corrCovTwo` is symmetric positive definite. -/
theorem posDef_corrCovTwo : corrCovTwo.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : x ⬝ᵥ corrCovTwo *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, corrCovTwo_apply, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero]
      ring
    rw [star_trivial, hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0
      apply hx
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Under the correlated Gaussian model $X \sim \mathsf{N}(\vartheta, \Sigma)$ with
$\vartheta = \mathrm{twoDiskBoundaryPt}$ and $\Sigma = \mathrm{corrCovTwo}$, the posterior
probability $\Pi_X(\mathrm{twoDiskUnion}^c)$ strictly first-order stochastically dominates
$\mathrm{Unif}(0, 1)$. -/
theorem strictStochasticallyLt_uniform_compl_twoDiskUnion_corrCovTwo :
    StrictStochasticallyLt (TauCeti.Probability.uniformMeasure 0 1)
      ((multivariateGaussian twoDiskBoundaryPt corrCovTwo).map fun x ↦
        (gaussianPosteriorIM corrCovTwo x).real twoDiskUnionᶜ) :=
  strictStochasticallyLt_uniform_gaussianPosterior_compl_of_isNolocoAt
    posDef_corrCovTwo twoDiskBoundaryPt isNolocoAt_twoDiskUnion

/-- **Non-Convex $\Theta$-Noloco & Correlated-Covariance False Confidence Witness**:
`twoDiskUnionᶜ` suffers from false confidence at `twoDiskBoundaryPt` under the correlated
multivariate Gaussian model with covariance `corrCovTwo`. -/
theorem hasFalseConfidenceAt_compl_twoDiskUnion_corrCovTwo :
    HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ corrCovTwo)
      (fun x H ↦ (gaussianPosteriorIM corrCovTwo x).real H)
      twoDiskUnionᶜ twoDiskBoundaryPt :=
  hasFalseConfidenceAt_gaussianPosterior_compl_of_isNolocoAt
    posDef_corrCovTwo twoDiskBoundaryPt isNolocoAt_twoDiskUnion

/-- Joint non-convex and correlated-covariance existence result: there exist a non-convex subset
$G \subseteq \mathbb{R}^2$, a boundary parameter $\Theta \in \mathbb{R}^2$, and a non-diagonal
positive-definite covariance matrix $S$ such that $G$ is $\Theta$-noloco and $G^c$ exhibits false
confidence at $\Theta$. -/
theorem exists_nonconvex_isNolocoAt_nondiag_hasFalseConfidenceAt :
    ∃ (G : Set (EuclideanSpace ℝ (Fin 2))) (Θ : EuclideanSpace ℝ (Fin 2))
      (S : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ Convex ℝ G ∧ IsNolocoAt G Θ ∧ S.PosDef ∧ ¬ Matrix.IsDiag S ∧
        HasFalseConfidenceAt (fun θ ↦ multivariateGaussian θ S)
          (fun x H ↦ (gaussianPosteriorIM S x).real H) Gᶜ Θ :=
  ⟨twoDiskUnion, twoDiskBoundaryPt, corrCovTwo, not_convex_twoDiskUnion, isNolocoAt_twoDiskUnion,
    posDef_corrCovTwo, not_isDiag_corrCovTwo, hasFalseConfidenceAt_compl_twoDiskUnion_corrCovTwo⟩

end NonConvexAndCorrelatedWitness

end Papers.arxiv_2404_16228
