module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v2), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2402_08543.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.SquareRootSeminorm
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Examples of Bounded SNR, Regularizers (Assumption A4), and Models (Assumption A5)

This module formalizes Appendices B and C (plus the Appendix D.1 Generalized LASSO Lipschitz
remark) of Zou, Auddy, Rahnama Rad, and Maleki (arXiv:2402.08543v2) for the leave-one-out
cross-validation consistency analysis:

1. **Bounded Signal-to-Noise Ratio (`subsec:bd_snr`)**: upper and lower covariance bounds on linear
   projections of centered multivariate Gaussians, together with inverse conditional variance bounds
   for logistic and Poisson regression.
2. **Regularizer examples for Assumption A4 (`subsec:assumption_a4`)**: nonnegativity, zero value,
   convexity, and Lipschitz continuity for LASSO, Group LASSO, Generalized LASSO, and Schatten
   `q`-norms (with the nuclear norm at `q = 1`), plus explicit counterexamples to the omitted `√m`
   and `‖D‖` factors in the Generalized LASSO Lipschitz remarks.
3. **Regression examples for Assumption A5 (`subsec:assumption_a5`)**: nonnegativity, convexity,
   `C¹` smoothness, joint measurability, polynomial growth of losses and derivatives, and marginal
   response moment bounds for Gaussian linear regression, logistic regression, and softplus-link
   Poisson regression.

## Main declarations

- **Bounded SNR**: `variance_inner_le_of_multivariateGaussian`,
  `le_variance_inner_of_multivariateGaussian`, `logistic_inv_var_bounds`,
  `poisson_inv_var_lower_bound`, `poisson_inv_var_upper_bound`.
- **Assumption A4 regularizers**: `lassoPenalty`, `lassoPenalty_def`, `lassoPenalty_nonneg`,
  `lassoPenalty_zero`, `convexOn_lassoPenalty`, `lipschitzWith_lassoPenalty`,
  `groupLassoPenalty`, `groupLassoPenalty_def`, `groupLassoPenalty_nonneg`,
  `groupLassoPenalty_zero`, `convexOn_groupLassoPenalty`, `lipschitzWith_groupLassoPenalty`,
  `genLassoPenalty`, `genLassoPenalty_def`, `genLassoPenalty_nonneg`, `genLassoPenalty_zero`,
  `convexOn_genLassoPenalty`, `lipschitzWith_genLassoPenalty`,
  `exists_counterexample_genLasso_opNorm_lipschitz`,
  `exists_counterexample_genLasso_sqrt_m_lipschitz`, `convexOn_schattenNorm`,
  `abs_schattenNorm_sub_le_frobenius_of_le_two`, `abs_schattenNorm_sub_le_frobenius_of_two_le`,
  `abs_schattenNorm_sub_le_sqrt_card_frobenius`.
- **Assumption A5 losses and moments**: `linearLoss`, `linearLoss_def`, `linearLoss_nonneg`,
  `convexOn_linearLoss`, `contDiff_linearLoss`, `continuous_uncurry_linearLoss`,
  `measurable_uncurry_linearLoss`, `linearLoss_le`, `deriv_linearLoss`,
  `abs_deriv_linearLoss_le`, `isPolyGrowthLoss_linearLoss`, `linear_gaussian_moment_le`,
  `hasBoundedMoments_linear_gaussian`, `logisticLoss`, `logisticLoss_def`, `logisticLoss_nonneg`,
  `convexOn_logisticLoss`, `contDiff_logisticLoss`, `abs_logisticLoss_le`, `deriv_logisticLoss`,
  `abs_deriv_logisticLoss_le`, `exists_counterexample_logistic_printed_sign`,
  `bernoulli_moment_le_one`, `poissonLoss`, `poissonLoss_def`, `poissonLoss_nonneg`,
  `convexOn_poissonLoss`, `contDiff_poissonLoss`, `deriv_poissonLoss`,
  `abs_deriv_poissonLoss_le`, `poissonLoss_poly_growth`, `poisson_gaussian_moment_le`,
  `exists_const_poisson_gaussian_moment_le`, `exists_counterexample_poisson_cond_moment_step`.

## Source correspondence

Corresponds to `Consistency_LO.tex` (`arXiv:2402.08543v2`):
- Appendix B (`\label{subsec:bd_snr}`): `variance_inner_le_of_multivariateGaussian`,
  `le_variance_inner_of_multivariateGaussian`, `logistic_inv_var_bounds`,
  `poisson_inv_var_lower_bound`, `poisson_inv_var_upper_bound`.
- Appendix C.1 (`\label{subsec:assumption_a4}`) and Appendix D.1 Generalized LASSO example:
  LASSO, Group LASSO, Generalized LASSO, and Schatten/nuclear norm properties.
- Appendix C.2 (`\label{subsec:assumption_a5}`): linear, logistic, and Poisson regression losses
  and moment bounds.

## Formalization notes

- In Appendix C.1 (`Consistency_LO.tex:1038`, `arXiv:2402.08543v2`), the Generalized LASSO example
  states that `‖D β‖₁` is `σ_max(D)`-Lipschitz, whereas the Appendix D.1 example
  (`Consistency_LO.tex:1281`) writes `√m ‖x - y‖₂` without `σ_max(D)`. The sharp Euclidean-to-`ℓ₁`
  Lipschitz bound is `√m * ‖D‖` (`lipschitzWith_genLassoPenalty`), while
  `exists_counterexample_genLasso_opNorm_lipschitz` (`m = p = 4`, `D = 1`) and
  `exists_counterexample_genLasso_sqrt_m_lipschitz` (`m = p = 1`, `D = 2 • 1`) show that neither
  factor can be omitted.
- In Appendix C.2 (`arXiv:2402.08543v2`), the logistic negative log-likelihood
  (`Consistency_LO.tex:1129`) prints `log(1 - e^{-z})` in the first term in place of
  `-log((1 + e^{-z})⁻¹) = log(1 + e^{-z})` (witnessed by
  `exists_counterexample_logistic_printed_sign`).
- In the Appendix C.2 Poisson example (`arXiv:2402.08543v2`), the intermediate conditional moment
  step `E(|y|^m | x_i) ≤ (C_* μ)^m m^m` (`Consistency_LO.tex:1164`) fails as `μ → 0⁺` for `m = 2`
  since `E_{y ∼ Poisson(μ)}[y²] ≥ μ` (witnessed by
  `exists_counterexample_poisson_cond_moment_step`), while the target marginal bound
  `E[y^m] ≤ (C_* m)^m exp(m² C_X ξ² / 2)` (`Consistency_LO.tex:1168–1173`) holds for all `m : ℕ`
  (`exists_const_poisson_gaussian_moment_le`, proved via `poisson_gaussian_moment_le`). Likewise,
  the intermediate loss step `|y log log(1 + e^z)| ≤ |y log(log 2 + |z|)|`
  (`Consistency_LO.tex:1179`) fails for `z ≪ 0`, and `poissonLoss_poly_growth` proves the quadratic
  growth bound directly.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Nat NNReal

namespace Papers.arxiv_2402_08543

/-! ### Private Helpers -/

private lemma log_one_add_exp_pos (z : ℝ) : 0 < Real.log (1 + Real.exp z) :=
  Real.log_pos (by linarith [Real.exp_pos z])

private lemma log_one_add_exp_le (z : ℝ) :
    Real.log (1 + Real.exp z) ≤ Real.log 2 + max z 0 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [max_eq_right hz, add_zero]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr hz])
  · rw [max_eq_left hz.le]
    have h1 : 1 ≤ Real.exp z := Real.one_le_exp hz.le
    calc Real.log (1 + Real.exp z)
        ≤ Real.log (2 * Real.exp z) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + z := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos z).ne', Real.log_exp]

private lemma log_one_add_exp_le_abs (z : ℝ) :
    Real.log (1 + Real.exp z) ≤ Real.log 2 + |z| :=
  (log_one_add_exp_le z).trans (add_le_add_right (max_le (le_abs_self z) (abs_nonneg z)) _)

private lemma convexOn_of_subadd_abs_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = |c| * f x) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  exact (hadd (a • x) (b • y)).trans_eq (by
    rw [hsmul a x, hsmul b y, abs_of_nonneg ha, abs_of_nonneg hb]; rfl)

private lemma hasDerivAt_softplus (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
      (Real.exp z / (1 + Real.exp z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add (1 : ℝ)
  exact h1.log (by positivity)

private lemma convexOn_softplus :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) := by
  have hdiff : Differentiable ℝ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) :=
    fun z ↦ (hasDerivAt_softplus z).differentiableAt
  refine Monotone.convexOn_univ_of_deriv hdiff fun z₁ z₂ hz ↦ ?_
  rw [(hasDerivAt_softplus z₁).deriv, (hasDerivAt_softplus z₂).deriv]
  have h1 : Real.exp z₁ / (1 + Real.exp z₁) = 1 - (1 + Real.exp z₁)⁻¹ := by
    field_simp [ne_of_gt (by positivity : 0 < 1 + Real.exp z₁)]
    ring
  have h2 : Real.exp z₂ / (1 + Real.exp z₂) = 1 - (1 + Real.exp z₂)⁻¹ := by
    field_simp [ne_of_gt (by positivity : 0 < 1 + Real.exp z₂)]
    ring
  rw [h1, h2]
  have hexp : 1 + Real.exp z₁ ≤ 1 + Real.exp z₂ := by linarith [Real.exp_le_exp.mpr hz]
  have hinv : (1 + Real.exp z₂)⁻¹ ≤ (1 + Real.exp z₁)⁻¹ :=
    inv_anti₀ (by positivity) hexp
  linarith

/-! ### 1. Appendix B: Bounded Signal-to-Noise Ratio -/

section BoundedSNR

private lemma variance_inner_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (β_star : EuclideanSpace ℝ (Fin p)) :
    Var[fun ω ↦ ⟪X ω, β_star⟫_ℝ; P] = ⟪β_star, S.toEuclideanLin β_star⟫_ℝ := by
  have hfun : (fun ω ↦ ⟪X ω, β_star⟫_ℝ) =
      (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪β_star, x⟫_ℝ) ∘ X := by
    ext ω; exact (real_inner_comm (X ω) β_star).symm
  have hmap : HasLaw (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪β_star, x⟫_ℝ)
      (gaussianReal 0 (⟪β_star, S.toEuclideanLin β_star⟫_ℝ).toNNReal)
      (multivariateGaussian 0 S) := by
    have h := hasLaw_map (P := multivariateGaussian 0 S)
      (X := fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪β_star, x⟫_ℝ)
      (continuous_const.inner continuous_id).measurable.aemeasurable
    rw [TauCeti.Probability.map_inner_multivariateGaussian 0 β_star hS, inner_zero_right] at h
    exact h
  have hinner_law : HasLaw (fun ω ↦ ⟪X ω, β_star⟫_ℝ)
      (gaussianReal 0 (⟪β_star, S.toEuclideanLin β_star⟫_ℝ).toNNReal) P := by
    rw [hfun]; exact hmap.comp hX
  have hnonneg : 0 ≤ ⟪β_star, S.toEuclideanLin β_star⟫_ℝ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, dotProduct_comm] using hS.dotProduct_mulVec_nonneg β_star.ofLp
  rw [hinner_law.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hnonneg]

/-- For a centered multivariate Gaussian vector `X ∼ N(0, S)` whose covariance matrix satisfies
`vᵀ S v ≤ (C_X / p) * ‖v‖²`, the variance of `⟪X, β_star⟫` is at most `(C_X / p) * ‖β_star‖²`. -/
theorem variance_inner_le_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P)
    {C_X : ℝ} (hS_bound : ∀ v : EuclideanSpace ℝ (Fin p),
      ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / (p : ℝ)) * ‖v‖ ^ 2)
    (β_star : EuclideanSpace ℝ (Fin p)) :
    Var[fun ω ↦ ⟪X ω, β_star⟫_ℝ; P] ≤ (C_X / (p : ℝ)) * ‖β_star‖ ^ 2 := by
  rw [variance_inner_of_multivariateGaussian hS hX β_star]
  exact hS_bound β_star

/-- For a centered multivariate Gaussian vector `X ∼ N(0, S)` whose covariance matrix satisfies
`(c_X / p) * ‖v‖² ≤ vᵀ S v`, the variance of `⟪X, β_star⟫` is at least `(c_X / p) * ‖β_star‖²`. -/
theorem le_variance_inner_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P)
    {c_X : ℝ} (hS_lower : ∀ v : EuclideanSpace ℝ (Fin p),
      (c_X / (p : ℝ)) * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ)
    (β_star : EuclideanSpace ℝ (Fin p)) :
    (c_X / (p : ℝ)) * ‖β_star‖ ^ 2 ≤ Var[fun ω ↦ ⟪X ω, β_star⟫_ℝ; P] := by
  rw [variance_inner_of_multivariateGaussian hS hX β_star]
  exact hS_lower β_star

/-- Inverse conditional variance bounds for logistic regression:
`4 ≤ (exp(-z / 2) + exp(z / 2))² ≤ 2 * (exp |z| + 1)` for all `z : ℝ`. -/
theorem logistic_inv_var_bounds (z : ℝ) :
    4 ≤ (Real.exp (-z / 2) + Real.exp (z / 2)) ^ 2 ∧
      (Real.exp (-z / 2) + Real.exp (z / 2)) ^ 2 ≤ 2 * (Real.exp |z| + 1) := by
  have hprod : Real.exp (-z / 2) * Real.exp (z / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hexp_sq : (Real.exp (-z / 2) + Real.exp (z / 2)) ^ 2 =
      Real.exp (-z) + Real.exp z + 2 := by
    have h1 : Real.exp (-z / 2) ^ 2 = Real.exp (-z) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (z / 2) ^ 2 = Real.exp z := by
      rw [sq, ← Real.exp_add]; ring_nf
    linear_combination h1 + h2 + 2 * hprod
  refine ⟨?_, ?_⟩
  · have hdiff : 0 ≤ (Real.exp (-z / 2) - Real.exp (z / 2)) ^ 2 := sq_nonneg _
    nlinarith [hprod, hdiff]
  · rw [hexp_sq]
    have hle1 : Real.exp (-z) ≤ Real.exp |z| := Real.exp_le_exp.mpr (neg_le_abs z)
    have hle2 : Real.exp z ≤ Real.exp |z| := Real.exp_le_exp.mpr (le_abs_self z)
    linarith

/-- Lower bound on the inverse conditional variance for softplus-link Poisson regression:
`(log 2 + max z 0)⁻¹ ≤ (log (1 + exp z))⁻¹` for all `z : ℝ`. -/
theorem poisson_inv_var_lower_bound (z : ℝ) :
    (Real.log 2 + max z 0)⁻¹ ≤ (Real.log (1 + Real.exp z))⁻¹ :=
  inv_anti₀ (log_one_add_exp_pos z) (log_one_add_exp_le z)

/-- Upper bound on the inverse conditional variance for softplus-link Poisson regression on
`z > 0`: `(log (1 + exp z))⁻¹ ≤ z⁻¹`. -/
theorem poisson_inv_var_upper_bound {z : ℝ} (hz : 0 < z) :
    (Real.log (1 + Real.exp z))⁻¹ ≤ z⁻¹ := by
  refine inv_anti₀ hz ?_
  calc z = Real.log (Real.exp z) := (Real.log_exp z).symm
    _ ≤ Real.log (1 + Real.exp z) := Real.log_le_log (Real.exp_pos z) (by linarith)

end BoundedSNR

/-! ### 2. Appendix C.1: Regularizer Examples for Assumption A4 -/

section Regularizers

/-! #### LASSO -/

/-- The LASSO (`ℓ₁`) penalty `β ↦ ∑ j, |β j|` on `EuclideanSpace ℝ (Fin p)`. -/
def lassoPenalty {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin p, |β j|

/-- Definitional expansion of `lassoPenalty`. -/
theorem lassoPenalty_def {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) :
    lassoPenalty β = ∑ j : Fin p, |β j| := rfl

/-- The LASSO penalty is nonnegative. -/
theorem lassoPenalty_nonneg {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) : 0 ≤ lassoPenalty β :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The LASSO penalty vanishes at zero. -/
@[simp]
theorem lassoPenalty_zero {p : ℕ} : lassoPenalty (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  simp [lassoPenalty_def]

private lemma lassoPenalty_add_le {p : ℕ} (β γ : EuclideanSpace ℝ (Fin p)) :
    lassoPenalty (β + γ) ≤ lassoPenalty β + lassoPenalty γ := by
  simp only [lassoPenalty_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (β j) (γ j)

private lemma lassoPenalty_smul {p : ℕ} (c : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    lassoPenalty (c • β) = |c| * lassoPenalty β := by
  simp only [lassoPenalty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [abs_mul]

/-- The LASSO penalty is convex on `EuclideanSpace ℝ (Fin p)`. -/
theorem convexOn_lassoPenalty (p : ℕ) :
    ConvexOn ℝ Set.univ (lassoPenalty (p := p)) :=
  convexOn_of_subadd_abs_smul lassoPenalty_add_le lassoPenalty_smul

/-- The LASSO penalty is `√p`-Lipschitz on `EuclideanSpace ℝ (Fin p)`. -/
theorem lipschitzWith_lassoPenalty (p : ℕ) :
    LipschitzWith (⟨Real.sqrt p, Real.sqrt_nonneg p⟩ : ℝ≥0) (lassoPenalty (p := p)) := by
  refine LipschitzWith.of_dist_le_mul fun β γ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |lassoPenalty β - lassoPenalty γ| ≤ Real.sqrt p * ‖β - γ‖
  have h1 : lassoPenalty β ≤ lassoPenalty (β - γ) + lassoPenalty γ := by
    simpa [sub_add_cancel] using lassoPenalty_add_le (β - γ) γ
  have h2 : lassoPenalty γ ≤ lassoPenalty (β - γ) + lassoPenalty β := by
    have hneg : lassoPenalty (-(β - γ)) = lassoPenalty (β - γ) := by
      simpa using lassoPenalty_smul (-1) (β - γ)
    have h' := lassoPenalty_add_le (-(β - γ)) β
    rw [hneg, show -(β - γ) + β = γ by abel] at h'
    exact h'
  have habs : |lassoPenalty β - lassoPenalty γ| ≤ lassoPenalty (β - γ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hcs := PiLp.sum_norm_le_sqrt_card_mul_norm (β - γ)
  simp only [Fintype.card_fin, Real.norm_eq_abs] at hcs
  exact habs.trans hcs

/-! #### Group LASSO -/

/-- The Group LASSO penalty `β ↦ ∑ g, √⟪β g, (K g) (β g)⟫` on `PiLp 2` of group blocks. -/
def groupLassoPenalty {G : ℕ} {d : Fin G → ℕ}
    (K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ)
    (β : PiLp 2 (fun g : Fin G ↦ EuclideanSpace ℝ (Fin (d g)))) : ℝ :=
  ∑ g : Fin G, Real.sqrt ⟪β g, (K g).toEuclideanLin (β g)⟫_ℝ

/-- Definitional expansion of `groupLassoPenalty`. -/
theorem groupLassoPenalty_def {G : ℕ} {d : Fin G → ℕ}
    (K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ)
    (β : PiLp 2 (fun g : Fin G ↦ EuclideanSpace ℝ (Fin (d g)))) :
    groupLassoPenalty K β = ∑ g : Fin G, Real.sqrt ⟪β g, (K g).toEuclideanLin (β g)⟫_ℝ := rfl

/-- The Group LASSO penalty is nonnegative. -/
theorem groupLassoPenalty_nonneg {G : ℕ} {d : Fin G → ℕ}
    (K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ)
    (β : PiLp 2 (fun g : Fin G ↦ EuclideanSpace ℝ (Fin (d g)))) :
    0 ≤ groupLassoPenalty K β :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- The Group LASSO penalty vanishes at zero. -/
@[simp]
theorem groupLassoPenalty_zero {G : ℕ} {d : Fin G → ℕ}
    (K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ) :
    groupLassoPenalty K 0 = 0 := by
  simp [groupLassoPenalty_def]

private lemma quadForm_nonneg_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct_comm] using hA.dotProduct_mulVec_nonneg x.ofLp

private lemma convexOn_quadForm_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, A.toEuclideanLin x⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsym (u v : EuclideanSpace ℝ (Fin m)) :
      ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪v, A.toEuclideanLin u⟫_ℝ := by
    calc ⟪u, A.toEuclideanLin v⟫_ℝ
        = ⟪A.toEuclideanLin v, u⟫_ℝ := real_inner_comm _ _
      _ = ⟪v, (LinearMap.adjoint A.toEuclideanLin) u⟫_ℝ :=
          (LinearMap.adjoint_inner_right A.toEuclideanLin v u).symm
      _ = ⟪v, A.conjTranspose.toEuclideanLin u⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      _ = ⟪v, A.toEuclideanLin u⟫_ℝ := by rw [hA.isHermitian.eq]
  have hpos : 0 ≤ a * b * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg_of_posSemidef hA (x - y))
  have hexp1 : ⟪a • x + b • y, A.toEuclideanLin (a • x + b • y)⟫_ℝ =
      a ^ 2 * ⟪x, A.toEuclideanLin x⟫_ℝ + 2 * a * b * ⟪x, A.toEuclideanLin y⟫_ℝ +
        b ^ 2 * ⟪y, A.toEuclideanLin y⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, hsym y x]
    ring
  have hexp2 : ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ =
      ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪x, A.toEuclideanLin y⟫_ℝ +
        ⟪y, A.toEuclideanLin y⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsym y x]
    ring
  have hbal : a * ⟪x, A.toEuclideanLin x⟫_ℝ + b * ⟪y, A.toEuclideanLin y⟫_ℝ -
      ⟪a • x + b • y, A.toEuclideanLin (a • x + b • y)⟫_ℝ =
      a * b * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ := by
    rw [hexp1, hexp2]
    calc a * ⟪x, A.toEuclideanLin x⟫_ℝ + b * ⟪y, A.toEuclideanLin y⟫_ℝ -
          (a ^ 2 * ⟪x, A.toEuclideanLin x⟫_ℝ + 2 * a * b * ⟪x, A.toEuclideanLin y⟫_ℝ +
            b ^ 2 * ⟪y, A.toEuclideanLin y⟫_ℝ)
        = (a + b) * (a * ⟪x, A.toEuclideanLin x⟫_ℝ + b * ⟪y, A.toEuclideanLin y⟫_ℝ) -
            (a ^ 2 * ⟪x, A.toEuclideanLin x⟫_ℝ + 2 * a * b * ⟪x, A.toEuclideanLin y⟫_ℝ +
              b ^ 2 * ⟪y, A.toEuclideanLin y⟫_ℝ) := by rw [hab, one_mul]
      _ = a * b * (⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪x, A.toEuclideanLin y⟫_ℝ +
            ⟪y, A.toEuclideanLin y⟫_ℝ) := by ring
  simp only [smul_eq_mul]
  linarith

private lemma quadForm_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪c • x, A.toEuclideanLin (c • x)⟫_ℝ = c ^ 2 * ⟪x, A.toEuclideanLin x⟫_ℝ := by
  simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  ring

private lemma groupLassoPenalty_add_le {G : ℕ} {d : Fin G → ℕ}
    {K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ} (hK : ∀ g, (K g).PosSemidef)
    (β γ : PiLp 2 (fun g : Fin G ↦ EuclideanSpace ℝ (Fin (d g)))) :
    groupLassoPenalty K (β + γ) ≤ groupLassoPenalty K β + groupLassoPenalty K γ := by
  simp only [groupLassoPenalty_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  exact TauCeti.sqrt_add_le_of_convexOn_smul_sq
    (convexOn_quadForm_of_posSemidef (hK g)) (quadForm_smul (K g)) (β g) (γ g)

private lemma groupLassoPenalty_smul {G : ℕ} {d : Fin G → ℕ}
    (K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ) (c : ℝ)
    (β : PiLp 2 (fun g : Fin G ↦ EuclideanSpace ℝ (Fin (d g)))) :
    groupLassoPenalty K (c • β) = |c| * groupLassoPenalty K β := by
  simp only [groupLassoPenalty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [PiLp.smul_apply, quadForm_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- When all group matrices `K g` are positive semidefinite, `groupLassoPenalty K` is convex. -/
theorem convexOn_groupLassoPenalty {G : ℕ} {d : Fin G → ℕ}
    {K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ} (hK : ∀ g, (K g).PosSemidef) :
    ConvexOn ℝ Set.univ (groupLassoPenalty K) :=
  convexOn_of_subadd_abs_smul (groupLassoPenalty_add_le hK) (groupLassoPenalty_smul K)

/-- When all group matrices `K g` are positive semidefinite, `groupLassoPenalty K` is
`√(∑ g, ‖K g‖)`-Lipschitz on `PiLp 2`. -/
theorem lipschitzWith_groupLassoPenalty {G : ℕ} {d : Fin G → ℕ}
    {K : ∀ g : Fin G, Matrix (Fin (d g)) (Fin (d g)) ℝ} (hK : ∀ g, (K g).PosSemidef) :
    LipschitzWith (⟨Real.sqrt (∑ g : Fin G, ‖K g‖), Real.sqrt_nonneg _⟩ : ℝ≥0)
      (groupLassoPenalty K) := by
  refine LipschitzWith.of_dist_le_mul fun β γ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |groupLassoPenalty K β - groupLassoPenalty K γ| ≤ Real.sqrt (∑ g, ‖K g‖) * ‖β - γ‖
  have h1 : groupLassoPenalty K β ≤ groupLassoPenalty K (β - γ) + groupLassoPenalty K γ := by
    simpa [sub_add_cancel] using groupLassoPenalty_add_le hK (β - γ) γ
  have h2 : groupLassoPenalty K γ ≤ groupLassoPenalty K (β - γ) + groupLassoPenalty K β := by
    have hneg : groupLassoPenalty K (-(β - γ)) = groupLassoPenalty K (β - γ) := by
      simpa using groupLassoPenalty_smul K (-1) (β - γ)
    have h' := groupLassoPenalty_add_le hK (-(β - γ)) β
    rw [hneg, show -(β - γ) + β = γ by abel] at h'
    exact h'
  have habs : |groupLassoPenalty K β - groupLassoPenalty K γ| ≤ groupLassoPenalty K (β - γ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm (g : Fin G) :
      Real.sqrt ⟪(β - γ) g, (K g).toEuclideanLin ((β - γ) g)⟫_ℝ ≤
        Real.sqrt ‖K g‖ * ‖(β - γ) g‖ := by
    have hinner : ⟪(β - γ) g, (K g).toEuclideanLin ((β - γ) g)⟫_ℝ ≤
        ‖K g‖ * ‖(β - γ) g‖ ^ 2 := by
      calc ⟪(β - γ) g, (K g).toEuclideanLin ((β - γ) g)⟫_ℝ
          ≤ |⟪(β - γ) g, (K g).toEuclideanLin ((β - γ) g)⟫_ℝ| := le_abs_self _
        _ ≤ ‖(β - γ) g‖ * ‖(K g).toEuclideanLin ((β - γ) g)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖(β - γ) g‖ * (‖K g‖ * ‖(β - γ) g‖) := by
            gcongr
            exact (K g).l2_opNorm_mulVec ((β - γ) g)
        _ = ‖K g‖ * ‖(β - γ) g‖ ^ 2 := by ring
    calc Real.sqrt ⟪(β - γ) g, (K g).toEuclideanLin ((β - γ) g)⟫_ℝ
        ≤ Real.sqrt (‖K g‖ * ‖(β - γ) g‖ ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt ‖K g‖ * ‖(β - γ) g‖ := by
          rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun g : Fin G ↦ Real.sqrt ‖K g‖) (fun g : Fin G ↦ ‖(β - γ) g‖)
  have hsq1 : ∑ g : Fin G, Real.sqrt ‖K g‖ ^ 2 = ∑ g : Fin G, ‖K g‖ :=
    Finset.sum_congr rfl fun g _ ↦ Real.sq_sqrt (norm_nonneg _)
  have hsq2 : Real.sqrt (∑ g : Fin G, ‖(β - γ) g‖ ^ 2) = ‖β - γ‖ := by
    simpa only [Real.sqrt_eq_rpow] using (PiLp.norm_eq_of_L2 (β - γ)).symm
  rw [hsq1, hsq2] at hcs
  exact habs.trans ((Finset.sum_le_sum fun g _ ↦ hterm g).trans hcs)

/-! #### Generalized LASSO -/

/-- The Generalized LASSO penalty `β ↦ ∑ i, |(D.toEuclideanLin β) i|`. -/
def genLassoPenalty {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin m, |(D.toEuclideanLin β) i|

/-- Definitional expansion of `genLassoPenalty`. -/
theorem genLassoPenalty_def {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    genLassoPenalty D β = ∑ i : Fin m, |(D.toEuclideanLin β) i| := rfl

/-- The Generalized LASSO penalty is nonnegative. -/
theorem genLassoPenalty_nonneg {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    0 ≤ genLassoPenalty D β :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The Generalized LASSO penalty vanishes at zero. -/
@[simp]
theorem genLassoPenalty_zero {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ) :
    genLassoPenalty D 0 = 0 := by
  simp [genLassoPenalty_def]

private lemma genLassoPenalty_add_le {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ)
    (β γ : EuclideanSpace ℝ (Fin p)) :
    genLassoPenalty D (β + γ) ≤ genLassoPenalty D β + genLassoPenalty D γ := by
  simp only [genLassoPenalty_def, map_add, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le _ _

private lemma genLassoPenalty_smul {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ) (c : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    genLassoPenalty D (c • β) = |c| * genLassoPenalty D β := by
  simp only [genLassoPenalty_def, map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- The Generalized LASSO penalty is convex on `EuclideanSpace ℝ (Fin p)`. -/
theorem convexOn_genLassoPenalty {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ) :
    ConvexOn ℝ Set.univ (genLassoPenalty D) :=
  convexOn_of_subadd_abs_smul (genLassoPenalty_add_le D) (genLassoPenalty_smul D)

/-- The Generalized LASSO penalty `β ↦ ‖D β‖₁` is `(√m * ‖D‖)`-Lipschitz on
`EuclideanSpace ℝ (Fin p)`. -/
theorem lipschitzWith_genLassoPenalty {m p : ℕ} (D : Matrix (Fin m) (Fin p) ℝ) :
    LipschitzWith
      (⟨Real.sqrt m * ‖D‖, mul_nonneg (Real.sqrt_nonneg m) (norm_nonneg D)⟩ : ℝ≥0)
      (genLassoPenalty D) := by
  refine LipschitzWith.of_dist_le_mul fun β γ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |genLassoPenalty D β - genLassoPenalty D γ| ≤ Real.sqrt m * ‖D‖ * ‖β - γ‖
  have h1 : genLassoPenalty D β ≤ genLassoPenalty D (β - γ) + genLassoPenalty D γ := by
    simpa [sub_add_cancel] using genLassoPenalty_add_le D (β - γ) γ
  have h2 : genLassoPenalty D γ ≤ genLassoPenalty D (β - γ) + genLassoPenalty D β := by
    have hneg : genLassoPenalty D (-(β - γ)) = genLassoPenalty D (β - γ) := by
      simpa using genLassoPenalty_smul D (-1) (β - γ)
    have h' := genLassoPenalty_add_le D (-(β - γ)) β
    rw [hneg, show -(β - γ) + β = γ by abel] at h'
    exact h'
  have habs : |genLassoPenalty D β - genLassoPenalty D γ| ≤ genLassoPenalty D (β - γ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hcs := PiLp.sum_norm_le_sqrt_card_mul_norm (D.toEuclideanLin (β - γ))
  simp only [Fintype.card_fin, Real.norm_eq_abs] at hcs
  have hop : ‖D.toEuclideanLin (β - γ)‖ ≤ ‖D‖ * ‖β - γ‖ := D.l2_opNorm_mulVec (β - γ)
  calc |genLassoPenalty D β - genLassoPenalty D γ|
      ≤ genLassoPenalty D (β - γ) := habs
    _ ≤ Real.sqrt m * ‖D.toEuclideanLin (β - γ)‖ := hcs
    _ ≤ Real.sqrt m * (‖D‖ * ‖β - γ‖) := mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg m)
    _ = Real.sqrt m * ‖D‖ * ‖β - γ‖ := by ring

/-- Counterexample showing that `genLassoPenalty D` need not be `‖D‖`-Lipschitz when `m > 1`:
for `m = p = 4` and `D = 1`, we have `‖D‖ = 1`, while `genLassoPenalty D` violates
`1`-Lipschitz continuity (at `β = (1, 1, 1, 1)` and `γ = 0`, `|4 - 0| = 4 > 1 * 2`). -/
theorem exists_counterexample_genLasso_opNorm_lipschitz :
    ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 ∧
      ¬ LipschitzWith ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖₊
        (genLassoPenalty (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hnorm : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  refine ⟨hnorm, fun hlip ↦ ?_⟩
  let β : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))
  have hdist : dist β 0 = 2 := by
    rw [dist_zero_right, PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin 4, ‖β i‖ ^ 2) = 4 := by norm_num [β]
    rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpen : genLassoPenalty (1 : Matrix (Fin 4) (Fin 4) ℝ) β = 4 := by
    simp [genLassoPenalty_def, Matrix.toEuclideanLin, β]
  have hbound := hlip.dist_le_mul β 0
  rw [genLassoPenalty_zero, Real.dist_eq, sub_zero, hpen, abs_of_nonneg (by norm_num),
    hdist] at hbound
  have hcoe : (‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖₊ : ℝ) = 1 := hnorm
  rw [hcoe] at hbound
  norm_num at hbound

/-- Counterexample showing that `genLassoPenalty D` need not be `√m`-Lipschitz when `‖D‖ > 1`
(as printed in Appendix D.1, `Consistency_LO.tex:1281`): for `m = p = 1` and `D = 2 • 1`,
`genLassoPenalty D` violates `√1`-Lipschitz continuity (at `β = EuclideanSpace.single 0 1` and
`γ = 0`, `|2 - 0| = 2 > 1 * 1`). -/
theorem exists_counterexample_genLasso_sqrt_m_lipschitz :
    ∃ D : Matrix (Fin 1) (Fin 1) ℝ,
      ¬ LipschitzWith ⟨Real.sqrt 1, Real.sqrt_nonneg 1⟩ (genLassoPenalty D) := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  refine ⟨D, fun hlip ↦ ?_⟩
  let β : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hdist : dist β 0 = 1 := by
    rw [dist_zero_right]
    exact (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℝ)).1 0
  have hpen : genLassoPenalty D β = 2 := by
    simp [genLassoPenalty_def, Matrix.toEuclideanLin, D, β]
  have hbound := hlip.dist_le_mul β 0
  rw [genLassoPenalty_zero, Real.dist_eq, sub_zero, hpen, abs_of_nonneg (by norm_num),
    hdist] at hbound
  change (2 : ℝ) ≤ Real.sqrt 1 * 1 at hbound
  rw [Real.sqrt_one, mul_one] at hbound
  norm_num at hbound

/-! #### Nuclear Norm and Schatten `q`-Norms -/

/-- For `1 ≤ q`, the matrix Schatten `q`-norm `Matrix.schattenNorm q` is convex on
`Matrix m n ℝ`. -/
theorem convexOn_schattenNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (Matrix.schattenNorm q : Matrix m n ℝ → ℝ) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc Matrix.schattenNorm q (a • A + b • B)
      ≤ Matrix.schattenNorm q (a • A) + Matrix.schattenNorm q (b • B) :=
        Matrix.schattenNorm_add_le hq _ _
    _ = |a| * Matrix.schattenNorm q A + |b| * Matrix.schattenNorm q B := by
        rw [Matrix.schattenNorm_smul hq0 a A, Matrix.schattenNorm_smul hq0 b B,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = a • Matrix.schattenNorm q A + b • Matrix.schattenNorm q B := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul]

private lemma abs_schattenNorm_sub_le_schattenNorm_sub
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {q : ℝ} (hq : 1 ≤ q) (A B : Matrix m n ℝ) :
    |Matrix.schattenNorm q A - Matrix.schattenNorm q B| ≤ Matrix.schattenNorm q (A - B) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hneg : Matrix.schattenNorm q (-(A - B)) = Matrix.schattenNorm q (A - B) := by
    simpa [neg_one_smul, Real.norm_eq_abs] using Matrix.schattenNorm_smul hq0 (-1 : ℝ) (A - B)
  have h1 : Matrix.schattenNorm q A ≤
      Matrix.schattenNorm q (A - B) + Matrix.schattenNorm q B := by
    simpa [sub_add_cancel] using Matrix.schattenNorm_add_le hq (A - B) B
  have h2 : Matrix.schattenNorm q B ≤
      Matrix.schattenNorm q (A - B) + Matrix.schattenNorm q A := by
    have h' := Matrix.schattenNorm_add_le hq (-(A - B)) A
    rw [hneg, show -(A - B) + A = B by abel] at h'
    exact h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `1 ≤ q ≤ 2`, the Schatten `q`-norm satisfies the Frobenius Lipschitz bound
`|‖A‖_q - ‖B‖_q| ≤ (Fintype.card n)^(1/q - 1/2) * ‖A - B‖_2`. -/
theorem abs_schattenNorm_sub_le_frobenius_of_le_two
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (A B : Matrix m n ℝ) :
    |Matrix.schattenNorm q A - Matrix.schattenNorm q B| ≤
      (Fintype.card n : ℝ) ^ (1 / q - 1 / 2) * Matrix.schattenNorm 2 (A - B) := by
  refine (abs_schattenNorm_sub_le_schattenNorm_sub hq1 A B).trans ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (A - B) 0, Matrix.schattenNorm_zero (zero_lt_one.trans_le hq1),
      Matrix.schattenNorm_zero two_pos, mul_zero]
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  let s : Fin (Fintype.card n) → ℝ := fun i ↦ (A - B).toEuclideanLin.singularValues i
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ (A - B).toEuclideanLin.singularValues_nonneg i
  have hsum_nonneg : 0 ≤ ∑ i : Fin (Fintype.card n), s i ^ q :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hs_nonneg i) q
  have hsum2_nonneg : 0 ≤ ∑ i : Fin (Fintype.card n), s i ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hs_nonneg i) 2
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin (Fintype.card n) ↦ N⁻¹) (fun i ↦ s i ^ q)
    (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
    (by simp [N, hN_pos.ne'])
    (fun i _ ↦ Real.rpow_nonneg (hs_nonneg i) q)
    ((one_le_div hq0).mpr hq2)
  have hrhs_eq : (∑ i : Fin (Fintype.card n), N⁻¹ * (s i ^ q) ^ (2 / q)) =
      N⁻¹ * ∑ i : Fin (Fintype.card n), s i ^ (2 : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hs_nonneg i), mul_div_cancel₀ 2 hq0.ne']
  have hlhs_eq : (∑ i : Fin (Fintype.card n), N⁻¹ * s i ^ q) =
      N⁻¹ * ∑ i : Fin (Fintype.card n), s i ^ q := (Finset.mul_sum _ _ _).symm
  rw [hlhs_eq, hrhs_eq] at hjensen
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le) hsum_nonneg) _)
    hjensen (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hN_pos.le) hsum_nonneg),
    show 2 / q * (1 / 2 : ℝ) = 1 / q by field_simp [hq0.ne']] at hpow
  rw [Matrix.schattenNorm_def, Matrix.schattenNorm_def]
  change (∑ i, s i ^ q) ^ (1 / q) ≤ N ^ (1 / q - 1 / 2) * (∑ i, s i ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have h1 : (∑ i, s i ^ q) ^ (1 / q) =
      N ^ (1 / q) * (N⁻¹ * ∑ i, s i ^ q) ^ (1 / q) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hN_pos.le) hsum_nonneg, Real.inv_rpow hN_pos.le,
      ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hN_pos _).ne', one_mul]
  have h2 : (N⁻¹ * ∑ i, s i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      N ^ (-(1 / 2 : ℝ)) * (∑ i, s i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hN_pos.le) hsum2_nonneg, Real.inv_rpow hN_pos.le,
      Real.rpow_neg hN_pos.le]
  calc (∑ i, s i ^ q) ^ (1 / q)
      = N ^ (1 / q) * (N⁻¹ * ∑ i, s i ^ q) ^ (1 / q) := h1
    _ ≤ N ^ (1 / q) * (N⁻¹ * ∑ i, s i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hN_pos.le _)
    _ = N ^ (1 / q) * (N ^ (-(1 / 2 : ℝ)) * (∑ i, s i ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by rw [h2]
    _ = N ^ (1 / q - 1 / 2) * (∑ i, s i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hN_pos, ← sub_eq_add_neg]

/-- For `2 ≤ q`, the Schatten `q`-norm satisfies the Frobenius Lipschitz bound
`|‖A‖_q - ‖B‖_q| ≤ ‖A - B‖_2`. -/
theorem abs_schattenNorm_sub_le_frobenius_of_two_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {q : ℝ} (hq : 2 ≤ q) (A B : Matrix m n ℝ) :
    |Matrix.schattenNorm q A - Matrix.schattenNorm q B| ≤ Matrix.schattenNorm 2 (A - B) :=
  (abs_schattenNorm_sub_le_schattenNorm_sub (by linarith) A B).trans
    (Matrix.schattenNorm_anti_left two_pos hq (A - B))

/-- For all `1 ≤ q`, the Schatten `q`-norm satisfies the uniform Frobenius Lipschitz bound
`|‖A‖_q - ‖B‖_q| ≤ √(Fintype.card n) * ‖A - B‖_2`. -/
theorem abs_schattenNorm_sub_le_sqrt_card_frobenius
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {q : ℝ} (hq : 1 ≤ q) (A B : Matrix m n ℝ) :
    |Matrix.schattenNorm q A - Matrix.schattenNorm q B| ≤
      Real.sqrt (Fintype.card n) * Matrix.schattenNorm 2 (A - B) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim A 0, Subsingleton.elim B 0, zero_lt_one.trans_le hq]
  have h1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases le_or_gt q 2 with hq2 | hq2
  · refine (abs_schattenNorm_sub_le_frobenius_of_le_two hq hq2 A B).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Matrix.schattenNorm_nonneg 2 (A - B))
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by
      have hqinv : 1 / q ≤ 1 := div_le_one_of_le₀ hq (by positivity)
      linarith)
  · refine (abs_schattenNorm_sub_le_frobenius_of_two_le hq2.le A B).trans ?_
    calc Matrix.schattenNorm 2 (A - B)
        = 1 * Matrix.schattenNorm 2 (A - B) := (one_mul _).symm
      _ ≤ Real.sqrt (Fintype.card n) * Matrix.schattenNorm 2 (A - B) :=
          mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr h1)
            (Matrix.schattenNorm_nonneg 2 (A - B))

end Regularizers

/-! ### 3. Appendix C.2: Regression Examples for Assumption A5 -/

section RegressionExamples

/-! #### Linear Regression -/

/-- The squared-error loss `linearLoss y z = (1 / 2) * (y - z)²`. -/
def linearLoss (y z : ℝ) : ℝ := (1 / 2 : ℝ) * (y - z) ^ 2

/-- Definitional expansion of `linearLoss`. -/
theorem linearLoss_def (y z : ℝ) : linearLoss y z = (1 / 2 : ℝ) * (y - z) ^ 2 := rfl

/-- The linear regression loss is nonnegative. -/
theorem linearLoss_nonneg (y z : ℝ) : 0 ≤ linearLoss y z := by
  rw [linearLoss_def]; positivity

/-- For each response `y`, `z ↦ linearLoss y z` is convex on `ℝ`. -/
theorem convexOn_linearLoss (y : ℝ) : ConvexOn ℝ Set.univ (linearLoss y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [linearLoss_def, smul_eq_mul]
  have h1 : y - (a * z₁ + b * z₂) = a * (y - z₁) + b * (y - z₂) := by
    calc y - (a * z₁ + b * z₂) = (a + b) * y - (a * z₁ + b * z₂) := by rw [hab, one_mul]
      _ = a * (y - z₁) + b * (y - z₂) := by ring
  have h2 : a * (y - z₁) ^ 2 + b * (y - z₂) ^ 2 - (a * (y - z₁) + b * (y - z₂)) ^ 2 =
      a * b * (z₁ - z₂) ^ 2 := by
    calc a * (y - z₁) ^ 2 + b * (y - z₂) ^ 2 - (a * (y - z₁) + b * (y - z₂)) ^ 2
        = (a + b) * (a * (y - z₁) ^ 2 + b * (y - z₂) ^ 2) -
            (a * (y - z₁) + b * (y - z₂)) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (z₁ - z₂) ^ 2 := by ring
  rw [h1]
  nlinarith [sq_nonneg (z₁ - z₂), mul_nonneg ha hb]

/-- For each response `y`, `z ↦ linearLoss y z` is continuously differentiable. -/
theorem contDiff_linearLoss (y : ℝ) : ContDiff ℝ 1 (linearLoss y) := by
  have hfun : linearLoss y = fun z : ℝ ↦ (1 / 2 : ℝ) * (y - z) ^ 2 := funext (linearLoss_def y)
  rw [hfun]
  fun_prop

/-- Joint continuity of `Function.uncurry linearLoss` on `ℝ × ℝ`. -/
theorem continuous_uncurry_linearLoss : Continuous (Function.uncurry linearLoss) := by
  have hfun : Function.uncurry linearLoss = fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (p.1 - p.2) ^ 2 := by
    ext ⟨y, z⟩; exact linearLoss_def y z
  rw [hfun]
  fun_prop

/-- Joint Borel measurability of `Function.uncurry linearLoss` on `ℝ × ℝ`. -/
theorem measurable_uncurry_linearLoss : Measurable (Function.uncurry linearLoss) :=
  continuous_uncurry_linearLoss.measurable

/-- Quadratic growth of the linear regression loss: `linearLoss y z ≤ y² + z²`. -/
theorem linearLoss_le (y z : ℝ) : linearLoss y z ≤ y ^ 2 + z ^ 2 := by
  rw [linearLoss_def]
  nlinarith [sq_nonneg (y + z)]

/-- Derivative of `linearLoss y` with respect to `z`: `deriv (linearLoss y) z = z - y`. -/
theorem deriv_linearLoss (y z : ℝ) : deriv (linearLoss y) z = z - y := by
  have hfun : linearLoss y = fun t : ℝ ↦ (1 / 2 : ℝ) * (y - t) ^ 2 := funext (linearLoss_def y)
  have h1 : HasDerivAt (fun t : ℝ ↦ y - t) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub y
  have h2 : HasDerivAt (linearLoss y) ((1 / 2 : ℝ) * ((2 : ℕ) * (y - z) ^ 1 * (-1))) z := by
    rw [hfun]
    exact (h1.pow 2).const_mul (1 / 2 : ℝ)
  rw [h2.deriv]
  ring

/-- Derivative bound for linear regression: `|deriv (linearLoss y) z| ≤ |y| + |z|`. -/
theorem abs_deriv_linearLoss_le (y z : ℝ) : |deriv (linearLoss y) z| ≤ |y| + |z| := by
  rw [deriv_linearLoss, add_comm]
  exact abs_sub z y

/-- Assumption A5 loss verification (`IsPolyGrowthLoss 1 2`) for squared-error linear
regression. -/
theorem isPolyGrowthLoss_linearLoss : IsPolyGrowthLoss 1 2 linearLoss := by
  refine ⟨zero_lt_one, linearLoss_nonneg, convexOn_linearLoss, fun y ↦ ⟨?_, ?_⟩,
    fun y z ↦ ⟨?_, ?_⟩⟩
  · exact (contDiff_linearLoss y).differentiable one_ne_zero
  · exact (contDiff_linearLoss y).continuous_deriv le_rfl
  · rw [abs_of_nonneg (linearLoss_nonneg y z), one_mul, sq_abs, sq_abs]
    linarith [linearLoss_le y z]
  · rw [one_mul]
    nlinarith [abs_deriv_linearLoss_le y z, sq_nonneg (|y| - 1 / 2), sq_nonneg (|z| - 1 / 2)]

/-- Marginal response moment bound for Gaussian linear regression: if
`Y ∼ N(0, σ² + v)` with `0 ≤ σ²`, `0 ≤ v ≤ C_X * ξ²`, then
`E|Y|^m ≤ (σ² + C_X * ξ²)^(m/2) * 2^(m/2) * Γ((m + 1)/2) / √π`. -/
theorem linear_gaussian_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {σ_sq v C_X ξ : ℝ} (hσ : 0 ≤ σ_sq) (hv : 0 ≤ v)
    (hY : HasLaw Y (gaussianReal 0 ⟨σ_sq + v, add_nonneg hσ hv⟩) P)
    (hv_le : v ≤ C_X * ξ ^ 2) (m : ℕ) :
    ∫ ω, |Y ω| ^ m ∂P ≤
      (σ_sq + C_X * ξ ^ 2) ^ ((m : ℝ) / 2) *
        (2 ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi) := by
  have hcomp := hY.integral_comp (f := fun x : ℝ ↦ |x| ^ m) (by fun_prop)
  change ∫ ω, |Y ω| ^ m ∂P = ∫ x, |x| ^ m ∂gaussianReal 0 ⟨σ_sq + v, add_nonneg hσ hv⟩ at hcomp
  rw [hcomp]
  have hmom := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0
    ⟨σ_sq + v, add_nonneg hσ hv⟩ m
  simp only [sub_zero] at hmom
  rw [hmom]
  change (2 * (σ_sq + v)) ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi ≤ _
  have h2sv : (2 * (σ_sq + v)) ^ ((m : ℝ) / 2) =
      (σ_sq + v) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [mul_comm, Real.mul_rpow (add_nonneg hσ hv) (by positivity)]
  rw [h2sv, mul_div_assoc, mul_assoc, ← mul_div_assoc (2 ^ _)]
  have hpow : (σ_sq + v) ^ ((m : ℝ) / 2) ≤ (σ_sq + C_X * ξ ^ 2) ^ ((m : ℝ) / 2) :=
    Real.rpow_le_rpow (add_nonneg hσ hv) (by linarith) (by positivity)
  have hfac_nonneg :
      0 ≤ 2 ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi :=
    div_nonneg (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
      (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right hpow hfac_nonneg

/-- Assumption A5 moment verification (`HasBoundedMoments`) for Gaussian linear regression: if
`Y ∼ N(0, σ² + v)` with `0 ≤ σ²` and `0 ≤ v ≤ C_X * ξ²`, then every absolute moment `|Y| ^ m` is
integrable and bounded by `(σ² + C_X * ξ²)^(m/2) * (2^(m/2) * Γ((m + 1)/2) / √π)`. -/
theorem hasBoundedMoments_linear_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {σ_sq v C_X ξ : ℝ} (hσ : 0 ≤ σ_sq) (hv : 0 ≤ v)
    (hY : HasLaw Y (gaussianReal 0 ⟨σ_sq + v, add_nonneg hσ hv⟩) P)
    (hv_le : v ≤ C_X * ξ ^ 2) :
    HasBoundedMoments P Y (fun m ↦
      (σ_sq + C_X * ξ ^ 2) ^ ((m : ℝ) / 2) *
        (2 ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi)) := by
  intro m
  refine ⟨?_, linear_gaussian_moment_le hσ hv hY hv_le m⟩
  rcases eq_or_ne m 0 with rfl | hm
  · have := instIsProbabilityMeasureGaussianReal 0 ⟨σ_sq + v, add_nonneg hσ hv⟩
    have := hY.isProbabilityMeasure
    simp
  · have hmem := hY.memLp (memLp_id_gaussianReal' (m : ℝ≥0∞) (ENNReal.natCast_ne_top m))
    simpa only [Real.norm_eq_abs] using hmem.integrable_norm_pow hm

/-! #### Logistic Regression -/

/-- The logistic regression negative log-likelihood
`logisticLoss y z = y * log (1 + exp (-z)) + (1 - y) * log (1 + exp z)`. -/
def logisticLoss (y z : ℝ) : ℝ :=
  y * Real.log (1 + Real.exp (-z)) + (1 - y) * Real.log (1 + Real.exp z)

/-- Definitional expansion of `logisticLoss`. -/
theorem logisticLoss_def (y z : ℝ) :
    logisticLoss y z = y * Real.log (1 + Real.exp (-z)) + (1 - y) * Real.log (1 + Real.exp z) :=
  rfl

/-- For `y ∈ [0, 1]`, the logistic loss is nonnegative. -/
theorem logisticLoss_nonneg {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    0 ≤ logisticLoss y z := by
  rw [logisticLoss_def]
  exact add_nonneg (mul_nonneg hy.1 (log_one_add_exp_pos (-z)).le)
    (mul_nonneg (sub_nonneg.mpr hy.2) (log_one_add_exp_pos z).le)

/-- For `y ∈ [0, 1]`, `z ↦ logisticLoss y z` is convex on `ℝ`. -/
theorem convexOn_logisticLoss {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (logisticLoss y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hneg := convexOn_softplus.2 (mem_univ (-z₁)) (mem_univ (-z₂)) ha hb hab
  have hpos := convexOn_softplus.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  simp only [smul_eq_mul] at hneg hpos ⊢
  have hneg_arg : -(a * z₁ + b * z₂) = a * (-z₁) + b * (-z₂) := by ring
  simp only [logisticLoss_def]
  rw [hneg_arg]
  have h1 : y * Real.log (1 + Real.exp (a * (-z₁) + b * (-z₂))) ≤
      y * (a * Real.log (1 + Real.exp (-z₁)) + b * Real.log (1 + Real.exp (-z₂))) :=
    mul_le_mul_of_nonneg_left hneg hy.1
  have h2 : (1 - y) * Real.log (1 + Real.exp (a * z₁ + b * z₂)) ≤
      (1 - y) * (a * Real.log (1 + Real.exp z₁) + b * Real.log (1 + Real.exp z₂)) :=
    mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr hy.2)
  linarith

/-- For every `y : ℝ`, `z ↦ logisticLoss y z` is continuously differentiable. -/
theorem contDiff_logisticLoss (y : ℝ) : ContDiff ℝ 1 (logisticLoss y) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  have h1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) z := by
    refine (contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp z contDiffAt_id.neg)).log ?_
    change 1 + Real.exp (-z) ≠ 0
    linarith [Real.exp_pos (-z)]
  have h2 : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.log (1 + Real.exp t)) z :=
    (contDiffAt_const.add Real.contDiff_exp.contDiffAt).log (by linarith [Real.exp_pos z])
  exact (contDiffAt_const.mul h1).add (contDiffAt_const.mul h2)

/-- Linear growth bound for the logistic loss: for `y ∈ [0, 1]`,
`|logisticLoss y z| ≤ 2 * log 2 + 2 * |z|`. -/
theorem abs_logisticLoss_le {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    |logisticLoss y z| ≤ 2 * Real.log 2 + 2 * |z| := by
  rw [abs_of_nonneg (logisticLoss_nonneg hy z), logisticLoss_def]
  have h1 : y * Real.log (1 + Real.exp (-z)) ≤ 1 * (Real.log 2 + |z|) :=
    mul_le_mul hy.2 (by simpa [abs_neg] using log_one_add_exp_le_abs (-z))
      (log_one_add_exp_pos (-z)).le zero_le_one
  have h2 : (1 - y) * Real.log (1 + Real.exp z) ≤ 1 * (Real.log 2 + |z|) :=
    mul_le_mul (by linarith [hy.1]) (log_one_add_exp_le_abs z)
      (log_one_add_exp_pos z).le zero_le_one
  linarith

/-- Derivative of `logisticLoss y` with respect to `z`:
`deriv (logisticLoss y) z = exp z / (1 + exp z) - y`. -/
theorem deriv_logisticLoss (y z : ℝ) :
    deriv (logisticLoss y) z = Real.exp z / (1 + Real.exp z) - y := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)))
      (-Real.exp (-z) / (1 + Real.exp (-z))) z := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z) |>.const_add (1 : ℝ)
    simpa only [neg_div] using hinner.log (by linarith [Real.exp_pos (-z)])
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
      (Real.exp z / (1 + Real.exp z)) z := hasDerivAt_softplus z
  have hd : HasDerivAt (logisticLoss y)
      (y * (-Real.exp (-z) / (1 + Real.exp (-z))) +
        (1 - y) * (Real.exp z / (1 + Real.exp z))) z :=
    (hd1.const_mul y).add (hd2.const_mul (1 - y))
  rw [hd.deriv]
  have hneg : -Real.exp (-z) / (1 + Real.exp (-z)) = Real.exp z / (1 + Real.exp z) - 1 := by
    have hprod : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    field_simp [ne_of_gt (by positivity : 0 < 1 + Real.exp (-z)),
      ne_of_gt (by positivity : 0 < 1 + Real.exp z)]
    linear_combination -hprod
  rw [hneg]
  ring

/-- Derivative bound for logistic regression: `|deriv (logisticLoss y) z| ≤ 1 + |y|`. -/
theorem abs_deriv_logisticLoss_le (y z : ℝ) : |deriv (logisticLoss y) z| ≤ 1 + |y| := by
  rw [deriv_logisticLoss]
  have hsig : |Real.exp z / (1 + Real.exp z)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos z])
  exact (abs_sub _ _).trans (add_le_add hsig le_rfl)

/-- Counterexample to the sign typo in the Appendix C.2 logistic loss formula: for every `z ≤ 0`
we have `1 - exp (-z) ≤ 0` (so `log (1 - exp (-z))` is outside `(0, ∞)`), whereas the true
Bernoulli negative log-likelihood at `y = 1` satisfies
`-log ((1 + exp (-z))⁻¹) = log (1 + exp (-z)) = logisticLoss 1 z` (witnessed at `z = 0`). -/
theorem exists_counterexample_logistic_printed_sign :
    (∃ z : ℝ, 1 - Real.exp (-z) ≤ 0 ∧
        -Real.log ((1 + Real.exp (-z))⁻¹) = Real.log (1 + Real.exp (-z)) ∧
        logisticLoss 1 z = Real.log (1 + Real.exp (-z))) ∧
      ∀ z ≤ (0 : ℝ), 1 - Real.exp (-z) ≤ 0 := by
  have hall : ∀ z ≤ (0 : ℝ), 1 - Real.exp (-z) ≤ 0 := fun z hz ↦
    sub_nonpos.mpr (Real.one_le_exp (neg_nonneg.mpr hz))
  refine ⟨⟨0, hall 0 le_rfl, ?_, ?_⟩, hall⟩
  · rw [Real.log_inv, neg_neg]
  · simp [logisticLoss_def]

/-- Moment bound for Bernoulli responses: if `Y ∈ {0, 1}` almost surely under a probability
measure `P`, then `E|Y|^m ≤ 1` for every `m : ℕ`. -/
theorem bernoulli_moment_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : ∀ᵐ ω ∂P, Y ω ∈ ({0, 1} : Set ℝ)) (m : ℕ) :
    ∫ ω, |Y ω| ^ m ∂P ≤ 1 := by
  by_cases hm : AEStronglyMeasurable (fun ω ↦ |Y ω| ^ m) P
  · have hae : ∀ᵐ ω ∂P, |Y ω| ^ m ≤ (1 : ℝ) := hY.mono fun ω hω ↦ by
      rcases hω with h0 | h1
      · rw [h0, abs_zero]
        rcases m with _ | m <;> simp
      · rw [Set.mem_singleton_iff] at h1
        simp [h1]
    have hint : Integrable (fun ω ↦ |Y ω| ^ m) P :=
      (integrable_const (1 : ℝ)).mono' hm (hae.mono fun ω hω ↦ by
        rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)])
    calc ∫ ω, |Y ω| ^ m ∂P
        ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_ae hint (integrable_const 1) hae
      _ = 1 := by simp
  · rw [integral_non_aestronglyMeasurable hm]
    exact zero_le_one

/-! #### Poisson Regression (Softplus Link) -/

/-- The softplus-link Poisson regression negative log-likelihood
`poissonLoss y z = log (y!) + log (1 + exp z) - y * log (log (1 + exp z))`. -/
def poissonLoss (y : ℕ) (z : ℝ) : ℝ :=
  Real.log (Nat.factorial y) + Real.log (1 + Real.exp z) -
    (y : ℝ) * Real.log (Real.log (1 + Real.exp z))

/-- Definitional expansion of `poissonLoss`. -/
theorem poissonLoss_def (y : ℕ) (z : ℝ) :
    poissonLoss y z = Real.log (Nat.factorial y) + Real.log (1 + Real.exp z) -
      (y : ℝ) * Real.log (Real.log (1 + Real.exp z)) := rfl

/-- The softplus-link Poisson loss is nonnegative for all `y : ℕ` and `z : ℝ`. -/
theorem poissonLoss_nonneg (y : ℕ) (z : ℝ) : 0 ≤ poissonLoss y z := by
  rw [poissonLoss_def]
  set μ := Real.log (1 + Real.exp z)
  have hμ : 0 < μ := log_one_add_exp_pos z
  have hsum : μ ^ y / (y ! : ℝ) ≤ Real.exp μ := by
    have h := Real.sum_le_exp_of_nonneg hμ.le (y + 1)
    exact (Finset.single_le_sum (fun k _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self y))).trans h
  have hfac_pos : (0 : ℝ) < (y ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos y)
  have hpow : μ ^ y ≤ (y ! : ℝ) * Real.exp μ := by
    rw [mul_comm]
    exact (div_le_iff₀ hfac_pos).mp hsum
  have hlog := Real.log_le_log (pow_pos hμ y) hpow
  rw [Real.log_pow, Real.log_mul hfac_pos.ne' (Real.exp_pos μ).ne', Real.log_exp] at hlog
  linarith

private lemma neg_log_softplus_hasDerivAt (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (Real.log (1 + Real.exp t)))
      (-(Real.exp z / ((1 + Real.exp z) * Real.log (1 + Real.exp z)))) z := by
  have hμ : Real.log (1 + Real.exp z) ≠ 0 := (log_one_add_exp_pos z).ne'
  have h1 := ((hasDerivAt_softplus z).log hμ).neg
  convert h1 using 1
  field_simp [hμ, (by positivity : 0 < 1 + Real.exp z).ne']

/-- For each `y : ℕ`, `z ↦ poissonLoss y z` is convex on `ℝ`. -/
theorem convexOn_poissonLoss (y : ℕ) : ConvexOn ℝ Set.univ (poissonLoss y) := by
  let den : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t)
  let psi : ℝ → ℝ := fun t ↦ -(t / den t)
  have hpsi_deriv (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
      HasDerivAt psi ((x - Real.log (1 + x)) / ((1 + x) * Real.log (1 + x)) ^ 2) x := by
    have h1x : 0 < 1 + x := by linarith [show 0 < x from hx]
    have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith [show 0 < x from hx])
    have hd : HasDerivAt den (Real.log (1 + x) + 1) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
        simpa using h1.log h1x.ne'
      convert h1.mul h2 using 1
      field_simp [h1x.ne']
    have hq := ((hasDerivAt_id x).div hd (mul_pos h1x hlog_pos).ne').neg
    have hpsi_eq : -(id / den) = psi := by ext t; rfl
    rw [hpsi_eq] at hq
    convert hq using 1
    dsimp only [den, id_eq]
    field_simp [h1x.ne', hlog_pos.ne']
    ring
  have hpsi_mono : MonotoneOn psi (Set.Ioi (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hpsi_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hpsi_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    have hx0 : 0 < x := interior_subset hx
    have hle : Real.log (1 + x) ≤ x := by
      simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    exact div_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  have hconv_neg_log :
      ConvexOn ℝ Set.univ (fun z : ℝ ↦ -Real.log (Real.log (1 + Real.exp z))) := by
    refine Monotone.convexOn_univ_of_deriv
      (fun z ↦ (neg_log_softplus_hasDerivAt z).differentiableAt) fun z₁ z₂ hz ↦ ?_
    rw [(neg_log_softplus_hasDerivAt z₁).deriv, (neg_log_softplus_hasDerivAt z₂).deriv]
    exact hpsi_mono (Real.exp_pos z₁) (Real.exp_pos z₂) (Real.exp_le_exp.mpr hz)
  have hsum : poissonLoss y = fun z : ℝ ↦ Real.log (y ! : ℝ) +
      Real.log (1 + Real.exp z) + (y : ℝ) * (-Real.log (Real.log (1 + Real.exp z))) := by
    ext z; simp only [poissonLoss_def]; ring
  rw [hsum]
  exact ((convexOn_const _ convex_univ).add convexOn_softplus).add
    (hconv_neg_log.smul (Nat.cast_nonneg y))

/-- For every `y : ℕ`, `z ↦ poissonLoss y z` is continuously differentiable. -/
theorem contDiff_poissonLoss (y : ℕ) : ContDiff ℝ 1 (poissonLoss y) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  have hsoft : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.log (1 + Real.exp t)) z :=
    (contDiffAt_const.add Real.contDiff_exp.contDiffAt).log (by positivity)
  have hlog : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.log (Real.log (1 + Real.exp t))) z :=
    hsoft.log (log_one_add_exp_pos z).ne'
  exact (contDiffAt_const.add hsoft).sub (contDiffAt_const.mul hlog)

/-- Derivative of `poissonLoss y` with respect to `z`. -/
theorem deriv_poissonLoss (y : ℕ) (z : ℝ) :
    deriv (poissonLoss y) z =
      1 / (1 + Real.exp (-z)) -
        (y : ℝ) * Real.exp z / ((1 + Real.exp z) * Real.log (1 + Real.exp z)) := by
  have hd : HasDerivAt (poissonLoss y)
      (Real.exp z / (1 + Real.exp z) +
        (y : ℝ) * (-(Real.exp z / ((1 + Real.exp z) * Real.log (1 + Real.exp z))))) z := by
    have h1 := (hasDerivAt_softplus z).const_add (Real.log (y ! : ℝ))
    have h2 := (neg_log_softplus_hasDerivAt z).const_mul (y : ℝ)
    convert h1.add h2 using 1
    ext t; simp [poissonLoss_def]; ring
  rw [hd.deriv]
  have hsig : Real.exp z / (1 + Real.exp z) = 1 / (1 + Real.exp (-z)) := by
    have hprod : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    field_simp [ne_of_gt (by positivity : 0 < 1 + Real.exp z),
      ne_of_gt (by positivity : 0 < 1 + Real.exp (-z))]
    linear_combination hprod
  rw [hsig]
  ring

/-- Derivative bound for softplus-link Poisson regression: `|deriv (poissonLoss y) z| ≤ 1 + y`. -/
theorem abs_deriv_poissonLoss_le (y : ℕ) (z : ℝ) :
    |deriv (poissonLoss y) z| ≤ 1 + (y : ℝ) := by
  rw [deriv_poissonLoss]
  have ha : |1 / (1 + Real.exp (-z))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Real.exp_pos (-z)]) (by positivity)
  have hu_pos : 0 < 1 + Real.exp z := by positivity
  have hlog_ge : Real.exp z ≤ (1 + Real.exp z) * Real.log (1 + Real.exp z) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hu_pos.le
    rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul
    linarith
  have hb : |(y : ℝ) * Real.exp z / ((1 + Real.exp z) * Real.log (1 + Real.exp z))| ≤
      (y : ℝ) := by
    have hlog_pos : 0 < Real.log (1 + Real.exp z) := log_one_add_exp_pos z
    rw [abs_of_nonneg (by positivity), mul_div_assoc]
    calc (y : ℝ) * (Real.exp z / ((1 + Real.exp z) * Real.log (1 + Real.exp z)))
        ≤ (y : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (mul_pos hu_pos hlog_pos)).mpr hlog_ge) (Nat.cast_nonneg y)
      _ = (y : ℝ) := mul_one _
  exact (abs_sub _ _).trans (add_le_add ha hb)

/-- Polynomial growth of the softplus-link Poisson loss: there exists `C > 0` such that
`|poissonLoss y z| ≤ C * (1 + y² + z²)` for all `y : ℕ` and `z : ℝ`. -/
theorem poissonLoss_poly_growth :
    ∃ C > 0, ∀ (y : ℕ) (z : ℝ), |poissonLoss y z| ≤ C * (1 + (y : ℝ) ^ 2 + z ^ 2) := by
  refine ⟨2, by norm_num, fun y z ↦ ?_⟩
  rw [abs_of_nonneg (poissonLoss_nonneg y z), poissonLoss_def]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp1
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hhalf := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    have hexp_inv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hexp_inv] at hhalf
    have hhalf' : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by linarith
    have hexp_half : Real.exp (1 / 2) < 2 := by
      rw [← inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_half
  have hfac : Real.log (y ! : ℝ) ≤ (y : ℝ) ^ 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy)
      have h1 : (y ! : ℝ) ≤ (y : ℝ) ^ y := by exact_mod_cast Nat.factorial_le_pow y
      calc Real.log (y ! : ℝ)
          ≤ Real.log ((y : ℝ) ^ y) :=
            Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos y)) h1
        _ = (y : ℝ) * Real.log (y : ℝ) := Real.log_pow (y : ℝ) y
        _ ≤ (y : ℝ) * (y : ℝ) := mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos hy_pos]) hy_pos.le
        _ = (y : ℝ) ^ 2 := (sq _).symm
  have hsoft_le : Real.log (1 + Real.exp z) ≤ 1 + |z| := by
    linarith [log_one_add_exp_le_abs z]
  have hlogsoft : |Real.log (Real.log (1 + Real.exp z))| ≤ 1 + |z| := by
    set μ := Real.log (1 + Real.exp z)
    have hμ : 0 < μ := log_one_add_exp_pos z
    rcases le_or_gt 1 μ with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      exact (Real.log_le_sub_one_of_pos hμ).trans (by linarith)
    · rw [abs_of_neg (Real.log_neg hμ h1)]
      rcases le_or_gt z 0 with hz | hz
      · have hexp_le : 1 + Real.exp z ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hz]
        have hu_pos : 0 < 1 + Real.exp z := by positivity
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
        rw [Real.log_inv] at hinv
        have hμ_ge : Real.exp z / 2 ≤ μ := by
          have h1' : Real.exp z / (1 + Real.exp z) ≤ μ := by
            have hmul := mul_le_mul_of_nonneg_left hinv hu_pos.le
            rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul
            exact (div_le_iff₀ hu_pos).mpr (by linarith)
          exact (div_le_div_of_nonneg_left (Real.exp_pos z).le hu_pos hexp_le).trans h1'
        have hlog_ge : z - Real.log 2 ≤ Real.log μ := by
          have h := Real.log_le_log (by positivity) hμ_ge
          rwa [Real.log_div (Real.exp_pos z).ne' (by norm_num), Real.log_exp] at h
        rw [abs_of_nonpos hz]
        linarith
      · have hμ_ge : (1 / 2 : ℝ) ≤ μ := by
          have h2 : Real.log 2 ≤ μ :=
            Real.log_le_log (by norm_num) (by linarith [Real.one_le_exp hz.le])
          linarith
        have hlog_ge : -Real.log 2 ≤ Real.log μ := by
          have h := Real.log_le_log (by positivity) hμ_ge
          rwa [one_div, Real.log_inv] at h
        have habs_z : 0 ≤ |z| := abs_nonneg z
        linarith
  have hprod : -((y : ℝ) * Real.log (Real.log (1 + Real.exp z))) ≤ (y : ℝ) + (y : ℝ) * |z| := by
    calc -((y : ℝ) * Real.log (Real.log (1 + Real.exp z)))
        ≤ |-((y : ℝ) * Real.log (Real.log (1 + Real.exp z)))| := le_abs_self _
      _ = (y : ℝ) * |Real.log (Real.log (1 + Real.exp z))| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg y)]
      _ ≤ (y : ℝ) * (1 + |z|) := mul_le_mul_of_nonneg_left hlogsoft (Nat.cast_nonneg y)
      _ = (y : ℝ) + (y : ℝ) * |z| := by ring
  have h1z : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  have h1y : (y : ℝ) ≤ (1 + (y : ℝ) ^ 2) / 2 := by nlinarith [sq_nonneg ((y : ℝ) - 1)]
  have hyz : (y : ℝ) * |z| ≤ ((y : ℝ) ^ 2 + z ^ 2) / 2 := by
    nlinarith [sq_abs z, sq_nonneg ((y : ℝ) - |z|)]
  linarith [sq_nonneg z]

/-- Marginal Poisson–Gaussian moment bound: for `Y | z ∼ Poisson(log (1 + exp z))` and
`z ∼ N(0, v)` with `0 ≤ v ≤ C_X * ξ²`, all polynomial moments `E[Y^m]` (`m : ℕ`) are uniformly
bounded in terms of `m`, `C_X`, and `ξ`. -/
theorem poisson_gaussian_moment_le {v C_X ξ : ℝ} (hv : 0 ≤ v)
    (hv_le : v ≤ C_X * ξ ^ 2) (m : ℕ) :
    ∫ z, (∫ k : ℕ, (k : ℝ) ^ m ∂(poissonMeasure
        ⟨Real.log (1 + Real.exp z), Real.log_nonneg (by linarith [Real.exp_pos z])⟩))
      ∂(gaussianReal 0 ⟨v, hv⟩) ≤
      (m ! : ℝ) * Real.exp
        (Real.log 2 * (Real.exp 1 - 1) + (Real.exp 1 - 1) ^ 2 * C_X * ξ ^ 2 / 2) := by
  let v₀ : ℝ≥0 := ⟨v, hv⟩
  let r : ℝ → ℝ≥0 := fun z ↦
    ⟨Real.log (1 + Real.exp z), Real.log_nonneg (by linarith [Real.exp_pos z])⟩
  let c : ℝ := Real.exp 1 - 1
  have hc1 : 1 ≤ c := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith
  let f : ℝ → ℝ := fun z ↦ ∫ k : ℕ, (k : ℝ) ^ m ∂(poissonMeasure (r z))
  let g : ℝ → ℝ := fun z ↦ (m ! : ℝ) * ((2 : ℝ) ^ c * ((1 + Real.exp (c * z)) / 2))
  have hf_nonneg (z : ℝ) : 0 ≤ f z := integral_nonneg fun k ↦ pow_nonneg (Nat.cast_nonneg k) m
  have hf_le (z : ℝ) : f z ≤ g z := by
    have hkm (k : ℕ) : (k : ℝ) ^ m ≤ (m ! : ℝ) * Real.exp (k : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (m + 1)
      have h1 := (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans h
      rw [mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp h1
    have hint_km : Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (poissonMeasure (r z)) := by
      simpa only [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r z) (Nat.cast_nonneg m)
    have hint_exp : Integrable (fun k : ℕ ↦ (m ! : ℝ) * Real.exp (k : ℝ))
        (poissonMeasure (r z)) := by
      have h := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure (r z) 1
      have h' : Integrable (fun k : ℕ ↦ Real.exp (k : ℝ)) (poissonMeasure (r z)) := by
        simpa [Function.comp_def, one_mul] using
          (integrable_map_measure (f := (Nat.cast : ℕ → ℝ))
            (g := fun x : ℝ ↦ Real.exp (1 * x)) (by fun_prop) (by fun_prop)).mp h
      exact h'.const_mul (m ! : ℝ)
    have hint_eval : ∫ k : ℕ, (m ! : ℝ) * Real.exp (k : ℝ) ∂(poissonMeasure (r z)) =
        (m ! : ℝ) * Real.exp ((r z : ℝ) * c) := by
      rw [integral_const_mul]
      congr 1
      have hmgf := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure (r z)) 1
      rw [mgf, integral_map .of_discrete (by fun_prop)] at hmgf
      simpa [one_mul, c] using hmgf
    have hconv_rpow := (convexOn_rpow hc1).2
      (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (Real.exp_pos z).le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpow_le : (1 + Real.exp z) ^ c ≤ (2 : ℝ) ^ c * ((1 + Real.exp (c * z)) / 2) := by
      have hmul : (1 + Real.exp z) ^ c =
          (2 : ℝ) ^ c * ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • Real.exp z) ^ c := by
        rw [← Real.mul_rpow (by norm_num) (by positivity), smul_eq_mul, smul_eq_mul]
        congr 1; ring
      have hpow_exp : (Real.exp z) ^ c = Real.exp (c * z) := by
        rw [← Real.exp_mul, mul_comm]
      rw [hmul]
      refine mul_le_mul_of_nonneg_left (hconv_rpow.trans_eq ?_) (by positivity)
      simp only [smul_eq_mul, Real.one_rpow, hpow_exp]
      ring
    have hexp_eq : Real.exp ((r z : ℝ) * c) = (1 + Real.exp z) ^ c := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + Real.exp z)]
      change Real.exp (Real.log (1 + Real.exp z) * c) = Real.exp (Real.log (1 + Real.exp z) * c)
      rfl
    calc f z ≤ ∫ k : ℕ, (m ! : ℝ) * Real.exp (k : ℝ) ∂(poissonMeasure (r z)) :=
          integral_mono hint_km hint_exp hkm
      _ = (m ! : ℝ) * (1 + Real.exp z) ^ c := by rw [hint_eval, hexp_eq]
      _ ≤ g z := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
  have hf_meas : Measurable f := by
    have hlim (z : ℝ) : Filter.Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          (Real.exp (-(r z : ℝ)) * (r z : ℝ) ^ k / (k ! : ℝ)) • ((k : ℝ) ^ m))
        Filter.atTop (𝓝 (f z)) := by
      have hint_km : Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (poissonMeasure (r z)) := by
        simpa only [Real.rpow_natCast] using
          TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r z) (Nat.cast_nonneg m)
      have hsum := (hasSum_integral_poissonMeasure hint_km).tendsto_sum_nat
      simpa only [f] using hsum
    refine measurable_of_tendsto_metrizable (f := fun N z ↦ ∑ k ∈ Finset.range N,
        (Real.exp (-(r z : ℝ)) * (r z : ℝ) ^ k / (k ! : ℝ)) • ((k : ℝ) ^ m))
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ by
        have hr_meas : Measurable (fun z : ℝ ↦ (r z : ℝ)) := by
          change Measurable (fun z : ℝ ↦ Real.log (1 + Real.exp z))
          fun_prop
        fun_prop)
      (tendsto_pi_nhds.mpr hlim)
  have hg_int : Integrable g (gaussianReal 0 v₀) := by
    have hadd : Integrable (fun z : ℝ ↦ (1 : ℝ) + Real.exp (c * z)) (gaussianReal 0 v₀) :=
      (integrable_const (1 : ℝ)).add (integrable_exp_mul_gaussianReal c)
    exact ((hadd.div_const 2).const_mul ((2 : ℝ) ^ c)).const_mul (m ! : ℝ)
  have hf_int : Integrable f (gaussianReal 0 v₀) :=
    hg_int.mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hf_nonneg z)]; exact hf_le z)
  have hint_g : ∫ z, g z ∂(gaussianReal 0 v₀) =
      (m ! : ℝ) * ((2 : ℝ) ^ c * ((1 + Real.exp (c ^ 2 * v / 2)) / 2)) := by
    simp only [g, integral_const_mul, integral_div]
    rw [integral_add (integrable_const 1) (integrable_exp_mul_gaussianReal c),
      integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
    have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v₀)) c
    simp only [mgf, zero_mul, zero_add] at hmgf
    rw [hmgf]
    have hv₀ : (v₀ : ℝ) = v := rfl
    rw [hv₀, mul_comm v (c ^ 2)]
  have hexp_ge : 1 ≤ Real.exp (c ^ 2 * v / 2) :=
    Real.one_le_exp (by positivity)
  have h2c : (2 : ℝ) ^ c = Real.exp (Real.log 2 * c) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hexp_le : Real.exp (c ^ 2 * v / 2) ≤ Real.exp (c ^ 2 * C_X * ξ ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by
      have hmul : c ^ 2 * v ≤ c ^ 2 * (C_X * ξ ^ 2) := mul_le_mul_of_nonneg_left hv_le (sq_nonneg c)
      linarith)
  calc ∫ z, f z ∂(gaussianReal 0 v₀)
      ≤ ∫ z, g z ∂(gaussianReal 0 v₀) := integral_mono hf_int hg_int hf_le
    _ = (m ! : ℝ) * ((2 : ℝ) ^ c * ((1 + Real.exp (c ^ 2 * v / 2)) / 2)) := hint_g
    _ ≤ (m ! : ℝ) * ((2 : ℝ) ^ c * Real.exp (c ^ 2 * v / 2)) := by
        gcongr; linarith
    _ ≤ (m ! : ℝ) * ((2 : ℝ) ^ c * Real.exp (c ^ 2 * C_X * ξ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          (Nat.cast_nonneg _)
    _ = (m ! : ℝ) * Real.exp (Real.log 2 * c + c ^ 2 * C_X * ξ ^ 2 / 2) := by
        rw [h2c, ← Real.exp_add]

/-- Exact Appendix C.2 marginal Poisson–Gaussian moment display (`Consistency_LO.tex:1168–1173`):
there exists a universal constant `C_star > 0` such that for all `0 ≤ v ≤ C_X * ξ²` and all
`m : ℕ`, `E[Y^m] ≤ (C_star * m)^m * exp(m² * C_X * ξ² / 2)`. -/
theorem exists_const_poisson_gaussian_moment_le :
    ∃ C_star > (0 : ℝ), ∀ {v C_X ξ : ℝ} (hv : 0 ≤ v) (hv_le : v ≤ C_X * ξ ^ 2) (m : ℕ),
      ∫ z, (∫ k : ℕ, (k : ℝ) ^ m ∂(poissonMeasure
          ⟨Real.log (1 + Real.exp z), Real.log_nonneg (by linarith [Real.exp_pos z])⟩))
        ∂(gaussianReal 0 ⟨v, hv⟩) ≤
        (C_star * (m : ℝ)) ^ m * Real.exp ((m : ℝ) ^ 2 * C_X * ξ ^ 2 / 2) := by
  let c : ℝ := Real.exp 1 - 1
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp1_lt3 : Real.exp 1 < 3 := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)
    have h6 : (5 / 6 : ℝ) * Real.exp (1 / 6) < 1 := by
      calc (5 / 6 : ℝ) * Real.exp (1 / 6)
          < Real.exp (-1 / 6) * Real.exp (1 / 6) :=
            mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hexp6 : Real.exp (1 / 6) < 6 / 5 := by linarith
    have hp : Real.exp (1 / 6) ^ 6 < (6 / 5 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hexp6 (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    linarith
  have hc_pos : 0 < c := by linarith
  have hc_lt2 : c < 2 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_star : ℝ := Real.exp (Real.log 2 * c + 1)
  have hC_gt1 : 1 < C_star := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨C_star, by positivity, fun {v C_X ξ} hv hv_le m ↦ ?_⟩
  let v₀ : ℝ≥0 := ⟨v, hv⟩
  let r : ℝ → ℝ≥0 := fun z ↦
    ⟨Real.log (1 + Real.exp z), Real.log_nonneg (by linarith [Real.exp_pos z])⟩
  change ∫ z, (∫ k : ℕ, (k : ℝ) ^ m ∂(poissonMeasure (r z))) ∂(gaussianReal 0 v₀) ≤
    (C_star * (m : ℝ)) ^ m * Real.exp ((m : ℝ) ^ 2 * C_X * ξ ^ 2 / 2)
  rcases m with _ | _ | n
  · simp [measureReal_def]
  · have hinner :
        (fun z : ℝ ↦ ∫ k : ℕ, (k : ℝ) ^ 1 ∂(poissonMeasure (r z))) =
          fun z : ℝ ↦ Real.log (1 + Real.exp z) := by
      ext z
      simp only [pow_one]
      exact TauCeti.Probability.integral_natCast_poissonMeasure (r z)
    rw [hinner]
    have hlog_le (z : ℝ) : Real.log (1 + Real.exp z) ≤ Real.exp (1 * z) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp z)
      rw [one_mul]
      linarith
    have hint_soft :
        Integrable (fun z : ℝ ↦ Real.log (1 + Real.exp z)) (gaussianReal 0 v₀) := by
      have hmeas : Measurable (fun z : ℝ ↦ Real.log (1 + Real.exp z)) := by fun_prop
      exact (integrable_exp_mul_gaussianReal 1).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (log_one_add_exp_pos z).le]
          exact hlog_le z)
    have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v₀)) 1
    simp only [mgf, zero_mul, zero_add] at hmgf
    have hv_coe : (v₀ : ℝ) = v := rfl
    rw [hv_coe] at hmgf
    calc ∫ z, Real.log (1 + Real.exp z) ∂(gaussianReal 0 v₀)
        ≤ ∫ z, Real.exp (1 * z) ∂(gaussianReal 0 v₀) :=
          integral_mono hint_soft (integrable_exp_mul_gaussianReal 1) hlog_le
      _ = Real.exp (v * 1 ^ 2 / 2) := hmgf
      _ ≤ Real.exp ((1 : ℝ) ^ 2 * C_X * ξ ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ (C_star * (1 : ℝ)) ^ 1 * Real.exp ((1 : ℝ) ^ 2 * C_X * ξ ^ 2 / 2) := by
          have hexp_nonneg : 0 ≤ Real.exp ((1 : ℝ) ^ 2 * C_X * ξ ^ 2 / 2) :=
            (Real.exp_pos _).le
          nlinarith [hC_gt1, hexp_nonneg]
      _ = (C_star * ((1 : ℕ) : ℝ)) ^ 1 * Real.exp (((1 : ℕ) : ℝ) ^ 2 * C_X * ξ ^ 2 / 2) := by
          norm_num
  · set m : ℕ := n + 2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have hcx_nonneg : 0 ≤ C_X * ξ ^ 2 := hv.trans hv_le
    have hfac_le : (m ! : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    have hexp_c_le : Real.exp (Real.log 2 * c) ≤ C_star ^ m := by
      have hpow : C_star ^ m = Real.exp ((m : ℝ) * (Real.log 2 * c + 1)) :=
        (Real.exp_nat_mul (Real.log 2 * c + 1) m).symm
      rw [hpow]
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ Real.log 2 * c := by positivity
      nlinarith
    have hpref : (m ! : ℝ) * Real.exp (Real.log 2 * c) ≤ (C_star * (m : ℝ)) ^ m := by
      calc (m ! : ℝ) * Real.exp (Real.log 2 * c)
          ≤ (m : ℝ) ^ m * C_star ^ m :=
            mul_le_mul hfac_le hexp_c_le (Real.exp_pos _).le (by positivity)
        _ = (C_star * (m : ℝ)) ^ m := by rw [mul_pow, mul_comm]
    have hsq_le : c ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ hc_pos.le (hc_lt2.le.trans hm2) 2
    have hexp_m_le :
        Real.exp (c ^ 2 * C_X * ξ ^ 2 / 2) ≤ Real.exp ((m : ℝ) ^ 2 * C_X * ξ ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : c ^ 2 * (C_X * ξ ^ 2) ≤ (m : ℝ) ^ 2 * (C_X * ξ ^ 2) :=
        mul_le_mul_of_nonneg_right hsq_le hcx_nonneg
      linarith
    calc ∫ z, (∫ k : ℕ, (k : ℝ) ^ m ∂(poissonMeasure (r z))) ∂(gaussianReal 0 v₀)
        ≤ (m ! : ℝ) * Real.exp (Real.log 2 * c + c ^ 2 * C_X * ξ ^ 2 / 2) :=
          poisson_gaussian_moment_le hv hv_le m
      _ = ((m ! : ℝ) * Real.exp (Real.log 2 * c)) * Real.exp (c ^ 2 * C_X * ξ ^ 2 / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ (C_star * (m : ℝ)) ^ m * Real.exp ((m : ℝ) ^ 2 * C_X * ξ ^ 2 / 2) :=
          mul_le_mul hpref hexp_m_le (Real.exp_pos _).le (by positivity)

/-- Counterexample to the intermediate conditional moment inequality
`E(|y|^m | x_i) ≤ (C_* μ)^m * m^m` in Appendix C.2 (`Consistency_LO.tex:1164`): for every
`C_star > 0` and `m = 2`, taking `μ = (8 * C_star²)⁻¹ > 0` yields
`(C_star * μ)² * 2² = μ / 2 < μ = E[y] ≤ E[y²]` under `y ∼ Poisson(μ)`. -/
theorem exists_counterexample_poisson_cond_moment_step :
    ∀ C_star > (0 : ℝ), ∃ μ : ℝ≥0, (0 : ℝ) < μ ∧
      (C_star * (μ : ℝ)) ^ 2 * (2 : ℝ) ^ 2 < ∫ k : ℕ, (k : ℝ) ^ 2 ∂(poissonMeasure μ) := by
  intro C_star hC
  have hμ_pos : 0 < (8 * C_star ^ 2)⁻¹ := by positivity
  let μ : ℝ≥0 := ⟨(8 * C_star ^ 2)⁻¹, hμ_pos.le⟩
  refine ⟨μ, hμ_pos, ?_⟩
  have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure μ) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure μ zero_le_one
  have hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure μ) := by
    simpa only [Real.rpow_natCast] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure μ (Nat.cast_nonneg 2)
  have hle_mom : (μ : ℝ) ≤ ∫ k : ℕ, (k : ℝ) ^ 2 ∂(poissonMeasure μ) := by
    rw [← TauCeti.Probability.integral_natCast_poissonMeasure μ]
    refine integral_mono hint1 hint2 fun k ↦ ?_
    rw [sq]
    exact_mod_cast k.le_mul_self
  have hlt : (C_star * (μ : ℝ)) ^ 2 * (2 : ℝ) ^ 2 < (μ : ℝ) := by
    have hcalc : (C_star * (μ : ℝ)) ^ 2 * (2 : ℝ) ^ 2 = (μ : ℝ) / 2 := by
      change (C_star * (8 * C_star ^ 2)⁻¹) ^ 2 * (2 : ℝ) ^ 2 = (8 * C_star ^ 2)⁻¹ / 2
      field_simp [hC.ne']
      ring
    have hμ_coe : (0 : ℝ) < (μ : ℝ) := hμ_pos
    linarith
  exact hlt.trans_le hle_mom

end RegressionExamples

end Papers.arxiv_2402_08543
