module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2402_00027.KernelAndMoments

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mean-Field Approximate Derivatives and Bandwidth Asymptotics

Mean-field weight fields, mean fields, covariance operator fields, approximate derivatives
$\underline{D}_\kappa A(x)$ and $\underline{D}_\kappa^2 A(x)$, mean-field function
approximations $\underline{A}_x, \underline{\widetilde{A}}_x, \underline{A}_x^{(2)},
\underline{\widetilde{A}}_x^{(2)}$, and both asymptotic bandwidth regimes for Gaussian kernels:
* vanishing bandwidth ($r \searrow 0$): convergence of $\underline{\mu}^{\kappa_r}(x) \to x$,
  $\underline{D}_{\kappa_r} A(x) \to DA(x)$, and $\underline{\widetilde{A}}_x(\xi) \to
  A(x) + DA(x)(\xi - x)$;
* diverging bandwidth ($r \to \infty$): convergence to unweighted ordinary least-squares
  regression $\underline{C}_{A,u} \underline{C}_{u,u}^{-1}$ and vanishing of the second-order
  correction $\underline{D}_{\kappa_r}^2 A(x) \to 0$.

## Main declarations

* `Papers.arxiv_2402_00027.meanFieldWeight`, `Papers.arxiv_2402_00027.meanFieldMean`,
  `Papers.arxiv_2402_00027.meanFieldFeatureMean`, `Papers.arxiv_2402_00027.meanFieldCovOp`,
  `Papers.arxiv_2402_00027.meanFieldFeatureParamCovOp`: mean-field kernel weights, mean
  fields, and covariance operator fields.
* `Papers.arxiv_2402_00027.meanFieldApproxDeriv`,
  `Papers.arxiv_2402_00027.meanFieldSecondApproxDeriv`: mean-field first- and second-order
  approximate derivatives.
* `Papers.arxiv_2402_00027.meanFieldLinApprox`,
  `Papers.arxiv_2402_00027.meanFieldCenteredLinApprox`,
  `Papers.arxiv_2402_00027.meanFieldCenteredLinApprox_sub_meanFieldLinApprox`,
  `Papers.arxiv_2402_00027.meanFieldCenteredLinApprox_at_meanFieldMean`,
  `Papers.arxiv_2402_00027.meanFieldQuadApprox`,
  `Papers.arxiv_2402_00027.meanFieldCenteredQuadApprox`: mean-field first- and second-order
  function approximations and their constant-shift and interpolation properties.
* `Papers.arxiv_2402_00027.meanFieldLeastSquaresLoss`,
  `Papers.arxiv_2402_00027.meanFieldAffineRegressionMap`,
  `Papers.arxiv_2402_00027.meanFieldLeastSquaresLoss_flat_affineRegressionMap_eq`,
  `Papers.arxiv_2402_00027.meanFieldLinApprox_flat_minimizes_leastSquares`,
  `Papers.arxiv_2402_00027.meanFieldLinApprox_flat_unique_minimizer`,
  `Papers.arxiv_2402_00027.meanFieldLeastSquaresLoss_flat_centeredLinApprox`: mean-field
  $L^2(\nu)$ least-squares loss, Pythagorean orthogonal decomposition, global optimality and
  uniqueness of $\underline{A}_0$ among affine regression maps, and bias-variance identity.
* `Papers.arxiv_2402_00027.tendsto_meanFieldApproxDeriv_atTop`: large-bandwidth
  ($r \to \infty$) unweighted ordinary least-squares regression limit.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`):
* Section 3.2 (`eq:weighting_func`, `Mean-field-based approximate derivatives`):
  `meanFieldWeight`, `meanFieldMean`, `meanFieldFeatureMean`, `meanFieldCovOp`,
  `meanFieldFeatureParamCovOp`, `meanFieldApproxDeriv`, `meanFieldSecondApproxDeriv`.
* Section 3.3 (`sec:func_approx`, Lemma `Properties of the mean field approximation`, item 2,
  and the subsequent Remark, lines 500–504, 527–529): `meanFieldLinApprox`,
  `meanFieldCenteredLinApprox`, `meanFieldCenteredLinApprox_sub_meanFieldLinApprox`,
  `meanFieldCenteredLinApprox_at_meanFieldMean`, `meanFieldQuadApprox`,
  `meanFieldCenteredQuadApprox`, `meanFieldLeastSquaresLoss`, `meanFieldAffineRegressionMap`,
  `meanFieldLeastSquaresLoss_flat_affineRegressionMap_eq`,
  `meanFieldLinApprox_flat_minimizes_leastSquares`, `meanFieldLinApprox_flat_unique_minimizer`,
  `meanFieldLeastSquaresLoss_flat_centeredLinApprox`, `tendsto_meanFieldApproxDeriv_atTop`.

## Formalization notes

* In Section 3.3 (`Properties of the mean field approximation`, item 2, third bullet), the source
  writes `A_x^{(2)} = 0` as `r \to \infty`, whereas by definition `A_x^{(2)}(\xi) = \mu_A^\kappa(x)
  + D_\kappa A(x)(\xi - \mu^\kappa(x)) + \frac{1}{2} D_\kappa^2 A(x)[\xi - \mu^\kappa(x), \xi -
  \mu^\kappa(x)]`, so it is the second-order term `D_\kappa^2 A(x)` that vanishes (causing
  `\underline{A}_x^{(2)}` to coincide with the affine regression function `\underline{A}_x`,
  not `0` identically). Formalized in `tendsto_meanFieldSecondApproxDeriv_atTop` and
  `meanFieldQuadApprox_flat_eq_meanFieldLinApprox`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_00027

/-! ### Mean-Field Weights, Moments, Derivatives, and Approximations -/

section MeanFieldDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace E]

/-- Normalized mean-field weight function `κ(x, z) = k(x, z) / ∫ w, k(x, w) ∂ν`. -/
def meanFieldWeight (k : E → E → ℝ) (ν : Measure E) (x z : E) : ℝ :=
  k x z / ∫ w, k x w ∂ν

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Definitional equation for `meanFieldWeight`. -/
theorem meanFieldWeight_def (k : E → E → ℝ) (ν : Measure E) :
    meanFieldWeight k ν = fun x z ↦ k x z / ∫ w, k x w ∂ν := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
@[simp, grind =]
theorem meanFieldWeight_apply (k : E → E → ℝ) (ν : Measure E) (x z : E) :
    meanFieldWeight k ν x z = k x z / ∫ w, k x w ∂ν := rfl

/-- Mean-field local mean `μ̲^κ(x) = ∫ z, κ(x, z) • z ∂ν`. -/
def meanFieldMean (κ : E → E → ℝ) (ν : Measure E) (x : E) : E :=
  ∫ z, κ x z • z ∂ν

omit [CompleteSpace E] in
@[simp, grind =]
theorem meanFieldMean_apply (κ : E → E → ℝ) (ν : Measure E) (x : E) :
    meanFieldMean κ ν x = ∫ z, κ x z • z ∂ν := rfl

/-- Mean-field local feature mean `μ̲_A^κ(x) = ∫ z, κ(x, z) • A(z) ∂ν`. -/
def meanFieldFeatureMean (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E) : F :=
  ∫ z, κ x z • A z ∂ν

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [CompleteSpace F] in
@[simp, grind =]
theorem meanFieldFeatureMean_apply (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E) :
    meanFieldFeatureMean κ ν A x = ∫ z, κ x z • A z ∂ν := rfl

/-- Mean-field covariance operator `C̲_{u,u}^κ(x) = ∫ z, κ(x, z) •
(innerSL ℝ (z - μ̲^κ(x))).smulRight (z - μ̲^κ(x)) ∂ν`. -/
def meanFieldCovOp (κ : E → E → ℝ) (ν : Measure E) (x : E) : E →L[ℝ] E :=
  ∫ z, κ x z • (innerSL ℝ (z - meanFieldMean κ ν x)).smulRight (z - meanFieldMean κ ν x) ∂ν

omit [CompleteSpace E] in
/-- Definitional equation for `meanFieldCovOp`. -/
theorem meanFieldCovOp_apply (κ : E → E → ℝ) (ν : Measure E) (x : E) :
    meanFieldCovOp κ ν x =
      ∫ z, κ x z • (innerSL ℝ (z - meanFieldMean κ ν x)).smulRight (z - meanFieldMean κ ν x) ∂ν :=
  rfl

/-- Mean-field feature-parameter cross-covariance operator `C̲_{A,u}^κ(x)`. -/
def meanFieldFeatureParamCovOp (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E) :
    E →L[ℝ] F :=
  ∫ z, κ x z •
    (innerSL ℝ (z - meanFieldMean κ ν x)).smulRight (A z - meanFieldFeatureMean κ ν A x) ∂ν

omit [CompleteSpace E] [CompleteSpace F] in
/-- Definitional equation for `meanFieldFeatureParamCovOp`. -/
theorem meanFieldFeatureParamCovOp_apply (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E) :
    meanFieldFeatureParamCovOp κ ν A x =
      ∫ z, κ x z •
        (innerSL ℝ (z - meanFieldMean κ ν x)).smulRight (A z - meanFieldFeatureMean κ ν A x) ∂ν :=
  rfl

/-- Mean-field first-order approximate derivative
`D̲_κ A(x) = C̲_{A,u}^κ(x) ∘ C̲_{u,u}^κ(x)⁻¹`. -/
def meanFieldApproxDeriv (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E) : E →L[ℝ] F :=
  (meanFieldFeatureParamCovOp κ ν A x).comp (Ring.inverse (meanFieldCovOp κ ν x))

omit [CompleteSpace E] [CompleteSpace F] in
/-- Definitional equation for `meanFieldApproxDeriv`. -/
theorem meanFieldApproxDeriv_def (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E) :
    meanFieldApproxDeriv κ ν A x =
      (meanFieldFeatureParamCovOp κ ν A x).comp (Ring.inverse (meanFieldCovOp κ ν x)) := rfl

/-- Mean-field second-order approximate derivative `D̲^2_κ A(x)[f, g]`. -/
def meanFieldSecondApproxDeriv (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x f g : E) : F :=
  ∫ z, ∫ w,
    (κ x z * κ x w *
      ⟪z - meanFieldMean κ ν x, Ring.inverse (meanFieldCovOp κ ν x) f⟫_ℝ *
      ⟪w - meanFieldMean κ ν x, Ring.inverse (meanFieldCovOp κ ν x) g⟫_ℝ) •
    (meanFieldApproxDeriv κ ν A z (w - meanFieldMean κ ν x) -
      meanFieldApproxDeriv κ ν A (meanFieldMean κ ν x) (w - meanFieldMean κ ν x)) ∂ν ∂ν

omit [CompleteSpace E] [CompleteSpace F] in
/-- Definitional equation for `meanFieldSecondApproxDeriv`. -/
theorem meanFieldSecondApproxDeriv_apply (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x f g : E) :
    meanFieldSecondApproxDeriv κ ν A x f g =
      ∫ z, ∫ w,
        (κ x z * κ x w *
          ⟪z - meanFieldMean κ ν x, Ring.inverse (meanFieldCovOp κ ν x) f⟫_ℝ *
          ⟪w - meanFieldMean κ ν x, Ring.inverse (meanFieldCovOp κ ν x) g⟫_ℝ) •
        (meanFieldApproxDeriv κ ν A z (w - meanFieldMean κ ν x) -
          meanFieldApproxDeriv κ ν A (meanFieldMean κ ν x) (w - meanFieldMean κ ν x)) ∂ν ∂ν :=
  rfl

/-- Mean-field first-order least-squares approximation
`A̲_x(ξ) = μ̲_A^κ(x) + D̲_κ A(x)(ξ - μ̲^κ(x))`. -/
def meanFieldLinApprox (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x ξ : E) : F :=
  meanFieldFeatureMean κ ν A x + meanFieldApproxDeriv κ ν A x (ξ - meanFieldMean κ ν x)

omit [CompleteSpace E] [CompleteSpace F] in
@[simp, grind =]
theorem meanFieldLinApprox_apply (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x ξ : E) :
    meanFieldLinApprox κ ν A x ξ =
      meanFieldFeatureMean κ ν A x + meanFieldApproxDeriv κ ν A x (ξ - meanFieldMean κ ν x) :=
  rfl

/-- Centered mean-field first-order approximation
`Ã̲_x(ξ) = A(μ̲^κ(x)) + D̲_κ A(x)(ξ - μ̲^κ(x))`. -/
def meanFieldCenteredLinApprox (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x ξ : E) : F :=
  A (meanFieldMean κ ν x) + meanFieldApproxDeriv κ ν A x (ξ - meanFieldMean κ ν x)

omit [CompleteSpace E] [CompleteSpace F] in
@[simp, grind =]
theorem meanFieldCenteredLinApprox_apply (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x ξ : E) :
    meanFieldCenteredLinApprox κ ν A x ξ =
      A (meanFieldMean κ ν x) + meanFieldApproxDeriv κ ν A x (ξ - meanFieldMean κ ν x) :=
  rfl

/-- Mean-field second-order approximation `A̲_x^{(2)}(ξ)`. -/
def meanFieldQuadApprox (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x ξ : E) : F :=
  meanFieldFeatureMean κ ν A x + meanFieldApproxDeriv κ ν A x (ξ - meanFieldMean κ ν x) +
    (1 / 2 : ℝ) • meanFieldSecondApproxDeriv κ ν A x
      (ξ - meanFieldMean κ ν x) (ξ - meanFieldMean κ ν x)

/-- Centered mean-field second-order approximation `Ã̲_x^{(2)}(ξ)`. -/
def meanFieldCenteredQuadApprox (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x ξ : E) : F :=
  A (meanFieldMean κ ν x) + meanFieldApproxDeriv κ ν A x (ξ - meanFieldMean κ ν x) +
    (1 / 2 : ℝ) • meanFieldSecondApproxDeriv κ ν A x
      (ξ - meanFieldMean κ ν x) (ξ - meanFieldMean κ ν x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- For a probability measure `ν`, the flat kernel `k(x, z) = 1` produces constant weight `1`. -/
theorem meanFieldWeight_flat (ν : Measure E) [IsProbabilityMeasure ν] :
    meanFieldWeight (fun _ _ ↦ (1 : ℝ)) ν = fun _ _ ↦ 1 := by
  ext x z
  simp [meanFieldWeight_apply]

omit [CompleteSpace E] [CompleteSpace F] in
/-- For the flat weight `κ(x, z) = 1`, `meanFieldApproxDeriv` is independent of the reference
point `x`. -/
theorem meanFieldApproxDeriv_flat_const (ν : Measure E) (A : E → F) (x z : E) :
    meanFieldApproxDeriv (fun _ _ ↦ (1 : ℝ)) ν A z =
      meanFieldApproxDeriv (fun _ _ ↦ (1 : ℝ)) ν A x := by
  simp [meanFieldApproxDeriv_def, meanFieldFeatureParamCovOp, meanFieldCovOp, meanFieldMean,
    meanFieldFeatureMean]

omit [CompleteSpace E] [CompleteSpace F] in
/-- For the flat weight `κ(x, z) = 1`, the mean-field second derivative `D̲^2_κ A(x)[f, g]`
vanishes identically because `z ↦ D̲_κ A(z)` is constant. -/
theorem meanFieldSecondApproxDeriv_flat_eq_zero (ν : Measure E) (A : E → F) (x f g : E) :
    meanFieldSecondApproxDeriv (fun _ _ ↦ (1 : ℝ)) ν A x f g = 0 := by
  simp only [meanFieldSecondApproxDeriv, meanFieldApproxDeriv_flat_const _ A x, sub_self,
    smul_zero, integral_zero]

omit [CompleteSpace E] [CompleteSpace F] in
/-- For the flat weight `κ(x, z) = 1`, the second-order approximation `A̲_x^{(2)}` coincides with
the ordinary least-squares affine regression function `A̲_x` (rather than `0`). -/
theorem meanFieldQuadApprox_flat_eq_meanFieldLinApprox (ν : Measure E) (A : E → F) (x ξ : E) :
    meanFieldQuadApprox (fun _ _ ↦ (1 : ℝ)) ν A x ξ =
      meanFieldLinApprox (fun _ _ ↦ (1 : ℝ)) ν A x ξ := by
  simp [meanFieldQuadApprox, meanFieldLinApprox, meanFieldSecondApproxDeriv_flat_eq_zero]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Mean-field locally weighted least-squares functional
`V̲(L) = (1 / 2) ∫ z, κ(x, z) ‖A(z) - L(z)‖^2 ∂ν`. -/
def meanFieldLeastSquaresLoss (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E)
    (L : E → F) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, κ x z * ‖A z - L z‖ ^ 2 ∂ν

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Definitional equation for `meanFieldLeastSquaresLoss`. -/
theorem meanFieldLeastSquaresLoss_def (κ : E → E → ℝ) (ν : Measure E) (A : E → F) (x : E)
    (L : E → F) :
    meanFieldLeastSquaresLoss κ ν A x L = (1 / 2 : ℝ) * ∫ z, κ x z * ‖A z - L z‖ ^ 2 ∂ν := rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- Mean-field affine-linear regression candidate `ξ ↦ M(ξ - μ̲^κ(x)) + b`. -/
def meanFieldAffineRegressionMap (κ : E → E → ℝ) (ν : Measure E) (x : E) (M : E →L[ℝ] F)
    (b : F) (ξ : E) : F :=
  M (ξ - meanFieldMean κ ν x) + b

omit [CompleteSpace E] [CompleteSpace F] in
@[simp, grind =]
theorem meanFieldAffineRegressionMap_apply (κ : E → E → ℝ) (ν : Measure E) (x : E)
    (M : E →L[ℝ] F) (b : F) (ξ : E) :
    meanFieldAffineRegressionMap κ ν x M b ξ = M (ξ - meanFieldMean κ ν x) + b := rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- `A̲_x` belongs to the mean-field affine regression family with `M = D̲_κ A(x)` and
`b = μ̲_A^κ(x)`. -/
theorem meanFieldAffineRegressionMap_eq_meanFieldLinApprox (κ : E → E → ℝ) (ν : Measure E)
    (A : E → F) (x : E) :
    meanFieldAffineRegressionMap κ ν x (meanFieldApproxDeriv κ ν A x)
      (meanFieldFeatureMean κ ν A x) = meanFieldLinApprox κ ν A x := by
  ext ξ
  simp [meanFieldAffineRegressionMap_apply, meanFieldLinApprox_apply, add_comm]

omit [CompleteSpace E] [CompleteSpace F] in
/-- `Ã̲_x` belongs to the mean-field affine regression family with `M = D̲_κ A(x)` and
`b = A(μ̲^κ(x))`. -/
theorem meanFieldAffineRegressionMap_eq_meanFieldCenteredLinApprox (κ : E → E → ℝ)
    (ν : Measure E) (A : E → F) (x : E) :
    meanFieldAffineRegressionMap κ ν x (meanFieldApproxDeriv κ ν A x)
      (A (meanFieldMean κ ν x)) = meanFieldCenteredLinApprox κ ν A x := by
  ext ξ
  simp [meanFieldAffineRegressionMap_apply, meanFieldCenteredLinApprox_apply, add_comm]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The centered and uncentered mean-field linear approximations differ by the constant shift
`A(μ̲^κ(x)) - μ̲_A^κ(x)`. -/
theorem meanFieldCenteredLinApprox_sub_meanFieldLinApprox (κ : E → E → ℝ) (ν : Measure E)
    (A : E → F) (x ξ : E) :
    meanFieldCenteredLinApprox κ ν A x ξ - meanFieldLinApprox κ ν A x ξ =
      A (meanFieldMean κ ν x) - meanFieldFeatureMean κ ν A x := by
  simp only [meanFieldCenteredLinApprox_apply, meanFieldLinApprox_apply, add_sub_add_right_eq_sub]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The centered mean-field linear approximation interpolates `A` at the weighted mean
`μ̲^κ(x)`: `Ã̲_x(μ̲^κ(x)) = A(μ̲^κ(x))`. -/
theorem meanFieldCenteredLinApprox_at_meanFieldMean (κ : E → E → ℝ) (ν : Measure E)
    (A : E → F) (x : E) :
    meanFieldCenteredLinApprox κ ν A x (meanFieldMean κ ν x) = A (meanFieldMean κ ν x) := by
  simp [meanFieldCenteredLinApprox_apply]

end MeanFieldDefs

/-! ### Large-Bandwidth Limit (`r → ∞`) -/

section LargeBandwidth

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma meanFieldWeight_normalizedGaussian_eq_gaussian (d : ℕ) {r : ℝ} (hr : 0 < r)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x z : EuclideanSpace ℝ (Fin d)) :
    meanFieldWeight (normalizedGaussianKernel d r) ν x z =
      meanFieldWeight (gaussianKernel r) ν x z := by
  simp only [meanFieldWeight_apply, normalizedGaussianKernel_apply, gaussianKernel_apply,
    integral_const_mul]
  have hc : (2 * Real.pi * r) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hc

private lemma tendsto_integral_gaussianKernel_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r : ℝ ↦ ∫ w, gaussianKernel r x w ∂ν) atTop (𝓝 1) := by
  have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂ν := by simp
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    ?_ ?_ (integrable_const 1) ?_
  · refine Eventually.of_forall fun r ↦ ?_
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel r x w) := by
      simp only [gaussianKernel_apply]
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity), gaussianKernel_apply,
      Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
  · refine Eventually.of_forall fun w ↦ ?_
    simp only [gaussianKernel_apply]
    rw [← Real.exp_zero]
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    have hconst : Tendsto (fun _ : ℝ ↦ -‖x - w‖ ^ 2) atTop (𝓝 (-‖x - w‖ ^ 2)) := tendsto_const_nhds
    have hden : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    simpa using hconst.div_atTop hden

private lemma norm_smulRight_inner_le {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (u : E) (v : G) :
    ‖(innerSL ℝ u).smulRight v‖ ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [norm_smul, Real.norm_eq_abs]
  calc |⟪u, w⟫_ℝ| * ‖v‖ ≤ (‖u‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = (‖u‖ * ‖v‖) * ‖w‖ := by ring

private lemma norm_smulRight_inner_sub_le {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (u₁ u₂ : E) (v₁ v₂ : G) :
    ‖(innerSL ℝ u₁).smulRight v₁ - (innerSL ℝ u₂).smulRight v₂‖ ≤
      ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by
  have hsplit : (innerSL ℝ u₁).smulRight v₁ - (innerSL ℝ u₂).smulRight v₂ =
      (innerSL ℝ (u₁ - u₂)).smulRight v₁ + (innerSL ℝ u₂).smulRight (v₁ - v₂) := by
    ext w
    simp [sub_smul, smul_sub]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_smulRight_inner_le (u₁ - u₂) v₁)
    (norm_smulRight_inner_le u₂ (v₁ - v₂)))

private lemma tendsto_inner_smulRight {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*} {l : Filter α}
    {u : α → E} {u₀ : E} (hu : Tendsto u l (𝓝 u₀))
    {v : α → G} {v₀ : G} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ (innerSL ℝ (u a)).smulRight (v a)) l (𝓝 ((innerSL ℝ u₀).smulRight v₀)) := by
  rw [Metric.tendsto_nhds] at hu hv ⊢
  intro ε hε
  let M : ℝ := ‖u₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hu δ hδ, hv δ hδ] with a hua hva
  rw [dist_eq_norm] at hua hva ⊢
  have hv_le : ‖v a‖ ≤ M := by
    have h1 : ‖v a‖ ≤ ‖v a - v₀‖ + ‖v₀‖ := by
      calc ‖v a‖ = ‖(v a - v₀) + v₀‖ := by abel_nf
        _ ≤ ‖v a - v₀‖ + ‖v₀‖ := norm_add_le _ _
    have h2 : δ ≤ 1 := min_le_left _ _
    dsimp [M]; linarith [norm_nonneg u₀]
  have hu₀_le : ‖u₀‖ ≤ M := by
    dsimp [M]; linarith [norm_nonneg v₀]
  have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
  have ht1 : ‖u a - u₀‖ * ‖v a‖ ≤ (ε / (3 * M)) * M :=
    mul_le_mul (le_trans hua.le hδ_le) hv_le (norm_nonneg _) (by positivity)
  have ht2 : ‖u₀‖ * ‖v a - v₀‖ ≤ M * (ε / (3 * M)) :=
    mul_le_mul hu₀_le (le_trans hva.le hδ_le) (norm_nonneg _) hM.le
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by
    field_simp; ring
  calc ‖(innerSL ℝ (u a)).smulRight (v a) - (innerSL ℝ u₀).smulRight v₀‖
      ≤ ‖u a - u₀‖ * ‖v a‖ + ‖u₀‖ * ‖v a - v₀‖ := norm_smulRight_inner_sub_le _ _ _ _
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) := add_le_add ht1 ht2
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma continuous_inner_smulRight {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X : Type*} [TopologicalSpace X] {u : X → E} (hu : Continuous u)
    {v : X → G} (hv : Continuous v) :
    Continuous (fun x ↦ (innerSL ℝ (u x)).smulRight (v x)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_inner_smulRight hu.continuousAt hv.continuousAt

private lemma continuous_smulRight {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Continuous (fun p : (E →L[ℝ] ℝ) × G ↦ p.1.smulRight p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨L₀, v₀⟩ ε hε
  let M : ℝ := ‖L₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / (3 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun ⟨L, v⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  have hv_le : ‖v‖ ≤ M := by
    have h1 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by
      calc ‖v‖ = ‖(v - v₀) + v₀‖ := by abel_nf
        _ ≤ ‖v - v₀‖ + ‖v₀‖ := norm_add_le _ _
    have h2 : ‖v - v₀‖ ≤ 1 := le_trans hp.2.le (min_le_left _ _)
    dsimp [M]; linarith [norm_nonneg L₀]
  have hL₀_le : ‖L₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₀]
  have hL_le : ‖L - L₀‖ ≤ ε / (3 * M) := le_trans hp.1.le (min_le_right _ _)
  have hv_sub_le : ‖v - v₀‖ ≤ ε / (3 * M) := le_trans hp.2.le (min_le_right _ _)
  have hsplit : L.smulRight v - L₀.smulRight v₀ =
      (L - L₀).smulRight v + L₀.smulRight (v - v₀) := by
    ext w; simp [sub_smul, smul_sub]
  have hn1 : ‖(L - L₀).smulRight v‖ ≤ ‖L - L₀‖ * ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖(L - L₀) w‖ * ‖v‖ ≤ (‖L - L₀‖ * ‖w‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = (‖L - L₀‖ * ‖v‖) * ‖w‖ := by ring
  have hn2 : ‖L₀.smulRight (v - v₀)‖ ≤ ‖L₀‖ * ‖v - v₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖L₀ w‖ * ‖v - v₀‖ ≤ (‖L₀‖ * ‖w‖) * ‖v - v₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = (‖L₀‖ * ‖v - v₀‖) * ‖w‖ := by ring
  have ht1 : ‖L - L₀‖ * ‖v‖ ≤ (ε / (3 * M)) * M :=
    mul_le_mul hL_le hv_le (norm_nonneg _) (by positivity)
  have ht2 : ‖L₀‖ * ‖v - v₀‖ ≤ M * (ε / (3 * M)) :=
    mul_le_mul hL₀_le hv_sub_le (norm_nonneg _) hM.le
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by
    field_simp; ring
  rw [dist_eq_norm, hsplit]
  calc ‖(L - L₀).smulRight v + L₀.smulRight (v - v₀)‖
      ≤ ‖(L - L₀).smulRight v‖ + ‖L₀.smulRight (v - v₀)‖ := norm_add_le _ _
    _ ≤ ‖L - L₀‖ * ‖v‖ + ‖L₀‖ * ‖v - v₀‖ := add_le_add hn1 hn2
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) := add_le_add ht1 ht2
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma tendsto_gaussianKernel_atTop_one (x z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ gaussianKernel r x z) atTop (𝓝 1) := by
  simp only [gaussianKernel_apply]
  rw [← Real.exp_zero]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  simpa using (tendsto_const_nhds (x := -‖x - z‖ ^ 2)).div_atTop
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

private lemma tendsto_meanFieldMean_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hid1 : Integrable id ν) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)
      atTop (𝓝 (meanFieldMean (fun _ _ ↦ 1) ν 0)) := by
  have hZ := tendsto_integral_gaussianKernel_atTop ν x
  have hmean_num : Tendsto (fun r ↦ ∫ z, gaussianKernel r x z • z ∂ν) atTop
      (𝓝 (∫ z, (1 : ℝ) • z ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖z‖) ?_ ?_ hid1.norm ?_
    · refine Eventually.of_forall fun r ↦ ?_
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel r x z) := by
        simp only [gaussianKernel_apply]; fun_prop
      exact hcont.aestronglyMeasurable.smul hid1.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine Eventually.of_forall fun z ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      have hle : gaussianKernel r x z ≤ 1 := by
        rw [gaussianKernel_apply, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · exact Eventually.of_forall fun z ↦ (tendsto_gaussianKernel_atTop_one x z).smul_const z
  have hev : ∀ᶠ r in atTop,
      meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x =
        (∫ w, gaussianKernel r x w ∂ν)⁻¹ • ∫ z, gaussianKernel r x z • z ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [meanFieldMean_apply, meanFieldWeight_normalizedGaussian_eq_gaussian d hr,
      meanFieldWeight_apply, div_eq_inv_mul, mul_smul, integral_smul]
  rw [tendsto_congr' hev]
  have hlim := (hZ.inv₀ one_ne_zero).smul hmean_num
  simpa [meanFieldMean_apply] using hlim

omit [CompleteSpace F] in
private lemma tendsto_meanFieldFeatureMean_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hA1 : Integrable A ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
      atTop (𝓝 (meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0)) := by
  have hZ := tendsto_integral_gaussianKernel_atTop ν x
  have hfmean_num : Tendsto (fun r ↦ ∫ z, gaussianKernel r x z • A z ∂ν) atTop
      (𝓝 (∫ z, (1 : ℝ) • A z ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖A z‖) ?_ ?_ hA1.norm ?_
    · refine Eventually.of_forall fun r ↦ ?_
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel r x z) := by
        simp only [gaussianKernel_apply]; fun_prop
      exact hcont.aestronglyMeasurable.smul hA1.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine Eventually.of_forall fun z ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      have hle : gaussianKernel r x z ≤ 1 := by
        rw [gaussianKernel_apply, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · exact Eventually.of_forall fun z ↦ (tendsto_gaussianKernel_atTop_one x z).smul_const (A z)
  have hev : ∀ᶠ r in atTop,
      meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x =
        (∫ w, gaussianKernel r x w ∂ν)⁻¹ • ∫ z, gaussianKernel r x z • A z ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [meanFieldFeatureMean_apply, meanFieldWeight_normalizedGaussian_eq_gaussian d hr,
      meanFieldWeight_apply, div_eq_inv_mul, mul_smul, integral_smul]
  rw [tendsto_congr' hev]
  have hlim := (hZ.inv₀ one_ne_zero).smul hfmean_num
  simpa [meanFieldFeatureMean_apply] using hlim

private lemma tendsto_meanFieldCovOp_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hid2 : MemLp id 2 ν) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)
      atTop (𝓝 (meanFieldCovOp (fun _ _ ↦ 1) ν 0)) := by
  have hZ := tendsto_integral_gaussianKernel_atTop ν x
  have hmean := tendsto_meanFieldMean_atTop ν (hid2.integrable one_le_two) x
  set μ₀ := meanFieldMean (fun _ _ ↦ 1) ν 0
  have hcov_num : Tendsto (fun r ↦ ∫ z, gaussianKernel r x z •
      ContinuousLinearMap.smulRight
        (innerSL ℝ (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x))
        (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x) ∂ν) atTop
      (𝓝 (∫ z, (1 : ℝ) • (innerSL ℝ (z - μ₀)).smulRight (z - μ₀) ∂ν)) := by
    have hbound_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ + (‖μ₀‖ + 1)) ^ 2) ν := by
      have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ + (‖μ₀‖ + 1)) 2 ν :=
        hid2.norm.add (memLp_const _)
      exact (MemLp.integrable_mul h1 h1).congr (Eventually.of_forall fun z ↦ by simp [sq])
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ (‖z‖ + (‖μ₀‖ + 1)) ^ 2) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun r ↦ ?_
      have hcont_k : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel r x z) := by
        simp only [gaussianKernel_apply]; fun_prop
      have hcont_op : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
          ContinuousLinearMap.smulRight
            (innerSL ℝ (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x))
            (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)) :=
        continuous_inner_smulRight
          (continuous_id.sub continuous_const) (continuous_id.sub continuous_const)
      exact (hcont_k.smul hcont_op).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        Metric.tendsto_nhds.mp hmean 1 zero_lt_one] with r hr_pos hr
      refine Eventually.of_forall fun z ↦ ?_
      set μr := meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x
      rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      have hk_le : gaussianKernel r x z ≤ 1 := by
        rw [gaussianKernel_apply, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
      have hop_norm : ‖(innerSL ℝ (z - μr)).smulRight (z - μr)‖ ≤ ‖z - μr‖ ^ 2 := by
        simpa [sq] using norm_smulRight_inner_le (z - μr) (z - μr)
      have hμ_norm : ‖μr‖ ≤ ‖μ₀‖ + 1 := by
        have hd : ‖μr - μ₀‖ < 1 := by simpa [dist_eq_norm] using hr
        calc ‖μr‖ = ‖(μr - μ₀) + μ₀‖ := by abel_nf
          _ ≤ ‖μr - μ₀‖ + ‖μ₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖μ₀‖ := by linarith
          _ = ‖μ₀‖ + 1 := by ring
      have hzμ_le : ‖z - μr‖ ≤ ‖z‖ + (‖μ₀‖ + 1) := by
        calc ‖z - μr‖ ≤ ‖z‖ + ‖μr‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + (‖μ₀‖ + 1) := by linarith
      calc gaussianKernel r x z * ‖(innerSL ℝ (z - μr)).smulRight (z - μr)‖
          ≤ 1 * ‖z - μr‖ ^ 2 := mul_le_mul hk_le hop_norm (norm_nonneg _) zero_le_one
        _ = ‖z - μr‖ ^ 2 := one_mul _
        _ ≤ (‖z‖ + (‖μ₀‖ + 1)) ^ 2 := sq_le_sq.mpr (by
              rw [abs_norm, abs_of_nonneg (by positivity)]
              exact hzμ_le)
    · refine Eventually.of_forall fun z ↦ ?_
      have hsub := (tendsto_const_nhds (x := z)).sub hmean
      exact (tendsto_gaussianKernel_atTop_one x z).smul (tendsto_inner_smulRight hsub hsub)
  have hev : ∀ᶠ r in atTop,
      meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x =
        (∫ w, gaussianKernel r x w ∂ν)⁻¹ •
          ∫ z, gaussianKernel r x z •
            ContinuousLinearMap.smulRight
              (innerSL ℝ (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x))
              (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x) ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [meanFieldCovOp, meanFieldWeight_normalizedGaussian_eq_gaussian d hr,
      meanFieldWeight_apply, div_eq_inv_mul, mul_smul, integral_smul]
  rw [tendsto_congr' hev]
  have hlim := (hZ.inv₀ one_ne_zero).smul hcov_num
  simpa [meanFieldCovOp, μ₀] using hlim

omit [CompleteSpace F] in
private lemma tendsto_meanFieldFeatureParamCovOp_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun r ↦ meanFieldFeatureParamCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
      atTop (𝓝 (meanFieldFeatureParamCovOp (fun _ _ ↦ 1) ν A 0)) := by
  have hZ := tendsto_integral_gaussianKernel_atTop ν x
  have hA1 : Integrable A ν := hA2.integrable one_le_two
  have hmean := tendsto_meanFieldMean_atTop ν (hid2.integrable one_le_two) x
  have hfmean := tendsto_meanFieldFeatureMean_atTop ν hA1 x
  set μ₀ := meanFieldMean (fun _ _ ↦ 1) ν 0
  set μA₀ := meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0
  have hcross_num : Tendsto (fun r ↦ ∫ z, gaussianKernel r x z •
      ContinuousLinearMap.smulRight
        (innerSL ℝ (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x))
        (A z - meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x) ∂ν)
      atTop (𝓝 (∫ z, (1 : ℝ) • (innerSL ℝ (z - μ₀)).smulRight (A z - μA₀) ∂ν)) := by
    have hbound_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (‖z‖ + (‖μ₀‖ + 1)) * (‖A z‖ + (‖μA₀‖ + 1))) ν := by
      have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ + (‖μ₀‖ + 1)) 2 ν :=
        hid2.norm.add (memLp_const _)
      have h2 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖A z‖ + (‖μA₀‖ + 1)) 2 ν :=
        hA2.norm.add (memLp_const _)
      exact MemLp.integrable_mul h1 h2
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ (‖z‖ + (‖μ₀‖ + 1)) * (‖A z‖ + (‖μA₀‖ + 1))) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun r ↦ ?_
      have hcont_k : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel r x z) := by
        simp only [gaussianKernel_apply]; fun_prop
      have h1 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦
          innerSL ℝ (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)) ν :=
        ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦
          A z - meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x) ν :=
        hA1.aestronglyMeasurable.sub aestronglyMeasurable_const
      exact hcont_k.aestronglyMeasurable.smul
        (continuous_smulRight.comp_aestronglyMeasurable (h1.prodMk h2))
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        Metric.tendsto_nhds.mp hmean 1 zero_lt_one,
        Metric.tendsto_nhds.mp hfmean 1 zero_lt_one] with r hr_pos hr1 hr2
      refine Eventually.of_forall fun z ↦ ?_
      set μr := meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x
      set μAr := meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x
      rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      have hk_le : gaussianKernel r x z ≤ 1 := by
        rw [gaussianKernel_apply, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
      have hμ_le : ‖z - μr‖ ≤ ‖z‖ + (‖μ₀‖ + 1) := by
        have hd : ‖μr - μ₀‖ < 1 := by simpa [dist_eq_norm] using hr1
        calc ‖z - μr‖ ≤ ‖z‖ + ‖μr‖ := norm_sub_le _ _
          _ = ‖z‖ + ‖(μr - μ₀) + μ₀‖ := by abel_nf
          _ ≤ ‖z‖ + (‖μr - μ₀‖ + ‖μ₀‖) := by linarith [norm_add_le (μr - μ₀) μ₀]
          _ ≤ ‖z‖ + (‖μ₀‖ + 1) := by linarith
      have hμA_le : ‖A z - μAr‖ ≤ ‖A z‖ + (‖μA₀‖ + 1) := by
        have hd : ‖μAr - μA₀‖ < 1 := by simpa [dist_eq_norm] using hr2
        calc ‖A z - μAr‖ ≤ ‖A z‖ + ‖μAr‖ := norm_sub_le _ _
          _ = ‖A z‖ + ‖(μAr - μA₀) + μA₀‖ := by abel_nf
          _ ≤ ‖A z‖ + (‖μAr - μA₀‖ + ‖μA₀‖) := by linarith [norm_add_le (μAr - μA₀) μA₀]
          _ ≤ ‖A z‖ + (‖μA₀‖ + 1) := by linarith
      calc gaussianKernel r x z * ‖(innerSL ℝ (z - μr)).smulRight (A z - μAr)‖
          ≤ 1 * (‖z - μr‖ * ‖A z - μAr‖) :=
            mul_le_mul hk_le (norm_smulRight_inner_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ (‖z‖ + (‖μ₀‖ + 1)) * (‖A z‖ + (‖μA₀‖ + 1)) := by
            rw [one_mul]
            exact mul_le_mul hμ_le hμA_le (norm_nonneg _) (by positivity)
    · refine Eventually.of_forall fun z ↦ ?_
      have hsub1 := (tendsto_const_nhds (x := z)).sub hmean
      have hsub2 := (tendsto_const_nhds (x := A z)).sub hfmean
      exact (tendsto_gaussianKernel_atTop_one x z).smul (tendsto_inner_smulRight hsub1 hsub2)
  have hev : ∀ᶠ r in atTop,
      meanFieldFeatureParamCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x =
        (∫ w, gaussianKernel r x w ∂ν)⁻¹ •
          ∫ z, gaussianKernel r x z •
            ContinuousLinearMap.smulRight
              (innerSL ℝ (z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x))
              (A z - meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
            ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [meanFieldFeatureParamCovOp, meanFieldWeight_normalizedGaussian_eq_gaussian d hr,
      meanFieldWeight_apply, div_eq_inv_mul, mul_smul, integral_smul]
  rw [tendsto_congr' hev]
  have hlim := (hZ.inv₀ one_ne_zero).smul hcross_num
  simpa [meanFieldFeatureParamCovOp, μ₀, μA₀] using hlim

private lemma tendsto_clm_comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {α : Type*} {l : Filter α}
    {S : α → E₂ →L[ℝ] E₃} {S₀ : E₂ →L[ℝ] E₃} (hS : Tendsto S l (𝓝 S₀))
    {T : α → E₁ →L[ℝ] E₂} {T₀ : E₁ →L[ℝ] E₂} (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun a ↦ (S a).comp (T a)) l (𝓝 (S₀.comp T₀)) := by
  rw [Metric.tendsto_nhds] at hS hT ⊢
  intro ε hε
  let M : ℝ := ‖S₀‖ + ‖T₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hS δ hδ, hT δ hδ] with a hSa hTa
  rw [dist_eq_norm] at hSa hTa ⊢
  have hT_le : ‖T a‖ ≤ M := by
    have h1 : ‖T a‖ ≤ ‖T a - T₀‖ + ‖T₀‖ := by
      calc ‖T a‖ = ‖(T a - T₀) + T₀‖ := by abel_nf
        _ ≤ ‖T a - T₀‖ + ‖T₀‖ := norm_add_le _ _
    have h2 : δ ≤ 1 := min_le_left _ _
    dsimp [M]; linarith [norm_nonneg S₀]
  have hS₀_le : ‖S₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg T₀]
  have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
  have ht1 : ‖S a - S₀‖ * ‖T a‖ ≤ (ε / (3 * M)) * M :=
    mul_le_mul (le_trans hSa.le hδ_le) hT_le (norm_nonneg _) (by positivity)
  have ht2 : ‖S₀‖ * ‖T a - T₀‖ ≤ M * (ε / (3 * M)) :=
    mul_le_mul hS₀_le (le_trans hTa.le hδ_le) (norm_nonneg _) hM.le
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by
    field_simp; ring
  have hsplit : (S a).comp (T a) - S₀.comp T₀ =
      (S a - S₀).comp (T a) + S₀.comp (T a - T₀) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
  rw [hsplit]
  calc ‖(S a - S₀).comp (T a) + S₀.comp (T a - T₀)‖
      ≤ ‖(S a - S₀).comp (T a)‖ + ‖S₀.comp (T a - T₀)‖ := norm_add_le _ _
    _ ≤ ‖S a - S₀‖ * ‖T a‖ + ‖S₀‖ * ‖T a - T₀‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) := add_le_add ht1 ht2
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma tendsto_clm_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {α : Type*} {l : Filter α}
    {T : α → E₁ →L[ℝ] E₂} {T₀ : E₁ →L[ℝ] E₂} (hT : Tendsto T l (𝓝 T₀))
    {v : α → E₁} {v₀ : E₁} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ T a (v a)) l (𝓝 (T₀ v₀)) := by
  rw [Metric.tendsto_nhds] at hT hv ⊢
  intro ε hε
  let M : ℝ := ‖T₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hT δ hδ, hv δ hδ] with a hTa hva
  rw [dist_eq_norm] at hTa hva ⊢
  have hv_le : ‖v a‖ ≤ M := by
    have h1 : ‖v a‖ ≤ ‖v a - v₀‖ + ‖v₀‖ := by
      calc ‖v a‖ = ‖(v a - v₀) + v₀‖ := by abel_nf
        _ ≤ ‖v a - v₀‖ + ‖v₀‖ := norm_add_le _ _
    have h2 : δ ≤ 1 := min_le_left _ _
    dsimp [M]; linarith [norm_nonneg T₀]
  have hT₀_le : ‖T₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₀]
  have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
  have ht1 : ‖T a - T₀‖ * ‖v a‖ ≤ (ε / (3 * M)) * M :=
    mul_le_mul (le_trans hTa.le hδ_le) hv_le (norm_nonneg _) (by positivity)
  have ht2 : ‖T₀‖ * ‖v a - v₀‖ ≤ M * (ε / (3 * M)) :=
    mul_le_mul hT₀_le (le_trans hva.le hδ_le) (norm_nonneg _) hM.le
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by
    field_simp; ring
  have hsplit : T a (v a) - T₀ v₀ = (T a - T₀) (v a) + T₀ (v a - v₀) := by
    simp only [sub_apply, map_sub]; abel
  rw [hsplit]
  calc ‖(T a - T₀) (v a) + T₀ (v a - v₀)‖
      ≤ ‖(T a - T₀) (v a)‖ + ‖T₀ (v a - v₀)‖ := norm_add_le _ _
    _ ≤ ‖T a - T₀‖ * ‖v a‖ + ‖T₀‖ * ‖v a - v₀‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) := add_le_add ht1 ht2
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

omit [CompleteSpace F] in
/-- Large-bandwidth (`r → ∞`) limit of the mean-field derivative and affine regression map:
when `ν` is a probability measure with finite second moments (`MemLp id 2 ν`, `MemLp A 2 ν`) and
invertible unweighted covariance `C̲_{u,u}`, `D̲_{κ_r} A(x)` converges to `C̲_{A,u} C̲_{u,u}⁻¹` and
`A̲_x(ξ)` converges to the unweighted ordinary least-squares regression function. -/
theorem tendsto_meanFieldApproxDeriv_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
        atTop (𝓝 (meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0)) ∧
    Tendsto (fun r ↦ meanFieldLinApprox (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ)
        atTop (𝓝 (meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 ξ)) := by
  have hmean := tendsto_meanFieldMean_atTop ν (hid2.integrable one_le_two) x
  have hfmean := tendsto_meanFieldFeatureMean_atTop ν (hA2.integrable one_le_two) x
  have hcov := tendsto_meanFieldCovOp_atTop ν hid2 x
  have hcross := tendsto_meanFieldFeatureParamCovOp_atTop ν hid2 hA2 x
  rcases hunit with ⟨u₀, hu₀⟩
  have hinv_cov : Tendsto
      (fun r ↦ Ring.inverse (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x))
      atTop (𝓝 (Ring.inverse (meanFieldCovOp (fun _ _ ↦ 1) ν 0))) := by
    rw [← hu₀]
    exact (NormedRing.inverse_continuousAt u₀).tendsto.comp (hu₀ ▸ hcov)
  have hderiv : Tendsto
      (fun r ↦ meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
      atTop (𝓝 (meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0)) := by
    simp only [meanFieldApproxDeriv_def]
    exact tendsto_clm_comp hcross hinv_cov
  refine ⟨hderiv, ?_⟩
  simp only [meanFieldLinApprox_apply]
  exact hfmean.add (tendsto_clm_apply hderiv ((tendsto_const_nhds (x := ξ)).sub hmean))

/-! ### Mean-Field Ordinary Least-Squares Optimality (`article_v4.tex`, line 503) -/

private lemma integral_sub_meanFieldMean_flat_eq_zero
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hid1 : Integrable id ν) :
    ∫ z, (z - meanFieldMean (fun _ _ ↦ 1) ν 0) ∂ν = 0 := by
  have hid1' : Integrable (fun z ↦ z) ν := hid1
  have hc : Integrable (fun _ ↦ meanFieldMean (fun _ _ ↦ 1) ν 0) ν := integrable_const _
  change ∫ z, ((fun z ↦ z) z - (fun _ ↦ meanFieldMean (fun _ _ ↦ 1) ν 0) z) ∂ν = 0
  rw [integral_sub hid1' hc]
  simp [meanFieldMean_apply, Measure.real]

private lemma integral_residual_flat_eq_zero
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hid1 : Integrable id ν) (hA1 : Integrable A ν) :
    ∫ z, (A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z) ∂ν = 0 := by
  set μ := meanFieldMean (fun _ _ ↦ 1) ν 0
  set μA := meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0
  set D := meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0
  have h1_int : Integrable (fun z ↦ A z - μA) ν := hA1.sub (integrable_const μA)
  have hu_int : Integrable (fun z ↦ z - μ) ν := hid1.sub (integrable_const μ)
  have h2_int : Integrable (fun z ↦ D (z - μ)) ν := D.integrable_comp hu_int
  have hrew : (fun z ↦ A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z) =
      fun z ↦ (A z - μA) - D (z - μ) := by
    ext z
    simp only [meanFieldLinApprox_apply, μ, μA, D]
    abel
  rw [hrew, integral_sub h1_int h2_int]
  have h1 : ∫ z, (A z - μA) ∂ν = 0 := by
    change ∫ z, (A z - (fun _ ↦ μA) z) ∂ν = 0
    rw [integral_sub hA1 (integrable_const μA)]
    simp [μA, meanFieldFeatureMean_apply, Measure.real]
  have h2 : ∫ z, D (z - μ) ∂ν = 0 := by
    rw [D.integral_comp_comm hu_int, integral_sub_meanFieldMean_flat_eq_zero ν hid1, map_zero]
  rw [h1, h2, sub_self]

omit [CompleteSpace F] in
private lemma integrable_inner_residual_flat
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ⟪z - meanFieldMean (fun _ _ ↦ 1) ν 0, v⟫_ℝ •
      (A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z)) ν := by
  set μ := meanFieldMean (fun _ _ ↦ 1) ν 0
  set μA := meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0
  set D := meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0
  have hm1 : MemLp (fun z ↦ z - μ) 2 ν := hid2.sub (memLp_const μ)
  have hm2 : MemLp (fun z ↦ A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z) 2 ν := by
    have hD : MemLp (fun z ↦ D (z - μ)) 2 ν := hm1.continuousLinearMap_comp D
    exact hA2.sub ((memLp_const μA).add hD)
  have hdom : Integrable (fun z ↦ (‖v‖ * ‖z - μ‖) *
      ‖A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z‖) ν :=
    MemLp.integrable_mul (hm1.norm.const_mul ‖v‖) hm2.norm
  refine hdom.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
  · have h1 : AEStronglyMeasurable (fun z ↦ ⟪z - μ, v⟫_ℝ) ν :=
      ((ContinuousLinearMap.flip (innerSL ℝ) v).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
    exact h1.smul hm2.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs]
    calc |⟪z - μ, v⟫_ℝ| * ‖A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z‖
        ≤ (‖z - μ‖ * ‖v‖) * ‖A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = (‖v‖ * ‖z - μ‖) * ‖A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z‖ := by ring

private lemma integral_inner_residual_flat_eq_zero
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪z - meanFieldMean (fun _ _ ↦ 1) ν 0, v⟫_ℝ •
      (A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z) ∂ν = 0 := by
  set μ := meanFieldMean (fun _ _ ↦ 1) ν 0
  set μA := meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0
  set C := meanFieldCovOp (fun _ _ ↦ 1) ν 0
  set CA := meanFieldFeatureParamCovOp (fun _ _ ↦ 1) ν A 0
  set D := meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0
  have hm_u : MemLp (fun z ↦ z - μ) 2 ν := hid2.sub (memLp_const μ)
  have hm_A : MemLp (fun z ↦ A z - μA) 2 ν := hA2.sub (memLp_const μA)
  have hint_cov : Integrable (fun z ↦ (innerSL ℝ (z - μ)).smulRight (z - μ)) ν := by
    refine (MemLp.integrable_mul hm_u.norm hm_u.norm).mono' ?_ (Eventually.of_forall fun z ↦
      norm_smulRight_inner_le _ _)
    exact (continuous_inner_smulRight (continuous_id.sub continuous_const)
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hint_cross : Integrable (fun z ↦ (innerSL ℝ (z - μ)).smulRight (A z - μA)) ν := by
    refine (MemLp.integrable_mul hm_u.norm hm_A.norm).mono' ?_ (Eventually.of_forall fun z ↦
      norm_smulRight_inner_le _ _)
    have h1 : AEStronglyMeasurable (fun z ↦ innerSL ℝ (z - μ)) ν :=
      ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    exact continuous_smulRight.comp_aestronglyMeasurable (h1.prodMk hm_A.aestronglyMeasurable)
  have hint1 : Integrable (fun z ↦ ((innerSL ℝ (z - μ)).smulRight (A z - μA)) v) ν :=
    (ContinuousLinearMap.apply ℝ F v).integrable_comp hint_cross
  have hint2_inner : Integrable (fun z ↦ ((innerSL ℝ (z - μ)).smulRight (z - μ)) v) ν :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).integrable_comp hint_cov
  have hint2 : Integrable (fun z ↦ D (((innerSL ℝ (z - μ)).smulRight (z - μ)) v)) ν :=
    D.integrable_comp hint2_inner
  have hrew : (fun z ↦ ⟪z - μ, v⟫_ℝ • (A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z)) =
      fun z ↦ ((innerSL ℝ (z - μ)).smulRight (A z - μA)) v -
        D (((innerSL ℝ (z - μ)).smulRight (z - μ)) v) := by
    ext z
    simp only [meanFieldLinApprox_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      μ, μA, D]
    rw [smul_sub, smul_add, map_smul]
    module
  rw [hrew, integral_sub hint1 hint2,
    ← ContinuousLinearMap.integral_apply hint_cross v,
    D.integral_comp_comm hint2_inner,
    ← ContinuousLinearMap.integral_apply hint_cov v]
  have hCA_eq : (∫ z, (innerSL ℝ (z - μ)).smulRight (A z - μA) ∂ν) = CA := by
    simp [CA, meanFieldFeatureParamCovOp_apply, μ, μA]
  have hC_eq : (∫ z, (innerSL ℝ (z - μ)).smulRight (z - μ) ∂ν) = C := by
    simp [C, meanFieldCovOp_apply, μ]
  rw [hCA_eq, hC_eq]
  rcases hunit with ⟨u₀, hu₀⟩
  have hinv_mul : (Ring.inverse C).comp C = 1 := by
    change Ring.inverse C * C = 1
    rw [← hu₀, Ring.inverse_unit, Units.inv_mul]
  have hDC : D (C v) = CA v := by
    dsimp [D]
    rw [meanFieldApproxDeriv_def]
    change (CA.comp ((Ring.inverse C).comp C)) v = CA v
    rw [hinv_mul]
    rfl
  rw [hDC, sub_self]

omit [CompleteSpace F] in
private lemma integral_finset_sum_eq_zero {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ)
    (h0 : ∀ i ∈ s, ∫ x, f i x ∂μ = 0) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = 0 := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      (∀ i ∈ t, ∫ x, f i x ∂μ = 0) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ ∧ ∫ x, (∑ i ∈ t, f i x) ∂μ = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a t ha ih =>
        intro hti ht0
        obtain ⟨hint_t, hint0_t⟩ := ih (fun i hi ↦ hti i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ ht0 i (Finset.mem_insert_of_mem hi))
        have ha_int := hti a (Finset.mem_insert_self a t)
        have ha_0 := ht0 a (Finset.mem_insert_self a t)
        have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
          ext x; exact Finset.sum_insert ha
        rw [hsum]
        exact ⟨ha_int.add hint_t, by rw [integral_add ha_int hint_t, ha_0, hint0_t, add_zero]⟩
  exact (haux s hf h0).2

/-- Exact Pythagorean orthogonal decomposition of the unweighted mean-field `L^2(ν)`
least-squares loss around `A̲_0`: for every affine regression map `L(ξ) = M(ξ - μ̲) + b`,
`V̲(L) = V̲(A̲_0) + (1 / 2) ∫ z, ‖(M - D̲ A)(z - μ̲) + (b - μ̲_A)‖^2 ∂ν`. -/
theorem meanFieldLeastSquaresLoss_flat_affineRegressionMap_eq
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] F) (b : F) :
    meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
      (meanFieldAffineRegressionMap (fun _ _ ↦ 1) ν 0 M b) =
    meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
      (meanFieldLinApprox (fun _ _ ↦ 1) ν A 0) +
      (1 / 2 : ℝ) * ∫ z,
        ‖(M - meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0)
            (z - meanFieldMean (fun _ _ ↦ 1) ν 0) +
          (b - meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0)‖ ^ 2 ∂ν := by
  set μ := meanFieldMean (fun _ _ ↦ 1) ν 0
  set μA := meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0
  set D := meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0
  set r : EuclideanSpace ℝ (Fin d) → F := fun z ↦ A z - meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 z
  set δ : EuclideanSpace ℝ (Fin d) → F := fun z ↦ (D - M) (z - μ) + (μA - b)
  have hm_u : MemLp (fun z ↦ z - μ) 2 ν := hid2.sub (memLp_const μ)
  have hm_r : MemLp r 2 ν :=
    hA2.sub ((memLp_const μA).add (hm_u.continuousLinearMap_comp D))
  have hm_δ : MemLp δ 2 ν :=
    (hm_u.continuousLinearMap_comp (D - M)).add (memLp_const (μA - b))
  have hint_r2 : Integrable (fun z ↦ ‖r z‖ ^ 2) ν :=
    (MemLp.integrable_mul hm_r.norm hm_r.norm).congr
      (Eventually.of_forall fun z ↦ by simp [sq])
  have hint_δ2 : Integrable (fun z ↦ ‖δ z‖ ^ 2) ν :=
    (MemLp.integrable_mul hm_δ.norm hm_δ.norm).congr
      (Eventually.of_forall fun z ↦ by simp [sq])
  have hint_cross : Integrable (fun z ↦ 2 * ⟪r z, δ z⟫_ℝ) ν := by
    refine ((MemLp.integrable_mul hm_r.norm hm_δ.norm).const_mul 2).mono' ?_
      (Eventually.of_forall fun z ↦ ?_)
    · exact (continuous_inner.comp_aestronglyMeasurable
        (hm_r.aestronglyMeasurable.prodMk hm_δ.aestronglyMeasurable)).const_mul 2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
  have hcross_zero : ∫ z, 2 * ⟪r z, δ z⟫_ℝ ∂ν = 0 := by
    rw [integral_const_mul]
    have hsplit_in : (fun z ↦ ⟪r z, δ z⟫_ℝ) =
        fun z ↦ ⟪r z, μA - b⟫_ℝ + ⟪r z, (D - M) (z - μ)⟫_ℝ := by
      ext z
      dsimp [δ]
      rw [inner_add_right, add_comm]
    have hint_c1 : Integrable (fun z ↦ ⟪r z, μA - b⟫_ℝ) ν := by
      have hrew_c1 : (fun z ↦ ⟪r z, μA - b⟫_ℝ) = fun z ↦ (innerSL ℝ (μA - b)) (r z) := by
        ext z; rw [real_inner_comm]; rfl
      rw [hrew_c1]
      exact (innerSL ℝ (μA - b)).integrable_comp (hm_r.integrable one_le_two)
    have hint_c2 : Integrable (fun z ↦ ⟪r z, (D - M) (z - μ)⟫_ℝ) ν := by
      have htot : Integrable (fun z ↦ ⟪r z, δ z⟫_ℝ) ν := by
        simpa using hint_cross.const_mul (1 / 2 : ℝ)
      rw [hsplit_in] at htot
      exact (htot.sub hint_c1).congr (Eventually.of_forall fun z ↦ by dsimp; ring)
    rw [hsplit_in, integral_add hint_c1 hint_c2]
    have hc1_zero : ∫ z, ⟪r z, μA - b⟫_ℝ ∂ν = 0 := by
      have hrew_c1 : (fun z ↦ ⟪r z, μA - b⟫_ℝ) = fun z ↦ (innerSL ℝ (μA - b)) (r z) := by
        ext z; rw [real_inner_comm]; rfl
      rw [hrew_c1, (innerSL ℝ (μA - b)).integral_comp_comm (hm_r.integrable one_le_two),
        integral_residual_flat_eq_zero ν (hid2.integrable one_le_two) (hA2.integrable one_le_two),
        map_zero]
    have hc2_zero : ∫ z, ⟪r z, (D - M) (z - μ)⟫_ℝ ∂ν = 0 := by
      let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
      have hexp : (fun z ↦ ⟪r z, (D - M) (z - μ)⟫_ℝ) =
          fun z ↦ ∑ i : Fin d,
            (innerSL ℝ ((D - M) (e i))) (⟪z - μ, e i⟫_ℝ • r z) := by
        ext z
        have hzu : z - μ = ∑ i : Fin d, ⟪z - μ, e i⟫_ℝ • e i := by
          refine PiLp.ext fun j ↦ ?_
          simp [e, Pi.single_apply, EuclideanSpace.inner_single_right]
        conv_lhs => rw [hzu, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, inner_smul_right, innerSL_apply_apply, inner_smul_right,
          real_inner_comm (r z)]
      rw [hexp]
      refine integral_finset_sum_eq_zero Finset.univ
        (fun i _ ↦ (innerSL ℝ ((D - M) (e i))).integrable_comp
          (integrable_inner_residual_flat ν hid2 hA2 (e i)))
        fun i _ ↦ ?_
      rw [(innerSL ℝ ((D - M) (e i))).integral_comp_comm
        (integrable_inner_residual_flat ν hid2 hA2 (e i)),
        integral_inner_residual_flat_eq_zero ν hid2 hA2 hunit (e i), map_zero]
    rw [hc1_zero, hc2_zero, add_zero, mul_zero]
  simp only [meanFieldLeastSquaresLoss_def, one_mul]
  have hpt : (fun z ↦ ‖A z - meanFieldAffineRegressionMap (fun _ _ ↦ 1) ν 0 M b z‖ ^ 2) =
      fun z ↦ (‖r z‖ ^ 2 + 2 * ⟪r z, δ z⟫_ℝ) + ‖δ z‖ ^ 2 := by
    ext z
    have hsub : A z - meanFieldAffineRegressionMap (fun _ _ ↦ 1) ν 0 M b z = r z + δ z := by
      simp only [r, δ, meanFieldLinApprox_apply, meanFieldAffineRegressionMap_apply,
        sub_apply, μ, μA, D]
      module
    rw [hsub, norm_add_sq_real]
  have hint_r2_c : Integrable (fun z ↦ ‖r z‖ ^ 2 + 2 * ⟪r z, δ z⟫_ℝ) ν :=
    hint_r2.add hint_cross
  rw [hpt, integral_add hint_r2_c hint_δ2, integral_add hint_r2 hint_cross,
    hcross_zero, add_zero, mul_add]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hneg : ‖(M - D) (z - μ) + (b - μA)‖ = ‖δ z‖ := by
    rw [← norm_neg]
    congr 1
    simp only [δ, sub_apply]
    abel
  rw [← hneg]

/-- Global `L^2(ν)` ordinary least-squares optimality of `A̲_0`: for every affine regression map
`L(ξ) = M(ξ - μ̲) + b`, `V̲(A̲_0) ≤ V̲(L)`. -/
theorem meanFieldLinApprox_flat_minimizes_leastSquares
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] F) (b : F) :
    meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
      (meanFieldLinApprox (fun _ _ ↦ 1) ν A 0) ≤
    meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
      (meanFieldAffineRegressionMap (fun _ _ ↦ 1) ν 0 M b) := by
  rw [meanFieldLeastSquaresLoss_flat_affineRegressionMap_eq ν hid2 hA2 hunit M b]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ z,
      ‖(M - meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0)
          (z - meanFieldMean (fun _ _ ↦ 1) ν 0) +
        (b - meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0)‖ ^ 2 ∂ν :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Uniqueness of the mean-field `L^2(ν)` ordinary least-squares minimizer: when `C̲_{u,u}` is
invertible, an affine regression map `L(ξ) = M(ξ - μ̲) + b` achieves `V̲(L) = V̲(A̲_0)` if and only
if `M = D̲_1 A(0)` and `b = μ̲_A`. -/
theorem meanFieldLinApprox_flat_unique_minimizer
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] F) (b : F) :
    meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
        (meanFieldAffineRegressionMap (fun _ _ ↦ 1) ν 0 M b) =
      meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
        (meanFieldLinApprox (fun _ _ ↦ 1) ν A 0) ↔
    M = meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0 ∧
      b = meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0 := by
  constructor
  · intro heq
    rw [meanFieldLeastSquaresLoss_flat_affineRegressionMap_eq ν hid2 hA2 hunit M b] at heq
    set μ := meanFieldMean (fun _ _ ↦ 1) ν 0
    set μA := meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0
    set D := meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0
    set C := meanFieldCovOp (fun _ _ ↦ 1) ν 0
    have hint_zero : ∫ z, ‖(M - D) (z - μ) + (b - μA)‖ ^ 2 ∂ν = 0 := by linarith
    have hm_u : MemLp (fun z ↦ z - μ) 2 ν := hid2.sub (memLp_const μ)
    have hm_diff : MemLp (fun z ↦ (M - D) (z - μ) + (b - μA)) 2 ν :=
      (hm_u.continuousLinearMap_comp (M - D)).add (memLp_const (b - μA))
    have hint_sq : Integrable (fun z ↦ ‖(M - D) (z - μ) + (b - μA)‖ ^ 2) ν :=
      (MemLp.integrable_mul hm_diff.norm hm_diff.norm).congr
        (Eventually.of_forall fun z ↦ by simp [sq])
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hint_zero
    have hae_vec : ∀ᵐ z ∂ν, (M - D) (z - μ) + (b - μA) = 0 := by
      filter_upwards [hae_sq] with z hz
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hb : b = μA := by
      have hint_v : ∫ z, ((M - D) (z - μ) + (b - μA)) ∂ν = 0 := by
        rw [integral_congr_ae hae_vec, integral_zero]
      have hid1 := hid2.integrable one_le_two
      have hu_int : Integrable (fun z ↦ z - μ) ν := hid1.sub (integrable_const μ)
      have hMD_int : Integrable (fun z ↦ (M - D) (z - μ)) ν := (M - D).integrable_comp hu_int
      have hb_int : Integrable (fun _ ↦ b - μA) ν := integrable_const (b - μA)
      rw [integral_add hMD_int hb_int, (M - D).integral_comp_comm hu_int,
        integral_sub_meanFieldMean_flat_eq_zero ν hid1, map_zero, zero_add] at hint_v
      simp only [integral_const, probReal_univ, one_smul] at hint_v
      exact sub_eq_zero.mp hint_v
    refine ⟨?_, hb⟩
    have hae_lin : ∀ᵐ z ∂ν, (M - D) (z - μ) = 0 := by
      filter_upwards [hae_vec] with z hz
      rw [hb, sub_self, add_zero] at hz
      exact hz
    have hint_cov : Integrable (fun z ↦ (innerSL ℝ (z - μ)).smulRight (z - μ)) ν := by
      refine (MemLp.integrable_mul hm_u.norm hm_u.norm).mono' ?_ (Eventually.of_forall fun z ↦
        norm_smulRight_inner_le _ _)
      exact (continuous_inner_smulRight (continuous_id.sub continuous_const)
        (continuous_id.sub continuous_const)).aestronglyMeasurable
    have hMDC : ∀ v, (M - D) (C v) = 0 := by
      intro v
      have hC_eq : C v = ∫ z, ⟪z - μ, v⟫_ℝ • (z - μ) ∂ν := by
        have h1 : C = ∫ z, (innerSL ℝ (z - μ)).smulRight (z - μ) ∂ν := by
          simp [C, meanFieldCovOp_apply, μ]
        rw [h1, ContinuousLinearMap.integral_apply hint_cov v]
        rfl
      have hint_sm : Integrable (fun z ↦ ⟪z - μ, v⟫_ℝ • (z - μ)) ν :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).integrable_comp hint_cov
      rw [hC_eq, ← (M - D).integral_comp_comm hint_sm]
      have hae_sm : (fun z ↦ (M - D) (⟪z - μ, v⟫_ℝ • (z - μ))) =ᵐ[ν] 0 := by
        filter_upwards [hae_lin] with z hz
        rw [map_smul, hz, smul_zero]
        rfl
      rw [integral_congr_ae hae_sm, Pi.zero_def, integral_zero]
    rcases hunit with ⟨u₀, hu₀⟩
    have hmul_inv : C.comp (Ring.inverse C) = 1 := by
      change C * Ring.inverse C = 1
      rw [← hu₀, Ring.inverse_unit, Units.mul_inv]
    ext w
    have hw : C (Ring.inverse C w) = w := by
      change (C.comp (Ring.inverse C)) w = w
      rw [hmul_inv]
      rfl
    have h0 := hMDC (Ring.inverse C w)
    rw [hw, sub_apply] at h0
    exact sub_eq_zero.mp h0
  · rintro ⟨rfl, rfl⟩
    rw [meanFieldAffineRegressionMap_eq_meanFieldLinApprox]

/-- Exact mean-field bias-variance trade-off identity for unweighted `L^2(ν)` regression:
`V̲(Ã̲_0) = V̲(A̲_0) + (1 / 2) ‖A(μ̲) - μ̲_A‖^2`. -/
theorem meanFieldLeastSquaresLoss_flat_centeredLinApprox
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0)) :
    meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
      (meanFieldCenteredLinApprox (fun _ _ ↦ 1) ν A 0) =
    meanFieldLeastSquaresLoss (fun _ _ ↦ 1) ν A 0
      (meanFieldLinApprox (fun _ _ ↦ 1) ν A 0) +
      (1 / 2 : ℝ) * ‖A (meanFieldMean (fun _ _ ↦ 1) ν 0) -
        meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0‖ ^ 2 := by
  rw [← meanFieldAffineRegressionMap_eq_meanFieldCenteredLinApprox,
    meanFieldLeastSquaresLoss_flat_affineRegressionMap_eq ν hid2 hA2 hunit
      (meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0) (A (meanFieldMean (fun _ _ ↦ 1) ν 0))]
  simp [Measure.real]

end LargeBandwidth

end Papers.arxiv_2402_00027
