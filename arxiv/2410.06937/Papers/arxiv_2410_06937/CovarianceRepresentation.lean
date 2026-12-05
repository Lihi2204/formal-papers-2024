/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Houdré, "A covariance
   representation and an elementary proof of the Gaussian concentration inequality",
   arXiv:2410.06937, https://arxiv.org/abs/2410.06937. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.Covariance.GradientNorm
public import PaperLib.Probability.Gaussian.Covariance.Interpolation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multivariate Gaussian Covariance Representation and Characteristic Function Interpolation

This module formalizes the Gaussian covariance representation and its characteristic-function
interpolation proof from Christian Houdré, *A Covariance Representation and an Elementary Proof of
the Gaussian Concentration Inequality* (`arXiv:2410.06937v1`):

1. **Interpolated block Gaussian pair (`eq15`–`eq16`)**: for `X ~ N(μ, Σ)` on `EuclideanSpace ℝ ι`
   with positive-semidefinite covariance `S`, the interpolated Gaussian pair `(X_α, Y_α)` on
   `EuclideanSpace ℝ (ι ⊕ ι)` has mean `(μ, μ)` and block covariance
   `[[S, α • S], [α • S, S]]` for `α ∈ [-1, 1]`, preserves both marginal distributions
   `multivariateGaussian μ S`, specializes to independent copies at `α = 0` (`E_0[f ⊗ g] =
   E[f(X)] E[g(X)]`), and concentrates on the diagonal at `α = 1` (`E_1[f ⊗ g] = E[f(X) g(X)]`).
2. **Fourier-domain interpolation (`eq17`–`eq21`)**: explicit product and exponential-power formulas
   for the joint characteristic function `φ_α(t, s)`, differentiation
   `(d/dα) φ_α(t, s) = -⟪S t, s⟫_ℝ * φ_α(t, s)`, the fundamental-theorem integral
   `φ_1(t, s) - φ_0(t, s) = ∫ α in 0..1, (-⟪S t, s⟫_ℝ * φ_α(t, s))`, matching the expected
   covariance inner product of the complex exponential characters `x ↦ exp(i ⟪t, x⟫_ℝ)` and
   `y ↦ exp(i ⟪s, y⟫_ℝ)`, and finite trigonometric-polynomial bilinearity.
3. **Gaussian covariance representation (`lem1`, `eq14`)**: for everywhere differentiable
   `f, g : EuclideanSpace ℝ ι → ℝ` with uniformly bounded gradients under `S.PosSemidef`, and for
   Lipschitz `f, g` under `S.PosDef`,
   `E[f(X) g(X)] - E[f(X)] E[g(X)] = ∫ α in 0..1, E[⟪S (∇f(X_α)), ∇g(Y_α)⟫_ℝ]`.
4. **Ornstein–Uhlenbeck semigroup equivalence (`eqOU`)**: on standard Gaussian space `N(0, I)`,
   gradient commutation `∇(P_t g) = e^{-t} P_t (∇g)`, coupling law equivalence under `α = e^{-t}`,
   and the improper-integral Ornstein–Uhlenbeck covariance representations.

## Main declarations

* `Papers.arxiv_2410_06937.interpolatedPairLaw`
* `Papers.arxiv_2410_06937.marginal_fst_interpolatedPairLaw`,
  `Papers.arxiv_2410_06937.marginal_snd_interpolatedPairLaw`
* `Papers.arxiv_2410_06937.integral_tensor_alpha_zero`,
  `Papers.arxiv_2410_06937.integral_tensor_alpha_one`
* `Papers.arxiv_2410_06937.charFun_interpolatedPair`,
  `Papers.arxiv_2410_06937.charFun_interpolatedPair_zero`,
  `Papers.arxiv_2410_06937.charFun_interpolatedPair_one`,
  `Papers.arxiv_2410_06937.charFun_interpolatedPair_zero_mean_cpow`,
  `Papers.arxiv_2410_06937.hasDerivAt_charFun_interpolatedPair`,
  `Papers.arxiv_2410_06937.charFun_interpolatedPair_diff_eq_integral`,
  `Papers.arxiv_2410_06937.integral_inner_character_interpolatedPair`,
  `Papers.arxiv_2410_06937.trigPoly_covariance_interpolation`
* `Papers.arxiv_2410_06937.covariance_representation_of_differentiable`,
  `Papers.arxiv_2410_06937.covariance_representation_of_posDef_lipschitz`
* `Papers.arxiv_2410_06937.gradient_ouSemigroup`,
  `Papers.arxiv_2410_06937.ouCoupling_hasLaw_interpolatedPair`,
  `Papers.arxiv_2410_06937.covariance_stdGaussian_eq_integral_ou_grad`,
  `Papers.arxiv_2410_06937.covariance_stdGaussian_eq_integral_grad_ou`

## Source correspondence

* `main.tex` (`arXiv:2410.06937v1`):
  - Lemma 1, Eqs. (3), (4) (`lem1`, `eq14`, `eq15`): `interpolatedPairLaw`,
    `covariance_representation_of_differentiable`, `covariance_representation_of_posDef_lipschitz`.
  - Remark 1(i)–(ii), Eq. (5) (`eqOU`): `marginal_fst_interpolatedPairLaw`,
    `marginal_snd_interpolatedPairLaw`, `gradient_ouSemigroup`,
    `ouCoupling_hasLaw_interpolatedPair`, `covariance_stdGaussian_eq_integral_ou_grad`,
    `covariance_stdGaussian_eq_integral_grad_ou`.
  - Proof of Lemma 1, Eqs. (18)–(23) (`eq16`–`eq21`): `integral_tensor_alpha_zero`,
    `integral_tensor_alpha_one`, `charFun_interpolatedPair_zero`, `charFun_interpolatedPair_one`,
    `charFun_interpolatedPair_zero_mean_cpow`, `charFun_interpolatedPair_diff_eq_integral`,
    `integral_inner_character_interpolatedPair`, `trigPoly_covariance_interpolation`.
-/

public section

noncomputable section

open Complex EuclideanSpace Filter InnerProductSpace Matrix MeasureTheory
open PaperLib.ProbabilityTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal Gradient MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06937

section CovarianceInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint law of the interpolated Gaussian pair `(X_α, Y_α)` on `EuclideanSpace ℝ (ι ⊕ ι)` with
mean `(μ, μ)` and block covariance `[[S, α • S], [α • S, S]]`. -/
def interpolatedPairLaw (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) :
    Measure (EuclideanSpace ℝ (ι ⊕ ι)) :=
  gaussianInterpLaw μ S α

/-- Definitional unfolding of `interpolatedPairLaw`. -/
theorem interpolatedPairLaw_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) :
    interpolatedPairLaw μ S α = gaussianInterpLaw μ S α := by
  rw [interpolatedPairLaw]

/-- For every `α ∈ [-1, 1]`, the first coordinate marginal of `interpolatedPairLaw μ S α` has law
`multivariateGaussian μ S`. -/
theorem marginal_fst_interpolatedPairLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) :
    (interpolatedPairLaw μ S α).map (fun z ↦ (sumEquivProd z).1) = multivariateGaussian μ S :=
  (measurePreserving_fst_gaussianInterpLaw μ hS hα).map_eq

/-- For every `α ∈ [-1, 1]`, the second coordinate marginal of `interpolatedPairLaw μ S α` has law
`multivariateGaussian μ S`. -/
theorem marginal_snd_interpolatedPairLaw (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) :
    (interpolatedPairLaw μ S α).map (fun z ↦ (sumEquivProd z).2) = multivariateGaussian μ S :=
  (measurePreserving_snd_gaussianInterpLaw μ hS hα).map_eq

/-- At `α = 0`, the coordinates of `interpolatedPairLaw μ S 0` are independent with common law
`multivariateGaussian μ S`. -/
theorem indep_endpoints_alpha_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    IndepFun (fun z ↦ (sumEquivProd z).1) (fun z ↦ (sumEquivProd z).2)
      (interpolatedPairLaw μ S 0) :=
  indepFun_fst_snd_gaussianInterpLaw_zero μ hS

/-- At `α = 0`, the expectation of a tensor product `(x, y) ↦ f x * g y` under
`interpolatedPairLaw μ S 0` factors as the product of expectations under
`multivariateGaussian μ S`. -/
theorem integral_tensor_alpha_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : Integrable f (multivariateGaussian μ S))
    (hg : Integrable g (multivariateGaussian μ S)) :
    ∫ z, f (sumEquivProd z).1 * g (sumEquivProd z).2 ∂interpolatedPairLaw μ S 0 =
      (∫ x, f x ∂multivariateGaussian μ S) * (∫ x, g x ∂multivariateGaussian μ S) :=
  integral_mul_gaussianInterpLaw_zero μ hS hf hg

/-- At `α = 1`, the coordinates of `interpolatedPairLaw μ S 1` agree almost surely. -/
theorem ae_fst_eq_snd_alpha_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (fun z ↦ (sumEquivProd z).1) =ᵐ[interpolatedPairLaw μ S 1] (fun z ↦ (sumEquivProd z).2) :=
  ae_fst_eq_snd_gaussianInterpLaw_one μ hS

/-- At `α = 1`, the expectation of a tensor product `(x, y) ↦ f x * g y` under
`interpolatedPairLaw μ S 1` equals `∫ x, f x * g x ∂multivariateGaussian μ S`. -/
theorem integral_tensor_alpha_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f g : EuclideanSpace ℝ ι → ℝ}
    (hfg : AEStronglyMeasurable (fun x ↦ f x * g x) (multivariateGaussian μ S)) :
    ∫ z, f (sumEquivProd z).1 * g (sumEquivProd z).2 ∂interpolatedPairLaw μ S 1 =
      ∫ x, f x * g x ∂multivariateGaussian μ S :=
  integral_mul_gaussianInterpLaw_one μ hS hfg

/-- Explicit closed-form characteristic function `φ_α(t, s)` of `interpolatedPairLaw μ S α` for
`α ∈ [-1, 1]`. -/
theorem charFun_interpolatedPair (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) (t s : EuclideanSpace ℝ ι) :
    charFun (interpolatedPairLaw μ S α) (sumEquivProd.symm (t, s)) =
      Complex.exp ((⟪t + s, μ⟫_ℝ : ℂ) * I -
        ((⟪S.toEuclideanLin t, t⟫_ℝ + 2 * α * ⟪S.toEuclideanLin t, s⟫_ℝ +
          ⟪S.toEuclideanLin s, s⟫_ℝ : ℝ) : ℂ) / 2) :=
  charFun_gaussianInterpLaw μ hS hα t s

/-- At `α = 0`, the joint characteristic function factors as `φ_X(t) * φ_X(s)`. -/
theorem charFun_interpolatedPair_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t s : EuclideanSpace ℝ ι) :
    charFun (interpolatedPairLaw μ S 0) (sumEquivProd.symm (t, s)) =
      charFun (multivariateGaussian μ S) t * charFun (multivariateGaussian μ S) s :=
  charFun_gaussianInterpLaw_zero μ hS t s

/-- At `α = 1`, the joint characteristic function equals `φ_X(t + s)`. -/
theorem charFun_interpolatedPair_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t s : EuclideanSpace ℝ ι) :
    charFun (interpolatedPairLaw μ S 1) (sumEquivProd.symm (t, s)) =
      charFun (multivariateGaussian μ S) (t + s) :=
  charFun_gaussianInterpLaw_one μ hS t s

/-- For centered Gaussians (`μ = 0`) and `α ∈ [0, 1]`, the characteristic function interpolates
exponentially as `φ_α(t, s) = φ_1(t, s)^α * φ_0(t, s)^(1 - α)`. -/
theorem charFun_interpolatedPair_zero_mean_cpow {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (t s : EuclideanSpace ℝ ι) :
    charFun (interpolatedPairLaw 0 S α) (sumEquivProd.symm (t, s)) =
      charFun (interpolatedPairLaw 0 S 1) (sumEquivProd.symm (t, s)) ^ (α : ℂ) *
        charFun (interpolatedPairLaw 0 S 0) (sumEquivProd.symm (t, s)) ^ ((1 - α : ℝ) : ℂ) :=
  charFun_gaussianInterpLaw_zero_mean_cpow hS hα t s

/-- Derivative of `α ↦ φ_α(t, s)` on `(-1, 1)`:
`(d/dα) φ_α(t, s) = -⟪S t, s⟫_ℝ * φ_α(t, s)`. -/
theorem hasDerivAt_charFun_interpolatedPair (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) (t s : EuclideanSpace ℝ ι) :
    HasDerivAt (fun β ↦ charFun (interpolatedPairLaw μ S β) (sumEquivProd.symm (t, s)))
      (-((⟪S.toEuclideanLin t, s⟫_ℝ : ℂ)) *
        charFun (interpolatedPairLaw μ S α) (sumEquivProd.symm (t, s))) α :=
  hasDerivAt_charFun_gaussianInterpLaw μ hS hα t s

/-- Endpoint characteristic-function difference expressed as an integral over `α ∈ [0, 1]`. -/
theorem charFun_interpolatedPair_diff_eq_integral (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t s : EuclideanSpace ℝ ι) :
    charFun (interpolatedPairLaw μ S 1) (sumEquivProd.symm (t, s)) -
      charFun (interpolatedPairLaw μ S 0) (sumEquivProd.symm (t, s)) =
      ∫ α in (0 : ℝ)..1,
        (-((⟪S.toEuclideanLin t, s⟫_ℝ : ℂ)) *
          charFun (interpolatedPairLaw μ S α) (sumEquivProd.symm (t, s))) :=
  charFun_gaussianInterpLaw_one_sub_zero μ hS t s

/-- Characteristic-function derivative identity evaluated on complex exponential characters
`x ↦ exp(i ⟪t, x⟫_ℝ)` and `y ↦ exp(i ⟪s, y⟫_ℝ)`:
`∫ z, ⟪S (i exp(i ⟪t, z₁⟫) t), i exp(i ⟪s, z₂⟫) s⟫_ℂ d(interpolatedPairLaw μ S α) =
 -⟪S t, s⟫_ℝ * φ_α(t, s)`. -/
theorem integral_inner_character_interpolatedPair (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    {α : ℝ} (t s : EuclideanSpace ℝ ι) :
    (∫ z : EuclideanSpace ℝ (ι ⊕ ι),
      -((⟪S.toEuclideanLin t, s⟫_ℝ : ℂ)) *
        Complex.exp (((⟪t, (sumEquivProd z).1⟫_ℝ + ⟪s, (sumEquivProd z).2⟫_ℝ : ℝ) : ℂ) * I)
      ∂interpolatedPairLaw μ S α) =
      -((⟪S.toEuclideanLin t, s⟫_ℝ : ℂ)) *
        charFun (interpolatedPairLaw μ S α) (sumEquivProd.symm (t, s)) := by
  have hdef : charFun (interpolatedPairLaw μ S α) (sumEquivProd.symm (t, s)) =
      ∫ z : EuclideanSpace ℝ (ι ⊕ ι),
        Complex.exp (((⟪t, (sumEquivProd z).1⟫_ℝ + ⟪s, (sumEquivProd z).2⟫_ℝ : ℝ) : ℂ) * I)
        ∂interpolatedPairLaw μ S α := by
    rw [interpolatedPairLaw_def, charFun_apply]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    congr 2
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp [PiLp.inner_apply, mul_comm]
  rw [integral_const_mul, ← hdef]

/-- Covariance identity for finite complex trigonometric polynomials
`P(x) = ∑ j ∈ J, a j * exp(i ⟪t j, x⟫_ℝ)` and `Q(x) = ∑ k ∈ K, b k * exp(i ⟪s k, x⟫_ℝ)` obtained
by finite bilinearity from the character identity. -/
theorem trigPoly_covariance_interpolation {J K : Type*} [Fintype J] [Fintype K]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (a : J → ℂ) (t : J → EuclideanSpace ℝ ι)
    (b : K → ℂ) (s : K → EuclideanSpace ℝ ι) :
    ∑ j : J, ∑ k : K, a j * b k *
      (charFun (interpolatedPairLaw μ S 1) (sumEquivProd.symm (t j, s k)) -
        charFun (interpolatedPairLaw μ S 0) (sumEquivProd.symm (t j, s k))) =
      ∑ j : J, ∑ k : K, a j * b k *
        ∫ α in (0 : ℝ)..1,
          (-((⟪S.toEuclideanLin (t j), s k⟫_ℝ : ℂ)) *
            charFun (interpolatedPairLaw μ S α) (sumEquivProd.symm (t j, s k))) := by
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [charFun_interpolatedPair_diff_eq_integral μ hS (t j) (s k)]

/-- **Multivariate Gaussian covariance representation (differentiable bounded-gradient case)**:
for `X ~ N(μ, Σ)` with `S.PosSemidef` and everywhere differentiable `f, g : EuclideanSpace ℝ ι → ℝ`
whose gradients are uniformly bounded,
`E[f(X) g(X)] - E[f(X)] E[g(X)] = ∫ α in 0..1, E[⟪S (∇f(X_α)), ∇g(Y_α)⟫_ℝ]`. -/
theorem covariance_representation_of_differentiable (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfb : ∃ M : ℝ, ∀ x, ‖gradient f x‖ ≤ M) (hgb : ∃ M : ℝ, ∀ x, ‖gradient g x‖ ≤ M) :
    ∫ x, f x * g x ∂multivariateGaussian μ S -
      (∫ x, f x ∂multivariateGaussian μ S) * (∫ x, g x ∂multivariateGaussian μ S) =
      ∫ α in (0 : ℝ)..1,
        ∫ p : EuclideanSpace ℝ (ι ⊕ ι),
          ⟪S.toEuclideanLin (gradient f (sumEquivProd p).1),
            gradient g (sumEquivProd p).2⟫_ℝ ∂interpolatedPairLaw μ S α :=
  covariance_multivariateGaussian_eq_integral_inner_gradient μ hS hf hg hfb hgb

/-- **Multivariate Gaussian covariance representation (positive-definite Lipschitz case)**:
when `S.PosDef`, the covariance representation holds for all Lipschitz functions
`f, g : EuclideanSpace ℝ ι → ℝ` using their Rademacher almost-everywhere gradients. -/
theorem covariance_representation_of_posDef_lipschitz (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {Kf Kg : ℝ≥0} {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    ∫ x, f x * g x ∂multivariateGaussian μ S -
      (∫ x, f x ∂multivariateGaussian μ S) * (∫ x, g x ∂multivariateGaussian μ S) =
      ∫ α in (0 : ℝ)..1,
        ∫ p : EuclideanSpace ℝ (ι ⊕ ι),
          ⟪S.toEuclideanLin (gradient f (sumEquivProd p).1),
            gradient g (sumEquivProd p).2⟫_ℝ ∂interpolatedPairLaw μ S α :=
  covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef μ hS hf hg

/-- For independent standard Gaussians `(X, Y)` and `t ≥ 0`, the Ornstein–Uhlenbeck pair
`(X, e^{-t} X + √(1 - e^{-2t}) Y)` has joint law `interpolatedPairLaw 0 1 (e^{-t})`. -/
theorem ouCoupling_hasLaw_interpolatedPair {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).map
      (fun p ↦ sumEquivProd.symm
        (p.1, Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2)) =
      interpolatedPairLaw (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) (Real.exp (-t)) :=
  map_ouCoupling_stdGaussian ht

end CovarianceInterpolation

section OrnsteinUhlenbeck

variable {ι : Type*} [Fintype ι]

/-- Gradient commutation along the Ornstein–Uhlenbeck semigroup `P_t = stdGaussianMehler t`:
for differentiable `g` with uniformly bounded gradient and `t : ℝ`,
`∇(P_t g)(x) = e^{-t} • (P_t (∇g))(x)`. -/
theorem gradient_ouSemigroup {g : EuclideanSpace ℝ ι → ℝ} (hg : Differentiable ℝ g)
    (hgb : ∃ M : ℝ, ∀ x, ‖gradient g x‖ ≤ M) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    gradient (stdGaussianMehler t g) x =
      Real.exp (-t) • ∫ y, gradient g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
        ∂stdGaussian (EuclideanSpace ℝ ι) :=
  gradient_stdGaussianMehler hg hgb t x

private lemma lipschitzWith_of_differentiable_norm_gradient_le
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {M : ℝ} (hM : ∀ x, ‖gradient f x‖ ≤ M) :
    LipschitzWith (Real.toNNReal (max M 0)) f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_max_right M 0)]
    have hfderiv (z : EuclideanSpace ℝ ι) : ‖fderiv ℝ f z‖ ≤ max M 0 := by
      have hz := hM z
      rw [gradient, LinearIsometryEquiv.norm_map] at hz
      exact hz.trans (le_max_left M 0)
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z) (fun z _ ↦ hfderiv z)
        convex_univ (mem_univ y) (mem_univ x)

/-- Ornstein–Uhlenbeck semigroup covariance representation on standard Gaussian space (with
`e^{-t}` factored outside the gradient):
`E[f g] - E[f] E[g] = ∫ t in 0..∞, e^{-t} E[⟪∇f, P_t (∇g)⟫_ℝ]`. -/
theorem covariance_stdGaussian_eq_integral_ou_grad {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfb : ∃ M : ℝ, ∀ x, ‖gradient f x‖ ≤ M) (hgb : ∃ M : ℝ, ∀ x, ‖gradient g x‖ ≤ M) :
    ∫ x, f x * g x ∂stdGaussian (EuclideanSpace ℝ ι) -
      (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) *
        (∫ x, g x ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
        ∫ x, ⟪gradient f x,
          ∫ y, gradient g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
            ∂stdGaussian (EuclideanSpace ℝ ι)⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  obtain ⟨Mf, hMf⟩ := hfb
  obtain ⟨Mg, hMg⟩ := hgb
  exact covariance_stdGaussian_eq_integral_exp_neg_stdGaussianMehler
    (lipschitzWith_of_differentiable_norm_gradient_le hf hMf)
    (lipschitzWith_of_differentiable_norm_gradient_le hg hMg)

/-- Ornstein–Uhlenbeck semigroup covariance representation on standard Gaussian space (in terms of
`∇(P_t g)`):
`E[f g] - E[f] E[g] = ∫ t in 0..∞, E[⟪∇f, ∇(P_t g)⟫_ℝ]`. -/
theorem covariance_stdGaussian_eq_integral_grad_ou {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfb : ∃ M : ℝ, ∀ x, ‖gradient f x‖ ≤ M) (hgb : ∃ M : ℝ, ∀ x, ‖gradient g x‖ ≤ M) :
    ∫ x, f x * g x ∂stdGaussian (EuclideanSpace ℝ ι) -
      (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) *
        (∫ x, g x ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ t in Ioi (0 : ℝ),
        ∫ x, ⟪gradient f x, gradient (stdGaussianMehler t g) x⟫_ℝ
          ∂stdGaussian (EuclideanSpace ℝ ι) := by
  obtain ⟨Mf, hMf⟩ := hfb
  exact covariance_stdGaussian_eq_integral_stdGaussianMehler
    (lipschitzWith_of_differentiable_norm_gradient_le hf hMf) hg hgb

end OrnsteinUhlenbeck

end Papers.arxiv_2410_06937
