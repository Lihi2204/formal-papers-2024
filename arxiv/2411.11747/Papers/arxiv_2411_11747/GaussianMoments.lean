module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Starnes, Guannan Zhang, Viktor
   Reshniak, Clayton Webster, "Anisotropic Gaussian Smoothing for Gradient-based Optimization",
   arXiv:2411.11747, https://arxiv.org/abs/2411.11747. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.OddMoments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Anisotropic Gaussian Smoothing Definitions, Measure Bridges, and Moments

Core definitions, change-of-variables identities, and standard Gaussian moment bounds for
anisotropic Gaussian smoothing on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2411_11747.gaussianSmooth`, `Papers.arxiv_2411_11747.gaussianKernel`,
  `Papers.arxiv_2411_11747.gaussianSmoothCov`: `S`-Gaussian smoothing of `f` and its
  covariance-kernel convolution representation.
* `Papers.arxiv_2411_11747.gaussianSmoothGrad`,
  `Papers.arxiv_2411_11747.gaussianSmoothZeroOrderGrad`: first-order and zero-order integral
  formulas for `∇ f_S x`.
* `Papers.arxiv_2411_11747.gaussianWeightMeasure`,
  `Papers.arxiv_2411_11747.map_invSqrtTwo_stdGaussian`,
  `Papers.arxiv_2411_11747.stdGaussian_eq_multivariateGaussian_one`,
  `Papers.arxiv_2411_11747.norm_inv_toEuclideanLin_sq`,
  `Papers.arxiv_2411_11747.map_affine_gaussianWeightMeasure`,
  `Papers.arxiv_2411_11747.gaussianSmooth_eq_integral_stdGaussian`,
  `Papers.arxiv_2411_11747.gaussianSmooth_eq_integral_multivariateGaussian`,
  `Papers.arxiv_2411_11747.gaussianSmooth_eq_gaussianSmoothCov`: probabilistic and kernel
  representations of `f_S` and measure-bridge identities.
* `Papers.arxiv_2411_11747.gaussianWeight_integral`,
  `Papers.arxiv_2411_11747.gaussianWeight_integral_mul_neg`,
  `Papers.arxiv_2411_11747.gaussianWeight_integral_smul_id`,
  `Papers.arxiv_2411_11747.gaussianWeight_integral_norm_sq`,
  `Papers.arxiv_2411_11747.gaussianWeight_integral_norm_le`,
  `Papers.arxiv_2411_11747.gaussianWeight_integral_norm_cube_le`,
  `Papers.arxiv_2411_11747.gaussianWeight_integral_inner_sq`,
  `Papers.arxiv_2411_11747.integrable_mul_exp_neg_norm_sq_of_gaussianWeight`,
  `Papers.arxiv_2411_11747.integrable_gaussianWeight_of_mul_exp_neg_norm_sq`,
  `Papers.arxiv_2411_11747.integrable_norm_sq_gaussianWeightMeasure`,
  `Papers.arxiv_2411_11747.integrable_norm_pow_four_pi_gaussianReal`: exact Gaussian weight
  moments and integrability equivalences.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`):

* `\eqref{eqn:definition_of_fsigma}`: `gaussianSmooth`.
* `\eqref{eqn:change_of_variables}`: `gaussianKernel`, `gaussianSmoothCov`,
  `gaussianSmooth_eq_gaussianSmoothCov`.
* `\eqref{eqn:gradient_equation}`: `gaussianSmoothZeroOrderGrad`.
* Appendix A (`app:background_results`): change-of-variables derivation and Gaussian moment bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

/-! ### Core Definitions -/
section Definitions

variable {d : ℕ}

/-- The `S`-Gaussian smoothed version of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `x`:
`π^(-d/2) * ∫ u, f (x + S u) * exp (-‖u‖ ^ 2)`. -/
def gaussianSmooth (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
    ∫ u : EuclideanSpace ℝ (Fin d), f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)

/-- Definitional equation for `gaussianSmooth`. -/
theorem gaussianSmooth_def (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S f x = (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin d), f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2) := rfl

/-- The anisotropic Gaussian smoothing kernel
`(π^(d/2) * |det S|)⁻¹ * exp (-⟪x, (S ^ 2)⁻¹ x⟫)`. -/
def gaussianKernel (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Real.pi : ℝ) ^ ((d : ℝ) / 2) * |S.det|)⁻¹ *
    Real.exp (-⟪x, (S ^ 2)⁻¹.toEuclideanLin x⟫)

/-- Definitional equation for `gaussianKernel`. -/
theorem gaussianKernel_def (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel S x =
      ((Real.pi : ℝ) ^ ((d : ℝ) / 2) * |S.det|)⁻¹ *
        Real.exp (-⟪x, (S ^ 2)⁻¹.toEuclideanLin x⟫) := rfl

/-- Measurability of `gaussianKernel S`. -/
@[fun_prop]
theorem measurable_gaussianKernel (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (gaussianKernel S) := by
  unfold gaussianKernel
  fun_prop

/-- The convolution representation of `S`-Gaussian smoothing:
`∫ v, f v * gaussianKernel S (v - x)`. -/
def gaussianSmoothCov (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), f v * gaussianKernel S (v - x)

/-- Definitional equation for `gaussianSmoothCov`. -/
theorem gaussianSmoothCov_def (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothCov S f x =
      ∫ v : EuclideanSpace ℝ (Fin d), f v * gaussianKernel S (v - x) := rfl

/-- The smoothed gradient field obtained by differentiating under the integral sign:
`π^(-d/2) • ∫ u, exp (-‖u‖ ^ 2) • gradf (x + S u)`. -/
def gaussianSmoothGrad (S : Matrix (Fin d) (Fin d) ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.pi : ℝ) ^ (-(d : ℝ) / 2) •
    ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • gradf (x + S.toEuclideanLin u)

/-- Definitional equation for `gaussianSmoothGrad`. -/
theorem gaussianSmoothGrad_def (S : Matrix (Fin d) (Fin d) ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothGrad S gradf x = (Real.pi : ℝ) ^ (-(d : ℝ) / 2) •
      ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • gradf (x + S.toEuclideanLin u) :=
  rfl

/-- The zero-order integral formula for the gradient of `gaussianSmooth S f`:
`2 * π^(-d/2) • S⁻¹ (∫ u, (f (x + S u) * exp (-‖u‖ ^ 2)) • u)`. -/
def gaussianSmoothZeroOrderGrad (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) •
    S⁻¹.toEuclideanLin
      (∫ u : EuclideanSpace ℝ (Fin d), (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u)

/-- Definitional equation for `gaussianSmoothZeroOrderGrad`. -/
theorem gaussianSmoothZeroOrderGrad_def (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothZeroOrderGrad S f x = ((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) •
      S⁻¹.toEuclideanLin
        (∫ u : EuclideanSpace ℝ (Fin d),
          (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) := rfl

end Definitions

/-! ### Measure Bridges and Change of Variables -/

section MeasureBridges

variable {d : ℕ}

private def invSqrtTwoScaleMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (Real.sqrt 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)

private lemma det_invSqrtTwoScaleMatrix (d : ℕ) :
    (invSqrtTwoScaleMatrix d).det = ((Real.sqrt 2)⁻¹) ^ d := by
  simp [invSqrtTwoScaleMatrix]

private lemma det_invSqrtTwoScaleMatrix_ne_zero (d : ℕ) :
    (invSqrtTwoScaleMatrix d).det ≠ 0 := by
  rw [det_invSqrtTwoScaleMatrix]
  positivity

private lemma invSqrtTwoScaleMatrix_mul_sqrtTwo (d : ℕ) :
    invSqrtTwoScaleMatrix d * (Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [invSqrtTwoScaleMatrix, hij, Matrix.one_apply]

private lemma inv_invSqrtTwoScaleMatrix (d : ℕ) :
    (invSqrtTwoScaleMatrix d)⁻¹ = Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.inv_eq_right_inv (invSqrtTwoScaleMatrix_mul_sqrtTwo d)

/-- Pushforward of `stdGaussian` under `(√2)⁻¹ • ·` has the Gaussian weight density. -/
theorem map_invSqrtTwo_stdGaussian (d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt 2)⁻¹ • z) =
      volume.withDensity fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2)) := by
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (invSqrtTwoScaleMatrix d).toEuclideanCLE (det_invSqrtTwoScaleMatrix_ne_zero d)
  have hA_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt 2)⁻¹ • z) =
      fun z ↦ (0 : EuclideanSpace ℝ (Fin d)) + A z := by
    ext z i
    simp [A, invSqrtTwoScaleMatrix]
  rw [TauCeti.Probability.stdGaussian_eq_withDensity, hA_eq, Measure.map_affine_withDensity,
    Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hdet_eq : |(invSqrtTwoScaleMatrix d).det⁻¹| = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [det_invSqrtTwoScaleMatrix, inv_pow, inv_inv, abs_of_nonneg (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1
    ring
  have hsymm : A.symm (u - 0) = Real.sqrt 2 • u := by
    ext i
    simp [A, inv_invSqrtTwoScaleMatrix]
  have hnorm : -‖A.symm (u - 0)‖ ^ 2 / 2 = -‖u‖ ^ 2 := by
    rw [hsymm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt zero_le_two]
    ring
  have hcoeff : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) =
      (Real.pi : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [Fintype.card_fin, Real.mul_rpow zero_le_two Real.pi_pos.le, ← mul_assoc,
      ← Real.rpow_add two_pos]
    have hexp : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity), hdet_eq, hnorm, ← mul_assoc, hcoeff]

/-- Probability measure on `EuclideanSpace ℝ (Fin d)` with Lebesgue density
`u ↦ π^(-d/2) * exp (-‖u‖ ^ 2)`. -/
def gaussianWeightMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun u : EuclideanSpace ℝ (Fin d) ↦
    ENNReal.ofReal ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2))

/-- Definitional equation for `gaussianWeightMeasure`. -/
theorem gaussianWeightMeasure_def (d : ℕ) :
    gaussianWeightMeasure d = volume.withDensity fun u : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2)) := rfl

instance instIsProbabilityMeasureGaussianWeightMeasure (d : ℕ) :
    IsProbabilityMeasure (gaussianWeightMeasure d) := by
  rw [gaussianWeightMeasure_def, ← map_invSqrtTwo_stdGaussian d]
  infer_instance

/-- Integral against `gaussianWeightMeasure d` equals `π^(-d/2) • ∫ u, exp (-‖u‖ ^ 2) • g u`. -/
theorem integral_gaussianWeightMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ u : EuclideanSpace ℝ (Fin d), g u ∂(gaussianWeightMeasure d) =
      (Real.pi : ℝ) ^ (-(d : ℝ) / 2) •
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • g u := by
  rw [gaussianWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2))).toReal • g u) =
      fun u ↦ (Real.pi : ℝ) ^ (-(d : ℝ) / 2) • (Real.exp (-‖u‖ ^ 2) • g u) := by
    ext u
    rw [ENNReal.toReal_ofReal (by positivity), smul_smul]
  rw [hcongr, integral_smul]

/-- Bridge between `gaussianWeightMeasure d` and `stdGaussian (EuclideanSpace ℝ (Fin d))` via
rescaling by `(√2)⁻¹`. -/
theorem integral_gaussianWeightMeasure_eq_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin d) → F} (hg : AEStronglyMeasurable g volume) :
    ∫ u : EuclideanSpace ℝ (Fin d), g u ∂(gaussianWeightMeasure d) =
      ∫ z : EuclideanSpace ℝ (Fin d), g ((Real.sqrt 2)⁻¹ • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hmap : gaussianWeightMeasure d =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt 2)⁻¹ • z) := (map_invSqrtTwo_stdGaussian d).symm
  have hae : AEStronglyMeasurable g
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt 2)⁻¹ • z)) := by
    rw [← hmap]
    exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [hmap, integral_map (by fun_prop) hae]

/-- Expresses `gaussianSmooth S f x` as the expectation of `f (x + S u)` under
`gaussianWeightMeasure d`. -/
theorem gaussianSmooth_eq_integral_gaussianWeightMeasure (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S f x =
      ∫ u : EuclideanSpace ℝ (Fin d), f (x + S.toEuclideanLin u) ∂(gaussianWeightMeasure d) := by
  rw [gaussianSmooth_def, integral_gaussianWeightMeasure, smul_eq_mul]
  refine congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·) (integral_congr_ae (.of_forall fun u ↦ ?_))
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Bridge between `gaussianSmooth` and the standard normal distribution `stdGaussian`. -/
theorem gaussianSmooth_eq_integral_stdGaussian (S : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S f x =
      ∫ z : EuclideanSpace ℝ (Fin d),
        f (x + (Real.sqrt 2)⁻¹ • S.toEuclideanLin z)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [gaussianSmooth_eq_integral_gaussianWeightMeasure]
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u)) volume :=
    (hf.comp (by fun_prop)).aestronglyMeasurable
  rw [integral_gaussianWeightMeasure_eq_stdGaussian hmeas]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [map_smul]

/-- Standard Gaussian on `EuclideanSpace ℝ (Fin d)` equals `multivariateGaussian 0 1`. -/
theorem stdGaussian_eq_multivariateGaussian_one (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt
      (1 : Matrix (Fin d) (Fin d) ℝ),
    CFC.sqrt_one, map_one]
  exact Measure.map_id.symm

/-- Quadratic form identity `‖S⁻¹ v‖ ^ 2 = ⟪v, (S ^ 2)⁻¹ v⟫` for symmetric `S`. -/
theorem norm_inv_toEuclideanLin_sq {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (v : EuclideanSpace ℝ (Fin d)) :
    ‖S⁻¹.toEuclideanLin v‖ ^ 2 = ⟪v, (S ^ 2)⁻¹.toEuclideanLin v⟫ := by
  have hSinv_symm : (S⁻¹).conjTranspose = S⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hSsymm.eq]
  have hSinv_mul : S⁻¹ * S⁻¹ = (S ^ 2)⁻¹ := by
    rw [sq, Matrix.mul_inv_rev]
  have hid : ‖S⁻¹.toEuclideanLin v‖ ^ 2 =
      ⟪S⁻¹.toEuclideanLin v,
        (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (S⁻¹.toEuclideanLin v)⟫ := by
    simp
  rw [hid, Matrix.inner_toEuclideanLin_toEuclideanLin S⁻¹ (1 : Matrix (Fin d) (Fin d) ℝ) v,
    mul_one, hSinv_symm, hSinv_mul]

/-- Bridge between `gaussianSmooth` and `multivariateGaussian 0 ((1 / 2) • (S * Sᵀ))`. -/
theorem gaussianSmooth_eq_integral_multivariateGaussian (S : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S f x =
      ∫ y : EuclideanSpace ℝ (Fin d), f (x + y)
        ∂(multivariateGaussian 0 ((1 / 2 : ℝ) • (S * S.transpose))) := by
  rw [gaussianSmooth_eq_integral_stdGaussian S hf x]
  have hstd := stdGaussian_eq_multivariateGaussian_one d
  let L : Matrix (Fin d) (Fin d) ℝ := (Real.sqrt 2)⁻¹ • S
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ L.toEuclideanLin z + 0) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) ((1 / 2 : ℝ) • (S * S.transpose)) := by
    rw [hstd, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0]
    simp only [map_zero, add_zero, mul_one]
    congr 1
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt zero_le_two, one_div]
  have hae : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ f (x + y))
      (multivariateGaussian 0 ((1 / 2 : ℝ) • (S * S.transpose))) :=
    (hf.comp (by fun_prop)).aestronglyMeasurable
  rw [← hmap, integral_map (by fun_prop) (hmap ▸ hae)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hLz : L.toEuclideanLin z = (Real.sqrt 2)⁻¹ • S.toEuclideanLin z := by
    ext i
    simp [L, Matrix.toLpLin_apply]
  rw [add_zero, hLz]

/-- Pushforward of `gaussianWeightMeasure d` under `u ↦ x + S u`. -/
theorem map_affine_gaussianWeightMeasure {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    (gaussianWeightMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦
        x + S.toEuclideanCLE hSdet u) =
      volume.withDensity fun v : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussianKernel S (v - x)) := by
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := S.toEuclideanCLE hSdet
  rw [gaussianWeightMeasure_def, Measure.map_affine_withDensity, Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  have hsymm : A.symm (v - x) = S⁻¹.toEuclideanLin (v - x) := by simp [A]
  have hquad : ‖A.symm (v - x)‖ ^ 2 = ⟪v - x, (S ^ 2)⁻¹.toEuclideanLin (v - x)⟫ := by
    rw [hsymm, norm_inv_toEuclideanLin_sq hSsymm (v - x)]
  have hcoeff : |S.det⁻¹| * (Real.pi : ℝ) ^ (-(d : ℝ) / 2) =
      ((Real.pi : ℝ) ^ ((d : ℝ) / 2) * |S.det|)⁻¹ := by
    rw [abs_inv, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg Real.pi_pos.le, mul_comm, mul_inv]
  rw [← ENNReal.ofReal_mul (by positivity), hquad, ← mul_assoc, hcoeff]
  rfl

/-- Change-of-variables identity: when `S` is symmetric and invertible and `f` is Lebesgue
almost-everywhere strongly measurable, `gaussianSmooth S f x = gaussianSmoothCov S f x`. -/
theorem gaussianSmooth_eq_gaussianSmoothCov {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S f x = gaussianSmoothCov S f x := by
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := S.toEuclideanCLE hSdet
  have hmap := map_affine_gaussianWeightMeasure hSsymm hSdet x
  have hae : AEStronglyMeasurable f
      ((gaussianWeightMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ x + A u)) := by
    rw [hmap]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [gaussianSmooth_eq_integral_gaussianWeightMeasure,
    show (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + S.toEuclideanLin u)) =
      fun u ↦ f (x + A u) from funext fun u ↦ by simp [A],
    ← integral_map (by fun_prop) hae, hmap,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    gaussianSmoothCov_def]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  have hk_nn : 0 ≤ gaussianKernel S (v - x) := by
    rw [gaussianKernel_def]
    positivity
  rw [ENNReal.toReal_ofReal hk_nn, smul_eq_mul, mul_comm]

end MeasureBridges

/-! ### Gaussian Moments -/

section GaussianMoments

variable {d : ℕ}

/-- Total integral of the Gaussian weight: `∫ u, exp (-‖u‖ ^ 2) = π^(d/2)`. -/
theorem gaussianWeight_integral (d : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) = (Real.pi : ℝ) ^ ((d : ℝ) / 2) := by
  have h1 := integral_gaussianWeightMeasure (d := d) (fun _ ↦ (1 : ℝ))
  rw [integral_const, probReal_univ, one_smul] at h1
  simp only [smul_eq_mul, mul_one] at h1
  calc ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2)
      = (Real.pi : ℝ) ^ ((d : ℝ) / 2) * ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
          ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2)) := by
        rw [← mul_assoc, ← Real.rpow_add Real.pi_pos,
          show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    _ = (Real.pi : ℝ) ^ ((d : ℝ) / 2) := by rw [← h1, mul_one]

/-- Smoothing a constant function leaves it unchanged, even for singular `S`. -/
@[simp]
theorem gaussianSmooth_const (S : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S (fun _ ↦ c) x = c := by
  rw [gaussianSmooth_def, integral_const_mul, gaussianWeight_integral, ← mul_assoc, mul_comm _ c,
    mul_assoc, ← Real.rpow_add Real.pi_pos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, mul_one]

/-- Smoothing with the zero matrix returns the unsmoothed value. -/
@[simp]
theorem gaussianSmooth_zero_matrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth (0 : Matrix (Fin d) (Fin d) ℝ) f x = f x := by
  rw [gaussianSmooth_def]
  simp_rw [show ∀ u : EuclideanSpace ℝ (Fin d),
      x + (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = x from fun u ↦ by simp]
  exact gaussianSmooth_const (0 : Matrix (Fin d) (Fin d) ℝ) (f x) x

/-- Smoothing a constant gradient field leaves it unchanged. -/
@[simp]
theorem gaussianSmoothGrad_zero_matrix
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothGrad (0 : Matrix (Fin d) (Fin d) ℝ) gradf x = gradf x := by
  rw [gaussianSmoothGrad_def]
  simp_rw [show ∀ u : EuclideanSpace ℝ (Fin d),
      x + (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = x from fun u ↦ by simp]
  rw [integral_smul_const, gaussianWeight_integral, smul_smul, ← Real.rpow_add Real.pi_pos,
    show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]

/-- Reflection invariance of the Gaussian-weighted Bochner integral:
`∫ u, exp (-‖u‖ ^ 2) • g (-u) = ∫ u, exp (-‖u‖ ^ 2) • g u`. -/
theorem gaussianWeight_integral_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • g (-u) =
      ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • g u := by
  let negIso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.neg ℝ
  have hmp : MeasurePreserving negIso.toMeasurableEquiv volume volume :=
    negIso.measurePreserving
  have hcomp := hmp.integral_comp'
    (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2) • g u)
  refine (integral_congr_ae (.of_forall fun u ↦ ?_)).trans hcomp
  change Real.exp (-‖u‖ ^ 2) • g (-u) = Real.exp (-‖-u‖ ^ 2) • g (-u)
  rw [norm_neg]

/-- Reflection invariance of the real-valued Gaussian-weighted integral. -/
theorem gaussianWeight_integral_mul_neg (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin d), g (-u) * Real.exp (-‖u‖ ^ 2) =
      ∫ u : EuclideanSpace ℝ (Fin d), g u * Real.exp (-‖u‖ ^ 2) := by
  simpa only [smul_eq_mul, mul_comm] using gaussianWeight_integral_neg g

/-- First vector moment of the Gaussian weight vanishes:
`∫ u, exp (-‖u‖ ^ 2) • u = 0`. -/
theorem gaussianWeight_integral_smul_id (d : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • u = 0 := by
  have hsymm := gaussianWeight_integral_neg (d := d) (fun u ↦ u)
  simp only [smul_neg, integral_neg] at hsymm
  have h2 : (2 : ℝ) • (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • u) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 hsymm.symm
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Directional second moment under `stdGaussian`: `∫ z, ⟪w, z⟫ ^ 2 ∂(stdGaussian _) = ‖w‖ ^ 2`. -/
private lemma integral_inner_sq_stdGaussian (w : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪w, z⟫ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ‖w‖ ^ 2 := by
  rw [stdGaussian_eq_multivariateGaussian_one d]
  set μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  set X : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ⟪w, z⟫
  have hX_memLp : MemLp X 2 μ :=
    IsGaussian.memLp_dual μ (innerSL ℝ w) 2 ENNReal.ofNat_ne_top
  have hX_mean : ∫ z, X z ∂μ = 0 := by
    simpa [X, μ, integral_id_multivariateGaussian] using
      (innerSL ℝ w).integral_comp_comm (IsGaussian.integrable_id (μ := μ))
  have hcov_eq : cov[X, X; μ] = ∫ z, X z ^ 2 ∂μ := by
    rw [covariance_self hX_memLp.aemeasurable, variance_eq_sub hX_memLp, hX_mean]
    simp
  have hcov_mat := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one
    (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) w w
  have hX_one : (fun z ↦ ⟪w, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin z⟫) = X := by
    ext z; simp [X]
  rw [hX_one, hcov_eq] at hcov_mat
  rw [hcov_mat, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Directional second moment under the Gaussian weight:
`π^(-d/2) * ∫ u, ⟪w, u⟫ ^ 2 * exp (-‖u‖ ^ 2) = ‖w‖ ^ 2 / 2`. -/
theorem gaussianWeight_integral_inner_sq (w : EuclideanSpace ℝ (Fin d)) :
    (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
        ∫ u : EuclideanSpace ℝ (Fin d), ⟪w, u⟫ ^ 2 * Real.exp (-‖u‖ ^ 2) =
      ‖w‖ ^ 2 / 2 := by
  have hbridge := integral_gaussianWeightMeasure_eq_stdGaussian (d := d)
    (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪w, u⟫ ^ 2) (by fun_prop)
  rw [integral_gaussianWeightMeasure, smul_eq_mul] at hbridge
  have hcongr1 : (∫ u : EuclideanSpace ℝ (Fin d), ⟪w, u⟫ ^ 2 * Real.exp (-‖u‖ ^ 2)) =
      ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • ⟪w, u⟫ ^ 2 :=
    integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm])
  have hcongr2 : (∫ z : EuclideanSpace ℝ (Fin d), ⟪w, (Real.sqrt 2)⁻¹ • z⟫ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (2 : ℝ)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d), ⟪w, z⟫ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [real_inner_smul_right, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
  rw [hcongr1, hbridge, hcongr2, integral_inner_sq_stdGaussian]
  ring

/-- Integrability under `gaussianWeightMeasure d` implies Lebesgue integrability weighted by
`exp (-‖u‖ ^ 2)`. -/
theorem integrable_mul_exp_neg_norm_sq_of_gaussianWeight {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g (gaussianWeightMeasure d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ g u * Real.exp (-‖u‖ ^ 2)) volume := by
  rw [gaussianWeightMeasure_def,
    integrable_withDensity_iff (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg
  refine (hg.const_mul ((Real.pi : ℝ) ^ (-(d : ℝ) / 2))⁻¹).congr (.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp [show (Real.pi : ℝ) ^ (-(d : ℝ) / 2) ≠ 0 by positivity]

/-- Lebesgue integrability weighted by `exp (-‖u‖ ^ 2)` implies integrability under
`gaussianWeightMeasure d`. -/
theorem integrable_gaussianWeight_of_mul_exp_neg_norm_sq {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ g u * Real.exp (-‖u‖ ^ 2)) volume) :
    Integrable g (gaussianWeightMeasure d) := by
  rw [gaussianWeightMeasure_def,
    integrable_withDensity_iff (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hg.const_mul ((Real.pi : ℝ) ^ (-(d : ℝ) / 2))).congr (.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Second norm moment under the Gaussian weight:
`π^(-d/2) * ∫ u, ‖u‖ ^ 2 * exp (-‖u‖ ^ 2) = d / 2`. -/
theorem gaussianWeight_integral_norm_sq (d : ℕ) :
    (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
        ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2) =
      (d : ℝ) / 2 := by
  have hint_coord : ∀ i : Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u i) ^ 2) (gaussianWeightMeasure d) := by
    intro i
    rw [gaussianWeightMeasure_def, ← map_invSqrtTwo_stdGaussian d,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    have hsq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      simpa using (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace.proj (𝕜 := ℝ) i) 2 ENNReal.ofNat_ne_top).integrable_norm_pow (by norm_num)
    exact (hsq_int.const_mul (2 : ℝ)⁻¹).congr (.of_forall fun z ↦ by
      simp [mul_pow, Real.sq_sqrt zero_le_two])
  have hint_vol : ∀ i : Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u i) ^ 2 * Real.exp (-‖u‖ ^ 2)) volume :=
    fun i ↦ integrable_mul_exp_neg_norm_sq_of_gaussianWeight (hint_coord i)
  have hnorm_sum : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) =
      fun u ↦ ∑ i : Fin d, (u i) ^ 2 * Real.exp (-‖u‖ ^ 2) := by
    ext u
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sum, integral_finsetSum Finset.univ (fun i _ ↦ hint_vol i), Finset.mul_sum]
  have hterm : ∀ i : Fin d,
      (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
          ∫ u : EuclideanSpace ℝ (Fin d), (u i) ^ 2 * Real.exp (-‖u‖ ^ 2) =
        (1 : ℝ) / 2 := by
    intro i
    have hsingle := gaussianWeight_integral_inner_sq (EuclideanSpace.single i (1 : ℝ))
    rw [show ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 by simp] at hsingle
    exact (congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·)
      (integral_congr_ae (.of_forall fun u ↦ by simp [EuclideanSpace.inner_single_left]))).trans
      hsingle
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Integrability of `u ↦ ‖u‖ ^ 2` against `gaussianWeightMeasure d`. -/
theorem integrable_norm_sq_gaussianWeightMeasure (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) (gaussianWeightMeasure d) := by
  rw [gaussianWeightMeasure_def, ← map_invSqrtTwo_stdGaussian d,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hsq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_two_id).integrable_norm_pow (by norm_num)
  refine (hsq.const_mul (2 : ℝ)⁻¹).congr (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_def]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt zero_le_two]

private lemma sq_integral_norm_le_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hnorm : Integrable (fun u : E ↦ ‖u‖) μ) (hsq : Integrable (fun u : E ↦ ‖u‖ ^ 2) μ) :
    (∫ u : E, ‖u‖ ∂μ) ^ 2 ≤ ∫ u : E, ‖u‖ ^ 2 ∂μ := by
  set m : ℝ := ∫ u : E, ‖u‖ ∂μ
  have hvar_nn : 0 ≤ ∫ u : E, (‖u‖ ^ 2 - 2 * m * ‖u‖ + m ^ 2) ∂μ := by
    refine integral_nonneg_of_ae (.of_forall fun u ↦ ?_)
    simp only [Pi.zero_apply]; nlinarith [sq_nonneg (‖u‖ - m)]
  have hint_eq : (∫ u : E, (‖u‖ ^ 2 - 2 * m * ‖u‖ + m ^ 2) ∂μ) =
      (∫ u : E, ‖u‖ ^ 2 ∂μ) - m ^ 2 := by
    rw [integral_add (f := fun u : E ↦ ‖u‖ ^ 2 - 2 * m * ‖u‖) (g := fun _ : E ↦ m ^ 2)
        (hsq.sub (hnorm.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun u : E ↦ ‖u‖ ^ 2) (g := fun u : E ↦ 2 * m * ‖u‖)
        hsq (hnorm.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ u : E, ‖u‖ ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ u : E, ‖u‖ ^ 2 ∂μ) - m ^ 2
    ring
  linarith

/-- First norm moment bound under the Gaussian weight:
`π^(-d/2) * ∫ u, ‖u‖ * exp (-‖u‖ ^ 2) ≤ √(d / 2)`. -/
theorem gaussianWeight_integral_norm_le (d : ℕ) :
    (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
        ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2) ≤
      Real.sqrt ((d : ℝ) / 2) := by
  have hnorm_sq_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2)
      (gaussianWeightMeasure d) := integrable_norm_sq_gaussianWeightMeasure d
  have hnorm_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖)
      (gaussianWeightMeasure d) := by
    refine ((integrable_const (1 : ℝ)).add hnorm_sq_int).mono' (by fun_prop) (.of_forall fun u ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg u)]
    nlinarith [sq_nonneg (‖u‖ - 1)]
  have hm_sq : (∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ∂(gaussianWeightMeasure d)) ^ 2 ≤
      (d : ℝ) / 2 := by
    have hcs := sq_integral_norm_le_integral_norm_sq hnorm_int hnorm_sq_int
    have hE2 : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 ∂(gaussianWeightMeasure d) =
        (d : ℝ) / 2 := by
      rw [integral_gaussianWeightMeasure, smul_eq_mul]
      exact Eq.trans (congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·)
        (integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm])))
        (gaussianWeight_integral_norm_sq d)
    exact hcs.trans_eq hE2
  have hm_nn : 0 ≤ ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ∂(gaussianWeightMeasure d) :=
    integral_nonneg fun u ↦ norm_nonneg u
  have hm_eq : (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2) =
      ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ∂(gaussianWeightMeasure d) := by
    rw [integral_gaussianWeightMeasure, smul_eq_mul]
    exact congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·)
      (integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm]))
  rw [hm_eq]
  exact (Real.le_sqrt hm_nn (by positivity)).2 hm_sq

private lemma integrable_eval_pow_pi_gaussianReal (d : ℕ) (k : Fin d) (n : ℕ) :
    Integrable (fun y : Fin d → ℝ ↦ y k ^ n)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k
  have hpow : Integrable (fun x : ℝ ↦ x ^ n)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (Function.eval k)) :=
    hmp.map_eq.symm ▸ TauCeti.integrable_pow_gaussianReal 0 1 n
  exact (integrable_map_measure ((continuous_pow n).aestronglyMeasurable) hmp.aemeasurable).1 hpow

private lemma integrable_coord_sq_mul_pi_gaussianReal (d : ℕ) (i j : Fin d) :
    Integrable (fun y : Fin d → ℝ ↦ y i ^ 2 * y j ^ 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  by_cases hij : i = j
  · subst hij
    exact (integrable_eval_pow_pi_gaussianReal d i 4).congr (.of_forall fun y ↦ by
      dsimp only; ring)
  · exact ((iIndepFun_pi (X := fun _ (x : ℝ) ↦ x ^ 2) (fun _ ↦ by fun_prop)).indepFun
      hij).integrable_mul
      (integrable_eval_pow_pi_gaussianReal d i 2)
      (integrable_eval_pow_pi_gaussianReal d j 2)

private lemma norm_toLp_pow_four_eq_sum (d : ℕ) (y : Fin d → ℝ) :
    ‖WithLp.toLp 2 y‖ ^ 4 = ∑ i : Fin d, ∑ j : Fin d, y i ^ 2 * y j ^ 2 := by
  have h2 : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _

/-- Integrability of `y ↦ ‖WithLp.toLp 2 y‖ ^ 4` under the product standard Gaussian measure. -/
theorem integrable_norm_pow_four_pi_gaussianReal (d : ℕ) :
    Integrable (fun y : Fin d → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 4)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  simp_rw [norm_toLp_pow_four_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_coord_sq_mul_pi_gaussianReal d i j

/-- Fourth moment of the norm under `stdGaussian`: `∫ z, ‖z‖ ^ 4 ∂(stdGaussian _) = d^2 + 2*d`. -/
private lemma integral_norm_pow_four_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) ^ 2 + 2 * d := by
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    rw [stdGaussian_eq_multivariateGaussian_one d,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    simp
  rw [hstd, integral_map (by fun_prop) (by fun_prop)]
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmp_eval : ∀ i : Fin d, MeasurePreserving (Function.eval i) ν (gaussianReal 0 1) :=
    fun i ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
  have hsq_meas : ∀ k : Fin d, AEStronglyMeasurable (fun y : Fin d → ℝ ↦ y k ^ 2) ν :=
    fun k ↦ ((continuous_apply k).pow 2).aestronglyMeasurable
  have hind_sq : iIndepFun (fun i (y : Fin d → ℝ) ↦ y i ^ 2) ν :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x ^ 2) (fun _ ↦ by fun_prop)
  simp_rw [norm_toLp_pow_four_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_coord_sq_mul_pi_gaussianReal d i j]
  have hsq_eval : ∀ k : Fin d, (∫ y : Fin d → ℝ, y k ^ 2 ∂ν) = 1 := fun k ↦ by
    calc (∫ y : Fin d → ℝ, y k ^ 2 ∂ν)
        = ∫ y : Fin d → ℝ, (fun x : ℝ ↦ x ^ 2) (Function.eval k y) ∂ν := rfl
      _ = ∫ x : ℝ, x ^ 2 ∂(ν.map (Function.eval k)) :=
          (integral_map (hmp_eval k).aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by rw [(hmp_eval k).map_eq]
      _ = 1 := by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hterm : ∀ i j : Fin d,
      (∫ y : Fin d → ℝ, y i ^ 2 * y j ^ 2 ∂ν) = if i = j then (3 : ℝ) else 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      calc (∫ y : Fin d → ℝ, y i ^ 2 * y i ^ 2 ∂ν)
          = ∫ y : Fin d → ℝ, (fun x : ℝ ↦ (x - 0) ^ 4) (Function.eval i y) ∂ν :=
            integral_congr_ae (.of_forall fun y ↦ by simp [Function.eval]; ring)
        _ = ∫ x : ℝ, (x - 0) ^ 4 ∂(ν.map (Function.eval i)) :=
            (integral_map (hmp_eval i).aemeasurable
              (((continuous_id.sub continuous_const).pow 4).aestronglyMeasurable)).symm
        _ = ∫ x : ℝ, (x - 0) ^ 4 ∂(gaussianReal 0 1) := by rw [(hmp_eval i).map_eq]
        _ = 3 := by
            rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal]
            norm_num
    · simp only [hij, ↓reduceIte]
      rw [show (fun y : Fin d → ℝ ↦ y i ^ 2 * y j ^ 2) = (fun y ↦ y i ^ 2) * (fun y ↦ y j ^ 2)
          from rfl,
        (hind_sq.indepFun hij).integral_mul_eq_mul_integral (hsq_meas i) (hsq_meas j),
        hsq_eval i, hsq_eval j, mul_one]
  have hsum_eq : (∑ i : Fin d, ∫ y : Fin d → ℝ, ∑ j : Fin d, y i ^ 2 * y j ^ 2 ∂ν) =
      ∑ i : Fin d, ∑ j : Fin d, if i = j then (3 : ℝ) else (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_coord_sq_mul_pi_gaussianReal d i j]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum_eq]
  have hrow : ∀ i : Fin d, (∑ j : Fin d, if i = j then (3 : ℝ) else (1 : ℝ)) = (d : ℝ) + 2 := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : (∑ j ∈ Finset.univ.erase i, if i = j then (3 : ℝ) else (1 : ℝ)) =
        ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦
        ite_eq_right_iff.2 fun h ↦ False.elim ((Finset.ne_of_mem_erase hj).symm h)
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos i)),
      Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Third norm moment bound under the Gaussian weight:
`π^(-d/2) * ∫ u, ‖u‖ ^ 3 * exp (-‖u‖ ^ 2) ≤ ((3 + d) / 2) ^ (3 / 2)`. -/
theorem gaussianWeight_integral_norm_cube_le (d : ℕ) :
    (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
        ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2) ≤
      ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2) := by
  set γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hE4 : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂γ = (d : ℝ) ^ 2 + 2 * d :=
    integral_norm_pow_four_stdGaussian d
  have hE4_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4) γ := by
    have hstd : γ = (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
      rw [show γ = stdGaussian (EuclideanSpace ℝ (Fin d)) from rfl,
        stdGaussian_eq_multivariateGaussian_one d,
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]; simp
    rw [hstd, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact integrable_norm_pow_four_pi_gaussianReal d
  have hE3_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 3) γ := by
    refine ((integrable_const (1 : ℝ)).add hE4_int).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
    rcases le_total ‖z‖ 1 with hz | hz
    · linarith [pow_le_one₀ (n := 3) (norm_nonneg z) hz, pow_nonneg (norm_nonneg z) 4]
    · nlinarith [pow_nonneg (norm_nonneg z) 3]
  have hE2 : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂γ = (d : ℝ) := by
    have hbridge := integral_gaussianWeightMeasure_eq_stdGaussian (d := d)
      (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) (by fun_prop)
    rw [integral_gaussianWeightMeasure, smul_eq_mul] at hbridge
    have hL : (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • ‖u‖ ^ 2 = (d : ℝ) / 2 :=
      Eq.trans (congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·)
        (integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm])))
        (gaussianWeight_integral_norm_sq d)
    have hR : (∫ z : EuclideanSpace ℝ (Fin d), ‖(Real.sqrt 2)⁻¹ • z‖ ^ 2 ∂γ) =
        (2 : ℝ)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt zero_le_two]
    linarith [hbridge]
  have hE2_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) γ :=
    (IsGaussian.memLp_two_id).integrable_norm_pow (by norm_num)
  set B : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 3 ∂γ
  have hB_sq : B ^ 2 ≤ ((d : ℝ) ^ 2 + 2 * d) * d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hB0 : B = 0 := integral_eq_zero_of_ae (.of_forall fun z ↦ by
        rw [Subsingleton.elim z 0]; simp)
      simp [hB0]
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
      have hcs : (0 : ℝ) ≤ ∫ z : EuclideanSpace ℝ (Fin d),
          ((d : ℝ) * ‖z‖ ^ 2 - B * ‖z‖) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
      have hint_eq : (∫ z : EuclideanSpace ℝ (Fin d), ((d : ℝ) * ‖z‖ ^ 2 - B * ‖z‖) ^ 2 ∂γ) =
          ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + 2 * d) + B ^ 2 * d) - 2 * (d : ℝ) * B * B := by
        calc (∫ z : EuclideanSpace ℝ (Fin d), ((d : ℝ) * ‖z‖ ^ 2 - B * ‖z‖) ^ 2 ∂γ)
            = ∫ z : EuclideanSpace ℝ (Fin d),
                (((d : ℝ) ^ 2 * ‖z‖ ^ 4 + B ^ 2 * ‖z‖ ^ 2) - 2 * (d : ℝ) * B * ‖z‖ ^ 3) ∂γ := by
              refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only; ring
          _ = (∫ z : EuclideanSpace ℝ (Fin d), ((d : ℝ) ^ 2 * ‖z‖ ^ 4 + B ^ 2 * ‖z‖ ^ 2) ∂γ) -
                ∫ z : EuclideanSpace ℝ (Fin d), 2 * (d : ℝ) * B * ‖z‖ ^ 3 ∂γ :=
              integral_sub ((hE4_int.const_mul _).add (hE2_int.const_mul _)) (hE3_int.const_mul _)
          _ = ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + 2 * d) + B ^ 2 * d) - 2 * (d : ℝ) * B * B := by
              rw [integral_add (hE4_int.const_mul _) (hE2_int.const_mul _),
                integral_const_mul, integral_const_mul, integral_const_mul, hE4, hE2]
      have hfac : ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + 2 * d) + B ^ 2 * d) - 2 * (d : ℝ) * B * B =
          (d : ℝ) * (((d : ℝ) ^ 2 + 2 * d) * d - B ^ 2) := by ring
      linarith [nonneg_of_mul_nonneg_right (hfac ▸ hint_eq ▸ hcs) hd_pos]
  have hB_cube : B ^ 2 ≤ (3 + (d : ℝ)) ^ 3 := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [sq_nonneg (d : ℝ)]
  have hbridge3 := integral_gaussianWeightMeasure_eq_stdGaussian (d := d)
    (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 3) (by fun_prop)
  rw [integral_gaussianWeightMeasure, smul_eq_mul] at hbridge3
  have hL3 : (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2) =
      (2 * Real.sqrt 2)⁻¹ * B := by
    have hcongr1 : (∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2)) =
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2) • ‖u‖ ^ 3 :=
      integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm])
    have hcongr2 : (∫ z : EuclideanSpace ℝ (Fin d), ‖(Real.sqrt 2)⁻¹ • z‖ ^ 3 ∂γ) =
        (2 * Real.sqrt 2)⁻¹ * B := by
      dsimp [B]; rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        show (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, Real.sq_sqrt zero_le_two]]
    rw [hcongr1, hbridge3, hcongr2]
  rw [hL3]
  have hval_sq : ((2 * Real.sqrt 2)⁻¹ * B) ^ 2 ≤ ((3 + (d : ℝ)) / 2) ^ 3 := by
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt zero_le_two]; linarith
  have hrpow : (((3 + (d : ℝ)) / 2) ^ (3 : ℕ)) ^ ((1 : ℝ) / 2) =
      ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [← hrpow, ← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (by positivity) (by positivity)).2 hval_sq

end GaussianMoments

end Papers.arxiv_2411_11747

end
