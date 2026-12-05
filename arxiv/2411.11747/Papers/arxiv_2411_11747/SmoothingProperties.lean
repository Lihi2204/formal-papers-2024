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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Regularity, Positivity, and Approximation Properties of Gaussian Smoothing

Properties of anisotropic Gaussian smoothing `f_S` on `EuclideanSpace ℝ (Fin d)`: preservation
of `L`-smoothness, convexity, and Lipschitz continuity; strict positivity and extremum rigidity;
function and gradient approximation error bounds; and self-bounding gradient inequalities.

## Main declarations

* Regularity and convexity: `gaussianSmooth_hasLipschitzGrad`, `gaussianSmooth_convexOn`,
  `le_gaussianSmooth_of_convexOn`, `gaussianSmooth_convexOn_of_hasLipschitzGrad`,
  `le_gaussianSmooth_of_convexOn_of_hasLipschitzGrad`, `gaussianSmooth_lipschitzWith`,
  `gaussianSmooth_hasLipschitzGrad_of_lipschitzWith`.
* Extremum rigidity and strict positivity: `ae_eq_const_of_gaussianSmooth_eq_iInf`,
  `const_of_gaussianSmooth_eq_iInf`, `lt_gaussianSmooth_of_not_ae_const`,
  `gaussianSmooth_lt_of_not_ae_const`, `lt_gaussianSmooth_of_nonconst`,
  `gaussianSmooth_lt_of_nonconst`.
* Approximation and gradient bounds: `abs_gaussianSmooth_sub_le`, `norm_gaussianSmoothGrad_sub_le`,
  `norm_gaussianSmoothGrad_sub_le_firstOrder`, `norm_le_sq_mul_norm_inv`,
  `norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq`,
  `norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq_paper`,
  `norm_gaussianSmoothGrad_sq_le_two_mul_grad_sq`,
  `norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le`,
  `norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le_firstOrder`.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 2, Section 3,
Section 5, and Appendix A:

* `\label{lem:smoothing_maintains_properties_nesterov}`: `gaussianSmooth_hasLipschitzGrad`,
  `gaussianSmooth_convexOn`, `le_gaussianSmooth_of_convexOn`, `gaussianSmooth_lipschitzWith`,
  `gaussianSmooth_hasLipschitzGrad_of_lipschitzWith`.
* `\label{lem:smoothing_maintains_properties_gsgd}`: `const_of_gaussianSmooth_eq_iInf`,
  `lt_gaussianSmooth_of_nonconst`, `gaussianSmooth_lt_of_nonconst`,
  `ae_eq_const_of_gaussianSmooth_eq_iInf`, `lt_gaussianSmooth_of_not_ae_const`,
  `gaussianSmooth_lt_of_not_ae_const`.
* `\label{lem:difference_f_and_fsigma}`, Section 3.2, and Section 5
  (`\eqref{eqn:agsadam_grad_bound}`):
  `abs_gaussianSmooth_sub_le`, `norm_gaussianSmoothGrad_sub_le`,
  `norm_gaussianSmoothGrad_sub_le_firstOrder`, `norm_le_sq_mul_norm_inv`,
  `norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq`,
  `norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq_paper`,
  `norm_gaussianSmoothGrad_sq_le_two_mul_grad_sq`,
  `norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le`,
  `norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le_firstOrder`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

section Helpers

variable {d : ℕ}

private lemma integrable_exp_neg_norm_sq_vol (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2)) volume := by
  simpa using integrable_mul_exp_neg_norm_sq_of_gaussianWeight
    (integrable_const (1 : ℝ) (μ := gaussianWeightMeasure d))

private lemma integrable_norm_sq_mul_exp_neg_norm_sq_vol (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) volume :=
  integrable_mul_exp_neg_norm_sq_of_gaussianWeight (integrable_norm_sq_gaussianWeightMeasure d)

private lemma integrable_norm_mul_exp_neg_norm_sq_vol (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * Real.exp (-‖u‖ ^ 2)) volume := by
  refine ((integrable_exp_neg_norm_sq_vol d).add
    (integrable_norm_sq_mul_exp_neg_norm_sq_vol d)).mono' (by fun_prop) (.of_forall fun u ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg u) (Real.exp_pos _).le)]
  nlinarith [sq_nonneg (‖u‖ - 1), Real.exp_pos (-‖u‖ ^ 2)]

private lemma integrable_norm_pow_four_mul_exp_neg_norm_sq_vol (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 4 * Real.exp (-‖u‖ ^ 2)) volume := by
  have hstd : (gaussianWeightMeasure d) = (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
      (fun y : Fin d → ℝ ↦ (Real.sqrt 2)⁻¹ • WithLp.toLp 2 y) := by
    have h1 : stdGaussian (EuclideanSpace ℝ (Fin d)) =
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
      rw [stdGaussian_eq_multivariateGaussian_one d,
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]; simp
    rw [gaussianWeightMeasure_def, ← map_invSqrtTwo_stdGaussian d, h1,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hg : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 4)
      (gaussianWeightMeasure d) := by
    rw [hstd, integrable_map_measure (by fun_prop) (by fun_prop)]
    refine ((integrable_norm_pow_four_pi_gaussianReal d).const_mul ((4 : ℝ)⁻¹)).congr
      (.of_forall fun y ↦ ?_)
    simp only [Function.comp_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2)), mul_pow, inv_pow]
    rw [show (Real.sqrt 2) ^ 4 = (4 : ℝ) by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num]
  exact integrable_mul_exp_neg_norm_sq_of_gaussianWeight hg

private lemma integrable_norm_cube_mul_exp_neg_norm_sq_vol (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2)) volume := by
  refine ((integrable_norm_sq_mul_exp_neg_norm_sq_vol d).add
    (integrable_norm_pow_four_mul_exp_neg_norm_sq_vol d)).mono' (by fun_prop)
    (.of_forall fun u ↦ ?_)
  simp only [Pi.add_apply,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg u) 3) (Real.exp_pos _).le)]
  have hle : ‖u‖ ^ 3 ≤ ‖u‖ ^ 2 + ‖u‖ ^ 4 := by nlinarith [sq_nonneg (‖u‖ - 1), sq_nonneg ‖u‖]
  exact le_trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos (-‖u‖ ^ 2)).le)
    (le_of_eq (by ring))

private lemma integrable_id_gaussianWeightMeasure (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u) (gaussianWeightMeasure d) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_norm_sq_gaussianWeightMeasure d)).mono'
    (by fun_prop) (.of_forall fun u ↦ ?_)
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖u‖ - 1)]

private lemma quadratic_growth_of_hasLipschitzGrad' {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (v : EuclideanSpace ℝ (Fin d)) :
    |f v| ≤ |f 0| + ‖gradf 0‖ * ‖v‖ + (L / 2) * ‖v‖ ^ 2 := by
  have hsand := hf.abs_sub_sub_inner_le 0 v; rw [sub_zero] at hsand
  linarith [abs_sub_abs_le_abs_sub (f v) (f 0),
    abs_sub_abs_le_abs_sub (f v - f 0) ⟪gradf 0, v⟫, abs_real_inner_le_norm (gradf 0) v]

private lemma quadratic_growth_of_lipschitzWith {M : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith M f)
    (v : EuclideanSpace ℝ (Fin d)) : |f v| ≤ |f 0| + (M : ℝ) * ‖v‖ + 0 * ‖v‖ ^ 2 := by
  have hlip : |f v - f 0| ≤ (M : ℝ) * ‖v‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul v 0
  linarith [abs_sub_abs_le_abs_sub (f v) (f 0)]

private lemma norm_toEuclideanLin_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v).trans_eq
    (by rw [Matrix.l2_opNorm_toEuclideanCLM])

private lemma gaussianSmoothGrad_eq_integral_gaussianWeightMeasure
    (S : Matrix (Fin d) (Fin d) ℝ) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : gaussianSmoothGrad S gradf x =
      ∫ u : EuclideanSpace ℝ (Fin d), gradf (x + S.toEuclideanLin u) ∂(gaussianWeightMeasure d) :=
  by rw [gaussianSmoothGrad_def, integral_gaussianWeightMeasure]

private lemma integrable_grad_add_matrix {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ gradf (x + S.toEuclideanLin u))
      (gaussianWeightMeasure d) := by
  have hmeas : AEStronglyMeasurable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ gradf (x + S.toEuclideanLin u))
      (gaussianWeightMeasure d) := (hf.continuous_grad.comp (by fun_prop)).aestronglyMeasurable
  refine ((integrable_const (‖gradf x‖ + L * ‖S‖)).add
    ((integrable_norm_sq_gaussianWeightMeasure d).const_mul (L * ‖S‖))).mono' hmeas
    (.of_forall fun u ↦ ?_)
  simp only [Pi.add_apply]
  have hlip := hf.lipschitz (x + S.toEuclideanLin u) x; rw [add_sub_cancel_left] at hlip
  have htri : ‖gradf (x + S.toEuclideanLin u)‖ - ‖gradf x‖ ≤
      ‖gradf (x + S.toEuclideanLin u) - gradf x‖ := norm_sub_norm_le _ _
  have hSu : ‖S.toEuclideanLin u‖ ≤ ‖S‖ * ‖u‖ := norm_toEuclideanLin_le S u
  have hu1 : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
  have hLS : 0 ≤ L * ‖S‖ := mul_nonneg hf.nonneg (norm_nonneg S)
  linarith [mul_le_mul_of_nonneg_left hSu hf.nonneg, mul_le_mul_of_nonneg_left hu1 hLS]

end Helpers

/-! ### Preservation of Regularity and Convexity -/

section Preservation

variable {d : ℕ}

/-- Smoothing preserves `L`-smoothness: if `f` has `L`-Lipschitz gradient `gradf`, then for
every matrix `S`, `gaussianSmooth S f` has `L`-Lipschitz gradient `gaussianSmoothGrad S gradf`. -/
theorem gaussianSmooth_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.HasLipschitzGrad L (gaussianSmooth S f) (gaussianSmoothGrad S gradf) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hf.nonneg, hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad hf S, fun x y ↦ ?_⟩
  rw [gaussianSmoothGrad_eq_integral_gaussianWeightMeasure,
    gaussianSmoothGrad_eq_integral_gaussianWeightMeasure,
    ← integral_sub (integrable_grad_add_matrix hf S x) (integrable_grad_add_matrix hf S y)]
  calc ‖∫ u : EuclideanSpace ℝ (Fin d),
        (gradf (x + S.toEuclideanLin u) - gradf (y + S.toEuclideanLin u))
          ∂(gaussianWeightMeasure d)‖ ≤ ∫ u : EuclideanSpace ℝ (Fin d),
          ‖gradf (x + S.toEuclideanLin u) - gradf (y + S.toEuclideanLin u)‖
            ∂(gaussianWeightMeasure d) := norm_integral_le_integral_norm _
    _ ≤ ∫ _u : EuclideanSpace ℝ (Fin d), L * ‖x - y‖ ∂(gaussianWeightMeasure d) := by
        refine integral_mono
          ((integrable_grad_add_matrix hf S x).sub (integrable_grad_add_matrix hf S y)).norm
          (integrable_const _) fun u ↦ ?_
        have hsub : (x + S.toEuclideanLin u) - (y + S.toEuclideanLin u) = x - y := by abel
        simpa only [hsub] using hf.lipschitz (x + S.toEuclideanLin u) (y + S.toEuclideanLin u)
    _ = L * ‖x - y‖ := by simp

/-- Smoothing preserves convexity on `EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianSmooth_convexOn (S : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ univ f)
    (hint : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume) :
    ConvexOn ℝ univ (gaussianSmooth S f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [gaussianSmooth_eq_integral_gaussianWeightMeasure, smul_eq_mul]
  have hx := integrable_gaussianWeight_of_mul_exp_neg_norm_sq (hint x)
  have hy := integrable_gaussianWeight_of_mul_exp_neg_norm_sq (hint y)
  have hxy := integrable_gaussianWeight_of_mul_exp_neg_norm_sq (hint (a • x + b • y))
  calc (∫ u : EuclideanSpace ℝ (Fin d),
        f ((a • x + b • y) + S.toEuclideanLin u) ∂(gaussianWeightMeasure d))
      ≤ ∫ u : EuclideanSpace ℝ (Fin d),
          (a * f (x + S.toEuclideanLin u) + b * f (y + S.toEuclideanLin u))
            ∂(gaussianWeightMeasure d) := by
        refine integral_mono hxy ((hx.const_mul a).add (hy.const_mul b)) fun u ↦ ?_
        have hcomb : (a • x + b • y) + S.toEuclideanLin u =
            a • (x + S.toEuclideanLin u) + b • (y + S.toEuclideanLin u) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
        rw [hcomb]; exact hf.2 (mem_univ _) (mem_univ _) ha hb hab
    _ = a * (∫ u : EuclideanSpace ℝ (Fin d),
          f (x + S.toEuclideanLin u) ∂(gaussianWeightMeasure d)) +
        b * (∫ u : EuclideanSpace ℝ (Fin d),
          f (y + S.toEuclideanLin u) ∂(gaussianWeightMeasure d)) := by
        rw [integral_add (hx.const_mul a) (hy.const_mul b), integral_const_mul, integral_const_mul]

/-- Gaussian smoothing of a convex function dominates the original function pointwise:
`f x ≤ gaussianSmooth S f x`. -/
theorem le_gaussianSmooth_of_convexOn (S : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ univ f)
    (hint : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume)
    (x : EuclideanSpace ℝ (Fin d)) : f x ≤ gaussianSmooth S f x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hid := integrable_id_gaussianWeightMeasure d
  have hSu : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ L u) (gaussianWeightMeasure d) :=
    L.integrable_comp hid
  have hmean : (∫ u : EuclideanSpace ℝ (Fin d), (x + L u) ∂(gaussianWeightMeasure d)) = x := by
    rw [integral_add (integrable_const x) hSu, integral_const, probReal_univ, one_smul]
    have hzero : (∫ u : EuclideanSpace ℝ (Fin d), L u ∂(gaussianWeightMeasure d)) = 0 := by
      rw [L.integral_comp_comm hid, integral_gaussianWeightMeasure,
        gaussianWeight_integral_smul_id, smul_zero, map_zero]
    rw [hzero, add_zero]
  have hcongr : (∫ u : EuclideanSpace ℝ (Fin d), f (x + L u) ∂(gaussianWeightMeasure d)) =
      gaussianSmooth S f x := by
    rw [gaussianSmooth_eq_integral_gaussianWeightMeasure]
    exact integral_congr_ae (.of_forall fun u ↦ by simp [L, Matrix.toEuclideanCLM_apply])
  have hintL : Integrable (f ∘ ((fun _ : EuclideanSpace ℝ (Fin d) ↦ x) + fun u ↦ L u))
      (gaussianWeightMeasure d) :=
    (integrable_gaussianWeight_of_mul_exp_neg_norm_sq (hint x)).congr
      (.of_forall fun u ↦ by simp [L, Matrix.toEuclideanCLM_apply])
  have hjensen := hf.map_integral_le (hf.continuousOn isOpen_univ) isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) ((integrable_const x).add hSu) hintL
  change f (∫ u : EuclideanSpace ℝ (Fin d), (x + L u) ∂(gaussianWeightMeasure d)) ≤
    ∫ u : EuclideanSpace ℝ (Fin d), f (x + L u) ∂(gaussianWeightMeasure d) at hjensen
  rwa [hmean, hcongr] at hjensen

/-- Convenience version of `gaussianSmooth_convexOn` for `L`-smooth convex functions. -/
theorem gaussianSmooth_convexOn_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (S : Matrix (Fin d) (Fin d) ℝ) : ConvexOn ℝ univ (gaussianSmooth S f) :=
  gaussianSmooth_convexOn S hconv (integrable_gaussianSmooth_of_hasLipschitzGrad hsmooth S)

/-- Convenience version of `le_gaussianSmooth_of_convexOn` for `L`-smooth convex functions. -/
theorem le_gaussianSmooth_of_convexOn_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    f x ≤ gaussianSmooth S f x :=
  le_gaussianSmooth_of_convexOn S hconv (integrable_gaussianSmooth_of_hasLipschitzGrad hsmooth S) x

private lemma integrable_gaussianSmooth_of_lipschitzWith {M : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith M f)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume :=
  integrable_gaussianSmooth_of_bound hf.continuous.measurable
    (quadratic_growth_of_lipschitzWith hf) S x

/-- Smoothing preserves global `M`-Lipschitz continuity. -/
theorem gaussianSmooth_lipschitzWith {M : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith M f) (S : Matrix (Fin d) (Fin d) ℝ) :
    LipschitzWith M (gaussianSmooth S f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, gaussianSmooth_eq_integral_gaussianWeightMeasure,
    gaussianSmooth_eq_integral_gaussianWeightMeasure]
  have hx := integrable_gaussianWeight_of_mul_exp_neg_norm_sq
    (integrable_gaussianSmooth_of_lipschitzWith hf S x)
  have hy := integrable_gaussianWeight_of_mul_exp_neg_norm_sq
    (integrable_gaussianSmooth_of_lipschitzWith hf S y)
  rw [← integral_sub hx hy, ← Real.norm_eq_abs]
  calc ‖∫ u : EuclideanSpace ℝ (Fin d),
        (f (x + S.toEuclideanLin u) - f (y + S.toEuclideanLin u)) ∂(gaussianWeightMeasure d)‖
      ≤ ∫ u : EuclideanSpace ℝ (Fin d),
          |f (x + S.toEuclideanLin u) - f (y + S.toEuclideanLin u)| ∂(gaussianWeightMeasure d) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _u : EuclideanSpace ℝ (Fin d), (M : ℝ) * dist x y ∂(gaussianWeightMeasure d) := by
        refine integral_mono (hx.sub hy).norm (integrable_const _) fun u ↦ ?_
        have hdist : dist (x + S.toEuclideanLin u) (y + S.toEuclideanLin u) = dist x y := by
          simp [dist_eq_norm]
        simpa [Real.dist_eq, hdist] using
          hf.dist_le_mul (x + S.toEuclideanLin u) (y + S.toEuclideanLin u)
    _ = (M : ℝ) * dist x y := by simp

/-- Smoothing a globally `M`-Lipschitz function by a symmetric invertible matrix `S` produces a
`(M * √(2 * d) * ‖S⁻¹‖)`-smooth function with gradient `gaussianSmoothZeroOrderGrad S f`. -/
theorem gaussianSmooth_hasLipschitzGrad_of_lipschitzWith {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) {M : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith M f) : TauCeti.HasLipschitzGrad ((M : ℝ) * Real.sqrt (2 * d) * ‖S⁻¹‖)
      (gaussianSmooth S f) (gaussianSmoothZeroOrderGrad S f) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, hasFDerivAt_gaussianSmooth_zeroOrder_of_lipschitzWith hSsymm hSdet hf,
    fun x y ↦ ?_⟩
  have hx := integrable_gaussianSmooth_zeroOrder_of_bound hf.continuous.measurable
    (quadratic_growth_of_lipschitzWith hf) S x
  have hy := integrable_gaussianSmooth_zeroOrder_of_bound hf.continuous.measurable
    (quadratic_growth_of_lipschitzWith hf) S y
  rw [gaussianSmoothZeroOrderGrad_def, gaussianSmoothZeroOrderGrad_def, ← smul_sub,
    ← map_sub, ← integral_sub hx hy, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hSinv_le := norm_toEuclideanLin_le S⁻¹ (∫ u : EuclideanSpace ℝ (Fin d),
    ((f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u -
     (f (y + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u))
  have hint_le : ‖∫ u : EuclideanSpace ℝ (Fin d),
      ((f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u -
       (f (y + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u)‖ ≤ ((M : ℝ) * ‖x - y‖) *
        ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2) := by
    calc ‖∫ u : EuclideanSpace ℝ (Fin d), _‖ ≤ ∫ u : EuclideanSpace ℝ (Fin d),
            ‖(f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u -
             (f (y + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : EuclideanSpace ℝ (Fin d),
            ((M : ℝ) * ‖x - y‖) * (‖u‖ * Real.exp (-‖u‖ ^ 2)) := by
          refine integral_mono (hx.sub hy).norm
            ((integrable_norm_mul_exp_neg_norm_sq_vol d).const_mul _) fun u ↦ ?_
          have hrew : (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u -
              (f (y + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u =
              ((f (x + S.toEuclideanLin u) - f (y + S.toEuclideanLin u)) *
                Real.exp (-‖u‖ ^ 2)) • u := by rw [← sub_smul, ← sub_mul]
          rw [hrew, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hlip : |f (x + S.toEuclideanLin u) - f (y + S.toEuclideanLin u)| ≤
              (M : ℝ) * ‖x - y‖ := by
            have hdist : dist (x + S.toEuclideanLin u) (y + S.toEuclideanLin u) = ‖x - y‖ := by
              simp [dist_eq_norm]
            simpa [Real.dist_eq, hdist] using
          hf.dist_le_mul (x + S.toEuclideanLin u) (y + S.toEuclideanLin u)
          exact le_trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlip (Real.exp_pos (-‖u‖ ^ 2)).le) (norm_nonneg u))
            (le_of_eq (by ring))
      _ = ((M : ℝ) * ‖x - y‖) *
            ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2) := integral_const_mul _ _
  have hmom := gaussianWeight_integral_norm_le d
  have hsqrt : (2 : ℝ) * Real.sqrt ((d : ℝ) / 2) = Real.sqrt (2 * d) := by
    nth_rewrite 1 [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
    exact congrArg Real.sqrt (by ring)
  calc 2 * (Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ‖S⁻¹.toEuclideanLin _‖
      ≤ 2 * (Real.pi : ℝ) ^ (-(d : ℝ) / 2) * (‖S⁻¹‖ * (((M : ℝ) * ‖x - y‖) *
            ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (hSinv_le.trans (mul_le_mul_of_nonneg_left hint_le
          (norm_nonneg _))) (by positivity)
    _ = (M : ℝ) * (2 * ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
          ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2))) * ‖S⁻¹‖ * ‖x - y‖ := by ring
    _ ≤ (M : ℝ) * (2 * Real.sqrt ((d : ℝ) / 2)) * ‖S⁻¹‖ * ‖x - y‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom zero_le_two)
            M.coe_nonneg) (norm_nonneg _)) (norm_nonneg _)
    _ = (M : ℝ) * Real.sqrt (2 * d) * ‖S⁻¹‖ * ‖x - y‖ := by rw [hsqrt]

end Preservation

/-! ### Extremum Rigidity and Strict Comparison -/

section ExtremumRigidity

variable {d : ℕ}

private lemma gaussianKernel_pos {S : Matrix (Fin d) (Fin d) ℝ} (hSdet : S.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) : 0 < gaussianKernel S v := by
  rw [gaussianKernel_def]; have hdet_pos : 0 < |S.det| := abs_pos.mpr hSdet; positivity

private lemma ae_eq_const_of_ae_le_of_gaussianSmooth_le
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (x : EuclideanSpace ℝ (Fin d)) (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume)
    {m : ℝ} (hge : ∀ᵐ v ∂volume, m ≤ f v) (hle : gaussianSmooth S f x ≤ m) :
    f =ᵐ[volume] fun _ ↦ m := by
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := S.toEuclideanCLE hSdet
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (gaussianWeightMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ x + A u)
  have hprob : IsProbabilityMeasure ν := inferInstance
  have hmap : ν = volume.withDensity fun v : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gaussianKernel S (v - x)) := map_affine_gaussianWeightMeasure hSsymm hSdet x
  have hν_ac : ν ≪ volume := by rw [hmap]; exact withDensity_absolutelyContinuous _ _
  have hvol_ac : volume ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun E hEm hνE ↦ ?_
    rw [hmap, withDensity_apply _ hEm, lintegral_eq_zero_iff (by fun_prop)] at hνE
    have hfalse : ∀ᵐ v ∂(volume.restrict E), False := by
      filter_upwards [hνE] with v hv
      exact (ENNReal.ofReal_pos.mpr (gaussianKernel_pos hSdet (v - x))).ne' hv
    exact Measure.restrict_eq_zero.1 (by simpa using hfalse)
  have hgw_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + A u))
      (gaussianWeightMeasure d) := by
    simpa [A] using integrable_gaussianWeight_of_mul_exp_neg_norm_sq hint
  have hae : AEStronglyMeasurable f ν := hf.mono_ac hν_ac
  have hν_int : Integrable f ν := (integrable_map_measure hae (by fun_prop)).2 hgw_int
  have hint_eq : ∫ v : EuclideanSpace ℝ (Fin d), f v ∂ν = gaussianSmooth S f x := by
    rw [integral_map (by fun_prop) hae, gaussianSmooth_eq_integral_gaussianWeightMeasure]
    exact integral_congr_ae (.of_forall fun u ↦ by simp [A])
  have hsub_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[ν] fun v ↦ f v - m := by
    filter_upwards [hν_ac.ae_le hge] with v hv; exact sub_nonneg.2 hv
  have hsub_le : ∫ v : EuclideanSpace ℝ (Fin d), (f v - m) ∂ν ≤ 0 := by
    rw [integral_sub hν_int (integrable_const m), hint_eq, integral_const, probReal_univ, one_smul]
    linarith
  have hsub_ae : (fun v : EuclideanSpace ℝ (Fin d) ↦ f v - m) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nn (hν_int.sub (integrable_const m))).1
      (le_antisymm hsub_le (integral_nonneg_of_ae hsub_nn))
  filter_upwards [hvol_ac.ae_le hsub_ae] with v hv; exact sub_eq_zero.1 hv

/-- Measurable a.e. extremum rigidity: if `f` is bounded below, symmetric invertible `S` is
used, and `gaussianSmooth S f x₀ = ⨅ y, f y`, then `f` is a.e. equal to `⨅ y, f y`. -/
theorem ae_eq_const_of_gaussianSmooth_eq_iInf
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (hbdd : BddBelow (Set.range f)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume)
    (heq : gaussianSmooth S f x₀ = ⨅ y, f y) : f =ᵐ[volume] fun _ ↦ ⨅ y, f y :=
  ae_eq_const_of_ae_le_of_gaussianSmooth_le hSsymm hSdet hf x₀ hint
    (.of_forall fun v ↦ ciInf_le hbdd v) heq.le

/-- Pointwise extremum rigidity for continuous functions: if `f` is continuous and bounded below
and `gaussianSmooth S f x₀ = ⨅ y, f y` for symmetric invertible `S`, then `f` is constant. -/
theorem const_of_gaussianSmooth_eq_iInf
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hbdd : BddBelow (Set.range f)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume)
    (heq : gaussianSmooth S f x₀ = ⨅ y, f y) (y : EuclideanSpace ℝ (Fin d)) : f y = ⨅ z, f z :=
  congrFun (Measure.eq_of_ae_eq (ae_eq_const_of_gaussianSmooth_eq_iInf hSsymm hSdet
    hf.aestronglyMeasurable hbdd hint heq) hf continuous_const) y

/-- Measurable a.e. strict lower bound: if `f` is not a.e. constant and `m ≤ f` a.e., then
`m < gaussianSmooth S f x`. -/
theorem lt_gaussianSmooth_of_not_ae_const
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (hnonconst : ¬ ∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c)
    {m : ℝ} (hge : ∀ᵐ y ∂volume, m ≤ f y) (x : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume) : m < gaussianSmooth S f x := by
  by_contra! hle
  exact hnonconst ⟨m, ae_eq_const_of_ae_le_of_gaussianSmooth_le hSsymm hSdet hf x hint hge hle⟩

/-- Measurable a.e. strict upper bound: if `f` is not a.e. constant and `f ≤ M` a.e., then
`gaussianSmooth S f x < M`. -/
theorem gaussianSmooth_lt_of_not_ae_const
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (hnonconst : ¬ ∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c)
    {M : ℝ} (hle : ∀ᵐ y ∂volume, f y ≤ M) (x : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume) : gaussianSmooth S f x < M := by
  have hnonconst_neg : ¬ ∃ c : ℝ, (-f) =ᵐ[volume] fun _ ↦ c := fun ⟨c, hc⟩ ↦
    hnonconst ⟨-c, hc.mono fun y hy ↦ by simp only [Pi.neg_apply] at hy; linarith⟩
  have hint_neg : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (-f) (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume :=
    hint.neg.congr (.of_forall fun u ↦ by simp)
  have hge_neg : ∀ᵐ y ∂volume, -M ≤ (-f) y := hle.mono fun y hy ↦ neg_le_neg hy
  have hlt := lt_gaussianSmooth_of_not_ae_const hSsymm hSdet hf.neg hnonconst_neg hge_neg x hint_neg
  have hneg_eq : gaussianSmooth S (-f) x = -gaussianSmooth S f x := by
    have hint_congr : (∫ u : EuclideanSpace ℝ (Fin d),
        (-f) (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) =
        -∫ u : EuclideanSpace ℝ (Fin d), f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun u ↦ by simp [neg_mul])
    rw [gaussianSmooth_def, gaussianSmooth_def, hint_congr, mul_neg]
  linarith

private lemma not_ae_const_of_continuous_nonconst
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hnonconst : ∃ y z, f y ≠ f z) : ¬ ∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c := fun ⟨_, hc⟩ ↦
  let ⟨y, z, hyz⟩ := hnonconst
  have hfun := Measure.eq_of_ae_eq hc hf continuous_const
  hyz ((congrFun hfun y).trans (congrFun hfun z).symm)

/-- Pointwise strict lower bound for continuous non-constant functions: if `∃ y z, f y ≠ f z`
and `∀ y, m ≤ f y`, then `m < gaussianSmooth S f x`. -/
theorem lt_gaussianSmooth_of_nonconst
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hnonconst : ∃ y z, f y ≠ f z) {m : ℝ} (hge : ∀ y, m ≤ f y) (x : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume) : m < gaussianSmooth S f x :=
  lt_gaussianSmooth_of_not_ae_const hSsymm hSdet hf.aestronglyMeasurable
    (not_ae_const_of_continuous_nonconst hf hnonconst) (.of_forall hge) x hint

/-- Pointwise strict upper bound for continuous non-constant functions: if `∃ y z, f y ≠ f z`
and `∀ y, f y ≤ M`, then `gaussianSmooth S f x < M`. -/
theorem gaussianSmooth_lt_of_nonconst
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hnonconst : ∃ y z, f y ≠ f z) {M : ℝ} (hle : ∀ y, f y ≤ M) (x : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume) : gaussianSmooth S f x < M :=
  gaussianSmooth_lt_of_not_ae_const hSsymm hSdet hf.aestronglyMeasurable
    (not_ae_const_of_continuous_nonconst hf hnonconst) (.of_forall hle) x hint

end ExtremumRigidity

/-! ### Approximation Bounds and Gradient Inequalities -/

section ApproximationBounds

variable {d : ℕ}

/-- Function-value approximation bound for `L`-smooth `f`:
`|gaussianSmooth S f x - f x| ≤ (L * d / 4) * ‖S‖ ^ 2`. -/
theorem abs_gaussianSmooth_sub_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |gaussianSmooth S f x - f x| ≤ (L * d / 4) * ‖S‖ ^ 2 := by
  let μ := gaussianWeightMeasure d
  have hid := integrable_id_gaussianWeightMeasure d
  have hf_int := integrable_gaussianWeight_of_mul_exp_neg_norm_sq
    (integrable_gaussianSmooth_of_hasLipschitzGrad hf S x)
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (innerSL ℝ (gradf x)).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S)
  have hT_apply : ∀ u : EuclideanSpace ℝ (Fin d), T u = ⟪gradf x, S.toEuclideanLin u⟫ := fun u ↦ by
    simp [T, Matrix.toEuclideanCLM_apply]
  have hinn_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ T u) μ := T.integrable_comp hid
  have hinn_zero : ∫ u : EuclideanSpace ℝ (Fin d), T u ∂μ = 0 := by
    rw [T.integral_comp_comm hid, integral_gaussianWeightMeasure, gaussianWeight_integral_smul_id,
      smul_zero, map_zero]
  have hsub1_int : Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + S.toEuclideanLin u) - f x) μ :=
    hf_int.sub (integrable_const (f x))
  have hdiff_eq : gaussianSmooth S f x - f x =
      ∫ u : EuclideanSpace ℝ (Fin d), (f (x + S.toEuclideanLin u) - f x - T u) ∂μ := by
    have hfx : f x = ∫ _u : EuclideanSpace ℝ (Fin d), f x ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    have h1 : (∫ u : EuclideanSpace ℝ (Fin d), f (x + S.toEuclideanLin u) ∂μ) - f x =
        ∫ u : EuclideanSpace ℝ (Fin d), (f (x + S.toEuclideanLin u) - f x) ∂μ := by
      nth_rewrite 1 [hfx]; exact (integral_sub hf_int (integrable_const (f x))).symm
    rw [gaussianSmooth_eq_integral_gaussianWeightMeasure, h1, ← sub_zero (∫ u, _ ∂μ), ← hinn_zero]
    exact (integral_sub hsub1_int hinn_int).symm
  rw [hdiff_eq, ← Real.norm_eq_abs]
  calc ‖∫ u : EuclideanSpace ℝ (Fin d), (f (x + S.toEuclideanLin u) - f x - T u) ∂μ‖
      ≤ ∫ u : EuclideanSpace ℝ (Fin d), |f (x + S.toEuclideanLin u) - f x - T u| ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : EuclideanSpace ℝ (Fin d), ((L / 2) * ‖S‖ ^ 2) * ‖u‖ ^ 2 ∂μ := by
        refine integral_mono (hsub1_int.sub hinn_int).norm
          ((integrable_norm_sq_gaussianWeightMeasure d).const_mul _) fun u ↦ ?_
        have hsand := hf.abs_sub_sub_inner_le x (x + S.toEuclideanLin u)
        rw [add_sub_cancel_left, ← hT_apply u] at hsand
        have hSu : ‖S.toEuclideanLin u‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le S u) 2
        exact hsand.trans ((mul_le_mul_of_nonneg_left hSu
          (div_nonneg hf.nonneg zero_le_two)).trans_eq (by ring))
    _ = ((L / 2) * ‖S‖ ^ 2) * ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 ∂μ := integral_const_mul _ _
    _ = (L * d / 4) * ‖S‖ ^ 2 := by
        have hsq : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 ∂μ = (d : ℝ) / 2 := by
          rw [integral_gaussianWeightMeasure, smul_eq_mul]
          exact Eq.trans (congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·)
            (integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm])))
            (gaussianWeight_integral_norm_sq d)
        rw [hsq]; ring

private lemma integral_inner_mul_exp_neg_norm_sq
    (a b : EuclideanSpace ℝ (Fin d)) : 2 * (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
        ∫ u : EuclideanSpace ℝ (Fin d), ⟪a, u⟫ * ⟪b, u⟫ * Real.exp (-‖u‖ ^ 2) = ⟪a, b⟫ := by
  have hint_sq : ∀ w : EuclideanSpace ℝ (Fin d),
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪w, u⟫ ^ 2 * Real.exp (-‖u‖ ^ 2)) volume :=
    fun w ↦ by
      have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
          (‖w‖ ^ 2) * (‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2))) volume :=
        (integrable_norm_sq_mul_exp_neg_norm_sq_vol d).const_mul (‖w‖ ^ 2)
      refine hdom.mono' (by fun_prop) (.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hcs : ⟪w, u⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← sq_abs ⟪w, u⟫, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w u) 2
      exact le_trans (mul_le_mul_of_nonneg_right hcs (Real.exp_pos (-‖u‖ ^ 2)).le)
        (le_of_eq (by ring))
  have hpol : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪a, u⟫ * ⟪b, u⟫ * Real.exp (-‖u‖ ^ 2)) =
      fun u ↦ (4 : ℝ)⁻¹ * (⟪a + b, u⟫ ^ 2 * Real.exp (-‖u‖ ^ 2) -
        ⟪a - b, u⟫ ^ 2 * Real.exp (-‖u‖ ^ 2)) := by
    ext u; rw [inner_add_left, inner_sub_left]; ring
  rw [hpol, integral_const_mul, integral_sub (hint_sq (a + b)) (hint_sq (a - b))]
  have h1 := gaussianWeight_integral_inner_sq (a + b)
  have h2 := gaussianWeight_integral_inner_sq (a - b)
  have h3 := norm_add_sq_real a b; have h4 := norm_sub_sq_real a b
  linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 + (1 / 4 : ℝ) * h3 - (1 / 4 : ℝ) * h4

private lemma integrable_mul_exp_smul_of_bound {k : ℕ}
    (hk : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (k + 1) * Real.exp (-‖u‖ ^ 2))
      volume)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g volume)
    {A : ℝ} (hA_nn : 0 ≤ A) (hA : ∀ u, |g u| ≤ A * ‖u‖ ^ k)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {C : ℝ} (hC : ∀ u, ‖L u‖ ≤ C * ‖u‖) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (g u * Real.exp (-‖u‖ ^ 2)) • L u) volume := by
  refine (hk.const_mul (A * C)).mono' (by fun_prop) (.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |g u| * Real.exp (-‖u‖ ^ 2) * ‖L u‖
      = (|g u| * Real.exp (-‖u‖ ^ 2)) * ‖L u‖ := rfl
    _ ≤ ((A * ‖u‖ ^ k) * Real.exp (-‖u‖ ^ 2)) * (C * ‖u‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hA u) (Real.exp_pos _).le)
          (hC u) (norm_nonneg (L u))
          (mul_nonneg (mul_nonneg hA_nn (pow_nonneg (norm_nonneg u) k)) (Real.exp_pos _).le)
    _ = (A * C) * (‖u‖ ^ (k + 1) * Real.exp (-‖u‖ ^ 2)) := by ring

private lemma integral_linear_reconstruct_eq_self
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) : ((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) •
        ∫ u : EuclideanSpace ℝ (Fin d),
          (⟪v, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • S⁻¹.toEuclideanLin u = v := by
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hLinv : ∀ u : EuclideanSpace ℝ (Fin d), ‖Linv u‖ ≤ ‖S⁻¹‖ * ‖u‖ := fun u ↦ by
    simpa [Linv, Matrix.toEuclideanCLM_apply] using norm_toEuclideanLin_le S⁻¹ u
  have hint_vec : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (⟪v, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • Linv u) volume :=
    integrable_mul_exp_smul_of_bound (k := 1)
      (by simpa [pow_two] using integrable_norm_sq_mul_exp_neg_norm_sq_vol d)
      (by fun_prop) (mul_nonneg (norm_nonneg v) (norm_nonneg S))
      (fun u ↦ by
        rw [pow_one, mul_assoc]
        exact (abs_real_inner_le_norm v (S.toEuclideanLin u)).trans
          (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le S u) (norm_nonneg v)))
      Linv hLinv
  apply ext_inner_right ℝ; intro w
  rw [real_inner_smul_left]; nth_rewrite 1 [real_inner_comm]; rw [← innerSL_apply_apply ℝ w]
  have hint_comm : (innerSL ℝ w) (∫ u : EuclideanSpace ℝ (Fin d),
      (⟪v, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • Linv u) =
      ∫ u : EuclideanSpace ℝ (Fin d),
        (innerSL ℝ w) ((⟪v, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • Linv u) :=
    ((innerSL ℝ w).integral_comp_comm hint_vec).symm
  change 2 * (Real.pi : ℝ) ^ (-(d : ℝ) / 2) * (innerSL ℝ w) (∫ u : EuclideanSpace ℝ (Fin d),
      (⟪v, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • Linv u) = ⟪v, w⟫
  rw [hint_comm]
  have hcongr : (∫ u : EuclideanSpace ℝ (Fin d),
      (innerSL ℝ w) ((⟪v, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • Linv u)) =
      ∫ u : EuclideanSpace ℝ (Fin d),
        ⟪S.toEuclideanLin v, u⟫ * ⟪Linv w, u⟫ * Real.exp (-‖u‖ ^ 2) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; rw [innerSL_apply_apply, real_inner_smul_right]
    have hS_adj : ⟪v, S.toEuclideanLin u⟫ = ⟪S.toEuclideanLin v, u⟫ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hSsymm.eq]
    have hSinv_symm : (S⁻¹).conjTranspose = S⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hSsymm.eq]
    have hLinv_adj : ⟪w, Linv u⟫ = ⟪Linv w, u⟫ := by
      change ⟪w, S⁻¹.toEuclideanLin u⟫ = ⟪S⁻¹.toEuclideanLin w, u⟫
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hSinv_symm]
    rw [hS_adj, hLinv_adj]; ring
  rw [hcongr, integral_inner_mul_exp_neg_norm_sq (S.toEuclideanLin v) (Linv w)]
  have hadj : ⟪S.toEuclideanLin v, Linv w⟫ = ⟪v, S.toEuclideanLin (Linv w)⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hSsymm.eq]
  rw [hadj]
  change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ w)⟫ = ⟪v, w⟫
  rw [Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hSdet w]

/-- Gradient approximation bound for `L`-smooth `f` under a symmetric invertible smoothing
matrix `S`:
`‖gaussianSmoothGrad S gradf x - gradf x‖ ≤ L * ‖S‖ ^ 2 * ‖S⁻¹‖ * ((3 + d) / 2) ^ (3 / 2)`. -/
theorem norm_gaussianSmoothGrad_sub_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x - gradf x‖ ≤
      L * ‖S‖ ^ 2 * ‖S⁻¹‖ * ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2) := by
  have hL : 0 ≤ L := hf.nonneg
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hLinv : ∀ u : EuclideanSpace ℝ (Fin d), ‖Linv u‖ ≤ ‖S⁻¹‖ * ‖u‖ := fun u ↦ by
    simpa [Linv, Matrix.toEuclideanCLM_apply] using norm_toEuclideanLin_le S⁻¹ u
  have h0_int := integrable_gaussianSmooth_zeroOrder_of_bound hf.continuous.measurable
    (quadratic_growth_of_hasLipschitzGrad' hf) S x
  have hcomm_int : Linv (∫ u : EuclideanSpace ℝ (Fin d),
      (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) = ∫ u : EuclideanSpace ℝ (Fin d),
        (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • Linv u := by
    simpa only [map_smul] using (Linv.integral_comp_comm h0_int).symm
  have hzero_grad : gaussianSmoothGrad S gradf x = ((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) •
        ∫ u : EuclideanSpace ℝ (Fin d),
          (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • Linv u := by
    rw [gradient_gaussianSmooth_eq_zeroOrder_of_hasLipschitzGrad hSsymm hSdet hf x,
      gaussianSmoothZeroOrderGrad_def]; exact congrArg _ hcomm_int
  have hfx_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (f x * Real.exp (-‖u‖ ^ 2)) • Linv u) volume :=
    integrable_mul_exp_smul_of_bound (k := 0)
      (by simpa using integrable_norm_mul_exp_neg_norm_sq_vol d)
      aestronglyMeasurable_const (abs_nonneg (f x))
      (fun u ↦ by rw [pow_zero, mul_one]) Linv hLinv
  have hfx_zero : (∫ u : EuclideanSpace ℝ (Fin d),
      (f x * Real.exp (-‖u‖ ^ 2)) • Linv u) = 0 := by
    have hrew : (fun u : EuclideanSpace ℝ (Fin d) ↦ (f x * Real.exp (-‖u‖ ^ 2)) • Linv u) =
        fun u ↦ (f x • Linv) (Real.exp (-‖u‖ ^ 2) • u) := by ext u; simp [smul_smul, mul_comm]
    have hu_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2) • u)
        volume := by
      refine (integrable_norm_mul_exp_neg_norm_sq_vol d).mono' (by fun_prop) (.of_forall fun u ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    rw [hrew, (f x • Linv).integral_comp_comm hu_int, gaussianWeight_integral_smul_id, map_zero]
  have hinn_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (⟪gradf x, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • Linv u) volume :=
    integrable_mul_exp_smul_of_bound (k := 1)
      (by simpa [pow_two] using integrable_norm_sq_mul_exp_neg_norm_sq_vol d)
      (by fun_prop) (mul_nonneg (norm_nonneg _) (norm_nonneg S))
      (fun u ↦ by
        rw [pow_one, mul_assoc]
        exact (abs_real_inner_le_norm (gradf x) (S.toEuclideanLin u)).trans
          (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le S u) (norm_nonneg _)))
      Linv hLinv
  have hfLinv_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • Linv u) volume := by
    simpa only [map_smul] using Linv.integrable_comp h0_int
  have hsub_int : ∀ {a b : EuclideanSpace ℝ (Fin d) → ℝ},
      Integrable (fun u ↦ (a u * Real.exp (-‖u‖ ^ 2)) • Linv u) volume →
      Integrable (fun u ↦ (b u * Real.exp (-‖u‖ ^ 2)) • Linv u) volume →
      Integrable (fun u ↦ ((a u - b u) * Real.exp (-‖u‖ ^ 2)) • Linv u) volume :=
    fun ha hb ↦ (ha.sub hb).congr (.of_forall fun u ↦ by rw [Pi.sub_apply, ← sub_smul, ← sub_mul])
  have h12_int := hsub_int hfLinv_int hfx_int
  have hrem_int := hsub_int h12_int hinn_int
  have hdiff_eq : gaussianSmoothGrad S gradf x - gradf x =
      ((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) • ∫ u : EuclideanSpace ℝ (Fin d),
          ((f (x + S.toEuclideanLin u) - f x - ⟪gradf x, S.toEuclideanLin u⟫) *
            Real.exp (-‖u‖ ^ 2)) • Linv u := by
    have hgrad_id : gradf x = ((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) •
        ∫ u : EuclideanSpace ℝ (Fin d),
          (⟪gradf x, S.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2)) • Linv u :=
      (integral_linear_reconstruct_eq_self hSsymm hSdet (gradf x)).symm
    have hsub_eq : ∀ {a b : EuclideanSpace ℝ (Fin d) → ℝ},
        Integrable (fun u ↦ (a u * Real.exp (-‖u‖ ^ 2)) • Linv u) volume →
        Integrable (fun u ↦ (b u * Real.exp (-‖u‖ ^ 2)) • Linv u) volume →
        (∫ u, (a u * Real.exp (-‖u‖ ^ 2)) • Linv u) -
          (∫ u, (b u * Real.exp (-‖u‖ ^ 2)) • Linv u) =
          ∫ u, ((a u - b u) * Real.exp (-‖u‖ ^ 2)) • Linv u := fun ha hb ↦ by
      rw [← integral_sub ha hb]
      exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [← sub_smul, ← sub_mul])
    rw [hzero_grad]; nth_rewrite 1 [hgrad_id]
    rw [← sub_zero (((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) •
      ∫ u, (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • Linv u),
      ← show ((2 : ℝ) * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) •
        (∫ u : EuclideanSpace ℝ (Fin d), (f x * Real.exp (-‖u‖ ^ 2)) • Linv u) = 0 by
        rw [hfx_zero, smul_zero],
      ← smul_sub, ← smul_sub, hsub_eq hfLinv_int hfx_int, hsub_eq h12_int hinn_int]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ u : EuclideanSpace ℝ (Fin d),
      ((f (x + S.toEuclideanLin u) - f x - ⟪gradf x, S.toEuclideanLin u⟫) *
        Real.exp (-‖u‖ ^ 2)) • Linv u‖ ≤ ((L / 2) * ‖S‖ ^ 2 * ‖S⁻¹‖) *
        ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2) := by
    calc ‖∫ u : EuclideanSpace ℝ (Fin d), _‖ ≤ ∫ u : EuclideanSpace ℝ (Fin d),
            ‖((f (x + S.toEuclideanLin u) - f x - ⟪gradf x, S.toEuclideanLin u⟫) *
              Real.exp (-‖u‖ ^ 2)) • Linv u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : EuclideanSpace ℝ (Fin d),
            ((L / 2) * ‖S‖ ^ 2 * ‖S⁻¹‖) * (‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2)) := by
          refine integral_mono hrem_int.norm
            ((integrable_norm_cube_mul_exp_neg_norm_sq_vol d).const_mul _) fun u ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hsand := hf.abs_sub_sub_inner_le x (x + S.toEuclideanLin u)
          rw [add_sub_cancel_left] at hsand
          have hSu : ‖S.toEuclideanLin u‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖u‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le S u) 2
          have hrem_bd : |f (x + S.toEuclideanLin u) - f x - ⟪gradf x, S.toEuclideanLin u⟫| ≤
              (L / 2) * ‖S‖ ^ 2 * ‖u‖ ^ 2 := hsand.trans ((mul_le_mul_of_nonneg_left hSu
              (div_nonneg hL zero_le_two)).trans_eq (by ring))
          calc |f (x + S.toEuclideanLin u) - f x - ⟪gradf x, S.toEuclideanLin u⟫| *
                Real.exp (-‖u‖ ^ 2) * ‖Linv u‖
              = (|f (x + S.toEuclideanLin u) - f x - ⟪gradf x, S.toEuclideanLin u⟫| *
                  Real.exp (-‖u‖ ^ 2)) * ‖Linv u‖ := rfl
            _ ≤ (((L / 2) * ‖S‖ ^ 2 * ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2)) * (‖S⁻¹‖ * ‖u‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hrem_bd (Real.exp_pos (-‖u‖ ^ 2)).le)
                  (hLinv u) (norm_nonneg (Linv u)) (by positivity)
            _ = ((L / 2) * ‖S‖ ^ 2 * ‖S⁻¹‖) * (‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2)) := by ring
      _ = ((L / 2) * ‖S‖ ^ 2 * ‖S⁻¹‖) *
            ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2) := integral_const_mul _ _
  calc (2 * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) * ‖∫ u : EuclideanSpace ℝ (Fin d), _‖
      ≤ (2 * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)) * (((L / 2) * ‖S‖ ^ 2 * ‖S⁻¹‖) *
            ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (L * ‖S‖ ^ 2 * ‖S⁻¹‖) * ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
          ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2)) := by ring
    _ ≤ L * ‖S‖ ^ 2 * ‖S⁻¹‖ * ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (gaussianWeight_integral_norm_cube_le d)
          (mul_nonneg (mul_nonneg hL (sq_nonneg _)) (norm_nonneg _))

private lemma norm_gaussianSmoothGrad_sub_le_of_det_ne_zero {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSdet : S.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x - gradf x‖ ≤
      L * ‖S‖ ^ 2 * ‖S⁻¹‖ * ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2) := by
  have hA_psd : (S * Sᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Sᴴ
  have hA_det : (S * Sᴴ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
    exact mul_ne_zero hSdet hSdet
  have hA_pd : (S * Sᴴ).PosDef := hA_psd.posDef_iff_det_ne_zero.mpr hA_det
  let P : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (S * Sᴴ)
  have hP_sq : P * P = S * Sᴴ := CFC.sqrt_mul_sqrt_self (S * Sᴴ) hA_psd.nonneg
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq
  have hP_det : P.det ≠ 0 := fun h ↦ by
    have hpos := hA_pd.det_pos
    rw [← hP_sq, Matrix.det_mul, h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  let O : Matrix (Fin d) (Fin d) ℝ := P⁻¹ * S
  have hPO : P * O = S := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP_det),
      Matrix.one_mul]
  have hO_mem : O ∈ Matrix.unitaryGroup (Fin d) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_eq_transpose_of_trivial P, hP_symm.eq]
    calc (P⁻¹ * S) * (Sᴴ * P⁻¹) = P⁻¹ * (S * Sᴴ) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by rw [← hP_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP_det),
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP_det), Matrix.one_mul]
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨O, hO_mem⟩
  have hgrad_eq : gaussianSmoothGrad S gradf x = gaussianSmoothGrad P gradf x := by
    rw [gaussianSmoothGrad_def, gaussianSmoothGrad_def]; congr 1
    have hmp : MeasurePreserving e.toMeasurableEquiv volume volume := e.measurePreserving
    rw [← hmp.integral_comp' (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖v‖ ^ 2) • gradf (x + P.toEuclideanLin v))]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [LinearIsometryEquiv.coe_toMeasurableEquiv]
    have hPeu : P.toEuclideanLin (e u) = S.toEuclideanLin u := by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hPO]
    rw [e.norm_map, hPeu]
  have hP_norm : ‖P‖ = ‖S‖ := (sq_eq_sq₀ (norm_nonneg P) (norm_nonneg S)).mp (by
    rw [sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self P,
      Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm.eq, hP_sq]
    nth_rewrite 1 [← Matrix.conjTranspose_conjTranspose S]
    rw [Matrix.l2_opNorm_conjTranspose_mul_self Sᴴ, Matrix.l2_opNorm_conjTranspose])
  have hPinv_norm : ‖P⁻¹‖ = ‖S⁻¹‖ := (sq_eq_sq₀ (norm_nonneg P⁻¹) (norm_nonneg S⁻¹)).mp (by
    rw [sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self P⁻¹,
      ← Matrix.l2_opNorm_conjTranspose_mul_self S⁻¹, Matrix.conjTranspose_nonsing_inv S,
      Matrix.conjTranspose_nonsing_inv P, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev,
      Matrix.conjTranspose_eq_transpose_of_trivial P, hP_symm.eq, hP_sq])
  rw [hgrad_eq, ← hP_norm, ← hPinv_norm]
  exact norm_gaussianSmoothGrad_sub_le hf hP_symm hP_det x

/-- First-order gradient approximation bound for `L`-smooth `f`, valid for all matrices `S`
(including singular matrices):
`‖gaussianSmoothGrad S gradf x - gradf x‖ ≤ L * ‖S‖ * √(d / 2)`. -/
theorem norm_gaussianSmoothGrad_sub_le_firstOrder {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x - gradf x‖ ≤ L * ‖S‖ * Real.sqrt ((d : ℝ) / 2) := by
  let μ := gaussianWeightMeasure d
  have hgx := integrable_grad_add_matrix hf S x
  have hdiff : gaussianSmoothGrad S gradf x - gradf x =
      ∫ u : EuclideanSpace ℝ (Fin d), (gradf (x + S.toEuclideanLin u) - gradf x) ∂μ := by
    rw [gaussianSmoothGrad_eq_integral_gaussianWeightMeasure,
      integral_sub hgx (integrable_const (gradf x)), integral_const, probReal_univ, one_smul]
  rw [hdiff]
  calc ‖∫ u : EuclideanSpace ℝ (Fin d), (gradf (x + S.toEuclideanLin u) - gradf x) ∂μ‖
      ≤ ∫ u : EuclideanSpace ℝ (Fin d), ‖gradf (x + S.toEuclideanLin u) - gradf x‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : EuclideanSpace ℝ (Fin d), (L * ‖S‖) * ‖u‖ ∂μ := by
        refine integral_mono (hgx.sub (integrable_const (gradf x))).norm
          ((integrable_id_gaussianWeightMeasure d).norm.const_mul _) fun u ↦ ?_
        have hlip := hf.lipschitz (x + S.toEuclideanLin u) x; rw [add_sub_cancel_left] at hlip
        exact hlip.trans ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le S u)
          hf.nonneg).trans_eq (by ring))
    _ = (L * ‖S‖) * ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ∂μ := integral_const_mul _ _
    _ ≤ L * ‖S‖ * Real.sqrt ((d : ℝ) / 2) := by
        rw [show ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ∂μ =
            (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
              ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2) by
          rw [integral_gaussianWeightMeasure, smul_eq_mul]
          exact congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·)
            (integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm]))]
        exact mul_le_mul_of_nonneg_left (gaussianWeight_integral_norm_le d)
          (mul_nonneg hf.nonneg (norm_nonneg S))

private lemma two_mul_norm_sub_sq_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSdet : S.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    2 * ‖gaussianSmoothGrad S gradf x - gradf x‖ ^ 2 ≤
      L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * (3 + (d : ℝ)) ^ 3 / 4 := by
  have hdiff_sq : ‖gaussianSmoothGrad S gradf x - gradf x‖ ^ 2 ≤
      (L * ‖S‖ ^ 2 * ‖S⁻¹‖ * ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_gaussianSmoothGrad_sub_le_of_det_ne_zero hf hSdet x) 2
  have hrpow : (((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2)) ^ 2 = (3 + (d : ℝ)) ^ 3 / 8 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num; ring
  calc 2 * ‖gaussianSmoothGrad S gradf x - gradf x‖ ^ 2
      ≤ 2 * (L * ‖S‖ ^ 2 * ‖S⁻¹‖ * ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hdiff_sq zero_le_two
    _ = L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * (3 + (d : ℝ)) ^ 3 / 4 := by
        rw [mul_pow, mul_pow, mul_pow, hrpow]; ring

private lemma norm_sq_le_two_mul_add_two_mul_sub
    (u v : EuclideanSpace ℝ (Fin d)) : ‖u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖v - u‖ ^ 2 := by
  have hsplit : u = v - (v - u) := by abel
  have h1 := norm_sub_sq_real v (v - u); have h2 : 0 ≤ ‖v + (v - u)‖ ^ 2 := sq_nonneg _
  have h3 := norm_add_sq_real v (v - u); rw [← hsplit] at h1; linarith

/-- Self-bounding squared gradient inequality comparing `∇ f` to `∇ f_S`:
`‖gradf x‖ ^ 2 ≤ 2 * ‖gaussianSmoothGrad S gradf x‖ ^ 2 +
L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * (3 + d) ^ 3 / 4`. -/
theorem norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSdet : S.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradf x‖ ^ 2 ≤ 2 * ‖gaussianSmoothGrad S gradf x‖ ^ 2 +
        L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * (3 + (d : ℝ)) ^ 3 / 4 := by
  linarith [norm_sq_le_two_mul_add_two_mul_sub (gradf x) (gaussianSmoothGrad S gradf x),
    two_mul_norm_sub_sq_le hf hSdet x]

/-- Self-bounding squared gradient inequality comparing `∇ f_S` to `∇ f`:
`‖gaussianSmoothGrad S gradf x‖ ^ 2 ≤ 2 * ‖gradf x‖ ^ 2 +
L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * (3 + d) ^ 3 / 4`. -/
theorem norm_gaussianSmoothGrad_sq_le_two_mul_grad_sq {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSdet : S.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x‖ ^ 2 ≤ 2 * ‖gradf x‖ ^ 2 +
        L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * (3 + (d : ℝ)) ^ 3 / 4 := by
  have hsub := two_mul_norm_sub_sq_le hf hSdet x; rw [norm_sub_rev] at hsub
  linarith [norm_sq_le_two_mul_add_two_mul_sub (gaussianSmoothGrad S gradf x) (gradf x), hsub]


/-- Lower bound `1 ≤ ‖S‖ * ‖S⁻¹‖` and operator-norm domination `‖S‖ ≤ ‖S‖ ^ 2 * ‖S⁻¹‖`
for any nonsingular `d × d` real matrix `S` in positive dimension (`1 ≤ d`). -/
theorem norm_le_sq_mul_norm_inv {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSdet : S.det ≠ 0) :
    1 ≤ ‖S‖ * ‖S⁻¹‖ ∧ ‖S‖ ≤ ‖S‖ ^ 2 * ‖S⁻¹‖ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp [e₀] at h0
  have hid : S.toEuclideanLin (S⁻¹.toEuclideanLin e₀) = e₀ := by
    change (S.toEuclideanLin.comp S⁻¹.toEuclideanLin) e₀ = e₀
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)]
    simp
  have hprod : 1 * ‖e₀‖ ≤ (‖S‖ * ‖S⁻¹‖) * ‖e₀‖ := by
    calc 1 * ‖e₀‖ = ‖S.toEuclideanLin (S⁻¹.toEuclideanLin e₀)‖ := by rw [one_mul, hid]
      _ ≤ ‖S‖ * ‖S⁻¹.toEuclideanLin e₀‖ := norm_toEuclideanLin_le S _
      _ ≤ ‖S‖ * (‖S⁻¹‖ * ‖e₀‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le S⁻¹ e₀) (norm_nonneg S)
      _ = (‖S‖ * ‖S⁻¹‖) * ‖e₀‖ := (mul_assoc _ _ _).symm
  have h1 : 1 ≤ ‖S‖ * ‖S⁻¹‖ := le_of_mul_le_mul_right hprod he₀_pos
  refine ⟨h1, ?_⟩
  calc ‖S‖ = ‖S‖ * 1 := (mul_one ‖S‖).symm
    _ ≤ ‖S‖ * (‖S‖ * ‖S⁻¹‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg S)
    _ = ‖S‖ ^ 2 * ‖S⁻¹‖ := by ring

/-- Self-bounding squared gradient inequality with dimension factor `((6 + d) / 2) ^ 3` for
invertible `S`: `‖gradf x‖ ^ 2 ≤ 2 * ‖gaussianSmoothGrad S gradf x‖ ^ 2 +
L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * ((6 + d) / 2) ^ 3`. -/
theorem norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq_paper {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSdet : S.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradf x‖ ^ 2 ≤ 2 * ‖gaussianSmoothGrad S gradf x‖ ^ 2 +
        L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * ((6 + (d : ℝ)) / 2) ^ 3 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hgx : gradf x = 0 := Subsingleton.elim _ _
    rw [hgx, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hS1 := (norm_le_sq_mul_norm_inv hd hSdet).2
    have hS_sq : ‖S‖ ^ 2 ≤ ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 := by
      calc ‖S‖ ^ 2 ≤ (‖S‖ ^ 2 * ‖S⁻¹‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg S) hS1 2
        _ = ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 := by ring
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hd_le : (d : ℝ) ≤ ((6 + (d : ℝ)) / 2) ^ 3 := by
      nlinarith [sq_nonneg (d : ℝ), mul_nonneg hd0 (sq_nonneg (d : ℝ))]
    have hfo := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gaussianSmoothGrad_sub_le_firstOrder hf S x) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hfo
    have hprod : ‖S‖ ^ 2 * (d : ℝ) ≤ (‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2) * ((6 + (d : ℝ)) / 2) ^ 3 :=
      mul_le_mul hS_sq hd_le hd0 (by positivity)
    have hsub : 2 * ‖gaussianSmoothGrad S gradf x - gradf x‖ ^ 2 ≤
        L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * ((6 + (d : ℝ)) / 2) ^ 3 := by
      calc 2 * ‖gaussianSmoothGrad S gradf x - gradf x‖ ^ 2
          ≤ 2 * (L ^ 2 * ‖S‖ ^ 2 * ((d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hfo zero_le_two
        _ = L ^ 2 * (‖S‖ ^ 2 * (d : ℝ)) := by ring
        _ ≤ L ^ 2 * ((‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2) * ((6 + (d : ℝ)) / 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hprod (sq_nonneg L)
        _ = L ^ 2 * ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 * ((6 + (d : ℝ)) / 2) ^ 3 := by ring
    linarith [norm_sq_le_two_mul_add_two_mul_sub (gradf x) (gaussianSmoothGrad S gradf x), hsub]

/-- Smoothed-gradient difference bound between two nonsingular smoothing matrices `S` and `T`:
`‖∇ f_S(x) - ∇ f_T(x)‖ ≤ L * ((3 + d) / 2) ^ (3 / 2) * (‖S‖ ^ 2 * ‖S⁻¹‖ + ‖T‖ ^ 2 * ‖T⁻¹‖)`. -/
theorem norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {S T : Matrix (Fin d) (Fin d) ℝ}
    (hSdet : S.det ≠ 0) (hTdet : T.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x - gaussianSmoothGrad T gradf x‖ ≤
      L * ((3 + (d : ℝ)) / 2) ^ ((3 : ℝ) / 2) * (‖S‖ ^ 2 * ‖S⁻¹‖ + ‖T‖ ^ 2 * ‖T⁻¹‖) := by
  have hsplit : gaussianSmoothGrad S gradf x - gaussianSmoothGrad T gradf x =
      (gaussianSmoothGrad S gradf x - gradf x) - (gaussianSmoothGrad T gradf x - gradf x) := by
    abel
  have hS := norm_gaussianSmoothGrad_sub_le_of_det_ne_zero hf hSdet x
  have hT := norm_gaussianSmoothGrad_sub_le_of_det_ne_zero hf hTdet x
  have htri := norm_sub_le (gaussianSmoothGrad S gradf x - gradf x)
    (gaussianSmoothGrad T gradf x - gradf x)
  rw [← hsplit] at htri
  linarith

/-- First-order Lipschitz continuity of `S ↦ gaussianSmoothGrad S gradf x` for `L`-smooth `f`,
valid for all matrices `S, T` (including singular matrices):
`‖gaussianSmoothGrad S gradf x - gaussianSmoothGrad T gradf x‖ ≤ L * ‖S - T‖ * √(d / 2)`. -/
theorem norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le_firstOrder {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S T : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x - gaussianSmoothGrad T gradf x‖ ≤
      L * ‖S - T‖ * Real.sqrt ((d : ℝ) / 2) := by
  let μ := gaussianWeightMeasure d
  have hS := integrable_grad_add_matrix hf S x
  have hT := integrable_grad_add_matrix hf T x
  have hdiff : gaussianSmoothGrad S gradf x - gaussianSmoothGrad T gradf x =
      ∫ u : EuclideanSpace ℝ (Fin d),
        (gradf (x + S.toEuclideanLin u) - gradf (x + T.toEuclideanLin u)) ∂μ := by
    rw [gaussianSmoothGrad_eq_integral_gaussianWeightMeasure,
      gaussianSmoothGrad_eq_integral_gaussianWeightMeasure, integral_sub hS hT]
  rw [hdiff]
  calc ‖∫ u : EuclideanSpace ℝ (Fin d),
        (gradf (x + S.toEuclideanLin u) - gradf (x + T.toEuclideanLin u)) ∂μ‖
      ≤ ∫ u : EuclideanSpace ℝ (Fin d),
          ‖gradf (x + S.toEuclideanLin u) - gradf (x + T.toEuclideanLin u)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : EuclideanSpace ℝ (Fin d), (L * ‖S - T‖) * ‖u‖ ∂μ := by
        refine integral_mono (hS.sub hT).norm
          ((integrable_id_gaussianWeightMeasure d).norm.const_mul _) fun u ↦ ?_
        have hlip := hf.lipschitz (x + S.toEuclideanLin u) (x + T.toEuclideanLin u)
        have hSTu : (x + S.toEuclideanLin u) - (x + T.toEuclideanLin u) =
            (S - T).toEuclideanLin u := by
          rw [add_sub_add_left_eq_sub, map_sub, LinearMap.sub_apply]
        rw [hSTu] at hlip
        exact hlip.trans ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (S - T) u)
          hf.nonneg).trans_eq (by ring))
    _ = (L * ‖S - T‖) * ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ∂μ := integral_const_mul _ _
    _ ≤ L * ‖S - T‖ * Real.sqrt ((d : ℝ) / 2) := by
        rw [show ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ∂μ =
            (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
              ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ * Real.exp (-‖u‖ ^ 2) by
          rw [integral_gaussianWeightMeasure, smul_eq_mul]
          exact congrArg ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) * ·)
            (integral_congr_ae (.of_forall fun u ↦ by simp [smul_eq_mul, mul_comm]))]
        exact mul_le_mul_of_nonneg_left (gaussianWeight_integral_norm_le d)
          (mul_nonneg hf.nonneg (norm_nonneg (S - T)))

end ApproximationBounds

end Papers.arxiv_2411_11747

end
