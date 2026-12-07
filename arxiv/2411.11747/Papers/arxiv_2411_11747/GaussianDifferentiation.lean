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
public import Papers.arxiv_2411_11747.GaussianMoments
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Differentiation Under the Integral Sign for Gaussian Smoothing

Integrability and Fréchet differentiability of anisotropic Gaussian smoothed functions `f_S` on
`EuclideanSpace ℝ (Fin d)` under both first-order (`TauCeti.HasLipschitzGrad`) and zero-order
(quadratic growth and global Lipschitz) regularity hypotheses.

## Main declarations

* `Papers.arxiv_2411_11747.integrable_gaussianSmooth_of_bound`,
  `Papers.arxiv_2411_11747.integrable_gaussianSmooth_of_hasLipschitzGrad`,
  `Papers.arxiv_2411_11747.integrable_gaussianSmooth_zeroOrder_of_bound`: Gaussian-weighted
  integrability under quadratic growth and `L`-smoothness.
* `Papers.arxiv_2411_11747.hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad`,
  `Papers.arxiv_2411_11747.gradient_gaussianSmooth_of_hasLipschitzGrad`: differentiation under the
  integral sign for `L`-smooth functions (valid for arbitrary, possibly singular `S`).
* `Papers.arxiv_2411_11747.hasFDerivAt_gaussianSmooth_zeroOrder_of_bound`,
  `Papers.arxiv_2411_11747.gradient_gaussianSmooth_eq_zeroOrder`,
  `Papers.arxiv_2411_11747.hasFDerivAt_gaussianSmooth_zeroOrder_of_lipschitzWith`,
  `Papers.arxiv_2411_11747.gradient_gaussianSmooth_of_lipschitzWith`,
  `Papers.arxiv_2411_11747.gradient_gaussianSmooth_eq_zeroOrder_of_hasLipschitzGrad`: zero-order
  differentiation under the integral sign (Eq. (7), `main.tex:153`) for symmetric invertible `S`
  and equivalence with the first-order formula.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`):

* Eq. (7) (`main.tex:153`): `hasFDerivAt_gaussianSmooth_zeroOrder_of_bound`,
  `gradient_gaussianSmooth_eq_zeroOrder`, `hasFDerivAt_gaussianSmooth_zeroOrder_of_lipschitzWith`.
* Appendix A (`main.tex:879`): detailed derivation of Eq. (7) (`main.tex:920-945`) via
  differentiation under the integral sign.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

/-! ### Differentiation Under the Integral Sign -/

section Differentiation

variable {d : ℕ}

private lemma integrable_exp_neg_norm_sq (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2)) volume := by
  simpa using integrable_mul_exp_neg_norm_sq_of_gaussianWeight
    (integrable_const (1 : ℝ) (μ := gaussianWeightMeasure d))

private lemma integrable_norm_sq_mul_exp_neg_norm_sq (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) volume :=
  integrable_mul_exp_neg_norm_sq_of_gaussianWeight (integrable_norm_sq_gaussianWeightMeasure d)

private lemma integrable_norm_mul_exp_neg_norm_sq (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * Real.exp (-‖u‖ ^ 2)) volume := by
  refine ((integrable_exp_neg_norm_sq d).add (integrable_norm_sq_mul_exp_neg_norm_sq d)).mono'
    (by fun_prop) (.of_forall fun u ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (‖u‖ - 1), Real.exp_pos (-‖u‖ ^ 2)]

private lemma integrable_norm_pow_four_mul_exp_neg_norm_sq (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 4 * Real.exp (-‖u‖ ^ 2)) volume := by
  have hstd : (gaussianWeightMeasure d) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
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
    dsimp only [Function.comp_def]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      show (Real.sqrt 2) ^ 4 = (4 : ℝ) by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num]
  exact integrable_mul_exp_neg_norm_sq_of_gaussianWeight hg

private lemma cubic_le_one_add_pow_four {c₀ c₁ c₂ c₃ r : ℝ} (hr : 0 ≤ r) :
    c₀ + c₁ * r + c₂ * r ^ 2 + c₃ * r ^ 3 ≤
      (max 0 c₀ + max 0 c₁ + max 0 c₂ + max 0 c₃) * (1 + r ^ 4) := by
  have hr4 : 1 ≤ 1 + r ^ 4 := by linarith [pow_nonneg hr 4]
  have hp1 : r ≤ 1 + r ^ 4 := by nlinarith [sq_nonneg (r - 1), sq_nonneg (r ^ 2 - 1), sq_nonneg r]
  have hp2 : r ^ 2 ≤ 1 + r ^ 4 := by nlinarith [sq_nonneg (r ^ 2 - 1), sq_nonneg r]
  have hp3 : r ^ 3 ≤ 1 + r ^ 4 := by
    rcases le_total r 1 with h | h
    · linarith [pow_le_one₀ (n := 3) hr h, pow_nonneg hr 4]
    · nlinarith [sq_nonneg r, pow_nonneg hr 3]
  have ha : c₀ ≤ max 0 c₀ * (1 + r ^ 4) :=
    (le_max_right 0 c₀).trans (le_mul_of_one_le_right (le_max_left 0 c₀) hr4)
  have hb : c₁ * r ≤ max 0 c₁ * (1 + r ^ 4) :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 c₁) hr).trans
      (mul_le_mul_of_nonneg_left hp1 (le_max_left 0 c₁))
  have hc : c₂ * r ^ 2 ≤ max 0 c₂ * (1 + r ^ 4) :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 c₂) (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_left hp2 (le_max_left 0 c₂))
  have hd : c₃ * r ^ 3 ≤ max 0 c₃ * (1 + r ^ 4) :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 c₃) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hp3 (le_max_left 0 c₃))
  linarith

private lemma abs_eval_add_le {C₀ C₁ C₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x w : EuclideanSpace ℝ (Fin d)) :
    |f (x + w)| ≤ (|C₀| + |C₁| * ‖x‖ + 2 * |C₂| * ‖x‖ ^ 2) +
      |C₁| * ‖w‖ + (2 * |C₂|) * ‖w‖ ^ 2 := by
  have hnorm : ‖x + w‖ ≤ ‖x‖ + ‖w‖ := norm_add_le x w
  have hsq : ‖x + w‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h1 : ‖x + w‖ ^ 2 ≤ (‖x‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖x‖ - ‖w‖)]
  have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
  have hC1 : C₁ * ‖x + w‖ ≤ |C₁| * (‖x‖ + ‖w‖) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hnorm (abs_nonneg C₁))
  have hC2 : C₂ * ‖x + w‖ ^ 2 ≤ |C₂| * (2 * ‖x‖ ^ 2 + 2 * ‖w‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg C₂))
  linarith [hbound (x + w)]

private lemma abs_eval_add_matrix_le {C₀ C₁ C₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (S : Matrix (Fin d) (Fin d) ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    |f (x + S.toEuclideanLin u)| ≤ (|C₀| + |C₁| * ‖x‖ + 2 * |C₂| * ‖x‖ ^ 2) +
      (|C₁| * ‖S.toEuclideanLin.toContinuousLinearMap‖) * ‖u‖ +
      (2 * |C₂| * ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * ‖u‖ ^ 2 := by
  set T : ℝ := ‖S.toEuclideanLin.toContinuousLinearMap‖
  have hTu : ‖S.toEuclideanLin u‖ ≤ T * ‖u‖ := S.toEuclideanLin.toContinuousLinearMap.le_opNorm u
  have hTu_sq : ‖S.toEuclideanLin u‖ ^ 2 ≤ T ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hTu 2
  have h1 : |C₁| * ‖S.toEuclideanLin u‖ ≤ (|C₁| * T) * ‖u‖ :=
    (mul_le_mul_of_nonneg_left hTu (abs_nonneg C₁)).trans_eq (by ring)
  have h2 : 2 * |C₂| * ‖S.toEuclideanLin u‖ ^ 2 ≤ (2 * |C₂| * T ^ 2) * ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hTu_sq (by positivity)).trans_eq (by ring)
  linarith [abs_eval_add_le hbound x (S.toEuclideanLin u)]

private lemma quadratic_growth_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (v : EuclideanSpace ℝ (Fin d)) :
    |f v| ≤ |f 0| + ‖gradf 0‖ * ‖v‖ + (L / 2) * ‖v‖ ^ 2 := by
  have hsand := hf.abs_sub_sub_inner_le 0 v
  rw [sub_zero] at hsand
  linarith [abs_sub_abs_le_abs_sub (f v) (f 0),
    abs_sub_abs_le_abs_sub (f v - f 0) ⟪gradf 0, v⟫, abs_real_inner_le_norm (gradf 0) v]

/-- Gaussian-weighted integrability of `x + S u` under a quadratic growth bound on `f`. -/
theorem integrable_gaussianSmooth_of_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume := by
  set T : ℝ := ‖S.toEuclideanLin.toContinuousLinearMap‖
  set c₀ : ℝ := |C₀| + |C₁| * ‖x‖ + 2 * |C₂| * ‖x‖ ^ 2
  set c₁ : ℝ := |C₁| * T
  set c₂ : ℝ := 2 * |C₂| * T ^ 2
  have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      c₀ * Real.exp (-‖u‖ ^ 2) + c₁ * (‖u‖ * Real.exp (-‖u‖ ^ 2)) +
        c₂ * (‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2))) volume :=
    (((integrable_exp_neg_norm_sq d).const_mul c₀).add
      ((integrable_norm_mul_exp_neg_norm_sq d).const_mul c₁)).add
      ((integrable_norm_sq_mul_exp_neg_norm_sq d).const_mul c₂)
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume :=
    ((hf.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hfx := abs_eval_add_matrix_le hbound S x u
  nlinarith [Real.exp_pos (-‖u‖ ^ 2)]

/-- Gaussian-weighted integrability of `x + S u` for any `L`-smooth function `f` and any
matrix `S` (including singular matrices). -/
theorem integrable_gaussianSmooth_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume :=
  integrable_gaussianSmooth_of_bound hf.continuous.measurable
    (quadratic_growth_of_hasLipschitzGrad hf) S x

/-- Gaussian-weighted integrability of `(f (x + S u) * exp (-‖u‖ ^ 2)) • u` under a quadratic
growth bound on `f`. -/
theorem integrable_gaussianSmooth_zeroOrder_of_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) volume := by
  set T : ℝ := ‖S.toEuclideanLin.toContinuousLinearMap‖
  set c₀ : ℝ := |C₀| + |C₁| * ‖x‖ + 2 * |C₂| * ‖x‖ ^ 2
  set c₁ : ℝ := |C₁| * T
  set c₂ : ℝ := 2 * |C₂| * T ^ 2
  set K : ℝ := max 0 0 + max 0 c₀ + max 0 c₁ + max 0 c₂
  have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      K * (Real.exp (-‖u‖ ^ 2) + ‖u‖ ^ 4 * Real.exp (-‖u‖ ^ 2))) volume :=
    ((integrable_exp_neg_norm_sq d).add (integrable_norm_pow_four_mul_exp_neg_norm_sq d)).const_mul
      K
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) volume :=
    (((hf.comp (by fun_prop)).mul (by fun_prop)).smul (by fun_prop)).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hfx := abs_eval_add_matrix_le hbound S x u
  have hpoly : |f (x + S.toEuclideanLin u)| * ‖u‖ ≤ K * (1 + ‖u‖ ^ 4) := by
    have hmul : |f (x + S.toEuclideanLin u)| * ‖u‖ ≤ 0 + c₀ * ‖u‖ + c₁ * ‖u‖ ^ 2 + c₂ * ‖u‖ ^ 3 :=
      (mul_le_mul_of_nonneg_right hfx (norm_nonneg u)).trans_eq (by ring)
    exact hmul.trans (cubic_le_one_add_pow_four (norm_nonneg u))
  calc |f (x + S.toEuclideanLin u)| * Real.exp (-‖u‖ ^ 2) * ‖u‖
      = (|f (x + S.toEuclideanLin u)| * ‖u‖) * Real.exp (-‖u‖ ^ 2) := by ring
    _ ≤ (K * (1 + ‖u‖ ^ 4)) * Real.exp (-‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = K * (Real.exp (-‖u‖ ^ 2) + ‖u‖ ^ 4 * Real.exp (-‖u‖ ^ 2)) := by ring

/-- First-order differentiation under the integral sign: for any `L`-smooth `f` and any
matrix `S` (including singular matrices), `gaussianSmooth S f` is everywhere Fréchet differentiable
with gradient `gaussianSmoothGrad S gradf x`. -/
theorem hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianSmooth S f) (innerSL ℝ (gaussianSmoothGrad S gradf x₀)) x₀ := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x u ↦ f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun u ↦ Real.exp (-‖u‖ ^ 2) • innerSL ℝ (gradf (x₀ + S.toEuclideanLin u))
  have h1_int := integrable_exp_neg_norm_sq d
  have hnorm_int := integrable_norm_mul_exp_neg_norm_sq d
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    (‖gradf x₀‖ + L / 2) * Real.exp (-‖u‖ ^ 2) +
      (L * ‖S.toEuclideanLin.toContinuousLinearMap‖) * (‖u‖ * Real.exp (-‖u‖ ^ 2))
  have hb_int : Integrable b volume := (h1_int.const_mul _).add (hnorm_int.const_mul _)
  have hF_meas : ∀ x ∈ ball x₀ 1, AEStronglyMeasurable (F x) volume := fun x _ ↦
    ((hf.continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable F' volume :=
    ((continuous_exp.comp (by fun_prop)).smul
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp
        (hf.continuous_grad.comp (by fun_prop)))).aestronglyMeasurable
  have hgrad_bd : ∀ u : EuclideanSpace ℝ (Fin d), ‖gradf (x₀ + S.toEuclideanLin u)‖ ≤
      ‖gradf x₀‖ + L * ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ := by
    intro u
    have hlip_g := hf.lipschitz (x₀ + S.toEuclideanLin u) x₀
    rw [add_sub_cancel_left] at hlip_g
    have hTu : ‖S.toEuclideanLin u‖ ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ :=
      S.toEuclideanLin.toContinuousLinearMap.le_opNorm u
    have htri_g : ‖gradf (x₀ + S.toEuclideanLin u)‖ - ‖gradf x₀‖ ≤
        ‖gradf (x₀ + S.toEuclideanLin u) - gradf x₀‖ := norm_sub_norm_le _ _
    have hLTu : L * ‖S.toEuclideanLin u‖ ≤ L * (‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left hTu hf.nonneg
    linarith
  have h_lip : ∀ᵐ u ∂volume, ∀ x ∈ ball x₀ 1, ‖F x u - F x₀ u‖ ≤ b u * ‖x - x₀‖ := by
    refine .of_forall fun u x hx ↦ ?_
    rw [mem_ball, dist_eq_norm] at hx
    dsimp only [F, b]
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsand := hf.abs_sub_sub_inner_le (x₀ + S.toEuclideanLin u) (x + S.toEuclideanLin u)
    rw [show (x + S.toEuclideanLin u) - (x₀ + S.toEuclideanLin u) = x - x₀ from by abel] at hsand
    have htri : |f (x + S.toEuclideanLin u) - f (x₀ + S.toEuclideanLin u)| -
        |⟪gradf (x₀ + S.toEuclideanLin u), x - x₀⟫| ≤
        |f (x + S.toEuclideanLin u) - f (x₀ + S.toEuclideanLin u) -
          ⟪gradf (x₀ + S.toEuclideanLin u), x - x₀⟫| := abs_sub_abs_le_abs_sub _ _
    have hcs := abs_real_inner_le_norm (gradf (x₀ + S.toEuclideanLin u)) (x - x₀)
    have hsq_le : (L / 2) * ‖x - x₀‖ ^ 2 ≤ (L / 2) * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (x - x₀)])
        (div_nonneg hf.nonneg zero_le_two)
    have hu_prod : ‖gradf (x₀ + S.toEuclideanLin u)‖ * ‖x - x₀‖ ≤
        (‖gradf x₀‖ + L * ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖) * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_right (hgrad_bd u) (norm_nonneg (x - x₀))
    have hdiff_le : |f (x + S.toEuclideanLin u) - f (x₀ + S.toEuclideanLin u)| ≤
        (‖gradf x₀‖ + L * ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ + L / 2) * ‖x - x₀‖ := by
      linarith
    exact (mul_le_mul_of_nonneg_right hdiff_le (Real.exp_pos _).le).trans_eq (by ring)
  have h_diff : ∀ᵐ u ∂volume, HasFDerivAt (F · u) (F' u) x₀ := by
    refine .of_forall fun u ↦ ?_
    have hadd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x + S.toEuclideanLin u)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x₀ :=
      (hasFDerivAt_id x₀).add_const (S.toEuclideanLin u)
    have hcomp := ((hf.hasFDerivAt (x₀ + S.toEuclideanLin u)).comp x₀ hadd).congr_fderiv
      (ContinuousLinearMap.comp_id _)
    exact (hcomp.mul_const (Real.exp (-‖u‖ ^ 2))).congr_fderiv (by ext v; simp [F'])
  obtain ⟨hF'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (ball_mem_nhds x₀ zero_lt_one) hF_meas
    (integrable_gaussianSmooth_of_hasLipschitzGrad hf S x₀) hF'_meas h_lip hb_int h_diff
  rw [show gaussianSmooth S f =
      ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) • fun x ↦ ∫ u : EuclideanSpace ℝ (Fin d), F x u) from
    funext fun x ↦ gaussianSmooth_def S f x]
  refine (hderiv.const_smul ((Real.pi : ℝ) ^ (-(d : ℝ) / 2))).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [ContinuousLinearMap.integral_apply hF'_int v, gaussianSmoothGrad_def, real_inner_smul_left]
  have hint_g : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u)) volume := by
    refine ((h1_int.const_mul ‖gradf x₀‖).add
      (hnorm_int.const_mul (L * ‖S.toEuclideanLin.toContinuousLinearMap‖))).mono'
      ((continuous_exp.comp (by fun_prop)).smul
        (hf.continuous_grad.comp (by fun_prop))).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hgrad_bd u) (Real.exp_pos _).le).trans_eq (by ring)
  have hcomm : ⟪∫ u : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u), v⟫ =
      ∫ u : EuclideanSpace ℝ (Fin d), F' u v := by
    calc ⟪∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u), v⟫
        = (innerSL ℝ v) (∫ u : EuclideanSpace ℝ (Fin d),
            Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u)) := by
          rw [innerSL_apply_apply, real_inner_comm]
      _ = ∫ u : EuclideanSpace ℝ (Fin d),
            (innerSL ℝ v) (Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u)) :=
          ((innerSL ℝ v).integral_comp_comm hint_g).symm
      _ = ∫ u : EuclideanSpace ℝ (Fin d), F' u v :=
          integral_congr_ae (.of_forall fun u ↦ by simp [F', real_inner_comm v])
  rw [hcomm]

/-- On `EuclideanSpace ℝ (Fin d)`, the gradient of `gaussianSmooth S f` for `L`-smooth `f` equals
`gaussianSmoothGrad S gradf x`. -/
theorem gradient_gaussianSmooth_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gaussianSmooth S f) x = gaussianSmoothGrad S gradf x :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad hf S x).congr_fderiv
      (by ext v; simp))).gradient

private lemma integrable_one_add_norm_pow_four_mul_exp_half_inv
    {S : Matrix (Fin d) (Fin d) ℝ} (hSdet : S.det ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖S⁻¹.toEuclideanLin (v - x₀)‖ ^ 4) *
        Real.exp (-(1 / 2 : ℝ) * ‖S⁻¹.toEuclideanLin (v - x₀)‖ ^ 2)) volume := by
  let Cmat : Matrix (Fin d) (Fin d) ℝ := Real.sqrt 2 • S
  have hCdet : Cmat.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr zero_lt_two)) hSdet
  let C : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := Cmat.toEuclideanCLE hCdet
  have hCsymm : ∀ w : EuclideanSpace ℝ (Fin d),
      C.symm w = (Real.sqrt 2)⁻¹ • S⁻¹.toEuclideanLin w := by
    intro w
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h1 : C ((Real.sqrt 2)⁻¹ • S⁻¹.toEuclideanLin w) =
        S.toEuclideanLin (S⁻¹.toEuclideanLin w) := by
      rw [Matrix.toEuclideanCLE_apply]
      change (Real.sqrt 2 • S).toEuclideanLin ((Real.sqrt 2)⁻¹ • S⁻¹.toEuclideanLin w) =
        S.toEuclideanLin (S⁻¹.toEuclideanLin w)
      rw [map_smul Matrix.toEuclideanLin (Real.sqrt 2) S, LinearMap.smul_apply, map_smul,
        smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), one_smul]
    rw [h1]
    exact (Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hSdet w).symm
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (gaussianWeightMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ x₀ + C u)
  have hν_eq : ν = volume.withDensity fun v : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (|Cmat.det|⁻¹ * (Real.pi : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖C.symm (v - x₀)‖ ^ 2)) := by
    rw [show ν = (gaussianWeightMeasure d).map (fun u ↦ x₀ + C u) from rfl,
      gaussianWeightMeasure_def, Measure.map_affine_withDensity, Matrix.det_toEuclideanCLE]
    refine withDensity_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity), abs_inv]
    congr 1; ring
  have hC_norm : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖C.symm w‖ = (Real.sqrt 2)⁻¹ * ‖S⁻¹.toEuclideanLin w‖ := fun w ↦ by
    rw [hCsymm w, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hC_norm_sq : ∀ w : EuclideanSpace ℝ (Fin d),
      -‖C.symm w‖ ^ 2 = -(1 / 2 : ℝ) * ‖S⁻¹.toEuclideanLin w‖ ^ 2 := fun w ↦ by
    rw [hC_norm w, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]; ring
  have hgw : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ 1 + 4 * ‖u‖ ^ 4)
      (gaussianWeightMeasure d) :=
    (integrable_const (1 : ℝ)).add ((integrable_gaussianWeight_of_mul_exp_neg_norm_sq
      (integrable_norm_pow_four_mul_exp_neg_norm_sq d)).const_mul 4)
  have hν_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      1 + 4 * ‖C.symm (v - x₀)‖ ^ 4) ν := by
    rw [show ν = (gaussianWeightMeasure d).map (fun u ↦ x₀ + C u) from rfl,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hgw.congr (.of_forall fun u ↦ by simp)
  rw [hν_eq, integrable_withDensity_iff (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hν_int
  set α : ℝ := |Cmat.det|⁻¹ * (Real.pi : ℝ) ^ (-(d : ℝ) / 2)
  have hα_pos : 0 < α :=
    mul_pos (inv_pos.2 (abs_pos.mpr hCdet)) (Real.rpow_pos_of_pos Real.pi_pos _)
  refine (hν_int.const_mul α⁻¹).congr (.of_forall fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), hC_norm_sq (v - x₀)]
  have h4eq : 4 * ‖C.symm (v - x₀)‖ ^ 4 = ‖S⁻¹.toEuclideanLin (v - x₀)‖ ^ 4 := by
    rw [hC_norm (v - x₀), mul_pow, inv_pow, show (Real.sqrt 2) ^ 4 = (4 : ℝ) by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num]
    ring
  rw [h4eq]
  field_simp [hα_pos.ne']

/-- Zero-order differentiation under the integral sign: for any symmetric invertible matrix `S`
and any measurable `f` with quadratic growth bound, `gaussianSmooth S f` is everywhere Fréchet
differentiable with gradient `gaussianSmoothZeroOrderGrad S f x₀`. -/
theorem hasFDerivAt_gaussianSmooth_zeroOrder_of_bound {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianSmooth S f) (innerSL ℝ (gaussianSmoothZeroOrderGrad S f x₀)) x₀ := by
  set c : ℝ := ((Real.pi : ℝ) ^ ((d : ℝ) / 2) * |S.det|)⁻¹
  have hc_pos : 0 < c := by positivity
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x v ↦ f v * (c * Real.exp (-‖Linv (v - x)‖ ^ 2))
  let G' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x v ↦ (2 * c * f v * Real.exp (-‖Linv (v - x)‖ ^ 2)) •
      ((innerSL ℝ (Linv (v - x))).comp Linv)
  have hkern_eq : ∀ x v,
      c * Real.exp (-‖Linv (v - x)‖ ^ 2) = gaussianKernel S (v - x) := fun x v ↦ by
    change c * Real.exp (-‖S⁻¹.toEuclideanLin (v - x)‖ ^ 2) = gaussianKernel S (v - x)
    rw [gaussianKernel_def, norm_inv_toEuclideanLin_sq hSsymm (v - x)]
  have hG_eq : ∀ x v, G x v = f v * gaussianKernel S (v - x) := fun x v ↦ by
    dsimp only [G]; rw [hkern_eq]
  set Snorm : ℝ := ‖S.toEuclideanLin.toContinuousLinearMap‖
  set R : ℝ := ‖Linv‖
  set A₀ : ℝ := |C₀| + |C₁| * ‖x₀‖ + 2 * |C₂| * ‖x₀‖ ^ 2
  set A₁ : ℝ := |C₁| * Snorm
  set A₂ : ℝ := 2 * |C₂| * Snorm ^ 2
  set P : ℝ := max 0 (A₀ * R) + max 0 (A₀ + A₁ * R) + max 0 (A₁ + A₂ * R) + max 0 A₂
  set K : ℝ := 2 * c * R * Real.exp (R ^ 2) * P
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    K * ((1 + ‖Linv (v - x₀)‖ ^ 4) * Real.exp (-(1 / 2 : ℝ) * ‖Linv (v - x₀)‖ ^ 2))
  have hbound_int : Integrable bound volume :=
    (integrable_one_add_norm_pow_four_mul_exp_half_inv hSdet x₀).const_mul K
  have hvx_eq : ∀ v, v = x₀ + S.toEuclideanLin (Linv (v - x₀)) := fun v ↦ by
    have hSy : S.toEuclideanLin (Linv (v - x₀)) = v - x₀ :=
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hSdet (v - x₀)
    rw [hSy]; abel
  have hfv_le : ∀ v, |f v| ≤ A₀ + A₁ * ‖Linv (v - x₀)‖ + A₂ * ‖Linv (v - x₀)‖ ^ 2 := fun v ↦ by
    rw [congrArg f (hvx_eq v)]
    exact abs_eval_add_matrix_le hbound S x₀ (Linv (v - x₀))
  have h_bound : ∀ᵐ v ∂volume, ∀ x ∈ ball x₀ 1, ‖G' x v‖ ≤ bound v := by
    refine .of_forall fun v x hx ↦ ?_
    rw [mem_ball, dist_eq_norm] at hx
    dsimp only [G', bound]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos two_pos, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _)]
    have hclm : ‖(innerSL ℝ (Linv (v - x))).comp Linv‖ ≤ ‖Linv (v - x)‖ * R :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])
    set y : EuclideanSpace ℝ (Fin d) := Linv (v - x₀)
    set δ : EuclideanSpace ℝ (Fin d) := Linv (x₀ - x)
    have hyδ_eq : Linv (v - x) = y + δ := by rw [← map_add]; congr 1; abel
    have hδ_le : ‖δ‖ ≤ R := by
      calc ‖Linv (x₀ - x)‖ ≤ R * ‖x₀ - x‖ := Linv.le_opNorm _
        _ = R * ‖x - x₀‖ := by rw [norm_sub_rev]
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
        _ = R := mul_one R
    have hyx_norm : ‖Linv (v - x)‖ ≤ ‖y‖ + R := by linarith [hyδ_eq ▸ norm_add_le y δ]
    have hy_sq : ‖y‖ ^ 2 ≤ 2 * ‖Linv (v - x)‖ ^ 2 + 2 * R ^ 2 := by
      have hy_eq : y = Linv (v - x) - δ := by rw [hyδ_eq]; abel
      have htri : ‖y‖ ≤ ‖Linv (v - x)‖ + R := by linarith [hy_eq ▸ norm_sub_le (Linv (v - x)) δ]
      have hsq1 : ‖y‖ ^ 2 ≤ (‖Linv (v - x)‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : 0 ≤ (‖Linv (v - x)‖ - R) ^ 2 := sq_nonneg _
      nlinarith
    have hexp_le : Real.exp (-‖Linv (v - x)‖ ^ 2) ≤
        Real.exp (R ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) :=
      (Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_add _ _)
    have hpoly : |f v| * ‖Linv (v - x)‖ ≤ P * (1 + ‖y‖ ^ 4) := by
      have h1 : |f v| * ‖Linv (v - x)‖ ≤ (A₀ + A₁ * ‖y‖ + A₂ * ‖y‖ ^ 2) * (‖y‖ + R) :=
        mul_le_mul (hfv_le v) hyx_norm (norm_nonneg _) (by positivity)
      have h2 : (A₀ + A₁ * ‖y‖ + A₂ * ‖y‖ ^ 2) * (‖y‖ + R) =
          A₀ * R + (A₀ + A₁ * R) * ‖y‖ + (A₁ + A₂ * R) * ‖y‖ ^ 2 + A₂ * ‖y‖ ^ 3 := by ring
      exact h1.trans (h2 ▸ cubic_le_one_add_pow_four (norm_nonneg y))
    calc 2 * c * |f v| * Real.exp (-‖Linv (v - x)‖ ^ 2) *
          ‖(innerSL ℝ (Linv (v - x))).comp Linv‖
        ≤ 2 * c * |f v| * Real.exp (-‖Linv (v - x)‖ ^ 2) * (‖Linv (v - x)‖ * R) :=
          mul_le_mul_of_nonneg_left hclm (by positivity)
      _ = 2 * c * R * (|f v| * ‖Linv (v - x)‖) * Real.exp (-‖Linv (v - x)‖ ^ 2) := by ring
      _ ≤ 2 * c * R * (P * (1 + ‖y‖ ^ 4)) *
            (Real.exp (R ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = K * ((1 + ‖y‖ ^ 4) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) := by ring
  have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) volume :=
    .of_forall fun _ ↦ hf.aestronglyMeasurable.mul (by fun_prop)
  have hG'_meas : AEStronglyMeasurable (G' x₀) volume := by
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        2 * c * Real.exp (-‖Linv (v - x₀)‖ ^ 2) := by fun_prop
    have h2 : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ (innerSL ℝ (Linv (v - x₀))).comp Linv :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ
        |>.flip Linv).continuous.comp
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp (by fun_prop))
    have hrew : G' x₀ = fun v ↦ f v • ((2 * c * Real.exp (-‖Linv (v - x₀)‖ ^ 2)) •
        ((innerSL ℝ (Linv (v - x₀))).comp Linv)) := by
      ext v w
      simp only [G', smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      ring
    rw [hrew]
    exact hf.aestronglyMeasurable.smul (h1.smul h2).aestronglyMeasurable
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := S.toEuclideanCLE hSdet
  have hmap := map_affine_gaussianWeightMeasure hSsymm hSdet x₀
  have hG_int : Integrable (G x₀) volume := by
    have hgw_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x₀ + A u))
        (gaussianWeightMeasure d) :=
      integrable_gaussianWeight_of_mul_exp_neg_norm_sq
        (by simpa [A] using integrable_gaussianSmooth_of_bound hf hbound S x₀)
    have hmap_int : Integrable f
        ((gaussianWeightMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ x₀ + A u)) :=
      (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2 hgw_int
    rw [hmap, integrable_withDensity_iff (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmap_int
    refine hmap_int.congr (.of_forall fun v ↦ ?_)
    dsimp only
    have hk_nn : 0 ≤ gaussianKernel S (v - x₀) := by rw [gaussianKernel_def]; positivity
    rw [ENNReal.toReal_ofReal hk_nn, ← hG_eq x₀ v]
  have h_diff : ∀ᵐ v ∂volume, ∀ x ∈ ball x₀ 1, HasFDerivAt (G · v) (G' x v) x := by
    refine .of_forall fun v x _ ↦ ?_
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Linv (v - z)) (-Linv) x :=
      (Linv.hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub v)).congr_fderiv (by ext w; simp)
    have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖Linv (v - z)‖ ^ 2)
        ((-2 : ℝ) • ((innerSL ℝ (Linv (v - x))).comp Linv)) x := by
      refine ((hasStrictFDerivAt_norm_sq (Linv (v - x))).hasFDerivAt.comp x hlin).congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, inner_neg_right]
      ring
    have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
        (f v * c) * Real.exp (-‖Linv (v - z)‖ ^ 2)) (G' x v) x := by
      refine (hnorm.neg.exp.const_mul (f v * c)).congr_fderiv ?_
      ext w
      simp only [G', neg_apply, Pi.neg_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      ring
    simpa only [G, mul_assoc] using hexp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ball_mem_nhds x₀ zero_lt_one) hG_meas hG_int hG'_meas h_bound hbound_int h_diff
  have hfun_eq : (fun x ↦ ∫ v : EuclideanSpace ℝ (Fin d), G x v) = gaussianSmooth S f := by
    ext x
    rw [gaussianSmooth_eq_gaussianSmoothCov hSsymm hSdet hf.aestronglyMeasurable x,
      gaussianSmoothCov_def]
    exact integral_congr_ae (.of_forall fun v ↦ hG_eq x v)
  rw [hfun_eq] at hderiv
  refine hderiv.congr_fderiv ?_
  have hG'_int : Integrable (G' x₀) volume :=
    hbound_int.mono' hG'_meas (h_bound.mono fun v hv ↦ hv x₀ (mem_ball_self zero_lt_one))
  ext h
  rw [ContinuousLinearMap.integral_apply hG'_int h, innerSL_apply_apply]
  have hG'_apply : ∀ v, G' x₀ v h =
      gaussianKernel S (v - x₀) * (2 * f v * ⟪Linv (v - x₀), Linv h⟫) := fun v ↦ by
    simp only [G', smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← hkern_eq x₀ v]; ring
  have hcongr_v : (∫ v : EuclideanSpace ℝ (Fin d), G' x₀ v h) =
      ∫ v : EuclideanSpace ℝ (Fin d),
        (ENNReal.ofReal (gaussianKernel S (v - x₀))).toReal • (2 * f v * ⟪Linv (v - x₀), Linv h⟫) :=
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only
      have hk_nn : 0 ≤ gaussianKernel S (v - x₀) := by rw [gaussianKernel_def]; positivity
      rw [hG'_apply v, ENNReal.toReal_ofReal hk_nn, smul_eq_mul])
  have hint_w : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ 2 * f v * ⟪Linv (v - x₀), Linv h⟫)
      ((gaussianWeightMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ x₀ + A u)) := by
    rw [hmap, integrable_withDensity_iff (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint_apply : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ G' x₀ v h) volume := by
      refine (hG'_int.norm.mul_const ‖h‖).mono' ?_ (.of_forall fun v ↦ (G' x₀ v).le_opNorm h)
      have hrew : (fun v ↦ G' x₀ v h) = fun v ↦ f v * ((2 * c * Real.exp (-‖Linv (v - x₀)‖ ^ 2)) *
          ⟪Linv (v - x₀), Linv h⟫) := by
        ext v; simp only [G', smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply]; ring
      rw [hrew]; exact hf.aestronglyMeasurable.mul (by fun_prop)
    refine hint_apply.congr (.of_forall fun v ↦ ?_)
    dsimp only
    have hk_nn : 0 ≤ gaussianKernel S (v - x₀) := by rw [gaussianKernel_def]; positivity
    rw [hG'_apply v, ENNReal.toReal_ofReal hk_nn]; ring
  rw [hcongr_v, ← integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← hmap, integral_map (by fun_prop) hint_w.aestronglyMeasurable]
  have hcongr_u : (∫ u : EuclideanSpace ℝ (Fin d),
      2 * f (x₀ + A u) * ⟪Linv ((x₀ + A u) - x₀), Linv h⟫ ∂(gaussianWeightMeasure d)) =
      ∫ u : EuclideanSpace ℝ (Fin d),
        2 * ⟪(f (x₀ + S.toEuclideanLin u)) • u, Linv h⟫ ∂(gaussianWeightMeasure d) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
    have hAu : A u = S.toEuclideanLin u := by simp [A]
    have hLinv_u : Linv ((x₀ + A u) - x₀) = u := by
      rw [add_sub_cancel_left]; change S⁻¹.toEuclideanLin (A u) = u
      rw [← Matrix.toEuclideanCLE_symm_apply S hSdet]; exact A.symm_apply_apply u
    rw [hLinv_u, hAu, real_inner_smul_left]; ring
  rw [hcongr_u, integral_gaussianWeightMeasure, smul_eq_mul]
  have hint_vec := integrable_gaussianSmooth_zeroOrder_of_bound hf hbound S x₀
  have hlin_comm : (∫ u : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖u‖ ^ 2) • (2 * ⟪(f (x₀ + S.toEuclideanLin u)) • u, Linv h⟫)) =
      2 * ⟪∫ u : EuclideanSpace ℝ (Fin d),
        (f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u, Linv h⟫ := by
    calc (∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (-‖u‖ ^ 2) • (2 * ⟪(f (x₀ + S.toEuclideanLin u)) • u, Linv h⟫))
        = ∫ u : EuclideanSpace ℝ (Fin d),
            2 * (innerSL ℝ (Linv h))
              ((f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) :=
          integral_congr_ae (.of_forall fun u ↦ by
            simp [innerSL_apply_apply, real_inner_comm (Linv h), real_inner_smul_right,
              smul_eq_mul]; ring)
      _ = 2 * ∫ u : EuclideanSpace ℝ (Fin d),
            (innerSL ℝ (Linv h)) ((f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) :=
          integral_const_mul _ _
      _ = 2 * ⟪∫ u : EuclideanSpace ℝ (Fin d),
            (f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u, Linv h⟫ := by
          rw [(innerSL ℝ (Linv h)).integral_comp_comm hint_vec, innerSL_apply_apply,
            real_inner_comm]
  rw [hlin_comm, gaussianSmoothZeroOrderGrad_def, real_inner_smul_left]
  have hadj : ⟪∫ u : EuclideanSpace ℝ (Fin d),
      (f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u, Linv h⟫ =
      ⟪S⁻¹.toEuclideanLin (∫ u : EuclideanSpace ℝ (Fin d),
        (f (x₀ + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u), h⟫ := by
    have hSinv_symm : (S⁻¹).conjTranspose = S⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hSsymm.eq]
    change ⟪_, S⁻¹.toEuclideanLin h⟫ = ⟪S⁻¹.toEuclideanLin _, h⟫
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hSinv_symm]
  rw [hadj]; ring

/-- On `EuclideanSpace ℝ (Fin d)`, the gradient of `gaussianSmooth S f` for symmetric invertible
`S` and measurable `f` with quadratic growth equals `gaussianSmoothZeroOrderGrad S f x`. -/
theorem gradient_gaussianSmooth_eq_zeroOrder {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gaussianSmooth S f) x = gaussianSmoothZeroOrderGrad S f x :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_gaussianSmooth_zeroOrder_of_bound hSsymm hSdet hf hbound x).congr_fderiv
      (by ext v; simp))).gradient

/-- Zero-order differentiation under the integral sign for globally `M`-Lipschitz `f`. -/
theorem hasFDerivAt_gaussianSmooth_zeroOrder_of_lipschitzWith {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) {M : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith M f) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianSmooth S f) (innerSL ℝ (gaussianSmoothZeroOrderGrad S f x₀)) x₀ := by
  refine hasFDerivAt_gaussianSmooth_zeroOrder_of_bound hSsymm hSdet hf.continuous.measurable
    (C₀ := |f 0|) (C₁ := M) (C₂ := 0) (fun v ↦ ?_) x₀
  have hlip : |f v - f 0| ≤ (M : ℝ) * ‖v‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul v 0
  linarith [abs_sub_abs_le_abs_sub (f v) (f 0)]

/-- On `EuclideanSpace ℝ (Fin d)`, the gradient of `gaussianSmooth S f` for globally `M`-Lipschitz
`f` equals `gaussianSmoothZeroOrderGrad S f x`. -/
theorem gradient_gaussianSmooth_of_lipschitzWith {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) {M : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith M f) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gaussianSmooth S f) x = gaussianSmoothZeroOrderGrad S f x :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_gaussianSmooth_zeroOrder_of_lipschitzWith hSsymm hSdet hf x).congr_fderiv
      (by ext v; simp))).gradient

/-- Equivalence between first-order and zero-order smoothed gradients for `L`-smooth `f`. -/
theorem gradient_gaussianSmooth_eq_zeroOrder_of_hasLipschitzGrad {S : Matrix (Fin d) (Fin d) ℝ}
    (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothGrad S gradf x = gaussianSmoothZeroOrderGrad S f x := by
  rw [← gradient_gaussianSmooth_of_hasLipschitzGrad hf S x]
  exact gradient_gaussianSmooth_eq_zeroOrder hSsymm hSdet hf.continuous.measurable
    (quadratic_growth_of_hasLipschitzGrad hf) x

/-- Every everywhere-defined gradient field `gradf` of `f : EuclideanSpace ℝ (Fin d) → ℝ` is Borel
measurable as a pointwise limit of continuous directional difference quotients. -/
theorem measurable_of_hasGradientAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x, HasGradientAt f (gradf x) x) : Measurable gradf := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hf x)).differentiableAt.continuousAt
  have hcoord : ∀ i : Fin d, Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ gradf x i) := by
    intro i
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let dq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n x ↦ ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • e) - f x)
    have hdq_meas : ∀ n : ℕ, Measurable (dq n) := fun n ↦
      (continuous_const.mul ((hf_cont.comp (continuous_id.add continuous_const)).sub
        hf_cont)).measurable
    refine measurable_of_tendsto_metrizable hdq_meas (tendsto_pi_nhds.2 fun x ↦ ?_)
    have hfd : HasFDerivAt f (innerSL ℝ (gradf x)) (x + (0 : ℝ) • e) := by
      simpa using (hasGradientAt_iff_hasFDerivAt.1 (hf x)).congr_fderiv (by ext v; simp)
    have hline : HasFDerivAt (fun t : ℝ ↦ x + t • e)
        ((1 : ℝ →L[ℝ] ℝ).smulRight e) (0 : ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (gradf x i) 0 := by
      have hc := (hfd.comp (0 : ℝ) hline).hasDerivAt
      simpa [Function.comp_def, e, EuclideanSpace.inner_single_right] using hc
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _,
         .of_forall fun n ↦ mem_compl_singleton_iff.2 (inv_ne_zero (by positivity))⟩
    have hlim := hd0.tendsto_slope_zero.comp hseq
    refine hlim.congr fun n ↦ ?_
    simp [dq, inv_inv]
  have heq : gradf = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun x i ↦ gradf x i := by
    ext x i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.2 hcoord)

private lemma abs_sub_le_of_bounded_grad {M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x, HasGradientAt f (gradf x) x) (hM : ∀ x, ‖gradf x‖ ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) : |f x - f y| ≤ M * ‖x - y‖ := by
  have hfd : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivWithinAt f (innerSL ℝ (gradf z)) univ z := fun z _ ↦
    ((hasGradientAt_iff_hasFDerivAt.1 (hf z)).congr_fderiv (by ext v; simp)).hasFDerivWithinAt
  have hbd : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin d))), ‖innerSL ℝ (gradf z)‖ ≤ M :=
    fun z _ ↦ (innerSL_apply_norm (𝕜 := ℝ) (gradf z)).le.trans (hM z)
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hbd convex_univ (mem_univ y)
      (mem_univ x)

/-- Gaussian-weighted integrability of `x + S u` for any differentiable `f` with globally bounded
gradient. -/
theorem integrable_gaussianSmooth_of_bounded_grad {M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x, HasGradientAt f (gradf x) x) (hM : ∀ x, ‖gradf x‖ ≤ M)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun z ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hf z)).differentiableAt.continuousAt
  refine integrable_gaussianSmooth_of_bound hf_cont.measurable
    (C₀ := |f 0|) (C₁ := M) (C₂ := 0) (fun v ↦ ?_) S x
  have hlip := abs_sub_le_of_bounded_grad hf hM v 0
  rw [sub_zero] at hlip
  linarith [abs_sub_abs_le_abs_sub (f v) (f 0)]

/-- Differentiation under the integral sign for any differentiable `f` with globally bounded
gradient `gradf` (without requiring `gradf` to be Lipschitz) and any matrix `S`. -/
theorem hasFDerivAt_gaussianSmooth_of_bounded_grad {M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x, HasGradientAt f (gradf x) x) (hM : ∀ x, ‖gradf x‖ ≤ M)
    (S : Matrix (Fin d) (Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianSmooth S f) (innerSL ℝ (gaussianSmoothGrad S gradf x₀)) x₀ := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun z ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hf z)).differentiableAt.continuousAt
  have hg_meas : Measurable gradf := measurable_of_hasGradientAt hf
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x u ↦ f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun u ↦ Real.exp (-‖u‖ ^ 2) • innerSL ℝ (gradf (x₀ + S.toEuclideanLin u))
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ M * Real.exp (-‖u‖ ^ 2)
  have hb_int : Integrable b volume := (integrable_exp_neg_norm_sq d).const_mul M
  have hF_meas : ∀ x ∈ ball x₀ 1, AEStronglyMeasurable (F x) volume := fun x _ ↦
    ((hf_cont.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable F' volume :=
    (((continuous_exp.comp (by fun_prop)).measurable).smul
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.measurable.comp
        (hg_meas.comp (by fun_prop)))).aestronglyMeasurable
  have h_lip : ∀ᵐ u ∂volume, ∀ x ∈ ball x₀ 1, ‖F x u - F x₀ u‖ ≤ b u * ‖x - x₀‖ := by
    refine .of_forall fun u x _ ↦ ?_
    dsimp only [F, b]
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff := abs_sub_le_of_bounded_grad hf hM (x + S.toEuclideanLin u)
      (x₀ + S.toEuclideanLin u)
    rw [show (x + S.toEuclideanLin u) - (x₀ + S.toEuclideanLin u) = x - x₀ from by abel] at hdiff
    exact (mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le).trans_eq (by ring)
  have h_diff : ∀ᵐ u ∂volume, HasFDerivAt (F · u) (F' u) x₀ := by
    refine .of_forall fun u ↦ ?_
    have hfd : HasFDerivAt f (innerSL ℝ (gradf (x₀ + S.toEuclideanLin u)))
        (x₀ + S.toEuclideanLin u) :=
      (hasGradientAt_iff_hasFDerivAt.1 (hf (x₀ + S.toEuclideanLin u))).congr_fderiv
        (by ext v; simp)
    have hadd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x + S.toEuclideanLin u)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x₀ :=
      (hasFDerivAt_id x₀).add_const (S.toEuclideanLin u)
    have hcomp := (hfd.comp x₀ hadd).congr_fderiv (ContinuousLinearMap.comp_id _)
    exact (hcomp.mul_const (Real.exp (-‖u‖ ^ 2))).congr_fderiv (by ext v; simp [F'])
  obtain ⟨hF'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (ball_mem_nhds x₀ zero_lt_one) hF_meas
    (integrable_gaussianSmooth_of_bounded_grad hf hM S x₀) hF'_meas h_lip hb_int h_diff
  rw [show gaussianSmooth S f =
      ((Real.pi : ℝ) ^ (-(d : ℝ) / 2) • fun x ↦ ∫ u : EuclideanSpace ℝ (Fin d), F x u) from
    funext fun x ↦ gaussianSmooth_def S f x]
  refine (hderiv.const_smul ((Real.pi : ℝ) ^ (-(d : ℝ) / 2))).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [ContinuousLinearMap.integral_apply hF'_int v, gaussianSmoothGrad_def, real_inner_smul_left]
  have hint_g : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u)) volume := by
    refine hb_int.mono'
      (((continuous_exp.comp (by fun_prop)).measurable).smul
        (hg_meas.comp (by fun_prop))).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    dsimp only [b]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
  have hcomm : ⟪∫ u : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u), v⟫ =
      ∫ u : EuclideanSpace ℝ (Fin d), F' u v := by
    calc ⟪∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u), v⟫
        = (innerSL ℝ v) (∫ u : EuclideanSpace ℝ (Fin d),
            Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u)) := by
          rw [innerSL_apply_apply, real_inner_comm]
      _ = ∫ u : EuclideanSpace ℝ (Fin d),
            (innerSL ℝ v) (Real.exp (-‖u‖ ^ 2) • gradf (x₀ + S.toEuclideanLin u)) :=
          ((innerSL ℝ v).integral_comp_comm hint_g).symm
      _ = ∫ u : EuclideanSpace ℝ (Fin d), F' u v :=
          integral_congr_ae (.of_forall fun u ↦ by simp [F', real_inner_comm v])
  rw [hcomm]

/-- Gradient identity `gradient (gaussianSmooth S f) x = gaussianSmoothGrad S gradf x` for any
differentiable `f` with globally bounded gradient `gradf`. -/
theorem gradient_gaussianSmooth_of_bounded_grad {M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x, HasGradientAt f (gradf x) x) (hM : ∀ x, ‖gradf x‖ ≤ M)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gaussianSmooth S f) x = gaussianSmoothGrad S gradf x :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_gaussianSmooth_of_bounded_grad hf hM S x).congr_fderiv
      (by ext v; simp))).gradient

/-- Uniform gradient norm bound `‖gradf y‖ ≤ M` is preserved by `gaussianSmoothGrad S gradf` for
every measurable gradient field `gradf`. -/
theorem norm_gaussianSmoothGrad_le_of_bounded_grad {M : ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_meas : Measurable gradf) (hM : ∀ y, ‖gradf y‖ ≤ M)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x‖ ≤ M := by
  rw [gaussianSmoothGrad_def, ← integral_gaussianWeightMeasure]
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖gradf (x + S.toEuclideanLin u)‖)
      (gaussianWeightMeasure d) :=
    (integrable_const M).mono'
      ((hg_meas.comp (by fun_prop)).norm).aestronglyMeasurable
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hM _)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono := integral_mono hint (integrable_const M) fun u ↦ hM _
  rwa [integral_const, probReal_univ, one_smul] at hmono

end Differentiation

end Papers.arxiv_2411_11747

end
