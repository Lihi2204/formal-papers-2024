/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v1), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2403_02051.Assumptions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Real

/-!
# Regularity and Dissipativity Constants for Ridge and Logistic Regression

This module formalizes Appendix A of `arXiv:2403.02051v1`, deriving explicit pseudo-Lipschitz
gradient and uniform dissipativity constants for ridge regression (Proposition 13) and
$\ell_2$-regularized logistic regression (Proposition 14), together with concrete non-degenerate
realizable linear-regression models satisfying `IsPseudoLipschitzGrad`, `IsDissipativeLoss`, and
`HasUniversalStablePoint` simultaneously.

## Main declarations

* `Papers.«arxiv-2403.02051».RidgeData`, `Papers.«arxiv-2403.02051».ridgeLoss`,
  `Papers.«arxiv-2403.02051».gradient_ridgeLoss`: input-output pair $x = (a, b)$ with Euclidean
  joint norm, ridge regression loss, and its explicit gradient.
* `Papers.«arxiv-2403.02051».prop_ridge_regression_bounded`,
  `Papers.«arxiv-2403.02051».prop_ridge_regression_prob`: bounded-domain and high-probability
  forms of Proposition 13.
* `Papers.«arxiv-2403.02051».logisticLoss`, `Papers.«arxiv-2403.02051».logisticLoss_feature_label`,
  `Papers.«arxiv-2403.02051».gradient_logisticLoss`, `Papers.«arxiv-2403.02051».prop_log_reg`:
  $\ell_2$-regularized logistic regression loss, feature-label product reduction, explicit
  gradient, and Proposition 14.
* `Papers.«arxiv-2403.02051».RealizableRidgeBall`, `Papers.«arxiv-2403.02051».centeredRidgeLoss`,
  `Papers.«arxiv-2403.02051».prop_ridge_regression_realizable_zero`,
  `Papers.«arxiv-2403.02051».prop_centeredRidge_realizable`,
  `Papers.«arxiv-2403.02051».realizableRidge_d2_nonvacuity`: nontrivial bounded realizable ridge
  regression domains and joint verification of `IsPseudoLipschitzGrad`, `IsDissipativeLoss`, and
  `HasUniversalStablePoint`.

## Source correspondence

`main.tex` (`arXiv:2403.02051v1`):
* Proposition 13 (lines 719–750): `RidgeData`, `ridgeLoss`, `gradient_ridgeLoss`,
  `prop_ridge_regression_bounded`, `prop_ridge_regression_prob`.
* Proposition 14 (lines 756–820): `logisticLoss`, `logisticLoss_feature_label`,
  `gradient_logisticLoss`, `abs_sub_le_abs_log_sub_of_mem_Ioo`, `abs_log_one_add_exp_sub_le`,
  `lipschitzWith_log_one_add_exp`, `prop_log_reg`.

## Formalization notes

None in Appendix A beyond the global convention $K \ge 0$ in Assumption 2 recorded in
`Papers/arxiv-2403.02051/Assumptions.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Proposition 13: Ridge Regression Constants -/

section RidgeRegression

/-- Input-output data pair $x = (a, b) \in \mathbb{R}^d \times \mathbb{R}$ equipped with the joint
Euclidean norm $\|x\| = \sqrt{\|a\|^2 + |b|^2}$ (Proposition 13). -/
abbrev RidgeData (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

/-- Joint Euclidean norm formula $\|x\| = \sqrt{\|a\|^2 + |b|^2}$ on `RidgeData d`. -/
theorem ridgeData_norm_eq {d : ℕ} (x : RidgeData d) :
    ‖x‖ = Real.sqrt (‖(WithLp.ofLp x).1‖ ^ 2 + |(WithLp.ofLp x).2| ^ 2) := by
  simpa only [WithLp.ofLp_fst, WithLp.ofLp_snd, Real.norm_eq_abs] using WithLp.prod_norm_eq_of_L2 x

private lemma ridgeData_norm_fst_sub_le {d : ℕ} (x x' : RidgeData d) :
    ‖(WithLp.ofLp x).1 - (WithLp.ofLp x').1‖ ≤ dist x x' := by
  simpa only [WithLp.ofLp_fst, dist_eq_norm] using WithLp.dist_fst_le x x'

private lemma ridgeData_abs_snd_sub_le {d : ℕ} (x x' : RidgeData d) :
    |(WithLp.ofLp x).2 - (WithLp.ofLp x').2| ≤ dist x x' := by
  simpa only [WithLp.ofLp_snd, Real.dist_eq] using WithLp.dist_snd_le x x'

private lemma ridgeData_norm_fst_le {d : ℕ} (x : RidgeData d) : ‖(WithLp.ofLp x).1‖ ≤ ‖x‖ := by
  simpa using ridgeData_norm_fst_sub_le x 0

private lemma ridgeData_abs_snd_le {d : ℕ} (x : RidgeData d) : |(WithLp.ofLp x).2| ≤ ‖x‖ := by
  simpa using ridgeData_abs_snd_sub_le x 0

/-- Ridge regression per-sample quadratic loss
$f(\theta, x) = \frac{1}{2} (\langle \theta, a \rangle - b)^2 + \frac{\lambda}{2} \|\theta\|^2$
for $x = (a, b) \in \mathrm{RidgeData}(d)$ (Proposition 13). -/
def ridgeLoss {d : ℕ} (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : RidgeData d) : ℝ :=
  (1 / 2 : ℝ) * (⟪θ, (WithLp.ofLp x).1⟫ - (WithLp.ofLp x).2) ^ 2 + (lam / 2) * ‖θ‖ ^ 2

/-- Definitional unfolding for `ridgeLoss`. -/
theorem ridgeLoss_def {d : ℕ} (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : RidgeData d) :
    ridgeLoss lam θ x =
      (1 / 2 : ℝ) * (⟪θ, (WithLp.ofLp x).1⟫ - (WithLp.ofLp x).2) ^ 2 +
        (lam / 2) * ‖θ‖ ^ 2 := by rfl

/-- Ridge regression quadratic loss with $\ell_2$ regularization centered at $\vartheta_\star$:
$f_{\vartheta_\star}(\theta, x) = \frac{1}{2} (\langle \theta, a \rangle - b)^2 +
  \frac{\lambda}{2} \|\theta - \vartheta_\star\|^2$. -/
def centeredRidgeLoss {d : ℕ} (lam : ℝ) (θstar θ : EuclideanSpace ℝ (Fin d))
    (x : RidgeData d) : ℝ :=
  (1 / 2 : ℝ) * (⟪θ, (WithLp.ofLp x).1⟫ - (WithLp.ofLp x).2) ^ 2 +
    (lam / 2) * ‖θ - θstar‖ ^ 2

/-- Definitional unfolding for `centeredRidgeLoss`. -/
theorem centeredRidgeLoss_def {d : ℕ} (lam : ℝ) (θstar θ : EuclideanSpace ℝ (Fin d))
    (x : RidgeData d) :
    centeredRidgeLoss lam θstar θ x =
      (1 / 2 : ℝ) * (⟪θ, (WithLp.ofLp x).1⟫ - (WithLp.ofLp x).2) ^ 2 +
        (lam / 2) * ‖θ - θstar‖ ^ 2 := by rfl

/-- At $\vartheta_\star = 0$, `centeredRidgeLoss` coincides with `ridgeLoss`. -/
@[simp]
theorem centeredRidgeLoss_zero {d : ℕ} (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (x : RidgeData d) : centeredRidgeLoss lam 0 θ x = ridgeLoss lam θ x := by
  simp [centeredRidgeLoss_def, ridgeLoss_def]

private lemma hasGradientAt_centeredRidgeLoss {d : ℕ} (lam : ℝ)
    (θstar θ : EuclideanSpace ℝ (Fin d)) (x : RidgeData d) :
    HasGradientAt (fun w ↦ centeredRidgeLoss lam θstar w x)
      ((⟪θ, (WithLp.ofLp x).1⟫ - (WithLp.ofLp x).2) • (WithLp.ofLp x).1 +
        lam • (θ - θstar)) θ := by
  let a : EuclideanSpace ℝ (Fin d) := (WithLp.ofLp x).1
  let b : ℝ := (WithLp.ofLp x).2
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, a⟫ - b) (innerSL ℝ a) θ := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, a⟫ - b) = fun w ↦ innerSL ℝ a w - b := by
      ext w; simp [real_inner_comm]
    rw [heq]; exact (innerSL ℝ a).hasFDerivAt.sub_const b
  have hsq : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (⟪θ, a⟫ - b) (⟪θ, a⟫ - b) :=
    ((hasDerivAt_pow 2 (⟪θ, a⟫ - b)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (⟪w, a⟫ - b) ^ 2)
      ((⟪θ, a⟫ - b) • innerSL ℝ a) θ := by
    simpa only [Function.comp_def] using hsq.comp_hasFDerivAt θ hlin
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖w - θstar‖ ^ 2)
      ((lam / 2) • (2 • (innerSL ℝ (θ - θstar)).comp (ContinuousLinearMap.id ℝ _))) θ := by
    simpa [smul_eq_mul] using
      (((hasFDerivAt_id θ).sub_const θstar).norm_sq).const_mul (lam / 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.add h2).congr_fderiv ?_
  ext h
  simp only [a, b, add_apply, smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

/-- Differentiability of `centeredRidgeLoss` in $\theta$. -/
theorem differentiable_centeredRidgeLoss {d : ℕ} (lam : ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (x : RidgeData d) :
    Differentiable ℝ (fun w ↦ centeredRidgeLoss lam θstar w x) :=
  fun θ ↦ (hasGradientAt_centeredRidgeLoss lam θstar θ x).differentiableAt

/-- Explicit gradient of `centeredRidgeLoss`. -/
theorem gradient_centeredRidgeLoss {d : ℕ} (lam : ℝ)
    (θstar θ : EuclideanSpace ℝ (Fin d)) (x : RidgeData d) :
    gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ =
      (⟪θ, (WithLp.ofLp x).1⟫ - (WithLp.ofLp x).2) • (WithLp.ofLp x).1 +
        lam • (θ - θstar) :=
  (hasGradientAt_centeredRidgeLoss lam θstar θ x).gradient

/-- Differentiability of `ridgeLoss` in $\theta$. -/
theorem differentiable_ridgeLoss {d : ℕ} (lam : ℝ) (x : RidgeData d) :
    Differentiable ℝ (fun w ↦ ridgeLoss lam w x) := by
  simpa only [centeredRidgeLoss_zero] using differentiable_centeredRidgeLoss lam 0 x

/-- Explicit gradient of `ridgeLoss` matching line 723 of `main.tex`:
$\nabla_\theta f(\theta, (a, b)) = (\langle \theta, a \rangle - b) a + \lambda \theta$. -/
theorem gradient_ridgeLoss {d : ℕ} (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : RidgeData d) :
    gradient (fun w ↦ ridgeLoss lam w x) θ =
      (⟪θ, (WithLp.ofLp x).1⟫ - (WithLp.ofLp x).2) • (WithLp.ofLp x).1 + lam • θ := by
  simpa only [centeredRidgeLoss_zero, sub_zero] using gradient_centeredRidgeLoss lam 0 θ x

private lemma norm_gradient_centeredRidgeLoss_sub_le {d : ℕ} {lam R_p : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ R_p) (θstar θ θ' : EuclideanSpace ℝ (Fin d))
    {x x' : RidgeData d} (hx : ‖x‖ ≤ R_p) (hx' : ‖x'‖ ≤ R_p) :
    ‖gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ -
        gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ'‖ ≤
      (R_p ^ 2 + lam) * ‖θ - θ'‖ + 2 * R_p * dist x x' * (‖θ‖ + ‖θ'‖ + 1) := by
  let a := (WithLp.ofLp x).1; let b := (WithLp.ofLp x).2
  let a' := (WithLp.ofLp x').1; let b' := (WithLp.ofLp x').2
  have ha : ‖a‖ ≤ R_p := (ridgeData_norm_fst_le x).trans hx
  have hb : |b| ≤ R_p := (ridgeData_abs_snd_le x).trans hx
  have ha' : ‖a'‖ ≤ R_p := (ridgeData_norm_fst_le x').trans hx'
  have hadist : ‖a - a'‖ ≤ dist x x' := ridgeData_norm_fst_sub_le x x'
  have hbdist : |b - b'| ≤ dist x x' := ridgeData_abs_snd_sub_le x x'
  have hterm1 : ‖gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ -
        gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ‖ ≤
      2 * R_p * dist x x' * (‖θ‖ + 1) := by
    have hdecomp : gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ -
          gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ =
        (⟪θ, a⟫ • (a - a') + ⟪θ, a - a'⟫ • a') - (b • (a - a') + (b - b') • a') := by
      rw [gradient_centeredRidgeLoss, gradient_centeredRidgeLoss]
      simp only [a, b, a', b', inner_sub_right, sub_smul, smul_sub]; abel
    have h11 : ‖⟪θ, a⟫ • (a - a')‖ ≤ (‖θ‖ * R_p) * dist x x' := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm θ a) (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) hadist (norm_nonneg _)
          (by positivity))
    have h12 : ‖⟪θ, a - a'⟫ • a'‖ ≤ (‖θ‖ * dist x x') * R_p := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm θ (a - a')) (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hadist (norm_nonneg _)) ha' (norm_nonneg _)
          (by positivity))
    have h13 : ‖b • (a - a')‖ ≤ R_p * dist x x' := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hb hadist (norm_nonneg _) hR
    have h14 : ‖(b - b') • a'‖ ≤ dist x x' * R_p := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hbdist ha' (norm_nonneg _) dist_nonneg
    rw [hdecomp]
    have htri := (norm_sub_le (⟪θ, a⟫ • (a - a') + ⟪θ, a - a'⟫ • a')
      (b • (a - a') + (b - b') • a')).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    linarith
  have hterm2 : ‖gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ -
        gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ'‖ ≤
      (R_p ^ 2 + lam) * ‖θ - θ'‖ := by
    have hdecomp : gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ -
          gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ' =
        ⟪θ - θ', a'⟫ • a' + lam • (θ - θ') := by
      rw [gradient_centeredRidgeLoss, gradient_centeredRidgeLoss]
      simp only [a', inner_sub_left, sub_smul, smul_sub]; abel
    rw [hdecomp]
    have htri : ‖⟪θ - θ', a'⟫ • a' + lam • (θ - θ')‖ ≤
        |⟪θ - θ', a'⟫| * ‖a'‖ + lam * ‖θ - θ'‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hlam] using
        norm_add_le (⟪θ - θ', a'⟫ • a') (lam • (θ - θ'))
    have hcs : |⟪θ - θ', a'⟫| * ‖a'‖ ≤ (‖θ - θ'‖ * R_p) * R_p :=
      (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (θ - θ') a') (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ha' (norm_nonneg _)) ha' (norm_nonneg _)
          (by positivity))
    linarith
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ)
    (gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ)
    (gradient (fun w ↦ centeredRidgeLoss lam θstar w x') θ')
  have hextra : 0 ≤ 2 * R_p * dist x x' * ‖θ'‖ := by positivity
  linarith

private lemma norm_gradient_centeredRidgeLoss_zero_le {d : ℕ} {lam R_p : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ R_p) (θstar : EuclideanSpace ℝ (Fin d))
    {x : RidgeData d} (hx : ‖x‖ ≤ R_p) :
    ‖gradient (fun w ↦ centeredRidgeLoss lam θstar w x) 0‖ ≤ R_p ^ 2 + lam * ‖θstar‖ := by
  rw [gradient_centeredRidgeLoss, inner_zero_left, zero_sub, zero_sub]
  have htri : ‖(-(WithLp.ofLp x).2) • (WithLp.ofLp x).1 + lam • (-θstar)‖ ≤
      |(WithLp.ofLp x).2| * ‖(WithLp.ofLp x).1‖ + lam * ‖θstar‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_of_nonneg hlam, norm_neg] using
      norm_add_le ((-(WithLp.ofLp x).2) • (WithLp.ofLp x).1) (lam • (-θstar))
  have hmul := mul_le_mul ((ridgeData_abs_snd_le x).trans hx) ((ridgeData_norm_fst_le x).trans hx)
    (norm_nonneg _) hR
  linarith

private lemma inner_gradient_centeredRidgeLoss_sub {d : ℕ} {lam K : ℝ} (hK : 0 ≤ K)
    (θstar θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : RidgeData d) :
    lam * ‖θ₁ - θ₂‖ ^ 2 - K ≤
      ⟪gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ₁ -
        gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ₂, θ₁ - θ₂⟫ := by
  have hdecomp : gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ₁ -
        gradient (fun w ↦ centeredRidgeLoss lam θstar w x) θ₂ =
      ⟪θ₁ - θ₂, (WithLp.ofLp x).1⟫ • (WithLp.ofLp x).1 + lam • (θ₁ - θ₂) := by
    rw [gradient_centeredRidgeLoss, gradient_centeredRidgeLoss]
    simp only [inner_sub_left, sub_smul, smul_sub]; abel
  rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (WithLp.ofLp x).1 (θ₁ - θ₂), real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ⟪θ₁ - θ₂, (WithLp.ofLp x).1⟫]

/-- **Proposition 13 (Bounded-Ball Version)**:
on the closed ball $\mathcal{X} = \overline{B}(0, R_p) \subseteq \mathrm{RidgeData}(d)$ with
$\lambda > 0$, $R_p > 0$, and $K \ge 0$, ridge regression satisfies `IsPseudoLipschitzGrad` with
$K_1 = R_p^2 + \lambda$ and $K_2 = 2 R_p$ and `IsDissipativeLoss` with $B = R_p^2$, $m = \lambda$,
and $K$. -/
theorem prop_ridge_regression_bounded {d : ℕ} {lam R_p K : ℝ}
    (hlam : 0 < lam) (hR : 0 < R_p) (hK : 0 ≤ K) :
    IsPseudoLipschitzGrad
      (fun θ (x : Metric.closedBall (0 : RidgeData d) R_p) ↦ ridgeLoss lam θ x.1)
      (R_p ^ 2 + lam) (2 * R_p) ∧
    IsDissipativeLoss
      (fun θ (x : Metric.closedBall (0 : RidgeData d) R_p) ↦ ridgeLoss lam θ x.1)
      (R_p ^ 2) lam K := by
  rw [isPseudoLipschitzGrad_iff, isDissipativeLoss_iff]
  refine ⟨⟨by positivity, by positivity, fun x ↦ differentiable_ridgeLoss lam x.1,
    fun θ θ' x x' ↦ ?_⟩,
    ⟨by positivity, hlam, hK, fun x ↦ differentiable_ridgeLoss lam x.1, fun x ↦ ?_,
      fun θ₁ θ₂ x ↦ ?_⟩⟩
  · simpa only [centeredRidgeLoss_zero, Subtype.dist_eq] using
      norm_gradient_centeredRidgeLoss_sub_le hlam.le hR.le 0 θ θ'
        (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp x'.2)
  · simpa only [centeredRidgeLoss_zero, norm_zero, mul_zero, add_zero] using
      norm_gradient_centeredRidgeLoss_zero_le hlam.le hR.le 0 (mem_closedBall_zero_iff.mp x.2)
  · simpa only [centeredRidgeLoss_zero] using
      inner_gradient_centeredRidgeLoss_sub hK 0 θ₁ θ₂ x.1

private lemma measureReal_inter_ge_one_sub_two_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω} {p : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPA : 1 - p ≤ P.real A) (hPB : 1 - p ≤ P.real B) :
    1 - 2 * p ≤ P.real (A ∩ B) := by
  have hAB : P.real (A ∩ B)ᶜ = 1 - P.real (A ∩ B) := by
    simpa only [probReal_univ] using measureReal_compl (μ := P) (hA.inter hB)
  have hA' : P.real Aᶜ = 1 - P.real A := by
    simpa only [probReal_univ] using measureReal_compl (μ := P) hA
  have hB' : P.real Bᶜ = 1 - P.real B := by
    simpa only [probReal_univ] using measureReal_compl (μ := P) hB
  have hunion : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
    rw [compl_inter]; exact measureReal_union_le Aᶜ Bᶜ
  linarith

/-- **Proposition 13 (High-Probability Version)** (`main.tex` lines 719–721): if measurable random
data pairs $X, \hat{X} : \Omega \to \mathrm{RidgeData}(d)$ on a probability space $(\Omega, P)$
satisfy $P(\|X\| \le R_p) \ge 1 - p$ and $P(\|\hat{X}\| \le R_p) \ge 1 - p$ with $R_p > 0$,
$\lambda > 0$, and $K \ge 0$, then the pseudo-Lipschitz gradient bound (Assumption 1) with
$K_1 = R_p^2 + \lambda > 0$ and $K_2 = 2 R_p > 0$ holds with probability at least $1 - 2 p$, and
the dissipativity bounds (Assumption 2) with $B = R_p^2$, $m = \lambda > 0$, and $K \ge 0$
hold with probability at least $1 - p$. -/
theorem prop_ridge_regression_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X Xhat : Ω → RidgeData d}
    (hX : Measurable X) (hXhat : Measurable Xhat) {p R_p lam K : ℝ}
    (hR : 0 < R_p) (hlam : 0 < lam) (hK : 0 ≤ K)
    (hPX : 1 - p ≤ P.real {ω | ‖X ω‖ ≤ R_p})
    (hPXhat : 1 - p ≤ P.real {ω | ‖Xhat ω‖ ≤ R_p}) :
    0 < R_p ^ 2 + lam ∧ 0 < 2 * R_p ∧
      (∀ x : RidgeData d, Differentiable ℝ (fun w ↦ ridgeLoss lam w x)) ∧
      1 - 2 * p ≤ P.real {ω | ∀ θ θhat : EuclideanSpace ℝ (Fin d),
        ‖gradient (fun w ↦ ridgeLoss lam w (X ω)) θ -
            gradient (fun w ↦ ridgeLoss lam w (Xhat ω)) θhat‖ ≤
          (R_p ^ 2 + lam) * ‖θ - θhat‖ +
            2 * R_p * dist (X ω) (Xhat ω) * (‖θ‖ + ‖θhat‖ + 1)} ∧
      1 - p ≤ P.real {ω |
        ‖gradient (fun w ↦ ridgeLoss lam w (X ω)) 0‖ ≤ R_p ^ 2 ∧
        ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin d),
          lam * ‖θ₁ - θ₂‖ ^ 2 - K ≤
            ⟪gradient (fun w ↦ ridgeLoss lam w (X ω)) θ₁ -
              gradient (fun w ↦ ridgeLoss lam w (X ω)) θ₂, θ₁ - θ₂⟫} := by
  have hA : MeasurableSet {ω | ‖X ω‖ ≤ R_p} := measurableSet_Iic.preimage hX.norm
  have hB : MeasurableSet {ω | ‖Xhat ω‖ ≤ R_p} := measurableSet_Iic.preimage hXhat.norm
  refine ⟨by positivity, by positivity, differentiable_ridgeLoss lam, ?_, ?_⟩
  · refine (measureReal_inter_ge_one_sub_two_mul P hA hB hPX hPXhat).trans (measureReal_mono ?_)
    rintro ω ⟨hωX, hωXhat⟩ θ θhat
    simpa only [centeredRidgeLoss_zero] using
      norm_gradient_centeredRidgeLoss_sub_le hlam.le hR.le 0 θ θhat hωX hωXhat
  · refine hPX.trans (measureReal_mono ?_)
    intro ω hωX
    exact ⟨by simpa only [centeredRidgeLoss_zero, norm_zero, mul_zero, add_zero] using
        norm_gradient_centeredRidgeLoss_zero_le hlam.le hR.le 0 hωX,
      fun θ₁ θ₂ ↦ by simpa only [centeredRidgeLoss_zero] using
        inner_gradient_centeredRidgeLoss_sub hK 0 θ₁ θ₂ (X ω)⟩

end RidgeRegression

/-! ### 2. Proposition 14: $\ell_2$-Regularized Logistic Regression Constants -/

section LogisticRegression

/-- $\ell_2$-regularized logistic regression per-sample loss
$f(\theta, x) = \log(1 + \exp(-\langle x, \theta \rangle)) + \frac{\lambda}{2} \|\theta\|^2$
(Proposition 14). -/
def logisticLoss {d : ℕ} (lam : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + Real.exp (-⟪x, θ⟫)) + (lam / 2) * ‖θ‖ ^ 2

/-- Definitional unfolding for `logisticLoss`. -/
theorem logisticLoss_def {d : ℕ} (lam : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    logisticLoss lam θ x = Real.log (1 + Real.exp (-⟪x, θ⟫)) + (lam / 2) * ‖θ‖ ^ 2 := by rfl

/-- Feature-label product reduction from lines 756–763 of `main.tex`: for $u \in \mathbb{R}^d$ and
$z \in \{-1, 1\}$, $x = z \cdot u$ preserves both the logistic loss and $\|z \cdot u\| = \|u\|$. -/
theorem logisticLoss_feature_label {d : ℕ} (lam : ℝ) (θ u : EuclideanSpace ℝ (Fin d))
    {z : ℝ} (hz : z ∈ ({-1, 1} : Set ℝ)) :
    Real.log (1 + Real.exp (-z * ⟪u, θ⟫)) + (lam / 2) * ‖θ‖ ^ 2 =
      logisticLoss lam θ (z • u) ∧ ‖z • u‖ = ‖u‖ := by
  refine ⟨by rw [logisticLoss_def, real_inner_smul_left, neg_mul], ?_⟩
  rw [norm_smul, Real.norm_eq_abs]; rcases hz with rfl | rfl <;> simp

private lemma hasGradientAt_logisticLoss {d : ℕ} (lam : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w ↦ logisticLoss lam w x)
      ((-(Real.exp (-⟪x, θ⟫) / (1 + Real.exp (-⟪x, θ⟫)))) • x + lam • θ) θ := by
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -⟪x, w⟫) (-innerSL ℝ x) θ := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ -⟪x, w⟫) = fun w ↦ -innerSL ℝ x w := rfl
    rw [heq]; exact (innerSL ℝ x).hasFDerivAt.neg
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + Real.exp (-⟪x, w⟫)))
      ((Real.exp (-⟪x, θ⟫) / (1 + Real.exp (-⟪x, θ⟫))) • (-innerSL ℝ x)) θ := by
    simpa only [Function.comp_def] using
      (((Real.hasDerivAt_exp (-⟪x, θ⟫)).const_add 1).log (by positivity)).comp_hasFDerivAt θ hlin
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖w‖ ^ 2)
      ((lam / 2) • (2 • innerSL ℝ θ)) θ := by
    simpa [smul_eq_mul] using ((hasStrictFDerivAt_norm_sq θ).hasFDerivAt).const_mul (lam / 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.add h2).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

/-- Differentiability of `logisticLoss` in $\theta$. -/
theorem differentiable_logisticLoss {d : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun w ↦ logisticLoss lam w x) :=
  fun θ ↦ (hasGradientAt_logisticLoss lam θ x).differentiableAt

/-- Explicit gradient of `logisticLoss` (Proposition 14, lines 781 and 800 of `main.tex`):
$\nabla_\theta f(\theta, x) = -\frac{\exp(-\langle x, \theta \rangle)}
  {1 + \exp(-\langle x, \theta \rangle)} x + \lambda \theta$. -/
theorem gradient_logisticLoss {d : ℕ} (lam : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun w ↦ logisticLoss lam w x) θ =
      (-(Real.exp (-⟪x, θ⟫) / (1 + Real.exp (-⟪x, θ⟫)))) • x + lam • θ :=
  (hasGradientAt_logisticLoss lam θ x).gradient

/-- Scalar logarithm expansion inequality on $(0, 1)$ from line 787 of `main.tex`:
for $0 < a < 1$ and $0 < b < 1$, $|a - b| \le |\log a - \log b|$. -/
theorem abs_sub_le_abs_log_sub_of_mem_Ioo {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    |a - b| ≤ |Real.log a - Real.log b| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Iio (0 : ℝ)) (C := 1)
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t (ht : t < 0) ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos t).le]; exact Real.exp_le_one_iff.mpr ht.le)
    (convex_Iio 0) (Real.log_neg hb0 hb1) (Real.log_neg ha0 ha1)
  simpa only [Real.exp_log ha0, Real.exp_log hb0, Real.norm_eq_abs, one_mul] using hmv

/-- Softplus $1$-Lipschitz inequality on $\mathbb{R}$ from lines 790–791 of `main.tex`:
$|\log(1 + e^s) - \log(1 + e^t)| \le |s - t|$. -/
theorem abs_log_one_add_exp_sub_le (s t : ℝ) :
    |Real.log (1 + Real.exp s) - Real.log (1 + Real.exp t)| ≤ |s - t| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ ↦ Real.log (1 + Real.exp u))
    (f' := fun u : ℝ ↦ Real.exp u / (1 + Real.exp u))
    (s := (univ : Set ℝ)) (C := 1)
    (fun u _ ↦ (((Real.hasDerivAt_exp u).const_add 1).log (by positivity)).hasDerivWithinAt)
    (fun u _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Real.exp_pos u]) (by positivity))
    convex_univ (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

/-- The softplus function $t \mapsto \log(1 + e^t)$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_log_one_add_exp :
    LipschitzWith 1 (fun t : ℝ ↦ Real.log (1 + Real.exp t)) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_log_one_add_exp_sub_le s t

private lemma exp_neg_div_one_add_exp_neg (s : ℝ) :
    Real.exp (-s) / (1 + Real.exp (-s)) = 1 / (1 + Real.exp s) := by
  have hpos1 : (0 : ℝ) < 1 + Real.exp (-s) := by positivity
  have hpos2 : (0 : ℝ) < 1 + Real.exp s := by positivity
  rw [div_eq_div_iff hpos1.ne' hpos2.ne']
  calc Real.exp (-s) * (1 + Real.exp s) = Real.exp (-s) + Real.exp (-s + s) := by
        rw [Real.exp_add]; ring
    _ = 1 * (1 + Real.exp (-s)) := by simp [add_comm]

private lemma abs_exp_neg_ratio_sub_le (s t : ℝ) :
    |Real.exp (-s) / (1 + Real.exp (-s)) - Real.exp (-t) / (1 + Real.exp (-t))| ≤ |s - t| := by
  rw [exp_neg_div_one_add_exp_neg s, exp_neg_div_one_add_exp_neg t]
  have hs1 : 1 / (1 + Real.exp s) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos s])
  have ht1 : 1 / (1 + Real.exp t) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos t])
  calc |1 / (1 + Real.exp s) - 1 / (1 + Real.exp t)|
      ≤ |Real.log (1 / (1 + Real.exp s)) - Real.log (1 / (1 + Real.exp t))| :=
        abs_sub_le_abs_log_sub_of_mem_Ioo (by positivity) hs1 (by positivity) ht1
    _ = |Real.log (1 + Real.exp s) - Real.log (1 + Real.exp t)| := by
        simp only [one_div, Real.log_inv, neg_sub_neg, abs_sub_comm]
    _ ≤ |s - t| := abs_log_one_add_exp_sub_le s t

private lemma exp_neg_ratio_sub_mul_nonneg (s₁ s₂ : ℝ) :
    0 ≤ (Real.exp (-s₂) / (1 + Real.exp (-s₂)) - Real.exp (-s₁) / (1 + Real.exp (-s₁))) *
      (s₁ - s₂) := by
  rw [exp_neg_div_one_add_exp_neg s₂, exp_neg_div_one_add_exp_neg s₁]
  have h1 : (0 : ℝ) < 1 + Real.exp s₁ := by positivity
  have h2 : (0 : ℝ) < 1 + Real.exp s₂ := by positivity
  have hdiff : (1 / (1 + Real.exp s₂) - 1 / (1 + Real.exp s₁)) * (s₁ - s₂) =
      ((Real.exp s₁ - Real.exp s₂) * (s₁ - s₂)) / ((1 + Real.exp s₂) * (1 + Real.exp s₁)) := by
    field_simp; ring
  rw [hdiff]
  refine div_nonneg ?_ (by positivity)
  rcases le_total s₂ s₁ with hle | hle
  · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)) (sub_nonneg.mpr hle)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)) (sub_nonpos.mpr hle)

/-- **Proposition 14** (lines 768–820 of `main.tex`):
for $\lambda > 0$, $R \ge 0$, and $K \ge 0$, $\ell_2$-regularized logistic regression on the
closed ball $\mathcal{X} = \overline{B}(0, R) \subseteq \mathbb{R}^d$ satisfies
`IsPseudoLipschitzGrad` with $K_1 = R^2 + \lambda$ and $K_2 = \max(1, R)$ and
`IsDissipativeLoss` with $B = R / 2$, $m = \lambda$, and $K$. -/
theorem prop_log_reg {d : ℕ} {lam R K : ℝ}
    (hlam : 0 < lam) (hR : 0 ≤ R) (hK : 0 ≤ K) :
    IsPseudoLipschitzGrad
      (fun θ (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ↦ logisticLoss lam θ x.1)
      (R ^ 2 + lam) (max 1 R) ∧
    IsDissipativeLoss
      (fun θ (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ↦ logisticLoss lam θ x.1)
      (R / 2) lam K := by
  let σn : ℝ → ℝ := fun s ↦ Real.exp (-s) / (1 + Real.exp (-s))
  have hK2 : 0 < max (1 : ℝ) R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  rw [isPseudoLipschitzGrad_iff, isDissipativeLoss_iff]
  refine ⟨⟨by positivity, hK2, fun x ↦ differentiable_logisticLoss lam x.1,
    fun θ θ' x x' ↦ ?_⟩,
    ⟨by positivity, hlam, hK, fun x ↦ differentiable_logisticLoss lam x.1, fun x ↦ ?_,
      fun θ₁ θ₂ x ↦ ?_⟩⟩
  · have hx : ‖x.1‖ ≤ R := mem_closedBall_zero_iff.mp x.2
    have hx' : ‖x'.1‖ ≤ R := mem_closedBall_zero_iff.mp x'.2
    have hσ_le : |σn ⟪x'.1, θ⟫| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Real.exp_pos (-⟪x'.1, θ⟫)]) (by positivity)
    have hterm1 : ‖gradient (fun w ↦ logisticLoss lam w x.1) θ -
          gradient (fun w ↦ logisticLoss lam w x'.1) θ‖ ≤
        max 1 R * dist x x' * (‖θ‖ + 1) := by
      have hdecomp : gradient (fun w ↦ logisticLoss lam w x.1) θ -
            gradient (fun w ↦ logisticLoss lam w x'.1) θ =
          (σn ⟪x'.1, θ⟫ - σn ⟪x.1, θ⟫) • x.1 - σn ⟪x'.1, θ⟫ • (x.1 - x'.1) := by
        rw [gradient_logisticLoss, gradient_logisticLoss]
        simp only [σn, sub_smul, smul_sub, neg_smul]; abel
      have hlip_x : |σn ⟪x'.1, θ⟫ - σn ⟪x.1, θ⟫| ≤ dist x x' * ‖θ‖ := by
        refine (abs_exp_neg_ratio_sub_le ⟪x'.1, θ⟫ ⟪x.1, θ⟫).trans ?_
        rw [← inner_sub_left, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        exact abs_real_inner_le_norm _ _
      rw [hdecomp]
      have htri : ‖(σn ⟪x'.1, θ⟫ - σn ⟪x.1, θ⟫) • x.1 - σn ⟪x'.1, θ⟫ • (x.1 - x'.1)‖ ≤
          |σn ⟪x'.1, θ⟫ - σn ⟪x.1, θ⟫| * ‖x.1‖ + |σn ⟪x'.1, θ⟫| * dist x x' := by
        simpa only [norm_smul, Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using
          norm_sub_le ((σn ⟪x'.1, θ⟫ - σn ⟪x.1, θ⟫) • x.1) (σn ⟪x'.1, θ⟫ • (x.1 - x'.1))
      have hm1 := (mul_le_mul hlip_x hx (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_max_right 1 R) (by positivity))
      have hm2 := (mul_le_mul_of_nonneg_right hσ_le (dist_nonneg (x := x) (y := x'))).trans
        (mul_le_mul_of_nonneg_right (le_max_left 1 R) dist_nonneg)
      linarith
    have hterm2 : ‖gradient (fun w ↦ logisticLoss lam w x'.1) θ -
          gradient (fun w ↦ logisticLoss lam w x'.1) θ'‖ ≤
        (R ^ 2 + lam) * ‖θ - θ'‖ := by
      have hdecomp : gradient (fun w ↦ logisticLoss lam w x'.1) θ -
            gradient (fun w ↦ logisticLoss lam w x'.1) θ' =
          (σn ⟪x'.1, θ'⟫ - σn ⟪x'.1, θ⟫) • x'.1 + lam • (θ - θ') := by
        rw [gradient_logisticLoss, gradient_logisticLoss]
        simp only [σn, sub_smul, smul_sub, neg_smul]; abel
      have hlip_θ : |σn ⟪x'.1, θ'⟫ - σn ⟪x'.1, θ⟫| ≤ R * ‖θ - θ'‖ := by
        refine (abs_exp_neg_ratio_sub_le ⟪x'.1, θ'⟫ ⟪x'.1, θ⟫).trans ?_
        rw [← inner_sub_right]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hx' (norm_nonneg _))
      rw [hdecomp]
      have htri : ‖(σn ⟪x'.1, θ'⟫ - σn ⟪x'.1, θ⟫) • x'.1 + lam • (θ - θ')‖ ≤
          |σn ⟪x'.1, θ'⟫ - σn ⟪x'.1, θ⟫| * ‖x'.1‖ + lam * ‖θ - θ'‖ := by
        simpa only [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hlam.le] using
          norm_add_le ((σn ⟪x'.1, θ'⟫ - σn ⟪x'.1, θ⟫) • x'.1) (lam • (θ - θ'))
      have hmul := mul_le_mul hlip_θ hx' (norm_nonneg _) (by positivity)
      linarith
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (gradient (fun w ↦ logisticLoss lam w x.1) θ)
      (gradient (fun w ↦ logisticLoss lam w x'.1) θ)
      (gradient (fun w ↦ logisticLoss lam w x'.1) θ')
    have hextra : 0 ≤ max 1 R * dist x x' * ‖θ'‖ := by positivity
    linarith
  · have hx : ‖x.1‖ ≤ R := mem_closedBall_zero_iff.mp x.2
    rw [gradient_logisticLoss, inner_zero_right, neg_zero, Real.exp_zero, smul_zero, add_zero,
      norm_smul, Real.norm_eq_abs]
    have hhalf : |-(1 / (1 + (1 : ℝ)))| = 1 / 2 := by norm_num
    rw [hhalf]; linarith
  · have hdecomp : gradient (fun w ↦ logisticLoss lam w x.1) θ₁ -
          gradient (fun w ↦ logisticLoss lam w x.1) θ₂ =
        (σn ⟪x.1, θ₂⟫ - σn ⟪x.1, θ₁⟫) • x.1 + lam • (θ₁ - θ₂) := by
      rw [gradient_logisticLoss, gradient_logisticLoss]
      simp only [σn, sub_smul, smul_sub, neg_smul]; abel
    rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_right, real_inner_self_eq_norm_sq]
    have hmono := exp_neg_ratio_sub_mul_nonneg ⟪x.1, θ₁⟫ ⟪x.1, θ₂⟫
    linarith

end LogisticRegression

/-! ### 3. Concrete Non-Degenerate Realizable Ridge Regression Domain (`d = 2` Ready) -/

section RealizableRidgeBundle

/-- Bounded realizable linear-regression data domain
$\mathcal{X}_{\vartheta_\star, R} = \{x = (a, b) \in \mathrm{RidgeData}(d) :
  \|x\| \le R \text{ and } b = \langle \vartheta_\star, a \rangle\}$. -/
abbrev RealizableRidgeBall (d : ℕ) (θstar : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Type :=
  {x : RidgeData d // ‖x‖ ≤ R ∧ (WithLp.ofLp x).2 = ⟪θstar, (WithLp.ofLp x).1⟫}

/-- When $R \ge 0$, the origin $(0, 0)$ belongs to `RealizableRidgeBall d θstar R`. -/
def realizableRidgeZero {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    RealizableRidgeBall d θstar R :=
  ⟨0, by simp [hR], by simp⟩

/-- `RealizableRidgeBall d θstar R` is nonempty whenever $R \ge 0$. -/
theorem nonempty_realizableRidgeBall {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 ≤ R) : Nonempty (RealizableRidgeBall d θstar R) :=
  ⟨realizableRidgeZero θstar hR⟩

/-- Explicit nonzero sample $(r e_0, \langle \vartheta_\star, r e_0 \rangle)$ inside
`RealizableRidgeBall d θstar R` for $1 \le d$ and $R > 0$, scaled by
$r = R / \sqrt{1 + \|\vartheta_\star\|^2} > 0$. -/
def realizableRidgeNonzero {d : ℕ} (hd : 1 ≤ d) (θstar : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) : RealizableRidgeBall d θstar R := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let r : ℝ := R / Real.sqrt (1 + ‖θstar‖ ^ 2)
  refine ⟨WithLp.toLp 2 (r • e₀, ⟪θstar, r • e₀⟫), ⟨?_, rfl⟩⟩
  have hden_pos : 0 < 1 + ‖θstar‖ ^ 2 := by positivity
  have hr_nonneg : 0 ≤ r := div_nonneg hR.le (Real.sqrt_nonneg _)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have ha_norm : ‖r • e₀‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_nonneg, he₀, mul_one]
  have hb_le : |⟪θstar, r • e₀⟫| ≤ r * ‖θstar‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [ha_norm, mul_comm])
  have hsq : ‖WithLp.toLp 2 (r • e₀, ⟪θstar, r • e₀⟫)‖ ^ 2 ≤ R ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, ha_norm]
    have hb_sq := pow_le_pow_left₀ (abs_nonneg _) hb_le 2
    have hr_sq : r ^ 2 * (1 + ‖θstar‖ ^ 2) = R ^ 2 := by
      dsimp only [r]; rw [div_pow, Real.sq_sqrt hden_pos.le, div_mul_cancel₀ _ hden_pos.ne']
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq hR.le (by simpa only [sq] using hsq)

/-- When $1 \le d$ and $R > 0$, `RealizableRidgeBall d θstar R` contains at least two distinct
points (`realizableRidgeZero` and `realizableRidgeNonzero`). -/
theorem nontrivial_realizableRidgeBall {d : ℕ} (hd : 1 ≤ d)
    (θstar : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    Nontrivial (RealizableRidgeBall d θstar R) := by
  refine ⟨⟨realizableRidgeZero θstar hR.le, realizableRidgeNonzero hd θstar hR, fun h ↦ ?_⟩⟩
  have hfst : ‖(WithLp.ofLp (realizableRidgeZero θstar hR.le).1).1‖ =
      ‖(WithLp.ofLp (realizableRidgeNonzero hd θstar hR).1).1‖ := by rw [h]
  have he₀ : ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hr_pos : 0 < R / Real.sqrt (1 + ‖θstar‖ ^ 2) :=
    div_pos hR (Real.sqrt_pos.mpr (by positivity))
  simp only [realizableRidgeZero, realizableRidgeNonzero, WithLp.ofLp_zero, Prod.fst_zero,
    norm_zero, WithLp.ofLp_toLp, norm_smul, he₀, mul_one,
    Real.norm_of_nonneg hr_pos.le] at hfst
  linarith

/-- Diameter bound on `RealizableRidgeBall d θstar R`: every pair of points has distance at most
$2 R$. -/
theorem dist_le_two_mul_realizableRidgeBall {d : ℕ} {θstar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (x x' : RealizableRidgeBall d θstar R) : dist x x' ≤ 2 * R := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (norm_sub_le _ _).trans ((add_le_add x.2.1 x'.2.1).trans_eq (by ring))

/-- Joint verification of `IsPseudoLipschitzGrad`, `IsDissipativeLoss`, and
`HasUniversalStablePoint` for `centeredRidgeLoss lam θstar` on `RealizableRidgeBall d θstar R`
for any $\vartheta_\star \in \mathbb{R}^d$, $\lambda > 0$, $R > 0$, and $K \ge 0$. -/
theorem prop_centeredRidge_realizable {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d))
    {lam R K : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hK : 0 ≤ K) :
    IsPseudoLipschitzGrad
      (fun θ (x : RealizableRidgeBall d θstar R) ↦ centeredRidgeLoss lam θstar θ x.1)
      (R ^ 2 + lam) (2 * R) ∧
    IsDissipativeLoss
      (fun θ (x : RealizableRidgeBall d θstar R) ↦ centeredRidgeLoss lam θstar θ x.1)
      (R ^ 2 + lam * ‖θstar‖) lam K ∧
    HasUniversalStablePoint
      (fun θ (x : RealizableRidgeBall d θstar R) ↦ centeredRidgeLoss lam θstar θ x.1)
      θstar := by
  rw [isPseudoLipschitzGrad_iff, isDissipativeLoss_iff, hasUniversalStablePoint_iff]
  refine ⟨⟨by positivity, by positivity, fun x ↦ differentiable_centeredRidgeLoss lam θstar x.1,
    fun θ θ' x x' ↦ ?_⟩,
    ⟨by positivity, hlam, hK, fun x ↦ differentiable_centeredRidgeLoss lam θstar x.1, fun x ↦ ?_,
      fun θ₁ θ₂ x ↦ inner_gradient_centeredRidgeLoss_sub hK θstar θ₁ θ₂ x.1⟩,
    fun x ↦ ?_⟩
  · simpa only [Subtype.dist_eq] using
      norm_gradient_centeredRidgeLoss_sub_le hlam.le hR.le θstar θ θ' x.2.1 x'.2.1
  · exact norm_gradient_centeredRidgeLoss_zero_le hlam.le hR.le θstar x.2.1
  · rw [gradient_centeredRidgeLoss, x.2.2, sub_self, zero_smul, sub_self, smul_zero, add_zero]

/-- Joint verification of `IsPseudoLipschitzGrad`, `IsDissipativeLoss`, and
`HasUniversalStablePoint` at $\vartheta_\star = 0$ for standard `ridgeLoss lam` on
`RealizableRidgeBall d 0 R` ($\lambda > 0$, $R > 0$, $K \ge 0$). -/
theorem prop_ridge_regression_realizable_zero {d : ℕ} {lam R K : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hK : 0 ≤ K) :
    IsPseudoLipschitzGrad
      (fun θ (x : RealizableRidgeBall d 0 R) ↦ ridgeLoss lam θ x.1)
      (R ^ 2 + lam) (2 * R) ∧
    IsDissipativeLoss
      (fun θ (x : RealizableRidgeBall d 0 R) ↦ ridgeLoss lam θ x.1)
      (R ^ 2) lam K ∧
    HasUniversalStablePoint
      (fun θ (x : RealizableRidgeBall d 0 R) ↦ ridgeLoss lam θ x.1) 0 := by
  simpa only [centeredRidgeLoss_zero, norm_zero, mul_zero, add_zero] using
    prop_centeredRidge_realizable (d := d) 0 hlam hR hK

/-- Concrete $d = 2$ non-vacuity bundle on `RealizableRidgeBall 2 0 R` for standard `ridgeLoss`:
simultaneously provides two distinct data points, bounded diameter $2 R$, `IsPseudoLipschitzGrad`,
`IsDissipativeLoss`, and `HasUniversalStablePoint` at $\vartheta_\star = 0$. -/
theorem realizableRidge_d2_nonvacuity {lam R K : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hK : 0 ≤ K) :
    Nontrivial (RealizableRidgeBall 2 0 R) ∧
      (∀ x x' : RealizableRidgeBall 2 0 R, dist x x' ≤ 2 * R) ∧
      IsPseudoLipschitzGrad
        (fun θ (x : RealizableRidgeBall 2 0 R) ↦ ridgeLoss lam θ x.1)
        (R ^ 2 + lam) (2 * R) ∧
      IsDissipativeLoss
        (fun θ (x : RealizableRidgeBall 2 0 R) ↦ ridgeLoss lam θ x.1)
        (R ^ 2) lam K ∧
      HasUniversalStablePoint
        (fun θ (x : RealizableRidgeBall 2 0 R) ↦ ridgeLoss lam θ x.1) 0 := by
  obtain ⟨h1, h2, h3⟩ := prop_ridge_regression_realizable_zero (d := 2) hlam hR hK
  exact ⟨nontrivial_realizableRidgeBall (by decide) 0 hR,
    dist_le_two_mul_realizableRidgeBall, h1, h2, h3⟩

end RealizableRidgeBundle

end Papers.arxiv_2403_02051

end
