module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Model Example: Bayesian Logistic Regression with Thin-Tailed Priors

Bayesian logistic regression with generalized-Gaussian thin-tailed priors from Tim Johnston,
Nikolaos Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin Algorithm: The
Superlinear case* (`arXiv:2403.19587`, `tIPLA_arxiv.tex`),
including the logistic sigmoid, polynomial Lipschitz gradient verification, the counterexample
showing failure of global strong convexity for `\eqref{regU}` when `0 < d`, and the Gaussian-prior
regularization restoring sharp strong convexity `2 * α / (4 + α * σ ^ 2)`.

## Main declarations

* `Papers.arxiv_2403_19587.logisticSigmoid`,
  `Papers.arxiv_2403_19587.logisticSigmoid_def`,
  `Papers.arxiv_2403_19587.logisticSigmoid_pos`,
  `Papers.arxiv_2403_19587.logisticSigmoid_lt_one`,
  `Papers.arxiv_2403_19587.one_sub_logisticSigmoid`,
  `Papers.arxiv_2403_19587.hasDerivAt_logisticSigmoid`,
  `Papers.arxiv_2403_19587.logisticSigmoid_mul_one_sub_le`,
  `Papers.arxiv_2403_19587.abs_logisticSigmoid_sub_le`,
  `Papers.arxiv_2403_19587.neg_log_logisticSigmoid_pair`.
* `Papers.arxiv_2403_19587.logisticThinTailPot`,
  `Papers.arxiv_2403_19587.logisticThinTailPot_def`,
  `Papers.arxiv_2403_19587.contDiff_logisticThinTailPot`,
  `Papers.arxiv_2403_19587.gradient_logisticThinTailPot`,
  `Papers.arxiv_2403_19587.hasPolyLipGrad_logisticThinTailPot`,
  `Papers.arxiv_2403_19587.not_hasStrongConvexGrad_logisticThinTailPot`.
* `Papers.arxiv_2403_19587.regularizedLogisticThinTailPot`,
  `Papers.arxiv_2403_19587.regularizedLogisticThinTailPot_def`,
  `Papers.arxiv_2403_19587.contDiff_regularizedLogisticThinTailPot`,
  `Papers.arxiv_2403_19587.gradient_regularizedLogisticThinTailPot`,
  `Papers.arxiv_2403_19587.hasPolyLipGrad_regularizedLogisticThinTailPot`,
  `Papers.arxiv_2403_19587.hasStrongConvexGrad_regularizedLogisticThinTailPot`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 4.1 (`\eqref{regU}`, lines 393–400) & Section 5.1 (`\label{remark3}`,
    lines 1427–1457): `logisticSigmoid`, `logisticThinTailPot`,
    `hasPolyLipGrad_logisticThinTailPot`, `not_hasStrongConvexGrad_logisticThinTailPot`,
    `regularizedLogisticThinTailPot`, `hasStrongConvexGrad_regularizedLogisticThinTailPot`.

## Formalization Notes

* Section 5.1 (`\label{remark4}`, lines 1440–1457): the Hessian of `\eqref{regU}` is decomposed as
  `[[A, -A], [-A, A]] + diag(0, \sum s(u_j^T x)(1 - s(u_j^T x)) u_j \otimes u_j)` and claimed to
  be strongly convex with `\mu = 2/\sigma^2`. However, the first block vanishes on every vector
  `(w, w)` and the likelihood Hessian decays exponentially along directions with `u_j^T w \ne 0`,
  so `logisticThinTailPot` fails `HasStrongConvexGrad \mu` for every `\mu \in \mathbb{R}` whenever
  `0 < d` (`not_hasStrongConvexGrad_logisticThinTailPot`). Adding `(\alpha / 2) \|\theta\|^2`
  (`0 < \alpha`) restores global strong convexity with sharp modulus
  `2\alpha / (4 + \alpha \sigma^2)` (`hasStrongConvexGrad_regularizedLogisticThinTailPot`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2403_19587

section Helpers

private lemma norm_tIplaPair_le {dθ dx : ℕ}
    (θ : EuclideanSpace ℝ (Fin dθ)) (x : EuclideanSpace ℝ (Fin dx)) :
    ‖tIplaPair θ x‖ ≤ ‖θ‖ + ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_tIplaPair]; nlinarith [norm_nonneg θ, norm_nonneg x]

private lemma norm_tIplaPairTheta_le {dθ dx : ℕ} (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tIplaPairTheta v‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; exact le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_tIplaPairX_le {dθ dx : ℕ} (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tIplaPairX v‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; exact le_add_of_nonneg_left (sq_nonneg _))

private lemma hasGradientAt_of_tIplaPair_fderiv {dθ dx : ℕ}
    {f : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    {gθ : EuclideanSpace ℝ (Fin dθ)} {gx : EuclideanSpace ℝ (Fin dx)}
    {v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)}
    {L : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) →L[ℝ] ℝ}
    (hf : HasFDerivAt f L v)
    (hL : ∀ h : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
      L h = ⟪gθ, tIplaPairTheta h⟫_ℝ + ⟪gx, tIplaPairX h⟫_ℝ) :
    HasGradientAt f (tIplaPair gθ gx) v := by
  rw [hasGradientAt_iff_hasFDerivAt]; refine hf.congr_fderiv ?_; ext h
  rw [hL h, InnerProductSpace.toDual_apply_apply, inner_eq_tIplaPairTheta_add_tIplaPairX,
    tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair]

private lemma contDiff_tIplaPair_coord_diff {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ n (fun v : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      tIplaPairX v i - tIplaPairTheta v i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inr i) -
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inl i)).contDiff

end Helpers

section LogisticRegression

/-- The standard logistic sigmoid `t ↦ exp t / (1 + exp t)`. -/
def logisticSigmoid (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

/-- Definitional formula for `logisticSigmoid`. -/
theorem logisticSigmoid_def (t : ℝ) :
    logisticSigmoid t = Real.exp t / (1 + Real.exp t) := rfl

private lemma logisticSigmoid_eq_sigmoid (t : ℝ) : logisticSigmoid t = Real.sigmoid t := by
  rw [logisticSigmoid_def, Real.sigmoid_def, Real.exp_neg]
  have hexp : 0 < Real.exp t := Real.exp_pos t; field_simp; ring

/-- Strict positivity of `logisticSigmoid t` for every `t : ℝ`. -/
theorem logisticSigmoid_pos (t : ℝ) : 0 < logisticSigmoid t := by
  rw [logisticSigmoid_eq_sigmoid]; exact Real.sigmoid_pos t

/-- Strict upper bound `logisticSigmoid t < 1` for every `t : ℝ`. -/
theorem logisticSigmoid_lt_one (t : ℝ) : logisticSigmoid t < 1 := by
  rw [logisticSigmoid_eq_sigmoid]; exact Real.sigmoid_lt_one t

/-- Symmetry identity `1 - logisticSigmoid t = logisticSigmoid (-t)`. -/
theorem one_sub_logisticSigmoid (t : ℝ) : 1 - logisticSigmoid t = logisticSigmoid (-t) := by
  rw [logisticSigmoid_eq_sigmoid, logisticSigmoid_eq_sigmoid, Real.sigmoid_neg]

/-- Derivative of `logisticSigmoid`: `s'(t) = s(t) * (1 - s(t))`. -/
theorem hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid t * (1 - logisticSigmoid t)) t := by
  rw [show logisticSigmoid = Real.sigmoid from funext logisticSigmoid_eq_sigmoid]
  exact Real.hasDerivAt_sigmoid t

/-- Uniform derivative bound `logisticSigmoid t * (1 - logisticSigmoid t) ≤ 1 / 4`. -/
theorem logisticSigmoid_mul_one_sub_le (t : ℝ) :
    logisticSigmoid t * (1 - logisticSigmoid t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (logisticSigmoid t - 1 / 2)]

/-- Global `(1 / 4)`-Lipschitz bound for `logisticSigmoid`. -/
theorem abs_logisticSigmoid_sub_le (t s : ℝ) :
    |logisticSigmoid t - logisticSigmoid s| ≤ (1 / 4 : ℝ) * |t - s| := by
  rw [logisticSigmoid_eq_sigmoid, logisticSigmoid_eq_sigmoid]
  have hbound : ∀ x : ℝ, ‖deriv Real.sigmoid x‖ ≤ (1 / 4 : ℝ) := fun x ↦ by
    rw [(Real.hasDerivAt_sigmoid x).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ differentiableAt_sigmoid)
      (fun x _ ↦ hbound x) convex_univ (mem_univ s) (mem_univ t)

/-- Exact algebraic simplification of the logistic negative log-likelihood term for all
`y, t : ℝ`. -/
theorem neg_log_logisticSigmoid_pair (y t : ℝ) :
    -(y * Real.log (logisticSigmoid t) + (1 - y) * Real.log (logisticSigmoid (-t))) =
      Real.log (1 + Real.exp t) - y * t := by
  have h1pe : (0 : ℝ) < 1 + Real.exp t := by positivity
  have hneg : logisticSigmoid (-t) = (1 + Real.exp t)⁻¹ := by
    rw [← one_sub_logisticSigmoid, logisticSigmoid_def]; field_simp; ring
  rw [logisticSigmoid_def, Real.log_div (Real.exp_pos t).ne' h1pe.ne', Real.log_exp,
    hneg, Real.log_inv]; ring

/-- Thin-tailed Bayesian logistic regression potential on `EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
def logisticThinTailPot {d dy : ℕ} (C₂ σ : ℝ) (u : Fin dy → EuclideanSpace ℝ (Fin d))
    (y : Fin dy → ℝ) (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : ℝ :=
  C₂ + (1 / σ ^ 4) * ∑ i : Fin d, (tIplaPairX v i - tIplaPairTheta v i) ^ 4 +
    (1 / σ ^ 2) * ∑ i : Fin d, (tIplaPairX v i - tIplaPairTheta v i) ^ 2 -
    ∑ j : Fin dy, (y j * Real.log (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ) +
      (1 - y j) * Real.log (logisticSigmoid (-⟪u j, tIplaPairX v⟫_ℝ)))

/-- Definitional formula for `logisticThinTailPot`. -/
theorem logisticThinTailPot_def {d dy : ℕ} (C₂ σ : ℝ) (u : Fin dy → EuclideanSpace ℝ (Fin d))
    (y : Fin dy → ℝ) (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    logisticThinTailPot C₂ σ u y v =
      C₂ + (1 / σ ^ 4) * ∑ i : Fin d, (tIplaPairX v i - tIplaPairTheta v i) ^ 4 +
        (1 / σ ^ 2) * ∑ i : Fin d, (tIplaPairX v i - tIplaPairTheta v i) ^ 2 -
        ∑ j : Fin dy, (y j * Real.log (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ) +
          (1 - y j) * Real.log (logisticSigmoid (-⟪u j, tIplaPairX v⟫_ℝ))) := rfl

private lemma logisticThinTailPot_eq {d dy : ℕ} (C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    logisticThinTailPot C₂ σ u y v =
      C₂ + (1 / σ ^ 4) * ∑ i : Fin d, (tIplaPairX v i - tIplaPairTheta v i) ^ 4 +
        (1 / σ ^ 2) * ∑ i : Fin d, (tIplaPairX v i - tIplaPairTheta v i) ^ 2 +
        ∑ j : Fin dy, (Real.log (1 + Real.exp ⟪u j, tIplaPairX v⟫_ℝ) -
          y j * ⟪u j, tIplaPairX v⟫_ℝ) := by
  rw [logisticThinTailPot_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
    neg_log_logisticSigmoid_pair (y j) ⟪u j, tIplaPairX v⟫_ℝ)

/-- Smoothness (`ContDiff ℝ n`) of `logisticThinTailPot C₂ σ u y` for every regularity order `n`. -/
theorem contDiff_logisticThinTailPot {d dy : ℕ} {n : WithTop ℕ∞} (C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ) :
    ContDiff ℝ n (logisticThinTailPot C₂ σ u y) := by
  rw [show logisticThinTailPot C₂ σ u y = _ from funext (logisticThinTailPot_eq C₂ σ u y)]
  have h4 := ContDiff.sum (n := n) (s := Finset.univ) fun i : Fin d ↦ fun _ ↦
    (contDiff_tIplaPair_coord_diff i).pow 4
  have h2 := ContDiff.sum (n := n) (s := Finset.univ) fun i : Fin d ↦ fun _ ↦
    (contDiff_tIplaPair_coord_diff i).pow 2
  have hlog : ContDiff ℝ n (fun v : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      ∑ j : Fin dy, (Real.log (1 + Real.exp ⟪u j, tIplaPairX v⟫_ℝ) -
        y j * ⟪u j, tIplaPairX v⟫_ℝ)) := by
    refine ContDiff.sum (s := Finset.univ) fun j _ ↦ ?_
    have hL : ContDiff ℝ n (fun v : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ ⟪u j, tIplaPairX v⟫_ℝ) :=
      ((innerSL ℝ (u j)).comp (tIplaPairXCLM d d)).contDiff
    exact ((contDiff_const.add hL.exp).log fun _ ↦ (by positivity : 0 < 1 + Real.exp _).ne').sub
      (contDiff_const.mul hL)
  exact ((contDiff_const.add (contDiff_const.mul h4)).add (contDiff_const.mul h2)).add hlog

private noncomputable def logisticThinTailGradTheta {d : ℕ} (σ : ℝ)
    (θ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ -((4 / σ ^ 4) * (x i - θ i) ^ 3 + (2 / σ ^ 2) * (x i - θ i))

private noncomputable def logisticThinTailGradX {d dy : ℕ} (σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (θ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.toLp 2 fun i : Fin d ↦ (4 / σ ^ 4) * (x i - θ i) ^ 3 + (2 / σ ^ 2) * (x i - θ i)) +
    ∑ j : Fin dy, (logisticSigmoid ⟪u j, x⟫_ℝ - y j) • u j

private lemma hasGradientAt_logisticThinTailPot {d dy : ℕ} (C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    HasGradientAt (logisticThinTailPot C₂ σ u y)
      (tIplaPair (logisticThinTailGradTheta σ (tIplaPairTheta v) (tIplaPairX v))
        (logisticThinTailGradX σ u y (tIplaPairTheta v) (tIplaPairX v))) v := by
  have hdiff_i (i : Fin d) : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ tIplaPairX w i - tIplaPairTheta w i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inr i) -
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inl i)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inr i) -
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inl i)).hasFDerivAt
  have hpow4 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      ∑ i : Fin d, (tIplaPairX w i - tIplaPairTheta w i) ^ 4)
      (∑ i : Fin d, ((4 : ℝ) * (tIplaPairX v i - tIplaPairTheta v i) ^ 3) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inr i) -
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inl i))) v := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_; simpa [nsmul_eq_mul] using (hdiff_i i).pow 4
  have hpow2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      ∑ i : Fin d, (tIplaPairX w i - tIplaPairTheta w i) ^ 2)
      (∑ i : Fin d, ((2 : ℝ) * (tIplaPairX v i - tIplaPairTheta v i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inr i) -
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin d) (Sum.inl i))) v := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_; simpa [nsmul_eq_mul] using (hdiff_i i).pow 2
  have hlog : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      ∑ j : Fin dy, (Real.log (1 + Real.exp ⟪u j, tIplaPairX w⟫_ℝ) -
        y j * ⟪u j, tIplaPairX w⟫_ℝ))
      (∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ - y j) •
        ((innerSL ℝ (u j)).comp (tIplaPairXCLM d d))) v := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    let Lj : EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] ℝ :=
      (innerSL ℝ (u j)).comp (tIplaPairXCLM d d)
    have hscal : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t) - y j * t)
        (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ - y j) (Lj v) := by
      rw [logisticSigmoid_eq_sigmoid]
      exact (Real.hasDerivAt_log_one_add_exp (Lj v)).sub
        (by simpa using (hasDerivAt_id' (Lj v)).const_mul (y j))
    exact hscal.comp_hasFDerivAt v Lj.hasFDerivAt
  have htot := ((((hasFDerivAt_const C₂ v).fun_add (hpow4.const_mul (1 / σ ^ 4))).fun_add
    (hpow2.const_mul (1 / σ ^ 2))).fun_add hlog).congr_of_eventuallyEq
    (.of_forall (logisticThinTailPot_eq C₂ σ u y))
  refine hasGradientAt_of_tIplaPair_fderiv htot fun h ↦ ?_
  simp only [logisticThinTailGradTheta, logisticThinTailGradX, inner_add_left, add_apply,
    zero_add, smul_apply, sum_apply, sub_apply, EuclideanSpace.coe_proj,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, tIplaPairXCLM_apply, smul_eq_mul,
    PiLp.inner_apply, tIplaPairTheta_apply, tIplaPairX_apply, Real.inner_apply, Finset.mul_sum]
  rw [← add_assoc (∑ i : Fin d, _)]
  congr 1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit gradient formula for `logisticThinTailPot`. -/
theorem gradient_logisticThinTailPot {d dy : ℕ} (C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    gradient (logisticThinTailPot C₂ σ u y) v =
      tIplaPair
        (WithLp.toLp 2 fun i : Fin d ↦
          -((4 / σ ^ 4) * (tIplaPairX v i - tIplaPairTheta v i) ^ 3 +
            (2 / σ ^ 2) * (tIplaPairX v i - tIplaPairTheta v i)))
        ((WithLp.toLp 2 fun i : Fin d ↦
          (4 / σ ^ 4) * (tIplaPairX v i - tIplaPairTheta v i) ^ 3 +
            (2 / σ ^ 2) * (tIplaPairX v i - tIplaPairTheta v i)) +
          ∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ - y j) • u j) :=
  (hasGradientAt_logisticThinTailPot C₂ σ u y v).gradient

private lemma norm_cubeDiff_le {d : ℕ} (δ δ' : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 fun i : Fin d ↦ δ i ^ 3 - δ' i ^ 3 : EuclideanSpace ℝ (Fin d))‖ ≤
      ((3 / 2 : ℝ) * ‖δ‖ ^ 2 + (3 / 2 : ℝ) * ‖δ'‖ ^ 2) * ‖δ - δ'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 fun i : Fin d ↦ δ i ^ 3 - δ' i ^ 3),
    EuclideanSpace.real_norm_sq_eq (δ - δ'), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : δ i ^ 2 ≤ ‖δ‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le δ i) 2
  have h2 : δ' i ^ 2 ≤ ‖δ'‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le δ' i) 2
  have hmid : 0 ≤ δ i ^ 2 + δ i * δ' i + δ' i ^ 2 := by
    nlinarith [sq_nonneg (δ i + δ' i / 2), sq_nonneg (δ' i)]
  have hupp : δ i ^ 2 + δ i * δ' i + δ' i ^ 2 ≤
      (3 / 2 : ℝ) * ‖δ‖ ^ 2 + (3 / 2 : ℝ) * ‖δ'‖ ^ 2 := by nlinarith [sq_nonneg (δ i - δ' i)]
  calc (δ i ^ 3 - δ' i ^ 3) ^ 2
      = (δ i ^ 2 + δ i * δ' i + δ' i ^ 2) ^ 2 * (δ i - δ' i) ^ 2 := by ring
    _ ≤ ((3 / 2 : ℝ) * ‖δ‖ ^ 2 + (3 / 2 : ℝ) * ‖δ'‖ ^ 2) ^ 2 * (δ i - δ' i) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmid hupp 2) (sq_nonneg _)

private lemma norm_logisticThinTail_diff_split {d dy : ℕ} {C₂ : ℝ} (σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (v v' : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    ‖gradient (logisticThinTailPot C₂ σ u y) v - gradient (logisticThinTailPot C₂ σ u y) v'‖ ≤
      (48 / σ ^ 4 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) +
        (8 / σ ^ 2 + (1 / 4 : ℝ) * ∑ j : Fin dy, ‖u j‖ ^ 2)) * ‖v - v'‖ := by
  let δ := tIplaPairX v - tIplaPairTheta v; let δ' := tIplaPairX v' - tIplaPairTheta v'
  let q : EuclideanSpace ℝ (Fin d) :=
    (4 / σ ^ 4) • (WithLp.toLp 2 fun i ↦ δ i ^ 3 - δ' i ^ 3) + (2 / σ ^ 2) • (δ - δ')
  let sdiff : EuclideanSpace ℝ (Fin d) :=
    ∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ -
      logisticSigmoid ⟪u j, tIplaPairX v'⟫_ℝ) • u j
  have hs_sub : (∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ - y j) • u j) -
      (∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v'⟫_ℝ - y j) • u j) = sdiff := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]; congr 1; ring
  have hgrad : gradient (logisticThinTailPot C₂ σ u y) v -
      gradient (logisticThinTailPot C₂ σ u y) v' = tIplaPair (-q) (q + sdiff) := by
    rw [gradient_logisticThinTailPot, gradient_logisticThinTailPot, ← tIplaPair_sub]; congr 1
    · ext i; simp [q, δ, δ']; ring
    · rw [add_sub_add_comm, hs_sub]; congr 1; ext i; simp [q, δ, δ']; ring
  have hδ_sq (w : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
      ‖tIplaPairX w - tIplaPairTheta w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
    rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (tIplaPairTheta w i + tIplaPairX w i)]
  have hδ_diff : ‖δ - δ'‖ ≤ 2 * ‖v - v'‖ := by
    rw [show δ - δ' = tIplaPairX (v - v') - tIplaPairTheta (v - v') from by
      ext i; simp only [δ, δ', PiLp.sub_apply, tIplaPairX_sub, tIplaPairTheta_sub]; ring]
    exact (norm_sub_le _ _).trans (by
      linarith [norm_tIplaPairX_le (v - v'), norm_tIplaPairTheta_le (v - v')])
  have hq : ‖q‖ ≤ (24 / σ ^ 4 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) + 4 / σ ^ 2) * ‖v - v'‖ := by
    have hcube : ‖(WithLp.toLp 2 fun i ↦ δ i ^ 3 - δ' i ^ 3 : EuclideanSpace ℝ (Fin d))‖ ≤
        6 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) * ‖v - v'‖ := by
      have h1 := norm_cubeDiff_le δ δ'
      have h2 : (3 / 2 : ℝ) * ‖δ‖ ^ 2 + (3 / 2 : ℝ) * ‖δ'‖ ^ 2 ≤ 3 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
        linarith [hδ_sq v, hδ_sq v']
      linarith [mul_le_mul h2 hδ_diff (norm_nonneg _) (by positivity)]
    have hq1 : ‖(4 / σ ^ 4) • (WithLp.toLp 2 fun i ↦ δ i ^ 3 - δ' i ^ 3 :
        EuclideanSpace ℝ (Fin d))‖ ≤ 24 / σ ^ 4 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) * ‖v - v'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hcube (by positivity)).trans_eq (by ring)
    have hq2 : ‖(2 / σ ^ 2) • (δ - δ')‖ ≤ 4 / σ ^ 2 * ‖v - v'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hδ_diff (by positivity)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add hq1 hq2)).trans_eq (by ring)
  have hs : ‖sdiff‖ ≤ ((1 / 4 : ℝ) * ∑ j : Fin dy, ‖u j‖ ^ 2) * ‖v - v'‖ := by
    calc ‖sdiff‖ ≤ ∑ j : Fin dy, ‖(logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ -
            logisticSigmoid ⟪u j, tIplaPairX v'⟫_ℝ) • u j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin dy, (1 / 4 : ℝ) * ‖u j‖ ^ 2 * ‖v - v'‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
          have hlip := abs_logisticSigmoid_sub_le ⟪u j, tIplaPairX v⟫_ℝ ⟪u j, tIplaPairX v'⟫_ℝ
          have hcs : |⟪u j, tIplaPairX v⟫_ℝ - ⟪u j, tIplaPairX v'⟫_ℝ| ≤ ‖u j‖ * ‖v - v'‖ := by
            rw [← inner_sub_right, ← tIplaPairX_sub]
            exact (abs_real_inner_le_norm (u j) (tIplaPairX (v - v'))).trans
              (mul_le_mul_of_nonneg_left (norm_tIplaPairX_le (v - v')) (norm_nonneg _))
          linarith [mul_le_mul_of_nonneg_right
            (hlip.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))) (norm_nonneg (u j))]
      _ = ((1 / 4 : ℝ) * ∑ j : Fin dy, ‖u j‖ ^ 2) * ‖v - v'‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hgrad]
  have hnorm : ‖tIplaPair (-q) (q + sdiff)‖ ≤ ‖q‖ + (‖q‖ + ‖sdiff‖) :=
    (norm_tIplaPair_le (-q) (q + sdiff)).trans (by
      rw [norm_neg]; exact add_le_add le_rfl (norm_add_le q sdiff))
  calc _ ≤ ‖q‖ + (‖q‖ + ‖sdiff‖) := hnorm
    _ ≤ _ := add_le_add hq (add_le_add hq hs)
    _ = _ := by ring

private lemma polyLip_quad_bound {c A B x y : ℝ} (hc : c ≤ A) (hB : B ≤ A) :
    c * (x ^ 2 + y ^ 2) + B ≤ A * (1 + x ^ (2 : ℝ) + y ^ (2 : ℝ)) := by
  norm_cast; nlinarith [sq_nonneg x, sq_nonneg y]

/-- Polynomial local Lipschitz gradient condition (`ℓ = 2`) for `logisticThinTailPot`. -/
theorem hasPolyLipGrad_logisticThinTailPot {d dy : ℕ} (C₂ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ) :
    HasPolyLipGrad (max (64 / σ ^ 4) (8 / σ ^ 2 + (1 / 4) * ∑ j : Fin dy, ‖u j‖ ^ 2)) 2
      (logisticThinTailPot C₂ σ u y) := by
  let A : ℝ := 64 / σ ^ 4; let B : ℝ := 8 / σ ^ 2 + (1 / 4 : ℝ) * ∑ j : Fin dy, ‖u j‖ ^ 2
  refine ⟨contDiff_logisticThinTailPot C₂ σ u y, lt_max_of_lt_left (by positivity),
    by norm_num, fun v v' ↦ ?_⟩
  have h48 : 48 / σ ^ 4 ≤ max A B :=
    (by dsimp [A]; gcongr; norm_num : 48 / σ ^ 4 ≤ A).trans (le_max_left A B)
  exact (norm_logisticThinTail_diff_split (C₂ := C₂) σ u y v v').trans
    (mul_le_mul_of_nonneg_right (polyLip_quad_bound h48 (le_max_right A B)) (norm_nonneg _))

/-- Counterexample showing `logisticThinTailPot` fails global strong convexity for every `μ : ℝ`
whenever `0 < d`. -/
theorem not_hasStrongConvexGrad_logisticThinTailPot {d dy : ℕ} (hd : 0 < d) (C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ) (μ : ℝ) :
    ¬ HasStrongConvexGrad μ (logisticThinTailPot C₂ σ u y) := by
  intro ⟨_, hμ, hmono⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let C : ℝ := ∑ j : Fin dy, ‖u j‖; have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  let t : ℝ := (C + 1) / μ; have ht_pos : 0 < t := by positivity
  let x : EuclideanSpace ℝ (Fin d) := t • e₀; let v := tIplaPair x x
  have hv_norm : ‖v‖ ^ 2 = 2 * t ^ 2 := by
    rw [norm_sq_tIplaPair, norm_smul, he₀, mul_one, Real.norm_of_nonneg ht_pos.le]; ring
  have hgrad_diag (z : EuclideanSpace ℝ (Fin d)) :
      gradient (logisticThinTailPot C₂ σ u y) (tIplaPair z z) =
        tIplaPair 0 (∑ j : Fin dy, (logisticSigmoid ⟪u j, z⟫_ℝ - y j) • u j) := by
    rw [gradient_logisticThinTailPot]; congr 1 <;> ext i <;> simp
  have hgrad_diff :
      gradient (logisticThinTailPot C₂ σ u y) v - gradient (logisticThinTailPot C₂ σ u y) 0 =
        tIplaPair 0 (∑ j : Fin dy, (logisticSigmoid ⟪u j, x⟫_ℝ - logisticSigmoid 0) • u j) := by
    change gradient (logisticThinTailPot C₂ σ u y) (tIplaPair x x) -
      gradient (logisticThinTailPot C₂ σ u y) 0 = _
    rw [tIplaPair_zero.symm, hgrad_diag x, hgrad_diag 0, ← tIplaPair_sub, sub_zero]
    congr 1; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_zero_right, ← sub_smul]; congr 1; ring
  have hdiff_norm :
      ‖gradient (logisticThinTailPot C₂ σ u y) v -
        gradient (logisticThinTailPot C₂ σ u y) 0‖ ≤ C := by
    rw [hgrad_diff, show ‖tIplaPair (0 : EuclideanSpace ℝ (Fin d))
        (∑ j : Fin dy, (logisticSigmoid ⟪u j, x⟫_ℝ - logisticSigmoid 0) • u j)‖ =
        ‖∑ j : Fin dy, (logisticSigmoid ⟪u j, x⟫_ℝ - logisticSigmoid 0) • u j‖ from
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [norm_sq_tIplaPair])]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨by linarith [logisticSigmoid_pos ⟪u j, x⟫_ℝ, logisticSigmoid_lt_one 0],
       by linarith [logisticSigmoid_lt_one ⟪u j, x⟫_ℝ, logisticSigmoid_pos 0]⟩)
  have htest := hmono v 0; rw [sub_zero] at htest
  have hcs := (real_inner_le_norm v (gradient (logisticThinTailPot C₂ σ u y) v -
      gradient (logisticThinTailPot C₂ σ u y) 0)).trans
    (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _))
  have hv_pos : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hv_norm; exact (by positivity : 0 < 2 * t ^ 2).ne' hv_norm.symm
  have hmul : μ * ‖v‖ ≤ C := by nlinarith
  have hv_gt : t < ‖v‖ :=
    (sq_lt_sq₀ ht_pos.le hv_pos.le).mp (by rw [hv_norm]; nlinarith [sq_pos_of_pos ht_pos])
  have ht_mul : μ * t = C + 1 := by dsimp [t]; field_simp [hμ.ne']
  nlinarith

/-- Quadratic Gaussian-prior regularization of `logisticThinTailPot` adding
`(α / 2) * ‖tIplaPairTheta v‖ ^ 2`. -/
def regularizedLogisticThinTailPot {d dy : ℕ} (α C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : ℝ :=
  logisticThinTailPot C₂ σ u y v + (α / 2) * ‖tIplaPairTheta v‖ ^ 2

/-- Definitional formula for `regularizedLogisticThinTailPot`. -/
theorem regularizedLogisticThinTailPot_def {d dy : ℕ} (α C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    regularizedLogisticThinTailPot α C₂ σ u y v =
      logisticThinTailPot C₂ σ u y v + (α / 2) * ‖tIplaPairTheta v‖ ^ 2 := rfl

/-- Smoothness (`ContDiff ℝ n`) of `regularizedLogisticThinTailPot α C₂ σ u y`. -/
theorem contDiff_regularizedLogisticThinTailPot {d dy : ℕ} {n : WithTop ℕ∞} (α C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ) :
    ContDiff ℝ n (regularizedLogisticThinTailPot α C₂ σ u y) := by
  rw [show regularizedLogisticThinTailPot α C₂ σ u y = _ from
    funext (regularizedLogisticThinTailPot_def α C₂ σ u y)]
  exact (contDiff_logisticThinTailPot C₂ σ u y).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_tIplaPairTheta))

private lemma hasGradientAt_half_norm_tIplaPairTheta {dθ dx : ℕ} (α : ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦ (α / 2) * ‖tIplaPairTheta w‖ ^ 2)
      (tIplaPair (α • tIplaPairTheta v) 0) v := by
  have hfd := ((hasStrictFDerivAt_norm_sq (tIplaPairTheta v)).hasFDerivAt.comp v
    (tIplaPairThetaCLM dθ dx).hasFDerivAt).const_mul (α / 2)
  refine hasGradientAt_of_tIplaPair_fderiv hfd fun h ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, tIplaPairThetaCLM_apply,
    innerSL_apply_apply, inner_zero_left, add_zero, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, real_inner_smul_left]; ring

/-- Exact gradient of `regularizedLogisticThinTailPot`. -/
theorem gradient_regularizedLogisticThinTailPot {d dy : ℕ} (α C₂ σ : ℝ)
    (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    gradient (regularizedLogisticThinTailPot α C₂ σ u y) v =
      gradient (logisticThinTailPot C₂ σ u y) v + tIplaPair (α • tIplaPairTheta v) 0 := by
  change gradient (logisticThinTailPot C₂ σ u y +
      fun w ↦ (α / 2) * ‖tIplaPairTheta w‖ ^ 2) v = _
  rw [TauCeti.gradient_add ((hasGradientAt_logisticThinTailPot C₂ σ u y v).differentiableAt)
      ((hasGradientAt_half_norm_tIplaPairTheta α v).differentiableAt),
    (hasGradientAt_half_norm_tIplaPairTheta α v).gradient]

/-- Polynomial local Lipschitz gradient condition (`ℓ = 2`) for `regularizedLogisticThinTailPot`. -/
theorem hasPolyLipGrad_regularizedLogisticThinTailPot {d dy : ℕ} {α : ℝ} (hα : 0 < α)
    (C₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ) :
    HasPolyLipGrad
      (max (64 / σ ^ 4) (8 / σ ^ 2 + α + (1 / 4) * ∑ j : Fin dy, ‖u j‖ ^ 2)) 2
      (regularizedLogisticThinTailPot α C₂ σ u y) := by
  let A : ℝ := 64 / σ ^ 4; let B : ℝ := 8 / σ ^ 2 + α + (1 / 4 : ℝ) * ∑ j : Fin dy, ‖u j‖ ^ 2
  refine ⟨contDiff_regularizedLogisticThinTailPot α C₂ σ u y, lt_max_of_lt_left (by positivity),
    by norm_num, fun v v' ↦ ?_⟩
  rw [gradient_regularizedLogisticThinTailPot, gradient_regularizedLogisticThinTailPot,
    show (gradient (logisticThinTailPot C₂ σ u y) v + tIplaPair (α • tIplaPairTheta v) 0) -
        (gradient (logisticThinTailPot C₂ σ u y) v' + tIplaPair (α • tIplaPairTheta v') 0) =
      (gradient (logisticThinTailPot C₂ σ u y) v - gradient (logisticThinTailPot C₂ σ u y) v') +
        tIplaPair (α • (tIplaPairTheta v - tIplaPairTheta v')) 0 from by
      rw [add_sub_add_comm, ← tIplaPair_sub, sub_zero, smul_sub]]
  have h1 := norm_logisticThinTail_diff_split (C₂ := C₂) σ u y v v'
  have h2 :
      ‖tIplaPair (α • (tIplaPairTheta v - tIplaPairTheta v')) (0 : EuclideanSpace ℝ (Fin d))‖ ≤
        α * ‖v - v'‖ := by
    rw [show ‖tIplaPair (α • (tIplaPairTheta v - tIplaPairTheta v'))
        (0 : EuclideanSpace ℝ (Fin d))‖ = α * ‖tIplaPairTheta (v - v')‖ from
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
        rw [norm_sq_tIplaPair, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul,
          Real.norm_of_nonneg hα.le, tIplaPairTheta_sub, mul_pow])]
    exact mul_le_mul_of_nonneg_left (norm_tIplaPairTheta_le (v - v')) hα.le
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  have h48 : 48 / σ ^ 4 ≤ max A B :=
    (by dsimp [A]; gcongr; norm_num : 48 / σ ^ 4 ≤ A).trans (le_max_left A B)
  calc _ ≤ (48 / σ ^ 4 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) + B) * ‖v - v'‖ := by dsimp [B]; linarith
    _ ≤ max A B * (1 + ‖v‖ ^ (2 : ℝ) + ‖v'‖ ^ (2 : ℝ)) * ‖v - v'‖ :=
        mul_le_mul_of_nonneg_right (polyLip_quad_bound h48 (le_max_right A B)) (norm_nonneg _)

/-- Sharp global strong convexity for `regularizedLogisticThinTailPot` with modulus
`2 * α / (4 + α * σ ^ 2)` whenever `0 < α` and `0 < σ`. -/
theorem hasStrongConvexGrad_regularizedLogisticThinTailPot {d dy : ℕ} {α : ℝ} (hα : 0 < α)
    (C₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ) :
    HasStrongConvexGrad (2 * α / (4 + α * σ ^ 2)) (regularizedLogisticThinTailPot α C₂ σ u y) := by
  refine ⟨contDiff_regularizedLogisticThinTailPot α C₂ σ u y, by positivity, fun v v' ↦ ?_⟩
  rw [gradient_regularizedLogisticThinTailPot, gradient_regularizedLogisticThinTailPot,
    gradient_logisticThinTailPot, gradient_logisticThinTailPot]
  let δθ := tIplaPairTheta v - tIplaPairTheta v'; let δx := tIplaPairX v - tIplaPairX v'
  let δ := tIplaPairX v - tIplaPairTheta v; let δ' := tIplaPairX v' - tIplaPairTheta v'
  have hv_diff : v - v' = tIplaPair δθ δx := by ext p; rcases p with i | i <;> simp [δθ, δx]
  have hs_sub : (∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ - y j) • u j) -
      (∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v'⟫_ℝ - y j) • u j) =
      ∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ -
        logisticSigmoid ⟪u j, tIplaPairX v'⟫_ℝ) • u j := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]; congr 1; ring
  rw [add_sub_add_comm, ← tIplaPair_sub, ← tIplaPair_sub, ← tIplaPair_add, hv_diff, inner_tIplaPair,
    norm_sq_tIplaPair, sub_zero, add_sub_add_comm, add_zero, hs_sub, inner_add_right,
    inner_add_right]
  have hlog : 0 ≤ ⟪δx, ∑ j : Fin dy, (logisticSigmoid ⟪u j, tIplaPairX v⟫_ℝ -
      logisticSigmoid ⟪u j, tIplaPairX v'⟫_ℝ) • u j⟫_ℝ := by
    rw [inner_sum]; refine Finset.sum_nonneg fun j _ ↦ ?_
    have hdx : ⟪δx, u j⟫_ℝ = ⟪u j, tIplaPairX v⟫_ℝ - ⟪u j, tIplaPairX v'⟫_ℝ := by
      rw [real_inner_comm]; simp [δx, inner_sub_right]
    rw [inner_smul_right, hdx, logisticSigmoid_eq_sigmoid, logisticSigmoid_eq_sigmoid]
    rcases le_total ⟪u j, tIplaPairX v'⟫_ℝ ⟪u j, tIplaPairX v⟫_ℝ with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (Real.sigmoid_monotone hle)) (sub_nonneg.mpr hle)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.sigmoid_monotone hle)) (sub_nonpos.mpr hle)
  have h4 : 0 ≤ (4 / σ ^ 4) * ∑ i : Fin d, (δ i - δ' i) * (δ i ^ 3 - δ' i ^ 3) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [show (δ i - δ' i) * (δ i ^ 3 - δ' i ^ 3) =
      (δ i - δ' i) ^ 2 * (δ i ^ 2 + δ i * δ' i + δ' i ^ 2) by ring]
    exact mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (δ i + δ' i / 2), sq_nonneg (δ' i)])
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  have hquad : (2 * α / (4 + α * σ ^ 2)) * (∑ i : Fin d, δθ i ^ 2 + ∑ i : Fin d, δx i ^ 2) ≤
      (2 / σ ^ 2) * ∑ i : Fin d, (δx i - δθ i) ^ 2 + α * ∑ i : Fin d, δθ i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 + α * σ ^ 2),
      ← mul_le_mul_iff_right₀ (by positivity : 0 < σ ^ 2)]
    have hrhs : σ ^ 2 * ((2 / σ ^ 2 * (δx i - δθ i) ^ 2 + α * δθ i ^ 2) * (4 + α * σ ^ 2)) =
        (2 * (δx i - δθ i) ^ 2 + α * σ ^ 2 * δθ i ^ 2) * (4 + α * σ ^ 2) := by
      field_simp [hσ.ne']
    rw [hrhs]; nlinarith [sq_nonneg (4 * δx i - (4 + α * σ ^ 2) * δθ i),
      sq_nonneg (α * σ ^ 2 * δθ i)]
  simp only [Real.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hsplit :
      (∑ i : Fin d, δθ i * (-(4 / σ ^ 4 * (tIplaPairX v i - tIplaPairTheta v i) ^ 3 +
            2 / σ ^ 2 * (tIplaPairX v i - tIplaPairTheta v i)) -
          -(4 / σ ^ 4 * (tIplaPairX v' i - tIplaPairTheta v' i) ^ 3 +
            2 / σ ^ 2 * (tIplaPairX v' i - tIplaPairTheta v' i))) +
        ∑ i : Fin d, δθ i * (α * tIplaPairTheta v i - α * tIplaPairTheta v' i)) +
      ∑ i : Fin d, δx i * ((4 / σ ^ 4 * (tIplaPairX v i - tIplaPairTheta v i) ^ 3 +
            2 / σ ^ 2 * (tIplaPairX v i - tIplaPairTheta v i)) -
          (4 / σ ^ 4 * (tIplaPairX v' i - tIplaPairTheta v' i) ^ 3 +
            2 / σ ^ 2 * (tIplaPairX v' i - tIplaPairTheta v' i))) =
      (4 / σ ^ 4) * ∑ i : Fin d, (δ i - δ' i) * (δ i ^ 3 - δ' i ^ 3) +
        (2 / σ ^ 2) * ∑ i : Fin d, (δx i - δθ i) ^ 2 + α * ∑ i : Fin d, δθ i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hδi : δ i - δ' i = δx i - δθ i := by simp only [δ, δ', δx, δθ, PiLp.sub_apply]; ring
    have hθi : tIplaPairTheta v i - tIplaPairTheta v' i = δθ i := rfl
    change δθ i * (-(4 / σ ^ 4 * δ i ^ 3 + 2 / σ ^ 2 * δ i) -
          -(4 / σ ^ 4 * δ' i ^ 3 + 2 / σ ^ 2 * δ' i)) +
        δθ i * (α * tIplaPairTheta v i - α * tIplaPairTheta v' i) +
        δx i * ((4 / σ ^ 4 * δ i ^ 3 + 2 / σ ^ 2 * δ i) -
          (4 / σ ^ 4 * δ' i ^ 3 + 2 / σ ^ 2 * δ' i)) = _
    calc _ = (4 / σ ^ 4 * (δ i ^ 3 - δ' i ^ 3) + 2 / σ ^ 2 * (δ i - δ' i)) * (δx i - δθ i) +
            α * (tIplaPairTheta v i - tIplaPairTheta v' i) * δθ i := by ring
      _ = _ := by rw [hδi, hθi]; ring
  linarith

end LogisticRegression

end Papers.arxiv_2403_19587

end
end
