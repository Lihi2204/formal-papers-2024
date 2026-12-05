module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regularized Logistic Regression Model, Sign Erratum, and Soft-Thresholding Proximal Operator

This module formalizes the binary classification regularized logistic regression model of Section 6
(`eq: logistic_ori` and `eq: logistic`) of Song–Wang–Yuan–Yue (`arXiv:2409.16971v3`, bundled source
`arxiv.tex`), including:

1. The logistic sigmoid `sigmoid` and its elementary calculus bounds.
2. A concrete counterexample (`not_convexOn_logisticLossLiteral`) demonstrating that the literal
   formula in `eq: logistic` omits the leading minus sign of the negative log-likelihood and is
   therefore nonconvex (hence not `μ`-strongly convex) for `a = (4)`, `b = 1`, `μ = 1`.
3. The repaired negative log-likelihood `logisticLoss`, its `C²` regularity, exact gradient,
   exact Euclidean Hessian matrix, Loewner sandwich bounds `μ • 1 ≤ ∇²f_i(x) ≤ ((1/4)‖a‖² + μ) • 1`,
   `μ`-strong convexity, and `((1/4)‖a‖² + μ)`- and `(‖a‖² + μ)`-Lipschitz gradient bounds.
4. The `ℓ₁` regularizer `l1Regularizer`, its properness, epigraph convexity, lower semicontinuity,
   closed-form soft-thresholding proximal operator `softThreshold`, and diagonal `0/1` Fréchet
   Jacobian away from the threshold locus (witnessing Assumption 5.5 on `ℓ₁`).

## Main declarations

* `Papers.«arxiv-2409.16971».sigmoid`, `sigmoid_pos`, `sigmoid_lt_one`,
  `one_sub_sigmoid`, `hasDerivAt_sigmoid`, `sigmoid_mul_one_sub_le_quarter`.
* `Papers.«arxiv-2409.16971».logisticLossLiteral`,
  `Papers.«arxiv-2409.16971».logisticLoss`,
  `Papers.«arxiv-2409.16971».l1Regularizer`.
* `Papers.«arxiv-2409.16971».not_convexOn_logisticLossLiteral`,
  `Papers.«arxiv-2409.16971».not_strongConvexOn_logisticLossLiteral`.
* `Papers.«arxiv-2409.16971».logisticLoss_eq_log_one_add_exp_sub`,
  `Papers.«arxiv-2409.16971».contDiff_logisticLoss`,
  `Papers.«arxiv-2409.16971».hasGradientAt_logisticLoss`,
  `Papers.«arxiv-2409.16971».hessianMatrix_logisticLoss`,
  `Papers.«arxiv-2409.16971».loewner_le_hessianMatrix_logisticLoss`,
  `Papers.«arxiv-2409.16971».hessianMatrix_logisticLoss_le_loewner`,
  `Papers.«arxiv-2409.16971».hessianMatrix_logisticLoss_le_loewner_paper`,
  `Papers.«arxiv-2409.16971».strongConvexOn_logisticLoss`,
  `Papers.«arxiv-2409.16971».hasLipschitzGrad_logisticLoss_sharp`,
  `Papers.«arxiv-2409.16971».hasLipschitzGrad_logisticLoss`.
* `Papers.«arxiv-2409.16971».isProper_l1Regularizer`,
  `Papers.«arxiv-2409.16971».convex_epigraph_l1Regularizer`,
  `Papers.«arxiv-2409.16971».lowerSemicontinuous_l1Regularizer`,
  `Papers.«arxiv-2409.16971».softThreshold`,
  `Papers.«arxiv-2409.16971».proximalMap_l1Regularizer`,
  `Papers.«arxiv-2409.16971».hasFDerivAt_softThreshold`.

## Source correspondence

Anchored to `arxiv.tex`:

* Section 6 (`\label{eq: logistic_ori}`, `\label{eq: logistic}`):
  `sigmoid`, `logisticLossLiteral`, `logisticLoss`, `l1Regularizer`,
  `not_convexOn_logisticLossLiteral`, `strongConvexOn_logisticLoss`,
  `hasLipschitzGrad_logisticLoss_sharp`, `hasLipschitzGrad_logisticLoss`.
* Section 5.2, Assumption 5.5 (`\label{ass: assumption2}`):
  `softThreshold`, `proximalMap_l1Regularizer`, `hasFDerivAt_softThreshold`.

## Formalization notes

* In `\label{eq: logistic_ori}` and `\label{eq: logistic}` of `arxiv.tex`, the component
  loss is printed as the positive log-likelihood
  `b_i log(c(x; a_i)) + (1 - b_i) log(1 - c(x; a_i)) (+ (μ/2) ‖x‖²)` without the leading minus
  sign required for the negative log-likelihood; `not_convexOn_logisticLossLiteral` proves that
  the literal formula fails convexity (and `μ`-strong convexity) on `ℝ¹` for `a = (4)`, `b = 1`,
  `μ = 1`. Negating the log-likelihood term (`logisticLoss`) restores `μ`-strong convexity and
  `((1/4) ‖a‖² + μ)`-smoothness (hence `(‖a‖² + μ)`-smoothness as stated in Section 6).
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff InnerProductSpace MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### 1. Logistic Sigmoid and Scalar Calculus Bounds -/

section Sigmoid

/-- The logistic sigmoid function `σ(t) = (1 + exp(-t))⁻¹`. -/
def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Defining formula for `sigmoid`. -/
theorem sigmoid_def (t : ℝ) : sigmoid t = (1 + Real.exp (-t))⁻¹ := rfl

/-- The logistic sigmoid is strictly positive for every `t : ℝ`. -/
theorem sigmoid_pos (t : ℝ) : 0 < sigmoid t := by
  rw [sigmoid_def]
  positivity

/-- The logistic sigmoid is strictly less than `1` for every `t : ℝ`. -/
theorem sigmoid_lt_one (t : ℝ) : sigmoid t < 1 := by
  rw [sigmoid_def]
  have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Symmetry identity `1 - sigmoid t = sigmoid (-t)`. -/
theorem one_sub_sigmoid (t : ℝ) : 1 - sigmoid t = sigmoid (-t) := by
  rw [sigmoid_def, sigmoid_def, neg_neg]
  have h1 : 1 + Real.exp (-t) ≠ 0 := by positivity
  have h2 : 1 + Real.exp t ≠ 0 := by positivity
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [h1, h2]
  linarith

/-- Derivative of the logistic sigmoid: `σ'(t) = σ(t) (1 - σ(t))`. -/
theorem hasDerivAt_sigmoid (t : ℝ) :
    HasDerivAt sigmoid (sigmoid t * (1 - sigmoid t)) t := by
  have hpos : 1 + Real.exp (-t) ≠ 0 := by positivity
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa using h1.const_add 1
  have hinv := hden.inv hpos
  refine hinv.congr_deriv ?_
  rw [sigmoid_def]
  field_simp [hpos]
  ring

/-- Upper bound `σ(t) (1 - σ(t)) ≤ 1 / 4` on the sigmoid derivative. -/
theorem sigmoid_mul_one_sub_le_quarter (t : ℝ) :
    sigmoid t * (1 - sigmoid t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (sigmoid t - 1 / 2)]

/-- `1 / 4`-Lipschitz continuity of the scalar logistic sigmoid. -/
private lemma abs_sigmoid_sub_sigmoid_le (s t : ℝ) :
    |sigmoid s - sigmoid t| ≤ (1 / 4 : ℝ) * |s - t| := by
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this t s (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigmoid
      (fun u ↦ sigmoid u * (1 - sigmoid u)) hlt
      (fun u _ ↦ (hasDerivAt_sigmoid u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hasDerivAt_sigmoid u)
    have hdiff : sigmoid s - sigmoid t = sigmoid c * (1 - sigmoid c) * (s - t) := by
      have hne : s - t ≠ 0 := sub_ne_zero.2 hlt.ne'
      field_simp [hne] at hc
      linarith
    have hnn : 0 ≤ sigmoid c * (1 - sigmoid c) :=
      mul_nonneg (sigmoid_pos c).le (sub_nonneg.2 (sigmoid_lt_one c).le)
    rw [hdiff, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (sigmoid_mul_one_sub_le_quarter c) (abs_nonneg _)

/-- Softplus identity: `-(b * log (σ t) + (1 - b) * log (1 - σ t)) = log (1 + exp t) - b * t`. -/
private lemma neg_log_likelihood_eq (b t : ℝ) :
    -(b * Real.log (sigmoid t) + (1 - b) * Real.log (1 - sigmoid t)) =
      Real.log (1 + Real.exp t) - b * t := by
  have h1 : Real.log (sigmoid t) = -Real.log (1 + Real.exp (-t)) := by
    rw [sigmoid_def, Real.log_inv]
  have h2 : Real.log (1 - sigmoid t) = -Real.log (1 + Real.exp t) := by
    rw [one_sub_sigmoid, sigmoid_def, neg_neg, Real.log_inv]
  have h3 : Real.log (1 + Real.exp (-t)) = Real.log (1 + Real.exp t) - t := by
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hsum : 0 < 1 + Real.exp t := by positivity
    have hprod : 1 + Real.exp (-t) = (1 + Real.exp t) * Real.exp (-t) := by
      rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [hprod, Real.log_mul hsum.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [h1, h2, h3]
  ring

/-- Derivative of the scalar softplus function `t ↦ log (1 + exp t)` is `sigmoid t`. -/
private lemma hasDerivAt_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s)) (sigmoid t) t := by
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  have h1 := ((Real.hasDerivAt_exp t).const_add 1).log hpos
  refine h1.congr_deriv ?_
  rw [sigmoid_def]
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 + Real.exp (-t) ≠ 0 := by positivity
  field_simp [hpos, h2]
  linarith

end Sigmoid

/-! ### 2. Logistic Regression Loss Definitions and `ℓ₁` Regularizer -/

section Definitions

variable {ι : Type*} [Fintype ι]

/-- The literal component loss omitting the leading minus sign on the log-likelihood term:
`f_literal(x) = b * log(σ(⟪a, x⟫)) + (1 - b) * log(1 - σ(⟪a, x⟫)) + (μ / 2) * ‖x‖²`. -/
def logisticLossLiteral (a : EuclideanSpace ℝ ι) (b μ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  b * Real.log (sigmoid ⟪a, x⟫_ℝ) + (1 - b) * Real.log (1 - sigmoid ⟪a, x⟫_ℝ) +
    (μ / 2) * ‖x‖ ^ 2

/-- Defining formula for `logisticLossLiteral`. -/
theorem logisticLossLiteral_def (a : EuclideanSpace ℝ ι) (b μ : ℝ) (x : EuclideanSpace ℝ ι) :
    logisticLossLiteral a b μ x =
      b * Real.log (sigmoid ⟪a, x⟫_ℝ) + (1 - b) * Real.log (1 - sigmoid ⟪a, x⟫_ℝ) +
        (μ / 2) * ‖x‖ ^ 2 := rfl

/-- The repaired regularized binary logistic regression component loss (negative log-likelihood
plus quadratic `ℓ₂` regularization):
`f(x) = -(b * log(σ(⟪a, x⟫)) + (1 - b) * log(1 - σ(⟪a, x⟫))) + (μ / 2) * ‖x‖²`. -/
def logisticLoss (a : EuclideanSpace ℝ ι) (b μ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -(b * Real.log (sigmoid ⟪a, x⟫_ℝ) + (1 - b) * Real.log (1 - sigmoid ⟪a, x⟫_ℝ)) +
    (μ / 2) * ‖x‖ ^ 2

/-- Defining formula for `logisticLoss`. -/
theorem logisticLoss_def (a : EuclideanSpace ℝ ι) (b μ : ℝ) (x : EuclideanSpace ℝ ι) :
    logisticLoss a b μ x =
      -(b * Real.log (sigmoid ⟪a, x⟫_ℝ) + (1 - b) * Real.log (1 - sigmoid ⟪a, x⟫_ℝ)) +
        (μ / 2) * ‖x‖ ^ 2 := rfl

/-- The `ℓ₁` regularizer `h(x) = λ ‖x‖₁` as an extended-real functional
`EuclideanSpace ℝ ι → EReal`. -/
def l1Regularizer (lam : ℝ) (x : EuclideanSpace ℝ ι) : EReal :=
  ((lam * ∑ j : ι, |x.ofLp j| : ℝ) : EReal)

/-- Defining formula for `l1Regularizer`. -/
theorem l1Regularizer_def (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    l1Regularizer lam x = ((lam * ∑ j : ι, |x.ofLp j| : ℝ) : EReal) := rfl

end Definitions

/-! ### 3. Counterexample to Convexity of the Literal Formula -/

section Counterexample

/-- Counterexample showing non-convexity when the leading minus sign on the log-likelihood is
omitted: on `EuclideanSpace ℝ (Fin 1)` with feature `a = (4)`, label `b = 1`, and regularization
`μ = 1`, `logisticLossLiteral` is not convex on `Set.univ`. -/
theorem not_convexOn_logisticLossLiteral :
    ¬ ConvexOn ℝ Set.univ
      (logisticLossLiteral (EuclideanSpace.single (0 : Fin 1) (4 : ℝ)) 1 1) := by
  intro hconv
  let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (4 : ℝ)
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
    ext i
    fin_cases i
    simp [x, y]
  have hineq := hconv.2 (mem_univ x) (mem_univ y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [hmid] at hineq
  simp only [smul_eq_mul, logisticLossLiteral_def, inner_zero_right, norm_zero, sq, mul_zero,
    add_zero, sub_self, zero_mul, one_mul] at hineq
  have hax : ⟪a, x⟫_ℝ = -4 := by
    simp [a, x, EuclideanSpace.inner_single_left]
  have hay : ⟪a, y⟫_ℝ = 4 := by
    simp [a, y, EuclideanSpace.inner_single_left]
  have hnx : ‖x‖ = 1 := by simp [x]
  have hny : ‖y‖ = 1 := by simp [y]
  rw [hax, hay, hnx, hny] at hineq
  have hs0 : Real.log (sigmoid 0) = -Real.log 2 := by
    rw [sigmoid_def, neg_zero, Real.exp_zero, Real.log_inv]
    norm_num
  have hsneg : Real.log (sigmoid (-4)) = -4 - Real.log (1 + Real.exp (-4)) := by
    rw [sigmoid_def, neg_neg, Real.log_inv]
    have hprod : 1 + Real.exp (4 : ℝ) = Real.exp 4 * (1 + Real.exp (-4)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [hprod, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    ring
  have hspos : Real.log (sigmoid 4) = -Real.log (1 + Real.exp (-4)) := by
    rw [sigmoid_def, Real.log_inv]
  rw [hs0, hsneg, hspos] at hineq
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hlog1e : 0 < Real.log (1 + Real.exp (-4)) :=
    Real.log_pos (by linarith [Real.exp_pos (-4 : ℝ)])
  linarith

/-- Consequently, `logisticLossLiteral` is not `1`-strongly convex for `a = (4)`, `b = 1`,
`μ = 1`. -/
theorem not_strongConvexOn_logisticLossLiteral :
    ¬ StrongConvexOn Set.univ 1
      (logisticLossLiteral (EuclideanSpace.single (0 : Fin 1) (4 : ℝ)) 1 1) :=
  fun h ↦ not_convexOn_logisticLossLiteral (h.convexOn fun _ ↦ by positivity)

end Counterexample

/-! ### 4. Regularity, Gradient, Hessian, Strong Convexity, and Smoothness of `logisticLoss` -/

section LogisticLossProperties

variable {ι : Type*} [Fintype ι]

/-- Softplus simplification of the repaired logistic loss:
`logisticLoss a b μ x = log(1 + exp(⟪a, x⟫)) - b * ⟪a, x⟫ + (μ / 2) * ‖x‖²`. -/
theorem logisticLoss_eq_log_one_add_exp_sub (a : EuclideanSpace ℝ ι) (b μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    logisticLoss a b μ x =
      Real.log (1 + Real.exp ⟪a, x⟫_ℝ) - b * ⟪a, x⟫_ℝ + (μ / 2) * ‖x‖ ^ 2 := by
  rw [logisticLoss_def, neg_log_likelihood_eq]

/-- The repaired logistic loss is twice continuously differentiable (`C²`) on
`EuclideanSpace ℝ ι`. -/
theorem contDiff_logisticLoss (a : EuclideanSpace ℝ ι) (b μ : ℝ) :
    ContDiff ℝ 2 (logisticLoss a b μ) := by
  have heq : logisticLoss a b μ =
      fun x ↦ Real.log (1 + Real.exp ⟪a, x⟫_ℝ) - b * ⟪a, x⟫_ℝ + (μ / 2) * ‖x‖ ^ 2 :=
    funext (logisticLoss_eq_log_one_add_exp_sub a b μ)
  rw [heq]
  have hlin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫_ℝ) :=
    (innerSL ℝ a).contDiff
  have hlog : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + Real.exp ⟪a, x⟫_ℝ)) :=
    (contDiff_const.add (Real.contDiff_exp.comp hlin)).log fun x ↦
      (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hquad : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ (μ / 2) * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  exact (hlog.sub (contDiff_const.mul hlin)).add hquad

/-- Exact gradient of the repaired logistic loss:
`∇ f(x) = (σ(⟪a, x⟫) - b) • a + μ • x`. -/
theorem hasGradientAt_logisticLoss (a : EuclideanSpace ℝ ι) (b μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (logisticLoss a b μ) ((sigmoid ⟪a, x⟫_ℝ - b) • a + μ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : logisticLoss a b μ =
      fun y ↦ Real.log (1 + Real.exp ⟪a, y⟫_ℝ) - b * ⟪a, y⟫_ℝ + (μ / 2) * ‖y‖ ^ 2 :=
    funext (logisticLoss_eq_log_one_add_exp_sub a b μ)
  rw [heq]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ Real.log (1 + Real.exp ⟪a, y⟫_ℝ))
      (sigmoid ⟪a, x⟫_ℝ • innerSL ℝ a) x :=
    (hasDerivAt_log_one_add_exp ⟪a, x⟫_ℝ).comp_hasFDerivAt x (innerSL ℝ a).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ b * ⟪a, y⟫_ℝ) (b • innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt.const_mul b
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (μ / 2) * ‖y‖ ^ 2) (μ • innerSL ℝ x) x := by
    have hsq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (μ / 2)
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  refine ((h1.sub h2).add h3).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  ring

/-- Exact Fréchet derivative of the gradient field of `logisticLoss`. -/
private lemma hasFDerivAt_logisticLoss_grad (a : EuclideanSpace ℝ ι) (b μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (sigmoid ⟪a, y⟫_ℝ - b) • a + μ • y)
      ((sigmoid ⟪a, x⟫_ℝ * (1 - sigmoid ⟪a, x⟫_ℝ)) • (innerSL ℝ a).smulRight a +
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := by
  have hsig : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ sigmoid ⟪a, y⟫_ℝ - b)
      ((sigmoid ⟪a, x⟫_ℝ * (1 - sigmoid ⟪a, x⟫_ℝ)) • innerSL ℝ a) x := by
    have h1 := (hasDerivAt_sigmoid ⟪a, x⟫_ℝ).comp_hasFDerivAt x (innerSL ℝ a).hasFDerivAt
    exact h1.sub_const b
  have hfirst : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (sigmoid ⟪a, y⟫_ℝ - b) • a)
      (((sigmoid ⟪a, x⟫_ℝ * (1 - sigmoid ⟪a, x⟫_ℝ)) • innerSL ℝ a).smulRight a) x :=
    hsig.smul_const a
  have hsecond : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ μ • y)
      (μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    (hasFDerivAt_id x).const_smul μ
  refine (hfirst.add hsecond).congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.smulRight_apply, smul_smul]

end LogisticLossProperties

section L1RegularizerAux

/-- The rank-one outer product `v vᵀ` is positive semidefinite. -/
private lemma posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · ext j k
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
      simp only [star_trivial, Matrix.vecMulVec_mulVec, dotProduct_smul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sq]
      rw [dotProduct_comm w v]
    rw [hquad]
    exact sq_nonneg _

end L1RegularizerAux

section LogisticLossProperties2

variable {ι : Type*} [Fintype ι]

/-- Loewner upper bound `a aᵀ ≤ ‖a‖² • I` on the rank-one outer product via Cauchy–Schwarz. -/
private lemma vecMulVec_self_le_norm_sq_smul_one [DecidableEq ι] (a : EuclideanSpace ℝ ι) :
    Matrix.vecMulVec a.ofLp a.ofLp ≤ ‖a‖ ^ 2 • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · ext j k
    simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  · let wE : EuclideanSpace ℝ ι := WithLp.toLp 2 w
    have h1 : star w ⬝ᵥ ((‖a‖ ^ 2 • (1 : Matrix ι ι ℝ) - Matrix.vecMulVec a.ofLp a.ofLp) *ᵥ w) =
        ‖a‖ ^ 2 * ‖wE‖ ^ 2 - ⟪a, wE⟫_ℝ ^ 2 := by
      have hnw : w ⬝ᵥ w = ‖wE‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, wE, sq]
      have hin : a.ofLp ⬝ᵥ w = ⟪a, wE⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct_comm, wE]
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [hnw, dotProduct_comm w a.ofLp, hin]
      ring
    rw [h1]
    have hcs' : |⟪a, wE⟫_ℝ| ≤ ‖a‖ * ‖wE‖ := abs_real_inner_le_norm a wE
    have hsq : ⟪a, wE⟫_ℝ ^ 2 ≤ (‖a‖ * ‖wE‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs' 2
    linarith [show (‖a‖ * ‖wE‖) ^ 2 = ‖a‖ ^ 2 * ‖wE‖ ^ 2 by ring]

section Hessian

variable [DecidableEq ι]

/-- Exact Euclidean Hessian matrix of `logisticLoss`:
`∇² f(x) = σ(⟪a, x⟫)(1 - σ(⟪a, x⟫)) • (a aᵀ) + μ I`. -/
theorem hessianMatrix_logisticLoss (a : EuclideanSpace ℝ ι) (b μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (logisticLoss a b μ) x =
      (sigmoid ⟪a, x⟫_ℝ * (1 - sigmoid ⟪a, x⟫_ℝ)) • Matrix.vecMulVec a.ofLp a.ofLp + μ • 1 := by
  have hgrad_eq : gradient (logisticLoss a b μ) =
      fun y ↦ (sigmoid ⟪a, y⟫_ℝ - b) • a + μ • y :=
    funext fun y ↦ (hasGradientAt_logisticLoss a b μ y).gradient
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (logisticLoss a b μ)) x :=
    (((contDiff_logisticLoss a b μ).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  have hdf : fderiv ℝ (gradient (logisticLoss a b μ)) x =
      (sigmoid ⟪a, x⟫_ℝ * (1 - sigmoid ⟪a, x⟫_ℝ)) • (innerSL ℝ a).smulRight a +
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
    rw [hgrad_eq]
    exact (hasFDerivAt_logisticLoss_grad a b μ x).fderiv
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hdf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
  by_cases hjk : j = k
  · subst hjk
    simp [mul_comm]
  · simp [hjk, Ne.symm hjk]

/-- Loewner lower bound on the Hessian of `logisticLoss`: `μ • I ≤ ∇² f(x)`. -/
theorem loewner_le_hessianMatrix_logisticLoss (a : EuclideanSpace ℝ ι) (b μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMatrix (logisticLoss a b μ) x := by
  rw [hessianMatrix_logisticLoss, Matrix.le_iff, add_sub_cancel_right]
  exact (posSemidef_vecMulVec_self a.ofLp).smul
    (mul_nonneg (sigmoid_pos _).le (sub_nonneg.2 (sigmoid_lt_one _).le))

/-- Sharp Loewner upper bound on the Hessian of `logisticLoss`:
`∇² f(x) ≤ ((1 / 4) * ‖a‖² + μ) • I`. -/
theorem hessianMatrix_logisticLoss_le_loewner (a : EuclideanSpace ℝ ι) (b μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (logisticLoss a b μ) x ≤
      ((1 / 4 : ℝ) * ‖a‖ ^ 2 + μ) • (1 : Matrix ι ι ℝ) := by
  rw [hessianMatrix_logisticLoss, add_smul]
  refine add_le_add ?_ le_rfl
  have h1 : (sigmoid ⟪a, x⟫_ℝ * (1 - sigmoid ⟪a, x⟫_ℝ)) • Matrix.vecMulVec a.ofLp a.ofLp ≤
      (sigmoid ⟪a, x⟫_ℝ * (1 - sigmoid ⟪a, x⟫_ℝ)) • (‖a‖ ^ 2 • (1 : Matrix ι ι ℝ)) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.1 (vecMulVec_self_le_norm_sq_smul_one a)).smul
      (mul_nonneg (sigmoid_pos _).le (sub_nonneg.2 (sigmoid_lt_one _).le))
  refine h1.trans ?_
  rw [smul_smul, Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul
    (sub_nonneg.2 (mul_le_mul_of_nonneg_right (sigmoid_mul_one_sub_le_quarter _) (sq_nonneg _)))

/-- Paper-stated Loewner upper bound on the Hessian of `logisticLoss`:
`∇² f(x) ≤ (‖a‖² + μ) • I`. -/
theorem hessianMatrix_logisticLoss_le_loewner_paper (a : EuclideanSpace ℝ ι) (b μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (logisticLoss a b μ) x ≤ (‖a‖ ^ 2 + μ) • (1 : Matrix ι ι ℝ) := by
  refine (hessianMatrix_logisticLoss_le_loewner a b μ x).trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (by nlinarith [sq_nonneg ‖a‖])

end Hessian

/-- Scalar softplus convexity: `t ↦ log(1 + exp t)` is convex on `Set.univ`. -/
private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  refine convexOn_univ_of_deriv2_nonneg ?_ ?_ ?_
  · exact fun t ↦ (hasDerivAt_log_one_add_exp t).differentiableAt
  · have hd : deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t)) = sigmoid :=
      funext fun t ↦ (hasDerivAt_log_one_add_exp t).deriv
    rw [hd]
    exact fun t ↦ (hasDerivAt_sigmoid t).differentiableAt
  · intro t
    have hd : deriv (fun s : ℝ ↦ Real.log (1 + Real.exp s)) = sigmoid :=
      funext fun s ↦ (hasDerivAt_log_one_add_exp s).deriv
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd,
      (hasDerivAt_sigmoid t).deriv]
    exact mul_nonneg (sigmoid_pos t).le (sub_nonneg.2 (sigmoid_lt_one t).le)

/-- **Strong convexity of the repaired logistic loss:** for every `μ : ℝ`,
`logisticLoss a b μ` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_logisticLoss (a : EuclideanSpace ℝ ι) (b μ : ℝ) :
    StrongConvexOn Set.univ μ (logisticLoss a b μ) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ ι ↦ logisticLoss a b μ x - μ / 2 * ‖x‖ ^ 2) =
      fun x ↦ Real.log (1 + Real.exp ⟪a, x⟫_ℝ) - b * ⟪a, x⟫_ℝ := by
    ext x
    rw [logisticLoss_eq_log_one_add_exp_sub]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hsp := convexOn_log_one_add_exp.2 (mem_univ ⟪a, x⟫_ℝ) (mem_univ ⟪a, y⟫_ℝ) hs ht hst
  simp only [smul_eq_mul] at hsp ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

/-- **Sharp `L`-smoothness of the repaired logistic loss:** for `0 ≤ μ`, `logisticLoss a b μ`
has `((1 / 4) * ‖a‖² + μ)`-Lipschitz gradient `x ↦ (σ(⟪a, x⟫) - b) • a + μ • x`. -/
theorem hasLipschitzGrad_logisticLoss_sharp (a : EuclideanSpace ℝ ι) (b : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * ‖a‖ ^ 2 + μ) (logisticLoss a b μ)
      (fun x ↦ (sigmoid ⟪a, x⟫_ℝ - b) • a + μ • x) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (hasGradientAt_iff_hasFDerivAt).1 (hasGradientAt_logisticLoss a b μ x)
  · have hdiff :
        ((sigmoid ⟪a, x⟫_ℝ - b) • a + μ • x) - ((sigmoid ⟪a, y⟫_ℝ - b) • a + μ • y) =
          (sigmoid ⟪a, x⟫_ℝ - sigmoid ⟪a, y⟫_ℝ) • a + μ • (x - y) := by
      module
    rw [hdiff]
    have htri := norm_add_le ((sigmoid ⟪a, x⟫_ℝ - sigmoid ⟪a, y⟫_ℝ) • a) (μ • (x - y))
    have hsig :
        ‖(sigmoid ⟪a, x⟫_ℝ - sigmoid ⟪a, y⟫_ℝ) • a‖ ≤ (1 / 4 : ℝ) * ‖a‖ ^ 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := abs_sigmoid_sub_sigmoid_le ⟪a, x⟫_ℝ ⟪a, y⟫_ℝ
      have h2 : |⟪a, x⟫_ℝ - ⟪a, y⟫_ℝ| ≤ ‖a‖ * ‖x - y‖ := by
        rw [← inner_sub_right]
        exact abs_real_inner_le_norm a (x - y)
      calc |sigmoid ⟪a, x⟫_ℝ - sigmoid ⟪a, y⟫_ℝ| * ‖a‖
          ≤ ((1 / 4 : ℝ) * |⟪a, x⟫_ℝ - ⟪a, y⟫_ℝ|) * ‖a‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg a)
        _ ≤ ((1 / 4 : ℝ) * (‖a‖ * ‖x - y‖)) * ‖a‖ := by
            gcongr
        _ = (1 / 4 : ℝ) * ‖a‖ ^ 2 * ‖x - y‖ := by ring
    have hmu : ‖μ • (x - y)‖ = μ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hμ]
    linarith

/-- **`L`-smoothness of the repaired logistic loss with upper constant `‖a‖² + μ`:** for `0 ≤ μ`,
`logisticLoss a b μ` has `(‖a‖² + μ)`-Lipschitz gradient `x ↦ (σ(⟪a, x⟫) - b) • a + μ • x`. -/
theorem hasLipschitzGrad_logisticLoss (a : EuclideanSpace ℝ ι) (b : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.HasLipschitzGrad (‖a‖ ^ 2 + μ) (logisticLoss a b μ)
      (fun x ↦ (sigmoid ⟪a, x⟫_ℝ - b) • a + μ • x) :=
  (hasLipschitzGrad_logisticLoss_sharp a b hμ).mono (by nlinarith [sq_nonneg ‖a‖])

end LogisticLossProperties2

/-! ### 5. `ℓ₁` Regularizer, Soft-Thresholding Proximal Operator, and Diagonal Jacobian -/

section L1Regularizer

/-- Coordinatewise soft-thresholding operator `S_τ(u)` with threshold `τ : ℝ`. -/
def softThreshold {ι : Type*} (τ : ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦
    if u.ofLp j > τ then u.ofLp j - τ else if u.ofLp j < -τ then u.ofLp j + τ else 0)

/-- Defining formula for `softThreshold`. -/
theorem softThreshold_def {ι : Type*} (τ : ℝ) (u : EuclideanSpace ℝ ι) :
    softThreshold τ u = WithLp.toLp 2 (fun j ↦
      if u.ofLp j > τ then u.ofLp j - τ else if u.ofLp j < -τ then u.ofLp j + τ else 0) := rfl

/-- Coordinatewise evaluation of `softThreshold`. -/
@[simp, grind =]
theorem softThreshold_apply {ι : Type*} (τ : ℝ) (u : EuclideanSpace ℝ ι) (j : ι) :
    (softThreshold τ u).ofLp j =
      if u.ofLp j > τ then u.ofLp j - τ else if u.ofLp j < -τ then u.ofLp j + τ else 0 := rfl

variable {ι : Type*} [Fintype ι]

/-- The `ℓ₁` regularizer `l1Regularizer lam` is proper on `EuclideanSpace ℝ ι`. -/
theorem isProper_l1Regularizer (lam : ℝ) :
    TauCeti.IsProper (l1Regularizer (ι := ι) lam) :=
  TauCeti.isProper_coe (fun x : EuclideanSpace ℝ ι ↦ lam * ∑ j : ι, |x.ofLp j|)

/-- For `0 ≤ lam`, the real epigraph of `l1Regularizer lam` is convex. -/
theorem convex_epigraph_l1Regularizer {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | l1Regularizer lam p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, l1Regularizer_def, EReal.coe_le_coe_iff] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  have htri : ∑ j : ι, |a * p.1.ofLp j + b * q.1.ofLp j| ≤
      a * (∑ j : ι, |p.1.ofLp j|) + b * (∑ j : ι, |q.1.ofLp j|) := by
    calc ∑ j : ι, |a * p.1.ofLp j + b * q.1.ofLp j|
        ≤ ∑ j : ι, (|a * p.1.ofLp j| + |b * q.1.ofLp j|) :=
          Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
      _ = ∑ j : ι, (a * |p.1.ofLp j| + b * |q.1.ofLp j|) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * (∑ j : ι, |p.1.ofLp j|) + b * (∑ j : ι, |q.1.ofLp j|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc lam * ∑ j : ι, |a * p.1.ofLp j + b * q.1.ofLp j|
      ≤ lam * (a * (∑ j : ι, |p.1.ofLp j|) + b * (∑ j : ι, |q.1.ofLp j|)) :=
        mul_le_mul_of_nonneg_left htri hlam
    _ = a * (lam * ∑ j : ι, |p.1.ofLp j|) + b * (lam * ∑ j : ι, |q.1.ofLp j|) := by ring
    _ ≤ a * p.2 + b * q.2 := add_le_add
        (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

/-- The `ℓ₁` regularizer `l1Regularizer lam` is lower semicontinuous (in fact continuous). -/
theorem lowerSemicontinuous_l1Regularizer (lam : ℝ) :
    LowerSemicontinuous (l1Regularizer (ι := ι) lam) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ lam * ∑ j : ι, |x.ofLp j|) := by
    have hsum : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∑ j : ι, |x.ofLp j|) :=
      by fun_prop
    exact continuous_const.mul hsum
  exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

/-- Scalar 1D soft-thresholding subgradient inequality: for `0 ≤ α` and all `u z : ℝ`,
letting `p = S_α(u)`, we have `α * |p| + (u - p) * (z - p) ≤ α * |z|`. -/
private lemma scalar_softThreshold_subgrad {α : ℝ} (hα : 0 ≤ α) (u z : ℝ) :
    let p := if u > α then u - α else if u < -α then u + α else 0
    α * |p| + (u - p) * (z - p) ≤ α * |z| := by
  dsimp only
  split_ifs with hgt hlt
  · have hp : 0 < u - α := sub_pos.2 hgt
    rw [abs_of_pos hp, show u - (u - α) = α by ring]
    have hle : z ≤ |z| := le_abs_self z
    nlinarith
  · have hp : u + α < 0 := by linarith
    rw [abs_of_neg hp, show u - (u + α) = -α by ring]
    have hle : -z ≤ |z| := neg_le_abs z
    nlinarith
  · rw [abs_zero, mul_zero, zero_add, sub_zero, sub_zero]
    have hub : |u| ≤ α := abs_le.2 ⟨by linarith, by linarith⟩
    calc u * z ≤ |u * z| := le_abs_self _
      _ = |u| * |z| := abs_mul u z
      _ ≤ α * |z| := mul_le_mul_of_nonneg_right hub (abs_nonneg z)

/-- **Closed-form proximal operator of the `ℓ₁` regularizer:** for `0 ≤ lam` and `0 < τ`,
`prox_{τ (λ ‖·‖₁)}(u) = softThreshold (τ * lam) u`. -/
theorem proximalMap_l1Regularizer {lam : ℝ} (hlam : 0 ≤ lam) {τ : ℝ≥0} (hτ : 0 < τ)
    (u : EuclideanSpace ℝ ι) :
    TauCeti.proximalMap (l1Regularizer lam) τ u = softThreshold ((τ : ℝ) * lam) u := by
  symm
  have hprop : TauCeti.IsProper (l1Regularizer (ι := ι) lam) := isProper_l1Regularizer lam
  have hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | l1Regularizer lam p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_l1Regularizer hlam
  have hlsc : LowerSemicontinuous (l1Regularizer (ι := ι) lam) :=
    lowerSemicontinuous_l1Regularizer lam
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hτ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  rw [l1Regularizer_def, l1Regularizer_def, innerₗ_apply_apply, real_inner_smul_right,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hτ' : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hα : 0 ≤ (τ : ℝ) * lam := mul_nonneg hτ'.le hlam
  let p := softThreshold ((τ : ℝ) * lam) u
  have hin : ⟪z - p, u - p⟫_ℝ = ∑ j : ι, (u.ofLp j - p.ofLp j) * (z.ofLp j - p.ofLp j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
  rw [hin]
  have hsum :
      ∑ j : ι, ((τ : ℝ) * lam * |p.ofLp j| + (u.ofLp j - p.ofLp j) * (z.ofLp j - p.ofLp j)) ≤
        ∑ j : ι, ((τ : ℝ) * lam * |z.ofLp j|) :=
    Finset.sum_le_sum fun j _ ↦ scalar_softThreshold_subgrad hα (u.ofLp j) (z.ofLp j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hdiv := mul_le_mul_of_nonneg_left hsum (inv_pos.2 hτ').le
  have hL : (τ : ℝ)⁻¹ * ((τ : ℝ) * lam * ∑ j : ι, |p.ofLp j| +
      ∑ j : ι, (u.ofLp j - p.ofLp j) * (z.ofLp j - p.ofLp j)) =
      lam * ∑ j : ι, |p.ofLp j| +
        (τ : ℝ)⁻¹ * ∑ j : ι, (u.ofLp j - p.ofLp j) * (z.ofLp j - p.ofLp j) := by
    field_simp [hτ'.ne']
  have hR : (τ : ℝ)⁻¹ * ((τ : ℝ) * lam * ∑ j : ι, |z.ofLp j|) = lam * ∑ j : ι, |z.ofLp j| := by
    field_simp [hτ'.ne']
  linarith

/-- **Diagonal `{0, 1}` Jacobian witness for `ℓ₁`:** away from the threshold locus
(`∀ j, |u_j| ≠ τ`), `softThreshold τ` is Fréchet differentiable at `u` with diagonal `{0, 1}`
Jacobian matrix `Matrix.diagonal (fun j ↦ if |u.ofLp j| > τ then (1 : ℝ) else 0)`. -/
theorem hasFDerivAt_softThreshold [DecidableEq ι] {τ : ℝ} (hτ : 0 ≤ τ) {u : EuclideanSpace ℝ ι}
    (hu : ∀ j : ι, |u.ofLp j| ≠ τ) :
    HasFDerivAt (softThreshold τ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal (fun j : ι ↦ if |u.ofLp j| > τ then (1 : ℝ) else 0))) u := by
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ if |u.ofLp j| > τ then (1 : ℝ) else 0)
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j : ι ↦
    if u.ofLp j > τ then -τ else if u.ofLp j < -τ then τ else 0)
  have hev : ∀ᶠ v in 𝓝 u,
      softThreshold τ v = Matrix.toEuclideanCLM (𝕜 := ℝ) D v + c := by
    have hopen : ∀ j : ι, {v : EuclideanSpace ℝ ι |
        (softThreshold τ v).ofLp j = (Matrix.toEuclideanCLM (𝕜 := ℝ) D v + c).ofLp j} ∈ 𝓝 u := by
      intro j
      have hne := hu j
      have hcoord : Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) :=
        (EuclideanSpace.proj j).continuous
      by_cases hgt : u.ofLp j > τ
      · have hmem : {v : EuclideanSpace ℝ ι | v.ofLp j > τ} ∈ 𝓝 u :=
          (isOpen_lt continuous_const hcoord).mem_nhds hgt
        refine Filter.mem_of_superset hmem fun v hv ↦ ?_
        have hlt_abs : |u.ofLp j| > τ := lt_of_lt_of_le hgt (le_abs_self _)
        have hvgt : v.ofLp j > τ := hv
        simp only [Set.mem_ofPred_eq, softThreshold_apply, hvgt, ↓reduceIte, PiLp.add_apply,
          Matrix.ofLp_toEuclideanCLM, D, Matrix.mulVec_diagonal, hlt_abs, one_mul, c, hgt]
        abel
      · by_cases hlt : u.ofLp j < -τ
        · have hmem : {v : EuclideanSpace ℝ ι | v.ofLp j < -τ} ∈ 𝓝 u :=
            (isOpen_lt hcoord continuous_const).mem_nhds hlt
          refine Filter.mem_of_superset hmem fun v hv ↦ ?_
          have hvlt : v.ofLp j < -τ := hv
          have hnotgt : ¬ (v.ofLp j > τ) := by linarith
          have hlt_abs : |u.ofLp j| > τ := by
            have := neg_le_abs (u.ofLp j)
            linarith
          simp only [Set.mem_ofPred_eq, softThreshold_apply, hnotgt, hvlt, ↓reduceIte,
            PiLp.add_apply, Matrix.ofLp_toEuclideanCLM, D, Matrix.mulVec_diagonal, hlt_abs, one_mul,
            c, hgt, hlt, add_comm]
        · have hlt_abs : ¬ (|u.ofLp j| > τ) := by
            push Not
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have hstrict_gt : -τ < u.ofLp j := by
            have h1 : -τ ≤ u.ofLp j := le_of_not_gt hlt
            refine lt_of_le_of_ne h1 fun hEq ↦ hne ?_
            rw [← hEq, abs_neg, abs_of_nonneg hτ]
          have hstrict_lt : u.ofLp j < τ := by
            have h1 : u.ofLp j ≤ τ := le_of_not_gt hgt
            refine lt_of_le_of_ne h1 fun hEq ↦ hne ?_
            rw [hEq, abs_of_nonneg hτ]
          have hmem : {v : EuclideanSpace ℝ ι | -τ < v.ofLp j ∧ v.ofLp j < τ} ∈ 𝓝 u :=
            Filter.inter_mem ((isOpen_lt continuous_const hcoord).mem_nhds hstrict_gt)
              ((isOpen_lt hcoord continuous_const).mem_nhds hstrict_lt)
          refine Filter.mem_of_superset hmem fun v hv ↦ ?_
          have hv1 : ¬ (v.ofLp j > τ) := not_lt.2 hv.2.le
          have hv2 : ¬ (v.ofLp j < -τ) := not_lt.2 hv.1.le
          simp only [Set.mem_ofPred_eq, softThreshold_apply, hv1, hv2, ↓reduceIte, PiLp.add_apply,
            Matrix.ofLp_toEuclideanCLM, D, Matrix.mulVec_diagonal, hlt_abs, zero_mul, c, hgt, hlt,
            add_zero]
    have hall : (⋂ j : ι, {v : EuclideanSpace ℝ ι |
        (softThreshold τ v).ofLp j = (Matrix.toEuclideanCLM (𝕜 := ℝ) D v + c).ofLp j}) ∈ 𝓝 u :=
      Filter.iInter_mem.2 hopen
    refine Filter.mem_of_superset hall fun v hv ↦ ?_
    ext j
    exact (mem_iInter.1 hv j)
  have haff : HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) D v + c)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) D) u :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) D).hasFDerivAt.add_const c
  exact haff.congr_of_eventuallyEq hev

end L1Regularizer

end Papers.arxiv_2409_16971

end
