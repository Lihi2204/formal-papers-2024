/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2406_05033.Losses

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Logistic Regression Gradient, Hessian, and the Rank-One Toy Dataset

Formalizes the gradient, Hessian, positive definiteness and strict convexity under full-rank
features, and global smoothness upper bound for empirical binary logistic regression, followed by
the analysis of the non-separable rank-one toy dataset: non-separability, closed-form gradient and
Hessian, global minimizers, sharpness vs. smoothness separation (`(n - 1) / n^2` vs. `1 / 4`), the
gradient descent recurrence in probability space, and the period-2 oscillation formula via
`artanh u / u` for `n = 2`.

## Main declarations

* `Papers.arxiv_2406_05033.logisticLoss_gradient`,
  `Papers.arxiv_2406_05033.logisticLoss_symmHessianMatrix`,
  `Papers.arxiv_2406_05033.logisticLoss_hessian_posDef_of_fullRank`,
  `Papers.arxiv_2406_05033.logisticLoss_sum_strictConvex_of_fullRank`,
  `Papers.arxiv_2406_05033.logisticLoss_strictConvex_of_fullRank`,
  `Papers.arxiv_2406_05033.logisticLoss_maxHessianEig_zero_bound`.
* `Papers.arxiv_2406_05033.toyDatasetX`, `Papers.arxiv_2406_05033.toyDatasetY`,
  `Papers.arxiv_2406_05033.toyDataset_nonSeparable`,
  `Papers.arxiv_2406_05033.toyDataset_gradient`,
  `Papers.arxiv_2406_05033.toyDataset_symmHessianMatrix`,
  `Papers.arxiv_2406_05033.toyDataset_isMinOn_iff`,
  `Papers.arxiv_2406_05033.toyDataset_sharpness_and_smoothness`.
* `Papers.arxiv_2406_05033.probCoord`, `Papers.arxiv_2406_05033.logit`,
  `Papers.arxiv_2406_05033.probCoord_gdStep_general`,
  `Papers.arxiv_2406_05033.toyDataset_probCoord_gdStep`.
* `Papers.arxiv_2406_05033.toyTwoMap`, `Papers.arxiv_2406_05033.oscillationRatio`,
  `Papers.arxiv_2406_05033.oscillationRatio_even`,
  `Papers.arxiv_2406_05033.oscillationRatio_gt_one`,
  `Papers.arxiv_2406_05033.two_examples_oscillation`,
  `Papers.arxiv_2406_05033.exists_two_examples_oscillation`.

## Source correspondence

Read against `sections/bifurcation.tex`,
`sections/appendix/app-misc.tex`, and
`sections/appendix/app-toy-derivations.tex` (`arXiv:2406.05033v3`):
* `bifurcation.tex` lines 70–80, `app-toy-derivations.tex` lines 12–16: `logisticLoss_gradient`,
  `logisticLoss_symmHessianMatrix`, `logisticLoss_maxHessianEig_zero_bound`.
* `app-misc.tex` lines 67–85, `bifurcation.tex` line 7:
  `logisticLoss_hessian_posDef_of_fullRank`, `logisticLoss_sum_strictConvex_of_fullRank`,
  `logisticLoss_strictConvex_of_fullRank`.
* `bifurcation.tex` lines 102–125, `app-toy-derivations.tex` lines 6–26: `toyDatasetX`,
  `toyDatasetY`, `toyDataset_nonSeparable`, `toyDataset_gradient`,
  `toyDataset_symmHessianMatrix`, `toyDataset_isMinOn_iff`,
  `toyDataset_sharpness_and_smoothness`.
* `bifurcation.tex` lines 126–142, `app-toy-derivations.tex` lines 29–56: `probCoord`, `logit`,
  `probCoord_gdStep_general`, `toyDataset_probCoord_gdStep`.
* `bifurcation.tex` lines 145–156, `app-toy-derivations.tex` lines 59–100: `toyTwoMap`,
  `oscillationRatio`,
  `oscillationRatio_even`, `oscillationRatio_gt_one`, `two_examples_oscillation`,
  `exists_two_examples_oscillation`.

## Formalization notes

None (note: in `app-toy-derivations.tex:96`, `\arctan(u)` is a LaTeX macro typo for
`\mathrm{artanh}(u) = \tanh^{-1}(u)`, matching lines 66 and 98).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 1. Logistic Regression Gradient, Hessian, and Smoothness Bound -/

private lemma marginLinear_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : innerSL ℝ (-y • x) w = -y * ⟪w, x⟫_ℝ := by
  rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm]

private lemma hasGradientAt_margin {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin d) ↦ -y * ⟪u, x⟫_ℝ) (-y • x) w := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ -y * ⟪u, x⟫_ℝ) = innerSL ℝ (-y • x) :=
    funext fun u ↦ (marginLinear_apply x y u).symm
  rw [heq]; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr (innerSL ℝ (-y • x)).hasFDerivAt

/-- `HasGradientAt` formula for `classificationLoss ℓ x y` for any differentiable loss `ℓ`. -/
theorem classificationLoss_hasGradientAt {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (classificationLoss ℓ x y)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, deriv ℓ (-y i * ⟪w, x i⟫_ℝ) • (-y i • x i)) w := by
  have hterm : ∀ i : Fin n, HasFDerivAt (fun u ↦ ℓ (-y i * ⟪u, x i⟫_ℝ))
      (innerSL ℝ (deriv ℓ (-y i * ⟪w, x i⟫_ℝ) • (-y i • x i))) w := fun i ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (HasDerivAt.comp_hasGradientAt (f := ℓ) ((hℓ (-y i * ⟪w, x i⟫_ℝ)).hasDerivAt)
        (hasGradientAt_margin (x i) (y i) w))
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i
  have hfn_sum : (∑ i ∈ (Finset.univ : Finset (Fin n)), fun u ↦ ℓ (-y i * ⟪u, x i⟫_ℝ)) =
      fun u ↦ ∑ i : Fin n, ℓ (-y i * ⟪u, x i⟫_ℝ) := by funext u; simp
  rw [hfn_sum] at hsum_raw
  have hsmul : HasFDerivAt (classificationLoss ℓ x y)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (deriv ℓ (-y i * ⟪w, x i⟫_ℝ) • (-y i • x i))) w := by
    have hfn : classificationLoss ℓ x y = fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * ⟪u, x i⟫_ℝ) :=
      funext fun u ↦ classificationLoss_apply ℓ x y u
    rw [hfn]; simpa [smul_eq_mul] using hsum_raw.const_mul (n : ℝ)⁻¹
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  have hlin : innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, deriv ℓ (-y i * ⟪w, x i⟫_ℝ) • (-y i • x i)) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (deriv ℓ (-y i * ⟪w, x i⟫_ℝ) • (-y i • x i)) := by
    ext u; simp [innerSL_apply_apply]
  rwa [hlin]

/-- Gradient formula for empirical logistic regression:
`∇ L(w) = (1 / n) • ∑ i, σ(-y_i ⟪w, x_i⟫_ℝ) • (-y_i • x_i)`. -/
theorem logisticLoss_gradient {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (classificationLoss logisticLoss x y) w =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) • (-y i • x i) := by
  have hg :=
    (classificationLoss_hasGradientAt logisticLoss_assumption.differentiable x y w).gradient
  simpa only [logisticLoss_deriv_apply] using hg

/-- `classificationLoss logisticLoss x y` is globally convex on `ℝ^d`. -/
theorem logisticLoss_convexOn {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (classificationLoss logisticLoss x y) := by
  have hterm : ∀ i : Fin n,
      ConvexOn ℝ Set.univ (fun u ↦ logisticLoss (-y i * ⟪u, x i⟫_ℝ)) := fun i ↦ by
    have heq : (fun u ↦ logisticLoss (-y i * ⟪u, x i⟫_ℝ)) =
        logisticLoss ∘ (innerSL ℝ (-y i • x i)).toLinearMap := by
      funext u; rw [Function.comp_apply, ContinuousLinearMap.coe_coe, marginLinear_apply]
    rw [heq]; exact logisticLoss_assumption.strictConvex.convexOn.comp_linearMap
      (innerSL ℝ (-y i • x i)).toLinearMap
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [classificationLoss_apply, classificationLoss_apply, classificationLoss_apply]
  have hsum : ∑ i : Fin n, logisticLoss (-y i * ⟪a • u + b • v, x i⟫_ℝ) ≤
      ∑ i : Fin n, (a * logisticLoss (-y i * ⟪u, x i⟫_ℝ) +
        b * logisticLoss (-y i * ⟪v, x i⟫_ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ (hterm i).2 trivial trivial ha hb hab
  have hlin : ∑ i : Fin n, (a * logisticLoss (-y i * ⟪u, x i⟫_ℝ) +
        b * logisticLoss (-y i * ⟪v, x i⟫_ℝ)) =
      a * ∑ i : Fin n, logisticLoss (-y i * ⟪u, x i⟫_ℝ) +
        b * ∑ i : Fin n, logisticLoss (-y i * ⟪v, x i⟫_ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left (hsum.trans_eq hlin)
    (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  simpa only [smul_eq_mul, left_distrib, mul_left_comm] using hmul

/-- `classificationLoss ℓ x y` is `C^2` whenever `ℓ` is `C^2`. -/
theorem classificationLoss_contDiff_two {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    ContDiff ℝ 2 (classificationLoss ℓ x y) := by
  have hfn : classificationLoss ℓ x y =
      fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (innerSL ℝ (-y i • x i) u) := by
    funext u; rw [classificationLoss_apply]
    exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [marginLinear_apply])
  rw [hfn]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hℓ.comp (innerSL ℝ (-y i • x i)).contDiff)

/-- General Hessian entry formula for `classificationLoss ℓ x y` without label restrictions. -/
theorem classificationLoss_symmHessianMatrix_general {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) (hℓ' : Differentiable ℝ (deriv ℓ)) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    (symmHessianMatrix (classificationLoss ℓ x y) w) j k = (n : ℝ)⁻¹ * ∑ i : Fin n,
      deriv (deriv ℓ) (-y i * ⟪w, x i⟫_ℝ) * (y i * (x i).ofLp j) * (y i * (x i).ofLp k) := by
  have hf2 : ContDiff ℝ 2 (classificationLoss ℓ x y) := classificationLoss_contDiff_two hℓ x y
  have hdiff : Differentiable ℝ ℓ := hℓ.differentiable (by norm_num)
  rw [symmHessianMatrix_eq_hessianMatrix hf2.contDiffAt, Optimization.hessianMatrix_apply]
  have hfderiv_eq : fderiv ℝ (classificationLoss ℓ x y) = fun u ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
      deriv ℓ (-y i * ⟪u, x i⟫_ℝ) • innerSL ℝ (-y i • x i) := by
    funext u
    rw [(hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (classificationLoss_hasGradientAt hdiff x y u)).fderiv]
    ext v; simp [innerSL_apply_apply]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun u ↦ deriv ℓ (-y i * ⟪u, x i⟫_ℝ) • innerSL ℝ (-y i • x i))
        ((deriv (deriv ℓ) (-y i * ⟪w, x i⟫_ℝ) • innerSL ℝ (-y i • x i)).smulRight
          (innerSL ℝ (-y i • x i))) w := fun i ↦ by
    have hlin := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_margin (x i) (y i) w)
    have hcomp : HasFDerivAt (deriv ℓ ∘ fun u ↦ -y i * ⟪u, x i⟫_ℝ)
        (deriv (deriv ℓ) (-y i * ⟪w, x i⟫_ℝ) • innerSL ℝ (-y i • x i)) w :=
      HasDerivAt.comp_hasFDerivAt w ((hℓ' (-y i * ⟪w, x i⟫_ℝ)).hasDerivAt) hlin
    exact hcomp.smul_const (innerSL ℝ (-y i • x i))
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i
  have hfn_sum : (∑ i ∈ (Finset.univ : Finset (Fin n)),
      fun u ↦ deriv ℓ (-y i * ⟪u, x i⟫_ℝ) • innerSL ℝ (-y i • x i)) =
      fun u ↦ ∑ i : Fin n, deriv ℓ (-y i * ⟪u, x i⟫_ℝ) • innerSL ℝ (-y i • x i) := by
    funext u; simp
  rw [hfn_sum] at hsum_raw
  have hfd2 : HasFDerivAt (fderiv ℝ (classificationLoss ℓ x y)) ((n : ℝ)⁻¹ • ∑ i : Fin n,
      (deriv (deriv ℓ) (-y i * ⟪w, x i⟫_ℝ) • innerSL ℝ (-y i • x i)).smulRight
        (innerSL ℝ (-y i • x i))) w := by rw [hfderiv_eq]; exact hsum_raw.const_smul (n : ℝ)⁻¹
  rw [hfd2.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hej : ⟪-y i • x i, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = -y i * (x i).ofLp j := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  have hek : ⟪-y i • x i, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = -y i * (x i).ofLp k := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  rw [hej, hek]; ring

/-- Symmetrized Hessian entry formula for empirical logistic regression with binary labels
`y_i ∈ {-1, 1}`:
`(∇² L(w))_{j,k} = (1 / n) * ∑ i, σ(-y_i ⟪w, x_i⟫_ℝ)(1 - σ(-y_i ⟪w, x_i⟫_ℝ)) x_{i,j} x_{i,k}`. -/
theorem logisticLoss_symmHessianMatrix {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {y : Fin n → ℝ} (hy : IsBinaryLabels y)
    (w : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    (symmHessianMatrix (classificationLoss logisticLoss x y) w) j k = (n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ)) *
        (x i).ofLp j * (x i).ofLp k := by
  rw [classificationLoss_symmHessianMatrix_general logisticLoss_assumption.contDiff_two
    logisticLoss_assumption.differentiable_deriv]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [logisticLoss_deriv2]
  have hy2 : y i ^ 2 = 1 := by rcases hy i with h | h <;> rw [h] <;> ring
  calc Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ)) *
        (y i * (x i).ofLp j) * (y i * (x i).ofLp k)
      = Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ)) *
          y i ^ 2 * (x i).ofLp j * (x i).ofLp k := by ring
    _ = Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ)) *
          (x i).ofLp j * (x i).ofLp k := by rw [hy2]; ring

private lemma inner_toEuclideanLin_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = ∑ j : Fin d, ∑ k : Fin d, M j k * u.ofLp j * u.ofLp k := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have happ : (M.toEuclideanLin u).ofLp j = ∑ k : Fin d, M j k * u.ofLp k := by
    rw [← Matrix.toEuclideanCLM_apply]; exact Matrix.toEuclideanCLM_apply_apply M u j
  rw [RCLike.inner_apply, conj_trivial, happ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_inner_ne_zero_of_fullRank {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsFullRankFeatures x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : ∃ i : Fin n, ⟪v, x i⟫_ℝ ≠ 0 := by
  by_contra hnot
  push Not at hnot
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤
      LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← (isFullRankFeatures_iff x).mp hx]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    exact hnot i
  have hm := htop (Submodule.mem_top : v ∈ ⊤)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    inner_self_eq_zero] at hm
  exact hv hm

private lemma inner_symmHessianMatrix_logisticLoss {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} (hy : IsBinaryLabels y)
    (w u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (symmHessianMatrix (classificationLoss logisticLoss x y) w).toEuclideanLin u⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) *
        (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ)) * ⟪u, x i⟫_ℝ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum]
  have hinner : ∀ i : Fin n, ⟪u, x i⟫_ℝ = ∑ j : Fin d, (x i).ofLp j * u.ofLp j := fun i ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial]
  have hexpand : ∑ j : Fin d, ∑ k : Fin d,
        (symmHessianMatrix (classificationLoss logisticLoss x y) w) j k * u.ofLp j * u.ofLp k =
      ∑ j : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ *
        (Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ))) *
        ((x i).ofLp j * u.ofLp j) * (∑ k : Fin d, (x i).ofLp k * u.ofLp k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ k : Fin d,
          (symmHessianMatrix (classificationLoss logisticLoss x y) w) j k * u.ofLp j * u.ofLp k
        = ∑ k : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ *
            (Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ))) *
            ((x i).ofLp j * u.ofLp j) * ((x i).ofLp k * u.ofLp k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [logisticLoss_symmHessianMatrix x hy, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, ∑ k : Fin d, (n : ℝ)⁻¹ *
            (Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ))) *
            ((x i).ofLp j * u.ofLp j) * ((x i).ofLp k * u.ofLp k) := Finset.sum_comm
      _ = ∑ i : Fin n, (n : ℝ)⁻¹ *
            (Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) * (1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ))) *
            ((x i).ofLp j * u.ofLp j) * (∑ k : Fin d, (x i).ofLp k * u.ofLp k) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
  rw [hexpand, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← hinner i]; ring

/-- Positive definiteness of the logistic regression Hessian under binary labels
`y_i ∈ {-1, 1}` and full-rank features `{x_i}`. -/
theorem logisticLoss_hessian_posDef_of_fullRank {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    (w : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, (symmHessianMatrix (classificationLoss logisticLoss x y) w).toEuclideanLin v⟫_ℝ := by
  rw [inner_symmHessianMatrix_logisticLoss hy w v]
  obtain ⟨i₀, hi₀⟩ := exists_inner_ne_zero_of_fullRank hx hv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i₀.pos
  refine mul_pos (inv_pos.mpr hn_pos)
    (Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
  · have hsig0 : 0 < Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) := Real.sigmoid_pos _
    have hsig1 : 0 < 1 - Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) :=
      sub_pos.mpr (Real.sigmoid_lt_one _)
    exact mul_nonneg (mul_pos hsig0 hsig1).le (sq_nonneg _)
  · have hsig0 : 0 < Real.sigmoid (-y i₀ * ⟪w, x i₀⟫_ℝ) := Real.sigmoid_pos _
    have hsig1 : 0 < 1 - Real.sigmoid (-y i₀ * ⟪w, x i₀⟫_ℝ) :=
      sub_pos.mpr (Real.sigmoid_lt_one _)
    exact mul_pos (mul_pos hsig0 hsig1) (sq_pos_of_ne_zero hi₀)

/-- Strict convexity of the unnormalized logistic regression objective
`L(w) = ∑ i, log (1 + exp (-y_i ⟪w, x_i⟫_ℝ))` under binary labels `y_i ∈ {-1, 1}` and full-rank
features `{x_i}`. -/
theorem logisticLoss_sum_strictConvex_of_fullRank {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x) :
    StrictConvexOn ℝ Set.univ (fun w ↦ ∑ i : Fin n, logisticLoss (-y i * ⟪w, x i⟫_ℝ)) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_inner_ne_zero_of_fullRank hx (sub_ne_zero.mpr huv)
  have hy₀ : y i₀ ≠ 0 := by rcases hy i₀ with h | h <;> rw [h] <;> norm_num
  have hne : -y i₀ * ⟪u, x i₀⟫_ℝ ≠ -y i₀ * ⟪v, x i₀⟫_ℝ := fun heq ↦ hi₀ <| by
    have hmul : -y i₀ * (⟪u, x i₀⟫_ℝ - ⟪v, x i₀⟫_ℝ) = 0 := by linarith
    rw [inner_sub_left]
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hy₀)
  have hlin : ∀ i : Fin n, -y i * ⟪a • u + b • v, x i⟫_ℝ =
      a * (-y i * ⟪u, x i⟫_ℝ) + b * (-y i * ⟪v, x i⟫_ℝ) := fun i ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hlt : logisticLoss (-y i₀ * ⟪a • u + b • v, x i₀⟫_ℝ) <
      a * logisticLoss (-y i₀ * ⟪u, x i₀⟫_ℝ) + b * logisticLoss (-y i₀ * ⟪v, x i₀⟫_ℝ) := by
    have hstrict :=
      logisticLoss_assumption.strictConvex.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
    simp only [smul_eq_mul] at hstrict
    rw [hlin i₀]
    exact hstrict
  have hsum : ∑ i : Fin n, logisticLoss (-y i * ⟪a • u + b • v, x i⟫_ℝ) <
      ∑ i : Fin n, (a * logisticLoss (-y i * ⟪u, x i⟫_ℝ) +
        b * logisticLoss (-y i * ⟪v, x i⟫_ℝ)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hlt⟩
    have hcvx := logisticLoss_assumption.strictConvex.convexOn.2
      (Set.mem_univ (-y i * ⟪u, x i⟫_ℝ)) (Set.mem_univ (-y i * ⟪v, x i⟫_ℝ)) ha.le hb.le hab
    simp only [smul_eq_mul] at hcvx
    rw [hlin i]
    exact hcvx
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  exact hsum

/-- Global strict convexity of empirical logistic regression `classificationLoss logisticLoss x y`
under binary labels `y_i ∈ {-1, 1}` and full-rank features `{x_i}` (`bifurcation.tex:7`). -/
theorem logisticLoss_strictConvex_of_fullRank {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x) :
    StrictConvexOn ℝ Set.univ (classificationLoss logisticLoss x y) := by
  have hsum := logisticLoss_sum_strictConvex_of_fullRank hy hx
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, _⟩ := exists_inner_ne_zero_of_fullRank hx (sub_ne_zero.mpr huv)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr i₀.pos)
  rw [classificationLoss_apply, classificationLoss_apply, classificationLoss_apply]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, logisticLoss (-y i * ⟪a • u + b • v, x i⟫_ℝ)
      < (n : ℝ)⁻¹ * (a • ∑ i : Fin n, logisticLoss (-y i * ⟪u, x i⟫_ℝ) +
          b • ∑ i : Fin n, logisticLoss (-y i * ⟪v, x i⟫_ℝ)) :=
        mul_lt_mul_of_pos_left (hsum.2 (Set.mem_univ u) (Set.mem_univ v) huv ha hb hab) hinv_pos
    _ = a • ((n : ℝ)⁻¹ * ∑ i : Fin n, logisticLoss (-y i * ⟪u, x i⟫_ℝ)) +
          b • ((n : ℝ)⁻¹ * ∑ i : Fin n, logisticLoss (-y i * ⟪v, x i⟫_ℝ)) := by
        simp only [smul_eq_mul]; ring

private lemma exists_unit_top_eigenvector {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      ⟪e, A.toEuclideanLin e⟫_ℝ = hA.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
  let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simpa using hd⟩
  let j₀ : Fin d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) k₀
  refine ⟨hA.eigenvectorBasis j₀, hA.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
  rw [hA.toEuclideanLin_eigenvectorBasis j₀, RCLike.ofReal_real_eq_id, id_eq,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j₀,
    hA.eigenvalues_apply_equivOfCardEq k₀]
  ring

private lemma eigenvalues₀_zero_mono {d : ℕ} (hd : 0 < d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, A.toEuclideanLin u⟫_ℝ ≤ ⟪u, B.toEuclideanLin u⟫_ℝ) :
    hA.eigenvalues₀ ⟨0, by simpa using hd⟩ ≤ hB.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
  obtain ⟨e, he_norm, hAe⟩ := exists_unit_top_eigenvector hd hA
  have hray := @Matrix.IsHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
    (Fin d) _ _ (Fin.pos_iff_nonempty.mp hd) B hB e
  rw [he_norm] at hray; linarith [hle e]

private lemma eigenvalues₀_zero_rankOne {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hM_entry : ∀ j k : Fin d, M j k = c * (v.ofLp j * v.ofLp k)) :
    hM.eigenvalues₀ ⟨0, by simpa using hd⟩ = c := by
  have hquad : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, M.toEuclideanLin u⟫_ℝ = c * ⟪u, v⟫_ℝ ^ 2 := fun u ↦ by
    rw [inner_toEuclideanLin_eq_sum]
    have hinner : ⟪u, v⟫_ℝ = ∑ j : Fin d, v.ofLp j * u.ofLp j := by rw [PiLp.inner_apply]; rfl
    have hprod : (∑ j : Fin d, v.ofLp j * u.ofLp j) * (∑ k : Fin d, v.ofLp k * u.ofLp k) =
        ∑ j : Fin d, ∑ k : Fin d, (v.ofLp j * v.ofLp k) * u.ofLp j * u.ofLp k := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc ∑ j : Fin d, ∑ k : Fin d, M j k * u.ofLp j * u.ofLp k
        = c * ∑ j : Fin d, ∑ k : Fin d, (v.ofLp j * v.ofLp k) * u.ofLp j * u.ofLp k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hM_entry j k]; ring
      _ = c * ⟪u, v⟫_ℝ ^ 2 := by rw [← hprod, ← hinner]; ring
  obtain ⟨e, he_norm, hMe⟩ := exists_unit_top_eigenvector hd hM
  have hle : hM.eigenvalues₀ ⟨0, by simpa using hd⟩ ≤ c := by
    rw [← hMe, hquad e]
    have hcs : |⟪e, v⟫_ℝ| ≤ 1 := by simpa [he_norm, hv] using abs_real_inner_le_norm e v
    have hsq : ⟪e, v⟫_ℝ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪e, v⟫_ℝ]
    nlinarith
  have hge : c ≤ hM.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
    have hray := @Matrix.IsHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
      (Fin d) _ _ (Fin.pos_iff_nonempty.mp hd) M hM v
    rw [hquad v, real_inner_self_eq_norm_sq, hv] at hray; linarith
  exact le_antisymm hle hge

/-- Global Hessian eigenvalue bound for any loss satisfying `IndividualLossAssumption`:
`λ_max(∇² L(w)) ≤ λ_max(∇² L(0))`. -/
theorem classificationLoss_maxHessianEig_zero_bound {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {d n : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    maxHessianEig hd (classificationLoss ℓ x y) w ≤
      maxHessianEig hd (classificationLoss ℓ x y) 0 := by
  rw [maxHessianEig_def, maxHessianEig_def]
  refine eigenvalues₀_zero_mono hd
    (symmHessianMatrix_isHermitian _ w) (symmHessianMatrix_isHermitian _ 0) fun u ↦ ?_
  have hquad : ∀ z : EuclideanSpace ℝ (Fin d),
      ⟪u, (symmHessianMatrix (classificationLoss ℓ x y) z).toEuclideanLin u⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          deriv (deriv ℓ) (-y i * ⟪z, x i⟫_ℝ) * (y i * ⟪u, x i⟫_ℝ) ^ 2 := fun z ↦ by
    rw [inner_toEuclideanLin_eq_sum]
    have hinner : ∀ i : Fin n, y i * ⟪u, x i⟫_ℝ = ∑ j : Fin d, y i * (x i).ofLp j * u.ofLp j :=
      fun i ↦ by
        rw [PiLp.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial]; ring
    have hexpand : ∑ j : Fin d, ∑ k : Fin d,
          (symmHessianMatrix (classificationLoss ℓ x y) z) j k * u.ofLp j * u.ofLp k =
        ∑ j : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * deriv (deriv ℓ) (-y i * ⟪z, x i⟫_ℝ) *
          (y i * (x i).ofLp j * u.ofLp j) * (∑ k : Fin d, y i * (x i).ofLp k * u.ofLp k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ∑ k : Fin d, (symmHessianMatrix (classificationLoss ℓ x y) z) j k * u.ofLp j * u.ofLp k
          = ∑ k : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * deriv (deriv ℓ) (-y i * ⟪z, x i⟫_ℝ) *
              (y i * (x i).ofLp j * u.ofLp j) * (y i * (x i).ofLp k * u.ofLp k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [classificationLoss_symmHessianMatrix_general hℓ.contDiff_two
              hℓ.differentiable_deriv, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin n, ∑ k : Fin d, (n : ℝ)⁻¹ * deriv (deriv ℓ) (-y i * ⟪z, x i⟫_ℝ) *
              (y i * (x i).ofLp j * u.ofLp j) * (y i * (x i).ofLp k * u.ofLp k) := Finset.sum_comm
        _ = ∑ i : Fin n, (n : ℝ)⁻¹ * deriv (deriv ℓ) (-y i * ⟪z, x i⟫_ℝ) *
              (y i * (x i).ofLp j * u.ofLp j) * (∑ k : Fin d, y i * (x i).ofLp k * u.ofLp k) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    rw [hexpand, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hinner i]; ring
  rw [hquad w, hquad 0]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [inner_zero_left, mul_zero]
  exact mul_le_mul_of_nonneg_right (hℓ.deriv2_le_zero _) (sq_nonneg _)

/-- The Hessian of empirical logistic regression is globally upper-bounded in spectral norm by its
value at `w = 0`: `λ_max(∇² L(w)) ≤ λ_max(∇² L(0))`. -/
theorem logisticLoss_maxHessianEig_zero_bound {d n : ℕ} (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    maxHessianEig hd (classificationLoss logisticLoss x y) w ≤
      maxHessianEig hd (classificationLoss logisticLoss x y) 0 :=
  classificationLoss_maxHessianEig_zero_bound logisticLoss_assumption hd x y w

/-! ### 2. Rank-One Toy Dataset (`n - 1` Copies of `v`, `1` Copy of `-v`, `y_i = 1`) -/

/-- Feature vectors of the rank-one toy dataset: `n - 1` copies of `v` for `i.val + 1 < n` and a
single copy of `-v` at the last index `i.val + 1 = n`. -/
def toyDatasetX {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  if i.val + 1 < n then v else -v

theorem toyDatasetX_def {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) =
      fun i ↦ if i.val + 1 < n then v else -v := rfl

@[simp] theorem toyDatasetX_apply {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    toyDatasetX v i = if i.val + 1 < n then v else -v := rfl

theorem toyDatasetX_of_lt {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) {i : Fin n}
    (hi : i.val + 1 < n) : toyDatasetX v i = v := by
  rw [toyDatasetX_apply, ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]

theorem toyDatasetX_of_eq {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) {i : Fin n}
    (hi : i.val + 1 = n) : toyDatasetX v i = -v := by
  rw [toyDatasetX_apply, ite_eq_right_iff.mpr (by omega)]

/-- Labels of the toy dataset: `y_i = 1` for all `i : Fin n`. -/
def toyDatasetY {n : ℕ} : Fin n → ℝ := fun _ ↦ 1

theorem toyDatasetY_def {n : ℕ} : (toyDatasetY : Fin n → ℝ) = fun _ ↦ 1 := rfl

@[simp] theorem toyDatasetY_apply {n : ℕ} (i : Fin n) : (toyDatasetY : Fin n → ℝ) i = 1 := rfl

theorem toyDatasetY_isBinaryLabels {n : ℕ} : IsBinaryLabels (toyDatasetY : Fin n → ℝ) :=
  fun _ ↦ Or.inl rfl

private lemma sum_fin_eq_last_add_pred_nsmul {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommMonoid M]
    (g : Fin n → M) {a b : M} (h_init : ∀ i : Fin n, i.val + 1 < n → g i = a)
    (h_last : g ⟨n - 1, by omega⟩ = b) :
    ∑ i : Fin n, g i = b + (n - 1) • a := by
  let i_last : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i_last), h_last]
  congr 1
  have hconst : ∑ i ∈ Finset.univ.erase i_last, g i = ∑ _i ∈ Finset.univ.erase i_last, a := by
    refine Finset.sum_congr rfl fun i hi ↦ h_init i ?_
    have hval_ne : i.val ≠ n - 1 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
    have hlt : i.val < n := i.isLt
    omega
  rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i_last), Finset.card_fin]

/-- For `2 ≤ n`, the toy dataset is not linearly separable through the origin. -/
theorem toyDataset_nonSeparable {d n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin d)) :
    IsNonSeparable (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY := by
  rw [isNonSeparable_iff]
  intro w
  rcases le_total ⟪w, v⟫_ℝ 0 with hw | hw
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [toyDatasetY_apply, one_mul, toyDatasetX_of_lt v (by dsimp; omega)]
    exact hw
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    rw [toyDatasetY_apply, one_mul, toyDatasetX_of_eq v (by dsimp; omega), inner_neg_right]
    linarith

/-- Closed-form gradient on the toy dataset (`2 ≤ n`):
`∇ L(w) = ((1 / n) * (n * σ(⟪w, v⟫_ℝ) - (n - 1))) • v`. -/
theorem toyDataset_gradient {d n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (classificationLoss logisticLoss
      (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) w =
      ((n : ℝ)⁻¹ * ((n : ℝ) * Real.sigmoid ⟪w, v⟫_ℝ - ((n : ℝ) - 1))) • v := by
  rw [logisticLoss_gradient]
  have hsum := sum_fin_eq_last_add_pred_nsmul (by omega : 1 ≤ n)
    (fun i : Fin n ↦
      Real.sigmoid (-toyDatasetY i * ⟪w, toyDatasetX v i⟫_ℝ) • (-toyDatasetY i • toyDatasetX v i))
    (a := (-(1 - Real.sigmoid ⟪w, v⟫_ℝ)) • v) (b := Real.sigmoid ⟪w, v⟫_ℝ • v)
    (fun i hi ↦ by
      rw [toyDatasetY_apply, toyDatasetX_of_lt v hi]
      have harg : -1 * ⟪w, v⟫_ℝ = -⟪w, v⟫_ℝ := by ring
      rw [harg, Real.sigmoid_neg, neg_one_smul, smul_neg, neg_smul])
    (by
      rw [toyDatasetY_apply, toyDatasetX_of_eq v (by dsimp; omega), inner_neg_right]
      have harg : -1 * -⟪w, v⟫_ℝ = ⟪w, v⟫_ℝ := by ring
      rw [harg, neg_one_smul, neg_neg])
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul, smul_smul,
    Nat.cast_sub (by omega), Nat.cast_one]
  congr 1; ring

/-- Closed-form symmetrized Hessian on the toy dataset (`2 ≤ n`):
`(∇² L(w))_{j,k} = σ(⟪w, v⟫_ℝ) * (1 - σ(⟪w, v⟫_ℝ)) * v_j * v_k`. -/
theorem toyDataset_symmHessianMatrix {d n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    (symmHessianMatrix (classificationLoss logisticLoss
      (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) w) j k =
      Real.sigmoid ⟪w, v⟫_ℝ * (1 - Real.sigmoid ⟪w, v⟫_ℝ) * (v.ofLp j * v.ofLp k) := by
  rw [logisticLoss_symmHessianMatrix _ toyDatasetY_isBinaryLabels]
  have hterm : ∀ i : Fin n,
      Real.sigmoid (-toyDatasetY i * ⟪w, toyDatasetX v i⟫_ℝ) *
        (1 - Real.sigmoid (-toyDatasetY i * ⟪w, toyDatasetX v i⟫_ℝ)) *
        (toyDatasetX v i).ofLp j * (toyDatasetX v i).ofLp k =
      Real.sigmoid ⟪w, v⟫_ℝ * (1 - Real.sigmoid ⟪w, v⟫_ℝ) * (v.ofLp j * v.ofLp k) := fun i ↦ by
    by_cases hi : i.val + 1 < n
    · rw [toyDatasetY_apply, toyDatasetX_of_lt v hi, neg_one_mul, Real.sigmoid_neg]; ring
    · have heq : i.val + 1 = n := by have := i.isLt; omega
      rw [toyDatasetY_apply, toyDatasetX_of_eq v heq, inner_neg_right, PiLp.neg_apply,
        PiLp.neg_apply]
      have harg : -1 * -⟪w, v⟫_ℝ = ⟪w, v⟫_ℝ := by ring
      rw [harg]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

/-- Characterization of global minimizers on the toy dataset (`2 ≤ n`, `‖v‖ = 1`):
`wstar` minimizes `L` iff `σ(⟪wstar, v⟫_ℝ) = (n - 1) / n`. -/
theorem toyDataset_isMinOn_iff {d n : ℕ} (hn : 2 ≤ n) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (wstar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (classificationLoss logisticLoss
      (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) Set.univ wstar ↔
      Real.sigmoid ⟪wstar, v⟫_ℝ = ((n : ℝ) - 1) / (n : ℝ) := by
  have hgrad_at : ∀ u : EuclideanSpace ℝ (Fin d),
      HasGradientAt (classificationLoss logisticLoss
        (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY)
        (gradient (classificationLoss logisticLoss
          (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) u) u :=
    fun u ↦ (classificationLoss_hasGradientAt logisticLoss_assumption.differentiable
      (toyDatasetX v) toyDatasetY u).differentiableAt.hasGradientAt
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn
    (logisticLoss_convexOn (toyDatasetX v) toyDatasetY) hgrad_at wstar]
  rw [toyDataset_gradient hn v wstar, smul_eq_zero]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [or_iff_left hv_ne, mul_eq_zero, or_iff_right (inv_ne_zero hn_pos.ne')]
  constructor
  · intro h; rw [eq_div_iff hn_pos.ne']; linarith
  · intro h
    have hmul : (n : ℝ) * Real.sigmoid ⟪wstar, v⟫_ℝ = (n : ℝ) - 1 := by
      rw [h, mul_div_cancel₀ _ hn_pos.ne']
    linarith

/-- Explicit global minimizer `wstar = log (n - 1) • v` for the toy dataset (`2 ≤ n`, `‖v‖ = 1`). -/
theorem toyDataset_isMinOn_log_smul {d n : ℕ} (hn : 2 ≤ n) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) :
    IsMinOn (classificationLoss logisticLoss
      (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) Set.univ
      (Real.log ((n : ℝ) - 1) • v) := by
  rw [toyDataset_isMinOn_iff hn hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow,
    mul_one]
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let q : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hu0 : 0 < q := div_pos (by linarith) (by linarith)
  have hu1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : q / (1 - q) = (n : ℝ) - 1 := by
    dsimp [q]; have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hsub : 1 - ((n : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) := by field_simp [hn0]; ring
    rw [hsub]; field_simp [hn0]
  calc Real.sigmoid (Real.log ((n : ℝ) - 1))
      = Real.sigmoid (Real.log (q / (1 - q))) := by rw [hratio]
    _ = ((n : ℝ) - 1) / (n : ℝ) := Real.sigmoid_log_div_one_sub hu0 hu1

/-- Sharpness at any minimizer `wstar` (`λ = (n - 1) / n^2`) vs. global smoothness at `0`
(`L = 1 / 4`) on the toy dataset (`2 ≤ n`, `‖v‖ = 1`), demonstrating an arbitrarily large
`2 / λ` vs. `2 / L` ratio as `n → ∞`. -/
theorem toyDataset_sharpness_and_smoothness {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {wstar : EuclideanSpace ℝ (Fin d)}
    (hwstar : IsMinOn (classificationLoss logisticLoss
      (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) Set.univ wstar) :
    maxHessianEig hd (classificationLoss logisticLoss
        (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) wstar =
        ((n : ℝ) - 1) / (n : ℝ) ^ 2 ∧
      maxHessianEig hd (classificationLoss logisticLoss
        (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) 0 = 1 / 4 := by
  have hsig : Real.sigmoid ⟪wstar, v⟫_ℝ = ((n : ℝ) - 1) / (n : ℝ) :=
    (toyDataset_isMinOn_iff hn hv wstar).mp hwstar
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hc_nonneg : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  constructor
  · rw [maxHessianEig_def]
    have hc_eq : Real.sigmoid ⟪wstar, v⟫_ℝ * (1 - Real.sigmoid ⟪wstar, v⟫_ℝ) =
        ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by rw [hsig]; field_simp [hn0]; ring
    refine eigenvalues₀_zero_rankOne hd (symmHessianMatrix_isHermitian _ wstar)
      hc_nonneg hv fun j k ↦ ?_
    rw [toyDataset_symmHessianMatrix hn v wstar j k, hc_eq]
  · rw [maxHessianEig_def]
    have hc0 : Real.sigmoid ⟪(0 : EuclideanSpace ℝ (Fin d)), v⟫_ℝ *
        (1 - Real.sigmoid ⟪(0 : EuclideanSpace ℝ (Fin d)), v⟫_ℝ) = 1 / 4 := by
      rw [inner_zero_left, Real.sigmoid_def, neg_zero, Real.exp_zero]; norm_num
    refine eigenvalues₀_zero_rankOne hd (symmHessianMatrix_isHermitian _ 0)
      (by norm_num) hv fun j k ↦ ?_
    rw [toyDataset_symmHessianMatrix hn v 0 j k, hc0]

/-! ### 3. Gradient Descent Update in Probability Space -/

/-- Sample-wise predicted mis-margin probability `p_i(w) = σ(-y_i ⟪w, x_i⟫_ℝ)`. -/
def probCoord {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ := Real.sigmoid (-y i * ⟪w, x i⟫_ℝ)

theorem probCoord_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    probCoord x y w = fun i ↦ Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) := rfl

@[simp] theorem probCoord_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    probCoord x y w i = Real.sigmoid (-y i * ⟪w, x i⟫_ℝ) := rfl

/-- Inverse sigmoid (logit) function `σ⁻¹(p) = log (p / (1 - p))`. -/
def logit (p : ℝ) : ℝ := Real.log (p / (1 - p))

theorem logit_def : logit = fun p : ℝ ↦ Real.log (p / (1 - p)) := rfl

@[simp] theorem logit_apply (p : ℝ) : logit p = Real.log (p / (1 - p)) := rfl

theorem logit_sigmoid (z : ℝ) : logit (Real.sigmoid z) = z := by
  rw [logit_apply]; exact Real.log_sigmoid_div_one_sub z

theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Real.sigmoid (logit p) = p := by
  rw [logit_apply]; exact Real.sigmoid_log_div_one_sub hp0 hp1

theorem probCoord_mem_Ioo {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    probCoord x y w i ∈ Set.Ioo 0 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- General probability-space gradient descent update (`bifurcation.tex:133`):
`p_{t+1,i} = σ(σ⁻¹(p_{t,i}) - (η / n) * y_i * ∑ j, y_j * p_{t,j} * ⟪x_j, x_i⟫_ℝ)`. -/
theorem probCoord_gdStep_general {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    probCoord x y (gdStep (classificationLoss logisticLoss x y) η w) i =
      Real.sigmoid (logit (probCoord x y w i) -
        (η / (n : ℝ)) * y i * ∑ j : Fin n, y j * probCoord x y w j * ⟪x j, x i⟫_ℝ) := by
  rw [probCoord_apply, gdStep_apply, logisticLoss_gradient, probCoord_apply, logit_sigmoid]
  congr 1; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
  have hsum : ∑ j : Fin n, ⟪Real.sigmoid (-y j * ⟪w, x j⟫_ℝ) • (-y j • x j), x i⟫_ℝ =
      -∑ j : Fin n, y j * probCoord x y w j * ⟪x j, x i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [probCoord_apply, real_inner_smul_left, real_inner_smul_left]; ring
  rw [hsum, div_eq_mul_inv]; ring

/-- On the toy dataset (`2 ≤ n`), for every `w` and every `i ≠ i_last`,
`p_i(w) = 1 - p_{i_last}(w)`. -/
theorem toyDataset_probCoord_of_ne_last {d n : ℕ} (hn : 2 ≤ n)
    (v : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    {i : Fin n} (hi : i ≠ ⟨n - 1, by omega⟩) :
    probCoord (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY w i =
      1 - probCoord (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY w
        ⟨n - 1, by omega⟩ := by
  have hlt : i.val + 1 < n := by
    have hval_ne : i.val ≠ n - 1 := fun hv ↦ hi (Fin.ext hv)
    have hisLt : i.val < n := i.isLt; omega
  rw [probCoord_apply, probCoord_apply, toyDatasetY_apply, toyDatasetY_apply,
    toyDatasetX_of_lt v hlt, toyDatasetX_of_eq v (by dsimp; omega), inner_neg_right, neg_one_mul]
  have harg : -1 * -⟪w, v⟫_ℝ = ⟪w, v⟫_ℝ := by ring
  rw [harg, Real.sigmoid_neg]

/-- One-dimensional probability-space recurrence for GD on the toy dataset (`2 ≤ n`, `‖v‖ = 1`,
`app-toy-derivations.tex:29–36` / `\label{eq:one-d-toy-map}`). -/
theorem toyDataset_probCoord_gdStep {d n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    let w' := gdStep (classificationLoss logisticLoss
      (toyDatasetX v : Fin n → EuclideanSpace ℝ (Fin d)) toyDatasetY) η w
    let i_last : Fin n := ⟨n - 1, by omega⟩
    probCoord (toyDatasetX v) toyDatasetY w' i_last =
        Real.sigmoid (logit (probCoord (toyDatasetX v) toyDatasetY w i_last) -
          (η / (n : ℝ)) * (probCoord (toyDatasetX v) toyDatasetY w i_last -
            ((n : ℝ) - 1) * (1 - probCoord (toyDatasetX v) toyDatasetY w i_last))) ∧
      ∀ i : Fin n, i ≠ i_last →
        probCoord (toyDatasetX v) toyDatasetY w' i =
          1 - probCoord (toyDatasetX v) toyDatasetY w' i_last := by
  intro w' i_last
  refine ⟨?_, fun i hi ↦ toyDataset_probCoord_of_ne_last hn v w' hi⟩
  change probCoord (toyDatasetX v) toyDatasetY
      (gdStep (classificationLoss logisticLoss (toyDatasetX v) toyDatasetY) η w) i_last = _
  rw [probCoord_gdStep_general]; congr 1; rw [toyDatasetY_apply, mul_one]; congr 1
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hsum := sum_fin_eq_last_add_pred_nsmul (by omega : 1 ≤ n)
    (fun j : Fin n ↦ toyDatasetY j * probCoord (toyDatasetX v) toyDatasetY w j *
      ⟪toyDatasetX v j, toyDatasetX v i_last⟫_ℝ)
    (a := -(1 - probCoord (toyDatasetX v) toyDatasetY w i_last))
    (b := probCoord (toyDatasetX v) toyDatasetY w i_last)
    (fun j hj ↦ by
      have hj_ne : j ≠ i_last := fun heq ↦ by
        have hval : j.val = n - 1 := congrArg Fin.val heq; omega
      rw [toyDatasetY_apply, one_mul, toyDataset_probCoord_of_ne_last hn v w hj_ne,
        toyDatasetX_of_lt v hj, toyDatasetX_of_eq v (by dsimp [i_last]; omega),
        inner_neg_right, hvv]; ring)
    (by
      rw [toyDatasetY_apply, one_mul]
      change probCoord (toyDatasetX v) toyDatasetY w i_last *
          ⟪toyDatasetX v i_last, toyDatasetX v i_last⟫_ℝ = _
      rw [toyDatasetX_of_eq v (by dsimp [i_last]; omega), inner_neg_left, inner_neg_right,
        neg_neg, hvv, mul_one])
  rw [hsum, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]; ring

/-! ### 4. Period-2 Oscillation Formula for `n = 2` (`prop:two-examples-oscillation`) -/

/-- One-dimensional probability update map for `n = 2` on the toy dataset:
`φ(z) = σ(logit z - η * (z - 1 / 2))`. -/
def toyTwoMap (η z : ℝ) : ℝ := Real.sigmoid (logit z - η * (z - 1 / 2))

theorem toyTwoMap_def (η : ℝ) :
    toyTwoMap η = fun z : ℝ ↦ Real.sigmoid (logit z - η * (z - 1 / 2)) := rfl

@[simp] theorem toyTwoMap_apply (η z : ℝ) :
    toyTwoMap η z = Real.sigmoid (logit z - η * (z - 1 / 2)) := rfl

/-- Connection between `toyDataset_probCoord_gdStep` at `n = 2` and `toyTwoMap`. -/
theorem toyDataset_probCoord_gdStep_two {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    probCoord (toyDatasetX v : Fin 2 → EuclideanSpace ℝ (Fin d)) toyDatasetY
      (gdStep (classificationLoss logisticLoss
        (toyDatasetX v : Fin 2 → EuclideanSpace ℝ (Fin d)) toyDatasetY) η w) ⟨1, by decide⟩ =
      toyTwoMap η (probCoord (toyDatasetX v : Fin 2 → EuclideanSpace ℝ (Fin d)) toyDatasetY w
        ⟨1, by decide⟩) := by
  have hstep := (toyDataset_probCoord_gdStep (n := 2) (by decide) hv η w).1
  rw [hstep, toyTwoMap_apply]; congr 1; norm_num; ring

/-- Auxiliary ratio `h(u) = artanh u / u` governing the period-2 oscillation points for `n = 2`. -/
def oscillationRatio (u : ℝ) : ℝ := Real.artanh u / u

theorem oscillationRatio_def : oscillationRatio = fun u : ℝ ↦ Real.artanh u / u := rfl

@[simp] theorem oscillationRatio_apply (u : ℝ) : oscillationRatio u = Real.artanh u / u := rfl

/-- `oscillationRatio` is an even function: `h(-u) = h(u)`. -/
theorem oscillationRatio_even (u : ℝ) : oscillationRatio (-u) = oscillationRatio u := by
  rw [oscillationRatio_apply, oscillationRatio_apply, Real.artanh_neg_eq_neg_artanh,
    neg_div_neg_eq]

/-- For every nonzero `u ∈ (-1, 1)`, `1 < artanh u / u`. -/
theorem oscillationRatio_gt_one {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) (hne : u ≠ 0) :
    1 < oscillationRatio u := by
  suffices hpos : ∀ t : ℝ, 0 < t → t < 1 → 1 < oscillationRatio t by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← oscillationRatio_even u]; exact hpos (-u) (by linarith [hu.1]) (by linarith [hu.1])
    · exact hpos u hgt hu.2
  intro t ht0 ht1; rw [oscillationRatio_apply, one_lt_div ht0]
  have hsub_ioo : Set.Icc 0 t ⊆ Set.Ioo (-1) 1 := fun s hs ↦
    ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 ht1⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.artanh s - s) (Set.Icc 0 t) :=
    (Real.continuousOn_artanh.mono hsub_ioo).sub continuousOn_id
  have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ Real.artanh s - s) (Set.Ioo 0 t) :=
    fun s hs ↦ ((Real.differentiableAt_artanh ⟨by linarith [hs.1], lt_trans hs.2 ht1⟩).sub
      differentiableAt_id).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s : ℝ ↦ Real.artanh s - s) ht0 hcont hdiff
  have hc_ioo : c ∈ Set.Ioo (-1) 1 := ⟨by linarith [hc.1], lt_trans hc.2 ht1⟩
  have hderiv_c : deriv (fun s : ℝ ↦ Real.artanh s - s) c = (1 - c ^ 2)⁻¹ - 1 :=
    ((Real.hasDerivAt_artanh hc_ioo).sub (hasDerivAt_id c)).deriv
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_pos hc.1
  have hc_sq_lt1 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2, ht1]
  have hd_pos : 0 < deriv (fun s : ℝ ↦ Real.artanh s - s) c := by
    rw [hderiv_c, sub_pos, lt_inv_comm₀ one_pos (by linarith : 0 < 1 - c ^ 2)]; linarith
  rw [Real.artanh_zero, sub_self, sub_zero, sub_zero] at hslope
  have := (lt_div_iff₀ ht0).mp (hslope ▸ hd_pos); linarith

/-- Any period-2 cycle `(z₁, z₂)` of `toyTwoMap η` in `(0, 1)` with `η ≠ 0` satisfies
`z₁ + z₂ = 1`. -/
theorem toyTwoMap_period_two_sum_eq_one {η z₁ z₂ : ℝ} (hη : η ≠ 0)
    (h1 : toyTwoMap η z₁ = z₂) (h2 : toyTwoMap η z₂ = z₁) : z₁ + z₂ = 1 := by
  have hl1 : logit z₂ = logit z₁ - η * (z₁ - 1 / 2) := by rw [← h1, toyTwoMap_apply, logit_sigmoid]
  have hl2 : logit z₁ = logit z₂ - η * (z₂ - 1 / 2) := by rw [← h2, toyTwoMap_apply, logit_sigmoid]
  rcases mul_eq_zero.mp (by linarith : η * (z₁ + z₂ - 1) = 0) with h0 | hsum
  · exact (hη h0).elim
  · linarith

/-- Key single-point equivalence (`app-toy-derivations.tex:88–99`): for `x ∈ (0, 1)` with
`2 x - 1 ≠ 0`, `toyTwoMap η x = 1 - x` iff `oscillationRatio (2 x - 1) = η / 8`. -/
theorem toyTwoMap_eq_one_sub_iff {η x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hu_ne : 2 * x - 1 ≠ 0) :
    toyTwoMap η x = 1 - x ↔ oscillationRatio (2 * x - 1) = η / 8 := by
  set u := 2 * x - 1
  have hu_icc : u ∈ Set.Icc (-1) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1mx_pos : 0 < 1 - x := by linarith [hx.2]
  have h1mu_pos : 0 < 1 - u := by linarith [hu_icc.2, hx.2]
  have hratio_u : x / (1 - x) = (1 + u) / (1 - u) := by
    have hu_def : u = 2 * x - 1 := rfl
    rw [div_eq_div_iff h1mx_pos.ne' h1mu_pos.ne']; nlinarith [hu_def]
  have hlogit_artanh : logit x = 2 * Real.artanh u := by
    rw [logit_apply, hratio_u, Real.artanh_eq_half_log hu_icc]; ring
  have h1mx_sig : 1 - x = Real.sigmoid (-logit x) := by
    rw [Real.sigmoid_neg, sigmoid_logit hx.1 hx.2]
  rw [toyTwoMap_apply, h1mx_sig, Real.sigmoid_inj, oscillationRatio_apply, div_eq_iff hu_ne]
  have hu_def : u = 2 * x - 1 := rfl
  constructor <;> intro h <;> linarith [hlogit_artanh, hu_def, h]

/-- Period-2 oscillation formula for `n = 2`:
for `η ≥ 8` and distinct `z₁, z₂ ∈ (0, 1)`, `(z₁, z₂)` is a symmetric period-2 cycle of
`toyTwoMap η` if and only if `u = 2 z₁ - 1 ∈ (-1, 1) \ {0}` satisfies `artanh u / u = η / 8` and
`z₂ = 1 - z₁`. -/
theorem two_examples_oscillation {η z₁ z₂ : ℝ} (hη : 8 ≤ η)
    (hz₁ : z₁ ∈ Set.Ioo 0 1) (hz₂ : z₂ ∈ Set.Ioo 0 1) (hne : z₁ ≠ z₂) :
    (toyTwoMap η z₁ = z₂ ∧ toyTwoMap η z₂ = z₁ ∧ z₁ + z₂ = 1) ↔
      (let u := 2 * z₁ - 1
       u ≠ 0 ∧ u ∈ Set.Ioo (-1) 1 ∧ oscillationRatio u = η / 8 ∧ z₂ = 1 - z₁) := by
  have hη_ne : η ≠ 0 := by linarith
  dsimp only; constructor
  · rintro ⟨h1, h2, _⟩
    have hsum : z₁ + z₂ = 1 := toyTwoMap_period_two_sum_eq_one hη_ne h1 h2
    have hz₂_eq : z₂ = 1 - z₁ := by linarith
    have hu_ne : 2 * z₁ - 1 ≠ 0 := fun hu0 ↦ hne (by linarith)
    have hu_mem : 2 * z₁ - 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩
    exact ⟨hu_ne, hu_mem, (toyTwoMap_eq_one_sub_iff hz₁ hu_ne).mp (hz₂_eq ▸ h1), hz₂_eq⟩
  · rintro ⟨hu_ne, _, hosc, hz₂_eq⟩
    have h1 : toyTwoMap η z₁ = z₂ := hz₂_eq ▸ (toyTwoMap_eq_one_sub_iff hz₁ hu_ne).mpr hosc
    have hu₂_eq : 2 * z₂ - 1 = -(2 * z₁ - 1) := by linarith [hz₂_eq]
    have hu₂_ne : 2 * z₂ - 1 ≠ 0 := hu₂_eq ▸ neg_ne_zero.mpr hu_ne
    have hosc₂ : oscillationRatio (2 * z₂ - 1) = η / 8 := by
      rw [hu₂_eq, oscillationRatio_even]; exact hosc
    have h2 : toyTwoMap η z₂ = z₁ := by
      have h1mz₂ : z₁ = 1 - z₂ := by linarith [hz₂_eq]
      rw [h1mz₂]; exact (toyTwoMap_eq_one_sub_iff hz₂ hu₂_ne).mpr hosc₂
    exact ⟨h1, h2, by linarith [hz₂_eq]⟩

/-- Existence of a genuine period-2 cycle `(z₁, z₂)` of `toyTwoMap η` in `(0, 1)` for every
`η > 8`, showing non-vacuity of
`two_examples_oscillation`. -/
theorem exists_two_examples_oscillation {η : ℝ} (hη : 8 < η) :
    ∃ z₁ ∈ Set.Ioo 0 1, ∃ z₂ ∈ Set.Ioo 0 1,
      z₁ ≠ z₂ ∧ toyTwoMap η z₁ = z₂ ∧ toyTwoMap η z₂ = z₁ ∧ z₁ + z₂ = 1 := by
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), oscillationRatio t < η / 8 :=
    Real.tendsto_artanh_div_nhdsNE_zero.eventually (gt_mem_nhds (by linarith : 1 < η / 8))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let u₁ : ℝ := min (δ / 2) (1 / 2)
  have hu₁_pos : 0 < u₁ := lt_min (half_pos hδ) (by norm_num)
  have hu₁_lt1 : u₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hu₁_lt : oscillationRatio u₁ < η / 8 := hball
    (by rw [Real.dist_0_eq_abs, abs_of_pos hu₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)) hu₁_pos.ne'
  let M : ℝ := max (η / 8) (Real.artanh u₁) + 1
  have hM_pos : 0 < M := by
    linarith [Real.artanh_pos ⟨hu₁_pos, hu₁_lt1⟩, le_max_right (η / 8) (Real.artanh u₁)]
  obtain ⟨u₂, hu₂_ioo, hu₂_artanh⟩ := Real.artanh_surjOn (mem_univ M)
  have hu₂_pos : 0 < u₂ := (Real.artanh_lt_artanh_iff ⟨by norm_num, by norm_num⟩ hu₂_ioo).mp
    (by rw [Real.artanh_zero, hu₂_artanh]; exact hM_pos)
  have hu₁_lt_u₂ : u₁ < u₂ := (Real.artanh_lt_artanh_iff ⟨by linarith, hu₁_lt1⟩ hu₂_ioo).mp
    (by rw [hu₂_artanh]; linarith [le_max_right (η / 8) (Real.artanh u₁)])
  have hu₂_gt : η / 8 < oscillationRatio u₂ := by
    rw [oscillationRatio_apply, hu₂_artanh]
    have hdiv : M < M / u₂ := (lt_div_iff₀ hu₂_pos).mpr (by nlinarith [hu₂_ioo.2, hM_pos])
    linarith [le_max_left (η / 8) (Real.artanh u₁)]
  have hcont_icc : ContinuousOn oscillationRatio (Set.Icc u₁ u₂) := by
    have hsub : Set.Icc u₁ u₂ ⊆ Set.Ioo (-1) 1 := fun t ht ↦
      ⟨by linarith [ht.1, hu₁_pos], lt_of_le_of_lt ht.2 hu₂_ioo.2⟩
    rw [oscillationRatio_def]
    exact (Real.continuousOn_artanh.mono hsub).div continuousOn_id
      (fun t ht ↦ (lt_of_lt_of_le hu₁_pos ht.1).ne')
  obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc hu₁_lt_u₂.le hcont_icc ⟨hu₁_lt.le, hu₂_gt.le⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu₁_pos hu_icc.1
  have hu_lt1 : u < 1 := lt_of_le_of_lt hu_icc.2 hu₂_ioo.2
  let z₁ : ℝ := (1 + u) / 2
  let z₂ : ℝ := 1 - z₁
  have hz₁ : z₁ ∈ Set.Ioo 0 1 := ⟨by dsimp [z₁]; linarith, by dsimp [z₁]; linarith⟩
  have hz₂ : z₂ ∈ Set.Ioo 0 1 := ⟨by dsimp [z₂, z₁]; linarith, by dsimp [z₂, z₁]; linarith⟩
  have hne : z₁ ≠ z₂ := fun heq ↦ by have : (1 + u) / 2 = 1 - (1 + u) / 2 := heq; linarith
  have hu_conv : 2 * z₁ - 1 = u := by dsimp [z₁]; ring
  refine ⟨z₁, hz₁, z₂, hz₂, hne, (two_examples_oscillation hη.le hz₁ hz₂ hne).mpr ?_⟩
  exact ⟨hu_conv ▸ hu_pos.ne', hu_conv ▸ ⟨by linarith, hu_lt1⟩, hu_conv ▸ hu_eq, rfl⟩

end Papers.arxiv_2406_05033
