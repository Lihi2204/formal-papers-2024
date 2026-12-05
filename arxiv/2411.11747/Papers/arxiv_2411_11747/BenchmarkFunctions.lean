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
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rotated and Shifted Benchmark Optimization Test Suite

Coordinate-box search domains, rotated and shifted coordinate pullback transformations, and the
five benchmark optimization landscapes (Sphere, Ellipsoidal, Different Powers, Powell, and
Rosenbrock) together with their global nonnegativity, global minimizers, convexity, and Lipschitz
gradient smoothness bounds.

## Main declarations

* `Papers.arxiv_2411_11747.boxDomain`, `Papers.arxiv_2411_11747.convex_boxDomain`:
  coordinate-box search domain `[a, b]^d` and its convexity.
* `Papers.arxiv_2411_11747.benchmarkPullback`,
  `Papers.arxiv_2411_11747.isMinOn_benchmarkPullback`,
  `Papers.arxiv_2411_11747.isMinOn_benchmarkPullback_zero`,
  `Papers.arxiv_2411_11747.convexOn_benchmarkPullback`,
  `Papers.arxiv_2411_11747.hasLipschitzGrad_benchmarkPullback`: rotated and shifted coordinate
  transformation `x ↦ g (R (x - xOpt))` and preservation of global minimizers, convexity, and
  `TauCeti.HasLipschitzGrad` smoothness.
* `Papers.arxiv_2411_11747.sphereFun`, `Papers.arxiv_2411_11747.isMinOn_sphereFun`,
  `Papers.arxiv_2411_11747.convexOn_sphereFun`,
  `Papers.arxiv_2411_11747.hasLipschitzGrad_sphereFun`: Sphere benchmark function (`F_1`), its
  unique global minimizer at `0`, convexity, and `2`-smoothness.
* `Papers.arxiv_2411_11747.ellipsoidalFun`, `Papers.arxiv_2411_11747.ellipsoidalGrad`,
  `Papers.arxiv_2411_11747.isMinOn_ellipsoidalFun`,
  `Papers.arxiv_2411_11747.convexOn_ellipsoidalFun`,
  `Papers.arxiv_2411_11747.hasLipschitzGrad_ellipsoidalFun`: Ellipsoidal benchmark function
  (`F_2`), its unique global minimizer at `0`, convexity, and `(2 * 10 ^ 6)`-smoothness.
* `Papers.arxiv_2411_11747.differentPowersFun`,
  `Papers.arxiv_2411_11747.isMinOn_differentPowersFun`,
  `Papers.arxiv_2411_11747.convexOn_differentPowersFun`: Different Powers benchmark function
  (`F_3`), its unique global minimizer at `0`, and convexity.
* `Papers.arxiv_2411_11747.powellFun`, `Papers.arxiv_2411_11747.isMinOn_powellFun`,
  `Papers.arxiv_2411_11747.convexOn_powellFun`: Powell benchmark function (`F_4`), its unique
  global minimizer at `0`, and convexity.
* `Papers.arxiv_2411_11747.rosenbrockFun`, `Papers.arxiv_2411_11747.rosenbrockMin`,
  `Papers.arxiv_2411_11747.rosenbrockFun_eq_zero_iff`,
  `Papers.arxiv_2411_11747.isMinOn_rosenbrockFun`: Rosenbrock benchmark function (`F_5`) and its
  global minimizer at `(1, ..., 1)`.
* `Papers.arxiv_2411_11747.rosenbrock_mixed_var_counterexample`: counterexample showing the
  mixed-variable Rosenbrock display `100 (z_{i+1} - x_i^2)^2 + (x_i - 1)^2` fails to attain `0`.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 6:

* Coordinate-box search domains and rotated/shifted coordinate transformation
  `z = R (x - x_opt)`: `boxDomain`, `benchmarkPullback`, `isMinOn_benchmarkPullback`,
  `convexOn_benchmarkPullback`, `hasLipschitzGrad_benchmarkPullback`.
* Five benchmark test functions (`F_1` Sphere, `F_2` Ellipsoidal, `F_3` Different Powers,
  `F_4` Powell, `F_5` Rosenbrock): `sphereFun`, `ellipsoidalFun`, `differentPowersFun`,
  `powellFun`, `rosenbrockFun`, `rosenbrock_mixed_var_counterexample`.

## Formalization Notes

* In Section 6 (`main.tex:763-766`), the display for `F_5` (labeled `F_6`) writes
  `100(z_{i+1} - x_i^2)^2 + (x_i - 1)^2` while stating global minimum `0`. As verified by
  `rosenbrock_mixed_var_counterexample`, substituting `z = R(x - x_opt)` literally gives a
  strictly positive function for `d = 3`, `R = 1`, `x_opt = (1, 1, 1)`, whereas `rosenbrockFun`
  uses `x_{i+1}` uniformly and attains `0` at `(1, ..., 1)` (`isMinOn_rosenbrockFun`).
-/

public section

noncomputable section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_11747

/-! ### Rotated/Shifted Transformation and Benchmark Functions -/

section BenchmarkFunctions

variable {d : ℕ}

/-- Coordinate-box domain `[a, b]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def boxDomain (a b : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc a b}

/-- Definitional characterization of membership in `boxDomain`. -/
theorem mem_boxDomain_iff {a b : ℝ} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxDomain a b d ↔ ∀ i : Fin d, x i ∈ Set.Icc a b := by rfl

/-- Coordinate-box domain `[a, b]^d` is convex. -/
theorem convex_boxDomain (a b : ℝ) (d : ℕ) : Convex ℝ (boxDomain a b d) := by
  intro x hx y hy u v hu hv huv i
  simp only [PiLp.add_apply, PiLp.smul_apply]
  exact convex_Icc a b (hx i) (hy i) hu hv huv

/-- Rotated and shifted pullback `x ↦ g (R (x - xOpt))` used to form non-separable benchmark
test problems from standard separable test functions `g`. -/
def benchmarkPullback (R : Matrix (Fin d) (Fin d) ℝ) (xOpt : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g (R.toEuclideanLin (x - xOpt))

/-- Definitional equation for `benchmarkPullback`. -/
theorem benchmarkPullback_def (R : Matrix (Fin d) (Fin d) ℝ) (xOpt : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    benchmarkPullback R xOpt g x = g (R.toEuclideanLin (x - xOpt)) := by rfl

/-- Evaluation of `benchmarkPullback` at the optimal shift `xOpt`. -/
@[simp]
theorem benchmarkPullback_self (R : Matrix (Fin d) (Fin d) ℝ) (xOpt : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    benchmarkPullback R xOpt g xOpt = g 0 := by
  simp [benchmarkPullback]

/-- Evaluation of `benchmarkPullback` for the identity matrix and zero shift. -/
@[simp]
theorem benchmarkPullback_one_zero (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    benchmarkPullback (1 : Matrix (Fin d) (Fin d) ℝ) 0 g x = g x := by
  simp [benchmarkPullback]

/-- Pullback preserves global nonnegativity. -/
theorem benchmarkPullback_nonneg (R : Matrix (Fin d) (Fin d) ℝ) (xOpt : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ y, 0 ≤ g y) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ benchmarkPullback R xOpt g x :=
  hg _

/-- If `yOpt` is a global minimizer of `g` and `R` is invertible, then `xOpt + R⁻¹ yOpt` is a
global minimizer of `benchmarkPullback R xOpt g`. -/
theorem isMinOn_benchmarkPullback {R : Matrix (Fin d) (Fin d) ℝ} (hRdet : R.det ≠ 0)
    (xOpt : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {yOpt : EuclideanSpace ℝ (Fin d)} (hg : IsMinOn g univ yOpt) :
    IsMinOn (benchmarkPullback R xOpt g) univ (xOpt + R⁻¹.toEuclideanLin yOpt) := by
  intro x _
  change benchmarkPullback R xOpt g (xOpt + R⁻¹.toEuclideanLin yOpt) ≤
    benchmarkPullback R xOpt g x
  have hinv : R.toEuclideanLin (xOpt + R⁻¹.toEuclideanLin yOpt - xOpt) = yOpt := by
    rw [add_sub_cancel_left]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hRdet yOpt
  rw [benchmarkPullback_def, benchmarkPullback_def, hinv]
  exact hg (mem_univ _)

/-- If `0` is a global minimizer of `g`, then `xOpt` is a global minimizer of
`benchmarkPullback R xOpt g` for any transformation matrix `R`. -/
theorem isMinOn_benchmarkPullback_zero (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsMinOn g univ 0) :
    IsMinOn (benchmarkPullback R xOpt g) univ xOpt := by
  intro x _
  change benchmarkPullback R xOpt g xOpt ≤ benchmarkPullback R xOpt g x
  rw [benchmarkPullback_self, benchmarkPullback_def]
  exact hg (mem_univ _)

/-- Pullback preserves global convexity on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_benchmarkPullback (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ univ g) :
    ConvexOn ℝ univ (benchmarkPullback R xOpt g) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : R.toEuclideanLin ((a • x + b • y) - xOpt) =
      a • R.toEuclideanLin (x - xOpt) + b • R.toEuclideanLin (y - xOpt) := by
    have hsub : (a • x + b • y) - xOpt = a • (x - xOpt) + b • (y - xOpt) := by
      calc (a • x + b • y) - xOpt
          = (a • x + b • y) - (a + b) • xOpt := by rw [hab, one_smul]
        _ = a • (x - xOpt) + b • (y - xOpt) := by module
    rw [hsub, map_add, map_smul, map_smul]
  change g (R.toEuclideanLin ((a • x + b • y) - xOpt)) ≤ _
  rw [hlin]
  exact hg.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Pullback preserves `TauCeti.HasLipschitzGrad` with smoothness constant scaled by `‖R‖ ^ 2`. -/
theorem hasLipschitzGrad_benchmarkPullback {L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : TauCeti.HasLipschitzGrad L g gradg)
    (R : Matrix (Fin d) (Fin d) ℝ) (xOpt : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad (L * ‖R.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (benchmarkPullback R xOpt g)
      (fun x ↦ R.transpose.toEuclideanLin (gradg (R.toEuclideanLin (x - xOpt)))) := by
  let Rclm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    R.toEuclideanLin.toContinuousLinearMap
  let RTclm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    R.transpose.toEuclideanLin.toContinuousLinearMap
  have hRT_le : ‖RTclm‖ ≤ ‖Rclm‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have hadj : ⟪RTclm w, RTclm w⟫ = ⟪w, Rclm (RTclm w)⟫ := by
      change ⟪R.transpose.toEuclideanLin w, RTclm w⟫ = ⟪w, R.toEuclideanLin (RTclm w)⟫
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hcs : ‖RTclm w‖ ^ 2 ≤ ‖w‖ * (‖Rclm‖ * ‖RTclm w‖) := by
      calc ‖RTclm w‖ ^ 2 = ⟪RTclm w, RTclm w⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪w, Rclm (RTclm w)⟫ := hadj
        _ ≤ ‖w‖ * ‖Rclm (RTclm w)‖ := real_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖Rclm‖ * ‖RTclm w‖) :=
            mul_le_mul_of_nonneg_left (Rclm.le_opNorm _) (norm_nonneg _)
    rcases eq_or_lt_of_le (norm_nonneg (RTclm w)) with hw0 | hwpos
    · rw [← hw0]; positivity
    · nlinarith
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨mul_nonneg hg.nonneg (sq_nonneg _), fun x ↦ ?_,
    fun x y ↦ ?_⟩
  · have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Rclm (z - xOpt)) Rclm x :=
      (Rclm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const xOpt)).congr_fderiv
        (ContinuousLinearMap.comp_id Rclm)
    refine ((hg.hasFDerivAt (Rclm (x - xOpt))).comp x haff).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hadj : ⟪gradg (Rclm (x - xOpt)), R.toEuclideanLin v⟫ =
        ⟪R.transpose.toEuclideanLin (gradg (Rclm (x - xOpt))), v⟫ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hadj
  · have hdiff : Rclm (x - xOpt) - Rclm (y - xOpt) = Rclm (x - y) := by
      rw [← map_sub]
      congr 1
      abel
    calc ‖RTclm (gradg (Rclm (x - xOpt))) - RTclm (gradg (Rclm (y - xOpt)))‖
        = ‖RTclm (gradg (Rclm (x - xOpt)) - gradg (Rclm (y - xOpt)))‖ := by rw [← map_sub RTclm]
      _ ≤ ‖RTclm‖ * ‖gradg (Rclm (x - xOpt)) - gradg (Rclm (y - xOpt))‖ := RTclm.le_opNorm _
      _ ≤ ‖RTclm‖ * (L * ‖Rclm (x - xOpt) - Rclm (y - xOpt)‖) :=
          mul_le_mul_of_nonneg_left (hg.lipschitz _ _) (norm_nonneg _)
      _ = ‖RTclm‖ * (L * ‖Rclm (x - y)‖) := by rw [hdiff]
      _ ≤ ‖RTclm‖ * (L * (‖Rclm‖ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Rclm.le_opNorm _) hg.nonneg) (norm_nonneg _)
      _ ≤ ‖Rclm‖ * (L * (‖Rclm‖ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_right hRT_le
            (mul_nonneg hg.nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = (L * ‖Rclm‖ ^ 2) * ‖x - y‖ := by ring

private lemma convex_sq_le {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]

private lemma convex_pow_four_le {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 4 ≤ a * u ^ 4 + b * v ^ 4 := by
  have h2 := convex_sq_le ha hb hab (u := u) (v := v)
  have h4 := convex_sq_le ha hb hab (u := u ^ 2) (v := v ^ 2)
  have hnn : 0 ≤ (a * u + b * v) ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg ((a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2)]

/-! #### Sphere Function -/

/-- Sphere benchmark function `∑ i : Fin d, x i ^ 2`. -/
def sphereFun (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, x i ^ 2

/-- Definitional equation for `sphereFun`. -/
theorem sphereFun_def (x : EuclideanSpace ℝ (Fin d)) :
    sphereFun x = ∑ i : Fin d, x i ^ 2 := by rfl

/-- `sphereFun x` equals `‖x‖ ^ 2`. -/
theorem sphereFun_eq_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
    sphereFun x = ‖x‖ ^ 2 := by
  rw [sphereFun_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Evaluation of `sphereFun` at the origin. -/
@[simp]
theorem sphereFun_zero : sphereFun (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [sphereFun]

/-- Global nonnegativity of `sphereFun`. -/
theorem sphereFun_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ sphereFun x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

/-- `sphereFun x = 0` if and only if `x = 0`. -/
theorem sphereFun_eq_zero_iff (x : EuclideanSpace ℝ (Fin d)) : sphereFun x = 0 ↔ x = 0 := by
  rw [sphereFun_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Global minimizer witness for `sphereFun` at `0`. -/
theorem isMinOn_sphereFun : IsMinOn (sphereFun (d := d)) univ 0 := fun x _ ↦
  sphereFun_zero.symm ▸ sphereFun_nonneg x

/-- Global minimizer witness on `[-2, 2]^d` for `sphereFun` at `0`. -/
theorem isMinOn_sphereFun_boxDomain : IsMinOn (sphereFun (d := d)) (boxDomain (-2) 2 d) 0 :=
  fun x _ ↦ isMinOn_sphereFun (mem_univ x)

/-- Global minimizer witness for `benchmarkPullback R xOpt sphereFun` at `xOpt`. -/
theorem isMinOn_benchmarkPullback_sphereFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (benchmarkPullback R xOpt sphereFun) univ xOpt :=
  isMinOn_benchmarkPullback_zero R xOpt isMinOn_sphereFun

/-- Global convexity of `sphereFun`. -/
theorem convexOn_sphereFun : ConvexOn ℝ univ (sphereFun (d := d)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sphereFun_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_sq_le ha hb hab

/-- Global convexity of `benchmarkPullback R xOpt sphereFun`. -/
theorem convexOn_benchmarkPullback_sphereFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (benchmarkPullback R xOpt sphereFun) :=
  convexOn_benchmarkPullback R xOpt convexOn_sphereFun

/-- `sphereFun` is `2`-smooth (`TauCeti.HasLipschitzGrad 2`) with gradient `x ↦ (2 : ℝ) • x`. -/
theorem hasLipschitzGrad_sphereFun :
    TauCeti.HasLipschitzGrad 2 (sphereFun (d := d)) (fun x ↦ (2 : ℝ) • x) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h2 : sphereFun (d := d) = fun z ↦ ‖z‖ ^ 2 := funext sphereFun_eq_norm_sq
    rw [h2]
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]

/-- `benchmarkPullback R xOpt sphereFun` has Lipschitz gradient. -/
theorem hasLipschitzGrad_benchmarkPullback_sphereFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad (2 * ‖R.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (benchmarkPullback R xOpt sphereFun)
      (fun x ↦ R.transpose.toEuclideanLin ((2 : ℝ) • R.toEuclideanLin (x - xOpt))) :=
  hasLipschitzGrad_benchmarkPullback hasLipschitzGrad_sphereFun R xOpt

/-! #### Ellipsoidal Function -/

/-- Ellipsoidal benchmark function `∑ i : Fin d, 10 ^ (6 * i / (d - 1)) * x i ^ 2`. -/
def ellipsoidalFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) * x i ^ 2

/-- Definitional equation for `ellipsoidalFun`. -/
theorem ellipsoidalFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipsoidalFun d x = ∑ i : Fin d, (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) * x i ^ 2 := by
  rfl

/-- Evaluation of `ellipsoidalFun` at the origin. -/
@[simp]
theorem ellipsoidalFun_zero (d : ℕ) : ellipsoidalFun d 0 = 0 := by
  simp [ellipsoidalFun]

private lemma ellipsoidalWeight_pos (d : ℕ) (i : Fin d) :
    0 < (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma ellipsoidalWeight_le (d : ℕ) (i : Fin d) :
    (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) ≤ (10 : ℝ) ^ 6 := by
  have hexp : 6 * (i : ℝ) / ((d : ℝ) - 1) ≤ 6 := by
    rcases le_or_gt d 1 with hd | hd
    · have hi0 : i.1 = 0 := by omega
      simp [hi0]
    · have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (1 : ℝ) < d := Nat.one_lt_cast.2 hd
        linarith
      have hid : (i : ℝ) ≤ (d : ℝ) - 1 := by
        have hi_lt : i.1 + 1 ≤ d := i.isLt
        have : (i : ℝ) + 1 ≤ d := by exact_mod_cast hi_lt
        linarith
      rw [div_le_iff₀ hd1]
      linarith
  calc (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1))
      ≤ (10 : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (10 : ℝ) ^ 6 := by norm_num

/-- Global nonnegativity of `ellipsoidalFun`. -/
theorem ellipsoidalFun_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ellipsoidalFun d x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ellipsoidalWeight_pos d i).le (sq_nonneg (x i))

/-- `ellipsoidalFun d x = 0` if and only if `x = 0`. -/
theorem ellipsoidalFun_eq_zero_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipsoidalFun d x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ellipsoidalFun_zero d⟩
  rw [ellipsoidalFun_def, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ mul_nonneg (ellipsoidalWeight_pos d i).le (sq_nonneg (x i))] at h
  ext i
  have hi := mul_eq_zero.1 (h i (Finset.mem_univ i))
  rcases hi with hw | hx
  · exact False.elim ((ellipsoidalWeight_pos d i).ne' hw)
  · simpa using sq_eq_zero_iff.1 hx

/-- Global minimizer witness for `ellipsoidalFun` at `0`. -/
theorem isMinOn_ellipsoidalFun (d : ℕ) : IsMinOn (ellipsoidalFun d) univ 0 := fun x _ ↦
  (ellipsoidalFun_zero d).symm ▸ ellipsoidalFun_nonneg d x

/-- Global minimizer witness on `[-2, 2]^d` for `ellipsoidalFun` at `0`. -/
theorem isMinOn_ellipsoidalFun_boxDomain (d : ℕ) :
    IsMinOn (ellipsoidalFun d) (boxDomain (-2) 2 d) 0 :=
  fun x _ ↦ isMinOn_ellipsoidalFun d (mem_univ x)

/-- Global minimizer witness for `benchmarkPullback R xOpt (ellipsoidalFun d)` at `xOpt`. -/
theorem isMinOn_benchmarkPullback_ellipsoidalFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (benchmarkPullback R xOpt (ellipsoidalFun d)) univ xOpt :=
  isMinOn_benchmarkPullback_zero R xOpt (isMinOn_ellipsoidalFun d)

/-- Global convexity of `ellipsoidalFun d`. -/
theorem convexOn_ellipsoidalFun (d : ℕ) : ConvexOn ℝ univ (ellipsoidalFun d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [ellipsoidalFun_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsq := convex_sq_le ha hb hab (u := x i) (v := y i)
  have hw := (ellipsoidalWeight_pos d i).le
  nlinarith

/-- Global convexity of `benchmarkPullback R xOpt (ellipsoidalFun d)`. -/
theorem convexOn_benchmarkPullback_ellipsoidalFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (benchmarkPullback R xOpt (ellipsoidalFun d)) :=
  convexOn_benchmarkPullback R xOpt (convexOn_ellipsoidalFun d)

/-- Exact gradient field of `ellipsoidalFun d`. -/
def ellipsoidalGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ 2 * (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) * x i)

/-- Definitional equation for `ellipsoidalGrad`. -/
theorem ellipsoidalGrad_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipsoidalGrad d x =
      WithLp.toLp 2 (fun i : Fin d ↦ 2 * (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) * x i) := by
  rfl

/-- `ellipsoidalFun d` is `(2 * 10 ^ 6)`-smooth (`TauCeti.HasLipschitzGrad`) with gradient
`ellipsoidalGrad d`. -/
theorem hasLipschitzGrad_ellipsoidalFun (d : ℕ) :
    TauCeti.HasLipschitzGrad (2 * (10 : ℝ) ^ 6) (ellipsoidalFun d) (ellipsoidalGrad d) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) (x := x)
      fun i _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.pow 2).const_mul
        ((10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1))))
    refine hsum.congr_fderiv ?_
    ext v
    simp only [ellipsoidalGrad, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, Nat.add_one_sub_one, pow_one,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · have hsq_norm : ‖ellipsoidalGrad d x - ellipsoidalGrad d y‖ ^ 2 ≤
        (2 * (10 : ℝ) ^ 6 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [ellipsoidalGrad, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hw_pos := ellipsoidalWeight_pos d i
      have hw_le := ellipsoidalWeight_le d i
      have hcoeff : (2 * (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1))) ^ 2 ≤
          (2 * (10 : ℝ) ^ 6) ^ 2 := by nlinarith
      calc (2 * (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) * x i -
              2 * (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1)) * y i) ^ 2
          = (2 * (10 : ℝ) ^ (6 * (i : ℝ) / ((d : ℝ) - 1))) ^ 2 * (x i - y i) ^ 2 := by ring
        _ ≤ (2 * (10 : ℝ) ^ 6) ^ 2 * (x i - y i) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq_norm (by positivity)).2

/-- `benchmarkPullback R xOpt (ellipsoidalFun d)` has Lipschitz gradient. -/
theorem hasLipschitzGrad_benchmarkPullback_ellipsoidalFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad (2 * (10 : ℝ) ^ 6 * ‖R.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (benchmarkPullback R xOpt (ellipsoidalFun d))
      (fun x ↦ R.transpose.toEuclideanLin (ellipsoidalGrad d (R.toEuclideanLin (x - xOpt)))) :=
  hasLipschitzGrad_benchmarkPullback (hasLipschitzGrad_ellipsoidalFun d) R xOpt

/-! #### Different Powers Function -/

/-- Different Powers benchmark function `√(∑ i : Fin d, |x i| ^ (2 + 4 * i / (d - 1)))`. -/
def differentPowersFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ i : Fin d, |x i| ^ (2 + 4 * (i : ℝ) / ((d : ℝ) - 1)))

/-- Definitional equation for `differentPowersFun`. -/
theorem differentPowersFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    differentPowersFun d x =
      Real.sqrt (∑ i : Fin d, |x i| ^ (2 + 4 * (i : ℝ) / ((d : ℝ) - 1))) := by rfl

private lemma differentPowersExp_pos (d : ℕ) (i : Fin d) :
    0 < 2 + 4 * (i : ℝ) / ((d : ℝ) - 1) := by
  rcases le_or_gt d 1 with hd | hd
  · have hi0 : i.1 = 0 := by omega
    simp [hi0]
  · have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (1 : ℝ) < d := Nat.one_lt_cast.2 hd
      linarith
    have hdiv : 0 ≤ 4 * (i : ℝ) / ((d : ℝ) - 1) := by positivity
    linarith

/-- Evaluation of `differentPowersFun` at the origin. -/
@[simp]
theorem differentPowersFun_zero (d : ℕ) : differentPowersFun d 0 = 0 := by
  rw [differentPowersFun_def]
  have hsum : (∑ i : Fin d, |(0 : EuclideanSpace ℝ (Fin d)) i| ^
      (2 + 4 * (i : ℝ) / ((d : ℝ) - 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Real.zero_rpow (differentPowersExp_pos d i).ne']
  rw [hsum, Real.sqrt_zero]

/-- Global nonnegativity of `differentPowersFun`. -/
theorem differentPowersFun_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ differentPowersFun d x :=
  Real.sqrt_nonneg _

/-- `differentPowersFun d x = 0` if and only if `x = 0`. -/
theorem differentPowersFun_eq_zero_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    differentPowersFun d x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ differentPowersFun_zero d⟩
  have hnonneg : ∀ i : Fin d,
      0 ≤ |x i| ^ (2 + 4 * (i : ℝ) / ((d : ℝ) - 1)) := fun i ↦
    Real.rpow_nonneg (abs_nonneg (x i)) _
  have hsum_nn : 0 ≤ ∑ i : Fin d, |x i| ^ (2 + 4 * (i : ℝ) / ((d : ℝ) - 1)) :=
    Finset.sum_nonneg fun i _ ↦ hnonneg i
  rw [differentPowersFun_def, Real.sqrt_eq_zero hsum_nn,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i] at h
  ext i
  have hi := (Real.rpow_eq_zero (abs_nonneg (x i)) (differentPowersExp_pos d i).ne').1
    (h i (Finset.mem_univ i))
  simpa using abs_eq_zero.1 hi

/-- Global minimizer witness for `differentPowersFun` at `0`. -/
theorem isMinOn_differentPowersFun (d : ℕ) : IsMinOn (differentPowersFun d) univ 0 := fun x _ ↦
  (differentPowersFun_zero d).symm ▸ differentPowersFun_nonneg d x

/-- Global minimizer witness on `[-5, 5]^d` for `differentPowersFun` at `0`. -/
theorem isMinOn_differentPowersFun_boxDomain (d : ℕ) :
    IsMinOn (differentPowersFun d) (boxDomain (-5) 5 d) 0 :=
  fun x _ ↦ isMinOn_differentPowersFun d (mem_univ x)

/-- Global minimizer witness for `benchmarkPullback R xOpt (differentPowersFun d)` at `xOpt`. -/
theorem isMinOn_benchmarkPullback_differentPowersFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (benchmarkPullback R xOpt (differentPowersFun d)) univ xOpt :=
  isMinOn_benchmarkPullback_zero R xOpt (isMinOn_differentPowersFun d)

/-- Global convexity of `differentPowersFun d`. -/
theorem convexOn_differentPowersFun (d : ℕ) : ConvexOn ℝ univ (differentPowersFun d) := by
  let q : Fin d → ℝ := fun i ↦ 1 + 2 * (i : ℝ) / ((d : ℝ) - 1)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ |z i| ^ q i)
  have hq_ge : ∀ i : Fin d, 1 ≤ q i := fun i ↦ by
    dsimp only [q]
    rcases le_or_gt d 1 with hd | hd
    · have hi0 : i.1 = 0 := by omega
      simp [hi0]
    · have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (1 : ℝ) < d := Nat.one_lt_cast.2 hd
        linarith
      have hdiv : 0 ≤ 2 * (i : ℝ) / ((d : ℝ) - 1) := by positivity
      linarith
  have hφ_norm : ∀ z : EuclideanSpace ℝ (Fin d), differentPowersFun d z = ‖φ z‖ := fun z ↦ by
    rw [differentPowersFun_def, ← Real.sqrt_sq (norm_nonneg (φ z)), EuclideanSpace.norm_sq_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast (|z i| ^ q i) 2,
      ← Real.rpow_mul (abs_nonneg (z i))]
    exact congrArg (|z i| ^ ·) (by dsimp only [q]; push_cast; ring)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hφ_norm, smul_eq_mul]
  have hcoord : ∀ i : Fin d, (φ (a • x + b • y)) i ≤ (a • φ x + b • φ y) i := fun i ↦ by
    dsimp only [φ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmono : |a * x i + b * y i| ^ q i ≤ (a * |x i| + b * |y i|) ^ q i :=
      Real.rpow_le_rpow (abs_nonneg _) htri (by linarith [hq_ge i])
    have hconv : (a * |x i| + b * |y i|) ^ q i ≤ a * |x i| ^ q i + b * |y i| ^ q i :=
      (convexOn_rpow (hq_ge i)).2 (abs_nonneg (x i)) (abs_nonneg (y i)) ha hb hab
    exact hmono.trans hconv
  have hnorm_le : ‖φ (a • x + b • y)‖ ≤ ‖a • φ x + b • φ y‖ := by
    have hsq : ‖φ (a • x + b • y)‖ ^ 2 ≤ ‖a • φ x + b • φ y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnn : 0 ≤ (φ (a • x + b • y)) i := Real.rpow_nonneg (abs_nonneg _) _
      have hle := hcoord i
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  calc ‖φ (a • x + b • y)‖
      ≤ ‖a • φ x + b • φ y‖ := hnorm_le
    _ ≤ ‖a • φ x‖ + ‖b • φ y‖ := norm_add_le _ _
    _ = a * ‖φ x‖ + b * ‖φ y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Global convexity of `benchmarkPullback R xOpt (differentPowersFun d)`. -/
theorem convexOn_benchmarkPullback_differentPowersFun (R : Matrix (Fin d) (Fin d) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (benchmarkPullback R xOpt (differentPowersFun d)) :=
  convexOn_benchmarkPullback R xOpt (convexOn_differentPowersFun d)

/-! #### Powell Function -/

/-- Powell benchmark function on `EuclideanSpace ℝ (Fin (4 * m))`. -/
def powellFun (m : ℕ) (x : EuclideanSpace ℝ (Fin (4 * m))) : ℝ :=
  ∑ i : Fin m,
    ((x ⟨4 * i.1, by omega⟩ + 10 * x ⟨4 * i.1 + 1, by omega⟩) ^ 2 +
     5 * (x ⟨4 * i.1 + 2, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) ^ 2 +
     (x ⟨4 * i.1 + 1, by omega⟩ - 2 * x ⟨4 * i.1 + 2, by omega⟩) ^ 4 +
     10 * (x ⟨4 * i.1, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) ^ 4)

/-- Definitional equation for `powellFun`. -/
theorem powellFun_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (4 * m))) :
    powellFun m x = ∑ i : Fin m,
      ((x ⟨4 * i.1, by omega⟩ + 10 * x ⟨4 * i.1 + 1, by omega⟩) ^ 2 +
       5 * (x ⟨4 * i.1 + 2, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) ^ 2 +
       (x ⟨4 * i.1 + 1, by omega⟩ - 2 * x ⟨4 * i.1 + 2, by omega⟩) ^ 4 +
       10 * (x ⟨4 * i.1, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) ^ 4) := by rfl

/-- Evaluation of `powellFun` at the origin. -/
@[simp]
theorem powellFun_zero (m : ℕ) : powellFun m 0 = 0 := by
  simp [powellFun]

private lemma powellTerm_nonneg (m : ℕ) (x : EuclideanSpace ℝ (Fin (4 * m))) (i : Fin m) :
    0 ≤ (x ⟨4 * i.1, by omega⟩ + 10 * x ⟨4 * i.1 + 1, by omega⟩) ^ 2 +
      5 * (x ⟨4 * i.1 + 2, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) ^ 2 +
      (x ⟨4 * i.1 + 1, by omega⟩ - 2 * x ⟨4 * i.1 + 2, by omega⟩) ^ 4 +
      10 * (x ⟨4 * i.1, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) ^ 4 := by
  positivity

private lemma eq_zero_of_add_four_nonneg {u v w z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h : u + v + w + z = 0) : u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Global nonnegativity of `powellFun`. -/
theorem powellFun_nonneg (m : ℕ) (x : EuclideanSpace ℝ (Fin (4 * m))) :
    0 ≤ powellFun m x :=
  Finset.sum_nonneg fun i _ ↦ powellTerm_nonneg m x i

/-- `powellFun m x = 0` if and only if `x = 0`. -/
theorem powellFun_eq_zero_iff (m : ℕ) (x : EuclideanSpace ℝ (Fin (4 * m))) :
    powellFun m x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ powellFun_zero m⟩
  rw [powellFun_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ powellTerm_nonneg m x i] at h
  have hblock : ∀ i : Fin m,
      x ⟨4 * i.1, by omega⟩ = 0 ∧ x ⟨4 * i.1 + 1, by omega⟩ = 0 ∧
      x ⟨4 * i.1 + 2, by omega⟩ = 0 ∧ x ⟨4 * i.1 + 3, by omega⟩ = 0 := by
    intro i
    have hi := h i (Finset.mem_univ i)
    set a := x ⟨4 * i.1, by omega⟩
    set b := x ⟨4 * i.1 + 1, by omega⟩
    set c := x ⟨4 * i.1 + 2, by omega⟩
    set e := x ⟨4 * i.1 + 3, by omega⟩
    obtain ⟨ha1, ha2, ha3, ha4⟩ := eq_zero_of_add_four_nonneg
      (by positivity : 0 ≤ (a + 10 * b) ^ 2)
      (by positivity : 0 ≤ 5 * (c - e) ^ 2)
      (by positivity : 0 ≤ (b - 2 * c) ^ 4)
      (by positivity : 0 ≤ 10 * (a - e) ^ 4) hi
    have h1 : a + 10 * b = 0 := sq_eq_zero_iff.1 ha1
    have h2 : c - e = 0 := sq_eq_zero_iff.1 (mul_eq_zero.1 ha2 |>.resolve_left (by norm_num))
    have h3 : b - 2 * c = 0 := eq_zero_of_pow_eq_zero ha3
    have h4 : a - e = 0 := eq_zero_of_pow_eq_zero (mul_eq_zero.1 ha4 |>.resolve_left (by norm_num))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  ext j
  have him : j.1 / 4 < m := Nat.div_lt_of_lt_mul (by omega)
  let i : Fin m := ⟨j.1 / 4, him⟩
  have hi_val : i.1 = j.1 / 4 := by rfl
  have hmod : j.1 = 4 * i.1 ∨ j.1 = 4 * i.1 + 1 ∨ j.1 = 4 * i.1 + 2 ∨ j.1 = 4 * i.1 + 3 := by
    omega
  rcases hblock i with ⟨h0, h1, h2, h3⟩
  rcases hmod with hj | hj | hj | hj
  · rw [show j = ⟨4 * i.1, by omega⟩ from Fin.ext hj]; exact h0
  · rw [show j = ⟨4 * i.1 + 1, by omega⟩ from Fin.ext hj]; exact h1
  · rw [show j = ⟨4 * i.1 + 2, by omega⟩ from Fin.ext hj]; exact h2
  · rw [show j = ⟨4 * i.1 + 3, by omega⟩ from Fin.ext hj]; exact h3

/-- Global minimizer witness for `powellFun` at `0`. -/
theorem isMinOn_powellFun (m : ℕ) : IsMinOn (powellFun m) univ 0 := fun x _ ↦
  (powellFun_zero m).symm ▸ powellFun_nonneg m x

/-- Global minimizer witness on `[-4, 5]^(4 * m)` for `powellFun` at `0`. -/
theorem isMinOn_powellFun_boxDomain (m : ℕ) :
    IsMinOn (powellFun m) (boxDomain (-4) 5 (4 * m)) 0 :=
  fun x _ ↦ isMinOn_powellFun m (mem_univ x)

/-- Global minimizer witness for `benchmarkPullback R xOpt (powellFun m)` at `xOpt`. -/
theorem isMinOn_benchmarkPullback_powellFun {m : ℕ} (R : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin (4 * m))) :
    IsMinOn (benchmarkPullback R xOpt (powellFun m)) univ xOpt :=
  isMinOn_benchmarkPullback_zero R xOpt (isMinOn_powellFun m)

/-- Global convexity of `powellFun m`. -/
theorem convexOn_powellFun (m : ℕ) : ConvexOn ℝ univ (powellFun m) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [powellFun_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := convex_sq_le ha hb hab
    (u := x ⟨4 * i.1, by omega⟩ + 10 * x ⟨4 * i.1 + 1, by omega⟩)
    (v := y ⟨4 * i.1, by omega⟩ + 10 * y ⟨4 * i.1 + 1, by omega⟩)
  have h2 := convex_sq_le ha hb hab
    (u := x ⟨4 * i.1 + 2, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩)
    (v := y ⟨4 * i.1 + 2, by omega⟩ - y ⟨4 * i.1 + 3, by omega⟩)
  have h3 := convex_pow_four_le ha hb hab
    (u := x ⟨4 * i.1 + 1, by omega⟩ - 2 * x ⟨4 * i.1 + 2, by omega⟩)
    (v := y ⟨4 * i.1 + 1, by omega⟩ - 2 * y ⟨4 * i.1 + 2, by omega⟩)
  have h4 := convex_pow_four_le ha hb hab
    (u := x ⟨4 * i.1, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩)
    (v := y ⟨4 * i.1, by omega⟩ - y ⟨4 * i.1 + 3, by omega⟩)
  have e1 : a * x ⟨4 * i.1, by omega⟩ + b * y ⟨4 * i.1, by omega⟩ +
      10 * (a * x ⟨4 * i.1 + 1, by omega⟩ + b * y ⟨4 * i.1 + 1, by omega⟩) =
      a * (x ⟨4 * i.1, by omega⟩ + 10 * x ⟨4 * i.1 + 1, by omega⟩) +
      b * (y ⟨4 * i.1, by omega⟩ + 10 * y ⟨4 * i.1 + 1, by omega⟩) := by ring
  have e2 : a * x ⟨4 * i.1 + 2, by omega⟩ + b * y ⟨4 * i.1 + 2, by omega⟩ -
      (a * x ⟨4 * i.1 + 3, by omega⟩ + b * y ⟨4 * i.1 + 3, by omega⟩) =
      a * (x ⟨4 * i.1 + 2, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) +
      b * (y ⟨4 * i.1 + 2, by omega⟩ - y ⟨4 * i.1 + 3, by omega⟩) := by ring
  have e3 : a * x ⟨4 * i.1 + 1, by omega⟩ + b * y ⟨4 * i.1 + 1, by omega⟩ -
      2 * (a * x ⟨4 * i.1 + 2, by omega⟩ + b * y ⟨4 * i.1 + 2, by omega⟩) =
      a * (x ⟨4 * i.1 + 1, by omega⟩ - 2 * x ⟨4 * i.1 + 2, by omega⟩) +
      b * (y ⟨4 * i.1 + 1, by omega⟩ - 2 * y ⟨4 * i.1 + 2, by omega⟩) := by ring
  have e4 : a * x ⟨4 * i.1, by omega⟩ + b * y ⟨4 * i.1, by omega⟩ -
      (a * x ⟨4 * i.1 + 3, by omega⟩ + b * y ⟨4 * i.1 + 3, by omega⟩) =
      a * (x ⟨4 * i.1, by omega⟩ - x ⟨4 * i.1 + 3, by omega⟩) +
      b * (y ⟨4 * i.1, by omega⟩ - y ⟨4 * i.1 + 3, by omega⟩) := by ring
  rw [e1, e2, e3, e4]
  linarith

/-- Global convexity of `benchmarkPullback R xOpt (powellFun m)`. -/
theorem convexOn_benchmarkPullback_powellFun {m : ℕ} (R : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin (4 * m))) :
    ConvexOn ℝ univ (benchmarkPullback R xOpt (powellFun m)) :=
  convexOn_benchmarkPullback R xOpt (convexOn_powellFun m)

/-! #### Rosenbrock Function -/

/-- Rosenbrock benchmark function on `EuclideanSpace ℝ (Fin d)`. -/
def rosenbrockFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin (d - 1),
    (100 * (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ ^ 2) ^ 2 +
     (x ⟨i.1, by omega⟩ - 1) ^ 2)

/-- Definitional equation for `rosenbrockFun`. -/
theorem rosenbrockFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rosenbrockFun d x = ∑ i : Fin (d - 1),
      (100 * (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ ^ 2) ^ 2 +
       (x ⟨i.1, by omega⟩ - 1) ^ 2) := by rfl

/-- Canonical global minimizer `(1, ..., 1)` of `rosenbrockFun d`. -/
def rosenbrockMin (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Definitional equation for `rosenbrockMin`. -/
theorem rosenbrockMin_def (d : ℕ) :
    rosenbrockMin d = WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by rfl

/-- Coordinate evaluation of `rosenbrockMin d`. -/
@[simp]
theorem rosenbrockMin_apply (d : ℕ) (i : Fin d) : rosenbrockMin d i = 1 := by rfl

/-- Evaluation of `rosenbrockFun d` at `rosenbrockMin d`. -/
@[simp]
theorem rosenbrockFun_rosenbrockMin (d : ℕ) : rosenbrockFun d (rosenbrockMin d) = 0 := by
  simp [rosenbrockFun]

/-- Global nonnegativity of `rosenbrockFun`. -/
theorem rosenbrockFun_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rosenbrockFun d x :=
  Finset.sum_nonneg fun i _ ↦ by positivity

/-- For `d ≠ 1`, `rosenbrockFun d x = 0` if and only if `x = rosenbrockMin d`. -/
theorem rosenbrockFun_eq_zero_iff {d : ℕ} (hd : d ≠ 1) (x : EuclideanSpace ℝ (Fin d)) :
    rosenbrockFun d x = 0 ↔ x = rosenbrockMin d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rosenbrockFun_rosenbrockMin d⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · exact Subsingleton.elim x (rosenbrockMin 0)
  · have hd2 : 2 ≤ d := by omega
    rw [rosenbrockFun_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity] at h
    have hcoord : ∀ i : Fin (d - 1),
        x ⟨i.1, by omega⟩ = 1 ∧ x ⟨i.1 + 1, by omega⟩ = x ⟨i.1, by omega⟩ ^ 2 := by
      intro i
      have hi := h i (Finset.mem_univ i)
      have ha : (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨i.1, by omega⟩ - 1)]
      have hb : (x ⟨i.1, by omega⟩ - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ ^ 2)]
      exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 hb), sub_eq_zero.1 (sq_eq_zero_iff.1 ha)⟩
    ext j
    rw [rosenbrockMin_apply]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt j.isLt) with hj | hj
    · have hi := (hcoord ⟨j.1, hj⟩).1
      simpa using hi
    · have hi := hcoord ⟨d - 2, by omega⟩
      have hj_eq : j = ⟨(d - 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj_eq, hi.2, hi.1, one_pow]

/-- Global minimizer witness for `rosenbrockFun d` at `rosenbrockMin d`. -/
theorem isMinOn_rosenbrockFun (d : ℕ) : IsMinOn (rosenbrockFun d) univ (rosenbrockMin d) :=
  fun x _ ↦ (rosenbrockFun_rosenbrockMin d).symm ▸ rosenbrockFun_nonneg d x

/-- Global minimizer witness on `[-5, 10]^d` for `rosenbrockFun d` at `rosenbrockMin d`. -/
theorem isMinOn_rosenbrockFun_boxDomain (d : ℕ) :
    IsMinOn (rosenbrockFun d) (boxDomain (-5) 10 d) (rosenbrockMin d) :=
  fun x _ ↦ isMinOn_rosenbrockFun d (mem_univ x)

/-- Global minimizer witness for `benchmarkPullback R xOpt (rosenbrockFun d)` at
`xOpt + R⁻¹ (rosenbrockMin d)` when `R` is invertible. -/
theorem isMinOn_benchmarkPullback_rosenbrockFun {R : Matrix (Fin d) (Fin d) ℝ}
    (hRdet : R.det ≠ 0) (xOpt : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (benchmarkPullback R xOpt (rosenbrockFun d)) univ
      (xOpt + R⁻¹.toEuclideanLin (rosenbrockMin d)) :=
  isMinOn_benchmarkPullback hRdet xOpt (isMinOn_rosenbrockFun d)

/-- Counterexample to the mixed-variable Rosenbrock display (`100 (z_{i+1} - x_i^2)^2 +
(x_i - 1)^2` with `z = R (x - xOpt)`): for `d = 3`, identity rotation `R = 1`, and
`xOpt = rosenbrockMin 3`, the mixed expression is strictly positive for every `x` (attaining `200`
at `xOpt`) and thus cannot have global minimum `0`, whereas `rosenbrockFun 3 (rosenbrockMin 3) = 0`.
-/
theorem rosenbrock_mixed_var_counterexample :
    let R : Matrix (Fin 3) (Fin 3) ℝ := 1
    let xOpt : EuclideanSpace ℝ (Fin 3) := rosenbrockMin 3
    let mixed : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      ∑ i : Fin (3 - 1),
        (100 * ((R.toEuclideanLin (x - xOpt)) ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ ^ 2) ^ 2 +
         (x ⟨i.1, by omega⟩ - 1) ^ 2)
    R.det = 1 ∧ R.transpose * R = 1 ∧
      mixed xOpt = 200 ∧ (∀ x, 0 < mixed x) ∧ rosenbrockFun 3 (rosenbrockMin 3) = 0 := by
  intro R xOpt mixed
  refine ⟨by simp [R], by simp [R], ?_, ?_, rosenbrockFun_rosenbrockMin 3⟩
  · dsimp only [mixed, R, xOpt]
    rw [Fin.sum_univ_two]
    simp only [sub_self, map_zero, PiLp.zero_apply, zero_sub, rosenbrockMin_apply, one_pow,
      neg_sq, mul_one]
    norm_num
  · intro x
    dsimp only [mixed, R, xOpt]
    have hlin : (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (x - rosenbrockMin 3) =
        x - rosenbrockMin 3 := by simp
    rw [Fin.sum_univ_two, hlin]
    simp only [PiLp.sub_apply, rosenbrockMin_apply, Fin.isValue]
    have h0 : 0 ≤ 100 * ((x 1 - 1) - x 0 ^ 2) ^ 2 := by positivity
    have h1 : 0 ≤ (x 0 - 1) ^ 2 := by positivity
    have h2 : 0 ≤ 100 * ((x 2 - 1) - x 1 ^ 2) ^ 2 := by positivity
    have h3 : 0 ≤ (x 1 - 1) ^ 2 := by positivity
    by_contra hle
    push Not at hle
    change 100 * ((x 1 - 1) - x 0 ^ 2) ^ 2 + (x 0 - 1) ^ 2 +
      (100 * ((x 2 - 1) - x 1 ^ 2) ^ 2 + (x 1 - 1) ^ 2) ≤ 0 at hle
    have hx0 : x 0 = 1 := by nlinarith
    have hx1 : x 1 = 1 := by nlinarith
    rw [hx0, hx1] at hle
    nlinarith

end BenchmarkFunctions

end Papers.arxiv_2411_11747

end
