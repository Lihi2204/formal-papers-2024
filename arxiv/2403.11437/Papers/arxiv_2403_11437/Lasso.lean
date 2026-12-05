module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, and Zaiwen Wen, "Formalization of
Complexity Analysis of the First-order Algorithms for Convex Optimization", arXiv:2403.11437,
https://arxiv.org/abs/2403.11437v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2403_11437/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2403_11437.ProximalNesterov

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2403_11437.ConvexSmooth

/-!
# Composite Lasso Optimization via Proximal Gradient Descent

Application of the composite proximal gradient method (`ISTA`) to the regularized least-squares
Lasso problem `min_{x ∈ ℝ^n} (1 / 2) ‖A x - b‖₂² + μ ‖x‖₁` on `EuclideanSpace ℝ (Fin n)`,
adapting Section 8.5 of Li, Wang, He, Wu, Xu, and Wen (`arXiv:2403.11437v1`):

1. **Euclidean `\ell_1` norm and coordinatewise soft-thresholding**:
   `Papers.arxiv_2403_11437.l1Norm`, `Papers.arxiv_2403_11437.softThreshold`,
   `Papers.arxiv_2403_11437.softThresholdVec`, convexity and continuity of `l1Norm`, scalar
   soft-thresholding optimality `Papers.arxiv_2403_11437.softThreshold_isMinOn`, and proximal
   step characterization `Papers.arxiv_2403_11437.proxProp_smul_l1Norm_softThresholdVec`.
2. **Smooth least-squares term and operator-norm Lipschitz constant**:
   `Papers.arxiv_2403_11437.lassoSmoothObj`, `Papers.arxiv_2403_11437.lassoSmoothGrad`,
   `Papers.arxiv_2403_11437.lassoLipschitzConst`, strict positivity
   `Papers.arxiv_2403_11437.lassoLipschitzConst_pos` for `A ≠ 0`, exact gradient
   `Papers.arxiv_2403_11437.hasGradientAt_lassoSmoothObj`, convexity
   `Papers.arxiv_2403_11437.convexOn_univ_lassoSmoothObj`, and gradient Lipschitz continuity
   `Papers.arxiv_2403_11437.lipschitzWith_lassoSmoothGrad`.
3. **Lasso proximal gradient algorithm, instance bridge, and `O(1 / k)` convergence**:
   `Papers.arxiv_2403_11437.LassoProx`, `Papers.arxiv_2403_11437.lassoProxOfMinimizer`,
   `Papers.arxiv_2403_11437.instProximalGradientMethodOfLassoProx`,
   `Papers.arxiv_2403_11437.lasso_converge`, and `Papers.arxiv_2403_11437.lasso_converge_succ`.
4. **Concrete witnesses and `k = 0` boundary counterexample**:
   `Papers.arxiv_2403_11437.lasso_fin2_witness` on `EuclideanSpace ℝ (Fin 2)` and
   `Papers.arxiv_2403_11437.erratum_lasso_converge_zero_counterexample` on
   `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `Papers.arxiv_2403_11437.l1Norm`, `Papers.arxiv_2403_11437.softThreshold`,
  `Papers.arxiv_2403_11437.softThresholdVec`,
  `Papers.arxiv_2403_11437.proxProp_smul_l1Norm_softThresholdVec`: `\ell_1` norm and proximal
  soft-thresholding operator on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2403_11437.lassoSmoothObj`, `Papers.arxiv_2403_11437.lassoSmoothGrad`,
  `Papers.arxiv_2403_11437.lassoLipschitzConst`,
  `Papers.arxiv_2403_11437.lassoLipschitzConst_pos`,
  `Papers.arxiv_2403_11437.hasGradientAt_lassoSmoothObj`,
  `Papers.arxiv_2403_11437.convexOn_univ_lassoSmoothObj`,
  `Papers.arxiv_2403_11437.lipschitzWith_lassoSmoothGrad`: smooth quadratic least-squares
  component, gradient `Aᵀ *ᵥ (A *ᵥ x - b)`, and spectral Lipschitz modulus `‖Aᵀ * A‖₊`.
* `Papers.arxiv_2403_11437.LassoProx`, `Papers.arxiv_2403_11437.lassoProxOfMinimizer`,
  `Papers.arxiv_2403_11437.instProximalGradientMethodOfLassoProx`,
  `Papers.arxiv_2403_11437.lasso_converge`, `Papers.arxiv_2403_11437.lasso_converge_succ`:
  Lasso proximal gradient typeclass, canonical rollout constructor, `ProximalGradientMethod`
  instance, and `O(1 / k)` convergence bounds.
* `Papers.arxiv_2403_11437.lasso_fin2_witness`,
  `Papers.arxiv_2403_11437.erratum_lasso_converge_zero_counterexample`: non-degenerate 2D Lasso
  instance verification and `k = 0` counterexample.

## Source correspondence

From `sn-article.tex` (`arXiv:2403.11437v1`), Section 8.5 (`Application: Convergence Rate for
Lasso Problem`, lines 851–883):

* Lasso class `LASSO_prox` (lines 858–870): `Papers.arxiv_2403_11437.LassoProx` and
  `Papers.arxiv_2403_11437.lassoProxOfMinimizer`.
* `ProximalGradientMethod` instance (lines 874–875):
  `Papers.arxiv_2403_11437.instProximalGradientMethodOfLassoProx`.
* Convergence theorem `LASSO_converge` (lines 879–880):
  `Papers.arxiv_2403_11437.lasso_converge` (`k : ℕ+`) and
  `Papers.arxiv_2403_11437.lasso_converge_succ` (`k : ℕ` at `k + 1`).

## Formalization Notes

* **Class identifier mismatch `LASSO_prox` vs `LASSO` (Section 8.5, lines 858, 874, 879):** the
  class is declared as `LASSO_prox` on line 858 and referenced as `LASSO` on lines 874 and 879;
  both the instance and convergence theorem here take `Papers.arxiv_2403_11437.LassoProx`.
* **Iteration index domain `∀ k` (`k : ℕ`) at `k = 0` in `LASSO_converge` (Section 8.5, line
  880):** quantifying over all `k : ℕ` evaluates the right-hand side `alg.L / (2 * k) *
  ‖x₀ - alg.xm‖ ^ 2` at `k = 0` to `0` (via division by zero), asserting `(f + h)(x₀) ≤
  (f + h)(xm)` even when `x₀` is not a global minimizer.
  `Papers.arxiv_2403_11437.erratum_lasso_converge_zero_counterexample` exhibits a 1D Lasso
  instance (`A = [[1]]`, `b = (2)`, `μ = 1`, `x₀ = (0)`, `xm = (1)`) where the bound fails at
  `k = 0` (`1 ≤ 0`), whereas `Papers.arxiv_2403_11437.lasso_converge` holds for every positive
  iteration index `k : ℕ+`.
-/

@[expose] public section

namespace Papers.arxiv_2403_11437

open Matrix Set
open scoped InnerProductSpace NNReal

/-! ### Euclidean `\ell_1` norm and coordinatewise soft-thresholding -/

section L1AndSoftThreshold

/-- Coordinatewise `\ell_1` norm `‖x‖₁ = ∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)`. -/
def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Unfolding definition of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ i : Fin n, |x i| := rfl

/-- Evaluation of `l1Norm` as a finite sum of coordinate absolute values. -/
@[simp, grind =]
theorem l1Norm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ i : Fin n, |x i| := rfl

/-- `l1Norm` vanishes at `0`. -/
theorem l1Norm_zero {n : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l1Norm]

/-- `l1Norm` is nonnegative everywhere. -/
theorem l1Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `\ell_1` norm is convex on `Set.univ` in `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_univ_l1Norm (n : ℕ) :
    ConvexOn ℝ Set.univ (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Norm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ (abs_add_le (a * x i) (b * y i)).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The `\ell_1` norm is continuous on `Set.univ` in `EuclideanSpace ℝ (Fin n)`. -/
theorem continuousOn_univ_l1Norm (n : ℕ) :
    ContinuousOn (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) Set.univ := by
  refine Continuous.continuousOn ?_
  unfold l1Norm
  fun_prop

/-- Scalar soft-thresholding operator `y ↦ Real.sign y * max (|y| - τ) 0`. -/
noncomputable def softThreshold (τ y : ℝ) : ℝ :=
  Real.sign y * max (|y| - τ) 0

/-- Unfolding definition of `softThreshold`. -/
theorem softThreshold_def (τ y : ℝ) :
    softThreshold τ y = Real.sign y * max (|y| - τ) 0 := rfl

/-- Evaluation of `softThreshold`. -/
@[simp, grind =]
theorem softThreshold_apply (τ y : ℝ) :
    softThreshold τ y = Real.sign y * max (|y| - τ) 0 := rfl

/-- Scalar soft-thresholding optimality: for `0 ≤ τ` and `y : ℝ`, `softThreshold τ y` globally
minimizes `u ↦ τ * |u| + (u - y) ^ 2 / 2`. -/
theorem softThreshold_isMinOn {τ y : ℝ} (hτ : 0 ≤ τ) :
    IsMinOn (fun u : ℝ ↦ τ * |u| + (u - y) ^ 2 / 2) Set.univ (softThreshold τ y) := by
  rw [isMinOn_iff]
  intro u _
  by_cases hy_gt : τ < y
  · have hy_pos : 0 < y := lt_of_le_of_lt hτ hy_gt
    have hst : softThreshold τ y = y - τ := by
      rw [softThreshold_apply, Real.sign_of_pos hy_pos, abs_of_pos hy_pos,
        max_eq_left (sub_nonneg.mpr hy_gt.le), one_mul]
    rw [hst, abs_of_pos (sub_pos.mpr hy_gt)]
    have hu_le : u ≤ |u| := le_abs_self u
    have hmul : τ * u ≤ τ * |u| := mul_le_mul_of_nonneg_left hu_le hτ
    have hsq : 0 ≤ (u - (y - τ)) ^ 2 := sq_nonneg _
    linarith
  · by_cases hy_lt : y < -τ
    · have hy_neg : y < 0 := lt_of_lt_of_le hy_lt (neg_nonpos.mpr hτ)
      have hst : softThreshold τ y = y + τ := by
        rw [softThreshold_apply, Real.sign_of_neg hy_neg, abs_of_neg hy_neg,
          max_eq_left (by linarith), neg_one_mul]
        ring
      rw [hst, abs_of_neg (by linarith : y + τ < 0)]
      have hu_neg_le : -u ≤ |u| := neg_le_abs u
      have hmul : τ * (-u) ≤ τ * |u| := mul_le_mul_of_nonneg_left hu_neg_le hτ
      have hsq : 0 ≤ (u - (y + τ)) ^ 2 := sq_nonneg _
      linarith
    · have hy_le : y ≤ τ := not_lt.mp hy_gt
      have hy_ge : -τ ≤ y := not_lt.mp hy_lt
      have habs_le : |y| ≤ τ := abs_le.mpr ⟨hy_ge, hy_le⟩
      have hst : softThreshold τ y = 0 := by
        rw [softThreshold_apply, max_eq_right (sub_nonpos.mpr habs_le), mul_zero]
      rw [hst]
      have hyu_le : y * u ≤ τ * |u| := by
        calc
          y * u ≤ |y * u| := le_abs_self _
          _ = |y| * |u| := abs_mul y u
          _ ≤ τ * |u| := mul_le_mul_of_nonneg_right habs_le (abs_nonneg u)
      have hsq : 0 ≤ u ^ 2 := sq_nonneg u
      simp only [abs_zero, mul_zero, zero_sub, even_two, Even.neg_pow, zero_add]
      linarith

/-- Coordinatewise soft-thresholding operator on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def softThresholdVec {n : ℕ} (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ softThreshold τ (y i))

/-- Unfolding definition of `softThresholdVec`. -/
theorem softThresholdVec_def {n : ℕ} (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    softThresholdVec τ y = WithLp.toLp 2 (fun i ↦ softThreshold τ (y i)) := rfl

/-- Coordinate evaluation of `softThresholdVec`. -/
@[simp, grind =]
theorem softThresholdVec_apply {n : ℕ} (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    softThresholdVec τ y i = softThreshold τ (y i) := rfl

/-- Proximal characterization of `τ • l1Norm` on `EuclideanSpace ℝ (Fin n)`: for `0 ≤ τ`,
`softThresholdVec τ y` satisfies `proxProp (τ • l1Norm) y`. -/
theorem proxProp_smul_l1Norm_softThresholdVec {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (y : EuclideanSpace ℝ (Fin n)) :
    proxProp (τ • l1Norm) y (softThresholdVec τ y) := by
  rw [proxProp_iff, isMinOn_iff]
  intro u _
  simp only [Pi.smul_apply, smul_eq_mul, l1Norm_apply, Finset.mul_sum, PiLp.norm_sq_eq_of_L2,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := isMinOn_iff.mp (softThreshold_isMinOn (y := y i) hτ) (u i) trivial
  simpa only [softThresholdVec_apply] using hi

end L1AndSoftThreshold

/-! ### Smooth least-squares objective, gradient, and spectral Lipschitz modulus -/

section SmoothQuadratic

/-- Smooth least-squares data-fidelity term `f(x) = (1 / 2) ‖A *ᵥ x - b‖₂²` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lassoSmoothObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 2

/-- Unfolding definition of `lassoSmoothObj`. -/
theorem lassoSmoothObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lassoSmoothObj A b x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 2 := rfl

/-- Evaluation of `lassoSmoothObj`. -/
@[simp, grind =]
theorem lassoSmoothObj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lassoSmoothObj A b x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 2 := rfl

/-- Gradient map `f'(x) = Aᵀ *ᵥ (A *ᵥ x - b)` of `lassoSmoothObj A b` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lassoSmoothGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b))

/-- Unfolding definition of `lassoSmoothGrad`. -/
theorem lassoSmoothGrad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lassoSmoothGrad A b x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b)) := rfl

/-- Evaluation of `lassoSmoothGrad`. -/
@[simp, grind =]
theorem lassoSmoothGrad_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lassoSmoothGrad A b x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b)) := rfl

/-- Euclidean operator-norm Lipschitz constant `L = ‖Aᵀ * A‖₊` of `lassoSmoothGrad A b`. -/
noncomputable def lassoLipschitzConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0 :=
  ‖(Matrix.toEuclideanLin (Aᵀ * A)).toContinuousLinearMap‖₊

/-- Unfolding definition of `lassoLipschitzConst`. -/
theorem lassoLipschitzConst_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lassoLipschitzConst A = ‖(Matrix.toEuclideanLin (Aᵀ * A)).toContinuousLinearMap‖₊ := rfl

private lemma toEuclideanLin_apply_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  ext i
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hrepr : ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr x) = x.ofLp := rfl
  suffices ∑ j : Fin m, (A *ᵥ x.ofLp) j * (Pi.single j (1 : ℝ) : Fin m → ℝ) i = (A *ᵥ x.ofLp) i by
    simpa [Matrix.toLin_apply, EuclideanSpace.basisFun_apply, hrepr] using this
  rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [hj]), Pi.single_eq_same, mul_one]

/-- For every nonzero matrix `A ≠ 0`, `lassoLipschitzConst A` is strictly positive. -/
theorem lassoLipschitzConst_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    (0 : ℝ) < lassoLipschitzConst A := by
  have hex : ∃ i j, A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA
    ext i j
    exact hall i j
  obtain ⟨i, j, hij⟩ := hex
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (Aᵀ * A)).toContinuousLinearMap
  have hAe_ne : Matrix.toEuclideanLin A e ≠ 0 := by
    intro h0
    have hi : (Matrix.toEuclideanLin A e) i = 0 := by simp [h0]
    rw [toEuclideanLin_apply_eq] at hi
    have hmul : (A *ᵥ e.ofLp) i = A i j := by
      simp [e]
    rw [WithLp.ofLp_toLp, hmul] at hi
    exact hij hi
  have hinner : ⟪T e, e⟫_ℝ = ‖Matrix.toEuclideanLin A e‖ ^ 2 := by
    change ⟪Matrix.toEuclideanLin (Aᵀ * A) e, e⟫_ℝ = ‖Matrix.toEuclideanLin A e‖ ^ 2
    rw [toEuclideanLin_apply_eq, toEuclideanLin_apply_eq,
      EuclideanSpace.inner_eq_star_dotProduct, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hTe_ne : T e ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hinner
    have hnorm_pos : 0 < ‖Matrix.toEuclideanLin A e‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hAe_ne)
    linarith
  have hT_pos : 0 < ‖T‖ := by
    by_contra hle
    push Not at hle
    have hT0 : T = 0 := norm_le_zero_iff.mp hle
    exact hTe_ne (by simp [hT0])
  simpa [lassoLipschitzConst, T] using hT_pos

/-- Exact Hilbert-space gradient of `lassoSmoothObj A b`:
`HasGradientAt (lassoSmoothObj A b) (lassoSmoothGrad A b x) x` at every `x`. -/
theorem hasGradientAt_lassoSmoothObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (lassoSmoothObj A b) (lassoSmoothGrad A b x) x := by
  let TA : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  let bVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
  let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun z ↦ TA z - bVec
  have hr_eq : ∀ z : EuclideanSpace ℝ (Fin n), r z = WithLp.toLp 2 (A *ᵥ z.ofLp - b) := by
    intro z
    ext i
    simp [r, TA, bVec, toEuclideanLin_apply_eq]
  have hr_fd : HasFDerivAt r TA x := TA.hasFDerivAt.sub_const bVec
  have hsq_fd :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ (r x))) (r x) :=
    ((hasStrictFDerivAt_norm_sq (r x)).hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hcomp := hsq_fd.comp x hr_fd
  have hfn_eq :
      (fun w : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) ∘ r = lassoSmoothObj A b := by
    ext z
    simp [Function.comp_apply, lassoSmoothObj_apply, hr_eq z]
  rw [hfn_eq] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hinner_eq : ⟪r x, TA v⟫_ℝ = ⟪lassoSmoothGrad A b x, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      hr_eq x]
    simp only [star_trivial, TA, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_eq,
      lassoSmoothGrad_apply, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  linarith

/-- Global convexity of the least-squares term `lassoSmoothObj A b` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_univ_lassoSmoothObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (lassoSmoothObj A b) := by
  rw [convex_first_order_condition_iff convex_univ (fun z _ ↦ hasGradientAt_lassoSmoothObj A b z)]
  intro x _ y _
  have hid :
      (A *ᵥ y.ofLp - b) - (A *ᵥ x.ofLp - b) = A *ᵥ (y - x).ofLp := by
    rw [sub_sub_sub_cancel_right, ← Matrix.mulVec_sub]
    rfl
  have hnorm_id :
      ‖WithLp.toLp 2 (A *ᵥ y.ofLp - b)‖ ^ 2 =
        ‖WithLp.toLp 2 (A *ᵥ x.ofLp - b)‖ ^ 2 +
          2 * ⟪WithLp.toLp 2 (A *ᵥ x.ofLp - b), WithLp.toLp 2 (A *ᵥ (y - x).ofLp)⟫_ℝ +
          ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by
    have hvec :
        WithLp.toLp 2 (A *ᵥ y.ofLp - b) =
          WithLp.toLp 2 (A *ᵥ x.ofLp - b) + WithLp.toLp 2 (A *ᵥ (y - x).ofLp) := by
      ext i
      have hi := congr_fun hid i
      simp only [PiLp.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    rw [hvec, norm_add_sq_real]
  have hgrad_inner :
      ⟪lassoSmoothGrad A b x, y - x⟫_ℝ =
        ⟪WithLp.toLp 2 (A *ᵥ x.ofLp - b), WithLp.toLp 2 (A *ᵥ (y - x).ofLp)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, lassoSmoothGrad_apply, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hsq_nn : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := sq_nonneg _
  simp only [lassoSmoothObj_apply]
  linarith

/-- Global `lassoLipschitzConst A`-Lipschitz continuity of `lassoSmoothGrad A b`. -/
theorem lipschitzWith_lassoSmoothGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    LipschitzWith (lassoLipschitzConst A) (lassoSmoothGrad A b) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (Aᵀ * A)).toContinuousLinearMap
  have hdiff : ∀ x y : EuclideanSpace ℝ (Fin n),
      lassoSmoothGrad A b x - lassoSmoothGrad A b y = T (x - y) := by
    intro x y
    ext i
    have hvec :
        Aᵀ *ᵥ (A *ᵥ x.ofLp - b) - Aᵀ *ᵥ (A *ᵥ y.ofLp - b) =
          (Aᵀ * A) *ᵥ (x.ofLp - y.ofLp) := by
      rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_right, ← Matrix.mulVec_sub,
        Matrix.mulVec_mulVec]
    have hi := congr_fun hvec i
    simpa [T, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_eq,
      lassoSmoothGrad_apply] using hi
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, hdiff x y]
  exact T.le_opNorm (x - y)

end SmoothQuadratic

/-! ### Proximal gradient method for Lasso and `O(1 / k)` convergence -/

section LassoMethod

/-- Proximal gradient algorithm (`ISTA`) instantiated to the composite Lasso problem
`min_{x ∈ ℝ^n} (1 / 2) ‖A *ᵥ x - b‖₂² + μ ‖x‖₁` with step size `t = 1 / ‖Aᵀ * A‖₊` and
coordinatewise soft-thresholding updates. -/
class LassoProx (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ)
    (μpos : 0 < μ) (Ane0 : A ≠ 0) (x₀ : EuclideanSpace ℝ (Fin n)) where
  /-- Smooth quadratic least-squares objective component. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonsmooth `\ell_1` regularizer component. -/
  h : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Primal iterate sequence. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Forward gradient-step sequence `y_k = x_k - t • f'(x_k)`. -/
  y : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Gradient map of the smooth objective `f`. -/
  f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Initial iterate condition `x 0 = x₀`. -/
  ori : x 0 = x₀
  /-- Spectral Lipschitz constant `L = ‖Aᵀ * A‖₊`. -/
  L : ℝ≥0
  /-- Fixed step size `t = 1 / L`. -/
  t : ℝ
  /-- Designated global minimizer of `f + h`. -/
  xm : EuclideanSpace ℝ (Fin n)
  /-- Identification `f = lassoSmoothObj A b`. -/
  feq : f = lassoSmoothObj A b
  /-- Identification `f' = lassoSmoothGrad A b`. -/
  f'eq : f' = lassoSmoothGrad A b
  /-- Identification `h = fun z ↦ μ * l1Norm z`. -/
  heq : h = fun z ↦ μ * l1Norm z
  /-- Step-size equation `t = 1 / L`. -/
  teq : t = 1 / (L : ℝ)
  /-- Spectral Lipschitz constant equation `L = lassoLipschitzConst A`. -/
  Leq : L = lassoLipschitzConst A
  /-- Global optimality of `xm` for `f + h`. -/
  minphi : IsMinOn (f + h) Set.univ xm
  /-- Forward gradient step `y k = x k - t • f' (x k)`. -/
  update1 : ∀ k : ℕ, y k = x k - t • f' (x k)
  /-- Coordinatewise soft-thresholding proximal step
  `x (k + 1) = softThresholdVec (t * μ) (y k)`. -/
  update2 : ∀ k : ℕ, x (k + 1) = softThresholdVec (t * μ) (y k)

/-- Canonical `LassoProx` rollout constructed from any global minimizer `xm` of the Lasso
objective `lassoSmoothObj A b + fun z ↦ μ * l1Norm z`. -/
@[instance_reducible]
noncomputable def lassoProxOfMinimizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (μ : ℝ) (μpos : 0 < μ) (Ane0 : A ≠ 0) (x₀ xm : EuclideanSpace ℝ (Fin n))
    (minphi : IsMinOn (lassoSmoothObj A b + fun z ↦ μ * l1Norm z) Set.univ xm) :
    LassoProx m n A b μ μpos Ane0 x₀ :=
  let L : ℝ≥0 := lassoLipschitzConst A
  let t : ℝ := 1 / (L : ℝ)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
    Nat.rec x₀ fun _ xk ↦ softThresholdVec (t * μ) (xk - t • lassoSmoothGrad A b xk)
  { f := lassoSmoothObj A b
    h := fun z ↦ μ * l1Norm z
    x := xSeq
    y := fun k ↦ xSeq k - t • lassoSmoothGrad A b (xSeq k)
    f' := lassoSmoothGrad A b
    ori := rfl
    L := L
    t := t
    xm := xm
    feq := rfl
    f'eq := rfl
    heq := rfl
    teq := rfl
    Leq := rfl
    minphi := minphi
    update1 := fun _ ↦ rfl
    update2 := fun _ ↦ rfl }

/-- Every `LassoProx` configuration canonically instantiates `ProximalGradientMethod`. -/
instance instProximalGradientMethodOfLassoProx {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {μ : ℝ} {μpos : 0 < μ} {Ane0 : A ≠ 0} {x₀ : EuclideanSpace ℝ (Fin n)}
    [p : LassoProx m n A b μ μpos Ane0 x₀] :
    ProximalGradientMethod p.f p.h p.f' x₀ where
  xm := p.xm
  t := p.t
  x := p.x
  L := p.L
  fconv := p.feq ▸ convexOn_univ_lassoSmoothObj A b
  hconv := p.heq ▸ (convexOn_univ_l1Norm n).smul μpos.le
  h1 := p.feq ▸ p.f'eq ▸ hasGradientAt_lassoSmoothObj A b
  h2 := p.f'eq ▸ p.Leq ▸ lipschitzWith_lassoSmoothGrad A b
  h3 := p.heq ▸ continuousOn_const.mul (continuousOn_univ_l1Norm n)
  minphi := p.minphi
  tpos := p.teq ▸ one_div_pos.mpr (p.Leq ▸ lassoLipschitzConst_pos Ane0)
  step := p.teq ▸ le_rfl
  ori := p.ori
  hL := p.Leq ▸ lassoLipschitzConst_pos Ane0
  update k := by
    have hsmul : p.t • p.h = (p.t * μ) • l1Norm := by
      ext z
      rw [p.heq]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have ht_pos : 0 < p.t := p.teq ▸ one_div_pos.mpr (p.Leq ▸ lassoLipschitzConst_pos Ane0)
    rw [hsmul, p.update2 k, p.update1 k]
    exact proxProp_smul_l1Norm_softThresholdVec (mul_nonneg ht_pos.le μpos.le) _

/-- Sublinear `O(1 / k)` convergence rate of proximal gradient descent (`ISTA`) for the Lasso
problem: for every positive iteration index `k : ℕ+`,
`alg.f (alg.x k) + alg.h (alg.x k) - alg.f alg.xm - alg.h alg.xm ≤
  (alg.L : ℝ) / (2 * (k : ℝ)) * ‖x₀ - alg.xm‖ ^ 2`. -/
theorem lasso_converge {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {μ : ℝ}
    {μpos : 0 < μ} {Ane0 : A ≠ 0} {x₀ : EuclideanSpace ℝ (Fin n)}
    [alg : LassoProx m n A b μ μpos Ane0 x₀] (k : ℕ+) :
    alg.f (alg.x k) + alg.h (alg.x k) - alg.f alg.xm - alg.h alg.xm ≤
      (alg.L : ℝ) / (2 * (k : ℝ)) * ‖x₀ - alg.xm‖ ^ 2 := by
  have hpg :=
    proximal_gradient_method_converge (alg := instProximalGradientMethodOfLassoProx (p := alg)) k
  change alg.f (alg.x k) + alg.h (alg.x k) - alg.f alg.xm - alg.h alg.xm ≤
    1 / (2 * (k : ℝ) * alg.t) * ‖x₀ - alg.xm‖ ^ 2 at hpg
  have hL_pos : (0 : ℝ) < (alg.L : ℝ) := alg.Leq ▸ lassoLipschitzConst_pos Ane0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hcoef : 1 / (2 * (k : ℝ) * alg.t) = (alg.L : ℝ) / (2 * (k : ℝ)) := by
    rw [alg.teq]
    field_simp [hL_pos.ne', hk_pos.ne']
  rwa [hcoef] at hpg

/-- Natural-number `k + 1` formulation of `lasso_converge`. -/
theorem lasso_converge_succ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {μ : ℝ}
    {μpos : 0 < μ} {Ane0 : A ≠ 0} {x₀ : EuclideanSpace ℝ (Fin n)}
    [alg : LassoProx m n A b μ μpos Ane0 x₀] (k : ℕ) :
    alg.f (alg.x (k + 1)) + alg.h (alg.x (k + 1)) - alg.f alg.xm - alg.h alg.xm ≤
      (alg.L : ℝ) / (2 * ((k : ℝ) + 1)) * ‖x₀ - alg.xm‖ ^ 2 := by
  simpa [Nat.cast_add, Nat.cast_one] using
    lasso_converge (alg := alg) ⟨k + 1, Nat.succ_pos k⟩

end LassoMethod

/-! ### Concrete Lasso witnesses and `k = 0` boundary counterexample -/

section ConcreteLassoWitnesses

/-- Non-degenerate 2D Lasso witness with diagonal design matrix `A = diag(2, 1)`, response
`b = (4, 1)`, penalty `μ = 1`, initial iterate `x₀ = 0`, and unique global minimizer
`xm = (7 / 4, 0)`, witnessing `LassoProx` inhabitation and the `O(1 / k)` convergence rate. -/
theorem lasso_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let b : Fin 2 → ℝ := ![4, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let xm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 4, 0]
    ∃ (μpos : (0 : ℝ) < 1) (Ane0 : A ≠ 0) (alg : LassoProx 2 2 A b 1 μpos Ane0 x₀),
      alg.xm = xm ∧
      ∀ k : ℕ+,
        alg.f (alg.x k) + alg.h (alg.x k) - alg.f xm - alg.h xm ≤
          (alg.L : ℝ) / (2 * (k : ℝ)) * ‖x₀ - xm‖ ^ 2 := by
  intro A b x₀ xm
  have hμ : (0 : ℝ) < 1 := zero_lt_one
  have hA : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = 0 := by simp [h0]
    simp [A] at h00
  have hmin : IsMinOn (lassoSmoothObj A b + fun z ↦ (1 : ℝ) * l1Norm z) Set.univ xm := by
    rw [isMinOn_iff]
    intro z _
    simp only [Pi.add_apply, lassoSmoothObj_apply, l1Norm_apply, one_mul, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Pi.sub_apply, A, b,
      xm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 :
        (1 / 2 : ℝ) * ((2 * (7 / 4 : ℝ) + 0 * 0 - 4) ^ 2 + (0 * (7 / 4 : ℝ) + 1 * 0 - 1) ^ 2) +
          (|(7 / 4 : ℝ)| + |(0 : ℝ)|) = 19 / 8 := by norm_num
    have hz0 : 0 ≤ (z 0 - 7 / 4) ^ 2 := sq_nonneg _
    have hz1 : 0 ≤ (z 1) ^ 2 := sq_nonneg _
    have hz0_abs : z 0 ≤ |z 0| := le_abs_self (z 0)
    have hz1_abs : z 1 ≤ |z 1| := le_abs_self (z 1)
    linarith
  let alg := lassoProxOfMinimizer A b 1 hμ hA x₀ xm hmin
  refine ⟨hμ, hA, alg, rfl, fun k ↦ ?_⟩
  exact lasso_converge (alg := alg) k

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that the `k = 0` case of `LASSO_converge`
fails when `x₀` is not a global minimizer: for `A = [[1]]`, `b = (2)`, `μ = 1`, `x₀ = (0)`, and
`xm = (1)`, `(f + h)(x₀) - (f + h)(xm) = 1 > 0 = (alg.L : ℝ) / (2 * (0 : ℕ)) * ‖x₀ - xm‖ ^ 2`. -/
theorem erratum_lasso_converge_zero_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let b : Fin 1 → ℝ := ![2]
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let xm : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ∃ (μpos : (0 : ℝ) < 1) (Ane0 : A ≠ 0) (alg : LassoProx 1 1 A b 1 μpos Ane0 x₀),
      alg.xm = xm ∧
      ¬(alg.f (alg.x 0) + alg.h (alg.x 0) - alg.f alg.xm - alg.h alg.xm ≤
          (alg.L : ℝ) / (2 * ((0 : ℕ) : ℝ)) * ‖x₀ - alg.xm‖ ^ 2) := by
  intro A b x₀ xm
  have hμ : (0 : ℝ) < 1 := zero_lt_one
  have hA : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = 0 := by simp [h0]
    simp [A] at h00
  have hmin : IsMinOn (lassoSmoothObj A b + fun z ↦ (1 : ℝ) * l1Norm z) Set.univ xm := by
    rw [isMinOn_iff]
    intro z _
    simp only [Pi.add_apply, lassoSmoothObj_apply, l1Norm_apply, one_mul, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Pi.sub_apply, A, b,
      xm, Matrix.of_apply, Matrix.cons_val_fin_one]
    have hz1 : 0 ≤ (z 0 - 1) ^ 2 := sq_nonneg _
    have hz_abs : z 0 ≤ |z 0| := le_abs_self (z 0)
    norm_num at *
    linarith
  let alg := lassoProxOfMinimizer A b 1 hμ hA x₀ xm hmin
  refine ⟨hμ, hA, alg, rfl, ?_⟩
  rw [alg.ori]
  have hf0 : alg.f x₀ = 2 := by
    change lassoSmoothObj A b x₀ = 2
    simp only [lassoSmoothObj_apply, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_one, Matrix.mulVec, dotProduct, Pi.sub_apply, A, b, x₀, Matrix.of_apply,
      Matrix.cons_val_fin_one, PiLp.zero_apply]
    norm_num
  have hh0 : alg.h x₀ = 0 := by
    change (1 : ℝ) * l1Norm x₀ = 0
    simp [x₀]
  have hfxm : alg.f alg.xm = 1 / 2 := by
    change lassoSmoothObj A b xm = 1 / 2
    simp only [lassoSmoothObj_apply, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_one, Matrix.mulVec, dotProduct, Pi.sub_apply, A, b, xm, Matrix.of_apply,
      Matrix.cons_val_fin_one]
    norm_num
  have hhxm : alg.h alg.xm = 1 := by
    change (1 : ℝ) * l1Norm xm = 1
    simp only [l1Norm_apply, Fin.sum_univ_one, xm, Matrix.cons_val_fin_one, one_mul]
    norm_num
  rw [hf0, hh0, hfxm, hhxm]
  simp only [Nat.cast_zero, mul_zero, div_zero, zero_mul]
  norm_num

end ConcreteLassoWitnesses

end Papers.arxiv_2403_11437
