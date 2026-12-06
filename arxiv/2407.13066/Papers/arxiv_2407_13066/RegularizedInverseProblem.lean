module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeram Venkat, Milinda Fernando, Stefan
   Henneking, Omar Ghattas, "Fast and Scalable FFT-Based GPU-Accelerated Algorithms for
   Block-Triangular Toeplitz Matrices with Application to Linear Inverse Problems Governed by
   Autonomous Dynamical Systems", arXiv:2407.13066, https://arxiv.org/abs/2407.13066, DOI:
   https://doi.org/10.1137/24m1683172. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import PaperLib.Analysis.Matrix.WeightedNorm

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Regularized Linear Inverse Problem, Hessian Normal Equations, and Effective Rank

Formalization of the Tikhonov-regularized linear inverse problem, its Hessian normal equations,
variational optimality equivalence, Hilbert-space reduction, preconditioned data-misfit Hessian
effective-rank bound, and matrix-free forward-adjoint action from Section 2.2 of Sreeram Venkat,
Milinda Fernando, Stefan Henneking, and Omar Ghattas, *Fast And Scalable FFT-Based GPU-Accelerated
Algorithms for Block-Triangular Toeplitz Matrices With Application to Linear Inverse Problems
Governed by Autonomous Dynamical Systems* (`background.tex`,
lines 139–174).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_13066`:
- **Regularized misfit functional & Hessian**:
  `regMisfitFunctional`, `regMisfitFunctional_def`, `regMisfitFunctional_zero_param`,
  `regMisfitFunctional_zero`, `regMisfitFunctional_eq_of_posSemidef`,
  `regMisfitFunctional_nonneg`, `regHessian`, `regHessian_def`, `regHessian_apply`,
  `regHessian_zero_param`, `regHessian_isSymm`, `regHessian_isHermitian`,
  `regHessian_isSymm_of_posDef`, `regHessian_posSemidef`, `regHessian_posDef`,
  `isUnit_regHessian`, `det_regHessian_pos`.
- **Normal equations, closed-form minimizer & variational optimality**:
  `regNormalRHS`, `regNormalRHS_def`, `regNormalRHS_apply`, `regMinimizer`, `regMinimizer_def`,
  `regMinimizer_ofLp`, `regMinimizer_apply`, `regHessian_mulVec_regMinimizer`,
  `regHessian_mulVec_eq_iff`, `regMisfitFunctional_sub_eq_of_posSemidef`,
  `regMisfitFunctional_sub_of_posSemidef`, `regMisfitFunctional_sub`,
  `regMisfitFunctional_sub_regMinimizer`, `regMisfitFunctional_le_iff_normalEq`,
  `regMisfitFunctional_le_iff_eq_regMinimizer`, `isLeast_regMisfitFunctional`,
  `regMisfitFunctional_lt_of_ne_regMinimizer`, `existsUnique_minimizer_regMisfitFunctional`.
- **Hilbert-space `ContinuousLinearMap.tikhonovMinimizer` bridge**:
  `regMisfitFunctional_eq_tikhonovFunctional`, `toEuclideanLin_regMinimizer_eq_tikhonovMinimizer`,
  `exists_gramFactor_regMisfitFunctional_eq_tikhonov`.
- **Preconditioned data-misfit Hessian & effective rank bound**:
  `precondMisfitHessian`, `precondMisfitHessian_def`, `precondMisfitHessian_zero_param`,
  `precondMisfitHessian_zero_op`, `precondMisfitHessian_apply`, `inv_smul_mul_regHessian`,
  `inv_smul_mul_regHessian_toEuclideanCLM`, `isCompactOperator_precondMisfitHessian`,
  `rank_transpose_mul_self_le`, `rank_precondMisfitHessian_eq`, `rank_precondMisfitHessian_le`,
  `rank_sub_one_inv_smul_mul_regHessian_le`, `rank_precondMisfitHessian_prod_le`,
  `rank_transpose_mul_self_prod_le`.
- **Matrix-free forward-adjoint action**:
  `regHessian_mulVec`, `regHessian_mulVec_eq_adjoint_add`, `regHessian_mulVec_eq_clm_adjoint_add`,
  `inner_regHessian_toEuclideanLin`.
- **Concrete data-sparse & sharpness witnesses**:
  `dataSparseWitness_regMinimizer_finTwo`, `regHessian_not_isUnit_zero_param_witness`,
  `regHessian_not_isUnit_not_posDef_witness`.

## Source correspondence

From `background.tex`, Section 2.2 (`lines 139–174`):
- `eq:ObjectiveFunctional` (`lines 141–145`):
  `regMisfitFunctional`, `regMisfitFunctional_nonneg`.
- `eq:LinearInverseProblem` (`lines 150–155`):
  `regHessian`, `regNormalRHS`, `regMinimizer`, `regHessian_posDef`, `isUnit_regHessian`,
  `regHessian_mulVec_regMinimizer`, `regMisfitFunctional_sub`,
  `regMisfitFunctional_le_iff_normalEq`, `regMisfitFunctional_le_iff_eq_regMinimizer`,
  `isLeast_regMisfitFunctional`, `existsUnique_minimizer_regMisfitFunctional`,
  `regMisfitFunctional_eq_tikhonovFunctional`, `toEuclideanLin_regMinimizer_eq_tikhonovMinimizer`.
- Preconditioned Hessian, compact perturbation of the identity & effective rank bound
  (`lines 157–162, 172 fn4`):
  `precondMisfitHessian`, `inv_smul_mul_regHessian`, `inv_smul_mul_regHessian_toEuclideanCLM`,
  `isCompactOperator_precondMisfitHessian`, `rank_transpose_mul_self_le`,
  `rank_precondMisfitHessian_le`, `rank_sub_one_inv_smul_mul_regHessian_le`,
  `rank_precondMisfitHessian_prod_le`.
- Matrix-free forward-adjoint action (`lines 163–170`):
  `regHessian_mulVec`, `regHessian_mulVec_eq_adjoint_add`, `regHessian_mulVec_eq_clm_adjoint_add`,
  `inner_regHessian_toEuclideanLin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_13066

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Regularized Misfit Functional and Regularized Hessian -/

section ObjectiveAndHessian

variable {δ μ : Type*}

/-- Tikhonov-regularized least-squares misfit functional
`m ↦ (1 / 2) * ‖F m - d_obs‖² + (α / 2) * ‖m‖_R²` on `EuclideanSpace ℝ μ`. -/
@[expose]
noncomputable def regMisfitFunctional [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) (α : ℝ)
    (m : EuclideanSpace ℝ μ) : ℝ :=
  (1 / 2 : ℝ) * ‖F.toEuclideanLin m - dObs‖ ^ 2 + (α / 2) * Matrix.weightedNorm R m ^ 2

/-- Definitional formula for `regMisfitFunctional`. -/
theorem regMisfitFunctional_def [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) (α : ℝ)
    (m : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R α m =
      (1 / 2 : ℝ) * ‖F.toEuclideanLin m - dObs‖ ^ 2 + (α / 2) * Matrix.weightedNorm R m ^ 2 :=
  rfl

@[simp, grind =]
theorem regMisfitFunctional_zero_param [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ)
    (m : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R 0 m = (1 / 2 : ℝ) * ‖F.toEuclideanLin m - dObs‖ ^ 2 := by
  simp [regMisfitFunctional_def]

@[simp, grind =]
theorem regMisfitFunctional_zero [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) :
    regMisfitFunctional F 0 R α 0 = 0 := by
  simp [regMisfitFunctional_def]

/-- When `R` is positive semidefinite, the regularization term in `regMisfitFunctional`
equals `(α / 2) * ⟪m, R m⟫_ℝ`. -/
theorem regMisfitFunctional_eq_of_posSemidef [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosSemidef)
    (α : ℝ) (m : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R α m =
      (1 / 2 : ℝ) * ‖F.toEuclideanLin m - dObs‖ ^ 2 + (α / 2) * ⟪m, R.toEuclideanLin m⟫_ℝ := by
  rw [regMisfitFunctional_def, weightedNorm_sq_of_posSemidef hR]

/-- For every nonnegative regularization weight `0 ≤ α`, `regMisfitFunctional` is
nonnegative everywhere. -/
theorem regMisfitFunctional_nonneg [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) {α : ℝ} (hα : 0 ≤ α)
    (m : EuclideanSpace ℝ μ) :
    0 ≤ regMisfitFunctional F dObs R α m := by
  rw [regMisfitFunctional_def]
  positivity

/-- Regularized Gauss-Newton Hessian `Fᵀ * F + α • R` associated to the quadratic misfit
functional. -/
@[expose]
def regHessian [Fintype δ] (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) : Matrix μ μ ℝ :=
  Fᵀ * F + α • R

/-- Definitional formula for `regHessian`. -/
theorem regHessian_def [Fintype δ] (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) :
    regHessian F R α = Fᵀ * F + α • R :=
  rfl

@[simp, grind =]
theorem regHessian_apply [Fintype δ] (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) (i j : μ) :
    regHessian F R α i j = (∑ k : δ, F k i * F k j) + α * R i j := by
  simp [regHessian_def, Matrix.mul_apply]

@[simp, grind =]
theorem regHessian_zero_param [Fintype δ] (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) :
    regHessian F R 0 = Fᵀ * F := by
  simp [regHessian_def]

/-- Symmetry of `regHessian` whenever the regularization matrix `R` is symmetric. -/
theorem regHessian_isSymm [Fintype δ] (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ}
    (hR : R.IsSymm) (α : ℝ) : (regHessian F R α).IsSymm := by
  rw [Matrix.IsSymm, regHessian_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq]

/-- Self-adjointness of `regHessian` whenever `R` is Hermitian. -/
theorem regHessian_isHermitian [Fintype δ] (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ}
    (hR : R.IsHermitian) (α : ℝ) : (regHessian F R α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (regHessian_isSymm F (Matrix.isHermitian_iff_isSymm.mp hR) α)

/-- Symmetry of `regHessian` for any positive-definite regularization matrix `R`. -/
theorem regHessian_isSymm_of_posDef [Fintype δ] (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ}
    (hR : R.PosDef) (α : ℝ) : (regHessian F R α).IsSymm :=
  regHessian_isSymm F (Matrix.isHermitian_iff_isSymm.mp hR.isHermitian) α

/-- Positive semidefiniteness of `regHessian` when `R` is positive semidefinite and
`0 ≤ α`. -/
theorem regHessian_posSemidef [Fintype δ] (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ}
    (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α) : (regHessian F R α).PosSemidef := by
  rw [regHessian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial F]
  exact (Matrix.posSemidef_conjTranspose_mul_self F).add (hR.smul hα)

/-- Positive definiteness of `regHessian` when `R` is positive definite and `0 < α`. -/
theorem regHessian_posDef [Fintype δ] (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ}
    (hR : R.PosDef) {α : ℝ} (hα : 0 < α) : (regHessian F R α).PosDef := by
  rw [regHessian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial F]
  exact (hR.smul hα).posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self F)

/-- Invertibility of `regHessian` when `R` is positive definite and `0 < α`. -/
theorem isUnit_regHessian [Fintype δ] [Fintype μ] [DecidableEq μ] (F : Matrix δ μ ℝ)
    {R : Matrix μ μ ℝ} (hR : R.PosDef) {α : ℝ} (hα : 0 < α) :
    IsUnit (regHessian F R α) :=
  (regHessian_posDef F hR hα).isUnit

/-- Strict positivity of the determinant of `regHessian` when `R` is positive definite and
`0 < α`. -/
theorem det_regHessian_pos [Fintype δ] [Fintype μ] [DecidableEq μ] (F : Matrix δ μ ℝ)
    {R : Matrix μ μ ℝ} (hR : R.PosDef) {α : ℝ} (hα : 0 < α) :
    0 < (regHessian F R α).det :=
  (regHessian_posDef F hR hα).det_pos

end ObjectiveAndHessian

/-! ### 2. Normal Equations, Closed-Form Minimizer, and Variational Optimality -/

section NormalEquations

variable {δ μ : Type*}

/-- Normal-equation right-hand side `Fᵀ *ᵥ dObs.ofLp` for the regularized linear inverse
problem. -/
@[expose]
def regNormalRHS [Fintype δ] (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) : μ → ℝ :=
  Fᵀ *ᵥ dObs.ofLp

/-- Definitional formula for `regNormalRHS`. -/
theorem regNormalRHS_def [Fintype δ] (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) :
    regNormalRHS F dObs = Fᵀ *ᵥ dObs.ofLp :=
  rfl

@[simp, grind =]
theorem regNormalRHS_apply [Fintype δ] (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (i : μ) :
    regNormalRHS F dObs i = ∑ j : δ, F j i * dObs j := by
  simp [regNormalRHS_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem regNormalRHS_zero [Fintype δ] (F : Matrix δ μ ℝ) :
    regNormalRHS F 0 = 0 := by
  simp [regNormalRHS_def]

/-- Closed-form regularized inverse solution `(Fᵀ * F + α • R)⁻¹ (Fᵀ d_obs)` in
`EuclideanSpace ℝ μ`. -/
@[expose]
noncomputable def regMinimizer [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) (α : ℝ) :
    EuclideanSpace ℝ μ :=
  WithLp.toLp 2 ((regHessian F R α)⁻¹ *ᵥ (Fᵀ *ᵥ dObs.ofLp))

/-- Definitional formula for `regMinimizer`. -/
theorem regMinimizer_def [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) (α : ℝ) :
    regMinimizer F dObs R α = WithLp.toLp 2 ((regHessian F R α)⁻¹ *ᵥ (Fᵀ *ᵥ dObs.ofLp)) :=
  rfl

@[simp, grind =]
theorem regMinimizer_ofLp [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) (α : ℝ) :
    (regMinimizer F dObs R α).ofLp = (regHessian F R α)⁻¹ *ᵥ (Fᵀ *ᵥ dObs.ofLp) :=
  rfl

/-- Evaluation of `regMinimizer` at an index `i`. -/
theorem regMinimizer_apply [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) (α : ℝ) (i : μ) :
    regMinimizer F dObs R α i = ((regHessian F R α)⁻¹ *ᵥ (Fᵀ *ᵥ dObs.ofLp)) i :=
  rfl

@[simp, grind =]
theorem regMinimizer_zero [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) :
    regMinimizer F 0 R α = 0 := by
  ext i
  simp [regMinimizer_apply]

/-- For `R.PosDef` and `0 < α`, `regMinimizer` solves the regularized Hessian normal
equation `(Fᵀ * F + α • R) *ᵥ mStar = Fᵀ *ᵥ dObs`. -/
theorem regHessian_mulVec_regMinimizer [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) :
    regHessian F R α *ᵥ (regMinimizer F dObs R α).ofLp = Fᵀ *ᵥ dObs.ofLp := by
  have hdet : IsUnit (regHessian F R α).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_regHessian F hR hα)
  rw [regMinimizer_ofLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness of normal-equation solutions: for `R.PosDef` and `0 < α`, `u` satisfies
`regHessian F R α *ᵥ u.ofLp = Fᵀ *ᵥ dObs.ofLp` if and only if `u = regMinimizer F dObs R α`. -/
theorem regHessian_mulVec_eq_iff [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) (u : EuclideanSpace ℝ μ) :
    regHessian F R α *ᵥ u.ofLp = Fᵀ *ᵥ dObs.ofLp ↔ u = regMinimizer F dObs R α := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ regHessian_mulVec_regMinimizer F dObs hR hα⟩
  have hdet : IsUnit (regHessian F R α).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_regHessian F hR hα)
  apply (WithLp.ofLp_injective 2)
  calc u.ofLp = (1 : Matrix μ μ ℝ) *ᵥ u.ofLp := (Matrix.one_mulVec u.ofLp).symm
    _ = ((regHessian F R α)⁻¹ * regHessian F R α) *ᵥ u.ofLp := by
      rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (regHessian F R α)⁻¹ *ᵥ (regHessian F R α *ᵥ u.ofLp) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = (regMinimizer F dObs R α).ofLp := by rw [hu, regMinimizer_ofLp]

private lemma inner_toEuclideanLin_eq_dotProduct_rect [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (x : EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ μ) :
    ⟪x, F.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ F *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm (x i), show (F.toEuclideanLin y) i = ∑ j, F i j * y j by rfl]

private lemma inner_R_toEuclideanLin_eq_dotProduct [Fintype μ] [DecidableEq μ]
    (R : Matrix μ μ ℝ) (x y : EuclideanSpace ℝ μ) :
    ⟪x, R.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ R *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm (x i), show (R.toEuclideanLin y) i = ∑ j, R i j * y j by rfl]

private lemma regMisfitFunctional_cross_dotProduct [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) (R : Matrix μ μ ℝ) (α : ℝ)
    (mStar Δ : EuclideanSpace ℝ μ) :
    ⟪F.toEuclideanLin mStar - dObs, F.toEuclideanLin Δ⟫_ℝ + α * ⟪R.toEuclideanLin mStar, Δ⟫_ℝ =
      (regHessian F R α *ᵥ mStar.ofLp - Fᵀ *ᵥ dObs.ofLp) ⬝ᵥ Δ.ofLp := by
  rw [inner_toEuclideanLin_eq_dotProduct_rect, real_inner_comm,
    inner_R_toEuclideanLin_eq_dotProduct, regHessian_def, Matrix.add_mulVec,
    Matrix.smul_mulVec]
  have hF1 : (F.toEuclideanLin mStar - dObs).ofLp ⬝ᵥ (F *ᵥ Δ.ofLp) =
      (Fᵀ *ᵥ (F *ᵥ mStar.ofLp - dObs.ofLp)) ⬝ᵥ Δ.ofLp := by
    change (F *ᵥ mStar.ofLp - dObs.ofLp) ⬝ᵥ (F *ᵥ Δ.ofLp) = _
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hF1, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm Δ.ofLp (R *ᵥ mStar.ofLp)]
  ring

/-- Exact completing-the-square identity for `regMisfitFunctional` around any base point
`mStar` when `R` is positive semidefinite. -/
theorem regMisfitFunctional_sub_eq_of_posSemidef [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosSemidef)
    (α : ℝ) (m mStar : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R α m - regMisfitFunctional F dObs R α mStar =
      (regHessian F R α *ᵥ mStar.ofLp - Fᵀ *ᵥ dObs.ofLp) ⬝ᵥ (m.ofLp - mStar.ofLp) +
        (1 / 2 : ℝ) * ‖F.toEuclideanLin (m - mStar)‖ ^ 2 +
        (α / 2) * Matrix.weightedNorm R (m - mStar) ^ 2 := by
  set Δ : EuclideanSpace ℝ μ := m - mStar
  have hm_eq : m = mStar + Δ := (add_sub_cancel mStar m).symm
  have hm_ofLp : m.ofLp - mStar.ofLp = Δ.ofLp := rfl
  have hdata : ‖F.toEuclideanLin m - dObs‖ ^ 2 - ‖F.toEuclideanLin mStar - dObs‖ ^ 2 =
      2 * ⟪F.toEuclideanLin mStar - dObs, F.toEuclideanLin Δ⟫_ℝ + ‖F.toEuclideanLin Δ‖ ^ 2 := by
    have hsplit : F.toEuclideanLin m - dObs =
        (F.toEuclideanLin mStar - dObs) + F.toEuclideanLin Δ := by
      rw [hm_eq, map_add]
      abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hsymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hreg : Matrix.weightedNorm R m ^ 2 - Matrix.weightedNorm R mStar ^ 2 =
      2 * ⟪R.toEuclideanLin mStar, Δ⟫_ℝ + Matrix.weightedNorm R Δ ^ 2 := by
    rw [weightedNorm_sq_of_posSemidef hR, weightedNorm_sq_of_posSemidef hR,
      weightedNorm_sq_of_posSemidef hR, hm_eq, map_add, inner_add_left, inner_add_right,
      inner_add_right]
    have hcomm : ⟪mStar, R.toEuclideanLin Δ⟫_ℝ = ⟪Δ, R.toEuclideanLin mStar⟫_ℝ :=
      inner_toEuclideanLin_comm_of_isSymm hsymm mStar Δ
    have hcomm2 : ⟪Δ, R.toEuclideanLin mStar⟫_ℝ = ⟪R.toEuclideanLin mStar, Δ⟫_ℝ :=
      real_inner_comm _ _
    linarith
  have hcross := regMisfitFunctional_cross_dotProduct F dObs R α mStar Δ
  rw [regMisfitFunctional_def, regMisfitFunctional_def, hm_ofLp]
  linear_combination (1 / 2 : ℝ) * hdata + (α / 2) * hreg + hcross

/-- Exact quadratic excess identity around any normal-equation solution `mStar` for positive
semidefinite `R`. -/
theorem regMisfitFunctional_sub_of_posSemidef [Fintype δ] [Fintype μ] [DecidableEq μ]
    {F : Matrix δ μ ℝ} {dObs : EuclideanSpace ℝ δ} {R : Matrix μ μ ℝ} (hR : R.PosSemidef)
    {α : ℝ} {mStar : EuclideanSpace ℝ μ}
    (hm : regHessian F R α *ᵥ mStar.ofLp = Fᵀ *ᵥ dObs.ofLp) (m : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R α m - regMisfitFunctional F dObs R α mStar =
      (1 / 2 : ℝ) * ‖F.toEuclideanLin (m - mStar)‖ ^ 2 +
        (α / 2) * Matrix.weightedNorm R (m - mStar) ^ 2 := by
  rw [regMisfitFunctional_sub_eq_of_posSemidef F dObs hR α m mStar, hm, sub_self,
    zero_dotProduct, zero_add]

/-- Exact quadratic excess identity around any normal-equation solution `mStar` for positive
definite `R`. -/
theorem regMisfitFunctional_sub [Fintype δ] [Fintype μ] [DecidableEq μ]
    {F : Matrix δ μ ℝ} {dObs : EuclideanSpace ℝ δ} {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} {mStar : EuclideanSpace ℝ μ}
    (hm : regHessian F R α *ᵥ mStar.ofLp = Fᵀ *ᵥ dObs.ofLp) (m : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R α m - regMisfitFunctional F dObs R α mStar =
      (1 / 2 : ℝ) * ‖F.toEuclideanLin (m - mStar)‖ ^ 2 +
        (α / 2) * Matrix.weightedNorm R (m - mStar) ^ 2 :=
  regMisfitFunctional_sub_of_posSemidef hR.posSemidef hm m

/-- Exact quadratic excess identity around the canonical closed-form minimizer
`regMinimizer`. -/
theorem regMisfitFunctional_sub_regMinimizer [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) (m : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R α m -
        regMisfitFunctional F dObs R α (regMinimizer F dObs R α) =
      (1 / 2 : ℝ) * ‖F.toEuclideanLin (m - regMinimizer F dObs R α)‖ ^ 2 +
        (α / 2) * Matrix.weightedNorm R (m - regMinimizer F dObs R α) ^ 2 :=
  regMisfitFunctional_sub hR (regHessian_mulVec_regMinimizer F dObs hR hα) m

/-- Characterization of global minimizers by the Hessian normal equation: for `R.PosDef` and
`0 ≤ α`, `u` globally minimizes `regMisfitFunctional` if and only if
`regHessian F R α *ᵥ u.ofLp = Fᵀ *ᵥ dObs.ofLp`. -/
theorem regMisfitFunctional_le_iff_normalEq [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 ≤ α) (u : EuclideanSpace ℝ μ) :
    (∀ m, regMisfitFunctional F dObs R α u ≤ regMisfitFunctional F dObs R α m) ↔
      regHessian F R α *ᵥ u.ofLp = Fᵀ *ᵥ dObs.ofLp := by
  refine ⟨fun hmin ↦ ?_, fun hu m ↦ ?_⟩
  · set g : μ → ℝ := regHessian F R α *ᵥ u.ofLp - Fᵀ *ᵥ dObs.ofLp
    by_contra hne
    have hg_pos : 0 < g ⬝ᵥ g :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i))
        (Ne.symm fun h0 ↦ hne (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)))
    set gVec : EuclideanSpace ℝ μ := WithLp.toLp 2 g
    set q : ℝ :=
      (1 / 2 : ℝ) * ‖F.toEuclideanLin gVec‖ ^ 2 + (α / 2) * Matrix.weightedNorm R gVec ^ 2
    have hq_nonneg : 0 ≤ q := by positivity
    obtain ⟨t, ht_pos, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ t * q < g ⬝ᵥ g := by
      refine ⟨(g ⬝ᵥ g) / (2 * (q + 1)), by positivity, ?_⟩
      calc ((g ⬝ᵥ g) / (2 * (q + 1))) * q
          = (g ⬝ᵥ g) * (q / (2 * (q + 1))) := by ring
        _ < (g ⬝ᵥ g) * 1 := mul_lt_mul_of_pos_left (by
            rw [div_lt_one (by positivity)]
            linarith) hg_pos
        _ = g ⬝ᵥ g := mul_one _
    have hsub := regMisfitFunctional_sub_eq_of_posSemidef F dObs hR.posSemidef α (u - t • gVec) u
    have hdiff : u - t • gVec - u = (-t) • gVec := by
      rw [neg_smul]
      abel
    have hdiff_ofLp : (u - t • gVec).ofLp - u.ofLp = (-t) • g := by
      change (u - t • gVec - u).ofLp = (-t) • gVec.ofLp
      rw [hdiff]
      rfl
    have hnorm_F :
        ‖F.toEuclideanLin (u - t • gVec - u)‖ ^ 2 = t ^ 2 * ‖F.toEuclideanLin gVec‖ ^ 2 := by
      rw [hdiff, map_smul, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, mul_pow]
    have hnorm_R : Matrix.weightedNorm R (u - t • gVec - u) ^ 2 =
        t ^ 2 * Matrix.weightedNorm R gVec ^ 2 := by
      rw [hdiff, weightedNorm_smul, abs_neg, abs_of_pos ht_pos, mul_pow]
    have hnonneg : 0 ≤ regMisfitFunctional F dObs R α (u - t • gVec) -
        regMisfitFunctional F dObs R α u := sub_nonneg.mpr (hmin (u - t • gVec))
    rw [hsub, hdiff_ofLp, dotProduct_smul, smul_eq_mul, hnorm_F, hnorm_R] at hnonneg
    have hneg :
        (-t) * (regHessian F R α *ᵥ u.ofLp - Fᵀ *ᵥ dObs.ofLp) ⬝ᵥ g +
            1 / 2 * (t ^ 2 * ‖F.toEuclideanLin gVec‖ ^ 2) +
          α / 2 * (t ^ 2 * Matrix.weightedNorm R gVec ^ 2) =
          t * (t * q - g ⬝ᵥ g) := by
      dsimp only [g, q]
      ring
    rw [hneg] at hnonneg
    have hlt_zero : t * (t * q - g ⬝ᵥ g) < 0 := mul_neg_of_pos_of_neg ht_pos (sub_neg.mpr ht_lt)
    linarith
  · have hsub := regMisfitFunctional_sub hR hu m
    have hquad : 0 ≤ (1 / 2 : ℝ) * ‖F.toEuclideanLin (m - u)‖ ^ 2 +
        (α / 2) * Matrix.weightedNorm R (m - u) ^ 2 := by positivity
    linarith

/-- Characterization of global minimizers by equality with `regMinimizer`. -/
theorem regMisfitFunctional_le_iff_eq_regMinimizer [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) (u : EuclideanSpace ℝ μ) :
    (∀ m, regMisfitFunctional F dObs R α u ≤ regMisfitFunctional F dObs R α m) ↔
      u = regMinimizer F dObs R α :=
  (regMisfitFunctional_le_iff_normalEq F dObs hR hα.le u).trans
    (regHessian_mulVec_eq_iff F dObs hR hα u)

/-- `regMinimizer` attains the least value of `regMisfitFunctional`. -/
theorem isLeast_regMisfitFunctional [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) :
    IsLeast (Set.range (regMisfitFunctional F dObs R α))
      (regMisfitFunctional F dObs R α (regMinimizer F dObs R α)) :=
  ⟨⟨regMinimizer F dObs R α, rfl⟩, Set.forall_mem_range.mpr
    ((regMisfitFunctional_le_iff_eq_regMinimizer F dObs hR hα (regMinimizer F dObs R α)).mpr rfl)⟩

/-- Strict global optimality of `regMinimizer` over every distinct parameter vector. -/
theorem regMisfitFunctional_lt_of_ne_regMinimizer [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) {u : EuclideanSpace ℝ μ} (hu : u ≠ regMinimizer F dObs R α) :
    regMisfitFunctional F dObs R α (regMinimizer F dObs R α) <
      regMisfitFunctional F dObs R α u := by
  have hsub := regMisfitFunctional_sub_regMinimizer F dObs hR hα u
  have hdiff_ne : u - regMinimizer F dObs R α ≠ 0 := sub_ne_zero.mpr hu
  have hwn_pos : 0 < Matrix.weightedNorm R (u - regMinimizer F dObs R α) :=
    lt_of_le_of_ne (weightedNorm_nonneg R _)
      (Ne.symm ((weightedNorm_eq_zero_iff_of_posDef hR).not.mpr hdiff_ne))
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * ‖F.toEuclideanLin (u - regMinimizer F dObs R α)‖ ^ 2 := by
    positivity
  have hterm2 : 0 < (α / 2) * Matrix.weightedNorm R (u - regMinimizer F dObs R α) ^ 2 := by
    positivity
  linarith

/-- Existence and uniqueness of the global minimizer of `regMisfitFunctional` for
positive-definite `R` and `0 < α`. -/
theorem existsUnique_minimizer_regMisfitFunctional [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) :
    ∃! u : EuclideanSpace ℝ μ,
      ∀ m, regMisfitFunctional F dObs R α u ≤ regMisfitFunctional F dObs R α m :=
  ⟨regMinimizer F dObs R α,
    (regMisfitFunctional_le_iff_eq_regMinimizer F dObs hR hα _).mpr rfl,
    fun u hu ↦ (regMisfitFunctional_le_iff_eq_regMinimizer F dObs hR hα u).mp hu⟩

end NormalEquations

/-! ### 3. Hilbert-Space Tikhonov Regularization Bridge -/

section TikhonovBridge

variable {δ μ : Type*} [Fintype δ] [Fintype μ] [DecidableEq μ]

/-- Reduction of `regMisfitFunctional` to `ContinuousLinearMap.tikhonovFunctional` via any
invertible Gram factor `A` with `Aᵀ * A = R`. -/
theorem regMisfitFunctional_eq_tikhonovFunctional
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R A : Matrix μ μ ℝ}
    (hA : Aᵀ * A = R) (hdet : A.det ≠ 0) (α : ℝ) (m : EuclideanSpace ℝ μ) :
    regMisfitFunctional F dObs R α m =
      (1 / 2 : ℝ) * ((LinearMap.toContinuousLinearMap F.toEuclideanLin).comp
        ((A.toEuclideanCLE hdet).symm :
          EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)).tikhonovFunctional
          dObs 0 α (A.toEuclideanCLE hdet m) := by
  let L : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ δ :=
    (LinearMap.toContinuousLinearMap F.toEuclideanLin).comp
      ((A.toEuclideanCLE hdet).symm : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
  have hLm : L (A.toEuclideanCLE hdet m) = F.toEuclideanLin m := by
    change (LinearMap.toContinuousLinearMap F.toEuclideanLin)
      ((A.toEuclideanCLE hdet).symm (A.toEuclideanCLE hdet m)) = F.toEuclideanLin m
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hAm : A.toEuclideanCLE hdet m = A.toEuclideanLin m := A.toEuclideanCLE_apply hdet m
  rw [ContinuousLinearMap.tikhonovFunctional_def, hLm, hAm, sub_zero,
    ← weightedNorm_eq_norm_toEuclideanLin hA, regMisfitFunctional_def]
  ring

/-- Identification of the transformed regularized minimizer `A.toEuclideanLin (regMinimizer ...)`
with `ContinuousLinearMap.tikhonovMinimizer`. -/
theorem toEuclideanLin_regMinimizer_eq_tikhonovMinimizer
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R A : Matrix μ μ ℝ}
    (hA : Aᵀ * A = R) (hdet : A.det ≠ 0) {α : ℝ} (hα : 0 < α) :
    A.toEuclideanLin (regMinimizer F dObs R α) =
      ((LinearMap.toContinuousLinearMap F.toEuclideanLin).comp
        ((A.toEuclideanCLE hdet).symm :
          EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)).tikhonovMinimizer
          hα dObs 0 := by
  let L : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ δ :=
    (LinearMap.toContinuousLinearMap F.toEuclideanLin).comp
      ((A.toEuclideanCLE hdet).symm : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
  have hR : R.PosDef := (isUnit_iff_posDef_of_transpose_mul_self hA).mp
    ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  refine L.eq_tikhonovMinimizer_of_variational hα fun v ↦ ?_
  set mStar := regMinimizer F dObs R α
  set w : EuclideanSpace ℝ μ := (A.toEuclideanCLE hdet).symm v
  have hv : A.toEuclideanLin w = v := by
    rw [← A.toEuclideanCLE_apply hdet w, ContinuousLinearEquiv.apply_symm_apply]
  have hLmStar : L (A.toEuclideanLin mStar) = F.toEuclideanLin mStar := by
    rw [← A.toEuclideanCLE_apply hdet mStar]
    change (LinearMap.toContinuousLinearMap F.toEuclideanLin)
      ((A.toEuclideanCLE hdet).symm (A.toEuclideanCLE hdet mStar)) = F.toEuclideanLin mStar
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hLv : L v = F.toEuclideanLin w := rfl
  have hinner_R :
      ⟪A.toEuclideanLin mStar, A.toEuclideanLin w⟫_ℝ = ⟪R.toEuclideanLin mStar, w⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_inner_transpose, ← mul_toEuclideanLin_apply, hA, real_inner_comm]
  rw [hLmStar, hLv, sub_zero, ← hv, hinner_R]
  have hcross := regMisfitFunctional_cross_dotProduct F dObs R α mStar w
  rw [hcross, regHessian_mulVec_regMinimizer F dObs hR hα, sub_self, zero_dotProduct]

/-- Existence of an invertible Gram factor `A` (with no order assumption on `μ`) reducing the
regularized inverse problem for any positive-definite `R` to Hilbert-space Tikhonov
regularization. -/
theorem exists_gramFactor_regMisfitFunctional_eq_tikhonov
    (F : Matrix δ μ ℝ) (dObs : EuclideanSpace ℝ δ) {R : Matrix μ μ ℝ} (hR : R.PosDef)
    {α : ℝ} (hα : 0 < α) :
    ∃ (A : Matrix μ μ ℝ) (hdet : A.det ≠ 0), Aᵀ * A = R ∧
      (∀ m, regMisfitFunctional F dObs R α m =
        (1 / 2 : ℝ) * ((LinearMap.toContinuousLinearMap F.toEuclideanLin).comp
          ((A.toEuclideanCLE hdet).symm :
            EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)).tikhonovFunctional
            dObs 0 α (A.toEuclideanCLE hdet m)) ∧
      A.toEuclideanLin (regMinimizer F dObs R α) =
        ((LinearMap.toContinuousLinearMap F.toEuclideanLin).comp
          ((A.toEuclideanCLE hdet).symm :
            EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)).tikhonovMinimizer
            hα dObs 0 := by
  obtain ⟨A, hA_eq⟩ := (posSemidef_iff_eq_conjTranspose_mul_self (𝕜 := ℝ) (B := R)).mp hR.posSemidef
  have hA : Aᵀ * A = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA_eq.symm
  have hA_unit : IsUnit A := (isUnit_iff_posDef_of_transpose_mul_self hA).mpr hR
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hA_unit)
  refine ⟨A, hdet, hA, ?_, toEuclideanLin_regMinimizer_eq_tikhonovMinimizer F dObs hA hdet hα⟩
  intro m
  exact regMisfitFunctional_eq_tikhonovFunctional F dObs hA hdet α m

end TikhonovBridge

/-! ### 4. Preconditioned Data-Misfit Hessian and Effective Rank Bound -/

section PreconditionedHessian

variable {δ μ : Type*}

/-- Preconditioned data-misfit Hessian `α⁻¹ • (R⁻¹ * (Fᵀ * F))` arising when preconditioning
`regHessian F R α` on the left by `(α • R)⁻¹`. -/
@[expose]
noncomputable def precondMisfitHessian [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) : Matrix μ μ ℝ :=
  α⁻¹ • (R⁻¹ * (Fᵀ * F))

/-- Definitional formula for `precondMisfitHessian`. -/
theorem precondMisfitHessian_def [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) :
    precondMisfitHessian F R α = α⁻¹ • (R⁻¹ * (Fᵀ * F)) :=
  rfl

@[simp, grind =]
theorem precondMisfitHessian_zero_param [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) :
    precondMisfitHessian F R 0 = 0 := by
  simp [precondMisfitHessian_def]

@[simp, grind =]
theorem precondMisfitHessian_zero_op [Fintype δ] [Fintype μ] [DecidableEq μ]
    (R : Matrix μ μ ℝ) (α : ℝ) :
    precondMisfitHessian (0 : Matrix δ μ ℝ) R α = 0 := by
  simp [precondMisfitHessian_def]

@[simp, grind =]
theorem precondMisfitHessian_apply [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) (i j : μ) :
    precondMisfitHessian F R α i j = α⁻¹ * (R⁻¹ * (Fᵀ * F)) i j :=
  rfl

/-- Preconditioning `regHessian F R α` by `(α • R)⁻¹` yields a perturbation of the identity by
the preconditioned data-misfit Hessian `precondMisfitHessian F R α`. -/
theorem inv_smul_mul_regHessian [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ} (hR : R.PosDef) {α : ℝ} (hα : α ≠ 0) :
    (α • R)⁻¹ * regHessian F R α = 1 + precondMisfitHessian F R α := by
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hinv : (α • R)⁻¹ = α⁻¹ • R⁻¹ :=
    Matrix.inv_smul' R (Units.mk0 α hα) hRdet
  rw [hinv, regHessian_def, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hα, one_smul,
    Matrix.nonsing_inv_mul _ hRdet, add_comm, precondMisfitHessian_def]

/-- Operator-level form of `inv_smul_mul_regHessian` on `EuclideanSpace ℝ μ`. -/
theorem inv_smul_mul_regHessian_toEuclideanCLM [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ} (hR : R.PosDef) {α : ℝ} (hα : α ≠ 0) :
    toEuclideanCLM (𝕜 := ℝ) ((α • R)⁻¹ * regHessian F R α) =
      1 + toEuclideanCLM (𝕜 := ℝ) (precondMisfitHessian F R α) := by
  rw [inv_smul_mul_regHessian F hR hα, map_add, map_one]

/-- The continuous linear operator of `precondMisfitHessian` on `EuclideanSpace ℝ μ` is
compact. -/
theorem isCompactOperator_precondMisfitHessian [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) :
    IsCompactOperator
      (toEuclideanCLM (𝕜 := ℝ) (precondMisfitHessian F R α) :
        EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) :=
  isCompactOperator_of_locallyCompactSpace_dom _

/-- The normal-equation data-misfit Hessian `Fᵀ * F` has rank at most the number of observations
`Fintype.card δ`. -/
theorem rank_transpose_mul_self_le [Fintype δ] [Fintype μ] (F : Matrix δ μ ℝ) :
    (Fᵀ * F).rank ≤ Fintype.card δ := by
  rw [Matrix.rank_transpose_mul_self]
  exact Matrix.rank_le_card_height F

/-- For positive-definite `R` and nonzero `α`, the preconditioned data-misfit Hessian has the
same rank as `F`. -/
theorem rank_precondMisfitHessian_eq [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ} (hR : R.PosDef) {α : ℝ} (hα : α ≠ 0) :
    (precondMisfitHessian F R α).rank = F.rank := by
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRinv : IsUnit R⁻¹.det := Matrix.isUnit_nonsing_inv_det R hRdet
  rw [precondMisfitHessian_def,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hα)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hRinv, Matrix.rank_transpose_mul_self]

/-- Unconditional rank bound for the preconditioned data-misfit Hessian: its rank is at most the
observation dimension `Fintype.card δ`. -/
theorem rank_precondMisfitHessian_le [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) :
    (precondMisfitHessian F R α).rank ≤ Fintype.card δ := by
  by_cases hα : α = 0
  · subst hα
    simp
  · rw [precondMisfitHessian_def,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hα))]
    exact (Matrix.rank_mul_le_right _ _).trans (rank_transpose_mul_self_le F)

/-- The perturbation `(α • R)⁻¹ * regHessian F R α - 1` away from the identity has rank at most
`Fintype.card δ`. -/
theorem rank_sub_one_inv_smul_mul_regHessian_le [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) {R : Matrix μ μ ℝ} (hR : R.PosDef) {α : ℝ} (hα : α ≠ 0) :
    ((α • R)⁻¹ * regHessian F R α - 1).rank ≤ Fintype.card δ := by
  rw [inv_smul_mul_regHessian F hR hα, add_sub_cancel_left]
  exact rank_precondMisfitHessian_le F R α

/-- Space-time specialization: for `N_t` observation time steps and `N_d` spatial observations per
time step, the preconditioned data-misfit Hessian has rank at most `N_d * N_t`. -/
theorem rank_precondMisfitHessian_prod_le [Fintype μ] [DecidableEq μ] (N_t N_d : ℕ)
    (F : Matrix (Fin N_t × Fin N_d) μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) :
    (precondMisfitHessian F R α).rank ≤ N_d * N_t :=
  (rank_precondMisfitHessian_le F R α).trans_eq (by simp [Fintype.card_prod, Nat.mul_comm])

/-- Space-time specialization for `Fᵀ * F`: rank at most `N_d * N_t`. -/
theorem rank_transpose_mul_self_prod_le [Fintype μ] (N_t N_d : ℕ)
    (F : Matrix (Fin N_t × Fin N_d) μ ℝ) :
    (Fᵀ * F).rank ≤ N_d * N_t :=
  (rank_transpose_mul_self_le F).trans_eq (by simp [Fintype.card_prod, Nat.mul_comm])

end PreconditionedHessian

/-! ### 5. Matrix-Free Forward-Adjoint Characterization -/

section MatrixFreeAction

variable {δ μ : Type*}

/-- Matrix-vector action of `regHessian` decomposed into forward, adjoint, and
regularization applications. -/
theorem regHessian_mulVec [Fintype δ] [Fintype μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) (v : μ → ℝ) :
    regHessian F R α *ᵥ v = Fᵀ *ᵥ (F *ᵥ v) + α • (R *ᵥ v) := by
  rw [regHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Euclidean-space matrix-free action of `regHessian`:
`regHessian F R α` acts via forward evaluation `F`, adjoint evaluation `Fᵀ`, and `α • R`. -/
theorem regHessian_mulVec_eq_adjoint_add [Fintype δ] [DecidableEq δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) (m : EuclideanSpace ℝ μ) :
    (regHessian F R α).toEuclideanLin m =
      Fᵀ.toEuclideanLin (F.toEuclideanLin m) + α • R.toEuclideanLin m := by
  rw [regHessian_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    mul_toEuclideanLin_apply]

/-- Quadratic/bilinear form identity for `regHessian` via forward and regularization inner
products: `⟪m₁, regHessian F R α m₂⟫_ℝ = ⟪F m₁, F m₂⟫_ℝ + α * ⟪m₁, R m₂⟫_ℝ`. -/
theorem inner_regHessian_toEuclideanLin [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) (m₁ m₂ : EuclideanSpace ℝ μ) :
    ⟪m₁, (regHessian F R α).toEuclideanLin m₂⟫_ℝ =
      ⟪F.toEuclideanLin m₁, F.toEuclideanLin m₂⟫_ℝ + α * ⟪m₁, R.toEuclideanLin m₂⟫_ℝ := by
  classical
  rw [regHessian_mulVec_eq_adjoint_add, inner_add_right, inner_smul_right,
    inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]

/-- Euclidean-space matrix-free action of `regHessian` expressed via the Hilbert-space
adjoint of `F.toEuclideanLin`, requiring no `DecidableEq δ` instance. -/
theorem regHessian_mulVec_eq_clm_adjoint_add [Fintype δ] [Fintype μ] [DecidableEq μ]
    (F : Matrix δ μ ℝ) (R : Matrix μ μ ℝ) (α : ℝ) (m : EuclideanSpace ℝ μ) :
    (regHessian F R α).toEuclideanLin m =
      (LinearMap.toContinuousLinearMap F.toEuclideanLin).adjoint (F.toEuclideanLin m) +
        α • R.toEuclideanLin m := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_regHessian_toEuclideanLin, inner_add_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

end MatrixFreeAction

/-! ### 6. Concrete Data-Sparse and Sharpness Witnesses -/

section Witnesses

/-- Concrete nontrivial data-sparse regularized inverse problem with `N_d = 1 < N_m = 2`:
`F` is rank-1 and non-injective, `R = diag(2, 3)` is non-identity positive definite,
`regMinimizer` is `!₂[1, 0]`, `regMisfitFunctional` is strictly smaller at `regMinimizer` than at
the unregularized exact solution `!₂[3, 1]`, and `precondMisfitHessian` has rank `1 < 2`. -/
theorem dataSparseWitness_regMinimizer_finTwo :
    let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let dObs : EuclideanSpace ℝ (Fin 1) := !₂[3]
    let mStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let mExact : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    R.PosDef ∧ R ≠ 1 ∧ F ≠ 0 ∧ ¬ Function.Injective F.mulVec ∧ F.rank = 1 ∧
      F.toEuclideanLin mExact = dObs ∧
      regMinimizer F dObs R 1 = mStar ∧
      regMisfitFunctional F dObs R 1 mStar < regMisfitFunctional F dObs R 1 mExact ∧
      (precondMisfitHessian F R 1).rank = 1 ∧
      (precondMisfitHessian F R 1).rank < Fintype.card (Fin 2) := by
  dsimp only
  set F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  set dObs : EuclideanSpace ℝ (Fin 1) := !₂[3]
  set mStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set mExact : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
  have hR_pos : R.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR_ne : R ≠ 1 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [R] at this
  have hF_ne : F ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [F] at this
  have hF_not_inj : ¬ Function.Injective F.mulVec := fun hinj ↦ by
    have heq : F *ᵥ ![0, 1] = F *ᵥ ![0, 0] := by
      ext i
      fin_cases i
      simp [F, mulVec, dotProduct]
    have := congrArg (fun v : Fin 2 → ℝ ↦ v 1) (hinj heq)
    norm_num at this
  have hF_rank : F.rank = 1 := by
    have hFtF : Fᵀ * F = Matrix.diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply]
    rw [← Matrix.rank_transpose_mul_self, hFtF, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 2 // ![(1 : ℝ), 0] i ≠ 0} = 1 := by
      rw [Fintype.card_subtype, Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext i
      fin_cases i <;> simp
    exact hcard
  have hmExact_sol : F.toEuclideanLin mExact = dObs := by
    ext i
    fin_cases i
    simp [F, mExact, dObs, toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  have hnorm : regHessian F R 1 *ᵥ mStar.ofLp = Fᵀ *ᵥ dObs.ofLp := by
    ext i
    fin_cases i <;>
      simp [F, R, dObs, mStar, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hmin : regMinimizer F dObs R 1 = mStar :=
    ((regHessian_mulVec_eq_iff F dObs hR_pos zero_lt_one mStar).mp hnorm).symm
  have hlt : regMisfitFunctional F dObs R 1 mStar < regMisfitFunctional F dObs R 1 mExact := by
    rw [← hmin]
    refine regMisfitFunctional_lt_of_ne_regMinimizer F dObs hR_pos zero_lt_one fun heq ↦ ?_
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (heq.trans hmin)
    norm_num [mExact, mStar] at this
  have hprec_rank : (precondMisfitHessian F R 1).rank = 1 := by
    rw [rank_precondMisfitHessian_eq F hR_pos one_ne_zero, hF_rank]
  refine ⟨hR_pos, hR_ne, hF_ne, hF_not_inj, hF_rank, hmExact_sol, hmin, hlt, hprec_rank, ?_⟩
  rw [hprec_rank, Fintype.card_fin]
  norm_num

/-- Sharpness of the `0 < α` guard: when `α = 0` and `F` is rank-deficient, `regHessian F R 0`
fails invertibility and positive definiteness even when `R.PosDef`. -/
theorem regHessian_not_isUnit_zero_param_witness :
    let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    R.PosDef ∧ ¬ IsUnit (regHessian F R 0) ∧ ¬ (regHessian F R 0).PosDef := by
  dsimp only
  set F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  have hR_pos : R.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH : regHessian F R 0 = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  have hdet : (regHessian F R 0).det = 0 := by
    rw [hH, Matrix.det_diagonal]
    simp
  refine ⟨hR_pos, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  · intro hpos
    exact hpos.det_pos.ne' hdet

/-- Sharpness of the `R.PosDef` guard: when `0 < α` and `R` is only positive semidefinite (not
positive definite), `regHessian F R α` can still fail invertibility and positive definiteness. -/
theorem regHessian_not_isUnit_not_posDef_witness :
    let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    (0 : ℝ) < 1 ∧ R.PosSemidef ∧ ¬ R.PosDef ∧
      ¬ IsUnit (regHessian F R 1) ∧ ¬ (regHessian F R 1).PosDef := by
  dsimp only
  set F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hR_psd : R.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR_not_pd : ¬ R.PosDef := fun h ↦ by
    have := h.diag_pos (i := 1)
    norm_num [R] at this
  have hH : regHessian F R 1 = Matrix.diagonal ![2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, R]
    norm_num
  have hdet : (regHessian F R 1).det = 0 := by
    rw [hH, Matrix.det_diagonal]
    simp
  refine ⟨zero_lt_one, hR_psd, hR_not_pd, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  · intro hpos
    exact hpos.det_pos.ne' hdet

end Witnesses

end Papers.arxiv_2407_13066
