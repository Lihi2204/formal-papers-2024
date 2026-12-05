module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Rader, Terry Lyons, and Patrick Kidger,
   "Optimistix: modular optimisation in JAX and Equinox", arXiv:2402.09983 (v1),
   https://arxiv.org/abs/2402.09983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.QuadraticModel

/-!
# Preconditioned Quadratic Models, Rosenbrock Residuals, and Levenberg–Marquardt Duality

This module formalizes the local quadratic model theory, preconditioned gradient directions,
nonlinear least-squares Rosenbrock benchmark residuals, and Gauss–Newton / Levenberg–Marquardt
formulations (`LM1` normal equations versus `LM2` augmented linear least squares) from
*Optimistix: modular optimisation in JAX and Equinox* (`arXiv:2402.09983v1`).

## Main declarations

- **Rosenbrock nonlinear least-squares residual & objective**:
  `Optimization.rosenbrockStepRes`, `Optimization.rosenbrockStepRes_def`,
  `Optimization.rosenbrockStepRes_apply`, `Optimization.rosenbrockUnitRes`,
  `Optimization.rosenbrockUnitRes_def`, `Optimization.rosenbrockUnitRes_apply`,
  `Optimization.rosenbrockSqLoss`, `Optimization.rosenbrockSqLoss_def`,
  `Optimization.rosenbrockSqLoss_nonneg`, `Optimization.rosenbrockSqLoss_ones`,
  `Optimization.rosenbrockStepRes_and_unitRes_eq_zero_iff`,
  `Optimization.rosenbrockSqLoss_eq_zero_iff`, `Optimization.isLeast_range_rosenbrockSqLoss`,
  `Optimization.rosenbrockSqLoss_zero`, `Optimization.rosenbrockSqLoss_ten_zero_fin100`.
- **Preconditioned gradient steps & local quadratic model minimization**:
  `Optimization.add_trQuadModel_eq_quadraticModel`, `Optimization.trQuadModel_eq_quadraticModel`,
  `Optimization.precondNewtonDir`, `Optimization.precondNewtonDir_def`,
  `Optimization.precondNewtonDir_apply`, `Optimization.precondNewtonDir_one`,
  `Optimization.invPrecondDir`, `Optimization.invPrecondDir_def`,
  `Optimization.invPrecondDir_apply`, `Optimization.invPrecondDir_diagonal`,
  `Optimization.precondNewtonDir_bfgsUpdate`, `Optimization.trQuadModel_precondNewtonDir`,
  `Optimization.trQuadModel_eq_complSq`, `Optimization.add_trQuadModel_eq_complSq`,
  `Optimization.trQuadModel_precondNewtonDir_le`,
  `Optimization.trQuadModel_eq_min_iff_eq_precondNewtonDir`,
  `Optimization.isLeast_range_trQuadModel`, `Optimization.isLeast_range_add_trQuadModel`,
  `Optimization.dotProduct_precondNewtonDir_lt_zero`,
  `Optimization.not_bddBelow_range_trQuadModel_of_neg_curv`,
  `Optimization.not_bddBelow_range_add_trQuadModel_of_neg_curv`,
  `Optimization.exists_indefinite_stationary_not_isMinOn_fin2`.
- **Gauss–Newton, Levenberg–Marquardt `LM1` vs `LM2`, & Gram conditioning**:
  `Optimization.gaussNewtonHessian`, `Optimization.gaussNewtonHessian_def`,
  `Optimization.gaussNewtonHessian_apply`, `Optimization.posSemidef_gaussNewtonHessian`,
  `Optimization.precondNewtonDir_gaussNewtonHessian_eq_of_isUnit_det`,
  `Optimization.lmNormalMatrix`, `Optimization.lmNormalMatrix_def`,
  `Optimization.lmNormalMatrix_apply`, `Optimization.posDef_lmNormalMatrix`,
  `Optimization.isUnit_lmNormalMatrix`, `Optimization.lmNormalStep`,
  `Optimization.lmNormalStep_def`, `Optimization.lmNormalStep_apply`,
  `Optimization.lmNormalMatrix_mulVec_lmNormalStep`, `Optimization.lmNormalMatrix_mulVec_eq_iff`,
  `Optimization.lmNormalStep_eq_neg_tikhonovMatrix_mulVec`,
  `Optimization.lmAugMatrix`, `Optimization.lmAugMatrix_def`,
  `Optimization.lmAugMatrix_inl`, `Optimization.lmAugMatrix_inr`,
  `Optimization.lmAugRhs`, `Optimization.lmAugRhs_def`,
  `Optimization.lmAugRhs_inl`, `Optimization.lmAugRhs_inr`,
  `Optimization.transpose_lmAugMatrix_mul_self`,
  `Optimization.transpose_lmAugMatrix_mulVec_lmAugRhs`,
  `Optimization.norm_lmAugMatrix_sub_lmAugRhs_sq`,
  `Optimization.norm_lmAugMatrix_sub_lmAugRhs_sq_eq_tikhonovObjective`,
  `Optimization.isLeastSquaresSol_lmAugMatrix_iff_normal_mulVec`,
  `Optimization.isLeastSquaresSol_lmAugMatrix_iff_eq_lmNormalStep`,
  `Optimization.norm_gaussNewtonHessian_toEuclideanLin`,
  `Optimization.norm_inv_gaussNewtonHessian_toEuclideanLin`,
  `Optimization.cond_gaussNewtonHessian_toEuclideanLin`,
  `Optimization.norm_lmAugMatrix_sq_eq_norm_lmNormalMatrix`,
  `Optimization.cond_gaussNewtonHessian_diagonal_fin2`.

## Source correspondence

- **Section 1.1** (Rosenbrock nonlinear least-squares example with `init = zeros(100)` and
  `scaling = 10`): `rosenbrockStepRes`, `rosenbrockUnitRes`, `rosenbrockSqLoss`,
  `rosenbrockSqLoss_eq_zero_iff`, `isLeast_range_rosenbrockSqLoss`,
  `rosenbrockSqLoss_ten_zero_fin100`.
- **Section 2** (`\label{sec:quadratic}`, `\label{eqn:preconditioned}`):
  `add_trQuadModel_eq_quadraticModel`, `precondNewtonDir`, `invPrecondDir`,
  `invPrecondDir_diagonal`, `precondNewtonDir_bfgsUpdate`, `add_trQuadModel_eq_complSq`,
  `trQuadModel_precondNewtonDir_le`, `trQuadModel_eq_min_iff_eq_precondNewtonDir`,
  `isLeast_range_trQuadModel`, `dotProduct_precondNewtonDir_lt_zero`,
  `not_bddBelow_range_trQuadModel_of_neg_curv`,
  `exists_indefinite_stationary_not_isMinOn_fin2`.
- **Section 3.3 & Section 7.1** (`\label{eqn:pre_descent}`, Levenberg–Marquardt `LM1` normal
  equations versus `LM2` augmented linear least-squares solve and Gram condition-number squaring):
  `gaussNewtonHessian`, `precondNewtonDir_gaussNewtonHessian_eq_of_isUnit_det`,
  `lmNormalMatrix`, `lmNormalStep`, `lmNormalStep_eq_neg_tikhonovMatrix_mulVec`,
  `lmAugMatrix`, `lmAugRhs`, `norm_lmAugMatrix_sub_lmAugRhs_sq`,
  `isLeastSquaresSol_lmAugMatrix_iff_normal_mulVec`,
  `isLeastSquaresSol_lmAugMatrix_iff_eq_lmNormalStep`,
  `norm_gaussNewtonHessian_toEuclideanLin`, `norm_inv_gaussNewtonHessian_toEuclideanLin`,
  `cond_gaussNewtonHessian_toEuclideanLin`, `cond_gaussNewtonHessian_diagonal_fin2`.

-/

@[expose] public section

open Matrix Set Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2402_09983

/-! ### Section 1.1: Rosenbrock Nonlinear Residual and Squared-Loss Objective -/

section Rosenbrock

/-- Consecutive-entry nonlinear Rosenbrock residual `i ↦ s * (x_{i+1} - x_i^2)` for scaling `s : ℝ`
and state vector `x : Fin (n + 1) → ℝ`. -/
def rosenbrockStepRes {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ s * (x i.succ - (x i.castSucc) ^ 2)

/-- Definitional formula for `Optimization.rosenbrockStepRes`. -/
theorem rosenbrockStepRes_def {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) :
    rosenbrockStepRes s x = fun i ↦ s * (x i.succ - (x i.castSucc) ^ 2) := rfl

@[simp, grind =]
theorem rosenbrockStepRes_apply {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    rosenbrockStepRes s x i = s * (x i.succ - (x i.castSucc) ^ 2) := rfl

@[simp]
theorem rosenbrockStepRes_zero {n : ℕ} (s : ℝ) :
    rosenbrockStepRes s (0 : Fin (n + 1) → ℝ) = 0 := by
  ext i
  simp

@[simp]
theorem rosenbrockStepRes_ones {n : ℕ} (s : ℝ) :
    rosenbrockStepRes s (fun _ : Fin (n + 1) ↦ (1 : ℝ)) = 0 := by
  ext i
  simp

/-- Unit-shift residual `j ↦ 1 - x_j` for the `(n + 1)`-dimensional Rosenbrock least-squares
system. -/
def rosenbrockUnitRes {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦ 1 - x j

/-- Definitional formula for `Optimization.rosenbrockUnitRes`. -/
theorem rosenbrockUnitRes_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    rosenbrockUnitRes x = fun j ↦ 1 - x j := rfl

@[simp, grind =]
theorem rosenbrockUnitRes_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    rosenbrockUnitRes x j = 1 - x j := rfl

@[simp]
theorem rosenbrockUnitRes_zero {n : ℕ} :
    rosenbrockUnitRes (0 : Fin (n + 1) → ℝ) = fun _ ↦ 1 := by
  ext j
  simp

@[simp]
theorem rosenbrockUnitRes_ones {n : ℕ} :
    rosenbrockUnitRes (fun _ : Fin (n + 1) ↦ (1 : ℝ)) = 0 := by
  ext j
  simp

/-- The unit-shift residual vanishes if and only if every coordinate of `x` equals `1`. -/
theorem rosenbrockUnitRes_eq_zero_iff {n : ℕ} (x : Fin (n + 1) → ℝ) :
    rosenbrockUnitRes x = 0 ↔ x = fun _ ↦ 1 := by
  simp only [funext_iff, rosenbrockUnitRes_apply, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

/-- Total squared-residual objective induced by lowering the Rosenbrock residual pair
`(rosenbrockStepRes s x, rosenbrockUnitRes x)` to scalar minimization. -/
def rosenbrockSqLoss {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i : Fin n, (rosenbrockStepRes s x i) ^ 2) + ∑ j : Fin (n + 1), (rosenbrockUnitRes x j) ^ 2

/-- Definitional formula for `Optimization.rosenbrockSqLoss`. -/
theorem rosenbrockSqLoss_def {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) :
    rosenbrockSqLoss s x =
      (∑ i : Fin n, (rosenbrockStepRes s x i) ^ 2) +
        ∑ j : Fin (n + 1), (rosenbrockUnitRes x j) ^ 2 := rfl

/-- The Rosenbrock squared-residual loss is nonnegative for all scalings `s` and states `x`. -/
theorem rosenbrockSqLoss_nonneg {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) :
    0 ≤ rosenbrockSqLoss s x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The all-ones vector `(1, ..., 1)` achieves zero Rosenbrock squared-residual loss. -/
@[simp]
theorem rosenbrockSqLoss_ones {n : ℕ} (s : ℝ) :
    rosenbrockSqLoss s (fun _ : Fin (n + 1) ↦ 1) = 0 := by
  simp [rosenbrockSqLoss_def]

/-- Both blocks of the Rosenbrock residual pair vanish simultaneously if and only if `x` is the
all-ones vector `fun _ ↦ 1`. -/
theorem rosenbrockStepRes_and_unitRes_eq_zero_iff {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) :
    (rosenbrockStepRes s x = 0 ∧ rosenbrockUnitRes x = 0) ↔ x = fun _ ↦ 1 := by
  refine ⟨fun h ↦ (rosenbrockUnitRes_eq_zero_iff x).mp h.2, ?_⟩
  rintro rfl
  exact ⟨rosenbrockStepRes_ones s, rosenbrockUnitRes_ones⟩

/-- The Rosenbrock squared-residual loss vanishes if and only if `x` is the all-ones vector
`fun _ ↦ 1`. -/
theorem rosenbrockSqLoss_eq_zero_iff {n : ℕ} (s : ℝ) (x : Fin (n + 1) → ℝ) :
    rosenbrockSqLoss s x = 0 ↔ x = fun _ ↦ 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ rosenbrockSqLoss_ones s⟩
  rw [rosenbrockSqLoss_def] at h
  have h1 : 0 ≤ ∑ i : Fin n, (rosenbrockStepRes s x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin (n + 1), (rosenbrockUnitRes x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hunit : ∑ j : Fin (n + 1), (rosenbrockUnitRes x j) ^ 2 = 0 := by linarith
  have hj0 : ∀ j : Fin (n + 1), (rosenbrockUnitRes x j) ^ 2 = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hunit j (Finset.mem_univ j)
  exact (rosenbrockUnitRes_eq_zero_iff x).mp (funext fun j ↦ sq_eq_zero_iff.mp (hj0 j))

/-- Zero is the global minimum value of `rosenbrockSqLoss s` over `Fin (n + 1) → ℝ`, uniquely
attained at `fun _ ↦ 1`. -/
theorem isLeast_range_rosenbrockSqLoss (n : ℕ) (s : ℝ) :
    IsLeast (Set.range (rosenbrockSqLoss (n := n) s)) 0 := by
  refine ⟨⟨fun _ ↦ 1, rosenbrockSqLoss_ones s⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact rosenbrockSqLoss_nonneg s x

/-- Symbolic evaluation of `rosenbrockSqLoss` at the zero initial guess `0 : Fin (n + 1) → ℝ`. -/
@[simp]
theorem rosenbrockSqLoss_zero {n : ℕ} (s : ℝ) :
    rosenbrockSqLoss s (0 : Fin (n + 1) → ℝ) = (n + 1 : ℝ) := by
  simp [rosenbrockSqLoss_def]

/-- Concrete 100-dimensional Rosenbrock benchmark check (`s = 10`, `init = 0 : Fin 100 → ℝ`). -/
theorem rosenbrockSqLoss_ten_zero_fin100 :
    rosenbrockSqLoss 10 (0 : Fin 100 → ℝ) = 100 := by
  rw [rosenbrockSqLoss_zero]
  norm_num

end Rosenbrock

/-! ### Section 2: Quadratic Model and Preconditioned Gradient Step -/

section PreconditionedQuadraticModel

section ModelBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Bridge between the coordinate quadratic model `f₀ + trQuadModel H g p` on `n → ℝ` and the
Hilbert-space `quadraticModel` on `EuclideanSpace ℝ n` around any basepoint `x`. -/
theorem add_trQuadModel_eq_quadraticModel (f₀ : ℝ) (H : Matrix n n ℝ) (g p : n → ℝ)
    (x : EuclideanSpace ℝ n) :
    f₀ + trQuadModel H g p =
      quadraticModel f₀ (WithLp.toLp 2 g) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) H)
        x (x + WithLp.toLp 2 p) := by
  rw [quadraticModel_add, trQuadModel_def, Matrix.inner_toEuclideanCLM]
  have hgp : ⟪WithLp.toLp 2 g, WithLp.toLp 2 p⟫_ℝ = g ⬝ᵥ p := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    exact dotProduct_comm p g
  rw [hgp]
  ring

/-- Specialization of `add_trQuadModel_eq_quadraticModel` at zero offset `f₀ = 0` and origin
basepoint `x = 0`. -/
theorem trQuadModel_eq_quadraticModel (H : Matrix n n ℝ) (g p : n → ℝ) :
    trQuadModel H g p =
      quadraticModel 0 (WithLp.toLp 2 g) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) H)
        0 (WithLp.toLp 2 p) := by
  simpa using add_trQuadModel_eq_quadraticModel 0 H g p 0

end ModelBridge

section InvPrecond

variable {n : Type*} [Fintype n]

/-- Direct inverse-preconditioned gradient step `-(Binv *ᵥ g)` for algorithms (such as inverse BFGS,
Adam, or Adagrad) that store and apply an inverse preconditioner `Binv` directly. -/
def invPrecondDir (Binv : Matrix n n ℝ) (g : n → ℝ) : n → ℝ :=
  -(Binv *ᵥ g)

/-- Definitional formula for `Optimization.invPrecondDir`. -/
theorem invPrecondDir_def (Binv : Matrix n n ℝ) (g : n → ℝ) :
    invPrecondDir Binv g = -(Binv *ᵥ g) := rfl

@[simp, grind =]
theorem invPrecondDir_apply (Binv : Matrix n n ℝ) (g : n → ℝ) (i : n) :
    invPrecondDir Binv g i = -(Binv *ᵥ g) i := rfl

@[simp]
theorem invPrecondDir_zero_right (Binv : Matrix n n ℝ) :
    invPrecondDir Binv 0 = 0 := by
  simp [invPrecondDir_def]

/-- For a diagonal inverse preconditioner `Matrix.diagonal d`, `invPrecondDir` acts entrywise as
`fun i ↦ -(d i * g i)`. -/
@[simp, grind =]
theorem invPrecondDir_diagonal [DecidableEq n] (d g : n → ℝ) :
    invPrecondDir (Matrix.diagonal d) g = fun i ↦ -(d i * g i) := by
  ext i
  rw [invPrecondDir_apply, Matrix.mulVec_diagonal]

/-- Coordinate evaluation of `Optimization.invPrecondDir` on a diagonal matrix. -/
theorem invPrecondDir_diagonal_apply [DecidableEq n] (d g : n → ℝ) (i : n) :
    invPrecondDir (Matrix.diagonal d) g i = -(d i * g i) :=
  congr_fun (invPrecondDir_diagonal d g) i

end InvPrecond

section PrimalPrecond

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Primal preconditioned gradient (Newton-type) step `-(H⁻¹ *ᵥ g)` associated with curvature
matrix `H` and gradient `g`. -/
noncomputable def precondNewtonDir (H : Matrix n n ℝ) (g : n → ℝ) : n → ℝ :=
  -(H⁻¹ *ᵥ g)

/-- Definitional formula for `Optimization.precondNewtonDir`. -/
theorem precondNewtonDir_def (H : Matrix n n ℝ) (g : n → ℝ) :
    precondNewtonDir H g = -(H⁻¹ *ᵥ g) := rfl

@[simp, grind =]
theorem precondNewtonDir_apply (H : Matrix n n ℝ) (g : n → ℝ) (i : n) :
    precondNewtonDir H g i = -(H⁻¹ *ᵥ g) i := rfl

@[simp]
theorem precondNewtonDir_zero_right (H : Matrix n n ℝ) :
    precondNewtonDir H 0 = 0 := by
  simp [precondNewtonDir_def]

/-- Relation between primal and inverse-stored preconditioned steps:
`precondNewtonDir H g = invPrecondDir H⁻¹ g`. -/
theorem precondNewtonDir_eq_invPrecondDir (H : Matrix n n ℝ) (g : n → ℝ) :
    precondNewtonDir H g = invPrecondDir H⁻¹ g := rfl

/-- With the identity preconditioner `H = 1`, `precondNewtonDir` reduces to the steepest-descent
direction `-g`. -/
@[simp]
theorem precondNewtonDir_one (g : n → ℝ) :
    precondNewtonDir (1 : Matrix n n ℝ) g = -g := by
  simp [precondNewtonDir_def]

/-- BFGS primal-to-inverse preconditioned step bridge: for positive definite `H` and positive
curvature `0 < w ⬝ᵥ d`, the primal BFGS Newton direction coincides with the direct inverse-BFGS
preconditioned direction. -/
theorem precondNewtonDir_bfgsUpdate {H : Matrix n n ℝ} {d w : n → ℝ}
    (hH : H.PosDef) (hwd : 0 < w ⬝ᵥ d) (g : n → ℝ) :
    precondNewtonDir (bfgsUpdate H d w) g = invPrecondDir (bfgsInvUpdate H⁻¹ d w) g := by
  have hd : d ≠ 0 := fun hd0 ↦ by simp [hd0] at hwd
  rw [precondNewtonDir_def, invPrecondDir_def, inv_bfgsUpdate hH hd hwd]

/-- For nonsingular `H`, `precondNewtonDir H g` solves the linear Newton system `H *ᵥ p = -g`. -/
theorem mulVec_precondNewtonDir {H : Matrix n n ℝ} (hDet : IsUnit H.det) (g : n → ℝ) :
    H *ᵥ precondNewtonDir H g = -g := by
  rw [precondNewtonDir_def, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv H hDet, one_mulVec]

/-- First-order stationarity `g + H *ᵥ precondNewtonDir H g = 0` for any nonsingular matrix `H`. -/
theorem grad_add_mulVec_precondNewtonDir {H : Matrix n n ℝ} (hDet : IsUnit H.det) (g : n → ℝ) :
    g + H *ᵥ precondNewtonDir H g = 0 := by
  rw [mulVec_precondNewtonDir hDet, add_neg_cancel]

/-- Value of the homogeneous quadratic model `trQuadModel H g` at `precondNewtonDir H g` when `H`
is nonsingular: `-(1 / 2) * (g ⬝ᵥ (H⁻¹ *ᵥ g))`. -/
theorem trQuadModel_precondNewtonDir {H : Matrix n n ℝ} (hDet : IsUnit H.det) (g : n → ℝ) :
    trQuadModel H g (precondNewtonDir H g) = -(1 / 2 : ℝ) * (g ⬝ᵥ (H⁻¹ *ᵥ g)) := by
  rw [trQuadModel_def, mulVec_precondNewtonDir hDet, precondNewtonDir_def, dotProduct_neg,
    neg_dotProduct_neg, dotProduct_comm (H⁻¹ *ᵥ g) g]
  ring

/-- **Completion of squares** for `trQuadModel H g` when `H` is symmetric and nonsingular. -/
theorem trQuadModel_eq_complSq {H : Matrix n n ℝ} (hSymm : H.IsSymm) (hDet : IsUnit H.det)
    (g p : n → ℝ) :
    trQuadModel H g p =
      -(1 / 2 : ℝ) * (g ⬝ᵥ (H⁻¹ *ᵥ g)) +
        (1 / 2 : ℝ) * ((p - precondNewtonDir H g) ⬝ᵥ (H *ᵥ (p - precondNewtonDir H g))) := by
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hdiff := trQuadModel_sub_eq_of_isHermitian hHerm g (precondNewtonDir H g) p
  have hstat : H *ᵥ precondNewtonDir H g + g = 0 := by
    rw [add_comm, grad_add_mulVec_precondNewtonDir hDet]
  rw [hstat, zero_dotProduct, zero_add, trQuadModel_precondNewtonDir hDet] at hdiff
  linarith

/-- **Completion of squares** for the affine-shifted quadratic model `f₀ + trQuadModel H g p` when
`H` is symmetric and nonsingular. -/
theorem add_trQuadModel_eq_complSq (f₀ : ℝ) {H : Matrix n n ℝ} (hSymm : H.IsSymm)
    (hDet : IsUnit H.det) (g p : n → ℝ) :
    f₀ + trQuadModel H g p =
      (f₀ - (1 / 2 : ℝ) * (g ⬝ᵥ (H⁻¹ *ᵥ g))) +
        (1 / 2 : ℝ) * ((p - precondNewtonDir H g) ⬝ᵥ (H *ᵥ (p - precondNewtonDir H g))) := by
  rw [trQuadModel_eq_complSq hSymm hDet]
  ring

/-- Global optimality bound: when `H` is positive definite, `precondNewtonDir H g` minimizes
`trQuadModel H g` over all `p : n → ℝ`. -/
theorem trQuadModel_precondNewtonDir_le {H : Matrix n n ℝ} (hH : H.PosDef) (g p : n → ℝ) :
    trQuadModel H g (precondNewtonDir H g) ≤ trQuadModel H g p := by
  have hDet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  rw [trQuadModel_precondNewtonDir hDet, trQuadModel_eq_complSq hH.isHermitian.isSymm hDet]
  have hnn : 0 ≤ (p - precondNewtonDir H g) ⬝ᵥ (H *ᵥ (p - precondNewtonDir H g)) := by
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Strict global optimality: when `H` is positive definite and `p ≠ precondNewtonDir H g`,
`trQuadModel H g (precondNewtonDir H g) < trQuadModel H g p`. -/
theorem trQuadModel_lt_of_ne_precondNewtonDir {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ)
    {p : n → ℝ} (hp : p ≠ precondNewtonDir H g) :
    trQuadModel H g (precondNewtonDir H g) < trQuadModel H g p := by
  have hDet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  rw [trQuadModel_precondNewtonDir hDet, trQuadModel_eq_complSq hH.isHermitian.isSymm hDet]
  have hpos : 0 < (p - precondNewtonDir H g) ⬝ᵥ (H *ᵥ (p - precondNewtonDir H g)) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hp)
  linarith

/-- Unique global minimizer characterization: for positive definite `H`, `trQuadModel H g p`
attains the minimum value `trQuadModel H g (precondNewtonDir H g)` if and only if
`p = precondNewtonDir H g`. -/
theorem trQuadModel_eq_min_iff_eq_precondNewtonDir {H : Matrix n n ℝ} (hH : H.PosDef)
    (g p : n → ℝ) :
    trQuadModel H g p = trQuadModel H g (precondNewtonDir H g) ↔ p = precondNewtonDir H g := by
  refine ⟨fun heq ↦ ?_, fun hp ↦ congrArg (trQuadModel H g) hp⟩
  by_contra hp
  exact (trQuadModel_lt_of_ne_precondNewtonDir hH g hp).ne' heq

/-- For positive definite `H`, `trQuadModel H g (precondNewtonDir H g)` is the least element of the
range of `trQuadModel H g`. -/
theorem isLeast_range_trQuadModel {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) :
    IsLeast (Set.range (trQuadModel H g)) (trQuadModel H g (precondNewtonDir H g)) := by
  refine ⟨⟨precondNewtonDir H g, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact trQuadModel_precondNewtonDir_le hH g p

/-- For positive definite `H`, `f₀ + trQuadModel H g (precondNewtonDir H g)` is the least element
of the range of the affine-shifted quadratic model `fun p ↦ f₀ + trQuadModel H g p`. -/
theorem isLeast_range_add_trQuadModel (f₀ : ℝ) {H : Matrix n n ℝ} (hH : H.PosDef) (g : n → ℝ) :
    IsLeast (Set.range fun p ↦ f₀ + trQuadModel H g p)
      (f₀ + trQuadModel H g (precondNewtonDir H g)) := by
  refine ⟨⟨precondNewtonDir H g, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  linarith [trQuadModel_precondNewtonDir_le hH g p]

/-- Strict directional descent: when `H` is positive definite and `g ≠ 0`,
`g ⬝ᵥ precondNewtonDir H g < 0`. -/
theorem dotProduct_precondNewtonDir_lt_zero {H : Matrix n n ℝ} (hH : H.PosDef) {g : n → ℝ}
    (hg : g ≠ 0) :
    g ⬝ᵥ precondNewtonDir H g < 0 := by
  rw [precondNewtonDir_def]
  exact dotProduct_neg_inv_mulVec_lt_zero hH hg

/-- Positive predicted decrease `0 < trPredDec H g (precondNewtonDir H g)` when `H` is positive
definite and `g ≠ 0`. -/
theorem trPredDec_precondNewtonDir_pos {H : Matrix n n ℝ} (hH : H.PosDef) {g : n → ℝ}
    (hg : g ≠ 0) :
    0 < trPredDec H g (precondNewtonDir H g) := by
  have hDet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  rw [trPredDec_def, trQuadModel_precondNewtonDir hDet]
  have hpos : 0 < g ⬝ᵥ (H⁻¹ *ᵥ g) := by
    simpa only [star_trivial] using hH.inv.dotProduct_mulVec_pos hg
  linarith

end PrimalPrecond

section NegativeCurvatureSharpness

/-- **Hypothesis sharpness (negative curvature)**: if `H` admits a negative-curvature direction
`v ⬝ᵥ (H *ᵥ v) < 0`, then `trQuadModel H g` is unbounded below on `n → ℝ`. -/
theorem not_bddBelow_range_trQuadModel_of_neg_curv {n : Type*} [Fintype n] {H : Matrix n n ℝ}
    (g : n → ℝ) (hneg : ∃ v : n → ℝ, v ⬝ᵥ (H *ᵥ v) < 0) :
    ¬ BddBelow (Set.range (trQuadModel H g)) := by
  rintro ⟨B, hB⟩
  rcases hneg with ⟨v, hv⟩
  set c : ℝ := -(1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v))
  have hc : 0 < c := by dsimp [c]; linarith
  have hbound : ∀ t : ℝ, B ≤ -c * t ^ 2 := fun t ↦ by
    have hpos_t : B ≤ trQuadModel H g (t • v) := hB ⟨t • v, rfl⟩
    have hneg_t : B ≤ trQuadModel H g ((-t) • v) := hB ⟨(-t) • v, rfl⟩
    rw [trQuadModel_smul] at hpos_t hneg_t
    dsimp [c]
    linarith [show (-t) ^ 2 = t ^ 2 by ring]
  let t : ℝ := max 1 ((1 - B) / c)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htB : (1 - B) / c ≤ t := le_max_right _ _
  have hsq : t ≤ t ^ 2 := by nlinarith
  have hct : 1 - B ≤ t * c := (div_le_iff₀ hc).mp htB
  have hct2 : t * c ≤ t ^ 2 * c := mul_le_mul_of_nonneg_right hsq hc.le
  nlinarith [hbound t]

/-- **Hypothesis sharpness (affine-shifted model)**: if `H` admits a negative-curvature direction
`v ⬝ᵥ (H *ᵥ v) < 0`, then `fun p ↦ f₀ + trQuadModel H g p` is unbounded below on `n → ℝ`. -/
theorem not_bddBelow_range_add_trQuadModel_of_neg_curv {n : Type*} [Fintype n] (f₀ : ℝ)
    {H : Matrix n n ℝ} (g : n → ℝ) (hneg : ∃ v : n → ℝ, v ⬝ᵥ (H *ᵥ v) < 0) :
    ¬ BddBelow (Set.range fun p ↦ f₀ + trQuadModel H g p) := by
  rintro ⟨B, hB⟩
  refine not_bddBelow_range_trQuadModel_of_neg_curv (H := H) g hneg ⟨B - f₀, ?_⟩
  rintro _ ⟨p, rfl⟩
  linarith [hB ⟨p, rfl⟩]

/-- Concrete 2D counterexample (`Fin 2 → ℝ`): there exist a symmetric nonsingular matrix `H` and
nonzero gradient `g` such that `precondNewtonDir H g` satisfies the first-order stationarity
equation `g + H *ᵥ precondNewtonDir H g = 0` yet is not a global minimizer of `trQuadModel H g`
(and `trQuadModel H g` is unbounded below). -/
theorem exists_indefinite_stationary_not_isMinOn_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ),
      H.IsSymm ∧ IsUnit H.det ∧ g + H *ᵥ precondNewtonDir H g = 0 ∧
        ¬ IsMinOn (trQuadModel H g) Set.univ (precondNewtonDir H g) ∧
        ¬ BddBelow (Set.range (trQuadModel H g)) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -1]
  let g : Fin 2 → ℝ := ![(1 : ℝ), 1]
  have hSymm : H.IsSymm := Matrix.isSymm_diagonal _
  have hDet_eq : H.det = -1 := by
    simp [H, Matrix.det_diagonal, Fin.prod_univ_two]
  have hDet : IsUnit H.det := by
    rw [hDet_eq]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hneg : ∃ v : Fin 2 → ℝ, v ⬝ᵥ (H *ᵥ v) < 0 := by
    refine ⟨![(0 : ℝ), 1], ?_⟩
    simp [H, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hnot_bdd : ¬ BddBelow (Set.range (trQuadModel H g)) :=
    not_bddBelow_range_trQuadModel_of_neg_curv g hneg
  refine ⟨H, g, hSymm, hDet, grad_add_mulVec_precondNewtonDir hDet g, ?_, hnot_bdd⟩
  intro hmin
  refine hnot_bdd ⟨trQuadModel H g (precondNewtonDir H g), ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hmin (Set.mem_univ p)

end NegativeCurvatureSharpness

end PreconditionedQuadraticModel

/-! ### Section 3.3 & Section 7.1: Gauss–Newton, Levenberg–Marquardt, and Conditioning -/

section GaussNewtonAndLevenbergMarquardt

section NormalEquations

/-- Gauss–Newton approximate Hessian `Jᵀ * J` associated with a Jacobian matrix
`J : Matrix m n ℝ`. -/
def gaussNewtonHessian {m n : Type*} [Fintype m] (J : Matrix m n ℝ) : Matrix n n ℝ :=
  Jᵀ * J

/-- Definitional formula for `Optimization.gaussNewtonHessian`. -/
theorem gaussNewtonHessian_def {m n : Type*} [Fintype m] (J : Matrix m n ℝ) :
    gaussNewtonHessian J = Jᵀ * J := rfl

@[simp, grind =]
theorem gaussNewtonHessian_apply {m n : Type*} [Fintype m] (J : Matrix m n ℝ) (i j : n) :
    gaussNewtonHessian J i j = (Jᵀ * J) i j := rfl

@[simp]
theorem gaussNewtonHessian_zero {m n : Type*} [Fintype m] :
    gaussNewtonHessian (0 : Matrix m n ℝ) = 0 := by
  simp [gaussNewtonHessian_def]

/-- `gaussNewtonHessian J` is symmetric for every `J : Matrix m n ℝ`. -/
theorem isSymm_gaussNewtonHessian {m n : Type*} [Fintype m] (J : Matrix m n ℝ) :
    (gaussNewtonHessian J).IsSymm := by
  rw [IsSymm, gaussNewtonHessian_def, transpose_mul, transpose_transpose]

/-- `gaussNewtonHessian J` is positive semidefinite for every `J : Matrix m n ℝ`. -/
theorem posSemidef_gaussNewtonHessian {m n : Type*} [Fintype m] [Finite n] (J : Matrix m n ℝ) :
    (gaussNewtonHessian J).PosSemidef := by
  rw [gaussNewtonHessian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self J

/-- Inverse of `gaussNewtonHessian J` for a nonsingular square Jacobian `J : Matrix n n ℝ`:
`(gaussNewtonHessian J)⁻¹ = J⁻¹ * (J⁻¹)ᵀ`. -/
theorem inv_gaussNewtonHessian_of_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : IsUnit J.det) :
    (gaussNewtonHessian J)⁻¹ = J⁻¹ * (J⁻¹)ᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [gaussNewtonHessian_def, Matrix.mul_assoc, ← Matrix.mul_assoc J,
    Matrix.mul_nonsing_inv J hJ, Matrix.one_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul J hJ, Matrix.transpose_one]

/-- When `J : Matrix n n ℝ` is square and nonsingular, the Gauss–Newton preconditioned direction
`precondNewtonDir (gaussNewtonHessian J) (Jᵀ *ᵥ r)` collapses to the Newton direction
`-(J⁻¹ *ᵥ r)` (`precondNewtonDir J r`). -/
theorem precondNewtonDir_gaussNewtonHessian_eq_of_isUnit_det {n : Type*} [Fintype n]
    [DecidableEq n] {J : Matrix n n ℝ} (hJ : IsUnit J.det) (r : n → ℝ) :
    precondNewtonDir (gaussNewtonHessian J) (Jᵀ *ᵥ r) = -(J⁻¹ *ᵥ r) := by
  rw [precondNewtonDir_def, inv_gaussNewtonHessian_of_isUnit_det hJ, mulVec_mulVec,
    Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv J hJ, Matrix.transpose_one,
    Matrix.mul_one]

/-- Levenberg–Marquardt damped normal-equation matrix `Jᵀ * J + lam • 1` (`LM1` system matrix). -/
def lmNormalMatrix {m n : Type*} [Fintype m] [DecidableEq n] (J : Matrix m n ℝ) (lam : ℝ) :
    Matrix n n ℝ :=
  Jᵀ * J + lam • 1

/-- Definitional formula for `Optimization.lmNormalMatrix`. -/
theorem lmNormalMatrix_def {m n : Type*} [Fintype m] [DecidableEq n] (J : Matrix m n ℝ)
    (lam : ℝ) :
    lmNormalMatrix J lam = Jᵀ * J + lam • 1 := rfl

@[simp, grind =]
theorem lmNormalMatrix_apply {m n : Type*} [Fintype m] [DecidableEq n] (J : Matrix m n ℝ)
    (lam : ℝ) (i j : n) :
    lmNormalMatrix J lam i j = (Jᵀ * J) i j + (lam • (1 : Matrix n n ℝ)) i j := rfl

/-- At zero damping `lam = 0`, `lmNormalMatrix J 0` reduces to `gaussNewtonHessian J`. -/
@[simp]
theorem lmNormalMatrix_zero_damping {m n : Type*} [Fintype m] [DecidableEq n]
    (J : Matrix m n ℝ) :
    lmNormalMatrix J 0 = gaussNewtonHessian J := by
  simp [lmNormalMatrix_def, gaussNewtonHessian_def]

/-- For every `0 < lam`, `lmNormalMatrix J lam` is symmetric positive definite. -/
theorem posDef_lmNormalMatrix {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (lmNormalMatrix J lam).PosDef := by
  rw [lmNormalMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posDef_conjTranspose_mul_self_add_smul_one J hlam

/-- For every `0 < lam`, `lmNormalMatrix J lam` is nonsingular (`IsUnit`). -/
theorem isUnit_lmNormalMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (lmNormalMatrix J lam) :=
  (posDef_lmNormalMatrix J hlam).isUnit

/-- Levenberg–Marquardt normal-equation step `-((Jᵀ * J + lam • 1)⁻¹ *ᵥ (Jᵀ *ᵥ r))` (`LM1`). -/
noncomputable def lmNormalStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) : n → ℝ :=
  -((lmNormalMatrix J lam)⁻¹ *ᵥ (Jᵀ *ᵥ r))

/-- Definitional formula for `Optimization.lmNormalStep`. -/
theorem lmNormalStep_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    lmNormalStep J r lam = -((lmNormalMatrix J lam)⁻¹ *ᵥ (Jᵀ *ᵥ r)) := rfl

@[simp, grind =]
theorem lmNormalStep_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) (i : n) :
    lmNormalStep J r lam i = -((lmNormalMatrix J lam)⁻¹ *ᵥ (Jᵀ *ᵥ r)) i := rfl

/-- `lmNormalStep` is the preconditioned gradient direction `precondNewtonDir` with curvature
matrix `lmNormalMatrix J lam` and Gauss–Newton gradient `Jᵀ *ᵥ r`. -/
theorem lmNormalStep_eq_precondNewtonDir {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    lmNormalStep J r lam = precondNewtonDir (lmNormalMatrix J lam) (Jᵀ *ᵥ r) := rfl

@[simp]
theorem lmNormalStep_zero_res {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (lam : ℝ) :
    lmNormalStep J 0 lam = 0 := by
  simp [lmNormalStep_def]

/-- Direct bridge to `Matrix.tikhonovMatrix`:
`lmNormalStep J r lam = -(J.tikhonovMatrix lam *ᵥ r)`. -/
theorem lmNormalStep_eq_neg_tikhonovMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    lmNormalStep J r lam = -(J.tikhonovMatrix lam *ᵥ r) := by
  rw [lmNormalStep_def, Matrix.tikhonovMatrix_def, lmNormalMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, mulVec_mulVec]
  simp

/-- For `0 < lam`, `lmNormalStep J r lam` solves the Levenberg–Marquardt normal equations
`lmNormalMatrix J lam *ᵥ p = -(Jᵀ *ᵥ r)`. -/
theorem lmNormalMatrix_mulVec_lmNormalStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lmNormalMatrix J lam *ᵥ lmNormalStep J r lam = -(Jᵀ *ᵥ r) := by
  have hDet : IsUnit (lmNormalMatrix J lam).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_lmNormalMatrix J hlam)
  exact mulVec_precondNewtonDir hDet (Jᵀ *ᵥ r)

/-- Unique normal-equation characterization (`LM1`): for `0 < lam`, a step `p` satisfies
`lmNormalMatrix J lam *ᵥ p = -(Jᵀ *ᵥ r)` if and only if `p = lmNormalStep J r lam`. -/
theorem lmNormalMatrix_mulVec_eq_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (p : n → ℝ) :
    lmNormalMatrix J lam *ᵥ p = -(Jᵀ *ᵥ r) ↔ p = lmNormalStep J r lam := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ lmNormalMatrix_mulVec_lmNormalStep J r hlam⟩
  have hDet : IsUnit (lmNormalMatrix J lam).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_lmNormalMatrix J hlam)
  calc
    p = ((lmNormalMatrix J lam)⁻¹ * lmNormalMatrix J lam) *ᵥ p := by
      rw [Matrix.nonsing_inv_mul _ hDet, one_mulVec]
    _ = (lmNormalMatrix J lam)⁻¹ *ᵥ (lmNormalMatrix J lam *ᵥ p) := (mulVec_mulVec _ _ _).symm
    _ = lmNormalStep J r lam := by rw [h, mulVec_neg, lmNormalStep_def]

end NormalEquations

section AugmentedLeastSquares

/-- Augmented `(m ⊕ n) × n` Levenberg–Marquardt Jacobian matrix stacking `J` above `√lam • 1`
(`LM2` formulation). -/
noncomputable def lmAugMatrix {m n : Type*} [DecidableEq n] (J : Matrix m n ℝ) (lam : ℝ) :
    Matrix (m ⊕ n) n ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ J i j) (fun i j ↦ (Real.sqrt lam • (1 : Matrix n n ℝ)) i j))

/-- Definitional formula for `Optimization.lmAugMatrix`. -/
theorem lmAugMatrix_def {m n : Type*} [DecidableEq n] (J : Matrix m n ℝ) (lam : ℝ) :
    lmAugMatrix J lam =
      Matrix.of (Sum.elim (fun i j ↦ J i j)
        (fun i j ↦ (Real.sqrt lam • (1 : Matrix n n ℝ)) i j)) := rfl

@[simp, grind =]
theorem lmAugMatrix_inl {m n : Type*} [DecidableEq n] (J : Matrix m n ℝ) (lam : ℝ) (i : m)
    (j : n) :
    lmAugMatrix J lam (Sum.inl i) j = J i j := rfl

@[simp, grind =]
theorem lmAugMatrix_inr {m n : Type*} [DecidableEq n] (J : Matrix m n ℝ) (lam : ℝ) (i j : n) :
    lmAugMatrix J lam (Sum.inr i) j = (Real.sqrt lam • (1 : Matrix n n ℝ)) i j := rfl

/-- Augmented right-hand-side target `Sum.elim (-r) 0 : m ⊕ n → ℝ` for the `LM2` linear
least-squares subproblem. -/
def lmAugRhs {m n : Type*} (r : m → ℝ) : m ⊕ n → ℝ :=
  Sum.elim (-r) 0

/-- Definitional formula for `Optimization.lmAugRhs`. -/
theorem lmAugRhs_def {m n : Type*} (r : m → ℝ) :
    (lmAugRhs r : m ⊕ n → ℝ) = Sum.elim (-r) 0 := rfl

@[simp, grind =]
theorem lmAugRhs_inl {m n : Type*} (r : m → ℝ) (i : m) :
    (lmAugRhs r : m ⊕ n → ℝ) (Sum.inl i) = -r i := rfl

@[simp, grind =]
theorem lmAugRhs_inr {m n : Type*} (r : m → ℝ) (j : n) :
    (lmAugRhs r : m ⊕ n → ℝ) (Sum.inr j) = 0 := rfl

/-- Gram identity for the `LM2` augmented matrix: when `0 ≤ lam`,
`(lmAugMatrix J lam)ᵀ * lmAugMatrix J lam = lmNormalMatrix J lam`. -/
theorem transpose_lmAugMatrix_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lmAugMatrix J lam)ᵀ * lmAugMatrix J lam = lmNormalMatrix J lam := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, lmNormalMatrix_apply]
  have htop : (∑ a : m, (lmAugMatrix J lam)ᵀ i (Sum.inl a) * lmAugMatrix J lam (Sum.inl a) j) =
      (Jᵀ * J) i j := by
    simp [Matrix.mul_apply]
  have hbot : (∑ b : n, (lmAugMatrix J lam)ᵀ i (Sum.inr b) * lmAugMatrix J lam (Sum.inr b) j) =
      (lam • (1 : Matrix n n ℝ)) i j := by
    have h1 : (1 : Matrix n n ℝ) * (1 : Matrix n n ℝ) = 1 := Matrix.one_mul 1
    calc
      (∑ b : n, (lmAugMatrix J lam)ᵀ i (Sum.inr b) * lmAugMatrix J lam (Sum.inr b) j)
          = Real.sqrt lam * Real.sqrt lam * ∑ b : n, (1 : Matrix n n ℝ) b i *
              (1 : Matrix n n ℝ) b j := by
            simp only [transpose_apply, lmAugMatrix_inr, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            ring
      _ = lam * ((1 : Matrix n n ℝ)ᵀ * (1 : Matrix n n ℝ)) i j := by
            rw [Real.mul_self_sqrt hlam, Matrix.mul_apply]
            simp
      _ = (lam • (1 : Matrix n n ℝ)) i j := by
            rw [transpose_one, h1, Matrix.smul_apply, smul_eq_mul]
  rw [htop, hbot]

/-- Right-hand-side projection identity for `LM2`:
`(lmAugMatrix J lam)ᵀ *ᵥ lmAugRhs r = -(Jᵀ *ᵥ r)`. -/
theorem transpose_lmAugMatrix_mulVec_lmAugRhs {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) (r : m → ℝ) (lam : ℝ) :
    (lmAugMatrix J lam)ᵀ *ᵥ lmAugRhs r = -(Jᵀ *ᵥ r) := by
  ext j
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Exact squared Euclidean residual identity for `LM2`**: for `0 ≤ lam` and every
`p : EuclideanSpace ℝ n`,
`‖(lmAugMatrix J lam).toEuclideanLin p - WithLp.toLp 2 (lmAugRhs r)‖ ^ 2 =
  ‖J.toEuclideanLin p + WithLp.toLp 2 r‖ ^ 2 + lam * ‖p‖ ^ 2`. -/
theorem norm_lmAugMatrix_sub_lmAugRhs_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p : EuclideanSpace ℝ n) :
    ‖(lmAugMatrix J lam).toEuclideanLin p - WithLp.toLp 2 (lmAugRhs r)‖ ^ 2 =
      ‖J.toEuclideanLin p + WithLp.toLp 2 r‖ ^ 2 + lam * ‖p‖ ^ 2 := by
  set z : EuclideanSpace ℝ (m ⊕ n) :=
    (lmAugMatrix J lam).toEuclideanLin p - WithLp.toLp 2 (lmAugRhs r)
  set w : EuclideanSpace ℝ m := J.toEuclideanLin p + WithLp.toLp 2 r
  rw [EuclideanSpace.norm_sq_eq (x := z), Fintype.sum_sum_type,
    EuclideanSpace.norm_sq_eq (x := w), EuclideanSpace.norm_sq_eq (x := p)]
  have htop : ∀ i : m, z.ofLp (Sum.inl i) = w.ofLp i := fun i ↦ by
    simp [z, w, toLpLin_apply, mulVec, dotProduct]
  have hbot : ∀ j : n, z.ofLp (Sum.inr j) = Real.sqrt lam * p.ofLp j := fun j ↦ by
    have hmul : ((Real.sqrt lam • (1 : Matrix n n ℝ)) *ᵥ p.ofLp) j = Real.sqrt lam * p.ofLp j := by
      rw [smul_mulVec, one_mulVec]
      rfl
    simpa [z, toLpLin_apply, mulVec, dotProduct] using hmul
  change (∑ i : m, ‖z.ofLp (Sum.inl i)‖ ^ 2) + ∑ j : n, ‖z.ofLp (Sum.inr j)‖ ^ 2 =
    (∑ i : m, ‖w.ofLp i‖ ^ 2) + lam * ∑ j : n, ‖p.ofLp j‖ ^ 2
  simp_rw [htop, hbot, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hlam,
    ← Finset.mul_sum]

/-- Bridge between the `LM2` augmented least-squares residual and `Matrix.tikhonovObjective`: for
`0 ≤ lam`, the squared `LM2` residual equals `J.tikhonovObjective (WithLp.toLp 2 (-r)) lam p`. -/
theorem norm_lmAugMatrix_sub_lmAugRhs_sq_eq_tikhonovObjective {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : EuclideanSpace ℝ n) :
    ‖(lmAugMatrix J lam).toEuclideanLin p - WithLp.toLp 2 (lmAugRhs r)‖ ^ 2 =
      J.tikhonovObjective (WithLp.toLp 2 (-r)) lam p := by
  rw [norm_lmAugMatrix_sub_lmAugRhs_sq J r hlam p, Matrix.tikhonovObjective_def]
  have hsub : J.toEuclideanLin p - WithLp.toLp 2 (-r) = J.toEuclideanLin p + WithLp.toLp 2 r := by
    ext i
    simp [sub_neg_eq_add]
  rw [hsub]

/-- **Equivalence of `LM2` and the damped normal equations (`LM1`)** for all `0 ≤ lam`: `p` is a
Euclidean least-squares minimizer of `(lmAugMatrix J lam, WithLp.toLp 2 (lmAugRhs r))` if and only
if `lmNormalMatrix J lam *ᵥ p.ofLp = -(Jᵀ *ᵥ r)`. -/
theorem isLeastSquaresSol_lmAugMatrix_iff_normal_mulVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : EuclideanSpace ℝ n) :
    (lmAugMatrix J lam).IsLeastSquaresSol (WithLp.toLp 2 (lmAugRhs r)) p ↔
      lmNormalMatrix J lam *ᵥ p.ofLp = -(Jᵀ *ᵥ r) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_lmAugMatrix_mul_self J hlam]
  change _ = (lmAugMatrix J lam)ᵀ *ᵥ lmAugRhs r ↔ _
  rw [transpose_lmAugMatrix_mulVec_lmAugRhs]

/-- **Exact `LM1`/`LM2` solution equivalence** for `0 < lam`: `p` solves the augmented linear
least-squares problem `(lmAugMatrix J lam, WithLp.toLp 2 (lmAugRhs r))` if and only if
`p.ofLp = lmNormalStep J r lam`. -/
theorem isLeastSquaresSol_lmAugMatrix_iff_eq_lmNormalStep {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) (r : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ n) :
    (lmAugMatrix J lam).IsLeastSquaresSol (WithLp.toLp 2 (lmAugRhs r)) p ↔
      p.ofLp = lmNormalStep J r lam :=
  (isLeastSquaresSol_lmAugMatrix_iff_normal_mulVec J r hlam.le p).trans
    (lmNormalMatrix_mulVec_eq_iff J r hlam p.ofLp)

end AugmentedLeastSquares

section GramConditioning

/-- **Gram spectral-norm squaring**: for any rectangular Jacobian `J : Matrix m n ℝ`, the Euclidean
operator norm of `gaussNewtonHessian J = Jᵀ * J` equals the square of the Euclidean operator norm
of `J`. -/
theorem norm_gaussNewtonHessian_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) :
    ‖LinearMap.toContinuousLinearMap (gaussNewtonHessian J).toEuclideanLin‖ =
      ‖LinearMap.toContinuousLinearMap J.toEuclideanLin‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  change ‖gaussNewtonHessian J‖ = ‖J‖ ^ 2
  rw [gaussNewtonHessian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- **Inverse Gram spectral-norm squaring**: for a nonsingular square Jacobian `J : Matrix n n ℝ`,
the Euclidean operator norm of `(gaussNewtonHessian J)⁻¹` equals the square of the Euclidean
operator norm of `J⁻¹`. -/
theorem norm_inv_gaussNewtonHessian_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : IsUnit J.det) :
    ‖LinearMap.toContinuousLinearMap (gaussNewtonHessian J)⁻¹.toEuclideanLin‖ =
      ‖LinearMap.toContinuousLinearMap J⁻¹.toEuclideanLin‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  change ‖(gaussNewtonHessian J)⁻¹‖ = ‖J⁻¹‖ ^ 2
  have hinv : (gaussNewtonHessian J)⁻¹ = (J⁻¹)ᴴᴴ * (J⁻¹)ᴴ := by
    rw [inv_gaussNewtonHessian_of_isUnit_det hJ, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hinv, Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose, sq]

/-- **Gram condition-number squaring theorem**: for any nonsingular square Jacobian
`J : Matrix n n ℝ`, the Euclidean 2-norm condition number of `gaussNewtonHessian J = Jᵀ * J` is the
exact square of the Euclidean 2-norm condition number of `J`. -/
theorem cond_gaussNewtonHessian_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : IsUnit J.det) :
    ‖LinearMap.toContinuousLinearMap (gaussNewtonHessian J).toEuclideanLin‖ *
        ‖LinearMap.toContinuousLinearMap (gaussNewtonHessian J)⁻¹.toEuclideanLin‖ =
      (‖LinearMap.toContinuousLinearMap J.toEuclideanLin‖ *
        ‖LinearMap.toContinuousLinearMap J⁻¹.toEuclideanLin‖) ^ 2 := by
  rw [norm_gaussNewtonHessian_toEuclideanLin, norm_inv_gaussNewtonHessian_toEuclideanLin hJ]
  ring

/-- Spectral norm relation between the `LM2` augmented matrix `lmAugMatrix J lam` and the `LM1`
normal matrix `lmNormalMatrix J lam`: for `0 ≤ lam`,
`‖lmAugMatrix J lam‖ ^ 2 = ‖lmNormalMatrix J lam‖` in the Euclidean operator norm. -/
theorem norm_lmAugMatrix_sq_eq_norm_lmNormalMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖LinearMap.toContinuousLinearMap (lmAugMatrix J lam).toEuclideanLin‖ ^ 2 =
      ‖LinearMap.toContinuousLinearMap (lmNormalMatrix J lam).toEuclideanLin‖ := by
  open scoped Matrix.Norms.L2Operator in
  change ‖lmAugMatrix J lam‖ ^ 2 = ‖lmNormalMatrix J lam‖
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_lmAugMatrix_mul_self J hlam]

/-- Concrete 2D diagonal conditioning witness `J = Matrix.diagonal ![1, ε]` (`0 < ε`, `ε ≤ 1`):
`J` is nonsingular with Euclidean 2-norm condition number `ε⁻¹`, whereas `gaussNewtonHessian J` has
squared Euclidean 2-norm condition number `(ε⁻¹) ^ 2`. -/
theorem cond_gaussNewtonHessian_diagonal_fin2 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, ε]
    IsUnit J.det ∧
      ‖LinearMap.toContinuousLinearMap J.toEuclideanLin‖ *
        ‖LinearMap.toContinuousLinearMap J⁻¹.toEuclideanLin‖ = ε⁻¹ ∧
      ‖LinearMap.toContinuousLinearMap (gaussNewtonHessian J).toEuclideanLin‖ *
        ‖LinearMap.toContinuousLinearMap (gaussNewtonHessian J)⁻¹.toEuclideanLin‖ = (ε⁻¹) ^ 2 := by
  intro J
  have hDet : IsUnit J.det := by
    have hd : J.det = ε := by simp [J, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hd]
    exact isUnit_iff_ne_zero.mpr hε.ne'
  have hcondJ : ‖LinearMap.toContinuousLinearMap J.toEuclideanLin‖ *
      ‖LinearMap.toContinuousLinearMap J⁻¹.toEuclideanLin‖ = ε⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    change ‖J‖ * ‖J⁻¹‖ = ε⁻¹
    have hJinv : J⁻¹ = Matrix.diagonal ![(1 : ℝ), ε⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      have hvec : (fun i : Fin 2 ↦ (![(1 : ℝ), ε] i) * (![(1 : ℝ), ε⁻¹] i)) = fun _ ↦ 1 := by
        ext i
        fin_cases i <;> simp [hε.ne']
      rw [hvec, Matrix.diagonal_one]
    have hnormJ : ‖J‖ = 1 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [abs_of_pos hε, hε1]
      · simpa using norm_le_pi_norm ![(1 : ℝ), ε] 0
    have h1_le_inv : 1 ≤ ε⁻¹ := by
      have hmul : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
      have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
      nlinarith
    have hnormJinv : ‖J⁻¹‖ = ε⁻¹ := by
      rw [hJinv, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hε.le)).mpr fun i ↦ ?_
        fin_cases i <;> simp [abs_of_pos hε, h1_le_inv]
      · simpa [abs_of_pos hε] using norm_le_pi_norm ![(1 : ℝ), ε⁻¹] 1
    rw [hnormJ, hnormJinv, one_mul]
  refine ⟨hDet, hcondJ, ?_⟩
  rw [cond_gaussNewtonHessian_toEuclideanLin hDet, hcondJ]

end GramConditioning

end GaussNewtonAndLevenbergMarquardt

end Papers.arxiv_2402_09983
