module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Papers.arxiv_2402_09754.Breakdown
public import Papers.arxiv_2402_09754.SingularVectors

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

/-!
# Spherically Normalized SVD (SpSVD): Definitions, Algorithm, and Breakdown API

This module formalizes the core mathematical definitions, algorithm construction, and subspace
breakdown interfaces for Han, Kim, and Jung, *"Robust SVD Made Easy: A fast and reliable algorithm
for large-scale data analysis"* (`arXiv:2402.09754v1`).

## Main declarations

* **Normalization**: `normalizeVec`, `rowNormalize` (`\widetilde{X}_{row}`), `colNormalize`
  (`\widetilde{X}^{col}`), `rowNormalize_row`, `colNormalize_col`,
  `colNormalize_eq_rowNormalize_transpose`, `rowNormalize_transpose`, and spectral norm bounds.
* **Canonical singular subspaces**: `rightSingularVec`, `leftSingularVec`, `rightSingularSubspace`,
  `leftSingularSubspace`, `isRightSingularSubspace`, `isLeftSingularSubspace`, and
  `courantFischer_of_isRightSingularSubspace`.
* **SpSVD algorithm (`Algorithm 1`)**: `entrywiseL1Norm`, `rankOneMatrix`, `SpsvdResult`, `spsvd`,
  `spsvdRightSubspace`, `spsvdLeftSubspace`, `spsvd_orthonormal_v`, `spsvd_orthonormal_u`,
  `spsvdRightSubspace_eq_rightSingularSubspace_rowNormalize`,
  `spsvdLeftSubspace_eq_leftSingularSubspace_colNormalize`,
  `spsvdLeftSubspace_eq_spsvdRightSubspace_transpose`, and `spsvd_rankOne_v_eq`.
* **Breakdown & ELSVD (`Equation (4)`)**: `subspaceAngle_eq_principalAngles_zero`,
  `subspaceAngle_lt_pi_div_two_iff_disjoint`, `rowBreakdownPoint`, `colBreakdownPoint`,
  `elSvdObjective`, `elSvdFeasible`, `elSvd`, and `elSvdSubspaces`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open TauCeti.finiteGrassmannian

namespace Papers.arxiv_2402_09754

noncomputable section

/-! ### 1. Row and Column Euclidean Normalization -/

section Normalization

/-- Euclidean unit-norm scaling `x / ‖x‖₂` on `EuclideanSpace ℝ (Fin d)` (`0 ↦ 0`). -/
def normalizeVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (‖x‖⁻¹ : ℝ) • x

/-- Definitional expansion of `normalizeVec`. -/
theorem normalizeVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    normalizeVec x = (‖x‖⁻¹ : ℝ) • x := (rfl)

/-- Normalization of the zero vector is zero. -/
@[simp] theorem normalizeVec_zero {d : ℕ} :
    normalizeVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [normalizeVec_def]

/-- Norm formula `‖normalizeVec x‖ = if x = 0 then 0 else 1`. -/
theorem norm_normalizeVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖normalizeVec x‖ = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [ite_eq_right hx, normalizeVec_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Every nonzero vector normalizes to unit Euclidean norm. -/
theorem norm_normalizeVec_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖normalizeVec x‖ = 1 := by rw [norm_normalizeVec, ite_eq_right hx]

/-- Every normalized vector has Euclidean norm at most `1`. -/
theorem norm_normalizeVec_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖normalizeVec x‖ ≤ 1 := by rw [norm_normalizeVec]; split_ifs <;> simp

/-- Positive scalar multiplication leaves `normalizeVec` invariant. -/
theorem normalizeVec_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    normalizeVec (c • x) = normalizeVec x := by
  rw [normalizeVec_def, normalizeVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Negation commutes with `normalizeVec`. -/
theorem normalizeVec_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    normalizeVec (-x) = -normalizeVec x := by
  rw [normalizeVec_def, normalizeVec_def, norm_neg, smul_neg]

/-- Row-normalized matrix `\widetilde{X}_{row}` with rows `x_i / ‖x_i‖₂` (`0` if `x_i = 0`). -/
def rowNormalize {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (normalizeVec (WithLp.toLp 2 (X i))).ofLp j

/-- Definitional expansion of `rowNormalize`. -/
theorem rowNormalize_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    rowNormalize X = Matrix.of fun i j ↦ (normalizeVec (WithLp.toLp 2 (X i))).ofLp j := (rfl)

/-- Entrywise evaluation of `rowNormalize`. -/
@[simp] theorem rowNormalize_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) :
    rowNormalize X i j = (normalizeVec (WithLp.toLp 2 (X i))).ofLp j := (rfl)

/-- Row `i` of `rowNormalize X` in `EuclideanSpace` equals `normalizeVec (WithLp.toLp 2 (X i))`. -/
theorem rowNormalize_row {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    WithLp.toLp 2 ((rowNormalize X) i) = normalizeVec (WithLp.toLp 2 (X i)) := by ext j; rfl

/-- Every row of `rowNormalize X` has Euclidean norm at most `1`. -/
theorem norm_rowNormalize_row_le_one {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    ‖WithLp.toLp 2 ((rowNormalize X) i)‖ ≤ 1 := by
  rw [rowNormalize_row]; exact norm_normalizeVec_le_one _

/-- Every nonzero row of `X` has unit Euclidean norm in `rowNormalize X`. -/
theorem norm_rowNormalize_row_eq_one {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {i : Fin n}
    (hi : X i ≠ 0) : ‖WithLp.toLp 2 ((rowNormalize X) i)‖ = 1 := by
  rw [rowNormalize_row]; refine norm_normalizeVec_eq_one fun h ↦ hi ?_
  ext j; exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp j) h

/-- Squared Euclidean norm bound `‖(rowNormalize X).toEuclideanLin v‖² ≤ n * ‖v‖²`. -/
theorem norm_toEuclideanLin_rowNormalize_sq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ‖(rowNormalize X).toEuclideanLin v‖ ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin n, ‖((rowNormalize X).toEuclideanLin v).ofLp i‖ ^ 2
      = ∑ i : Fin n, ⟪WithLp.toLp 2 ((rowNormalize X) i), v⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply]
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
    _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : |⟪WithLp.toLp 2 ((rowNormalize X) i), v⟫_ℝ| ≤ ‖v‖ :=
          (abs_real_inner_le_norm _ v).trans
            (mul_le_of_le_one_left (norm_nonneg v) (norm_rowNormalize_row_le_one X i))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = (n : ℝ) * ‖v‖ ^ 2 := by simp

/-- Spectral norm bound `Matrix.spectralNorm (rowNormalize X) ≤ √n`. -/
theorem spectralNorm_rowNormalize_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.spectralNorm (rowNormalize X) ≤ √(n : ℝ) := by
  refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).2 fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact norm_toEuclideanLin_rowNormalize_sq X v

/-- Column-normalized matrix `\widetilde{X}^{col}` with columns `x^j / ‖x^j‖₂` (`0` if `0`). -/
def colNormalize {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  (rowNormalize Xᵀ)ᵀ

/-- `colNormalize X` equals `(rowNormalize Xᵀ)ᵀ`. -/
theorem colNormalize_eq_rowNormalize_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    colNormalize X = (rowNormalize Xᵀ)ᵀ := (rfl)

/-- `rowNormalize Xᵀ` equals `(colNormalize X)ᵀ`. -/
theorem rowNormalize_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    rowNormalize Xᵀ = (colNormalize X)ᵀ := by
  rw [colNormalize_eq_rowNormalize_transpose, Matrix.transpose_transpose]

/-- Entrywise evaluation of `colNormalize`. -/
@[simp] theorem colNormalize_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) :
    colNormalize X i j = (normalizeVec (WithLp.toLp 2 (X.col j))).ofLp i := by
  rw [colNormalize_eq_rowNormalize_transpose, Matrix.transpose_apply, rowNormalize_apply]; rfl

/-- The `j`-th column of `colNormalize X` as a Euclidean vector equals
`normalizeVec (WithLp.toLp 2 (X.col j))`. -/
theorem colNormalize_col {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    WithLp.toLp 2 ((colNormalize X).col j) = normalizeVec (WithLp.toLp 2 (X.col j)) := by
  ext i; exact colNormalize_apply X i j

/-- Every column of `colNormalize X` has Euclidean norm at most `1`. -/
theorem norm_colNormalize_col_le_one {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    ‖WithLp.toLp 2 ((colNormalize X).col j)‖ ≤ 1 := by
  rw [colNormalize_col]; exact norm_normalizeVec_le_one _

/-- Every nonzero column of `X` has unit Euclidean norm in `colNormalize X`. -/
theorem norm_colNormalize_col_eq_one {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {j : Fin p}
    (hj : X.col j ≠ 0) : ‖WithLp.toLp 2 ((colNormalize X).col j)‖ = 1 := by
  rw [colNormalize_col]; refine norm_normalizeVec_eq_one fun h ↦ hj ?_
  ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h

/-- Spectral norm bound `Matrix.spectralNorm (colNormalize X) ≤ √p`. -/
theorem spectralNorm_colNormalize_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.spectralNorm (colNormalize X) ≤ √(p : ℝ) := by
  rw [colNormalize_eq_rowNormalize_transpose, Matrix.spectralNorm_transpose]
  exact spectralNorm_rowNormalize_le Xᵀ

end Normalization

/-! ### 2. Canonical Singular Vectors, Subspaces, and Top-`R` Characterization -/

section SingularSubspaces

/-- Orthonormal-column matrix `Matrix (Fin d) (Fin R) ℝ` formed from an orthonormal family
`w : Fin R → EuclideanSpace ℝ (Fin d)`. -/
def orthonormalColsMatrix {d R : ℕ} (w : Fin R → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin R) ℝ := Matrix.of fun i j ↦ (w j).ofLp i

/-- Definitional expansion of `orthonormalColsMatrix`. -/
theorem orthonormalColsMatrix_def {d R : ℕ} (w : Fin R → EuclideanSpace ℝ (Fin d)) :
    orthonormalColsMatrix w = Matrix.of fun i j ↦ (w j).ofLp i := (rfl)

/-- If `w` is orthonormal, then `(orthonormalColsMatrix w)ᴴ * orthonormalColsMatrix w = 1`. -/
theorem conjTranspose_mul_self_orthonormalColsMatrix {d R : ℕ}
    {w : Fin R → EuclideanSpace ℝ (Fin d)} (hw : Orthonormal ℝ w) :
    (orthonormalColsMatrix w)ᴴ * orthonormalColsMatrix w = 1 := by
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : (∑ i : Fin d, (orthonormalColsMatrix w)ᴴ j i * orthonormalColsMatrix w i k) =
      ⟪w j, w k⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [orthonormalColsMatrix_def, Matrix.conjTranspose_apply, mul_comm]
  rw [hinner, orthonormal_iff_ite.1 hw j k]

/-- Grassmannian point `TauCeti.finiteGrassmannian ℝ R d` spanned by an orthonormal family
`w : Fin R → EuclideanSpace ℝ (Fin d)`. -/
def orthonormalSubspace {d R : ℕ} (w : Fin R → EuclideanSpace ℝ (Fin d)) (hw : Orthonormal ℝ w) :
    TauCeti.finiteGrassmannian ℝ R d :=
  ofOrthonormalCols (orthonormalColsMatrix w) (conjTranspose_mul_self_orthonormalColsMatrix hw)

/-- The Euclidean subspace of `orthonormalSubspace w hw` is `Submodule.span ℝ (Set.range w)`. -/
theorem toEuclidean_orthonormalSubspace {d R : ℕ} (w : Fin R → EuclideanSpace ℝ (Fin d))
    (hw : Orthonormal ℝ w) :
    (orthonormalSubspace w hw).toEuclidean = Submodule.span ℝ (Set.range w) := by
  rw [orthonormalSubspace, toEuclidean_ofOrthonormalCols]; rfl

/-- Canonical Borel-measurable `k`-th right singular vector `v_k(X)` of
`X : Matrix (Fin n) (Fin p) ℝ`. -/
def rightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    EuclideanSpace ℝ (Fin p) :=
  measurableRightSingularVec X k

/-- Definitional expansion of `rightSingularVec`. -/
theorem rightSingularVec_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    rightSingularVec X k = measurableRightSingularVec X k := (rfl)

/-- Borel measurability of `X ↦ rightSingularVec X k`. -/
@[fun_prop]
theorem measurable_rightSingularVec {n p : ℕ} (k : Fin p) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ rightSingularVec X k) :=
  measurable_measurableRightSingularVec k

/-- The canonical right singular vectors form an orthonormal family in `EuclideanSpace ℝ (Fin p)`.
-/
theorem orthonormal_rightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Orthonormal ℝ (rightSingularVec X) :=
  orthonormal_measurableRightSingularVec X

/-- Every canonical right singular vector has unit Euclidean norm. -/
@[simp] theorem norm_rightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    ‖rightSingularVec X k‖ = 1 := norm_measurableRightSingularVec X k

/-- Inner product of two canonical right singular vectors. -/
theorem inner_rightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j k : Fin p) :
    ⟪rightSingularVec X j, rightSingularVec X k⟫_ℝ = if j = k then 1 else 0 :=
  inner_measurableRightSingularVec X j k

/-- `X` stretches `rightSingularVec X k` by `X.singularValue k`. -/
theorem norm_toEuclideanLin_rightSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    ‖X.toEuclideanLin (rightSingularVec X k)‖ = X.singularValue k :=
  norm_toEuclideanLin_measurableRightSingularVec X k

/-- `rightSingularVec X k` is an eigenvector of `(Xᵀ * X).toEuclideanLin` with eigenvalue
`X.singularValue k ^ 2`. -/
theorem transpose_mul_self_toEuclideanLin_rightSingularVec {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    (Xᵀ * X).toEuclideanLin (rightSingularVec X k) =
      (X.singularValue k ^ 2) • rightSingularVec X k :=
  transpose_mul_self_toEuclideanLin_measurableRightSingularVec X k

/-- The `0`-th coordinate of the leading canonical right singular vector
`rightSingularVec X ⟨0, hp⟩` is always nonnegative. -/
theorem rightSingularVec_zero_coord_zero_nonneg {n p : ℕ} (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ (rightSingularVec X ⟨0, hp⟩).ofLp ⟨0, hp⟩ :=
  measurableRightSingularVec_zero_coord_zero_nonneg hp X

/-- Canonical Borel-measurable `k`-th left singular vector `u_k(X)` of
`X : Matrix (Fin n) (Fin p) ℝ`, defined as `rightSingularVec Xᵀ k`. -/
def leftSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) := rightSingularVec Xᵀ k

/-- Definitional expansion of `leftSingularVec`. -/
theorem leftSingularVec_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin n) :
    leftSingularVec X k = rightSingularVec Xᵀ k := (rfl)

/-- Borel measurability of `X ↦ leftSingularVec X k`. -/
@[fun_prop]
theorem measurable_leftSingularVec {n p : ℕ} (k : Fin n) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ leftSingularVec X k) :=
  (measurable_rightSingularVec k).comp continuous_id.matrix_transpose.measurable

/-- The canonical left singular vectors form an orthonormal family in `EuclideanSpace ℝ (Fin n)`.
-/
theorem orthonormal_leftSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Orthonormal ℝ (leftSingularVec X) := orthonormal_rightSingularVec Xᵀ

/-- Every canonical left singular vector has unit Euclidean norm. -/
@[simp] theorem norm_leftSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin n) :
    ‖leftSingularVec X k‖ = 1 := norm_rightSingularVec Xᵀ k

/-- Inner product of two canonical left singular vectors. -/
theorem inner_leftSingularVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j k : Fin n) :
    ⟪leftSingularVec X j, leftSingularVec X k⟫_ℝ = if j = k then 1 else 0 :=
  inner_rightSingularVec Xᵀ j k

/-- `Xᵀ` stretches `leftSingularVec X k` by `X.singularValue k`. -/
theorem norm_toEuclideanLin_transpose_leftSingularVec {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin n) :
    ‖Xᵀ.toEuclideanLin (leftSingularVec X k)‖ = X.singularValue k := by
  rw [leftSingularVec_def, norm_toEuclideanLin_rightSingularVec, Matrix.singularValue_transpose]

/-- `leftSingularVec X k` is an eigenvector of `(X * Xᵀ).toEuclideanLin` with eigenvalue
`X.singularValue k ^ 2`. -/
theorem mul_transpose_self_toEuclideanLin_leftSingularVec {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin n) :
    (X * Xᵀ).toEuclideanLin (leftSingularVec X k) =
      (X.singularValue k ^ 2) • leftSingularVec X k := by
  rw [leftSingularVec_def, ← Matrix.singularValue_transpose X k]
  simpa only [Matrix.transpose_transpose] using
    transpose_mul_self_toEuclideanLin_rightSingularVec Xᵀ k

/-- Orthonormal-column matrix `V_R(X) : Matrix (Fin p) (Fin R) ℝ` collecting the first `R`
canonical right singular vectors of `X`. -/
def rightSingularBasisMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ p) :
    Matrix (Fin p) (Fin R) ℝ :=
  orthonormalColsMatrix fun j : Fin R ↦ rightSingularVec X (Fin.castLE hR j)

/-- Definitional expansion of `rightSingularBasisMatrix`. -/
theorem rightSingularBasisMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ p) :
    rightSingularBasisMatrix X R hR =
      orthonormalColsMatrix fun j : Fin R ↦ rightSingularVec X (Fin.castLE hR j) := (rfl)

/-- The columns of `rightSingularBasisMatrix X R hR` are orthonormal (`Vᴴ * V = 1`). -/
theorem conjTranspose_mul_self_rightSingularBasisMatrix {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ p) :
    (rightSingularBasisMatrix X R hR)ᴴ * rightSingularBasisMatrix X R hR = 1 :=
  conjTranspose_mul_self_orthonormalColsMatrix
    ((orthonormal_rightSingularVec X).comp _ (Fin.castLE_injective hR))

/-- `Matrix.IsOrthonormalCols` for `rightSingularBasisMatrix X R hR`. -/
theorem isOrthonormalCols_rightSingularBasisMatrix {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ p) :
    (rightSingularBasisMatrix X R hR).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.2
    (by simpa using conjTranspose_mul_self_rightSingularBasisMatrix X R hR)

/-- Canonical rank-`R` right singular subspace `V_R(X) : TauCeti.finiteGrassmannian ℝ R p`. -/
def rightSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ p) :
    TauCeti.finiteGrassmannian ℝ R p :=
  orthonormalSubspace (fun j : Fin R ↦ rightSingularVec X (Fin.castLE hR j))
    ((orthonormal_rightSingularVec X).comp _ (Fin.castLE_injective hR))

/-- Definitional expansion of `rightSingularSubspace`. -/
theorem rightSingularSubspace_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ p) :
    rightSingularSubspace X R hR =
      ofOrthonormalCols (rightSingularBasisMatrix X R hR)
        (conjTranspose_mul_self_rightSingularBasisMatrix X R hR) := (rfl)

/-- The Euclidean subspace of `rightSingularSubspace X R hR` is the span of the first `R`
canonical right singular vectors. -/
theorem toEuclidean_rightSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hR : R ≤ p) : (rightSingularSubspace X R hR).toEuclidean =
      Submodule.span ℝ (Set.range fun j : Fin R ↦ rightSingularVec X (Fin.castLE hR j)) :=
  toEuclidean_orthonormalSubspace _ _

/-- Every `j`-th canonical right singular vector (`j < R`) belongs to
`(rightSingularSubspace X R hR).toEuclidean`. -/
theorem rightSingularVec_mem_rightSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {R : ℕ} (hR : R ≤ p) (j : Fin R) :
    rightSingularVec X (Fin.castLE hR j) ∈ (rightSingularSubspace X R hR).toEuclidean := by
  rw [toEuclidean_rightSingularSubspace]; exact Submodule.subset_span ⟨j, rfl⟩

/-- Canonical rank-`R` left singular subspace `U_R(X) : TauCeti.finiteGrassmannian ℝ R n`, defined
as `rightSingularSubspace Xᵀ R hR`. -/
def leftSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ n) :
    TauCeti.finiteGrassmannian ℝ R n := rightSingularSubspace Xᵀ R hR

/-- `leftSingularSubspace X R hR = rightSingularSubspace Xᵀ R hR`. -/
theorem leftSingularSubspace_eq_rightSingularSubspace_transpose {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ n) :
    leftSingularSubspace X R hR = rightSingularSubspace Xᵀ R hR := (rfl)

/-- The Euclidean subspace of `leftSingularSubspace X R hR` is the span of the first `R`
canonical left singular vectors. -/
theorem toEuclidean_leftSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hR : R ≤ n) : (leftSingularSubspace X R hR).toEuclidean =
      Submodule.span ℝ (Set.range fun j : Fin R ↦ leftSingularVec X (Fin.castLE hR j)) :=
  toEuclidean_rightSingularSubspace Xᵀ R hR

/-- Every `j`-th canonical left singular vector (`j < R`) belongs to
`(leftSingularSubspace X R hR).toEuclidean`. -/
theorem leftSingularVec_mem_leftSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {R : ℕ} (hR : R ≤ n) (j : Fin R) :
    leftSingularVec X (Fin.castLE hR j) ∈ (leftSingularSubspace X R hR).toEuclidean :=
  rightSingularVec_mem_rightSingularSubspace Xᵀ hR j

/-- Top-`R` right singular subspace predicate on `V : TauCeti.finiteGrassmannian ℝ R p`:
`V.toEuclidean` is invariant under `(Xᵀ * X).toEuclideanLin`, stretches vectors by at least
`σ_{R-1}(X)` on `V.toEuclidean` (`R ≥ 1`), and stretches vectors by at most `σ_R(X)` on
`V.toEuclideanᗮ`. -/
def isRightSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ}
    (V : TauCeti.finiteGrassmannian ℝ R p) : Prop :=
  (∀ x ∈ V.toEuclidean, (Xᵀ * X).toEuclideanLin x ∈ V.toEuclidean) ∧
  (∀ x ∈ V.toEuclidean,
    (if R = 0 then 0 else X.singularValue (R - 1)) * ‖x‖ ≤ ‖X.toEuclideanLin x‖) ∧
  (∀ y ∈ V.toEuclideanᗮ, ‖X.toEuclideanLin y‖ ≤ X.singularValue R * ‖y‖)

/-- Definitional expansion of `isRightSingularSubspace`. -/
theorem isRightSingularSubspace_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ}
    (V : TauCeti.finiteGrassmannian ℝ R p) : isRightSingularSubspace X V ↔
      (∀ x ∈ V.toEuclidean, (Xᵀ * X).toEuclideanLin x ∈ V.toEuclidean) ∧
      (∀ x ∈ V.toEuclidean,
        (if R = 0 then 0 else X.singularValue (R - 1)) * ‖x‖ ≤ ‖X.toEuclideanLin x‖) ∧
      (∀ y ∈ V.toEuclideanᗮ, ‖X.toEuclideanLin y‖ ≤ X.singularValue R * ‖y‖) := Iff.rfl

/-- Top-`R` left singular subspace predicate `isLeftSingularSubspace X U :=
isRightSingularSubspace Xᵀ U`. -/
def isLeftSingularSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ}
    (U : TauCeti.finiteGrassmannian ℝ R n) : Prop := isRightSingularSubspace Xᵀ U

/-- Definitional expansion of `isLeftSingularSubspace`. -/
theorem isLeftSingularSubspace_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ}
    (U : TauCeti.finiteGrassmannian ℝ R n) :
    isLeftSingularSubspace X U ↔ isRightSingularSubspace Xᵀ U := Iff.rfl

private theorem range_toEuclideanLin_eq_toEuclidean_cols {k R : ℕ}
    (Vm : Matrix (Fin k) (Fin R) ℝ) (hVm : Vmᴴ * Vm = 1) :
    LinearMap.range Vm.toEuclideanLin = (ofOrthonormalCols Vm hVm).toEuclidean := by
  rw [toEuclidean_ofOrthonormalCols]
  have hcol : ∀ j : Fin R,
      Vm.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 (Vm.col j) := by
    intro j; ext i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  refine Submodule.ext fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    have hx : x = ∑ j : Fin R, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [show Vm.toEuclideanLin x =
        Vm.toEuclideanLin (∑ j : Fin R, x.ofLp j • EuclideanSpace.single j (1 : ℝ)) from
      congrArg Vm.toEuclideanLin hx, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, hcol j]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hy
    refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
      (fun c _ _ ⟨a, ha⟩ ↦ ⟨c • a, by rw [map_smul, ha]⟩) hy
    rintro _ ⟨j, rfl⟩; exact ⟨EuclideanSpace.single j 1, hcol j⟩

/-- Equivalence between `isRightSingularSubspace X (ofOrthonormalCols Vm hVm)` and
`Matrix.IsTopLeftSingularBasis Xᵀ R Vm`. -/
theorem isRightSingularSubspace_iff_isTopLeftSingularBasis_transpose {n p R : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Vm : Matrix (Fin p) (Fin R) ℝ) (hVm : Vmᴴ * Vm = 1) :
    isRightSingularSubspace X (ofOrthonormalCols Vm hVm) ↔
      Matrix.IsTopLeftSingularBasis Xᵀ R Vm := by
  rw [isRightSingularSubspace_def, Matrix.isTopLeftSingularBasis_def,
    range_toEuclideanLin_eq_toEuclidean_cols Vm hVm]
  have hVm_orth : Vm.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.2 (by simpa using hVm)
  simp only [hVm_orth, true_and, Matrix.transpose_transpose, Matrix.singularValue_transpose]

/-- Existential characterization of `isRightSingularSubspace X V` via
`Matrix.IsTopLeftSingularBasis Xᵀ R`. -/
theorem isRightSingularSubspace_iff_exists_isTopLeftSingularBasis_transpose {n p R : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (V : TauCeti.finiteGrassmannian ℝ R p) :
    isRightSingularSubspace X V ↔
      ∃ Vm : Matrix (Fin p) (Fin R) ℝ,
        LinearMap.range Vm.toEuclideanLin = V.toEuclidean ∧
        Matrix.IsTopLeftSingularBasis Xᵀ R Vm := by
  refine ⟨fun hV ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := frameSpan_toFullRankFrame_surjective V
    let w : Fin R → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 (f.1 j)
    let Vm := orthonormalColsMatrix w
    have hVm := conjTranspose_mul_self_orthonormalColsMatrix f.2
    have hVeq : ofOrthonormalCols Vm hVm = V := by
      apply toEuclidean_injective
      rw [← hf, toEuclidean_ofOrthonormalCols, toEuclidean_frameSpan,
        TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame]
      rfl
    refine ⟨Vm, (range_toEuclideanLin_eq_toEuclidean_cols Vm hVm).trans (by rw [hVeq]), ?_⟩
    exact (isRightSingularSubspace_iff_isTopLeftSingularBasis_transpose X Vm hVm).1 (hVeq ▸ hV)
  · rintro ⟨Vm, hrange, htop⟩
    rw [Matrix.isTopLeftSingularBasis_def] at htop
    have hVm : Vmᴴ * Vm = 1 := by simpa using Matrix.isOrthonormalCols_iff.1 htop.1
    have hVeq : ofOrthonormalCols Vm hVm = V :=
      toEuclidean_injective ((range_toEuclideanLin_eq_toEuclidean_cols Vm hVm).symm.trans hrange)
    rw [← hVeq, isRightSingularSubspace_iff_isTopLeftSingularBasis_transpose]
    exact htop

/-- `rightSingularSubspace X R hR` satisfies `isRightSingularSubspace X`. -/
theorem isRightSingularSubspace_rightSingularSubspace {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ p) :
    isRightSingularSubspace X (rightSingularSubspace X R hR) := by
  have hVeq : rightSingularSubspace X R hR =
      ofOrthonormalCols (rightSingularBasisMatrix X R hR)
        (conjTranspose_mul_self_rightSingularBasisMatrix X R hR) := (rfl)
  rw [hVeq, isRightSingularSubspace_iff_isTopLeftSingularBasis_transpose,
    Matrix.isTopLeftSingularBasis_def]
  have horth := isOrthonormalCols_rightSingularBasisMatrix X R hR
  have hrange : LinearMap.range (rightSingularBasisMatrix X R hR).toEuclideanLin =
      (rightSingularSubspace X R hR).toEuclidean :=
    range_toEuclideanLin_eq_toEuclidean_cols _
      (conjTranspose_mul_self_rightSingularBasisMatrix X R hR)
  let b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    orthonormalBasis_measurableRightSingularVec X
  have hb_apply : ∀ k : Fin p, b k = rightSingularVec X k := fun k ↦ by
    simp [b, rightSingularVec_def]
  have hadj_eig : ∀ k : Fin p,
      (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin) (b k) =
        (X.singularValue k ^ 2) • b k := fun k ↦ by
    rw [hb_apply k]
    have hconj : Xᵀ = Xᴴ := by ext a c; simp [Matrix.conjTranspose_apply]
    have hadj : (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin) (rightSingularVec X k) =
        (Xᵀ * X).toEuclideanLin (rightSingularVec X k) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hconj]
      ext a; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hadj, transpose_mul_self_toEuclideanLin_rightSingularVec X k]
  let S : Set (Fin p) := {i | (i : ℕ) < R}
  have hspan_eq : (rightSingularSubspace X R hR).toEuclidean = b.spanIndices S := by
    rw [toEuclidean_rightSingularSubspace, b.spanIndices_eq_span]
    congr 1; ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, S, hb_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.castLE hR j, j.2, hj⟩,
      fun ⟨i, hi, hi_eq⟩ ↦ ⟨⟨i.1, hi⟩, hi_eq⟩⟩
  have hnorm_gram : ∀ z : EuclideanSpace ℝ (Fin p),
      ‖X.toEuclideanLin z‖ ^ 2 =
        ∑ k : Fin p, (X.singularValue k ^ 2) * ⟪b k, z⟫_ℝ ^ 2 := fun z ↦ by
    have hz_sum : (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin) z =
        (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin) (∑ k : Fin p, ⟪b k, z⟫_ℝ • b k) :=
      congrArg _ (b.sum_repr' z).symm
    calc ‖X.toEuclideanLin z‖ ^ 2
        = ⟪z, (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin) z⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = ⟪z, (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin)
            (∑ k : Fin p, ⟪b k, z⟫_ℝ • b k)⟫_ℝ := by rw [hz_sum]
      _ = ∑ k : Fin p, (X.singularValue k ^ 2) * ⟪b k, z⟫_ℝ ^ 2 := by
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, hadj_eig k, smul_smul, inner_smul_right, real_inner_comm z (b k)]
          ring
  have hnorm_vec : ∀ z : EuclideanSpace ℝ (Fin p),
      ‖z‖ ^ 2 = ∑ k : Fin p, ⟪b k, z⟫_ℝ ^ 2 := fun z ↦ by
    have h1 := b.sum_sq_norm_inner_right z
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm z] using h1.symm
  simp only [Matrix.transpose_transpose, Matrix.singularValue_transpose]
  refine ⟨horth, ?_, ?_, ?_⟩
  · intro x hx
    rw [hrange, toEuclidean_rightSingularSubspace] at hx ⊢
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun _ _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hu) hx
    rintro _ ⟨j, rfl⟩
    rw [transpose_mul_self_toEuclideanLin_rightSingularVec X (Fin.castLE hR j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro x hx
    rw [hrange, hspan_eq] at hx
    split_ifs with hR0
    · simp
    · refine (pow_le_pow_iff_left₀
        (mul_nonneg (Matrix.singularValue_nonneg X _) (norm_nonneg _))
        (norm_nonneg _) two_ne_zero).1 ?_
      rw [mul_pow, hnorm_vec x, Finset.mul_sum, hnorm_gram x]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hkS : k ∈ S
      · have hle : (k : ℕ) ≤ R - 1 := by
          simp only [S, Set.mem_ofPred_eq] at hkS; omega
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Matrix.singularValue_nonneg X _)
            (Matrix.singularValue_antitone X hle) 2) (sq_nonneg _)
      · have h0 : ⟪b k, x⟫_ℝ = 0 := by
          simpa [OrthonormalBasis.repr_apply_apply] using b.repr_eq_zero_of_mem_spanIndices hx hkS
        simp [h0]
  · intro y hy
    rw [hrange, hspan_eq, b.orthogonal_spanIndices] at hy
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Matrix.singularValue_nonneg X _) (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, hnorm_vec y, Finset.mul_sum, hnorm_gram y]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hkSc : k ∈ Sᶜ
    · have hge : R ≤ (k : ℕ) := by
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hkSc; exact hkSc
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Matrix.singularValue_nonneg X _)
          (Matrix.singularValue_antitone X hge) 2) (sq_nonneg _)
    · have h0 : ⟪b k, y⟫_ℝ = 0 := by
        simpa [OrthonormalBasis.repr_apply_apply] using b.repr_eq_zero_of_mem_spanIndices hy hkSc
      simp [h0]

/-- `leftSingularSubspace X R hR` satisfies `isLeftSingularSubspace X`. -/
theorem isLeftSingularSubspace_leftSingularSubspace {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : R ≤ n) :
    isLeftSingularSubspace X (leftSingularSubspace X R hR) :=
  isRightSingularSubspace_rightSingularSubspace Xᵀ R hR

/-- Courant–Fischer variational property of any top-`R` right singular subspace `V` (`1 ≤ R`):
`V` attains `σ_{R-1}(X) ‖x‖ ≤ ‖X x‖`, and every `R`-plane `W` contains a unit vector `w` with
`‖X w‖ ≤ σ_{R-1}(X)`. -/
theorem courantFischer_of_isRightSingularSubspace {n p R : ℕ} (hR : 1 ≤ R)
    (X : Matrix (Fin n) (Fin p) ℝ) {V : TauCeti.finiteGrassmannian ℝ R p}
    (hV : isRightSingularSubspace X V) :
    (∀ x ∈ V.toEuclidean, X.singularValue (R - 1) * ‖x‖ ≤ ‖X.toEuclideanLin x‖) ∧
      (∀ W : TauCeti.finiteGrassmannian ℝ R p,
        ∃ w ∈ W.toEuclidean, ‖w‖ = 1 ∧ ‖X.toEuclideanLin w‖ ≤ X.singularValue (R - 1)) := by
  have hR0 : R ≠ 0 := by omega
  refine ⟨fun x hx ↦ by simpa [hR0] using (isRightSingularSubspace_def X V).1 hV |>.2.1 x hx, ?_⟩
  intro W
  have hdimW : Module.finrank ℝ W.toEuclidean = R := finrank_toEuclidean W
  have hRp : R ≤ p := by
    have hle := Submodule.finrank_le W.toEuclidean
    simpa [hdimW, finrank_euclideanSpace_fin] using hle
  let T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin
  have hTsymm : T.IsSymmetric := X.toEuclideanLin.isSymmetric_adjoint_comp_self
  have hdimP : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  have hklt : R - 1 < p := by omega
  let k : Fin p := ⟨R - 1, hklt⟩
  obtain ⟨w, hwW, hw1, hwle⟩ := hTsymm.exists_unit_vector_re_inner_le_eigenvalue hdimP
    k W.toEuclidean (by rw [hdimW]; dsimp [k]; omega)
  refine ⟨w, hwW, hw1, ?_⟩
  have hsq_eig : hTsymm.eigenvalues hdimP k = X.singularValue (R - 1) ^ 2 := by
    rw [Matrix.singularValue_def]; exact (X.toEuclideanLin.sq_singularValues_of_lt hdimP hklt).symm
  have hnorm_sq : ‖X.toEuclideanLin w‖ ^ 2 ≤ X.singularValue (R - 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
      ← hsq_eig]
    simpa [T] using hwle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Matrix.singularValue_nonneg X _) two_ne_zero).1
    hnorm_sq

end SingularSubspaces

/-! ### 3. Spherically Normalized SVD Algorithm (`Algorithm 1`, Equations `(1)–(3)`) -/

section SpSVD

/-- Element-wise `L₁` norm `‖A‖_{F₁} = ∑_{i, j} |a_{ij}|` of a real matrix `A`. -/
def entrywiseL1Norm {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin p, |A i j|

/-- Definitional expansion of `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_def {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    entrywiseL1Norm A = ∑ i : Fin n, ∑ j : Fin p, |A i j| := (rfl)

/-- Every matrix has nonnegative `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_nonneg {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ entrywiseL1Norm A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Rank-one outer product matrix `u vᵀ` in `Matrix (Fin n) (Fin p) ℝ`. -/
def rankOneMatrix {n p : ℕ} (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

/-- Definitional expansion of `rankOneMatrix`. -/
theorem rankOneMatrix_def {n p : ℕ} (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    rankOneMatrix u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j := (rfl)

/-- Entrywise evaluation of `rankOneMatrix`. -/
@[simp] theorem rankOneMatrix_apply {n p : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin p)) (i : Fin n) (j : Fin p) :
    rankOneMatrix u v i j = u.ofLp i * v.ofLp j := (rfl)

/-- Left scalar multiplication on `rankOneMatrix`. -/
theorem rankOneMatrix_smul_left {n p : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin p)) : rankOneMatrix (c • u) v = c • rankOneMatrix u v := by
  ext i j; simp [mul_assoc]

/-- Existence of a scalar minimizer `d₀` for `‖M - d u vᵀ‖_{F₁}` along fixed vectors `u, v`. -/
theorem exists_min_entrywiseL1Norm_rankOne {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    ∃ d₀ : ℝ, ∀ d : ℝ, entrywiseL1Norm (M - d₀ • rankOneMatrix u v) ≤
      entrywiseL1Norm (M - d • rankOneMatrix u v) := by
  by_cases huv : ∀ i j, u.ofLp i * v.ofLp j = 0
  · refine ⟨0, fun d ↦ ?_⟩; have hzero : rankOneMatrix u v = 0 := by ext i j; simp [huv i j]
    simp [hzero]
  · push Not at huv; obtain ⟨i₀, j₀, hc⟩ := huv
    set c : ℝ := u.ofLp i₀ * v.ofLp j₀; have hc_pos : 0 < |c| := abs_pos.2 hc
    set B : ℝ := (entrywiseL1Norm M + |M i₀ j₀|) / |c|
    have hB_nonneg : 0 ≤ B :=
      div_nonneg (add_nonneg (entrywiseL1Norm_nonneg M) (abs_nonneg _)) hc_pos.le
    let φ : ℝ → ℝ := fun d ↦ entrywiseL1Norm (M - d • rankOneMatrix u v)
    have hφ_cont : Continuous φ := by
      simp only [φ, entrywiseL1Norm_def]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]; fun_prop
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-B) B := ⟨by linarith, hB_nonneg⟩
    obtain ⟨d₀, _, hd₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hφ_cont.continuousOn
    refine ⟨d₀, fun d ↦ ?_⟩
    by_cases hd : d ∈ Set.Icc (-B) B
    · exact hd₀_min hd
    · have hBd : B < |d| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hd
        rcases hd with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hgt
      have hterm : |(M - d • rankOneMatrix u v) i₀ j₀| ≤ φ d :=
        (Finset.single_le_sum (f := fun j : Fin p ↦ |(M - d • rankOneMatrix u v) i₀ j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)).trans
          (Finset.single_le_sum (f := fun i : Fin n ↦ ∑ j : Fin p,
            |(M - d • rankOneMatrix u v) i j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
      have hlower : entrywiseL1Norm M < |(M - d • rankOneMatrix u v) i₀ j₀| := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
        have hsub := abs_sub_abs_le_abs_sub (d * c) (M i₀ j₀); rw [abs_sub_comm] at hsub
        have htri : |d| * |c| - |M i₀ j₀| ≤ |M i₀ j₀ - d * (u.ofLp i₀ * v.ofLp j₀)| := by
          simpa [c, abs_mul] using hsub
        have hmul : entrywiseL1Norm M + |M i₀ j₀| < |d| * |c| := (div_lt_iff₀ hc_pos).1 hBd
        linarith
      exact (by simpa [φ] using hd₀_min h0_mem : φ d₀ ≤ entrywiseL1Norm M).trans
        (hlower.trans_le hterm).le

/-- Deterministic triple `(dRaw, i₀, j₀)` minimizing `‖M - d • Ucand i (Vcand j)ᵀ‖_{F₁}` over
`usedUᶜ × usedVᶜ`. When `usedUᶜ` or `usedVᶜ` is empty, defaults to `(0, k₀, k₀)`. -/
def spsvdStepTriple {n p R : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (Ucand : Fin R → EuclideanSpace ℝ (Fin n)) (Vcand : Fin R → EuclideanSpace ℝ (Fin p))
    (usedU usedV : Finset (Fin R)) (k₀ : Fin R) : ℝ × Fin R × Fin R :=
  let pairs : List (Fin R × Fin R) :=
    (List.finRange R).flatMap fun i ↦ (List.finRange R).map fun j ↦ (i, j)
  let q₀ : Fin R × Fin R := listFilteredArgmin
    (fun (_ : Unit) (q : Fin R × Fin R) ↦ q.1 ∉ usedU ∧ q.2 ∉ usedV)
    (fun (_ : Unit) (q : Fin R × Fin R) ↦
      entrywiseL1Norm (M - rankOneL1Argmin M (Ucand q.1) (Vcand q.2) •
        rankOneMatrix (Ucand q.1) (Vcand q.2)))
    (k₀, k₀) pairs ()
  (rankOneL1Argmin M (Ucand q₀.1) (Vcand q₀.2), q₀.1, q₀.2)

/-- Specification of `spsvdStepTriple`: when `usedUᶜ` and `usedVᶜ` are nonempty, returns
`(d₀, i₀, j₀)` with `i₀ ∉ usedU`, `j₀ ∉ usedV` minimizing the rank-1 `F₁` residual. -/
theorem spsvdStepTriple_spec {n p R : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (Ucand : Fin R → EuclideanSpace ℝ (Fin n)) (Vcand : Fin R → EuclideanSpace ℝ (Fin p))
    {usedU usedV : Finset (Fin R)} (hU : (Finset.univ \ usedU).Nonempty)
    (hV : (Finset.univ \ usedV).Nonempty) (k₀ : Fin R) :
    let t := spsvdStepTriple M Ucand Vcand usedU usedV k₀
    t.2.1 ∉ usedU ∧ t.2.2 ∉ usedV ∧
      ∀ (d : ℝ) (i j : Fin R), i ∉ usedU → j ∉ usedV →
        entrywiseL1Norm (M - t.1 • rankOneMatrix (Ucand t.2.1) (Vcand t.2.2)) ≤
          entrywiseL1Norm (M - d • rankOneMatrix (Ucand i) (Vcand j)) := by
  let pairs : List (Fin R × Fin R) :=
    (List.finRange R).flatMap fun i ↦ (List.finRange R).map fun j ↦ (i, j)
  let pred : Unit → Fin R × Fin R → Prop := fun _ q ↦ q.1 ∉ usedU ∧ q.2 ∉ usedV
  let score : Unit → Fin R × Fin R → ℝ := fun _ q ↦
    entrywiseL1Norm (M - rankOneL1Argmin M (Ucand q.1) (Vcand q.2) •
      rankOneMatrix (Ucand q.1) (Vcand q.2))
  obtain ⟨i₁, hi₁⟩ := hU; obtain ⟨j₁, hj₁⟩ := hV
  have hmem : ∀ q : Fin R × Fin R, q ∈ pairs := fun ⟨a, b⟩ ↦
    List.mem_flatMap.2 ⟨a, List.mem_finRange a, List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩⟩
  have hex : ∃ q ∈ pairs, pred () q :=
    ⟨(i₁, j₁), hmem (i₁, j₁), (Finset.mem_sdiff.1 hi₁).2, (Finset.mem_sdiff.1 hj₁).2⟩
  obtain ⟨_, ⟨hq1, hq2⟩, hmin⟩ := listFilteredArgmin_spec pred score (k₀, k₀) pairs () hex
  refine ⟨hq1, hq2, fun d i j hi hj ↦ (hmin (i, j) (hmem (i, j)) ⟨hi, hj⟩).trans ?_⟩
  have h1 : ∀ d : ℝ, entrywiseL1Norm (M - d • rankOneMatrix (Ucand i) (Vcand j)) =
      ∑ a : Fin n, ∑ b : Fin p, |M a b - d * ((Ucand i).ofLp a * (Vcand j).ofLp b)| := fun d ↦ by
    simp only [entrywiseL1Norm_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      rankOneMatrix_apply]
  dsimp only [score]; rw [h1, h1]
  exact rankOneL1Argmin_isMin M (Ucand i) (Vcand j)
    (by simpa [h1] using exists_min_entrywiseL1Norm_rankOne M (Ucand i) (Vcand j)) d

/-- Existence of a greedy rank-one `L₁` minimizer `(d₀, i₀, j₀)` over `remU × remV`. -/
theorem exists_spsvdStep {n p R : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (Ucand : Fin R → EuclideanSpace ℝ (Fin n)) (Vcand : Fin R → EuclideanSpace ℝ (Fin p))
    {remU remV : Finset (Fin R)} (hU : remU.Nonempty) (hV : remV.Nonempty) :
    ∃ (d₀ : ℝ) (i₀ : Fin R) (j₀ : Fin R), i₀ ∈ remU ∧ j₀ ∈ remV ∧
      ∀ (d : ℝ) (i : Fin R) (j : Fin R), i ∈ remU → j ∈ remV →
        entrywiseL1Norm (M - d₀ • rankOneMatrix (Ucand i₀) (Vcand j₀)) ≤
          entrywiseL1Norm (M - d • rankOneMatrix (Ucand i) (Vcand j)) := by
  have hU' : (Finset.univ \ (Finset.univ \ remU)).Nonempty := by simpa using hU
  have hV' : (Finset.univ \ (Finset.univ \ remV)).Nonempty := by simpa using hV
  obtain ⟨i₁, _⟩ := hU
  have hsp := spsvdStepTriple_spec M Ucand Vcand hU' hV' i₁
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hsp
  exact ⟨_, _, _, hsp.1, hsp.2.1, hsp.2.2⟩

/-- Output structure of the Spherically Normalized SVD (`Algorithm 1`) of rank `R` on an
`n × p` real matrix. -/
@[ext] structure SpsvdResult (n p R : ℕ) where
  /-- Approximated singular values `d_r^{Sp} ≥ 0`. -/
  d : Fin R → ℝ
  /-- Approximated left singular vectors `u_r^{Sp} ∈ ℝ^n`. -/
  u : Fin R → EuclideanSpace ℝ (Fin n)
  /-- Approximated right singular vectors `v_r^{Sp} ∈ ℝ^p`. -/
  v : Fin R → EuclideanSpace ℝ (Fin p)

/-- Internal state for the greedy sequential SpSVD loop (`Algorithm 1`). -/
structure SpsvdState (n p R : ℕ) where
  /-- Current deflated residual matrix `X_r`. -/
  residual : Matrix (Fin n) (Fin p) ℝ
  /-- Indices of left singular vector candidates already selected. -/
  usedU : Finset (Fin R)
  /-- Indices of right singular vector candidates already selected. -/
  usedV : Finset (Fin R)
  /-- Selected nonnegative singular values `d_r^{Sp}`. -/
  d : Fin R → ℝ
  /-- Selected left singular vectors `u_r^{Sp}`. -/
  u : Fin R → EuclideanSpace ℝ (Fin n)
  /-- Selected right singular vectors `v_r^{Sp}`. -/
  v : Fin R → EuclideanSpace ℝ (Fin p)
  /-- Selected candidate index in `U^R` at each step. -/
  rowIdx : Fin R → Fin R
  /-- Selected candidate index in `V^R` at each step. -/
  colIdx : Fin R → Fin R

/-- Initial state for the sequential SpSVD recursion. -/
def spsvdInit {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    SpsvdState n p R :=
  { residual := X, usedU := ∅, usedV := ∅, d := fun _ ↦ 0
    u := fun i ↦ leftSingularVec (colNormalize X) (Fin.castLE hRn i)
    v := fun j ↦ rightSingularVec (rowNormalize X) (Fin.castLE hRp j)
    rowIdx := id, colIdx := id }

/-- Initial used-candidate sets of `spsvdInit` are empty. -/
theorem spsvdInit_used {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    (spsvdInit X R hRn hRp).usedU = ∅ ∧ (spsvdInit X R hRn hRp).usedV = ∅ := ⟨rfl, rfl⟩

/-- Single deterministic greedy step of the sequential SpSVD recursion. -/
def spsvdNext {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p)
    (k : ℕ) (st : SpsvdState n p R) : SpsvdState n p R :=
  if hk : k < R then
    if (Finset.univ \ st.usedU).Nonempty ∧ (Finset.univ \ st.usedV).Nonempty then
      let r : Fin R := ⟨k, hk⟩
      let Ucand := fun i : Fin R ↦ leftSingularVec (colNormalize X) (Fin.castLE hRn i)
      let Vcand := fun j : Fin R ↦ rightSingularVec (rowNormalize X) (Fin.castLE hRp j)
      let t := spsvdStepTriple st.residual Ucand Vcand st.usedU st.usedV r
      let uPos := (if t.1 < 0 then (-1 : ℝ) else 1) • Ucand t.2.1
      { residual := st.residual - |t.1| • rankOneMatrix uPos (Vcand t.2.2)
        usedU := insert t.2.1 st.usedU, usedV := insert t.2.2 st.usedV
        d := Function.update st.d r |t.1|, u := Function.update st.u r uPos
        v := Function.update st.v r (Vcand t.2.2)
        rowIdx := Function.update st.rowIdx r t.2.1
        colIdx := Function.update st.colIdx r t.2.2 }
    else st
  else st

/-- Definitional expansion of `spsvdNext`. -/
theorem spsvdNext_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) (st : SpsvdState n p R) :
    spsvdNext X R hRn hRp k st =
      if hk : k < R then
        if (Finset.univ \ st.usedU).Nonempty ∧ (Finset.univ \ st.usedV).Nonempty then
          let r : Fin R := ⟨k, hk⟩
          let Ucand := fun i : Fin R ↦ leftSingularVec (colNormalize X) (Fin.castLE hRn i)
          let Vcand := fun j : Fin R ↦ rightSingularVec (rowNormalize X) (Fin.castLE hRp j)
          let t := spsvdStepTriple st.residual Ucand Vcand st.usedU st.usedV r
          let uPos := (if t.1 < 0 then (-1 : ℝ) else 1) • Ucand t.2.1
          { residual := st.residual - |t.1| • rankOneMatrix uPos (Vcand t.2.2)
            usedU := insert t.2.1 st.usedU, usedV := insert t.2.2 st.usedV
            d := Function.update st.d r |t.1|, u := Function.update st.u r uPos
            v := Function.update st.v r (Vcand t.2.2)
            rowIdx := Function.update st.rowIdx r t.2.1
            colIdx := Function.update st.colIdx r t.2.2 }
        else st
      else st := (rfl)

/-- `k`-step state of the sequential SpSVD recursion. -/
def spsvdRun {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p)
    (k : ℕ) : SpsvdState n p R :=
  Nat.rec (spsvdInit X R hRn hRp) (fun m st ↦ spsvdNext X R hRn hRp m st) k

/-- Base-step equation for `spsvdRun`. -/
@[simp] theorem spsvdRun_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvdRun X R hRn hRp 0 = spsvdInit X R hRn hRp := (rfl)

/-- Step equation for `spsvdRun`. -/
theorem spsvdRun_succ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) :
    spsvdRun X R hRn hRp (k + 1) = spsvdNext X R hRn hRp k (spsvdRun X R hRn hRp k) := (rfl)

private theorem sdiff_nonempty_of_eq_image {R : ℕ} (s : Finset (Fin R))
    (f : Fin R → Fin R) {k : ℕ} (hk : k < R)
    (hs : s = Finset.image f (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k)) :
    (Finset.univ \ s).Nonempty := by
  have hcard : s.card ≤ k := hs ▸ Finset.card_image_le.trans
    (by rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt hk)])
  rw [← Finset.card_pos]
  have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin R)) s
  rw [Finset.univ_inter, Finset.card_fin] at hsub; omega

private theorem image_update_lt {R : ℕ} (f : Fin R → Fin R) (k : ℕ) (hk : k < R) (val : Fin R) :
    Finset.image (Function.update f ⟨k, hk⟩ val)
        (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k + 1) =
      insert val (Finset.image f (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k)) := by
  let r₀ : Fin R := ⟨k, hk⟩
  have hfilt : (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k + 1) =
      insert r₀ (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, r₀]; omega
  have hr₀ : r₀ ∉ (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k) := by simp [r₀]
  rw [hfilt, Finset.image_insert, Function.update_self]
  exact congrArg (insert val)
    (Finset.image_congr fun r hr ↦ Function.update_of_ne (fun (h : r = r₀) ↦ hr₀ (h ▸ hr)) val f)

private theorem update_lt_apply {R : ℕ} {α : Type*} (f : Fin R → α)
    (k : ℕ) (hk : k < R) (v : α) (r : Fin R) (hr : (r : ℕ) < k + 1) :
    Function.update f ⟨k, hk⟩ v r = if _ : (r : ℕ) < k then f r else v := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | hr'
  · rw [dite_eq_left hr', Function.update_of_ne (fun h ↦ by simp [h] at hr')]
  · have hnot : ¬ (r : ℕ) < k := by omega
    rw [dite_eq_right hnot, show r = ⟨k, hk⟩ from Fin.ext hr', Function.update_self]

private theorem inj_update_lt {R : ℕ} (f : Fin R → Fin R) (k : ℕ) (hk : k < R) (val : Fin R)
    (hf : ∀ r₁ r₂ : Fin R, (r₁ : ℕ) < k → (r₂ : ℕ) < k → f r₁ = f r₂ → r₁ = r₂)
    (hnot : val ∉ Finset.image f (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k)) :
    ∀ r₁ r₂ : Fin R, (r₁ : ℕ) < k + 1 → (r₂ : ℕ) < k + 1 →
      Function.update f ⟨k, hk⟩ val r₁ = Function.update f ⟨k, hk⟩ val r₂ → r₁ = r₂ := by
  intro r₁ r₂ h1 h2 heq
  rw [update_lt_apply f k hk val r₁ h1, update_lt_apply f k hk val r₂ h2] at heq
  split_ifs at heq with h1' h2' h2''
  · exact hf r₁ r₂ h1' h2' heq
  · exact False.elim (hnot (heq ▸ Finset.mem_image_of_mem f (by simp [h1'])))
  · exact False.elim (hnot (heq.symm ▸ Finset.mem_image_of_mem f (by simp [h2''])))
  · exact Fin.ext (by omega)

private structure SpsvdInv {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) (st : SpsvdState n p R) : Prop where
  usedU_eq : st.usedU = Finset.image st.rowIdx (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k)
  usedV_eq : st.usedV = Finset.image st.colIdx (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k)
  rowIdx_inj : ∀ r₁ r₂ : Fin R, (r₁ : ℕ) < k → (r₂ : ℕ) < k → st.rowIdx r₁ = st.rowIdx r₂ → r₁ = r₂
  colIdx_inj : ∀ r₁ r₂ : Fin R, (r₁ : ℕ) < k → (r₂ : ℕ) < k → st.colIdx r₁ = st.colIdx r₂ → r₁ = r₂
  d_nonneg : ∀ r : Fin R, (r : ℕ) < k → 0 ≤ st.d r
  u_eq : ∀ r : Fin R, (r : ℕ) < k →
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      st.u r = s • leftSingularVec (colNormalize X) (Fin.castLE hRn (st.rowIdx r))
  v_eq : ∀ r : Fin R, (r : ℕ) < k →
    st.v r = rightSingularVec (rowNormalize X) (Fin.castLE hRp (st.colIdx r))

private theorem spsvdInv_run {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) :
    SpsvdInv X R hRn hRp k (spsvdRun X R hRn hRp k) := by
  induction k with
  | zero =>
    exact ⟨by simp [spsvdRun, spsvdInit], by simp [spsvdRun, spsvdInit],
      fun _ _ h ↦ by omega, fun _ _ h ↦ by omega,
      fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | succ k ih =>
    change SpsvdInv X R hRn hRp (k + 1) (spsvdNext X R hRn hRp k (spsvdRun X R hRn hRp k))
    set st := spsvdRun X R hRn hRp k
    by_cases hk : k < R
    · have hrem : (Finset.univ \ st.usedU).Nonempty ∧ (Finset.univ \ st.usedV).Nonempty :=
        ⟨sdiff_nonempty_of_eq_image st.usedU st.rowIdx hk ih.usedU_eq,
          sdiff_nonempty_of_eq_image st.usedV st.colIdx hk ih.usedV_eq⟩
      let Ucand := fun i : Fin R ↦ leftSingularVec (colNormalize X) (Fin.castLE hRn i)
      let Vcand := fun j : Fin R ↦ rightSingularVec (rowNormalize X) (Fin.castLE hRp j)
      let t := spsvdStepTriple st.residual Ucand Vcand st.usedU st.usedV ⟨k, hk⟩
      have hspec := spsvdStepTriple_spec st.residual Ucand Vcand hrem.1 hrem.2 ⟨k, hk⟩
      rw [spsvdNext, dite_eq_left hk, ite_eq_left hrem]
      refine ⟨?_, ?_,
        inj_update_lt st.rowIdx k hk t.2.1 ih.rowIdx_inj (ih.usedU_eq ▸ hspec.1),
        inj_update_lt st.colIdx k hk t.2.2 ih.colIdx_inj (ih.usedV_eq ▸ hspec.2.1), ?_, ?_, ?_⟩
      · exact (congrArg (insert t.2.1) ih.usedU_eq).trans
          (image_update_lt st.rowIdx k hk t.2.1).symm
      · exact (congrArg (insert t.2.2) ih.usedV_eq).trans
          (image_update_lt st.colIdx k hk t.2.2).symm
      · intro r hr; dsimp only; rw [update_lt_apply _ k hk _ r hr]
        split_ifs with hr'
        · exact ih.d_nonneg r hr'
        · exact abs_nonneg t.1
      · intro r hr; dsimp only
        rw [update_lt_apply _ k hk _ r hr, update_lt_apply _ k hk _ r hr]
        split_ifs with hr' hd
        · exact ih.u_eq r hr'
        · exact ⟨-1, Or.inr rfl, rfl⟩
        · exact ⟨1, Or.inl rfl, rfl⟩
      · intro r hr; dsimp only
        rw [update_lt_apply _ k hk _ r hr, update_lt_apply _ k hk _ r hr]
        split_ifs with hr'
        · exact ih.v_eq r hr'
        · rfl
    · rw [spsvdNext, dite_eq_right hk]
      have hfilt_eq : (Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k + 1) =
          Finset.univ.filter fun r : Fin R ↦ (r : ℕ) < k := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hrR : (r : ℕ) < R := r.2; omega
      exact ⟨ih.usedU_eq.trans (by rw [hfilt_eq]), ih.usedV_eq.trans (by rw [hfilt_eq]),
        fun r₁ r₂ h1 h2 ↦ ih.rowIdx_inj r₁ r₂ (by omega) (by omega),
        fun r₁ r₂ h1 h2 ↦ ih.colIdx_inj r₁ r₂ (by omega) (by omega),
        fun r h ↦ ih.d_nonneg r (by omega),
        fun r h ↦ ih.u_eq r (by omega), fun r h ↦ ih.v_eq r (by omega)⟩

/-- Spherically Normalized SVD (`Algorithm 1`, Equations `(1)–(3)`) applied to
`X : Matrix (Fin n) (Fin p) ℝ` at rank `R` (`R ≤ n`, `R ≤ p`). -/
def spsvd {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    SpsvdResult n p R :=
  let st := spsvdRun X R hRn hRp R; { d := st.d, u := st.u, v := st.v }

/-- Definitional expansion of `spsvd`. -/
theorem spsvd_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvd X R hRn hRp =
      { d := (spsvdRun X R hRn hRp R).d, u := (spsvdRun X R hRn hRp R).u
        v := (spsvdRun X R hRn hRp R).v } := (rfl)

/-- Every approximated singular value `(spsvd X R hRn hRp).d r` is nonnegative. -/
theorem spsvd_nonneg_d {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) (r : Fin R) : 0 ≤ (spsvd X R hRn hRp).d r :=
  (spsvdInv_run X R hRn hRp R).d_nonneg r r.2

/-- The SpSVD right singular vector approximations `(spsvd X R hRn hRp).v` form an orthonormal
family in `EuclideanSpace ℝ (Fin p)`. -/
theorem spsvd_orthonormal_v {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : Orthonormal ℝ (spsvd X R hRn hRp).v := by
  have hinv := spsvdInv_run X R hRn hRp R
  have hcomp : (spsvd X R hRn hRp).v =
      (fun j : Fin R ↦ rightSingularVec (rowNormalize X) (Fin.castLE hRp j)) ∘
        (spsvdRun X R hRn hRp R).colIdx := funext fun r ↦ hinv.v_eq r r.2
  rw [hcomp]
  exact ((orthonormal_rightSingularVec (rowNormalize X)).comp _
    (Fin.castLE_injective hRp)).comp _ fun r₁ r₂ h ↦ hinv.colIdx_inj r₁ r₂ r₁.2 r₂.2 h

/-- The SpSVD left singular vector approximations `(spsvd X R hRn hRp).u` form an orthonormal
family in `EuclideanSpace ℝ (Fin n)`. -/
theorem spsvd_orthonormal_u {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : Orthonormal ℝ (spsvd X R hRn hRp).u := by
  have hinv := spsvdInv_run X R hRn hRp R
  let cand : Fin R → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ leftSingularVec (colNormalize X) (Fin.castLE hRn i)
  have horth_cand : Orthonormal ℝ cand :=
    (orthonormal_leftSingularVec (colNormalize X)).comp _ (Fin.castLE_injective hRn)
  refine orthonormal_iff_ite.2 fun r₁ r₂ ↦ ?_
  rcases eq_or_ne r₁ r₂ with rfl | h
  · rw [ite_eq_left rfl]
    obtain ⟨s₁, hs₁, hu₁⟩ := hinv.u_eq r₁ r₁.2
    have hu₁' : (spsvd X R hRn hRp).u r₁ = s₁ • cand ((spsvdRun X R hRn hRp R).rowIdx r₁) := hu₁
    rw [hu₁', inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, norm_leftSingularVec, one_pow, mul_one]
    rcases hs₁ with rfl | rfl <;> norm_num
  · rw [ite_eq_right h]
    obtain ⟨s₁, _, hu₁⟩ := hinv.u_eq r₁ r₁.2; obtain ⟨s₂, _, hu₂⟩ := hinv.u_eq r₂ r₂.2
    have hu₁' : (spsvd X R hRn hRp).u r₁ = s₁ • cand ((spsvdRun X R hRn hRp R).rowIdx r₁) := hu₁
    have hu₂' : (spsvd X R hRn hRp).u r₂ = s₂ • cand ((spsvdRun X R hRn hRp R).rowIdx r₂) := hu₂
    have hidx : (spsvdRun X R hRn hRp R).rowIdx r₁ ≠ (spsvdRun X R hRn hRp R).rowIdx r₂ :=
      fun heq ↦ h (hinv.rowIdx_inj r₁ r₂ r₁.2 r₂.2 heq)
    rw [hu₁', hu₂', inner_smul_left, inner_smul_right, conj_trivial,
      orthonormal_iff_ite.1 horth_cand _ _, ite_eq_right hidx, mul_zero, mul_zero]

/-- Every SpSVD right singular vector has unit Euclidean norm. -/
@[simp] theorem spsvd_norm_v {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) (r : Fin R) :
    ‖(spsvd X R hRn hRp).v r‖ = 1 := (spsvd_orthonormal_v X R hRn hRp).1 r

/-- Every SpSVD left singular vector has unit Euclidean norm. -/
@[simp] theorem spsvd_norm_u {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) (r : Fin R) :
    ‖(spsvd X R hRn hRp).u r‖ = 1 := (spsvd_orthonormal_u X R hRn hRp).1 r

/-- The rank-`R` SpSVD right singular subspace `V_R^{Sp}(X) : TauCeti.finiteGrassmannian ℝ R p`. -/
def spsvdRightSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : TauCeti.finiteGrassmannian ℝ R p :=
  orthonormalSubspace (spsvd X R hRn hRp).v (spsvd_orthonormal_v X R hRn hRp)

/-- Definitional expansion of `spsvdRightSubspace`. -/
theorem spsvdRightSubspace_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : spsvdRightSubspace X R hRn hRp =
      orthonormalSubspace (spsvd X R hRn hRp).v (spsvd_orthonormal_v X R hRn hRp) := (rfl)

/-- The rank-`R` SpSVD left singular subspace `U_R^{Sp}(X) : TauCeti.finiteGrassmannian ℝ R n`. -/
def spsvdLeftSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : TauCeti.finiteGrassmannian ℝ R n :=
  orthonormalSubspace (spsvd X R hRn hRp).u (spsvd_orthonormal_u X R hRn hRp)

/-- Definitional expansion of `spsvdLeftSubspace`. -/
theorem spsvdLeftSubspace_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : spsvdLeftSubspace X R hRn hRp =
      orthonormalSubspace (spsvd X R hRn hRp).u (spsvd_orthonormal_u X R hRn hRp) := (rfl)

/-- The Euclidean subspace of `spsvdRightSubspace` is `span (range (spsvd ...).v)`. -/
theorem toEuclidean_spsvdRightSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : (spsvdRightSubspace X R hRn hRp).toEuclidean =
      Submodule.span ℝ (Set.range (spsvd X R hRn hRp).v) := toEuclidean_orthonormalSubspace _ _

/-- The Euclidean subspace of `spsvdLeftSubspace` is `span (range (spsvd ...).u)`. -/
theorem toEuclidean_spsvdLeftSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : (spsvdLeftSubspace X R hRn hRp).toEuclidean =
      Submodule.span ℝ (Set.range (spsvd X R hRn hRp).u) := toEuclidean_orthonormalSubspace _ _

/-- `spsvdRightSubspace X R hRn hRp` equals `rightSingularSubspace (rowNormalize X) R hRp`. -/
theorem spsvdRightSubspace_eq_rightSingularSubspace_rowNormalize {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvdRightSubspace X R hRn hRp = rightSingularSubspace (rowNormalize X) R hRp := by
  apply toEuclidean_injective
  rw [toEuclidean_spsvdRightSubspace, toEuclidean_rightSingularSubspace]
  have hinv := spsvdInv_run X R hRn hRp R
  have hv : ∀ r, (spsvd X R hRn hRp).v r =
      rightSingularVec (rowNormalize X) (Fin.castLE hRp ((spsvdRun X R hRn hRp R).colIdx r)) :=
    fun r ↦ hinv.v_eq r r.2
  have hsurj : Function.Surjective (spsvdRun X R hRn hRp R).colIdx :=
    Finite.injective_iff_bijective.1 (fun r₁ r₂ h ↦ hinv.colIdx_inj r₁ r₂ r₁.2 r₂.2 h) |>.2
  congr 1; ext y; simp only [Set.mem_range]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨(spsvdRun X R hRn hRp R).colIdx r, by rw [← hr, hv r]⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hsurj j; exact ⟨r, by rw [← hj, hv r]⟩

/-- `spsvdLeftSubspace X R hRn hRp` equals `leftSingularSubspace (colNormalize X) R hRn`. -/
theorem spsvdLeftSubspace_eq_leftSingularSubspace_colNormalize {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvdLeftSubspace X R hRn hRp = leftSingularSubspace (colNormalize X) R hRn := by
  apply toEuclidean_injective
  rw [toEuclidean_spsvdLeftSubspace, toEuclidean_leftSingularSubspace]
  have hinv := spsvdInv_run X R hRn hRp R
  have hsurj : Function.Surjective (spsvdRun X R hRn hRp R).rowIdx :=
    Finite.injective_iff_bijective.1 (fun r₁ r₂ h ↦ hinv.rowIdx_inj r₁ r₂ r₁.2 r₂.2 h) |>.2
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨r, rfl⟩
    obtain ⟨s, _, hu⟩ := hinv.u_eq r r.2
    rw [show (spsvd X R hRn hRp).u r = s • leftSingularVec (colNormalize X)
      (Fin.castLE hRn ((spsvdRun X R hRn hRp R).rowIdx r)) from hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(spsvdRun X R hRn hRp R).rowIdx r, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨r, rfl⟩ := hsurj i; obtain ⟨s, hs, hu⟩ := hinv.u_eq r r.2
    have hsmul : leftSingularVec (colNormalize X)
        (Fin.castLE hRn ((spsvdRun X R hRn hRp R).rowIdx r)) = s • (spsvd X R hRn hRp).u r := by
      have hu' : (spsvd X R hRn hRp).u r = _ := hu
      rw [hu', smul_smul]; rcases hs with rfl | rfl <;> simp
    change leftSingularVec (colNormalize X) (Fin.castLE hRn ((spsvdRun X R hRn hRp R).rowIdx r)) ∈ _
    rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Transpose duality `spsvdLeftSubspace X R hRn hRp = spsvdRightSubspace Xᵀ R hRp hRn`. -/
theorem spsvdLeftSubspace_eq_spsvdRightSubspace_transpose {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvdLeftSubspace X R hRn hRp = spsvdRightSubspace Xᵀ R hRp hRn := by
  rw [spsvdLeftSubspace_eq_leftSingularSubspace_colNormalize,
    spsvdRightSubspace_eq_rightSingularSubspace_rowNormalize,
    leftSingularSubspace_eq_rightSingularSubspace_transpose,
    colNormalize_eq_rowNormalize_transpose, Matrix.transpose_transpose]

/-- Rank-1 SpSVD right singular vector identity:
`(spsvd X 1 h1n h1p).v 0 = rightSingularVec (rowNormalize X) ⟨0, h1p⟩`. -/
theorem spsvd_rankOne_v_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (h1n : 1 ≤ n) (h1p : 1 ≤ p) :
    (spsvd X 1 h1n h1p).v 0 = rightSingularVec (rowNormalize X) ⟨0, h1p⟩ := by
  have hinv := spsvdInv_run X 1 h1n h1p 1
  have hidx : (spsvdRun X 1 h1n h1p 1).colIdx 0 = 0 :=
    Subsingleton.elim ((spsvdRun X 1 h1n h1p 1).colIdx 0) 0
  have hv0 : (spsvd X 1 h1n h1p).v 0 =
      rightSingularVec (rowNormalize X) (Fin.castLE h1p ((spsvdRun X 1 h1n h1p 1).colIdx 0)) :=
    hinv.v_eq 0 Nat.zero_lt_one
  rw [hv0, hidx]; rfl

end SpSVD

/-! ### 4. Breakdown-Point Bridges and Element-Wise Loss SVD (`Equation (4)`) -/

section BreakdownAndELSVD

/-- Principal-angle `subspaceAngle V W = V.toEuclidean.principalAngles W.toEuclidean 0`. -/
theorem subspaceAngle_eq_principalAngles_zero {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V W = V.toEuclidean.principalAngles W.toEuclidean 0 := by
  rw [subspaceAngle_def, gapDist_eq_directedProjectionGap, ← Submodule.principalSines_zero,
    Submodule.principalAngles_apply]

/-- `subspaceAngle V W < π / 2` iff `V.toEuclidean` and `W.toEuclideanᗮ` are disjoint. -/
theorem subspaceAngle_lt_pi_div_two_iff_disjoint {R k : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ R k} :
    subspaceAngle V W < Real.pi / 2 ↔ Disjoint V.toEuclidean W.toEuclideanᗮ := by
  rw [subspaceAngle_lt_pi_div_two_iff_gapDist_lt_one, gapDist_lt_one_iff_disjoint_orthogonal]

/-- For rank-1 subspaces, `subspaceAngle V W = Real.arcsin (chordalDist V W)`. -/
theorem subspaceAngle_eq_arcsin_chordalDist_of_rank_one {k : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ 1 k) :
    subspaceAngle V W = Real.arcsin (chordalDist V W) := by
  have hle : gapDist V W ≤ chordalDist V W := gapDist_le_chordalDist V W
  have hge : chordalDist V W ≤ gapDist V W := by
    simpa using chordalDist_le_sqrt_rank_mul_gapDist V W
  rw [subspaceAngle_def, le_antisymm hle hge]

/-- Upper comparison `subspaceAngle V W ≤ Real.arcsin (chordalDist V W)`. -/
theorem subspaceAngle_le_arcsin_chordalDist {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V W ≤ Real.arcsin (chordalDist V W) :=
  Real.arcsin_le_arcsin (gapDist_le_chordalDist V W)

/-- Lower comparison `Real.arcsin (chordalDist V W / √R) ≤ subspaceAngle V W`. -/
theorem arcsin_chordalDist_div_sqrt_le_subspaceAngle {R k : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ R k) :
    Real.arcsin (chordalDist V W / √(R : ℝ)) ≤ subspaceAngle V W := by
  rw [subspaceAngle_def]; refine Real.arcsin_le_arcsin ?_
  by_cases hR : R = 0
  · subst hR; simp [gapDist_nonneg V W]
  · have hpos : 0 < √(R : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
    rw [div_le_iff₀ hpos, mul_comm]; exact chordalDist_le_sqrt_rank_mul_gapDist V W

private theorem toNat_sInf_natCast_eq (S : Set ℕ) :
    (sInf ((Nat.cast : ℕ → ℕ∞) '' S)).toNat = sInf S := by
  by_cases hS : S.Nonempty
  · have hmin : sInf S ∈ S ∧ ∀ j ∈ S, sInf S ≤ j := ⟨Nat.sInf_mem hS, fun _ hj ↦ Nat.sInf_le hj⟩
    have hs : sInf ((Nat.cast : ℕ → ℕ∞) '' S) = ((sInf S : ℕ) : ℕ∞) :=
      le_antisymm (sInf_le (Set.mem_image_of_mem _ hmin.1))
        (le_sInf fun x ⟨j, hj, hx⟩ ↦ hx ▸ Nat.cast_le.2 (hmin.2 j hj))
    rw [hs]; rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS; simp

/-- Scalar row-wise breakdown point `bp_{row}(V; X)` in `ℕ` (`0` when `bpRow V X = ⊤`). -/
def rowBreakdownPoint {n p R m : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℕ := (bpRow V X).toNat

/-- Definitional expansion of `rowBreakdownPoint`. -/
theorem rowBreakdownPoint_def {n p R m : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) : rowBreakdownPoint V X = (bpRow V X).toNat := (rfl)

/-- `rowBreakdownPoint V X` equals `sInf {l : ℕ | 1 ≤ l ∧ l ≤ n ∧ BreaksDownAtRows V X l}`. -/
theorem rowBreakdownPoint_eq_sInf {n p R m : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    rowBreakdownPoint V X = sInf {l : ℕ | 1 ≤ l ∧ l ≤ n ∧ BreaksDownAtRows V X l} := by
  rw [rowBreakdownPoint_def, bpRow_def]; exact toNat_sInf_natCast_eq _

/-- Scalar column-wise breakdown point `bp_{col}(V; X)` in `ℕ` (`0` when `bpCol V X = ⊤`). -/
def colBreakdownPoint {n p R m : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℕ := (bpCol V X).toNat

/-- Definitional expansion of `colBreakdownPoint`. -/
theorem colBreakdownPoint_def {n p R m : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) : colBreakdownPoint V X = (bpCol V X).toNat := (rfl)

/-- `colBreakdownPoint V X` equals `sInf {l : ℕ | 1 ≤ l ∧ l ≤ p ∧ BreaksDownAtCols V X l}`. -/
theorem colBreakdownPoint_eq_sInf {n p R m : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    colBreakdownPoint V X = sInf {l : ℕ | 1 ≤ l ∧ l ≤ p ∧ BreaksDownAtCols V X l} := by
  rw [colBreakdownPoint_def, bpCol_def]; exact toNat_sInf_natCast_eq _

/-- Transpose relation `colBreakdownPoint V X = rowBreakdownPoint (fun Y ↦ V Yᵀ) Xᵀ`. -/
theorem colBreakdownPoint_eq_rowBreakdownPoint_transpose {n p R m : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    colBreakdownPoint V X = rowBreakdownPoint (fun Y ↦ V Yᵀ) Xᵀ := by
  rw [colBreakdownPoint_def, rowBreakdownPoint_def]
  exact congrArg ENat.toNat (bpCol_transpose (f := fun Y ↦ V Yᵀ) (g := V) (fun Y ↦ rfl) Xᵀ)

/-- Objective function `∑_{i, j} ρ_{ij}(X_{ij} - d u_i v_j) + P₁(u) + P₂(v)` (`Equation (4)`). -/
def elSvdObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (d : ℝ) (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin p, ρ i j (X i j - d * u.ofLp i * v.ofLp j)) + P1 u + P2 v

/-- Definitional expansion of `elSvdObjective`. -/
theorem elSvdObjective_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (d : ℝ) (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    elSvdObjective X ρ P1 P2 d u v =
      (∑ i : Fin n, ∑ j : Fin p, ρ i j (X i j - d * u.ofLp i * v.ofLp j)) + P1 u + P2 v := (rfl)

/-- Feasible set for step `k` of Element-wise Loss SVD (`Equation (4)`). -/
def elSvdFeasible {n p k : ℕ} (uPrev : Fin k → EuclideanSpace ℝ (Fin n))
    (vPrev : Fin k → EuclideanSpace ℝ (Fin p)) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :=
  {t | 0 ≤ t.1 ∧ ‖t.2.1‖ = 1 ∧ ‖t.2.2‖ = 1 ∧
    (∀ l : Fin k, ⟪t.2.1, uPrev l⟫_ℝ = 0) ∧ (∀ l : Fin k, ⟪t.2.2, vPrev l⟫_ℝ = 0)}

/-- Definitional expansion of `elSvdFeasible`. -/
theorem elSvdFeasible_def {n p k : ℕ} (uPrev : Fin k → EuclideanSpace ℝ (Fin n))
    (vPrev : Fin k → EuclideanSpace ℝ (Fin p)) : elSvdFeasible uPrev vPrev =
      {t | 0 ≤ t.1 ∧ ‖t.2.1‖ = 1 ∧ ‖t.2.2‖ = 1 ∧
        (∀ l : Fin k, ⟪t.2.1, uPrev l⟫_ℝ = 0) ∧ (∀ l : Fin k, ⟪t.2.2, vPrev l⟫_ℝ = 0)} := (rfl)

/-- Existence of a unit vector orthogonal to `k < d` vectors in `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_unit_orthogonal_of_finrank_lt {d k : ℕ} (hk : k < d)
    (w : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 ∧ ∀ l : Fin k, ⟪z, w l⟫_ℝ = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range w)
  have hS_le : Module.finrank ℝ S ≤ k := (finrank_range_le_card w).trans (by simp)
  have hbot : Sᗮ ≠ ⊥ := fun h ↦ by
    have hsum := S.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨y, hy_mem, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.2 hy0
  refine ⟨(‖y‖⁻¹ : ℝ) • y, ?_, fun l ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hy_norm.le),
      inv_mul_cancel₀ hy_norm.ne']
  · rw [inner_smul_left, conj_trivial, real_inner_comm (w l) y,
      (Submodule.mem_orthogonal S y).1 hy_mem (w l) (Submodule.subset_span ⟨l, rfl⟩), mul_zero]

/-- Step selection helper for Element-wise Loss SVD (`Equation (4)`). -/
def elSvdStepChoice {n p k : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hkn : k < n) (hkp : k < p)
    (uPrev : Fin k → EuclideanSpace ℝ (Fin n)) (vPrev : Fin k → EuclideanSpace ℝ (Fin p)) :
    ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) := by
  classical
  let F := elSvdFeasible uPrev vPrev
  let J : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun t ↦ elSvdObjective X ρ P1 P2 t.1 t.2.1 t.2.2
  exact if hmin : ∃ t ∈ F, IsMinOn J F t then Classical.choose hmin
  else (0, Classical.choose (exists_unit_orthogonal_of_finrank_lt hkn uPrev),
    Classical.choose (exists_unit_orthogonal_of_finrank_lt hkp vPrev))

/-- When `elSvdObjective` attains its minimum on `elSvdFeasible`, `elSvdStepChoice` attains it. -/
theorem elSvdStepChoice_of_exists_min {n p k : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hkn : k < n) (hkp : k < p)
    (uPrev : Fin k → EuclideanSpace ℝ (Fin n)) (vPrev : Fin k → EuclideanSpace ℝ (Fin p))
    (hex : ∃ t ∈ elSvdFeasible uPrev vPrev,
      IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        elSvdObjective X ρ P1 P2 t.1 t.2.1 t.2.2) (elSvdFeasible uPrev vPrev) t) :
    IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      elSvdObjective X ρ P1 P2 t.1 t.2.1 t.2.2) (elSvdFeasible uPrev vPrev)
      (elSvdStepChoice ρ P1 P2 X hkn hkp uPrev vPrev) := by
  classical
  dsimp only [elSvdStepChoice]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).2

theorem elSvdStepChoice_mem {n p k : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hkn : k < n) (hkp : k < p)
    (uPrev : Fin k → EuclideanSpace ℝ (Fin n)) (vPrev : Fin k → EuclideanSpace ℝ (Fin p)) :
    elSvdStepChoice ρ P1 P2 X hkn hkp uPrev vPrev ∈ elSvdFeasible uPrev vPrev := by
  classical
  dsimp only [elSvdStepChoice]; split_ifs with hmin
  · exact (Classical.choose_spec hmin).1
  · have hu := Classical.choose_spec (exists_unit_orthogonal_of_finrank_lt hkn uPrev)
    have hv := Classical.choose_spec (exists_unit_orthogonal_of_finrank_lt hkp vPrev)
    exact ⟨le_rfl, hu.1, hv.1, hu.2, hv.2⟩

/-- Single step update of the sequential Element-wise Loss SVD recursion. -/
def elSvdNext {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p)
    (k : ℕ) (st : SpsvdResult n p R) : SpsvdResult n p R :=
  if hk : k < R then
    let uPrev : Fin k → EuclideanSpace ℝ (Fin n) := fun l ↦ st.u ⟨l.1, lt_trans l.2 hk⟩
    let vPrev : Fin k → EuclideanSpace ℝ (Fin p) := fun l ↦ st.v ⟨l.1, lt_trans l.2 hk⟩
    let choice := elSvdStepChoice ρ P1 P2 X (lt_of_lt_of_le hk hRn) (lt_of_lt_of_le hk hRp)
      uPrev vPrev
    let r : Fin R := ⟨k, hk⟩
    { d := Function.update st.d r choice.1
      u := Function.update st.u r choice.2.1
      v := Function.update st.v r choice.2.2 }
  else st

/-- Step unfolding of `elSvdNext` when `k < R`. -/
theorem elSvdNext_eq_of_lt {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p)
    {k : ℕ} (hk : k < R) (st : SpsvdResult n p R) :
    ∃ c : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p),
      c = elSvdStepChoice ρ P1 P2 X (lt_of_lt_of_le hk hRn) (lt_of_lt_of_le hk hRp)
        (fun l : Fin k ↦ st.u ⟨l.1, lt_trans l.2 hk⟩)
        (fun l : Fin k ↦ st.v ⟨l.1, lt_trans l.2 hk⟩) ∧
      elSvdNext ρ P1 P2 X R hRn hRp k st =
        { d := Function.update st.d ⟨k, hk⟩ c.1
          u := Function.update st.u ⟨k, hk⟩ c.2.1
          v := Function.update st.v ⟨k, hk⟩ c.2.2 } :=
  ⟨_, rfl, by unfold elSvdNext; exact dite_eq_left hk⟩

/-- `k`-step state of the sequential Element-wise Loss SVD recursion. -/
def elSvdRun {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) :
    SpsvdResult n p R :=
  Nat.rec ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ (fun m st ↦ elSvdNext ρ P1 P2 X R hRn hRp m st) k

private theorem update_orth_step {R d : ℕ} (w : Fin R → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k < R) (z : EuclideanSpace ℝ (Fin d))
    (hw : ∀ r₁ r₂ : Fin R, (r₁ : ℕ) < k → (r₂ : ℕ) < k → r₁ ≠ r₂ → ⟪w r₁, w r₂⟫_ℝ = 0)
    (hz : ∀ l : Fin k, ⟪z, w ⟨l.1, lt_trans l.2 hk⟩⟫_ℝ = 0) :
    ∀ r₁ r₂ : Fin R, (r₁ : ℕ) < k + 1 → (r₂ : ℕ) < k + 1 → r₁ ≠ r₂ →
      ⟪Function.update w ⟨k, hk⟩ z r₁, Function.update w ⟨k, hk⟩ z r₂⟫_ℝ = 0 := by
  intro r₁ r₂ h1 h2 hne
  rw [update_lt_apply _ k hk _ r₁ h1, update_lt_apply _ k hk _ r₂ h2]
  rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1' | h1' <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2' | h2'
  · rw [dite_eq_left h1', dite_eq_left h2']; exact hw r₁ r₂ h1' h2' hne
  · have hnot : ¬ (r₂ : ℕ) < k := by omega
    rw [dite_eq_left h1', dite_eq_right hnot, real_inner_comm]; exact hz ⟨r₁.1, h1'⟩
  · have hnot : ¬ (r₁ : ℕ) < k := by omega
    rw [dite_eq_right hnot, dite_eq_left h2']; exact hz ⟨r₂.1, h2'⟩
  · exact False.elim (hne (Fin.ext (by omega)))

private theorem elSvd_orthonormal_inv {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) :
    (∀ r : Fin R, (r : ℕ) < k →
      0 ≤ (elSvdRun ρ P1 P2 X R hRn hRp k).d r ∧
      ‖(elSvdRun ρ P1 P2 X R hRn hRp k).u r‖ = 1 ∧
      ‖(elSvdRun ρ P1 P2 X R hRn hRp k).v r‖ = 1) ∧
    (∀ r₁ r₂ : Fin R, (r₁ : ℕ) < k → (r₂ : ℕ) < k → r₁ ≠ r₂ →
      ⟪(elSvdRun ρ P1 P2 X R hRn hRp k).u r₁, (elSvdRun ρ P1 P2 X R hRn hRp k).u r₂⟫_ℝ = 0 ∧
      ⟪(elSvdRun ρ P1 P2 X R hRn hRp k).v r₁, (elSvdRun ρ P1 P2 X R hRn hRp k).v r₂⟫_ℝ = 0) := by
  induction k with
  | zero => exact ⟨fun _ h ↦ by omega, fun _ _ h ↦ by omega⟩
  | succ k ih =>
    have hstep : elSvdRun ρ P1 P2 X R hRn hRp (k + 1) =
        elSvdNext ρ P1 P2 X R hRn hRp k (elSvdRun ρ P1 P2 X R hRn hRp k) := rfl
    rw [hstep]
    set st := elSvdRun ρ P1 P2 X R hRn hRp k
    rcases ih with ⟨ih_norm, ih_orth⟩
    by_cases hk : k < R
    · let uPrev : Fin k → EuclideanSpace ℝ (Fin n) := fun l ↦ st.u ⟨l.1, lt_trans l.2 hk⟩
      let vPrev : Fin k → EuclideanSpace ℝ (Fin p) := fun l ↦ st.v ⟨l.1, lt_trans l.2 hk⟩
      let choice := elSvdStepChoice ρ P1 P2 X (lt_of_lt_of_le hk hRn) (lt_of_lt_of_le hk hRp)
        uPrev vPrev
      have hmem := elSvdStepChoice_mem ρ P1 P2 X
        (lt_of_lt_of_le hk hRn) (lt_of_lt_of_le hk hRp) uPrev vPrev
      rw [elSvdFeasible_def] at hmem
      rcases hmem with ⟨hd0, hu1, hv1, hu_orth, hv_orth⟩
      rw [elSvdNext, dite_eq_left hk]
      refine ⟨fun r hr ↦ ?_, fun r₁ r₂ h1 h2 hne ↦ ?_⟩
      · dsimp only
        rw [update_lt_apply _ k hk _ r hr, update_lt_apply _ k hk _ r hr,
          update_lt_apply _ k hk _ r hr]
        split_ifs with hr'
        · exact ih_norm r hr'
        · exact ⟨hd0, hu1, hv1⟩
      · exact ⟨update_orth_step st.u k hk choice.2.1
            (fun a b ha hb h ↦ (ih_orth a b ha hb h).1) hu_orth r₁ r₂ h1 h2 hne,
          update_orth_step st.v k hk choice.2.2
            (fun a b ha hb h ↦ (ih_orth a b ha hb h).2) hv_orth r₁ r₂ h1 h2 hne⟩
    · rw [elSvdNext, dite_eq_right hk]
      exact ⟨fun r hr ↦ ih_norm r (by omega), fun r₁ r₂ h1 h2 ↦ ih_orth r₁ r₂ (by omega) (by omega)⟩

private theorem orthonormal_of_norm_inner_zero {d R : ℕ} (w : Fin R → EuclideanSpace ℝ (Fin d))
    (hnorm : ∀ r, ‖w r‖ = 1) (horth : ∀ r₁ r₂, r₁ ≠ r₂ → ⟪w r₁, w r₂⟫_ℝ = 0) :
    Orthonormal ℝ w := by
  refine orthonormal_iff_ite.2 fun r₁ r₂ ↦ ?_
  by_cases h : r₁ = r₂
  · subst h; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hnorm r₁, one_pow]
  · rw [ite_eq_right h]; exact horth r₁ r₂ h

/-- Sequential Element-wise Loss SVD (`Equation (4)`) applied to `X : Matrix (Fin n) (Fin p) ℝ`. -/
def elSvd {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) : SpsvdResult n p R :=
  elSvdRun ρ P1 P2 X R hRn hRp R

/-- Every singular value produced by `elSvd` is nonnegative. -/
theorem elSvd_nonneg_d {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) (r : Fin R) :
    0 ≤ (elSvd ρ P1 P2 X R hRn hRp).d r :=
  ((elSvd_orthonormal_inv ρ P1 P2 X R hRn hRp R).1 r r.2).1

/-- The left singular vectors produced by `elSvd` form an orthonormal family. -/
theorem elSvd_orthonormal_u {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    Orthonormal ℝ (elSvd ρ P1 P2 X R hRn hRp).u :=
  have hinv := elSvd_orthonormal_inv ρ P1 P2 X R hRn hRp R
  orthonormal_of_norm_inner_zero _ (fun r ↦ (hinv.1 r r.2).2.1)
    fun r₁ r₂ h ↦ (hinv.2 r₁ r₂ r₁.2 r₂.2 h).1

/-- The right singular vectors produced by `elSvd` form an orthonormal family. -/
theorem elSvd_orthonormal_v {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    Orthonormal ℝ (elSvd ρ P1 P2 X R hRn hRp).v :=
  have hinv := elSvd_orthonormal_inv ρ P1 P2 X R hRn hRp R
  orthonormal_of_norm_inner_zero _ (fun r ↦ (hinv.1 r r.2).2.2)
    fun r₁ r₂ h ↦ (hinv.2 r₁ r₂ r₁.2 r₂.2 h).2

/-- Element-wise Loss SVD left and right singular subspaces (`Equation (4)`). -/
def elSvdSubspaces {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    TauCeti.finiteGrassmannian ℝ R n × TauCeti.finiteGrassmannian ℝ R p :=
  (orthonormalSubspace (elSvd ρ P1 P2 X R hRn hRp).u (elSvd_orthonormal_u ρ P1 P2 X R hRn hRp),
    orthonormalSubspace (elSvd ρ P1 P2 X R hRn hRp).v (elSvd_orthonormal_v ρ P1 P2 X R hRn hRp))

/-- Definitional expansion of `elSvdSubspaces`. -/
theorem elSvdSubspaces_def {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    elSvdSubspaces ρ P1 P2 X R hRn hRp =
      (orthonormalSubspace (elSvd ρ P1 P2 X R hRn hRp).u (elSvd_orthonormal_u ρ P1 P2 X R hRn hRp),
        orthonormalSubspace (elSvd ρ P1 P2 X R hRn hRp).v
          (elSvd_orthonormal_v ρ P1 P2 X R hRn hRp)) := (rfl)
/-- Euclidean subspaces of `elSvdSubspaces` are `span (range .u)` and `span (range .v)`. -/
theorem toEuclidean_elSvdSubspaces {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) :
    (elSvdSubspaces ρ P1 P2 X R hRn hRp).1.toEuclidean =
        Submodule.span ℝ (Set.range (elSvd ρ P1 P2 X R hRn hRp).u) ∧
      (elSvdSubspaces ρ P1 P2 X R hRn hRp).2.toEuclidean =
        Submodule.span ℝ (Set.range (elSvd ρ P1 P2 X R hRn hRp).v) :=
  ⟨toEuclidean_orthonormalSubspace _ (elSvd_orthonormal_u ρ P1 P2 X R hRn hRp),
    toEuclidean_orthonormalSubspace _ (elSvd_orthonormal_v ρ P1 P2 X R hRn hRp)⟩
end BreakdownAndELSVD
end
end Papers.arxiv_2402_09754
