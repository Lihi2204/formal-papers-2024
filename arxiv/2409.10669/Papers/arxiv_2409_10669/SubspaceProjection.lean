module

/- Source paper attribution (adapted work):
   Adapted from: Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling,
   Xilin Zhou, and Marco Pavone, "Realistic Extreme Behavior Generation for Improved AV Testing",
   arXiv:2409.10669 (v1), https://arxiv.org/abs/2409.10669v1. Copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Optimal Subspace Rejection and Realism Constraint Projections

This module formalizes the linear-algebraic projection theory, optimal rank-`k` spectral subspace
removal, and constrained parameter-space projections from Sections IV-C and IV-E of Dyro et al.,
*Realistic Extreme Behavior Generation for Improved AV Testing* (`arXiv:2409.10669v1`).

Given a symmetric Hessian approximation `H = U S Uᵀ` around a pretrained parameter vector
`θStar ∈ ℝⁿ` and an `n × k` orthonormal frame `P` (`Pᵀ P = I`), the complementary orthogonal
rejection `I - P Pᵀ` removes components along the range of `P`. Selecting `P^\star = U[:, 1:k]`
minimizes both the worst-case unit-ball quadratic likelihood loss
`Δz ↦ ⟪(I - P Pᵀ) Δz, H (I - P Pᵀ) Δz⟫` and the spectral operator norm `‖H (I - P Pᵀ)‖` over all
`n × k` orthonormal matrices `P`, attaining the `(k + 1)`-st spectral value
`tailSpectralBound s k`. Combining this subspace constraint with an `L²`-neighborhood of radius
`r ≥ 0` yields the compact convex realism set `realismConstraintSet θStar P r`, whose exact
nearest-point Euclidean projection factors as `realismProj` (`euclideanBallProj` composed with
`affineSubspaceProj`).

## Main declarations

* `fullRankRangeProj`, `orthRejectMatrix`, `orthRejectVec`:
  column-space projection `A (Aᵀ A)⁻¹ Aᵀ`, least-squares range optimality, simplification to
  `P Pᵀ` for orthonormal `P`, and complementary orthogonal rejection `(I - P Pᵀ) z`.
* `topCols`, `tailSpectralBound`: leading `k`-column submatrix
  `U[:, 1:k]` and residual `(k + 1)`-st spectral bound, with exact operator-norm attainment
  (`opNorm_mul_orthRejectMatrix_topCols`), global operator-norm optimality over all
  orthonormal `P` (`Papers.arxiv_2409_10669.tailSpectralBound_le_opNorm_mul_orthRejectMatrix`,
  `opNorm_mul_orthRejectMatrix_topCols_le`), unit-ball quadratic probability-loss
  attainment and global optimality (`Papers.arxiv_2409_10669.inner_orthRejectVec_topCols_le`,
  `Papers.arxiv_2409_10669.sSup_inner_orthRejectVec_topCols`,
  `Papers.arxiv_2409_10669.tailSpectralBound_le_sSup_inner_orthRejectVec`,
  `Papers.arxiv_2409_10669.sSup_inner_orthRejectVec_topCols_le`), and a `Fin 2` non-eigenbasis
  comparison witness (`Papers.arxiv_2409_10669.exists_nonEigenbasis_quadratic_lt_opNorm_fin_two`).
* `Papers.arxiv_2409_10669.realismConstraintSet`, `Papers.arxiv_2409_10669.affineSubspaceProj`,
  `Papers.arxiv_2409_10669.paperBallProjFormula`, `Papers.arxiv_2409_10669.euclideanBallProj`,
  `realismProj`: the realism constraint set `C_realism`, affine subspace projection
  `Π_P`, verbatim Equation (9) ball formula and MTR-radius counterexample
  (`paperBallProjFormula_counterexample_mtr_radius`), and repaired `L²`-ball and
  intersection projections with variational inequalities, `1`-Lipschitz non-expansiveness, and
  unique Euclidean `argmin` optimality.

## Source correspondence

* `sections/04_approach.tex`, lines 52–55 and 74–82 (Section IV-C, Equation (4) and *Projection
  Operation*): `fullRankRangeProj`, `orthRejectMatrix`,
  `Papers.arxiv_2409_10669.orthRejectVec`, `Papers.arxiv_2409_10669.norm_sub_fullRankRangeProj_le`,
  `Papers.arxiv_2409_10669.fullRankRangeProj_of_transpose_mul_self`,
  `Papers.arxiv_2409_10669.norm_sq_eq_norm_proj_sq_add_norm_orthRejectVec_sq`.
* `sections/04_approach.tex`, lines 56–73 (Section IV-C, Equations (5)–(6) and
  `P^\star = U[:, 1:k]`): `topCols`, `tailSpectralBound`,
  `Papers.arxiv_2409_10669.opNorm_mul_orthRejectMatrix_topCols`,
  `Papers.arxiv_2409_10669.opNorm_mul_orthRejectMatrix_topCols_le`,
  `Papers.arxiv_2409_10669.sSup_inner_orthRejectVec_topCols`,
  `Papers.arxiv_2409_10669.tailSpectralBound_le_sSup_inner_orthRejectVec`.
* `sections/04_approach.tex`, lines 98–125 (Section IV-E, Equation (8), `Π_P`, and Equation (9)):
  `realismConstraintSet`, `inner_le_of_mem_realismConstraintSet_topCols`,
  `Papers.arxiv_2409_10669.affineSubspaceProj`, `Papers.arxiv_2409_10669.paperBallProjFormula`,
  `Papers.arxiv_2409_10669.euclideanBallProj`, `Papers.arxiv_2409_10669.realismProj`,
  `norm_sub_realismProj_le`, `eq_realismProj_of_norm_sub_le`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2409_10669

/-! ### Part 1: Range Projection and Complementary Orthogonal Rejection -/

section RangeAndRejection

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have h : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm
  rw [h, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]

private lemma norm_toEuclideanLin_le_opNorm_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) M x,
    ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).le_opNorm x

/-- Column-space projection matrix `A (Aᵀ A)⁻¹ Aᵀ` associated with an `n × k` matrix `A`. -/
noncomputable def fullRankRangeProj {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

/-- Definitional formula for `fullRankRangeProj`. -/
theorem fullRankRangeProj_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    fullRankRangeProj A = A * (Aᵀ * A)⁻¹ * Aᵀ := by rfl

/-- `fullRankRangeProj A` is always a symmetric `n × n` matrix. -/
theorem isSymm_fullRankRangeProj {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    (fullRankRangeProj A).IsSymm := by
  rw [Matrix.IsSymm, fullRankRangeProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- When `Aᵀ A` is invertible, `fullRankRangeProj A` is idempotent. -/
theorem fullRankRangeProj_mul_self {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A).det) :
    fullRankRangeProj A * fullRankRangeProj A = fullRankRangeProj A := by
  have hinv : (Aᵀ * A)⁻¹ * (Aᵀ * A) = 1 := Matrix.nonsing_inv_mul _ hA
  calc
    fullRankRangeProj A * fullRankRangeProj A
        = A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * (Aᵀ * A)⁻¹ * Aᵀ := by
          simp only [fullRankRangeProj_def, Matrix.mul_assoc]
    _ = fullRankRangeProj A := by
          rw [hinv, Matrix.mul_one, fullRankRangeProj_def]

private lemma transpose_mul_fullRankRangeProj {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A).det) :
    Aᵀ * fullRankRangeProj A = Aᵀ := by
  calc
    Aᵀ * fullRankRangeProj A = ((Aᵀ * A) * (Aᵀ * A)⁻¹) * Aᵀ := by
      simp only [fullRankRangeProj_def, Matrix.mul_assoc]
    _ = Aᵀ := by rw [Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]

private lemma norm_sub_toEuclideanLin_sq_eq {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A).det) (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    ‖z - A.toEuclideanLin u‖ ^ 2 =
      ‖z - (fullRankRangeProj A).toEuclideanLin z‖ ^ 2 +
        ‖(fullRankRangeProj A).toEuclideanLin z - A.toEuclideanLin u‖ ^ 2 := by
  set zHat := (fullRankRangeProj A).toEuclideanLin z
  let uHat : EuclideanSpace ℝ (Fin k) := ((Aᵀ * A)⁻¹ * Aᵀ).toEuclideanLin z
  have hzHat : zHat = A.toEuclideanLin uHat := by
    simp [zHat, uHat, fullRankRangeProj_def, toEuclideanLin_mul_apply, Matrix.mul_assoc]
  have hAT_zHat : Aᵀ.toEuclideanLin zHat = (Aᵀ * fullRankRangeProj A).toEuclideanLin z := by
    rw [toEuclideanLin_mul_apply]
  have horth : ⟪z - zHat, zHat - A.toEuclideanLin u⟫_ℝ = 0 := by
    rw [hzHat, ← map_sub, inner_toEuclideanLin_right, ← hzHat, map_sub, hAT_zHat,
      transpose_mul_fullRankRangeProj hA, sub_self, inner_zero_left]
  have hsplit : z - A.toEuclideanLin u = (z - zHat) + (zHat - A.toEuclideanLin u) := by abel
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- Least-squares range optimality of `fullRankRangeProj A`: when `Aᵀ A` is invertible,
`(fullRankRangeProj A) z` minimizes the Euclidean residual `‖z - A u‖` over all `u ∈ ℝᵏ`. -/
theorem norm_sub_fullRankRangeProj_le {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A).det) (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    ‖z - (fullRankRangeProj A).toEuclideanLin z‖ ≤ ‖z - A.toEuclideanLin u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_toEuclideanLin_sq_eq hA z u]
  linarith [sq_nonneg ‖(fullRankRangeProj A).toEuclideanLin z - A.toEuclideanLin u‖]

/-- A vector `A u` in the range of `A` attains the minimum distance to `z` if and only if
`A u = (fullRankRangeProj A) z`. -/
theorem norm_sub_fullRankRangeProj_eq_iff {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : IsUnit (Aᵀ * A).det) (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    ‖z - (fullRankRangeProj A).toEuclideanLin z‖ = ‖z - A.toEuclideanLin u‖ ↔
      A.toEuclideanLin u = (fullRankRangeProj A).toEuclideanLin z := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_toEuclideanLin_sq_eq hA z u]
  constructor
  · intro h
    have hsq : ‖(fullRankRangeProj A).toEuclideanLin z - A.toEuclideanLin u‖ ^ 2 = 0 := by linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  · intro h
    rw [h]
    simp

/-- For an orthonormal-column matrix `P` (`Pᵀ P = I`), `fullRankRangeProj P` simplifies to
`P Pᵀ`. -/
@[simp, grind =]
theorem fullRankRangeProj_of_transpose_mul_self {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) :
    fullRankRangeProj P = P * Pᵀ := by
  rw [fullRankRangeProj_def, hP, inv_one, Matrix.mul_one]

/-- Complementary orthogonal rejection matrix `I - P Pᵀ` removing components in the column space
of `P`. -/
def orthRejectMatrix {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - P * Pᵀ

/-- Definitional formula for `orthRejectMatrix`. -/
theorem orthRejectMatrix_def {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    orthRejectMatrix P = 1 - P * Pᵀ := by rfl

/-- Complementary orthogonal rejection vector `(I - P Pᵀ) z` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def orthRejectVec {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (orthRejectMatrix P).toEuclideanLin z

/-- Definitional formula for `orthRejectVec`. -/
theorem orthRejectVec_def {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    orthRejectVec P z = (orthRejectMatrix P).toEuclideanLin z := by rfl

@[simp, grind =]
theorem orthRejectVec_zero {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    orthRejectVec P 0 = 0 := by
  simp [orthRejectVec_def]

/-- `orthRejectVec P z` expands as `z - (P Pᵀ) z`. -/
theorem orthRejectVec_eq_sub {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    orthRejectVec P z = z - (P * Pᵀ).toEuclideanLin z := by
  simp [orthRejectVec_def, orthRejectMatrix_def, Matrix.toEuclideanLin]

/-- `orthRejectMatrix P` is always symmetric. -/
theorem isSymm_orthRejectMatrix {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    (orthRejectMatrix P).IsSymm := by
  rw [Matrix.IsSymm, orthRejectMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For orthonormal columns `Pᵀ P = I`, `orthRejectMatrix P` is idempotent. -/
theorem orthRejectMatrix_mul_self {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) :
    orthRejectMatrix P * orthRejectMatrix P = orthRejectMatrix P := by
  have hPP : (P * Pᵀ) * (P * Pᵀ) = P * Pᵀ := by
    calc
      (P * Pᵀ) * (P * Pᵀ) = P * (Pᵀ * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Pᵀ := by rw [hP, Matrix.mul_one]
  rw [orthRejectMatrix_def, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]

/-- For orthonormal columns `Pᵀ P = I`, `Pᵀ` annihilates `orthRejectMatrix P` on the left. -/
theorem transpose_mul_orthRejectMatrix {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) :
    Pᵀ * orthRejectMatrix P = 0 := by
  rw [orthRejectMatrix_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hP,
    Matrix.one_mul, sub_self]

/-- For orthonormal columns `Pᵀ P = I`, the range projector `P Pᵀ` and `orthRejectMatrix P` have
zero product. -/
theorem proj_mul_orthRejectMatrix {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) :
    (P * Pᵀ) * orthRejectMatrix P = 0 := by
  rw [Matrix.mul_assoc, transpose_mul_orthRejectMatrix hP, Matrix.mul_zero]

/-- For orthonormal columns `Pᵀ P = I`, `orthRejectVec P z` lies in `ker(Pᵀ)`. -/
theorem transpose_toEuclideanLin_orthRejectVec {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) (z : EuclideanSpace ℝ (Fin n)) :
    Pᵀ.toEuclideanLin (orthRejectVec P z) = 0 := by
  rw [orthRejectVec_def, ← toEuclideanLin_mul_apply, transpose_mul_orthRejectMatrix hP,
    map_zero, LinearMap.zero_apply]

/-- For orthonormal columns `Pᵀ P = I`, `orthRejectVec P z` is annihilated by `P Pᵀ`. -/
theorem proj_toEuclideanLin_orthRejectVec {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) (z : EuclideanSpace ℝ (Fin n)) :
    (P * Pᵀ).toEuclideanLin (orthRejectVec P z) = 0 := by
  rw [orthRejectVec_def, ← toEuclideanLin_mul_apply, proj_mul_orthRejectMatrix hP,
    map_zero, LinearMap.zero_apply]

/-- `orthRejectVec P z` fixes `z` if and only if `(P Pᵀ) z = 0`. -/
@[simp]
theorem orthRejectVec_eq_self_iff {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    orthRejectVec P z = z ↔ (P * Pᵀ).toEuclideanLin z = 0 := by
  rw [orthRejectVec_eq_sub, sub_eq_self]

/-- Over `ℝ`, `(P Pᵀ) z = 0` holds if and only if `Pᵀ z = 0`. -/
theorem proj_toEuclideanLin_eq_zero_iff {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    (P * Pᵀ).toEuclideanLin z = 0 ↔ Pᵀ.toEuclideanLin z = 0 := by
  constructor
  · intro h
    have hinner : ⟪Pᵀ.toEuclideanLin z, Pᵀ.toEuclideanLin z⟫_ℝ = 0 := by
      rw [← inner_toEuclideanLin_right, ← toEuclideanLin_mul_apply, h, inner_zero_right]
    exact inner_self_eq_zero.mp hinner
  · intro h
    rw [toEuclideanLin_mul_apply, h, map_zero]

/-- Pythagorean decomposition `‖z‖² = ‖(P Pᵀ) z‖² + ‖(I - P Pᵀ) z‖²` for orthonormal `P`. -/
theorem norm_sq_eq_norm_proj_sq_add_norm_orthRejectVec_sq {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = ‖(P * Pᵀ).toEuclideanLin z‖ ^ 2 + ‖orthRejectVec P z‖ ^ 2 := by
  have hsplit : z = (P * Pᵀ).toEuclideanLin z + orthRejectVec P z := by
    rw [orthRejectVec_eq_sub, add_sub_cancel]
  have horth : ⟪(P * Pᵀ).toEuclideanLin z, orthRejectVec P z⟫_ℝ = 0 := by
    rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_left,
      transpose_toEuclideanLin_orthRejectVec hP, inner_zero_right]
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth]
  ring

/-- Orthogonal rejection is norm-nonexpansive (`‖(I - P Pᵀ) z‖ ≤ ‖z‖`) when `Pᵀ P = I`. -/
theorem norm_orthRejectVec_le {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖orthRejectVec P z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_norm_proj_sq_add_norm_orthRejectVec_sq hP z]
  linarith [sq_nonneg ‖(P * Pᵀ).toEuclideanLin z‖]

end RangeAndRejection

/-! ### Part 2: Optimal Rank-`k` Subspace Removal (`P^\star = U[:, 1:k]`) -/

section OptimalSubspace

/-- Leading `n × k` column submatrix `U[:, 1:k]` formed by the first `k` columns of `U`. -/
def topCols {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n) : Matrix (Fin n) (Fin k) ℝ :=
  U.submatrix id (Fin.castLE hk)

/-- Definitional formula for `topCols`. -/
theorem topCols_def {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n) :
    topCols U hk = U.submatrix id (Fin.castLE hk) := by rfl

@[simp, grind =]
theorem topCols_apply {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n)
    (i : Fin n) (j : Fin k) :
    topCols U hk i j = U i (Fin.castLE hk j) := by rfl

/-- Residual `(k + 1)`-st spectral bound: `|s_k|` (0-indexed) when `k < n`, and `0` when `n ≤ k`. -/
def tailSpectralBound {n : ℕ} (s : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hlt : k < n then |s ⟨k, hlt⟩| else 0

/-- Definitional formula for `tailSpectralBound`. -/
theorem tailSpectralBound_def {n : ℕ} (s : Fin n → ℝ) (k : ℕ) :
    tailSpectralBound s k = if hlt : k < n then |s ⟨k, hlt⟩| else 0 := by rfl

/-- `tailSpectralBound s k` is always nonnegative. -/
theorem tailSpectralBound_nonneg {n : ℕ} (s : Fin n → ℝ) (k : ℕ) :
    0 ≤ tailSpectralBound s k := by
  rw [tailSpectralBound_def]
  split_ifs with hlt
  · exact abs_nonneg _
  · exact le_rfl

/-- Evaluation of `tailSpectralBound s k` when `k < n`. -/
theorem tailSpectralBound_of_lt {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hlt : k < n) :
    tailSpectralBound s k = |s ⟨k, hlt⟩| := by
  simp [tailSpectralBound_def, hlt]

@[simp, grind =]
theorem tailSpectralBound_of_ge {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hge : n ≤ k) :
    tailSpectralBound s k = 0 := by
  have hnot : ¬ k < n := not_lt.mpr hge
  simp [tailSpectralBound_def, hnot]

/-- When all spectral entries `s i` are nonnegative and `k < n`, `tailSpectralBound s k` equals
`s ⟨k, hlt⟩`. -/
theorem tailSpectralBound_eq_of_nonneg {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {k : ℕ}
    (hlt : k < n) :
    tailSpectralBound s k = s ⟨k, hlt⟩ := by
  rw [tailSpectralBound_of_lt s hlt, abs_of_nonneg (hs ⟨k, hlt⟩)]

/-- If `U` is orthogonal (`Uᵀ U = I`), its first `k` columns `topCols U hk` satisfy
`(topCols U hk)ᵀ * topCols U hk = I`. -/
theorem transpose_topCols_mul_self {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (hk : k ≤ n) :
    (topCols U hk)ᵀ * topCols U hk = 1 := by
  ext i j
  have hij := congr_fun (congr_fun hU (Fin.castLE hk i)) (Fin.castLE hk j)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hij

private lemma topCols_mul_transpose {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n) :
    topCols U hk * (topCols U hk)ᵀ =
      U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (1 : ℝ) else 0) * Uᵀ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, topCols_apply, Matrix.transpose_apply]
  let g : Fin n → ℝ := fun i ↦ U a i * (if (i : ℕ) < k then (1 : ℝ) else 0) * U b i
  have hsum :
      (∑ j : Fin k, U a (Fin.castLE hk j) * U b (Fin.castLE hk j)) =
        ∑ j : Fin k, g (Fin.castLEEmb hk j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, j.is_lt]
  rw [hsum, ← Finset.sum_map (Finset.univ : Finset (Fin k)) (Fin.castLEEmb hk) g]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hge : ¬ (i : ℕ) < k := by
    intro hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩)
  simp [g, hge]

private lemma orthRejectMatrix_topCols_eq {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hk : k ≤ n) :
    orthRejectMatrix (topCols U hk) =
      U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else 1) * Uᵀ := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, mul_eq_one_comm.mp hU]
  have hsub :
      Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) -
          Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (1 : ℝ) else 0) =
        Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [orthRejectMatrix_def, h1, topCols_mul_transpose U hk, ← sub_mul, ← mul_sub, hsub]

/-- Exact spectral diagonalization of `H * (I - P^\star (P^\star)ᵀ)` at `P^\star = topCols U hk`,
zeroing the leading `k` spectral entries while preserving the remaining `n - k` entries. -/
theorem mul_orthRejectMatrix_topCols {n k : ℕ} {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ) (hk : k ≤ n) :
    H * orthRejectMatrix (topCols U hk) =
      U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else s i) * Uᵀ := by
  rw [hH, orthRejectMatrix_topCols_eq hU hk]
  calc
    (U * Matrix.diagonal s * Uᵀ) *
        (U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else 1) * Uᵀ)
        = U * (Matrix.diagonal s * (Uᵀ * U) *
            Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else 1)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else s i) * Uᵀ := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          refine congrArg (fun d ↦ U * Matrix.diagonal d * Uᵀ) ?_
          funext i
          split_ifs <;> ring

/-- Exact spectral diagonalization of the congruent matrix
`(I - P^\star (P^\star)ᵀ)ᵀ H (I - P^\star (P^\star)ᵀ)` at `P^\star = topCols U hk`. -/
theorem transpose_orthRejectMatrix_topCols_mul {n k : ℕ} {U H : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ) (hk : k ≤ n) :
    (orthRejectMatrix (topCols U hk))ᵀ * H * orthRejectMatrix (topCols U hk) =
      U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else s i) * Uᵀ := by
  rw [Matrix.mul_assoc, mul_orthRejectMatrix_topCols hU hH hk,
    (isSymm_orthRejectMatrix (topCols U hk)).eq, orthRejectMatrix_topCols_eq hU hk]
  calc
    (U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else 1) * Uᵀ) *
        (U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else s i) * Uᵀ)
        = U * (Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else 1) * (Uᵀ * U) *
            Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else s i)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else s i) * Uᵀ := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          refine congrArg (fun d ↦ U * Matrix.diagonal d * Uᵀ) ?_
          funext i
          split_ifs <;> ring

private lemma mem_unitaryGroup_of_transpose_mul_self {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) :
    U ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simpa [Matrix.star_eq_conjTranspose] using hU

private lemma norm_toEuclideanLin_of_transpose_mul_self {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left,
    ← toEuclideanLin_mul_apply, hU]
  simp [Matrix.toEuclideanLin]

/-- **Residual operator-norm attainment**: when `|s|` is antitone, removing `topCols U hk`
achieves `‖H (I - P^\star (P^\star)ᵀ)‖ = tailSpectralBound s k`. -/
theorem opNorm_mul_orthRejectMatrix_topCols {n k : ℕ} {U H : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs : Antitone (fun i ↦ |s i|)) (hk : k ≤ n) :
    ‖H * orthRejectMatrix (topCols U hk)‖ = tailSpectralBound s k := by
  let uU : Matrix.unitaryGroup (Fin n) ℝ := ⟨U, mem_unitaryGroup_of_transpose_mul_self hU⟩
  have huU_star : ((star uU : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
    simp [uU, Matrix.star_eq_conjTranspose]
  rw [mul_orthRejectMatrix_topCols hU hH hk,
    show U = (uU : Matrix (Fin n) (Fin n) ℝ) from rfl, ← huU_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  by_cases hlt : k < n
  · rw [tailSpectralBound_of_lt s hlt]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_
      split_ifs with hi
      · simp
      · have hle : (⟨k, hlt⟩ : Fin n) ≤ i := not_lt.mp hi
        simpa [Real.norm_eq_abs] using hs hle
    · have hval :
          ‖(fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else s i) ⟨k, hlt⟩‖ = |s ⟨k, hlt⟩| := by
        simp [Real.norm_eq_abs]
      rw [← hval]
      exact norm_le_pi_norm (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else s i) ⟨k, hlt⟩
  · have hge : n ≤ k := not_lt.mp hlt
    rw [tailSpectralBound_of_ge s hge]
    have hzero : (fun i : Fin n ↦ if (i : ℕ) < k then (0 : ℝ) else s i) = 0 := by
      ext i
      have hi : (i : ℕ) < k := lt_of_lt_of_le i.is_lt hge
      simp [hi]
    simp [hzero]

private lemma finrank_ker_transpose_toEuclideanLin {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) :
    Module.finrank ℝ (LinearMap.ker Pᵀ.toEuclideanLin) = n - k := by
  have hsurj : LinearMap.range Pᵀ.toEuclideanLin = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦
      ⟨P.toEuclideanLin y, by simp [← toEuclideanLin_mul_apply, hP, Matrix.toEuclideanLin]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker Pᵀ.toEuclideanLin
  rw [hsurj, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
  omega

private lemma exists_unit_orthRejectVec_eq_self_in_topSubspace {n k : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (hP : Pᵀ * P = 1) (hlt : k < n) :
    ∃ (z : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (k + 1))),
      ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ orthRejectVec P z = z ∧
        z = U.toEuclideanLin
          (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.succ_le_of_lt hlt)) w) := by
  let extLin :=
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.succ_le_of_lt hlt))
  let ι : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    U.toEuclideanLin.comp extLin.toLinearMap
  have hnorm_ι : ∀ w, ‖ι w‖ = ‖w‖ := fun w ↦ by
    simp [ι, norm_toEuclideanLin_of_transpose_mul_self hU]
  have hinj_ι : Function.Injective ι := fun w₁ w₂ hw ↦ by
    have h0 : ‖w₁ - w₂‖ = 0 := by rw [← hnorm_ι, map_sub, hw, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range ι
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker Pᵀ.toEuclideanLin
  have hdimV : Module.finrank ℝ V = k + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj_ι, finrank_euclideanSpace_fin]
  have hdimW : Module.finrank ℝ W = n - k := finrank_ker_transpose_toEuclideanLin hP
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hle : Module.finrank ℝ ↥(V ⊔ W) ≤ n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (V ⊔ W)
  have hpos : 0 < Module.finrank ℝ ↥(V ⊓ W) := by omega
  obtain ⟨⟨v, hv⟩, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let z : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hzV : z ∈ V := Submodule.smul_mem V ‖v‖⁻¹ hv.1
  have hzW : z ∈ W := Submodule.smul_mem W ‖v‖⁻¹ hv.2
  obtain ⟨w, hw⟩ := hzV
  have hw_norm : ‖w‖ = 1 := by rw [← hnorm_ι, hw, hz_norm]
  have hz_rej : orthRejectVec P z = z :=
    orthRejectVec_eq_self_iff.mpr (proj_toEuclideanLin_eq_zero_iff.mpr hzW)
  exact ⟨z, w, hz_norm, hw_norm, hz_rej, hw.symm⟩

private lemma sum_norm_sq_mul_piLpExtendByZero {m n : ℕ} (hm : m ≤ n)
    (w : EuclideanSpace ℝ (Fin m)) (f : Fin n → ℝ) :
    ∑ i : Fin n,
        ‖LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hm) w i‖ ^ 2 * f i =
      ∑ j : Fin m, ‖w j‖ ^ 2 * f (Fin.castLE hm j) := by
  symm
  let g : Fin n → ℝ :=
    fun i ↦ ‖LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hm) w i‖ ^ 2 * f i
  have hcongr :
      (∑ j : Fin m, ‖w j‖ ^ 2 * f (Fin.castLE hm j)) =
        ∑ j : Fin m, g (Fin.castLEEmb hm j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g, Fin.coe_castLEEmb]
    rw [EuclideanSpace.piLpExtendByZero_castLEEmb_apply_castLE]
  rw [hcongr, ← Finset.sum_map Finset.univ (Fin.castLEEmb hm) g]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hge : m ≤ (i : ℕ) := by
    by_contra hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i, not_le.mp hlt⟩, Finset.mem_univ _, rfl⟩)
  dsimp only [g]
  rw [EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le hm w hge]
  simp

private lemma inner_conj_diagonal_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (U * Matrix.diagonal d * Uᵀ).toEuclideanLin x⟫_ℝ =
      ∑ i : Fin n, ‖Uᵀ.toEuclideanLin x i‖ ^ 2 * d i := by
  calc
    ⟪x, (U * Matrix.diagonal d * Uᵀ).toEuclideanLin x⟫_ℝ
        = ⟪Uᵀ.toEuclideanLin x, (Matrix.diagonal d).toEuclideanLin (Uᵀ.toEuclideanLin x)⟫_ℝ := by
          rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, inner_toEuclideanLin_right]
    _ = ∑ i : Fin n, ‖Uᵀ.toEuclideanLin x i‖ ^ 2 * d i := by
          rw [real_inner_comm]
          simpa using Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d
            (Uᵀ.toEuclideanLin x)

/-- **Residual operator-norm spectral lower bound**: for every `n × k` orthonormal matrix `P`
(`Pᵀ P = I`), `tailSpectralBound s k ≤ ‖H (I - P Pᵀ)‖` whenever `H = U diag(s) Uᵀ` with
`Uᵀ U = I` and antitone `|s|`. -/
theorem tailSpectralBound_le_opNorm_mul_orthRejectMatrix {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs : Antitone (fun i ↦ |s i|)) (hP : Pᵀ * P = 1) :
    tailSpectralBound s k ≤ ‖H * orthRejectMatrix P‖ := by
  by_cases hlt : k < n
  · rw [tailSpectralBound_of_lt s hlt]
    obtain ⟨z, w, hz_norm, hw_norm, hz_rej, hzw⟩ :=
      exists_unit_orthRejectVec_eq_self_in_topSubspace hU hP hlt
    let hm := Nat.succ_le_of_lt hlt
    let c := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hm) w
    have hHz : H.toEuclideanLin z = U.toEuclideanLin ((Matrix.diagonal s).toEuclideanLin c) := by
      have hHU : H * U = U * Matrix.diagonal s := by
        rw [hH, Matrix.mul_assoc, hU, Matrix.mul_one]
      rw [hzw, ← toEuclideanLin_mul_apply, hHU, toEuclideanLin_mul_apply]
    have hHz_sq : |s ⟨k, hlt⟩| ^ 2 ≤ ‖H.toEuclideanLin z‖ ^ 2 := by
      rw [hHz, norm_toEuclideanLin_of_transpose_mul_self hU, EuclideanSpace.norm_sq_eq]
      have hdiag : ∀ i : Fin n, ‖(Matrix.diagonal s).toEuclideanLin c i‖ ^ 2 =
          ‖c i‖ ^ 2 * |s i| ^ 2 := fun i ↦ by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hdiag]
      rw [sum_norm_sq_mul_piLpExtendByZero hm w (fun i ↦ |s i| ^ 2)]
      calc
        |s ⟨k, hlt⟩| ^ 2
            = (∑ j : Fin (k + 1), ‖w j‖ ^ 2) * |s ⟨k, hlt⟩| ^ 2 := by
              rw [← EuclideanSpace.norm_sq_eq, hw_norm, one_pow, one_mul]
        _ = ∑ j : Fin (k + 1), ‖w j‖ ^ 2 * |s ⟨k, hlt⟩| ^ 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin (k + 1), ‖w j‖ ^ 2 * |s (Fin.castLE hm j)| ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hjle : Fin.castLE hm j ≤ ⟨k, hlt⟩ := Nat.le_of_lt_succ j.is_lt
              exact pow_le_pow_left₀ (abs_nonneg _) (hs hjle) 2
    have hHz_le : |s ⟨k, hlt⟩| ≤ ‖H.toEuclideanLin z‖ :=
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hHz_sq
    have hop : ‖H.toEuclideanLin z‖ ≤ ‖H * orthRejectMatrix P‖ := by
      have hmul : (H * orthRejectMatrix P).toEuclideanLin z = H.toEuclideanLin z := by
        rw [toEuclideanLin_mul_apply, ← orthRejectVec_def, hz_rej]
      have hle := norm_toEuclideanLin_le_opNorm_mul (H * orthRejectMatrix P) z
      rw [hmul, hz_norm, mul_one] at hle
      exact hle
    exact hHz_le.trans hop
  · rw [tailSpectralBound_of_ge s (not_lt.mp hlt)]
    exact norm_nonneg _

/-- **Global residual operator-norm optimality of `P^\star = topCols U hk`**: for every `n × k`
orthonormal matrix `P` (`Pᵀ P = I`), `‖H (I - (topCols U hk) (topCols U hk)ᵀ)‖ ≤ ‖H (I - P Pᵀ)‖`. -/
theorem opNorm_mul_orthRejectMatrix_topCols_le {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs : Antitone (fun i ↦ |s i|)) (hk : k ≤ n) (hP : Pᵀ * P = 1) :
    ‖H * orthRejectMatrix (topCols U hk)‖ ≤ ‖H * orthRejectMatrix P‖ := by
  rw [opNorm_mul_orthRejectMatrix_topCols hU hH hs hk]
  exact tailSpectralBound_le_opNorm_mul_orthRejectMatrix hU hH hs hP

/-- **Pointwise quadratic probability-loss bound**: at `P^\star = topCols U hk`,
`⟪(I - P^\star (P^\star)ᵀ) Δz, H (I - P^\star (P^\star)ᵀ) Δz⟫ ≤ tailSpectralBound s k * ‖Δz‖²`
for every `Δz ∈ ℝⁿ`. -/
theorem inner_orthRejectVec_topCols_le {n k : ℕ} {U H : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (hk : k ≤ n)
    (Δz : EuclideanSpace ℝ (Fin n)) :
    ⟪orthRejectVec (topCols U hk) Δz,
        H.toEuclideanLin (orthRejectVec (topCols U hk) Δz)⟫_ℝ ≤
      tailSpectralBound s k * ‖Δz‖ ^ 2 := by
  have hU_symm : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hquad :
      ⟪orthRejectVec (topCols U hk) Δz,
          H.toEuclideanLin (orthRejectVec (topCols U hk) Δz)⟫_ℝ =
        ∑ i : Fin n, ‖Uᵀ.toEuclideanLin Δz i‖ ^ 2 * (if (i : ℕ) < k then 0 else s i) := by
    have hpull := Matrix.inner_toEuclideanLin_toEuclideanLin (orthRejectMatrix (topCols U hk)) H Δz
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_orthRejectMatrix_topCols_mul hU hH hk] at hpull
    rw [orthRejectVec_def]
    exact hpull.trans (inner_conj_diagonal_apply U _ Δz)
  rw [hquad]
  have hnorm_UT : ‖Uᵀ.toEuclideanLin Δz‖ = ‖Δz‖ :=
    norm_toEuclideanLin_of_transpose_mul_self (by simpa using hU_symm) Δz
  calc
    (∑ i : Fin n, ‖Uᵀ.toEuclideanLin Δz i‖ ^ 2 * (if (i : ℕ) < k then 0 else s i))
        ≤ ∑ i : Fin n, ‖Uᵀ.toEuclideanLin Δz i‖ ^ 2 * tailSpectralBound s k := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          split_ifs with hi
          · exact tailSpectralBound_nonneg s k
          · have hlt : k < n := lt_of_le_of_lt (not_lt.mp hi) i.is_lt
            rw [tailSpectralBound_eq_of_nonneg hs_nonneg hlt]
            exact hs_anti (not_lt.mp hi)
    _ = (∑ i : Fin n, ‖Uᵀ.toEuclideanLin Δz i‖ ^ 2) * tailSpectralBound s k :=
          (Finset.sum_mul _ _ _).symm
    _ = tailSpectralBound s k * ‖Δz‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq, hnorm_UT, mul_comm]

/-- **Unit-ball worst-case quadratic loss attainment**: at `P^\star = topCols U hk`, the supremum of
`⟪(I - P^\star (P^\star)ᵀ) Δz, H (I - P^\star (P^\star)ᵀ) Δz⟫` over `Metric.closedBall 0 1` equals
`tailSpectralBound s k`. -/
theorem sSup_inner_orthRejectVec_topCols {n k : ℕ} {U H : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (hk : k ≤ n) :
    sSup ((fun Δz ↦
        ⟪orthRejectVec (topCols U hk) Δz,
          H.toEuclideanLin (orthRejectVec (topCols U hk) Δz)⟫_ℝ) '' Metric.closedBall 0 1) =
      tailSpectralBound s k := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun Δz ↦
    ⟪orthRejectVec (topCols U hk) Δz, H.toEuclideanLin (orthRejectVec (topCols U hk) Δz)⟫_ℝ
  have hub : ∀ y ∈ f '' Metric.closedBall 0 1, y ≤ tailSpectralBound s k := by
    rintro _ ⟨Δz, hΔz, rfl⟩
    have hnorm : ‖Δz‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hΔz
    have hsq : ‖Δz‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Δz]
    calc
      f Δz ≤ tailSpectralBound s k * ‖Δz‖ ^ 2 :=
        inner_orthRejectVec_topCols_le hU hH hs_nonneg hs_anti hk Δz
      _ ≤ tailSpectralBound s k * 1 :=
        mul_le_mul_of_nonneg_left hsq (tailSpectralBound_nonneg s k)
      _ = tailSpectralBound s k := mul_one _
  have hbdd : BddAbove (f '' Metric.closedBall 0 1) := ⟨tailSpectralBound s k, hub⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 1 := by simp
  refine le_antisymm (csSup_le ⟨f 0, ⟨0, h0_mem, rfl⟩⟩ hub) ?_
  by_cases hlt : k < n
  · rw [tailSpectralBound_eq_of_nonneg hs_nonneg hlt]
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨k, hlt⟩ 1
    let Δz : EuclideanSpace ℝ (Fin n) := U.toEuclideanLin e
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hΔz_mem : Δz ∈ Metric.closedBall 0 1 := by
      simp [Metric.mem_closedBall, Δz, norm_toEuclideanLin_of_transpose_mul_self hU, he_norm]
    have hUT_Δz : Uᵀ.toEuclideanLin Δz = e := by
      simp [Δz, ← toEuclideanLin_mul_apply, hU, Matrix.toEuclideanLin]
    have hf_Δz : f Δz = s ⟨k, hlt⟩ := by
      have hpull :=
        Matrix.inner_toEuclideanLin_toEuclideanLin (orthRejectMatrix (topCols U hk)) H Δz
      rw [Matrix.conjTranspose_eq_transpose_of_trivial,
        transpose_orthRejectMatrix_topCols_mul hU hH hk] at hpull
      dsimp only [f]
      rw [orthRejectVec_def, hpull, inner_conj_diagonal_apply, hUT_Δz]
      rw [Finset.sum_eq_single ⟨k, hlt⟩]
      · simp [e]
      · intro i _ hi
        simp [e, hi]
      · intro habs
        exact False.elim (habs (Finset.mem_univ _))
    rw [← hf_Δz]
    exact le_csSup hbdd ⟨Δz, hΔz_mem, rfl⟩
  · rw [tailSpectralBound_of_ge s (not_lt.mp hlt)]
    have hf0 : f 0 = 0 := by simp [f]
    rw [← hf0]
    exact le_csSup hbdd ⟨0, h0_mem, rfl⟩

/-- **Unit-sphere quadratic lower bound**: for every `n × k` orthonormal matrix `P` (`Pᵀ P = I`)
with `k < n`, there exists a unit vector `Δz` with
`s ⟨k, hlt⟩ ≤ ⟪(I - P Pᵀ) Δz, H (I - P Pᵀ) Δz⟫`. -/
theorem exists_unit_inner_orthRejectVec_ge {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ) (hs_anti : Antitone s)
    (hP : Pᵀ * P = 1) (hlt : k < n) :
    ∃ Δz : EuclideanSpace ℝ (Fin n),
      ‖Δz‖ = 1 ∧
        s ⟨k, hlt⟩ ≤ ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ := by
  obtain ⟨z, w, hz_norm, hw_norm, hz_rej, hzw⟩ :=
    exists_unit_orthRejectVec_eq_self_in_topSubspace hU hP hlt
  refine ⟨z, hz_norm, ?_⟩
  let hm := Nat.succ_le_of_lt hlt
  let c := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hm) w
  have hUT_z : Uᵀ.toEuclideanLin z = c := by
    rw [hzw, ← toEuclideanLin_mul_apply, hU]
    simp [Matrix.toEuclideanLin, c]
  rw [hz_rej, hH, inner_conj_diagonal_apply, hUT_z, sum_norm_sq_mul_piLpExtendByZero hm w s]
  calc
    s ⟨k, hlt⟩ = (∑ j : Fin (k + 1), ‖w j‖ ^ 2) * s ⟨k, hlt⟩ := by
      rw [← EuclideanSpace.norm_sq_eq, hw_norm, one_pow, one_mul]
    _ = ∑ j : Fin (k + 1), ‖w j‖ ^ 2 * s ⟨k, hlt⟩ := Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin (k + 1), ‖w j‖ ^ 2 * s (Fin.castLE hm j) := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hjle : Fin.castLE hm j ≤ ⟨k, hlt⟩ := Nat.le_of_lt_succ j.is_lt
      exact hs_anti hjle

/-- **Worst-case quadratic loss lower bound over all orthonormal `P`**: for every `n × k`
orthonormal matrix `P` (`Pᵀ P = I`), `tailSpectralBound s k` is a lower bound on the unit-ball
supremum of `⟪(I - P Pᵀ) Δz, H (I - P Pᵀ) Δz⟫`. -/
theorem tailSpectralBound_le_sSup_inner_orthRejectVec {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (hP : Pᵀ * P = 1) :
    tailSpectralBound s k ≤
      sSup ((fun Δz ↦
        ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ) ''
          Metric.closedBall 0 1) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun Δz ↦
    ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ
  have hbdd : BddAbove (f '' Metric.closedBall 0 1) := by
    refine ⟨‖H‖, ?_⟩
    rintro _ ⟨Δz, hΔz, rfl⟩
    have hnorm : ‖Δz‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hΔz
    have hrej : ‖orthRejectVec P Δz‖ ≤ 1 := (norm_orthRejectVec_le hP Δz).trans hnorm
    have hHvec : ‖H.toEuclideanLin (orthRejectVec P Δz)‖ ≤ ‖H‖ * ‖orthRejectVec P Δz‖ :=
      norm_toEuclideanLin_le_opNorm_mul H (orthRejectVec P Δz)
    calc
      f Δz ≤ ‖orthRejectVec P Δz‖ * ‖H.toEuclideanLin (orthRejectVec P Δz)‖ :=
        real_inner_le_norm _ _
      _ ≤ 1 * (‖H‖ * 1) :=
        mul_le_mul hrej (hHvec.trans (mul_le_mul_of_nonneg_left hrej (norm_nonneg H)))
          (norm_nonneg _) zero_le_one
      _ = ‖H‖ := by ring
  by_cases hlt : k < n
  · rw [tailSpectralBound_eq_of_nonneg hs_nonneg hlt]
    obtain ⟨Δz, hΔz_norm, hΔz_ge⟩ := exists_unit_inner_orthRejectVec_ge hU hH hs_anti hP hlt
    have hΔz_mem : Δz ∈ Metric.closedBall 0 1 := by simp [Metric.mem_closedBall, hΔz_norm]
    exact hΔz_ge.trans (le_csSup hbdd ⟨Δz, hΔz_mem, rfl⟩)
  · rw [tailSpectralBound_of_ge s (not_lt.mp hlt)]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 1 := by simp
    have hf0 : f 0 = 0 := by simp [f]
    rw [← hf0]
    exact le_csSup hbdd ⟨0, h0_mem, rfl⟩

/-- **Global worst-case quadratic loss optimality of `P^\star = topCols U hk`**: for every `n × k`
orthonormal matrix `P` (`Pᵀ P = I`), `topCols U hk` minimizes the unit-ball supremum of the
quadratic likelihood loss `⟪(I - P Pᵀ) Δz, H (I - P Pᵀ) Δz⟫`. -/
theorem sSup_inner_orthRejectVec_topCols_le {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (hk : k ≤ n) (hP : Pᵀ * P = 1) :
    sSup ((fun Δz ↦
        ⟪orthRejectVec (topCols U hk) Δz,
          H.toEuclideanLin (orthRejectVec (topCols U hk) Δz)⟫_ℝ) '' Metric.closedBall 0 1) ≤
      sSup ((fun Δz ↦
        ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ) ''
          Metric.closedBall 0 1) := by
  rw [sSup_inner_orthRejectVec_topCols hU hH hs_nonneg hs_anti hk]
  exact tailSpectralBound_le_sSup_inner_orthRejectVec hU hH hs_nonneg hs_anti hP

/-- Concrete `Fin 2` witness demonstrating that for `H = diag(1, 0)` and a non-eigenbasis
unit direction `P` along `(1/√2, 1/√2)`, the unit-ball quadratic supremum (`1 / 2`) is strictly
smaller than the residual operator norm `‖H (I - P Pᵀ)‖ = 1 / √2`, while both objectives attain
the same global minimum `0` at `P^\star = topCols 1 _`. -/
theorem exists_nonEigenbasis_quadratic_lt_opNorm_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
    let PStar : Matrix (Fin 2) (Fin 1) ℝ := topCols (1 : Matrix (Fin 2) (Fin 2) ℝ) (by decide)
    ∃ P : Matrix (Fin 2) (Fin 1) ℝ,
      Pᵀ * P = 1 ∧
      sSup ((fun Δz ↦
        ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ) '' Metric.closedBall 0 1) =
        1 / 2 ∧
      ‖H * orthRejectMatrix P‖ = 1 / Real.sqrt 2 ∧
      (1 / 2 : ℝ) < 1 / Real.sqrt 2 ∧
      sSup ((fun Δz ↦
        ⟪orthRejectVec PStar Δz, H.toEuclideanLin (orthRejectVec PStar Δz)⟫_ℝ) ''
          Metric.closedBall 0 1) = 0 ∧
      ‖H * orthRejectMatrix PStar‖ = 0 := by
  intro H PStar
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt zero_le_two]
  have hinv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    simpa [one_div] using hsqrt2_sq
  have hP : Pᵀ * P = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, one_div, ite_true]
    linarith [hinv_sq]
  have hrej_coord : ∀ Δz : EuclideanSpace ℝ (Fin 2),
      orthRejectVec P Δz 0 = (Δz 0 - Δz 1) / 2 ∧
        orthRejectVec P Δz 1 = (Δz 1 - Δz 0) / 2 := fun Δz ↦ by
    constructor <;>
    · simp only [orthRejectVec_def, orthRejectMatrix_def, P, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.isValue, Fin.sum_univ_one, one_div, ite_true]
      rw [hinv_sq]
      norm_num
      ring
  have hquad_eq : ∀ Δz : EuclideanSpace ℝ (Fin 2),
      ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ =
        (Δz 0 - Δz 1) ^ 2 / 4 := fun Δz ↦ by
    obtain ⟨h0, h1⟩ := hrej_coord Δz
    simp only [H, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1]
    ring
  let zWit : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  have hzWit_norm_sq : ‖zWit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [zWit, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sq_sqrt zero_le_two, hsqrt2_sq]
  have hzWit_norm : ‖zWit‖ = 1 := by
    nlinarith [norm_nonneg zWit, hzWit_norm_sq]
  have hzWit_mem : zWit ∈ Metric.closedBall 0 1 := by
    simp [Metric.mem_closedBall, hzWit_norm]
  have hzWit_diff : (zWit 0 - zWit 1) ^ 2 / 4 = 1 / 2 := by
    simp only [zWit, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h2 :
        (1 / Real.sqrt 2 - -(1 / Real.sqrt 2)) ^ 2 =
          4 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by
      ring
    rw [h2, hsqrt2_sq]
    norm_num
  have hsSup_P :
      sSup ((fun Δz ↦
        ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ) '' Metric.closedBall 0 1) =
        1 / 2 := by
    have hub : ∀ y ∈ (fun Δz ↦
        ⟪orthRejectVec P Δz, H.toEuclideanLin (orthRejectVec P Δz)⟫_ℝ) '' Metric.closedBall 0 1,
        y ≤ 1 / 2 := by
      rintro _ ⟨Δz, hΔz, rfl⟩
      dsimp only
      rw [hquad_eq]
      have hnorm : ‖Δz‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hΔz
      have hsum_sq : Δz 0 ^ 2 + Δz 1 ^ 2 ≤ 1 := by
        have hsq : ‖Δz‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Δz]
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
      nlinarith [sq_nonneg (Δz 0 + Δz 1)]
    refine le_antisymm
      (csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ hub)
      (by
        have hwit :
            ⟪orthRejectVec P zWit, H.toEuclideanLin (orthRejectVec P zWit)⟫_ℝ = 1 / 2 := by
          rw [hquad_eq, hzWit_diff]
        rw [← hwit]
        exact le_csSup ⟨1 / 2, hub⟩ ⟨zWit, hzWit_mem, rfl⟩)
  have hopNorm_P : ‖H * orthRejectMatrix P‖ = 1 / Real.sqrt 2 := by
    let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (H * orthRejectMatrix P)
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    have hT_sq : ∀ Δz : EuclideanSpace ℝ (Fin 2),
        ‖T Δz‖ ^ 2 = (Δz 0 - Δz 1) ^ 2 / 4 := fun Δz ↦ by
      have happ : T Δz = H.toEuclideanLin (orthRejectVec P Δz) := by
        rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_mul_apply, orthRejectVec_def]
      obtain ⟨h0, _⟩ := hrej_coord Δz
      rw [happ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [H, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, h0]
      ring
    refine le_antisymm ?_ ?_
    · refine T.opNorm_le_bound (by positivity) fun Δz ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hT_sq, mul_pow, show (1 / Real.sqrt 2) ^ 2 = 1 / 2 by nlinarith [hsqrt2_sq],
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (Δz 0 + Δz 1)]
    · have hTwit : ‖T zWit‖ = 1 / Real.sqrt 2 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [hT_sq, hzWit_diff]
        nlinarith [hsqrt2_sq]
      have hle := T.le_opNorm zWit
      rw [hTwit, hzWit_norm, mul_one] at hle
      exact hle
  have hlt_vals : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    have hsqrt2_lt_two : Real.sqrt 2 < 2 := by
      refine (Real.sqrt_lt' zero_lt_two).mpr ?_
      norm_num
    exact one_div_lt_one_div_of_lt hsqrt2_pos hsqrt2_lt_two
  let s₂ : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hU1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hH_diag : H = 1 * Matrix.diagonal s₂ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [H, s₂]
  have hs_nonneg : ∀ i : Fin 2, 0 ≤ s₂ i := by
    intro i; fin_cases i <;> norm_num [s₂]
  have hs_anti : Antitone s₂ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s₂]
  have hs_abs : Antitone (fun i : Fin 2 ↦ |s₂ i|) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s₂]
  have htail : tailSpectralBound s₂ 1 = 0 := by
    rw [tailSpectralBound_of_lt s₂ (by decide : 1 < 2)]
    simp [s₂]
  refine ⟨P, hP, hsSup_P, hopNorm_P, hlt_vals, ?_, ?_⟩
  · rw [sSup_inner_orthRejectVec_topCols hU1 hH_diag hs_nonneg hs_anti (by decide : 1 ≤ 2), htail]
  · rw [opNorm_mul_orthRejectMatrix_topCols hU1 hH_diag hs_abs (by decide : 1 ≤ 2), htail]

end OptimalSubspace

/-! ### Part 3: Realism Constraint Set `C_realism`, `Π_P`, Equation (9), and Repaired Projections -/

section RealismConstraints

/-- The realism constraint set
`C_realism = {θ ∈ ℝⁿ | ‖θ - θStar‖ ≤ r ∧ (P Pᵀ) (θ - θStar) = 0}` around `θStar`. -/
noncomputable def realismConstraintSet {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ‖θ - θStar‖ ≤ r ∧ (P * Pᵀ).toEuclideanLin (θ - θStar) = 0}

/-- Definitional formula for `realismConstraintSet`. -/
theorem realismConstraintSet_def {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) :
    realismConstraintSet θStar P r =
      {θ | ‖θ - θStar‖ ≤ r ∧ (P * Pᵀ).toEuclideanLin (θ - θStar) = 0} := by rfl

@[simp, grind =]
theorem mem_realismConstraintSet_iff {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} {r : ℝ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ realismConstraintSet θStar P r ↔
      ‖θ - θStar‖ ≤ r ∧ (P * Pᵀ).toEuclideanLin (θ - θStar) = 0 := by rfl

/-- For `0 ≤ r`, the center `θStar` belongs to `realismConstraintSet θStar P r`. -/
theorem mem_realismConstraintSet_self {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    θStar ∈ realismConstraintSet θStar P r := by
  simp [hr]

/-- For `0 ≤ r`, `realismConstraintSet θStar P r` is nonempty. -/
theorem realismConstraintSet_nonempty {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (realismConstraintSet θStar P r).Nonempty :=
  ⟨θStar, mem_realismConstraintSet_self θStar P hr⟩

/-- `realismConstraintSet θStar P r` is convex for any `θStar`, `P`, and `r`. -/
theorem convex_realismConstraintSet {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) :
    Convex ℝ (realismConstraintSet θStar P r) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [mem_realismConstraintSet_iff] at hθ₁ hθ₂ ⊢
  have hsub : a • θ₁ + b • θ₂ - θStar = a • (θ₁ - θStar) + b • (θ₂ - θStar) := by
    calc
      a • θ₁ + b • θ₂ - θStar = a • θ₁ + b • θ₂ - (a + b) • θStar := by rw [hab, one_smul]
      _ = a • (θ₁ - θStar) + b • (θ₂ - θStar) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
  refine ⟨?_, ?_⟩
  · rw [hsub]
    calc
      ‖a • (θ₁ - θStar) + b • (θ₂ - θStar)‖
          ≤ ‖a • (θ₁ - θStar)‖ + ‖b • (θ₂ - θStar)‖ := norm_add_le _ _
      _ = a * ‖θ₁ - θStar‖ + b * ‖θ₂ - θStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hθ₁.1 ha)
            (mul_le_mul_of_nonneg_left hθ₂.1 hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · rw [hsub, map_add, map_smul, map_smul, hθ₁.2, hθ₂.2, smul_zero, smul_zero, add_zero]

/-- `realismConstraintSet θStar P r` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_realismConstraintSet {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) :
    IsClosed (realismConstraintSet θStar P r) := by
  have h1 : IsClosed {θ : EuclideanSpace ℝ (Fin n) | ‖θ - θStar‖ ≤ r} :=
    isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have h2 : IsClosed {θ : EuclideanSpace ℝ (Fin n) | (P * Pᵀ).toEuclideanLin (θ - θStar) = 0} :=
    isClosed_eq
      ((P * Pᵀ).toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))
      continuous_const
  exact h1.inter h2

/-- `realismConstraintSet θStar P r` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_realismConstraintSet {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) :
    IsCompact (realismConstraintSet θStar P r) :=
  (isCompact_closedBall θStar r).of_isClosed_subset
    (isClosed_realismConstraintSet θStar P r) fun _ hθ ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.1

/-- Quadratic Laplace loss bound on `realismConstraintSet θStar (topCols U hk) r`: every feasible
parameter `θ` satisfies `⟪θ - θStar, H (θ - θStar)⟫ ≤ tailSpectralBound s k * r²`. -/
theorem inner_le_of_mem_realismConstraintSet_topCols {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {θStar θ : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal s * Uᵀ)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (hk : k ≤ n) (hr : 0 ≤ r)
    (hθ : θ ∈ realismConstraintSet θStar (topCols U hk) r) :
    ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ ≤ tailSpectralBound s k * r ^ 2 := by
  rw [mem_realismConstraintSet_iff] at hθ
  have hrej : orthRejectVec (topCols U hk) (θ - θStar) = θ - θStar :=
    orthRejectVec_eq_self_iff.mpr hθ.2
  have hsq : ‖θ - θStar‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr).mpr hθ.1
  calc
    ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ
        = ⟪orthRejectVec (topCols U hk) (θ - θStar),
            H.toEuclideanLin (orthRejectVec (topCols U hk) (θ - θStar))⟫_ℝ := by
          rw [hrej]
    _ ≤ tailSpectralBound s k * ‖θ - θStar‖ ^ 2 :=
          inner_orthRejectVec_topCols_le hU hH hs_nonneg hs_anti hk (θ - θStar)
    _ ≤ tailSpectralBound s k * r ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (tailSpectralBound_nonneg s k)

/-- Affine subspace projection `Π_P(θ) = θ - (P Pᵀ) (θ - θStar)` onto
`{θ̃ | (P Pᵀ) (θ̃ - θStar) = 0}`. -/
noncomputable def affineSubspaceProj {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θ - (P * Pᵀ).toEuclideanLin (θ - θStar)

/-- Definitional formula for `affineSubspaceProj`. -/
theorem affineSubspaceProj_def {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    affineSubspaceProj θStar P θ = θ - (P * Pᵀ).toEuclideanLin (θ - θStar) := by rfl

@[simp, grind =]
theorem affineSubspaceProj_self {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) :
    affineSubspaceProj θStar P θStar = θStar := by
  simp [affineSubspaceProj_def]

/-- Relative to `θStar`, `affineSubspaceProj` acts as `orthRejectVec P (θ - θStar)`. -/
theorem affineSubspaceProj_sub_self {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    affineSubspaceProj θStar P θ - θStar = orthRejectVec P (θ - θStar) := by
  rw [affineSubspaceProj_def, orthRejectVec_eq_sub]
  abel

/-- For orthonormal `P` (`Pᵀ P = I`), `affineSubspaceProj θStar P θ` satisfies the affine subspace
constraint `(P Pᵀ) (Π_P(θ) - θStar) = 0`. -/
theorem proj_affineSubspaceProj_sub_eq_zero {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) (θ : EuclideanSpace ℝ (Fin n)) :
    (P * Pᵀ).toEuclideanLin (affineSubspaceProj θStar P θ - θStar) = 0 := by
  rw [affineSubspaceProj_sub_self, proj_toEuclideanLin_orthRejectVec hP]

private lemma norm_sub_sq_eq_add_norm_sub_affineSubspaceProj_sq {n k : ℕ}
    {θStar : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1)
    (θ : EuclideanSpace ℝ (Fin n)) {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : (P * Pᵀ).toEuclideanLin (θTilde - θStar) = 0) :
    ‖θTilde - θ‖ ^ 2 =
      ‖affineSubspaceProj θStar P θ - θ‖ ^ 2 +
        ‖θTilde - affineSubspaceProj θStar P θ‖ ^ 2 := by
  set p := affineSubspaceProj θStar P θ
  have hp_sub : p - θ = -(P * Pᵀ).toEuclideanLin (θ - θStar) := by
    simp [p, affineSubspaceProj_def]
  have hdiff_ker : Pᵀ.toEuclideanLin (θTilde - p) = 0 := by
    refine proj_toEuclideanLin_eq_zero_iff.mp ?_
    have hsplit : θTilde - p = (θTilde - θStar) - (p - θStar) := by abel
    rw [hsplit, map_sub, hθTilde, proj_affineSubspaceProj_sub_eq_zero θStar hP θ, sub_self]
  have horth : ⟪p - θ, θTilde - p⟫_ℝ = 0 := by
    rw [hp_sub, inner_neg_left, toEuclideanLin_mul_apply, inner_toEuclideanLin_left,
      hdiff_ker, inner_zero_right, neg_zero]
  have hsplit : θTilde - θ = (p - θ) + (θTilde - p) := by abel
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- Squared-distance optimality of `affineSubspaceProj`: among all `θ̃` with
`(P Pᵀ) (θ̃ - θStar) = 0`, `Π_P(θ)` minimizes `‖θ̃ - θ‖²`. -/
theorem norm_sub_affineSubspaceProj_sq_le {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) (θ : EuclideanSpace ℝ (Fin n))
    {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : (P * Pᵀ).toEuclideanLin (θTilde - θStar) = 0) :
    ‖affineSubspaceProj θStar P θ - θ‖ ^ 2 ≤ ‖θTilde - θ‖ ^ 2 := by
  rw [norm_sub_sq_eq_add_norm_sub_affineSubspaceProj_sq hP θ hθTilde]
  linarith [sq_nonneg ‖θTilde - affineSubspaceProj θStar P θ‖]

/-- Uniqueness of `affineSubspaceProj` as Euclidean `argmin` on `{θ̃ | (P Pᵀ) (θ̃ - θStar) = 0}`. -/
theorem eq_affineSubspaceProj_of_norm_sub_le {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {θ θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : (P * Pᵀ).toEuclideanLin (θTilde - θStar) = 0)
    (hle : ‖θTilde - θ‖ ≤ ‖affineSubspaceProj θStar P θ - θ‖) :
    θTilde = affineSubspaceProj θStar P θ := by
  have hsq_le : ‖θTilde - θ‖ ^ 2 ≤ ‖affineSubspaceProj θStar P θ - θ‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  rw [norm_sub_sq_eq_add_norm_sub_affineSubspaceProj_sq hP θ hθTilde] at hsq_le
  have hzero : ‖θTilde - affineSubspaceProj θStar P θ‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖θTilde - affineSubspaceProj θStar P θ‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Equality characterization for `affineSubspaceProj`: `‖Π_P(θ) - θ‖² = ‖θ̃ - θ‖²` on the affine
subspace `{θ̃ | (P Pᵀ) (θ̃ - θStar) = 0}` holds if and only if `θ̃ = Π_P(θ)`. -/
theorem norm_sub_affineSubspaceProj_sq_eq_iff {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) (θ : EuclideanSpace ℝ (Fin n))
    {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : (P * Pᵀ).toEuclideanLin (θTilde - θStar) = 0) :
    ‖affineSubspaceProj θStar P θ - θ‖ ^ 2 = ‖θTilde - θ‖ ^ 2 ↔
      θTilde = affineSubspaceProj θStar P θ := by
  constructor
  · intro heq
    have hle : ‖θTilde - θ‖ ≤ ‖affineSubspaceProj θStar P θ - θ‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq.symm.le
    exact eq_affineSubspaceProj_of_norm_sub_le hP hθTilde hle
  · rintro rfl
    rfl

/-- Unrepaired radial shrinkage formula using squared Euclidean norms `‖θ - θStar‖²` in both the
branch threshold condition and the rescaling denominator. -/
noncomputable def paperBallProjFormula {n : ℕ} (θStar : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖θ - θStar‖ ^ 2 ≤ r then θ else θStar + (r / ‖θ - θStar‖ ^ 2) • (θ - θStar)

/-- Definitional formula for `paperBallProjFormula`. -/
theorem paperBallProjFormula_def {n : ℕ} (θStar : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    paperBallProjFormula θStar r θ =
      if ‖θ - θStar‖ ^ 2 ≤ r then θ else θStar + (r / ‖θ - θStar‖ ^ 2) • (θ - θStar) := by rfl

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` at radius `r = 3 / 1000 > 0` and `θStar = 0`
showing that `paperBallProjFormula` violates the `L²`-ball constraint `‖Δθ‖ ≤ r` in both branches
(`θ₁ = !₂[1 / 20, 0]` and `θ₂ = !₂[1 / 10, 0]`) and also fails squared-radius `argmin` optimality
at `θ₂`. -/
theorem paperBallProjFormula_counterexample_mtr_radius :
    let r : ℝ := 3 / 1000
    let θ₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 20 : ℝ), 0]
    let θ₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 10 : ℝ), 0]
    0 < r ∧
      r < ‖paperBallProjFormula 0 r θ₁ - 0‖ ∧
      r < ‖paperBallProjFormula 0 r θ₂ - 0‖ ∧
      ∃ θTilde : EuclideanSpace ℝ (Fin 2),
        ‖θTilde - 0‖ ^ 2 ≤ r ∧
          ‖θTilde - θ₂‖ ^ 2 < ‖paperBallProjFormula 0 r θ₂ - θ₂‖ ^ 2 := by
  intro r θ₁ θ₂
  have hθ₁_sq : ‖θ₁‖ ^ 2 = 1 / 400 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [θ₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hθ₁_norm : ‖θ₁‖ = 1 / 20 := by
    nlinarith [norm_nonneg θ₁, hθ₁_sq]
  have hθ₂_sq : ‖θ₂‖ ^ 2 = 1 / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [θ₂, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hθ₂_norm : ‖θ₂‖ = 1 / 10 := by
    nlinarith [norm_nonneg θ₂, hθ₂_sq]
  have hp₁ : paperBallProjFormula 0 r θ₁ = θ₁ := by
    rw [paperBallProjFormula_def, sub_zero, hθ₁_sq]
    split_ifs with h
    · rfl
    · exfalso; norm_num [r] at h
  have hp₂ : paperBallProjFormula 0 r θ₂ = (3 / 10 : ℝ) • θ₂ := by
    rw [paperBallProjFormula_def, sub_zero, hθ₂_sq]
    split_ifs with h
    · exfalso; norm_num [r] at h
    · rw [zero_add]
      congr 1
      norm_num [r]
  refine ⟨by norm_num [r], ?_, ?_, θ₁, ?_, ?_⟩
  · rw [hp₁, sub_zero, hθ₁_norm]
    norm_num [r]
  · rw [hp₂, sub_zero, norm_smul, Real.norm_eq_abs, hθ₂_norm]
    norm_num [r]
  · rw [sub_zero, hθ₁_sq]
    norm_num [r]
  · rw [hp₂, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [θ₁, θ₂, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Repaired Euclidean nearest-point projection onto the closed ball `{θ̃ | ‖θ̃ - θStar‖ ≤ r}`. -/
noncomputable def euclideanBallProj {n : ℕ} (θStar : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖θ - θStar‖ ≤ r then θ else θStar + (r / ‖θ - θStar‖) • (θ - θStar)

/-- Definitional formula for `euclideanBallProj`. -/
theorem euclideanBallProj_def {n : ℕ} (θStar : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    euclideanBallProj θStar r θ =
      if ‖θ - θStar‖ ≤ r then θ else θStar + (r / ‖θ - θStar‖) • (θ - θStar) := by rfl

@[simp, grind =]
theorem euclideanBallProj_self {n : ℕ} (θStar : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    euclideanBallProj θStar r θStar = θStar := by
  simp [euclideanBallProj_def, hr]

/-- `euclideanBallProj θStar r` fixes every point within distance `r` of `θStar`. -/
theorem euclideanBallProj_eq_self_of_le {n : ℕ} {θStar θ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (h : ‖θ - θStar‖ ≤ r) :
    euclideanBallProj θStar r θ = θ := by
  simp [euclideanBallProj_def, h]

/-- For `0 ≤ r`, `euclideanBallProj θStar r θ` lies inside `{θ̃ | ‖θ̃ - θStar‖ ≤ r}`. -/
theorem norm_euclideanBallProj_sub_le {n : ℕ} (θStar : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanBallProj θStar r θ - θStar‖ ≤ r := by
  rw [euclideanBallProj_def]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖θ - θStar‖ := hr.trans_lt (not_le.mp h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ _ hpos.ne']

/-- For `0 ≤ r`, `euclideanBallProj θStar r` is idempotent. -/
theorem euclideanBallProj_idem {n : ℕ} (θStar : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) :
    euclideanBallProj θStar r (euclideanBallProj θStar r θ) = euclideanBallProj θStar r θ :=
  euclideanBallProj_eq_self_of_le (norm_euclideanBallProj_sub_le θStar hr θ)

/-- Obtuse-angle variational inequality for `euclideanBallProj`: when `0 ≤ r` and
`‖θ̃ - θStar‖ ≤ r`, `⟪θ - Π_r(θ), θ̃ - Π_r(θ)⟫ ≤ 0`. -/
theorem inner_sub_euclideanBallProj_nonpos {n : ℕ} {θStar : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) (θ : EuclideanSpace ℝ (Fin n)) {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : ‖θTilde - θStar‖ ≤ r) :
    ⟪θ - euclideanBallProj θStar r θ, θTilde - euclideanBallProj θStar r θ⟫_ℝ ≤ 0 := by
  rw [euclideanBallProj_def]
  split_ifs with h
  · simp
  · have hlt : r < ‖θ - θStar‖ := not_le.mp h
    have hpos : 0 < ‖θ - θStar‖ := hr.trans_lt hlt
    set u := θ - θStar
    set t := r / ‖u‖
    have h1 : θ - (θStar + t • u) = (1 - t) • u := by
      rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    have h2 : θTilde - (θStar + t • u) = (θTilde - θStar) - t • u := by abel
    rw [h1, h2, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show t * ‖u‖ ^ 2 = r * ‖u‖ by dsimp [t]; field_simp [hpos.ne']]
    have hcs : ⟪u, θTilde - θStar⟫_ℝ ≤ r * ‖u‖ :=
      (real_inner_le_norm u (θTilde - θStar)).trans
        ((mul_le_mul_of_nonneg_left hθTilde (norm_nonneg u)).trans_eq (mul_comm _ _))
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((div_lt_one hpos).mpr hlt).le) (sub_nonpos.mpr hcs)

private lemma norm_sub_sq_add_le_of_inner_nonpos {n : ℕ} {θ p θTilde : EuclideanSpace ℝ (Fin n)}
    (hinner : ⟪θ - p, θTilde - p⟫_ℝ ≤ 0) :
    ‖p - θ‖ ^ 2 + ‖θTilde - p‖ ^ 2 ≤ ‖θTilde - θ‖ ^ 2 := by
  have hsplit : θTilde - θ = (θTilde - p) - (θ - p) := by abel
  have hcomm : ⟪θTilde - p, θ - p⟫_ℝ = ⟪θ - p, θTilde - p⟫_ℝ := real_inner_comm _ _
  conv_rhs => rw [hsplit, norm_sub_sq_real]
  rw [hcomm, norm_sub_rev p θ]
  linarith

/-- Euclidean `argmin` optimality of `euclideanBallProj`: for `0 ≤ r` and `‖θ̃ - θStar‖ ≤ r`,
`‖euclideanBallProj θStar r θ - θ‖ ≤ ‖θ̃ - θ‖`. -/
theorem norm_sub_euclideanBallProj_le {n : ℕ} {θStar : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) (θ : EuclideanSpace ℝ (Fin n)) {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : ‖θTilde - θStar‖ ≤ r) :
    ‖euclideanBallProj θStar r θ - θ‖ ≤ ‖θTilde - θ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := norm_sub_sq_add_le_of_inner_nonpos (inner_sub_euclideanBallProj_nonpos hr θ hθTilde)
  linarith [sq_nonneg ‖θTilde - euclideanBallProj θStar r θ‖]

/-- Uniqueness of `euclideanBallProj` as Euclidean `argmin` on `{θ̃ | ‖θ̃ - θStar‖ ≤ r}`. -/
theorem eq_euclideanBallProj_of_norm_sub_le {n : ℕ} {θStar : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) {θ θTilde : EuclideanSpace ℝ (Fin n)} (hθTilde : ‖θTilde - θStar‖ ≤ r)
    (hle : ‖θTilde - θ‖ ≤ ‖euclideanBallProj θStar r θ - θ‖) :
    θTilde = euclideanBallProj θStar r θ := by
  have hsq_le : ‖θTilde - θ‖ ^ 2 ≤ ‖euclideanBallProj θStar r θ - θ‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have h := norm_sub_sq_add_le_of_inner_nonpos (inner_sub_euclideanBallProj_nonpos hr θ hθTilde)
  have hzero : ‖θTilde - euclideanBallProj θStar r θ‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖θTilde - euclideanBallProj θStar r θ‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Equality characterization for `euclideanBallProj`: on `{θ̃ | ‖θ̃ - θStar‖ ≤ r}`,
`‖euclideanBallProj θStar r θ - θ‖ = ‖θ̃ - θ‖` holds if and only if
`θ̃ = euclideanBallProj θStar r θ`. -/
theorem norm_sub_euclideanBallProj_eq_iff {n : ℕ} {θStar : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) (θ : EuclideanSpace ℝ (Fin n)) {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : ‖θTilde - θStar‖ ≤ r) :
    ‖euclideanBallProj θStar r θ - θ‖ = ‖θTilde - θ‖ ↔
      θTilde = euclideanBallProj θStar r θ := by
  constructor
  · intro heq
    exact eq_euclideanBallProj_of_norm_sub_le hr hθTilde heq.symm.le
  · rintro rfl
    rfl

/-- Exact Euclidean projection onto `realismConstraintSet θStar P r`, given by projecting onto
the affine orthogonal subspace first and then radially onto the `L²` ball around `θStar`. -/
noncomputable def realismProj {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  euclideanBallProj θStar r (affineSubspaceProj θStar P θ)

/-- Definitional formula for `realismProj`. -/
theorem realismProj_def {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    realismProj θStar P r θ = euclideanBallProj θStar r (affineSubspaceProj θStar P θ) := by rfl

@[simp, grind =]
theorem realismProj_self {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    realismProj θStar P r θStar = θStar := by
  simp [realismProj_def, hr]

/-- For orthonormal `P` (`Pᵀ P = I`) and `0 ≤ r`, `realismProj θStar P r θ` always belongs to
`realismConstraintSet θStar P r`. -/
theorem realismProj_mem {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) :
    realismProj θStar P r θ ∈ realismConstraintSet θStar P r := by
  rw [mem_realismConstraintSet_iff, realismProj_def]
  refine ⟨norm_euclideanBallProj_sub_le θStar hr _, ?_⟩
  rw [euclideanBallProj_def]
  split_ifs with h
  · exact proj_affineSubspaceProj_sub_eq_zero θStar hP θ
  · rw [add_sub_cancel_left, map_smul, proj_affineSubspaceProj_sub_eq_zero θStar hP θ, smul_zero]

/-- `realismProj θStar P r` fixes every point already in `realismConstraintSet θStar P r`. -/
theorem realismProj_eq_self_of_mem {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} {r : ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ realismConstraintSet θStar P r) :
    realismProj θStar P r θ = θ := by
  rw [mem_realismConstraintSet_iff] at hθ
  have haff : affineSubspaceProj θStar P θ = θ := by
    rw [affineSubspaceProj_def, hθ.2, sub_zero]
  rw [realismProj_def, haff, euclideanBallProj_eq_self_of_le hθ.1]

/-- For orthonormal `P` (`Pᵀ P = I`) and `0 ≤ r`, `realismProj θStar P r` is idempotent. -/
theorem realismProj_idem {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) :
    realismProj θStar P r (realismProj θStar P r θ) = realismProj θStar P r θ :=
  realismProj_eq_self_of_mem (realismProj_mem θStar hP hr θ)

/-- Obtuse-angle variational inequality for `realismProj`: for all `θ̃ ∈ C_realism`,
`⟪θ - realismProj θStar P r θ, θ̃ - realismProj θStar P r θ⟫ ≤ 0`. -/
theorem inner_sub_realismProj_nonpos {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : θTilde ∈ realismConstraintSet θStar P r) :
    ⟪θ - realismProj θStar P r θ, θTilde - realismProj θStar P r θ⟫_ℝ ≤ 0 := by
  set y := affineSubspaceProj θStar P θ
  set z := realismProj θStar P r θ
  have hz_mem : z ∈ realismConstraintSet θStar P r := realismProj_mem θStar hP hr θ
  have hsplit : θ - z = (θ - y) + (y - z) := by abel
  have horth : ⟪θ - y, θTilde - z⟫_ℝ = 0 := by
    have hθy : θ - y = (P * Pᵀ).toEuclideanLin (θ - θStar) := by
      simp [y, affineSubspaceProj_def]
    have hker : Pᵀ.toEuclideanLin (θTilde - z) = 0 := by
      refine proj_toEuclideanLin_eq_zero_iff.mp ?_
      have hdiff : θTilde - z = (θTilde - θStar) - (z - θStar) := by abel
      rw [hdiff, map_sub, hθTilde.2, hz_mem.2, sub_self]
    rw [hθy, toEuclideanLin_mul_apply, inner_toEuclideanLin_left, hker, inner_zero_right]
  rw [hsplit, inner_add_left, horth, zero_add]
  exact inner_sub_euclideanBallProj_nonpos hr y hθTilde.1

/-- `realismProj θStar P r` is `1`-Lipschitz (non-expansive) on `EuclideanSpace ℝ (Fin n)`
whenever `Pᵀ P = I` and `0 ≤ r`. -/
theorem norm_realismProj_sub_le {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    ‖realismProj θStar P r θ₁ - realismProj θStar P r θ₂‖ ≤ ‖θ₁ - θ₂‖ := by
  set z₁ := realismProj θStar P r θ₁
  set z₂ := realismProj θStar P r θ₂
  have h₁ := inner_sub_realismProj_nonpos hP hr θ₁ (realismProj_mem θStar hP hr θ₂)
  have h₂ := inner_sub_realismProj_nonpos hP hr θ₂ (realismProj_mem θStar hP hr θ₁)
  have hfirm : ‖z₁ - z₂‖ ^ 2 ≤ ⟪θ₁ - θ₂, z₁ - z₂⟫_ℝ := by
    have hid : ⟪θ₁ - z₁, z₂ - z₁⟫_ℝ + ⟪θ₂ - z₂, z₁ - z₂⟫_ℝ =
        ‖z₁ - z₂‖ ^ 2 - ⟪θ₁ - θ₂, z₁ - z₂⟫_ℝ := by
      rw [show z₂ - z₁ = -(z₁ - z₂) by abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
        show (θ₂ - z₂) - (θ₁ - z₁) = (z₁ - z₂) - (θ₁ - θ₂) by abel, inner_sub_left,
        real_inner_self_eq_norm_sq]
    linarith
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ ‖θ₁ - θ₂‖ * ‖z₁ - z₂‖ :=
    hfirm.trans (real_inner_le_norm (θ₁ - θ₂) (z₁ - z₂))
  by_cases hz : ‖z₁ - z₂‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · have hpos : 0 < ‖z₁ - z₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

/-- Euclidean `argmin` optimality of `realismProj`: for every `θ̃ ∈ realismConstraintSet θStar P r`,
`‖realismProj θStar P r θ - θ‖ ≤ ‖θ̃ - θ‖`. -/
theorem norm_sub_realismProj_le {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : θTilde ∈ realismConstraintSet θStar P r) :
    ‖realismProj θStar P r θ - θ‖ ≤ ‖θTilde - θ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := norm_sub_sq_add_le_of_inner_nonpos (inner_sub_realismProj_nonpos hP hr θ hθTilde)
  linarith [sq_nonneg ‖θTilde - realismProj θStar P r θ‖]

/-- Uniqueness of `realismProj` as Euclidean `argmin` over `realismConstraintSet θStar P r`. -/
theorem eq_realismProj_of_norm_sub_le {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    {θ θTilde : EuclideanSpace ℝ (Fin n)} (hθTilde : θTilde ∈ realismConstraintSet θStar P r)
    (hle : ‖θTilde - θ‖ ≤ ‖realismProj θStar P r θ - θ‖) :
    θTilde = realismProj θStar P r θ := by
  have hsq_le : ‖θTilde - θ‖ ^ 2 ≤ ‖realismProj θStar P r θ - θ‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have h := norm_sub_sq_add_le_of_inner_nonpos (inner_sub_realismProj_nonpos hP hr θ hθTilde)
  have hzero : ‖θTilde - realismProj θStar P r θ‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖θTilde - realismProj θStar P r θ‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Equality characterization for `realismProj`: on `realismConstraintSet θStar P r`,
`‖realismProj θStar P r θ - θ‖ = ‖θ̃ - θ‖` holds if and only if `θ̃ = realismProj θStar P r θ`. -/
theorem norm_sub_realismProj_eq_iff {n k : ℕ} {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) {θTilde : EuclideanSpace ℝ (Fin n)}
    (hθTilde : θTilde ∈ realismConstraintSet θStar P r) :
    ‖realismProj θStar P r θ - θ‖ = ‖θTilde - θ‖ ↔ θTilde = realismProj θStar P r θ := by
  constructor
  · intro heq
    exact eq_realismProj_of_norm_sub_le hP hr hθTilde heq.symm.le
  · rintro rfl
    rfl

end RealismConstraints

end Papers.arxiv_2409_10669
