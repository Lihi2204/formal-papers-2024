module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Baglama, Jonathan A. Chávez-Casillas, and Vasilije Perović, "A Hybrid Algorithm for
Computing a Partial Singular Value Decomposition Satisfying a Given Threshold",
arXiv:2407.06306 (v1), https://arxiv.org/abs/2407.06306.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Partial Singular Value Decomposition, Matrix-Pythagoras, Energy, and NRMSE

This module formalizes the mathematical foundations of one-sided partial singular value
decompositions (PSVDs), Frobenius energy, normalized root mean squared error (NRMSE), and the
matrix-Pythagoras identity from James Baglama, Jonathan A. Chávez-Casillas, and Vasilije Perović,
*A Hybrid Algorithm for Computing a Partial Singular Value Decomposition Satisfying a Given
Threshold* (`arXiv:2407.06306v1`), built directly on the canonical carrier `Matrix.CompactSVD` from
`PaperLib.Analysis.Matrix.CompactSVD`.

## Main declarations

* `Papers.arxiv_2407_06306.PartialSVD`: type alias for `Matrix.CompactSVD` representing a
  candidate `k`-partial singular value decomposition `(U, s, V)` of a real `m × n` matrix, with
  diagonal singular-value matrix `PartialSVD.sigmaMat`, reconstructed rank-at-most-`k` matrix
  `A_k = P.eval = U * diagonal s * Vᵀ`, one-sided residuals `E₁ = A * V - U * diagonal s`
  (`PartialSVD.rightResidual`) and `E₂ = Aᵀ * U - V * diagonal s` (`PartialSVD.leftResidual`),
  spectral-2-norm combined residual `PartialSVD.totalResidualNorm` and orthogonality error
  `PartialSVD.orthogonalityErr`, and Frobenius-norm counterparts
  `PartialSVD.totalResidualFrobeniusNorm` and `PartialSVD.orthogonalityFrobeniusErr`.
* `Papers.arxiv_2407_06306.PartialSVD.IsPartialSVD`: predicate asserting `Uᵀ * U = 1`,
  `Vᵀ * V = 1`, and strictly positive nonincreasing singular values `s 0 ≥ ⋯ ≥ s (k - 1) > 0`.
* `Papers.arxiv_2407_06306.PartialSVD.IsRightOneSided`, `PartialSVD.IsLeftOneSided`,
  `PartialSVD.IsOneSided`, `PartialSVD.IsExactPSVD`: one-sided and exact PSVD predicates
  (`E₁ = 0`, `E₂ = 0`, their disjunction, and their conjunction).
* `Papers.arxiv_2407_06306.PartialSVD.energy`, `PartialSVD.nrmse`: Frobenius energy fraction
  `‖A_k‖_F² / ‖A‖_F²` and normalized root mean squared error `‖A - A_k‖_F / ‖A‖_F`.
* `Papers.arxiv_2407_06306.frobenius_norm_add_sq_of_transpose_mul_eq_zero`,
  `Papers.arxiv_2407_06306.frobenius_norm_add_sq_of_mul_transpose_eq_zero`: matrix-Pythagoras
  lemma in the Frobenius norm (`Yᵀ * X = 0 → ‖X + Y‖_F² = ‖X‖_F² + ‖Y‖_F²` and its
  row-orthogonal dual).
* `Papers.arxiv_2407_06306.PartialSVD.frobenius_norm_sub_eval_sq_of_isOneSided`: for any
  one-sided PSVD (`E₁ = 0` or `E₂ = 0`), `‖A - A_k‖_F² = ‖A‖_F² - ‖A_k‖_F²`.
* `Papers.arxiv_2407_06306.PartialSVD.nrmse_sq_eq_one_sub_energy`,
  `PartialSVD.nrmse_le_iff_energy_ge`: when `A ≠ 0` and either `E₁ = 0` or `E₂ = 0`,
  `(nrmse)² = 1 - energy`.
* `Papers.arxiv_2407_06306.PartialSVD.frobenius_norm_eval_sq_eq_sum_sq`,
  `PartialSVD.energy_eq_sum_sq_div`, `PartialSVD.energy_mem_Icc_of_isOneSided`,
  `PartialSVD.rank_eval_eq`: exact identities `‖A_k‖_F² = ∑ i, (s i)²`,
  `energy = (∑ i, (s i)²) / ‖A‖_F²`, `0 ≤ energy ≤ 1` (for `A ≠ 0`), and `rank(A_k) = k`.
* `Papers.arxiv_2407_06306.PartialSVD.exists_nondegenerate_oneSided_fin_three_four`: concrete
  non-degenerate intended-domain witness on a rectangular `3 × 4` rank-3 matrix with a rank-2
  one-sided PSVD.

## Source correspondence

Corresponds to `BagCP2024_ARXIV_Version_Submission.tex`
(`arXiv:2407.06306v1`):
* Section 1 (`\label{sec:intro}`), `\label{eq:psvd}`: `PartialSVD` (`Matrix.CompactSVD`),
  `PartialSVD.sigmaMat`, `Matrix.CompactSVD.eval`, `PartialSVD.rightResidual`,
  `PartialSVD.leftResidual`, `PartialSVD.IsPartialSVD`, `PartialSVD.IsRightOneSided`,
  `PartialSVD.IsLeftOneSided`, `PartialSVD.IsOneSided`, `PartialSVD.IsExactPSVD`,
  `PartialSVD.rank_eval_eq`, `PartialSVD.frobenius_norm_eval_sq_eq_sum_sq`.
* Section 1 (`\label{sec:intro}`), matrix-Pythagoras lemma:
  `frobenius_norm_add_sq_of_transpose_mul_eq_zero`,
  `frobenius_norm_add_sq_of_mul_transpose_eq_zero`.
* Section 1 (`\label{sec:intro}`), `\label{prop:nrmse-energy}`:
  `PartialSVD.eval_mul_transpose_sub_eq_zero_of_isRightOneSided`,
  `PartialSVD.frobenius_norm_sub_eval_sq_of_isRightOneSided`,
  `PartialSVD.frobenius_norm_sub_eval_sq_of_isLeftOneSided`,
  `PartialSVD.frobenius_norm_sub_eval_sq_of_isOneSided`.
* Section 1 (`\label{sec:intro}`), `\label{energynrmse}`:
  `PartialSVD.energy`, `PartialSVD.nrmse`, `PartialSVD.energy_eq_sum_sq_div`,
  `PartialSVD.energy_mem_Icc_of_isOneSided`,
  `PartialSVD.nrmse_sq_eq_one_sub_energy`, `PartialSVD.nrmse_le_iff_energy_ge`.
* Section 4 (`\label{sec:exp}`), `\label{example1}` error norms:
  `PartialSVD.totalResidualNorm`, `PartialSVD.orthogonalityErr`,
  `PartialSVD.totalResidualFrobeniusNorm`, `PartialSVD.orthogonalityFrobeniusErr`,
  `PartialSVD.totalResidualNorm_eq_zero_iff`, `PartialSVD.orthogonalityErr_eq_zero_iff`,
  `PartialSVD.totalResidualNorm_le_frobenius`, `PartialSVD.orthogonalityErr_le_frobenius`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06306

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Matrix-Pythagoras Lemma in the Frobenius Norm -/

section MatrixPythagoras

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_norm_sq_eq_trace_transpose_mul (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_mul_transpose (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

/-- **Matrix-Pythagoras lemma (column-orthogonality form)**: if `X, Y : Matrix m n ℝ` satisfy
`Yᵀ * X = 0`, then `‖X + Y‖_F² = ‖X‖_F² + ‖Y‖_F²`. -/
theorem frobenius_norm_add_sq_of_transpose_mul_eq_zero {X Y : Matrix m n ℝ}
    (h : Yᵀ * X = 0) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have hXY : inner ℝ Y X = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, h, Matrix.trace_zero]
  rw [norm_add_sq_real, real_inner_comm, hXY]
  ring

/-- **Matrix-Pythagoras lemma (row-orthogonality form)**: if `X, Y : Matrix m n ℝ` satisfy
`X * Yᵀ = 0`, then `‖X + Y‖_F² = ‖X‖_F² + ‖Y‖_F²`. -/
theorem frobenius_norm_add_sq_of_mul_transpose_eq_zero {X Y : Matrix m n ℝ}
    (h : X * Yᵀ = 0) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have ht : (Yᵀ)ᵀ * Xᵀ = 0 := by
    have h' := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h'
  have hsq := frobenius_norm_add_sq_of_transpose_mul_eq_zero ht
  rwa [← Matrix.transpose_add, Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose,
    Matrix.frobenius_norm_transpose] at hsq

end MatrixPythagoras

/-! ### 2. Partial Singular Value Decomposition Carrier and Residual Predicates -/

/-- Canonical carrier `Matrix.CompactSVD` from `PaperLib.Analysis.Matrix.CompactSVD` for a
candidate `k`-partial singular value decomposition `(U, s, V)` of a real `m × n` matrix, with
rank-at-most-`k` approximation `A_k = P.eval = U * diagonal s * Vᵀ`. -/
abbrev PartialSVD := Matrix.CompactSVD

namespace PartialSVD

section Basic

variable {m n k : ℕ} (P : PartialSVD m n k)

/-- The diagonal matrix `Σ_k = diag(s₀, …, s_{k-1})` of singular values. -/
def sigmaMat : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal P.s

/-- Definitional formula for `PartialSVD.sigmaMat`. -/
theorem sigmaMat_def : P.sigmaMat = Matrix.diagonal P.s := rfl

@[simp, grind =]
theorem sigmaMat_apply (i j : Fin k) : P.sigmaMat i j = if i = j then P.s i else 0 :=
  Matrix.diagonal_apply P.s i j

@[simp, grind =]
theorem sigmaMat_transpose : P.sigmaMatᵀ = P.sigmaMat := Matrix.diagonal_transpose P.s

/-- The right-side PSVD approximation error `E₁ = A * V - U * Σ_k`. -/
def rightResidual (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  A * P.V - P.U * P.sigmaMat

/-- Definitional formula for `PartialSVD.rightResidual`. -/
theorem rightResidual_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.rightResidual A = A * P.V - P.U * Matrix.diagonal P.s := rfl

/-- The left-side PSVD approximation error `E₂ = Aᵀ * U - V * Σ_k`. -/
def leftResidual (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Aᵀ * P.U - P.V * P.sigmaMat

/-- Definitional formula for `PartialSVD.leftResidual`. -/
theorem leftResidual_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.leftResidual A = Aᵀ * P.U - P.V * Matrix.diagonal P.s := rfl

@[simp, grind =]
theorem transpose_rightResidual (A : Matrix (Fin m) (Fin n) ℝ) :
    PartialSVD.rightResidual P.transpose Aᵀ = P.leftResidual A := rfl

@[simp, grind =]
theorem transpose_leftResidual (A : Matrix (Fin m) (Fin n) ℝ) :
    PartialSVD.leftResidual P.transpose Aᵀ = P.rightResidual A := by
  rw [leftResidual_def, rightResidual_def, Matrix.CompactSVD.transpose_U,
    Matrix.CompactSVD.transpose_s, Matrix.CompactSVD.transpose_V, Matrix.transpose_transpose]

/-- Predicate asserting that `P` is a valid `k`-PSVD candidate: `U` and `V` have orthonormal
columns, and the singular values are nonincreasing and strictly positive. -/
def IsPartialSVD : Prop :=
  P.U.IsOrthonormalCols ∧ P.V.IsOrthonormalCols ∧ Antitone P.s ∧ ∀ i : Fin k, 0 < P.s i

/-- Definitional expansion of `PartialSVD.IsPartialSVD`. -/
theorem isPartialSVD_def :
    P.IsPartialSVD ↔
      P.U.IsOrthonormalCols ∧ P.V.IsOrthonormalCols ∧ Antitone P.s ∧ ∀ i : Fin k, 0 < P.s i :=
  Iff.rfl

/-- Characterization of `PartialSVD.IsPartialSVD` via Gram equations. -/
@[simp, grind =]
theorem isPartialSVD_iff :
    P.IsPartialSVD ↔
      P.Uᵀ * P.U = 1 ∧ P.Vᵀ * P.V = 1 ∧ Antitone P.s ∧ ∀ i : Fin k, 0 < P.s i := by
  simp only [isPartialSVD_def, Matrix.isOrthonormalCols_iff]

/-- Transposing a valid partial SVD produces a valid partial SVD. -/
theorem IsPartialSVD.transpose {P : PartialSVD m n k} (hP : P.IsPartialSVD) :
    PartialSVD.IsPartialSVD P.transpose :=
  ⟨hP.2.1, hP.1, hP.2.2.1, hP.2.2.2⟩

/-- Right one-sided PSVD condition: `P.IsPartialSVD` and `E₁ = A * V - U * Σ_k = 0`. -/
def IsRightOneSided (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  P.IsPartialSVD ∧ P.rightResidual A = 0

/-- Definitional expansion of `PartialSVD.IsRightOneSided`. -/
theorem isRightOneSided_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.IsRightOneSided A ↔ P.IsPartialSVD ∧ P.rightResidual A = 0 := Iff.rfl

/-- Characterization of `PartialSVD.IsRightOneSided` as `P.IsPartialSVD ∧ A * V = U * Σ_k`. -/
@[simp, grind =]
theorem isRightOneSided_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    P.IsRightOneSided A ↔ P.IsPartialSVD ∧ A * P.V = P.U * Matrix.diagonal P.s := by
  rw [isRightOneSided_def, rightResidual_def, sub_eq_zero]

/-- Left one-sided PSVD condition: `P.IsPartialSVD` and `E₂ = Aᵀ * U - V * Σ_k = 0`. -/
def IsLeftOneSided (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  P.IsPartialSVD ∧ P.leftResidual A = 0

/-- Definitional expansion of `PartialSVD.IsLeftOneSided`. -/
theorem isLeftOneSided_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.IsLeftOneSided A ↔ P.IsPartialSVD ∧ P.leftResidual A = 0 := Iff.rfl

/-- Characterization of `PartialSVD.IsLeftOneSided` as `P.IsPartialSVD ∧ Aᵀ * U = V * Σ_k`. -/
@[simp, grind =]
theorem isLeftOneSided_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    P.IsLeftOneSided A ↔ P.IsPartialSVD ∧ Aᵀ * P.U = P.V * Matrix.diagonal P.s := by
  rw [isLeftOneSided_def, leftResidual_def, sub_eq_zero]

/-- One-sided PSVD condition: `P.IsPartialSVD` with either `E₁ = 0` or `E₂ = 0`. -/
def IsOneSided (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  P.IsRightOneSided A ∨ P.IsLeftOneSided A

/-- Definitional expansion of `PartialSVD.IsOneSided`. -/
theorem isOneSided_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.IsOneSided A ↔ P.IsRightOneSided A ∨ P.IsLeftOneSided A := Iff.rfl

/-- Exact PSVD condition (both `E₁ = 0` and `E₂ = 0`). -/
def IsExactPSVD (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  P.IsRightOneSided A ∧ P.IsLeftOneSided A

/-- Definitional expansion of `PartialSVD.IsExactPSVD`. -/
theorem isExactPSVD_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.IsExactPSVD A ↔ P.IsRightOneSided A ∧ P.IsLeftOneSided A := Iff.rfl

/-- Transposing a right one-sided PSVD of `A` yields a left one-sided PSVD of `Aᵀ`. -/
theorem IsRightOneSided.transpose {P : PartialSVD m n k} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : P.IsRightOneSided A) : PartialSVD.IsLeftOneSided P.transpose Aᵀ := by
  exact ⟨h.1.transpose, by rw [transpose_leftResidual, h.2]⟩

/-- Transposing a left one-sided PSVD of `A` yields a right one-sided PSVD of `Aᵀ`. -/
theorem IsLeftOneSided.transpose {P : PartialSVD m n k} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : P.IsLeftOneSided A) : PartialSVD.IsRightOneSided P.transpose Aᵀ := by
  exact ⟨h.1.transpose, by rw [transpose_rightResidual, h.2]⟩

/-- Combined spectral-2-norm PSVD residual error `√(‖E₁‖₂² + ‖E₂‖₂²)` using the Euclidean
operator norm `‖M.toEuclideanLin.toContinuousLinearMap‖`. -/
noncomputable def totalResidualNorm (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt
    (‖(P.rightResidual A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
      ‖(P.leftResidual A).toEuclideanLin.toContinuousLinearMap‖ ^ 2)

/-- Definitional formula for `PartialSVD.totalResidualNorm`. -/
theorem totalResidualNorm_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.totalResidualNorm A =
      Real.sqrt
        (‖(P.rightResidual A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
          ‖(P.leftResidual A).toEuclideanLin.toContinuousLinearMap‖ ^ 2) := rfl

/-- Spectral-2-norm orthogonality error `√(‖Vᵀ V - I‖₂² + ‖Uᵀ U - I‖₂²)` using the Euclidean
operator norm `‖M.toEuclideanLin.toContinuousLinearMap‖`. -/
noncomputable def orthogonalityErr : ℝ :=
  Real.sqrt
    (‖(P.Vᵀ * P.V - 1).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
      ‖(P.Uᵀ * P.U - 1).toEuclideanLin.toContinuousLinearMap‖ ^ 2)

/-- Definitional formula for `PartialSVD.orthogonalityErr`. -/
theorem orthogonalityErr_def :
    P.orthogonalityErr =
      Real.sqrt
        (‖(P.Vᵀ * P.V - 1).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
          ‖(P.Uᵀ * P.U - 1).toEuclideanLin.toContinuousLinearMap‖ ^ 2) := rfl

/-- Frobenius-norm counterpart `√(‖E₁‖_F² + ‖E₂‖_F²)` of `PartialSVD.totalResidualNorm`. -/
noncomputable def totalResidualFrobeniusNorm (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (‖P.rightResidual A‖ ^ 2 + ‖P.leftResidual A‖ ^ 2)

/-- Definitional formula for `PartialSVD.totalResidualFrobeniusNorm`. -/
theorem totalResidualFrobeniusNorm_def (A : Matrix (Fin m) (Fin n) ℝ) :
    P.totalResidualFrobeniusNorm A =
      Real.sqrt (‖P.rightResidual A‖ ^ 2 + ‖P.leftResidual A‖ ^ 2) := rfl

/-- Frobenius-norm counterpart `√(‖Vᵀ V - I‖_F² + ‖Uᵀ U - I‖_F²)` of
`PartialSVD.orthogonalityErr`. -/
noncomputable def orthogonalityFrobeniusErr : ℝ :=
  Real.sqrt (‖P.Vᵀ * P.V - 1‖ ^ 2 + ‖P.Uᵀ * P.U - 1‖ ^ 2)

/-- Definitional formula for `PartialSVD.orthogonalityFrobeniusErr`. -/
theorem orthogonalityFrobeniusErr_def :
    P.orthogonalityFrobeniusErr = Real.sqrt (‖P.Vᵀ * P.V - 1‖ ^ 2 + ‖P.Uᵀ * P.U - 1‖ ^ 2) := rfl

private lemma toEuclideanCLM_eq_zero_iff {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    M.toEuclideanLin.toContinuousLinearMap = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hlin : M.toEuclideanLin = 0 := by
      ext x i
      exact congrFun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h x)) i
    exact (LinearEquiv.map_eq_zero_iff _).mp hlin
  · rintro rfl
    ext x i
    simp

private lemma l2_opNorm_le_frobenius {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖M‖ := by
  have h1 := Matrix.l2_opNorm_le_sqrt_sum_sq_entries M
  have hsq : ‖M‖ ^ 2 = ∑ r : Fin p, ∑ c : Fin q, M r c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [← hsq, Real.sqrt_sq (norm_nonneg M)] at h1
  exact h1

/-- The spectral-2-norm orthogonality error vanishes if and only if both `U` and `V` have
orthonormal columns. -/
theorem orthogonalityErr_eq_zero_iff :
    P.orthogonalityErr = 0 ↔ P.U.IsOrthonormalCols ∧ P.V.IsOrthonormalCols := by
  rw [orthogonalityErr_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have hV : ‖(P.Vᵀ * P.V - 1).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(P.Vᵀ * P.V - 1).toEuclideanLin.toContinuousLinearMap‖,
        sq_nonneg ‖(P.Uᵀ * P.U - 1).toEuclideanLin.toContinuousLinearMap‖]
    have hU : ‖(P.Uᵀ * P.U - 1).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(P.Vᵀ * P.V - 1).toEuclideanLin.toContinuousLinearMap‖,
        sq_nonneg ‖(P.Uᵀ * P.U - 1).toEuclideanLin.toContinuousLinearMap‖]
    rw [sq_eq_zero_iff, norm_eq_zero, toEuclideanCLM_eq_zero_iff, sub_eq_zero] at hV hU
    exact ⟨Matrix.isOrthonormalCols_iff.mpr hU, Matrix.isOrthonormalCols_iff.mpr hV⟩
  · rintro ⟨hU, hV⟩
    rw [Matrix.isOrthonormalCols_iff] at hU hV
    simp [hU, hV]

/-- The spectral-2-norm total residual error vanishes if and only if both `E₁ = 0` and `E₂ = 0`. -/
theorem totalResidualNorm_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    P.totalResidualNorm A = 0 ↔ P.rightResidual A = 0 ∧ P.leftResidual A = 0 := by
  rw [totalResidualNorm_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : ‖(P.rightResidual A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(P.rightResidual A).toEuclideanLin.toContinuousLinearMap‖,
        sq_nonneg ‖(P.leftResidual A).toEuclideanLin.toContinuousLinearMap‖]
    have h2 : ‖(P.leftResidual A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(P.rightResidual A).toEuclideanLin.toContinuousLinearMap‖,
        sq_nonneg ‖(P.leftResidual A).toEuclideanLin.toContinuousLinearMap‖]
    rw [sq_eq_zero_iff, norm_eq_zero, toEuclideanCLM_eq_zero_iff] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- The spectral-2-norm total residual error is bounded above by its Frobenius counterpart. -/
theorem totalResidualNorm_le_frobenius (A : Matrix (Fin m) (Fin n) ℝ) :
    P.totalResidualNorm A ≤ P.totalResidualFrobeniusNorm A := by
  rw [totalResidualNorm_def, totalResidualFrobeniusNorm_def]
  apply Real.sqrt_le_sqrt
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_le_frobenius (P.rightResidual A)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_le_frobenius (P.leftResidual A)) 2
  linarith

/-- The spectral-2-norm orthogonality error is bounded above by its Frobenius counterpart. -/
theorem orthogonalityErr_le_frobenius :
    P.orthogonalityErr ≤ P.orthogonalityFrobeniusErr := by
  rw [orthogonalityErr_def, orthogonalityFrobeniusErr_def]
  apply Real.sqrt_le_sqrt
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_le_frobenius (P.Vᵀ * P.V - 1)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_le_frobenius (P.Uᵀ * P.U - 1)) 2
  linarith

end Basic

/-! ### 3. Rank, Frobenius Norm, Energy, NRMSE, and One-Sided Residual Pythagoras -/

section EnergyAndNRMSE

variable {m n k : ℕ}

/-- Energy fraction `energy = ‖A_k‖_F² / ‖A‖_F²` of a `k`-PSVD approximation `A_k = P.eval`. -/
noncomputable def energy (P : PartialSVD m n k) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖P.eval‖ ^ 2 / ‖A‖ ^ 2

/-- Definitional formula for `PartialSVD.energy`. -/
theorem energy_def (P : PartialSVD m n k) (A : Matrix (Fin m) (Fin n) ℝ) :
    P.energy A = ‖P.eval‖ ^ 2 / ‖A‖ ^ 2 := rfl

/-- Normalized root mean squared error `nrmse = ‖A - A_k‖_F / ‖A‖_F`. -/
noncomputable def nrmse (P : PartialSVD m n k) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A - P.eval‖ / ‖A‖

/-- Definitional formula for `PartialSVD.nrmse`. -/
theorem nrmse_def (P : PartialSVD m n k) (A : Matrix (Fin m) (Fin n) ℝ) :
    P.nrmse A = ‖A - P.eval‖ / ‖A‖ := rfl

/-- For any candidate PSVD with orthonormal columns `Uᵀ U = I` and `Vᵀ V = I`,
`‖A_k‖_F² = ∑ i, (s i)²`. -/
theorem frobenius_norm_eval_sq_eq_sum_sq {P : PartialSVD m n k}
    (hU : P.U.IsOrthonormalCols) (hV : P.V.IsOrthonormalCols) :
    ‖P.eval‖ ^ 2 = ∑ i : Fin k, P.s i ^ 2 := by
  rw [Matrix.isOrthonormalCols_iff] at hU hV
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.CompactSVD.eval_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  have hsq : Matrix.diagonal P.s * Matrix.diagonal P.s =
      Matrix.diagonal (fun i ↦ P.s i ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact (sq (P.s i)).symm
  have hprod :
      P.V * (Matrix.diagonal P.s * P.Uᵀ) * (P.U * Matrix.diagonal P.s * P.Vᵀ) =
        P.V * Matrix.diagonal (fun i ↦ P.s i ^ 2) * P.Vᵀ := by
    calc P.V * (Matrix.diagonal P.s * P.Uᵀ) * (P.U * Matrix.diagonal P.s * P.Vᵀ)
        = P.V * Matrix.diagonal P.s * (P.Uᵀ * P.U) * Matrix.diagonal P.s * P.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P.V * (Matrix.diagonal P.s * Matrix.diagonal P.s) * P.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P.V * Matrix.diagonal (fun i ↦ P.s i ^ 2) * P.Vᵀ := by rw [hsq]
  rw [hprod, Matrix.trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal]

/-- For any valid `k`-PSVD, `energy(P, A) = (∑ i, (s i)²) / ‖A‖_F²`. -/
theorem energy_eq_sum_sq_div {P : PartialSVD m n k} (hP : P.IsPartialSVD)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    P.energy A = (∑ i : Fin k, P.s i ^ 2) / ‖A‖ ^ 2 := by
  rw [energy_def, frobenius_norm_eval_sq_eq_sum_sq hP.1 hP.2.1]

/-- For a valid `k`-PSVD (all `s i > 0` and orthonormal columns `U`, `V`), the approximation
`A_k = P.eval = U * Σ_k * Vᵀ` has exact matrix rank `k`. -/
theorem rank_eval_eq {P : PartialSVD m n k} (hP : P.IsPartialSVD) :
    P.eval.rank = k := by
  have hU : P.Uᵀ * P.U = 1 := Matrix.isOrthonormalCols_iff.mp hP.1
  have hV : P.Vᵀ * P.V = 1 := Matrix.isOrthonormalCols_iff.mp hP.2.1
  have hle : P.eval.rank ≤ k := by
    rw [Matrix.CompactSVD.eval_def]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin k))
  have hge : k ≤ P.eval.rank := by
    have hdiag : P.Uᵀ * P.eval * P.V = Matrix.diagonal P.s := by
      rw [Matrix.CompactSVD.eval_def]
      calc P.Uᵀ * (P.U * Matrix.diagonal P.s * P.Vᵀ) * P.V
          = (P.Uᵀ * P.U) * Matrix.diagonal P.s * (P.Vᵀ * P.V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal P.s := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    have hinv : Matrix.diagonal P.s * Matrix.diagonal (fun i ↦ (P.s i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin k) (α := ℝ) with i
      exact mul_inv_cancel₀ (hP.2.2.2 i).ne'
    have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).rank ≤ P.eval.rank := by
      rw [← hinv, ← hdiag]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    simpa [Matrix.rank_one] using h1
  exact le_antisymm hle hge

/-- Right-sided projection identity: if `P` is a right one-sided PSVD of `A`
(`A * V = U * Σ_k`), then `A_k = A * (V * Vᵀ)`. -/
theorem eval_eq_mul_proj_of_isRightOneSided {P : PartialSVD m n k} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : P.IsRightOneSided A) : P.eval = A * (P.V * P.Vᵀ) := by
  rw [Matrix.CompactSVD.eval_def, ← ((isRightOneSided_iff P A).mp h).2, Matrix.mul_assoc]

/-- Left-sided projection identity: if `P` is a left one-sided PSVD of `A`
(`Aᵀ * U = V * Σ_k`), then `A_k = (U * Uᵀ) * A`. -/
theorem eval_eq_proj_mul_of_isLeftOneSided {P : PartialSVD m n k} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : P.IsLeftOneSided A) : P.eval = (P.U * P.Uᵀ) * A := by
  have h2 : Aᵀ * P.U = P.V * Matrix.diagonal P.s := ((isLeftOneSided_iff P A).mp h).2
  have h2t : P.Uᵀ * A = Matrix.diagonal P.s * P.Vᵀ := by
    have := congrArg Matrix.transpose h2
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      using this
  rw [Matrix.CompactSVD.eval_def, Matrix.mul_assoc, ← h2t, ← Matrix.mul_assoc]

/-- Row-orthogonality between `A_k` and `A - A_k` for any right one-sided PSVD:
`A_k * (A - A_k)ᵀ = 0` whenever `P.IsRightOneSided A`. -/
theorem eval_mul_transpose_sub_eq_zero_of_isRightOneSided {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsRightOneSided A) :
    P.eval * (A - P.eval)ᵀ = 0 := by
  have hV : P.Vᵀ * P.V = 1 := Matrix.isOrthonormalCols_iff.mp h.1.2.1
  have hAk : P.eval = A * (P.V * P.Vᵀ) := eval_eq_mul_proj_of_isRightOneSided h
  have hsub : P.Vᵀ * (A - P.eval)ᵀ = 0 := by
    rw [Matrix.transpose_sub, hAk, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_sub]
    calc P.Vᵀ * Aᵀ - P.Vᵀ * (P.V * P.Vᵀ * Aᵀ)
        = P.Vᵀ * Aᵀ - (P.Vᵀ * P.V) * P.Vᵀ * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = P.Vᵀ * Aᵀ - P.Vᵀ * Aᵀ := by rw [hV, Matrix.one_mul]
      _ = 0 := sub_self _
  calc P.eval * (A - P.eval)ᵀ
      = (A * (P.V * P.Vᵀ)) * (A - P.eval)ᵀ := by conv_lhs => arg 1; rw [hAk]
    _ = (A * P.V) * (P.Vᵀ * (A - P.eval)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsub, Matrix.mul_zero]

/-- Frobenius Pythagorean residual identity for a right one-sided PSVD (`E₁ = 0`):
if `P.IsRightOneSided A`, then `‖A - A_k‖_F² = ‖A‖_F² - ‖A_k‖_F²`. -/
theorem frobenius_norm_sub_eval_sq_of_isRightOneSided {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsRightOneSided A) :
    ‖A - P.eval‖ ^ 2 = ‖A‖ ^ 2 - ‖P.eval‖ ^ 2 := by
  have horth : (P.evalᵀ)ᵀ * (Aᵀ - P.evalᵀ) = 0 := by
    rw [Matrix.transpose_transpose, ← Matrix.transpose_sub]
    exact eval_mul_transpose_sub_eq_zero_of_isRightOneSided h
  have hpyth := frobenius_norm_add_sq_of_transpose_mul_eq_zero horth
  rw [sub_add_cancel, Matrix.frobenius_norm_transpose, ← Matrix.transpose_sub,
    Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose] at hpyth
  linarith

/-- Frobenius Pythagorean residual identity for a left one-sided PSVD (`E₂ = 0`):
if `P.IsLeftOneSided A`, then `‖A - A_k‖_F² = ‖A‖_F² - ‖A_k‖_F²`. -/
theorem frobenius_norm_sub_eval_sq_of_isLeftOneSided {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsLeftOneSided A) :
    ‖A - P.eval‖ ^ 2 = ‖A‖ ^ 2 - ‖P.eval‖ ^ 2 := by
  have ht : ‖Aᵀ - P.transpose.eval‖ ^ 2 = ‖Aᵀ‖ ^ 2 - ‖P.transpose.eval‖ ^ 2 :=
    frobenius_norm_sub_eval_sq_of_isRightOneSided h.transpose
  rw [Matrix.CompactSVD.transpose_eval, ← Matrix.transpose_sub, Matrix.frobenius_norm_transpose,
    Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose] at ht
  exact ht

/-- **One-sided Frobenius Pythagorean residual identity**: for any `k`-PSVD `P` of `A` with either
`E₁ = 0` or `E₂ = 0`, `‖A - A_k‖_F² = ‖A‖_F² - ‖A_k‖_F²`. -/
theorem frobenius_norm_sub_eval_sq_of_isOneSided {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsOneSided A) :
    ‖A - P.eval‖ ^ 2 = ‖A‖ ^ 2 - ‖P.eval‖ ^ 2 := by
  rcases h with hR | hL
  · exact frobenius_norm_sub_eval_sq_of_isRightOneSided hR
  · exact frobenius_norm_sub_eval_sq_of_isLeftOneSided hL

/-- Monotonicity of the squared Frobenius norm for any one-sided PSVD: `‖A_k‖_F² ≤ ‖A‖_F²`. -/
theorem frobenius_norm_eval_sq_le_of_isOneSided {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsOneSided A) :
    ‖P.eval‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h1 := frobenius_norm_sub_eval_sq_of_isOneSided h
  nlinarith [sq_nonneg ‖A - P.eval‖]

/-- For any nonzero matrix `A` and one-sided PSVD `P`, `0 ≤ energy(P, A) ≤ 1`. -/
theorem energy_mem_Icc_of_isOneSided {P : PartialSVD m n k} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (h : P.IsOneSided A) : 0 ≤ P.energy A ∧ P.energy A ≤ 1 := by
  have hpos : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hA)
  exact ⟨div_nonneg (sq_nonneg _) hpos.le,
    (div_le_one hpos).mpr (frobenius_norm_eval_sq_le_of_isOneSided h)⟩

/-- **NRMSE–energy identity**: for any nonzero matrix `A` and one-sided PSVD `P` (`E₁ = 0` or
`E₂ = 0`), `(nrmse)² = 1 - energy`. -/
theorem nrmse_sq_eq_one_sub_energy {P : PartialSVD m n k} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (h : P.IsOneSided A) :
    P.nrmse A ^ 2 = 1 - P.energy A := by
  have hnorm_ne : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)
  rw [nrmse_def, energy_def, div_pow, frobenius_norm_sub_eval_sq_of_isOneSided h, sub_div,
    div_self hnorm_ne]

/-- Equivalent threshold conversion between NRMSE and energy for nonzero `A` and one-sided PSVD `P`:
`nrmse ≤ ε ↔ 1 - ε² ≤ energy` (for `0 ≤ ε`). -/
theorem nrmse_le_iff_energy_ge {P : PartialSVD m n k} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (h : P.IsOneSided A) {ε : ℝ} (hε : 0 ≤ ε) :
    P.nrmse A ≤ ε ↔ 1 - ε ^ 2 ≤ P.energy A := by
  have hnrmse_nn : 0 ≤ P.nrmse A := div_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ hnrmse_nn hε, nrmse_sq_eq_one_sub_energy hA h]
  constructor <;> intro h1 <;> linarith

end EnergyAndNRMSE

/-! ### 4. Non-Degenerate Intended-Domain Witness (`3 × 4` Rectangular Matrix) -/

section Witness

/-- Concrete non-degenerate intended-domain witness: on a `3 × 4` rank-3 rectangular matrix `A`
with singular values `4, 3, 2` (so `‖A‖_F² = 29`), the leading rank-2 partial SVD `P` satisfies
`P.IsRightOneSided A`, `P.IsLeftOneSided A`, `P.eval.rank = 2`, `P.totalResidualNorm A = 0`,
`P.orthogonalityErr = 0`, `‖A - P.eval‖_F² = 4`, `P.energy A = 25 / 29`, and
`P.nrmse A ^ 2 = 4 / 29 = 1 - P.energy A`. -/
theorem exists_nondegenerate_oneSided_fin_three_four :
    ∃ (A : Matrix (Fin 3) (Fin 4) ℝ) (P : PartialSVD 3 4 2),
      A ≠ 0 ∧ P.IsRightOneSided A ∧ P.IsLeftOneSided A ∧
      P.eval.rank = 2 ∧
      P.totalResidualNorm A = 0 ∧ P.orthogonalityErr = 0 ∧
      ‖A‖ ^ 2 = 29 ∧ ‖P.eval‖ ^ 2 = 25 ∧ ‖A - P.eval‖ ^ 2 = 4 ∧
      P.energy A = 25 / 29 ∧ P.nrmse A ^ 2 = 4 / 29 := by
  let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i.1 = j.1 then ![4, 3, 2] i else 0
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let V : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let s : Fin 2 → ℝ := ![4, 3]
  let P : PartialSVD 3 4 2 := ⟨U, s, V⟩
  have hU : P.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : P.V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, V, Matrix.mul_apply, Fin.sum_univ_four]
  have hanti : Antitone P.s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [P, s] at hij ⊢
    norm_num
  have hpos : ∀ i : Fin 2, 0 < P.s i := by
    intro i; fin_cases i <;> simp [P, s]
  have hP : P.IsPartialSVD := ⟨hU, hV, hanti, hpos⟩
  have hR : P.IsRightOneSided A := by
    rw [isRightOneSided_iff]
    refine ⟨hP, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, A, U, V, s, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  have hL : P.IsLeftOneSided A := by
    rw [isLeftOneSided_iff]
    refine ⟨hP, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, A, U, V, s, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Function.swap]
  have htot : P.totalResidualNorm A = 0 :=
    (P.totalResidualNorm_eq_zero_iff A).mpr ⟨hR.2, hL.2⟩
  have horth : P.orthogonalityErr = 0 :=
    (P.orthogonalityErr_eq_zero_iff).mpr ⟨hU, hV⟩
  have hAnorm : ‖A‖ ^ 2 = 29 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose]
    simp [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    norm_num
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  have hPnorm : ‖P.eval‖ ^ 2 = 25 := by
    rw [frobenius_norm_eval_sq_eq_sum_sq hU hV]
    simp [P, s, Fin.sum_univ_two]
    norm_num
  have hsub : ‖A - P.eval‖ ^ 2 = 4 := by
    rw [frobenius_norm_sub_eval_sq_of_isRightOneSided hR, hAnorm, hPnorm]
    norm_num
  have henergy : P.energy A = 25 / 29 := by rw [energy_def, hPnorm, hAnorm]
  have hnrmse : P.nrmse A ^ 2 = 4 / 29 := by
    rw [nrmse_sq_eq_one_sub_energy hA_ne (Or.inl hR), henergy]
    norm_num
  exact ⟨A, P, hA_ne, hR, hL, rank_eval_eq hP, htot, horth, hAnorm, hPnorm, hsub,
    henergy, hnrmse⟩

end Witness

end PartialSVD

end Papers.arxiv_2407_06306
