module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes J. Brust and Michael A. Saunders, "Structured Sketching for Linear Systems",
arXiv:2407.00746 (v1), https://arxiv.org/abs/2407.00746. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Foundations of the Projected Linear Systems Solver (PLSS)

This module formalizes the foundational algebraic, saddle-point, finite-termination,
orthogonality, Lagrangian stationarity, and quadratic optimality/unboundedness theory of the
Projected Linear Systems Solver (PLSS) for linear systems `A *ᵥ x = b`, following Brust and
Saunders (`arXiv:2407.00746v1`, Sections 1, 1.1, 1.2, 2, 2.1, 2.2, 2.4, 2.5, 3, 3.1, and 3.3).

## Main declarations

- **Core PLSS definitions and canonical `Matrix.weightedNorm` bridges**:
  `Papers.«arxiv-2407.00746».residual`, `Papers.«arxiv-2407.00746».weightedNormSq`,
  `Papers.«arxiv-2407.00746».weightedNorm`,
  `Papers.«arxiv-2407.00746».weightedNorm_eq_matrixWeightedNorm`,
  `Papers.«arxiv-2407.00746».weightedNorm_one`, `Papers.«arxiv-2407.00746».plssSaddleMatrix`,
  `Papers.«arxiv-2407.00746».plssUpdate`, `Papers.«arxiv-2407.00746».plssIterate`.
- **Sketched-system equivalence and residual orthogonality**:
  `Papers.«arxiv-2407.00746».sketchedSystem_iff_residual`,
  `Papers.«arxiv-2407.00746».sketchedResidual_plssUpdate`,
  `Papers.«arxiv-2407.00746».sketchedResidual_plssIterate`.
- **General (possibly indefinite) saddle-point system**:
  `Papers.«arxiv-2407.00746».isUnit_plssSaddleMatrix`,
  `Papers.«arxiv-2407.00746».plssSaddle_mulVec_iff`,
  `Papers.«arxiv-2407.00746».existsUnique_plssSaddle_mulVec`,
  `Papers.«arxiv-2407.00746».plssSaddle_primal_eq_plssUpdate`,
  `Papers.«arxiv-2407.00746».isUnit_schur_of_posDef_fullRank`,
  `Papers.«arxiv-2407.00746».plssSaddle_indefinite_singular_counterexample`,
  `Papers.«arxiv-2407.00746».plssSaddle_fullRank_AS_singular_counterexample`.
- **Finite termination**: `Papers.«arxiv-2407.00746».isUnit_schur_of_square`,
  `Papers.«arxiv-2407.00746».plssUpdate_eq_inv_mulVec_of_square`,
  `Papers.«arxiv-2407.00746».plssIterate_eq_inv_mulVec_of_square`,
  `Papers.«arxiv-2407.00746».mulVec_plssIterate_eq_of_square`,
  `Papers.«arxiv-2407.00746».mulVec_plssIterate_eq_of_injective_transpose`,
  `Papers.«arxiv-2407.00746».plssUpdate_eq_sub_of_injective_sketchMul`,
  `Papers.«arxiv-2407.00746».plssIterate_eq_of_injective_sketchMul`,
  `Papers.«arxiv-2407.00746».mulVec_plssIterate_eq_of_injective_sketchMul`,
  `Papers.«arxiv-2407.00746».mulVec_plssIterate_eq_of_card_eq_min`.
- **Weighted update orthogonality**: `Papers.«arxiv-2407.00746».prefixCols`,
  `Papers.«arxiv-2407.00746».dotProduct_plssUpdate_orthog`,
  `Papers.«arxiv-2407.00746».dotProduct_plssUpdate_prefixCols_orthog`,
  `Papers.«arxiv-2407.00746».plssUpdate_self_weighted_ne_zero_counterexample`.
- **Quadratic stationarity, SPD minimization & witnesses**:
  `Papers.«arxiv-2407.00746».plssSaddle_stationary_on_ker`,
  `Papers.«arxiv-2407.00746».half_weightedNormSq_eq_add_of_plssSaddle`,
  `Papers.«arxiv-2407.00746».isLeast_half_weightedNormSq_of_plssSaddle_iff`,
  `Papers.«arxiv-2407.00746».isLeast_half_weightedNormSq_of_plssSaddle_of_posSemidef`,
  `Papers.«arxiv-2407.00746».not_bddBelow_half_weightedNormSq_of_neg_on_ker`,
  `Papers.«arxiv-2407.00746».isLeast_half_weightedNormSq_plssUpdate`,
  `Papers.«arxiv-2407.00746».eq_plssUpdate_iff_half_weightedNormSq_eq`,
  `Papers.«arxiv-2407.00746».isLeast_half_weightedNormSq_plssUpdate_of_posDef_fullRank`,
  `Papers.«arxiv-2407.00746».isLeast_matrixWeightedNorm_plssUpdate`,
  `Papers.«arxiv-2407.00746».eq_plssUpdate_iff_matrixWeightedNorm_eq`,
  `Papers.«arxiv-2407.00746».isLeast_half_matrixWeightedNorm_sq_plssUpdate`,
  `Papers.«arxiv-2407.00746».isLeast_half_norm_sq_plssUpdate_one`,
  `Papers.«arxiv-2407.00746».plssSaddle_fullRank_AS_singular_counterexample`,
  `Papers.«arxiv-2407.00746».plss_foundations_fin_two_witness`.

## Source correspondence

- `article.tex` (`arXiv:2407.00746v1`):
  - Section 1 (`article.tex:118`, Sketch-and-Project) & Section 1.1 (Notation): `residual`,
    `weightedNormSq`, `weightedNorm`, `weightedNorm_eq_matrixWeightedNorm`, `weightedNorm_one`,
    `isLeast_matrixWeightedNorm_plssUpdate`, `eq_plssUpdate_iff_matrixWeightedNorm_eq`.
  - Section 1.2 (`\label{sec:sketching}`, `\label{eq:sketchp}`, `\label{eq:sketchx}`,
    `\label{eq:sketchpr}`): `sketchedSystem_iff_residual`, `sketchedResidual_plssUpdate`.
  - Section 2 & 2.1 (`\label{sec:plss}`, `\label{eq:xsaddle}`, `\label{eq:saddle}`,
    `\label{subsec:updateForm}`, `\label{eq:pLong}`): `plssSaddleMatrix`, `plssUpdate`,
    `plssIterate`, `isUnit_plssSaddleMatrix`, `plssSaddle_mulVec_iff`,
    `existsUnique_plssSaddle_mulVec`, `plssSaddle_primal_eq_plssUpdate`,
    `isUnit_schur_of_posDef_fullRank`, `plssSaddle_indefinite_singular_counterexample`.
  - Section 2 & 2.2 (`\label{eq:sketch}`, `\label{sec:finite}`): `isUnit_schur_of_square`,
    `plssUpdate_eq_inv_mulVec_of_square`, `plssIterate_eq_inv_mulVec_of_square`,
    `mulVec_plssIterate_eq_of_square`, `mulVec_plssIterate_eq_of_injective_transpose`,
    `plssUpdate_eq_sub_of_injective_sketchMul`, `plssIterate_eq_of_injective_sketchMul`,
    `mulVec_plssIterate_eq_of_injective_sketchMul`, `mulVec_plssIterate_eq_of_card_eq_min`.
  - Section 2.4 (`\label{sec:orth}`, `\label{eq:orthW}`): `dotProduct_plssUpdate_orthog`,
    `prefixCols`, `dotProduct_plssUpdate_prefixCols_orthog`,
    `plssUpdate_self_weighted_ne_zero_counterexample`.
  - Section 2.5 (`\label{eq:orth}`): `sketchedResidual_plssIterate`.
  - Figure 1 (`\label{fig:quad}`), Section 3 (`\label{sec:method}`), Section 3.1
    (`\label{sec:spd}`, `\label{eq:consls}`), and Section 3.3 (`\label{sec:symindef}`):
    `plssSaddle_stationary_on_ker`, `half_weightedNormSq_eq_add_of_plssSaddle`,
    `isLeast_half_weightedNormSq_of_plssSaddle_iff`,
    `isLeast_half_weightedNormSq_of_plssSaddle_of_posSemidef`,
    `not_bddBelow_half_weightedNormSq_of_neg_on_ker`,
    `isLeast_half_weightedNormSq_plssUpdate`, `eq_plssUpdate_iff_half_weightedNormSq_eq`,
    `isLeast_half_weightedNormSq_plssUpdate_of_posDef_fullRank`,
    `isLeast_half_matrixWeightedNorm_sq_plssUpdate`,
    `isLeast_half_norm_sq_plssUpdate_one`,
    `plssSaddle_fullRank_AS_singular_counterexample`,
    `plss_foundations_fin_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00746

open Matrix
open scoped InnerProductSpace

/-! ### 1. Core PLSS Definitions -/

section CoreDefs

variable {m n k : Type*}

/-- Residual vector `r = b - A *ᵥ x` for the linear system `A *ᵥ x = b`. -/
def residual [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : m → ℝ :=
  b - A *ᵥ x

/-- Definitional formula for `residual`. -/
theorem residual_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    residual A b x = b - A *ᵥ x := rfl

@[simp]
theorem residual_zero [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    residual A b 0 = b := by simp [residual_def]

@[simp]
theorem residual_zero_matrix [Fintype n] (b : m → ℝ) (x : n → ℝ) :
    residual (0 : Matrix m n ℝ) b x = b := by simp [residual_def]

/-- Characterization of zero residual: `residual A b x = 0` iff `A *ᵥ x = b`. -/
theorem residual_eq_zero_iff [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    residual A b x = 0 ↔ A *ᵥ x = b := by rw [residual_def, sub_eq_zero, eq_comm]

/-- Additive update formula for residuals: `residual A b (x + p) = residual A b x - A *ᵥ p`. -/
theorem residual_add_update [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x p : n → ℝ) :
    residual A b (x + p) = residual A b x - A *ᵥ p := by
  rw [residual_def, residual_def, Matrix.mulVec_add, sub_add_eq_sub_sub]

/-- Quadratic form `p ⬝ᵥ (B *ᵥ p)` defining the squared `B`-weighted norm when `B` is positive
semidefinite. -/
def weightedNormSq [Fintype n] (B : Matrix n n ℝ) (p : n → ℝ) : ℝ := p ⬝ᵥ (B *ᵥ p)

/-- Definitional formula for `weightedNormSq`. -/
theorem weightedNormSq_def [Fintype n] (B : Matrix n n ℝ) (p : n → ℝ) :
    weightedNormSq B p = p ⬝ᵥ (B *ᵥ p) := rfl

@[simp]
theorem weightedNormSq_zero [Fintype n] (B : Matrix n n ℝ) :
    weightedNormSq B 0 = 0 := by simp [weightedNormSq_def]

/-- Scaling law for `weightedNormSq`: `weightedNormSq B (a • p) = a ^ 2 * weightedNormSq B p`. -/
theorem weightedNormSq_smul [Fintype n] (B : Matrix n n ℝ) (a : ℝ) (p : n → ℝ) :
    weightedNormSq B (a • p) = a ^ 2 * weightedNormSq B p := by
  rw [weightedNormSq_def, weightedNormSq_def, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Nonnegativity of `weightedNormSq B p` for positive semidefinite `B`. -/
theorem weightedNormSq_nonneg_of_posSemidef [Fintype n] {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (p : n → ℝ) : 0 ≤ weightedNormSq B p := by
  simpa [weightedNormSq_def] using hB.dotProduct_mulVec_nonneg p

/-- Strict positivity of `weightedNormSq B p` for positive definite `B` and nonzero `p`. -/
theorem weightedNormSq_pos_of_posDef [Fintype n] {B : Matrix n n ℝ} (hB : B.PosDef) {p : n → ℝ}
    (hp : p ≠ 0) : 0 < weightedNormSq B p := by
  simpa [weightedNormSq_def] using hB.dotProduct_mulVec_pos hp

/-- Weighted seminorm / norm `‖p‖_B = √(p ⬝ᵥ (B *ᵥ p))`. -/
noncomputable def weightedNorm [Fintype n] (B : Matrix n n ℝ) (p : n → ℝ) : ℝ :=
  Real.sqrt (weightedNormSq B p)

/-- Definitional formula for `weightedNorm`. -/
theorem weightedNorm_def [Fintype n] (B : Matrix n n ℝ) (p : n → ℝ) :
    weightedNorm B p = Real.sqrt (weightedNormSq B p) := rfl

@[simp]
theorem weightedNorm_zero [Fintype n] (B : Matrix n n ℝ) :
    weightedNorm B 0 = 0 := by simp [weightedNorm_def]

/-- Nonnegativity of `weightedNorm B p`. -/
theorem weightedNorm_nonneg [Fintype n] (B : Matrix n n ℝ) (p : n → ℝ) :
    0 ≤ weightedNorm B p := Real.sqrt_nonneg _

/-- Squaring `weightedNorm B p` recovers `weightedNormSq B p` when `B` is positive semidefinite. -/
theorem weightedNorm_sq_of_posSemidef [Fintype n] {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (p : n → ℝ) : weightedNorm B p ^ 2 = weightedNormSq B p := by
  rw [weightedNorm_def, Real.sq_sqrt (weightedNormSq_nonneg_of_posSemidef hB p)]

/-- Exact agreement between `weightedNorm B p` on `n → ℝ` and the canonical `Matrix.weightedNorm`
on `EuclideanSpace ℝ n`. -/
theorem weightedNorm_eq_matrixWeightedNorm [Fintype n] [DecidableEq n] (B : Matrix n n ℝ)
    (p : n → ℝ) : weightedNorm B p = B.weightedNorm (WithLp.toLp 2 p) := by
  rw [weightedNorm_def, Matrix.weightedNorm_def, weightedNormSq_def, PiLp.inner_apply]
  congr 1
  simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

/-- For the identity matrix `B = 1`, `weightedNorm 1 p` coincides with the standard Euclidean
`2`-norm `‖WithLp.toLp 2 p‖`. -/
@[simp]
theorem weightedNorm_one [Fintype n] [DecidableEq n] (p : n → ℝ) :
    weightedNorm (1 : Matrix n n ℝ) p = ‖WithLp.toLp 2 p‖ := by
  rw [weightedNorm_eq_matrixWeightedNorm, Matrix.weightedNorm_one]

/-- The `2 × 2` block saddle-point matrix `fromBlocks B (Aᵀ * S) (Sᵀ * A) 0` of PLSS. -/
def plssSaddleMatrix [Fintype m] (B : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) :
    Matrix (n ⊕ k) (n ⊕ k) ℝ := Matrix.fromBlocks B (Aᵀ * S) (Sᵀ * A) 0

/-- Definitional formula for `plssSaddleMatrix`. -/
theorem plssSaddleMatrix_def [Fintype m] (B : Matrix n n ℝ) (A : Matrix m n ℝ)
    (S : Matrix m k ℝ) : plssSaddleMatrix B A S = Matrix.fromBlocks B (Aᵀ * S) (Sᵀ * A) 0 := rfl

/-- Explicit PLSS update step `p = (W * Aᵀ * S * (Sᵀ * A * W * Aᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r)`, defined
via `Matrix.weightedMinNormSol`. -/
noncomputable def plssUpdate [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) (r : m → ℝ) : n → ℝ :=
  Matrix.weightedMinNormSol W (Sᵀ * A) (Sᵀ *ᵥ r)

/-- Definitional formula for `plssUpdate` in terms of `Matrix.weightedMinNormSol`. -/
theorem plssUpdate_def [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) (r : m → ℝ) :
    plssUpdate W A S r = Matrix.weightedMinNormSol W (Sᵀ * A) (Sᵀ *ᵥ r) := rfl

/-- Expanded matrix-vector formula for `plssUpdate`:
`plssUpdate W A S r = (W * Aᵀ * S * (Sᵀ * A * W * Aᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r)`. -/
theorem plssUpdate_eq [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) (r : m → ℝ) :
    plssUpdate W A S r = (W * Aᵀ * S * (Sᵀ * A * W * Aᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r) := by
  rw [plssUpdate_def, Matrix.weightedMinNormSol_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

@[simp]
theorem plssUpdate_zero [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) : plssUpdate W A S 0 = 0 := by
  rw [plssUpdate_def, Matrix.mulVec_zero, Matrix.weightedMinNormSol_zero]

@[simp]
theorem plssUpdate_add [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) (r₁ r₂ : m → ℝ) :
    plssUpdate W A S (r₁ + r₂) = plssUpdate W A S r₁ + plssUpdate W A S r₂ := by
  rw [plssUpdate_def, Matrix.mulVec_add, Matrix.weightedMinNormSol_add, ← plssUpdate_def,
    ← plssUpdate_def]

@[simp]
theorem plssUpdate_smul [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) (a : ℝ) (r : m → ℝ) :
    plssUpdate W A S (a • r) = a • plssUpdate W A S r := by
  rw [plssUpdate_def, Matrix.mulVec_smul, Matrix.weightedMinNormSol_smul, ← plssUpdate_def]

/-- Single PLSS iterate `x_new = x + plssUpdate W A S (residual A b x)`. -/
noncomputable def plssIterate [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) (b : m → ℝ) (x : n → ℝ) : n → ℝ :=
  x + plssUpdate W A S (residual A b x)

/-- Definitional formula for `plssIterate`. -/
theorem plssIterate_def [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
    (W : Matrix n n ℝ) (A : Matrix m n ℝ) (S : Matrix m k ℝ) (b : m → ℝ) (x : n → ℝ) :
    plssIterate W A S b x = x + plssUpdate W A S (residual A b x) := rfl

end CoreDefs

/-! ### 2. Sketched Equation Equivalence and Residual Orthogonality -/

section SketchEquivalence

variable {m n k : Type*} [Fintype m] [Fintype n]

/-- Equivalence between the sketched next-iterate equation `Sᵀ *ᵥ (A *ᵥ (x + p)) = Sᵀ *ᵥ b` and
the sketched residual update equation `(Sᵀ * A) *ᵥ p = Sᵀ *ᵥ residual A b x`. -/
theorem sketchedSystem_iff_residual (A : Matrix m n ℝ) (S : Matrix m k ℝ) (b : m → ℝ)
    (x p : n → ℝ) :
    Sᵀ *ᵥ (A *ᵥ (x + p)) = Sᵀ *ᵥ b ↔ (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ residual A b x := by
  rw [residual_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_comm ((Sᵀ * A) *ᵥ x), eq_sub_iff_add_eq]

private lemma schur_eq_gram (W : Matrix n n ℝ) (A : Matrix m n ℝ)
    (S : Matrix m k ℝ) :
    (Sᵀ * A) * W * (Sᵀ * A)ᵀ = Sᵀ * A * W * Aᵀ * S := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Under invertibility of the Schur complement `Sᵀ * A * W * Aᵀ * S`, the PLSS update satisfies
the sketched residual equation `(Sᵀ * A) *ᵥ plssUpdate W A S r = Sᵀ *ᵥ r`. -/
theorem sketchedResidual_plssUpdate [Fintype k] [DecidableEq k] {W : Matrix n n ℝ}
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S)) (r : m → ℝ) :
    (Sᵀ * A) *ᵥ plssUpdate W A S r = Sᵀ *ᵥ r := by
  rw [plssUpdate_def]
  exact Matrix.mulVec_weightedMinNormSol (by rwa [schur_eq_gram]) (Sᵀ *ᵥ r)

/-- Under invertibility of `Sᵀ * A * W * Aᵀ * S`, the updated residual is orthogonal to the
columns of `S`: `Sᵀ *ᵥ residual A b (plssIterate W A S b x) = 0`. -/
theorem sketchedResidual_plssIterate [Fintype k] [DecidableEq k] {W : Matrix n n ℝ}
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S))
    (b : m → ℝ) (x : n → ℝ) :
    Sᵀ *ᵥ residual A b (plssIterate W A S b x) = 0 := by
  rw [plssIterate_def, residual_add_update, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    sketchedResidual_plssUpdate hSchur, sub_self]

end SketchEquivalence

/-! ### 3. General (Possibly Indefinite) Saddle-Point System -/

section SaddlePoint

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- For any invertible `B : Matrix n n ℝ` (not necessarily positive definite or symmetric) and
any `A`, `S` with invertible Schur complement `Sᵀ * A * B⁻¹ * Aᵀ * S`, the PLSS saddle-point
matrix `plssSaddleMatrix B A S` is invertible. -/
theorem isUnit_plssSaddleMatrix {B : Matrix n n ℝ} (hB : IsUnit B) {A : Matrix m n ℝ}
    {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S)) :
    IsUnit (plssSaddleMatrix B A S) := by
  let : Invertible B := hB.invertible
  rw [plssSaddleMatrix_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv, zero_sub]
  have hmul : (Sᵀ * A) * B⁻¹ * (Aᵀ * S) = Sᵀ * A * B⁻¹ * Aᵀ * S := by
    simp only [Matrix.mul_assoc]
  rw [hmul]
  exact hSchur.neg

/-- Exact closed-form solution of the PLSS saddle-point system
`plssSaddleMatrix B A S *ᵥ Sum.elim p z = Sum.elim 0 (Sᵀ *ᵥ r)` for any invertible `B` and
invertible Schur complement `Sᵀ * A * B⁻¹ * Aᵀ * S`. -/
theorem plssSaddle_mulVec_iff {B : Matrix n n ℝ} (hB : IsUnit B) {A : Matrix m n ℝ}
    {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S)) (r : m → ℝ) (p : n → ℝ)
    (z : k → ℝ) :
    plssSaddleMatrix B A S *ᵥ Sum.elim p z = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r) ↔
      p = plssUpdate B⁻¹ A S r ∧ z = -(Sᵀ * A * B⁻¹ * Aᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ r) := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hS_det : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hSchur
  have hblock :
      plssSaddleMatrix B A S *ᵥ Sum.elim p z = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r) ↔
        B *ᵥ p + (Aᵀ * S) *ᵥ z = 0 ∧ (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r := by
    rw [plssSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero]
    exact ⟨fun h ↦ ⟨congrArg (fun f ↦ f ∘ Sum.inl) h, congrArg (fun f ↦ f ∘ Sum.inr) h⟩,
      fun ⟨h₁, h₂⟩ ↦ by ext (i | j) <;> simp [h₁, h₂]⟩
  have hfirst : B *ᵥ p + (Aᵀ * S) *ᵥ z = 0 ↔ p = -(B⁻¹ * Aᵀ * S) *ᵥ z := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congrArg (B⁻¹ *ᵥ ·) h
      rw [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc] at hmul
      rw [Matrix.neg_mulVec]
      exact eq_neg_of_add_eq_zero_left hmul
    · rw [h, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        show B * (B⁻¹ * Aᵀ * S) = (B * B⁻¹) * (Aᵀ * S) by simp only [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ hB_det, Matrix.one_mul, neg_add_cancel]
  have hsecond (hp : p = -(B⁻¹ * Aᵀ * S) *ᵥ z) :
      (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r ↔ z = -(Sᵀ * A * B⁻¹ * Aᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ r) := by
    rw [hp, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      show (Sᵀ * A) * (B⁻¹ * Aᵀ * S) = Sᵀ * A * B⁻¹ * Aᵀ * S by simp only [Matrix.mul_assoc],
      neg_eq_iff_eq_neg]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congrArg ((Sᵀ * A * B⁻¹ * Aᵀ * S)⁻¹ *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec,
        Matrix.mulVec_neg, ← Matrix.neg_mulVec] at hmul
      exact hmul
    · rw [h, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mulVec]
  rw [hblock, hfirst]
  refine ⟨fun ⟨hp, hc⟩ ↦ ?_, fun ⟨hp, hz⟩ ↦ ?_⟩
  · have hz : z = -(Sᵀ * A * B⁻¹ * Aᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ r) := (hsecond hp).mp hc
    refine ⟨?_, hz⟩
    rw [hp, hz, plssUpdate_eq, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · have hp' : p = -(B⁻¹ * Aᵀ * S) *ᵥ z := by
      rw [hp, hz, plssUpdate_eq, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact ⟨hp', (hsecond hp').mpr hz⟩

/-- Existence and uniqueness of the solution `u : n ⊕ k → ℝ` to the PLSS saddle-point system
`plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r)`. -/
theorem existsUnique_plssSaddle_mulVec {B : Matrix n n ℝ} (hB : IsUnit B) {A : Matrix m n ℝ}
    {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S)) (r : m → ℝ) :
    ∃! u : n ⊕ k → ℝ, plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r) := by
  let p₀ := plssUpdate B⁻¹ A S r
  let z₀ := -(Sᵀ * A * B⁻¹ * Aᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ r)
  refine ⟨Sum.elim p₀ z₀, (plssSaddle_mulVec_iff hB hSchur r p₀ z₀).mpr ⟨rfl, rfl⟩, fun u hu ↦ ?_⟩
  have hsum : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := Sum.elim_comp_inl_inr u
  rw [← hsum] at hu
  obtain ⟨hp, hz⟩ := (plssSaddle_mulVec_iff hB hSchur r (u ∘ Sum.inl) (u ∘ Sum.inr)).mp hu
  rw [← hsum, hp, hz]

/-- The primal component `u ∘ Sum.inl` of any solution `u` to the PLSS saddle-point system equals
`plssUpdate B⁻¹ A S r`. -/
theorem plssSaddle_primal_eq_plssUpdate {B : Matrix n n ℝ} (hB : IsUnit B) {A : Matrix m n ℝ}
    {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S)) {r : m → ℝ} {u : n ⊕ k → ℝ}
    (hu : plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r)) :
    u ∘ Sum.inl = plssUpdate B⁻¹ A S r := by
  have hsum : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := Sum.elim_comp_inl_inr u
  rw [← hsum] at hu
  exact ((plssSaddle_mulVec_iff hB hSchur r (u ∘ Sum.inl) (u ∘ Sum.inr)).mp hu).1

/-- When `B` is symmetric positive definite and `Aᵀ * S` has full column rank (injective
`mulVec`), the Schur complement `Sᵀ * A * B⁻¹ * Aᵀ * S` is invertible. -/
theorem isUnit_schur_of_posDef_fullRank {B : Matrix n n ℝ} (hB : B.PosDef) {A : Matrix m n ℝ}
    {S : Matrix m k ℝ} (hAS : Function.Injective (Aᵀ * S).mulVec) :
    IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S) := by
  have hBinv : B⁻¹.PosDef := hB.inv
  have hpd : (Sᵀ * A * B⁻¹ * Aᵀ * S).PosDef := by
    have hEq : (Aᵀ * S)ᴴ * B⁻¹ * (Aᵀ * S) = Sᵀ * A * B⁻¹ * Aᵀ * S := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← hEq]
    exact hBinv.conjTranspose_mul_mul_same hAS
  exact hpd.isUnit

/-- Counterexample for symmetric indefinite `B`: on `Fin 2` with `B = diagonal ![1, -1]`, `A = 1`,
full-column-rank sketch `S = Matrix.of ![![1], ![1]]`, `b = ![1, 0]`, and `x₀ = 0` with nonzero
residual `r₀ = residual A b x₀`, `Aᵀ * S` has injective `mulVec`, yet the Schur complement
`Sᵀ * A * B⁻¹ * Aᵀ * S` vanishes, `plssSaddleMatrix B A S` is singular, the saddle-point system
has no solution (hence no unique solution) for `r₀`, and has non-unique solutions for `r = 0`. -/
theorem plssSaddle_indefinite_singular_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let b : Fin 2 → ℝ := ![1, 0]
    let x₀ : Fin 2 → ℝ := 0
    let r₀ := residual A b x₀
    B.IsSymm ∧ IsUnit B ∧ ¬ B.PosSemidef ∧ Function.Injective (Aᵀ * S).mulVec ∧
      r₀ ≠ 0 ∧ Sᵀ * A * B⁻¹ * Aᵀ * S = 0 ∧ ¬ IsUnit (plssSaddleMatrix B A S) ∧
      ¬ (∃ u : Fin 2 ⊕ Fin 1 → ℝ,
        plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ r₀)) ∧
      ¬ (∃! u : Fin 2 ⊕ Fin 1 → ℝ,
        plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ r₀)) ∧
      ¬ (∃! u : Fin 2 ⊕ Fin 1 → ℝ,
        plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ (0 : Fin 2 → ℝ))) := by
  intro B A S b x₀ r₀
  have hB_symm : B.IsSymm := Matrix.isSymm_diagonal _
  have hBB : B * B = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB_unit : IsUnit B := ⟨⟨B, B, hBB, hBB⟩, rfl⟩
  have hB_not_psd : ¬ B.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    norm_num [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
  have hAS_inj : Function.Injective (Aᵀ * S).mulVec := fun v w hvw ↦ by
    ext i; fin_cases i; simpa [A, S, Matrix.mulVec, dotProduct] using congrFun hvw 0
  have hr₀_ne : r₀ ≠ 0 := fun h ↦ by simpa [r₀, x₀, b] using congrFun h 0
  have hSchur_zero : Sᵀ * A * B⁻¹ * Aᵀ * S = 0 := by
    rw [Matrix.inv_eq_right_inv hBB]; ext i j; fin_cases i; fin_cases j
    simp [B, A, S, Matrix.mul_apply, Fin.sum_univ_two]
  let u₀ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, -1] ![-1]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simpa [u₀] using congrFun h (Sum.inl 0)
  have hu₀_ker : plssSaddleMatrix B A S *ᵥ u₀ = 0 := by
    rw [plssSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    ext (i | j)
    · fin_cases i <;> simp [B, A, S, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j; simp [A, S, u₀]
  have hSaddle_not_unit : ¬ IsUnit (plssSaddleMatrix B A S) := fun hunit ↦ by
    have hdet : IsUnit (plssSaddleMatrix B A S).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hmul := congrArg ((plssSaddleMatrix B A S)⁻¹ *ᵥ ·) hu₀_ker
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hu₀_ne hmul
  have hSaddle_symm : (plssSaddleMatrix B A S)ᵀ = plssSaddleMatrix B A S := by
    simp only [plssSaddleMatrix_def, Matrix.fromBlocks_transpose, hB_symm.eq, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_zero]
  have hno_sol : ¬ ∃ u : Fin 2 ⊕ Fin 1 → ℝ,
      plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ r₀) := by
    rintro ⟨u, hu⟩
    have hdot := congrArg (u₀ ⬝ᵥ ·) hu
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSaddle_symm, hu₀_ker,
      zero_dotProduct] at hdot
    norm_num [u₀, S, r₀, x₀, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hdot
  have hnot_unique_zero : ¬ ∃! u : Fin 2 ⊕ Fin 1 → ℝ,
      plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ (0 : Fin 2 → ℝ)) := by
    rintro ⟨u, -, huniq⟩
    have hrhs : Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ (0 : Fin 2 → ℝ)) = 0 := by ext (i | j) <;> simp
    rw [hrhs] at huniq
    exact hu₀_ne ((huniq u₀ hu₀_ker).trans (huniq 0 (Matrix.mulVec_zero _)).symm)
  exact ⟨hB_symm, hB_unit, hB_not_psd, hAS_inj, hr₀_ne, hSchur_zero, hSaddle_not_unit, hno_sol,
    fun ⟨u, hu, _⟩ ↦ hno_sol ⟨u, hu⟩, hnot_unique_zero⟩

end SaddlePoint

/-! ### 4. Finite Termination -/

section FiniteTermination

variable {m n k : Type*} [Fintype m] [Fintype n]

/-- When `A`, `S`, and `W` are square invertible `n × n` matrices, the Schur complement
`Sᵀ * A * W * Aᵀ * S` is invertible. -/
theorem isUnit_schur_of_square [DecidableEq n] {W A S : Matrix n n ℝ}
    (hW : IsUnit W) (hA : IsUnit A) (hS : IsUnit S) : IsUnit (Sᵀ * A * W * Aᵀ * S) := by
  have hSt : IsUnit Sᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hS)
  have hAt : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hA)
  exact (((hSt.mul hA).mul hW).mul hAt).mul hS

/-- Finite termination step for nonsingular square systems: when `A`, `S`, and `W` are invertible
`n × n` matrices, the PLSS update recovers the exact Newton correction `A⁻¹ *ᵥ r`. -/
theorem plssUpdate_eq_inv_mulVec_of_square [DecidableEq n] {W A S : Matrix n n ℝ}
    (hW : IsUnit W) (hA : IsUnit A) (hS : IsUnit S) (r : n → ℝ) :
    plssUpdate W A S r = A⁻¹ *ᵥ r := by
  have hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S) := isUnit_schur_of_square hW hA hS
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hSt_det : IsUnit Sᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hEq := sketchedResidual_plssUpdate hSchur r
  have hmul := congrArg ((A⁻¹ * Sᵀ⁻¹) *ᵥ ·) hEq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show A⁻¹ * Sᵀ⁻¹ * (Sᵀ * A) = A⁻¹ * (Sᵀ⁻¹ * Sᵀ) * A by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hSt_det, Matrix.mul_one, Matrix.nonsing_inv_mul _ hA_det,
    Matrix.one_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSt_det, Matrix.mul_one] at hmul
  exact hmul

/-- Finite termination iterate formula for nonsingular square systems: when `A`, `S`, and `W` are
invertible `n × n` matrices, `plssIterate W A S b x = A⁻¹ *ᵥ b`. -/
theorem plssIterate_eq_inv_mulVec_of_square [DecidableEq n] {W A S : Matrix n n ℝ}
    (hW : IsUnit W) (hA : IsUnit A) (hS : IsUnit S) (b x : n → ℝ) :
    plssIterate W A S b x = A⁻¹ *ᵥ b := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [plssIterate_def, plssUpdate_eq_inv_mulVec_of_square hW hA hS, residual_def,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec,
    add_sub_cancel]

/-- When `A`, `S`, and `W` are invertible `n × n` matrices, `plssIterate W A S b x` solves
`A *ᵥ x' = b` exactly in a single step. -/
theorem mulVec_plssIterate_eq_of_square [DecidableEq n] {W A S : Matrix n n ℝ}
    (hW : IsUnit W) (hA : IsUnit A) (hS : IsUnit S) (b x : n → ℝ) :
    A *ᵥ plssIterate W A S b x = b := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [plssIterate_eq_inv_mulVec_of_square hW hA hS, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]

/-- General finite termination for rectangular systems: whenever `Sᵀ.mulVec` is injective and
`Sᵀ * A * W * Aᵀ * S` is invertible, `plssIterate W A S b x` satisfies `A *ᵥ x' = b`. -/
theorem mulVec_plssIterate_eq_of_injective_transpose [Fintype k] [DecidableEq k]
    {W : Matrix n n ℝ} {A : Matrix m n ℝ} {S : Matrix m k ℝ}
    (hS : Function.Injective Sᵀ.mulVec) (hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S))
    (b : m → ℝ) (x : n → ℝ) :
    A *ᵥ plssIterate W A S b x = b := by
  have hres : Sᵀ *ᵥ residual A b (plssIterate W A S b x) = Sᵀ *ᵥ 0 := by
    rw [sketchedResidual_plssIterate hSchur, Matrix.mulVec_zero]
  exact (residual_eq_zero_iff A b _).mp (hS hres)

private lemma injective_transpose_mulVec_of_card_eq {p : Type*} [Fintype p] [Fintype k]
    {M : Matrix p k ℝ} (hcard : Fintype.card k = Fintype.card p)
    (hinj : Function.Injective M.mulVec) :
    Function.Injective Mᵀ.mulVec := by
  have hfinrank : Module.finrank ℝ (k → ℝ) = Module.finrank ℝ (p → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, hcard]
  have hsurj : Function.Surjective M.mulVec :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank (f := M.mulVecLin)).mp hinj
  intro u₁ u₂ hu
  have hdiff : Mᵀ *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
  obtain ⟨v, hv⟩ := hsurj (u₁ - u₂)
  have hdot : (u₁ - u₂) ⬝ᵥ (u₁ - u₂) = 0 := by
    rw [← hv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv, hdiff, zero_dotProduct]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

/-- For a consistent rectangular system with `A *ᵥ xStar = b`, if `(Sᵀ * A).mulVec` is injective
and `Sᵀ * A * W * Aᵀ * S` is invertible, `plssUpdate` equals the exact correction `xStar - x`. -/
theorem plssUpdate_eq_sub_of_injective_sketchMul [Fintype k] [DecidableEq k]
    {W : Matrix n n ℝ} {A : Matrix m n ℝ} {S : Matrix m k ℝ} {b : m → ℝ} {xStar : n → ℝ}
    (hxStar : A *ᵥ xStar = b) (hSA : Function.Injective (Sᵀ * A).mulVec)
    (hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S)) (x : n → ℝ) :
    plssUpdate W A S (residual A b x) = xStar - x := by
  apply hSA
  rw [sketchedResidual_plssUpdate hSchur, residual_def, ← hxStar, ← Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]

/-- For a consistent rectangular system with `A *ᵥ xStar = b`, if `(Sᵀ * A).mulVec` is injective
and `Sᵀ * A * W * Aᵀ * S` is invertible, `plssIterate W A S b x` recovers `xStar`. -/
theorem plssIterate_eq_of_injective_sketchMul [Fintype k] [DecidableEq k]
    {W : Matrix n n ℝ} {A : Matrix m n ℝ} {S : Matrix m k ℝ} {b : m → ℝ} {xStar : n → ℝ}
    (hxStar : A *ᵥ xStar = b) (hSA : Function.Injective (Sᵀ * A).mulVec)
    (hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S)) (x : n → ℝ) :
    plssIterate W A S b x = xStar := by
  rw [plssIterate_def, plssUpdate_eq_sub_of_injective_sketchMul hxStar hSA hSchur, add_sub_cancel]

/-- For a consistent rectangular system `∃ xStar, A *ᵥ xStar = b`, if `(Sᵀ * A).mulVec` is
injective and `Sᵀ * A * W * Aᵀ * S` is invertible, `plssIterate W A S b x` solves `A *ᵥ x' = b`. -/
theorem mulVec_plssIterate_eq_of_injective_sketchMul [Fintype k] [DecidableEq k]
    {W : Matrix n n ℝ} {A : Matrix m n ℝ} {S : Matrix m k ℝ} {b : m → ℝ}
    (hb : ∃ xStar : n → ℝ, A *ᵥ xStar = b) (hSA : Function.Injective (Sᵀ * A).mulVec)
    (hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S)) (x : n → ℝ) :
    A *ᵥ plssIterate W A S b x = b := by
  rcases hb with ⟨xStar, hxStar⟩
  rw [plssIterate_eq_of_injective_sketchMul hxStar hSA hSchur, hxStar]

/-- Finite termination at `Fintype.card k = min (Fintype.card m) (Fintype.card n)` for consistent
rectangular systems when `Sᵀ * A * W * Aᵀ * S` is invertible and either `S.mulVec` (when `m ≤ n`)
or `(Aᵀ * S).mulVec` (when `n ≤ m`) is injective. -/
theorem mulVec_plssIterate_eq_of_card_eq_min [Fintype k] [DecidableEq k]
    {W : Matrix n n ℝ} {A : Matrix m n ℝ} {S : Matrix m k ℝ} {b : m → ℝ}
    (hb : ∃ xStar : n → ℝ, A *ᵥ xStar = b)
    (hcard : Fintype.card k = min (Fintype.card m) (Fintype.card n))
    (hSchur : IsUnit (Sᵀ * A * W * Aᵀ * S))
    (hrank : (Fintype.card m ≤ Fintype.card n ∧ Function.Injective S.mulVec) ∨
      (Fintype.card n ≤ Fintype.card m ∧ Function.Injective (Aᵀ * S).mulVec))
    (x : n → ℝ) :
    A *ᵥ plssIterate W A S b x = b := by
  rcases hrank with ⟨hm, hSinj⟩ | ⟨hn, hASinj⟩
  · exact mulVec_plssIterate_eq_of_injective_transpose
      (injective_transpose_mulVec_of_card_eq (hcard.trans (min_eq_left hm)) hSinj) hSchur b x
  · have hSA : Function.Injective (Sᵀ * A).mulVec := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        injective_transpose_mulVec_of_card_eq (hcard.trans (min_eq_right hn)) hASinj
    exact mulVec_plssIterate_eq_of_injective_sketchMul hb hSA hSchur x

end FiniteTermination

/-! ### 5. Weighted Orthogonality of Updates -/

section PrefixCols

variable {m : Type*}

/-- Prefix submatrix consisting of the first `i` columns of `S : Matrix m (Fin k) ℝ`
(`i ≤ k`). -/
def prefixCols {k : ℕ} (S : Matrix m (Fin k) ℝ) (i : ℕ) (hi : i ≤ k) : Matrix m (Fin i) ℝ :=
  Matrix.of fun r c ↦ S r ⟨c.1, lt_of_lt_of_le c.2 hi⟩

/-- Definitional formula for `prefixCols`. -/
theorem prefixCols_def {k : ℕ} (S : Matrix m (Fin k) ℝ) (i : ℕ) (hi : i ≤ k) :
    prefixCols S i hi = Matrix.of fun r c ↦ S r ⟨c.1, lt_of_lt_of_le c.2 hi⟩ := rfl

@[simp]
theorem prefixCols_apply {k : ℕ} (S : Matrix m (Fin k) ℝ) (i : ℕ) (hi : i ≤ k) (r : m)
    (c : Fin i) :
    prefixCols S i hi r c = S r ⟨c.1, lt_of_lt_of_le c.2 hi⟩ := rfl

end PrefixCols

section OrthogonalUpdates

variable {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]

/-- **Weighted orthogonality of PLSS updates.** If `B` is symmetric invertible, `S_i = S_j * E`,
the Schur complement for `S_j` is invertible, `S_jᵀ *ᵥ r_prev = δ • e_last`, and
`Eᵀ *ᵥ e_last = 0`, then `plssUpdate B⁻¹ A S_i r_i` and `plssUpdate B⁻¹ A S_j r_prev` are
`B`-orthogonal. -/
theorem dotProduct_plssUpdate_orthog [Fintype k₁] [Fintype k₂] [DecidableEq n] [DecidableEq k₁]
    [DecidableEq k₂] {B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB : IsUnit B)
    {A : Matrix m n ℝ} {S_i : Matrix m k₁ ℝ} {S_j : Matrix m k₂ ℝ} {E : Matrix k₂ k₁ ℝ}
    (hS : S_i = S_j * E) (hSchur_j : IsUnit (S_jᵀ * A * B⁻¹ * Aᵀ * S_j))
    (r_i r_prev : m → ℝ) {δ : ℝ} {e_last : k₂ → ℝ}
    (hr : S_jᵀ *ᵥ r_prev = δ • e_last) (hE : Eᵀ *ᵥ e_last = 0) :
    plssUpdate B⁻¹ A S_i r_i ⬝ᵥ (B *ᵥ plssUpdate B⁻¹ A S_j r_prev) = 0 := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  let u_i : k₁ → ℝ := (S_iᵀ * A * B⁻¹ * Aᵀ * S_i)⁻¹ *ᵥ (S_iᵀ *ᵥ r_i)
  have hpi : plssUpdate B⁻¹ A S_i r_i = (B⁻¹ * Aᵀ * S_i) *ᵥ u_i := by
    rw [plssUpdate_eq, ← Matrix.mulVec_mulVec]
  rw [hpi, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_symm.eq,
    Matrix.mulVec_mulVec,
    show B * (B⁻¹ * Aᵀ * S_i) = (B * B⁻¹) * (Aᵀ * S_i) by simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv _ hB_det, Matrix.one_mul, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
    Matrix.transpose_mul, Matrix.mul_assoc Eᵀ S_jᵀ A, ← Matrix.mulVec_mulVec,
    sketchedResidual_plssUpdate hSchur_j r_prev, hr, Matrix.mulVec_smul, hE, smul_zero,
    zero_dotProduct]

/-- Specialization of `dotProduct_plssUpdate_orthog` to nested prefix sketches `prefixCols S i`
and `prefixCols S j` with strict inequality `i < j ≤ k`. -/
theorem dotProduct_plssUpdate_prefixCols_orthog [DecidableEq n] {k i j : ℕ}
    (hij : i < j) (hj : j ≤ k) {B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB : IsUnit B)
    {A : Matrix m n ℝ} (S : Matrix m (Fin k) ℝ)
    (hSchur_j : IsUnit ((prefixCols S j hj)ᵀ * A * B⁻¹ * Aᵀ * prefixCols S j hj))
    (r_i r_prev : m → ℝ) {δ : ℝ}
    (hr : (prefixCols S j hj)ᵀ *ᵥ r_prev = δ • Pi.single ⟨j - 1, by omega⟩ 1) :
    plssUpdate B⁻¹ A (prefixCols S i (le_trans (le_of_lt hij) hj)) r_i ⬝ᵥ
      (B *ᵥ plssUpdate B⁻¹ A (prefixCols S j hj) r_prev) = 0 := by
  let E : Matrix (Fin j) (Fin i) ℝ := Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0
  have hS : prefixCols S i (le_trans (le_of_lt hij) hj) = prefixCols S j hj * E := by
    ext r c
    rw [prefixCols_apply, Matrix.mul_apply]
    let c' : Fin j := ⟨c.1, lt_of_lt_of_le c.2 (le_of_lt hij)⟩
    rw [Finset.sum_eq_single c']
    · simp [E, c']
    · intro t _ ht; simp [E, show t.1 ≠ c.1 from fun h ↦ ht (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ c') hmem
  have hE : Eᵀ *ᵥ Pi.single ⟨j - 1, by omega⟩ (1 : ℝ) = 0 := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin j)]
    · simp [E, show j - 1 ≠ c.1 by omega]
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact dotProduct_plssUpdate_orthog hB_symm hB hS hSchur_j r_i r_prev hr hE

/-- **Self-inner-product non-vanishing counterexample.** For identical step indices `i = j`,
`p ⬝ᵥ (B *ᵥ p)` need not vanish even when `B` is positive definite, the sketched Schur complement
is invertible, and `Sᵀ *ᵥ r` is a scalar multiple of the final coordinate vector: on `Fin 2` with
`B = 1`, `A = 1`, `S = Matrix.of ![![1], ![0]]`, and `r = ![1, 0]`, we have
`Sᵀ *ᵥ r = 1 • Pi.single 0 1` yet `p ⬝ᵥ (B *ᵥ p) = 1 ≠ 0`. -/
theorem plssUpdate_self_weighted_ne_zero_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let r : Fin 2 → ℝ := ![1, 0]
    let p := plssUpdate B⁻¹ A S r
    B.PosDef ∧ IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S) ∧
      Sᵀ *ᵥ r = (1 : ℝ) • Pi.single (0 : Fin 1) 1 ∧
      p ⬝ᵥ (B *ᵥ p) = 1 ∧ p ⬝ᵥ (B *ᵥ p) ≠ 0 := by
  intro B A S r p
  have hBinv : B⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hSchur_eq : Sᵀ * A * B⁻¹ * Aᵀ * S = 1 := by
    rw [hBinv]; ext i j; fin_cases i; fin_cases j; simp [A, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : Sᵀ *ᵥ r = (1 : ℝ) • Pi.single (0 : Fin 1) 1 := by
    ext i; fin_cases i; simp [S, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp : p = ![1, 0] := by
    dsimp only [p]
    rw [plssUpdate_eq, hSchur_eq, hBinv, Matrix.inv_eq_right_inv (Matrix.mul_one 1)]
    ext i; fin_cases i <;> simp [A, S, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdot : p ⬝ᵥ (B *ᵥ p) = 1 := by rw [hp]; simp [B, dotProduct, Fin.sum_univ_two]
  exact ⟨Matrix.PosDef.one, hSchur_eq ▸ isUnit_one, hr, hdot, by rw [hdot]; norm_num⟩

end OrthogonalUpdates

/-! ### 6. Quadratic Stationarity, SPD Minimization, and Indefinite Unboundedness -/

section QuadraticStationarity

variable {m n k : Type*} [Fintype m] [Fintype n]

private lemma dotProduct_mulVec_symm {B : Matrix n n ℝ} (hB_symm : B.IsSymm) (u v : n → ℝ) :
    v ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ (B *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_symm.eq, dotProduct_comm]

private lemma weightedNormSq_add_of_isSymm {B : Matrix n n ℝ} (hB_symm : B.IsSymm)
    (u v : n → ℝ) :
    weightedNormSq B (u + v) =
      weightedNormSq B u + 2 * (u ⬝ᵥ (B *ᵥ v)) + weightedNormSq B v := by
  rw [weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_mulVec_symm hB_symm u v]
  ring

private lemma plssSaddle_blocks [Fintype k] {B : Matrix n n ℝ} {A : Matrix m n ℝ}
    {S : Matrix m k ℝ} {r : m → ℝ} {p₀ : n → ℝ} {z₀ : k → ℝ}
    (hu : plssSaddleMatrix B A S *ᵥ Sum.elim p₀ z₀ = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r)) :
    B *ᵥ p₀ + (Aᵀ * S) *ᵥ z₀ = 0 ∧ (Sᵀ * A) *ᵥ p₀ = Sᵀ *ᵥ r := by
  rw [plssSaddleMatrix_def, Matrix.fromBlocks_mulVec] at hu
  simp only [Matrix.zero_mulVec, add_zero] at hu
  exact ⟨congrArg (fun f ↦ f ∘ Sum.inl) hu, congrArg (fun f ↦ f ∘ Sum.inr) hu⟩

/-- First-order Lagrangian stationarity along the sketched constraint kernel: for symmetric `B`,
any saddle-point solution `Sum.elim p₀ z₀` is `B`-orthogonal to every `v` with
`(Sᵀ * A) *ᵥ v = 0`. -/
theorem plssSaddle_stationary_on_ker [Fintype k] {B : Matrix n n ℝ} (hB_symm : B.IsSymm)
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} {r : m → ℝ} {p₀ : n → ℝ} {z₀ : k → ℝ}
    (hu : plssSaddleMatrix B A S *ᵥ Sum.elim p₀ z₀ = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r))
    {v : n → ℝ} (hv : (Sᵀ * A) *ᵥ v = 0) :
    v ⬝ᵥ (B *ᵥ p₀) = 0 ∧ p₀ ⬝ᵥ (B *ᵥ v) = 0 := by
  have hBp : B *ᵥ p₀ = -((Aᵀ * S) *ᵥ z₀) := eq_neg_of_add_eq_zero_left (plssSaddle_blocks hu).1
  have hvBp : v ⬝ᵥ (B *ᵥ p₀) = 0 := by
    rw [hBp, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, hv, zero_dotProduct, neg_zero]
  exact ⟨hvBp, (dotProduct_mulVec_symm hB_symm p₀ v).symm.trans hvBp⟩

/-- Exact quadratic expansion around a saddle-point primal solution `p₀` for symmetric `B`: for any
feasible `p` with `(Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r`, the linear cross term vanishes. -/
theorem half_weightedNormSq_eq_add_of_plssSaddle [Fintype k] {B : Matrix n n ℝ}
    (hB_symm : B.IsSymm) {A : Matrix m n ℝ} {S : Matrix m k ℝ} {r : m → ℝ} {p₀ : n → ℝ}
    {z₀ : k → ℝ}
    (hu : plssSaddleMatrix B A S *ᵥ Sum.elim p₀ z₀ = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r))
    {p : n → ℝ} (hp : (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r) :
    (1 / 2 : ℝ) * weightedNormSq B p =
      (1 / 2 : ℝ) * weightedNormSq B p₀ + (1 / 2 : ℝ) * weightedNormSq B (p - p₀) := by
  have hv : (Sᵀ * A) *ᵥ (p - p₀) = 0 := by
    rw [Matrix.mulVec_sub, hp, (plssSaddle_blocks hu).2, sub_self]
  have horth : p₀ ⬝ᵥ (B *ᵥ (p - p₀)) = 0 := (plssSaddle_stationary_on_ker hB_symm hu hv).2
  have hexp := weightedNormSq_add_of_isSymm hB_symm p₀ (p - p₀)
  rw [add_sub_cancel, horth] at hexp
  linarith

/-- Second-order global optimality criterion for symmetric `B`: a saddle-point primal solution `p₀`
globally minimizes `(1 / 2) * weightedNormSq B p` over `{p | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}` iff `B` is
nonnegative on `{v | (Sᵀ * A) *ᵥ v = 0}`. -/
theorem isLeast_half_weightedNormSq_of_plssSaddle_iff [Fintype k] {B : Matrix n n ℝ}
    (hB_symm : B.IsSymm) {A : Matrix m n ℝ} {S : Matrix m k ℝ} {r : m → ℝ} {p₀ : n → ℝ}
    {z₀ : k → ℝ}
    (hu : plssSaddleMatrix B A S *ᵥ Sum.elim p₀ z₀ = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r)) :
    IsLeast ((fun p ↦ (1 / 2 : ℝ) * weightedNormSq B p) ''
        {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
      ((1 / 2 : ℝ) * weightedNormSq B p₀) ↔
      ∀ v : n → ℝ, (Sᵀ * A) *ᵥ v = 0 → 0 ≤ weightedNormSq B v := by
  have hp₀ : (Sᵀ * A) *ᵥ p₀ = Sᵀ *ᵥ r := (plssSaddle_blocks hu).2
  refine ⟨fun hleast v hv ↦ ?_, fun hker ↦ ⟨⟨p₀, hp₀, rfl⟩, ?_⟩⟩
  · have hp : (Sᵀ * A) *ᵥ (p₀ + v) = Sᵀ *ᵥ r := by rw [Matrix.mulVec_add, hp₀, hv, add_zero]
    have hle := hleast.2 ⟨p₀ + v, hp, rfl⟩
    have hexp := half_weightedNormSq_eq_add_of_plssSaddle hB_symm hu hp
    rw [add_sub_cancel_left] at hexp
    dsimp only at hle
    linarith
  · rintro _ ⟨p, hp, rfl⟩
    have hv : (Sᵀ * A) *ᵥ (p - p₀) = 0 := by rw [Matrix.mulVec_sub, hp, hp₀, sub_self]
    have hnn := hker (p - p₀) hv
    have hexp := half_weightedNormSq_eq_add_of_plssSaddle hB_symm hu hp
    dsimp only
    linarith

/-- When `B` is positive semidefinite, every saddle-point primal solution `p₀` globally minimizes
`(1 / 2) * weightedNormSq B p` over `{p | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}`. -/
theorem isLeast_half_weightedNormSq_of_plssSaddle_of_posSemidef [Fintype k] {B : Matrix n n ℝ}
    (hB : B.PosSemidef) {A : Matrix m n ℝ} {S : Matrix m k ℝ} {r : m → ℝ} {p₀ : n → ℝ}
    {z₀ : k → ℝ}
    (hu : plssSaddleMatrix B A S *ᵥ Sum.elim p₀ z₀ = Sum.elim (0 : n → ℝ) (Sᵀ *ᵥ r)) :
    IsLeast ((fun p ↦ (1 / 2 : ℝ) * weightedNormSq B p) ''
        {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
      ((1 / 2 : ℝ) * weightedNormSq B p₀) := by
  have hB_symm : B.IsSymm := by
    simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.isHermitian.eq
  exact (isLeast_half_weightedNormSq_of_plssSaddle_iff hB_symm hu).mpr fun v _ ↦
    weightedNormSq_nonneg_of_posSemidef hB v

/-- Unboundedness below of `(1 / 2) * weightedNormSq B p` on `{p | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}` when
a feasible `p₀` exists and the constraint kernel contains `v` with `weightedNormSq B v < 0`. -/
theorem not_bddBelow_half_weightedNormSq_of_neg_on_ker {B : Matrix n n ℝ} (hB_symm : B.IsSymm)
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} {r : m → ℝ} {p₀ : n → ℝ}
    (hp₀ : (Sᵀ * A) *ᵥ p₀ = Sᵀ *ᵥ r)
    (hneg : ∃ v : n → ℝ, (Sᵀ * A) *ᵥ v = 0 ∧ weightedNormSq B v < 0) :
    ¬ BddBelow ((fun p ↦ (1 / 2 : ℝ) * weightedNormSq B p) ''
      {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}) := by
  rintro ⟨L, hL⟩
  rcases hneg with ⟨v, hv_ker, hv_neg⟩
  have hquad (t : ℝ) : L ≤ (1 / 2 : ℝ) * (weightedNormSq B p₀ + 2 * t * (p₀ ⬝ᵥ (B *ᵥ v)) +
      t ^ 2 * weightedNormSq B v) := by
    have hfeas : (Sᵀ * A) *ᵥ (p₀ + t • v) = Sᵀ *ᵥ r := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hp₀, hv_ker, smul_zero, add_zero]
    have hle := hL ⟨p₀ + t • v, hfeas, rfl⟩
    dsimp only at hle
    rw [weightedNormSq_add_of_isSymm hB_symm, weightedNormSq_smul, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul] at hle
    linarith
  let t : ℝ := max 1 ((weightedNormSq B p₀ - 2 * L + 1) / (-weightedNormSq B v))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htsq : t ≤ t ^ 2 := by
    have hprod : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hmul : t ^ 2 * weightedNormSq B v ≤ t * weightedNormSq B v :=
    mul_le_mul_of_nonpos_right htsq (le_of_lt hv_neg)
  have hdiv : weightedNormSq B p₀ - 2 * L + 1 ≤ t * (-weightedNormSq B v) :=
    (div_le_iff₀ (neg_pos.mpr hv_neg)).mp (le_max_right _ _)
  have hadd := add_le_add (hquad t) (hquad (-t))
  linarith [show (1 / 2 : ℝ) * (weightedNormSq B p₀ + 2 * t * (p₀ ⬝ᵥ (B *ᵥ v)) +
      t ^ 2 * weightedNormSq B v) + (1 / 2 : ℝ) * (weightedNormSq B p₀ +
      2 * (-t) * (p₀ ⬝ᵥ (B *ᵥ v)) + (-t) ^ 2 * weightedNormSq B v) =
      weightedNormSq B p₀ + t ^ 2 * weightedNormSq B v by ring]

end QuadraticStationarity

section SPDConstrainedMinimization

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

private lemma inv_inv_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) : B⁻¹⁻¹ = B :=
  Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit))

/-- **SPD constrained quadratic minimization.** When `B` is symmetric positive definite and
`Sᵀ * A * B⁻¹ * Aᵀ * S` is invertible, `plssUpdate B⁻¹ A S r` minimizes
`(1 / 2 : ℝ) * weightedNormSq B p` over the feasible set `{p | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}`. -/
theorem isLeast_half_weightedNormSq_plssUpdate {B : Matrix n n ℝ} (hB : B.PosDef)
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S)) (r : m → ℝ) :
    IsLeast ((fun p ↦ (1 / 2 : ℝ) * weightedNormSq B p) ''
        {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
      ((1 / 2 : ℝ) * weightedNormSq B (plssUpdate B⁻¹ A S r)) := by
  have hCW : IsUnit ((Sᵀ * A) * B⁻¹ * (Sᵀ * A)ᵀ) := by rwa [schur_eq_gram]
  have hpinv : Matrix.weightedMinNormSolPinv B⁻¹ (Sᵀ * A) (Sᵀ *ᵥ r) = plssUpdate B⁻¹ A S r := by
    rw [Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hCW, plssUpdate_def]
  have hleast := Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hB.inv (Sᵀ * A)
    ⟨plssUpdate B⁻¹ A S r, sketchedResidual_plssUpdate hSchur r⟩
  rw [hpinv, inv_inv_of_posDef hB] at hleast
  refine ⟨⟨plssUpdate B⁻¹ A S r, sketchedResidual_plssUpdate hSchur r, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact mul_le_mul_of_nonneg_left (hleast.2 ⟨p, hp, rfl⟩) (by positivity)

/-- **Uniqueness of the SPD constrained minimizer.** Among feasible vectors `p` satisfying
`(Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r`, the objective `(1 / 2 : ℝ) * weightedNormSq B p` attains its minimum
value if and only if `p = plssUpdate B⁻¹ A S r`. -/
theorem eq_plssUpdate_iff_half_weightedNormSq_eq {B : Matrix n n ℝ} (hB : B.PosDef)
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S))
    {r : m → ℝ} {p : n → ℝ} (hp : (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r) :
    (1 / 2 : ℝ) * weightedNormSq B p =
        (1 / 2 : ℝ) * weightedNormSq B (plssUpdate B⁻¹ A S r) ↔ p = plssUpdate B⁻¹ A S r := by
  have hCW : IsUnit ((Sᵀ * A) * B⁻¹ * (Sᵀ * A)ᵀ) := by rwa [schur_eq_gram]
  have hpinv : Matrix.weightedMinNormSolPinv B⁻¹ (Sᵀ * A) (Sᵀ *ᵥ r) = plssUpdate B⁻¹ A S r := by
    rw [Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hCW, plssUpdate_def]
  have heq := Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hB.inv
    ⟨plssUpdate B⁻¹ A S r, sketchedResidual_plssUpdate hSchur r⟩ hp
  rw [hpinv, inv_inv_of_posDef hB] at heq
  exact (mul_right_inj' (by norm_num)).trans heq

/-- SPD constrained minimization assuming positive definite `B` and full-column-rank `Aᵀ * S`. -/
theorem isLeast_half_weightedNormSq_plssUpdate_of_posDef_fullRank {B : Matrix n n ℝ}
    (hB : B.PosDef) {A : Matrix m n ℝ} {S : Matrix m k ℝ}
    (hAS : Function.Injective (Aᵀ * S).mulVec) (r : m → ℝ) :
    IsLeast ((fun p ↦ (1 / 2 : ℝ) * weightedNormSq B p) ''
        {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
      ((1 / 2 : ℝ) * weightedNormSq B (plssUpdate B⁻¹ A S r)) :=
  isLeast_half_weightedNormSq_plssUpdate hB (isUnit_schur_of_posDef_fullRank hB hAS) r

/-- **Sketch-and-Project weighted-norm minimization.** When `B` is symmetric positive definite and
`Sᵀ * A * B⁻¹ * Aᵀ * S` is invertible, `plssUpdate B⁻¹ A S (residual A b x)` minimizes the canonical
`Matrix.weightedNorm` `B.weightedNorm (WithLp.toLp 2 p)` over `{p | Sᵀ *ᵥ (A *ᵥ p) =
Sᵀ *ᵥ (b - A *ᵥ x)}`. -/
theorem isLeast_matrixWeightedNorm_plssUpdate {B : Matrix n n ℝ} (hB : B.PosDef)
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S))
    (b : m → ℝ) (x : n → ℝ) :
    let r := residual A b x
    IsLeast ((fun p ↦ B.weightedNorm (WithLp.toLp 2 p)) ''
        {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
      (B.weightedNorm (WithLp.toLp 2 (plssUpdate B⁻¹ A S r))) := by
  intro r
  have hleast := isLeast_half_weightedNormSq_plssUpdate hB hSchur r
  refine ⟨⟨plssUpdate B⁻¹ A S r, sketchedResidual_plssUpdate hSchur r, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  have hle : weightedNormSq B (plssUpdate B⁻¹ A S r) ≤ weightedNormSq B p := by
    have h := hleast.2 ⟨p, hp, rfl⟩
    dsimp only at h
    linarith
  rw [← weightedNorm_eq_matrixWeightedNorm, ← weightedNorm_eq_matrixWeightedNorm,
    weightedNorm_def, weightedNorm_def]
  exact Real.sqrt_le_sqrt hle

/-- **Uniqueness of the Sketch-and-Project `Matrix.weightedNorm` minimizer.** For symmetric positive
definite `B`, invertible `Sᵀ * A * B⁻¹ * Aᵀ * S`, and feasible `p`, `B.weightedNorm (WithLp.toLp 2
p)` equals `B.weightedNorm (WithLp.toLp 2 (plssUpdate B⁻¹ A S r))` if and only if
`p = plssUpdate B⁻¹ A S r`. -/
theorem eq_plssUpdate_iff_matrixWeightedNorm_eq {B : Matrix n n ℝ} (hB : B.PosDef)
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S))
    {r : m → ℝ} {p : n → ℝ} (hp : (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r) :
    B.weightedNorm (WithLp.toLp 2 p) =
        B.weightedNorm (WithLp.toLp 2 (plssUpdate B⁻¹ A S r)) ↔
      p = plssUpdate B⁻¹ A S r := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : weightedNormSq B p = weightedNormSq B (plssUpdate B⁻¹ A S r) := by
    have hsq' := congrArg (· ^ 2) hnorm
    dsimp only at hsq'
    rwa [← weightedNorm_eq_matrixWeightedNorm, ← weightedNorm_eq_matrixWeightedNorm,
      weightedNorm_sq_of_posSemidef hB.posSemidef,
      weightedNorm_sq_of_posSemidef hB.posSemidef] at hsq'
  exact (eq_plssUpdate_iff_half_weightedNormSq_eq hB hSchur hp).mp (by rw [hsq])

/-- **SPD constrained minimization in `Matrix.weightedNorm` form.** When `B` is symmetric positive
definite and `Sᵀ * A * B⁻¹ * Aᵀ * S` is invertible, `plssUpdate B⁻¹ A S r` minimizes
`(1 / 2) * B.weightedNorm (WithLp.toLp 2 p) ^ 2` over `{p | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}`. -/
theorem isLeast_half_matrixWeightedNorm_sq_plssUpdate {B : Matrix n n ℝ} (hB : B.PosDef)
    {A : Matrix m n ℝ} {S : Matrix m k ℝ} (hSchur : IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S)) (r : m → ℝ) :
    IsLeast ((fun p ↦ (1 / 2 : ℝ) * B.weightedNorm (WithLp.toLp 2 p) ^ 2) ''
        {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
      ((1 / 2 : ℝ) * B.weightedNorm (WithLp.toLp 2 (plssUpdate B⁻¹ A S r)) ^ 2) := by
  have heq : ∀ p : n → ℝ,
      (1 / 2 : ℝ) * B.weightedNorm (WithLp.toLp 2 p) ^ 2 = (1 / 2 : ℝ) * weightedNormSq B p :=
    fun p ↦ by
      rw [← weightedNorm_eq_matrixWeightedNorm, weightedNorm_sq_of_posSemidef hB.posSemidef]
  simpa only [heq] using isLeast_half_weightedNormSq_plssUpdate hB hSchur r

/-- **Unweighted Euclidean minimum-norm objective (`B = 1`).** When `Sᵀ * A * Aᵀ * S` is
invertible, `plssUpdate 1 A S r` minimizes `(1 / 2) * ‖WithLp.toLp 2 p‖ ^ 2` over
`{p | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}`. -/
theorem isLeast_half_norm_sq_plssUpdate_one {A : Matrix m n ℝ} {S : Matrix m k ℝ}
    (hSchur : IsUnit (Sᵀ * A * Aᵀ * S)) (r : m → ℝ) :
    IsLeast ((fun p ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 p‖ ^ 2) ''
        {p : n → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
      ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (plssUpdate 1 A S r)‖ ^ 2) := by
  have h1inv : (1 : Matrix n n ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hSchur1 : IsUnit (Sᵀ * A * (1 : Matrix n n ℝ)⁻¹ * Aᵀ * S) := by
    rwa [h1inv, Matrix.mul_one]
  have hleast := isLeast_half_matrixWeightedNorm_sq_plssUpdate Matrix.PosDef.one hSchur1 r
  simpa only [h1inv, Matrix.weightedNorm_one] using hleast

/-- **Full-column-rank `A * S` vs `Aᵀ * S` counterexample.** Full column rank of `A * S` together
with positive definiteness of `B` does not imply invertibility of `plssSaddleMatrix B A S` or
feasibility of `(Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r`: on `Fin 2` with `B = 1`, `A = ![![0, 1], ![0, 0]]`,
`S = ![![0], ![1]]`, and `r = ![0, 1]`, `(A * S).mulVec` is injective yet `Aᵀ * S = 0`, the
sketched Schur complement vanishes, `{p | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r} = ∅`, and the saddle-point
system has no solution. -/
theorem plssSaddle_fullRank_AS_singular_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let r : Fin 2 → ℝ := ![0, 1]
    B.PosDef ∧ Function.Injective (A * S).mulVec ∧
      Aᵀ * S = 0 ∧ ¬ Function.Injective (Aᵀ * S).mulVec ∧
      Sᵀ * A * B⁻¹ * Aᵀ * S = 0 ∧ ¬ IsUnit (plssSaddleMatrix B A S) ∧
      {p : Fin 2 → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r} = ∅ ∧
      ¬ (∃ u : Fin 2 ⊕ Fin 1 → ℝ,
        plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ r)) := by
  intro B A S r
  have hAS_inj : Function.Injective (A * S).mulVec := fun v w hvw ↦ by
    ext i; fin_cases i
    simpa [A, S, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun hvw 0
  have hATS_zero : Aᵀ * S = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hATS_not_inj : ¬ Function.Injective (Aᵀ * S).mulVec := fun hinj ↦ by
    have h0 := hinj (by rw [hATS_zero, Matrix.zero_mulVec, Matrix.zero_mulVec] :
      (Aᵀ * S) *ᵥ (![1] : Fin 1 → ℝ) = (Aᵀ * S) *ᵥ 0)
    have hval := congrFun h0 0; norm_num at hval
  have hSchur_zero : Sᵀ * A * B⁻¹ * Aᵀ * S = 0 := by
    rw [Matrix.mul_assoc (Sᵀ * A * B⁻¹), hATS_zero, Matrix.mul_zero]
  have hSTA_zero : Sᵀ * A = 0 := by
    have h := congrArg Matrix.transpose hATS_zero
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
  let u₀ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim 0 ![1]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simpa [u₀] using congrFun h (Sum.inr 0)
  have hu₀_ker : plssSaddleMatrix B A S *ᵥ u₀ = 0 := by
    rw [plssSaddleMatrix_def, Matrix.fromBlocks_mulVec, hATS_zero, hSTA_zero]
    ext (i | j) <;> simp [u₀]
  have hSaddle_not_unit : ¬ IsUnit (plssSaddleMatrix B A S) := fun hunit ↦ by
    have hdet : IsUnit (plssSaddleMatrix B A S).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hmul := congrArg ((plssSaddleMatrix B A S)⁻¹ *ᵥ ·) hu₀_ker
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hu₀_ne hmul
  have hSr_ne : (Sᵀ *ᵥ r) 0 = 1 := by simp [S, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hempty : {p : Fin 2 → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r} = ∅ := by
    rw [hSTA_zero]; ext p; simp only [Matrix.zero_mulVec, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    intro h; have h0 := congrFun h 0; rw [Pi.zero_apply, hSr_ne] at h0; norm_num at h0
  have hno_sol : ¬ ∃ u : Fin 2 ⊕ Fin 1 → ℝ,
      plssSaddleMatrix B A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ r) := by
    rintro ⟨u, hu⟩
    have hbot := congrArg (fun f ↦ (f ∘ Sum.inr) 0) hu
    rw [plssSaddleMatrix_def, Matrix.fromBlocks_mulVec] at hbot
    simp only [Function.comp_def, Sum.elim_inr, Matrix.zero_mulVec, add_zero, hSTA_zero,
      Pi.zero_apply, hSr_ne] at hbot
    norm_num at hbot
  exact ⟨Matrix.PosDef.one, hAS_inj, hATS_zero, hATS_not_inj, hSchur_zero, hSaddle_not_unit,
    hempty, hno_sol⟩

/-- Concrete non-degenerate `Fin 2` intended-domain witness verifying that both an SPD weight
`B_spd = diagonal ![1, 2]` and an indefinite nonsingular symmetric weight
`B_sid = diagonal ![1, -1]` satisfy the PLSS saddle-point and residual-orthogonality theorems for
the non-symmetric system `A = ![![2, 1], ![0, 1]]` with rectangular sketch `S = ![![1], ![0]]`,
while `(1 / 2) * weightedNormSq B p` attains a global minimum for `B_spd` and is unbounded below
for `B_sid`. -/
theorem plss_foundations_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let b : Fin 2 → ℝ := ![3, 1]
    let x : Fin 2 → ℝ := ![0, 0]
    let r := residual A b x
    let B_spd : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let B_sid : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    B_spd.PosDef ∧ Function.Injective (Aᵀ * S).mulVec ∧
      IsUnit (plssSaddleMatrix B_spd A S) ∧
      Sᵀ *ᵥ residual A b (plssIterate B_spd⁻¹ A S b x) = 0 ∧
      IsLeast ((fun p ↦ (1 / 2 : ℝ) * weightedNormSq B_spd p) ''
          {p : Fin 2 → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r})
        ((1 / 2 : ℝ) * weightedNormSq B_spd (plssUpdate B_spd⁻¹ A S r)) ∧
      B_sid.IsSymm ∧ IsUnit B_sid ∧ ¬ B_sid.PosSemidef ∧
      IsUnit (Sᵀ * A * B_sid⁻¹ * Aᵀ * S) ∧
      IsUnit (plssSaddleMatrix B_sid A S) ∧
      (∃! u : Fin 2 ⊕ Fin 1 → ℝ,
        plssSaddleMatrix B_sid A S *ᵥ u = Sum.elim (0 : Fin 2 → ℝ) (Sᵀ *ᵥ r)) ∧
      Sᵀ *ᵥ residual A b (plssIterate B_sid⁻¹ A S b x) = 0 ∧
      ¬ BddBelow ((fun p ↦ (1 / 2 : ℝ) * weightedNormSq B_sid p) ''
        {p : Fin 2 → ℝ | (Sᵀ * A) *ᵥ p = Sᵀ *ᵥ r}) := by
  intro A S b x r B_spd B_sid
  have hB_spd : B_spd.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAS_inj : Function.Injective (Aᵀ * S).mulVec := fun v w hvw ↦ by
    ext i; fin_cases i
    have h0 : 2 * v 0 = 2 * w 0 := by
      simpa [A, S, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun hvw 0
    change v 0 = w 0; linarith
  have hSchur_spd : IsUnit (Sᵀ * A * B_spd⁻¹ * Aᵀ * S) :=
    isUnit_schur_of_posDef_fullRank hB_spd hAS_inj
  have hB_sid_symm : B_sid.IsSymm := Matrix.isSymm_diagonal _
  have hBB_sid : B_sid * B_sid = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB_sid_unit : IsUnit B_sid := ⟨⟨B_sid, B_sid, hBB_sid, hBB_sid⟩, rfl⟩
  have hB_sid_not_psd : ¬ B_sid.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    norm_num [B_sid, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
  have hSchur_sid_eq : Sᵀ * A * B_sid⁻¹ * Aᵀ * S = Matrix.of ![![3]] := by
    rw [Matrix.inv_eq_right_inv hBB_sid]; ext i j; fin_cases i; fin_cases j
    norm_num [B_sid, A, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSchur_sid : IsUnit (Sᵀ * A * B_sid⁻¹ * Aᵀ * S) := by
    rw [hSchur_sid_eq, Matrix.isUnit_iff_isUnit_det]; simp
  have hv_ker : (Sᵀ * A) *ᵥ (![1, -2] : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i
    norm_num [A, S, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have hv_neg : weightedNormSq B_sid ![1, -2] < 0 := by
    norm_num [B_sid, weightedNormSq_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hB_spd, hAS_inj, isUnit_plssSaddleMatrix hB_spd.isUnit hSchur_spd,
    sketchedResidual_plssIterate hSchur_spd b x,
    isLeast_half_weightedNormSq_plssUpdate_of_posDef_fullRank hB_spd hAS_inj r,
    hB_sid_symm, hB_sid_unit, hB_sid_not_psd, hSchur_sid,
    isUnit_plssSaddleMatrix hB_sid_unit hSchur_sid,
    existsUnique_plssSaddle_mulVec hB_sid_unit hSchur_sid r,
    sketchedResidual_plssIterate hSchur_sid b x,
    not_bddBelow_half_weightedNormSq_of_neg_on_ker hB_sid_symm
      (sketchedResidual_plssUpdate hSchur_sid r) ⟨![1, -2], hv_ker, hv_neg⟩⟩

end SPDConstrainedMinimization

end Papers.arxiv_2407_00746
