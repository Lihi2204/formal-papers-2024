module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes J. Brust and Michael A. Saunders, "Structured Sketching for Linear Systems",
arXiv:2407.00746 (v1), https://arxiv.org/abs/2407.00746. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import Papers.arxiv_2407_00746.ResidualRecurrence

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Instances.Nat

/-!
# Least Squares, General Square Systems, Inexact Inner-Outer Convergence, and Performance Profiles

This module formalizes the least-squares normal-equation reduction and finite-step termination of
the PLSS residual recurrence on the normal equations, the normal-weight `B = Aᵀ A` sketching
identities and one-step exact termination for `plssUpdate` and `plssIterate` on nonsingular square
systems, the factorial residual decay, inner-solve termination, and outer convergence of
Algorithm 4's inexact inner-outer iteration, concrete `Fin 2` witnesses and counterexamples for
pseudocode discrepancies in the source paper, and the classical and extended performance profiles
used in the numerical experiments.

## Main declarations

- **Least squares via normal equations and PLSS residual termination**:
  `Papers.«arxiv-2407.00746».normalMatrix`, `Papers.«arxiv-2407.00746».normalRhs`,
  `Papers.«arxiv-2407.00746».isSymm_normalMatrix`,
  `Papers.«arxiv-2407.00746».posDef_normalMatrix_of_injective`,
  `Papers.«arxiv-2407.00746».normalMatrix_mulVec_eq`,
  `Papers.«arxiv-2407.00746».isLeastSquaresSol_iff_normalMatrix_mulVec`,
  `Papers.«arxiv-2407.00746».isLeastSquaresSol_iff_eq_inv_normalMatrix_mulVec`,
  `Papers.«arxiv-2407.00746».existsUnique_isLeastSquaresSol_of_injective`,
  `Papers.«arxiv-2407.00746».plssResSeq_normalEquations_isLeastSquaresSol`.
- **General square systems with normal weight `B = Aᵀ A`**:
  `Papers.«arxiv-2407.00746».schur_normalWeight_eq`,
  `Papers.«arxiv-2407.00746».isUnit_schur_normalWeight`,
  `Papers.«arxiv-2407.00746».weightedMinNormSol_normalWeight_eq`,
  `Papers.«arxiv-2407.00746».weightedMinNormSol_normalWeight_eq_inv_mulVec`,
  `Papers.«arxiv-2407.00746».oneStep_exact_normalWeight`,
  `Papers.«arxiv-2407.00746».plssUpdate_normalWeight_eq`,
  `Papers.«arxiv-2407.00746».plssUpdate_normalWeight_eq_inv_mulVec`,
  `Papers.«arxiv-2407.00746».plssIterate_oneStep_exact_normalWeight`.
- **Algorithm 4 inner-outer convergence, `B = I` recurrence bridge, and `Fin 2` witnesses**:
  `Papers.«arxiv-2407.00746».alg4_residual_update`,
  `Papers.«arxiv-2407.00746».alg4_residual_norm_le_factorial`,
  `Papers.«arxiv-2407.00746».alg4_residual_tendsto_zero`,
  `Papers.«arxiv-2407.00746».plssIdentity_inner_exists_tol_step`,
  `Papers.«arxiv-2407.00746».plssIdentityStopStep`,
  `Papers.«arxiv-2407.00746».plssIdentitySolve`,
  `Papers.«arxiv-2407.00746».plssIdentityStopStep_spec`,
  `Papers.«arxiv-2407.00746».plssIdentitySolve_spec`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_step_one`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_step_succ`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_residual_norm_le_factorial`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_residual_tendsto_zero`,
  `Papers.«arxiv-2407.00746».exists_alg4_seq_tendsto_zero`,
  `Papers.«arxiv-2407.00746».plssIdentityStepDir`,
  `Papers.«arxiv-2407.00746».plssResSeq_identity_add_two_p`,
  `Papers.«arxiv-2407.00746».plssIdentityLiteralStepDir`,
  `Papers.«arxiv-2407.00746».plss_fig2_literal_fails_fin_two`,
  `Papers.«arxiv-2407.00746».alg4_step1_literal_rhs_fails`,
  `Papers.«arxiv-2407.00746».alg4_nonsymmetric_fin_two_witness`.
- **Performance profiles**:
  `Papers.«arxiv-2407.00746».perfRatio`,
  `Papers.«arxiv-2407.00746».extendedPerfRatio`,
  `Papers.«arxiv-2407.00746».perfProfile`,
  `Papers.«arxiv-2407.00746».perfProfile_nonneg`,
  `Papers.«arxiv-2407.00746».perfProfile_le_one`,
  `Papers.«arxiv-2407.00746».perfProfile_mono`,
  `Papers.«arxiv-2407.00746».perfProfile_eq_one_of_forall_le`,
  `Papers.«arxiv-2407.00746».one_le_perfRatio`,
  `Papers.«arxiv-2407.00746».extendedPerfRatio_lt_one_iff`,
  `Papers.«arxiv-2407.00746».coe_perfRatio_eq_monotoneEquation`,
  `Papers.«arxiv-2407.00746».perfProfile_perfRatio_eq_monotoneEquation`,
  `Papers.«arxiv-2407.00746».extendedPerfRatio_eq_div_minSolverCost`.

## Source correspondence

- `\label{sec:leastsquares}` (`arXiv:2407.00746v1`, Section 3.2):
  `Papers.«arxiv-2407.00746».normalMatrix`, `Papers.«arxiv-2407.00746».normalRhs`,
  `Papers.«arxiv-2407.00746».isSymm_normalMatrix`,
  `Papers.«arxiv-2407.00746».posDef_normalMatrix_of_injective`,
  `Papers.«arxiv-2407.00746».normalMatrix_mulVec_eq`,
  `Papers.«arxiv-2407.00746».isLeastSquaresSol_iff_normalMatrix_mulVec`,
  `Papers.«arxiv-2407.00746».isLeastSquaresSol_iff_eq_inv_normalMatrix_mulVec`,
  `Papers.«arxiv-2407.00746».existsUnique_isLeastSquaresSol_of_injective`,
  `Papers.«arxiv-2407.00746».plssResSeq_normalEquations_isLeastSquaresSol`.
- `\label{sec:general}` (`arXiv:2407.00746v1`, Section 3.4):
  `Papers.«arxiv-2407.00746».schur_normalWeight_eq`,
  `Papers.«arxiv-2407.00746».isUnit_schur_normalWeight`,
  `Papers.«arxiv-2407.00746».weightedMinNormSol_normalWeight_eq`,
  `Papers.«arxiv-2407.00746».weightedMinNormSol_normalWeight_eq_inv_mulVec`,
  `Papers.«arxiv-2407.00746».oneStep_exact_normalWeight`,
  `Papers.«arxiv-2407.00746».plssUpdate_normalWeight_eq`,
  `Papers.«arxiv-2407.00746».plssUpdate_normalWeight_eq_inv_mulVec`,
  `Papers.«arxiv-2407.00746».plssIterate_oneStep_exact_normalWeight`.
- `\label{fig:plss}`, `\label{alg:plssAA}` (`arXiv:2407.00746v1`, Section 3.4):
  `Papers.«arxiv-2407.00746».alg4_residual_update`,
  `Papers.«arxiv-2407.00746».alg4_residual_norm_le_factorial`,
  `Papers.«arxiv-2407.00746».alg4_residual_tendsto_zero`,
  `Papers.«arxiv-2407.00746».plssIdentity_inner_exists_tol_step`,
  `Papers.«arxiv-2407.00746».plssIdentityStopStep`,
  `Papers.«arxiv-2407.00746».plssIdentitySolve`,
  `Papers.«arxiv-2407.00746».plssIdentityStopStep_spec`,
  `Papers.«arxiv-2407.00746».plssIdentitySolve_spec`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_step_one`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_step_succ`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_residual_norm_le_factorial`,
  `Papers.«arxiv-2407.00746».plssAlg4Seq_residual_tendsto_zero`,
  `Papers.«arxiv-2407.00746».exists_alg4_seq_tendsto_zero`,
  `Papers.«arxiv-2407.00746».plssIdentityStepDir`,
  `Papers.«arxiv-2407.00746».plssResSeq_identity_add_two_p`,
  `Papers.«arxiv-2407.00746».plssIdentityLiteralStepDir`,
  `Papers.«arxiv-2407.00746».plss_fig2_literal_fails_fin_two`,
  `Papers.«arxiv-2407.00746».alg4_step1_literal_rhs_fails`,
  `Papers.«arxiv-2407.00746».alg4_nonsymmetric_fin_two_witness`.
- `\label{sec:ex1}` (`arXiv:2407.00746v1`, Section 4.1):
  `Papers.«arxiv-2407.00746».perfRatio`, `Papers.«arxiv-2407.00746».extendedPerfRatio`,
  `Papers.«arxiv-2407.00746».perfProfile`, `Papers.«arxiv-2407.00746».perfProfile_nonneg`,
  `Papers.«arxiv-2407.00746».perfProfile_le_one`, `Papers.«arxiv-2407.00746».perfProfile_mono`,
  `Papers.«arxiv-2407.00746».perfProfile_eq_one_of_forall_le`,
  `Papers.«arxiv-2407.00746».one_le_perfRatio`,
  `Papers.«arxiv-2407.00746».extendedPerfRatio_lt_one_iff`,
  `Papers.«arxiv-2407.00746».coe_perfRatio_eq_monotoneEquation`,
  `Papers.«arxiv-2407.00746».perfProfile_perfRatio_eq_monotoneEquation`,
  `Papers.«arxiv-2407.00746».extendedPerfRatio_eq_div_minSolverCost`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00746

open Filter Matrix
open scoped Matrix Topology

/-! ### 1. Least Squares via Normal Equations -/

section LeastSquares

variable {m n : Type*} [Fintype m]

/-- The normal-equation Gram matrix `Aᵀ * A` associated with `A : Matrix m n ℝ`. -/
noncomputable def normalMatrix (A : Matrix m n ℝ) : Matrix n n ℝ :=
  Aᵀ * A

/-- Definitional formula for `normalMatrix`. -/
theorem normalMatrix_def (A : Matrix m n ℝ) :
    normalMatrix A = Aᵀ * A := rfl

@[simp, grind =]
theorem normalMatrix_zero :
    normalMatrix (0 : Matrix m n ℝ) = 0 := by
  simp [normalMatrix]

/-- The normal-equation right-hand side `Aᵀ *ᵥ b` associated with `A : Matrix m n ℝ` and
`b : m → ℝ`. -/
noncomputable def normalRhs (A : Matrix m n ℝ) (b : m → ℝ) : n → ℝ :=
  Aᵀ *ᵥ b

/-- Definitional formula for `normalRhs`. -/
theorem normalRhs_def (A : Matrix m n ℝ) (b : m → ℝ) :
    normalRhs A b = Aᵀ *ᵥ b := rfl

@[simp, grind =]
theorem normalRhs_zero (A : Matrix m n ℝ) :
    normalRhs A 0 = 0 := by
  simp [normalRhs]

@[simp, grind =]
theorem normalRhs_add (A : Matrix m n ℝ) (b₁ b₂ : m → ℝ) :
    normalRhs A (b₁ + b₂) = normalRhs A b₁ + normalRhs A b₂ := by
  simp [normalRhs, mulVec_add]

@[simp, grind =]
theorem normalRhs_smul (A : Matrix m n ℝ) (c : ℝ) (b : m → ℝ) :
    normalRhs A (c • b) = c • normalRhs A b := by
  simp [normalRhs, mulVec_smul]

/-- The normal matrix `normalMatrix A = Aᵀ * A` is symmetric. -/
theorem isSymm_normalMatrix (A : Matrix m n ℝ) :
    (normalMatrix A).IsSymm := by
  rw [Matrix.IsSymm, normalMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- If `A.mulVec` is injective (full column rank), then `normalMatrix A = Aᵀ * A` is symmetric
positive definite. -/
theorem posDef_normalMatrix_of_injective [Fintype n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) :
    (normalMatrix A).PosDef := by
  rw [normalMatrix_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A hA

/-- Matrix-vector products with `normalMatrix A` factor as two products with `A`:
`(normalMatrix A) *ᵥ r = Aᵀ *ᵥ (A *ᵥ r)`. -/
theorem normalMatrix_mulVec_eq [Fintype n] (A : Matrix m n ℝ) (r : n → ℝ) :
    normalMatrix A *ᵥ r = Aᵀ *ᵥ (A *ᵥ r) := by
  rw [normalMatrix_def, mulVec_mulVec]

/-- A vector `x : EuclideanSpace ℝ n` is a Euclidean least-squares minimizer for `(A, b)` if and
only if it solves the normal equations `normalMatrix A *ᵥ x.ofLp = normalRhs A b.ofLp`. -/
theorem isLeastSquaresSol_iff_normalMatrix_mulVec [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    A.IsLeastSquaresSol b x ↔ normalMatrix A *ᵥ x.ofLp = normalRhs A b.ofLp := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, normalMatrix_def, normalRhs_def]
  simp only [conjTranspose_eq_transpose_of_trivial]

/-- When `A.mulVec` is injective, `x` is a Euclidean least-squares minimizer for `(A, b)` if and
only if `x = WithLp.toLp 2 ((normalMatrix A)⁻¹ *ᵥ normalRhs A b.ofLp)`. -/
theorem isLeastSquaresSol_iff_eq_inv_normalMatrix_mulVec [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    A.IsLeastSquaresSol b x ↔
      x = WithLp.toLp 2 ((normalMatrix A)⁻¹ *ᵥ normalRhs A b.ofLp) := by
  have hdet : IsUnit (normalMatrix A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_normalMatrix_of_injective hA).isUnit
  rw [isLeastSquaresSol_iff_normalMatrix_mulVec]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmul := congrArg ((normalMatrix A)⁻¹ *ᵥ ·) hx
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at hmul
    exact (WithLp.ofLp_injective 2) (by simpa using hmul)
  · rw [hx]
    simp only [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

/-- When `A.mulVec` is injective, `(A, b)` admits a unique Euclidean least-squares minimizer
(namely `WithLp.toLp 2 ((normalMatrix A)⁻¹ *ᵥ normalRhs A b.ofLp)`). -/
theorem existsUnique_isLeastSquaresSol_of_injective [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n, A.IsLeastSquaresSol b x := by
  refine ⟨WithLp.toLp 2 ((normalMatrix A)⁻¹ *ᵥ normalRhs A b.ofLp),
    (isLeastSquaresSol_iff_eq_inv_normalMatrix_mulVec hA).mpr rfl,
    fun x hx ↦ (isLeastSquaresSol_iff_eq_inv_normalMatrix_mulVec hA).mp hx⟩

/-- **Finite-step least-squares solution via the PLSS residual recurrence on the normal equations.**
When `A.mulVec` is injective, applying `plssResSeq` with weight `B = normalMatrix A`
(`W = (normalMatrix A)⁻¹`) to the normal equations `normalMatrix A *ᵥ x = normalRhs A b.ofLp` from
any initial guess `x₀ : n → ℝ` terminates in at most `Fintype.card n` steps at an exact Euclidean
least-squares minimizer for `(A, b)` with all prior normal-equation residuals nonzero. -/
theorem plssResSeq_normalEquations_isLeastSquaresSol [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    (b : EuclideanSpace ℝ m) (x₀ : n → ℝ) :
    let Ahat := normalMatrix A
    let bhat := normalRhs A b.ofLp
    ∃ k ≤ Fintype.card n,
      (∀ j < k, (plssResSeq Ahat Ahat⁻¹ Ahat bhat x₀ j).r ≠ 0) ∧
      (plssResSeq Ahat Ahat⁻¹ Ahat bhat x₀ k).r = 0 ∧
      A.IsLeastSquaresSol b
        (WithLp.toLp 2 (plssResSeq Ahat Ahat⁻¹ Ahat bhat x₀ k).x) := by
  intro Ahat bhat
  have hpos : Ahat.PosDef := posDef_normalMatrix_of_injective hA
  have hdet : IsUnit Ahat.det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hb : ∃ xStar : n → ℝ, Ahat *ᵥ xStar = bhat :=
    ⟨Ahat⁻¹ *ᵥ bhat, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]⟩
  obtain ⟨k, hk_le, hk_nz, hk_zero, hk_sol⟩ :=
    plssResSeq_finite_termination_of_posDef hpos rfl hb x₀
  rw [min_self] at hk_le
  refine ⟨k, hk_le, hk_nz, hk_zero, ?_⟩
  rw [isLeastSquaresSol_iff_normalMatrix_mulVec]
  exact hk_sol

end LeastSquares

/-! ### 2. General Square Systems with Normal Weight `B = Aᵀ A` -/

section GeneralSquare

variable {n k : Type*} [Fintype n] [DecidableEq n]

private lemma inv_transpose_mul_self_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A) :
    (Aᵀ * A)⁻¹ = A⁻¹ * Aᵀ⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetAT : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hdetA
  refine Matrix.inv_eq_right_inv ?_
  calc (Aᵀ * A) * (A⁻¹ * Aᵀ⁻¹)
      = Aᵀ * (A * A⁻¹) * Aᵀ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * Aᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv Aᵀ hdetAT

private lemma mul_inv_transpose_mul_self_mul_transpose {A : Matrix n n ℝ} (hA : IsUnit A) :
    A * (Aᵀ * A)⁻¹ * Aᵀ = 1 := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetAT : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hdetA
  calc A * (Aᵀ * A)⁻¹ * Aᵀ
      = (A * A⁻¹) * (Aᵀ⁻¹ * Aᵀ) := by
          rw [inv_transpose_mul_self_of_isUnit hA]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv A hdetA, Matrix.nonsing_inv_mul Aᵀ hdetAT, Matrix.one_mul]

/-- For nonsingular square `A` and any sketch `S`, the sketched Schur complement under the normal
weight `W = (Aᵀ * A)⁻¹` collapses to the sketch Gram matrix `Sᵀ * S`. -/
theorem schur_normalWeight_eq {A : Matrix n n ℝ} (hA : IsUnit A) (S : Matrix n k ℝ) :
    Sᵀ * A * (Aᵀ * A)⁻¹ * Aᵀ * S = Sᵀ * S := by
  calc Sᵀ * A * (Aᵀ * A)⁻¹ * Aᵀ * S
      = Sᵀ * (A * (Aᵀ * A)⁻¹ * Aᵀ) * S := by simp only [Matrix.mul_assoc]
    _ = Sᵀ * S := by rw [mul_inv_transpose_mul_self_mul_transpose hA, Matrix.mul_one]

/-- For nonsingular square `A` and full-column-rank sketch `S`, the sketched Schur complement
`Sᵀ * A * (Aᵀ * A)⁻¹ * Aᵀ * S` is invertible. -/
theorem isUnit_schur_normalWeight [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : IsUnit A)
    {S : Matrix n k ℝ} (hS : Function.Injective S.mulVec) :
    IsUnit (Sᵀ * A * (Aᵀ * A)⁻¹ * Aᵀ * S) := by
  rw [schur_normalWeight_eq hA S, ← normalMatrix_def]
  exact (posDef_normalMatrix_of_injective hS).isUnit

/-- For nonsingular square `A`, the weighted minimum-norm update with weight `W = (Aᵀ * A)⁻¹` and
constraint matrix `C = Sᵀ * A` simplifies to `(A⁻¹ * S * (Sᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r)`. -/
theorem weightedMinNormSol_normalWeight_eq [Fintype k] [DecidableEq k] {A : Matrix n n ℝ}
    (hA : IsUnit A) (S : Matrix n k ℝ) (r : n → ℝ) :
    Matrix.weightedMinNormSol (Aᵀ * A)⁻¹ (Sᵀ * A) (Sᵀ *ᵥ r) =
      (A⁻¹ * S * (Sᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r) := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetAT : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hdetA
  have hleft : (Aᵀ * A)⁻¹ * (Sᵀ * A)ᵀ = A⁻¹ * S := by
    calc (Aᵀ * A)⁻¹ * (Sᵀ * A)ᵀ
        = A⁻¹ * (Aᵀ⁻¹ * Aᵀ) * S := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose,
              inv_transpose_mul_self_of_isUnit hA]
            simp only [Matrix.mul_assoc]
      _ = A⁻¹ * S := by rw [Matrix.nonsing_inv_mul Aᵀ hdetAT, Matrix.mul_one]
  have hschur : (Sᵀ * A) * (Aᵀ * A)⁻¹ * (Sᵀ * A)ᵀ = Sᵀ * S := by
    calc (Sᵀ * A) * (Aᵀ * A)⁻¹ * (Sᵀ * A)ᵀ
        = Sᵀ * A * (Aᵀ * A)⁻¹ * Aᵀ * S := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
      _ = Sᵀ * S := schur_normalWeight_eq hA S
  rw [Matrix.weightedMinNormSol_def, hleft, hschur]

/-- For nonsingular square `A`, full-column-rank sketch `S`, and any residual `r` in the column
space of `S`, the `B = Aᵀ * A` weighted minimum-norm update equals the exact Newton step
`A⁻¹ *ᵥ r`. -/
theorem weightedMinNormSol_normalWeight_eq_inv_mulVec [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : IsUnit A) {S : Matrix n k ℝ} (hS : Function.Injective S.mulVec)
    {r : n → ℝ} (hr : r ∈ LinearMap.range S.mulVecLin) :
    Matrix.weightedMinNormSol (Aᵀ * A)⁻¹ (Sᵀ * A) (Sᵀ *ᵥ r) = A⁻¹ *ᵥ r := by
  obtain ⟨c, rfl⟩ := hr
  have hdetS : IsUnit (Sᵀ * S).det := by
    have hunit : IsUnit (Sᵀ * S) := by
      rw [← normalMatrix_def]
      exact (posDef_normalMatrix_of_injective hS).isUnit
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [weightedMinNormSol_normalWeight_eq hA S]
  change (A⁻¹ * S * (Sᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ (S *ᵥ c)) = A⁻¹ *ᵥ (S *ᵥ c)
  calc (A⁻¹ * S * (Sᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ (S *ᵥ c))
      = (A⁻¹ * S * ((Sᵀ * S)⁻¹ * (Sᵀ * S))) *ᵥ c := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = A⁻¹ *ᵥ (S *ᵥ c) := by
          rw [Matrix.nonsing_inv_mul _ hdetS, Matrix.mul_one, mulVec_mulVec]

/-- One-step exact termination under `B = Aᵀ * A`: for nonsingular `A` and nonzero initial
residual `r₀ = b - A *ᵥ x₀`, sketching with the single column `S₁ = [r₀]` yields `x₁ = A⁻¹ *ᵥ b`
and `A *ᵥ x₁ = b` in a single step. -/
theorem oneStep_exact_normalWeight {A : Matrix n n ℝ} (hA : IsUnit A)
    (b x₀ : n → ℝ) (hr₀ : b - A *ᵥ x₀ ≠ 0) :
    let r₀ := b - A *ᵥ x₀
    let S₁ : Matrix n (Fin 1) ℝ := Matrix.of fun i _ ↦ r₀ i
    x₀ + Matrix.weightedMinNormSol (Aᵀ * A)⁻¹ (S₁ᵀ * A) (S₁ᵀ *ᵥ r₀) = A⁻¹ *ᵥ b ∧
      A *ᵥ (x₀ + Matrix.weightedMinNormSol (Aᵀ * A)⁻¹ (S₁ᵀ * A) (S₁ᵀ *ᵥ r₀)) = b := by
  intro r₀ S₁
  have hS₁_mulVec (u : Fin 1 → ℝ) : S₁ *ᵥ u = u 0 • r₀ := by
    ext i
    simp [S₁, mulVec, dotProduct, mul_comm]
  have hS₁_inj : Function.Injective S₁.mulVec := by
    intro u v huv
    rw [hS₁_mulVec, hS₁_mulVec] at huv
    have h0 : u 0 = v 0 := smul_left_injective ℝ hr₀ huv
    ext j
    simpa [Fin.eq_zero j] using h0
  have hr₀_mem : r₀ ∈ LinearMap.range S₁.mulVecLin := by
    refine ⟨fun _ ↦ 1, ?_⟩
    change S₁ *ᵥ (fun _ ↦ 1) = r₀
    rw [hS₁_mulVec, one_smul]
  have hstep : Matrix.weightedMinNormSol (Aᵀ * A)⁻¹ (S₁ᵀ * A) (S₁ᵀ *ᵥ r₀) = A⁻¹ *ᵥ r₀ :=
    weightedMinNormSol_normalWeight_eq_inv_mulVec hA hS₁_inj hr₀_mem
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hx₁ : x₀ + Matrix.weightedMinNormSol (Aᵀ * A)⁻¹ (S₁ᵀ * A) (S₁ᵀ *ᵥ r₀) = A⁻¹ *ᵥ b := by
    rw [hstep]
    dsimp only [r₀]
    rw [mulVec_sub, mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, one_mulVec, add_sub_cancel]
  refine ⟨hx₁, ?_⟩
  rw [hx₁, mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, one_mulVec]

/-- For nonsingular square `A`, the PLSS update `plssUpdate (normalMatrix A)⁻¹ A S r` under the
normal weight `B = normalMatrix A` equals `(A⁻¹ * S * (Sᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r)`. -/
theorem plssUpdate_normalWeight_eq [Fintype k] [DecidableEq k] {A : Matrix n n ℝ}
    (hA : IsUnit A) (S : Matrix n k ℝ) (r : n → ℝ) :
    plssUpdate (normalMatrix A)⁻¹ A S r =
      (A⁻¹ * S * (Sᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r) := by
  rw [plssUpdate_def, normalMatrix_def]
  exact weightedMinNormSol_normalWeight_eq hA S r

/-- For nonsingular square `A`, full-column-rank sketch `S`, and any residual `r` in the column
space of `S`, `plssUpdate (normalMatrix A)⁻¹ A S r = A⁻¹ *ᵥ r`. -/
theorem plssUpdate_normalWeight_eq_inv_mulVec [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : IsUnit A) {S : Matrix n k ℝ} (hS : Function.Injective S.mulVec)
    {r : n → ℝ} (hr : r ∈ LinearMap.range S.mulVecLin) :
    plssUpdate (normalMatrix A)⁻¹ A S r = A⁻¹ *ᵥ r := by
  rw [plssUpdate_def, normalMatrix_def]
  exact weightedMinNormSol_normalWeight_eq_inv_mulVec hA hS hr

/-- One-step exact termination of `plssIterate` under the normal weight `B = normalMatrix A`: for
nonsingular `A` and nonzero initial residual `residual A b x₀ ≠ 0`, sketching with the single
residual column `S₁ = [residual A b x₀]` yields `plssIterate (normalMatrix A)⁻¹ A S₁ b x₀ =
A⁻¹ *ᵥ b` and exact zero residual in one step. -/
theorem plssIterate_oneStep_exact_normalWeight {A : Matrix n n ℝ} (hA : IsUnit A)
    {b x₀ : n → ℝ} (hr₀ : residual A b x₀ ≠ 0) :
    let S₁ : Matrix n (Fin 1) ℝ := Matrix.of fun i _ ↦ residual A b x₀ i
    plssIterate (normalMatrix A)⁻¹ A S₁ b x₀ = A⁻¹ *ᵥ b ∧
      A *ᵥ plssIterate (normalMatrix A)⁻¹ A S₁ b x₀ = b := by
  intro S₁
  have hr₀' : b - A *ᵥ x₀ ≠ 0 := by rwa [← residual_def]
  have hS₁ : S₁ = Matrix.of fun i _ ↦ (b - A *ᵥ x₀) i := by
    ext i j
    simp [S₁, residual_def]
  rw [plssIterate_def, plssUpdate_def, normalMatrix_def, hS₁, residual_def]
  exact oneStep_exact_normalWeight hA b x₀ hr₀'

end GeneralSquare

/-! ### 3. Algorithm 4 Inexact Inner-Outer Convergence and Errata Counterexamples -/

section Alg4Convergence

variable {m n : Type*} [Fintype n]

/-- Exact residual update identity for an additive step `x + p`:
`b - A *ᵥ (x + p) = (b - A *ᵥ x) - A *ᵥ p`. -/
theorem alg4_residual_update (A : Matrix m n ℝ) (b : m → ℝ) (x p : n → ℝ) :
    b - A *ᵥ (x + p) = (b - A *ᵥ x) - A *ᵥ p := by
  rw [mulVec_add, sub_add_eq_sub_sub]

/-- **Factorial residual decay for inexact inner-outer iterations.**
If `x (k + 1) = x k + p (k + 1)` and each inner solve achieves
`‖r k - A *ᵥ p (k + 1)‖₂ ≤ ‖r k‖₂ / k` for all `k ≥ 1` (with `r k = b - A *ᵥ x k`), then
`‖r k‖₂ ≤ ‖r 1‖₂ / (k - 1)!` for every `k ≥ 1`. -/
theorem alg4_residual_norm_le_factorial [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ)
    (x p : ℕ → n → ℝ)
    (hx : ∀ k ≥ 1, x (k + 1) = x k + p (k + 1))
    (htol : ∀ k ≥ 1,
      ‖WithLp.toLp 2 ((b - A *ᵥ x k) - A *ᵥ p (k + 1))‖ ≤
        ‖WithLp.toLp 2 (b - A *ᵥ x k)‖ / (k : ℝ)) :
    ∀ k ≥ 1,
      ‖WithLp.toLp 2 (b - A *ᵥ x k)‖ ≤
        ‖WithLp.toLp 2 (b - A *ᵥ x 1)‖ / ((k - 1).factorial : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      simp
  | succ k hk ih =>
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
      have hres : b - A *ᵥ x (k + 1) = (b - A *ᵥ x k) - A *ᵥ p (k + 1) := by
        rw [hx k hk, alg4_residual_update]
      have hfac : (((k + 1) - 1).factorial : ℝ) = ((k - 1).factorial : ℝ) * (k : ℝ) := by
        have hnat : k.factorial = k * (k - 1).factorial := by
          have hsub := Nat.sub_add_cancel hk
          have hsucc := Nat.factorial_succ (k - 1)
          rw [hsub] at hsucc
          exact hsucc
        simp only [Nat.add_sub_cancel, hnat, Nat.cast_mul]
        ring
      calc ‖WithLp.toLp 2 (b - A *ᵥ x (k + 1))‖
          = ‖WithLp.toLp 2 ((b - A *ᵥ x k) - A *ᵥ p (k + 1))‖ := by rw [hres]
        _ ≤ ‖WithLp.toLp 2 (b - A *ᵥ x k)‖ / (k : ℝ) := htol k hk
        _ ≤ (‖WithLp.toLp 2 (b - A *ᵥ x 1)‖ / ((k - 1).factorial : ℝ)) / (k : ℝ) :=
            div_le_div_of_nonneg_right ih hkpos.le
        _ = ‖WithLp.toLp 2 (b - A *ᵥ x 1)‖ / (((k + 1) - 1).factorial : ℝ) := by
            rw [div_div, hfac]

/-- **Outer residual convergence for inexact inner-outer iterations.** Under the inner stopping
tolerance `‖r k - A *ᵥ p (k + 1)‖₂ ≤ ‖r k‖₂ / k` for all `k ≥ 1`, the outer residual norms converge
to `0`. -/
theorem alg4_residual_tendsto_zero [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (x p : ℕ → n → ℝ)
    (hx : ∀ k ≥ 1, x (k + 1) = x k + p (k + 1))
    (htol : ∀ k ≥ 1,
      ‖WithLp.toLp 2 ((b - A *ᵥ x k) - A *ᵥ p (k + 1))‖ ≤
        ‖WithLp.toLp 2 (b - A *ᵥ x k)‖ / (k : ℝ)) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (b - A *ᵥ x k)‖) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ alg4_residual_norm_le_factorial A b x p hx htol k hk⟩) ?_
  have hfac_atTop : Tendsto (fun k : ℕ ↦ ((k - 1).factorial : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ (k.factorial : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by exact_mod_cast Nat.self_le_factorial k)
        tendsto_natCast_atTop_atTop
    exact h1.comp (tendsto_sub_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop hfac_atTop

/-- **Inner-loop tolerance attainment for identity-weighted PLSS.** For any consistent linear
subproblem `∃ pStar, A *ᵥ pStar = rhs`, any initial guess `p₀ : n → ℝ`, and any nonnegative
tolerance `0 ≤ ε`, the `B = W = 1` PLSS residual recurrence reaches an inner iterate
`j ≤ min (Fintype.card m) (Fintype.card n)` satisfying
`‖WithLp.toLp 2 (rhs - A *ᵥ (plssResSeq 1 1 A rhs p₀ j).x)‖ ≤ ε`. -/
theorem plssIdentity_inner_exists_tol_step [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {rhs : m → ℝ}
    (hb : ∃ pStar : n → ℝ, A *ᵥ pStar = rhs) (p₀ : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ j ≤ min (Fintype.card m) (Fintype.card n),
      ‖WithLp.toLp 2 (rhs - A *ᵥ (plssResSeq 1 1 A rhs p₀ j).x)‖ ≤ ε := by
  have hW : (1 : Matrix n n ℝ) = (1 : Matrix n n ℝ)⁻¹ :=
    (Matrix.inv_eq_right_inv (Matrix.mul_one 1)).symm
  obtain ⟨j, hj_le, -, -, hj_sol⟩ :=
    plssResSeq_finite_termination_of_posDef Matrix.PosDef.one hW hb p₀
  refine ⟨j, hj_le, ?_⟩
  rw [hj_sol, sub_self, WithLp.toLp_zero, norm_zero]
  exact hε

private lemma norm_toLp_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = @inner ℝ (EuclideanSpace ℝ ι) _ (WithLp.toLp 2 v)
      (WithLp.toLp 2 v) := (real_inner_self_eq_norm_sq (WithLp.toLp 2 v)).symm
  rw [h1, PiLp.inner_apply]
  simp [dotProduct, sq]

private lemma plssIdentity_exists_pos_tol [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {rhs : m → ℝ} (hb : ∃ pStar : n → ℝ, A *ᵥ pStar = rhs)
    (p₀ : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ j : ℕ, 1 ≤ j ∧ ‖WithLp.toLp 2 (plssResSeq 1 1 A rhs p₀ j).r‖ ≤ ε := by
  have hW : (1 : Matrix n n ℝ) = (1 : Matrix n n ℝ)⁻¹ :=
    (Matrix.inv_eq_right_inv (Matrix.mul_one 1)).symm
  obtain ⟨j, -, -, hj_zero, -⟩ :=
    plssResSeq_finite_termination_of_posDef Matrix.PosDef.one hW hb p₀
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · refine ⟨1, le_rfl, ?_⟩
    have hr0 : residual A rhs p₀ = 0 := by simpa [plssResSeq_zero] using hj_zero
    have hr1 : (plssResSeq 1 1 A rhs p₀ 1).r = 0 := by rw [plssResSeq_one]; simp [hr0]
    rw [hr1, WithLp.toLp_zero, norm_zero]
    exact hε
  · refine ⟨j, hj_pos, ?_⟩
    rw [hj_zero, WithLp.toLp_zero, norm_zero]
    exact hε

/-- First-hitting stopping index `j ≥ 1` of the `while ‖r_{k-1}‖ > ε` inner loop for
identity-weighted PLSS (`B = W = 1`), returning `0` only as an unused fallback when the tolerance
predicate is vacuous. -/
noncomputable def plssIdentityStopStep [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (rhs : m → ℝ) (p₀ : n → ℝ) (ε : ℝ) : ℕ := by
  classical
  exact if hex : ∃ j : ℕ, 1 ≤ j ∧ ‖WithLp.toLp 2 (plssResSeq 1 1 A rhs p₀ j).r‖ ≤ ε then
    Nat.find hex
  else 0

/-- Output iterate `x_j` of the early-stopped identity-weighted PLSS inner solver at its
first-hitting stopping index `plssIdentityStopStep A rhs p₀ ε`. -/
noncomputable def plssIdentitySolve [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (rhs : m → ℝ) (p₀ : n → ℝ) (ε : ℝ) : n → ℝ :=
  (plssResSeq 1 1 A rhs p₀ (plssIdentityStopStep A rhs p₀ ε)).x

/-- **First-hitting stopping specification for `plssIdentityStopStep`.** For any consistent linear
subproblem `∃ pStar, A *ᵥ pStar = rhs` and tolerance `0 ≤ ε`, `j = plssIdentityStopStep A rhs p₀ ε`
satisfies `1 ≤ j`, `j ≤ max 1 (min (Fintype.card m) (Fintype.card n))`, `‖r_j‖₂ ≤ ε`, and strict
exceedance `ε < ‖r_i‖₂` for every earlier inner step `1 ≤ i < j`. -/
theorem plssIdentityStopStep_spec [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {rhs : m → ℝ} (hb : ∃ pStar : n → ℝ, A *ᵥ pStar = rhs)
    (p₀ : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    let j := plssIdentityStopStep A rhs p₀ ε
    1 ≤ j ∧
      j ≤ max 1 (min (Fintype.card m) (Fintype.card n)) ∧
      ‖WithLp.toLp 2 (plssResSeq 1 1 A rhs p₀ j).r‖ ≤ ε ∧
      ∀ i : ℕ, 1 ≤ i → i < j → ε < ‖WithLp.toLp 2 (plssResSeq 1 1 A rhs p₀ i).r‖ := by
  classical
  have hex := plssIdentity_exists_pos_tol hb p₀ hε
  have hdef : plssIdentityStopStep A rhs p₀ ε = Nat.find hex := by
    simp only [plssIdentityStopStep, hex, ↓reduceDIte]
  obtain ⟨j0, hj0_le, -, -, hj0_sol⟩ :=
    plssResSeq_finite_termination_of_posDef Matrix.PosDef.one
      ((Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix n n ℝ))).symm) hb p₀
  have hj_spec := Nat.find_spec hex
  have hj_le_max : Nat.find hex ≤ max 1 (min (Fintype.card m) (Fintype.card n)) := by
    rcases Nat.eq_zero_or_pos j0 with rfl | hj0_pos
    · have h1 : 1 ≤ (1 : ℕ) ∧ ‖WithLp.toLp 2 (plssResSeq 1 1 A rhs p₀ 1).r‖ ≤ ε := by
        refine ⟨le_rfl, ?_⟩
        have hr0 : residual A rhs p₀ = 0 := by
          rw [residual_def, show p₀ = (plssResSeq 1 1 A rhs p₀ 0).x from rfl, hj0_sol, sub_self]
        have hr1 : (plssResSeq 1 1 A rhs p₀ 1).r = 0 := by rw [plssResSeq_one]; simp [hr0]
        rw [hr1, WithLp.toLp_zero, norm_zero]
        exact hε
      exact (Nat.find_min' hex h1).trans (le_max_left _ _)
    · have hj0_ok : 1 ≤ j0 ∧ ‖WithLp.toLp 2 (plssResSeq 1 1 A rhs p₀ j0).r‖ ≤ ε := by
        refine ⟨hj0_pos, ?_⟩
        rw [plssResSeq_residual 1 1 A rhs p₀ j0, residual_def, hj0_sol, sub_self,
          WithLp.toLp_zero, norm_zero]
        exact hε
      exact (Nat.find_min' hex hj0_ok).trans (hj0_le.trans (le_max_right _ _))
  refine ⟨hdef.symm ▸ hj_spec.1, hdef.symm ▸ hj_le_max, hdef.symm ▸ hj_spec.2,
    fun i hi1 hilt ↦ ?_⟩
  have hnot := Nat.find_min hex (hdef ▸ hilt)
  push Not at hnot
  exact hnot hi1

/-- **Residual accuracy of `plssIdentitySolve`.** For any consistent linear subproblem
`∃ pStar, A *ᵥ pStar = rhs` and tolerance `0 ≤ ε`, `plssIdentitySolve A rhs p₀ ε` satisfies
`‖WithLp.toLp 2 (rhs - A *ᵥ plssIdentitySolve A rhs p₀ ε)‖ ≤ ε`. -/
theorem plssIdentitySolve_spec [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {rhs : m → ℝ} (hb : ∃ pStar : n → ℝ, A *ᵥ pStar = rhs)
    (p₀ : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖WithLp.toLp 2 (rhs - A *ᵥ plssIdentitySolve A rhs p₀ ε)‖ ≤ ε := by
  have hspec := (plssIdentityStopStep_spec hb p₀ hε).2.2.1
  rwa [plssResSeq_residual 1 1 A rhs p₀ _, residual_def] at hspec

/-- Explicit outer iterate-and-update sequence `(x_k, p_k)` of the warm-started nested inner-outer
PLSS iteration, calling `plssIdentitySolve` with initial tolerance `ε₀` from `0` at `k = 1` and
tolerance `‖r_k‖₂ / k` from warm start `(8 / 10) • p_k` for `k + 1` (`k ≥ 1`). -/
noncomputable def plssAlg4Seq [DecidableEq n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) (ε₀ : ℝ) :
    ℕ → (n → ℝ) × (n → ℝ)
  | 0 => (x₀, 0)
  | 1 =>
    let r₀ := residual A b x₀
    let p₁ := plssIdentitySolve A r₀ 0 ε₀
    (x₀ + p₁, p₁)
  | k + 2 =>
    let prev := plssAlg4Seq A b x₀ ε₀ (k + 1)
    let rk := residual A b prev.1
    let tol := ‖WithLp.toLp 2 rk‖ / ((k + 1 : ℕ) : ℝ)
    let pNext := plssIdentitySolve A rk ((8 / 10 : ℝ) • prev.2) tol
    (prev.1 + pNext, pNext)

@[simp]
theorem plssAlg4Seq_zero [DecidableEq n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) (ε₀ : ℝ) :
    plssAlg4Seq A b x₀ ε₀ 0 = (x₀, 0) := rfl

/-- Step-1 characterization of `plssAlg4Seq`: for nonsingular `A` and `0 ≤ ε₀`, `p₁` is produced by
`plssIdentitySolve A (residual A b x₀) 0 ε₀` at the first-hitting inner step `j ≥ 1` and satisfies
`‖b - A *ᵥ x₁‖₂ ≤ ε₀`. -/
theorem plssAlg4Seq_step_one [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A)
    (b x₀ : n → ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    let s₁ := plssAlg4Seq A b x₀ ε₀ 1
    let r₀ := residual A b x₀
    let j := plssIdentityStopStep A r₀ 0 ε₀
    1 ≤ j ∧ j ≤ max 1 (Fintype.card n) ∧
      s₁.2 = plssIdentitySolve A r₀ 0 ε₀ ∧
      s₁.1 = x₀ + s₁.2 ∧
      ‖WithLp.toLp 2 (b - A *ᵥ s₁.1)‖ ≤ ε₀ ∧
      ∀ i : ℕ, 1 ≤ i → i < j → ε₀ < ‖WithLp.toLp 2 (plssResSeq 1 1 A r₀ 0 i).r‖ := by
  intro s₁ r₀ j
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hcons : ∃ pStar : n → ℝ, A *ᵥ pStar = r₀ :=
    ⟨A⁻¹ *ᵥ r₀, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, one_mulVec]⟩
  obtain ⟨hj1, hj_max, hj_tol, hj_min⟩ := plssIdentityStopStep_spec hcons 0 hε₀
  rw [min_self] at hj_max
  refine ⟨hj1, hj_max, rfl, rfl, ?_, hj_min⟩
  have hres : b - A *ᵥ s₁.1 = r₀ - A *ᵥ plssIdentitySolve A r₀ 0 ε₀ := by
    change b - A *ᵥ (x₀ + plssIdentitySolve A r₀ 0 ε₀) = _
    rw [alg4_residual_update]; rfl
  rw [hres]
  exact plssIdentitySolve_spec hcons 0 hε₀

/-- Inductive outer-step characterization of `plssAlg4Seq` for `k ≥ 1`. -/
theorem plssAlg4Seq_step_succ [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A)
    (b x₀ : n → ℝ) (ε₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let prev := plssAlg4Seq A b x₀ ε₀ k
    let next := plssAlg4Seq A b x₀ ε₀ (k + 1)
    let rk := residual A b prev.1
    let tol := ‖WithLp.toLp 2 rk‖ / (k : ℝ)
    let j := plssIdentityStopStep A rk ((8 / 10 : ℝ) • prev.2) tol
    1 ≤ j ∧ j ≤ max 1 (Fintype.card n) ∧
      next.2 = plssIdentitySolve A rk ((8 / 10 : ℝ) • prev.2) tol ∧
      next.1 = prev.1 + next.2 ∧
      ‖WithLp.toLp 2 ((b - A *ᵥ prev.1) - A *ᵥ next.2)‖ ≤
        ‖WithLp.toLp 2 (b - A *ᵥ prev.1)‖ / (k : ℝ) ∧
      ∀ i : ℕ, 1 ≤ i → i < j →
        tol < ‖WithLp.toLp 2 (plssResSeq 1 1 A rk ((8 / 10 : ℝ) • prev.2) i).r‖ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro prev next rk tol j
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hcons : ∃ pStar : n → ℝ, A *ᵥ pStar = rk :=
    ⟨A⁻¹ *ᵥ rk, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, one_mulVec]⟩
  have htol : 0 ≤ tol := by positivity
  obtain ⟨hj1, hj_max, -, hj_min⟩ :=
    plssIdentityStopStep_spec hcons ((8 / 10 : ℝ) • prev.2) htol
  rw [min_self] at hj_max
  refine ⟨hj1, hj_max, rfl, rfl, ?_, hj_min⟩
  have hsolve := plssIdentitySolve_spec hcons ((8 / 10 : ℝ) • prev.2) htol
  have hnext2 : next.2 = plssIdentitySolve A rk ((8 / 10 : ℝ) • prev.2) tol := rfl
  rw [hnext2, ← residual_def]
  exact hsolve

/-- **Factorial outer residual decay of `plssAlg4Seq`.** For any nonsingular square matrix `A`,
`b x₀ : n → ℝ`, and `ε₀ : ℝ`, `‖b - A *ᵥ (plssAlg4Seq A b x₀ ε₀ k).1‖₂ ≤ ‖b - A *ᵥ x₁‖₂ / (k - 1)!`
for all `k ≥ 1`. -/
theorem plssAlg4Seq_residual_norm_le_factorial [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A)
    (b x₀ : n → ℝ) (ε₀ : ℝ) :
    ∀ k ≥ 1,
      ‖WithLp.toLp 2 (b - A *ᵥ (plssAlg4Seq A b x₀ ε₀ k).1)‖ ≤
        ‖WithLp.toLp 2 (b - A *ᵥ (plssAlg4Seq A b x₀ ε₀ 1).1)‖ / ((k - 1).factorial : ℝ) :=
  alg4_residual_norm_le_factorial A b
    (fun k ↦ (plssAlg4Seq A b x₀ ε₀ k).1)
    (fun k ↦ (plssAlg4Seq A b x₀ ε₀ k).2)
    (fun _ hk ↦ (plssAlg4Seq_step_succ hA b x₀ ε₀ hk).2.2.2.1)
    (fun _ hk ↦ (plssAlg4Seq_step_succ hA b x₀ ε₀ hk).2.2.2.2.1)

/-- **Global outer residual convergence of `plssAlg4Seq`.** For any nonsingular square matrix `A`,
`b x₀ : n → ℝ`, and `ε₀ : ℝ`, the outer residual norms `‖b - A *ᵥ (plssAlg4Seq A b x₀ ε₀ k).1‖₂`
converge to `0` as `k → ∞`. -/
theorem plssAlg4Seq_residual_tendsto_zero [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A)
    (b x₀ : n → ℝ) (ε₀ : ℝ) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (b - A *ᵥ (plssAlg4Seq A b x₀ ε₀ k).1)‖) atTop (𝓝 0) :=
  alg4_residual_tendsto_zero A b
    (fun k ↦ (plssAlg4Seq A b x₀ ε₀ k).1)
    (fun k ↦ (plssAlg4Seq A b x₀ ε₀ k).2)
    (fun _ hk ↦ (plssAlg4Seq_step_succ hA b x₀ ε₀ hk).2.2.2.1)
    (fun _ hk ↦ (plssAlg4Seq_step_succ hA b x₀ ε₀ hk).2.2.2.2.1)

/-- **Existential summary of inner-outer convergence via `plssAlg4Seq`.** When `n` is nonempty
(or more generally whenever `max 1 (Fintype.card n)` bounds the inner stopping step; over nonempty
`n`, `max 1 (Fintype.card n) = Fintype.card n`), `plssAlg4Seq` furnishes outer iterates and updates
using `plssIdentitySolve` whose residuals converge to `0`. -/
theorem exists_alg4_seq_tendsto_zero [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : IsUnit A) (b x₀ : n → ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∃ x p : ℕ → n → ℝ,
      x 0 = x₀ ∧
      (∃ j ≤ Fintype.card n,
        1 ≤ j ∧
        p 1 = (plssResSeq 1 1 A (residual A b x₀) 0 j).x ∧
        x 1 = x 0 + p 1 ∧
        ‖WithLp.toLp 2 (b - A *ᵥ x 1)‖ ≤ ε₀ ∧
        ∀ i : ℕ, 1 ≤ i → i < j →
          ε₀ < ‖WithLp.toLp 2 (plssResSeq 1 1 A (residual A b x₀) 0 i).r‖) ∧
      (∀ k ≥ 1,
        x (k + 1) = x k + p (k + 1) ∧
        ∃ j ≤ Fintype.card n,
          1 ≤ j ∧
          p (k + 1) =
            (plssResSeq 1 1 A (residual A b (x k)) ((8 / 10 : ℝ) • p k) j).x ∧
          ‖WithLp.toLp 2 ((b - A *ᵥ x k) - A *ᵥ p (k + 1))‖ ≤
            ‖WithLp.toLp 2 (b - A *ᵥ x k)‖ / (k : ℝ) ∧
          ∀ i : ℕ, 1 ≤ i → i < j →
            ‖WithLp.toLp 2 (b - A *ᵥ x k)‖ / (k : ℝ) <
              ‖WithLp.toLp 2 (plssResSeq 1 1 A (residual A b (x k)) ((8 / 10 : ℝ) • p k) i).r‖) ∧
      Tendsto (fun k ↦ ‖WithLp.toLp 2 (b - A *ᵥ x k)‖) atTop (𝓝 0) := by
  have hmax : max 1 (Fintype.card n) = Fintype.card n :=
    max_eq_right (Nat.succ_le_of_lt Fintype.card_pos)
  refine ⟨fun k ↦ (plssAlg4Seq A b x₀ ε₀ k).1, fun k ↦ (plssAlg4Seq A b x₀ ε₀ k).2, rfl, ?_,
    fun k hk ↦ ?_, plssAlg4Seq_residual_tendsto_zero hA b x₀ ε₀⟩
  · obtain ⟨hj1, hj_max, hp1, hx1, htol1, hmin1⟩ := plssAlg4Seq_step_one hA b x₀ hε₀
    exact ⟨plssIdentityStopStep A (residual A b x₀) 0 ε₀, hmax ▸ hj_max, hj1, hp1, hx1, htol1,
      hmin1⟩
  · obtain ⟨hj1, hj_max, hp_next, hx_next, htol_next, hmin_next⟩ :=
      plssAlg4Seq_step_succ hA b x₀ ε₀ hk
    refine ⟨hx_next, plssIdentityStopStep A (residual A b (plssAlg4Seq A b x₀ ε₀ k).1)
      ((8 / 10 : ℝ) • (plssAlg4Seq A b x₀ ε₀ k).2)
      (‖WithLp.toLp 2 (residual A b (plssAlg4Seq A b x₀ ε₀ k).1)‖ / (k : ℝ)),
      hmax ▸ hj_max, hj1, hp_next, htol_next, ?_⟩
    simpa only [residual_def] using hmin_next

end Alg4Convergence

section ErrataCounterexamples

variable {n : Type*} [Fintype n]

/-- Repaired single-step direction update for identity-weighted PLSS (`B = 1`):
`p_k = β_{k-1} p_{k-1} + γ_{k-1} y_{k-1}`, where `y_{k-1} = Aᵀ r_{k-1}`. -/
noncomputable def plssIdentityStepDir (pPrev rPrev yPrev : n → ℝ) : n → ℝ :=
  let θ := pPrev ⬝ᵥ pPrev
  let φ := yPrev ⬝ᵥ yPrev
  let ω := rPrev ⬝ᵥ rPrev
  let β := 1 / (θ * φ / (ω * ω) - 1)
  let γ := (θ / ω) * β
  β • pPrev + γ • yPrev

/-- Definitional formula for `plssIdentityStepDir`. -/
theorem plssIdentityStepDir_def (pPrev rPrev yPrev : n → ℝ) :
    plssIdentityStepDir pPrev rPrev yPrev =
      (1 / ((pPrev ⬝ᵥ pPrev) * (yPrev ⬝ᵥ yPrev) / ((rPrev ⬝ᵥ rPrev) * (rPrev ⬝ᵥ rPrev)) - 1)) •
          pPrev +
        (((pPrev ⬝ᵥ pPrev) / (rPrev ⬝ᵥ rPrev)) *
          (1 / ((pPrev ⬝ᵥ pPrev) * (yPrev ⬝ᵥ yPrev) /
            ((rPrev ⬝ᵥ rPrev) * (rPrev ⬝ᵥ rPrev)) - 1))) • yPrev := rfl

/-- Exact agreement between the `B = W = 1` PLSS residual recurrence `plssResSeq 1 1 A b p₀` at
step `k + 2` and the repaired step-direction formula `plssIdentityStepDir`. -/
theorem plssResSeq_identity_add_two_p [DecidableEq n] (A : Matrix n n ℝ) (b p₀ : n → ℝ) (k : ℕ) :
    (plssResSeq 1 1 A b p₀ (k + 2)).p =
      plssIdentityStepDir (plssResSeq 1 1 A b p₀ (k + 1)).p (plssResSeq 1 1 A b p₀ (k + 1)).r
        (Aᵀ *ᵥ (plssResSeq 1 1 A b p₀ (k + 1)).r) := by
  rw [plssResSeq_add_two]
  dsimp only
  rw [Matrix.one_mulVec, Matrix.one_mulVec, plssResGamma_def, plssResBeta_def,
    plssIdentityStepDir_def]

/-- Untransposed residual-direction variant `p_k = β_{k-1} p_{k-1} + γ_{k-1} r_{k-1}` (using
`r_{k-1}` instead of `y_{k-1} = Aᵀ r_{k-1}`). -/
noncomputable def plssIdentityLiteralStepDir (pPrev rPrev yPrev : n → ℝ) : n → ℝ :=
  let θ := pPrev ⬝ᵥ pPrev
  let φ := yPrev ⬝ᵥ yPrev
  let ω := rPrev ⬝ᵥ rPrev
  let β := 1 / (θ * φ / (ω * ω) - 1)
  let γ := (θ / ω) * β
  β • pPrev + γ • rPrev

/-- Definitional formula for `plssIdentityLiteralStepDir`. -/
theorem plssIdentityLiteralStepDir_def (pPrev rPrev yPrev : n → ℝ) :
    plssIdentityLiteralStepDir pPrev rPrev yPrev =
      (1 / ((pPrev ⬝ᵥ pPrev) * (yPrev ⬝ᵥ yPrev) / ((rPrev ⬝ᵥ rPrev) * (rPrev ⬝ᵥ rPrev)) - 1)) •
          pPrev +
        (((pPrev ⬝ᵥ pPrev) / (rPrev ⬝ᵥ rPrev)) *
          (1 / ((pPrev ⬝ᵥ pPrev) * (yPrev ⬝ᵥ yPrev) /
            ((rPrev ⬝ᵥ rPrev) * (rPrev ⬝ᵥ rPrev)) - 1))) • rPrev := rfl

/-- **Untransposed residual-direction counterexample on `Fin 2`.** On the nonsingular `2 × 2`
system `A = ![![1, 0], ![1, 1]]`, `b = ![1, 0]`, `x₀ = 0`, the `B = 1` step using `y₁ = Aᵀ *ᵥ r₁`
achieves exact termination `r₂ = 0` and residual orthogonality `r₀ ⬝ᵥ r₂ = 0`, whereas replacing
`y₁` by `r₁` yields `r₂ = ![-1, -1] ≠ 0` and `r₀ ⬝ᵥ r₂ = -1 ≠ 0`. -/
theorem plss_fig2_literal_fails_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let b : Fin 2 → ℝ := ![1, 0]
    let x₀ : Fin 2 → ℝ := 0
    let r₀ : Fin 2 → ℝ := b - A *ᵥ x₀
    let y₀ : Fin 2 → ℝ := Aᵀ *ᵥ r₀
    let p₁ : Fin 2 → ℝ := ((r₀ ⬝ᵥ r₀) / (y₀ ⬝ᵥ y₀)) • y₀
    let r₁ : Fin 2 → ℝ := r₀ - A *ᵥ p₁
    let y₁ : Fin 2 → ℝ := Aᵀ *ᵥ r₁
    let r₂Repaired : Fin 2 → ℝ := r₁ - A *ᵥ plssIdentityStepDir p₁ r₁ y₁
    let r₂Literal : Fin 2 → ℝ := r₁ - A *ᵥ plssIdentityLiteralStepDir p₁ r₁ y₁
    IsUnit A ∧
      r₂Repaired = 0 ∧ r₀ ⬝ᵥ r₂Repaired = 0 ∧
      r₂Literal = ![-1, -1] ∧ r₂Literal ≠ 0 ∧
      r₀ ⬝ᵥ r₂Literal = -1 ∧ r₀ ⬝ᵥ r₂Literal ≠ 0 := by
  intro A b x₀ r₀ y₀ p₁ r₁ y₁ r₂Repaired r₂Literal
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [A]
  have hr₀ : r₀ = ![1, 0] := by
    ext i
    fin_cases i <;> simp [r₀, b, x₀]
  have hy₀ : y₀ = ![1, 0] := by
    ext i
    fin_cases i <;> simp [y₀, A, hr₀]
  have hp₁ : p₁ = ![1, 0] := by
    have hdot_r₀ : r₀ ⬝ᵥ r₀ = 1 := by simp [hr₀, dotProduct, Fin.sum_univ_two]
    have hdot_y₀ : y₀ ⬝ᵥ y₀ = 1 := by simp [hy₀, dotProduct, Fin.sum_univ_two]
    dsimp only [p₁]
    rw [hdot_r₀, hdot_y₀, div_one, one_smul, hy₀]
  have hr₁ : r₁ = ![0, -1] := by
    dsimp only [r₁]
    rw [hr₀, hp₁]
    ext i
    fin_cases i <;> simp [A]
  have hy₁ : y₁ = ![-1, -1] := by
    dsimp only [y₁]
    rw [hr₁]
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hθ : p₁ ⬝ᵥ p₁ = 1 := by simp [hp₁, dotProduct, Fin.sum_univ_two]
  have hφ : y₁ ⬝ᵥ y₁ = 2 := by
    simp [hy₁, dotProduct, Fin.sum_univ_two]
    norm_num
  have hω : r₁ ⬝ᵥ r₁ = 1 := by simp [hr₁, dotProduct, Fin.sum_univ_two]
  have hp₂Rep : plssIdentityStepDir p₁ r₁ y₁ = ![0, -1] := by
    rw [plssIdentityStepDir_def, hθ, hφ, hω]
    ext i
    fin_cases i <;> norm_num [hp₁, hy₁]
  have hp₂Lit : plssIdentityLiteralStepDir p₁ r₁ y₁ = ![1, -1] := by
    rw [plssIdentityLiteralStepDir_def, hθ, hφ, hω]
    ext i
    fin_cases i <;> norm_num [hp₁, hr₁]
  have hr₂Rep : r₂Repaired = 0 := by
    dsimp only [r₂Repaired]
    rw [hp₂Rep, hr₁]
    ext i
    fin_cases i <;> simp [A]
  have hr₂Lit : r₂Literal = ![-1, -1] := by
    dsimp only [r₂Literal]
    rw [hp₂Lit, hr₁]
    ext i
    fin_cases i <;> simp [A]
  have hr₂Lit_ne : r₂Literal ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [hr₂Lit] at h0
  have hdot_rep : r₀ ⬝ᵥ r₂Repaired = 0 := by simp [hr₂Rep]
  have hdot_lit : r₀ ⬝ᵥ r₂Literal = -1 := by
    simp [hr₀, hr₂Lit, dotProduct, Fin.sum_univ_two]
  exact ⟨hA, hr₂Rep, hdot_rep, hr₂Lit, hr₂Lit_ne, hdot_lit, by norm_num [hdot_lit]⟩

/-- **Initial subproblem right-hand-side counterexample on `Fin 2`.** On `A = 1`, `b = ![1, 0]`,
`x₀ = ![1, 0]` (so `r₀ = 0`), solving `A *ᵥ p₁ = b` gives `x₁ = x₀ + p₁ = ![2, 0]` with
`A *ᵥ x₁ ≠ b`, whereas solving `A *ᵥ p₁ = r₀` preserves `x₁ = ![1, 0]` with `A *ᵥ x₁ = b`. -/
theorem alg4_step1_literal_rhs_fails :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![1, 0]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let r₀ : Fin 2 → ℝ := b - A *ᵥ x₀
    let p₁Literal : Fin 2 → ℝ := A⁻¹ *ᵥ b
    let p₁Repaired : Fin 2 → ℝ := A⁻¹ *ᵥ r₀
    IsUnit A ∧ r₀ = 0 ∧
      A *ᵥ p₁Literal = b ∧ x₀ + p₁Literal = ![2, 0] ∧ A *ᵥ (x₀ + p₁Literal) ≠ b ∧
      A *ᵥ p₁Repaired = r₀ ∧ x₀ + p₁Repaired = ![1, 0] ∧ A *ᵥ (x₀ + p₁Repaired) = b := by
  intro A b x₀ r₀ p₁Literal p₁Repaired
  have hA : IsUnit A := isUnit_one
  have hr₀ : r₀ = 0 := by simp [r₀, A, b, x₀]
  have hp₁Lit : p₁Literal = ![1, 0] := by simp [p₁Literal, A, b]
  have hp₁Rep : p₁Repaired = 0 := by simp [p₁Repaired, A, hr₀]
  have hx₁Lit : x₀ + p₁Literal = ![2, 0] := by
    rw [hp₁Lit]
    ext i
    fin_cases i <;> norm_num [x₀]
  have hAx₁Lit : A *ᵥ (x₀ + p₁Literal) ≠ b := by
    rw [hx₁Lit]
    intro h
    have h0 := congrFun h 0
    norm_num [A, b] at h0
  have hx₁Rep : x₀ + p₁Repaired = ![1, 0] := by simp [hp₁Rep, x₀]
  refine ⟨hA, hr₀, ?_, hx₁Lit, hAx₁Lit, ?_, hx₁Rep, ?_⟩
  · simp [p₁Literal, A]
  · simp [p₁Repaired, A]
  · simp [hx₁Rep, A, b]

/-- **Concrete nonsymmetric `Fin 2` witness for normal-weight PLSS and early-stopped
`plssAlg4Seq`.** On nonsymmetric, nonsingular `A = ![![2, 1], ![0, 1]]` with `b = ![3, 1]` and
`x₀ = 0`:
1. `plssIterate (normalMatrix A)⁻¹ A S₁ b x₀` reaches `A⁻¹ *ᵥ b` in one exact step;
2. with loose initial tolerance `ε₀ = 1`, `plssIdentityStopStep A (residual A b x₀) 0 1 = 1`, so
   `plssAlg4Seq A b x₀ 1 1` stops early at an inexact outer iterate `(plssAlg4Seq A b x₀ 1 1).1 ≠
   A⁻¹ *ᵥ b` (`b - A *ᵥ x₁ ≠ 0`), while `‖b - A *ᵥ (plssAlg4Seq A b x₀ 1 k).1‖₂ → 0`;
3. with tight tolerance, `plssResSeq 1 1 A (residual A b x₀) 0` has nonzero residual at step `1`
   and exact zero residual at step `2` with `A *ᵥ (x₀ + p) = b`. -/
theorem alg4_nonsymmetric_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
    let b : Fin 2 → ℝ := ![3, 1]
    let x₀ : Fin 2 → ℝ := 0
    let S₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ residual A b x₀ i
    ¬ A.IsSymm ∧ IsUnit A ∧ residual A b x₀ ≠ 0 ∧
      plssIterate (normalMatrix A)⁻¹ A S₁ b x₀ = A⁻¹ *ᵥ b ∧
      A *ᵥ plssIterate (normalMatrix A)⁻¹ A S₁ b x₀ = b ∧
      plssIdentityStopStep A (residual A b x₀) 0 1 = 1 ∧
      (plssAlg4Seq A b x₀ 1 1).1 ≠ A⁻¹ *ᵥ b ∧
      b - A *ᵥ (plssAlg4Seq A b x₀ 1 1).1 ≠ 0 ∧
      Tendsto (fun k ↦ ‖WithLp.toLp 2 (b - A *ᵥ (plssAlg4Seq A b x₀ 1 k).1)‖) atTop (𝓝 0) ∧
      (plssResSeq 1 1 A (residual A b x₀) 0 1).r ≠ 0 ∧
      (plssResSeq 1 1 A (residual A b x₀) 0 2).r = 0 ∧
      A *ᵥ (x₀ + (plssResSeq 1 1 A (residual A b x₀) 0 2).x) = b := by
  intro A b x₀ S₁
  have hnsymm : ¬ A.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 1) 0
    norm_num [A] at h01
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [A]
  have hr₀_eq : residual A b x₀ = ![3, 1] := by
    rw [residual_def]
    ext i
    fin_cases i <;> simp [b, x₀]
  have hr₀ : residual A b x₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (hr₀_eq.symm.trans h) 0
    norm_num at h0
  obtain ⟨hx₁, hAx₁⟩ := plssIterate_oneStep_exact_normalWeight hA hr₀
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hcons : ∃ pStar : Fin 2 → ℝ, A *ᵥ pStar = residual A b x₀ :=
    ⟨A⁻¹ *ᵥ residual A b x₀, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, one_mulVec]⟩
  have hs1_r_eq : (plssResSeq 1 1 A (residual A b x₀) 0 1).r = ![-1 / 13, 3 / 13] := by
    rw [hr₀_eq, plssResSeq_one]; dsimp only
    rw [residual_zero, Matrix.one_mulVec]
    have hy0 : Aᵀ *ᵥ (![3, 1] : Fin 2 → ℝ) = ![6, 4] := by
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hy0]
    ext i; fin_cases i <;> simp [A, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hs1_r_ne : (plssResSeq 1 1 A (residual A b x₀) 0 1).r ≠ 0 := by
    rw [hs1_r_eq]; intro h; have h0 := congrFun h 0; norm_num at h0
  have hs1_norm_le : ‖WithLp.toLp 2 (plssResSeq 1 1 A (residual A b x₀) 0 1).r‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 (plssResSeq 1 1 A (residual A b x₀) 0 1).r‖ ^ 2 ≤ 1 := by
      rw [norm_toLp_sq_eq_dotProduct, hs1_r_eq]
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (plssResSeq 1 1 A (residual A b x₀) 0 1).r)]
  have hstop1 : plssIdentityStopStep A (residual A b x₀) 0 1 = 1 := by
    obtain ⟨hj1, -, -, hj_min⟩ := plssIdentityStopStep_spec hcons 0 (by norm_num : (0 : ℝ) ≤ 1)
    by_contra hne
    have hgt : 1 < plssIdentityStopStep A (residual A b x₀) 0 1 := by omega
    exact not_lt_of_ge hs1_norm_le (hj_min 1 le_rfl hgt)
  have hres_alg4_1 : b - A *ᵥ (plssAlg4Seq A b x₀ 1 1).1 =
      (plssResSeq 1 1 A (residual A b x₀) 0 1).r := by
    change b - A *ᵥ (x₀ + plssIdentitySolve A (residual A b x₀) 0 1) = _
    rw [plssIdentitySolve, hstop1, alg4_residual_update,
      plssResSeq_residual 1 1 A (residual A b x₀) 0 1]
    rfl
  have hres_alg4_ne : b - A *ᵥ (plssAlg4Seq A b x₀ 1 1).1 ≠ 0 := hres_alg4_1.symm ▸ hs1_r_ne
  have hx1_ne_inv : (plssAlg4Seq A b x₀ 1 1).1 ≠ A⁻¹ *ᵥ b := fun heq ↦ by
    apply hres_alg4_ne
    rw [heq, mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, one_mulVec, sub_self]
  have hW : (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ :=
    (Matrix.inv_eq_right_inv (Matrix.mul_one 1)).symm
  obtain ⟨k, hk_le, -, hk_zero, hk_sol⟩ :=
    plssResSeq_finite_termination_of_posDef Matrix.PosDef.one hW hcons 0
  rw [min_self] at hk_le
  have hk_ne_0 : k ≠ 0 := fun h ↦ by subst h; exact hr₀ (by simpa using hk_zero)
  have hk_ne_1 : k ≠ 1 := fun h ↦ by subst h; exact hs1_r_ne hk_zero
  have hk_eq_2 : k = 2 := by
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    omega
  subst hk_eq_2
  refine ⟨hnsymm, hA, hr₀, hx₁, hAx₁, hstop1, hx1_ne_inv, hres_alg4_ne,
    plssAlg4Seq_residual_tendsto_zero hA b x₀ 1, hs1_r_ne, hk_zero, ?_⟩
  simpa [x₀] using hk_sol

end ErrataCounterexamples

/-! ### 4. Performance Profiles -/

section PerformanceProfiles

variable {P S : Type*}

/-- Classical Dolan–Moré performance ratio `t p s / min_i t p i` for problem `p` and solver `s`. -/
noncomputable def perfRatio [Fintype S] [Nonempty S] (t : P → S → ℝ) (p : P) (s : S) : ℝ :=
  t p s / Finset.univ.inf' Finset.univ_nonempty (t p)

/-- Definitional formula for `perfRatio`. -/
theorem perfRatio_def [Fintype S] [Nonempty S] (t : P → S → ℝ) (p : P) (s : S) :
    perfRatio t p s = t p s / Finset.univ.inf' Finset.univ_nonempty (t p) := rfl

/-- Extended performance ratio `t p s / min_{i ≠ s} t p i` comparing solver `s` against the best
competing solver on problem `p`. -/
noncomputable def extendedPerfRatio [Fintype S] [DecidableEq S] (t : P → S → ℝ) (p : P) (s : S)
    (h : (Finset.univ.erase s).Nonempty) : ℝ :=
  t p s / (Finset.univ.erase s).inf' h (t p)

/-- Definitional formula for `extendedPerfRatio`. -/
theorem extendedPerfRatio_def [Fintype S] [DecidableEq S] (t : P → S → ℝ) (p : P) (s : S)
    (h : (Finset.univ.erase s).Nonempty) :
    extendedPerfRatio t p s h = t p s / (Finset.univ.erase s).inf' h (t p) := rfl

/-- Performance profile `ρ_s(τ) = card { p | π p s ≤ τ } / card P` for performance ratios `π`,
solver `s`, and threshold `τ`. -/
noncomputable def perfProfile [Fintype P] (π : P → S → ℝ) (s : S) (τ : ℝ) : ℝ :=
  ((Finset.univ.filter fun p ↦ π p s ≤ τ).card : ℝ) / (Fintype.card P : ℝ)

/-- Definitional formula for `perfProfile`. -/
theorem perfProfile_def [Fintype P] (π : P → S → ℝ) (s : S) (τ : ℝ) :
    perfProfile π s τ =
      ((Finset.univ.filter fun p ↦ π p s ≤ τ).card : ℝ) / (Fintype.card P : ℝ) := rfl

/-- Every performance profile value is nonnegative. -/
theorem perfProfile_nonneg [Fintype P] (π : P → S → ℝ) (s : S) (τ : ℝ) :
    0 ≤ perfProfile π s τ := by
  rw [perfProfile_def]
  positivity

/-- Every performance profile value is at most `1`. -/
theorem perfProfile_le_one [Fintype P] (π : P → S → ℝ) (s : S) (τ : ℝ) :
    perfProfile π s τ ≤ 1 := by
  rw [perfProfile_def]
  rcases Nat.eq_zero_or_pos (Fintype.card P) with hcard | hcard
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast hcard
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (Finset.univ : Finset P) (fun p ↦ π p s ≤ τ)

/-- For fixed performance ratios `π` and solver `s`, the performance profile `τ ↦ perfProfile π s τ`
is monotone nondecreasing. -/
theorem perfProfile_mono [Fintype P] (π : P → S → ℝ) (s : S) :
    Monotone (perfProfile π s) := by
  intro τ₁ τ₂ hle
  rw [perfProfile_def, perfProfile_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : (Finset.univ.filter fun p ↦ π p s ≤ τ₁) ⊆ (Finset.univ.filter fun p ↦ π p s ≤ τ₂) :=
    fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans hle⟩
  exact_mod_cast Finset.card_le_card hsub

/-- On a nonempty problem set `P`, if `π p s ≤ τ` for every problem `p`, then
`perfProfile π s τ = 1`. -/
theorem perfProfile_eq_one_of_forall_le [Fintype P] [Nonempty P] {π : P → S → ℝ} {s : S} {τ : ℝ}
    (h : ∀ p : P, π p s ≤ τ) :
    perfProfile π s τ = 1 := by
  rw [perfProfile_def]
  have hfilt : (Finset.univ.filter fun p : P ↦ π p s ≤ τ) = Finset.univ :=
    Finset.filter_true_of_mem fun p _ ↦ h p
  rw [hfilt, Finset.card_univ]
  have hne : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self hne

/-- For strictly positive solver metrics `t p i > 0`, the classical performance ratio satisfies
`1 ≤ perfRatio t p s`. -/
theorem one_le_perfRatio [Fintype S] [Nonempty S] {t : P → S → ℝ} {p : P} (s : S)
    (ht : ∀ i : S, 0 < t p i) :
    1 ≤ perfRatio t p s := by
  rw [perfRatio_def]
  have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty (t p) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ht i
  rw [one_le_div hpos]
  exact Finset.inf'_le (t p) (Finset.mem_univ s)

/-- For strictly positive solver metrics `t p i > 0`, the extended performance ratio is strictly
less than `1` if and only if solver `s` strictly outperforms every other solver `i ≠ s` on
problem `p`. -/
theorem extendedPerfRatio_lt_one_iff [Fintype S] [DecidableEq S] {t : P → S → ℝ} {p : P} {s : S}
    (h : (Finset.univ.erase s).Nonempty) (ht : ∀ i : S, 0 < t p i) :
    extendedPerfRatio t p s h < 1 ↔ ∀ i : S, i ≠ s → t p s < t p i := by
  rw [extendedPerfRatio_def]
  have hpos : 0 < (Finset.univ.erase s).inf' h (t p) :=
    (Finset.lt_inf'_iff h).mpr fun i _ ↦ ht i
  rw [div_lt_one hpos, Finset.lt_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- On a nonempty finite solver set `S`, the classical performance ratio `perfRatio t p s` embeds
into `WithTop ℝ` as `MonotoneEquation.perfRatio Finset.univ (fun _ _ ↦ True) (fun s' p' ↦ t p' s')
s p`. -/
theorem coe_perfRatio_eq_monotoneEquation [Fintype S] [Nonempty S] (t : P → S → ℝ) (p : P)
    (s : S) :
    (perfRatio t p s : WithTop ℝ) =
      MonotoneEquation.perfRatio (Finset.univ : Finset S) (fun _ _ ↦ True)
        (fun s' p' ↦ t p' s') s p := by
  classical
  rw [perfRatio_def, MonotoneEquation.perfRatio_of_solves (Finset.univ : Finset S)
    (fun _ _ ↦ True) (fun s' p' ↦ t p' s') trivial]
  have hfilt : (Finset.univ : Finset S).filter (fun _ ↦ True) = Finset.univ :=
    Finset.filter_true _
  have hne : ((Finset.univ : Finset S).filter (fun _ ↦ True)).Nonempty := by
    rw [hfilt]; exact Finset.univ_nonempty
  rw [MonotoneEquation.minSolverCost_def (Finset.univ : Finset S) (fun _ _ ↦ True)
    (fun s' p' ↦ t p' s') p hne]
  have hinf : ((Finset.univ : Finset S).filter (fun _ ↦ True)).inf' hne (fun s' ↦ t p s') =
      Finset.univ.inf' Finset.univ_nonempty (t p) := by
    refine le_antisymm ?_ ?_
    · exact (Finset.le_inf'_iff _ _).mpr fun s' hs' ↦
        Finset.inf'_le (fun s'' ↦ t p s'') (Finset.mem_filter.mpr ⟨hs', trivial⟩)
    · exact (Finset.le_inf'_iff _ _).mpr fun s' hs' ↦
        Finset.inf'_le (t p) (Finset.mem_filter.mp hs').1
  rw [hinf]

/-- The performance profile `perfProfile (perfRatio t) s τ` coincides with the canonical
`MonotoneEquation.perfProfile` over `Finset.univ`. -/
theorem perfProfile_perfRatio_eq_monotoneEquation [Fintype P] [Fintype S] [Nonempty S]
    (t : P → S → ℝ) (s : S) (τ : ℝ) :
    perfProfile (perfRatio t) s τ =
      MonotoneEquation.perfProfile (Finset.univ : Finset S) (Finset.univ : Finset P)
        (fun _ _ ↦ True) (fun s' p' ↦ t p' s') s τ := by
  classical
  rw [perfProfile_def, MonotoneEquation.perfProfile_def, Finset.card_univ]
  have hfilt : (Finset.univ : Finset P).filter (fun p ↦ perfRatio t p s ≤ τ) =
      (Finset.univ : Finset P).filter (fun p ↦
        MonotoneEquation.perfRatio (Finset.univ : Finset S) (fun _ _ ↦ True)
          (fun s' p' ↦ t p' s') s p ≤ (τ : WithTop ℝ)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ← coe_perfRatio_eq_monotoneEquation, WithTop.coe_le_coe]
  rw [hfilt]

/-- The extended performance ratio `extendedPerfRatio t p s h` (comparing `s` strictly against
`i ≠ s`) equals `t p s` divided by `MonotoneEquation.minSolverCost` over `Finset.univ.erase s`. -/
theorem extendedPerfRatio_eq_div_minSolverCost [Fintype S] [DecidableEq S] (t : P → S → ℝ)
    (p : P) (s : S) (h : (Finset.univ.erase s).Nonempty) :
    extendedPerfRatio t p s h =
      t p s / MonotoneEquation.minSolverCost (Finset.univ.erase s) (fun _ _ ↦ True)
        (fun s' p' ↦ t p' s') p := by
  classical
  have hfilt : (Finset.univ.erase s).filter (fun _ ↦ True) = Finset.univ.erase s :=
    Finset.filter_true _
  have hne : ((Finset.univ.erase s).filter (fun _ ↦ True)).Nonempty := by
    rw [hfilt]; exact h
  rw [extendedPerfRatio_def, MonotoneEquation.minSolverCost_def (Finset.univ.erase s)
    (fun _ _ ↦ True) (fun s' p' ↦ t p' s') p hne]
  have hinf : ((Finset.univ.erase s).filter (fun _ ↦ True)).inf' hne (fun s' ↦ t p s') =
      (Finset.univ.erase s).inf' h (t p) := by
    refine le_antisymm ?_ ?_
    · exact (Finset.le_inf'_iff _ _).mpr fun s' hs' ↦
        Finset.inf'_le (fun s'' ↦ t p s'') (Finset.mem_filter.mpr ⟨hs', trivial⟩)
    · exact (Finset.le_inf'_iff _ _).mpr fun s' hs' ↦
        Finset.inf'_le (t p) (Finset.mem_filter.mp hs').1
  rw [hinf]

end PerformanceProfiles

end Papers.arxiv_2407_00746
