module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett and Anatoli Torokhti,
   "Optimal approximation of a large matrix by a sum of projected linear mappings on prescribed
   subspaces", Electronic Journal of Linear Algebra, Vol. 40, pp. 585-605 (2024),
   DOI: 10.13001/ela.2024.8645, arXiv:2412.10614 (v1), https://arxiv.org/abs/2412.10614.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PartitionedPinv
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Optimal Bilinear Matrix Approximation and Prescribed Subspace Projections

Formalizes Section 1 and the one-sided Frobenius least-squares foundations of
`main.tex` (`arXiv:2412.10614v1`) over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):
Frobenius minimizers, residual orthogonality, Pythagorean decompositions, Friedland–Torokhti normal
equations, Penrose affine solution sets and `2 × 2` complex counterexamples, projector ranges and
subspace exactness, minimum-norm uniqueness, multi-block consolidation, collective subspace suprema
(`\cup` on line 232 denoting submodule supremum `⨆`), and orthogonal block decoupling.

## Main declarations

- `Papers.arxiv_2412_10614.IsBilinearFrobeniusMinimizer`,
  `Papers.arxiv_2412_10614.IsRightFrobeniusMinimizer`,
  `Papers.arxiv_2412_10614.IsLeftFrobeniusMinimizer`,
  `Papers.arxiv_2412_10614.isBilinearFrobeniusMinimizer_tfae`,
  `Papers.arxiv_2412_10614.isBilinearFrobeniusMinimizer_pinv`,
  `Papers.arxiv_2412_10614.isLeftFrobeniusMinimizer_tfae`.
- `Papers.arxiv_2412_10614.bilinear_normal_eq_iff_exists_penrose`,
  `Papers.arxiv_2412_10614.right_normal_eq_iff_exists_penrose`,
  `Papers.arxiv_2412_10614.left_normal_eq_iff_exists_penrose`,
  `Papers.arxiv_2412_10614.bilinear_general_sol_eq14_counterexample`,
  `Papers.arxiv_2412_10614.right_general_sol_eq41_counterexample`,
  `Papers.arxiv_2412_10614.left_general_sol_eq49_counterexample`.
- `Papers.arxiv_2412_10614.mulVec_eq_of_mem_range_of_bilinear_normal_eq`,
  `Papers.arxiv_2412_10614.existsUnique_isBilinearFrobeniusMinimizer_min_norm`,
  `Papers.arxiv_2412_10614.bilinearApproxSum`,
  `Papers.arxiv_2412_10614.IsBlockBilinearFrobeniusMinimizer`,
  `Papers.arxiv_2412_10614.blockMatrixEquiv`,
  `Papers.arxiv_2412_10614.isBlockBilinearFrobeniusMinimizer_pinv_of_pairwise_orthogonal`,
  `Papers.arxiv_2412_10614.not_isBlockBilinearFrobeniusMinimizer_pinv_counterexample`.

## Source correspondence

- `\label{intro}`, `\eqref{eq:1.1}`, `\eqref{eq:1.2}` (lines 227–268):
  `IsBilinearFrobeniusMinimizer`, `bilinearApproxSum`, `IsBlockBilinearFrobeniusMinimizer`,
  `Matrix.sigmaFromCols`, `Matrix.sigmaFromRows`, `blockMatrixEquiv`,
  `bilinearApproxSum_eq_sigmaFromCols_mul`, `iSup_range_mulVecLin_eq_range_sigmaFromCols`,
  `iSup_range_conjTranspose_mulVecLin_eq_range_sigmaFromRows`,
  `iSup_range_toEuclideanLin_eq_range_sigmaFromCols`,
  `iSup_range_conjTranspose_toEuclideanLin_eq_range_sigmaFromRows`,
  `isBlockBilinearFrobeniusMinimizer_iff_blockMatrixEquiv`.
- `\label{ss:fpd}`, `\eqref{eq:1.2}`–`\eqref{eq:1.5}` (lines 270–289):
  `frobenius_inner_sub_pinv_mul_zero`, `norm_sub_bilinear_sq_eq_pinv`,
  `isBilinearFrobeniusMinimizer_tfae`, `isBilinearFrobeniusMinimizer_pinv`,
  `bilinear_normal_eq_of_eq_pinv_add_one_sub`, `bilinear_normal_eq_iff_exists_penrose`,
  `bilinear_general_sol_eq14_counterexample`, `isIdempotentElem_mul_pinv`,
  `isIdempotentElem_pinv_mul`, `range_mul_pinv_mulVecLin`, `range_mul_pinv_toEuclideanLin`,
  `range_pinv_mul_mulVecLin`, `range_pinv_mul_toEuclideanLin`,
  `mulVec_eq_of_mem_range_of_bilinear_normal_eq`,
  `toEuclideanLin_eq_of_mem_range_of_bilinear_normal_eq`.
- `\label{ncoa}` (lines 296–303): `pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose`,
  `pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose`,
  `norm_sq_eq_norm_pinv_mul_mul_pinv_sq_add`,
  `existsUnique_isBilinearFrobeniusMinimizer_min_norm`,
  `blockMatrixEquiv_pinv_eq_of_pairwise_orthogonal`,
  `isBlockBilinearFrobeniusMinimizer_pinv_of_pairwise_orthogonal`,
  `not_isBlockBilinearFrobeniusMinimizer_pinv_counterexample`.
- `\eqref{eq:4.1}`, `\eqref{eq:4.9}`, `\label{t:4.3}` (lines 477–481, 694–698):
  `IsRightFrobeniusMinimizer`, `isRightFrobeniusMinimizer_iff_normal_eq`,
  `right_normal_eq_iff_exists_penrose`, `right_general_sol_eq41_counterexample`,
  `existsUnique_isRightFrobeniusMinimizer_min_norm`, `IsLeftFrobeniusMinimizer`,
  `isLeftFrobeniusMinimizer_tfae`, `left_normal_eq_iff_exists_penrose`,
  `left_general_sol_eq49_counterexample`, `existsUnique_isLeftFrobeniusMinimizer_min_norm`.

## Formalization Notes

In `arXiv:2412.10614v1`: `\eqref{eq:1.4}` (line 278) is sufficient while the complete solution set
uses `M - B^\dagger B M C C^\dagger` (`bilinear_normal_eq_iff_exists_penrose`,
`bilinear_general_sol_eq14_counterexample`); `\eqref{eq:4.1}` (line 479) and `\eqref{eq:4.9}`
(line 696) require `I - C C^\dagger` and `I - B^\dagger B`
(`right_normal_eq_iff_exists_penrose`, `right_general_sol_eq41_counterexample`,
`left_normal_eq_iff_exists_penrose`, `left_general_sol_eq49_counterexample`).
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_10614

open Matrix

/-! ### 1. Two-Sided and One-Sided Frobenius Minimizers -/

section MinimizerDefs
variable {𝕜 m n g h : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype g] [Fintype h]

/-- `X` is a *bilinear Frobenius minimizer* if `∀ X', ‖A - B * X * C‖ ≤ ‖A - B * X' * C‖`. -/
def IsBilinearFrobeniusMinimizer (A : Matrix m n 𝕜) (B : Matrix m g 𝕜) (C : Matrix h n 𝕜)
    (X : Matrix g h 𝕜) : Prop := ∀ X' : Matrix g h 𝕜, ‖A - B * X * C‖ ≤ ‖A - B * X' * C‖
theorem isBilinearFrobeniusMinimizer_def (A : Matrix m n 𝕜) (B : Matrix m g 𝕜) (C : Matrix h n 𝕜)
    (X : Matrix g h 𝕜) :
    IsBilinearFrobeniusMinimizer A B C X ↔ ∀ X', ‖A - B * X * C‖ ≤ ‖A - B * X' * C‖ := Iff.rfl
@[grind =] theorem isBilinearFrobeniusMinimizer_iff {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} :
    IsBilinearFrobeniusMinimizer A B C X ↔ ∀ X', ‖A - B * X * C‖ ≤ ‖A - B * X' * C‖ := Iff.rfl
@[simp] theorem isBilinearFrobeniusMinimizer_zero_left (A : Matrix m n 𝕜) (C : Matrix h n 𝕜)
    (X : Matrix g h 𝕜) : IsBilinearFrobeniusMinimizer A (0 : Matrix m g 𝕜) C X := by
  simp [isBilinearFrobeniusMinimizer_iff]
@[simp] theorem isBilinearFrobeniusMinimizer_zero_right (A : Matrix m n 𝕜) (B : Matrix m g 𝕜)
    (X : Matrix g h 𝕜) : IsBilinearFrobeniusMinimizer A B (0 : Matrix h n 𝕜) X := by
  simp [isBilinearFrobeniusMinimizer_iff]
@[simp] theorem isBilinearFrobeniusMinimizer_zero_target (B : Matrix m g 𝕜) (C : Matrix h n 𝕜) :
    IsBilinearFrobeniusMinimizer (0 : Matrix m n 𝕜) B C 0 := by
  simp [isBilinearFrobeniusMinimizer_iff]
/-- `X` is a bilinear Frobenius minimizer for `(A, 1, 1)` if and only if `X = A`. -/
theorem isBilinearFrobeniusMinimizer_one_one_iff [DecidableEq m] [DecidableEq n]
    {A X : Matrix m n 𝕜} : IsBilinearFrobeniusMinimizer A 1 1 X ↔ X = A := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [isBilinearFrobeniusMinimizer_iff]⟩
  have hle := h A; simp only [Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero] at hle
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
/-- `Y` is a *right Frobenius minimizer* if `∀ Y', ‖A - Y * C‖ ≤ ‖A - Y' * C‖`. -/
def IsRightFrobeniusMinimizer (A : Matrix m n 𝕜) (C : Matrix h n 𝕜) (Y : Matrix m h 𝕜) : Prop :=
  ∀ Y' : Matrix m h 𝕜, ‖A - Y * C‖ ≤ ‖A - Y' * C‖
theorem isRightFrobeniusMinimizer_def (A : Matrix m n 𝕜) (C : Matrix h n 𝕜) (Y : Matrix m h 𝕜) :
    IsRightFrobeniusMinimizer A C Y ↔ ∀ Y', ‖A - Y * C‖ ≤ ‖A - Y' * C‖ := Iff.rfl
@[grind =] theorem isRightFrobeniusMinimizer_iff {A : Matrix m n 𝕜} {C : Matrix h n 𝕜}
    {Y : Matrix m h 𝕜} :
    IsRightFrobeniusMinimizer A C Y ↔ ∀ Y', ‖A - Y * C‖ ≤ ‖A - Y' * C‖ := Iff.rfl
@[simp] theorem isRightFrobeniusMinimizer_zero_right (A : Matrix m n 𝕜) (Y : Matrix m h 𝕜) :
    IsRightFrobeniusMinimizer A (0 : Matrix h n 𝕜) Y := by simp [isRightFrobeniusMinimizer_iff]
@[simp] theorem isRightFrobeniusMinimizer_zero_target (C : Matrix h n 𝕜) :
    IsRightFrobeniusMinimizer (0 : Matrix m n 𝕜) C (0 : Matrix m h 𝕜) := by
  simp [isRightFrobeniusMinimizer_iff]
@[simp] theorem isBilinearFrobeniusMinimizer_one_left_iff [DecidableEq m] {A : Matrix m n 𝕜}
    {C : Matrix h n 𝕜} {Y : Matrix m h 𝕜} :
    IsBilinearFrobeniusMinimizer A 1 C Y ↔ IsRightFrobeniusMinimizer A C Y := by
  simp [isBilinearFrobeniusMinimizer_iff, isRightFrobeniusMinimizer_iff]
@[simp] theorem isRightFrobeniusMinimizer_one_iff [DecidableEq n] {A Y : Matrix m n 𝕜} :
    IsRightFrobeniusMinimizer A 1 Y ↔ Y = A := by
  classical
  rw [← isBilinearFrobeniusMinimizer_one_left_iff, isBilinearFrobeniusMinimizer_one_one_iff]
/-- `X` is a *left Frobenius minimizer* if `∀ X', ‖B * X - Y‖ ≤ ‖B * X' - Y‖`. -/
def IsLeftFrobeniusMinimizer (Y : Matrix m h 𝕜) (B : Matrix m g 𝕜) (X : Matrix g h 𝕜) : Prop :=
  ∀ X' : Matrix g h 𝕜, ‖B * X - Y‖ ≤ ‖B * X' - Y‖
theorem isLeftFrobeniusMinimizer_def (Y : Matrix m h 𝕜) (B : Matrix m g 𝕜) (X : Matrix g h 𝕜) :
    IsLeftFrobeniusMinimizer Y B X ↔ ∀ X', ‖B * X - Y‖ ≤ ‖B * X' - Y‖ := Iff.rfl
@[grind =] theorem isLeftFrobeniusMinimizer_iff {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜}
    {X : Matrix g h 𝕜} :
    IsLeftFrobeniusMinimizer Y B X ↔ ∀ X', ‖B * X - Y‖ ≤ ‖B * X' - Y‖ := Iff.rfl
@[simp] theorem isLeftFrobeniusMinimizer_zero_right (Y : Matrix m h 𝕜) (X : Matrix g h 𝕜) :
    IsLeftFrobeniusMinimizer Y (0 : Matrix m g 𝕜) X := by simp [isLeftFrobeniusMinimizer_iff]
@[simp] theorem isLeftFrobeniusMinimizer_zero_target (B : Matrix m g 𝕜) :
    IsLeftFrobeniusMinimizer (0 : Matrix m h 𝕜) B (0 : Matrix g h 𝕜) := by
  simp [isLeftFrobeniusMinimizer_iff]
@[simp] theorem isBilinearFrobeniusMinimizer_one_right_iff [DecidableEq h] {Y : Matrix m h 𝕜}
    {B : Matrix m g 𝕜} {X : Matrix g h 𝕜} :
    IsBilinearFrobeniusMinimizer Y B 1 X ↔ IsLeftFrobeniusMinimizer Y B X := by
  simp only [isBilinearFrobeniusMinimizer_iff, isLeftFrobeniusMinimizer_iff, Matrix.mul_one]
  exact forall_congr' fun X' ↦ by rw [norm_sub_rev Y (B * X), norm_sub_rev Y (B * X')]
@[simp] theorem isLeftFrobeniusMinimizer_one_iff [DecidableEq m] {Y X : Matrix m h 𝕜} :
    IsLeftFrobeniusMinimizer Y 1 X ↔ X = Y := by
  classical
  rw [← isBilinearFrobeniusMinimizer_one_right_iff, isBilinearFrobeniusMinimizer_one_one_iff]
end MinimizerDefs

/-! ### 2. Gram Pseudoinverse Identities and Projector Subspace Ranges -/

section GramAndSubspaceIdentities
variable {𝕜 m n g h : Type*} [RCLike 𝕜]

/-- Gram pseudoinverse representation `B.pinv = (Bᴴ * B).pinv * Bᴴ`. -/
theorem pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose [Fintype m] [Fintype g]
    (B : Matrix m g 𝕜) : B.pinv = (Bᴴ * B).pinv * Bᴴ :=
  (pinv_conjTranspose_mul_self_mul_conjTranspose B).symm
/-- Dual Gram pseudoinverse representation `C.pinv = Cᴴ * (C * Cᴴ).pinv`. -/
theorem pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose [Fintype h] [Fintype n]
    (C : Matrix h n 𝕜) : C.pinv = Cᴴ * (C * Cᴴ).pinv :=
  (conjTranspose_mul_pinv_mul_conjTranspose C).symm
/-- `(C * Cᴴ) * (C * Cᴴ).pinv = C * C.pinv`. -/
theorem self_mul_conjTranspose_mul_pinv_eq_mul_pinv [Fintype h] [Fintype n] (C : Matrix h n 𝕜) :
    (C * Cᴴ) * (C * Cᴴ).pinv = C * C.pinv := by
  rw [Matrix.mul_assoc, ← pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose]
/-- `(Bᴴ * B).pinv * (Bᴴ * B) = B.pinv * B`. -/
theorem pinv_conjTranspose_mul_self_mul_eq_pinv_mul [Fintype m] [Fintype g] (B : Matrix m g 𝕜) :
    (Bᴴ * B).pinv * (Bᴴ * B) = B.pinv * B := by
  rw [← Matrix.mul_assoc, pinv_conjTranspose_mul_self_mul_conjTranspose]
/-- `A * Cᴴ * (C * Cᴴ).pinv = A * C.pinv`. -/
theorem mul_conjTranspose_mul_pinv_gram [Fintype h] [Fintype n] (A : Matrix m n 𝕜)
    (C : Matrix h n 𝕜) : A * Cᴴ * (C * Cᴴ).pinv = A * C.pinv := by
  rw [Matrix.mul_assoc, ← pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose]
/-- `(Bᴴ * B).pinv * Bᴴ * Y = B.pinv * Y`. -/
theorem pinv_gram_mul_conjTranspose_mul [Fintype m] [Fintype g] (B : Matrix m g 𝕜)
    (Y : Matrix m h 𝕜) : (Bᴴ * B).pinv * Bᴴ * Y = B.pinv * Y :=
  congrArg (· * Y) (pinv_conjTranspose_mul_self_mul_conjTranspose B)
/-- Right normal-equation characterization `Y * C * Cᴴ = A * Cᴴ ↔ Y * C = A * C.pinv * C`. -/
theorem right_normal_eq_iff_mul_eq [Fintype h] [Fintype n] {A : Matrix m n 𝕜} {C : Matrix h n 𝕜}
    {Y : Matrix m h 𝕜} : Y * C * Cᴴ = A * Cᴴ ↔ Y * C = A * C.pinv * C := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Y * C = (Y * C * Cᴴ) * (C * Cᴴ).pinv * C := by
            conv_lhs => rw [← mul_pinv_mul_self C, ← self_mul_conjTranspose_mul_pinv_eq_mul_pinv]
            simp only [Matrix.mul_assoc]
      _ = A * C.pinv * C := by
            rw [h, Matrix.mul_assoc A, ← pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose]
  · calc Y * C * Cᴴ = A * (C.pinv * C * Cᴴ) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = A * Cᴴ := by rw [pinv_mul_self_mul_conjTranspose]
/-- Left normal-equation characterization `Bᴴ * B * X = Bᴴ * Y ↔ B * X = B * B.pinv * Y`. -/
theorem left_normal_eq_iff_mul_eq [Fintype m] [Fintype g] {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜}
    {X : Matrix g h 𝕜} : Bᴴ * B * X = Bᴴ * Y ↔ B * X = B * B.pinv * Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [Matrix.mul_assoc Bᴴ B X, h, ← Matrix.mul_assoc Bᴴ (B * B.pinv) Y,
      ← Matrix.mul_assoc Bᴴ B B.pinv, conjTranspose_mul_self_mul_pinv]⟩
  calc B * X = B * (Bᴴ * B).pinv * (Bᴴ * B * X) := by
          conv_lhs => rw [← mul_pinv_mul_self B, Matrix.mul_assoc B B.pinv B,
            ← pinv_conjTranspose_mul_self_mul_eq_pinv_mul]
          simp only [Matrix.mul_assoc]
    _ = B * B.pinv * Y := by
          rw [h, ← Matrix.mul_assoc (B * (Bᴴ * B).pinv) Bᴴ Y,
            Matrix.mul_assoc B (Bᴴ * B).pinv Bᴴ, pinv_conjTranspose_mul_self_mul_conjTranspose]
/-- **Complete Penrose affine characterization of `Y * C * Cᴴ = A * Cᴴ`**. -/
theorem right_normal_eq_iff_exists_penrose [Fintype h] [DecidableEq h] [Fintype n]
    {A : Matrix m n 𝕜} {C : Matrix h n 𝕜} {Y : Matrix m h 𝕜} : Y * C * Cᴴ = A * Cᴴ ↔
      ∃ K : Matrix m h 𝕜, Y = A * Cᴴ * (C * Cᴴ).pinv + K * (1 - C * C.pinv) := by
  rw [right_normal_eq_iff_mul_eq, mul_conjTranspose_mul_pinv_gram]
  refine ⟨fun hY ↦ ⟨Y, ?_⟩, fun ⟨K, hK⟩ ↦ ?_⟩
  · calc Y = A * C.pinv + (Y - A * (C.pinv * C * C.pinv)) := by
            rw [pinv_mul_self_mul_pinv, add_sub_cancel]
      _ = A * C.pinv + Y * (1 - C * C.pinv) := by
            rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Y C C.pinv, hY]
            simp only [Matrix.mul_assoc]
  · rw [hK, Matrix.add_mul, Matrix.mul_assoc K, Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self,
      sub_self, Matrix.mul_zero, add_zero]
/-- **Complete Penrose affine characterization of `Bᴴ * B * X = Bᴴ * Y`**. -/
theorem left_normal_eq_iff_exists_penrose [Fintype m] [Fintype g] [DecidableEq g]
    {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜} {X : Matrix g h 𝕜} : Bᴴ * B * X = Bᴴ * Y ↔
      ∃ H : Matrix g h 𝕜, X = (Bᴴ * B).pinv * Bᴴ * Y + (1 - B.pinv * B) * H := by
  rw [left_normal_eq_iff_mul_eq, pinv_gram_mul_conjTranspose_mul]
  refine ⟨fun hX ↦ ⟨X, ?_⟩, fun ⟨H, hH⟩ ↦ ?_⟩
  · calc X = B.pinv * Y + (X - (B.pinv * B * B.pinv) * Y) := by
            rw [pinv_mul_self_mul_pinv, add_sub_cancel]
      _ = B.pinv * Y + (1 - B.pinv * B) * X := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc B.pinv B X, hX]
            simp only [Matrix.mul_assoc]
  · rw [hH, Matrix.mul_add, ← Matrix.mul_assoc B B.pinv Y, ← Matrix.mul_assoc B _ H,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc B B.pinv B, mul_pinv_mul_self, sub_self,
      Matrix.zero_mul, add_zero]
private lemma range_toEuclideanLin_eq_map {p q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix p q 𝕜) : LinearMap.range M.toEuclideanLin =
      Submodule.map (WithLp.linearEquiv 2 𝕜 (p → 𝕜)).symm.toLinearMap
        (LinearMap.range M.mulVecLin) := by
  have heq : M.toEuclideanLin = (WithLp.linearEquiv 2 𝕜 (p → 𝕜)).symm.toLinearMap ∘ₗ
      M.mulVecLin ∘ₗ (WithLp.linearEquiv 2 𝕜 (q → 𝕜)).toLinearMap := rfl
  rw [heq, LinearMap.range_comp, LinearEquiv.range_comp]
/-- `B * B.pinv` is an idempotent matrix. -/
theorem isIdempotentElem_mul_pinv [Fintype m] [Fintype g] (B : Matrix m g 𝕜) :
    IsIdempotentElem (B * B.pinv) :=
  (isMoorePenroseInverse_pinv B).isInnerInverse.isIdempotentElem_mul_left
/-- `C.pinv * C` is an idempotent matrix. -/
theorem isIdempotentElem_pinv_mul [Fintype h] [Fintype n] (C : Matrix h n 𝕜) :
    IsIdempotentElem (C.pinv * C) :=
  (isMoorePenroseInverse_pinv C).isInnerInverse.isIdempotentElem_mul_right
/-- `LinearMap.range (B * B.pinv).mulVecLin = LinearMap.range B.mulVecLin`. -/
theorem range_mul_pinv_mulVecLin [Fintype m] [Fintype g] (B : Matrix m g 𝕜) :
    LinearMap.range (B * B.pinv).mulVecLin = LinearMap.range B.mulVecLin := by
  refine le_antisymm (by rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _) fun _ ⟨v, h⟩ ↦
    ⟨B *ᵥ v, h ▸ by simp only [mulVecLin_apply, mulVec_mulVec, mul_pinv_mul_self]⟩
/-- `LinearMap.range (B * B.pinv).toEuclideanLin = LinearMap.range B.toEuclideanLin`. -/
theorem range_mul_pinv_toEuclideanLin [Fintype m] [DecidableEq m] [Fintype g] [DecidableEq g]
    (B : Matrix m g 𝕜) :
    LinearMap.range (B * B.pinv).toEuclideanLin = LinearMap.range B.toEuclideanLin := by
  rw [range_toEuclideanLin_eq_map, range_toEuclideanLin_eq_map, range_mul_pinv_mulVecLin]
/-- `LinearMap.range (C.pinv * C).mulVecLin = LinearMap.range Cᴴ.mulVecLin`. -/
theorem range_pinv_mul_mulVecLin [Fintype h] [Fintype n] (C : Matrix h n 𝕜) :
    LinearMap.range (C.pinv * C).mulVecLin = LinearMap.range Cᴴ.mulVecLin := by
  rw [← (isHermitian_pinv_mul C).eq, conjTranspose_mul, ← pinv_conjTranspose,
    range_mul_pinv_mulVecLin]
/-- `LinearMap.range (C.pinv * C).toEuclideanLin = LinearMap.range Cᴴ.toEuclideanLin`. -/
theorem range_pinv_mul_toEuclideanLin [Fintype h] [DecidableEq h] [Fintype n] [DecidableEq n]
    (C : Matrix h n 𝕜) :
    LinearMap.range (C.pinv * C).toEuclideanLin = LinearMap.range Cᴴ.toEuclideanLin := by
  rw [← (isHermitian_pinv_mul C).eq, conjTranspose_mul, ← pinv_conjTranspose,
    range_mul_pinv_toEuclideanLin]
end GramAndSubspaceIdentities

/-! ### 3. Orthogonality, Normal Equations, Exactness, and Minimum-Norm Uniqueness -/

section NormalEquationsAndMinNorm
variable {𝕜 m n g h : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype g] [Fintype h]

private lemma frobenius_inner_mul_mul_right (R : Matrix m n 𝕜) (B : Matrix m g 𝕜) (C : Matrix h n 𝕜)
    (Z : Matrix g h 𝕜) : ⟪R, B * Z * C⟫_𝕜 = ⟪Bᴴ * R * Cᴴ, Z⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    show Rᴴ * (B * Z * C) = (Rᴴ * B * Z) * C by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm (Rᴴ * B * Z) C]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
private lemma frobenius_inner_mul_mul_left (B : Matrix m g 𝕜) (C : Matrix h n 𝕜) (Z : Matrix g h 𝕜)
    (R : Matrix m n 𝕜) : ⟪B * Z * C, R⟫_𝕜 = ⟪Z, Bᴴ * R * Cᴴ⟫_𝕜 := by
  rw [← inner_conj_symm (B * Z * C) R, frobenius_inner_mul_mul_right, inner_conj_symm]
/-- **Frobenius orthogonality** of `A - B * B.pinv * A * C.pinv * C` to every `B * Z * C`. -/
theorem frobenius_inner_sub_pinv_mul_zero (A : Matrix m n 𝕜) (B : Matrix m g 𝕜)
    (C : Matrix h n 𝕜) (Z : Matrix g h 𝕜) :
    ⟪A - B * B.pinv * A * C.pinv * C, B * Z * C⟫_𝕜 = 0 := by
  rw [frobenius_inner_mul_mul_right, show Bᴴ * (A - B * B.pinv * A * C.pinv * C) * Cᴴ = 0 by
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
    rw [conjTranspose_mul_self_mul_pinv, Matrix.mul_assoc _ C.pinv C,
      Matrix.mul_assoc _ (C.pinv * C) Cᴴ, pinv_mul_self_mul_conjTranspose, sub_self],
    inner_zero_left]
/-- **Pythagorean Frobenius norm decomposition** around `B * B.pinv * A * C.pinv * C`. -/
theorem norm_sub_bilinear_sq_eq_pinv (A : Matrix m n 𝕜) (B : Matrix m g 𝕜) (C : Matrix h n 𝕜)
    (X : Matrix g h 𝕜) : ‖A - B * X * C‖ ^ 2 =
      ‖A - B * B.pinv * A * C.pinv * C‖ ^ 2 + ‖B * B.pinv * A * C.pinv * C - B * X * C‖ ^ 2 := by
  have horth :
      ⟪A - B * B.pinv * A * C.pinv * C, B * B.pinv * A * C.pinv * C - B * X * C⟫_𝕜 = 0 := by
    rw [show B * B.pinv * A * C.pinv * C - B * X * C = B * (B.pinv * A * C.pinv - X) * C by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]]
    exact frobenius_inner_sub_pinv_mul_zero A B C _
  rw [show A - B * X * C = (A - B * B.pinv * A * C.pinv * C) +
    (B * B.pinv * A * C.pinv * C - B * X * C) by abel, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
/-- `X` is a bilinear Frobenius minimizer iff `B * X * C = B * B.pinv * A * C.pinv * C`. -/
theorem isBilinearFrobeniusMinimizer_iff_mul_eq {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} :
    IsBilinearFrobeniusMinimizer A B C X ↔ B * X * C = B * B.pinv * A * C.pinv * C := by
  refine ⟨fun hX ↦ ?_, fun hX X' ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  · have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mpr
      (hX (B.pinv * A * C.pinv))
    rw [norm_sub_bilinear_sq_eq_pinv A B C X,
      show B * (B.pinv * A * C.pinv) * C = B * B.pinv * A * C.pinv * C by
        simp only [Matrix.mul_assoc]] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp <| le_antisymm
      (by nlinarith [norm_nonneg (B * B.pinv * A * C.pinv * C - B * X * C)]) (norm_nonneg _))).symm
  · rw [norm_sub_bilinear_sq_eq_pinv A B C X, norm_sub_bilinear_sq_eq_pinv A B C X', hX, sub_self,
      norm_zero, zero_pow two_ne_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
/-- **Friedland–Torokhti normal-equation characterization**. -/
theorem bilinear_normal_eq_iff_mul_eq {A : Matrix m n 𝕜} {B : Matrix m g 𝕜} {C : Matrix h n 𝕜}
    {X : Matrix g h 𝕜} :
    Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ ↔ B * X * C = B * B.pinv * A * C.pinv * C := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let D : Matrix m n 𝕜 := B * X * C - B * B.pinv * A * C.pinv * C
    have hBDC : Bᴴ * D * Cᴴ = 0 := by
      calc Bᴴ * D * Cᴴ = Bᴴ * B * X * C * Cᴴ - (Bᴴ * B * B.pinv) * A * (C.pinv * C * Cᴴ) := by
              simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = 0 := by
              rw [h, conjTranspose_mul_self_mul_pinv, pinv_mul_self_mul_conjTranspose, sub_self]
    have hinner : ⟪D, D⟫_𝕜 = 0 :=
      calc ⟪D, D⟫_𝕜 = ⟪D, B * (X - B.pinv * A * C.pinv) * C⟫_𝕜 := by
              congr 1; simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = ⟪Bᴴ * D * Cᴴ, X - B.pinv * A * C.pinv⟫_𝕜 := frobenius_inner_mul_mul_right _ _ _ _
        _ = 0 := by rw [hBDC, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
  · calc Bᴴ * B * X * C * Cᴴ = Bᴴ * (B * X * C) * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = (Bᴴ * B * B.pinv) * A * (C.pinv * C * Cᴴ) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * A * Cᴴ := by rw [conjTranspose_mul_self_mul_pinv, pinv_mul_self_mul_conjTranspose]
/-- `X` is a bilinear Frobenius minimizer iff `Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ`. -/
theorem isBilinearFrobeniusMinimizer_iff_normal_eq {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} :
    IsBilinearFrobeniusMinimizer A B C X ↔ Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ :=
  isBilinearFrobeniusMinimizer_iff_mul_eq.trans bilinear_normal_eq_iff_mul_eq.symm
/-- **Three-way equivalence for optimal bilinear matrix approximation** (`List.TFAE`). -/
theorem isBilinearFrobeniusMinimizer_tfae (A : Matrix m n 𝕜) (B : Matrix m g 𝕜)
    (C : Matrix h n 𝕜) (X : Matrix g h 𝕜) :
    List.TFAE [IsBilinearFrobeniusMinimizer A B C X, Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ,
      B * X * C = B * B.pinv * A * C.pinv * C] := by
  tfae_have 1 ↔ 3 := isBilinearFrobeniusMinimizer_iff_mul_eq
  tfae_have 2 ↔ 3 := bilinear_normal_eq_iff_mul_eq
  tfae_finish
/-- `B.pinv * A * C.pinv` is always a bilinear Frobenius minimizer for `(A, B, C)`. -/
theorem isBilinearFrobeniusMinimizer_pinv (A : Matrix m n 𝕜) (B : Matrix m g 𝕜)
    (C : Matrix h n 𝕜) : IsBilinearFrobeniusMinimizer A B C (B.pinv * A * C.pinv) :=
  isBilinearFrobeniusMinimizer_iff_mul_eq.mpr (by simp only [Matrix.mul_assoc])
/-- One-sided right Pythagorean Frobenius decomposition. -/
theorem norm_sub_mul_right_sq_eq_pinv (A : Matrix m n 𝕜) (C : Matrix h n 𝕜) (Y : Matrix m h 𝕜) :
    ‖A - Y * C‖ ^ 2 = ‖A - A * C.pinv * C‖ ^ 2 + ‖A * C.pinv * C - Y * C‖ ^ 2 := by
  classical
  simpa only [Matrix.one_mul, pinv_one] using norm_sub_bilinear_sq_eq_pinv A (1 : Matrix m m 𝕜) C Y
/-- `Y` is a right Frobenius minimizer for `(A, C)` iff `Y * C = A * C.pinv * C`. -/
theorem isRightFrobeniusMinimizer_iff_mul_eq {A : Matrix m n 𝕜} {C : Matrix h n 𝕜}
    {Y : Matrix m h 𝕜} : IsRightFrobeniusMinimizer A C Y ↔ Y * C = A * C.pinv * C := by
  classical simpa only [isBilinearFrobeniusMinimizer_one_left_iff, Matrix.one_mul, pinv_one] using
    isBilinearFrobeniusMinimizer_iff_mul_eq (A := A) (B := (1 : Matrix m m 𝕜)) (C := C) (X := Y)
/-- `Y` is a right Frobenius minimizer for `(A, C)` iff `Y * C * Cᴴ = A * Cᴴ`. -/
theorem isRightFrobeniusMinimizer_iff_normal_eq {A : Matrix m n 𝕜} {C : Matrix h n 𝕜}
    {Y : Matrix m h 𝕜} : IsRightFrobeniusMinimizer A C Y ↔ Y * C * Cᴴ = A * Cᴴ :=
  isRightFrobeniusMinimizer_iff_mul_eq.trans right_normal_eq_iff_mul_eq.symm
/-- `A * C.pinv` is always a right Frobenius minimizer for `(A, C)`. -/
theorem isRightFrobeniusMinimizer_pinv (A : Matrix m n 𝕜) (C : Matrix h n 𝕜) :
    IsRightFrobeniusMinimizer A C (A * C.pinv) := isRightFrobeniusMinimizer_iff_mul_eq.mpr rfl
/-- One-sided left Pythagorean Frobenius decomposition. -/
theorem norm_mul_sub_left_sq_eq_pinv (Y : Matrix m h 𝕜) (B : Matrix m g 𝕜) (X : Matrix g h 𝕜) :
    ‖B * X - Y‖ ^ 2 = ‖B * B.pinv * Y - Y‖ ^ 2 + ‖B * X - B * B.pinv * Y‖ ^ 2 := by
  classical
  have h := norm_sub_bilinear_sq_eq_pinv Y B (1 : Matrix h h 𝕜) X
  simp only [Matrix.mul_one, pinv_one] at h
  rw [norm_sub_rev (B * X) Y, norm_sub_rev (B * B.pinv * Y) Y,
    norm_sub_rev (B * X) (B * B.pinv * Y), h]
/-- `X` is a left Frobenius minimizer for `(Y, B)` iff `B * X = B * B.pinv * Y`. -/
theorem isLeftFrobeniusMinimizer_iff_mul_eq {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜}
    {X : Matrix g h 𝕜} : IsLeftFrobeniusMinimizer Y B X ↔ B * X = B * B.pinv * Y := by
  classical simpa only [isBilinearFrobeniusMinimizer_one_right_iff, Matrix.mul_one, pinv_one] using
    isBilinearFrobeniusMinimizer_iff_mul_eq (A := Y) (B := B) (C := (1 : Matrix h h 𝕜)) (X := X)
/-- `X` is a left Frobenius minimizer for `(Y, B)` iff `Bᴴ * B * X = Bᴴ * Y`. -/
theorem isLeftFrobeniusMinimizer_iff_normal_eq {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜}
    {X : Matrix g h 𝕜} : IsLeftFrobeniusMinimizer Y B X ↔ Bᴴ * B * X = Bᴴ * Y :=
  isLeftFrobeniusMinimizer_iff_mul_eq.trans left_normal_eq_iff_mul_eq.symm
/-- `X` minimizes `‖B * X - Y‖` iff `X` minimizes `‖Bᴴ * Y - Bᴴ * B * X‖` (minimum `0`). -/
theorem isLeftFrobeniusMinimizer_iff_normal_residual_le {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜}
    {X : Matrix g h 𝕜} : IsLeftFrobeniusMinimizer Y B X ↔
      ∀ X' : Matrix g h 𝕜, ‖Bᴴ * Y - Bᴴ * B * X‖ ≤ ‖Bᴴ * Y - Bᴴ * B * X'‖ := by
  rw [isLeftFrobeniusMinimizer_iff_normal_eq]
  refine ⟨fun h X' ↦ by rw [h, sub_self, norm_zero]; exact norm_nonneg _, fun h ↦ ?_⟩
  have hle := h (B.pinv * Y)
  rw [← Matrix.mul_assoc (Bᴴ * B) B.pinv Y, conjTranspose_mul_self_mul_pinv, sub_self,
    norm_zero] at hle
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
/-- **Four-way equivalence for left Frobenius approximation** (`List.TFAE`). -/
theorem isLeftFrobeniusMinimizer_tfae (Y : Matrix m h 𝕜) (B : Matrix m g 𝕜) (X : Matrix g h 𝕜) :
    List.TFAE [IsLeftFrobeniusMinimizer Y B X, Bᴴ * B * X = Bᴴ * Y, B * X = B * B.pinv * Y,
      ∀ X' : Matrix g h 𝕜, ‖Bᴴ * Y - Bᴴ * B * X‖ ≤ ‖Bᴴ * Y - Bᴴ * B * X'‖] := by
  tfae_have 1 ↔ 2 := isLeftFrobeniusMinimizer_iff_normal_eq
  tfae_have 2 ↔ 3 := left_normal_eq_iff_mul_eq
  tfae_have 1 ↔ 4 := isLeftFrobeniusMinimizer_iff_normal_residual_le
  tfae_finish
/-- `B.pinv * Y` is always a left Frobenius minimizer for `(Y, B)`. -/
theorem isLeftFrobeniusMinimizer_pinv (Y : Matrix m h 𝕜) (B : Matrix m g 𝕜) :
    IsLeftFrobeniusMinimizer Y B (B.pinv * Y) :=
  isLeftFrobeniusMinimizer_iff_mul_eq.mpr (by rw [Matrix.mul_assoc])
private lemma pinv_mul_mul_mul_pinv_of_bilinear_normal_eq {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} (hX : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ) :
    B.pinv * B * X * C * C.pinv = B.pinv * A * C.pinv := by
  calc B.pinv * B * X * C * C.pinv
      = B.pinv * (B * X * C) * C.pinv := by simp only [Matrix.mul_assoc]
    _ = (B.pinv * B * B.pinv) * A * (C.pinv * C * C.pinv) := by
          rw [bilinear_normal_eq_iff_mul_eq.mp hX]; simp only [Matrix.mul_assoc]
    _ = B.pinv * A * C.pinv := by rw [pinv_mul_self_mul_pinv, pinv_mul_self_mul_pinv]
/-- Every `B.pinv * A * C.pinv + (1 - B.pinv * B) * M * (1 - C * C.pinv)` solves the normal eq. -/
theorem bilinear_normal_eq_of_eq_pinv_add_one_sub [DecidableEq g] [DecidableEq h]
    (A : Matrix m n 𝕜) (B : Matrix m g 𝕜) (C : Matrix h n 𝕜) (M : Matrix g h 𝕜) :
    let X := B.pinv * A * C.pinv + (1 - B.pinv * B) * M * (1 - C * C.pinv)
    Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ := by
  intro X; refine bilinear_normal_eq_iff_mul_eq.mpr ?_
  have hB0 : B * (1 - B.pinv * B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
  calc B * X * C = B * (B.pinv * A * C.pinv) * C +
          (B * (1 - B.pinv * B)) * M * (1 - C * C.pinv) * C := by
            simp only [X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = B * B.pinv * A * C.pinv * C := by
          rw [hB0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
          simp only [Matrix.mul_assoc]
/-- Every `B.pinv * A * C.pinv + (1 - B.pinv * B) * M * (1 - C * C.pinv)` is a Frobenius minimizer.
-/
theorem isBilinearFrobeniusMinimizer_pinv_add_one_sub [DecidableEq g] [DecidableEq h]
    (A : Matrix m n 𝕜) (B : Matrix m g 𝕜) (C : Matrix h n 𝕜) (M : Matrix g h 𝕜) :
    IsBilinearFrobeniusMinimizer A B C
      (B.pinv * A * C.pinv + (1 - B.pinv * B) * M * (1 - C * C.pinv)) :=
  isBilinearFrobeniusMinimizer_iff_normal_eq.mpr (bilinear_normal_eq_of_eq_pinv_add_one_sub A B C M)
/-- **Complete Penrose affine characterization of `Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ`**. -/
theorem bilinear_normal_eq_iff_exists_penrose {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ ↔
      ∃ M : Matrix g h 𝕜, X = B.pinv * A * C.pinv + (M - B.pinv * B * M * C * C.pinv) := by
  refine ⟨fun hX ↦ ⟨X, by rw [pinv_mul_mul_mul_pinv_of_bilinear_normal_eq hX, add_sub_cancel]⟩, ?_⟩
  rintro ⟨M, rfl⟩; refine bilinear_normal_eq_iff_mul_eq.mpr ?_
  calc B * (B.pinv * A * C.pinv + (M - B.pinv * B * M * C * C.pinv)) * C
      = B * B.pinv * A * C.pinv * C +
          (B * M * C - (B * B.pinv * B) * M * (C * C.pinv * C)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc]
    _ = B * B.pinv * A * C.pinv * C := by
          rw [mul_pinv_mul_self, mul_pinv_mul_self, sub_self, add_zero]
/-- Penrose affine characterization of `IsBilinearFrobeniusMinimizer A B C X`. -/
theorem isBilinearFrobeniusMinimizer_iff_exists_penrose {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} : IsBilinearFrobeniusMinimizer A B C X ↔
      ∃ M : Matrix g h 𝕜, X = B.pinv * A * C.pinv + (M - B.pinv * B * M * C * C.pinv) :=
  isBilinearFrobeniusMinimizer_iff_normal_eq.trans bilinear_normal_eq_iff_exists_penrose
/-- **Exactness on the prescribed subspaces `T` and `S` (coordinate form).** -/
theorem mulVec_eq_of_mem_range_of_bilinear_normal_eq {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} (hX : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ) {x : n → 𝕜}
    (hx : x ∈ LinearMap.range Cᴴ.mulVecLin) (hAx : A *ᵥ x ∈ LinearMap.range B.mulVecLin) :
    (B * X * C) *ᵥ x = A *ᵥ x := by
  obtain ⟨w, rfl⟩ := hx; obtain ⟨u, hu⟩ := hAx
  rw [mulVecLin_apply, mulVecLin_apply] at hu; rw [mulVecLin_apply]
  calc (B * X * C) *ᵥ (Cᴴ *ᵥ w)
      = (B * B.pinv) *ᵥ (A *ᵥ ((C.pinv * C * Cᴴ) *ᵥ w)) := by
          rw [bilinear_normal_eq_iff_mul_eq.mp hX]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = A *ᵥ (Cᴴ *ᵥ w) := by
          rw [pinv_mul_self_mul_conjTranspose, ← hu, mulVec_mulVec, mul_pinv_mul_self]
/-- **Exactness on `T` and `S` for any bilinear Frobenius minimizer (coordinate form).** -/
theorem IsBilinearFrobeniusMinimizer.mulVec_eq_of_mem_range {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} (hX : IsBilinearFrobeniusMinimizer A B C X) {x : n → 𝕜}
    (hx : x ∈ LinearMap.range Cᴴ.mulVecLin) (hAx : A *ᵥ x ∈ LinearMap.range B.mulVecLin) :
    (B * X * C) *ᵥ x = A *ᵥ x :=
  mulVec_eq_of_mem_range_of_bilinear_normal_eq
    (isBilinearFrobeniusMinimizer_iff_normal_eq.mp hX) hx hAx
/-- **Exactness on the prescribed subspaces `T` and `S` (`EuclideanSpace` form).** -/
theorem toEuclideanLin_eq_of_mem_range_of_bilinear_normal_eq [DecidableEq n] [DecidableEq g]
    [DecidableEq h] {A : Matrix m n 𝕜} {B : Matrix m g 𝕜} {C : Matrix h n 𝕜} {X : Matrix g h 𝕜}
    (hX : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ) {x : EuclideanSpace 𝕜 n}
    (hx : x ∈ LinearMap.range Cᴴ.toEuclideanLin)
    (hAx : A.toEuclideanLin x ∈ LinearMap.range B.toEuclideanLin) :
    (B * X * C).toEuclideanLin x = A.toEuclideanLin x := by
  obtain ⟨w, rfl⟩ := hx; obtain ⟨u, hu⟩ := hAx
  exact (WithLp.ofLp_injective 2) (mulVec_eq_of_mem_range_of_bilinear_normal_eq hX
    ⟨w.ofLp, rfl⟩ ⟨u.ofLp, congrArg WithLp.ofLp hu⟩)
/-- **Exactness on `T` and `S` for any bilinear Frobenius minimizer (`EuclideanSpace` form).** -/
theorem IsBilinearFrobeniusMinimizer.toEuclideanLin_eq_of_mem_range [DecidableEq n] [DecidableEq g]
    [DecidableEq h] {A : Matrix m n 𝕜} {B : Matrix m g 𝕜} {C : Matrix h n 𝕜} {X : Matrix g h 𝕜}
    (hX : IsBilinearFrobeniusMinimizer A B C X) {x : EuclideanSpace 𝕜 n}
    (hx : x ∈ LinearMap.range Cᴴ.toEuclideanLin)
    (hAx : A.toEuclideanLin x ∈ LinearMap.range B.toEuclideanLin) :
    (B * X * C).toEuclideanLin x = A.toEuclideanLin x :=
  toEuclideanLin_eq_of_mem_range_of_bilinear_normal_eq
    (isBilinearFrobeniusMinimizer_iff_normal_eq.mp hX) hx hAx
/-- **Pythagorean Frobenius norm identity for normal-equation solutions**. -/
theorem norm_sq_eq_norm_pinv_mul_mul_pinv_sq_add {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} (hX : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ) :
    ‖X‖ ^ 2 = ‖B.pinv * A * C.pinv‖ ^ 2 + ‖X - B.pinv * A * C.pinv‖ ^ 2 := by
  let X₀ : Matrix g h 𝕜 := B.pinv * A * C.pinv
  have hX₀ : B.pinv * B * X₀ * C * C.pinv = X₀ := by
    calc B.pinv * B * (B.pinv * A * C.pinv) * C * C.pinv
        = (B.pinv * B * B.pinv) * A * (C.pinv * C * C.pinv) := by simp only [Matrix.mul_assoc]
      _ = X₀ := by rw [pinv_mul_self_mul_pinv, pinv_mul_self_mul_pinv]
  have horth : ⟪X₀, X - X₀⟫_𝕜 = 0 :=
    calc ⟪X₀, X - X₀⟫_𝕜 = ⟪(B.pinv * B) * X₀ * (C * C.pinv), X - X₀⟫_𝕜 := by
            rw [← Matrix.mul_assoc, hX₀]
      _ = ⟪X₀, (B.pinv * B)ᴴ * (X - X₀) * (C * C.pinv)ᴴ⟫_𝕜 :=
            frobenius_inner_mul_mul_left _ _ _ _
      _ = 0 := by
            rw [(isHermitian_pinv_mul B).eq, (isHermitian_mul_pinv C).eq]
            simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
            rw [pinv_mul_mul_mul_pinv_of_bilinear_normal_eq hX, hX₀, sub_self, inner_zero_right]
  conv_lhs => rw [(add_sub_cancel X₀ X).symm]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
/-- `B.pinv * A * C.pinv` has minimal Frobenius norm among all normal-equation solutions. -/
theorem norm_pinv_mul_mul_pinv_le_of_bilinear_normal_eq {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} (hX : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ) :
    ‖B.pinv * A * C.pinv‖ ≤ ‖X‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_norm_pinv_mul_mul_pinv_sq_add hX]; exact le_add_of_nonneg_right (sq_nonneg _)
/-- Among solutions of `Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ`, `‖X‖ = ‖B.pinv * A * C.pinv‖` iff
`X = B.pinv * A * C.pinv`. -/
theorem norm_eq_norm_pinv_mul_mul_pinv_iff {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} (hX : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ) :
    ‖X‖ = ‖B.pinv * A * C.pinv‖ ↔ X = B.pinv * A * C.pinv := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := norm_sq_eq_norm_pinv_mul_mul_pinv_sq_add hX; rw [heq] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp <| le_antisymm
    (by nlinarith [norm_nonneg (X - B.pinv * A * C.pinv)]) (norm_nonneg _))
/-- **Existence and uniqueness of the minimum-norm bilinear Frobenius minimizer.** -/
theorem existsUnique_isBilinearFrobeniusMinimizer_min_norm (A : Matrix m n 𝕜) (B : Matrix m g 𝕜)
    (C : Matrix h n 𝕜) : ∃! X₀ : Matrix g h 𝕜, IsBilinearFrobeniusMinimizer A B C X₀ ∧
      ∀ X : Matrix g h 𝕜, IsBilinearFrobeniusMinimizer A B C X → ‖X₀‖ ≤ ‖X‖ := by
  refine ⟨B.pinv * A * C.pinv, ⟨isBilinearFrobeniusMinimizer_pinv A B C, fun X hX ↦
    norm_pinv_mul_mul_pinv_le_of_bilinear_normal_eq
      (isBilinearFrobeniusMinimizer_iff_normal_eq.mp hX)⟩, fun X ⟨hX, hmin⟩ ↦ ?_⟩
  have hnorm := isBilinearFrobeniusMinimizer_iff_normal_eq.mp hX
  exact (norm_eq_norm_pinv_mul_mul_pinv_iff hnorm).mp <|
    le_antisymm (hmin _ (isBilinearFrobeniusMinimizer_pinv A B C))
      (norm_pinv_mul_mul_pinv_le_of_bilinear_normal_eq hnorm)
private lemma right_to_bilinear_normal_eq [DecidableEq m] {A : Matrix m n 𝕜} {C : Matrix h n 𝕜}
    {Y : Matrix m h 𝕜} (hY : Y * C * Cᴴ = A * Cᴴ) :
    (1 : Matrix m m 𝕜)ᴴ * 1 * Y * C * Cᴴ = (1 : Matrix m m 𝕜)ᴴ * A * Cᴴ := by
  simpa only [conjTranspose_one, Matrix.one_mul] using hY
/-- One-sided right Pythagorean norm identity for `Y₀ = A * Cᴴ * (C * Cᴴ).pinv = A * C.pinv`. -/
theorem norm_sq_eq_norm_right_gram_pinv_sq_add {A : Matrix m n 𝕜} {C : Matrix h n 𝕜}
    {Y : Matrix m h 𝕜} (hY : Y * C * Cᴴ = A * Cᴴ) :
    ‖Y‖ ^ 2 = ‖A * Cᴴ * (C * Cᴴ).pinv‖ ^ 2 + ‖Y - A * Cᴴ * (C * Cᴴ).pinv‖ ^ 2 := by
  classical simpa only [pinv_one, Matrix.one_mul, mul_conjTranspose_mul_pinv_gram] using
    norm_sq_eq_norm_pinv_mul_mul_pinv_sq_add (right_to_bilinear_normal_eq hY)
/-- Equality characterization `‖Y‖ = ‖A * Cᴴ * (C * Cᴴ).pinv‖ ↔ Y = A * Cᴴ * (C * Cᴴ).pinv`. -/
theorem norm_eq_norm_right_gram_pinv_iff {A : Matrix m n 𝕜} {C : Matrix h n 𝕜} {Y : Matrix m h 𝕜}
    (hY : Y * C * Cᴴ = A * Cᴴ) :
    ‖Y‖ = ‖A * Cᴴ * (C * Cᴴ).pinv‖ ↔ Y = A * Cᴴ * (C * Cᴴ).pinv := by
  classical simpa only [pinv_one, Matrix.one_mul, mul_conjTranspose_mul_pinv_gram] using
    norm_eq_norm_pinv_mul_mul_pinv_iff (right_to_bilinear_normal_eq hY)
/-- **Existence and uniqueness of the minimum-norm right Frobenius minimizer.** -/
theorem existsUnique_isRightFrobeniusMinimizer_min_norm (A : Matrix m n 𝕜) (C : Matrix h n 𝕜) :
    ∃! Y₀ : Matrix m h 𝕜, IsRightFrobeniusMinimizer A C Y₀ ∧
      ∀ Y : Matrix m h 𝕜, IsRightFrobeniusMinimizer A C Y → ‖Y₀‖ ≤ ‖Y‖ := by
  classical simpa only [isBilinearFrobeniusMinimizer_one_left_iff] using
    existsUnique_isBilinearFrobeniusMinimizer_min_norm A (1 : Matrix m m 𝕜) C
private lemma left_to_bilinear_normal_eq [DecidableEq h] {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜}
    {X : Matrix g h 𝕜} (hX : Bᴴ * B * X = Bᴴ * Y) :
    Bᴴ * B * X * (1 : Matrix h h 𝕜) * (1 : Matrix h h 𝕜)ᴴ = Bᴴ * Y * (1 : Matrix h h 𝕜)ᴴ := by
  simpa only [conjTranspose_one, Matrix.mul_one] using hX
/-- One-sided left Pythagorean norm identity for `X₀ = (Bᴴ * B).pinv * Bᴴ * Y = B.pinv * Y`. -/
theorem norm_sq_eq_norm_left_gram_pinv_sq_add {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜}
    {X : Matrix g h 𝕜} (hX : Bᴴ * B * X = Bᴴ * Y) :
    ‖X‖ ^ 2 = ‖(Bᴴ * B).pinv * Bᴴ * Y‖ ^ 2 + ‖X - (Bᴴ * B).pinv * Bᴴ * Y‖ ^ 2 := by
  classical simpa only [pinv_one, Matrix.mul_one, pinv_gram_mul_conjTranspose_mul] using
    norm_sq_eq_norm_pinv_mul_mul_pinv_sq_add (left_to_bilinear_normal_eq hX)
/-- Equality characterization `‖X‖ = ‖(Bᴴ * B).pinv * Bᴴ * Y‖ ↔ X = (Bᴴ * B).pinv * Bᴴ * Y`. -/
theorem norm_eq_norm_left_gram_pinv_iff {Y : Matrix m h 𝕜} {B : Matrix m g 𝕜} {X : Matrix g h 𝕜}
    (hX : Bᴴ * B * X = Bᴴ * Y) :
    ‖X‖ = ‖(Bᴴ * B).pinv * Bᴴ * Y‖ ↔ X = (Bᴴ * B).pinv * Bᴴ * Y := by
  classical simpa only [pinv_one, Matrix.mul_one, pinv_gram_mul_conjTranspose_mul] using
    norm_eq_norm_pinv_mul_mul_pinv_iff (left_to_bilinear_normal_eq hX)
/-- **Existence and uniqueness of the minimum-norm left Frobenius minimizer.** -/
theorem existsUnique_isLeftFrobeniusMinimizer_min_norm (Y : Matrix m h 𝕜) (B : Matrix m g 𝕜) :
    ∃! X₀ : Matrix g h 𝕜, IsLeftFrobeniusMinimizer Y B X₀ ∧
      ∀ X : Matrix g h 𝕜, IsLeftFrobeniusMinimizer Y B X → ‖X₀‖ ≤ ‖X‖ := by
  classical simpa only [isBilinearFrobeniusMinimizer_one_right_iff] using
    existsUnique_isBilinearFrobeniusMinimizer_min_norm Y B (1 : Matrix h h 𝕜)
end NormalEquationsAndMinNorm

/-! ### 4. Complex `2 × 2` Counterexamples for Homogeneous Kernel Formulas -/

/-- **Concrete `2 × 2` complex counterexample to completeness of the two-sided factored kernel.** -/
theorem bilinear_general_sol_eq14_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℂ := 0
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![0, 0]]
    B ≠ 0 ∧ C ≠ 0 ∧ Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
          X = B.pinv * A * C.pinv + (1 - B.pinv * B) * M * (1 - C * C.pinv) := by
  intro B C A X
  have hXC : X * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, C, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun h ↦ by simpa [B] using congrArg (fun N ↦ N 0 0) h,
    fun h ↦ by simpa [C] using congrArg (fun N ↦ N 0 0) h,
    by simp only [B, A, conjTranspose_one, Matrix.one_mul, hXC, Matrix.zero_mul, Matrix.mul_zero],
    fun ⟨M, hM⟩ ↦ ?_⟩
  rw [show B.pinv * A * C.pinv + (1 - B.pinv * B) * M * (1 - C * C.pinv) = 0 by
    simp [B, A, pinv_one]] at hM
  simpa [X] using congrArg (fun N ↦ N 0 1) hM
private lemma two_smul_one_pinv_witness :
    let S : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    S ≠ 0 ∧ (1 - (S * Sᴴ).pinv) * (S * Sᴴ) ≠ 0 ∧ (Sᴴ * S) * (1 - (Sᴴ * S).pinv) ≠ 0 := by
  intro S
  have hSH : Sᴴ = S := by simp [S]
  have hSS : S * S = (4 : ℂ) • 1 := by
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hpinv : ((4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).pinv = (4⁻¹ : ℂ) • 1 := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hm1 : ((4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((4⁻¹ : ℂ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    have hm2 : ((4⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((4 : ℂ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [isMoorePenroseInverse_iff, hm1, hm2, Matrix.one_mul, Matrix.one_mul]
    exact ⟨rfl, rfl, isHermitian_one, isHermitian_one⟩
  rw [hSH, hSS, hpinv]
  refine ⟨fun h ↦ by simpa [S] using congrArg (fun N ↦ N 0 0) h, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    { have h00 := congrArg (fun N ↦ N 0 0) h; simp at h00; norm_num at h00 }
/-- **Concrete `2 × 2` complex counterexample for `Y = Y₀ + K * (1 - (C * Cᴴ).pinv)`.** -/
theorem right_general_sol_eq41_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := 0
    let K : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := A * Cᴴ * (C * Cᴴ).pinv + K * (1 - (C * Cᴴ).pinv)
    C ≠ 0 ∧ Y * C * Cᴴ ≠ A * Cᴴ ∧ ¬ IsRightFrobeniusMinimizer A C Y := by
  intro C A K Y; obtain ⟨hC, hne0, _⟩ := two_smul_one_pinv_witness
  have hne : Y * C * Cᴴ ≠ A * Cᴴ := fun h ↦ hne0 <| by
    simpa only [Y, A, K, Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_assoc] using h
  exact ⟨hC, hne, fun hmin ↦ hne (isRightFrobeniusMinimizer_iff_normal_eq.mp hmin)⟩
/-- **Concrete `2 × 2` complex counterexample for `X = X₀ + (1 - (Bᴴ * B).pinv) * H`.** -/
theorem left_general_sol_eq49_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 0
    let H : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := (Bᴴ * B).pinv * Bᴴ * Y + (1 - (Bᴴ * B).pinv) * H
    B ≠ 0 ∧ Bᴴ * B * X ≠ Bᴴ * Y ∧ ¬ IsLeftFrobeniusMinimizer Y B X := by
  intro B Y H X; obtain ⟨hB, _, hne0⟩ := two_smul_one_pinv_witness
  have hne : Bᴴ * B * X ≠ Bᴴ * Y := fun h ↦ hne0 <| by
    simpa only [X, Y, H, Matrix.mul_zero, zero_add, Matrix.mul_one] using h
  exact ⟨hB, hne, fun hmin ↦ hne (isLeftFrobeniusMinimizer_iff_normal_eq.mp hmin)⟩

/-! ### 5. Multi-Block Equivalence and Orthogonal Block Decoupling -/

section PureBlocks
variable {ι κ R : Type*} {g : ι → Type*} {h : κ → Type*}
/-- Equivalence assembling `X : ∀ i j, Matrix (g i) (h j) R` into a single block matrix. -/
def blockMatrixEquiv : (∀ i j, Matrix (g i) (h j) R) ≃ Matrix (Σ i, g i) (Σ j, h j) R where
  toFun X := Matrix.of fun p q ↦ X p.1 q.1 p.2 q.2
  invFun M i j := Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
theorem blockMatrixEquiv_def (X : ∀ i j, Matrix (g i) (h j) R) :
    blockMatrixEquiv X = Matrix.of fun p q ↦ X p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem blockMatrixEquiv_apply (X : ∀ i j, Matrix (g i) (h j) R) (p : Σ i, g i)
    (q : Σ j, h j) : blockMatrixEquiv X p q = X p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem blockMatrixEquiv_symm_apply (M : Matrix (Σ i, g i) (Σ j, h j) R) (i : ι)
    (j : κ) (a : g i) (b : h j) : blockMatrixEquiv.symm M i j a b = M ⟨i, a⟩ ⟨j, b⟩ := rfl
end PureBlocks
section SemiringBlocks
variable {ι κ m n R : Type*} {g : ι → Type*} {h : κ → Type*} [Semiring R]
  [Fintype ι] [Fintype κ] [∀ i, Fintype (g i)] [∀ j, Fintype (h j)]
/-- Multi-block bilinear matrix approximation sum `∑ i, ∑ j, B i * X i j * C j`. -/
def bilinearApproxSum (B : ∀ i, Matrix m (g i) R) (C : ∀ j, Matrix (h j) n R)
    (X : ∀ i j, Matrix (g i) (h j) R) : Matrix m n R := ∑ i, ∑ j, B i * X i j * C j
theorem bilinearApproxSum_def (B : ∀ i, Matrix m (g i) R) (C : ∀ j, Matrix (h j) n R)
    (X : ∀ i j, Matrix (g i) (h j) R) : bilinearApproxSum B C X = ∑ i, ∑ j, B i * X i j * C j := rfl
@[simp, grind =] theorem bilinearApproxSum_zero (B : ∀ i, Matrix m (g i) R)
    (C : ∀ j, Matrix (h j) n R) : bilinearApproxSum B C 0 = 0 := by simp [bilinearApproxSum]
@[simp, grind =] theorem bilinearApproxSum_add (B : ∀ i, Matrix m (g i) R)
    (C : ∀ j, Matrix (h j) n R) (X₁ X₂ : ∀ i j, Matrix (g i) (h j) R) :
    bilinearApproxSum B C (X₁ + X₂) = bilinearApproxSum B C X₁ + bilinearApproxSum B C X₂ := by
  simp [bilinearApproxSum, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
/-- `bilinearApproxSum B C X = sigmaFromCols B * blockMatrixEquiv X * sigmaFromRows C`. -/
theorem bilinearApproxSum_eq_sigmaFromCols_mul (B : ∀ i, Matrix m (g i) R)
    (C : ∀ j, Matrix (h j) n R) (X : ∀ i j, Matrix (g i) (h j) R) :
    bilinearApproxSum B C X = sigmaFromCols B * blockMatrixEquiv X * sigmaFromRows C :=
  (sigmaFromCols_mul_mul_sigmaFromRows B (blockMatrixEquiv X) C).symm
end SemiringBlocks

section RCLikeBlocks
variable {𝕜 ι κ m n : Type*} {g : ι → Type*} {h : κ → Type*} [RCLike 𝕜]

/-- `⨆ i, LinearMap.range (B i).mulVecLin = LinearMap.range (sigmaFromCols B).mulVecLin`. -/
theorem iSup_range_mulVecLin_eq_range_sigmaFromCols [Fintype ι] [∀ i, Fintype (g i)]
    (B : ∀ i, Matrix m (g i) 𝕜) :
    (⨆ i, LinearMap.range (B i).mulVecLin) = LinearMap.range (sigmaFromCols B).mulVecLin := by
  classical
  refine le_antisymm (iSup_le fun i ↦ ?_) fun _ ⟨w, hw⟩ ↦ ?_
  · rintro _ ⟨v, rfl⟩; refine ⟨fun p ↦ Pi.single (M := fun k ↦ g k → 𝕜) i v p.1 p.2, ?_⟩
    ext r; simp only [mulVecLin_apply, mulVec, dotProduct, sigmaFromCols_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rw [← hw, show (sigmaFromCols B).mulVecLin w = ∑ i, (B i).mulVecLin (fun c ↦ w ⟨i, c⟩) by
      ext r; simp [mulVec, dotProduct, Fintype.sum_sigma]]
    exact Submodule.sum_mem _ fun i _ ↦
      le_iSup (fun k ↦ LinearMap.range (B k).mulVecLin) i ⟨fun c ↦ w ⟨i, c⟩, rfl⟩
/-- `⨆ j, LinearMap.range (C j)ᴴ.mulVecLin = LinearMap.range (sigmaFromRows C)ᴴ.mulVecLin`. -/
theorem iSup_range_conjTranspose_mulVecLin_eq_range_sigmaFromRows [Fintype κ]
    [∀ j, Fintype (h j)] (C : ∀ j, Matrix (h j) n 𝕜) :
    (⨆ j, LinearMap.range (C j)ᴴ.mulVecLin) = LinearMap.range (sigmaFromRows C)ᴴ.mulVecLin := by
  rw [conjTranspose_sigmaFromRows, iSup_range_mulVecLin_eq_range_sigmaFromCols]
/-- Collective `EuclideanSpace` range identity for `sigmaFromCols`. -/
theorem iSup_range_toEuclideanLin_eq_range_sigmaFromCols [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (g i)] [∀ i, DecidableEq (g i)] (B : ∀ i, Matrix m (g i) 𝕜) :
    (⨆ i, LinearMap.range (B i).toEuclideanLin) =
      LinearMap.range (sigmaFromCols B).toEuclideanLin := by
  simp_rw [range_toEuclideanLin_eq_map, ← Submodule.map_iSup,
    iSup_range_mulVecLin_eq_range_sigmaFromCols]
/-- Collective `EuclideanSpace` adjoint-range identity for `sigmaFromRows`. -/
theorem iSup_range_conjTranspose_toEuclideanLin_eq_range_sigmaFromRows [Fintype κ]
    [DecidableEq κ] [∀ j, Fintype (h j)] [∀ j, DecidableEq (h j)] (C : ∀ j, Matrix (h j) n 𝕜) :
    (⨆ j, LinearMap.range (C j)ᴴ.toEuclideanLin) =
      LinearMap.range (sigmaFromRows C)ᴴ.toEuclideanLin := by
  rw [conjTranspose_sigmaFromRows, iSup_range_toEuclideanLin_eq_range_sigmaFromCols]
/-- Multi-block Frobenius approximation minimizer predicate. -/
def IsBlockBilinearFrobeniusMinimizer [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
    [∀ i, Fintype (g i)] [∀ j, Fintype (h j)] (A : Matrix m n 𝕜) (B : ∀ i, Matrix m (g i) 𝕜)
    (C : ∀ j, Matrix (h j) n 𝕜) (X : ∀ i j, Matrix (g i) (h j) 𝕜) : Prop :=
  ∀ X' : ∀ i j, Matrix (g i) (h j) 𝕜,
    ‖A - bilinearApproxSum B C X‖ ≤ ‖A - bilinearApproxSum B C X'‖
theorem isBlockBilinearFrobeniusMinimizer_def [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
    [∀ i, Fintype (g i)] [∀ j, Fintype (h j)] (A : Matrix m n 𝕜) (B : ∀ i, Matrix m (g i) 𝕜)
    (C : ∀ j, Matrix (h j) n 𝕜) (X : ∀ i j, Matrix (g i) (h j) 𝕜) :
    IsBlockBilinearFrobeniusMinimizer A B C X ↔
      ∀ X', ‖A - bilinearApproxSum B C X‖ ≤ ‖A - bilinearApproxSum B C X'‖ := Iff.rfl
@[simp, grind =] theorem isBlockBilinearFrobeniusMinimizer_iff [Fintype ι] [Fintype κ] [Fintype m]
    [Fintype n] [∀ i, Fintype (g i)] [∀ j, Fintype (h j)] {A : Matrix m n 𝕜}
    {B : ∀ i, Matrix m (g i) 𝕜} {C : ∀ j, Matrix (h j) n 𝕜} {X : ∀ i j, Matrix (g i) (h j) 𝕜} :
    IsBlockBilinearFrobeniusMinimizer A B C X ↔
      ∀ X', ‖A - bilinearApproxSum B C X‖ ≤ ‖A - bilinearApproxSum B C X'‖ := Iff.rfl
private lemma frobenius_norm_sq_eq {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q 𝕜) :
    ‖M‖ ^ 2 = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]
/-- `‖blockMatrixEquiv X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2`. -/
theorem norm_blockMatrixEquiv_sq [Fintype ι] [Fintype κ] [∀ i, Fintype (g i)] [∀ j, Fintype (h j)]
    (X : ∀ i j, Matrix (g i) (h j) 𝕜) : ‖blockMatrixEquiv X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq, blockMatrixEquiv_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
/-- **Equivalence of multi-block and consolidated bilinear Frobenius minimization.** -/
theorem isBlockBilinearFrobeniusMinimizer_iff_blockMatrixEquiv [Fintype ι] [Fintype κ] [Fintype m]
    [Fintype n] [∀ i, Fintype (g i)] [∀ j, Fintype (h j)] {A : Matrix m n 𝕜}
    {B : ∀ i, Matrix m (g i) 𝕜} {C : ∀ j, Matrix (h j) n 𝕜} {X : ∀ i j, Matrix (g i) (h j) 𝕜} :
    IsBlockBilinearFrobeniusMinimizer A B C X ↔
      IsBilinearFrobeniusMinimizer A (sigmaFromCols B) (sigmaFromRows C)
        (blockMatrixEquiv X) := by
  rw [isBlockBilinearFrobeniusMinimizer_iff, isBilinearFrobeniusMinimizer_iff,
    bilinearApproxSum_eq_sigmaFromCols_mul]
  exact ⟨fun h M' ↦ by
    simpa only [bilinearApproxSum_eq_sigmaFromCols_mul, blockMatrixEquiv.apply_symm_apply]
      using h (blockMatrixEquiv.symm M'),
    fun h X' ↦ by rw [bilinearApproxSum_eq_sigmaFromCols_mul]; exact h (blockMatrixEquiv X')⟩
/-- Under mutual orthogonality, assembling `(B i).pinv * A * (C j).pinv` yields
`(sigmaFromCols B).pinv * A * (sigmaFromRows C).pinv`. -/
theorem blockMatrixEquiv_pinv_eq_of_pairwise_orthogonal [Fintype ι] [Fintype κ] [Fintype m]
    [Fintype n] [∀ i, Fintype (g i)] [∀ j, Fintype (h j)] (A : Matrix m n 𝕜)
    {B : ∀ i, Matrix m (g i) 𝕜} {C : ∀ j, Matrix (h j) n 𝕜}
    (hB : ∀ i₁ i₂, i₁ ≠ i₂ → (B i₁)ᴴ * B i₂ = 0) (hC : ∀ j₁ j₂, j₁ ≠ j₂ → C j₁ * (C j₂)ᴴ = 0) :
    blockMatrixEquiv (fun i j ↦ (B i).pinv * A * (C j).pinv) =
      (sigmaFromCols B).pinv * A * (sigmaFromRows C).pinv := by
  classical
  rw [(pinv_sigmaFromCols_of_ortho hB).1, (pinv_sigmaFromRows_of_ortho hC).1]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockMatrixEquiv_apply, Matrix.mul_apply, sigmaFromRows_apply, sigmaFromCols_apply]
/-- **Orthogonal block decoupling theorem**. -/
theorem isBlockBilinearFrobeniusMinimizer_pinv_of_pairwise_orthogonal [Fintype ι] [Fintype κ]
    [Fintype m] [Fintype n] [∀ i, Fintype (g i)] [∀ j, Fintype (h j)] (A : Matrix m n 𝕜)
    {B : ∀ i, Matrix m (g i) 𝕜} {C : ∀ j, Matrix (h j) n 𝕜}
    (hB : ∀ i₁ i₂, i₁ ≠ i₂ → (B i₁)ᴴ * B i₂ = 0) (hC : ∀ j₁ j₂, j₁ ≠ j₂ → C j₁ * (C j₂)ᴴ = 0) :
    IsBlockBilinearFrobeniusMinimizer A B C (fun i j ↦ (B i).pinv * A * (C j).pinv) ∧
      blockMatrixEquiv (fun i j ↦ (B i).pinv * A * (C j).pinv) =
        (sigmaFromCols B).pinv * A * (sigmaFromRows C).pinv := by
  have heq := blockMatrixEquiv_pinv_eq_of_pairwise_orthogonal A hB hC
  exact ⟨isBlockBilinearFrobeniusMinimizer_iff_blockMatrixEquiv.mpr
    (heq ▸ isBilinearFrobeniusMinimizer_pinv A (sigmaFromCols B) (sigmaFromRows C)), heq⟩
/-- **Concrete `2`-block complex counterexample without mutual orthogonality.** -/
theorem not_isBlockBilinearFrobeniusMinimizer_pinv_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, 0]]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, P]
    let C : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![1]
    (B 0)ᴴ * B 1 ≠ 0 ∧ (∀ j₁ j₂, j₁ ≠ j₂ → C j₁ * (C j₂)ᴴ = 0) ∧
      ¬ IsBlockBilinearFrobeniusMinimizer P B C (fun i j ↦ (B i).pinv * P * (C j).pinv) := by
  intro P B C
  refine ⟨fun h ↦ by simpa [B, P] using congrArg (fun M ↦ M 0 0) h,
    fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂)), fun hmin ↦ ?_⟩
  let X' : ∀ _ : Fin 2, ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun i _ ↦ if i = 0 then P else 0
  have hle := hmin X'
  rw [show bilinearApproxSum B C X' = P by
    ext r s; fin_cases r <;> fin_cases s <;> simp [bilinearApproxSum, X', B, C, P],
    sub_self, norm_zero] at hle
  have h00 := congrArg (fun M ↦ M 0 0) (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  rw [show bilinearApproxSum B C (fun i j ↦ (B i).pinv * P * (C j).pinv) = P + P by
    simp [bilinearApproxSum, Fin.sum_univ_two, B, C, pinv_one, ← Matrix.mul_assoc,
      mul_pinv_mul_self]] at h00
  simp [P] at h00
end RCLikeBlocks

end Papers.arxiv_2412_10614
