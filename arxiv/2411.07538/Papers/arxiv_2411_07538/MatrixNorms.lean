module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingqing Song, Boran Han, Shuai Zhang, Jie
   Ding, Mingyi Hong, "Unraveling the Gradient Descent Dynamics of Transformers",
   arXiv:2411.07538 (v1), https://arxiv.org/abs/2411.07538. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norms, Singular Values, Block Matrices, and Vectorization

This module defines the Frobenius and Euclidean operator norms, singular-value extrema,
block-diagonal multi-head matrices, head output projections, column- and row-major vectorizations,
and entrywise extrema used in the formalization of Song et al. (`arXiv:2411.07538v1`).

## Main declarations

- Matrix norms and singular values: `frobNorm`, `opNorm`, `largestSingularValue`,
  `minRowSingularValue`, `minSingularValue`.
- Block structures, vectorization, and extrema: `blockDiag`, `headOutput`, `minHeadOutputNorm`,
  `vecCol`, `vecRow`, `minAbsEntry`, `minEntry`.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2411_07538

/-! ### 1. Matrix Norms and Singular Values -/

section MatrixNorms

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm `‖A‖_F` of a real matrix `A`. -/
def frobNorm {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) : ℝ := ‖A‖

/-- Definitional expansion of `frobNorm`. -/
theorem frobNorm_def {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    frobNorm A = ‖A‖ := by rfl

/-- Euclidean (`ℓ²` operator) norm `‖A‖_2` of a real matrix `A`. -/
def opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] (A : Matrix p q ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖A‖

/-- Definitional expansion of `opNorm`. -/
theorem opNorm_def {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] (A : Matrix p q ℝ) :
    opNorm A = open scoped Matrix.Norms.L2Operator in ‖A‖ := by rfl

/-- Largest singular value `σ_max(A)` of a real matrix `A`. -/
def largestSingularValue {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues 0

/-- Definitional expansion of `largestSingularValue`. -/
theorem largestSingularValue_def {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) :
    largestSingularValue A = (Matrix.toEuclideanLin A).singularValues 0 := by rfl

/-- Smallest row-rank singular value `σ_{|p| - 1}(A)` of a real matrix `A : Matrix p q ℝ`,
which is strictly positive if and only if `p` is nonempty, `|p| ≤ |q|`, and `A` has full row
rank. -/
def minRowSingularValue {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues (Fintype.card p - 1)

/-- Definitional expansion of `minRowSingularValue`. -/
theorem minRowSingularValue_def {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) :
    minRowSingularValue A = (Matrix.toEuclideanLin A).singularValues (Fintype.card p - 1) := by rfl

/-- Smallest singular value `σ_{min(|p|, |q|) - 1}(A)` of a real matrix `A : Matrix p q ℝ`. -/
def minSingularValue {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues (min (Fintype.card p) (Fintype.card q) - 1)

/-- Definitional expansion of `minSingularValue`. -/
theorem minSingularValue_def {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) :
    minSingularValue A =
      (Matrix.toEuclideanLin A).singularValues (min (Fintype.card p) (Fintype.card q) - 1) := by rfl

/-- Non-negativity of the Frobenius norm `frobNorm`. -/
theorem frobNorm_nonneg {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    0 ≤ frobNorm A := norm_nonneg A

/-- Squared Frobenius norm equals the sum of squared matrix entries. -/
theorem frobNorm_sq {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    frobNorm A ^ 2 = ∑ i : p, ∑ j : q, A i j ^ 2 := by
  have h1 := norm_sq_eq_re_inner (𝕜 := ℝ) A
  rw [Matrix.frobenius_real_inner_eq_sum_mul] at h1
  simpa [frobNorm_def, sq] using h1

@[simp]
theorem frobNorm_zero {p q : Type*} [Fintype p] [Fintype q] :
    frobNorm (0 : Matrix p q ℝ) = 0 := norm_zero

@[simp]
theorem frobNorm_neg {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    frobNorm (-A) = frobNorm A := norm_neg A

/-- Symmetry of Frobenius norm difference `frobNorm (A - B) = frobNorm (B - A)`. -/
theorem frobNorm_sub_comm {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [← frobNorm_neg, neg_sub]

/-- Triangle inequality for `frobNorm`. -/
theorem frobNorm_add_le {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := norm_add_le A B

/-- Triangle inequality for the Frobenius norm of a matrix difference. -/
theorem frobNorm_sub_le {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

@[simp]
theorem frobNorm_smul {p q : Type*} [Fintype p] [Fintype q] (c : ℝ) (A : Matrix p q ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  simpa [frobNorm_def, Real.norm_eq_abs] using norm_smul c A

@[simp]
theorem frobNorm_transpose {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq, frobNorm_sq]
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Each entry's absolute value is bounded above by the Frobenius norm. -/
theorem abs_apply_le_frobNorm {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ)
    (i : p) (j : q) : |A i j| ≤ frobNorm A := by
  refine (sq_le_sq₀ (abs_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [sq_abs, frobNorm_sq]
  have h1 : A i j ^ 2 ≤ ∑ c : q, A i c ^ 2 :=
    Finset.single_le_sum (f := fun c ↦ A i c ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact h1.trans (Finset.single_le_sum (f := fun r ↦ ∑ c : q, A r c ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Submultiplicativity of the Frobenius norm under matrix multiplication. -/
theorem frobNorm_mul_le {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))).mp ?_
  rw [mul_pow, frobNorm_sq, frobNorm_sq, frobNorm_sq]
  calc ∑ i : p, ∑ k : r, (A * B) i k ^ 2
      ≤ ∑ i : p, ∑ k : r, (∑ j : q, A i j ^ 2) * (∑ j : q, B j k ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        simpa [Matrix.mul_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
    _ = (∑ i : p, ∑ j : q, A i j ^ 2) * (∑ j : q, ∑ k : r, B j k ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm

/-- Frobenius norm bound for a Hadamard product with a `[0, 1]`-valued mask matrix `S`. -/
theorem frobNorm_hadamard_le_of_nonneg_le_one {p q : Type*} [Fintype p] [Fintype q]
    (A S : Matrix p q ℝ) (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i j, S i j ≤ 1) :
    frobNorm (A ⊙ S) ≤ frobNorm A := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq, frobNorm_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.hadamard_apply, mul_pow]
  have hs : S i j ^ 2 ≤ 1 := by nlinarith [h0 i j, h1 i j]
  nlinarith [sq_nonneg (A i j)]

/-- Submultiplicativity of `frobNorm` under the entrywise Hadamard product `⊙`. -/
theorem frobNorm_hadamard_le_mul {p q : Type*} [Fintype p] [Fintype q]
    (A B : Matrix p q ℝ) :
    frobNorm (A ⊙ B) ≤ frobNorm A * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))).mp ?_
  rw [mul_pow, frobNorm_sq, frobNorm_sq, frobNorm_sq]
  have hdiag : ∑ i : p, ∑ j : q, (A ⊙ B) i j ^ 2 ≤
      ∑ i₁ : p, ∑ j₁ : q, ∑ i₂ : p, ∑ j₂ : q, A i₁ j₁ ^ 2 * B i₂ j₂ ^ 2 := by
    refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun j₁ _ ↦ ?_
    rw [Matrix.hadamard_apply, mul_pow]
    refine (Finset.single_le_sum (f := fun j₂ ↦ A i₁ j₁ ^ 2 * B i₁ j₂ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j₁)).trans ?_
    exact Finset.single_le_sum (f := fun i₂ ↦ ∑ j₂ : q, A i₁ j₁ ^ 2 * B i₂ j₂ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₁)
  refine hdiag.trans_eq ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

end MatrixNorms

section OperatorNorms

open scoped Matrix.Norms.L2Operator

/-- Non-negativity of the Euclidean operator norm `opNorm`. -/
theorem opNorm_nonneg {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : 0 ≤ opNorm A := norm_nonneg A

@[simp]
theorem opNorm_zero {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] :
    opNorm (0 : Matrix p q ℝ) = 0 := norm_zero

@[simp]
theorem opNorm_neg {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] (A : Matrix p q ℝ) :
    opNorm (-A) = opNorm A := norm_neg A

/-- Triangle inequality for the Euclidean operator norm `opNorm`. -/
theorem opNorm_add_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A B : Matrix p q ℝ) : opNorm (A + B) ≤ opNorm A + opNorm B := norm_add_le A B

/-- Triangle inequality for the Euclidean operator norm of a matrix difference. -/
theorem opNorm_sub_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A B : Matrix p q ℝ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  rw [sub_eq_add_neg, ← opNorm_neg B]
  exact opNorm_add_le A (-B)

@[simp]
theorem opNorm_smul {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (c : ℝ) (A : Matrix p q ℝ) : opNorm (c • A) = |c| * opNorm A := by
  simpa [opNorm_def, Real.norm_eq_abs] using norm_smul c A

/-- Each matrix entry's absolute value is bounded above by the Euclidean operator norm. -/
theorem abs_apply_le_opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (i : p) (j : q) : |A i j| ≤ opNorm A := by
  simpa [opNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j

/-- The Euclidean operator norm is bounded above by the Frobenius norm. -/
theorem opNorm_le_frobNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : opNorm A ≤ frobNorm A := by
  rw [opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobNorm_sq]
  calc ∑ i : p, ‖((Matrix.toEuclideanLin A).toContinuousLinearMap x).ofLp i‖ ^ 2
      = ∑ i : p, (∑ j : q, A i j * x.ofLp j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i : p, (∑ j : q, A i j ^ 2) * (∑ j : q, x.ofLp j ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    _ = (∑ i : p, ∑ j : q, A i j ^ 2) * ∑ j : q, ‖x.ofLp j‖ ^ 2 := by
        rw [Finset.sum_mul]
        simp [Real.norm_eq_abs, sq_abs]

/-- Frobenius norm bounded by `√|q|` times the Euclidean operator norm. -/
theorem frobNorm_le_sqrt_card_mul_opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : frobNorm A ≤ Real.sqrt (Fintype.card q) * opNorm A := by
  simpa [frobNorm_def, opNorm_def] using Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A

/-- Submultiplicativity of the Euclidean operator norm under matrix multiplication. -/
theorem opNorm_mul_le {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simpa [opNorm_def] using Matrix.l2_opNorm_mul A B

/-- Frobenius norm of a matrix product bounded by `frobNorm A * opNorm B`. -/
theorem frobNorm_mul_opNorm_le {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    frobNorm (A * B) ≤ frobNorm A * opNorm B := by
  classical
  open scoped Matrix.Norms.L2Operator in
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _))).mp ?_
  rw [mul_pow, frobNorm_sq, frobNorm_sq]
  have hrow : ∀ i : p, ∑ k : r, (A * B) i k ^ 2 ≤ (∑ j : q, A i j ^ 2) * opNorm B ^ 2 := by
    intro i
    let v : EuclideanSpace ℝ q := WithLp.toLp 2 (fun j : q ↦ A i j)
    have hv : ‖v‖ ^ 2 = ∑ j : q, A i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Real.norm_eq_abs, sq_abs]
    have hbv : ‖(EuclideanSpace.equiv r ℝ).symm (Bᵀ *ᵥ v.ofLp)‖ ^ 2 =
        ∑ k : r, (A * B) i k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, Real.norm_eq_abs, sq_abs]
    have hnorm := Bᵀ.l2_opNorm_mulVec v
    have hbt : ‖Bᵀ‖ = ‖B‖ := by
      simpa using Matrix.l2_opNorm_conjTranspose B
    rw [← hbv, ← hv, ← mul_pow, mul_comm]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa [opNorm_def, hbt] using hnorm
  calc ∑ i : p, ∑ k : r, (A * B) i k ^ 2
      ≤ ∑ i : p, (∑ j : q, A i j ^ 2) * opNorm B ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : p, ∑ j : q, A i j ^ 2) * opNorm B ^ 2 := by rw [Finset.sum_mul]

/-- Invariance of the Euclidean operator norm under matrix transpose. -/
theorem opNorm_transpose {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    opNorm Aᵀ = opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  simpa [opNorm_def] using Matrix.l2_opNorm_conjTranspose A

/-- Operator norm of a matrix product bounded by `opNorm A * frobNorm B`. -/
theorem opNorm_mul_frobNorm_le {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    opNorm (A * B) ≤ opNorm A * frobNorm B :=
  (opNorm_mul_le A B).trans (mul_le_mul_of_nonneg_left (opNorm_le_frobNorm B) (opNorm_nonneg A))

/-- Frobenius norm of a matrix product bounded by `opNorm A * frobNorm B`. -/
theorem frobNorm_opNorm_mul_le {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  classical
  rw [← frobNorm_transpose (A * B), Matrix.transpose_mul, mul_comm]
  exact (frobNorm_mul_opNorm_le Bᵀ Aᵀ).trans_eq (by rw [frobNorm_transpose, opNorm_transpose])

/-- Equality of operator and Frobenius norms for column vectors (`Matrix p (Fin 1) ℝ`). -/
theorem opNorm_col_eq_frobNorm {p : Type*} [Fintype p] (v : Matrix p (Fin 1) ℝ) :
    opNorm v = frobNorm v := by
  refine le_antisymm (opNorm_le_frobNorm v) ?_
  simpa using frobNorm_le_sqrt_card_mul_opNorm v

/-- Equality of operator and Frobenius norms for row vectors (`Matrix (Fin 1) q ℝ`). -/
theorem opNorm_row_eq_frobNorm {q : Type*} [Fintype q] [DecidableEq q] (v : Matrix (Fin 1) q ℝ) :
    opNorm v = frobNorm v := by
  classical
  rw [← opNorm_transpose, opNorm_col_eq_frobNorm, frobNorm_transpose]

/-- Non-negativity of the largest singular value `largestSingularValue`. -/
theorem largestSingularValue_nonneg {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : 0 ≤ largestSingularValue A :=
  (Matrix.toEuclideanLin A).singularValues_nonneg 0

/-- Equality between the largest singular value and the Euclidean operator norm. -/
theorem largestSingularValue_eq_opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : largestSingularValue A = opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  rcases isEmpty_or_nonempty q with hq | hq
  · have h0 : opNorm A = 0 := by
      rw [opNorm_def, Matrix.l2_opNorm_def]
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ ?_) (norm_nonneg _)
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    rw [h0, largestSingularValue_def, LinearMap.singularValues_of_finrank_le]
    simp [finrank_euclideanSpace]
  · refine le_antisymm ?_ ?_
    · have h0 : 0 < Module.finrank ℝ (EuclideanSpace ℝ q) := by
        simpa [finrank_euclideanSpace] using Fintype.card_pos
      let v₀ := (Matrix.toEuclideanLin A).rightSingularBasis ⟨0, h0⟩
      have hv₀ : ‖v₀‖ = 1 := (Matrix.toEuclideanLin A).rightSingularBasis.norm_eq_one ⟨0, h0⟩
      have hact := (Matrix.toEuclideanLin A).norm_apply_rightSingularBasis ⟨0, h0⟩
      rw [Fin.val_mk, ← largestSingularValue_def] at hact
      rw [← hact, opNorm_def]
      exact (Matrix.l2_opNorm_mulVec A v₀).trans_eq (by rw [hv₀, mul_one])
    · obtain ⟨v, hv, _, hAv⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self A
      have hmem : v ∈ (Matrix.toEuclideanLin A).rightSingularBasis.spanIndices
          {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ q)) | 0 ≤ (i : ℕ)} := by
        rw [OrthonormalBasis.mem_spanIndices_iff]
        intro i hi
        simp at hi
      have hle := (Matrix.toEuclideanLin A).norm_apply_le_singularValues_mul_norm hmem
      rw [hAv, hv, mul_one] at hle
      simpa [opNorm_def, largestSingularValue_def] using hle

/-- Invariance of the largest singular value under matrix transpose. -/
theorem largestSingularValue_transpose {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    largestSingularValue Aᵀ = largestSingularValue A := by
  rw [largestSingularValue_eq_opNorm, largestSingularValue_eq_opNorm, opNorm_transpose]

/-- Non-negativity of `minRowSingularValue`. -/
theorem minRowSingularValue_nonneg {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : 0 ≤ minRowSingularValue A :=
  (Matrix.toEuclideanLin A).singularValues_nonneg _

/-- Positivity of `minRowSingularValue A` implies nonemptiness of `p` and `|p| ≤ |q|`. -/
theorem card_le_of_minRowSingularValue_pos {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {A : Matrix p q ℝ} (h : 0 < minRowSingularValue A) :
    0 < Fintype.card p ∧ Fintype.card p ≤ Fintype.card q := by
  rw [minRowSingularValue_def] at h
  have hp : 0 < Fintype.card p := by
    by_contra hp0
    have hpz : Fintype.card p = 0 := by omega
    have hle : Module.finrank ℝ (EuclideanSpace ℝ p) ≤ Fintype.card p - 1 := by
      simp [finrank_euclideanSpace, hpz]
    rw [LinearMap.singularValues_of_finrank_le_right _ hle] at h
    exact lt_irrefl 0 h
  have hpq : Fintype.card p ≤ Fintype.card q := by
    by_contra hqp
    have hle : Module.finrank ℝ (EuclideanSpace ℝ q) ≤ Fintype.card p - 1 := by
      rw [finrank_euclideanSpace]
      omega
    rw [LinearMap.singularValues_of_finrank_le _ hle] at h
    exact lt_irrefl 0 h
  exact ⟨hp, hpq⟩

/-- Equality between `minRowSingularValue` and `minSingularValue` when `|p| ≤ |q|`. -/
theorem minRowSingularValue_eq_minSingularValue_of_le {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix p q ℝ) (h : Fintype.card p ≤ Fintype.card q) :
    minRowSingularValue A = minSingularValue A := by
  rw [minRowSingularValue_def, minSingularValue_def, Nat.min_eq_left h]

/-- Coercive lower bound `minRowSingularValue A * frobNorm r ≤ frobNorm (Aᵀ * r)`. -/
theorem minRowSingularValue_mul_frobNorm_le_transpose_mul {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix p q ℝ) (r : Matrix p (Fin 1) ℝ) :
    minRowSingularValue A * frobNorm r ≤ frobNorm (Aᵀ * r) := by
  classical
  rcases isEmpty_or_nonempty p with hp | hp
  · have hr : r = 0 := by ext i j; exact isEmptyElim i
    simp [hr]
  · let T : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ q := Matrix.toEuclideanLin Aᵀ
    let x : EuclideanSpace ℝ p := WithLp.toLp 2 (fun i : p ↦ r i 0)
    have hx : ‖x‖ = frobNorm r := by
      refine (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, frobNorm_sq]
      simp [x, Real.norm_eq_abs, sq_abs]
    have hTx : ‖T x‖ = frobNorm (Aᵀ * r) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, frobNorm_sq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [T, x, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Real.norm_eq_abs, sq_abs]
    have hmem : x ∈ T.rightSingularBasis.spanIndices
        {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) | (i : ℕ) ≤ Fintype.card p - 1} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      exfalso
      apply hi
      simp only [Set.mem_ofPred_eq]
      have hlt : (i : ℕ) < Fintype.card p :=
        (finrank_euclideanSpace (𝕜 := ℝ) (ι := p)) ▸ i.isLt
      omega
    have hbound := T.singularValues_mul_norm_le_norm_apply hmem
    have hadj : T.singularValues (Fintype.card p - 1) = minRowSingularValue A := by
      have hT : T = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        simp [T]
      rw [hT, LinearMap.singularValues_adjoint, minRowSingularValue_def]
    rwa [hadj, hx, hTx] at hbound

/-- A matrix with an identically zero row has `minRowSingularValue A = 0`. -/
theorem minRowSingularValue_eq_zero_of_exists_zero_row {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix p q ℝ) {i₀ : p} (hrow : ∀ j : q, A i₀ j = 0) :
    minRowSingularValue A = 0 := by
  classical
  let e : Matrix p (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = i₀ then 1 else 0
  have he : frobNorm e = 1 := by
    refine (sq_eq_sq₀ (frobNorm_nonneg _) zero_le_one).mp ?_
    rw [frobNorm_sq, Finset.sum_eq_single i₀]
    · simp [e]
    · intro i _ hne
      simp [e, hne]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hmul : Aᵀ * e = 0 := by
    ext j c
    fin_cases c
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [e, hrow j]
    · intro i _ hne
      simp [e, hne]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hle := minRowSingularValue_mul_frobNorm_le_transpose_mul A e
  rw [he, hmul, frobNorm_zero, mul_one] at hle
  exact le_antisymm hle (minRowSingularValue_nonneg A)

private theorem abs_singularValue_sub_le_frobNorm {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A B : Matrix p q ℝ) {i : ℕ}
    (hi : i < min (Fintype.card q) (Fintype.card p)) :
    |(Matrix.toEuclideanLin A).singularValues i -
      (Matrix.toEuclideanLin B).singularValues i| ≤ frobNorm (A - B) := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_le_sq₀ (abs_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [sq_abs]
  have hhw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq
    (k := min (Fintype.card q) (Fintype.card p)) A B
  have hsingle :
      ((Matrix.toEuclideanLin A).singularValues i -
        (Matrix.toEuclideanLin B).singularValues i) ^ 2 ≤
      ∑ k : Fin (min (Fintype.card q) (Fintype.card p)),
        ((Matrix.toEuclideanLin A).singularValues (k : ℕ) -
          (Matrix.toEuclideanLin B).singularValues (k : ℕ)) ^ 2 :=
    Finset.single_le_sum
      (f := fun k : Fin (min (Fintype.card q) (Fintype.card p)) ↦
        ((Matrix.toEuclideanLin A).singularValues (k : ℕ) -
          (Matrix.toEuclideanLin B).singularValues (k : ℕ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨i, hi⟩)
  simpa [frobNorm_def] using hsingle.trans hhw

/-- Hoffman–Wielandt perturbation bound for the largest singular value. -/
theorem abs_largestSingularValue_sub_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A B : Matrix p q ℝ) :
    |largestSingularValue A - largestSingularValue B| ≤ frobNorm (A - B) := by
  rcases isEmpty_or_nonempty p with hp | hp
  · have hA : largestSingularValue A = 0 := by
      rw [largestSingularValue_def, LinearMap.singularValues_of_finrank_le_right]
      simp [finrank_euclideanSpace]
    have hB : largestSingularValue B = 0 := by
      rw [largestSingularValue_def, LinearMap.singularValues_of_finrank_le_right]
      simp [finrank_euclideanSpace]
    simp [hA, hB, frobNorm_nonneg]
  · rcases isEmpty_or_nonempty q with hq | hq
    · have hA : largestSingularValue A = 0 := by
        rw [largestSingularValue_def, LinearMap.singularValues_of_finrank_le]
        simp [finrank_euclideanSpace]
      have hB : largestSingularValue B = 0 := by
        rw [largestSingularValue_def, LinearMap.singularValues_of_finrank_le]
        simp [finrank_euclideanSpace]
      simp [hA, hB, frobNorm_nonneg]
    · exact abs_singularValue_sub_le_frobNorm A B
        (Nat.lt_min.mpr ⟨Fintype.card_pos, Fintype.card_pos⟩)

/-- Hoffman–Wielandt perturbation bound for `minRowSingularValue`. -/
theorem abs_minRowSingularValue_sub_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A B : Matrix p q ℝ) :
    |minRowSingularValue A - minRowSingularValue B| ≤ frobNorm (A - B) := by
  by_cases hp : Fintype.card p = 0
  · have hA : minRowSingularValue A = 0 := by
      rw [minRowSingularValue_def, LinearMap.singularValues_of_finrank_le_right]
      simp [finrank_euclideanSpace, hp]
    have hB : minRowSingularValue B = 0 := by
      rw [minRowSingularValue_def, LinearMap.singularValues_of_finrank_le_right]
      simp [finrank_euclideanSpace, hp]
    simp [hA, hB, frobNorm_nonneg]
  · by_cases hpq : Fintype.card p ≤ Fintype.card q
    · have hi : Fintype.card p - 1 < min (Fintype.card q) (Fintype.card p) := by omega
      exact abs_singularValue_sub_le_frobNorm A B hi
    · have hle : Module.finrank ℝ (EuclideanSpace ℝ q) ≤ Fintype.card p - 1 := by
        rw [finrank_euclideanSpace]
        omega
      have hA : minRowSingularValue A = 0 := by
        rw [minRowSingularValue_def, LinearMap.singularValues_of_finrank_le _ hle]
      have hB : minRowSingularValue B = 0 := by
        rw [minRowSingularValue_def, LinearMap.singularValues_of_finrank_le _ hle]
      simp [hA, hB, frobNorm_nonneg]

end OperatorNorms

/-! ### 2. Block-Diagonal Matrices, Head Slices, Vectorization, and Entrywise Extrema -/

section BlockAndVec

/-- Block-diagonal matrix `diag(W_1, ..., W_H)` built from `H` matrices of size `p × q`. -/
def blockDiag {H p q : ℕ} (W : Fin H → Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin H × Fin p) (Fin H × Fin q) ℝ :=
  Matrix.of fun (h₁, r) (h₂, s) ↦ if h₁ = h₂ then W h₁ r s else 0

/-- Definitional expansion of `blockDiag`. -/
theorem blockDiag_def {H p q : ℕ} (W : Fin H → Matrix (Fin p) (Fin q) ℝ) :
    blockDiag W = Matrix.of fun (h₁, r) (h₂, s) ↦ if h₁ = h₂ then W h₁ r s else 0 := by
  rfl

@[simp]
theorem blockDiag_apply_same {H p q : ℕ} (W : Fin H → Matrix (Fin p) (Fin q) ℝ)
    (h : Fin H) (r : Fin p) (s : Fin q) :
    blockDiag W (h, r) (h, s) = W h r s := by
  simp [blockDiag_def]

@[simp]
theorem blockDiag_apply_of_ne {H p q : ℕ} (W : Fin H → Matrix (Fin p) (Fin q) ℝ)
    {h₁ h₂ : Fin H} (hne : h₁ ≠ h₂) (r : Fin p) (s : Fin q) :
    blockDiag W (h₁, r) (h₂, s) = 0 := by
  simp [blockDiag_def, hne]

/-- Linearity of `blockDiag` with respect to subtraction. -/
theorem blockDiag_sub {H p q : ℕ} (W₁ W₂ : Fin H → Matrix (Fin p) (Fin q) ℝ) :
    blockDiag (fun h ↦ W₁ h - W₂ h) = blockDiag W₁ - blockDiag W₂ := by
  ext ⟨h₁, r⟩ ⟨h₂, s⟩
  by_cases h : h₁ = h₂ <;> simp [blockDiag_def, h]

/-- Linearity of `blockDiag` with respect to scalar multiplication. -/
theorem blockDiag_smul {H p q : ℕ} (c : ℝ) (W : Fin H → Matrix (Fin p) (Fin q) ℝ) :
    blockDiag (fun h ↦ c • W h) = c • blockDiag W := by
  ext ⟨h₁, r⟩ ⟨h₂, s⟩
  by_cases h : h₁ = h₂ <;> simp [blockDiag_def, h]

/-- Squared Frobenius norm of `blockDiag W` equals the sum of squared block Frobenius norms. -/
theorem frobNorm_blockDiag_sq {H p q : ℕ} (W : Fin H → Matrix (Fin p) (Fin q) ℝ) :
    frobNorm (blockDiag W) ^ 2 = ∑ h : Fin H, frobNorm (W h) ^ 2 := by
  rw [frobNorm_sq]
  simp_rw [frobNorm_sq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun r h₂ ↦ ∑ s : Fin q, blockDiag W (h₁, r) (h₂, s) ^ 2)]
  rw [Finset.sum_eq_single h₁]
  · simp
  · intro h₂ _ hne
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    simp [hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ h₁) hmem

/-- Operator norm of each block is bounded above by the operator norm of `blockDiag W`. -/
theorem opNorm_le_opNorm_blockDiag {H p q : ℕ} (W : Fin H → Matrix (Fin p) (Fin q) ℝ)
    (h : Fin H) : opNorm (W h) ≤ opNorm (blockDiag W) := by
  open scoped Matrix.Norms.L2Operator in
  rw [opNorm_def, opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let x' : EuclideanSpace ℝ (Fin H × Fin q) :=
    WithLp.toLp 2 (fun (h', s) ↦ if h' = h then x.ofLp s else 0)
  have hx' : ‖x'‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single h]
    · simp [x']
    · intro h' _ hne
      simp [x', hne]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem
  have hact : ‖((Matrix.toEuclideanLin (W h)).toContinuousLinearMap) x‖ ≤
      ‖(EuclideanSpace.equiv (Fin H × Fin p) ℝ).symm (blockDiag W *ᵥ x'.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hsingle :
        ∑ r : Fin p,
          ‖((EuclideanSpace.equiv (Fin H × Fin p) ℝ).symm
            (blockDiag W *ᵥ x'.ofLp)).ofLp (h, r)‖ ^ 2 ≤
        ∑ h' : Fin H, ∑ r : Fin p,
          ‖((EuclideanSpace.equiv (Fin H × Fin p) ℝ).symm
            (blockDiag W *ᵥ x'.ofLp)).ofLp (h', r)‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun h' ↦ ∑ r : Fin p,
          ‖((EuclideanSpace.equiv (Fin H × Fin p) ℝ).symm
            (blockDiag W *ᵥ x'.ofLp)).ofLp (h', r)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)
    refine le_of_eq_of_le ?_ hsingle
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (fun u : ℝ ↦ ‖u‖ ^ 2) ?_
    change (W h *ᵥ x.ofLp) r = (blockDiag W *ᵥ x'.ofLp) (h, r)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single h]
    · simp [x']
    · intro h' _ hne
      simp [x', hne, hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem
  exact hact.trans (((blockDiag W).l2_opNorm_mulVec x').trans_eq (by rw [hx']))

/-- Operator norm of `blockDiag W` is bounded by any uniform bound on its blocks. -/
theorem opNorm_blockDiag_le {H p q : ℕ} (W : Fin H → Matrix (Fin p) (Fin q) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ h : Fin H, opNorm (W h) ≤ B) :
    opNorm (blockDiag W) ≤ B := by
  open scoped Matrix.Norms.L2Operator in
  rw [opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  let xh : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun s : Fin q ↦ x.ofLp (h, s))
  have hxh : ‖xh‖ ^ 2 = ∑ s : Fin q, ‖x.ofLp (h, s)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hact :
      ∑ r : Fin p,
        ‖(((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (blockDiag W)) x).ofLp
          (h, r)‖ ^ 2 =
      ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (W h *ᵥ xh.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (fun u : ℝ ↦ ‖u‖ ^ 2) ?_
    change (blockDiag W *ᵥ x.ofLp) (h, r) = (W h *ᵥ xh.ofLp) r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single h]
    · simp [xh]
    · intro h' _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem
  rw [hact, ← hxh, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 := (W h).l2_opNorm_mulVec xh
  have h2 : ‖W h‖ ≤ B := by simpa [opNorm_def] using hW h
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg xh))

/-- The `h`-th head slice `W_h^O ∈ ℝ^{d × 1}` of the output vector `W^O ∈ ℝ^{Hd × 1}`. -/
def headOutput {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun s c ↦ W_O (h, s) c

/-- Definitional expansion of `headOutput`. -/
theorem headOutput_def {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    headOutput W_O h = Matrix.of fun s c ↦ W_O (h, s) c := by
  rfl

@[simp]
theorem headOutput_apply {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) (s : Fin d) (c : Fin 1) :
    headOutput W_O h s c = W_O (h, s) c := by
  rfl

/-- Squared Frobenius norm of `W^O` decomposes as the sum of squared slice Frobenius norms. -/
theorem frobNorm_sq_eq_sum_headOutput {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    frobNorm W_O ^ 2 = ∑ h : Fin H, frobNorm (headOutput W_O h) ^ 2 := by
  rw [frobNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [frobNorm_sq]
  simp [headOutput_apply]

/-- Operator norm of each slice `headOutput W_O h` is bounded by `opNorm W_O`. -/
theorem opNorm_headOutput_le {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    opNorm (headOutput W_O h) ≤ opNorm W_O := by
  rw [opNorm_col_eq_frobNorm, opNorm_col_eq_frobNorm]
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum_headOutput]
  exact Finset.single_le_sum (f := fun j ↦ frobNorm (headOutput W_O j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)

/-- Minimum per-head output norm `min_h ‖W_h^O‖_2` across all `H` attention heads. -/
def minHeadOutputNorm {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : ℝ :=
  sInf (Set.range fun h : Fin H ↦ opNorm (headOutput W_O h))

/-- Definitional expansion of `minHeadOutputNorm`. -/
theorem minHeadOutputNorm_def {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    minHeadOutputNorm W_O = sInf (Set.range fun h : Fin H ↦ opNorm (headOutput W_O h)) := by
  rfl

/-- Non-negativity of `minHeadOutputNorm`. -/
theorem minHeadOutputNorm_nonneg {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    0 ≤ minHeadOutputNorm W_O := by
  rw [minHeadOutputNorm_def]
  rcases isEmpty_or_nonempty (Fin H) with h | h
  · simp [Set.range_eq_empty]
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨i, rfl⟩
    exact opNorm_nonneg _

/-- `minHeadOutputNorm W_O` bounds each per-head output norm from below. -/
theorem minHeadOutputNorm_le {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    minHeadOutputNorm W_O ≤ opNorm (headOutput W_O h) := by
  rw [minHeadOutputNorm_def]
  exact csInf_le (Set.toFinite _).bddBelow ⟨h, rfl⟩

/-- Lower-bound criterion for `minHeadOutputNorm` when `0 < H`. -/
theorem le_minHeadOutputNorm {H d : ℕ} (hh : 0 < H) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {c : ℝ} (hc : ∀ h : Fin H, c ≤ opNorm (headOutput W_O h)) :
    c ≤ minHeadOutputNorm W_O := by
  have : NeZero H := ⟨hh.ne'⟩
  rw [minHeadOutputNorm_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨h, rfl⟩
  exact hc h

/-- For a single head (`H = 1`), `minHeadOutputNorm W_O` equals `opNorm W_O`. -/
theorem minHeadOutputNorm_eq_of_one {d : ℕ} (W_O : Matrix (Fin 1 × Fin d) (Fin 1) ℝ) :
    minHeadOutputNorm W_O = opNorm W_O := by
  refine le_antisymm ((minHeadOutputNorm_le W_O 0).trans (opNorm_headOutput_le W_O 0)) ?_
  refine le_minHeadOutputNorm Nat.one_pos W_O fun h ↦ ?_
  fin_cases h
  refine le_of_eq ?_
  rw [opNorm_col_eq_frobNorm, opNorm_col_eq_frobNorm]
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  simp [frobNorm_sq_eq_sum_headOutput]

/-- Column-major vectorization `vec(A) ∈ ℝ^{(q × p) × 1}` of `A : Matrix p q ℝ`. -/
def vecCol {p q : Type*} (A : Matrix p q ℝ) : Matrix (q × p) (Fin 1) ℝ :=
  Matrix.of fun (j, i) _ ↦ A i j

/-- Definitional expansion of `vecCol`. -/
theorem vecCol_def {p q : Type*} (A : Matrix p q ℝ) :
    vecCol A = Matrix.of fun (j, i) _ ↦ A i j := by
  rfl

@[simp]
theorem vecCol_apply {p q : Type*} (A : Matrix p q ℝ) (j : q) (i : p) (c : Fin 1) :
    vecCol A (j, i) c = A i j := by
  rfl

/-- Isometric preservation of Frobenius norm under column-major vectorization `vecCol`. -/
theorem frobNorm_vecCol {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    frobNorm (vecCol A) = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq, frobNorm_sq, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun j i ↦ ∑ c : Fin 1, vecCol A (j, i) c ^ 2)]
  simp

/-- Kronecker-product identity `vec(A B C) = ((Cᵀ Bᵀ) ⊗ I) vec(A)`. -/
theorem vecCol_mul_mul {k l m n : Type*} [Fintype k] [Fintype l] [Fintype m] [DecidableEq k]
    (A : Matrix k l ℝ) (B : Matrix l m ℝ) (C : Matrix m n ℝ) :
    vecCol (A * B * C) = ((Cᵀ * Bᵀ) ⊗ₖ (1 : Matrix k k ℝ)) * vecCol A := by
  ext ⟨c, a⟩ z
  fin_cases z
  simp only [vecCol_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply]
  symm
  have hinner : ∀ b : l,
      (∑ y : k, ((∑ x₁ : m, C x₁ c * B b x₁) * if a = y then 1 else 0) * A y b) =
        (∑ x₁ : m, C x₁ c * B b x₁) * A a b := by
    intro b
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one]
    · intro a' _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ a) hmem
  have h1 : ∀ b : l,
      (∑ x₁ : m, C x₁ c * B b x₁) * A a b = ∑ x₁ : m, C x₁ c * B b x₁ * A a b :=
    fun _ ↦ Finset.sum_mul _ _ _
  have h2 : ∀ j : m,
      (∑ j₁ : l, A a j₁ * B j₁ j) * C j c = ∑ j₁ : l, A a j₁ * B j₁ j * C j c :=
    fun _ ↦ Finset.sum_mul _ _ _
  simp only [hinner, h1, h2]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)

/-- Kronecker-product identity `vec(A B C) = (I ⊗ (A B)) vec(C)`. -/
theorem vecCol_mul_mul_right {k l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix k l ℝ) (B : Matrix l m ℝ) (C : Matrix m n ℝ) :
    vecCol (A * B * C) = ((1 : Matrix n n ℝ) ⊗ₖ (A * B)) * vecCol C := by
  ext ⟨c, a⟩ z
  fin_cases z
  simp only [vecCol_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · simp [Finset.sum_mul, mul_assoc]
  · intro c' _ hne
    simp [hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ c) hmem

/-- Compatibility of `vecCol` with the entrywise Hadamard product `⊙`. -/
theorem vecCol_hadamard {p q : Type*} (A B : Matrix p q ℝ) :
    vecCol (A ⊙ B) = vecCol A ⊙ vecCol B := by
  ext ⟨j, i⟩ z
  fin_cases z
  rfl

/-- Row-major flattening `vec_row(A) ∈ ℝ^{(p × q) × 1}` of `A : Matrix p q ℝ`. -/
def vecRow {p q : Type*} (A : Matrix p q ℝ) : Matrix (p × q) (Fin 1) ℝ :=
  Matrix.of fun (i, j) _ ↦ A i j

/-- Definitional expansion of `vecRow`. -/
theorem vecRow_def {p q : Type*} (A : Matrix p q ℝ) :
    vecRow A = Matrix.of fun (i, j) _ ↦ A i j := by
  rfl

@[simp]
theorem vecRow_apply {p q : Type*} (A : Matrix p q ℝ) (i : p) (j : q) (c : Fin 1) :
    vecRow A (i, j) c = A i j := by
  rfl

/-- Isometric preservation of Frobenius norm under row-major vectorization `vecRow`. -/
theorem frobNorm_vecRow {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    frobNorm (vecRow A) = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq, frobNorm_sq, Fintype.sum_prod_type]
  simp

/-- Compatibility of `vecRow` with matrix subtraction. -/
theorem vecRow_sub {p q : Type*} (A B : Matrix p q ℝ) :
    vecRow (A - B) = vecRow A - vecRow B := by
  ext ⟨i, j⟩ z
  fin_cases z
  rfl

/-- Compatibility of `vecRow` with scalar multiplication. -/
theorem vecRow_smul {p q : Type*} (c : ℝ) (A : Matrix p q ℝ) :
    vecRow (c • A) = c • vecRow A := by
  ext ⟨i, j⟩ z
  fin_cases z
  rfl

/-- Compatibility of `vecRow` with the entrywise Hadamard product `⊙`. -/
theorem vecRow_hadamard {p q : Type*} (A B : Matrix p q ℝ) :
    vecRow (A ⊙ B) = vecRow A ⊙ vecRow B := by
  ext ⟨i, j⟩ z
  fin_cases z
  rfl

/-- Minimum absolute entry `min_{i, j} |A_{i, j}|` of a real matrix `A` (zero if empty). -/
def minAbsEntry {p q : Type*} (A : Matrix p q ℝ) : ℝ :=
  sInf (Set.range fun idx : p × q ↦ |A idx.1 idx.2|)

/-- Definitional expansion of `minAbsEntry`. -/
theorem minAbsEntry_def {p q : Type*} (A : Matrix p q ℝ) :
    minAbsEntry A = sInf (Set.range fun idx : p × q ↦ |A idx.1 idx.2|) := by
  rfl

/-- Non-negativity of `minAbsEntry`. -/
theorem minAbsEntry_nonneg {p q : Type*} (A : Matrix p q ℝ) :
    0 ≤ minAbsEntry A := by
  rw [minAbsEntry_def]
  rcases isEmpty_or_nonempty (p × q) with h | h
  · simp [Set.range_eq_empty]
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨idx, rfl⟩
    exact abs_nonneg _

/-- `minAbsEntry A` bounds the absolute value of every entry from below. -/
theorem minAbsEntry_le {p q : Type*} [Finite p] [Finite q] (A : Matrix p q ℝ) (i : p) (j : q) :
    minAbsEntry A ≤ |A i j| := by
  rw [minAbsEntry_def]
  exact csInf_le (Set.toFinite _).bddBelow ⟨(i, j), rfl⟩

/-- Lower-bound criterion for `minAbsEntry` on a nonempty matrix. -/
theorem le_minAbsEntry {p q : Type*} [Nonempty p] [Nonempty q]
    (A : Matrix p q ℝ) {c : ℝ} (hc : ∀ i j, c ≤ |A i j|) :
    c ≤ minAbsEntry A := by
  rw [minAbsEntry_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hc i j

/-- Minimum entry `min_{i, j} A_{i, j}` of a real matrix `A` (zero if empty). -/
def minEntry {p q : Type*} (A : Matrix p q ℝ) : ℝ :=
  sInf (Set.range fun idx : p × q ↦ A idx.1 idx.2)

/-- Definitional expansion of `minEntry`. -/
theorem minEntry_def {p q : Type*} (A : Matrix p q ℝ) :
    minEntry A = sInf (Set.range fun idx : p × q ↦ A idx.1 idx.2) := by
  rfl

/-- `minEntry A` bounds every entry of `A` from below. -/
theorem minEntry_le {p q : Type*} [Finite p] [Finite q] (A : Matrix p q ℝ) (i : p) (j : q) :
    minEntry A ≤ A i j := by
  rw [minEntry_def]
  exact csInf_le (Set.toFinite _).bddBelow ⟨(i, j), rfl⟩

/-- Lower-bound criterion for `minEntry` on a nonempty matrix. -/
theorem le_minEntry {p q : Type*} [Nonempty p] [Nonempty q]
    (A : Matrix p q ℝ) {c : ℝ} (hc : ∀ i j, c ≤ A i j) :
    c ≤ minEntry A := by
  rw [minEntry_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hc i j

end BlockAndVec

end Papers.arxiv_2411_07538
