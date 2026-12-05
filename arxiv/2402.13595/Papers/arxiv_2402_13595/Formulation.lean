module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ryner, Jan Kronqvist, Johan
   Karlsson, "A cutting plane algorithm for globally solving low dimensional k-means clustering
   problems", arXiv:2402.13595 (v1), https://arxiv.org/abs/2402.13595v1. Original paper
   copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concave Assignment and Low-Dimensional Lifted Formulations of k-Means Clustering

This module formalizes the problem formulations, total-unimodularity convex-hull exactness,
centroid elimination, perspective concavity, low-dimensional lifted projection, and smooth gradient
calculus for global $k$-means clustering under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_13595.dataPoint`, `Papers.arxiv_2402_13595.dataNormSqSum`,
  `Papers.arxiv_2402_13595.rowSum`, `Papers.arxiv_2402_13595.colSum`,
  `Papers.arxiv_2402_13595.colWeightedSum`, `Papers.arxiv_2402_13595.frobInner`,
  `Papers.arxiv_2402_13595.frobNorm`, `Papers.arxiv_2402_13595.toEuclideanMat`
- `Papers.arxiv_2402_13595.minSizeAssignmentSet`, `Papers.arxiv_2402_13595.assignmentSet`,
  `Papers.arxiv_2402_13595.relaxedMinSizeAssignmentSet`,
  `Papers.arxiv_2402_13595.relaxedAssignmentSet`,
  `Papers.arxiv_2402_13595.convexHull_minSizeAssignmentSet`,
  `Papers.arxiv_2402_13595.extremePoints_relaxedMinSizeAssignmentSet`,
  `Papers.arxiv_2402_13595.exists_min_on_minSizeAssignmentSet_of_concaveOn`
- `Papers.arxiv_2402_13595.kMeansCentroidObj`, `Papers.arxiv_2402_13595.kMeansJointObj`,
  `Papers.arxiv_2402_13595.optimalCentroid`, `Papers.arxiv_2402_13595.concaveAssignObj`,
  `Papers.arxiv_2402_13595.kMeansOptVal`,
  `Papers.arxiv_2402_13595.kMeansJointObj_eq_completed_sq`,
  `Papers.arxiv_2402_13595.exists_binary_min_kMeans_and_relaxed`,
  `Papers.arxiv_2402_13595.exists_binary_min_minSize_and_relaxed`
- `Papers.arxiv_2402_13595.liftedData`, `Papers.arxiv_2402_13595.projCoord`,
  `Papers.arxiv_2402_13595.projCountMat`, `Papers.arxiv_2402_13595.projectedFeasibleSet`,
  `Papers.arxiv_2402_13595.colTerm`, `Papers.arxiv_2402_13595.liftedObjective`,
  `Papers.arxiv_2402_13595.colGrad`, `Papers.arxiv_2402_13595.localGradient`,
  `Papers.arxiv_2402_13595.hasFDerivAt_liftedObjective`,
  `Papers.arxiv_2402_13595.liftedObjective_bregman_eq`,
  `Papers.arxiv_2402_13595.liftedObjective_le_add_frobInner_localGradient`

## Source correspondence

Formalizes `k-means.tex` (`arXiv:2402.13595v1`):
- Section 1.1, Eq. (1): `kMeansCentroidObj`.
- Section 2.1, Eqs. (2)–(5), Proposition 2.1, Remark 2.2: `assignmentSet`, `relaxedAssignmentSet`,
  `minSizeAssignmentSet`, `relaxedMinSizeAssignmentSet`, `kMeansJointObj`, `optimalCentroid`,
  `concaveAssignObj`, `kMeansOptVal`, `kMeansJointObj_eq_completed_sq`, `convexOn_norm_sq_div`,
  `concaveOn_concaveAssignObj`, `convexHull_minSizeAssignmentSet`, `convexHull_assignmentSet`,
  `extremePoints_relaxedMinSizeAssignmentSet`, `extremePoints_relaxedAssignmentSet`,
  `exists_binary_min_kMeans_and_relaxed`, `exists_binary_min_minSize_and_relaxed`.
- Section 2.2, Eqs. (6)–(7), Eq. (10), and Section 3, Eq. (13):
  `liftedData`, `projCoord`, `projCountMat`, `zCol`, `coordPart`, `countPart`,
  `projectedFeasibleSet`, `colTerm`, `liftedObjective`, `colGrad`, `localGradient`,
  `hasFDerivAt_liftedObjective`, `frobInner_localGradient_self`, `liftedObjective_bregman_eq`,
  `liftedObjective_le_add_frobInner_localGradient`.

## Formalization Notes

None in the statements formalized in this module (the inline reminder before Eq. (13) omits the
exponent $2$ on $\Vert C z_j\Vert$, whereas Eqs. (7), (8), and (10) consistently write
$\Vert C z_j\Vert^2 / (D z_j)$, which `liftedObjective` follows).
-/

@[expose] public section

namespace Papers.arxiv_2402_13595

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Data points, assignment marginals, and Frobenius inner-product geometry -/

section DataAndFrobenius

/-- Extracts column `i` of `X : Matrix (Fin d) (Fin n) ℝ` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dataPoint {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ X r i)
lemma dataPoint_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    dataPoint X i = WithLp.toLp 2 (fun r ↦ X r i) := rfl
@[simp, grind =] lemma dataPoint_ofLp {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    (dataPoint X i).ofLp = fun r ↦ X r i := rfl

/-- Total sum of squared Euclidean norms of the columns of `X`. -/
noncomputable def dataNormSqSum {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ‖dataPoint X i‖ ^ 2
lemma dataNormSqSum_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    dataNormSqSum X = ∑ i : Fin n, ‖dataPoint X i‖ ^ 2 := rfl
/-- `dataNormSqSum X` is always nonnegative. -/
theorem dataNormSqSum_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : 0 ≤ dataNormSqSum X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Coordinatewise sum-of-squares expansion of `dataNormSqSum X`. -/
theorem dataNormSqSum_eq_sum_sq {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    dataNormSqSum X = ∑ i : Fin n, ∑ r : Fin d, (X r i) ^ 2 := by
  unfold dataNormSqSum
  exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- Row sum $\sum_{j=1}^k \Gamma_{i,j}$ of an assignment matrix $\Gamma$ at point `i`. -/
def rowSum {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) : ℝ := ∑ j : Fin k, Γ i j
lemma rowSum_def {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    rowSum Γ i = ∑ j : Fin k, Γ i j := rfl

/-- Column sum $\sum_{i=1}^n \Gamma_{i,j}$ of an assignment matrix $\Gamma$ at cluster `j`. -/
def colSum {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) : ℝ := ∑ i : Fin n, Γ i j
lemma colSum_def {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colSum Γ j = ∑ i : Fin n, Γ i j := rfl

@[simp, grind =] lemma rowSum_transpose {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    rowSum Γᵀ j = colSum Γ j := rfl
@[simp, grind =] lemma rowSum_add {n k : ℕ} (Γ₁ Γ₂ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    rowSum (Γ₁ + Γ₂) i = rowSum Γ₁ i + rowSum Γ₂ i := by simp [rowSum, Finset.sum_add_distrib]
@[simp, grind =] lemma rowSum_smul {n k : ℕ} (c : ℝ) (Γ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    rowSum (c • Γ) i = c * rowSum Γ i := by simp [rowSum, Finset.mul_sum]
@[simp, grind =] lemma colSum_add {n k : ℕ} (Γ₁ Γ₂ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colSum (Γ₁ + Γ₂) j = colSum Γ₁ j + colSum Γ₂ j := by simp [colSum, Finset.sum_add_distrib]
@[simp, grind =] lemma colSum_smul {n k : ℕ} (c : ℝ) (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colSum (c • Γ) j = c * colSum Γ j := by simp [colSum, Finset.mul_sum]
@[simp, grind =] lemma mulVec_one_apply {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (Γ *ᵥ 1) i = rowSum Γ i := by simp [Matrix.mulVec, dotProduct, rowSum]
lemma transpose_mulVec_one_apply {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    (Γᵀ *ᵥ 1) j = colSum Γ j := by simp

/-- Unit row-sum condition expressed in matrix-vector form `Γ *ᵥ 1 = 1`. -/
theorem forall_rowSum_eq_one_iff {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    (∀ i, rowSum Γ i = 1) ↔ Γ *ᵥ 1 = 1 := by simp [funext_iff]
/-- Lower column-sum bound `1 ≤ colSum Γ j` expressed in matrix-vector form `1 ≤ Γᵀ *ᵥ 1`. -/
theorem forall_one_le_colSum_iff {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    (∀ j, (1 : ℝ) ≤ colSum Γ j) ↔ (1 : Fin k → ℝ) ≤ Γᵀ *ᵥ 1 := by simp [Pi.le_def]
/-- Total sum of column sums equals total sum of row sums. -/
theorem sum_colSum_eq_sum_rowSum {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) :
    ∑ j : Fin k, colSum Γ j = ∑ i : Fin n, rowSum Γ i := Finset.sum_comm

/-- Cluster-weighted sum of data points $X \Gamma e_j$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def colWeightedSum {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r ↦ (X * Γ) r j)
lemma colWeightedSum_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colWeightedSum X Γ j = WithLp.toLp 2 (fun r ↦ (X * Γ) r j) := rfl
@[simp, grind =] lemma colWeightedSum_ofLp {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    (colWeightedSum X Γ j).ofLp = fun r ↦ (X * Γ) r j := rfl
/-- `colWeightedSum X Γ j` expands as the weighted sum $\sum_{i=1}^n \Gamma_{i,j} x_i$. -/
theorem colWeightedSum_eq_sum_smul {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colWeightedSum X Γ j = ∑ i : Fin n, Γ i j • dataPoint X i := by
  ext r; simp [Matrix.mul_apply, mul_comm]
@[simp, grind =] lemma colWeightedSum_add {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ₁ Γ₂ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colWeightedSum X (Γ₁ + Γ₂) j = colWeightedSum X Γ₁ j + colWeightedSum X Γ₂ j := by
  ext r; simp [Matrix.mul_add]
@[simp, grind =] lemma colWeightedSum_smul {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (c : ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    colWeightedSum X (c • Γ) j = c • colWeightedSum X Γ j := by ext r; simp [Matrix.mul_smul]

/-- Linear equivalence unrolling `Matrix m n ℝ` into `EuclideanSpace ℝ (m × n)`. -/
noncomputable def toEuclideanMat {m n : Type*} :
    Matrix m n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun A := WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2)
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  invFun v := Matrix.of (fun i j ↦ v (i, j))
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl
@[simp, grind =] lemma toEuclideanMat_ofLp {m n : Type*} (A : Matrix m n ℝ) :
    (toEuclideanMat A).ofLp = fun p : m × n ↦ A p.1 p.2 := rfl
@[simp, grind =]
lemma toEuclideanMat_symm_apply {m n : Type*} (v : EuclideanSpace ℝ (m × n)) (i : m) (j : n) :
    toEuclideanMat.symm v i j = v (i, j) := rfl

section Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Frobenius inner product $\langle A, B \rangle = \sum_{i,j} A_{i,j} B_{i,j}$ on real matrices. -/
def frobInner (A B : Matrix m n ℝ) : ℝ := ∑ i : m, ∑ j : n, A i j * B i j
lemma frobInner_def (A B : Matrix m n ℝ) : frobInner A B = ∑ i : m, ∑ j : n, A i j * B i j := rfl
/-- `frobInner A B` equals $\mathrm{tr}(A^T B)$. -/
theorem frobInner_eq_trace (A B : Matrix m n ℝ) : frobInner A B = (Aᵀ * B).trace := by
  simp only [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm
/-- Symmetry of `frobInner`. -/
theorem frobInner_comm (A B : Matrix m n ℝ) : frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]
@[simp, grind =] lemma frobInner_zero_right (A : Matrix m n ℝ) : frobInner A 0 = 0 := by
  simp [frobInner]
@[simp, grind =] lemma frobInner_zero_left (B : Matrix m n ℝ) : frobInner 0 B = 0 := by
  simp [frobInner]
/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [frobInner, mul_add, Finset.sum_add_distrib]
/-- Left additivity of `frobInner`. -/
theorem frobInner_add_left (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [frobInner, add_mul, Finset.sum_add_distrib]
/-- Right subtraction law for `frobInner`. -/
theorem frobInner_sub_right (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp [frobInner, mul_sub, Finset.sum_sub_distrib]
@[simp, grind =] lemma frobInner_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_left_comm (A _ _) c, Finset.mul_sum]
@[simp, grind =] lemma frobInner_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by simp [frobInner, mul_assoc, Finset.mul_sum]
/-- Nonnegativity of `frobInner A A`. -/
theorem frobInner_self_nonneg (A : Matrix m n ℝ) : 0 ≤ frobInner A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Frobenius norm $\Vert A\Vert_F = \sqrt{\langle A, A \rangle}$ on real matrices. -/
noncomputable def frobNorm (A : Matrix m n ℝ) : ℝ := √(frobInner A A)
lemma frobNorm_def (A : Matrix m n ℝ) : frobNorm A = √(frobInner A A) := rfl
/-- `frobNorm A` is always nonnegative. -/
theorem frobNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _
@[simp, grind =] lemma frobNorm_sq (A : Matrix m n ℝ) : frobNorm A ^ 2 = frobInner A A :=
  Real.sq_sqrt (frobInner_self_nonneg A)
@[simp, grind =] lemma inner_toEuclideanMat (A B : Matrix m n ℝ) :
    ⟪toEuclideanMat A, toEuclideanMat B⟫ = frobInner A B := by
  change ∑ p : m × n, B p.1 p.2 * A p.1 p.2 = ∑ i : m, ∑ j : n, A i j * B i j
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
@[simp, grind =] lemma norm_toEuclideanMat (A : Matrix m n ℝ) :
    ‖toEuclideanMat A‖ = frobNorm A := by
  have hsq : ‖toEuclideanMat A‖ ^ 2 = frobInner A A := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanMat]
  rw [frobNorm, ← hsq, Real.sqrt_sq (norm_nonneg _)]
/-- `frobNorm A` agrees with the scoped Frobenius norm `‖A‖` on `Matrix m n ℝ`. -/
theorem norm_matrix_eq_frobNorm (A : Matrix m n ℝ) : ‖A‖ = frobNorm A := by
  rw [Matrix.frobenius_norm_def, frobNorm, ← Real.sqrt_eq_rpow]; congr 1; unfold frobInner
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, sq]
@[simp, grind =] lemma frobNorm_eq_zero {A : Matrix m n ℝ} : frobNorm A = 0 ↔ A = 0 := by
  rw [← norm_toEuclideanMat, norm_eq_zero, LinearEquiv.map_eq_zero_iff]
/-- Cauchy–Schwarz inequality for `frobInner` and `frobNorm`. -/
theorem abs_frobInner_le_frobNorm_mul (A B : Matrix m n ℝ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  simpa only [inner_toEuclideanMat, norm_toEuclideanMat] using
    abs_real_inner_le_norm (toEuclideanMat A) (toEuclideanMat B)
/-- One-sided Cauchy–Schwarz inequality `frobInner A B ≤ frobNorm A * frobNorm B`. -/
theorem frobInner_le_frobNorm_mul (A B : Matrix m n ℝ) :
    frobInner A B ≤ frobNorm A * frobNorm B :=
  (le_abs_self _).trans (abs_frobInner_le_frobNorm_mul A B)

/-- Continuous linear functional `H ↦ frobInner M H` on matrices with the Frobenius norm. -/
noncomputable def frobInnerCLM (M : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun H ↦ frobInner M H
      map_add' := fun H₁ H₂ ↦ frobInner_add_right M H₁ H₂
      map_smul' := fun c H ↦ by simp [frobInner_smul_right] }
  cont := by unfold frobInner; fun_prop
@[simp, grind =] lemma frobInnerCLM_apply (M H : Matrix m n ℝ) :
    frobInnerCLM M H = frobInner M H := rfl

end Frobenius

/-- Adjoint identity $\langle A, X \Gamma \rangle = \langle X^T A, \Gamma \rangle$. -/
theorem frobInner_mul_right {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l n ℝ) (X : Matrix l m ℝ) (Γ : Matrix m n ℝ) :
    frobInner A (X * Γ) = frobInner (Xᵀ * A) Γ := by
  calc
    frobInner A (X * Γ)
        = ∑ i : l, ∑ j : n, ∑ p : m, A i j * X i p * Γ p j := by
          simp only [frobInner, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ i : l, ∑ p : m, ∑ j : n, A i j * X i p * Γ p j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p : m, ∑ i : l, ∑ j : n, A i j * X i p * Γ p j := Finset.sum_comm
    _ = ∑ p : m, ∑ j : n, ∑ i : l, X i p * A i j * Γ p j :=
          Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = frobInner (Xᵀ * A) Γ := by
          simp only [frobInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

/-- Left adjoint identity $\langle X \Gamma, B \rangle = \langle \Gamma, X^T B \rangle$. -/
theorem frobInner_mul_left {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (X : Matrix l m ℝ) (Γ : Matrix m n ℝ) (B : Matrix l n ℝ) :
    frobInner (X * Γ) B = frobInner Γ (Xᵀ * B) := by
  rw [frobInner_comm, frobInner_mul_right B X Γ, frobInner_comm]

end DataAndFrobenius

/-! ### Binary and relaxed assignment polytopes and total unimodularity -/

section AssignmentPolytopes

/-- Binary assignment matrices $\mathcal{A}_{n_0}$ with unit row sums and column sums $\ge n_0$. -/
def minSizeAssignmentSet (n k n₀ : ℕ) : Set (Matrix (Fin n) (Fin k) ℝ) :=
  {Γ | (∀ i j, Γ i j = 0 ∨ Γ i j = 1) ∧ (∀ i, rowSum Γ i = 1) ∧ (∀ j, (n₀ : ℝ) ≤ colSum Γ j)}
lemma minSizeAssignmentSet_def (n k n₀ : ℕ) :
    minSizeAssignmentSet n k n₀ =
      {Γ | (∀ i j, Γ i j = 0 ∨ Γ i j = 1) ∧ (∀ i, rowSum Γ i = 1) ∧
        (∀ j, (n₀ : ℝ) ≤ colSum Γ j)} := rfl
@[simp, grind =] lemma mem_minSizeAssignmentSet_iff {n k n₀ : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    Γ ∈ minSizeAssignmentSet n k n₀ ↔
      (∀ i j, Γ i j = 0 ∨ Γ i j = 1) ∧ (∀ i, rowSum Γ i = 1) ∧ (∀ j, (n₀ : ℝ) ≤ colSum Γ j) :=
  Iff.rfl

/-- Relaxed assignment polytope $\overline{\mathcal{A}}_{n_0}$ with entries in `[0, 1]`. -/
def relaxedMinSizeAssignmentSet (n k n₀ : ℕ) : Set (Matrix (Fin n) (Fin k) ℝ) :=
  {Γ | (∀ i j, Γ i j ∈ Set.Icc 0 1) ∧ (∀ i, rowSum Γ i = 1) ∧ (∀ j, (n₀ : ℝ) ≤ colSum Γ j)}
lemma relaxedMinSizeAssignmentSet_def (n k n₀ : ℕ) :
    relaxedMinSizeAssignmentSet n k n₀ =
      {Γ | (∀ i j, Γ i j ∈ Set.Icc 0 1) ∧ (∀ i, rowSum Γ i = 1) ∧
        (∀ j, (n₀ : ℝ) ≤ colSum Γ j)} := rfl
@[simp, grind =]
lemma mem_relaxedMinSizeAssignmentSet_iff {n k n₀ : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    Γ ∈ relaxedMinSizeAssignmentSet n k n₀ ↔
      (∀ i j, Γ i j ∈ Set.Icc 0 1) ∧ (∀ i, rowSum Γ i = 1) ∧ (∀ j, (n₀ : ℝ) ≤ colSum Γ j) :=
  Iff.rfl

/-- Binary assignment set $\mathcal{A} = \mathcal{A}_1$ requiring every cluster to be nonempty. -/
def assignmentSet (n k : ℕ) : Set (Matrix (Fin n) (Fin k) ℝ) := minSizeAssignmentSet n k 1
lemma assignmentSet_def (n k : ℕ) : assignmentSet n k = minSizeAssignmentSet n k 1 := rfl
@[simp, grind =] lemma mem_assignmentSet_iff {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    Γ ∈ assignmentSet n k ↔
      (∀ i j, Γ i j = 0 ∨ Γ i j = 1) ∧ (∀ i, rowSum Γ i = 1) ∧ (∀ j, 1 ≤ colSum Γ j) := by
  simp [assignmentSet]

/-- Relaxed assignment polytope $\overline{\mathcal{A}} = \overline{\mathcal{A}}_1$. -/
def relaxedAssignmentSet (n k : ℕ) : Set (Matrix (Fin n) (Fin k) ℝ) :=
  relaxedMinSizeAssignmentSet n k 1
lemma relaxedAssignmentSet_def (n k : ℕ) :
    relaxedAssignmentSet n k = relaxedMinSizeAssignmentSet n k 1 := rfl
@[simp, grind =] lemma mem_relaxedAssignmentSet_iff {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    Γ ∈ relaxedAssignmentSet n k ↔
      (∀ i j, Γ i j ∈ Set.Icc 0 1) ∧ (∀ i, rowSum Γ i = 1) ∧ (∀ j, 1 ≤ colSum Γ j) := by
  simp [relaxedAssignmentSet]

/-- Nonnegative entries with unit row sum are automatically bounded above by `1`. -/
theorem entry_le_one_of_nonneg_of_rowSum_eq_one {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ}
    {i : Fin n} (hnonneg : ∀ j, 0 ≤ Γ i j) (hrow : rowSum Γ i = 1) (j : Fin k) : Γ i j ≤ 1 := by
  rw [← hrow, rowSum]; exact Finset.single_le_sum (fun j' _ ↦ hnonneg j') (Finset.mem_univ j)

/-- Characterization of `relaxedMinSizeAssignmentSet` omitting the redundant bound `Γ i j ≤ 1`. -/
theorem mem_relaxedMinSizeAssignmentSet_iff_nonneg {n k n₀ : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} :
    Γ ∈ relaxedMinSizeAssignmentSet n k n₀ ↔
      (∀ i j, 0 ≤ Γ i j) ∧ (∀ i, rowSum Γ i = 1) ∧ (∀ j, (n₀ : ℝ) ≤ colSum Γ j) :=
  ⟨fun ⟨hIcc, hrow, hcol⟩ ↦ ⟨fun i j ↦ (hIcc i j).1, hrow, hcol⟩,
    fun ⟨hnonneg, hrow, hcol⟩ ↦
      ⟨fun i j ↦ ⟨hnonneg i j, entry_le_one_of_nonneg_of_rowSum_eq_one (hnonneg i) (hrow i) j⟩,
        hrow, hcol⟩⟩

/-- Every binary matrix in `minSizeAssignmentSet` lies in `relaxedMinSizeAssignmentSet`. -/
theorem minSizeAssignmentSet_subset_relaxed {n k n₀ : ℕ} :
    minSizeAssignmentSet n k n₀ ⊆ relaxedMinSizeAssignmentSet n k n₀ := fun _ ⟨hbin, hrow, hcol⟩ ↦
  ⟨fun i j ↦ by rcases hbin i j with h | h <;> simp [h], hrow, hcol⟩
/-- `assignmentSet n k` is a subset of `relaxedAssignmentSet n k`. -/
theorem assignmentSet_subset_relaxed {n k : ℕ} : assignmentSet n k ⊆ relaxedAssignmentSet n k :=
  minSizeAssignmentSet_subset_relaxed

/-- `minSizeAssignmentSet n k n₀` is finite. -/
theorem finite_minSizeAssignmentSet (n k n₀ : ℕ) : (minSizeAssignmentSet n k n₀).Finite := by
  let encode : (Fin n → Fin k → Bool) → Matrix (Fin n) (Fin k) ℝ :=
    fun b ↦ Matrix.of fun i j ↦ if b i j then 1 else 0
  refine (Set.finite_range encode).subset fun Γ hΓ ↦ ?_
  classical
  exact ⟨fun i j ↦ decide (Γ i j = 1), by ext i j; rcases hΓ.1 i j with h | h <;> simp [encode, h]⟩
/-- `assignmentSet n k` is finite. -/
theorem finite_assignmentSet (n k : ℕ) : (assignmentSet n k).Finite :=
  finite_minSizeAssignmentSet n k 1

/-- `relaxedMinSizeAssignmentSet n k n₀` is convex. -/
theorem convex_relaxedMinSizeAssignmentSet (n k n₀ : ℕ) :
    Convex ℝ (relaxedMinSizeAssignmentSet n k n₀) := by
  intro Γ₁ h₁ Γ₂ h₂ a b ha hb hab
  rw [mem_relaxedMinSizeAssignmentSet_iff_nonneg] at h₁ h₂ ⊢
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (h₁.1 i j)) (mul_nonneg hb (h₂.1 i j)),
    fun i ↦ by simp [h₁.2.1 i, h₂.2.1 i, hab], fun j ↦ ?_⟩
  calc
    (n₀ : ℝ) = a * (n₀ : ℝ) + b * (n₀ : ℝ) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * colSum Γ₁ j + b * colSum Γ₂ j :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2 j) ha)
        (mul_le_mul_of_nonneg_left (h₂.2.2 j) hb)
    _ = colSum (a • Γ₁ + b • Γ₂) j := by simp
/-- `relaxedAssignmentSet n k` is convex. -/
theorem convex_relaxedAssignmentSet (n k : ℕ) : Convex ℝ (relaxedAssignmentSet n k) :=
  convex_relaxedMinSizeAssignmentSet n k 1

/-- `relaxedMinSizeAssignmentSet n k n₀` is closed. -/
theorem isClosed_relaxedMinSizeAssignmentSet (n k n₀ : ℕ) :
    IsClosed (relaxedMinSizeAssignmentSet n k n₀) := by
  have h1 : IsClosed {Γ : Matrix (Fin n) (Fin k) ℝ | ∀ i j, Γ i j ∈ Set.Icc (0 : ℝ) 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_Icc.preimage (continuous_id.matrix_elem i j)
  have h2 : IsClosed {Γ : Matrix (Fin n) (Fin k) ℝ | ∀ i, rowSum Γ i = 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (by unfold rowSum; fun_prop) continuous_const
  have h3 : IsClosed {Γ : Matrix (Fin n) (Fin k) ℝ | ∀ j, (n₀ : ℝ) ≤ colSum Γ j} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (by unfold colSum; fun_prop)
  exact h1.inter (h2.inter h3)

/-- `relaxedMinSizeAssignmentSet n k n₀` is compact. -/
theorem isCompact_relaxedMinSizeAssignmentSet (n k n₀ : ℕ) :
    IsCompact (relaxedMinSizeAssignmentSet n k n₀) :=
  IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 1)).matrix
    (isClosed_relaxedMinSizeAssignmentSet n k n₀) fun _ ⟨hIcc, _, _⟩ i j ↦ hIcc i j
/-- `relaxedAssignmentSet n k` is compact. -/
theorem isCompact_relaxedAssignmentSet (n k : ℕ) : IsCompact (relaxedAssignmentSet n k) :=
  isCompact_relaxedMinSizeAssignmentSet n k 1

/-- Feasibility in `relaxedMinSizeAssignmentSet n k n₀` implies `k * n₀ ≤ n`. -/
theorem mul_le_of_mem_relaxedMinSizeAssignmentSet {n k n₀ : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : Γ ∈ relaxedMinSizeAssignmentSet n k n₀) : k * n₀ ≤ n := by
  have hsum : ((k * n₀ : ℕ) : ℝ) ≤ (n : ℝ) := calc
    ((k * n₀ : ℕ) : ℝ) = ∑ _j : Fin k, (n₀ : ℝ) := by simp
    _ ≤ ∑ j : Fin k, colSum Γ j := Finset.sum_le_sum fun j _ ↦ hΓ.2.2 j
    _ = ∑ i : Fin n, rowSum Γ i := sum_colSum_eq_sum_rowSum Γ
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hΓ.2.1 i
    _ = (n : ℝ) := by simp
  exact_mod_cast hsum

/-- When `1 ≤ k` and `k * n₀ ≤ n`, `minSizeAssignmentSet n k n₀` is nonempty. -/
theorem nonempty_minSizeAssignmentSet {n k n₀ : ℕ} (hk : 1 ≤ k) (hkn₀ : k * n₀ ≤ n) :
    (minSizeAssignmentSet n k n₀).Nonempty := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · let Γ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun _ j ↦ if j = ⟨0, hk⟩ then 1 else 0
    refine ⟨Γ, fun i j ↦ by by_cases hj : j = ⟨0, hk⟩ <;> simp [Γ, hj],
      fun i ↦ by simp [Γ, rowSum], fun j ↦ ?_⟩
    simp only [Nat.cast_zero, colSum, Γ, Matrix.of_apply]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · let f : Fin n → Fin k := fun i ↦
      if h : (i : ℕ) < k * n₀ then
        ⟨(i : ℕ) / n₀, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      else ⟨0, hk⟩
    let Γ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ if j = f i then 1 else 0
    refine ⟨Γ, fun i j ↦ by by_cases hj : j = f i <;> simp [Γ, hj],
      fun i ↦ by simp [Γ, rowSum], fun j ↦ ?_⟩
    have hj_lt (r : Fin n₀) : (j : ℕ) * n₀ + (r : ℕ) < k * n₀ := calc
      (j : ℕ) * n₀ + (r : ℕ) < (j : ℕ) * n₀ + n₀ := Nat.add_lt_add_left r.isLt _
      _ = ((j : ℕ) + 1) * n₀ := by ring
      _ ≤ k * n₀ := Nat.mul_le_mul_right n₀ j.isLt
    let g : Fin n₀ → Fin n := fun r ↦ ⟨(j : ℕ) * n₀ + (r : ℕ), (hj_lt r).trans_le hkn₀⟩
    have hg_inj : Function.Injective g := fun _ _ heq ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))
    have hg_val (r : Fin n₀) : Γ (g r) j = 1 := by
      have hlt : ((g r : Fin n) : ℕ) < k * n₀ := hj_lt r
      have hdiv : ((j : ℕ) * n₀ + (r : ℕ)) / n₀ = (j : ℕ) := by
        rw [Nat.mul_comm (j : ℕ) n₀, Nat.mul_add_div hn₀, Nat.div_eq_of_lt r.isLt, add_zero]
      have hfj : f (g r) = j := by simp only [f, hlt, ↓reduceDIte]; exact Fin.ext hdiv
      simp [Γ, hfj]
    calc
      (n₀ : ℝ) = ∑ r : Fin n₀, Γ (g r) j := by simp [hg_val]
      _ = ∑ i ∈ Finset.univ.image g, Γ i j :=
        (Finset.sum_image (f := fun i ↦ Γ i j) fun _ _ _ _ h ↦ hg_inj h).symm
      _ ≤ ∑ i : Fin n, Γ i j := Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
        simp only [Γ, Matrix.of_apply]; split_ifs <;> norm_num
      _ = colSum Γ j := rfl

/-- When `1 ≤ k` and `k * n₀ ≤ n`, `relaxedMinSizeAssignmentSet n k n₀` is nonempty. -/
theorem nonempty_relaxedMinSizeAssignmentSet {n k n₀ : ℕ} (hk : 1 ≤ k) (hkn₀ : k * n₀ ≤ n) :
    (relaxedMinSizeAssignmentSet n k n₀).Nonempty :=
  (nonempty_minSizeAssignmentSet hk hkn₀).mono minSizeAssignmentSet_subset_relaxed
/-- When `1 ≤ k` and `k ≤ n`, `assignmentSet n k` is nonempty. -/
theorem nonempty_assignmentSet {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (assignmentSet n k).Nonempty := nonempty_minSizeAssignmentSet hk (by simpa using hkn)
/-- When `1 ≤ k` and `k ≤ n`, `relaxedAssignmentSet n k` is nonempty. -/
theorem nonempty_relaxedAssignmentSet {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (relaxedAssignmentSet n k).Nonempty :=
  (nonempty_assignmentSet hk hkn).mono assignmentSet_subset_relaxed

private def assignmentIncidenceMatrix (n k : ℕ) : Matrix (Fin n ⊕ Fin k) (Fin n × Fin k) ℤ :=
  (Matrix.of (m := Fin n × Fin k) (n := Fin n ⊕ Fin k) fun p r ↦
    Pi.single (M := fun _ ↦ ℤ) (Sum.inl p.1) 1 r -
      Pi.single (M := fun _ ↦ ℤ) (Sum.inr p.2) 1 r)ᵀ

private lemma isTotallyUnimodular_assignmentIncidenceMatrix (n k : ℕ) :
    (assignmentIncidenceMatrix n k).IsTotallyUnimodular := by
  rw [assignmentIncidenceMatrix, Matrix.transpose_isTotallyUnimodular_iff]
  exact Matrix.isTotallyUnimodular_of_differenceOrUnitRows fun p ↦
    Matrix.isDifferenceOrUnitRow_single_sub_single (Sum.inl p.1) (Sum.inr p.2)

private lemma assignmentIncidenceMatrix_mulVec (n k : ℕ) (x : Fin n × Fin k → ℝ)
    (r : Fin n ⊕ Fin k) :
    (((assignmentIncidenceMatrix n k).map (Int.cast : ℤ → ℝ)) *ᵥ x) r =
      match r with
      | Sum.inl i => ∑ j : Fin k, x (i, j)
      | Sum.inr j => -∑ i : Fin n, x (i, j) := by
  simp only [assignmentIncidenceMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Matrix.transpose_apply, Matrix.of_apply, Int.cast_sub]
  cases r with
  | inl i =>
    rw [Fintype.sum_prod_type]
    have hsingle (i' : Fin n) (j' : Fin k) :
        (((Pi.single (M := fun _ ↦ ℤ) (Sum.inl i' : Fin n ⊕ Fin k) 1 (Sum.inl i) : ℤ) : ℝ) -
          ((Pi.single (M := fun _ ↦ ℤ) (Sum.inr j' : Fin n ⊕ Fin k) 1 (Sum.inl i) : ℤ) : ℝ)) *
          x (i', j') = if i' = i then x (i', j') else 0 := by by_cases hi : i' = i <;> simp [hi]
    simp_rw [hsingle]
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp
  | inr j =>
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsingle (i' : Fin n) (j' : Fin k) :
        (((Pi.single (M := fun _ ↦ ℤ) (Sum.inl i' : Fin n ⊕ Fin k) 1 (Sum.inr j) : ℤ) : ℝ) -
          ((Pi.single (M := fun _ ↦ ℤ) (Sum.inr j' : Fin n ⊕ Fin k) 1 (Sum.inr j) : ℤ) : ℝ)) *
          x (i', j') = if j' = j then -x (i', j') else 0 := by by_cases hj : j' = j <;> simp [hj]
    simp_rw [hsingle]
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp [Finset.sum_neg_distrib]

private def unrollMatEquiv (n k : ℕ) : (Fin n × Fin k → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin k) ℝ where
  toFun x := Matrix.of fun i j ↦ x (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Γ p := Γ p.1 p.2
  left_inv x := by ext ⟨i, j⟩; rfl
  right_inv Γ := by ext i j; rfl
@[simp] private lemma unrollMatEquiv_apply {n k : ℕ} (x : Fin n × Fin k → ℝ) (i : Fin n)
    (j : Fin k) : unrollMatEquiv n k x i j = x (i, j) := rfl
@[simp] private lemma unrollMatEquiv_symm_apply {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ)
    (p : Fin n × Fin k) : (unrollMatEquiv n k).symm Γ p = Γ p.1 p.2 := rfl

/-- Exact convex-hull identity $\mathrm{conv}(\mathcal{A}_{n_0}) = \overline{\mathcal{A}}_{n_0}$
via total unimodularity and Hoffman–Kruskal integer-hull exactness. -/
theorem convexHull_minSizeAssignmentSet (n k n₀ : ℕ) :
    convexHull ℝ (minSizeAssignmentSet n k n₀) = relaxedMinSizeAssignmentSet n k n₀ := by
  let A := assignmentIncidenceMatrix n k
  let ℓ : Fin n × Fin k → ℤ := fun _ ↦ 0; let u : Fin n × Fin k → ℤ := fun _ ↦ 1
  let b₁ : Fin n ⊕ Fin k → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -(n : ℤ))
  let b₂ : Fin n ⊕ Fin k → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -(n₀ : ℤ))
  let P : Set (Fin n × Fin k → ℝ) :=
    {x | (fun p ↦ (ℓ p : ℝ)) ≤ x ∧ x ≤ (fun p ↦ (u p : ℝ)) ∧
      (fun r ↦ (b₁ r : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun r ↦ (b₂ r : ℝ))}
  have hP_image : unrollMatEquiv n k '' P = relaxedMinSizeAssignmentSet n k n₀ := by
    ext Γ; constructor
    · rintro ⟨x, ⟨hlo, hhi, hb₁, hb₂⟩, rfl⟩
      rw [Pi.le_def] at hlo hhi hb₁ hb₂
      refine ⟨fun i j ↦ Set.mem_Icc.mpr ⟨by simpa [ℓ] using hlo (i, j),
        by simpa [u] using hhi (i, j)⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hle1 := hb₁ (Sum.inl i); have hle2 := hb₂ (Sum.inl i)
        rw [assignmentIncidenceMatrix_mulVec] at hle1 hle2
        simp only [b₁, b₂, Sum.elim_inl, Int.cast_one] at hle1 hle2
        simpa [rowSum] using le_antisymm hle2 hle1
      · have hle2 := hb₂ (Sum.inr j)
        rw [assignmentIncidenceMatrix_mulVec] at hle2
        simp only [b₂, Sum.elim_inr, Int.cast_neg, Int.cast_natCast, neg_le_neg_iff] at hle2
        simpa [colSum] using hle2
    · intro ⟨hIcc, hrow, hcol⟩
      refine ⟨(unrollMatEquiv n k).symm Γ, ⟨Pi.le_def.mpr fun ⟨i, j⟩ ↦ ?_,
        Pi.le_def.mpr fun ⟨i, j⟩ ↦ ?_, Pi.le_def.mpr fun r ↦ ?_, Pi.le_def.mpr fun r ↦ ?_⟩,
        (unrollMatEquiv n k).apply_symm_apply Γ⟩
      · simpa [ℓ] using (Set.mem_Icc.mp (hIcc i j)).1
      · simpa [u] using (Set.mem_Icc.mp (hIcc i j)).2
      · rw [assignmentIncidenceMatrix_mulVec]
        cases r with
        | inl i => simpa [b₁, rowSum] using (hrow i).ge
        | inr j =>
          simp only [b₁, Sum.elim_inr, Int.cast_neg, Int.cast_natCast, neg_le_neg_iff,
            unrollMatEquiv_symm_apply]
          exact (Finset.sum_le_sum fun i _ ↦ (Set.mem_Icc.mp (hIcc i j)).2).trans (by simp)
      · rw [assignmentIncidenceMatrix_mulVec]
        cases r with
        | inl i => simpa [b₂, rowSum] using (hrow i).le
        | inr j =>
          simp only [b₂, Sum.elim_inr, Int.cast_neg, Int.cast_natCast, neg_le_neg_iff,
            unrollMatEquiv_symm_apply]
          exact hcol j
  have hPint_image :
      unrollMatEquiv n k '' (P ∩ intPoints (Fin n × Fin k)) = minSizeAssignmentSet n k n₀ := by
    ext Γ; constructor
    · rintro ⟨x, ⟨hxP, hxZ⟩, rfl⟩
      have hrel : unrollMatEquiv n k x ∈ relaxedMinSizeAssignmentSet n k n₀ :=
        hP_image ▸ ⟨x, hxP, rfl⟩
      refine ⟨fun i j ↦ ?_, hrel.2.1, hrel.2.2⟩
      obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ (i, j)
      have h01 := Set.mem_Icc.mp (hrel.1 i j); rw [unrollMatEquiv_apply, ← hz] at h01
      have hz0 : 0 ≤ z := by exact_mod_cast h01.1
      have hz1 : z ≤ 1 := by exact_mod_cast h01.2
      have hzor : z = 0 ∨ z = 1 := by omega
      rcases hzor with rfl | rfl
      · left; simpa using hz.symm
      · right; simpa using hz.symm
    · intro hΓ
      rcases (hP_image.symm ▸ minSizeAssignmentSet_subset_relaxed hΓ) with ⟨x, hxP, rfl⟩
      refine ⟨x, ⟨hxP, mem_intPoints_iff.mpr fun ⟨i, j⟩ ↦ ?_⟩, rfl⟩
      rcases hΓ.1 i j with h0 | h1
      · exact ⟨0, by simpa using h0.symm⟩
      · exact ⟨1, by simpa using h1.symm⟩
  have htu : integerHull P = P :=
    (isTotallyUnimodular_assignmentIncidenceMatrix n k).integerHull_box_inter_eq ℓ u b₁ b₂
  calc
    convexHull ℝ (minSizeAssignmentSet n k n₀)
        = convexHull ℝ (unrollMatEquiv n k '' (P ∩ intPoints (Fin n × Fin k))) := by
          rw [hPint_image]
    _ = unrollMatEquiv n k '' integerHull P :=
        ((unrollMatEquiv n k).toLinearMap.image_convexHull _).symm
    _ = relaxedMinSizeAssignmentSet n k n₀ := by rw [htu, hP_image]

/-- Exact convex-hull identity $\mathrm{conv}(\mathcal{A}) = \overline{\mathcal{A}}$. -/
theorem convexHull_assignmentSet (n k : ℕ) :
    convexHull ℝ (assignmentSet n k) = relaxedAssignmentSet n k :=
  convexHull_minSizeAssignmentSet n k 1

/-- Extreme points of `relaxedMinSizeAssignmentSet n k n₀` equal `minSizeAssignmentSet n k n₀`. -/
theorem extremePoints_relaxedMinSizeAssignmentSet (n k n₀ : ℕ) :
    Set.extremePoints ℝ (relaxedMinSizeAssignmentSet n k n₀) = minSizeAssignmentSet n k n₀ := by
  refine Set.Subset.antisymm ?_ fun Γ hΓ ↦ ?_
  · rw [← convexHull_minSizeAssignmentSet]; exact extremePoints_convexHull_subset
  · rw [mem_extremePoints_iff_left]
    refine ⟨minSizeAssignmentSet_subset_relaxed hΓ, ?_⟩
    rintro Γ₁ hΓ₁ Γ₂ hΓ₂ ⟨a, b, ha, hb, hab, hcomb⟩
    ext i j
    have h1 := hΓ₁.1 i j; have h2 := hΓ₂.1 i j
    have hij : a * Γ₁ i j + b * Γ₂ i j = Γ i j := by simpa using congrFun (congrFun hcomb i) j
    rcases hΓ.1 i j with h0 | h1_eq
    · rw [h0] at hij ⊢; nlinarith [h1.1, h2.1]
    · rw [h1_eq] at hij ⊢; nlinarith [h1.2, h2.2]
/-- Extreme points of `relaxedAssignmentSet n k` equal `assignmentSet n k`. -/
theorem extremePoints_relaxedAssignmentSet (n k : ℕ) :
    Set.extremePoints ℝ (relaxedAssignmentSet n k) = assignmentSet n k :=
  extremePoints_relaxedMinSizeAssignmentSet n k 1

/-- Any concave function on `relaxedMinSizeAssignmentSet n k n₀` (`1 ≤ k`, `k * n₀ ≤ n`) attains
its minimum over both the relaxed polytope and the binary set at a binary matrix. -/
theorem exists_min_on_minSizeAssignmentSet_of_concaveOn {n k n₀ : ℕ}
    (hk : 1 ≤ k) (hkn₀ : k * n₀ ≤ n) {Φ : Matrix (Fin n) (Fin k) ℝ → ℝ}
    (hΦ : ConcaveOn ℝ (relaxedMinSizeAssignmentSet n k n₀) Φ) :
    ∃ Γ ∈ minSizeAssignmentSet n k n₀,
      IsMinOn Φ (relaxedMinSizeAssignmentSet n k n₀) Γ ∧
        IsMinOn Φ (minSizeAssignmentSet n k n₀) Γ := by
  classical
  let S := (finite_minSizeAssignmentSet n k n₀).toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨Γ₀, hΓ₀⟩ := nonempty_minSizeAssignmentSet hk hkn₀
    exact ⟨Γ₀, (finite_minSizeAssignmentSet n k n₀).mem_toFinset.mpr hΓ₀⟩
  obtain ⟨Γstar, hΓstar_S, hΓstar_min⟩ := Finset.exists_min_image S Φ hS_ne
  have hΓstar_mem : Γstar ∈ minSizeAssignmentSet n k n₀ :=
    (finite_minSizeAssignmentSet n k n₀).mem_toFinset.mp hΓstar_S
  have hmin_bin : IsMinOn Φ (minSizeAssignmentSet n k n₀) Γstar := fun Γ hΓ ↦
    hΓstar_min Γ ((finite_minSizeAssignmentSet n k n₀).mem_toFinset.mpr hΓ)
  refine ⟨Γstar, hΓstar_mem, fun Γ hΓ ↦ ?_, hmin_bin⟩
  rw [← convexHull_minSizeAssignmentSet] at hΓ
  obtain ⟨Γ₀, hΓ₀, hle⟩ := hΦ.exists_le_of_mem_convexHull minSizeAssignmentSet_subset_relaxed hΓ
  exact (hmin_bin hΓ₀).trans hle
/-- Any concave function on `relaxedAssignmentSet n k` (`1 ≤ k ≤ n`) attains its minimum at a
binary matrix in `assignmentSet n k`. -/
theorem exists_min_on_assignmentSet_of_concaveOn {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {Φ : Matrix (Fin n) (Fin k) ℝ → ℝ} (hΦ : ConcaveOn ℝ (relaxedAssignmentSet n k) Φ) :
    ∃ Γ ∈ assignmentSet n k,
      IsMinOn Φ (relaxedAssignmentSet n k) Γ ∧ IsMinOn Φ (assignmentSet n k) Γ :=
  exists_min_on_minSizeAssignmentSet_of_concaveOn hk (by simpa using hkn) hΦ

/-- Every linear functional `Γ ↦ frobInner M Γ` on `relaxedMinSizeAssignmentSet n k n₀` attains its
minimum at a binary matrix in `minSizeAssignmentSet n k n₀` when `1 ≤ k` and `k * n₀ ≤ n`. -/
theorem exists_min_frobInner_minSizeAssignmentSet {n k n₀ : ℕ}
    (hk : 1 ≤ k) (hkn₀ : k * n₀ ≤ n) (M : Matrix (Fin n) (Fin k) ℝ) :
    ∃ Γ ∈ minSizeAssignmentSet n k n₀,
      IsMinOn (fun Γ' ↦ frobInner M Γ') (relaxedMinSizeAssignmentSet n k n₀) Γ ∧
        IsMinOn (fun Γ' ↦ frobInner M Γ') (minSizeAssignmentSet n k n₀) Γ :=
  exists_min_on_minSizeAssignmentSet_of_concaveOn hk hkn₀
    ⟨convex_relaxedMinSizeAssignmentSet n k n₀, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp [frobInner_add_right, frobInner_smul_right]⟩
/-- Every linear functional `Γ ↦ frobInner M Γ` on `relaxedAssignmentSet n k` attains its minimum
at a binary matrix in `assignmentSet n k` when `1 ≤ k` and `k ≤ n`. -/
theorem exists_min_frobInner_assignmentSet {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (M : Matrix (Fin n) (Fin k) ℝ) :
    ∃ Γ ∈ assignmentSet n k,
      IsMinOn (fun Γ' ↦ frobInner M Γ') (relaxedAssignmentSet n k) Γ ∧
        IsMinOn (fun Γ' ↦ frobInner M Γ') (assignmentSet n k) Γ :=
  exists_min_frobInner_minSizeAssignmentSet hk (by simpa using hkn) M

end AssignmentPolytopes

/-! ### Centroid elimination, perspective concavity, and equivalence of $k$-means formulations -/

section KMeansFormulations

/-- Standard centroid-based $k$-means objective
$\sum_{i=1}^n \min_{1 \le j \le k} \Vert x_i - y_j\Vert^2$ for `1 ≤ k`. -/
noncomputable def kMeansCentroidObj {d n k : ℕ} (hk : 1 ≤ k) (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    (fun j ↦ ‖dataPoint X i - y j‖ ^ 2)
lemma kMeansCentroidObj_def {d n k : ℕ} (hk : 1 ≤ k) (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    kMeansCentroidObj hk X y =
      ∑ i : Fin n, Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun j ↦ ‖dataPoint X i - y j‖ ^ 2) := rfl
/-- `kMeansCentroidObj hk X y` is always nonnegative. -/
theorem kMeansCentroidObj_nonneg {d n k : ℕ} (hk : 1 ≤ k) (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) : 0 ≤ kMeansCentroidObj hk X y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _

/-- Joint centroid-assignment $k$-means objective
$\sum_{i=1}^n \sum_{j=1}^k \Vert x_i - y_j\Vert^2 \Gamma_{i,j}$. -/
noncomputable def kMeansJointObj {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin k, ‖dataPoint X i - y j‖ ^ 2 * Γ i j
lemma kMeansJointObj_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ) :
    kMeansJointObj X y Γ = ∑ i : Fin n, ∑ j : Fin k, ‖dataPoint X i - y j‖ ^ 2 * Γ i j := rfl
/-- `kMeansJointObj X y Γ` is nonnegative whenever all entries of `Γ` are nonnegative. -/
theorem kMeansJointObj_nonneg {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hΓ : ∀ i j, 0 ≤ Γ i j) : 0 ≤ kMeansJointObj X y Γ :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hΓ i j)

/-- Closed-form optimal centroid $(X \Gamma e_j) / (\mathbf{1}^T \Gamma e_j)$ for cluster `j`. -/
noncomputable def optimalCentroid {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin d) :=
  (colSum Γ j)⁻¹ • colWeightedSum X Γ j
lemma optimalCentroid_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    optimalCentroid X Γ j = (colSum Γ j)⁻¹ • colWeightedSum X Γ j := rfl

/-- Concave assignment objective
$c_0 - \sum_{j=1}^k \Vert X \Gamma e_j\Vert^2 / (\mathbf{1}^T \Gamma e_j)$. -/
noncomputable def concaveAssignObj {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  dataNormSqSum X - ∑ j : Fin k, ‖colWeightedSum X Γ j‖ ^ 2 / colSum Γ j
lemma concaveAssignObj_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) :
    concaveAssignObj X Γ =
      dataNormSqSum X - ∑ j : Fin k, ‖colWeightedSum X Γ j‖ ^ 2 / colSum Γ j := rfl

/-- Completion-of-squares identity expressing `kMeansJointObj X y Γ` via `optimalCentroid X Γ`. -/
theorem kMeansJointObj_eq_completed_sq {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hrow : ∀ i : Fin n, rowSum Γ i = 1) (hcol : ∀ j : Fin k, 0 < colSum Γ j) :
    kMeansJointObj X y Γ =
      dataNormSqSum X +
        ∑ j : Fin k,
          (colSum Γ j * ‖y j - optimalCentroid X Γ j‖ ^ 2 -
            ‖colWeightedSum X Γ j‖ ^ 2 / colSum Γ j) := by
  have hexp :
      kMeansJointObj X y Γ =
        dataNormSqSum X +
          ∑ j : Fin k, (‖y j‖ ^ 2 * colSum Γ j - 2 * ⟪colWeightedSum X Γ j, y j⟫) := by
    unfold kMeansJointObj
    have hterm (i : Fin n) (j : Fin k) :
        ‖dataPoint X i - y j‖ ^ 2 * Γ i j =
          ‖dataPoint X i‖ ^ 2 * Γ i j +
            (‖y j‖ ^ 2 * Γ i j - 2 * ⟪Γ i j • dataPoint X i, y j⟫) := by
      rw [norm_sub_sq_real, inner_smul_left]; simp only [RCLike.conj_to_real]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hx : ∑ i : Fin n, ∑ j : Fin k, ‖dataPoint X i‖ ^ 2 * Γ i j = dataNormSqSum X := by
      unfold dataNormSqSum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← rowSum_def, hrow i, mul_one]
    rw [hx, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← colSum_def, ← Finset.mul_sum, ← sum_inner,
      ← colWeightedSum_eq_sum_smul]
  rw [hexp]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcj : colSum Γ j ≠ 0 := (hcol j).ne'
  rw [optimalCentroid, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_comm (y j)]
  field_simp [hcj]; ring

/-- `kMeansJointObj X y Γ` equals `concaveAssignObj X Γ` plus squared centroid deviations. -/
theorem kMeansJointObj_eq_concaveAssignObj_add {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hrow : ∀ i : Fin n, rowSum Γ i = 1) (hcol : ∀ j : Fin k, 0 < colSum Γ j) :
    kMeansJointObj X y Γ =
      concaveAssignObj X Γ + ∑ j : Fin k, colSum Γ j * ‖y j - optimalCentroid X Γ j‖ ^ 2 := by
  rw [kMeansJointObj_eq_completed_sq X y hrow hcol, Finset.sum_sub_distrib, concaveAssignObj]; ring
/-- Evaluating `kMeansJointObj` at `optimalCentroid X Γ` yields `concaveAssignObj X Γ`. -/
theorem kMeansJointObj_optimalCentroid_eq_concaveAssignObj {d n k : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hrow : ∀ i : Fin n, rowSum Γ i = 1) (hcol : ∀ j : Fin k, 0 < colSum Γ j) :
    kMeansJointObj X (optimalCentroid X Γ) Γ = concaveAssignObj X Γ := by
  rw [kMeansJointObj_eq_concaveAssignObj_add X (optimalCentroid X Γ) hrow hcol]; simp
/-- `concaveAssignObj X Γ` lower-bounds `kMeansJointObj X y Γ` for all centroids `y`. -/
theorem concaveAssignObj_le_kMeansJointObj {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hrow : ∀ i : Fin n, rowSum Γ i = 1) (hcol : ∀ j : Fin k, 0 < colSum Γ j) :
    concaveAssignObj X Γ ≤ kMeansJointObj X y Γ := by
  rw [kMeansJointObj_eq_concaveAssignObj_add X y hrow hcol]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hcol j).le (sq_nonneg _))
/-- Under unit row sums and positive column sums, `kMeansJointObj X y Γ = concaveAssignObj X Γ`
holds if and only if `y = optimalCentroid X Γ`. -/
theorem kMeansJointObj_eq_concaveAssignObj_iff {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) {Γ : Matrix (Fin n) (Fin k) ℝ}
    (hrow : ∀ i : Fin n, rowSum Γ i = 1) (hcol : ∀ j : Fin k, 0 < colSum Γ j) :
    kMeansJointObj X y Γ = concaveAssignObj X Γ ↔ y = optimalCentroid X Γ := by
  rw [kMeansJointObj_eq_concaveAssignObj_add X y hrow hcol, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hcol j).le (sq_nonneg _)]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun hy j _ ↦ by simp [hy]⟩
  rcases mul_eq_zero.mp (h j (Finset.mem_univ j)) with hcj | hnorm
  · exact False.elim ((hcol j).ne' hcj)
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Joint convexity of $(u, s) \mapsto \Vert u\Vert^2 / s$ on $\{ (u, s) \mid 0 < s \}$. -/
theorem convexOn_norm_sq_div (d : ℕ) :
    ConvexOn ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | 0 < p.2} (fun p ↦ ‖p.1‖ ^ 2 / p.2) := by
  have hpos {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      0 < a * s + b * t := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hs) (mul_nonneg hb ht.le)
  refine ⟨fun p hp q hq a b ha hb hab ↦ hpos hp hq ha hb hab, fun p hp q hq a b ha hb hab ↦ ?_⟩
  change ‖a • p.1 + b • q.1‖ ^ 2 / (a * p.2 + b * q.2) ≤
    a * (‖p.1‖ ^ 2 / p.2) + b * (‖q.1‖ ^ 2 / q.2)
  have hp0 : (0 : ℝ) < p.2 := hp; have hq0 : (0 : ℝ) < q.2 := hq
  rw [div_le_iff₀ (hpos hp0 hq0 ha hb hab)]
  have hdiff :
      (a * (‖p.1‖ ^ 2 / p.2) + b * (‖q.1‖ ^ 2 / q.2)) * (a * p.2 + b * q.2) -
        ‖a • p.1 + b • q.1‖ ^ 2 =
      a * b * p.2 * q.2 * ‖p.2⁻¹ • p.1 - q.2⁻¹ • q.1‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have hp_ne : p.2 ≠ 0 := hp0.ne'; have hq_ne : q.2 ≠ 0 := hq0.ne'
    field_simp [hp_ne, hq_ne]; ring
  have hnonneg : 0 ≤ a * b * p.2 * q.2 * ‖p.2⁻¹ • p.1 - q.2⁻¹ • q.1‖ ^ 2 := by positivity
  linarith

private lemma concaveOn_const_sub_sum_norm_sq_div {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {d k : ℕ} (c₀ : ℝ) (L : Fin k → E →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ) :
    ConcaveOn ℝ {x : E | ∀ j, 0 < (L j x).2}
      (fun x ↦ c₀ - ∑ j : Fin k, ‖(L j x).1‖ ^ 2 / (L j x).2) := by
  let S : Set E := {x | ∀ j, 0 < (L j x).2}
  have hS_conv : Convex ℝ S := by
    intro x₁ h₁ x₂ h₂ a b ha hb hab j
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using h₂ j
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁ j)) (mul_nonneg hb (h₂ j).le)
  have hterm (j : Fin k) : ConvexOn ℝ S (fun x ↦ ‖(L j x).1‖ ^ 2 / (L j x).2) :=
    ((convexOn_norm_sq_div d).comp_linearMap (L j)).subset (fun _ hx ↦ hx j) hS_conv
  refine ⟨hS_conv, fun x₁ h₁ x₂ h₂ a b ha hb hab ↦ ?_⟩
  have hsum_le :
      ∑ j : Fin k, ‖(L j (a • x₁ + b • x₂)).1‖ ^ 2 / (L j (a • x₁ + b • x₂)).2 ≤
        a * (∑ j : Fin k, ‖(L j x₁).1‖ ^ 2 / (L j x₁).2) +
          b * (∑ j : Fin k, ‖(L j x₂).1‖ ^ 2 / (L j x₂).2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ (hterm j).2 h₁ h₂ ha hb hab
  have hc0 : a * c₀ + b * c₀ = c₀ := by rw [← add_mul, hab, one_mul]
  change a * (c₀ - _) + b * (c₀ - _) ≤ c₀ - _; linarith

/-- `concaveAssignObj X` is concave on `{Γ | ∀ j, 0 < colSum Γ j}`. -/
theorem concaveOn_concaveAssignObj {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ConcaveOn ℝ {Γ : Matrix (Fin n) (Fin k) ℝ | ∀ j, 0 < colSum Γ j} (concaveAssignObj X) := by
  let L (j : Fin k) : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    { toFun := fun Γ ↦ (colWeightedSum X Γ j, colSum Γ j)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  exact concaveOn_const_sub_sum_norm_sq_div (dataNormSqSum X) L

/-- Whenever `1 ≤ n₀`, `concaveAssignObj X` is concave on `relaxedMinSizeAssignmentSet n k n₀`. -/
theorem concaveOn_concaveAssignObj_relaxedMinSize {d n k n₀ : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hn₀ : 1 ≤ n₀) :
    ConcaveOn ℝ (relaxedMinSizeAssignmentSet n k n₀) (concaveAssignObj X) :=
  (concaveOn_concaveAssignObj X).subset
    (fun _ hΓ j ↦ (Nat.cast_pos.mpr hn₀).trans_le (hΓ.2.2 j))
    (convex_relaxedMinSizeAssignmentSet n k n₀)
/-- `concaveAssignObj X` is concave on `relaxedAssignmentSet n k`. -/
theorem concaveOn_concaveAssignObj_relaxed {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ConcaveOn ℝ (relaxedAssignmentSet n k) (concaveAssignObj X) :=
  concaveOn_concaveAssignObj_relaxedMinSize X le_rfl

/-- For nonnegative `Γ` with unit row sums, `kMeansCentroidObj hk X y ≤ kMeansJointObj X y Γ`. -/
theorem kMeansCentroidObj_le_kMeansJointObj {d n k : ℕ} (hk : 1 ≤ k)
    (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d))
    {Γ : Matrix (Fin n) (Fin k) ℝ} (hnonneg : ∀ i j, 0 ≤ Γ i j) (hrow : ∀ i, rowSum Γ i = 1) :
    kMeansCentroidObj hk X y ≤ kMeansJointObj X y Γ := by
  unfold kMeansCentroidObj kMeansJointObj
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    (fun j ↦ ‖dataPoint X i - y j‖ ^ 2)
  calc
    m = ∑ j : Fin k, m * Γ i j := by rw [← Finset.mul_sum, ← rowSum_def, hrow i, mul_one]
    _ ≤ ∑ j : Fin k, ‖dataPoint X i - y j‖ ^ 2 * Γ i j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (hnonneg i j)

/-- Given any `k` centroids `y` (`1 ≤ k ≤ n`), populating empty clusters with distinct data points
yields centroids `y'` and `Γ ∈ assignmentSet n k` with
`kMeansJointObj X y' Γ ≤ kMeansCentroidObj hk X y`. -/
theorem exists_assignment_kMeansJointObj_le_kMeansCentroidObj {d n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ (y' : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ),
      Γ ∈ assignmentSet n k ∧ kMeansJointObj X y' Γ ≤ kMeansCentroidObj hk X y := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hnear : ∀ i : Fin n, ∃ j : Fin k,
      ‖dataPoint X i - y j‖ ^ 2 =
        Finset.univ.inf' hne (fun j' ↦ ‖dataPoint X i - y j'‖ ^ 2) := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' hne (fun j' ↦ ‖dataPoint X i - y j'‖ ^ 2)
    exact ⟨j, hj.symm⟩
  choose g hg using hnear
  let J : Finset (Fin k) := Finset.univ.image g
  have hrep : ∀ j : Fin k, j ∈ J → ∃ i : Fin n, g i = j := fun j hj ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj; exact ⟨i, hi⟩
  let rep : Fin k → Fin n := fun j ↦
    if hj : j ∈ J then Classical.choose (hrep j hj) else ⟨0, hk.trans hkn⟩
  have hrep_spec {j : Fin k} (hj : j ∈ J) : g (rep j) = j := by
    simp only [rep, hj, ↓reduceDIte]; exact Classical.choose_spec (hrep j hj)
  have hrep_inj : Set.InjOn rep J := fun _ hj₁ _ hj₂ heq ↦ by
    rw [← hrep_spec hj₁, ← hrep_spec hj₂, heq]
  let R : Finset (Fin n) := J.image rep
  have hR_card : R.card = J.card := Finset.card_image_of_injOn hrep_inj
  have hJ_le_k : J.card ≤ k := by simpa using J.card_le_univ
  have hcard_compl :
      Fintype.card {j : Fin k // j ∉ J} ≤ Fintype.card {i : Fin n // i ∉ R} := by
    have hcJ : Fintype.card {j : Fin k // j ∉ J} = k - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hcR : Fintype.card {i : Fin n // i ∉ R} = n - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR_card]
    omega
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard_compl
  let S : Set (Fin n) := Set.range (fun u : {j : Fin k // j ∉ J} ↦ (φ u).1)
  have hφ_inj : Function.Injective (fun u : {j : Fin k // j ∉ J} ↦ (φ u).1) :=
    Subtype.val_injective.comp φ.injective
  let f : Fin n → Fin k := fun i ↦ if hi : i ∈ S then (Classical.choose hi).1 else g i
  let y' : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦
    if hj : j ∈ J then y j else dataPoint X (φ ⟨j, hj⟩).1
  have hf_on_φ (u : {j : Fin k // j ∉ J}) : f (φ u).1 = u.1 := by
    have hmem : (φ u).1 ∈ S := ⟨u, rfl⟩
    have hchoose : Classical.choose hmem = u := hφ_inj (Classical.choose_spec hmem)
    simp only [f, hmem, ↓reduceDIte, hchoose]
  have hf_surj : Function.Surjective f := fun j ↦ by
    by_cases hj : j ∈ J
    · refine ⟨rep j, ?_⟩
      have hnot_S : rep j ∉ S := by
        rintro ⟨u, hu⟩
        dsimp only at hu
        have hmemR : (φ u).1 ∈ R := by rw [hu]; exact Finset.mem_image_of_mem rep hj
        exact (φ u).2 hmemR
      simp only [f, hnot_S, ↓reduceDIte, hrep_spec hj]
    · exact ⟨(φ ⟨j, hj⟩).1, hf_on_φ ⟨j, hj⟩⟩
  let Γ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ if j = f i then 1 else 0
  have hΓ_mem : Γ ∈ assignmentSet n k := by
    refine mem_assignmentSet_iff.mpr ⟨fun i j ↦ by by_cases hj : j = f i <;> simp [Γ, hj],
      fun i ↦ by simp [Γ, rowSum], fun j ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := hf_surj j
    have hnonneg (i : Fin n) : 0 ≤ Γ i j := by
      dsimp only [Γ]; rw [Matrix.of_apply]; split_ifs <;> norm_num
    calc
      (1 : ℝ) = Γ i₀ j := by simp [Γ, hi₀]
      _ ≤ ∑ i : Fin n, Γ i j :=
        Finset.single_le_sum (f := fun i ↦ Γ i j) (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀)
      _ = colSum Γ j := rfl
  refine ⟨y', Γ, hΓ_mem, Finset.sum_le_sum fun i _ ↦ ?_⟩
  have hrow_eval :
      ∑ j : Fin k, ‖dataPoint X i - y' j‖ ^ 2 * Γ i j = ‖dataPoint X i - y' (f i)‖ ^ 2 := by
    simp [Γ]
  rw [hrow_eval, ← hg i]
  by_cases hi : i ∈ S
  · obtain ⟨u, rfl⟩ := hi
    rw [hf_on_φ u]
    have huJ : u.1 ∉ J := u.2
    simp only [y', huJ, ↓reduceDIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · have hgi_J : g i ∈ J := Finset.mem_image_of_mem g (Finset.mem_univ i)
    simp only [f, hi, ↓reduceDIte, y', hgi_J, le_rfl]

/-- Optimal value $\inf_{\Gamma \in \overline{\mathcal{A}}} \mathrm{concaveAssignObj}(X, \Gamma)$
of the `k`-cluster relaxed concave assignment problem. -/
noncomputable def kMeansOptVal {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) : ℝ :=
  sInf (concaveAssignObj X '' relaxedAssignmentSet n k)
lemma kMeansOptVal_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    kMeansOptVal X k = sInf (concaveAssignObj X '' relaxedAssignmentSet n k) := rfl

/-- Minimum-cluster-size generalization: for `1 ≤ k`, `1 ≤ n₀`, and `k * n₀ ≤ n`, a binary matrix
`Γstar ∈ minSizeAssignmentSet n k n₀` minimizes `concaveAssignObj X` over both the relaxed and
binary sets and jointly minimizes `kMeansJointObj X` with equal optimal values. -/
theorem exists_binary_min_minSize_and_relaxed {d n k n₀ : ℕ}
    (hk : 1 ≤ k) (hn₀ : 1 ≤ n₀) (hkn₀ : k * n₀ ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) :
    (∃ Γstar ∈ minSizeAssignmentSet n k n₀,
      IsMinOn (concaveAssignObj X) (relaxedMinSizeAssignmentSet n k n₀) Γstar ∧
      IsMinOn (concaveAssignObj X) (minSizeAssignmentSet n k n₀) Γstar ∧
      ∀ (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ),
        Γ ∈ minSizeAssignmentSet n k n₀ →
          kMeansJointObj X (optimalCentroid X Γstar) Γstar ≤ kMeansJointObj X y Γ) ∧
    sInf {v | ∃ (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ),
      Γ ∈ minSizeAssignmentSet n k n₀ ∧ v = kMeansJointObj X y Γ} =
      sInf (concaveAssignObj X '' minSizeAssignmentSet n k n₀) ∧
    sInf (concaveAssignObj X '' minSizeAssignmentSet n k n₀) =
      sInf (concaveAssignObj X '' relaxedMinSizeAssignmentSet n k n₀) := by
  obtain ⟨Γstar, hΓstar, hmin_rel, hmin_bin⟩ :=
    exists_min_on_minSizeAssignmentSet_of_concaveOn hk hkn₀
      (concaveOn_concaveAssignObj_relaxedMinSize X hn₀)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  have hΓstar_rel := minSizeAssignmentSet_subset_relaxed hΓstar
  have hcol_star : ∀ j, 0 < colSum Γstar j := fun j ↦ hn₀_pos.trans_le (hΓstar_rel.2.2 j)
  have hjoint_eq :=
    kMeansJointObj_optimalCentroid_eq_concaveAssignObj X hΓstar_rel.2.1 hcol_star
  have hjoint_min : ∀ (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ),
      Γ ∈ minSizeAssignmentSet n k n₀ →
        kMeansJointObj X (optimalCentroid X Γstar) Γstar ≤ kMeansJointObj X y Γ := by
    intro y Γ hΓ
    have hΓ_rel := minSizeAssignmentSet_subset_relaxed hΓ
    calc
      kMeansJointObj X (optimalCentroid X Γstar) Γstar = concaveAssignObj X Γstar := hjoint_eq
      _ ≤ concaveAssignObj X Γ := hmin_bin hΓ
      _ ≤ kMeansJointObj X y Γ :=
        concaveAssignObj_le_kMeansJointObj X y hΓ_rel.2.1
          (fun j ↦ hn₀_pos.trans_le (hΓ_rel.2.2 j))
  have hsInf_bin :
      sInf (concaveAssignObj X '' minSizeAssignmentSet n k n₀) = concaveAssignObj X Γstar :=
    IsLeast.csInf_eq ⟨⟨Γstar, hΓstar, rfl⟩, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hmin_bin hΓ⟩
  have hsInf_rel :
      sInf (concaveAssignObj X '' relaxedMinSizeAssignmentSet n k n₀) =
        concaveAssignObj X Γstar :=
    IsLeast.csInf_eq ⟨⟨Γstar, hΓstar_rel, rfl⟩, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hmin_rel hΓ⟩
  have hsInf_joint :
      sInf {v | ∃ (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ),
        Γ ∈ minSizeAssignmentSet n k n₀ ∧ v = kMeansJointObj X y Γ} =
        concaveAssignObj X Γstar := by
    rw [← hjoint_eq]; refine IsLeast.csInf_eq ⟨⟨optimalCentroid X Γstar, Γstar, hΓstar, rfl⟩, ?_⟩
    rintro _ ⟨y, Γ, hΓ, rfl⟩; exact hjoint_min y Γ hΓ
  exact ⟨⟨Γstar, hΓstar, hmin_rel, hmin_bin, hjoint_min⟩,
    hsInf_joint.trans hsInf_bin.symm, hsInf_bin.trans hsInf_rel.symm⟩

/-- Simultaneous binary optimal attainment across the relaxed concave assignment problem, the
binary concave assignment problem, the joint centroid-assignment problem, and the centroid
$k$-means problem when `1 ≤ k` and `k ≤ n`. -/
theorem exists_binary_min_kMeans_and_relaxed {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ∃ Γstar ∈ assignmentSet n k,
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γstar ∧
      IsMinOn (concaveAssignObj X) (assignmentSet n k) Γstar ∧
      (∀ (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ),
        Γ ∈ assignmentSet n k →
          kMeansJointObj X (optimalCentroid X Γstar) Γstar ≤ kMeansJointObj X y Γ) ∧
      IsMinOn (kMeansCentroidObj hk X) Set.univ (optimalCentroid X Γstar) ∧
      kMeansCentroidObj hk X (optimalCentroid X Γstar) = concaveAssignObj X Γstar ∧
      concaveAssignObj X Γstar = kMeansOptVal X k := by
  obtain ⟨⟨Γstar, hΓstar_mem, hmin_rel, hmin_bin, hjoint_min⟩, -, -⟩ :=
    exists_binary_min_minSize_and_relaxed hk le_rfl (by simpa using hkn) X
  have hΓstar_rel : Γstar ∈ relaxedAssignmentSet n k := assignmentSet_subset_relaxed hΓstar_mem
  obtain ⟨hIcc_star, hrow_star, hcol1_star⟩ := mem_relaxedAssignmentSet_iff.mp hΓstar_rel
  have hjoint_eq : kMeansJointObj X (optimalCentroid X Γstar) Γstar = concaveAssignObj X Γstar :=
    kMeansJointObj_optimalCentroid_eq_concaveAssignObj X hrow_star
      (fun j ↦ zero_lt_one.trans_le (hcol1_star j))
  have hcent_lower : ∀ y : Fin k → EuclideanSpace ℝ (Fin d),
      concaveAssignObj X Γstar ≤ kMeansCentroidObj hk X y := fun y ↦ by
    obtain ⟨y', Γ, hΓ, hle⟩ := exists_assignment_kMeansJointObj_le_kMeansCentroidObj hk hkn X y
    exact (hjoint_eq ▸ hjoint_min y' Γ hΓ).trans hle
  have hcent_eq : kMeansCentroidObj hk X (optimalCentroid X Γstar) = concaveAssignObj X Γstar :=
    le_antisymm (hjoint_eq ▸ kMeansCentroidObj_le_kMeansJointObj hk X (optimalCentroid X Γstar)
      (fun i j ↦ (hIcc_star i j).1) hrow_star) (hcent_lower (optimalCentroid X Γstar))
  have hopt_eq : concaveAssignObj X Γstar = kMeansOptVal X k := by
    symm; refine IsLeast.csInf_eq ⟨⟨Γstar, hΓstar_rel, rfl⟩, ?_⟩
    rintro _ ⟨Γ, hΓ, rfl⟩; exact hmin_rel hΓ
  exact ⟨Γstar, hΓstar_mem, hmin_rel, hmin_bin, hjoint_min,
    fun y _ ↦ hcent_eq.le.trans (hcent_lower y), hcent_eq, hopt_eq⟩

/-- Optimal value of the binary concave problem equals `kMeansOptVal X k` (`1 ≤ k ≤ n`). -/
theorem sInf_concaveAssignObj_assignmentSet_eq_kMeansOptVal {d n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin d) (Fin n) ℝ) :
    sInf (concaveAssignObj X '' assignmentSet n k) = kMeansOptVal X k := by
  obtain ⟨Γstar, hΓstar, -, hmin_bin, -, -, -, hopt⟩ :=
    exists_binary_min_kMeans_and_relaxed hk hkn X
  rw [← hopt]; exact IsLeast.csInf_eq ⟨⟨Γstar, hΓstar, rfl⟩, by
    rintro _ ⟨Γ, hΓ, rfl⟩; exact hmin_bin hΓ⟩
/-- Optimal value of the joint problem equals `kMeansOptVal X k` (`1 ≤ k ≤ n`). -/
theorem sInf_kMeansJointObj_eq_kMeansOptVal {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    sInf {v | ∃ (y : Fin k → EuclideanSpace ℝ (Fin d)) (Γ : Matrix (Fin n) (Fin k) ℝ),
      Γ ∈ assignmentSet n k ∧ v = kMeansJointObj X y Γ} = kMeansOptVal X k := by
  obtain ⟨⟨_, _, _, _, _⟩, hs1, hs2⟩ :=
    exists_binary_min_minSize_and_relaxed hk le_rfl (by simpa using hkn) X
  exact hs1.trans hs2
/-- Optimal value of the centroid $k$-means problem equals `kMeansOptVal X k` (`1 ≤ k ≤ n`). -/
theorem sInf_kMeansCentroidObj_eq_kMeansOptVal {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    sInf (Set.range (kMeansCentroidObj hk X)) = kMeansOptVal X k := by
  obtain ⟨Γstar, -, -, -, -, hcent_min, hcent_eq, hopt⟩ :=
    exists_binary_min_kMeans_and_relaxed hk hkn X
  rw [← hopt, ← hcent_eq]; exact IsLeast.csInf_eq ⟨⟨optimalCentroid X Γstar, rfl⟩, by
    rintro _ ⟨y, rfl⟩; exact hcent_min (Set.mem_univ y)⟩

end KMeansFormulations

/-! ### Low-dimensional lifted space, smoothness, and Bregman gradient overestimation -/

section LiftedSpaceAndGradient

/-- Lifted data matrix $\mathcal{X} = \binom{X}{\mathbf{1}^T} \in \mathbb{R}^{(d+1)\times n}$. -/
def liftedData {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin (d + 1)) (Fin n) ℝ :=
  Matrix.of (Fin.lastCases (fun _ ↦ (1 : ℝ)) (fun r i ↦ X r i))
lemma liftedData_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    liftedData X = Matrix.of (Fin.lastCases (fun _ ↦ (1 : ℝ)) (fun r i ↦ X r i)) := rfl
@[simp, grind =]
lemma liftedData_castSucc {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) (i : Fin n) :
    liftedData X r.castSucc i = X r i := by simp [liftedData]
@[simp, grind =] lemma liftedData_last {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    liftedData X (Fin.last d) i = 1 := by simp [liftedData]
@[simp, grind =] lemma liftedData_mul_castSucc {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (r : Fin d) (j : Fin k) :
    (liftedData X * Γ) r.castSucc j = (X * Γ) r j := by simp [Matrix.mul_apply]
@[simp, grind =] lemma liftedData_mul_last {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    (liftedData X * Γ) (Fin.last d) j = colSum Γ j := by simp [Matrix.mul_apply, colSum]

/-- Coordinate projection matrix $C = (I_d \;\; 0_{d\times 1}) \in \mathbb{R}^{d\times (d+1)}$. -/
def projCoord (d : ℕ) : Matrix (Fin d) (Fin (d + 1)) ℝ :=
  Matrix.of fun r s ↦ if s = r.castSucc then 1 else 0
lemma projCoord_def (d : ℕ) :
    projCoord d = Matrix.of fun r s ↦ if s = r.castSucc then 1 else 0 := rfl
@[simp, grind =] lemma projCoord_apply (d : ℕ) (r : Fin d) (s : Fin (d + 1)) :
    projCoord d r s = if s = r.castSucc then 1 else 0 := rfl
@[simp, grind =] lemma projCoord_mulVec_apply {d : ℕ} (z : Fin (d + 1) → ℝ) (r : Fin d) :
    (projCoord d *ᵥ z) r = z r.castSucc := by simp [projCoord, Matrix.mulVec, dotProduct]

/-- Count projection matrix $D = (0_{1\times d} \;\; 1) \in \mathbb{R}^{1\times (d+1)}$. -/
def projCountMat (d : ℕ) : Matrix (Fin 1) (Fin (d + 1)) ℝ :=
  Matrix.of fun _ s ↦ if s = Fin.last d then 1 else 0
lemma projCountMat_def (d : ℕ) :
    projCountMat d = Matrix.of fun _ s ↦ if s = Fin.last d then 1 else 0 := rfl
@[simp, grind =] lemma projCountMat_apply (d : ℕ) (r : Fin 1) (s : Fin (d + 1)) :
    projCountMat d r s = if s = Fin.last d then 1 else 0 := rfl
@[simp, grind =] lemma projCountMat_mulVec_apply {d : ℕ} (z : Fin (d + 1) → ℝ) (r : Fin 1) :
    (projCountMat d *ᵥ z) r = z (Fin.last d) := by simp [projCountMat, Matrix.mulVec, dotProduct]

/-- Extracts column `j` of `Z : Matrix (Fin (d + 1)) (Fin k) ℝ`. -/
def zCol {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) : Fin (d + 1) → ℝ :=
  fun r ↦ Z r j
lemma zCol_def {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    zCol Z j = fun r ↦ Z r j := rfl
@[simp, grind =]
lemma zCol_apply {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) (r : Fin (d + 1)) :
    zCol Z j r = Z r j := rfl

/-- Spatial coordinate component $\hat{z}_j = C z_j$ of column `j` of `Z`. -/
noncomputable def coordPart {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ (projCoord d *ᵥ zCol Z j) r)
lemma coordPart_def {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    coordPart Z j = WithLp.toLp 2 (fun r ↦ (projCoord d *ᵥ zCol Z j) r) := rfl
/-- `coordPart Z j` equals `WithLp.toLp 2 (fun r ↦ Z r.castSucc j)`. -/
theorem coordPart_eq_toLp {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    coordPart Z j = WithLp.toLp 2 (fun r : Fin d ↦ Z r.castSucc j) := by ext r; simp [coordPart]
@[simp, grind =] lemma coordPart_ofLp {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    (coordPart Z j).ofLp = fun r : Fin d ↦ Z r.castSucc j := by ext r; simp [coordPart]
@[simp, grind =] lemma coordPart_liftedData_mul {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    coordPart (liftedData X * Γ) j = colWeightedSum X Γ j := by ext r; simp
@[simp, grind =]
lemma coordPart_add {d k : ℕ} (Z₁ Z₂ : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    coordPart (Z₁ + Z₂) j = coordPart Z₁ j + coordPart Z₂ j := by ext r; simp
@[simp, grind =]
lemma coordPart_smul {d k : ℕ} (c : ℝ) (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    coordPart (c • Z) j = c • coordPart Z j := by ext r; simp

/-- Cluster-weight scalar component $n_j = D z_j = Z_{d+1,j}$ of column `j` of `Z`. -/
def countPart {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) : ℝ :=
  (projCountMat d *ᵥ zCol Z j) 0
lemma countPart_def {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    countPart Z j = (projCountMat d *ᵥ zCol Z j) 0 := rfl
@[simp, grind =] lemma countPart_apply {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    countPart Z j = Z (Fin.last d) j := by simp [countPart]
/-- `countPart` of `liftedData X * Γ` at column `j` equals `colSum Γ j`. -/
theorem countPart_liftedData_mul {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    countPart (liftedData X * Γ) j = colSum Γ j := by simp

/-- Projected feasible polytope
$\mathcal{F} = \{\mathcal{X}\Gamma \mid \Gamma \in \overline{\mathcal{A}}\}$. -/
def projectedFeasibleSet {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Set (Matrix (Fin (d + 1)) (Fin k) ℝ) :=
  (fun Γ ↦ liftedData X * Γ) '' relaxedAssignmentSet n k
lemma projectedFeasibleSet_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    projectedFeasibleSet X k = (fun Γ ↦ liftedData X * Γ) '' relaxedAssignmentSet n k := rfl
@[simp, grind =] lemma mem_projectedFeasibleSet_iff {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    Z ∈ projectedFeasibleSet X k ↔ ∃ Γ ∈ relaxedAssignmentSet n k, liftedData X * Γ = Z :=
  Iff.rfl
/-- `projectedFeasibleSet X k` is convex. -/
theorem convex_projectedFeasibleSet {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Convex ℝ (projectedFeasibleSet X k) := by
  rintro _ ⟨Γ₁, h₁, rfl⟩ _ ⟨Γ₂, h₂, rfl⟩ a b ha hb hab
  refine ⟨a • Γ₁ + b • Γ₂, convex_relaxedAssignmentSet n k h₁ h₂ ha hb hab, ?_⟩
  dsimp only; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
/-- `projectedFeasibleSet X k` is compact. -/
theorem isCompact_projectedFeasibleSet {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    IsCompact (projectedFeasibleSet X k) :=
  (isCompact_relaxedAssignmentSet n k).image
    (continuous_matrix fun s j ↦ by simp only [Matrix.mul_apply]; fun_prop)
/-- `projectedFeasibleSet X k` is nonempty whenever `1 ≤ k` and `k ≤ n`. -/
theorem nonempty_projectedFeasibleSet {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) : (projectedFeasibleSet X k).Nonempty :=
  (nonempty_relaxedAssignmentSet hk hkn).image _
/-- Every `Z ∈ projectedFeasibleSet X k` satisfies `1 ≤ countPart Z j` on every column `j`. -/
theorem one_le_countPart_of_mem_projectedFeasibleSet {d n k : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : Z ∈ projectedFeasibleSet X k) (j : Fin k) :
    1 ≤ countPart Z j := by
  rcases hZ with ⟨Γ, hΓ, rfl⟩; simpa using (mem_relaxedAssignmentSet_iff.mp hΓ).2.2 j
/-- `projectedFeasibleSet X k` equals the convex hull of the lifted binary assignment matrices. -/
theorem projectedFeasibleSet_eq_convexHull_image_assignmentSet {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    projectedFeasibleSet X k = convexHull ℝ ((fun Γ ↦ liftedData X * Γ) '' assignmentSet n k) := by
  let L : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin (d + 1)) (Fin k) ℝ :=
    { toFun := fun Γ ↦ liftedData X * Γ
      map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
  change L '' relaxedAssignmentSet n k = convexHull ℝ (L '' assignmentSet n k)
  rw [← convexHull_assignmentSet, L.image_convexHull]

/-- Single-column concave term $f(z) = -\Vert C z\Vert^2 / (D z)$ on `Fin (d + 1) → ℝ`. -/
noncomputable def colTerm {d : ℕ} (z : Fin (d + 1) → ℝ) : ℝ :=
  -‖WithLp.toLp 2 (fun r : Fin d ↦ (projCoord d *ᵥ z) r)‖ ^ 2 / (projCountMat d *ᵥ z) 0
lemma colTerm_def {d : ℕ} (z : Fin (d + 1) → ℝ) :
    colTerm z =
      -‖WithLp.toLp 2 (fun r : Fin d ↦ (projCoord d *ᵥ z) r)‖ ^ 2 / (projCountMat d *ᵥ z) 0 := rfl
/-- Explicit coordinate expansion of `colTerm z`. -/
theorem colTerm_eq {d : ℕ} (z : Fin (d + 1) → ℝ) :
    colTerm z = -(∑ r : Fin d, (z r.castSucc) ^ 2) / z (Fin.last d) := by
  unfold colTerm; simp only [projCoord_mulVec_apply, projCountMat_mulVec_apply]
  rw [EuclideanSpace.real_norm_sq_eq]
/-- `colTerm (zCol Z j)` expressed in terms of `coordPart Z j` and `countPart Z j`. -/
theorem colTerm_zCol_eq {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    colTerm (zCol Z j) = -‖coordPart Z j‖ ^ 2 / countPart Z j := rfl

/-- Lifted concave objective $F(Z) = c_0 - \sum_{j=1}^k \Vert C z_j\Vert^2 / (D z_j)$. -/
noncomputable def liftedObjective {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) : ℝ := dataNormSqSum X + ∑ j : Fin k, colTerm (zCol Z j)
lemma liftedObjective_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    liftedObjective X Z = dataNormSqSum X + ∑ j : Fin k, colTerm (zCol Z j) := rfl
/-- `liftedObjective X Z` written directly via `coordPart` and `countPart`. -/
theorem liftedObjective_eq {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    liftedObjective X Z = dataNormSqSum X - ∑ j : Fin k, ‖coordPart Z j‖ ^ 2 / countPart Z j := by
  simp only [liftedObjective, colTerm_zCol_eq, neg_div, Finset.sum_neg_distrib, sub_eq_add_neg]
@[simp, grind =] lemma liftedObjective_mul_eq {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) :
    liftedObjective X (liftedData X * Γ) = concaveAssignObj X Γ := by
  simp [liftedObjective_eq, concaveAssignObj]
/-- Equivalence of the projected lifted problem and the relaxed assignment problem. -/
theorem sInf_liftedObjective_projectedFeasibleSet_eq_kMeansOptVal {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    sInf (liftedObjective X '' projectedFeasibleSet X k) = kMeansOptVal X k := by
  rw [projectedFeasibleSet, ← Set.image_comp]
  have hcomp : liftedObjective X ∘ (fun Γ : Matrix (Fin n) (Fin k) ℝ ↦ liftedData X * Γ) =
      concaveAssignObj X := funext (liftedObjective_mul_eq X)
  rw [hcomp, kMeansOptVal]

/-- `liftedObjective X` is concave on `{Z | ∀ j, 0 < countPart Z j}`. -/
theorem concaveOn_liftedObjective {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ConcaveOn ℝ {Z : Matrix (Fin (d + 1)) (Fin k) ℝ | ∀ j, 0 < countPart Z j}
      (liftedObjective X) := by
  let L (j : Fin k) : Matrix (Fin (d + 1)) (Fin k) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    { toFun := fun Z ↦ (coordPart Z j, countPart Z j)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have heq : liftedObjective X =
      fun Z ↦ dataNormSqSum X - ∑ j : Fin k, ‖(L j Z).1‖ ^ 2 / (L j Z).2 :=
    funext (liftedObjective_eq X)
  rw [heq]; exact concaveOn_const_sub_sum_norm_sq_div (dataNormSqSum X) L

/-- `liftedObjective X` is continuous on `{Z | ∀ j, 0 < countPart Z j}`. -/
theorem continuousOn_liftedObjective {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ContinuousOn (liftedObjective X)
      {Z : Matrix (Fin (d + 1)) (Fin k) ℝ | ∀ j, 0 < countPart Z j} := by
  let S : Set (Matrix (Fin (d + 1)) (Fin k) ℝ) := {Z | ∀ j, 0 < countPart Z j}
  have hcol (j : Fin k) : ContinuousOn (fun Z : Matrix (Fin (d + 1)) (Fin k) ℝ ↦
      -(∑ r : Fin d, (Z r.castSucc j) ^ 2) / Z (Fin.last d) j) S :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hZ ↦ by simpa using (hZ j).ne'
  have hsum_fn := Finset.sum_induction (s := (Finset.univ : Finset (Fin k)))
    (fun j (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) ↦
      -(∑ r : Fin d, (Z r.castSucc j) ^ 2) / Z (Fin.last d) j)
    (fun f ↦ ContinuousOn f S) (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun j _ ↦ hcol j
  have heq : liftedObjective X = fun Z ↦ dataNormSqSum X +
      (∑ j : Fin k, fun W : Matrix (Fin (d + 1)) (Fin k) ℝ ↦
        -(∑ r : Fin d, (W r.castSucc j) ^ 2) / W (Fin.last d) j) Z := by
    ext Z; simp [liftedObjective, colTerm_eq]
  rw [heq]; exact continuousOn_const.add hsum_fn

/-- Gradient vector
$\nabla f(z) = -\bigl(2 C^T C z / (D z) - (\Vert C z\Vert^2 / (D z)^2) D^T\bigr)$ of `colTerm`. -/
noncomputable def colGrad {d : ℕ} (z : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  -((2 / (projCountMat d *ᵥ z) 0) • ((projCoord d)ᵀ *ᵥ (projCoord d *ᵥ z)) -
    (‖WithLp.toLp 2 (fun r : Fin d ↦ (projCoord d *ᵥ z) r)‖ ^ 2 /
      ((projCountMat d *ᵥ z) 0) ^ 2) •
      ((projCountMat d)ᵀ *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)))
/-- Explicit formula for `colGrad` in terms of `projCoord d` and `projCountMat d`. -/
theorem colGrad_def {d : ℕ} (z : Fin (d + 1) → ℝ) :
    colGrad z =
      -((2 / (projCountMat d *ᵥ z) 0) • ((projCoord d)ᵀ *ᵥ (projCoord d *ᵥ z)) -
        (‖WithLp.toLp 2 (fun r : Fin d ↦ (projCoord d *ᵥ z) r)‖ ^ 2 /
          ((projCountMat d *ᵥ z) 0) ^ 2) •
          ((projCountMat d)ᵀ *ᵥ fun _ : Fin 1 ↦ (1 : ℝ))) := rfl
@[simp, grind =] lemma colGrad_castSucc {d : ℕ} (z : Fin (d + 1) → ℝ) (r : Fin d) :
    colGrad z r.castSucc = -(2 * z r.castSucc / z (Fin.last d)) := by
  have hC : ((projCoord d)ᵀ *ᵥ (projCoord d *ᵥ z)) r.castSucc = z r.castSucc := by
    simp [Matrix.mulVec, dotProduct, projCoord, Fin.castSucc_inj]
  have hD : ((projCountMat d)ᵀ *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) r.castSucc = 0 := by
    simp [Matrix.mulVec, dotProduct, projCountMat, Fin.castSucc_ne_last]
  simp only [colGrad, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    projCountMat_mulVec_apply, hC, hD, mul_zero, sub_zero]; ring
@[simp, grind =] lemma colGrad_last {d : ℕ} (z : Fin (d + 1) → ℝ) :
    colGrad z (Fin.last d) = (∑ r : Fin d, (z r.castSucc) ^ 2) / (z (Fin.last d)) ^ 2 := by
  have hC : ((projCoord d)ᵀ *ᵥ (projCoord d *ᵥ z)) (Fin.last d) = 0 := by
    simp [Matrix.mulVec, dotProduct, projCoord, (Fin.castSucc_ne_last _).symm]
  have hD : ((projCountMat d)ᵀ *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) (Fin.last d) = 1 := by
    simp [Matrix.mulVec, dotProduct, projCountMat]
  simp only [colGrad, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    projCountMat_mulVec_apply, projCoord_mulVec_apply, hC, hD, mul_zero, mul_one, zero_sub, neg_neg]
  rw [EuclideanSpace.real_norm_sq_eq]

/-- Matrix of column gradients
$\mathcal{D}(Z) = (\nabla f(z_1)\; \cdots\; \nabla f(z_k))$ of `liftedObjective`. -/
noncomputable def localGradient {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    Matrix (Fin (d + 1)) (Fin k) ℝ := Matrix.of fun r j ↦ colGrad (zCol Z j) r
lemma localGradient_def {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    localGradient Z = Matrix.of fun r j ↦ colGrad (zCol Z j) r := rfl
@[simp, grind =] lemma localGradient_apply {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ)
    (s : Fin (d + 1)) (j : Fin k) : localGradient Z s j = colGrad (zCol Z j) s := rfl
/-- Top `d` rows of `localGradient Z` evaluate to `-(2 * Z r.castSucc j / Z (Fin.last d) j)`. -/
theorem localGradient_castSucc {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ)
    (r : Fin d) (j : Fin k) :
    localGradient Z r.castSucc j = -(2 * Z r.castSucc j / Z (Fin.last d) j) := by simp
/-- Bottom row `Fin.last d` of `localGradient Z` evaluates to
`(∑ r : Fin d, (Z r.castSucc j) ^ 2) / (Z (Fin.last d) j) ^ 2`. -/
theorem localGradient_last {d k : ℕ} (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) :
    localGradient Z (Fin.last d) j =
      (∑ r : Fin d, (Z r.castSucc j) ^ 2) / (Z (Fin.last d) j) ^ 2 := by simp

/-- `localGradient` is continuous on `{Z | ∀ j, 0 < countPart Z j}`. -/
theorem continuousOn_localGradient {d k : ℕ} :
    ContinuousOn (localGradient (d := d) (k := k))
      {Z : Matrix (Fin (d + 1)) (Fin k) ℝ | ∀ j, 0 < countPart Z j} := by
  change ContinuousOn (fun (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) (s : Fin (d + 1)) (j : Fin k) ↦
    localGradient Z s j) {Z | ∀ j, 0 < countPart Z j}
  refine continuousOn_pi.mpr fun s ↦ continuousOn_pi.mpr fun j ↦ Fin.lastCases ?_ ?_ s
  · have heq : (fun Z : Matrix (Fin (d + 1)) (Fin k) ℝ ↦ localGradient Z (Fin.last d) j) =
        fun Z ↦ (∑ r : Fin d, (Z r.castSucc j) ^ 2) / (Z (Fin.last d) j) ^ 2 := by ext Z; simp
    rw [heq]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun Z hZ ↦ ?_
    have hne : Z (Fin.last d) j ≠ 0 := by simpa using (hZ j).ne'
    exact pow_ne_zero 2 hne
  · intro r
    have heq : (fun Z : Matrix (Fin (d + 1)) (Fin k) ℝ ↦ localGradient Z r.castSucc j) =
        fun Z ↦ -(2 * Z r.castSucc j / Z (Fin.last d) j) := by ext Z; simp
    rw [heq]
    exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hZ ↦ by simpa using (hZ j).ne').neg

private def entryCLM {d k : ℕ} (s : Fin (d + 1)) (j : Fin k) :
    Matrix (Fin (d + 1)) (Fin k) ℝ →L[ℝ] ℝ where
  toLinearMap := { toFun := fun Z ↦ Z s j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  cont := continuous_id.matrix_elem s j
@[simp] private lemma entryCLM_apply {d k : ℕ} (s : Fin (d + 1)) (j : Fin k)
    (Z : Matrix (Fin (d + 1)) (Fin k) ℝ) : entryCLM s j Z = Z s j := rfl

/-- `liftedObjective X` has Fréchet derivative `frobInnerCLM (localGradient Z)` at every matrix
`Z` with `∀ j, 0 < countPart Z j`. -/
theorem hasFDerivAt_liftedObjective {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : ∀ j : Fin k, 0 < countPart Z j) :
    HasFDerivAt (liftedObjective X) (frobInnerCLM (localGradient Z)) Z := by
  have hentry (s : Fin (d + 1)) (j : Fin k) := (entryCLM s j).hasFDerivAt (x := Z)
  have hsq (r : Fin d) (j : Fin k) := (hentry r.castSucc j).fun_mul (hentry r.castSucc j)
  have hnum (j : Fin k) := (HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ hsq r j).fun_neg
  have hinv (j : Fin k) :=
    (hasFDerivAt_inv (x := Z (Fin.last d) j) (by simpa using (hZ j).ne')).comp Z
      (hentry (Fin.last d) j)
  have hsum :=
    (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hnum j).fun_mul (hinv j)).const_add
      (dataNormSqSum X)
  have hderiv :
      ∑ j : Fin k, ((-∑ r : Fin d, entryCLM r.castSucc j Z * entryCLM r.castSucc j Z) •
          ((ContinuousLinearMap.toSpanSingleton ℝ (-(Z (Fin.last d) j ^ 2)⁻¹)).comp
            (entryCLM (Fin.last d) j)) +
        (((fun x : ℝ ↦ x⁻¹) ∘ ⇑(entryCLM (Fin.last d) j)) Z) • (-∑ r : Fin d,
          (entryCLM r.castSucc j Z • entryCLM r.castSucc j +
            entryCLM r.castSucc j Z • entryCLM r.castSucc j))) =
      frobInnerCLM (localGradient Z) := by
    ext H
    rw [FunLike.coe_sum, Finset.sum_apply, frobInnerCLM_apply, frobInner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [add_apply, smul_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, entryCLM_apply,
      Function.comp_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp only [localGradient_apply, zCol_apply, colGrad_castSucc, colGrad_last]
    have hne : Z (Fin.last d) j ≠ 0 := by simpa using (hZ j).ne'
    have h1 : ∑ r : Fin d, -(2 * Z r.castSucc j / Z (Fin.last d) j) * H r.castSucc j =
        -(2 / Z (Fin.last d) j) * ∑ r : Fin d, Z r.castSucc j * H r.castSucc j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ r : Fin d, (Z r.castSucc j * H r.castSucc j + Z r.castSucc j * H r.castSucc j) =
        2 * ∑ r : Fin d, Z r.castSucc j * H r.castSucc j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : ∑ r : Fin d, Z r.castSucc j * Z r.castSucc j = ∑ r : Fin d, (Z r.castSucc j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    rw [h1, h2, h3]; field_simp [hne]; ring
  rw [← hderiv]
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W ↦ by
    simp [liftedObjective, colTerm_eq, sq, div_eq_mul_inv])

/-- Euler degree-$1$ homogeneity identity $\langle \mathcal{D}(Z), Z \rangle = F(Z) - c_0$ on
`{Z | ∀ j, 0 < countPart Z j}`. -/
theorem frobInner_localGradient_self {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : ∀ j : Fin k, 0 < countPart Z j) :
    frobInner (localGradient Z) Z = liftedObjective X Z - dataNormSqSum X := by
  rw [frobInner, Finset.sum_comm, liftedObjective, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_castSucc, colTerm_eq]
  simp only [localGradient_apply, zCol_apply, colGrad_castSucc, colGrad_last]
  have hne : Z (Fin.last d) j ≠ 0 := by simpa using (hZ j).ne'
  have hsum : ∑ r : Fin d, -(2 * Z r.castSucc j / Z (Fin.last d) j) * Z r.castSucc j =
      -(2 / Z (Fin.last d) j) * ∑ r : Fin d, (Z r.castSucc j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; field_simp [hne]; ring

/-- Exact Bregman divergence identity for `liftedObjective`: the gap between the first-order
linearization at `Z` and `liftedObjective X Z'` equals a weighted sum of squared Euclidean
distances between normalized cluster vectors. -/
theorem liftedObjective_bregman_eq {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z Z' : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hZ : ∀ j : Fin k, 0 < countPart Z j) (hZ' : ∀ j : Fin k, 0 < countPart Z' j) :
    liftedObjective X Z + frobInner (localGradient Z) (Z' - Z) - liftedObjective X Z' =
      ∑ j : Fin k, countPart Z' j *
        ‖(countPart Z' j)⁻¹ • coordPart Z' j - (countPart Z j)⁻¹ • coordPart Z j‖ ^ 2 := by
  rw [frobInner_sub_right, frobInner_localGradient_self X hZ]
  have hcancel : liftedObjective X Z +
      (frobInner (localGradient Z) Z' - (liftedObjective X Z - dataNormSqSum X)) -
      liftedObjective X Z' = frobInner (localGradient Z) Z' - ∑ j : Fin k, colTerm (zCol Z' j) := by
    rw [liftedObjective_def X Z']; ring
  rw [hcancel, frobInner, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : Z (Fin.last d) j ≠ 0 := by simpa using (hZ j).ne'
  have hc' : Z' (Fin.last d) j ≠ 0 := by simpa using (hZ' j).ne'
  rw [Fin.sum_univ_castSucc, colTerm_zCol_eq, norm_sub_sq_real]
  simp only [localGradient_apply, zCol_apply, colGrad_castSucc, colGrad_last, countPart_apply,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hnormZ : ‖coordPart Z j‖ ^ 2 = ∑ r : Fin d, (Z r.castSucc j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp
  have hinner :
      ⟪coordPart Z' j, coordPart Z j⟫ = ∑ r : Fin d, Z r.castSucc j * Z' r.castSucc j := by
    change ∑ r : Fin d, (coordPart Z j).ofLp r * (coordPart Z' j).ofLp r = _; simp
  have htop : ∑ r : Fin d, -(2 * Z r.castSucc j / Z (Fin.last d) j) * Z' r.castSucc j =
      -(2 / Z (Fin.last d) j) * ⟪coordPart Z' j, coordPart Z j⟫ := by
    rw [hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htop, ← hnormZ]; field_simp [hc, hc']; ring

/-- Global first-order concave overestimator inequality
$F(Z') \le F(Z) + \langle \mathcal{D}(Z), Z' - Z \rangle$ on `{Z | ∀ j, 0 < countPart Z j}`. -/
theorem liftedObjective_le_add_frobInner_localGradient {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z Z' : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hZ : ∀ j : Fin k, 0 < countPart Z j) (hZ' : ∀ j : Fin k, 0 < countPart Z' j) :
    liftedObjective X Z' ≤ liftedObjective X Z + frobInner (localGradient Z) (Z' - Z) :=
  sub_nonneg.mp <| (liftedObjective_bregman_eq X hZ hZ').symm ▸
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hZ' j).le (sq_nonneg _)

/-- Non-vacuity witness on `d = 1, n = 3, k = 2` (three distinct points `0, 1, 3` in `ℝ¹`): all
four $k$-means formulations and the projected lifted formulation are inhabited and simultaneously
solved by a binary assignment matrix. -/
theorem exists_nontrivial_kMeans_witness :
    ∃ (X : Matrix (Fin 1) (Fin 3) ℝ) (Γstar : Matrix (Fin 3) (Fin 2) ℝ),
      dataPoint X 0 ≠ dataPoint X 1 ∧ Γstar ∈ assignmentSet 3 2 ∧
      liftedData X * Γstar ∈ projectedFeasibleSet X 2 ∧
      IsMinOn (concaveAssignObj X) (relaxedAssignmentSet 3 2) Γstar ∧
      IsMinOn (kMeansCentroidObj (by decide : 1 ≤ 2) X) Set.univ (optimalCentroid X Γstar) ∧
      liftedObjective X (liftedData X * Γstar) = kMeansOptVal X 2 := by
  let X : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun _ i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3
  obtain ⟨Γstar, hΓstar, hmin_rel, -, -, hmin_cent, -, hopt⟩ :=
    exists_binary_min_kMeans_and_relaxed (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) X
  refine ⟨X, Γstar, fun heq ↦ ?_, hΓstar, ⟨Γstar, assignmentSet_subset_relaxed hΓstar, rfl⟩,
    hmin_rel, hmin_cent, by rw [liftedObjective_mul_eq, hopt]⟩
  have h01 : (dataPoint X 0).ofLp 0 = (dataPoint X 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) heq
  norm_num [X] at h01

end LiftedSpaceAndGradient

end Papers.arxiv_2402_13595
