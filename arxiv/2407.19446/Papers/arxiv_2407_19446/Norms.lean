module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v1), https://arxiv.org/abs/2407.19446v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SparsityNorm

/-!
# Matrix Norms and Comparisons (`arXiv:2407.19446v1`)

Frobenius, entrywise-infinity, row-$\ell_2$, and spectral norm comparisons, block-row bounds,
and orthonormal-column invariance utilities for Wang & Wei (`arXiv:2407.19446v1`).

## Main declarations

* `frobNorm`: unambiguous Frobenius norm with submultiplicativity, orthogonal invariance, and
  block-row Pythagorean identities.
* `maxAbsNorm`: entrywise-infinity norm with comparisons to `Matrix.maxRowEuclideanNorm` and
  `Matrix.spectralNorm`.
* `spectralNorm_one_le`, `spectralNorm_le_one_of_orthonormalCols`, `rowL2Norm_mul_le`,
  `maxRowEuclideanNorm_mul_le`, `maxRowEuclideanNorm_fromRows`,
  `spectralNorm_le_spectralNorm_fromRows_left`, `spectralNorm_le_spectralNorm_fromRows_right`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v1`):
* Section 1.2 (`Assumptions and Notations`) and Section 3 (`Proof Outline`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Matrix Norms and Comparisons -/

section MatrixNorms

/-- Unambiguous Frobenius norm $\lVert A\rVert_{\mathrm{F}}$ of a finite real matrix. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ‖A‖

theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = ‖A‖ := by rfl

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A := by
  rw [frobNorm_def]; exact norm_nonneg _

@[simp] lemma frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by
  rw [frobNorm_def, norm_zero]

@[simp] lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by
  rw [frobNorm_def, frobNorm_def, norm_neg]

@[simp] lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNorm_def, norm_smul, Real.norm_eq_abs]

@[simp] lemma frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_def, frobNorm_def]
  exact Matrix.frobenius_norm_transpose A

lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_def, frobNorm_def, frobNorm_def]; exact norm_add_le A B

lemma frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_def, frobNorm_def, frobNorm_def]; exact norm_sub_le A B

/-- Squared Frobenius norm equals the sum of squared entries. -/
theorem frobNorm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobNorm_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Squared Frobenius norm equals the sum of squared Euclidean row norms. -/
theorem frobNorm_sq_eq_sum_rowL2Norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNorm A ^ 2 = ∑ i : m, A.rowL2Norm i ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq]
  exact Finset.sum_congr rfl fun i _ ↦ (A.rowL2Norm_sq i).symm

/-- Every Euclidean row norm is bounded above by the Frobenius norm. -/
theorem rowL2Norm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    A.rowL2Norm i ≤ frobNorm A := by
  refine (sq_le_sq₀ (A.rowL2Norm_nonneg i) (frobNorm_nonneg A)).mp ?_
  rw [frobNorm_sq_eq_sum_rowL2Norm_sq]
  exact Finset.single_le_sum (f := fun r : m ↦ A.rowL2Norm r ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- The maximum Euclidean row norm is bounded above by the Frobenius norm. -/
theorem maxRowEuclideanNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : A.maxRowEuclideanNorm ≤ frobNorm A :=
  (A.maxRowEuclideanNorm_le_iff_rowL2Norm (frobNorm_nonneg A)).mpr fun i ↦
    rowL2Norm_le_frobNorm A i

/-- Spectral norm is at most the Frobenius norm. -/
theorem spectralNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.spectralNorm A ≤ frobNorm A := by
  rw [frobNorm_def]; exact Matrix.spectralNorm_le_frobenius_norm A

/-- Frobenius norm submultiplicativity: $\lVert A B\rVert_{\mathrm{F}} \le \lVert A\rVert_2
\lVert B\rVert_{\mathrm{F}}$. -/
theorem frobNorm_mul_le_spectralNorm_mul {m k p : Type*} [Fintype m] [Fintype k] [Fintype p]
    [DecidableEq k] (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    frobNorm (A * B) ≤ Matrix.spectralNorm A * frobNorm B := by
  rw [frobNorm_def, frobNorm_def]; exact Matrix.frobenius_norm_mul_le_spectralNorm_mul A B

/-- Frobenius norm submultiplicativity:
$\lVert A B\rVert_{\mathrm{F}} \le \lVert A\rVert_{\mathrm{F}} \lVert B\rVert_2$. -/
theorem frobNorm_mul_le_mul_spectralNorm {m k p : Type*} [Fintype m] [Fintype k] [Fintype p]
    [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    frobNorm (A * B) ≤ frobNorm A * Matrix.spectralNorm B := by
  rw [frobNorm_def, frobNorm_def]; exact Matrix.frobenius_norm_mul_le_mul_spectralNorm A B

/-- Spectral norm of the identity matrix is at most $1$. -/
theorem spectralNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix.spectralNorm (1 : Matrix n n ℝ) ≤ 1 := by
  rw [Matrix.spectralNorm_le_iff zero_le_one]
  intro x
  have hx : (1 : Matrix n n ℝ).toEuclideanLin x = x := by
    ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
  rw [hx, one_mul]

/-- Spectral norm of any matrix with orthonormal columns ($U^{\mathsf{T}} U = I$) is at most $1$. -/
theorem spectralNorm_le_one_of_orthonormalCols {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) :
    Matrix.spectralNorm U ≤ 1 := by
  rw [← sq_le_one_iff₀ (Matrix.spectralNorm_nonneg U), ← Matrix.spectralNorm_transpose_mul_self, hU]
  exact spectralNorm_one_le

/-- Right multiplication by a square orthogonal matrix preserves Frobenius norm. -/
theorem frobNorm_mul_orthogonal_right {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (A : Matrix m r ℝ) {G : Matrix r r ℝ} (hG : Gᵀ * G = 1) :
    frobNorm (A * G) = frobNorm A := by
  have hGt : G * Gᵀ = 1 := mul_eq_one_comm.mp hG
  refine le_antisymm ?_ ?_
  · have hnorm : Matrix.spectralNorm G ≤ 1 := spectralNorm_le_one_of_orthonormalCols hG
    exact (frobNorm_mul_le_mul_spectralNorm A G).trans
      (by simpa using mul_le_mul_of_nonneg_left hnorm (frobNorm_nonneg A))
  · have hnorm : Matrix.spectralNorm Gᵀ ≤ 1 :=
      spectralNorm_le_one_of_orthonormalCols (by simpa only [Matrix.transpose_transpose] using hGt)
    calc frobNorm A = frobNorm (A * G * Gᵀ) := by rw [Matrix.mul_assoc, hGt, Matrix.mul_one]
      _ ≤ frobNorm (A * G) * Matrix.spectralNorm Gᵀ := frobNorm_mul_le_mul_spectralNorm (A * G) Gᵀ
      _ ≤ frobNorm (A * G) * 1 := mul_le_mul_of_nonneg_left hnorm (frobNorm_nonneg (A * G))
      _ = frobNorm (A * G) := mul_one _

/-- Pythagorean identity for Frobenius norm of vertical block concatenation. -/
theorem frobNorm_fromRows_sq {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    frobNorm (Matrix.fromRows A B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq, Fintype.sum_sum_type]
  simp

theorem frobNorm_le_frobNorm_fromRows_left {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    frobNorm A ≤ frobNorm (Matrix.fromRows A B) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_fromRows_sq]; linarith [sq_nonneg (frobNorm B)]

theorem frobNorm_le_frobNorm_fromRows_right {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    frobNorm B ≤ frobNorm (Matrix.fromRows A B) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_fromRows_sq]; linarith [sq_nonneg (frobNorm A)]

/-- Entrywise $\ell_\infty$ norm $\lVert A\rVert_\infty = \max_{i,j} |A_{ij}|$. -/
noncomputable def maxAbsNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ↑(Finset.univ.sup fun p : m × n ↦ ‖A p.1 p.2‖₊)

theorem maxAbsNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    maxAbsNorm A = ↑(Finset.univ.sup fun p : m × n ↦ ‖A p.1 p.2‖₊) := by rfl

lemma maxAbsNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ maxAbsNorm A :=
  maxAbsNorm_def A ▸ NNReal.coe_nonneg _

lemma abs_apply_le_maxAbsNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ maxAbsNorm A := by
  rw [maxAbsNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : m × n ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j)))

lemma maxAbsNorm_le_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxAbsNorm A ≤ c ↔ ∀ i j, |A i j| ≤ c := by
  refine ⟨fun h i j ↦ (abs_apply_le_maxAbsNorm A i j).trans h, fun h ↦ ?_⟩
  rw [maxAbsNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  rintro ⟨i, j⟩ _
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]
  exact h i j

@[simp] lemma maxAbsNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    maxAbsNorm (0 : Matrix m n ℝ) = 0 :=
  le_antisymm ((maxAbsNorm_le_iff _ le_rfl).mpr fun _ _ ↦ by simp) (maxAbsNorm_nonneg _)

@[simp] lemma maxAbsNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    maxAbsNorm (-A) = maxAbsNorm A := by
  refine le_antisymm
    ((maxAbsNorm_le_iff _ (maxAbsNorm_nonneg A)).mpr fun i j ↦ by
      simpa using abs_apply_le_maxAbsNorm A i j)
    ((maxAbsNorm_le_iff _ (maxAbsNorm_nonneg (-A))).mpr fun i j ↦ by
      simpa only [Matrix.neg_apply, abs_neg] using abs_apply_le_maxAbsNorm (-A) i j)

@[simp] lemma maxAbsNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A : Matrix m n ℝ) : maxAbsNorm (c • A) = |c| * maxAbsNorm A := by
  refine le_antisymm
    ((maxAbsNorm_le_iff _ (mul_nonneg (abs_nonneg c) (maxAbsNorm_nonneg A))).mpr fun i j ↦ ?_) ?_
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_maxAbsNorm A i j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hinv : maxAbsNorm A ≤ |c|⁻¹ * maxAbsNorm (c • A) :=
        (maxAbsNorm_le_iff _ (mul_nonneg (inv_nonneg.mpr (abs_nonneg c))
          (maxAbsNorm_nonneg _))).mpr fun i j ↦ by
          have h := abs_apply_le_maxAbsNorm (c • A) i j
          rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at h
          exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mpr (by simpa [mul_comm] using h)
      exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

@[simp] lemma maxAbsNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    maxAbsNorm Aᵀ = maxAbsNorm A := by
  refine le_antisymm
    ((maxAbsNorm_le_iff _ (maxAbsNorm_nonneg A)).mpr fun j i ↦ abs_apply_le_maxAbsNorm A i j)
    ((maxAbsNorm_le_iff _ (maxAbsNorm_nonneg Aᵀ)).mpr fun i j ↦ abs_apply_le_maxAbsNorm Aᵀ j i)

lemma maxAbsNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    maxAbsNorm (A + B) ≤ maxAbsNorm A + maxAbsNorm B :=
  (maxAbsNorm_le_iff _ (add_nonneg (maxAbsNorm_nonneg A) (maxAbsNorm_nonneg B))).mpr fun i j ↦
    (abs_add_le (A i j) (B i j)).trans
      (add_le_add (abs_apply_le_maxAbsNorm A i j) (abs_apply_le_maxAbsNorm B i j))

lemma maxAbsNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    maxAbsNorm (A - B) ≤ maxAbsNorm A + maxAbsNorm B := by
  rw [sub_eq_add_neg]; exact (maxAbsNorm_add_le A (-B)).trans_eq (by rw [maxAbsNorm_neg])

/-- Entrywise max norm is bounded by maximum Euclidean row norm. -/
theorem maxAbsNorm_le_maxRowEuclideanNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : maxAbsNorm A ≤ A.maxRowEuclideanNorm :=
  (maxAbsNorm_le_iff A A.maxRowEuclideanNorm_nonneg).mpr fun i j ↦
    (A.abs_entry_le_rowL2Norm i j).trans (A.rowL2Norm_le_maxRowEuclideanNorm i)

/-- Maximum Euclidean row norm is bounded by $\sqrt{|n|}\lVert A\rVert_\infty$. -/
theorem maxRowEuclideanNorm_le_sqrt_card_mul_maxAbsNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    A.maxRowEuclideanNorm ≤ Real.sqrt (Fintype.card n : ℝ) * maxAbsNorm A := by
  have hbound_nn : 0 ≤ Real.sqrt (Fintype.card n : ℝ) * maxAbsNorm A :=
    mul_nonneg (Real.sqrt_nonneg _) (maxAbsNorm_nonneg A)
  rw [A.maxRowEuclideanNorm_le_iff_rowL2Norm hbound_nn]
  intro i
  refine (sq_le_sq₀ (A.rowL2Norm_nonneg i) hbound_nn).mp ?_
  rw [A.rowL2Norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ j : n, A i j ^ 2 ≤ ∑ _j : n, maxAbsNorm A ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_maxAbsNorm A i j) 2
    _ = (Fintype.card n : ℝ) * maxAbsNorm A ^ 2 := by simp

/-- Every matrix entry magnitude is bounded by the spectral norm. -/
theorem abs_apply_le_spectralNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ Matrix.spectralNorm A := by
  let e : EuclideanSpace ℝ n := EuclideanSpace.single j 1
  calc |A i j| = ‖(A.toEuclideanLin e).ofLp i‖ := by
        simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs]
    _ ≤ ‖A.toEuclideanLin e‖ := PiLp.norm_apply_le (A.toEuclideanLin e) i
    _ ≤ Matrix.spectralNorm A * ‖e‖ := Matrix.norm_toEuclideanLin_le_spectralNorm A e
    _ = Matrix.spectralNorm A := by simp [e]

/-- Entrywise max norm is bounded by the spectral norm. -/
theorem maxAbsNorm_le_spectralNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : maxAbsNorm A ≤ Matrix.spectralNorm A :=
  (maxAbsNorm_le_iff A (Matrix.spectralNorm_nonneg A)).mpr (abs_apply_le_spectralNorm A)

/-- Entrywise max norm of $A B^{\mathsf{T}}$ is at most
$\lVert A\rVert_{2,\infty}\lVert B\rVert_{2,\infty}$. -/
theorem maxAbsNorm_mul_transpose_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix n r ℝ) :
    maxAbsNorm (A * Bᵀ) ≤ A.maxRowEuclideanNorm * B.maxRowEuclideanNorm := by
  refine (maxAbsNorm_le_iff _
    (mul_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)).mpr fun i j ↦ ?_
  rw [Matrix.mul_apply]
  have hsq : (∑ k : r, A i k * Bᵀ k j) ^ 2 ≤ A.rowL2Norm i ^ 2 * B.rowL2Norm j ^ 2 := by
    rw [A.rowL2Norm_sq, B.rowL2Norm_sq]
    simpa [Matrix.transpose_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset r) (fun k ↦ A i k) (fun k ↦ B j k)
  refine (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)).mp ?_
  rw [sq_abs, mul_pow]
  exact hsq.trans (mul_le_mul (pow_le_pow_left₀ (A.rowL2Norm_nonneg _)
    (A.rowL2Norm_le_maxRowEuclideanNorm i) 2) (pow_le_pow_left₀ (B.rowL2Norm_nonneg _)
    (B.rowL2Norm_le_maxRowEuclideanNorm j) 2) (sq_nonneg _) (sq_nonneg _))

/-- Row Euclidean norm under right multiplication: $\lVert (A B)_{i,:}\rVert_2 \le
\lVert A_{i,:}\rVert_2 \lVert B\rVert_2$. -/
theorem rowL2Norm_mul_le {m k p : Type*} [Fintype k] [Fintype p]
    [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) (i : m) :
    (A * B).rowL2Norm i ≤ A.rowL2Norm i * Matrix.spectralNorm B := by
  classical
  refine (sq_le_sq₀ (rowL2Norm_nonneg _ _)
    (mul_nonneg (A.rowL2Norm_nonneg i) (Matrix.spectralNorm_nonneg B))).mp ?_
  rw [mul_pow, (A * B).rowL2Norm_sq]
  let x : EuclideanSpace ℝ k := WithLp.toLp 2 (A i)
  have hvec : ‖Bᵀ.toEuclideanLin x‖ ^ 2 = ∑ j : p, (A * B) i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    change (∑ l : k, B l j * A i l) ^ 2 = (∑ l : k, A i l * B l j) ^ 2
    simp_rw [mul_comm (B _ j) (A i _)]
  rw [← hvec]
  have hlin := Matrix.norm_toEuclideanLin_le_spectralNorm Bᵀ x
  rw [Matrix.spectralNorm_transpose] at hlin
  have hnorm : ‖x‖ = A.rowL2Norm i := (A.rowL2Norm_eq_norm_toLp i).symm
  rw [hnorm] at hlin
  exact (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans_eq (by ring)

/-- Maximum Euclidean row norm under right multiplication: $\lVert A B\rVert_{2,\infty} \le
\lVert A\rVert_{2,\infty} \lVert B\rVert_2$. -/
theorem maxRowEuclideanNorm_mul_le {m k p : Type*} [Fintype m] [Fintype k] [Fintype p]
    [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    (A * B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm * Matrix.spectralNorm B := by
  rw [(A * B).maxRowEuclideanNorm_le_iff_rowL2Norm
    (mul_nonneg A.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg B))]
  intro i
  exact (rowL2Norm_mul_le A B i).trans
    (mul_le_mul_of_nonneg_right (A.rowL2Norm_le_maxRowEuclideanNorm i)
      (Matrix.spectralNorm_nonneg B))

lemma maxRowEuclideanNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  rw [(A + B).maxRowEuclideanNorm_le_iff_rowL2Norm
    (add_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)]
  intro i
  exact (A.rowL2Norm_add_le B i).trans
    (add_le_add (A.rowL2Norm_le_maxRowEuclideanNorm i) (B.rowL2Norm_le_maxRowEuclideanNorm i))

lemma maxRowEuclideanNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).maxRowEuclideanNorm = A.maxRowEuclideanNorm := by
  refine le_antisymm
    (((-A).maxRowEuclideanNorm_le_iff_rowL2Norm A.maxRowEuclideanNorm_nonneg).mpr fun i ↦ by
      simpa using A.rowL2Norm_le_maxRowEuclideanNorm i)
    ((A.maxRowEuclideanNorm_le_iff_rowL2Norm (-A).maxRowEuclideanNorm_nonneg).mpr fun i ↦ by
      simpa only [rowL2Norm_neg] using (-A).rowL2Norm_le_maxRowEuclideanNorm i)

lemma maxRowEuclideanNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A - B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  rw [sub_eq_add_neg]
  exact (maxRowEuclideanNorm_add_le A (-B)).trans_eq (by rw [maxRowEuclideanNorm_neg])

lemma maxRowEuclideanNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A : Matrix m n ℝ) : (c • A).maxRowEuclideanNorm = |c| * A.maxRowEuclideanNorm := by
  refine le_antisymm
    (((c • A).maxRowEuclideanNorm_le_iff_rowL2Norm
      (mul_nonneg (abs_nonneg c) A.maxRowEuclideanNorm_nonneg)).mpr fun i ↦ by
      rw [rowL2Norm_smul]
      exact mul_le_mul_of_nonneg_left (A.rowL2Norm_le_maxRowEuclideanNorm i) (abs_nonneg c))
    ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hinv : A.maxRowEuclideanNorm ≤ |c|⁻¹ * (c • A).maxRowEuclideanNorm := by
      rw [A.maxRowEuclideanNorm_le_iff_rowL2Norm
        (mul_nonneg (inv_nonneg.mpr (abs_nonneg c)) (c • A).maxRowEuclideanNorm_nonneg)]
      intro i
      have h := (c • A).rowL2Norm_le_maxRowEuclideanNorm i
      rw [rowL2Norm_smul] at h
      exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mpr h
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

/-- Vertical block concatenation has maximum row norm equal to the maximum of the two blocks. -/
theorem maxRowEuclideanNorm_fromRows {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    (Matrix.fromRows A B).maxRowEuclideanNorm =
      max A.maxRowEuclideanNorm B.maxRowEuclideanNorm := by
  have hrowL (i : m₁) : (Matrix.fromRows A B).rowL2Norm (Sum.inl i) = A.rowL2Norm i := by
    simp [Matrix.rowL2Norm_def]
  have hrowR (i : m₂) : (Matrix.fromRows A B).rowL2Norm (Sum.inr i) = B.rowL2Norm i := by
    simp [Matrix.rowL2Norm_def]
  refine le_antisymm ?_ ?_
  · rw [(Matrix.fromRows A B).maxRowEuclideanNorm_le_iff_rowL2Norm
      (le_max_of_le_left A.maxRowEuclideanNorm_nonneg)]
    rintro (i | i)
    · rw [hrowL]; exact (A.rowL2Norm_le_maxRowEuclideanNorm i).trans (le_max_left _ _)
    · rw [hrowR]; exact (B.rowL2Norm_le_maxRowEuclideanNorm i).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [A.maxRowEuclideanNorm_le_iff_rowL2Norm (Matrix.fromRows A B).maxRowEuclideanNorm_nonneg]
      intro i; rw [← hrowL]
      exact (Matrix.fromRows A B).rowL2Norm_le_maxRowEuclideanNorm (Sum.inl i)
    · rw [B.maxRowEuclideanNorm_le_iff_rowL2Norm (Matrix.fromRows A B).maxRowEuclideanNorm_nonneg]
      intro i; rw [← hrowR]
      exact (Matrix.fromRows A B).rowL2Norm_le_maxRowEuclideanNorm (Sum.inr i)

/-- Spectral norm of top block is at most spectral norm of vertical concatenation. -/
theorem spectralNorm_le_spectralNorm_fromRows_left {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n] [DecidableEq n] (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    Matrix.spectralNorm A ≤ Matrix.spectralNorm (Matrix.fromRows A B) := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
  intro x
  have hle : ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖(Matrix.fromRows A B).toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ j : m₂, ‖((Matrix.fromRows A B).toEuclideanLin x) (Sum.inr j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have heq : ∑ i : m₁, ‖(A.toEuclideanLin x) i‖ ^ 2 =
        ∑ i : m₁, ‖((Matrix.fromRows A B).toEuclideanLin x) (Sum.inl i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖∑ j : n, A i j * x j‖ ^ 2 = ‖∑ j : n, (Matrix.fromRows A B) (Sum.inl i) j * x j‖ ^ 2
      simp
    linarith
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle).trans
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ x)

/-- Spectral norm of bottom block is at most spectral norm of vertical concatenation. -/
theorem spectralNorm_le_spectralNorm_fromRows_right {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n] [DecidableEq n] (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    Matrix.spectralNorm B ≤ Matrix.spectralNorm (Matrix.fromRows A B) := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
  intro x
  have hle : ‖B.toEuclideanLin x‖ ^ 2 ≤ ‖(Matrix.fromRows A B).toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ i : m₁, ‖((Matrix.fromRows A B).toEuclideanLin x) (Sum.inl i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have heq : ∑ j : m₂, ‖(B.toEuclideanLin x) j‖ ^ 2 =
        ∑ j : m₂, ‖((Matrix.fromRows A B).toEuclideanLin x) (Sum.inr j)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖∑ k : n, B j k * x k‖ ^ 2 = ‖∑ k : n, (Matrix.fromRows A B) (Sum.inr j) k * x k‖ ^ 2
      simp
    linarith
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle).trans
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ x)

end MatrixNorms

end Papers.arxiv_2407_19446
