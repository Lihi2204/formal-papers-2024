module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixVolume
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions, Norm Bridges, and Rank-Revealer Criterion (`arXiv:2405.04330`)

Formalizes the foundational definitions and Section 1 results from Anil Damle, Silke Glas,
Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- Euclidean spectral norm (`l2OpNorm`) and Frobenius norm (`frobNorm`) bridges to
  `Matrix.matrixSingularValue`, `Matrix.entryMaxNorm`, and `Matrix.Norms.{L2Operator,Frobenius}`.
- Index partition embeddings (`headEmb`, `tailEmb`, `splitEquiv`), block concatenations
  (`joinCols`, `mergeCols`, `mergeRows`, `packBlocks`), and permutation matrix extensions.
- Rank-revealing low-rank approximation (`IsRankRevealerApprox`, eqs. `eq:GoodLeadingSV`–
  `eq:GoodTrailingSV`), Eckart–Young trivial trailing lower bound, and optimality of the
  truncated SVD `Matrix.truncatedSVD` with `μ = 1` (`§1.2.1`).

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. Matrix Norm Bridges (`l2OpNorm`, `frobNorm`, `Matrix.entryMaxNorm`) -/

section NormBridges

/-- The Euclidean spectral operator norm `‖A‖₂` of a real `m × n` matrix, defined via
`‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖`. -/
@[expose]
noncomputable def l2OpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

theorem l2OpNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ :=
  rfl

theorem l2OpNorm_eq_l2_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm A = (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  rfl

@[simp, grind =]
theorem l2OpNorm_zero {m n : ℕ} : l2OpNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [l2OpNorm]

theorem l2OpNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ l2OpNorm A :=
  norm_nonneg _

theorem l2OpNorm_eq_matrixSingularValue_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm A = Matrix.matrixSingularValue A 0 := by
  rw [l2OpNorm_def, Matrix.matrixSingularValue_zero_eq_l2_opNorm]

@[simp, grind =]
theorem l2OpNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm Aᵀ = l2OpNorm A := by
  rw [l2OpNorm_eq_matrixSingularValue_zero, Matrix.matrixSingularValue_transpose,
    ← l2OpNorm_eq_matrixSingularValue_zero]

theorem l2OpNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : l2OpNorm (-A) = l2OpNorm A := by
  rw [l2OpNorm_def, l2OpNorm_def]
  have h : (Matrix.toEuclideanLin (-A)).toContinuousLinearMap =
      -(Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext x i; simp
  rw [h, norm_neg]

theorem l2OpNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm (A + B) ≤ l2OpNorm A + l2OpNorm B := by
  rw [l2OpNorm_eq_l2_opNorm, l2OpNorm_eq_l2_opNorm, l2OpNorm_eq_l2_opNorm]
  open scoped Matrix.Norms.L2Operator in
  exact norm_add_le A B

theorem l2OpNorm_mul_le {m r n : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) : l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  rw [l2OpNorm_eq_l2_opNorm, l2OpNorm_eq_l2_opNorm, l2OpNorm_eq_l2_opNorm]
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mul A B

theorem l2OpNorm_orthogonal_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm (U * A) = l2OpNorm A := by
  rw [l2OpNorm_eq_matrixSingularValue_zero, Matrix.matrixSingularValue_orthogonal_mul hU,
    ← l2OpNorm_eq_matrixSingularValue_zero]

theorem l2OpNorm_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    l2OpNorm (A * V) = l2OpNorm A := by
  rw [l2OpNorm_eq_matrixSingularValue_zero, Matrix.matrixSingularValue_mul_orthogonal A hV,
    ← l2OpNorm_eq_matrixSingularValue_zero]

theorem l2OpNorm_submatrix_le {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : Fin p → Fin m} {g : Fin q → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    l2OpNorm (A.submatrix f g) ≤ l2OpNorm A := by
  rw [l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_eq_matrixSingularValue_zero]
  exact Matrix.matrixSingularValue_submatrix_le A hf hg 0

theorem l2OpNorm_one_le {n : ℕ} : l2OpNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  rw [l2OpNorm_eq_l2_opNorm]
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_one_le

theorem l2OpNorm_one {n : ℕ} [NeZero n] : l2OpNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [l2OpNorm_eq_l2_opNorm]
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_one

theorem entryMaxNorm_le_l2OpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.entryMaxNorm A ≤ l2OpNorm A :=
  Matrix.entryMaxNorm_le_l2OpNorm A

theorem l2OpNorm_le_sqrt_mul_entryMaxNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm A ≤ Real.sqrt ((m : ℝ) * n) * Matrix.entryMaxNorm A := by
  simpa only [l2OpNorm_def, Fintype.card_fin] using Matrix.l2OpNorm_le_sqrt_mul_entryMaxNorm A

/-- The Frobenius norm `‖A‖_F = √(∑ i j, A i j ^ 2)` of a real `m × n` matrix. -/
@[expose]
noncomputable def frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2)

theorem frobNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) :=
  rfl

theorem frobNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [frobNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem frobNorm_eq_frobenius_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm A = (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_eq_sq₀ (frobNorm_nonneg A) (norm_nonneg A)).mp ?_
  rw [frobNorm_sq, norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

theorem l2OpNorm_le_frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm A ≤ frobNorm A := by
  rw [frobNorm_eq_frobenius_norm, l2OpNorm_def]
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.opNorm_toEuclideanLin_le_frobenius_norm A

theorem frobNorm_le_sqrt_mul_entryMaxNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm A ≤ Real.sqrt ((m : ℝ) * n) * Matrix.entryMaxNorm A := by
  rw [frobNorm_def]
  have hle : ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 ≤ (m : ℝ) * n * Matrix.entryMaxNorm A ^ 2 := by
    simpa only [Fintype.card_fin] using Matrix.frobenius_norm_sq_le_card_mul_entryMaxNorm_sq A
  refine (Real.sqrt_le_sqrt hle).trans ?_
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)),
    Real.sqrt_sq (Matrix.entryMaxNorm_nonneg A)]

theorem frobNorm_mul_le {m r n : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) : frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))).mp ?_
  rw [mul_pow, frobNorm_sq, frobNorm_sq, frobNorm_sq]
  have h1 : ∑ i : Fin m, ∑ j : Fin n, (A * B) i j ^ 2 ≤
      ∑ i : Fin m, ∑ j : Fin n, (∑ t : Fin r, A i t ^ 2) * (∑ t : Fin r, B t j ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t ↦ A i t) (fun t ↦ B t j)
  refine h1.trans_eq ?_
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

theorem l2OpNorm_isUnitaryCols_mul {m r n : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsUnitaryCols) (A : Matrix (Fin r) (Fin n) ℝ) :
    l2OpNorm (Q * A) = l2OpNorm A := by
  have hQ' : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  rw [l2OpNorm_eq_l2_opNorm, l2OpNorm_eq_l2_opNorm]
  open scoped Matrix.Norms.L2Operator in
  have h1 : ‖Q * A‖ * ‖Q * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (Q * A),
      ← Matrix.l2_opNorm_conjTranspose_mul_self A]
    have hgr : (Q * A)ᴴ * (Q * A) = Aᴴ * A := by
      calc (Q * A)ᴴ * (Q * A)
          = Aᵀ * (Qᵀ * Q) * A := by
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
              Matrix.mul_assoc]
        _ = Aᴴ * A := by
            rw [hQ', Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hgr]
  nlinarith [norm_nonneg (Q * A), norm_nonneg A]

theorem matrixSingularValue_isUnitaryCols_mul {m r n : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsUnitaryCols) (A : Matrix (Fin r) (Fin n) ℝ) (i : ℕ) :
    Matrix.matrixSingularValue (Q * A) i = Matrix.matrixSingularValue A i := by
  have hQ' : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hgr : (Q * A)ᵀ * (Q * A) = Aᵀ * A := by
    calc (Q * A)ᵀ * (Q * A)
        = Aᵀ * (Qᵀ * Q) * A := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * A := by rw [hQ', Matrix.mul_one]
  have hsq : Matrix.matrixSingularValue (Q * A) i ^ 2 = Matrix.matrixSingularValue A i ^ 2 := by
    rw [← Matrix.matrixSingularValue_transpose_mul_self (Q * A) i,
      ← Matrix.matrixSingularValue_transpose_mul_self A i, hgr]
  exact (sq_eq_sq₀ (Matrix.matrixSingularValue_nonneg _ _)
    (Matrix.matrixSingularValue_nonneg _ _)).mp hsq

end NormBridges

/-! ### 2. Index Partitioning, Permutation Matrices, and Block Packing -/

section PermAndSplit

/-- Permutation matrices over `ℝ` belong to `Matrix.orthogonalGroup`. -/
theorem permMatrix_mem_orthogonalGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Left and right multiplication by permutation matrices extracts reindexed submatrices:
`(P₁ * A * P₂) i j = A (σ₁ i) (σ₂.symm j)`. -/
theorem permMatrix_mul_mul_permMatrix_apply {m n : ℕ} (σ₁ : Equiv.Perm (Fin m))
    (σ₂ : Equiv.Perm (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (σ₁.permMatrix ℝ * A * σ₂.permMatrix ℝ) i j = A (σ₁ i) (σ₂.symm j) := by
  have hleft : ∀ a b, (σ₁.permMatrix ℝ * A) a b = A (σ₁ a) b := fun a b ↦ by
    change (σ₁.permMatrix ℝ *ᵥ fun r ↦ A r b) a = A (σ₁ a) b
    rw [Matrix.permMatrix_mulVec]; rfl
  change ((σ₁.permMatrix ℝ * A) i ᵥ* σ₂.permMatrix ℝ) j = A (σ₁ i) (σ₂.symm j)
  have hrow : (σ₁.permMatrix ℝ * A) i = fun x ↦ A (σ₁ i) x := funext (hleft i)
  rw [hrow, Matrix.vecMul_permMatrix]; rfl

private lemma permMatrix_inv_mul_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ = 1 := by
  rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permMatrix_mul_inv_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ * σ⁻¹.permMatrix ℝ = 1 := by
  rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Embedding of `Fin k` as the leading `k` indices of `Fin m` for `hk : k ≤ m`. -/
@[expose]
def headEmb {k m : ℕ} (hk : k ≤ m) : Fin k ↪ Fin m where
  toFun i := Fin.castLE hk i
  inj' := Fin.castLE_injective hk

@[simp, grind =]
theorem headEmb_apply {k m : ℕ} (hk : k ≤ m) (i : Fin k) : headEmb hk i = Fin.castLE hk i :=
  rfl

/-- Embedding of `Fin (m - k)` as the trailing `m - k` indices of `Fin m` for `hk : k ≤ m`. -/
@[expose]
def tailEmb {k m : ℕ} (hk : k ≤ m) : Fin (m - k) ↪ Fin m where
  toFun j := ⟨k + j.1, by omega⟩
  inj' a b hab := Fin.ext (by simp only [Fin.mk.injEq] at hab; omega)

@[simp, grind =]
theorem tailEmb_apply {k m : ℕ} (hk : k ≤ m) (j : Fin (m - k)) :
    (tailEmb hk j : ℕ) = k + j.1 :=
  rfl

/-- Equivalence partitioning `Fin m` into leading `Fin k` and trailing `Fin (m - k)` indices. -/
@[expose]
def splitEquiv {k m : ℕ} (hk : k ≤ m) : Fin m ≃ Fin k ⊕ Fin (m - k) :=
  (finCongr (Nat.add_sub_of_le hk).symm).trans finSumFinEquiv.symm

@[simp, grind =]
theorem splitEquiv_symm_inl {k m : ℕ} (hk : k ≤ m) (i : Fin k) :
    (splitEquiv hk).symm (Sum.inl i) = headEmb hk i := by
  ext; simp [splitEquiv]

@[simp, grind =]
theorem splitEquiv_symm_inr {k m : ℕ} (hk : k ≤ m) (j : Fin (m - k)) :
    (splitEquiv hk).symm (Sum.inr j) = tailEmb hk j := by
  ext; simp [splitEquiv]

/-- Horizontal block concatenation `[X | Y]` of matrices with `k₁` and `k₂` columns on `Fin m`. -/
@[expose]
def joinCols {m k₁ k₂ : ℕ} (X : Matrix (Fin m) (Fin k₁) ℝ) (Y : Matrix (Fin m) (Fin k₂) ℝ) :
    Matrix (Fin m) (Fin k₁ ⊕ Fin k₂) ℝ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl j₁ => X i j₁
    | Sum.inr j₂ => Y i j₂

@[simp, grind =]
theorem joinCols_apply_inl {m k₁ k₂ : ℕ} (X : Matrix (Fin m) (Fin k₁) ℝ)
    (Y : Matrix (Fin m) (Fin k₂) ℝ) (i : Fin m) (j : Fin k₁) :
    joinCols X Y i (Sum.inl j) = X i j :=
  rfl

@[simp, grind =]
theorem joinCols_apply_inr {m k₁ k₂ : ℕ} (X : Matrix (Fin m) (Fin k₁) ℝ)
    (Y : Matrix (Fin m) (Fin k₂) ℝ) (i : Fin m) (j : Fin k₂) :
    joinCols X Y i (Sum.inr j) = Y i j :=
  rfl

/-- Horizontal concatenation `[X | Y]` packed back into `Matrix (Fin m) (Fin n) ℝ` along
`hk : k ≤ n`. -/
@[expose]
def mergeCols {m k n : ℕ} (hk : k ≤ n) (X : Matrix (Fin m) (Fin k) ℝ)
    (Y : Matrix (Fin m) (Fin (n - k)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (joinCols X Y).submatrix id (splitEquiv hk)

theorem mergeCols_def {m k n : ℕ} (hk : k ≤ n) (X : Matrix (Fin m) (Fin k) ℝ)
    (Y : Matrix (Fin m) (Fin (n - k)) ℝ) :
    mergeCols hk X Y = (joinCols X Y).submatrix id (splitEquiv hk) :=
  rfl

@[simp, grind =]
theorem mergeCols_submatrix_headEmb {m k n : ℕ} (hk : k ≤ n) (X : Matrix (Fin m) (Fin k) ℝ)
    (Y : Matrix (Fin m) (Fin (n - k)) ℝ) :
    (mergeCols hk X Y).submatrix id (headEmb hk) = X := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq, mergeCols_def, Matrix.submatrix_apply, id_eq,
    ← splitEquiv_symm_inl hk, Equiv.apply_symm_apply, joinCols_apply_inl]

@[simp, grind =]
theorem mergeCols_submatrix_tailEmb {m k n : ℕ} (hk : k ≤ n) (X : Matrix (Fin m) (Fin k) ℝ)
    (Y : Matrix (Fin m) (Fin (n - k)) ℝ) :
    (mergeCols hk X Y).submatrix id (tailEmb hk) = Y := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq, mergeCols_def, Matrix.submatrix_apply, id_eq,
    ← splitEquiv_symm_inr hk, Equiv.apply_symm_apply, joinCols_apply_inr]

/-- Vertical block concatenation `[X; Y]` packed into `Matrix (Fin m) (Fin n) ℝ` along
`hk : k ≤ m`. -/
@[expose]
def mergeRows {m n k : ℕ} (hk : k ≤ m) (X : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin (m - k)) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (mergeCols hk Xᵀ Yᵀ)ᵀ

theorem mergeRows_def {m n k : ℕ} (hk : k ≤ m) (X : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin (m - k)) (Fin n) ℝ) :
    mergeRows hk X Y = (mergeCols hk Xᵀ Yᵀ)ᵀ :=
  rfl

@[simp, grind =]
theorem mergeRows_submatrix_headEmb {m n k : ℕ} (hk : k ≤ m) (X : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin (m - k)) (Fin n) ℝ) :
    (mergeRows hk X Y).submatrix (headEmb hk) id = X := by
  rw [mergeRows, ← Matrix.transpose_submatrix, mergeCols_submatrix_headEmb,
    Matrix.transpose_transpose]

@[simp, grind =]
theorem mergeRows_submatrix_tailEmb {m n k : ℕ} (hk : k ≤ m) (X : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin (m - k)) (Fin n) ℝ) :
    (mergeRows hk X Y).submatrix (tailEmb hk) id = Y := by
  rw [mergeRows, ← Matrix.transpose_submatrix, mergeCols_submatrix_tailEmb,
    Matrix.transpose_transpose]

/-- Block packing of `fromBlocks A11 A12 A21 A22` into `Matrix (Fin m) (Fin n) ℝ` along
`hm : k ≤ m` and `hn : k ≤ n`. -/
@[expose]
def packBlocks {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.fromBlocks A11 A12 A21 A22).submatrix (splitEquiv hm) (splitEquiv hn)

theorem packBlocks_def {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    packBlocks hm hn A11 A12 A21 A22 =
      (Matrix.fromBlocks A11 A12 A21 A22).submatrix (splitEquiv hm) (splitEquiv hn) :=
  rfl

theorem packBlocks_submatrix_splitEquiv {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    (packBlocks hm hn A11 A12 A21 A22).submatrix (splitEquiv hm).symm (splitEquiv hn).symm =
      Matrix.fromBlocks A11 A12 A21 A22 := by
  ext i j; simp [packBlocks]

@[simp, grind =]
theorem packBlocks_submatrix_head_head {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    (packBlocks hm hn A11 A12 A21 A22).submatrix (headEmb hm) (headEmb hn) = A11 := by
  ext i j
  rw [Matrix.submatrix_apply, packBlocks_def, Matrix.submatrix_apply,
    ← splitEquiv_symm_inl hm, Equiv.apply_symm_apply,
    ← splitEquiv_symm_inl hn, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₁₁]

@[simp, grind =]
theorem packBlocks_submatrix_head_tail {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    (packBlocks hm hn A11 A12 A21 A22).submatrix (headEmb hm) (tailEmb hn) = A12 := by
  ext i j
  rw [Matrix.submatrix_apply, packBlocks_def, Matrix.submatrix_apply,
    ← splitEquiv_symm_inl hm, Equiv.apply_symm_apply,
    ← splitEquiv_symm_inr hn, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₁₂]

@[simp, grind =]
theorem packBlocks_submatrix_tail_head {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    (packBlocks hm hn A11 A12 A21 A22).submatrix (tailEmb hm) (headEmb hn) = A21 := by
  ext i j
  rw [Matrix.submatrix_apply, packBlocks_def, Matrix.submatrix_apply,
    ← splitEquiv_symm_inr hm, Equiv.apply_symm_apply,
    ← splitEquiv_symm_inl hn, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₁]

@[simp, grind =]
theorem packBlocks_submatrix_tail_tail {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    (packBlocks hm hn A11 A12 A21 A22).submatrix (tailEmb hm) (tailEmb hn) = A22 := by
  ext i j
  rw [Matrix.submatrix_apply, packBlocks_def, Matrix.submatrix_apply,
    ← splitEquiv_symm_inr hm, Equiv.apply_symm_apply,
    ← splitEquiv_symm_inr hn, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂]

theorem packBlocks_mul_packBlocks {m r n k : ℕ} (hm : k ≤ m) (hr : k ≤ r) (hn : k ≤ n)
    (A11 : Matrix (Fin k) (Fin k) ℝ) (A12 : Matrix (Fin k) (Fin (r - k)) ℝ)
    (A21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 : Matrix (Fin (m - k)) (Fin (r - k)) ℝ)
    (B11 : Matrix (Fin k) (Fin k) ℝ) (B12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (B21 : Matrix (Fin (r - k)) (Fin k) ℝ) (B22 : Matrix (Fin (r - k)) (Fin (n - k)) ℝ) :
    packBlocks hm hr A11 A12 A21 A22 * packBlocks hr hn B11 B12 B21 B22 =
      packBlocks hm hn (A11 * B11 + A12 * B21) (A11 * B12 + A12 * B22)
        (A21 * B11 + A22 * B21) (A21 * B12 + A22 * B22) := by
  ext i j
  simp only [packBlocks_def, Matrix.mul_apply, Matrix.submatrix_apply]
  have he : (∑ t : Fin r,
      Matrix.fromBlocks A11 A12 A21 A22 (splitEquiv hm i) (splitEquiv hr t) *
        Matrix.fromBlocks B11 B12 B21 B22 (splitEquiv hr t) (splitEquiv hn j)) =
      (Matrix.fromBlocks A11 A12 A21 A22 * Matrix.fromBlocks B11 B12 B21 B22)
        (splitEquiv hm i) (splitEquiv hn j) := by
    rw [Matrix.mul_apply]
    exact (splitEquiv hr).sum_comp fun s ↦
      Matrix.fromBlocks A11 A12 A21 A22 (splitEquiv hm i) s *
        Matrix.fromBlocks B11 B12 B21 B22 s (splitEquiv hn j)
  rw [he, Matrix.fromBlocks_multiply]

theorem mergeCols_mul_packBlocks {m r n k : ℕ} (hr : k ≤ r) (hn : k ≤ n)
    (Q1 : Matrix (Fin m) (Fin k) ℝ) (Q2 : Matrix (Fin m) (Fin (r - k)) ℝ)
    (R11 : Matrix (Fin k) (Fin k) ℝ) (R12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (R21 : Matrix (Fin (r - k)) (Fin k) ℝ) (R22 : Matrix (Fin (r - k)) (Fin (n - k)) ℝ) :
    mergeCols hr Q1 Q2 * packBlocks hr hn R11 R12 R21 R22 =
      mergeCols hn (Q1 * R11 + Q2 * R21) (Q1 * R12 + Q2 * R22) := by
  ext i j
  simp only [Matrix.mul_apply, mergeCols_def, packBlocks_def, Matrix.submatrix_apply, id_eq]
  rw [← ((splitEquiv hr).symm.sum_comp fun t ↦
    joinCols Q1 Q2 i (splitEquiv hr t) *
      Matrix.fromBlocks R11 R12 R21 R22 (splitEquiv hr t) (splitEquiv hn j))]
  simp only [Fintype.sum_sum_type, Equiv.apply_symm_apply, joinCols_apply_inl,
    joinCols_apply_inr]
  cases splitEquiv hn j with
  | inl j1 => simp [Matrix.mul_apply]
  | inr j2 => simp [Matrix.mul_apply]

theorem packBlocks_sub {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A11 B11 : Matrix (Fin k) (Fin k) ℝ) (A12 B12 : Matrix (Fin k) (Fin (n - k)) ℝ)
    (A21 B21 : Matrix (Fin (m - k)) (Fin k) ℝ) (A22 B22 : Matrix (Fin (m - k)) (Fin (n - k)) ℝ) :
    packBlocks hm hn A11 A12 A21 A22 - packBlocks hm hn B11 B12 B21 B22 =
      packBlocks hm hn (A11 - B11) (A12 - B12) (A21 - B21) (A22 - B22) := by
  ext i j
  simp only [Matrix.sub_apply, packBlocks_def, Matrix.submatrix_apply]
  cases splitEquiv hm i <;> cases splitEquiv hn j <;> simp

theorem mergeCols_sub {m k n : ℕ} (hk : k ≤ n)
    (X1 X2 : Matrix (Fin m) (Fin k) ℝ) (Y1 Y2 : Matrix (Fin m) (Fin (n - k)) ℝ) :
    mergeCols hk X1 Y1 - mergeCols hk X2 Y2 = mergeCols hk (X1 - X2) (Y1 - Y2) := by
  ext i j
  simp only [Matrix.sub_apply, mergeCols_def, Matrix.submatrix_apply, id_eq]
  cases splitEquiv hk j <;> rfl

/-- Extending an injection `e : Fin k ↪ Fin m` to a permutation of `Fin m` sending
`Fin.castLE hk i ↦ e i`. -/
theorem exists_perm_comp_headEmb_eq {k m : ℕ} (hk : k ≤ m) (e : Fin k ↪ Fin m) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin k, σ (headEmb hk i) = e i := by
  classical
  let s₁ : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ x.1 < k
  let s₂ : Finset (Fin m) := Finset.univ.image e
  have hs : s₁.card = s₂.card := by
    have hs₁ : s₁ = Finset.univ.image (headEmb hk) := by
      ext x
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hs₁, Finset.card_image_of_injective _ (headEmb hk).injective,
      Finset.card_image_of_injective _ e.injective]
  have hs_compl : (Finset.univ \ s₁).card = (Finset.univ \ s₂).card := by
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _), hs]
  let g : (Finset.univ \ s₁ : Finset (Fin m)) ≃ (Finset.univ \ s₂ : Finset (Fin m)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hs_compl)
  let eInv (y : Fin m) (hy : y ∈ s₂) : Fin k := Classical.choose (Finset.mem_image.mp hy)
  have heInv_spec (y : Fin m) (hy : y ∈ s₂) : e (eInv y hy) = y :=
    (Classical.choose_spec (Finset.mem_image.mp hy)).2
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun x ↦ if hx : x.1 < k then e ⟨x.1, hx⟩
        else (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [s₁, hx]⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ s₂ then headEmb hk (eInv y hy)
        else (g.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x.1 < k
        · have hy : e ⟨x.1, hx⟩ ∈ s₂ := Finset.mem_image.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, rfl⟩
          simp only [hx, ↓reduceDIte, hy]
          exact Fin.ext (by
            simp only [headEmb_apply, Fin.val_castLE]
            exact congrArg Fin.val (e.injective (heInv_spec _ hy)))
        · have hx1 : x ∈ Finset.univ \ s₁ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [s₁, hx]⟩
          have hy : (g ⟨x, hx1⟩).1 ∉ s₂ := (Finset.mem_sdiff.mp (g ⟨x, hx1⟩).2).2
          simp only [hx, ↓reduceDIte, hy]
          exact congrArg Subtype.val (g.left_inv ⟨x, hx1⟩)
      right_inv := fun y ↦ by
        by_cases hy : y ∈ s₂
        · have hx : (headEmb hk (eInv y hy)).1 < k := (eInv y hy).2
          simp only [hy, ↓reduceDIte, hx]
          exact heInv_spec y hy
        · have hy2 : y ∈ Finset.univ \ s₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
          have hnot1 : (g.symm ⟨y, hy2⟩).1 ∉ s₁ := (Finset.mem_sdiff.mp (g.symm ⟨y, hy2⟩).2).2
          have hnot : ¬ (g.symm ⟨y, hy2⟩).1.1 < k := by
            simpa [s₁] using hnot1
          simp only [hy, ↓reduceDIte, hnot]
          exact congrArg Subtype.val (g.right_inv ⟨y, hy2⟩) }
  refine ⟨σ, fun i ↦ ?_⟩
  simp [σ, headEmb, i.2]

end PermAndSplit

/-! ### 3. Rank-Revealer Condition (`eq:GoodLeadingSV`, `eq:GoodTrailingSV`) and Truncated SVD -/

section RankRevealer

/-- A rank-`≤ k` approximation `Ak` of `A : Matrix (Fin m) (Fin n) ℝ` is a `μ`-rank-revealing
approximation (eqs. `eq:GoodLeadingSV`–`eq:GoodTrailingSV`) if `1 ≤ μ`, `Ak.rank ≤ k`,
`(1 / μ) * σ_j(A) ≤ σ_j(Ak) ≤ μ * σ_j(A)` for `j < k`, and
`(1 / μ) * σ_{k+j}(A) ≤ σ_j(A - Ak) ≤ μ * σ_{k+j}(A)` for `j < min m n - k`. -/
@[expose]
def IsRankRevealerApprox {m n : ℕ} (A Ak : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (μ : ℝ) : Prop :=
  1 ≤ μ ∧ Ak.rank ≤ k ∧
    (∀ j : ℕ, j < k →
      (1 / μ) * Matrix.matrixSingularValue A j ≤ Matrix.matrixSingularValue Ak j ∧
      Matrix.matrixSingularValue Ak j ≤ μ * Matrix.matrixSingularValue A j) ∧
    (∀ j : ℕ, j < min m n - k →
      (1 / μ) * Matrix.matrixSingularValue A (k + j) ≤ Matrix.matrixSingularValue (A - Ak) j ∧
      Matrix.matrixSingularValue (A - Ak) j ≤ μ * Matrix.matrixSingularValue A (k + j))

theorem isRankRevealerApprox_def {m n : ℕ} (A Ak : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (μ : ℝ) :
    IsRankRevealerApprox A Ak k μ ↔
      1 ≤ μ ∧ Ak.rank ≤ k ∧
        (∀ j : ℕ, j < k →
          (1 / μ) * Matrix.matrixSingularValue A j ≤ Matrix.matrixSingularValue Ak j ∧
          Matrix.matrixSingularValue Ak j ≤ μ * Matrix.matrixSingularValue A j) ∧
        (∀ j : ℕ, j < min m n - k →
          (1 / μ) * Matrix.matrixSingularValue A (k + j) ≤
            Matrix.matrixSingularValue (A - Ak) j ∧
          Matrix.matrixSingularValue (A - Ak) j ≤ μ * Matrix.matrixSingularValue A (k + j)) :=
  Iff.rfl

/-- By Eckart–Young / Weyl perturbation (`eq:EckartYoung`), the lower bound
`(1 / μ) * σ_{k+j}(A) ≤ σ_{k+j}(A) ≤ σ_j(A - Ak)` holds for every rank-`≤ k` matrix `Ak` and
`μ ≥ 1`. -/
theorem trailing_sv_lower_bound_of_rank_le {m n k : ℕ} (A Ak : Matrix (Fin m) (Fin n) ℝ)
    (hAk : Ak.rank ≤ k) {μ : ℝ} (hμ : 1 ≤ μ) (j : ℕ) :
    (1 / μ) * Matrix.matrixSingularValue A (k + j) ≤ Matrix.matrixSingularValue (A - Ak) j := by
  have h1 : (1 / μ) * Matrix.matrixSingularValue A (k + j) ≤ Matrix.matrixSingularValue A (k + j) :=
    mul_le_of_le_one_left (Matrix.matrixSingularValue_nonneg A (k + j))
      ((div_le_one (by linarith)).mpr hμ)
  exact h1.trans (Matrix.matrixSingularValue_le_matrixSingularValue_sub_of_rank_le A hAk j)

private lemma adjoint_starProjection_linearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    LinearMap.adjoint (V.starProjection : E →ₗ[ℝ] E) = (V.starProjection : E →ₗ[ℝ] E) :=
  ((LinearMap.eq_adjoint_iff _ _).mpr V.inner_starProjection_left_eq_right).symm

private lemma rank_sub_truncatedSVD_comp_starProjection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k j : ℕ) :
    Matrix.matrixSingularValue (A.truncatedSVD k) j =
      if j < k then Matrix.matrixSingularValue A j else 0 := by
  rw [Matrix.matrixSingularValue_eq_singularValues, Matrix.matrixSingularValue_eq_singularValues]
  let T := Matrix.toEuclideanLin A
  let v := T.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  let P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := V.starProjection
  have htr : Matrix.toEuclideanLin (A.truncatedSVD k) = T ∘ₗ P := by
    rw [Matrix.truncatedSVD_def]
    exact Matrix.toEuclideanLin.apply_symm_apply _
  rw [htr]
  by_cases hj : j < n
  · let hn_dim : n = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
    have heig : ∀ i : Fin n,
        (LinearMap.adjoint (T ∘ₗ P) ∘ₗ (T ∘ₗ P)) (v (Fin.cast hn_dim i)) =
        ((if i.1 < k then T.singularValues i.1 ^ 2 else 0 : ℝ)) •
          v (Fin.cast hn_dim i) := by
      intro i
      set idx := Fin.cast hn_dim i
      have hadj : LinearMap.adjoint (T ∘ₗ P) = P ∘ₗ LinearMap.adjoint T := by
        rw [LinearMap.adjoint_comp, adjoint_starProjection_linearMap V]
      rw [hadj, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      by_cases hik : i.1 < k
      · have hmem : v idx ∈ V := v.mem_spanIndices_of_mem (by simpa [idx] using hik)
        have hP : P (v idx) = v idx := Submodule.starProjection_eq_self_iff.mpr hmem
        rw [hP]
        change P ((LinearMap.adjoint T ∘ₗ T) (v idx)) = _
        rw [T.adjoint_comp_self_rightSingularBasis idx, map_smul, hP]
        simp [idx, hik]
      · have horth : v idx ∈ Vᗮ :=
          v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem (by simpa [idx] using hik)
        have hP : P (v idx) = 0 := (Submodule.starProjection_apply_eq_zero_iff V).mpr horth
        rw [hP, map_zero, map_zero, map_zero]
        simp [hik]
    let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      v.reindex (finCongr hn_dim.symm)
    let μ : Fin n → ℝ := fun i ↦ if i.1 < k then T.singularValues i.1 ^ 2 else 0
    have hμ_anti : Antitone μ := fun a b hab ↦ by
      dsimp [μ]
      by_cases hbk : b.1 < k
      · have hak : a.1 < k := lt_of_le_of_lt hab hbk
        simp only [hak, hbk, ↓reduceIte]
        exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hab) 2
      · simp only [hbk, ↓reduceIte]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    have heig' : ∀ i : Fin n,
        (LinearMap.adjoint (T ∘ₗ P) ∘ₗ (T ∘ₗ P)) (e i) = (μ i : ℝ) • e i := fun i ↦ by
      simpa [e, μ] using heig i
    have hsq :=
      (T ∘ₗ P).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heig' ⟨j, hj⟩
    have hsq' : (T ∘ₗ P).singularValues j ^ 2 = (if j < k then T.singularValues j else 0) ^ 2 := by
      rw [hsq]; dsimp [μ]; split_ifs <;> simp
    exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _)
      (by split_ifs <;> [exact T.singularValues_nonneg _; exact le_rfl])).mp hsq'
  · push Not at hj
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ j := by simpa using hj
    rw [LinearMap.singularValues_of_finrank_le _ hn, LinearMap.singularValues_of_finrank_le _ hn]
    split_ifs <;> rfl

private lemma matrixSingularValue_sub_truncatedSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k j : ℕ) :
    Matrix.matrixSingularValue (A - A.truncatedSVD k) j =
      Matrix.matrixSingularValue A (k + j) := by
  rw [Matrix.matrixSingularValue_eq_singularValues, Matrix.matrixSingularValue_eq_singularValues]
  let T := Matrix.toEuclideanLin A
  let v := T.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  let P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := V.starProjection
  let Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.id - P
  have hsub : Matrix.toEuclideanLin (A - A.truncatedSVD k) = T ∘ₗ Q := by
    rw [map_sub, Matrix.truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply]
    dsimp only [Q]
    rw [LinearMap.comp_sub, LinearMap.comp_id]
  rw [hsub]
  let Tsub := T ∘ₗ Q
  by_cases hj : j < n
  · let hn_dim : n = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
    have heig : ∀ i : Fin n,
        (LinearMap.adjoint Tsub ∘ₗ Tsub) (v (Fin.cast hn_dim i)) =
        ((if k ≤ i.1 then T.singularValues i.1 ^ 2 else 0 : ℝ)) •
          v (Fin.cast hn_dim i) := by
      intro i
      set idx := Fin.cast hn_dim i
      have hidem : LinearMap.adjoint Q = Q := by
        dsimp only [Q]; rw [map_sub, LinearMap.adjoint_id, adjoint_starProjection_linearMap V]
      have hadj : LinearMap.adjoint Tsub = Q ∘ₗ LinearMap.adjoint T := by
        rw [LinearMap.adjoint_comp, hidem]
      rw [hadj, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      by_cases hik : k ≤ i.1
      · have horth : v idx ∈ Vᗮ :=
          v.orthogonal_spanIndices _ ▸
            v.mem_spanIndices_of_mem (by simpa [idx] using not_lt.mpr hik)
        have hP0 : P (v idx) = 0 := (Submodule.starProjection_apply_eq_zero_iff V).mpr horth
        have hfix : Q (v idx) = v idx := by
          dsimp only [Q]; rw [LinearMap.sub_apply, LinearMap.id_apply, hP0, sub_zero]
        rw [hfix]
        change Q ((LinearMap.adjoint T ∘ₗ T) (v idx)) = _
        rw [T.adjoint_comp_self_rightSingularBasis idx, map_smul, hfix]
        simp [idx, hik]
      · have hmem : v idx ∈ V := v.mem_spanIndices_of_mem (by simpa [idx] using lt_of_not_ge hik)
        have hP : P (v idx) = v idx := Submodule.starProjection_eq_self_iff.mpr hmem
        have hzero : Q (v idx) = 0 := by
          dsimp only [Q]; rw [LinearMap.sub_apply, LinearMap.id_apply, hP, sub_self]
        rw [hzero, map_zero, map_zero, map_zero]
        simp [hik]
    let k' := min k n
    let π : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ if hi : i.1 < n - k' then ⟨k' + i.1, by omega⟩
          else ⟨i.1 - (n - k'), by omega⟩
        invFun := fun r ↦ if hr : k' ≤ r.1 then ⟨r.1 - k', by omega⟩
          else ⟨(n - k') + r.1, by omega⟩
        left_inv := fun i ↦ by
          dsimp only
          by_cases hi : i.1 < n - k'
          · simp only [hi, ↓reduceDIte]
            have hge : k' ≤ k' + i.1 := Nat.le_add_right k' i.1
            simp [hge]
          · simp only [hi, ↓reduceDIte]
            have hlt : ¬ k' ≤ i.1 - (n - k') := by omega
            simp only [hlt, ↓reduceDIte]
            ext; dsimp; omega
        right_inv := fun r ↦ by
          dsimp only
          by_cases hr : k' ≤ r.1
          · simp only [hr, ↓reduceDIte]
            have hlt : r.1 - k' < n - k' := by omega
            simp only [hlt, ↓reduceDIte]
            ext; dsimp; omega
          · simp only [hr, ↓reduceDIte]
            have hlt : ¬ (n - k') + r.1 < n - k' := by omega
            simp only [hlt, ↓reduceDIte]
            ext; dsimp; omega }
    let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      v.reindex ((finCongr hn_dim.symm).trans π.symm)
    let μ : Fin n → ℝ := fun i ↦ if k ≤ (π i).1 then T.singularValues (π i).1 ^ 2 else 0
    have hμ_eq : ∀ i : Fin n, μ i =
        if i.1 < n - k' then T.singularValues (k' + i.1) ^ 2 else 0 := fun i ↦ by
      dsimp [μ, π]
      by_cases hi : i.1 < n - k'
      · have hik' : k ≤ k' + i.1 := by
          rcases le_or_gt k n with hkn | hkn
          · simp [k', hkn]
          · simp [k', hkn.le] at hi
        simp [hi, hik']
      · have hlt : i.1 - (n - k') < k := by omega
        simp [hi, not_le.mpr hlt]
    have hμ_anti : Antitone μ := fun a b hab ↦ by
      rw [hμ_eq a, hμ_eq b]
      by_cases hb : b.1 < n - k'
      · have ha : a.1 < n - k' := lt_of_le_of_lt hab hb
        simp only [ha, hb, ↓reduceIte]
        exact pow_le_pow_left₀ (T.singularValues_nonneg _)
          (T.singularValues_antitone (Nat.add_le_add_left hab k')) 2
      · simp only [hb, ↓reduceIte]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    have heig' : ∀ i : Fin n, (LinearMap.adjoint Tsub ∘ₗ Tsub) (e i) = (μ i : ℝ) • e i :=
      fun i ↦ by simpa [e, μ] using heig (π i)
    have hsq := Tsub.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heig' ⟨j, hj⟩
    rw [hμ_eq ⟨j, hj⟩] at hsq
    by_cases hjk : j < n - k'
    · simp only [hjk, ↓reduceIte] at hsq
      have hk_le : k ≤ n := by
        by_contra hlt
        simp [k', (lt_of_not_ge hlt).le] at hjk
      have hk'eq : k' = k := min_eq_left hk_le
      rw [hk'eq] at hsq
      exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _)
        (T.singularValues_nonneg _)).mp hsq
    · simp only [hjk, ↓reduceIte] at hsq
      have hj0 : Tsub.singularValues j = 0 := sq_eq_zero_iff.mp hsq
      have hnk : n ≤ k + j := by
        rcases le_or_gt k n with hkn | hkn
        · simp [k', hkn] at hjk; omega
        · omega
      have hT0 : T.singularValues (k + j) = 0 :=
        LinearMap.singularValues_of_finrank_le _ (by simpa using hnk)
      rw [hj0, hT0]
  · push Not at hj
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ j := by simpa using hj
    rw [LinearMap.singularValues_of_finrank_le _ hn,
      LinearMap.singularValues_of_finrank_le _ (hn.trans (Nat.le_add_left j k))]

/-- **Truncated SVD is an optimal rank-revealer** (`§1.2.1`, achieving `μ = 1` in
`eq:GoodLeadingSV` and `eq:GoodTrailingSV`). -/
theorem isRankRevealerApprox_truncatedSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    IsRankRevealerApprox A (A.truncatedSVD k) k 1 := by
  refine ⟨le_rfl, A.rank_truncatedSVD_le k, ?_, ?_⟩
  · intro j hj
    rw [rank_sub_truncatedSVD_comp_starProjection, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      div_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · intro j _
    rw [matrixSingularValue_sub_truncatedSVD, div_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩

end RankRevealer

end Papers.arxiv_2405_04330
