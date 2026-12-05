module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Gómez-Vilardebó, Burak Hasırcıoğlu,
   Deniz Gündüz, "Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix
   Multiplication", arXiv:2411.14980 (v1), https://arxiv.org/abs/2411.14980v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2411_14980.BlockPartition
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Univariate Entangled Polynomial Codes (`epc`)

Formalizes univariate entangled polynomial codes for block-partitioned distributed matrix-matrix
multiplication from `arXiv:2411.14980v1` under standard Lean axioms: the encodings `epcEncodePoly₀`,
`epcEncodePoly₁`, the degree bound and product block coefficient recovery for `epcProdPoly M₀ M₁`,
entrywise Lagrange decoding from `epcRecoveryThreshold p₀ p₁ p₂ = p₁ * p₂ * p₀ + p₁ - 1` points
(including `1, ..., R_th` in characteristic zero), and the Table I (`epc`) overheads.

## Main declarations

- `Papers.arxiv_2411_14980.evalMatrixPoly`, `Papers.arxiv_2411_14980.coeffMatrixPoly`:
  entrywise evaluation and coefficient extraction for polynomial matrices.
- `Papers.arxiv_2411_14980.epcRecoveryThreshold`, `Papers.arxiv_2411_14980.epcUploadCount₀`,
  `Papers.arxiv_2411_14980.epcUploadCount₁`: `epc` threshold and upload counts.
- `Papers.arxiv_2411_14980.epcEncodePoly₀`, `Papers.arxiv_2411_14980.epcEncodePoly₁`,
  `Papers.arxiv_2411_14980.epcEval₀`, `Papers.arxiv_2411_14980.epcEval₁`,
  `Papers.arxiv_2411_14980.epcProdPoly`, `Papers.arxiv_2411_14980.epcProdPoly_coeff_target`,
  `Papers.arxiv_2411_14980.epcProdPoly_degree_lt`: encodings, product, and degree/block laws.
- `Papers.arxiv_2411_14980.epcDecodePoly`, `Papers.arxiv_2411_14980.epcDecodeBlock`,
  `Papers.arxiv_2411_14980.epcDecodeMatrix`, `Papers.arxiv_2411_14980.epcDecodeMatrix_eq_mul`,
  `Papers.arxiv_2411_14980.epcDecodeMatrix_canonical_eq_mul`: Lagrange decoding.
- `Papers.arxiv_2411_14980.epcComplexityOverhead_eq`,
  `Papers.arxiv_2411_14980.epcUploadOverhead₀_eq`,
  `Papers.arxiv_2411_14980.epcUploadOverhead₁_eq`,
  `Papers.arxiv_2411_14980.epcDownloadOverhead_eq`,
  `Papers.arxiv_2411_14980.epcComplexityOverhead_eq_zero_iff`: Table I (`epc`) overheads.

## Source correspondence

- Encoding polynomials (Section III, lines 463–468): `epcEncodePoly₀`, `epcEncodePoly₀_def`,
  `epcEncodePoly₁`, `epcEncodePoly₁_def`, `epcEval₀`, `epcEval₀_def`, `epcEval₀_eq_sum`,
  `epcEval₁`, `epcEval₁_def`, `epcEval₁_eq_sum`.
- Product polynomial target and degree (Section III, lines 469–477): `epcProdPoly`,
  `epcProdPoly_def`, `epcTargetExp`, `epcTargetExp_def`, `epcProdPoly_coeff_target`,
  `epcProdPoly_degree_le`, `epcProdPoly_natDegree_le`, `epcProdPoly_degree_lt`,
  `epcRecoveryThreshold`, `epcRecoveryThreshold_def`.
- Worker subtasks and Lagrange decoding (Section III, lines 477–482): `evalMatrixPoly`,
  `evalMatrixPoly_def`, `coeffMatrixPoly`, `coeffMatrixPoly_def`, `evalMatrixPoly_epcProdPoly`,
  `epcDecodePoly`, `epcDecodePoly_def`, `epcDecodeBlock`, `epcDecodeBlock_def`,
  `epcDecodeMatrix`, `epcDecodeMatrix_def`, `epcDecodePoly_eq_prodPoly`,
  `epcDecodeBlock_eq_blockOfProd`, `epcDecodeMatrix_eq_mul`, `epcDecodeMatrix_canonical_eq_mul`.
- Overheads (Table I row 1, line 272; Section III, lines 482–497): `epcUploadCount₀`,
  `epcUploadCount₀_def`, `epcUploadCount₁`, `epcUploadCount₁_def`, `epcComplexityOverhead_eq`,
  `epcUploadOverhead₀_eq`, `epcUploadOverhead₁_eq`, `epcDownloadOverhead_eq`,
  `epcComplexityOverhead_nonneg`, `epcComplexityOverhead_eq_zero_iff`,
  `epcComplexityOverhead_pos_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14980

noncomputable section

open scoped Polynomial

/-! ### Matrix-Polynomial Evaluation and Coefficient Extraction -/

section MatrixPoly

/-- Evaluate a matrix of univariate polynomials entrywise at `x : R`. -/
def evalMatrixPoly {α β R : Type*} [CommSemiring R] (A : Matrix α β R[X]) (x : R) :
    Matrix α β R := A.map (Polynomial.eval x)
theorem evalMatrixPoly_def {α β R : Type*} [CommSemiring R] (A : Matrix α β R[X]) (x : R) :
    evalMatrixPoly A x = A.map (Polynomial.eval x) := by rfl
@[simp] theorem evalMatrixPoly_apply {α β R : Type*} [CommSemiring R] (A : Matrix α β R[X])
    (x : R) (i : α) (j : β) : evalMatrixPoly A x i j = (A i j).eval x := by rfl

/-- Entrywise polynomial evaluation commutes with matrix multiplication. -/
theorem evalMatrixPoly_mul {α β γ R : Type*} [Fintype β] [CommSemiring R]
    (A : Matrix α β R[X]) (B : Matrix β γ R[X]) (x : R) :
    evalMatrixPoly (A * B) x = evalMatrixPoly A x * evalMatrixPoly B x := by
  simpa [evalMatrixPoly] using Matrix.map_mul (L := A) (M := B) (f := Polynomial.evalRingHom x)

/-- Extract the degree-`d` coefficient entrywise from a matrix of univariate polynomials. -/
def coeffMatrixPoly {α β R : Type*} [Semiring R] (A : Matrix α β R[X]) (d : ℕ) :
    Matrix α β R := A.map (fun p ↦ p.coeff d)
theorem coeffMatrixPoly_def {α β R : Type*} [Semiring R] (A : Matrix α β R[X]) (d : ℕ) :
    coeffMatrixPoly A d = A.map (fun p ↦ p.coeff d) := by rfl
@[simp] theorem coeffMatrixPoly_apply {α β R : Type*} [Semiring R] (A : Matrix α β R[X])
    (d : ℕ) (i : α) (j : β) : coeffMatrixPoly A d i j = (A i j).coeff d := by rfl

end MatrixPoly

/-! ### Univariate Encoding Polynomials and Threshold Parameters -/

section Encoding

/-- Recovery threshold `R_th^epc = p₁ * p₂ * p₀ + p₁ - 1` of univariate entangled polynomial
codes for partition scheme `(p₀, p₁, p₂)`. -/
def epcRecoveryThreshold (p₀ p₁ p₂ : ℕ) : ℕ := p₁ * p₂ * p₀ + p₁ - 1
theorem epcRecoveryThreshold_def (p₀ p₁ p₂ : ℕ) :
    epcRecoveryThreshold p₀ p₁ p₂ = p₁ * p₂ * p₀ + p₁ - 1 := by rfl
@[simp] theorem epcRecoveryThreshold_apply (p₀ p₁ p₂ : ℕ) :
    epcRecoveryThreshold p₀ p₁ p₂ = p₁ * p₂ * p₀ + p₁ - 1 := by rfl

/-- For positive partition counts, the `epc` recovery threshold is strictly positive. -/
theorem epcRecoveryThreshold_pos {p₀ p₁ p₂ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) : 0 < epcRecoveryThreshold p₀ p₁ p₂ := by
  have hprod : 1 ≤ p₁ * p₂ * p₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [epcRecoveryThreshold_apply]; omega

/-- Number `R₀^epc` of coded blocks of `M₀` uploaded under `epc`, equal to `R_th^epc`. -/
def epcUploadCount₀ (p₀ p₁ p₂ : ℕ) : ℕ := epcRecoveryThreshold p₀ p₁ p₂
theorem epcUploadCount₀_def (p₀ p₁ p₂ : ℕ) :
    epcUploadCount₀ p₀ p₁ p₂ = epcRecoveryThreshold p₀ p₁ p₂ := by rfl
@[simp] theorem epcUploadCount₀_apply (p₀ p₁ p₂ : ℕ) :
    epcUploadCount₀ p₀ p₁ p₂ = p₁ * p₂ * p₀ + p₁ - 1 := by rfl

/-- Number `R₁^epc` of coded blocks of `M₁` uploaded under `epc`, equal to `R_th^epc`. -/
def epcUploadCount₁ (p₀ p₁ p₂ : ℕ) : ℕ := epcRecoveryThreshold p₀ p₁ p₂
theorem epcUploadCount₁_def (p₀ p₁ p₂ : ℕ) :
    epcUploadCount₁ p₀ p₁ p₂ = epcRecoveryThreshold p₀ p₁ p₂ := by rfl
@[simp] theorem epcUploadCount₁_apply (p₀ p₁ p₂ : ℕ) :
    epcUploadCount₁ p₀ p₁ p₂ = p₁ * p₂ * p₀ + p₁ - 1 := by rfl

/-- Target monomial exponent `p₁ * p₂ * n₀ + p₁ * n₂ + (p₁ - 1)` carrying block `(n₀, n₂)` of
the matrix product in `epcProdPoly`. -/
def epcTargetExp {p₀ p₂ : ℕ} (p₁ : ℕ) (n₀ : Fin p₀) (n₂ : Fin p₂) : ℕ :=
  p₁ * p₂ * n₀.1 + p₁ * n₂.1 + (p₁ - 1)
theorem epcTargetExp_def {p₀ p₂ : ℕ} (p₁ : ℕ) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    epcTargetExp p₁ n₀ n₂ = p₁ * p₂ * n₀.1 + p₁ * n₂.1 + (p₁ - 1) := by rfl
@[simp] theorem epcTargetExp_apply {p₀ p₂ : ℕ} (p₁ : ℕ) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    epcTargetExp p₁ n₀ n₂ = p₁ * p₂ * n₀.1 + p₁ * n₂.1 + (p₁ - 1) := by rfl

variable {R : Type*} [CommSemiring R]

/-- Univariate entangled polynomial encoding of `M₀`, given entrywise by
`∑ b₀, ∑ b₁, M₀^{b₀, b₁} * X ^ (p₁ * p₂ * b₀ + b₁)`. -/
def epcEncodePoly₀ {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) : Matrix (Fin m₀) (Fin m₁) R[X] :=
  Matrix.of fun i j ↦ ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
    Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) * Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1)
theorem epcEncodePoly₀_def {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    epcEncodePoly₀ p₂ M₀ = Matrix.of fun i j ↦ ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) *
        Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1) := by rfl
@[simp] theorem epcEncodePoly₀_apply {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (i : Fin m₀) (j : Fin m₁) :
    epcEncodePoly₀ p₂ M₀ i j = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) *
        Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1) := by rfl

/-- Univariate entangled polynomial encoding of `M₁`, given entrywise by
`∑ b₂, ∑ b₁, M₁^{p₁ - 1 - b₁, b₂} * X ^ (p₁ * b₂ + b₁)`. -/
def epcEncodePoly₁ {p₁ p₂ m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) : Matrix (Fin m₁) (Fin m₂) R[X] :=
  Matrix.of fun i j ↦ ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
    Polynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) * Polynomial.X ^ (p₁ * b₂.1 + b₁.1)
theorem epcEncodePoly₁_def {p₁ p₂ m₁ m₂ : ℕ} (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    epcEncodePoly₁ M₁ = Matrix.of fun i j ↦ ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      Polynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) *
        Polynomial.X ^ (p₁ * b₂.1 + b₁.1) := by rfl
@[simp] theorem epcEncodePoly₁_apply {p₁ p₂ m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₁) (j : Fin m₂) :
    epcEncodePoly₁ M₁ i j = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      Polynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) *
        Polynomial.X ^ (p₁ * b₂.1 + b₁.1) := by rfl

/-- Coded block of `M₀` evaluated at `x : R` under the `epc` scheme. -/
def epcEval₀ {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ) (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (x : R) : Matrix (Fin m₀) (Fin m₁) R := evalMatrixPoly (epcEncodePoly₀ p₂ M₀) x
theorem epcEval₀_def {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x : R) :
    epcEval₀ p₂ M₀ x = evalMatrixPoly (epcEncodePoly₀ p₂ M₀) x := by rfl
@[simp] theorem epcEval₀_apply {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x : R) (i : Fin m₀) (j : Fin m₁) :
    epcEval₀ p₂ M₀ x i j = (epcEncodePoly₀ p₂ M₀ i j).eval x := by rfl

/-- The evaluated `epc` encoding of `M₀` is the scalar-weighted sum of its matrix blocks. -/
theorem epcEval₀_eq_sum {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x : R) :
    epcEval₀ p₂ M₀ x = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      (x ^ (p₁ * p₂ * b₀.1 + b₁.1)) • blockOfMatrix₀ M₀ b₀ b₁ := by
  ext i j
  simp only [epcEval₀_apply, epcEncodePoly₀_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ mul_comm _ _

/-- Coded block of `M₁` evaluated at `x : R` under the `epc` scheme. -/
def epcEval₁ {p₁ p₂ m₁ m₂ : ℕ} (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x : R) :
    Matrix (Fin m₁) (Fin m₂) R := evalMatrixPoly (epcEncodePoly₁ M₁) x
theorem epcEval₁_def {p₁ p₂ m₁ m₂ : ℕ} (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x : R) :
    epcEval₁ M₁ x = evalMatrixPoly (epcEncodePoly₁ M₁) x := by rfl
@[simp] theorem epcEval₁_apply {p₁ p₂ m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x : R) (i : Fin m₁) (j : Fin m₂) :
    epcEval₁ M₁ x i j = (epcEncodePoly₁ M₁ i j).eval x := by rfl

/-- The evaluated `epc` encoding of `M₁` is the scalar-weighted sum of its reversed blocks. -/
theorem epcEval₁_eq_sum {p₁ p₂ m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x : R) :
    epcEval₁ M₁ x = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      (x ^ (p₁ * b₂.1 + b₁.1)) • blockOfMatrix₁ M₁ b₁.rev b₂ := by
  ext i j
  simp only [epcEval₁_apply, epcEncodePoly₁_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ mul_comm _ _

/-- Univariate product polynomial matrix `epcEncodePoly₀ p₂ M₀ * epcEncodePoly₁ M₁`. -/
def epcProdPoly {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) : Matrix (Fin m₀) (Fin m₂) R[X] :=
  epcEncodePoly₀ p₂ M₀ * epcEncodePoly₁ M₁
theorem epcProdPoly_def {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    epcProdPoly M₀ M₁ = epcEncodePoly₀ p₂ M₀ * epcEncodePoly₁ M₁ := by rfl
@[simp] theorem epcProdPoly_apply {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (k : Fin m₂) :
    epcProdPoly M₀ M₁ i k = (epcEncodePoly₀ p₂ M₀ * epcEncodePoly₁ M₁) i k := by rfl

/-- Evaluating `epcProdPoly M₀ M₁` at `x` equals the worker subtask product
`epcEval₀ p₂ M₀ x * epcEval₁ M₁ x`. -/
theorem evalMatrixPoly_epcProdPoly {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x : R) :
    evalMatrixPoly (epcProdPoly M₀ M₁) x = epcEval₀ p₂ M₀ x * epcEval₁ M₁ x :=
  evalMatrixPoly_mul (epcEncodePoly₀ p₂ M₀) (epcEncodePoly₁ M₁) x

end Encoding

/-! ### Target Coefficient Extraction and Degree Bounds -/

section ProductProperties

private theorem epc_exponent_eq_iff {p₀ p₁ p₂ : ℕ} (hp₁ : 0 < p₁)
    (b₀ n₀ : Fin p₀) (b₂ n₂ : Fin p₂) (b₁ b₁' : Fin p₁) :
    p₁ * p₂ * n₀.1 + p₁ * n₂.1 + (p₁ - 1) = (p₁ * p₂ * b₀.1 + b₁.1) + (p₁ * b₂.1 + b₁'.1) ↔
      b₀ = n₀ ∧ b₂ = n₂ ∧ b₁' = b₁.rev := by
  constructor
  · intro h
    set A := p₂ * b₀.1 + b₂.1; set B := p₂ * n₀.1 + n₂.1
    have hAB_eq : p₁ * B + (p₁ - 1) = p₁ * A + (b₁.1 + b₁'.1) := by dsimp [A, B]; linarith
    have hb₁ := b₁.isLt; have hb₁' := b₁'.isLt
    have hAB : A = B := by
      rcases lt_trichotomy A B with hlt | heq | hgt
      · have hle := Nat.mul_le_mul_left p₁ hlt; rw [Nat.mul_succ] at hle; omega
      · exact heq
      · have hle := Nat.mul_le_mul_left p₁ hgt; rw [Nat.mul_succ] at hle; omega
    have hb₁' : b₁' = b₁.rev := by rw [hAB] at hAB_eq; ext; simp only [Fin.val_rev]; omega
    have h02 : b₀ = n₀ ∧ b₂ = n₂ := by
      have hA : p₂ * b₀.1 + b₂.1 = p₂ * n₀.1 + n₂.1 := hAB
      have hb₂ := b₂.isLt; have hn₂ := n₂.isLt
      have hb₀ : b₀.1 = n₀.1 := by
        rcases lt_trichotomy b₀.1 n₀.1 with hlt | heq | hgt
        · have hle := Nat.mul_le_mul_left p₂ hlt; rw [Nat.mul_succ] at hle; omega
        · exact heq
        · have hle := Nat.mul_le_mul_left p₂ hgt; rw [Nat.mul_succ] at hle; omega
      refine ⟨Fin.ext hb₀, Fin.ext ?_⟩; rw [hb₀] at hA; omega
    exact ⟨h02.1, h02.2, hb₁'⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hb₁ := b₁.isLt
    have hrev : b₁.1 + b₁.rev.1 = p₁ - 1 := by simp only [Fin.val_rev]; omega
    linarith

variable {R : Type*} [CommSemiring R]

/-- The coefficient of `X ^ (p₁ * p₂ * n₀ + p₁ * n₂ + (p₁ - 1))` in `epcProdPoly M₀ M₁` equals
the `(n₀, n₂)`-block of `M₀ * M₁`. -/
theorem epcProdPoly_coeff_target {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    coeffMatrixPoly (epcProdPoly M₀ M₁) (epcTargetExp p₁ n₀ n₂) =
      blockOfProdMatrix (M₀ * M₁) n₀ n₂ := by
  by_cases hp₁ : p₁ = 0
  · subst hp₁; ext i k; simp [epcProdPoly, epcEncodePoly₀, Matrix.mul_apply]
  · have hp₁pos : 0 < p₁ := Nat.pos_of_ne_zero hp₁
    rw [blockOfProdMatrix_mul]; ext i k
    rw [coeffMatrixPoly_apply, epcProdPoly_apply, Matrix.mul_apply,
      Polynomial.finsetSum_coeff, Matrix.sum_apply]
    have hterm (j : Fin m₁) :
        (epcEncodePoly₀ p₂ M₀ i j * epcEncodePoly₁ M₁ j k).coeff (epcTargetExp p₁ n₀ n₂) =
          ∑ b₁ : Fin p₁, blockOfMatrix₀ M₀ n₀ b₁ i j * blockOfMatrix₁ M₁ b₁ n₂ j k := by
      simp only [epcEncodePoly₀_apply, epcEncodePoly₁_apply]
      rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp only [Polynomial.finsetSum_coeff]
      have hmul (b₀ : Fin p₀) (b₁ : Fin p₁) (b₂ : Fin p₂) (b₁' : Fin p₁) :
          ((Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) *
              Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1)) *
            (Polynomial.C (blockOfMatrix₁ M₁ b₁'.rev b₂ j k) *
              Polynomial.X ^ (p₁ * b₂.1 + b₁'.1))).coeff (epcTargetExp p₁ n₀ n₂) =
            if b₀ = n₀ ∧ b₂ = n₂ ∧ b₁' = b₁.rev then
              blockOfMatrix₀ M₀ b₀ b₁ i j * blockOfMatrix₁ M₁ b₁'.rev b₂ j k else 0 := by
        have hpoly :
            (Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) *
                Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1)) *
              (Polynomial.C (blockOfMatrix₁ M₁ b₁'.rev b₂ j k) *
                Polynomial.X ^ (p₁ * b₂.1 + b₁'.1)) =
              Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j * blockOfMatrix₁ M₁ b₁'.rev b₂ j k) *
                Polynomial.X ^ ((p₁ * p₂ * b₀.1 + b₁.1) + (p₁ * b₂.1 + b₁'.1)) := by
          rw [Polynomial.C_mul, pow_add]; ring
        rw [hpoly, Polynomial.coeff_C_mul_X_pow]
        simp only [epcTargetExp_apply, epc_exponent_eq_iff hp₁pos]
      simp_rw [hmul]
      rw [Finset.sum_eq_single_of_mem n₀ (Finset.mem_univ _)]
      · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_eq_single_of_mem n₂ (Finset.mem_univ _)]
        · rw [Finset.sum_eq_single_of_mem b₁.rev (Finset.mem_univ _)]
          · simp [Fin.rev_rev]
          · intro b₁' _ hb₁'; simp [hb₁']
        · intro b₂ _ hb₂; simp [hb₂]
      · intro b₀ _ hb₀; simp [hb₀]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_; simp [Matrix.mul_apply]

/-- Degree bound for entries of `epcEncodePoly₀`. -/
theorem epcEncodePoly₀_degree_le {p₀ p₁ m₀ m₁ : ℕ} (p₂ : ℕ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (i : Fin m₀) (j : Fin m₁) :
    (epcEncodePoly₀ p₂ M₀ i j).degree ≤ ((p₁ * p₂ * (p₀ - 1) + (p₁ - 1) : ℕ) : WithBot ℕ) := by
  rw [epcEncodePoly₀_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun b₀ _ ↦ ?_)
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun b₁ _ ↦ ?_)
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_
  exact_mod_cast (by
    have hb₀ : b₀.1 ≤ p₀ - 1 := by have := b₀.isLt; omega
    have hb₁ : b₁.1 ≤ p₁ - 1 := by have := b₁.isLt; omega
    have hmul := Nat.mul_le_mul_left (p₁ * p₂) hb₀; omega)

/-- Degree bound for entries of `epcEncodePoly₁`. -/
theorem epcEncodePoly₁_degree_le {p₁ p₂ m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₁) (j : Fin m₂) :
    (epcEncodePoly₁ M₁ i j).degree ≤ ((p₁ * (p₂ - 1) + (p₁ - 1) : ℕ) : WithBot ℕ) := by
  rw [epcEncodePoly₁_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun b₂ _ ↦ ?_)
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun b₁ _ ↦ ?_)
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_
  exact_mod_cast (by
    have hb₂ : b₂.1 ≤ p₂ - 1 := by have := b₂.isLt; omega
    have hb₁ : b₁.1 ≤ p₁ - 1 := by have := b₁.isLt; omega
    have hmul := Nat.mul_le_mul_left p₁ hb₂; omega)

private theorem epc_degree_sum_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (p₁ * p₂ * (p₀ - 1) + (p₁ - 1)) + (p₁ * (p₂ - 1) + (p₁ - 1)) = p₁ * p₂ * p₀ + p₁ - 2 := by
  obtain ⟨a₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp₀.ne'
  obtain ⟨a₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp₁.ne'
  obtain ⟨a₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp₂.ne'
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.succ_eq_add_one]
  have h2 : 2 ≤ (a₁ + 1) * (a₂ + 1) * (a₀ + 1) + (a₁ + 1) := by
    have : 1 ≤ (a₁ + 1) * (a₂ + 1) * (a₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  zify [h2]; ring

private theorem epcProdPoly_eq_zero_of_zero {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (hp : p₀ = 0 ∨ p₁ = 0 ∨ p₂ = 0) : epcProdPoly M₀ M₁ = 0 := by
  rcases hp with rfl | rfl | rfl
  · have h0 : epcEncodePoly₀ p₂ M₀ = 0 := by ext a b; simp [epcEncodePoly₀]
    simp [epcProdPoly, h0]
  · have h0 : epcEncodePoly₀ p₂ M₀ = 0 := by ext a b; simp [epcEncodePoly₀]
    simp [epcProdPoly, h0]
  · have h1 : epcEncodePoly₁ M₁ = 0 := by ext a b; simp [epcEncodePoly₁]
    simp [epcProdPoly, h1]

/-- Every entry of `epcProdPoly M₀ M₁` has `degree` bounded by `p₁ * p₂ * p₀ + p₁ - 2`. -/
theorem epcProdPoly_degree_le {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (k : Fin m₂) :
    (epcProdPoly M₀ M₁ i k).degree ≤ ((p₁ * p₂ * p₀ + p₁ - 2 : ℕ) : WithBot ℕ) := by
  by_cases hp : p₀ = 0 ∨ p₁ = 0 ∨ p₂ = 0
  · rw [epcProdPoly_eq_zero_of_zero M₀ M₁ hp]; simp
  · push Not at hp; rcases hp with ⟨hp₀, hp₁, hp₂⟩
    rw [epcProdPoly_apply, Matrix.mul_apply]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun j _ ↦ ?_)
    refine (Polynomial.degree_mul_le _ _).trans ?_
    refine (add_le_add (epcEncodePoly₀_degree_le p₂ M₀ i j)
      (epcEncodePoly₁_degree_le M₁ j k)).trans ?_
    rw [← Nat.cast_add, epc_degree_sum_eq (Nat.pos_of_ne_zero hp₀)
      (Nat.pos_of_ne_zero hp₁) (Nat.pos_of_ne_zero hp₂)]

/-- Every entry of `epcProdPoly M₀ M₁` has `natDegree ≤ p₁ * p₂ * p₀ + p₁ - 2`. -/
theorem epcProdPoly_natDegree_le {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (k : Fin m₂) :
    (epcProdPoly M₀ M₁ i k).natDegree ≤ p₁ * p₂ * p₀ + p₁ - 2 :=
  Polynomial.natDegree_le_iff_degree_le.mpr (epcProdPoly_degree_le M₀ M₁ i k)

/-- Every entry of `epcProdPoly M₀ M₁` has `degree` strictly below the recovery threshold
`epcRecoveryThreshold p₀ p₁ p₂ = p₁ * p₂ * p₀ + p₁ - 1`. -/
theorem epcProdPoly_degree_lt {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (k : Fin m₂) :
    (epcProdPoly M₀ M₁ i k).degree < (epcRecoveryThreshold p₀ p₁ p₂ : WithBot ℕ) := by
  by_cases hp : p₀ = 0 ∨ p₁ = 0 ∨ p₂ = 0
  · rw [epcProdPoly_eq_zero_of_zero M₀ M₁ hp]; simp
  · push Not at hp; rcases hp with ⟨hp₀, hp₁, hp₂⟩
    have hprod : 1 ≤ p₁ * p₂ * p₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsucc : epcRecoveryThreshold p₀ p₁ p₂ = (p₁ * p₂ * p₀ + p₁ - 2) + 1 := by
      rw [epcRecoveryThreshold_apply]; omega
    refine lt_of_le_of_lt (epcProdPoly_degree_le M₀ M₁ i k) ?_
    rw [hsucc]; exact_mod_cast Nat.lt_succ_self _

end ProductProperties

/-! ### Lagrange Decoding and Exact Recovery -/

section Decoding

variable {ι : Type*} [DecidableEq ι] {K : Type*} [Field K]

/-- Entrywise Lagrange interpolation of worker outputs `W r` at evaluation points `v r` over
index set `s`. -/
def epcDecodePoly {m₀ m₂ : ℕ} (s : Finset ι) (v : ι → K) (W : ι → Matrix (Fin m₀) (Fin m₂) K) :
    Matrix (Fin m₀) (Fin m₂) K[X] :=
  Matrix.of fun i k ↦ Lagrange.interpolate s v (fun r ↦ W r i k)
theorem epcDecodePoly_def {m₀ m₂ : ℕ} (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) :
    epcDecodePoly s v W = Matrix.of fun i k ↦ Lagrange.interpolate s v (fun r ↦ W r i k) := by
  rfl
@[simp] theorem epcDecodePoly_apply {m₀ m₂ : ℕ} (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) (i : Fin m₀) (k : Fin m₂) :
    epcDecodePoly s v W i k = Lagrange.interpolate s v (fun r ↦ W r i k) := by rfl

/-- Decoded `(n₀, n₂)`-block extracted from `epcDecodePoly` at `epcTargetExp p₁ n₀ n₂`. -/
def epcDecodeBlock {p₀ p₂ m₀ m₂ : ℕ} (p₁ : ℕ) (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    Matrix (Fin m₀) (Fin m₂) K := coeffMatrixPoly (epcDecodePoly s v W) (epcTargetExp p₁ n₀ n₂)
theorem epcDecodeBlock_def {p₀ p₂ m₀ m₂ : ℕ} (p₁ : ℕ) (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    epcDecodeBlock p₁ s v W n₀ n₂ =
      coeffMatrixPoly (epcDecodePoly s v W) (epcTargetExp p₁ n₀ n₂) := by rfl
@[simp] theorem epcDecodeBlock_apply {p₀ p₂ m₀ m₂ : ℕ} (p₁ : ℕ) (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) (n₀ : Fin p₀) (n₂ : Fin p₂) (i : Fin m₀) (k : Fin m₂) :
    epcDecodeBlock p₁ s v W n₀ n₂ i k =
      (epcDecodePoly s v W i k).coeff (epcTargetExp p₁ n₀ n₂) := by rfl

/-- Full decoded `(p₀ * m₀) × (p₂ * m₂)` matrix assembled from the `epc` decoded blocks. -/
def epcDecodeMatrix {m₀ m₂ : ℕ} (p₀ p₁ p₂ : ℕ) (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) : Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) K :=
  matrixOfProdBlocks (fun n₀ n₂ ↦ epcDecodeBlock p₁ s v W n₀ n₂)
theorem epcDecodeMatrix_def {m₀ m₂ : ℕ} (p₀ p₁ p₂ : ℕ) (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) :
    epcDecodeMatrix p₀ p₁ p₂ s v W =
      matrixOfProdBlocks (fun n₀ n₂ ↦ epcDecodeBlock p₁ s v W n₀ n₂) := by rfl
@[simp] theorem epcDecodeMatrix_apply {m₀ m₂ : ℕ} (p₀ p₁ p₂ : ℕ) (s : Finset ι) (v : ι → K)
    (W : ι → Matrix (Fin m₀) (Fin m₂) K) (r : Fin (p₀ * m₀)) (c : Fin (p₂ * m₂)) :
    epcDecodeMatrix p₀ p₁ p₂ s v W r c =
      epcDecodeBlock p₁ s v W (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by
  rw [epcDecodeMatrix_def, matrixOfProdBlocks_apply]

/-- Entrywise Lagrange interpolation on at least `R_th^epc` distinct evaluation points recovers
the exact univariate product polynomial matrix `epcProdPoly M₀ M₁`. -/
theorem epcDecodePoly_eq_prodPoly {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    (s : Finset ι) (v : ι → K) (W : ι → Matrix (Fin m₀) (Fin m₂) K)
    (hs : epcRecoveryThreshold p₀ p₁ p₂ ≤ s.card) (hvs : Set.InjOn v s)
    (hW : ∀ r ∈ s, W r = epcEval₀ p₂ M₀ (v r) * epcEval₁ M₁ (v r)) :
    epcDecodePoly s v W = epcProdPoly M₀ M₁ := by
  refine Matrix.ext fun i k ↦ ?_; rw [epcDecodePoly_apply]
  refine (Lagrange.eq_interpolate_of_eval_eq (fun r ↦ W r i k) hvs ?_ ?_).symm
  · exact lt_of_lt_of_le (epcProdPoly_degree_lt M₀ M₁ i k) (by exact_mod_cast hs)
  · intro r hr
    have hev : (epcProdPoly M₀ M₁ i k).eval (v r) =
        (epcEval₀ p₂ M₀ (v r) * epcEval₁ M₁ (v r)) i k := by
      rw [← evalMatrixPoly_epcProdPoly M₀ M₁ (v r), evalMatrixPoly_apply]
    rw [hev, hW r hr]

/-- Each decoded block equals the corresponding block of `M₀ * M₁` once at least `R_th^epc`
subtasks at distinct evaluation points are collected. -/
theorem epcDecodeBlock_eq_blockOfProd {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    (s : Finset ι) (v : ι → K) (W : ι → Matrix (Fin m₀) (Fin m₂) K)
    (hs : epcRecoveryThreshold p₀ p₁ p₂ ≤ s.card) (hvs : Set.InjOn v s)
    (hW : ∀ r ∈ s, W r = epcEval₀ p₂ M₀ (v r) * epcEval₁ M₁ (v r)) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    epcDecodeBlock p₁ s v W n₀ n₂ = blockOfProdMatrix (M₀ * M₁) n₀ n₂ := by
  rw [epcDecodeBlock_def, epcDecodePoly_eq_prodPoly M₀ M₁ s v W hs hvs hW,
    epcProdPoly_coeff_target]

/-- Exact recovery of `M₀ * M₁` from any `epcRecoveryThreshold p₀ p₁ p₂ ≤ s.card` worker
evaluations at distinct points in `K`. -/
theorem epcDecodeMatrix_eq_mul {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    (s : Finset ι) (v : ι → K) (W : ι → Matrix (Fin m₀) (Fin m₂) K)
    (hs : epcRecoveryThreshold p₀ p₁ p₂ ≤ s.card) (hvs : Set.InjOn v s)
    (hW : ∀ r ∈ s, W r = epcEval₀ p₂ M₀ (v r) * epcEval₁ M₁ (v r)) :
    epcDecodeMatrix p₀ p₁ p₂ s v W = M₀ * M₁ := by
  apply ext_prodBlocks; intro n₀ n₂
  rw [epcDecodeMatrix_def, blockOfProdMatrix_matrixOfProdBlocks]
  exact epcDecodeBlock_eq_blockOfProd M₀ M₁ s v W hs hvs hW n₀ n₂

/-- Canonical `epc` decoding over a field of characteristic zero using `1, ..., R_th^epc`. -/
theorem epcDecodeMatrix_canonical_eq_mul {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} [CharZero K]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K) (W : ℕ → Matrix (Fin m₀) (Fin m₂) K)
    (hW : ∀ r ∈ Finset.Icc 1 (epcRecoveryThreshold p₀ p₁ p₂),
      W r = epcEval₀ p₂ M₀ (r : K) * epcEval₁ M₁ (r : K)) :
    epcDecodeMatrix p₀ p₁ p₂
      (Finset.Icc 1 (epcRecoveryThreshold p₀ p₁ p₂)) (Nat.cast : ℕ → K) W = M₀ * M₁ := by
  refine epcDecodeMatrix_eq_mul M₀ M₁ _ _ W ?_ Nat.cast_injective.injOn hW
  simp [Nat.card_Icc]

end Decoding

/-! ### Table I Overheads and Zero-Overhead Characterization -/

section Overheads

/-- Computation complexity overhead of `epc`: `δ^epc = (p₁ - 1) / (p₀ * p₁ * p₂)`. -/
theorem epcComplexityOverhead_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) =
      ((p₁ : ℚ) - 1) / ((p₀ : ℚ) * (p₁ : ℚ) * (p₂ : ℚ)) := by
  have hle : 1 ≤ p₁ * p₂ * p₀ + p₁ := le_trans hp₁ (Nat.le_add_left p₁ _)
  rw [complexityOverhead_apply, epcRecoveryThreshold_apply, Nat.cast_sub hle]
  push_cast; field_simp; ring

/-- Upload communication overhead of `epc` for `M₀`: `δ_{u,0}^epc = p₂ - 1 + p₂ * δ^epc`. -/
theorem epcUploadOverhead₀_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (epcUploadCount₀ p₀ p₁ p₂) =
      ((p₂ : ℚ) - 1) +
        (p₂ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by
  have hRth : 0 < epcRecoveryThreshold p₀ p₁ p₂ := epcRecoveryThreshold_pos hp₀ hp₁ hp₂
  rw [epcUploadCount₀_def, uploadOverhead₀_eq hp₀ hp₁ hp₂ hRth]
  have hne : (epcRecoveryThreshold p₀ p₁ p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hRth.ne'
  rw [div_self hne]; ring

/-- Upload communication overhead of `epc` for `M₁`: `δ_{u,1}^epc = p₀ - 1 + p₀ * δ^epc`. -/
theorem epcUploadOverhead₁_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (epcUploadCount₁ p₀ p₁ p₂) =
      ((p₀ : ℚ) - 1) +
        (p₀ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by
  have hRth : 0 < epcRecoveryThreshold p₀ p₁ p₂ := epcRecoveryThreshold_pos hp₀ hp₁ hp₂
  rw [epcUploadCount₁_def, uploadOverhead₁_eq hp₀ hp₁ hp₂ hRth]
  have hne : (epcRecoveryThreshold p₀ p₁ p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hRth.ne'
  rw [div_self hne]; ring

/-- Download communication overhead of `epc`: `δ_d^epc = p₁ - 1 + p₁ * δ^epc`. -/
theorem epcDownloadOverhead_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) =
      ((p₁ : ℚ) - 1) +
        (p₁ : ℚ) * complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) :=
  downloadOverhead_eq hp₀ hp₁ hp₂

/-- The `epc` computation complexity overhead is always nonnegative for positive partitions. -/
theorem epcComplexityOverhead_nonneg {p₀ p₁ p₂ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    0 ≤ complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) := by
  rw [epcComplexityOverhead_eq hp₀ hp₁ hp₂]
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp₁)) (by positivity)

/-- Zero computation complexity overhead under `epc` is achieved if and only if `p₁ = 1`. -/
theorem epcComplexityOverhead_eq_zero_iff {p₀ p₁ p₂ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) = 0 ↔ p₁ = 1 := by
  rw [epcComplexityOverhead_eq hp₀ hp₁ hp₂]
  have hden : (p₀ : ℚ) * (p₁ : ℚ) * (p₂ : ℚ) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, sub_eq_zero]; norm_cast

/-- Strictly positive computation complexity overhead under `epc` holds if and only if
`1 < p₁`. -/
theorem epcComplexityOverhead_pos_iff {p₀ p₁ p₂ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    0 < complexityOverhead p₀ p₁ p₂ (epcRecoveryThreshold p₀ p₁ p₂) ↔ 1 < p₁ := by
  have hnn := epcComplexityOverhead_nonneg hp₀ hp₁ hp₂
  have hz := epcComplexityOverhead_eq_zero_iff hp₀ hp₁ hp₂
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩; have : p₁ ≠ 1 := fun h ↦ hne (hz.mpr h).symm; omega
  · intro h1; refine ⟨hnn, fun h0 ↦ ?_⟩; have := hz.mp h0.symm; omega

end Overheads

end

end Papers.arxiv_2411_14980
