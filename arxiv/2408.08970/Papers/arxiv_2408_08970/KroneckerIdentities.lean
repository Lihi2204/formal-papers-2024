module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Kronecker Product Identities, Perfect Shuffles, and Symmetric Tensor Coefficients

This module formalizes the flattened `Fin`-indexed Kronecker product, column-stacking vectorization,
perfect shuffle permutation matrices, repeated Kronecker powers, and symmetric polynomial tensor
coefficients over `ℝ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08970.reindexVec`, `Papers.arxiv_2408_08970.reindexMat`: dimension-cast
  transports for `Fin`-indexed vectors and matrices preserving algebraic operations.
* `Papers.arxiv_2408_08970.kronMat`, `Papers.arxiv_2408_08970.kronVec`,
  `Papers.arxiv_2408_08970.colMat`, `Papers.arxiv_2408_08970.rowMat`,
  `Papers.arxiv_2408_08970.vecFlat`, `Papers.arxiv_2408_08970.vecFlatEquiv`: flattened
  Kronecker products and column-stacking vectorization on `Fin`-indexed real matrices and vectors.
* `Papers.arxiv_2408_08970.perfectShuffle`, `Papers.arxiv_2408_08970.vecFlat_transpose`:
  perfect shuffle permutation matrix shuffling `vecFlat A` to `vecFlat Aᵀ` (Eq. 1), together with
  all eight Kronecker product identities in Table I.
* `Papers.arxiv_2408_08970.finTensorEquiv`, `Papers.arxiv_2408_08970.multiKron`,
  `Papers.arxiv_2408_08970.kronPow`: big-endian base-`n` multi-index equivalence, multilinear
  Kronecker products, and repeated Kronecker powers `x^{[k]}`.
* `Papers.arxiv_2408_08970.IsSymmetricCoeff`, `Papers.arxiv_2408_08970.symmetrizeCoeff`,
  `Papers.arxiv_2408_08970.forall_dotProduct_kronPow_eq_iff_symmetrizeCoeff_eq`,
  `Papers.arxiv_2408_08970.IsSymmetricCoeff.perfectShuffle_mulVec_eq`: symmetric Kronecker
  monomial coefficients, symmetrization projector, polarization uniqueness, and block-shuffle
  invariance.

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section II.A: `kronMat`, `kronVec`, `vecFlat`, `perfectShuffle`,
  Eq. (1) (`vecFlat_transpose`), Table I:
  - : `kronMat_mul_kronMat`
  - : `kronMat_eq_perfectShuffle_mul`
  - : `kronMat_one_colMat_mul`, `kronMat_one_colMat_mulVec`
  - : `vecFlat_mul_mul`
  - : `vecFlat_mul`, `vecFlat_mul_right_one`
  - : `dotProduct_mulVec_eq_vecFlat_kronVec`
  - : `vecFlat_kronMat_rowMat_one`
  - : `vecFlat_kronMat`
* Definition 1: `IsSymmetricCoeff`, `isSymmetricCoeff_iff_perm`,
  `symmetrizeCoeff`, `forall_dotProduct_kronPow_eq_iff_symmetrizeCoeff_eq`.
* Proposition 1: `IsSymmetricCoeff.perfectShuffle_mulVec_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix
open scoped Kronecker

/-! ### 1. Dimension-cast reindexing for `Fin`-indexed vectors and matrices -/

/-- Reindexes a real vector `v : Fin a → ℝ` along an equality `h : a = b` via `Fin.cast h.symm`. -/
def reindexVec {a b : ℕ} (h : a = b) (v : Fin a → ℝ) : Fin b → ℝ := v ∘ Fin.cast h.symm

/-- Definitional expansion of `reindexVec`. -/
theorem reindexVec_def {a b : ℕ} (h : a = b) (v : Fin a → ℝ) :
    reindexVec h v = v ∘ Fin.cast h.symm := by rfl

/-- Coordinate evaluation of `reindexVec`. -/
@[simp, grind =]
theorem reindexVec_apply {a b : ℕ} (h : a = b) (v : Fin a → ℝ) (i : Fin b) :
    reindexVec h v i = v (Fin.cast h.symm i) := by rfl

/-- Reindexing a vector along `rfl` is the identity. -/
@[simp, grind =]
theorem reindexVec_rfl {a : ℕ} (v : Fin a → ℝ) : reindexVec rfl v = v := by rfl

/-- Composing two `reindexVec` casts combines the dimension equalities. -/
@[simp, grind =]
theorem reindexVec_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (v : Fin a → ℝ) :
    reindexVec h₂ (reindexVec h₁ v) = reindexVec (h₁.trans h₂) v := by subst h₁; subst h₂; rfl

/-- `reindexVec` preserves the zero vector. -/
@[simp, grind =]
theorem reindexVec_zero {a b : ℕ} (h : a = b) : reindexVec h (0 : Fin a → ℝ) = 0 := by
  subst h; rfl

/-- `reindexVec` distributes over vector addition. -/
@[simp, grind =]
theorem reindexVec_add {a b : ℕ} (h : a = b) (u v : Fin a → ℝ) :
    reindexVec h (u + v) = reindexVec h u + reindexVec h v := by subst h; rfl

/-- `reindexVec` commutes with negation. -/
@[simp, grind =]
theorem reindexVec_neg {a b : ℕ} (h : a = b) (v : Fin a → ℝ) :
    reindexVec h (-v) = -reindexVec h v := by subst h; rfl

/-- `reindexVec` distributes over vector subtraction. -/
@[simp, grind =]
theorem reindexVec_sub {a b : ℕ} (h : a = b) (u v : Fin a → ℝ) :
    reindexVec h (u - v) = reindexVec h u - reindexVec h v := by subst h; rfl

/-- `reindexVec` commutes with scalar multiplication. -/
@[simp, grind =]
theorem reindexVec_smul {a b : ℕ} (h : a = b) (c : ℝ) (v : Fin a → ℝ) :
    reindexVec h (c • v) = c • reindexVec h v := by subst h; rfl

/-- `reindexVec` distributes over finite sums. -/
theorem reindexVec_sum {ι : Type*} {a b : ℕ} (h : a = b) (s : Finset ι) (f : ι → Fin a → ℝ) :
    reindexVec h (∑ i ∈ s, f i) = ∑ i ∈ s, reindexVec h (f i) := by subst h; rfl

/-- `reindexVec` is injective. -/
theorem reindexVec_injective {a b : ℕ} (h : a = b) : Function.Injective (reindexVec h) := by
  subst h; exact Function.injective_id

/-- Dot product is invariant under simultaneous `reindexVec`. -/
@[simp, grind =]
theorem reindexVec_dotProduct {a b : ℕ} (h : a = b) (u v : Fin a → ℝ) :
    reindexVec h u ⬝ᵥ reindexVec h v = u ⬝ᵥ v := by subst h; rfl

/-- Moving `reindexVec` across the left argument of `dotProduct`. -/
theorem reindexVec_dotProduct_left {a b : ℕ} (h : a = b) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    reindexVec h u ⬝ᵥ v = u ⬝ᵥ reindexVec h.symm v := by subst h; rfl

/-- Moving `reindexVec` across the right argument of `dotProduct`. -/
theorem dotProduct_reindexVec_right {a b : ℕ} (h : a = b) (u : Fin b → ℝ) (v : Fin a → ℝ) :
    u ⬝ᵥ reindexVec h v = reindexVec h.symm u ⬝ᵥ v := by subst h; rfl

/-- Reindexes `M : Matrix (Fin p₁) (Fin q₁) ℝ` along `hp : p₁ = p₂` and `hq : q₁ = q₂`. -/
def reindexMat {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (M : Matrix (Fin p₁) (Fin q₁) ℝ) : Matrix (Fin p₂) (Fin q₂) ℝ :=
  M.submatrix (Fin.cast hp.symm) (Fin.cast hq.symm)

/-- Definitional expansion of `reindexMat`. -/
theorem reindexMat_def {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (M : Matrix (Fin p₁) (Fin q₁) ℝ) :
    reindexMat hp hq M = M.submatrix (Fin.cast hp.symm) (Fin.cast hq.symm) := by rfl

/-- Entrywise evaluation of `reindexMat`. -/
@[simp, grind =]
theorem reindexMat_apply {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (M : Matrix (Fin p₁) (Fin q₁) ℝ) (i : Fin p₂) (j : Fin q₂) :
    reindexMat hp hq M i j = M (Fin.cast hp.symm i) (Fin.cast hq.symm j) := by rfl

/-- Reindexing a matrix along `rfl` and `rfl` is the identity. -/
@[simp, grind =]
theorem reindexMat_rfl {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : reindexMat rfl rfl M = M := by rfl

/-- Composing two `reindexMat` casts combines the row and column equalities. -/
@[simp, grind =]
theorem reindexMat_trans {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃) (hq₁ : q₁ = q₂) (hq₂ : q₂ = q₃)
    (M : Matrix (Fin p₁) (Fin q₁) ℝ) :
    reindexMat hp₂ hq₂ (reindexMat hp₁ hq₁ M) =
      reindexMat (hp₁.trans hp₂) (hq₁.trans hq₂) M := by
  subst hp₁; subst hp₂; subst hq₁; subst hq₂; rfl

/-- `reindexMat` preserves the zero matrix. -/
@[simp, grind =]
theorem reindexMat_zero {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    reindexMat hp hq (0 : Matrix (Fin p₁) (Fin q₁) ℝ) = 0 := by subst hp; subst hq; rfl

/-- `reindexMat` preserves the identity matrix along matching row and column casts. -/
@[simp, grind =]
theorem reindexMat_one {p₁ p₂ : ℕ} (hp : p₁ = p₂) :
    reindexMat hp hp (1 : Matrix (Fin p₁) (Fin p₁) ℝ) = 1 := by subst hp; rfl

/-- `reindexMat` distributes over matrix addition. -/
@[simp, grind =]
theorem reindexMat_add {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (A B : Matrix (Fin p₁) (Fin q₁) ℝ) :
    reindexMat hp hq (A + B) = reindexMat hp hq A + reindexMat hp hq B := by
  subst hp; subst hq; rfl

/-- `reindexMat` commutes with scalar multiplication. -/
@[simp, grind =]
theorem reindexMat_smul {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (c : ℝ) (M : Matrix (Fin p₁) (Fin q₁) ℝ) :
    reindexMat hp hq (c • M) = c • reindexMat hp hq M := by subst hp; subst hq; rfl

/-- `reindexMat` commutes with matrix transposition, swapping row and column casts. -/
@[simp, grind =]
theorem reindexMat_transpose {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (M : Matrix (Fin p₁) (Fin q₁) ℝ) :
    (reindexMat hp hq M)ᵀ = reindexMat hq hp Mᵀ := by subst hp; subst hq; rfl

/-- `reindexMat` is compatible with matrix multiplication when inner dimension casts match. -/
@[simp, grind =]
theorem reindexMat_mul {p₁ p₂ q₁ q₂ r₁ r₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂)
    (A : Matrix (Fin p₁) (Fin q₁) ℝ) (B : Matrix (Fin q₁) (Fin r₁) ℝ) :
    reindexMat hp hq A * reindexMat hq hr B = reindexMat hp hr (A * B) := by
  subst hp; subst hq; subst hr; rfl

/-- `reindexMat` is compatible with matrix-vector multiplication `mulVec`. -/
@[simp, grind =]
theorem reindexMat_mulVec {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (M : Matrix (Fin p₁) (Fin q₁) ℝ) (v : Fin q₁ → ℝ) :
    reindexMat hp hq M *ᵥ reindexVec hq v = reindexVec hp (M *ᵥ v) := by subst hp; subst hq; rfl

/-! ### 2. Flattened Kronecker products and column-stacking vectorization -/

/-- Flattened Kronecker product `A ⊗ B` of `Fin`-indexed real matrices via `finProdFinEquiv`. -/
def kronMat {p q s t : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin s) (Fin t) ℝ) :
    Matrix (Fin (p * s)) (Fin (q * t)) ℝ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional expansion of `kronMat`. -/
theorem kronMat_def {p q s t : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin s) (Fin t) ℝ) :
    kronMat A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

/-- Flattened Kronecker product `u ⊗ v` of vectors `u : Fin p → ℝ` and `v : Fin s → ℝ`. -/
def kronVec {p s : ℕ} (u : Fin p → ℝ) (v : Fin s → ℝ) : Fin (p * s) → ℝ :=
  fun idx ↦ let ij := finProdFinEquiv.symm idx; u ij.1 * v ij.2

/-- Definitional expansion of `kronVec`. -/
theorem kronVec_def {p s : ℕ} (u : Fin p → ℝ) (v : Fin s → ℝ) :
    kronVec u v = fun idx ↦ let ij := finProdFinEquiv.symm idx; u ij.1 * v ij.2 := by rfl

/-- Reshapes a vector `x : Fin p → ℝ` into a `p × 1` column matrix. -/
def colMat {p : ℕ} (x : Fin p → ℝ) : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i

/-- Definitional expansion of `colMat`. -/
theorem colMat_def {p : ℕ} (x : Fin p → ℝ) : colMat x = Matrix.of fun i _ ↦ x i := by rfl

/-- Reshapes a vector `x : Fin p → ℝ` into a `1 × p` row matrix. -/
def rowMat {p : ℕ} (x : Fin p → ℝ) : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ i ↦ x i

/-- Definitional expansion of `rowMat`. -/
theorem rowMat_def {p : ℕ} (x : Fin p → ℝ) : rowMat x = Matrix.of fun _ i ↦ x i := by rfl

/-- Flattened column-stacking vectorization `vec[A] : Fin (q * p) → ℝ`. -/
def vecFlat {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : Fin (q * p) → ℝ :=
  A.vec ∘ finProdFinEquiv.symm

/-- Definitional expansion of `vecFlat`. -/
theorem vecFlat_def {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    vecFlat A = A.vec ∘ finProdFinEquiv.symm := by rfl

/-- Flattened column-stacking vectorization bundled as an `ℝ`-linear equivalence. -/
def vecFlatEquiv (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] (Fin (q * p) → ℝ) :=
  (Matrix.vecLinearEquiv ℝ (Fin p) (Fin q)).trans
    (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm)

/-- Definitional expansion of `vecFlatEquiv`. -/
theorem vecFlatEquiv_def (p q : ℕ) :
    vecFlatEquiv p q = (Matrix.vecLinearEquiv ℝ (Fin p) (Fin q)).trans
      (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm) := by rfl

/-- Entrywise evaluation of `kronMat` at `finProdFinEquiv` index pairs. -/
@[simp, grind =]
theorem kronMat_apply_finProdFinEquiv {p q s t : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) (i : Fin p) (k : Fin s) (j : Fin q) (l : Fin t) :
    kronMat A B (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = A i j * B k l := by
  simp [kronMat]

/-- Entrywise evaluation of `kronMat`. -/
theorem kronMat_apply {p q s t : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) (ik : Fin (p * s)) (jl : Fin (q * t)) :
    kronMat A B ik jl = A (finProdFinEquiv.symm ik).1 (finProdFinEquiv.symm jl).1 *
      B (finProdFinEquiv.symm ik).2 (finProdFinEquiv.symm jl).2 := by rfl

/-- Entrywise evaluation of `kronVec` at a `finProdFinEquiv` pair. -/
@[simp, grind =]
theorem kronVec_apply_finProdFinEquiv {p s : ℕ} (u : Fin p → ℝ) (v : Fin s → ℝ)
    (i : Fin p) (k : Fin s) : kronVec u v (finProdFinEquiv (i, k)) = u i * v k := by simp [kronVec]

/-- Entrywise evaluation of `kronVec`. -/
theorem kronVec_apply {p s : ℕ} (u : Fin p → ℝ) (v : Fin s → ℝ) (ik : Fin (p * s)) :
    kronVec u v ik = u (finProdFinEquiv.symm ik).1 * v (finProdFinEquiv.symm ik).2 := by rfl

/-- Entrywise evaluation of `colMat`. -/
@[simp, grind =]
theorem colMat_apply {p : ℕ} (x : Fin p → ℝ) (i : Fin p) (j : Fin 1) : colMat x i j = x i := by rfl

/-- Entrywise evaluation of `rowMat`. -/
@[simp, grind =]
theorem rowMat_apply {p : ℕ} (x : Fin p → ℝ) (i : Fin 1) (j : Fin p) : rowMat x i j = x j := by rfl

/-- Transposing `colMat x` yields `rowMat x`. -/
@[simp, grind =]
theorem transpose_colMat {p : ℕ} (x : Fin p → ℝ) : (colMat x)ᵀ = rowMat x := by ext i j; rfl

/-- Transposing `rowMat x` yields `colMat x`. -/
@[simp, grind =]
theorem transpose_rowMat {p : ℕ} (x : Fin p → ℝ) : (rowMat x)ᵀ = colMat x := by ext i j; rfl

/-- Entrywise evaluation of `vecFlat` at a `finProdFinEquiv` pair `(j, i)`. -/
@[simp, grind =]
theorem vecFlat_apply_finProdFinEquiv {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (j : Fin q) (i : Fin p) : vecFlat A (finProdFinEquiv (j, i)) = A i j := by simp [vecFlat]

/-- Entrywise evaluation of `vecFlat`. -/
theorem vecFlat_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (ji : Fin (q * p)) :
    vecFlat A ji = A (finProdFinEquiv.symm ji).2 (finProdFinEquiv.symm ji).1 := by rfl

/-- Applying `vecFlatEquiv p q` equals `vecFlat`. -/
@[simp, grind =]
theorem vecFlatEquiv_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    vecFlatEquiv p q A = vecFlat A := by ext ji; simp [vecFlatEquiv, vecFlat]

/-- Entrywise evaluation of `(vecFlatEquiv p q).symm`. -/
@[simp, grind =]
theorem vecFlatEquiv_symm_apply {p q : ℕ} (v : Fin (q * p) → ℝ) (i : Fin p) (j : Fin q) :
    (vecFlatEquiv p q).symm v i j = v (finProdFinEquiv (j, i)) := by simp [vecFlatEquiv]

/-- `vecFlat` of `(vecFlatEquiv p q).symm v` recovers `v`. -/
@[simp, grind =]
theorem vecFlat_vecFlatEquiv_symm {p q : ℕ} (v : Fin (q * p) → ℝ) :
    vecFlat ((vecFlatEquiv p q).symm v) = v := by
  rw [← vecFlatEquiv_apply]; exact (vecFlatEquiv p q).apply_symm_apply v

/-- `(vecFlatEquiv p q).symm` of `vecFlat A` recovers `A`. -/
@[simp, grind =]
theorem vecFlatEquiv_symm_vecFlat {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    (vecFlatEquiv p q).symm (vecFlat A) = A := by
  rw [← vecFlatEquiv_apply]; exact (vecFlatEquiv p q).symm_apply_apply A

/-- `vecFlat` is injective. -/
theorem vecFlat_injective {p q : ℕ} :
    Function.Injective (vecFlat : Matrix (Fin p) (Fin q) ℝ → Fin (q * p) → ℝ) := by
  intro A B h; rw [← vecFlatEquiv_apply, ← vecFlatEquiv_apply] at h
  exact (vecFlatEquiv p q).injective h

/-- `vecFlat` preserves `0`. -/
@[simp, grind =]
theorem vecFlat_zero {p q : ℕ} : vecFlat (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  rw [← vecFlatEquiv_apply]; exact (vecFlatEquiv p q).map_zero

/-- `vecFlat` distributes over matrix addition. -/
@[simp, grind =]
theorem vecFlat_add {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    vecFlat (A + B) = vecFlat A + vecFlat B := by
  simp only [← vecFlatEquiv_apply]; exact (vecFlatEquiv p q).map_add A B

/-- `vecFlat` commutes with negation. -/
@[simp, grind =]
theorem vecFlat_neg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : vecFlat (-A) = -vecFlat A := by
  simp only [← vecFlatEquiv_apply]; exact (vecFlatEquiv p q).map_neg A

/-- `vecFlat` distributes over matrix subtraction. -/
@[simp, grind =]
theorem vecFlat_sub {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    vecFlat (A - B) = vecFlat A - vecFlat B := by
  simp only [← vecFlatEquiv_apply]; exact (vecFlatEquiv p q).map_sub A B

/-- `vecFlat` commutes with scalar multiplication. -/
@[simp, grind =]
theorem vecFlat_smul {p q : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    vecFlat (c • A) = c • vecFlat A := by
  simp only [← vecFlatEquiv_apply]; exact (vecFlatEquiv p q).map_smul c A

/-- `vecFlat` distributes over finite sums. -/
theorem vecFlat_sum {ι : Type*} {p q : ℕ} (s : Finset ι) (f : ι → Matrix (Fin p) (Fin q) ℝ) :
    vecFlat (∑ i ∈ s, f i) = ∑ i ∈ s, vecFlat (f i) := by
  simp only [← vecFlatEquiv_apply]; exact map_sum (vecFlatEquiv p q) f s

/-- Left zero law for `kronMat`. -/
@[simp, grind =]
theorem zero_kronMat {p q s t : ℕ} (B : Matrix (Fin s) (Fin t) ℝ) :
    kronMat (0 : Matrix (Fin p) (Fin q) ℝ) B = 0 := by simp [kronMat]

/-- Right zero law for `kronMat`. -/
@[simp, grind =]
theorem kronMat_zero {p q s t : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    kronMat A (0 : Matrix (Fin s) (Fin t) ℝ) = 0 := by simp [kronMat]

/-- Left additivity of `kronMat`. -/
theorem add_kronMat {p q s t : ℕ} (A₁ A₂ : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) : kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B := by
  simp [kronMat, add_kronecker, submatrix_add]

/-- Right additivity of `kronMat`. -/
theorem kronMat_add {p q s t : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B₁ B₂ : Matrix (Fin s) (Fin t) ℝ) : kronMat A (B₁ + B₂) = kronMat A B₁ + kronMat A B₂ := by
  simp [kronMat, kronecker_add, submatrix_add]

/-- Left scalar linearity of `kronMat`. -/
theorem smul_kronMat {p q s t : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) : kronMat (c • A) B = c • kronMat A B := by
  simp [kronMat, smul_kronecker, submatrix_smul]

/-- Right scalar linearity of `kronMat`. -/
theorem kronMat_smul {p q s t : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) : kronMat A (c • B) = c • kronMat A B := by
  simp [kronMat, kronecker_smul, submatrix_smul]

/-- Transposing a flattened Kronecker product transposes both factors. -/
@[simp, grind =]
theorem transpose_kronMat {p q s t : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) : (kronMat A B)ᵀ = kronMat Aᵀ Bᵀ := by
  ext ik jl; simp [kronMat_apply]

/-- The flattened Kronecker product of identity matrices is the identity matrix. -/
@[simp, grind =]
theorem kronMat_one_one {p s : ℕ} :
    kronMat (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin s) (Fin s) ℝ) = 1 := by simp [kronMat]

/-- Left zero law for `kronVec`. -/
@[simp, grind =]
theorem zero_kronVec {p s : ℕ} (v : Fin s → ℝ) : kronVec (0 : Fin p → ℝ) v = 0 := by
  ext ik; simp [kronVec]

/-- Right zero law for `kronVec`. -/
@[simp, grind =]
theorem kronVec_zero {p s : ℕ} (u : Fin p → ℝ) : kronVec u (0 : Fin s → ℝ) = 0 := by
  ext ik; simp [kronVec]

/-- Left additivity of `kronVec`. -/
theorem add_kronVec {p s : ℕ} (u₁ u₂ : Fin p → ℝ) (v : Fin s → ℝ) :
    kronVec (u₁ + u₂) v = kronVec u₁ v + kronVec u₂ v := by
  ext ik; simp [kronVec, add_mul]

/-- Right additivity of `kronVec`. -/
theorem kronVec_add {p s : ℕ} (u : Fin p → ℝ) (v₁ v₂ : Fin s → ℝ) :
    kronVec u (v₁ + v₂) = kronVec u v₁ + kronVec u v₂ := by
  ext ik; simp [kronVec, mul_add]

/-- Left scalar linearity of `kronVec`. -/
theorem smul_kronVec {p s : ℕ} (c : ℝ) (u : Fin p → ℝ) (v : Fin s → ℝ) :
    kronVec (c • u) v = c • kronVec u v := by
  ext ik; simp [kronVec, mul_assoc]

/-- Right scalar linearity of `kronVec`. -/
theorem kronVec_smul {p s : ℕ} (c : ℝ) (u : Fin p → ℝ) (v : Fin s → ℝ) :
    kronVec u (c • v) = c • kronVec u v := by
  ext ik; simp [kronVec, mul_left_comm]

private lemma submatrix_equiv_mul_submatrix {l m n : Type*} {l' m' n' : Type*}
    [Fintype m] [Fintype m']
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (el : l' → l) (em : m ≃ m') (en : n' → n) :
    A.submatrix el em.symm * B.submatrix em.symm en = (A * B).submatrix el en := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply]
  exact em.symm.sum_comp fun k ↦ A (el i) k * B k (en j)

private lemma submatrix_equiv_mulVec {m n m' n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) (v : n → ℝ) (em : m' → m) (en : n ≃ n') :
    A.submatrix em en.symm *ᵥ (v ∘ en.symm) = (A *ᵥ v) ∘ em := by
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  exact en.symm.sum_comp fun j ↦ A (em i) j * v j

/-- Action of `kronMat A B` on `kronVec u v` factors into `kronVec (A *ᵥ u) (B *ᵥ v)`. -/
@[simp, grind =]
theorem kronMat_mulVec_kronVec {p q s t : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin s) (Fin t) ℝ)
    (u : Fin q → ℝ) (v : Fin t → ℝ) :
    kronMat A B *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  change (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *ᵥ
    ((fun ij : Fin q × Fin t ↦ u ij.1 * v ij.2) ∘ finProdFinEquiv.symm) = _
  rw [submatrix_equiv_mulVec, Matrix.kronecker_mulVec_mul]
  rfl

/-- Dot product of two Kronecker vectors factors as the product of their dot products. -/
@[simp, grind =]
theorem kronVec_dotProduct_kronVec {p s : ℕ}
    (u₁ u₂ : Fin p → ℝ) (v₁ v₂ : Fin s → ℝ) :
    kronVec u₁ v₁ ⬝ᵥ kronVec u₂ v₂ = (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct, kronVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  ring

private lemma finProdFinEquiv_assoc_val {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c) :
    Fin.cast (Nat.mul_assoc a b c)
      (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
  ext
  simp only [Fin.val_cast, finProdFinEquiv_apply_val]
  ring

private lemma finProdFinEquiv_one_mul {p : ℕ} (i : Fin 1) (j : Fin p) :
    Fin.cast (Nat.one_mul p) (finProdFinEquiv (i, j)) = j := by
  ext
  simp [finProdFinEquiv_apply_val]

private lemma finProdFinEquiv_mul_one {p : ℕ} (i : Fin p) (j : Fin 1) :
    Fin.cast (Nat.mul_one p) (finProdFinEquiv (i, j)) = i := by
  ext
  simp [finProdFinEquiv_apply_val]

/-- Associativity of `kronVec` up to `Nat.mul_assoc`. -/
theorem kronVec_assoc {a b c : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) (w : Fin c → ℝ) :
    reindexVec (Nat.mul_assoc a b c) (kronVec (kronVec u v) w) =
      kronVec u (kronVec v w) := by
  ext idx
  obtain ⟨⟨i, jk⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective jk
  have hcast : Fin.cast (Nat.mul_assoc a b c).symm
      (finProdFinEquiv (i, finProdFinEquiv (j, k))) =
      finProdFinEquiv (finProdFinEquiv (i, j), k) := by
    ext; simpa using congr_arg Fin.val (finProdFinEquiv_assoc_val i j k).symm
  rw [reindexVec_apply, hcast, kronVec_apply_finProdFinEquiv, kronVec_apply_finProdFinEquiv,
    kronVec_apply_finProdFinEquiv, kronVec_apply_finProdFinEquiv, mul_assoc]

/-- Associativity of `kronMat` up to `Nat.mul_assoc`. -/
theorem kronMat_assoc {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) ℝ) (B : Matrix (Fin p₂) (Fin q₂) ℝ)
    (D : Matrix (Fin p₃) (Fin q₃) ℝ) :
    reindexMat (Nat.mul_assoc p₁ p₂ p₃) (Nat.mul_assoc q₁ q₂ q₃) (kronMat (kronMat A B) D) =
      kronMat A (kronMat B D) := by
  ext rIdx cIdx
  obtain ⟨⟨i₁, i₂₃⟩, rfl⟩ := finProdFinEquiv.surjective rIdx
  obtain ⟨⟨i₂, i₃⟩, rfl⟩ := finProdFinEquiv.surjective i₂₃
  obtain ⟨⟨j₁, j₂₃⟩, rfl⟩ := finProdFinEquiv.surjective cIdx
  obtain ⟨⟨j₂, j₃⟩, rfl⟩ := finProdFinEquiv.surjective j₂₃
  have hr : Fin.cast (Nat.mul_assoc p₁ p₂ p₃).symm
      (finProdFinEquiv (i₁, finProdFinEquiv (i₂, i₃))) =
      finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃) := by
    ext; simpa using congr_arg Fin.val (finProdFinEquiv_assoc_val i₁ i₂ i₃).symm
  have hc : Fin.cast (Nat.mul_assoc q₁ q₂ q₃).symm
      (finProdFinEquiv (j₁, finProdFinEquiv (j₂, j₃))) =
      finProdFinEquiv (finProdFinEquiv (j₁, j₂), j₃) := by
    ext; simpa using congr_arg Fin.val (finProdFinEquiv_assoc_val j₁ j₂ j₃).symm
  rw [reindexMat_apply, hr, hc]
  simp only [kronMat_apply_finProdFinEquiv, mul_assoc]

/-- Left unit law for `kronVec` with a `Fin 1 → ℝ` scalar vector. -/
theorem one_kronVec {p : ℕ} (c : Fin 1 → ℝ) (v : Fin p → ℝ) :
    reindexVec (Nat.one_mul p) (kronVec c v) = c 0 • v := by
  ext j
  have hj : Fin.cast (Nat.one_mul p).symm j = finProdFinEquiv ((0 : Fin 1), j) := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [reindexVec_apply, hj, kronVec_apply_finProdFinEquiv, Pi.smul_apply, smul_eq_mul]

/-- Right unit law for `kronVec` with a `Fin 1 → ℝ` scalar vector. -/
theorem kronVec_one {p : ℕ} (v : Fin p → ℝ) (c : Fin 1 → ℝ) :
    reindexVec (Nat.mul_one p) (kronVec v c) = c 0 • v := by
  ext i
  have hi : Fin.cast (Nat.mul_one p).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [reindexVec_apply, hi, kronVec_apply_finProdFinEquiv, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Left unit law for `kronMat` with a `1 × 1` matrix. -/
theorem one_kronMat {p q : ℕ} (C : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    reindexMat (Nat.one_mul p) (Nat.one_mul q) (kronMat C A) = C 0 0 • A := by
  ext i j
  have hi : Fin.cast (Nat.one_mul p).symm i = finProdFinEquiv ((0 : Fin 1), i) := by
    ext; simp [finProdFinEquiv_apply_val]
  have hj : Fin.cast (Nat.one_mul q).symm j = finProdFinEquiv ((0 : Fin 1), j) := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [reindexMat_apply, hi, hj, kronMat_apply_finProdFinEquiv, Matrix.smul_apply, smul_eq_mul]

/-- Right unit law for `kronMat` with a `1 × 1` matrix. -/
theorem kronMat_one {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ) :
    reindexMat (Nat.mul_one p) (Nat.mul_one q) (kronMat A C) = C 0 0 • A := by
  ext i j
  have hi : Fin.cast (Nat.mul_one p).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv_apply_val]
  have hj : Fin.cast (Nat.mul_one q).symm j = finProdFinEquiv (j, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [reindexMat_apply, hi, hj, kronMat_apply_finProdFinEquiv, Matrix.smul_apply, smul_eq_mul,
    mul_comm]

/-- Vectorizing `colMat x` yields `x` up to `1 * p = p`. -/
@[simp, grind =]
theorem vecFlat_colMat {p : ℕ} (x : Fin p → ℝ) :
    reindexVec (Nat.one_mul p) (vecFlat (colMat x)) = x := by
  ext i
  have hi : Fin.cast (Nat.one_mul p).symm i = finProdFinEquiv ((0 : Fin 1), i) := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [reindexVec_apply, hi, vecFlat_apply_finProdFinEquiv, colMat_apply]

/-- Vectorizing `rowMat x` yields `x` up to `p * 1 = p`. -/
@[simp, grind =]
theorem vecFlat_rowMat {p : ℕ} (x : Fin p → ℝ) :
    reindexVec (Nat.mul_one p) (vecFlat (rowMat x)) = x := by
  ext i
  have hi : Fin.cast (Nat.mul_one p).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv_apply_val]
  rw [reindexVec_apply, hi, vecFlat_apply_finProdFinEquiv, rowMat_apply]

/-! ### 3. Perfect shuffle permutation matrix and Table I Kronecker identities -/

/-- The perfect shuffle permutation matrix `S_{q × p}` of size `(p * q) × (q * p)`, defined by
flattening `Matrix.kroneckerComm ℝ (Fin p) (Fin q)` via `finProdFinEquiv`. -/
def perfectShuffle (q p : ℕ) : Matrix (Fin (p * q)) (Fin (q * p)) ℝ :=
  (Matrix.kroneckerComm ℝ (Fin p) (Fin q)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional expansion of `perfectShuffle`. -/
theorem perfectShuffle_def (q p : ℕ) :
    perfectShuffle q p =
      (Matrix.kroneckerComm ℝ (Fin p) (Fin q)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

/-- Entrywise evaluation of `perfectShuffle q p` at `finProdFinEquiv` pairs. -/
@[simp, grind =]
theorem perfectShuffle_apply_finProdFinEquiv (q p : ℕ)
    (i : Fin p) (j : Fin q) (k : Fin q) (l : Fin p) :
    perfectShuffle q p (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) =
      if j = k ∧ i = l then 1 else 0 := by
  simp [perfectShuffle, Matrix.kroneckerComm_apply, Prod.ext_iff]

/-- Vectorizing the transpose of `A : Matrix (Fin p) (Fin q) ℝ` is obtained by multiplying
`vecFlat A` by `perfectShuffle q p`. -/
theorem vecFlat_transpose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    vecFlat Aᵀ = perfectShuffle q p *ᵥ vecFlat A := by
  rw [perfectShuffle_def, vecFlat_def, vecFlat_def, submatrix_equiv_mulVec,
    Matrix.kroneckerComm_mulVec_vec]

/-- Transposing `perfectShuffle q p` swaps the parameters `q` and `p`. -/
@[simp, grind =]
theorem transpose_perfectShuffle (q p : ℕ) :
    (perfectShuffle q p)ᵀ = perfectShuffle p q := by
  rw [perfectShuffle_def, perfectShuffle_def, transpose_submatrix, Matrix.transpose_kroneckerComm]

/-- `perfectShuffle q p` and `perfectShuffle p q` are two-sided matrix inverses. -/
@[simp, grind =]
theorem perfectShuffle_mul_self (q p : ℕ) :
    perfectShuffle q p * perfectShuffle p q = 1 := by
  rw [perfectShuffle_def, perfectShuffle_def, submatrix_equiv_mul_submatrix,
    Matrix.kroneckerComm_mul_self_swap, submatrix_one_equiv]

/-- Multiplying `kronVec y z` (`y : Fin q → ℝ`, `z : Fin p → ℝ`) by `perfectShuffle q p` swaps the
factors to `kronVec z y`. -/
@[simp, grind =]
theorem perfectShuffle_mulVec_kronVec {q p : ℕ} (y : Fin q → ℝ) (z : Fin p → ℝ) :
    perfectShuffle q p *ᵥ kronVec y z = kronVec z y := by
  change (Matrix.kroneckerComm ℝ (Fin p) (Fin q)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm *ᵥ
    ((fun ij : Fin q × Fin p ↦ y ij.1 * z ij.2) ∘ finProdFinEquiv.symm) = _
  rw [submatrix_equiv_mulVec, Matrix.mulVec_kroneckerComm]
  ext idx; simp [kronVec, mul_comm]

/-- Mixed-product property for flattened Kronecker products:
`(A ⊗ B) * (D ⊗ G) = (A * D) ⊗ (B * G)`. -/
theorem kronMat_mul_kronMat {p q r s t u : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin s) (Fin t) ℝ)
    (D : Matrix (Fin q) (Fin r) ℝ) (G : Matrix (Fin t) (Fin u) ℝ) :
    kronMat A B * kronMat D G = kronMat (A * D) (B * G) := by
  rw [kronMat_def, kronMat_def, submatrix_equiv_mul_submatrix, ← Matrix.mul_kronecker_mul,
    kronMat_def]

/-- Perfect-shuffle commutation identity for rectangular flattened Kronecker products:
`A ⊗ B = S_{s × p} * (B ⊗ A) * S_{q × t}`. -/
theorem kronMat_eq_perfectShuffle_mul {p q s t : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin s) (Fin t) ℝ) :
    kronMat A B = perfectShuffle s p * kronMat B A * perfectShuffle q t := by
  rw [perfectShuffle_def, kronMat_def B A, perfectShuffle_def, submatrix_equiv_mul_submatrix,
    submatrix_equiv_mul_submatrix, Matrix.kroneckerComm_mul_kronecker_mul, kronMat_def]

/-- Right matrix multiplication identity `(I_p ⊗ x) * A = A ⊗ x` for a column matrix `colMat x`. -/
theorem kronMat_one_colMat_mul (p : ℕ) {q t : ℕ} (x : Fin t → ℝ)
    (A : Matrix (Fin p) (Fin q) ℝ) :
    kronMat (1 : Matrix (Fin p) (Fin p) ℝ) (colMat x) *
        reindexMat (Nat.mul_one p).symm rfl A =
      reindexMat rfl (Nat.mul_one q) (kronMat A (colMat x)) := by
  have hA : reindexMat (Nat.mul_one p).symm rfl A =
      reindexMat rfl (Nat.mul_one q) (kronMat A (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext ik j
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective ik
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    have hcast : Fin.cast (Nat.mul_one p) (finProdFinEquiv (i, (0 : Fin 1))) = i :=
      finProdFinEquiv_mul_one i 0
    have hj : Fin.cast (Nat.mul_one q).symm j = finProdFinEquiv (j, (0 : Fin 1)) := by
      ext; simp [finProdFinEquiv_apply_val]
    simp only [reindexMat_apply, hcast, hj, Fin.cast_refl, id_eq, kronMat_apply_finProdFinEquiv,
      Matrix.one_apply_eq, mul_one]
  rw [hA]
  have hmul := kronMat_mul_kronMat (1 : Matrix (Fin p) (Fin p) ℝ) (colMat x)
    A (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rw [Matrix.one_mul, Matrix.mul_one] at hmul
  ext ik j
  have hj : Fin.cast (Nat.mul_one q).symm j = finProdFinEquiv (j, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv_apply_val]
  simpa [Matrix.mul_apply, reindexMat_apply, hj] using congr_fun (congr_fun hmul ik)
    (finProdFinEquiv (j, 0))

/-- Vector action `(I_p ⊗ x) *ᵥ y = y ⊗ x` for `y : Fin p → ℝ` and `x : Fin t → ℝ`. -/
theorem kronMat_one_colMat_mulVec {p t : ℕ} (y : Fin p → ℝ) (x : Fin t → ℝ) :
    reindexMat rfl (Nat.mul_one p)
        (kronMat (1 : Matrix (Fin p) (Fin p) ℝ) (colMat x)) *ᵥ y =
      kronVec y x := by
  have hy : y = reindexVec (Nat.mul_one p) (kronVec y (fun _ : Fin 1 ↦ 1)) := by
    simpa using (kronVec_one y (fun _ : Fin 1 ↦ 1)).symm
  conv_lhs => rw [hy]
  rw [reindexMat_mulVec, reindexVec_rfl, kronMat_mulVec_kronVec, Matrix.one_mulVec]
  congr 1
  ext i; simp [mulVec, dotProduct, colMat]

/-- Triple matrix product vectorization identity:
`vecFlat (A * D * B) = (Bᵀ ⊗ A) *ᵥ vecFlat D`. -/
theorem vecFlat_mul_mul {p q s t : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin q) (Fin s) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) :
    vecFlat (A * D * B) = kronMat Bᵀ A *ᵥ vecFlat D := by
  rw [kronMat_def, vecFlat_def, vecFlat_def, submatrix_equiv_mulVec,
    Matrix.kronecker_mulVec_vec, transpose_transpose]

/-- Left-factor matrix product vectorization identity:
`vecFlat (A * D) = (I_s ⊗ A) *ᵥ vecFlat D`. -/
theorem vecFlat_mul {p q s : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin q) (Fin s) ℝ) :
    vecFlat (A * D) = kronMat (1 : Matrix (Fin s) (Fin s) ℝ) A *ᵥ vecFlat D := by
  simpa using vecFlat_mul_mul A D (1 : Matrix (Fin s) (Fin s) ℝ)

/-- Right-factor matrix product vectorization identity:
`vecFlat (A * D) = (Dᵀ ⊗ I_p) *ᵥ vecFlat A`. -/
theorem vecFlat_mul_right_one {p q s : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin q) (Fin s) ℝ) :
    vecFlat (A * D) = kronMat Dᵀ (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ vecFlat A := by
  simpa using vecFlat_mul_mul (1 : Matrix (Fin p) (Fin p) ℝ) A D

/-- Bilinear form vectorization identity: `u ⬝ᵥ (B *ᵥ x) = vecFlat B ⬝ᵥ (x ⊗ u)`. -/
theorem dotProduct_mulVec_eq_vecFlat_kronVec {s t : ℕ}
    (B : Matrix (Fin s) (Fin t) ℝ) (u : Fin s → ℝ) (x : Fin t → ℝ) :
    u ⬝ᵥ (B *ᵥ x) = vecFlat B ⬝ᵥ kronVec x u := by
  simp only [dotProduct, mulVec, vecFlat, kronVec, Function.comp_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, Matrix.vec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Vectorization of `rowMat x ⊗ I_m`:
`vecFlat (xᵀ ⊗ I_m) = x ⊗ vecFlat I_m` up to `1 * m = m` and associativity of multiplication. -/
theorem vecFlat_kronMat_rowMat_one {t : ℕ} (x : Fin t → ℝ) (m : ℕ) :
    vecFlat (reindexMat (Nat.one_mul m) rfl
        (kronMat (rowMat x) (1 : Matrix (Fin m) (Fin m) ℝ))) =
      reindexVec (Nat.mul_assoc t m m).symm
        (kronVec x (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))) := by
  ext idx
  obtain ⟨⟨jk, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective jk
  have hrow : Fin.cast (Nat.one_mul m).symm i = finProdFinEquiv ((0 : Fin 1), i) := by
    ext; simp [finProdFinEquiv_apply_val]
  have hassoc : Fin.cast (Nat.mul_assoc t m m)
      (finProdFinEquiv (finProdFinEquiv (j, k), i)) =
      finProdFinEquiv (j, finProdFinEquiv (k, i)) :=
    finProdFinEquiv_assoc_val j k i
  simp only [vecFlat_apply_finProdFinEquiv, reindexMat_apply, hrow, Fin.cast_refl, id_eq,
    kronMat_apply_finProdFinEquiv, rowMat_apply, reindexVec_apply, hassoc,
    kronVec_apply_finProdFinEquiv]

/-- Vectorization of a Kronecker product `A ⊗ B`:
`vecFlat (A ⊗ B) = (I_q ⊗ S_{p × t} ⊗ I_s) *ᵥ (vecFlat A ⊗ vecFlat B)` up to natural
associativity reindexing. -/
theorem vecFlat_kronMat {p q s t : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin s) (Fin t) ℝ) :
    vecFlat (kronMat A B) =
      reindexVec (by ring)
        (kronMat (kronMat (1 : Matrix (Fin q) (Fin q) ℝ) (perfectShuffle p t))
            (1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ
          reindexVec (by ring) (kronVec (vecFlat A) (vecFlat B))) := by
  ext idx
  obtain ⟨⟨jj, ii⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective jj
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective ii
  have hc₁ : Fin.cast (by ring : q * (t * p) * s = (q * t) * (p * s)).symm
      (finProdFinEquiv (finProdFinEquiv (j₁, j₂), finProdFinEquiv (i₁, i₂))) =
      finProdFinEquiv (finProdFinEquiv (j₁, finProdFinEquiv (j₂, i₁)), i₂) := by
    ext; simp only [Fin.val_cast, finProdFinEquiv_apply_val]; ring
  rw [vecFlat_apply_finProdFinEquiv, kronMat_apply_finProdFinEquiv, reindexVec_apply, hc₁]
  simp only [mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [kronMat_apply_finProdFinEquiv, Matrix.one_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (j₁, finProdFinEquiv (i₁, j₂)))]
  · rw [Finset.sum_eq_single i₂]
    · have hc₂ : Fin.cast (by ring : (q * p) * (t * s) = q * (p * t) * s).symm
          (finProdFinEquiv (finProdFinEquiv (j₁, finProdFinEquiv (i₁, j₂)), i₂)) =
          finProdFinEquiv (finProdFinEquiv (j₁, i₁), finProdFinEquiv (j₂, i₂)) := by
        ext; simp only [Fin.val_cast, finProdFinEquiv_apply_val]; ring
      simp [hc₂]
    · intro z _ hz; simp [Ne.symm hz]
    · intro hi₂; exact absurd (Finset.mem_univ i₂) hi₂
  · intro wxy _ hwxy
    obtain ⟨⟨w, xy⟩, rfl⟩ := finProdFinEquiv.surjective wxy
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective xy
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp only [kronMat_apply_finProdFinEquiv, Matrix.one_apply,
      perfectShuffle_apply_finProdFinEquiv]
    by_cases hw : j₁ = w
    · subst hw
      by_cases hxy : i₁ = x ∧ j₂ = y
      · rcases hxy with ⟨rfl, rfl⟩
        exact absurd rfl hwxy
      · rw [ite_eq_right hxy]; simp
    · simp [hw]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### 4. Repeated Kronecker powers, symmetric coefficients, polarization, and Proposition 1 -/

/-- Big-endian base-`n` equivalence `(Fin k → Fin n) ≃ Fin (n ^ k)` matching repeated flattened
Kronecker products `kronVec`. -/
def finTensorEquiv (n : ℕ) : (k : ℕ) → (Fin k → Fin n) ≃ Fin (n ^ k)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      invFun := fun _ i ↦ i.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun idx ↦ Fin.ext (Nat.lt_one_iff.mp idx.isLt).symm }
  | k + 1 =>
    (Fin.succFunEquiv (Fin n) k).trans
      (((finTensorEquiv n k).prodCongr (Equiv.refl (Fin n))).trans
        (finProdFinEquiv.trans (finCongr (pow_succ n k).symm)))

/-- Base case `k = 0` of `finTensorEquiv`. -/
@[grind =]
theorem finTensorEquiv_zero_apply (n : ℕ) (α : Fin 0 → Fin n) :
    finTensorEquiv n 0 α = ⟨0, Nat.one_pos⟩ := by rfl

/-- Step case `k + 1` of `finTensorEquiv` in terms of prefix `Fin.castSucc` and `Fin.last`. -/
theorem finTensorEquiv_succ_apply {n k : ℕ} (α : Fin (k + 1) → Fin n) :
    finTensorEquiv n (k + 1) α =
      Fin.cast (pow_succ n k).symm
        (finProdFinEquiv (finTensorEquiv n k (fun r ↦ α r.castSucc), α (Fin.last k))) := by
  rfl

/-- Inverse of `finTensorEquiv n (k + 1)` on `Fin.castSucc r`. -/
@[simp, grind =]
theorem finTensorEquiv_succ_symm_castSucc {n k : ℕ} (idx : Fin (n ^ (k + 1))) (r : Fin k) :
    (finTensorEquiv n (k + 1)).symm idx r.castSucc =
      (finTensorEquiv n k).symm (finProdFinEquiv.symm (Fin.cast (pow_succ n k) idx)).1 r := by
  obtain ⟨α, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx
  rw [Equiv.symm_apply_apply, finTensorEquiv_succ_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Inverse of `finTensorEquiv n (k + 1)` at `Fin.last k`. -/
@[simp, grind =]
theorem finTensorEquiv_succ_symm_last {n k : ℕ} (idx : Fin (n ^ (k + 1))) :
    (finTensorEquiv n (k + 1)).symm idx (Fin.last k) =
      (finProdFinEquiv.symm (Fin.cast (pow_succ n k) idx)).2 := by
  obtain ⟨α, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx
  rw [Equiv.symm_apply_apply, finTensorEquiv_succ_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    Equiv.symm_apply_apply]

/-- Splitting a multi-index via `Fin.append` corresponds under `finTensorEquiv` to
`finProdFinEquiv` composed with `Fin.cast (pow_add n i j).symm`. -/
theorem finTensorEquiv_append {n i j : ℕ} (α : Fin i → Fin n) (β : Fin j → Fin n) :
    finTensorEquiv n (i + j) (Fin.append α β) =
      Fin.cast (pow_add n i j).symm
        (finProdFinEquiv (finTensorEquiv n i α, finTensorEquiv n j β)) := by
  induction j with
  | zero =>
    have hβ : Fin.append α β = α := by
      ext r
      have hr : r = Fin.castAdd 0 r := rfl
      conv_lhs => rw [hr]
      rw [Fin.append_left]
    ext
    change (finTensorEquiv n i (Fin.append α β)).val =
      (finProdFinEquiv (finTensorEquiv n i α, finTensorEquiv n 0 β)).val
    rw [hβ, finProdFinEquiv_apply_val, finTensorEquiv_zero_apply]
    simp
  | succ j ih =>
    have happ : (fun r : Fin (i + j) ↦ Fin.append α β r.castSucc) =
        Fin.append α (fun r : Fin j ↦ β r.castSucc) := by
      ext r
      refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
      · have h1 : (Fin.castAdd j r₁).castSucc = Fin.castAdd (j + 1) r₁ := by ext; rfl
        rw [h1, Fin.append_left, Fin.append_left]
      · have h2 : (Fin.natAdd i r₂).castSucc = Fin.natAdd i r₂.castSucc := by ext; simp
        rw [h2, Fin.append_right, Fin.append_right]
    have hlast : Fin.append α β (Fin.last (i + j)) = β (Fin.last j) := by
      have hl : Fin.last (i + j) = Fin.natAdd i (Fin.last j) := by ext; simp
      rw [hl, Fin.append_right]
    have hstep := finTensorEquiv_succ_apply (n := n) (k := i + j)
      (fun r : Fin ((i + j) + 1) ↦ Fin.append α β r)
    ext
    change (finTensorEquiv n ((i + j) + 1) (fun r ↦ Fin.append α β r)).val = _
    rw [hstep, happ, hlast, ih]
    simp only [Fin.val_cast, finProdFinEquiv_apply_val, finTensorEquiv_succ_apply]
    ring

/-- Left projection of `(finTensorEquiv n (i + j)).symm` along `Fin.castAdd j`. -/
theorem finTensorEquiv_add_symm_castAdd {n i j : ℕ} (idx : Fin (n ^ (i + j))) (r : Fin i) :
    (finTensorEquiv n (i + j)).symm idx (Fin.castAdd j r) =
      (finTensorEquiv n i).symm (finProdFinEquiv.symm (Fin.cast (pow_add n i j) idx)).1 r := by
  obtain ⟨⟨u, v⟩, huv⟩ := finProdFinEquiv.surjective (Fin.cast (pow_add n i j) idx)
  obtain ⟨α, rfl⟩ := (finTensorEquiv n i).surjective u
  obtain ⟨β, rfl⟩ := (finTensorEquiv n j).surjective v
  have hidx : idx = finTensorEquiv n (i + j) (Fin.append α β) := by
    rw [finTensorEquiv_append]; ext; simpa using congr_arg Fin.val huv.symm
  rw [← huv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hidx, Equiv.symm_apply_apply,
    Fin.append_left]

/-- Right projection of `(finTensorEquiv n (i + j)).symm` along `Fin.natAdd i`. -/
theorem finTensorEquiv_add_symm_natAdd {n i j : ℕ} (idx : Fin (n ^ (i + j))) (r : Fin j) :
    (finTensorEquiv n (i + j)).symm idx (Fin.natAdd i r) =
      (finTensorEquiv n j).symm (finProdFinEquiv.symm (Fin.cast (pow_add n i j) idx)).2 r := by
  obtain ⟨⟨u, v⟩, huv⟩ := finProdFinEquiv.surjective (Fin.cast (pow_add n i j) idx)
  obtain ⟨α, rfl⟩ := (finTensorEquiv n i).surjective u
  obtain ⟨β, rfl⟩ := (finTensorEquiv n j).surjective v
  have hidx : idx = finTensorEquiv n (i + j) (Fin.append α β) := by
    rw [finTensorEquiv_append]; ext; simpa using congr_arg Fin.val huv.symm
  rw [← huv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hidx, Equiv.symm_apply_apply,
    Fin.append_right]

/-- Multilinear flattened Kronecker product `a_0 ⊗ a_1 ⊗ ⋯ ⊗ a_{k-1} : Fin (n ^ k) → ℝ`. -/
def multiKron {n k : ℕ} (a : Fin k → Fin n → ℝ) : Fin (n ^ k) → ℝ :=
  fun idx ↦ ∏ r : Fin k, a r ((finTensorEquiv n k).symm idx r)

/-- Definitional expansion of `multiKron`. -/
theorem multiKron_def {n k : ℕ} (a : Fin k → Fin n → ℝ) :
    multiKron a = fun idx ↦ ∏ r : Fin k, a r ((finTensorEquiv n k).symm idx r) := by rfl

/-- Coordinate evaluation of `multiKron` at `finTensorEquiv n k α`. -/
@[simp, grind =]
theorem multiKron_apply_finTensorEquiv {n k : ℕ} (a : Fin k → Fin n → ℝ) (α : Fin k → Fin n) :
    multiKron a (finTensorEquiv n k α) = ∏ r : Fin k, a r (α r) := by
  simp [multiKron]

/-- Concatenation of factor families in `multiKron` corresponds to `kronVec` up to `pow_add`. -/
theorem kronVec_multiKron {n i j : ℕ} (a : Fin i → Fin n → ℝ) (b : Fin j → Fin n → ℝ) :
    kronVec (multiKron a) (multiKron b) =
      reindexVec (pow_add n i j) (multiKron (Fin.append a b)) := by
  ext uv
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective uv
  obtain ⟨α, rfl⟩ := (finTensorEquiv n i).surjective u
  obtain ⟨β, rfl⟩ := (finTensorEquiv n j).surjective v
  have hc : Fin.cast (pow_add n i j).symm
      (finProdFinEquiv (finTensorEquiv n i α, finTensorEquiv n j β)) =
      finTensorEquiv n (i + j) (Fin.append α β) :=
    (finTensorEquiv_append α β).symm
  rw [kronVec_apply_finProdFinEquiv, reindexVec_apply, hc, multiKron_apply_finTensorEquiv,
    multiKron_apply_finTensorEquiv, multiKron_apply_finTensorEquiv, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Repeated Kronecker power `x^{[k]} = x ⊗ ⋯ ⊗ x : Fin (n ^ k) → ℝ`. -/
def kronPow {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : Fin (n ^ k) → ℝ :=
  multiKron fun _ ↦ x

/-- Definitional expansion of `kronPow`. -/
theorem kronPow_def {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    kronPow x k = multiKron fun _ ↦ x := by rfl

/-- Coordinate evaluation of `kronPow x k` at `finTensorEquiv n k α`. -/
@[simp, grind =]
theorem kronPow_apply_finTensorEquiv {n k : ℕ} (x : Fin n → ℝ) (α : Fin k → Fin n) :
    kronPow x k (finTensorEquiv n k α) = ∏ r : Fin k, x (α r) := by
  simp [kronPow]

/-- Zeroth Kronecker power `x^{[0]}` is the constant vector `1` on `Fin (n ^ 0) = Fin 1`. -/
@[simp, grind =]
theorem kronPow_zero {n : ℕ} (x : Fin n → ℝ) :
    kronPow x 0 = fun _ ↦ 1 := by
  ext idx; simp [kronPow, multiKron]

/-- First Kronecker power `x^{[1]}` equals `x` up to `n ^ 1 = n`. -/
@[simp, grind =]
theorem kronPow_one {n : ℕ} (x : Fin n → ℝ) :
    reindexVec (pow_one n) (kronPow x 1) = x := by
  ext i
  have hi : Fin.cast (pow_one n).symm i = finTensorEquiv n 1 (fun _ ↦ i) := by
    ext
    rw [Fin.val_cast, finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_zero_apply]
    simp
  rw [reindexVec_apply, hi, kronPow_apply_finTensorEquiv, Fin.prod_univ_one]

/-- Successor law for `kronPow`: `x^{[k + 1]} = x^{[k]} ⊗ x` up to `n ^ k * n = n ^ (k + 1)`. -/
theorem kronPow_succ {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    kronPow x (k + 1) = reindexVec (pow_succ n k).symm (kronVec (kronPow x k) x) := by
  ext idx
  obtain ⟨α, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx
  rw [kronPow_apply_finTensorEquiv, finTensorEquiv_succ_apply, reindexVec_apply,
    Fin.cast_cast, Fin.cast_refl, id_eq, kronVec_apply_finProdFinEquiv,
    kronPow_apply_finTensorEquiv, Fin.prod_univ_castSucc]

/-- Multiplicativity of `kronPow` under `kronVec`:
`x^{[i]} ⊗ x^{[j]} = x^{[i + j]}` up to `pow_add n i j`. -/
theorem kronVec_kronPow {n : ℕ} (x : Fin n → ℝ) (i j : ℕ) :
    kronVec (kronPow x i) (kronPow x j) = reindexVec (pow_add n i j) (kronPow x (i + j)) := by
  rw [kronPow_def, kronPow_def, kronVec_multiKron, kronPow_def]
  congr 2
  ext r; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r

/-- A monomial coefficient vector `w : Fin (n ^ k) → ℝ` is symmetric if `w ⬝ᵥ (a_0 ⊗ ⋯ ⊗ a_{k-1})`
is invariant under all permutations `σ : Equiv.Perm (Fin k)` of the factor vectors `a_r`. -/
def IsSymmetricCoeff {n k : ℕ} (w : Fin (n ^ k) → ℝ) : Prop :=
  ∀ (a : Fin k → Fin n → ℝ) (σ : Equiv.Perm (Fin k)),
    w ⬝ᵥ multiKron a = w ⬝ᵥ multiKron (fun r ↦ a (σ r))

/-- Definitional expansion of `IsSymmetricCoeff`. -/
theorem isSymmetricCoeff_def {n k : ℕ} (w : Fin (n ^ k) → ℝ) :
    IsSymmetricCoeff w ↔
      ∀ (a : Fin k → Fin n → ℝ) (σ : Equiv.Perm (Fin k)),
        w ⬝ᵥ multiKron a = w ⬝ᵥ multiKron (fun r ↦ a (σ r)) :=
  Iff.rfl

private lemma multiKron_single {n k : ℕ} (α : Fin k → Fin n) :
    multiKron (fun r ↦ Pi.single (α r) (1 : ℝ)) = Pi.single (finTensorEquiv n k α) 1 := by
  ext idx
  obtain ⟨β, rfl⟩ := (finTensorEquiv n k).surjective idx
  rw [multiKron_apply_finTensorEquiv]
  by_cases h : β = α
  · subst h
    simp
  · have hex : ∃ r, β r ≠ α r := Function.ne_iff.mp h
    obtain ⟨r₀, hr₀⟩ := hex
    have hne : finTensorEquiv n k β ≠ finTensorEquiv n k α := fun heq ↦
      h ((finTensorEquiv n k).injective heq)
    rw [Pi.single_eq_of_ne hne]
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

/-- Coordinate characterization of `IsSymmetricCoeff`: `w` is symmetric if and only if its entries
in multi-index coordinates are invariant under all permutations `Equiv.Perm (Fin k)`. -/
theorem isSymmetricCoeff_iff_perm {n k : ℕ} {w : Fin (n ^ k) → ℝ} :
    IsSymmetricCoeff w ↔
      ∀ (α : Fin k → Fin n) (σ : Equiv.Perm (Fin k)),
        w (finTensorEquiv n k α) = w (finTensorEquiv n k (α ∘ σ)) := by
  constructor
  · intro hw α σ
    have h := hw (fun r ↦ Pi.single (α r) (1 : ℝ)) σ
    have h1 : multiKron (fun r ↦ Pi.single (α (σ r)) (1 : ℝ)) =
        Pi.single (finTensorEquiv n k (α ∘ σ)) 1 :=
      multiKron_single (α ∘ σ)
    rw [multiKron_single, h1, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    exact h
  · intro hw a σ
    simp only [dotProduct]
    rw [← (finTensorEquiv n k).sum_comp, ← (finTensorEquiv n k).sum_comp]
    simp only [multiKron_apply_finTensorEquiv]
    let e : (Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.arrowCongr σ (Equiv.refl (Fin n))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have he : e α = α ∘ σ.symm := rfl
    rw [he, hw (α ∘ σ.symm) σ]
    have hcan : (α ∘ σ.symm) ∘ σ = α := by ext r; simp
    rw [hcan]
    congr 1
    simpa using (Equiv.prod_comp σ fun r ↦ a r (α (σ.symm r))).symm

/-- Every repeated Kronecker power `kronPow x k` is a symmetric coefficient vector. -/
theorem isSymmetricCoeff_kronPow {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    IsSymmetricCoeff (kronPow x k) := by
  rw [isSymmetricCoeff_iff_perm]
  intro α σ
  rw [kronPow_apply_finTensorEquiv, kronPow_apply_finTensorEquiv]
  exact (Equiv.prod_comp σ fun r ↦ x (α r)).symm

/-- Symmetrization operator averaging a coefficient vector `w : Fin (n ^ k) → ℝ` over all
permutations `σ : Equiv.Perm (Fin k)` of the tensor slots. -/
noncomputable def symmetrizeCoeff {n k : ℕ} (w : Fin (n ^ k) → ℝ) : Fin (n ^ k) → ℝ :=
  fun idx ↦
    ((Nat.factorial k : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin k), w (finTensorEquiv n k ((finTensorEquiv n k).symm idx ∘ σ))

/-- Definitional expansion of `symmetrizeCoeff`. -/
theorem symmetrizeCoeff_def {n k : ℕ} (w : Fin (n ^ k) → ℝ) :
    symmetrizeCoeff w = fun idx ↦
      ((Nat.factorial k : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin k),
          w (finTensorEquiv n k ((finTensorEquiv n k).symm idx ∘ σ)) := by rfl

/-- Coordinate evaluation of `symmetrizeCoeff` at `finTensorEquiv n k α`. -/
@[simp, grind =]
theorem symmetrizeCoeff_apply_finTensorEquiv {n k : ℕ} (w : Fin (n ^ k) → ℝ)
    (α : Fin k → Fin n) :
    symmetrizeCoeff w (finTensorEquiv n k α) =
      ((Nat.factorial k : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin k), w (finTensorEquiv n k (α ∘ σ)) := by
  simp [symmetrizeCoeff]

/-- `symmetrizeCoeff w` is always symmetric. -/
theorem isSymmetricCoeff_symmetrizeCoeff {n k : ℕ} (w : Fin (n ^ k) → ℝ) :
    IsSymmetricCoeff (symmetrizeCoeff w) := by
  rw [isSymmetricCoeff_iff_perm]
  intro α τ
  rw [symmetrizeCoeff_apply_finTensorEquiv, symmetrizeCoeff_apply_finTensorEquiv]
  congr 1
  exact (Fintype.sum_equiv (Equiv.mulLeft τ)
    (fun σ ↦ w (finTensorEquiv n k ((α ∘ τ) ∘ σ)))
    (fun σ ↦ w (finTensorEquiv n k (α ∘ σ)))
    fun σ ↦ rfl).symm

/-- `symmetrizeCoeff` fixes every already symmetric coefficient vector `w`. -/
theorem IsSymmetricCoeff.symmetrizeCoeff_eq {n k : ℕ} {w : Fin (n ^ k) → ℝ}
    (hw : IsSymmetricCoeff w) : symmetrizeCoeff w = w := by
  have hperm := isSymmetricCoeff_iff_perm.mp hw
  ext idx
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx
  rw [symmetrizeCoeff_apply_finTensorEquiv]
  have hsum : (∑ σ : Equiv.Perm (Fin k), w (finTensorEquiv n k (α ∘ σ))) =
      ∑ _ : Equiv.Perm (Fin k), w (finTensorEquiv n k α) :=
    Finset.sum_congr rfl fun σ _ ↦ (hperm α σ).symm
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- `symmetrizeCoeff` is idempotent. -/
@[simp, grind =]
theorem symmetrizeCoeff_symmetrizeCoeff {n k : ℕ} (w : Fin (n ^ k) → ℝ) :
    symmetrizeCoeff (symmetrizeCoeff w) = symmetrizeCoeff w :=
  (isSymmetricCoeff_symmetrizeCoeff w).symmetrizeCoeff_eq

/-- Symmetrizing `w` preserves the homogeneous polynomial value `w ⬝ᵥ kronPow x k` for all `x`. -/
@[simp, grind =]
theorem symmetrizeCoeff_dotProduct_kronPow {n k : ℕ} (w : Fin (n ^ k) → ℝ) (x : Fin n → ℝ) :
    symmetrizeCoeff w ⬝ᵥ kronPow x k = w ⬝ᵥ kronPow x k := by
  simp only [dotProduct]
  rw [← (finTensorEquiv n k).sum_comp, ← (finTensorEquiv n k).sum_comp]
  simp only [symmetrizeCoeff_apply_finTensorEquiv, kronPow_apply_finTensorEquiv]
  have hpull : (∑ α : Fin k → Fin n,
        ((Nat.factorial k : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), w (finTensorEquiv n k (α ∘ σ))) *
          ∏ r : Fin k, x (α r)) =
      (Nat.factorial k : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin k),
          ∑ α : Fin k → Fin n, w (finTensorEquiv n k (α ∘ σ)) * ∏ r : Fin k, x (α r) := by
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hpull]
  have heach : ∀ σ : Equiv.Perm (Fin k),
      (∑ α : Fin k → Fin n, w (finTensorEquiv n k (α ∘ σ)) * ∏ r : Fin k, x (α r)) =
        ∑ α : Fin k → Fin n, w (finTensorEquiv n k α) * ∏ r : Fin k, x (α r) := by
    intro σ
    let e : (Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.arrowCongr σ (Equiv.refl (Fin n))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcan : (e α) ∘ σ = α := by ext r; simp [e]
    rw [hcan]
    congr 1
    exact Equiv.prod_comp σ.symm fun r ↦ x (α r)
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Auxiliary polarization operator recovering `(Nat.factorial k : ℝ) * (symmetrizeCoeff w) α`
by finite differences over subsets of `Fin k`. -/
private theorem polarization_sum_kronPow {n k : ℕ} (w : Fin (n ^ k) → ℝ) (α : Fin k → Fin n) :
    (∑ s : Finset (Fin k),
        (-1 : ℝ) ^ (k - s.card) *
          (w ⬝ᵥ kronPow (∑ r ∈ s, (Pi.single (α r) (1 : ℝ) : Fin n → ℝ)) k)) =
      (Nat.factorial k : ℝ) * symmetrizeCoeff w (finTensorEquiv n k α) := by
  simp only [dotProduct, ← (finTensorEquiv n k).sum_comp, kronPow_apply_finTensorEquiv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hprod : ∀ (s : Finset (Fin k)) (β : Fin k → Fin n),
      (∏ r : Fin k, (∑ q ∈ s, (Pi.single (α q) (1 : ℝ) : Fin n → ℝ)) (β r)) =
        ∑ f : Fin k → Fin k, if (∀ r, f r ∈ s) ∧ β = α ∘ f then (1 : ℝ) else 0 := by
    intro s β
    have h1 : ∀ r : Fin k, (∑ q ∈ s, (Pi.single (α q) (1 : ℝ) : Fin n → ℝ)) (β r) =
        ∑ q : Fin k, if q ∈ s ∧ β r = α q then (1 : ℝ) else 0 := by
      intro r
      rw [Finset.sum_apply]
      symm
      calc
        (∑ q : Fin k, if q ∈ s ∧ β r = α q then (1 : ℝ) else 0) =
            ∑ q : Fin k, if q ∈ s then (if β r = α q then (1 : ℝ) else 0) else 0 :=
          Finset.sum_congr rfl fun q _ ↦ by by_cases hq : q ∈ s <;> simp [hq]
        _ = ∑ q ∈ Finset.univ.filter (fun q ↦ q ∈ s), (if β r = α q then (1 : ℝ) else 0) := by
          rw [← Finset.sum_filter]
        _ = ∑ q ∈ s, (Pi.single (α q) (1 : ℝ) : Fin n → ℝ) (β r) := by
          have hfil : Finset.univ.filter (fun q ↦ q ∈ s) = s := by ext q; simp
          rw [hfil]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hβα : β r = α q
          · simp [hβα]
          · simp [hβα, Pi.single_eq_of_ne]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : (∀ r, f r ∈ s) ∧ β = α ∘ f
    · rcases hf with ⟨hfs, rfl⟩
      rw [ite_eq_left ⟨hfs, rfl⟩]
      exact Finset.prod_eq_one fun r _ ↦ by simp [hfs r]
    · rw [ite_eq_right hf]
      have hnot : ∃ r, ¬(f r ∈ s ∧ β r = α (f r)) := by
        by_contra hall
        push Not at hall
        exact hf ⟨fun r ↦ (hall r).1, funext fun r ↦ (hall r).2⟩
      obtain ⟨r₀, hr₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  simp_rw [hprod, Finset.mul_sum]
  have hswap : (∑ x : Fin k → Fin n, ∑ i : Finset (Fin k), ∑ i_1 : Fin k → Fin k,
      (-1 : ℝ) ^ (k - i.card) *
        (w (finTensorEquiv n k x) * if (∀ r, i_1 r ∈ i) ∧ x = α ∘ i_1 then 1 else 0)) =
      ∑ f : Fin k → Fin k, w (finTensorEquiv n k (α ∘ f)) *
        ∑ s : Finset (Fin k), if (∀ r, f r ∈ s) then (-1 : ℝ) ^ (k - s.card) else 0 := by
    calc
      _ = ∑ x : Fin k → Fin n, ∑ f : Fin k → Fin k, ∑ s : Finset (Fin k),
            (-1 : ℝ) ^ (k - s.card) *
              (w (finTensorEquiv n k x) * if (∀ r, f r ∈ s) ∧ x = α ∘ f then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ f : Fin k → Fin k, ∑ x : Fin k → Fin n, ∑ s : Finset (Fin k),
            (-1 : ℝ) ^ (k - s.card) *
              (w (finTensorEquiv n k x) * if (∀ r, f r ∈ s) ∧ x = α ∘ f then 1 else 0) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_eq_single (α ∘ f)]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hfs : ∀ r, f r ∈ s <;> simp [hfs, mul_comm]
          · intro β _ hβ
            exact Finset.sum_eq_zero fun s _ ↦ by simp [hβ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hswap]
  have hIE : ∀ f : Fin k → Fin k,
      (∑ s : Finset (Fin k), if (∀ r, f r ∈ s) then (-1 : ℝ) ^ (k - s.card) else 0) =
        if Function.Bijective f then 1 else 0 := by
    intro f
    let im : Finset (Fin k) := Finset.univ.image f
    have him : ∀ s : Finset (Fin k), (∀ r, f r ∈ s) ↔ im ⊆ s := by
      intro s; simp [im, Finset.image_subset_iff]
    simp_rw [him]
    by_cases hbij : Function.Bijective f
    · rw [ite_eq_left hbij]
      have him_univ : im = Finset.univ := by
        ext q; simp only [im, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ hbij.2 q⟩
      rw [him_univ, Finset.sum_eq_single Finset.univ]
      · simp
      · intro s _ hs
        have hnsub : ¬Finset.univ ⊆ s := fun hsub ↦
          hs (Finset.eq_univ_of_forall fun x ↦ hsub (by simp))
        simp [hnsub]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hbij]
      have hex : ∃ q₀ : Fin k, q₀ ∉ im := by
        by_contra hall
        push Not at hall
        have hsurj : Function.Surjective f := fun q ↦ by
          simpa [im] using hall q
        exact hbij ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      obtain ⟨q₀, hq₀⟩ := hex
      let toggle : Finset (Fin k) ≃ Finset (Fin k) :=
        { toFun := fun s ↦ if q₀ ∈ s then s.erase q₀ else insert q₀ s
          invFun := fun s ↦ if q₀ ∈ s then s.erase q₀ else insert q₀ s
          left_inv := fun s ↦ by
            by_cases h : q₀ ∈ s
            · simp [h, Finset.insert_erase h]
            · simp [h, Finset.erase_insert h]
          right_inv := fun s ↦ by
            by_cases h : q₀ ∈ s
            · simp [h, Finset.insert_erase h]
            · simp [h, Finset.erase_insert h] }
      have hsum_neg : (∑ s : Finset (Fin k),
            if im ⊆ s then (-1 : ℝ) ^ (k - s.card) else 0) =
          -(∑ s : Finset (Fin k), if im ⊆ s then (-1 : ℝ) ^ (k - s.card) else 0) := by
        conv_lhs => rw [← toggle.sum_comp]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have him_toggle : im ⊆ toggle s ↔ im ⊆ s := by
          constructor <;> intro hsub x hx
          · have hxq : x ≠ q₀ := fun heq ↦ hq₀ (heq ▸ hx)
            have hxt := hsub hx
            by_cases h : q₀ ∈ s <;> simpa [toggle, h, hxq] using hxt
          · have hxq : x ≠ q₀ := fun heq ↦ hq₀ (heq ▸ hx)
            have hxs := hsub hx
            by_cases h : q₀ ∈ s <;> simp [toggle, h, hxq, hxs]
        by_cases hsub : im ⊆ s
        · rw [ite_eq_left (him_toggle.mpr hsub), ite_eq_left hsub]
          by_cases hq : q₀ ∈ s
          · have hcard : (toggle s).card = s.card - 1 := by
              simp [toggle, hq, Finset.card_erase_of_mem]
            have hsk : s.card ≤ k := by simpa using Finset.card_le_univ s
            have hspos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨q₀, hq⟩
            have hexp : k - (toggle s).card = (k - s.card) + 1 := by omega
            rw [hexp, pow_succ]; ring
          · have hcard : (toggle s).card = s.card + 1 := by simp [toggle, hq]
            have hlt : s.card < k := by
              have hle : (insert q₀ s).card ≤ k := by
                simpa using Finset.card_le_univ (insert q₀ s)
              rw [Finset.card_insert_of_notMem hq] at hle
              omega
            have hexp : k - s.card = (k - (toggle s).card) + 1 := by omega
            rw [hexp, pow_succ]; ring
        · rw [ite_eq_right (mt him_toggle.mp hsub), ite_eq_right hsub, neg_zero]
      linarith
  simp_rw [hIE, mul_ite, mul_one, mul_zero]
  rw [symmetrizeCoeff_apply_finTensorEquiv]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun f₁ _ f₂ _ heq ↦ funext fun r ↦ congr_arg (fun σ : Equiv.Perm (Fin k) ↦ σ r) heq)
    (fun σ _ ↦ ⟨⇑σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Polarization theorem for homogeneous Kronecker monomials**: two coefficient vectors
`u, w : Fin (n ^ k) → ℝ` define the same polynomial function `x ↦ u ⬝ᵥ kronPow x k` on `Fin n → ℝ`
if and only if their symmetrizations `symmetrizeCoeff u` and `symmetrizeCoeff w` are equal. -/
theorem forall_dotProduct_kronPow_eq_iff_symmetrizeCoeff_eq {n k : ℕ}
    (u w : Fin (n ^ k) → ℝ) :
    (∀ x : Fin n → ℝ, u ⬝ᵥ kronPow x k = w ⬝ᵥ kronPow x k) ↔
      symmetrizeCoeff u = symmetrizeCoeff w := by
  constructor
  · intro h
    ext idx
    obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx
    have hp_u := polarization_sum_kronPow u α
    have hp_w := polarization_sum_kronPow w α
    have hsum : (∑ s : Finset (Fin k),
          (-1 : ℝ) ^ (k - s.card) *
            (u ⬝ᵥ kronPow (∑ r ∈ s, (Pi.single (α r) (1 : ℝ) : Fin n → ℝ)) k)) =
        ∑ s : Finset (Fin k),
          (-1 : ℝ) ^ (k - s.card) *
            (w ⬝ᵥ kronPow (∑ r ∈ s, (Pi.single (α r) (1 : ℝ) : Fin n → ℝ)) k) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [h]
    rw [hp_u, hp_w] at hsum
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact mul_left_cancel₀ hfac hsum
  · intro h x
    rw [← symmetrizeCoeff_dotProduct_kronPow u x, ← symmetrizeCoeff_dotProduct_kronPow w x, h]

/-- Uniqueness of symmetric monomial coefficients: if `u` and `w` are both symmetric and agree on
`kronPow x k` for all `x`, then `u = w`. -/
theorem IsSymmetricCoeff.eq_of_forall_dotProduct_kronPow_eq {n k : ℕ}
    {u w : Fin (n ^ k) → ℝ} (hu : IsSymmetricCoeff u) (hw : IsSymmetricCoeff w)
    (h : ∀ x : Fin n → ℝ, u ⬝ᵥ kronPow x k = w ⬝ᵥ kronPow x k) : u = w := by
  rw [← hu.symmetrizeCoeff_eq, ← hw.symmetrizeCoeff_eq]
  exact (forall_dotProduct_kronPow_eq_iff_symmetrizeCoeff_eq u w).mp h

private lemma finTensorEquiv_cast_val {n a b : ℕ} (h : a = b) (γ : Fin a → Fin n) :
    (finTensorEquiv n a γ).val = (finTensorEquiv n b (γ ∘ Fin.cast h.symm)).val := by
  subst h; rfl

/-- Block-rotation invariance of symmetric coefficients under `perfectShuffle (n ^ j) (n ^ i)`:
for any `i, j : ℕ` with `i + j = k` and any symmetric coefficient `w : Fin (n ^ k) → ℝ`,
`S_{n^j × n^i} *ᵥ w = w` up to `n ^ j * n ^ i = n ^ k` and `n ^ i * n ^ j = n ^ k`. -/
theorem IsSymmetricCoeff.perfectShuffle_mulVec_eq {n k i j : ℕ} {w : Fin (n ^ k) → ℝ}
    (hw : IsSymmetricCoeff w) (hij : i + j = k) :
    reindexVec ((pow_add n i j).symm.trans (congr_arg (n ^ ·) hij))
        (perfectShuffle (n ^ j) (n ^ i) *ᵥ
          reindexVec ((congr_arg (n ^ ·) hij.symm).trans (Nat.add_comm i j ▸ pow_add n j i)) w) =
      w := by
  subst hij
  have hperm := isSymmetricCoeff_iff_perm.mp hw
  ext idx
  obtain ⟨γ, rfl⟩ := (finTensorEquiv n (i + j)).surjective idx
  let α : Fin i → Fin n := fun r ↦ γ (Fin.castAdd j r)
  let β : Fin j → Fin n := fun r ↦ γ (Fin.natAdd i r)
  have hγ : γ = Fin.append α β := (Fin.append_castAdd_natAdd (f := γ)).symm
  rw [hγ, finTensorEquiv_append, reindexVec_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  have hmul : ∀ v : Fin (n ^ j * n ^ i) → ℝ,
      (perfectShuffle (n ^ j) (n ^ i) *ᵥ v)
        (finProdFinEquiv (finTensorEquiv n i α, finTensorEquiv n j β)) =
        v (finProdFinEquiv (finTensorEquiv n j β, finTensorEquiv n i α)) := by
    intro v
    simp only [mulVec, dotProduct]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [perfectShuffle_apply_finProdFinEquiv]
    rw [Finset.sum_eq_single (finTensorEquiv n j β)]
    · rw [Finset.sum_eq_single (finTensorEquiv n i α)]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro u _ hu
      exact Finset.sum_eq_zero fun v' _ ↦ by simp [Ne.symm hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hmul, reindexVec_apply]
  have hcast_ji :
      Fin.cast ((congr_arg (n ^ ·) rfl).trans (Nat.add_comm i j ▸ pow_add n j i)).symm
        (finProdFinEquiv (finTensorEquiv n j β, finTensorEquiv n i α)) =
        finTensorEquiv n (i + j) (Fin.append β α ∘ Fin.cast (Nat.add_comm i j)) := by
    ext
    have happ := finTensorEquiv_append β α
    have hval := finTensorEquiv_cast_val (Nat.add_comm j i) (Fin.append β α)
    simp [finProdFinEquiv_apply_val, ← hval, happ]
  rw [hcast_ji, ← finTensorEquiv_append]
  let ρ : Equiv.Perm (Fin (i + j)) :=
    (finCongr (Nat.add_comm i j)).trans finAddFlip.symm
  have hρ : (Fin.append β α ∘ Fin.cast (Nat.add_comm i j)) = Fin.append α β ∘ ρ := by
    funext r
    have hfin : Fin.cast (Nat.add_comm i j) r = finAddFlip (ρ r) := by
      simp [ρ, finCongr]
    rw [Function.comp_apply, Function.comp_apply, hfin]
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) (ρ r)
    · rw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
    · rw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]
  rw [hρ]
  exact (hperm (Fin.append α β) ρ).symm

end Papers.arxiv_2408_08970
