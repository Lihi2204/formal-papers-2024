module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Carini, Isabella Furci, Sara
   Sommariva, "Sparse optimization for estimating the cross-power spectrum in linear inverse
   models : from theory to the application in brain connectivity", arXiv:2411.19225 (v1),
   https://arxiv.org/abs/2411.19225. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Smart Kronecker Matrix-Vector Multiplication

Formalization of Section 4 of Laura Carini, Isabella Furci, and Sara Sommariva,
*Sparse optimization for estimating the cross-power spectrum in linear inverse models : from
theory to the application in brain connectivity* (`arXiv:2411.19225v1`), in Lean with standard
axioms.

## Main declarations

* `kronecker_self_eq_mul`, `flatKron`, `flatKron_mul`, `flatKron_kronecker_self`: mixed-product
  factorization `G ⊗ₖ G = (G ⊗ₖ 1) * (1 ⊗ₖ G)` over any semiring and row-major `finProdFinEquiv`
  flattening to `Fin (a * b) × Fin (c * d)`.
* `kroneckerComm_mul_one_kronecker_mul`, `xiRow`, `xiCol`, `xiColPerm`: Kronecker commutation for
  `(1 ⊗ₖ G)` and the 0-based index permutations matching `finProdFinEquiv ∘ Prod.swap ∘ symm`.
* `IsPermMatrix`, `paperPRow`, `paperPCol`, `prop_permutation_explicit`, `prop_permutation`:
  permutation matrices and the flat Kronecker commutation identity `G ⊗ₖ 1 = P₁ * (1 ⊗ₖ G) * P₂`
  with `P₁ = paperPRow m` and `P₂ = (paperPCol m n)ᵀ`.
* `prop_permutation_proof_counterexample`: explicit `2 × 3` real counterexample demonstrating
  that omitting the transpose on `paperPCol` fails at entry `(0, 1)`.
* `smartKronStep1`, `smartKronStep2`, `smartKronStep3`, `smartKronStep4`, `smartKronMulVec`,
  `smartKronMulVec_eq_mulVec`, `smartKronMulVec_transpose_eq_mulVec`: matrix-free smart product
  algorithm computing `(G ⊗ₖ G) *ᵥ x` and `(Gᵀ ⊗ₖ Gᵀ) *ᵥ x`.
* `smartKronMulOps`, `smartKronAddOps`, `smartKronTotalOps`, `smartKronMulOps_le_two_mul_max`,
  `smartKronMulOps_le_of_le`, `smartKronMulOps_le_of_ge`, `smartKronMulOps_lt_sq`: exact operation
  counts, `2 * max m n * (m * n)` upper bound, `m ≤ n` / `n ≤ m` specializations, and strict
  speedup over `(m * n) ^ 2`.

## Source correspondence

Formalizes Section 4 of `arXiv:2411.19225v1`:
* Eq.: `kronecker_self_eq_mul`, `flatKron_kronecker_self`.
* Proposition 4.1: `kroneckerComm_mul_one_kronecker_mul`,
  `xiRow`, `xiCol`, `IsPermMatrix`, `paperPRow`, `paperPCol`, `prop_permutation_explicit`,
  `prop_permutation`.
* Algorithm 2: `smartKronStep1`, `smartKronStep2`, `smartKronStep3`,
  `smartKronStep4`, `smartKronMulVec`.
* Theorem 4.1: `smartKronMulVec_eq_mulVec`, `smartKronMulOps`,
  `smartKronAddOps`, `smartKronMulOps_le_two_mul_max`, `smartKronMulOps_lt_sq`.
* Remark 4.1: `smartKronMulVec_transpose_eq_mulVec`, `smartKronMulOps_comm`,
  `smartKronMulOps_le_of_le`, `smartKronMulOps_le_of_ge`. Note that Remark 4.1 describes
  `m ∝ 10^2` sensors and `n ∝ 10^3` cortical locations while writing `n ≪ m` and `O(m^2 n)`;
  both `m ≤ n` (`2 * m * n ^ 2`) and `n ≤ m` (`2 * m ^ 2 * n`) cases are proved explicitly.

## Formalization Notes

* Proof of Proposition 4.1, Eq. and Eq., `arXiv:2411.19225v1`: the matrix `P_{nm}` is defined
  with columns
  `e_{ξ_c(j)}`. Right-multiplying `(I_m ⊗ G)` by `P_{nm}` selects column `ξ_c(j)` at output column
  `j`, whereas transforming `(I_m ⊗ G)` into `(G ⊗ I_m)` requires selecting column `ξ_c⁻¹(j)` at
  output column `j`, i.e., right-multiplying by `P_{nm}ᵀ` rather than `P_{nm}` (`ξ_c` is not an
  involution when `m ≠ n`). See `prop_permutation_proof_counterexample` for a concrete `2 × 3`
  counterexample over `ℝ` and `prop_permutation_explicit` / `prop_permutation` for the corrected
  factorization with `(paperPCol m n)ᵀ`.
-/

@[expose] public section

namespace Papers.arxiv_2411_19225

open scoped Kronecker Matrix

/-! ### 1. Kronecker factorization and row-major flat indexing -/

section KroneckerSplit

/-- Over any semiring `R`, `G ⊗ₖ G` factors as `(G ⊗ₖ 1) * (1 ⊗ₖ G)`. -/
theorem kronecker_self_eq_mul {ι₁ ι₂ R : Type*} [Semiring R]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (G : Matrix ι₂ ι₁ R) :
    G ⊗ₖ G = (G ⊗ₖ (1 : Matrix ι₂ ι₂ R)) * ((1 : Matrix ι₁ ι₁ R) ⊗ₖ G) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- Row-major flattening of a product-indexed matrix `Matrix (Fin a × Fin b) (Fin c × Fin d) R`
to `Matrix (Fin (a * b)) (Fin (c * d)) R` via `finProdFinEquiv`. -/
def flatKron {a b c d : ℕ} {R : Type*} (A : Matrix (Fin a × Fin b) (Fin c × Fin d) R) :
    Matrix (Fin (a * b)) (Fin (c * d)) R :=
  A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional expansion of `flatKron`. -/
theorem flatKron_def {a b c d : ℕ} {R : Type*}
    (A : Matrix (Fin a × Fin b) (Fin c × Fin d) R) :
    flatKron A = A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

/-- Entrywise evaluation of `flatKron`. -/
@[simp, grind =]
theorem flatKron_apply {a b c d : ℕ} {R : Type*}
    (A : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (i : Fin (a * b)) (j : Fin (c * d)) :
    flatKron A i j = A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by rfl

/-- Evaluating `flatKron A` at row-major product images recovers `A` directly. -/
theorem flatKron_finProdFinEquiv {a b c d : ℕ} {R : Type*}
    (A : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (i : Fin a × Fin b) (j : Fin c × Fin d) :
    flatKron A (finProdFinEquiv i) (finProdFinEquiv j) = A i j := by
  simp

/-- Row-major flattening `flatKron` preserves matrix multiplication. -/
theorem flatKron_mul {a b c d e f : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin a × Fin b) (Fin c × Fin d) R)
    (B : Matrix (Fin c × Fin d) (Fin e × Fin f) R) :
    flatKron (A * B) = flatKron A * flatKron B := by
  ext i j
  simp only [flatKron_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp finProdFinEquiv.symm _).symm

/-- Row-major flattening of the product identity matrix is the flat identity matrix. -/
@[simp, grind =]
theorem flatKron_one {a b : ℕ} {R : Type*} [Zero R] [One R] :
    flatKron (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) R) = 1 := by
  ext i j
  simp only [flatKron_apply, Matrix.one_apply, finProdFinEquiv.symm.injective.eq_iff]

/-- Transposing commutes with row-major flattening `flatKron`. -/
@[simp, grind =]
theorem flatKron_transpose {a b c d : ℕ} {R : Type*}
    (A : Matrix (Fin a × Fin b) (Fin c × Fin d) R) :
    (flatKron A)ᵀ = flatKron Aᵀ := by rfl

/-- Action of `flatKron A` on a flat vector `x` equals the action of `A` on `x ∘ finProdFinEquiv`,
pulled back along `finProdFinEquiv.symm`. -/
theorem flatKron_mulVec {a b c d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin a × Fin b) (Fin c × Fin d) R) (x : Fin (c * d) → R) :
    flatKron A *ᵥ x = (A *ᵥ (x ∘ finProdFinEquiv)) ∘ finProdFinEquiv.symm := by
  ext i
  simp only [Matrix.mulVec, dotProduct, flatKron_apply, Function.comp_apply]
  simpa using (Equiv.sum_comp finProdFinEquiv
    (fun k : Fin (c * d) ↦ A (finProdFinEquiv.symm i) (finProdFinEquiv.symm k) * x k)).symm

/-- Flat row-major Kronecker split `flatKron (G ⊗ₖ G) = flatKron (G ⊗ₖ 1) * flatKron (1 ⊗ₖ G)`
over any semiring `R`. -/
theorem flatKron_kronecker_self {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) :
    flatKron (G ⊗ₖ G) =
      flatKron (G ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) *
        flatKron ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ G) := by
  rw [kronecker_self_eq_mul, flatKron_mul]

end KroneckerSplit

/-! ### 2. Kronecker commutation, index permutations, and permutation matrices -/

section KroneckerPermutation

/-- Product-indexed Kronecker commutation between `(1 ⊗ₖ G)` and `(G ⊗ₖ 1)` over any semiring `R`,
using `Matrix.kroneckerComm`. -/
theorem kroneckerComm_mul_one_kronecker_mul {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerComm R (Fin m) (Fin m) * ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *
        Matrix.kroneckerComm R (Fin m) (Fin n) =
      G ⊗ₖ (1 : Matrix (Fin m) (Fin m) R) := by
  refine Matrix.kroneckerComm_mul_kronecker_mul_of_commute (1 : Matrix (Fin m) (Fin m) R) G ?_
  intro i j k l
  obtain rfl | hij := eq_or_ne i j
  · simp [Commute.one_left]
  · simp [hij, Commute.zero_left]

/-- Transposed-right variant of `kroneckerComm_mul_one_kronecker_mul`. -/
theorem kroneckerComm_mul_one_kronecker_mul_transpose {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) :
    Matrix.kroneckerComm R (Fin m) (Fin m) * ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *
        (Matrix.kroneckerComm R (Fin n) (Fin m))ᵀ =
      G ⊗ₖ (1 : Matrix (Fin m) (Fin m) R) := by
  rw [Matrix.transpose_kroneckerComm]
  exact kroneckerComm_mul_one_kronecker_mul G

/-- The 0-based row permutation `i ↦ (i % m) * m + i / m` on `Fin (m * m)`. -/
def xiRow (m : ℕ) : Fin (m * m) ≃ Fin (m * m) where
  toFun i := ⟨(i.val % m) * m + i.val / m, by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have hi := i.isLt; simp [h] at hi
    have hmod : i.val % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt i.val hm)
    have hdiv : i.val / m < m := Nat.div_lt_of_lt_mul i.isLt
    calc
      (i.val % m) * m + i.val / m < (i.val % m) * m + m := Nat.add_lt_add_left hdiv _
      _ = (i.val % m + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m hmod⟩
  invFun i := ⟨(i.val % m) * m + i.val / m, by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have hi := i.isLt; simp [h] at hi
    have hmod : i.val % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt i.val hm)
    have hdiv : i.val / m < m := Nat.div_lt_of_lt_mul i.isLt
    calc
      (i.val % m) * m + i.val / m < (i.val % m) * m + m := Nat.add_lt_add_left hdiv _
      _ = (i.val % m + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m hmod⟩
  left_inv i := Fin.ext <| by
    dsimp only
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have hi := i.isLt; simp [h] at hi
    have hdiv : i.val / m < m := Nat.div_lt_of_lt_mul i.isLt
    rw [Nat.mul_add_mod_of_lt hdiv, Nat.add_comm ((i.val % m) * m),
      Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hdiv, Nat.zero_add,
      Nat.mul_comm (i.val / m) m, Nat.div_add_mod]
  right_inv i := Fin.ext <| by
    dsimp only
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have hi := i.isLt; simp [h] at hi
    have hdiv : i.val / m < m := Nat.div_lt_of_lt_mul i.isLt
    rw [Nat.mul_add_mod_of_lt hdiv, Nat.add_comm ((i.val % m) * m),
      Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hdiv, Nat.zero_add,
      Nat.mul_comm (i.val / m) m, Nat.div_add_mod]

/-- Entrywise formula for `xiRow`. -/
@[simp, grind =]
theorem xiRow_apply (m : ℕ) (i : Fin (m * m)) :
    (xiRow m i).val = (i.val % m) * m + i.val / m := by rfl

/-- The inverse of `xiRow m` is `xiRow m` itself. -/
@[simp, grind =]
theorem xiRow_symm (m : ℕ) : (xiRow m).symm = xiRow m := by rfl

/-- `xiRow m` is an involution on `Fin (m * m)`. -/
theorem xiRow_involutive (m : ℕ) : Function.Involutive (xiRow m) :=
  (xiRow m).left_inv

/-- `xiRow m` agrees with `finProdFinEquiv ∘ Prod.swap ∘ finProdFinEquiv.symm`. -/
theorem xiRow_eq_finProdFinEquiv (m : ℕ) :
    ⇑(xiRow m) = finProdFinEquiv ∘ Prod.swap ∘ finProdFinEquiv.symm := by
  funext i
  ext
  simp [xiRow_apply, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- The 0-based column permutation `j ↦ (j % n) * m + j / n` from `Fin (m * n)` to `Fin (n * m)`.
-/
def xiCol (m n : ℕ) : Fin (m * n) ≃ Fin (n * m) where
  toFun j := ⟨(j.val % n) * m + j.val / n, by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by have hj := j.isLt; simp [h] at hj
    have hmod : j.val % n + 1 ≤ n := Nat.succ_le_of_lt (Nat.mod_lt j.val hn)
    have hdiv : j.val / n < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ j.isLt)
    calc
      (j.val % n) * m + j.val / n < (j.val % n) * m + m := Nat.add_lt_add_left hdiv _
      _ = (j.val % n + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * m := Nat.mul_le_mul_right m hmod⟩
  invFun k := ⟨(k.val % m) * n + k.val / m, by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have hk := k.isLt; simp [h] at hk
    have hmod : k.val % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt k.val hm)
    have hdiv : k.val / m < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ k.isLt)
    calc
      (k.val % m) * n + k.val / m < (k.val % m) * n + n := Nat.add_lt_add_left hdiv _
      _ = (k.val % m + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * n := Nat.mul_le_mul_right n hmod⟩
  left_inv j := Fin.ext <| by
    dsimp only
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have hj := j.isLt; simp [h] at hj
    have hdiv : j.val / n < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ j.isLt)
    rw [Nat.mul_add_mod_of_lt hdiv, Nat.add_comm ((j.val % n) * m),
      Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hdiv, Nat.zero_add,
      Nat.mul_comm (j.val / n) n, Nat.div_add_mod]
  right_inv k := Fin.ext <| by
    dsimp only
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by have hk := k.isLt; simp [h] at hk
    have hdiv : k.val / m < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ k.isLt)
    rw [Nat.mul_add_mod_of_lt hdiv, Nat.add_comm ((k.val % m) * n),
      Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hdiv, Nat.zero_add,
      Nat.mul_comm (k.val / m) m, Nat.div_add_mod]

/-- Entrywise formula for `xiCol`. -/
@[simp, grind =]
theorem xiCol_apply (m n : ℕ) (j : Fin (m * n)) :
    (xiCol m n j).val = (j.val % n) * m + j.val / n := by rfl

/-- The inverse of `xiCol m n` is `xiCol n m`. -/
@[simp, grind =]
theorem xiCol_symm (m n : ℕ) : (xiCol m n).symm = xiCol n m := by rfl

/-- `xiCol m n` agrees with `finProdFinEquiv ∘ Prod.swap ∘ finProdFinEquiv.symm`. -/
theorem xiCol_eq_finProdFinEquiv (m n : ℕ) :
    ⇑(xiCol m n) = finProdFinEquiv ∘ Prod.swap ∘ finProdFinEquiv.symm := by
  funext j
  ext
  simp [xiCol_apply, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- `xiCol m n` viewed as an `Equiv.Perm (Fin (n * m))` via the canonical cast `n * m = m * n`. -/
def xiColPerm (m n : ℕ) : Equiv.Perm (Fin (n * m)) :=
  (finCongr (Nat.mul_comm n m)).trans (xiCol m n)

/-- Entrywise formula for `xiColPerm`. -/
@[simp, grind =]
theorem xiColPerm_apply (m n : ℕ) (j : Fin (n * m)) :
    (xiColPerm m n j).val = (j.val % n) * m + j.val / n := by rfl

/-- Entrywise formula for the inverse of `xiColPerm`. -/
@[simp, grind =]
theorem xiColPerm_symm_apply (m n : ℕ) (k : Fin (n * m)) :
    ((xiColPerm m n).symm k).val = (k.val % m) * n + k.val / m := by rfl

/-- `xiColPerm m n` evaluated on `Fin.cast (Nat.mul_comm m n) j` equals `xiCol m n j`. -/
@[simp, grind =]
theorem xiColPerm_cast (m n : ℕ) (j : Fin (m * n)) :
    xiColPerm m n (Fin.cast (Nat.mul_comm m n) j) = xiCol m n j := by
  ext
  simp

/-- Predicate characterizing permutation matrices over any `[Zero R] [One R]` type: `P` is a
permutation matrix iff there exists `σ : Equiv.Perm α` with `P = (1 : Matrix α α R).submatrix σ id`.
-/
def IsPermMatrix {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (P : Matrix α α R) : Prop :=
  ∃ σ : Equiv.Perm α, P = (1 : Matrix α α R).submatrix σ id

/-- Definitional expansion of `IsPermMatrix`. -/
theorem isPermMatrix_def {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (P : Matrix α α R) :
    IsPermMatrix P = ∃ σ : Equiv.Perm α, P = (1 : Matrix α α R).submatrix σ id := by rfl

/-- Equivalence characterization of `IsPermMatrix`. -/
theorem isPermMatrix_iff {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (P : Matrix α α R) :
    IsPermMatrix P ↔ ∃ σ : Equiv.Perm α, P = (1 : Matrix α α R).submatrix σ id :=
  Iff.rfl

/-- Every matrix of the form `(1 : Matrix α α R).submatrix σ id` is a permutation matrix. -/
theorem isPermMatrix_submatrix_one {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (σ : Equiv.Perm α) :
    IsPermMatrix ((1 : Matrix α α R).submatrix σ id) :=
  ⟨σ, rfl⟩

/-- The identity matrix is a permutation matrix. -/
theorem isPermMatrix_one {α R : Type*} [DecidableEq α] [Zero R] [One R] :
    IsPermMatrix (1 : Matrix α α R) :=
  ⟨Equiv.refl α, by ext i j; rfl⟩

/-- The transpose of `(1 : Matrix α α R).submatrix σ id` is `(1 : Matrix α α R).submatrix σ⁻¹ id`.
-/
theorem transpose_one_submatrix {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (σ : Equiv.Perm α) :
    ((1 : Matrix α α R).submatrix σ id)ᵀ = (1 : Matrix α α R).submatrix ⇑σ⁻¹ id := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  split_ifs
  · rfl
  · exact absurd ‹σ j = i›.symm ‹¬i = σ j›
  · exact absurd ‹i = σ j›.symm ‹¬σ j = i›
  · rfl

/-- A matrix is a permutation matrix iff its transpose is a permutation matrix. -/
theorem isPermMatrix_transpose_iff {α R : Type*} [DecidableEq α] [Zero R] [One R]
    {P : Matrix α α R} :
    IsPermMatrix Pᵀ ↔ IsPermMatrix P := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    have hP : P = (Pᵀ)ᵀ := by ext i j; rfl
    rw [hP, hσ, transpose_one_submatrix]
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, transpose_one_submatrix σ⟩

/-- The transpose of a permutation matrix is a permutation matrix. -/
theorem IsPermMatrix.transpose {α R : Type*} [DecidableEq α] [Zero R] [One R]
    {P : Matrix α α R} (hP : IsPermMatrix P) : IsPermMatrix Pᵀ :=
  isPermMatrix_transpose_iff.mpr hP

/-- The product of two permutation matrices is a permutation matrix. -/
theorem IsPermMatrix.mul {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {P Q : Matrix α α R} (hP : IsPermMatrix P) (hQ : IsPermMatrix Q) :
    IsPermMatrix (P * Q) := by
  rcases hP with ⟨σ, rfl⟩
  rcases hQ with ⟨τ, rfl⟩
  refine ⟨τ * σ, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : τ (σ i) = j <;> simp [h]
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- Explicit row permutation matrix `P_{m^2}` with columns `e_{ξ_r(j)}`. -/
def paperPRow {R : Type*} [Zero R] [One R] (m : ℕ) :
    Matrix (Fin (m * m)) (Fin (m * m)) R :=
  Matrix.of fun i j ↦ if i.val = (j.val % m) * m + j.val / m then 1 else 0

/-- Definitional expansion of `paperPRow`. -/
theorem paperPRow_def {R : Type*} [Zero R] [One R] (m : ℕ) :
    (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) =
      Matrix.of fun i j ↦ if i.val = (j.val % m) * m + j.val / m then 1 else 0 := by rfl

/-- Entrywise formula for `paperPRow`. -/
@[simp, grind =]
theorem paperPRow_apply {R : Type*} [Zero R] [One R] (m : ℕ) (i j : Fin (m * m)) :
    (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) i j =
      if i.val = (j.val % m) * m + j.val / m then 1 else 0 := by rfl

/-- `paperPRow m` equals `(1 : Matrix (Fin (m * m)) (Fin (m * m)) R).submatrix (xiRow m) id`. -/
theorem paperPRow_eq_submatrix {R : Type*} [Zero R] [One R] (m : ℕ) :
    (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) =
      (1 : Matrix (Fin (m * m)) (Fin (m * m)) R).submatrix (xiRow m) id := by
  ext i j
  have hiff : i.val = (j.val % m) * m + j.val / m ↔ xiRow m i = j := by
    rw [← xiRow_apply m j, ← Fin.ext_iff]
    constructor <;> intro h <;> subst h
    · exact xiRow_involutive m _
    · exact (xiRow_involutive m _).symm
  simp only [paperPRow_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, hiff]

/-- `paperPRow m` is symmetric. -/
@[simp, grind =]
theorem transpose_paperPRow {R : Type*} [Zero R] [One R] (m : ℕ) :
    (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R)ᵀ = paperPRow m := by
  rw [paperPRow_eq_submatrix, transpose_one_submatrix, Equiv.Perm.inv_def, xiRow_symm]

/-- `paperPRow m` is a permutation matrix. -/
theorem isPermMatrix_paperPRow {R : Type*} [Zero R] [One R] (m : ℕ) :
    IsPermMatrix (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) := by
  rw [paperPRow_eq_submatrix]
  exact isPermMatrix_submatrix_one (xiRow m)

/-- Explicit column permutation matrix `P_{nm}` with columns `e_{ξ_c(j)}`. -/
def paperPCol {R : Type*} [Zero R] [One R] (m n : ℕ) :
    Matrix (Fin (n * m)) (Fin (n * m)) R :=
  Matrix.of fun i j ↦ if i.val = (j.val % n) * m + j.val / n then 1 else 0

/-- Definitional expansion of `paperPCol`. -/
theorem paperPCol_def {R : Type*} [Zero R] [One R] (m n : ℕ) :
    (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R) =
      Matrix.of fun i j ↦ if i.val = (j.val % n) * m + j.val / n then 1 else 0 := by rfl

/-- Entrywise formula for `paperPCol`. -/
@[simp, grind =]
theorem paperPCol_apply {R : Type*} [Zero R] [One R] (m n : ℕ) (i j : Fin (n * m)) :
    (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R) i j =
      if i.val = (j.val % n) * m + j.val / n then 1 else 0 := by rfl

/-- `paperPCol m n` equals `(1 : Matrix _ _ R).submatrix (xiColPerm m n)⁻¹ id`. -/
theorem paperPCol_eq_submatrix {R : Type*} [Zero R] [One R] (m n : ℕ) :
    (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R) =
      (1 : Matrix (Fin (n * m)) (Fin (n * m)) R).submatrix ⇑(xiColPerm m n)⁻¹ id := by
  ext i j
  have hiff : i.val = (j.val % n) * m + j.val / n ↔ (xiColPerm m n)⁻¹ i = j := by
    rw [← xiColPerm_apply m n j, ← Fin.ext_iff, Equiv.Perm.inv_def,
      (xiColPerm m n).symm_apply_eq]
  simp only [paperPCol_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, hiff]

/-- `(paperPCol m n)ᵀ` equals `(1 : Matrix _ _ R).submatrix (xiColPerm m n) id`. -/
theorem transpose_paperPCol_eq_submatrix {R : Type*} [Zero R] [One R] (m n : ℕ) :
    (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R)ᵀ =
      (1 : Matrix (Fin (n * m)) (Fin (n * m)) R).submatrix (xiColPerm m n) id := by
  rw [paperPCol_eq_submatrix, transpose_one_submatrix, inv_inv]

/-- `paperPCol m n` is a permutation matrix. -/
theorem isPermMatrix_paperPCol {R : Type*} [Zero R] [One R] (m n : ℕ) :
    IsPermMatrix (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R) := by
  rw [paperPCol_eq_submatrix]
  exact isPermMatrix_submatrix_one (xiColPerm m n)⁻¹

/-- `(paperPCol m n)ᵀ` is a permutation matrix. -/
theorem isPermMatrix_transpose_paperPCol {R : Type*} [Zero R] [One R] (m n : ℕ) :
    IsPermMatrix (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R)ᵀ :=
  (isPermMatrix_paperPCol m n).transpose

/-- Left multiplication by `paperPRow m` permutes row indices by `xiRow m`. -/
theorem paperPRow_mul {m c : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin (m * m)) (Fin c) R) :
    paperPRow m * M = M.submatrix (xiRow m) id := by
  ext i j
  have hiff : ∀ k : Fin (m * m), i.val = (k.val % m) * m + k.val / m ↔ k = xiRow m i := by
    intro k
    rw [← xiRow_apply m k, ← Fin.ext_iff]
    constructor <;> intro h <;> subst h <;> exact (xiRow_involutive m _).symm
  simp [Matrix.mul_apply, hiff]

/-- Matrix-vector multiplication by `paperPRow m` permutes vector indices by `xiRow m`. -/
theorem paperPRow_mulVec {m : ℕ} {R : Type*} [Semiring R] (z : Fin (m * m) → R) :
    (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) *ᵥ z = z ∘ xiRow m := by
  ext i
  have hiff : ∀ k : Fin (m * m), i.val = (k.val % m) * m + k.val / m ↔ k = xiRow m i := by
    intro k
    rw [← xiRow_apply m k, ← Fin.ext_iff]
    constructor <;> intro h <;> subst h <;> exact (xiRow_involutive m _).symm
  simp [Matrix.mulVec, dotProduct, hiff]

/-- Right multiplication by `paperPCol m n` permutes column indices by `xiColPerm m n`. -/
theorem mul_paperPCol {r m n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin r) (Fin (n * m)) R) :
    M * paperPCol m n = M.submatrix id (xiColPerm m n) := by
  ext i j
  have hiff : ∀ k : Fin (n * m), k.val = (j.val % n) * m + j.val / n ↔ k = xiColPerm m n j := by
    intro k
    rw [← xiColPerm_apply m n j, Fin.ext_iff]
  simp [Matrix.mul_apply, hiff]

/-- Right multiplication by `(paperPCol m n)ᵀ` permutes column indices by `(xiColPerm m n).symm`.
-/
theorem mul_transpose_paperPCol {r m n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin r) (Fin (n * m)) R) :
    M * (paperPCol m n)ᵀ = M.submatrix id (xiColPerm m n).symm := by
  ext i j
  have hiff :
      ∀ k : Fin (n * m), j.val = (k.val % n) * m + k.val / n ↔ k = (xiColPerm m n).symm j := by
    intro k
    rw [← xiColPerm_apply m n k, ← Fin.ext_iff, eq_comm, Equiv.eq_symm_apply, eq_comm]
  simp [Matrix.mul_apply, hiff]

/-- Matrix-vector multiplication by `(paperPCol m n)ᵀ` permutes indices by `xiColPerm m n`. -/
theorem transpose_paperPCol_mulVec {m n : ℕ} {R : Type*} [Semiring R] (y : Fin (n * m) → R) :
    (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R)ᵀ *ᵥ y = y ∘ xiColPerm m n := by
  ext i
  have hiff : ∀ k : Fin (n * m), k.val = (i.val % n) * m + i.val / n ↔ k = xiColPerm m n i := by
    intro k
    rw [← xiColPerm_apply m n i, Fin.ext_iff]
  simp [Matrix.mulVec, dotProduct, hiff]

/-- `paperPRow m` equals the flattened Kronecker commutation matrix
`kroneckerComm R (Fin m) (Fin m)`. -/
theorem paperPRow_eq_flatKron_kroneckerComm {R : Type*} [Semiring R] (m : ℕ) :
    (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) =
      flatKron (Matrix.kroneckerComm R (Fin m) (Fin m)) := by
  ext i j
  have hswap : xiRow m i = j ↔ (finProdFinEquiv.symm i).swap = finProdFinEquiv.symm j := by
    have hcomp : xiRow m i = finProdFinEquiv (finProdFinEquiv.symm i).swap :=
      congr_fun (xiRow_eq_finProdFinEquiv m) i
    rw [hcomp, ← finProdFinEquiv.eq_symm_apply]
  rw [paperPRow_eq_submatrix]
  simp [Matrix.one_apply, hswap]

/-- `(paperPCol m n)ᵀ` equals the row-cast flattened Kronecker commutation matrix
`kroneckerComm R (Fin m) (Fin n)`. -/
theorem transpose_paperPCol_eq_flatKron_kroneckerComm {R : Type*} [Semiring R] (m n : ℕ) :
    (paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R)ᵀ =
      (flatKron (Matrix.kroneckerComm R (Fin m) (Fin n))).submatrix
        (Fin.cast (Nat.mul_comm n m)) id := by
  ext i j
  have hswap :
      xiColPerm m n i = j ↔
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n m) i)).swap =
          finProdFinEquiv.symm j := by
    have hcomp :
        xiColPerm m n i =
          finProdFinEquiv (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n m) i)).swap :=
      congr_fun (xiCol_eq_finProdFinEquiv m n) (Fin.cast (Nat.mul_comm n m) i)
    rw [hcomp, ← finProdFinEquiv.eq_symm_apply]
  rw [transpose_paperPCol_eq_submatrix]
  simp [Matrix.one_apply, hswap]

/-- Explicit flat Kronecker commutation identity with `P₁ = paperPRow m` and
`P₂ = (paperPCol m n)ᵀ`. -/
theorem prop_permutation_explicit {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) :
    flatKron (G ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) =
      paperPRow m *
        (flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G)).submatrix id
          (Fin.cast (Nat.mul_comm n m)) *
        (paperPCol m n)ᵀ := by
  have hcomm :
      flatKron (G ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) =
        flatKron (Matrix.kroneckerComm R (Fin m) (Fin m)) *
          flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *
          flatKron (Matrix.kroneckerComm R (Fin m) (Fin n)) := by
    rw [← kroneckerComm_mul_one_kronecker_mul G, flatKron_mul, flatKron_mul]
  rw [hcomm, paperPRow_eq_flatKron_kroneckerComm, transpose_paperPCol_eq_flatKron_kroneckerComm,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact (Equiv.sum_comp (finCongr (Nat.mul_comm n m)) _).symm

/-- Flat row-major Kronecker commutation theorem: for every `G : Matrix (Fin m) (Fin n) R`, there
exist permutation matrices `P₁` and `P₂` (witnessed by `paperPRow m` and `(paperPCol m n)ᵀ`) such
that `flatKron (G ⊗ₖ 1) = P₁ * (flatKron (1 ⊗ₖ G)).submatrix id (Fin.cast ...) * P₂`. -/
theorem prop_permutation {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) :
    ∃ (P₁ : Matrix (Fin (m * m)) (Fin (m * m)) R)
      (P₂ : Matrix (Fin (n * m)) (Fin (n * m)) R),
      IsPermMatrix P₁ ∧ IsPermMatrix P₂ ∧
        flatKron (G ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) =
          P₁ *
            (flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G)).submatrix id
              (Fin.cast (Nat.mul_comm n m)) *
            P₂ :=
  ⟨paperPRow m, (paperPCol m n)ᵀ, isPermMatrix_paperPRow m,
    isPermMatrix_transpose_paperPCol m n, prop_permutation_explicit G⟩

/-- Erratum counterexample for the untransposed column permutation matrix `paperPCol`: for `m = 2`,
`n = 3`, and `G i j = 3 * i + j + 1`, using `paperPCol 2 3` directly (without transpose) fails at
entry `(0, 1)`. -/
theorem prop_permutation_proof_counterexample :
    let G : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ (i : ℝ) * 3 + j + 1
    ((paperPRow 2 : Matrix (Fin 4) (Fin 4) ℝ) *
        (flatKron ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ G)).submatrix id
          (Fin.cast (Nat.mul_comm 3 2)) *
        (paperPCol 2 3 : Matrix (Fin 6) (Fin 6) ℝ)) 0 1 ≠
      flatKron (G ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 := by
  intro G
  rw [paperPRow_mul, mul_paperPCol]
  have hLHS :
      (((flatKron ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ G)).submatrix id
            (Fin.cast (Nat.mul_comm 3 2))).submatrix (xiRow 2) id).submatrix
          id (xiColPerm 2 3) 0 1 = 3 := by
    simp [G, flatKron_apply, xiRow, xiColPerm, xiCol, finProdFinEquiv, Fin.divNat, Fin.modNat]
    norm_num
  have hRHS : flatKron (G ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0 := by
    simp [G, flatKron_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]
  rw [hLHS, hRHS]
  norm_num

end KroneckerPermutation

/-! ### 3. Matrix-free smart Kronecker product and operation complexity -/

section SmartProduct

/-- Step 1 of the matrix-free Kronecker product: evaluates `(1 ⊗ₖ G) *ᵥ x` via `n` matrix-vector
products with `G` on the `n` blocks of `x` of length `n`. -/
def smartKronStep1 {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (n * n) → R) : Fin (n * m) → R :=
  fun k ↦ (G *ᵥ fun j : Fin n ↦ x (finProdFinEquiv (k.divNat, j))) k.modNat

/-- Entrywise evaluation of `smartKronStep1`. -/
@[simp, grind =]
theorem smartKronStep1_apply {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (n * n) → R) (k : Fin (n * m)) :
    smartKronStep1 G x k = (G *ᵥ fun j : Fin n ↦ x (finProdFinEquiv (k.divNat, j))) k.modNat := by
  rfl

/-- `smartKronStep1 G x` equals `flatKron ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ G) *ᵥ x`. -/
theorem smartKronStep1_eq_mulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (n * n) → R) :
    smartKronStep1 G x = flatKron ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ G) *ᵥ x := by
  ext k
  rw [flatKron_mulVec, Function.comp_apply, smartKronStep1_apply]
  change (G *ᵥ fun j : Fin n ↦ x (finProdFinEquiv (k.divNat, j))) k.modNat =
    (((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ G) *ᵥ (x ∘ finProdFinEquiv)) (k.divNat, k.modNat)
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Step 2 of the matrix-free Kronecker product: permutes entries along `xiCol m n`. -/
def smartKronStep2 {m n : ℕ} {R : Type*} (y : Fin (n * m) → R) : Fin (m * n) → R :=
  fun k ↦ y (xiCol m n k)

/-- Entrywise evaluation of `smartKronStep2`. -/
@[simp, grind =]
theorem smartKronStep2_apply {m n : ℕ} {R : Type*} (y : Fin (n * m) → R) (k : Fin (m * n)) :
    smartKronStep2 y k = y (xiCol m n k) := by rfl

/-- `smartKronStep2 y` agrees with `((paperPCol m n)ᵀ *ᵥ y) ∘ Fin.cast (Nat.mul_comm m n)`. -/
theorem smartKronStep2_eq_mulVec {m n : ℕ} {R : Type*} [Semiring R] (y : Fin (n * m) → R) :
    smartKronStep2 y =
      ((paperPCol m n : Matrix (Fin (n * m)) (Fin (n * m)) R)ᵀ *ᵥ y) ∘
        Fin.cast (Nat.mul_comm m n) := by
  rw [transpose_paperPCol_mulVec]
  ext k
  simp

/-- Step 3 of the matrix-free Kronecker product: evaluates `(1 ⊗ₖ G) *ᵥ yHat` via `m` matrix-vector
products with `G` on the `m` blocks of `yHat` of length `n`. -/
def smartKronStep3 {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (yHat : Fin (m * n) → R) : Fin (m * m) → R :=
  fun k ↦ (G *ᵥ fun j : Fin n ↦ yHat (finProdFinEquiv (k.divNat, j))) k.modNat

/-- Entrywise evaluation of `smartKronStep3`. -/
@[simp, grind =]
theorem smartKronStep3_apply {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (yHat : Fin (m * n) → R) (k : Fin (m * m)) :
    smartKronStep3 G yHat k =
      (G *ᵥ fun j : Fin n ↦ yHat (finProdFinEquiv (k.divNat, j))) k.modNat := by rfl

/-- `smartKronStep3 G yHat` equals `flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *ᵥ yHat`. -/
theorem smartKronStep3_eq_mulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (yHat : Fin (m * n) → R) :
    smartKronStep3 G yHat = flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *ᵥ yHat := by
  ext k
  rw [flatKron_mulVec, Function.comp_apply, smartKronStep3_apply]
  change (G *ᵥ fun j : Fin n ↦ yHat (finProdFinEquiv (k.divNat, j))) k.modNat =
    (((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *ᵥ (yHat ∘ finProdFinEquiv)) (k.divNat, k.modNat)
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Step 4 of the matrix-free Kronecker product: permutes entries along `xiRow m`. -/
def smartKronStep4 {m : ℕ} {R : Type*} (z : Fin (m * m) → R) : Fin (m * m) → R :=
  fun k ↦ z (xiRow m k)

/-- Entrywise evaluation of `smartKronStep4`. -/
@[simp, grind =]
theorem smartKronStep4_apply {m : ℕ} {R : Type*} (z : Fin (m * m) → R) (k : Fin (m * m)) :
    smartKronStep4 z k = z (xiRow m k) := by rfl

/-- `smartKronStep4 z` equals `paperPRow m *ᵥ z`. -/
theorem smartKronStep4_eq_mulVec {m : ℕ} {R : Type*} [Semiring R] (z : Fin (m * m) → R) :
    smartKronStep4 z = (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) *ᵥ z := by
  rw [paperPRow_mulVec]
  rfl

/-- Matrix-free smart Kronecker matrix-vector multiplication `smartKronMulVec G x` computing
`(G ⊗ₖ G) *ᵥ x` by composing Steps 1–4 without forming `G ⊗ₖ G`. -/
def smartKronMulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (n * n) → R) : Fin (m * m) → R :=
  smartKronStep4 (smartKronStep3 G (smartKronStep2 (smartKronStep1 G x)))

/-- Definitional expansion of `smartKronMulVec`. -/
theorem smartKronMulVec_def {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (n * n) → R) :
    smartKronMulVec G x =
      smartKronStep4 (smartKronStep3 G (smartKronStep2 (smartKronStep1 G x))) := by rfl

/-- Exact correctness of the matrix-free Kronecker multiplication algorithm over any semiring `R`:
`smartKronMulVec G x = flatKron (G ⊗ₖ G) *ᵥ x`. -/
theorem smartKronMulVec_eq_mulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (n * n) → R) :
    smartKronMulVec G x = flatKron (G ⊗ₖ G) *ᵥ x := by
  have hstep23 :
      flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *ᵥ smartKronStep2 (smartKronStep1 G x) =
        ((flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G)).submatrix id
            (Fin.cast (Nat.mul_comm n m)) *
          (paperPCol m n)ᵀ) *ᵥ smartKronStep1 G x := by
    rw [smartKronStep2_eq_mulVec, ← Matrix.mulVec_mulVec]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact (Equiv.sum_comp (finCongr (Nat.mul_comm n m)) _).symm
  calc
    smartKronMulVec G x
      = (paperPRow m : Matrix (Fin (m * m)) (Fin (m * m)) R) *ᵥ
          (flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G) *ᵥ
            smartKronStep2 (smartKronStep1 G x)) := by
          rw [smartKronMulVec_def, smartKronStep4_eq_mulVec, smartKronStep3_eq_mulVec]
    _ = (paperPRow m *
          (flatKron ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ G)).submatrix id
            (Fin.cast (Nat.mul_comm n m)) *
          (paperPCol m n)ᵀ) *ᵥ
          (flatKron ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ G) *ᵥ x) := by
          rw [hstep23, Matrix.mulVec_mulVec, smartKronStep1_eq_mulVec, Matrix.mul_assoc]
    _ = flatKron (G ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) *ᵥ
          (flatKron ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ G) *ᵥ x) := by
          rw [← prop_permutation_explicit G]
    _ = flatKron (G ⊗ₖ G) *ᵥ x := by
          rw [Matrix.mulVec_mulVec, ← flatKron_kronecker_self G]

/-- Applying `smartKronMulVec` to `Gᵀ` computes `flatKron (Gᵀ ⊗ₖ Gᵀ) *ᵥ x`. -/
theorem smartKronMulVec_transpose_eq_mulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (m * m) → R) :
    smartKronMulVec Gᵀ x = flatKron (Gᵀ ⊗ₖ Gᵀ) *ᵥ x :=
  smartKronMulVec_eq_mulVec Gᵀ x

/-- Applying `smartKronMulVec` to `Gᵀ` computes `(flatKron (G ⊗ₖ G))ᵀ *ᵥ x`. -/
theorem smartKronMulVec_transpose_eq_transpose_mulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (x : Fin (m * m) → R) :
    smartKronMulVec Gᵀ x = (flatKron (G ⊗ₖ G))ᵀ *ᵥ x := by
  rw [smartKronMulVec_transpose_eq_mulVec, flatKron_transpose, Matrix.transpose_kronecker]

/-- Number of scalar multiplications performed by `smartKronMulVec` for an `m × n` matrix `G`:
`n * (m * n)` in Step 1, `0` in Steps 2 and 4, and `m * (m * n)` in Step 3. -/
def smartKronMulOps (m n : ℕ) : ℕ := n * (m * n) + m * (m * n)

/-- Definitional expansion of `smartKronMulOps`. -/
theorem smartKronMulOps_def (m n : ℕ) :
    smartKronMulOps m n = n * (m * n) + m * (m * n) := by rfl

/-- Number of scalar additions performed by `smartKronMulVec` for an `m × n` matrix `G`. -/
def smartKronAddOps (m n : ℕ) : ℕ := n * m * (n - 1) + m * m * (n - 1)

/-- Definitional expansion of `smartKronAddOps`. -/
theorem smartKronAddOps_def (m n : ℕ) :
    smartKronAddOps m n = n * m * (n - 1) + m * m * (n - 1) := by rfl

/-- Total scalar arithmetic operations (multiplications plus additions) in `smartKronMulVec`. -/
def smartKronTotalOps (m n : ℕ) : ℕ := smartKronMulOps m n + smartKronAddOps m n

/-- Definitional expansion of `smartKronTotalOps`. -/
theorem smartKronTotalOps_def (m n : ℕ) :
    smartKronTotalOps m n = smartKronMulOps m n + smartKronAddOps m n := by rfl

/-- Scalar multiplications for `Gᵀ` equal those for `G`. -/
theorem smartKronMulOps_comm (m n : ℕ) : smartKronMulOps n m = smartKronMulOps m n := by
  simp only [smartKronMulOps]
  ring

/-- Scalar additions never exceed scalar multiplications in `smartKronMulVec`. -/
theorem smartKronAddOps_le_smartKronMulOps (m n : ℕ) :
    smartKronAddOps m n ≤ smartKronMulOps m n := by
  rw [smartKronAddOps_def, smartKronMulOps_def]
  have h1 : n * m * (n - 1) ≤ n * (m * n) := by
    calc
      n * m * (n - 1) ≤ n * m * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
      _ = n * (m * n) := by ring
  have h2 : m * m * (n - 1) ≤ m * (m * n) := by
    calc
      m * m * (n - 1) ≤ m * m * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
      _ = m * (m * n) := by ring
  exact Nat.add_le_add h1 h2

/-- Complexity bound for `smartKronMulOps`: `smartKronMulOps m n ≤ 2 * max m n * (m * n)`. -/
theorem smartKronMulOps_le_two_mul_max (m n : ℕ) :
    smartKronMulOps m n ≤ 2 * max m n * (m * n) := by
  rw [smartKronMulOps_def, ← Nat.add_mul]
  calc
    (n + m) * (m * n) ≤ (max m n + max m n) * (m * n) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (le_max_right m n) (le_max_left m n))
    _ = 2 * max m n * (m * n) := by ring

/-- Total arithmetic operations in `smartKronMulVec` are bounded by `4 * max m n * (m * n)`. -/
theorem smartKronTotalOps_le_four_mul_max (m n : ℕ) :
    smartKronTotalOps m n ≤ 4 * max m n * (m * n) := by
  rw [smartKronTotalOps_def]
  calc
    smartKronMulOps m n + smartKronAddOps m n
      ≤ smartKronMulOps m n + smartKronMulOps m n :=
        Nat.add_le_add_left (smartKronAddOps_le_smartKronMulOps m n) _
    _ ≤ 2 * max m n * (m * n) + 2 * max m n * (m * n) :=
        Nat.add_le_add (smartKronMulOps_le_two_mul_max m n) (smartKronMulOps_le_two_mul_max m n)
    _ = 4 * max m n * (m * n) := by ring

/-- Complexity specialization when `m ≤ n`: `smartKronMulOps m n ≤ 2 * m * n ^ 2`. -/
theorem smartKronMulOps_le_of_le {m n : ℕ} (h : m ≤ n) :
    smartKronMulOps m n ≤ 2 * m * n ^ 2 := by
  calc
    smartKronMulOps m n ≤ 2 * max m n * (m * n) := smartKronMulOps_le_two_mul_max m n
    _ = 2 * n * (m * n) := by rw [max_eq_right h]
    _ = 2 * m * n ^ 2 := by ring

/-- Complexity specialization when `n ≤ m`: `smartKronMulOps m n ≤ 2 * m ^ 2 * n`. -/
theorem smartKronMulOps_le_of_ge {m n : ℕ} (h : n ≤ m) :
    smartKronMulOps m n ≤ 2 * m ^ 2 * n := by
  calc
    smartKronMulOps m n ≤ 2 * max m n * (m * n) := smartKronMulOps_le_two_mul_max m n
    _ = 2 * m * (m * n) := by rw [max_eq_left h]
    _ = 2 * m ^ 2 * n := by ring

/-- Strict speedup over naive `(m * n) ^ 2` multiplications when `m ≥ 2` and `n ≥ 3`. -/
theorem smartKronMulOps_lt_sq_of_two_three {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    smartKronMulOps m n < (m * n) ^ 2 := by
  rw [smartKronMulOps_def, ← Nat.add_mul, sq]
  have hpos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have hlt : n + m < m * n := by nlinarith
  exact Nat.mul_lt_mul_of_pos_right hlt hpos

/-- Strict speedup over naive `(m * n) ^ 2` multiplications when `m ≥ 3` and `n ≥ 2`. -/
theorem smartKronMulOps_lt_sq_of_three_two {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    smartKronMulOps m n < (m * n) ^ 2 := by
  rw [← smartKronMulOps_comm, Nat.mul_comm m n]
  exact smartKronMulOps_lt_sq_of_two_three hn hm

/-- Strict speedup over naive `(m * n) ^ 2` multiplications whenever `(m ≥ 2 ∧ n ≥ 3)` or
`(m ≥ 3 ∧ n ≥ 2)`. -/
theorem smartKronMulOps_lt_sq {m n : ℕ} (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ 2 ≤ n)) :
    smartKronMulOps m n < (m * n) ^ 2 := by
  rcases h with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · exact smartKronMulOps_lt_sq_of_two_three hm hn
  · exact smartKronMulOps_lt_sq_of_three_two hm hn

end SmartProduct

end Papers.arxiv_2411_19225
