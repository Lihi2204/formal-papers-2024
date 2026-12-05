module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad,
   "Efficient tensor-based approach to solving linear systems involving Kronecker sum of
   matrices", arXiv:2410.04026 (v1), https://arxiv.org/abs/2410.04026. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Tensor Operations, Vectorization, Sylvester Equations, and Diagonal Kronecker-Sum Inversion

This module formalizes third-order tensor operations, column-major vectorization, matrix and
tensor Sylvester-equation equivalences, and diagonal Kronecker-sum inversion from
Ahmad Y. Al-Dweik and Abdallah Sayyed-Ahmad, *"Efficient tensor-based approach to solving
linear systems involving Kronecker sum of matrices"* (`arXiv:2410.04026v1`), built directly on the
canonical matrix, vectorization, Kronecker-sum, outer-product, and mode-product carriers of
`Mathlib` and `PaperLib`.

## Main declarations

* `Papers.arxiv_2410_04026.Tensor3`, `Papers.arxiv_2410_04026.dim3`,
  `Papers.arxiv_2410_04026.idx3`, `Papers.arxiv_2410_04026.factor3`,
  `Papers.arxiv_2410_04026.ofMultiway3`, `Papers.arxiv_2410_04026.toMultiway3`,
  `Papers.arxiv_2410_04026.vec3`, `Papers.arxiv_2410_04026.vec3LinearEquiv`,
  `Papers.arxiv_2410_04026.colMajorVec3`, `Papers.arxiv_2410_04026.hadamard3`,
  `Papers.arxiv_2410_04026.outerProd3`, `Papers.arxiv_2410_04026.tensorOuterProd`,
  `Papers.arxiv_2410_04026.mode1Prod`, `Papers.arxiv_2410_04026.mode2Prod`,
  `Papers.arxiv_2410_04026.mode3Prod`: third-order tensor operations bridged to
  `Matrix.outerProd`, `Matrix.modeProd`, `Matrix.colMajorVecEquiv`, and `Matrix.hadamard`.
* `Papers.arxiv_2410_04026.vec_mul_mul_eq_transpose_kronecker_mulVec`,
  `Papers.arxiv_2410_04026.vec_hadamard_eq_mul`,
  `Papers.arxiv_2410_04026.vec_vecMulVec_eq_kronecker`: compatibility of column-stacking
  vectorization with Kronecker, Hadamard, and outer (`Matrix.vecMulVec`) products.
* `Papers.arxiv_2410_04026.vec3_mode3Prod_mode2Prod_mode1Prod`,
  `Papers.arxiv_2410_04026.colMajorVec3_mode3Prod_mode2Prod_mode1Prod`: vectorization of the
  three-mode product `T ×₁ A ×₂ B ×₃ C` as `(C ⊗ₖ B ⊗ₖ A) *ᵥ vec3 T`.
* `Papers.arxiv_2410_04026.kroneckerSum_mulVec_vec_iff_sylvester`,
  `Papers.arxiv_2410_04026.kroneckerSum3_mulVec_vec3_iff_sylvesterTensor`: equivalence of
  two- and three-factor Kronecker-sum linear systems with matrix and tensor Sylvester equations.
* `Papers.arxiv_2410_04026.inv_kroneckerSum3_diagonal`,
  `Papers.arxiv_2410_04026.inv_kroneckerSum_diagonal`: explicit diagonal entrywise inverses of
  three-factor and two-factor Kronecker sums of diagonal matrices.

## Source correspondence

* Section 2, Definitions 2.1–2.6 and Remarks 2.7–2.9 (`arXiv:2410.04026v1`, lines 61–121).
* Section 3, Lemma `\label{lemma1}` and Subsections 3.1–3.2 (`arXiv:2410.04026v1`, lines 123–170).
* Section 4.1, Lemma `\label{lemma2}` (`arXiv:2410.04026v1`, lines 175–193).

## Formalization Notes

* In Section 3.2 (`arXiv:2410.04026v1`, line 163), the matrix sizes for
  `(A ⊕ B ⊕ C) x = y ⇔ X ×₃ A + X ×₂ B + X ×₁ C = Y` with `X, Y ∈ ℂ^{n₁ × n₂ × n₃}` are stated
  in reversed order `ℂ^{n₁ × n₁}, ℂ^{n₂ × n₂}, ℂ^{n₃ × n₃}` instead of
  `ℂ^{n₃ × n₃}, ℂ^{n₂ × n₂}, ℂ^{n₁ × n₁}` (which matches Section 4). The repaired dimension
  assignment is formalized in `kroneckerSum3_mulVec_vec3_iff_sylvesterTensor`.
-/

public section

namespace Papers.arxiv_2410_04026

open Matrix
open scoped BigOperators Kronecker

/-! ### 1. Third-Order Tensors, Vectorization, Hadamard Product, and Outer Products -/

section TensorBasics

/-- A third-order tensor of shape `n₁ × n₂ × n₃` with entries in `R`. -/
abbrev Tensor3 (n₁ n₂ n₃ : ℕ) (R : Type*) := Fin n₁ → Fin n₂ → Fin n₃ → R

/-- Definitional 3-mode dimension profile `dim3 n₁ n₂ n₃ : Fin 3 → ℕ` reducing to `n₁, n₂, n₃` at
modes `0, 1, 2`. -/
@[expose] def dim3 (n₁ n₂ n₃ : ℕ) : Fin 3 → ℕ
  | 0 => n₁
  | 1 => n₂
  | 2 => n₃

/-- Definitional 3-mode index tuple `idx3 i j k : (r : Fin 3) → Fin (dim3 n₁ n₂ n₃ r)`. -/
@[expose] def idx3 {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    (r : Fin 3) → Fin (dim3 n₁ n₂ n₃ r)
  | 0 => i
  | 1 => j
  | 2 => k

/-- Convert a `Fin 3`-indexed multiway array `((k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) → R` to a
third-order tensor `Tensor3 n₁ n₂ n₃ R`. -/
def ofMultiway3 {n₁ n₂ n₃ : ℕ} {R : Type*}
    (G : ((k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) → R) : Tensor3 n₁ n₂ n₃ R :=
  fun i j k ↦ G (idx3 i j k)

/-- Definitional expansion of `ofMultiway3`. -/
theorem ofMultiway3_def {n₁ n₂ n₃ : ℕ} {R : Type*}
    (G : ((k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) → R) :
    ofMultiway3 G = fun i j k ↦ G (idx3 i j k) := by rfl

/-- Entrywise evaluation of `ofMultiway3`. -/
@[simp]
theorem ofMultiway3_apply {n₁ n₂ n₃ : ℕ} {R : Type*}
    (G : ((k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) → R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    ofMultiway3 G i j k = G (idx3 i j k) := by rfl

/-- Convert a third-order tensor `Tensor3 n₁ n₂ n₃ R` to a `Fin 3`-indexed multiway array. -/
def toMultiway3 {n₁ n₂ n₃ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ n₃ R) :
    ((k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) → R :=
  fun idx ↦
    T (Fin.cast (rfl : dim3 n₁ n₂ n₃ 0 = n₁) (idx 0))
      (Fin.cast (rfl : dim3 n₁ n₂ n₃ 1 = n₂) (idx 1))
      (Fin.cast (rfl : dim3 n₁ n₂ n₃ 2 = n₃) (idx 2))

/-- Definitional expansion of `toMultiway3`. -/
theorem toMultiway3_def {n₁ n₂ n₃ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ n₃ R) :
    toMultiway3 T = fun idx ↦
      T (Fin.cast (rfl : dim3 n₁ n₂ n₃ 0 = n₁) (idx 0))
        (Fin.cast (rfl : dim3 n₁ n₂ n₃ 1 = n₂) (idx 1))
        (Fin.cast (rfl : dim3 n₁ n₂ n₃ 2 = n₃) (idx 2)) := by rfl

/-- Entrywise evaluation of `toMultiway3`. -/
@[simp]
theorem toMultiway3_apply {n₁ n₂ n₃ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ n₃ R)
    (idx : (k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) :
    toMultiway3 T idx =
      T (Fin.cast (rfl : dim3 n₁ n₂ n₃ 0 = n₁) (idx 0))
        (Fin.cast (rfl : dim3 n₁ n₂ n₃ 1 = n₂) (idx 1))
        (Fin.cast (rfl : dim3 n₁ n₂ n₃ 2 = n₃) (idx 2)) := by rfl

/-- Round-trip identity `ofMultiway3 (toMultiway3 T) = T`. -/
@[simp]
theorem ofMultiway3_toMultiway3 {n₁ n₂ n₃ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ n₃ R) :
    ofMultiway3 (toMultiway3 T) = T := by
  ext i j k
  rw [ofMultiway3_apply, toMultiway3_apply]
  rfl

private lemma fin3_pi_eq_idx3 {n₁ n₂ n₃ : ℕ} (idx : (k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) :
    idx = idx3 (Fin.cast (rfl : dim3 n₁ n₂ n₃ 0 = n₁) (idx 0))
      (Fin.cast (rfl : dim3 n₁ n₂ n₃ 1 = n₂) (idx 1))
      (Fin.cast (rfl : dim3 n₁ n₂ n₃ 2 = n₃) (idx 2)) := by
  ext k; fin_cases k <;> rfl

/-- Round-trip identity `toMultiway3 (ofMultiway3 G) = G`. -/
@[simp]
theorem toMultiway3_ofMultiway3 {n₁ n₂ n₃ : ℕ} {R : Type*}
    (G : ((k : Fin 3) → Fin (dim3 n₁ n₂ n₃ k)) → R) :
    toMultiway3 (ofMultiway3 G) = G := by
  ext idx
  rw [toMultiway3_apply, ofMultiway3_apply]
  exact congrArg G (fin3_pi_eq_idx3 idx).symm

/-- Column-major vectorization of a third-order tensor `T : Tensor3 n₁ n₂ n₃ R` onto the product
index `(Fin n₃ × Fin n₂) × Fin n₁`, matching `(C ⊗ₖ B ⊗ₖ A) *ᵥ v` and `kroneckerSum3`. -/
def vec3 {n₁ n₂ n₃ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ n₃ R) :
    (Fin n₃ × Fin n₂) × Fin n₁ → R :=
  fun p ↦ T p.2 p.1.2 p.1.1

/-- Definitional expansion of `vec3`. -/
theorem vec3_def {n₁ n₂ n₃ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ n₃ R) :
    vec3 T = fun p ↦ T p.2 p.1.2 p.1.1 := by rfl

/-- Coordinate evaluation of `vec3 T` at `((k, j), i)`. -/
@[simp]
theorem vec3_apply {n₁ n₂ n₃ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ n₃ R)
    (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    vec3 T ((k, j), i) = T i j k := by rfl

/-- Injectivity of `vec3`. -/
theorem vec3_inj {n₁ n₂ n₃ : ℕ} {R : Type*} {T₁ T₂ : Tensor3 n₁ n₂ n₃ R} :
    vec3 T₁ = vec3 T₂ ↔ T₁ = T₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i j k; exact congr_fun h ((k, j), i)

/-- `vec3` commutes with addition of third-order tensors. -/
@[simp]
theorem vec3_add {n₁ n₂ n₃ : ℕ} {R : Type*} [Add R] (T₁ T₂ : Tensor3 n₁ n₂ n₃ R) :
    vec3 (T₁ + T₂) = vec3 T₁ + vec3 T₂ := by rfl

/-- `vec3` commutes with subtraction of third-order tensors. -/
@[simp]
theorem vec3_sub {n₁ n₂ n₃ : ℕ} {R : Type*} [Sub R] (T₁ T₂ : Tensor3 n₁ n₂ n₃ R) :
    vec3 (T₁ - T₂) = vec3 T₁ - vec3 T₂ := by rfl

/-- `vec3` commutes with scalar multiplication. -/
@[simp]
theorem vec3_smul {n₁ n₂ n₃ : ℕ} {R S : Type*} [SMul S R] (c : S) (T : Tensor3 n₁ n₂ n₃ R) :
    vec3 (c • T) = c • vec3 T := by rfl

/-- `vec3` maps `0` to `0`. -/
@[simp]
theorem vec3_zero {n₁ n₂ n₃ : ℕ} {R : Type*} [Zero R] :
    vec3 (0 : Tensor3 n₁ n₂ n₃ R) = 0 := by rfl

/-- `vec3` commutes with finite sums. -/
theorem vec3_sum {ι : Type*} {n₁ n₂ n₃ : ℕ} {R : Type*} [AddCommMonoid R]
    (s : Finset ι) (T : ι → Tensor3 n₁ n₂ n₃ R) :
    vec3 (∑ a ∈ s, T a) = ∑ a ∈ s, vec3 (T a) := by
  ext ⟨⟨k, j⟩, i⟩; simp

/-- Column-major vectorization `vec3` bundled as an `R`-linear equivalence. -/
def vec3LinearEquiv (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) :
    Tensor3 n₁ n₂ n₃ R ≃ₗ[R] ((Fin n₃ × Fin n₂) × Fin n₁ → R) where
  toFun := vec3
  invFun v i j k := v ((k, j), i)
  map_add' := vec3_add
  map_smul' := vec3_smul
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Evaluation of `vec3LinearEquiv` at `((k, j), i)`. -/
@[simp]
theorem vec3LinearEquiv_apply (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ)
    (T : Tensor3 n₁ n₂ n₃ R) (p : (Fin n₃ × Fin n₂) × Fin n₁) :
    vec3LinearEquiv R n₁ n₂ n₃ T p = T p.2 p.1.2 p.1.1 := by rfl

/-- Evaluation of `(vec3LinearEquiv R n₁ n₂ n₃).symm` at `(i, j, k)`. -/
@[simp]
theorem vec3LinearEquiv_symm_apply (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ)
    (v : (Fin n₃ × Fin n₂) × Fin n₁ → R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    (vec3LinearEquiv R n₁ n₂ n₃).symm v i j k = v ((k, j), i) := by rfl

/-- Product of the three mode dimensions equals `n₁ * n₂ * n₃`. -/
theorem prod_dim3_eq (n₁ n₂ n₃ : ℕ) :
    (∏ k : Fin 3, dim3 n₁ n₂ n₃ k) = n₁ * n₂ * n₃ := by
  simp [Fin.prod_univ_three, dim3, mul_assoc]

/-- Column-major flattening of a third-order tensor into a linear vector of length
`n₁ * n₂ * n₃`, bridged directly to `Matrix.colMajorVecEquiv`. -/
def colMajorVec3 (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) :
    Tensor3 n₁ n₂ n₃ R ≃ₗ[R] (Fin (n₁ * n₂ * n₃) → R) where
  toFun T := (Matrix.colMajorVecEquiv R (dim3 n₁ n₂ n₃) (toMultiway3 T)) ∘
    Fin.cast (prod_dim3_eq n₁ n₂ n₃).symm
  invFun v := ofMultiway3 ((Matrix.colMajorVecEquiv R (dim3 n₁ n₂ n₃)).symm
    (v ∘ Fin.cast (prod_dim3_eq n₁ n₂ n₃)))
  map_add' T₁ T₂ := by
    ext p
    have hadd : toMultiway3 (T₁ + T₂) = toMultiway3 T₁ + toMultiway3 T₂ := rfl
    simp only [Function.comp_apply, Pi.add_apply, hadd, map_add]
  map_smul' c T := by
    ext p
    have hsmul : toMultiway3 (c • T) = c • toMultiway3 T := rfl
    simp only [Function.comp_apply, Pi.smul_apply, hsmul, map_smul, RingHom.id_apply]
  left_inv T := by
    ext i j k
    change ofMultiway3 ((Matrix.colMajorVecEquiv R (dim3 n₁ n₂ n₃)).symm
      (((Matrix.colMajorVecEquiv R (dim3 n₁ n₂ n₃) (toMultiway3 T)) ∘
        Fin.cast (prod_dim3_eq n₁ n₂ n₃).symm) ∘ Fin.cast (prod_dim3_eq n₁ n₂ n₃))) i j k = T i j k
    rw [ofMultiway3_apply, Matrix.colMajorVecEquiv_symm_apply, Function.comp_apply,
      Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Matrix.colMajorVecEquiv_colMajorEquiv, toMultiway3_apply]
    rfl
  right_inv v := by
    ext p
    change Matrix.colMajorVecEquiv R (dim3 n₁ n₂ n₃)
      (toMultiway3 (ofMultiway3 ((Matrix.colMajorVecEquiv R (dim3 n₁ n₂ n₃)).symm
        (v ∘ Fin.cast (prod_dim3_eq n₁ n₂ n₃)))))
      (Fin.cast (prod_dim3_eq n₁ n₂ n₃).symm p) = v p
    rw [toMultiway3_ofMultiway3, Matrix.colMajorVecEquiv_apply, Matrix.colMajorVecEquiv_symm_apply,
      Equiv.apply_symm_apply]
    simp

/-- Evaluation of `colMajorVec3 R n₁ n₂ n₃ T` at `p : Fin (n₁ * n₂ * n₃)`. -/
@[simp]
theorem colMajorVec3_apply (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ)
    (T : Tensor3 n₁ n₂ n₃ R) (p : Fin (n₁ * n₂ * n₃)) :
    colMajorVec3 R n₁ n₂ n₃ T p =
      toMultiway3 T ((Matrix.colMajorEquiv (dim3 n₁ n₂ n₃)).symm
        (Fin.cast (prod_dim3_eq n₁ n₂ n₃).symm p)) := by
  exact Matrix.colMajorVecEquiv_apply (R := R) (dim3 n₁ n₂ n₃) (toMultiway3 T)
    (Fin.cast (prod_dim3_eq n₁ n₂ n₃).symm p)

/-- Strict upper bound `i + j * n₁ + k * (n₁ * n₂) < n₁ * n₂ * n₃`. -/
theorem linearIndex3_lt {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    i.1 + j.1 * n₁ + k.1 * (n₁ * n₂) < n₁ * n₂ * n₃ := by
  have hi : i.1 + 1 ≤ n₁ := i.2
  have hj : j.1 + 1 ≤ n₂ := j.2
  have hk : k.1 + 1 ≤ n₃ := k.2
  calc i.1 + j.1 * n₁ + k.1 * (n₁ * n₂)
      < n₁ + j.1 * n₁ + k.1 * (n₁ * n₂) := by omega
    _ = (j.1 + 1) * n₁ + k.1 * (n₁ * n₂) := by ring
    _ ≤ n₂ * n₁ + k.1 * (n₁ * n₂) := by gcongr
    _ = (k.1 + 1) * (n₁ * n₂) := by ring
    _ ≤ n₃ * (n₁ * n₂) := by gcongr
    _ = n₁ * n₂ * n₃ := by ring

/-- Evaluating `colMajorVec3 R n₁ n₂ n₃ T` at the linear index `i + j * n₁ + k * (n₁ * n₂)`
recovers `T i j k` (matching 1-based `p = i + (j - 1)n₁ + (k - 1)n₁n₂`). -/
theorem colMajorVec3_linearIndex (R : Type*) [Semiring R] {n₁ n₂ n₃ : ℕ}
    (T : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    colMajorVec3 R n₁ n₂ n₃ T
      ⟨i.1 + j.1 * n₁ + k.1 * (n₁ * n₂), linearIndex3_lt i j k⟩ = T i j k := by
  have hval : (Matrix.colMajorEquiv (dim3 n₁ n₂ n₃) (idx3 i j k) : ℕ) =
      i.1 + j.1 * n₁ + k.1 * (n₁ * n₂) := by
    rw [Matrix.val_colMajorEquiv]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fintype.prod_empty, mul_one, Fin.val_one,
      Fin.prod_univ_one, Fin.castLE_zero, Fin.val_two, Fin.prod_univ_two, dim3, idx3]
    rfl
  have hcast : Fin.cast (prod_dim3_eq n₁ n₂ n₃).symm
      ⟨i.1 + j.1 * n₁ + k.1 * (n₁ * n₂), linearIndex3_lt i j k⟩ =
      Matrix.colMajorEquiv (dim3 n₁ n₂ n₃) (idx3 i j k) :=
    Fin.ext hval.symm
  rw [colMajorVec3_apply, hcast, Equiv.symm_apply_apply, toMultiway3_apply]
  rfl

/-- Entrywise Hadamard product of two third-order tensors `A, B : Tensor3 n₁ n₂ n₃ R`. -/
def hadamard3 {n₁ n₂ n₃ : ℕ} {R : Type*} [Mul R] (A B : Tensor3 n₁ n₂ n₃ R) :
    Tensor3 n₁ n₂ n₃ R :=
  fun i j k ↦ A i j k * B i j k

/-- Definitional expansion of `hadamard3`. -/
theorem hadamard3_def {n₁ n₂ n₃ : ℕ} {R : Type*} [Mul R] (A B : Tensor3 n₁ n₂ n₃ R) :
    hadamard3 A B = fun i j k ↦ A i j k * B i j k := by rfl

/-- Entrywise evaluation of `hadamard3`. -/
@[simp]
theorem hadamard3_apply {n₁ n₂ n₃ : ℕ} {R : Type*} [Mul R]
    (A B : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    hadamard3 A B i j k = A i j k * B i j k := by rfl

/-- Compatibility of `vec3` with `hadamard3`: `vec3 (A ⊙₃ B) = vec3 A * vec3 B`. -/
@[simp]
theorem vec3_hadamard3 {n₁ n₂ n₃ : ℕ} {R : Type*} [Mul R] (A B : Tensor3 n₁ n₂ n₃ R) :
    vec3 (hadamard3 A B) = vec3 A * vec3 B := by
  ext ⟨⟨k, j⟩, i⟩; simp

/-- Compatibility of `colMajorVec3` with `hadamard3`. -/
theorem colMajorVec3_hadamard3 (R : Type*) [Semiring R] {n₁ n₂ n₃ : ℕ}
    (A B : Tensor3 n₁ n₂ n₃ R) :
    colMajorVec3 R n₁ n₂ n₃ (hadamard3 A B) =
      colMajorVec3 R n₁ n₂ n₃ A * colMajorVec3 R n₁ n₂ n₃ B := by
  ext p
  simp only [colMajorVec3_apply, Pi.mul_apply, toMultiway3_apply, hadamard3_apply]

/-- Rank-one factor tuple `factor3 u v w : (r : Fin 3) → Fin (dim3 n₁ n₂ n₃ r) → R`. -/
@[expose] def factor3 {n₁ n₂ n₃ : ℕ} {R : Type*}
    (u : Fin n₁ → R) (v : Fin n₂ → R) (w : Fin n₃ → R) :
    (r : Fin 3) → Fin (dim3 n₁ n₂ n₃ r) → R
  | 0 => u
  | 1 => v
  | 2 => w

/-- Three-way rank-one outer product `u ∘ v ∘ w` bridged to `Matrix.outerProd`. -/
def outerProd3 {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R]
    (u : Fin n₁ → R) (v : Fin n₂ → R) (w : Fin n₃ → R) : Tensor3 n₁ n₂ n₃ R :=
  ofMultiway3 (Matrix.outerProd (factor3 u v w))

/-- Definitional expansion of `outerProd3`. -/
theorem outerProd3_def {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R]
    (u : Fin n₁ → R) (v : Fin n₂ → R) (w : Fin n₃ → R) :
    outerProd3 u v w = ofMultiway3 (Matrix.outerProd (factor3 u v w)) := by rfl

/-- Entrywise evaluation of `outerProd3 u v w`. -/
@[simp]
theorem outerProd3_apply {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R]
    (u : Fin n₁ → R) (v : Fin n₂ → R) (w : Fin n₃ → R)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    outerProd3 u v w i j k = u i * v j * w k := by
  simp only [outerProd3_def, ofMultiway3_apply, Matrix.outerProd_apply, Fin.prod_univ_three]
  rfl

/-- General outer product of two multiway tensors of orders `m` and `q`, producing a tensor of
order `m + q`. -/
def tensorOuterProd {m q : ℕ} {p : Fin m → ℕ} {r : Fin q → ℕ} {R : Type*} [Mul R]
    (T : ((a : Fin m) → Fin (p a)) → R) (X : ((b : Fin q) → Fin (r b)) → R) :
    ((c : Fin (m + q)) → Fin (Fin.append p r c)) → R :=
  fun idx ↦
    T (fun a ↦ Fin.cast (Fin.append_left p r a) (idx (Fin.castAdd q a))) *
      X (fun b ↦ Fin.cast (Fin.append_right p r b) (idx (Fin.natAdd m b)))

/-- Definitional expansion of `tensorOuterProd`. -/
theorem tensorOuterProd_def {m q : ℕ} {p : Fin m → ℕ} {r : Fin q → ℕ} {R : Type*} [Mul R]
    (T : ((a : Fin m) → Fin (p a)) → R) (X : ((b : Fin q) → Fin (r b)) → R) :
    tensorOuterProd T X = fun idx ↦
      T (fun a ↦ Fin.cast (Fin.append_left p r a) (idx (Fin.castAdd q a))) *
        X (fun b ↦ Fin.cast (Fin.append_right p r b) (idx (Fin.natAdd m b))) := by
  rfl

/-- Entrywise evaluation of `tensorOuterProd`. -/
@[simp]
theorem tensorOuterProd_apply {m q : ℕ} {p : Fin m → ℕ} {r : Fin q → ℕ} {R : Type*} [Mul R]
    (T : ((a : Fin m) → Fin (p a)) → R) (X : ((b : Fin q) → Fin (r b)) → R)
    (idx : (c : Fin (m + q)) → Fin (Fin.append p r c)) :
    tensorOuterProd T X idx =
      T (fun a ↦ Fin.cast (Fin.append_left p r a) (idx (Fin.castAdd q a))) *
        X (fun b ↦ Fin.cast (Fin.append_right p r b) (idx (Fin.natAdd m b))) := by rfl

/-! ### 2. Mode-$1$, Mode-$2$, and Mode-$3$ Products via `Matrix.modeProd` -/

private lemma update0_dim3 (n₁ n₂ n₃ k₁ : ℕ) :
    Function.update (dim3 n₁ n₂ n₃) 0 k₁ = dim3 k₁ n₂ n₃ := by
  ext r; fin_cases r <;> rfl

private lemma update1_dim3 (n₁ n₂ n₃ k₂ : ℕ) :
    Function.update (dim3 n₁ n₂ n₃) 1 k₂ = dim3 n₁ k₂ n₃ := by
  ext r; fin_cases r <;> rfl

private lemma update2_dim3 (n₁ n₂ n₃ k₃ : ℕ) :
    Function.update (dim3 n₁ n₂ n₃) 2 k₃ = dim3 n₁ n₂ k₃ := by
  ext r; fin_cases r <;> rfl

/-- Mode-1 product `T ×₁ A` of a third-order tensor `T : Tensor3 n₁ n₂ n₃ R` with a matrix
`A : Matrix (Fin k₁) (Fin n₁) R`, defined via `Matrix.modeProd`. -/
def mode1Prod {n₁ n₂ n₃ k₁ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (A : Matrix (Fin k₁) (Fin n₁) R) : Tensor3 k₁ n₂ n₃ R :=
  ofMultiway3 (Matrix.castDimTensor (update0_dim3 n₁ n₂ n₃ k₁)
    (Matrix.modeProd (n := dim3 n₁ n₂ n₃) (0 : Fin 3) A (toMultiway3 T)))

/-- Mode-2 product `T ×₂ B` of a third-order tensor `T : Tensor3 n₁ n₂ n₃ R` with a matrix
`B : Matrix (Fin k₂) (Fin n₂) R`, defined via `Matrix.modeProd`. -/
def mode2Prod {n₁ n₂ n₃ k₂ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (B : Matrix (Fin k₂) (Fin n₂) R) : Tensor3 n₁ k₂ n₃ R :=
  ofMultiway3 (Matrix.castDimTensor (update1_dim3 n₁ n₂ n₃ k₂)
    (Matrix.modeProd (n := dim3 n₁ n₂ n₃) (1 : Fin 3) B (toMultiway3 T)))

/-- Mode-3 product `T ×₃ C` of a third-order tensor `T : Tensor3 n₁ n₂ n₃ R` with a matrix
`C : Matrix (Fin k₃) (Fin n₃) R`, defined via `Matrix.modeProd`. -/
def mode3Prod {n₁ n₂ n₃ k₃ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (C : Matrix (Fin k₃) (Fin n₃) R) : Tensor3 n₁ n₂ k₃ R :=
  ofMultiway3 (Matrix.castDimTensor (update2_dim3 n₁ n₂ n₃ k₃)
    (Matrix.modeProd (n := dim3 n₁ n₂ n₃) (2 : Fin 3) C (toMultiway3 T)))

/-- Entrywise formula for the mode-1 product `mode1Prod T A`. -/
@[simp]
theorem mode1Prod_apply {n₁ n₂ n₃ k₁ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (A : Matrix (Fin k₁) (Fin n₁) R)
    (i₁ : Fin k₁) (j₂ : Fin n₂) (j₃ : Fin n₃) :
    mode1Prod T A i₁ j₂ j₃ = ∑ j₁ : Fin n₁, A i₁ j₁ * T j₁ j₂ j₃ := by
  rw [mode1Prod, ofMultiway3_apply, Matrix.castDimTensor_apply,
    Matrix.modeProd_apply (n := dim3 n₁ n₂ n₃) (k := (0 : Fin 3)) (M := A)]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  simp only [toMultiway3_apply, Matrix.updateModeIndex_same,
    Matrix.updateModeIndex_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.updateModeIndex_ne (by decide : (2 : Fin 3) ≠ 0)]
  rfl

/-- Entrywise formula for the mode-2 product `mode2Prod T B`. -/
@[simp]
theorem mode2Prod_apply {n₁ n₂ n₃ k₂ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (B : Matrix (Fin k₂) (Fin n₂) R)
    (j₁ : Fin n₁) (i₂ : Fin k₂) (j₃ : Fin n₃) :
    mode2Prod T B j₁ i₂ j₃ = ∑ j₂ : Fin n₂, B i₂ j₂ * T j₁ j₂ j₃ := by
  rw [mode2Prod, ofMultiway3_apply, Matrix.castDimTensor_apply,
    Matrix.modeProd_apply (n := dim3 n₁ n₂ n₃) (k := (1 : Fin 3)) (M := B)]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  simp only [toMultiway3_apply, Matrix.updateModeIndex_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.updateModeIndex_same, Matrix.updateModeIndex_ne (by decide : (2 : Fin 3) ≠ 1)]
  rfl

/-- Entrywise formula for the mode-3 product `mode3Prod T C`. -/
@[simp]
theorem mode3Prod_apply {n₁ n₂ n₃ k₃ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (C : Matrix (Fin k₃) (Fin n₃) R)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (i₃ : Fin k₃) :
    mode3Prod T C j₁ j₂ i₃ = ∑ j₃ : Fin n₃, C i₃ j₃ * T j₁ j₂ j₃ := by
  rw [mode3Prod, ofMultiway3_apply, Matrix.castDimTensor_apply,
    Matrix.modeProd_apply (n := dim3 n₁ n₂ n₃) (k := (2 : Fin 3)) (M := C)]
  refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
  simp only [toMultiway3_apply, Matrix.updateModeIndex_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.updateModeIndex_ne (by decide : (1 : Fin 3) ≠ 2), Matrix.updateModeIndex_same]
  rfl

/-- Mode-1 product with the identity matrix leaves `T` unchanged. -/
@[simp]
theorem mode1Prod_one {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R] (T : Tensor3 n₁ n₂ n₃ R) :
    mode1Prod T (1 : Matrix (Fin n₁) (Fin n₁) R) = T := by
  ext i j k; simp [Matrix.one_apply]

/-- Mode-2 product with the identity matrix leaves `T` unchanged. -/
@[simp]
theorem mode2Prod_one {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R] (T : Tensor3 n₁ n₂ n₃ R) :
    mode2Prod T (1 : Matrix (Fin n₂) (Fin n₂) R) = T := by
  ext i j k; simp [Matrix.one_apply]

/-- Mode-3 product with the identity matrix leaves `T` unchanged. -/
@[simp]
theorem mode3Prod_one {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R] (T : Tensor3 n₁ n₂ n₃ R) :
    mode3Prod T (1 : Matrix (Fin n₃) (Fin n₃) R) = T := by
  ext i j k; simp [Matrix.one_apply]

/-- Sequential mode-1 composition `(T ×₁ A₁) ×₁ A₂ = T ×₁ (A₂ * A₁)`. -/
theorem mode1Prod_mode1Prod {n₁ n₂ n₃ k₁ m₁ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (A₁ : Matrix (Fin k₁) (Fin n₁) R) (A₂ : Matrix (Fin m₁) (Fin k₁) R) :
    mode1Prod (mode1Prod T A₁) A₂ = mode1Prod T (A₂ * A₁) := by
  ext i j k
  simp only [mode1Prod_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Sequential mode-2 composition `(T ×₂ B₁) ×₂ B₂ = T ×₂ (B₂ * B₁)`. -/
theorem mode2Prod_mode2Prod {n₁ n₂ n₃ k₂ m₂ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (B₁ : Matrix (Fin k₂) (Fin n₂) R) (B₂ : Matrix (Fin m₂) (Fin k₂) R) :
    mode2Prod (mode2Prod T B₁) B₂ = mode2Prod T (B₂ * B₁) := by
  ext i j k
  simp only [mode2Prod_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Sequential mode-3 composition `(T ×₃ C₁) ×₃ C₂ = T ×₃ (C₂ * C₁)`. -/
theorem mode3Prod_mode3Prod {n₁ n₂ n₃ k₃ m₃ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 n₁ n₂ n₃ R) (C₁ : Matrix (Fin k₃) (Fin n₃) R) (C₂ : Matrix (Fin m₃) (Fin k₃) R) :
    mode3Prod (mode3Prod T C₁) C₂ = mode3Prod T (C₂ * C₁) := by
  ext i j k
  simp only [mode3Prod_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Additivity of `mode1Prod` in the tensor argument. -/
theorem mode1Prod_add {n₁ n₂ n₃ k₁ : ℕ} {R : Type*} [CommSemiring R]
    (T₁ T₂ : Tensor3 n₁ n₂ n₃ R) (A : Matrix (Fin k₁) (Fin n₁) R) :
    mode1Prod (T₁ + T₂) A = mode1Prod T₁ A + mode1Prod T₂ A := by
  ext i j k; simp [mul_add, Finset.sum_add_distrib]

/-- Additivity of `mode2Prod` in the tensor argument. -/
theorem mode2Prod_add {n₁ n₂ n₃ k₂ : ℕ} {R : Type*} [CommSemiring R]
    (T₁ T₂ : Tensor3 n₁ n₂ n₃ R) (B : Matrix (Fin k₂) (Fin n₂) R) :
    mode2Prod (T₁ + T₂) B = mode2Prod T₁ B + mode2Prod T₂ B := by
  ext i j k; simp [mul_add, Finset.sum_add_distrib]

/-- Additivity of `mode3Prod` in the tensor argument. -/
theorem mode3Prod_add {n₁ n₂ n₃ k₃ : ℕ} {R : Type*} [CommSemiring R]
    (T₁ T₂ : Tensor3 n₁ n₂ n₃ R) (C : Matrix (Fin k₃) (Fin n₃) R) :
    mode3Prod (T₁ + T₂) C = mode3Prod T₁ C + mode3Prod T₂ C := by
  ext i j k; simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `mode1Prod` in the tensor argument. -/
theorem mode1Prod_smul {n₁ n₂ n₃ k₁ : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (T : Tensor3 n₁ n₂ n₃ R) (A : Matrix (Fin k₁) (Fin n₁) R) :
    mode1Prod (c • T) A = c • mode1Prod T A := by
  ext i j k; simp only [mode1Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `mode2Prod` in the tensor argument. -/
theorem mode2Prod_smul {n₁ n₂ n₃ k₂ : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (T : Tensor3 n₁ n₂ n₃ R) (B : Matrix (Fin k₂) (Fin n₂) R) :
    mode2Prod (c • T) B = c • mode2Prod T B := by
  ext i j k; simp only [mode2Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `mode3Prod` in the tensor argument. -/
theorem mode3Prod_smul {n₁ n₂ n₃ k₃ : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (T : Tensor3 n₁ n₂ n₃ R) (C : Matrix (Fin k₃) (Fin n₃) R) :
    mode3Prod (c • T) C = c • mode3Prod T C := by
  ext i j k; simp only [mode3Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Embed an `n₁ × n₂` matrix as a third-order tensor of shape `n₁ × n₂ × 1`. -/
def matToTensor3 {n₁ n₂ : ℕ} {R : Type*} (M : Matrix (Fin n₁) (Fin n₂) R) :
    Tensor3 n₁ n₂ 1 R :=
  fun i j _ ↦ M i j

/-- Extract an `n₁ × n₂` matrix from a third-order tensor of shape `n₁ × n₂ × 1`. -/
def tensor3ToMat {n₁ n₂ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ 1 R) :
    Matrix (Fin n₁) (Fin n₂) R :=
  Matrix.of fun i j ↦ T i j 0

@[simp]
theorem matToTensor3_apply {n₁ n₂ : ℕ} {R : Type*}
    (M : Matrix (Fin n₁) (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) (k : Fin 1) :
    matToTensor3 M i j k = M i j := by rfl

@[simp]
theorem tensor3ToMat_apply {n₁ n₂ : ℕ} {R : Type*}
    (T : Tensor3 n₁ n₂ 1 R) (i : Fin n₁) (j : Fin n₂) :
    tensor3ToMat T i j = T i j 0 := by rfl

@[simp]
theorem tensor3ToMat_matToTensor3 {n₁ n₂ : ℕ} {R : Type*} (M : Matrix (Fin n₁) (Fin n₂) R) :
    tensor3ToMat (matToTensor3 M) = M := by rfl

@[simp]
theorem matToTensor3_tensor3ToMat {n₁ n₂ : ℕ} {R : Type*} (T : Tensor3 n₁ n₂ 1 R) :
    matToTensor3 (tensor3ToMat T) = T := by
  ext i j k; fin_cases k; rfl

/-- Two-mode specialization of mode-1 product: `Y ×₁ B = B * Y`. -/
theorem tensor3ToMat_mode1Prod {n₁ n₂ k₁ : ℕ} {R : Type*} [CommSemiring R]
    (Y : Matrix (Fin n₁) (Fin n₂) R) (B : Matrix (Fin k₁) (Fin n₁) R) :
    tensor3ToMat (mode1Prod (matToTensor3 Y) B) = B * Y := by
  ext i j; simp [Matrix.mul_apply]

/-- Two-mode specialization of mode-2 product: `Y ×₂ C = Y * Cᵀ`. -/
theorem tensor3ToMat_mode2Prod {n₁ n₂ k₂ : ℕ} {R : Type*} [CommSemiring R]
    (Y : Matrix (Fin n₁) (Fin n₂) R) (C : Matrix (Fin k₂) (Fin n₂) R) :
    tensor3ToMat (mode2Prod (matToTensor3 Y) C) = Y * Cᵀ := by
  ext i j; simp [Matrix.mul_apply, mul_comm]

/-! ### 3. Vectorization Identities and Kronecker-Sum System Equivalences -/

/-- Compatibility of vectorization with triple matrix products:
`(Cᵀ ⊗ₖ A) *ᵥ B.vec = (A * B * C).vec` for matrices `A : Matrix (Fin k) (Fin l) R`,
`B : Matrix (Fin l) (Fin m) R`, and `C : Matrix (Fin m) (Fin n) R`. -/
theorem vec_mul_mul_eq_transpose_kronecker_mulVec {k l m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin k) (Fin l) R) (B : Matrix (Fin l) (Fin m) R) (C : Matrix (Fin m) (Fin n) R) :
    (Cᵀ ⊗ₖ A) *ᵥ B.vec = (A * B * C).vec := by
  simpa using Matrix.kronecker_mulVec_vec A B Cᵀ

/-- Compatibility of vectorization with Hadamard products:
`(A ⊙ B).vec = A.vec * B.vec` for matrices `A, B : Matrix (Fin n) (Fin m) R`. -/
theorem vec_hadamard_eq_mul {n m : ℕ} {R : Type*} [Mul R]
    (A B : Matrix (Fin n) (Fin m) R) :
    (A ⊙ B).vec = A.vec * B.vec :=
  Matrix.vec_hadamard A B

/-- Connection between outer product of column vectors (`Matrix.vecMulVec`) and the Kronecker
product:
`(Matrix.vecMulVec u v).vec =`
`(Matrix.replicateCol Unit v ⊗ₖ Matrix.replicateCol Unit u).col ((), ())`. -/
theorem vec_vecMulVec_eq_kronecker {m n : ℕ} {R : Type*} [CommMagma R]
    (u : Fin m → R) (v : Fin n → R) :
    (Matrix.vecMulVec u v).vec =
      (Matrix.replicateCol Unit v ⊗ₖ Matrix.replicateCol Unit u).col ((), ()) := by
  ext ⟨j, i⟩; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Basis expansion of a third-order tensor in terms of outer products of canonical unit vectors.
-/
theorem tensor3_eq_sum_outerProd3 {d₁ d₂ d₃ : ℕ} {R : Type*} [CommSemiring R]
    (T : Tensor3 d₁ d₂ d₃ R) :
    T = ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₂, ∑ i₃ : Fin d₃,
      T i₁ i₂ i₃ • outerProd3 (Pi.single i₁ 1) (Pi.single i₂ 1) (Pi.single i₃ 1) := by
  ext a b c
  symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerProd3_apply]
  refine (Finset.sum_eq_single a
    (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun i₃ _ ↦ by
      simp [Pi.single_eq_of_ne (Ne.symm hi₁)])
    (fun h ↦ False.elim (h (Finset.mem_univ a)))).trans ?_
  refine (Finset.sum_eq_single b
    (fun i₂ _ hi₂ ↦ Finset.sum_eq_zero fun i₃ _ ↦ by
      simp [Pi.single_eq_of_ne (Ne.symm hi₂)])
    (fun h ↦ False.elim (h (Finset.mem_univ b)))).trans ?_
  refine (Finset.sum_eq_single c
    (fun i₃ _ hi₃ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hi₃)])
    (fun h ↦ False.elim (h (Finset.mem_univ c)))).trans ?_
  simp

/-- Action of three-mode contraction `(u ∘ v ∘ w) ×₁ A ×₂ B ×₃ C` on a rank-one outer product. -/
theorem mode3Prod_mode2Prod_mode1Prod_outerProd3 {d₁ d₂ d₃ k₁ k₂ k₃ : ℕ} {R : Type*}
    [CommSemiring R] (u : Fin d₁ → R) (v : Fin d₂ → R) (w : Fin d₃ → R)
    (A : Matrix (Fin k₁) (Fin d₁) R) (B : Matrix (Fin k₂) (Fin d₂) R)
    (C : Matrix (Fin k₃) (Fin d₃) R) :
    mode3Prod (mode2Prod (mode1Prod (outerProd3 u v w) A) B) C =
      outerProd3 (A *ᵥ u) (B *ᵥ v) (C *ᵥ w) := by
  ext i₁ i₂ i₃
  simp only [mode3Prod_apply, mode2Prod_apply, mode1Prod_apply, outerProd3_apply,
    mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ ?_
  ring

/-- Vectorization of the three-mode product of a third-order tensor:
for `T : Tensor3 d₁ d₂ d₃ R`, `A : Matrix (Fin k₁) (Fin d₁) R`,
`B : Matrix (Fin k₂) (Fin d₂) R`, and `C : Matrix (Fin k₃) (Fin d₃) R`,
`vec3 (mode3Prod (mode2Prod (mode1Prod T A) B) C) = (C ⊗ₖ B ⊗ₖ A) *ᵥ vec3 T`. -/
theorem vec3_mode3Prod_mode2Prod_mode1Prod {d₁ d₂ d₃ k₁ k₂ k₃ : ℕ} {R : Type*}
    [CommSemiring R] (T : Tensor3 d₁ d₂ d₃ R)
    (A : Matrix (Fin k₁) (Fin d₁) R) (B : Matrix (Fin k₂) (Fin d₂) R)
    (C : Matrix (Fin k₃) (Fin d₃) R) :
    vec3 (mode3Prod (mode2Prod (mode1Prod T A) B) C) = (C ⊗ₖ B ⊗ₖ A) *ᵥ vec3 T := by
  ext ⟨⟨i₃, i₂⟩, i₁⟩
  simp only [vec3_apply, mode3Prod_apply, mode2Prod_apply, mode1Prod_apply, mulVec, dotProduct,
    kronecker_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ ?_
  ring

/-- Canonical column-major bijection `(Fin n₃ × Fin n₂) × Fin n₁ ≃ Fin (n₁ * n₂ * n₃)`. -/
def prod3ToFinEquiv (n₁ n₂ n₃ : ℕ) :
    (Fin n₃ × Fin n₂) × Fin n₁ ≃ Fin (n₁ * n₂ * n₃) :=
  ((finProdFinEquiv.prodCongr (Equiv.refl (Fin n₁))).trans finProdFinEquiv).trans
    (finCongr (by ring))

/-- Coordinate value of `prod3ToFinEquiv n₁ n₂ n₃ ((k, j), i)` is `i + j * n₁ + k * (n₁ * n₂)`. -/
theorem prod3ToFinEquiv_apply (n₁ n₂ n₃ : ℕ) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    (prod3ToFinEquiv n₁ n₂ n₃ ((k, j), i) : ℕ) = i.1 + j.1 * n₁ + k.1 * (n₁ * n₂) := by
  simp only [prod3ToFinEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, finProdFinEquiv,
    Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast]
  change i.1 + n₁ * (j.1 + n₂ * k.1) = i.1 + j.1 * n₁ + k.1 * (n₁ * n₂)
  ring

/-- Linear-index (`Fin (k₁ * k₂ * k₃)`) vectorization of the three-mode product via `colMajorVec3`.
-/
theorem colMajorVec3_mode3Prod_mode2Prod_mode1Prod {d₁ d₂ d₃ k₁ k₂ k₃ : ℕ} {R : Type*}
    [CommSemiring R] (T : Tensor3 d₁ d₂ d₃ R)
    (A : Matrix (Fin k₁) (Fin d₁) R) (B : Matrix (Fin k₂) (Fin d₂) R)
    (C : Matrix (Fin k₃) (Fin d₃) R) :
    colMajorVec3 R k₁ k₂ k₃ (mode3Prod (mode2Prod (mode1Prod T A) B) C) =
      ((C ⊗ₖ B ⊗ₖ A).reindex (prod3ToFinEquiv k₁ k₂ k₃) (prod3ToFinEquiv d₁ d₂ d₃)) *ᵥ
        colMajorVec3 R d₁ d₂ d₃ T := by
  have hcol : ∀ {m₁ m₂ m₃ : ℕ} (S : Tensor3 m₁ m₂ m₃ R) (p : (Fin m₃ × Fin m₂) × Fin m₁),
      colMajorVec3 R m₁ m₂ m₃ S (prod3ToFinEquiv m₁ m₂ m₃ p) = vec3 S p := by
    intro m₁ m₂ m₃ S ⟨⟨k, j⟩, i⟩
    have hidx : prod3ToFinEquiv m₁ m₂ m₃ ((k, j), i) =
        ⟨i.1 + j.1 * m₁ + k.1 * (m₁ * m₂), linearIndex3_lt i j k⟩ :=
      Fin.ext (prod3ToFinEquiv_apply m₁ m₂ m₃ k j i)
    rw [hidx, colMajorVec3_linearIndex, vec3_apply]
  ext q
  obtain ⟨p, rfl⟩ := (prod3ToFinEquiv k₁ k₂ k₃).surjective q
  rw [hcol, vec3_mode3Prod_mode2Prod_mode1Prod, mulVec, dotProduct, mulVec, dotProduct]
  rw [← (prod3ToFinEquiv d₁ d₂ d₃).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hcol]

/-- Sylvester matrix equation equivalence:
For `A : Matrix (Fin n) (Fin n) R`, `B : Matrix (Fin m) (Fin m) R`, and
`X, Y : Matrix (Fin m) (Fin n) R`, `(A ⊕ B) *ᵥ X.vec = Y.vec ↔ X * Aᵀ + B * X = Y`. -/
theorem kroneckerSum_mulVec_vec_iff_sylvester {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (X Y : Matrix (Fin m) (Fin n) R) :
    kroneckerSum A B *ᵥ X.vec = Y.vec ↔ X * Aᵀ + B * X = Y := by
  rw [← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec B A X, Matrix.vec_inj, add_comm]

/-- Action of `kroneckerSum3 A B C` on `vec3 X` equals
`vec3 (mode3Prod X A + mode2Prod X B + mode1Prod X C)`. -/
theorem vec3_sylvesterTensor {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n₃) (Fin n₃) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (C : Matrix (Fin n₁) (Fin n₁) R) (X : Tensor3 n₁ n₂ n₃ R) :
    vec3 (mode3Prod X A + mode2Prod X B + mode1Prod X C) =
      kroneckerSum3 A B C *ᵥ vec3 X := by
  have h1 : vec3 (mode1Prod X C) = ((1 : Matrix (Fin n₃) (Fin n₃) R) ⊗ₖ
      (1 : Matrix (Fin n₂) (Fin n₂) R) ⊗ₖ C) *ᵥ vec3 X := by
    have h := vec3_mode3Prod_mode2Prod_mode1Prod X C
      (1 : Matrix (Fin n₂) (Fin n₂) R) (1 : Matrix (Fin n₃) (Fin n₃) R)
    simpa only [mode2Prod_one, mode3Prod_one] using h
  have h2 : vec3 (mode2Prod X B) = ((1 : Matrix (Fin n₃) (Fin n₃) R) ⊗ₖ B ⊗ₖ
      (1 : Matrix (Fin n₁) (Fin n₁) R)) *ᵥ vec3 X := by
    have h := vec3_mode3Prod_mode2Prod_mode1Prod X
      (1 : Matrix (Fin n₁) (Fin n₁) R) B (1 : Matrix (Fin n₃) (Fin n₃) R)
    simpa only [mode1Prod_one, mode3Prod_one] using h
  have h3 : vec3 (mode3Prod X A) = (A ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) R) ⊗ₖ
      (1 : Matrix (Fin n₁) (Fin n₁) R)) *ᵥ vec3 X := by
    have h := vec3_mode3Prod_mode2Prod_mode1Prod X
      (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) A
    simpa only [mode1Prod_one, mode2Prod_one] using h
  rw [vec3_add, vec3_add, h3, h2, h1, kroneckerSum3_def, kroneckerSum_def, kroneckerSum_def,
    Matrix.one_kronecker_one, add_kronecker, add_mulVec, add_mulVec]

/-- Sylvester tensor equation equivalence:
For `A : Matrix (Fin n₃) (Fin n₃) R`, `B : Matrix (Fin n₂) (Fin n₂) R`,
`C : Matrix (Fin n₁) (Fin n₁) R`, and `X, Y : Tensor3 n₁ n₂ n₃ R`,
`(A ⊕ B ⊕ C) *ᵥ vec3 X = vec3 Y ↔ X ×₃ A + X ×₂ B + X ×₁ C = Y`. -/
theorem kroneckerSum3_mulVec_vec3_iff_sylvesterTensor {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n₃) (Fin n₃) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (C : Matrix (Fin n₁) (Fin n₁) R) (X Y : Tensor3 n₁ n₂ n₃ R) :
    kroneckerSum3 A B C *ᵥ vec3 X = vec3 Y ↔
      mode3Prod X A + mode2Prod X B + mode1Prod X C = Y := by
  rw [← vec3_sylvesterTensor A B C X, vec3_inj]

/-- Witness for the reversed matrix-dimension assignment
`A ∈ ℂ^{n₁×n₁}, B ∈ ℂ^{n₂×n₂}, C ∈ ℂ^{n₃×n₃}` when `n₁ ≠ n₃` (`n₁ = 1, n₂ = 2, n₃ = 3`):
for `X : Tensor3 1 2 3 ℂ`, `vec3 X` is indexed by `(Fin 3 × Fin 2) × Fin 1`, whereas
`kroneckerSum3 A B C` with `A : Matrix (Fin 1) (Fin 1) ℂ`, `B : Matrix (Fin 2) (Fin 2) ℂ`,
`C : Matrix (Fin 3) (Fin 3) ℂ` acts on `(Fin 1 × Fin 2) × Fin 3` and cannot contract `X` along
mode 3 (`Fin 3`) by `A` (`Fin 1`) or mode 1 (`Fin 1`) by `C` (`Fin 3`); moreover, even after
linear-index flattening to `Fin (1 * 2 * 3) → ℂ`, the unswapped operator `kroneckerSum3 A B C`
differs from `X ↦ X ×₃ C + X ×₂ B + X ×₁ A`. -/
theorem sylvesterTensor_reversed_dim_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := 0
    let C : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let X : Tensor3 1 2 3 ℂ := fun _ j k ↦ if j = 0 ∧ k = 1 then 1 else 0
    let eRev : (Fin 1 × Fin 2) × Fin 3 ≃ Fin (1 * 2 * 3) :=
      (prod3ToFinEquiv 3 2 1).trans (finCongr (by decide))
    Fintype.card (Fin 1) ≠ Fintype.card (Fin 3) ∧
      ((kroneckerSum3 A B C).reindex eRev eRev) *ᵥ colMajorVec3 ℂ 1 2 3 X ≠
        colMajorVec3 ℂ 1 2 3 (mode3Prod X C + mode2Prod X B + mode1Prod X A) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  intro hbad
  let X : Tensor3 1 2 3 ℂ := fun _ j k ↦ if j = 0 ∧ k = 1 then 1 else 0
  let C : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let eRev : (Fin 1 × Fin 2) × Fin 3 ≃ Fin (1 * 2 * 3) :=
    (prod3ToFinEquiv 3 2 1).trans (finCongr (by decide))
  have hrhs0 : colMajorVec3 ℂ 1 2 3 (mode3Prod X C + mode2Prod X 0 + mode1Prod X 0)
      ⟨0, by decide⟩ = 1 := by
    have hlin := colMajorVec3_linearIndex ℂ
      (mode3Prod X C + mode2Prod X (0 : Matrix (Fin 2) (Fin 2) ℂ) +
        mode1Prod X (0 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 0
    simpa [X, C, Fin.sum_univ_three] using hlin
  have hx_val : ∀ p : (Fin 1 × Fin 2) × Fin 3,
      colMajorVec3 ℂ 1 2 3 X (eRev p) = if eRev p = ⟨2, by decide⟩ then 1 else 0 := by
    intro p
    have h2 : colMajorVec3 ℂ 1 2 3 X ⟨2, by decide⟩ = 1 := by
      simpa [X] using colMajorVec3_linearIndex ℂ X 0 0 ⟨1, by decide⟩
    by_cases hp : eRev p = ⟨2, by decide⟩
    · rw [hp, h2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      obtain ⟨⟨i, j, k⟩, hlin⟩ :
          ∃ q : Fin 1 × Fin 2 × Fin 3,
            (⟨q.1.1 + q.2.1.1 * 1 + q.2.2.1 * (1 * 2),
              linearIndex3_lt q.1 q.2.1 q.2.2⟩ : Fin (1 * 2 * 3)) = eRev p := by
        let r := (prod3ToFinEquiv 1 2 3).symm (eRev p)
        refine ⟨(r.2, r.1.2, r.1.1), Fin.ext ?_⟩
        simpa using (prod3ToFinEquiv_apply 1 2 3 r.1.1 r.1.2 r.2).symm.trans
          (congrArg Fin.val ((prod3ToFinEquiv 1 2 3).apply_symm_apply (eRev p)))
      rw [← hlin, colMajorVec3_linearIndex]
      have hjk : ¬(j = 0 ∧ k = ⟨1, by decide⟩) := by
        rintro ⟨rfl, rfl⟩
        apply hp
        rw [← hlin]
        have hi0 : i = 0 := Subsingleton.elim _ _
        subst hi0
        rfl
      simpa [X] using hjk
  have he0 : eRev.symm ⟨0, by decide⟩ = ((0, 0), 0) := by
    apply eRev.injective
    rw [Equiv.apply_symm_apply]
    ext
    simpa [eRev] using (prod3ToFinEquiv_apply 3 2 1 0 0 0).symm
  have he2 : eRev.symm ⟨2, by decide⟩ = ((0, 0), ⟨2, by decide⟩) := by
    apply eRev.injective
    rw [Equiv.apply_symm_apply]
    ext
    simpa [eRev] using (prod3ToFinEquiv_apply 3 2 1 0 0 ⟨2, by decide⟩).symm
  have h0 :
      (((kroneckerSum3 (0 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ) C).reindex
        eRev eRev) *ᵥ colMajorVec3 ℂ 1 2 3 X) ⟨0, by decide⟩ =
      colMajorVec3 ℂ 1 2 3 (mode3Prod X C + mode2Prod X 0 + mode1Prod X 0) ⟨0, by decide⟩ :=
    congr_fun hbad ⟨0, by decide⟩
  rw [hrhs0, Matrix.mulVec, dotProduct, ← eRev.sum_comp] at h0
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hx_val, mul_ite,
    mul_one, mul_zero] at h0
  rw [Finset.sum_eq_single (eRev.symm ⟨2, by decide⟩)
    (fun q _ hq ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (eRev.injective (h.trans (eRev.apply_symm_apply _).symm)) hq)
    (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Equiv.apply_symm_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, he0, he2] at h0
  simp [kroneckerSum3_apply, C] at h0

/-! ### 4. Inverse of Kronecker Sum of Diagonal Matrices -/

/-- The Kronecker sum `diag(λ₃) ⊕ diag(λ₂) ⊕ diag(λ₁)` is diagonal with diagonal entries
`vec3 (fun i j k ↦ λ₁ i + λ₂ j + λ₃ k)`. -/
theorem kroneckerSum3_diagonal_eq {n₁ n₂ n₃ : ℕ} {R : Type*} [CommSemiring R]
    (lam₁ : Fin n₁ → R) (lam₂ : Fin n₂ → R) (lam₃ : Fin n₃ → R) :
    kroneckerSum3 (diagonal lam₃) (diagonal lam₂) (diagonal lam₁) =
      diagonal (vec3 fun i j k ↦ lam₁ i + lam₂ j + lam₃ k) := by
  ext ⟨⟨k₁, j₁⟩, i₁⟩ ⟨⟨k₂, j₂⟩, i₂⟩
  simp only [kroneckerSum3_apply, diagonal_apply, vec3_apply, Prod.mk.injEq]
  by_cases hk : k₁ = k₂ <;> by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
    simp [hk, hj, hi, add_comm, add_left_comm]

/-- The two-factor Kronecker sum `diag(λ₂) ⊕ diag(λ₁)` is diagonal with diagonal entries
`(Matrix.of fun i j ↦ λ₁ i + λ₂ j).vec`. -/
theorem kroneckerSum_diagonal_eq {n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (lam₁ : Fin n₁ → R) (lam₂ : Fin n₂ → R) :
    kroneckerSum (diagonal lam₂) (diagonal lam₁) =
      diagonal (Matrix.of fun i j ↦ lam₁ i + lam₂ j).vec := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [kroneckerSum_apply, diagonal_apply, vec_of, Function.uncurry_apply_pair, flip,
    Prod.mk.injEq]
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;> simp [hj, hi, add_comm]

/-- Inverse of a three-factor Kronecker sum of diagonal matrices:
if `λ₁ i + λ₂ j + λ₃ k ≠ 0` for all `i, j, k`, then
`(diag(λ₃) ⊕ diag(λ₂) ⊕ diag(λ₁))⁻¹ = diag(vec3 C)` where `C i j k = (λ₁ i + λ₂ j + λ₃ k)⁻¹`. -/
theorem inv_kroneckerSum3_diagonal {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (lam₃ : Fin n₃ → K)
    (hsum : ∀ i j k, lam₁ i + lam₂ j + lam₃ k ≠ 0) :
    (kroneckerSum3 (diagonal lam₃) (diagonal lam₂) (diagonal lam₁))⁻¹ =
      diagonal (vec3 fun i j k ↦ (lam₁ i + lam₂ j + lam₃ k)⁻¹) := by
  rw [kroneckerSum3_diagonal_eq]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  convert diagonal_one with ⟨⟨k, j⟩, i⟩
  simp [hsum i j k]

/-- Invertibility (`IsUnit`) of `diag(λ₃) ⊕ diag(λ₂) ⊕ diag(λ₁)` when `λ₁ i + λ₂ j + λ₃ k ≠ 0`. -/
theorem isUnit_kroneckerSum3_diagonal {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K) (lam₃ : Fin n₃ → K)
    (hsum : ∀ i j k, lam₁ i + lam₂ j + lam₃ k ≠ 0) :
    IsUnit (kroneckerSum3 (diagonal lam₃) (diagonal lam₂) (diagonal lam₁)) := by
  rw [kroneckerSum3_diagonal_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  rintro ⟨⟨k, j⟩, i⟩ _
  simpa using hsum i j k

/-- Inverse of a two-factor Kronecker sum of diagonal matrices:
if `λ₁ i + λ₂ j ≠ 0` for all `i, j`, then
`(diag(λ₂) ⊕ diag(λ₁))⁻¹ = diag((Matrix.of fun i j ↦ (λ₁ i + λ₂ j)⁻¹).vec)`. -/
theorem inv_kroneckerSum_diagonal {n₁ n₂ : ℕ} {K : Type*} [Field K]
    (lam₁ : Fin n₁ → K) (lam₂ : Fin n₂ → K)
    (hsum : ∀ i j, lam₁ i + lam₂ j ≠ 0) :
    (kroneckerSum (diagonal lam₂) (diagonal lam₁))⁻¹ =
      diagonal (Matrix.of fun i j ↦ (lam₁ i + lam₂ j)⁻¹).vec := by
  rw [kroneckerSum_diagonal_eq]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  convert diagonal_one with ⟨j, i⟩
  simp [hsum i j]

end TensorBasics

end Papers.arxiv_2410_04026
