module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v1,
   https://arxiv.org/abs/2406.06942v1, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.TubalTensor.Algebra

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kronecker Vectorizations, Permutation Operators, and `⋆_M`-Product Jacobian Bounds

Kronecker vectorization calculus for third-order tubal tensors, mode-3-to-tensor and matrix
transposition permutation matrices, block-diagonal facewise vectorization, standard Frobenius norm
identities and bounds, explicit `Fin 2 × Fin 1 × Fin 2` counterexamples for the un-permuted
displayed Jacobian formulas, and repaired `⋆_M`-product vectorization operators `starMVecJac₁`–
`starMVecJac₅` with both sharp orthogonal-invariance bounds and dimension-polynomial bounds.

## Main declarations

* `Papers.«arxiv-2406.06942».vec_mul_eq_transpose_kronecker_one_mulVec`,
  `Papers.«arxiv-2406.06942».frobenius_norm_kronecker`: matrix Kronecker vectorization and
  Frobenius multiplicativity `‖X ⊗ₖ Y‖ = ‖X‖ * ‖Y‖`.
* `Papers.«arxiv-2406.06942».tensorVec`, `Papers.«arxiv-2406.06942».tensorVecLinearEquiv`,
  `Papers.«arxiv-2406.06942».dotProduct_tensorVec`, `Papers.«arxiv-2406.06942».norm_toLp_tensorVec`:
  frontal-slice-stacked tensor vectorization and Euclidean/Frobenius isometry.
* `Papers.«arxiv-2406.06942».mode3ToTensorPerm`, `Papers.«arxiv-2406.06942».vecTransposePerm`,
  `Papers.«arxiv-2406.06942».blockDiagSlice`: mode-3-to-tensor permutation `P_{m₁ m₂ m₃}`,
  commutation permutation `Q_{m₁ m₂}`, and slicewise block-diagonal matrix operator, together with
  their orthogonality, vectorization, and Frobenius norm identities.
* `Papers.«arxiv-2406.06942».paperStarMVecJac₁Fin_mulVec_ne`,
  `Papers.«arxiv-2406.06942».paperStarMVecJac₂Fin_mulVec_ne`,
  `Papers.«arxiv-2406.06942».paperStarMVecJac₄Fin_mulVec_ne`,
  `Papers.«arxiv-2406.06942».paperStarMVecJac₅Fin_mulVec_ne`: `Fin 2 × Fin 1 × Fin 2` column-major
  counterexamples at `M = 1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ`.
* `Papers.«arxiv-2406.06942».starMVecJac₁`–`Papers.«arxiv-2406.06942».starMVecJac₅`: exact
  `⋆_M`-product vectorization matrices, Kronecker conjugation simplifications, action identities,
  sharp Frobenius norm bounds, and polynomial dimension bounds.

## Source correspondence

* `sections/S_07_bounded_hessian.tex` (Appendix H,
  `arXiv:2406.06942`, `\label{sec:hessianBound}`):
  * Matrix Kronecker vectorization (`(H.1)`, lines 8–11):
    `vec_mul_eq_transpose_kronecker_one_mulVec` and `Matrix.vec_mul_eq_mulVec`
    (`Mathlib.LinearAlgebra.Matrix.Vec`).
* `sections/S_07_04_technical_details.tex` (Appendix H.4,
  `\label{sec:boundedHessianHelperLemmas}`, lines 1–219):
  * Definition H.1 (`\label{def:mode3_to_tensor}`): `tensorVec`, `mode3ToTensorPerm`,
    `mode3ToTensorPerm_mulVec_vec_mode3Unfold`, `transpose_mode3ToTensorPerm_mulVec_tensorVec`,
    `transpose_mode3ToTensorPerm_mul_self`, `mode3ToTensorPerm_mul_transpose_self`.
  * Definition H.2 (`\label{def:transpose_to_matrix}`): `vecTransposePerm`,
    `vecTransposePerm_mulVec_vec_transpose`, `transpose_vecTransposePerm_mulVec_vec`,
    `transpose_vecTransposePerm`, `transpose_vecTransposePerm_mul_self`,
    `vecTransposePerm_mul_transpose_self`.
  * Lemma H.2 (`\label{lem:vecfacewise}`): `blockDiagSlice`,
    `tensorVec_facewiseProd_eq_blockDiagSlice_left`,
    `tensorVec_facewiseProd_eq_blockDiagSlice_right`.
  * Lemma H.3 (`\label{lem:starMBounded}`): `TubalArray.norm_starM_le` (from
    `PaperLib.LinearAlgebra.TubalTensor.Algebra`).
  * Table 3 (`\label{tab:standardBounds}`): `norm_mode3ToTensorPerm`, `norm_mode3ToTensorPerm_le`,
    `norm_vecTransposePerm`, `norm_vecTransposePerm_le`, `norm_blockDiagSlice_kronecker_one`,
    `norm_blockDiagSlice_one_kronecker`, `TubalArray.norm_starM_le`, `norm_mem_orthogonalGroup`,
    `norm_one_kronecker_mem_orthogonalGroup`, `norm_mem_orthogonalGroup_kronecker_one`,
    `norm_mode3Prod_mem_orthogonalGroup`.
  * Lemma H.4 (`\label{lem:vecMprod}`): `starMVecJac₁`, `starMVecJac₂`, `starMVecJac₃`,
    `tensorVec_starM_eq_starMVecJac₁_mulVec`, `tensorVec_starM_eq_starMVecJac₂_mulVec`,
    `tensorVec_starM_eq_starMVecJac₃_mulVec`, `norm_starMVecJac₁_le`, `norm_starMVecJac₂_le`,
    `norm_starMVecJac₃`, `norm_starMVecJac₃_le`, `norm_starMVecJac₁_le_dim_poly`,
    `norm_starMVecJac₂_le_dim_poly`, `norm_starMVecJac₃_le_dim_poly`.
  * Lemma H.5 (`\label{lem:vecSpecial}`): `starMVecJac₄`, `starMVecJac₅`,
    `starMVecJac₄_eq_kronecker_mul`, `starMVecJac₅_eq_kronecker_mul`,
    `tensorVec_starM_eq_starMVecJac₄_mulVec`, `tensorVec_starM_eq_starMVecJac₅_mulVec`,
    `norm_starMVecJac₄`, `norm_starMVecJac₅`, `norm_starMVecJac₄_le_dim_poly`,
    `norm_starMVecJac₅_le_dim_poly`.

## Formalization notes

* Missing mode-3-to-tensor transpose permutations in Appendix H.4
  (`sections/S_07_04_technical_details.tex`, `arXiv:2406.06942`),
  Lemma H.4 (`\label{lem:vecMprod}`, lines 129–143, `J_1`, `J_2`) and Lemma H.5
  (`\label{lem:vecSpecial}`, lines 194–203, `J_4`, `J_5`):
  1. In `J_1`, `J_2`, `J_4`, and `J_5`, `I_{n_1 n_2} ⊗ Mᵀ` acts on `vec(Ĉ_{(3)})`, whereas
     `bdiag(B̂_{:,:,i}ᵀ ⊗ I_{n_1})` and `bdiag(I_{n_2} ⊗ Â_{:,:,i})` output `vec(Ĉ) =
     P_{n_1 n_2 n_3} vec(Ĉ_{(3)})`, omitting `P_{n_1 n_2 n_3}ᵀ` between them; in addition, the
     rightmost factor of `J_4` and `J_5` converting `vec(A)` / `vec(B)` into `vec(A_{(3)})` /
     `vec(B_{(3)})` is `P_{n_1 p n_3}ᵀ` / `P_{p n_2 n_3}ᵀ` (`J_3` holds verbatim).
  2. On `n_1 = 2, p = 1, n_2 = 1, n_3 = 2` at `M = I_2 ∈ O_2`, `paperStarMVecJac₁Fin_mulVec_ne`,
     `paperStarMVecJac₂Fin_mulVec_ne`, `paperStarMVecJac₄Fin_mulVec_ne`, and
     `paperStarMVecJac₅Fin_mulVec_ne` show that the un-permuted formulas evaluate to
     `[0, 0, 1, 0]ᵀ ≠ [0, 1, 0, 0]ᵀ = vec(A ⋆_M B)`.
  3. Inserting `P_{n_1 n_2 n_3}ᵀ` (and rightmost `Pᵀ` in `J_4`, `J_5`) restores the exact identities
     while preserving both the orthogonal-invariance Frobenius bounds and all displayed polynomial
     dimension bounds.
-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Matrix Kronecker Vectorization and Frobenius Norm Helpers -/

/-- Left-factor Kronecker vectorization of a matrix product: `(A * B).vec = (Bᵀ ⊗ₖ 1) *ᵥ A.vec`. -/
theorem vec_mul_eq_transpose_kronecker_one_mulVec {n₁ p n₂ R : Type*} [CommSemiring R]
    [Fintype n₁] [Fintype p] [DecidableEq n₁] (A : Matrix n₁ p R) (B : Matrix p n₂ R) :
    (A * B).vec = (Bᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *ᵥ A.vec := by
  simpa only [Matrix.one_mul, Matrix.transpose_transpose] using
    (Matrix.kronecker_mulVec_vec (1 : Matrix n₁ n₁ R) A Bᵀ).symm

/-- Multiplicativity of the real Frobenius norm under Kronecker products: `‖X ⊗ₖ Y‖ = ‖X‖ * ‖Y‖`. -/
theorem frobenius_norm_kronecker {l m r s : Type*} [Fintype l] [Fintype m] [Fintype r]
    [Fintype s] (X : Matrix l m ℝ) (Y : Matrix r s ℝ) :
    ‖X ⊗ₖ Y‖ = ‖X‖ * ‖Y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg X) (norm_nonneg Y))).mp ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ by ring

private lemma frobenius_norm_of_transpose_mul_self_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {Q : Matrix α β ℝ} (hQ : Qᵀ * Q = 1) :
    ‖Q‖ = Real.sqrt (Fintype.card β) := by
  have hsq : ‖Q‖ ^ 2 = (Fintype.card β : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hQ, Matrix.trace_one]
  rw [← Real.sqrt_sq (norm_nonneg Q), hsq]

private lemma frobenius_norm_mul_left_of_orth {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq β] {Q : Matrix α β ℝ} (hQ : Qᵀ * Q = 1) (X : Matrix β γ ℝ) :
    ‖Q * X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
  calc ((Q * X)ᵀ * (Q * X)).trace
      = (Xᵀ * (Qᵀ * Q) * X).trace := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (Xᵀ * X).trace := by rw [hQ, Matrix.mul_one]

private lemma frobenius_norm_transpose {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℝ) : ‖Xᵀ‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simpa only [Matrix.transpose_apply] using Finset.sum_comm

private lemma frobenius_norm_mul_right_of_orth {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq β] (X : Matrix α β ℝ) {Q : Matrix β γ ℝ} (hQ : Q * Qᵀ = 1) :
    ‖X * Q‖ = ‖X‖ := by
  rw [← frobenius_norm_transpose (X * Q), Matrix.transpose_mul,
    frobenius_norm_mul_left_of_orth (by simpa only [Matrix.transpose_transpose] using hQ),
    frobenius_norm_transpose]

/-! ### 2. Frontal-Slice-Stacked Tensor Vectorization (`tensorVec`) -/

section TensorVec
variable {m₁ m₂ m₃ R : Type*}

/-- Frontal-slice-stacked vectorization of `C : TubalArray m₁ m₂ m₃ R`, sending `(k, j, i)` to
`C i j k` so each slice block `k` equals `(C.frontalSlice k).vec`. -/
def tensorVec (C : TubalArray m₁ m₂ m₃ R) : m₃ × m₂ × m₁ → R := fun p ↦ C p.2.2 p.2.1 p.1

theorem tensorVec_def (C : TubalArray m₁ m₂ m₃ R) :
    tensorVec C = fun p ↦ C p.2.2 p.2.1 p.1 := rfl

@[simp, grind =] theorem tensorVec_apply (C : TubalArray m₁ m₂ m₃ R) (p : m₃ × m₂ × m₁) :
    tensorVec C p = C p.2.2 p.2.1 p.1 := rfl

/-- Restricting `tensorVec C` to frontal slice index `k` recovers `(C.frontalSlice k).vec`. -/
theorem tensorVec_slice_eq_vec_frontalSlice (C : TubalArray m₁ m₂ m₃ R) (k : m₃) :
    (fun q : m₂ × m₁ ↦ tensorVec C (k, q)) = (C.frontalSlice k).vec := rfl

@[simp] theorem tensorVec_zero [Zero R] : tensorVec (0 : TubalArray m₁ m₂ m₃ R) = 0 := rfl
@[simp] theorem tensorVec_add [Add R] (C D : TubalArray m₁ m₂ m₃ R) :
    tensorVec (C + D) = tensorVec C + tensorVec D := rfl
@[simp] theorem tensorVec_neg [Neg R] (C : TubalArray m₁ m₂ m₃ R) :
    tensorVec (-C) = -tensorVec C := rfl
@[simp] theorem tensorVec_sub [Sub R] (C D : TubalArray m₁ m₂ m₃ R) :
    tensorVec (C - D) = tensorVec C - tensorVec D := rfl
@[simp] theorem tensorVec_smul {S : Type*} [SMul S R] (c : S) (C : TubalArray m₁ m₂ m₃ R) :
    tensorVec (c • C) = c • tensorVec C := rfl

/-- `tensorVec` is injective. -/
@[simp] theorem tensorVec_inj {C D : TubalArray m₁ m₂ m₃ R} :
    tensorVec C = tensorVec D ↔ C = D :=
  ⟨fun h ↦ TubalArray.ext fun i j k ↦ congr_fun h (k, j, i), fun h ↦ by rw [h]⟩

/-- Frontal-slice-stacked tensor vectorization bundled as an `R`-linear equivalence. -/
def tensorVecLinearEquiv (R m₁ m₂ m₃ : Type*) [Semiring R] :
    TubalArray m₁ m₂ m₃ R ≃ₗ[R] (m₃ × m₂ × m₁ → R) where
  toFun := tensorVec
  invFun v := TubalArray.of fun i j k ↦ v (k, j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_tensorVecLinearEquiv [Semiring R] :
    ⇑(tensorVecLinearEquiv R m₁ m₂ m₃) = tensorVec := rfl

@[simp] theorem tensorVecLinearEquiv_symm_apply [Semiring R] (v : m₃ × m₂ × m₁ → R)
    (i : m₁) (j : m₂) (k : m₃) :
    (tensorVecLinearEquiv R m₁ m₂ m₃).symm v i j k = v (k, j, i) := rfl

/-- Euclidean dot product of `tensorVec` equals the Frobenius inner product on `TubalArray`. -/
theorem dotProduct_tensorVec [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (C D : TubalArray m₁ m₂ m₃ ℝ) :
    dotProduct (tensorVec C) (tensorVec D) = ⟪C, D⟫_ℝ := by
  simp only [dotProduct, tensorVec_apply, Fintype.sum_prod_type, real_inner_eq_sum_mul]
  calc ∑ k : m₃, ∑ j : m₂, ∑ i : m₁, C i j k * D i j k
      = ∑ j : m₂, ∑ k : m₃, ∑ i : m₁, C i j k * D i j k := Finset.sum_comm
    _ = ∑ j : m₂, ∑ i : m₁, ∑ k : m₃, C i j k * D i j k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : m₁, ∑ j : m₂, ∑ k : m₃, C i j k * D i j k := Finset.sum_comm

/-- `tensorVec` is a norm isometry into `EuclideanSpace ℝ (m₃ × m₂ × m₁)`. -/
theorem norm_toLp_tensorVec [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (C : TubalArray m₁ m₂ m₃ ℝ) :
    ‖WithLp.toLp 2 (tensorVec C)‖ = ‖C‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq, ← dotProduct_tensorVec]
  simp [dotProduct, Real.norm_eq_abs, sq]

end TensorVec

/-! ### 3. Mode-3-to-Tensor Permutation Matrix (`mode3ToTensorPerm`) -/

section Mode3ToTensorPerm

/-- Coordinate equivalence `(k, j, i) ↦ ((i, j), k)` matching `tensorVec` indices with
`(C.mode3Unfold).vec` indices. -/
def mode3ToTensorEquiv (m₁ m₂ m₃ : Type*) : (m₃ × m₂ × m₁) ≃ ((m₁ × m₂) × m₃) where
  toFun p := ((p.2.2, p.2.1), p.1)
  invFun q := (q.2, q.1.2, q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem mode3ToTensorEquiv_apply {m₁ m₂ m₃ : Type*} (k : m₃) (j : m₂) (i : m₁) :
    mode3ToTensorEquiv m₁ m₂ m₃ (k, j, i) = ((i, j), k) := rfl

@[simp] theorem mode3ToTensorEquiv_symm_apply {m₁ m₂ m₃ : Type*} (i : m₁) (j : m₂) (k : m₃) :
    (mode3ToTensorEquiv m₁ m₂ m₃).symm ((i, j), k) = (k, j, i) := rfl

/-- Permutation matrix `P_{m₁ m₂ m₃}` mapping `(C.mode3Unfold).vec` to `tensorVec C`. -/
def mode3ToTensorPerm (m₁ m₂ m₃ R : Type*) [Semiring R] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq m₃] : Matrix (m₃ × m₂ × m₁) ((m₁ × m₂) × m₃) R :=
  (1 : Matrix ((m₁ × m₂) × m₃) ((m₁ × m₂) × m₃) R).submatrix (mode3ToTensorEquiv m₁ m₂ m₃) id

theorem mode3ToTensorPerm_def (m₁ m₂ m₃ R : Type*) [Semiring R] [DecidableEq m₁]
    [DecidableEq m₂] [DecidableEq m₃] :
    mode3ToTensorPerm m₁ m₂ m₃ R =
      (1 : Matrix ((m₁ × m₂) × m₃) ((m₁ × m₂) × m₃) R).submatrix
        (mode3ToTensorEquiv m₁ m₂ m₃) id := rfl

@[simp] theorem mode3ToTensorPerm_apply {m₁ m₂ m₃ R : Type*} [Semiring R] [DecidableEq m₁]
    [DecidableEq m₂] [DecidableEq m₃] (p : m₃ × m₂ × m₁) (q : (m₁ × m₂) × m₃) :
    mode3ToTensorPerm m₁ m₂ m₃ R p q = if mode3ToTensorEquiv m₁ m₂ m₃ p = q then 1 else 0 := by
  simp [mode3ToTensorPerm, Matrix.one_apply]

/-- `mode3ToTensorPerm` maps `(C.mode3Unfold).vec` to `tensorVec C`. -/
@[simp] theorem mode3ToTensorPerm_mulVec_vec_mode3Unfold {m₁ m₂ m₃ R : Type*} [Semiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    (C : TubalArray m₁ m₂ m₃ R) :
    mode3ToTensorPerm m₁ m₂ m₃ R *ᵥ C.mode3Unfold.vec = tensorVec C := by
  ext ⟨k, j, i⟩; simp [Matrix.mulVec, dotProduct, eq_comm]

/-- `(mode3ToTensorPerm m₁ m₂ m₃ R)ᵀ` maps `tensorVec C` back to `(C.mode3Unfold).vec`. -/
@[simp] theorem transpose_mode3ToTensorPerm_mulVec_tensorVec {m₁ m₂ m₃ R : Type*} [Semiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    (C : TubalArray m₁ m₂ m₃ R) :
    (mode3ToTensorPerm m₁ m₂ m₃ R)ᵀ *ᵥ tensorVec C = C.mode3Unfold.vec := by
  ext ⟨⟨i, j⟩, k⟩
  have hiff : ∀ p : m₃ × m₂ × m₁,
      mode3ToTensorEquiv m₁ m₂ m₃ p = ((i, j), k) ↔ p = (k, j, i) := fun p ↦
    ⟨fun h ↦ by simpa using congrArg (mode3ToTensorEquiv m₁ m₂ m₃).symm h,
      fun h ↦ by subst h; rfl⟩
  simp [Matrix.mulVec, dotProduct, hiff]

/-- Left orthogonality of `mode3ToTensorPerm`: `Pᵀ * P = 1`. -/
@[simp] theorem transpose_mode3ToTensorPerm_mul_self (m₁ m₂ m₃ R : Type*) [Semiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] :
    (mode3ToTensorPerm m₁ m₂ m₃ R)ᵀ * mode3ToTensorPerm m₁ m₂ m₃ R = 1 := by
  ext q₁ q₂
  simp [Matrix.mul_apply, Matrix.one_apply, ← (mode3ToTensorEquiv m₁ m₂ m₃).symm.sum_comp, eq_comm]

/-- Right orthogonality of `mode3ToTensorPerm`: `P * Pᵀ = 1`. -/
@[simp] theorem mode3ToTensorPerm_mul_transpose_self (m₁ m₂ m₃ R : Type*) [Semiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] :
    mode3ToTensorPerm m₁ m₂ m₃ R * (mode3ToTensorPerm m₁ m₂ m₃ R)ᵀ = 1 := by
  ext p₁ p₂
  simp [Matrix.mul_apply, Matrix.one_apply, (mode3ToTensorEquiv m₁ m₂ m₃).injective.eq_iff]

/-- Conjugating `I_{m₁ × m₂} ⊗ₖ N` by `mode3ToTensorPerm` yields `N ⊗ₖ I_{m₂ × m₁}`. -/
theorem mode3ToTensorPerm_mul_one_kronecker_mul_transpose {m₁ m₂ m₃ p R : Type*} [Semiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype p] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq m₃] [DecidableEq p] (N : Matrix p m₃ R) :
    mode3ToTensorPerm m₁ m₂ p R * ((1 : Matrix (m₁ × m₂) (m₁ × m₂) R) ⊗ₖ N) *
        (mode3ToTensorPerm m₁ m₂ m₃ R)ᵀ =
      N ⊗ₖ (1 : Matrix (m₂ × m₁) (m₂ × m₁) R) := by
  have hact : ∀ v : m₃ × m₂ × m₁ → R,
      (mode3ToTensorPerm m₁ m₂ p R * ((1 : Matrix (m₁ × m₂) (m₁ × m₂) R) ⊗ₖ N) *
          (mode3ToTensorPerm m₁ m₂ m₃ R)ᵀ) *ᵥ v =
        (N ⊗ₖ (1 : Matrix (m₂ × m₁) (m₂ × m₁) R)) *ᵥ v := fun v ↦ by
    let C : TubalArray m₁ m₂ m₃ R := TubalArray.of fun i j k ↦ v (k, j, i)
    have hv : v = tensorVec C := rfl
    rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      transpose_mode3ToTensorPerm_mulVec_tensorVec, ← Matrix.vec_mul_eq_mulVec,
      ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold]
    ext ⟨l, j, i⟩
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, C]
  exact Matrix.ext_of_mulVec_single fun q ↦ hact (Pi.single q 1)

/-- Vectorizing `C.mode3Prod N` with respect to `N` yields `(P * (C_{(3)}ᵀ ⊗ₖ 1)) *ᵥ N.vec`. -/
theorem tensorVec_mode3Prod_eq_mulVec {m₁ m₂ m₃ p R : Type*} [CommSemiring R]
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype p] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq p] (C : TubalArray m₁ m₂ m₃ R) (N : Matrix p m₃ R) :
    tensorVec (C.mode3Prod N) =
      (mode3ToTensorPerm m₁ m₂ p R * (C.mode3Unfoldᵀ ⊗ₖ (1 : Matrix p p R))) *ᵥ N.vec := by
  rw [← Matrix.mulVec_mulVec, ← vec_mul_eq_transpose_kronecker_one_mulVec N C.mode3Unfold,
    ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold]

/-- Exact Frobenius norm of `mode3ToTensorPerm m₁ m₂ m₃ ℝ`: `√(|m₁| * |m₂| * |m₃|)`. -/
theorem norm_mode3ToTensorPerm (m₁ m₂ m₃ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] :
    ‖mode3ToTensorPerm m₁ m₂ m₃ ℝ‖ =
      Real.sqrt (Fintype.card m₁ * Fintype.card m₂ * Fintype.card m₃) := by
  rw [frobenius_norm_of_transpose_mul_self_eq_one (transpose_mode3ToTensorPerm_mul_self m₁ m₂ m₃ ℝ)]
  simp [Fintype.card_prod]

/-- Upper bound form of `norm_mode3ToTensorPerm`. -/
theorem norm_mode3ToTensorPerm_le (m₁ m₂ m₃ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] :
    ‖mode3ToTensorPerm m₁ m₂ m₃ ℝ‖ ≤
      Real.sqrt (Fintype.card m₁ * Fintype.card m₂ * Fintype.card m₃) :=
  (norm_mode3ToTensorPerm m₁ m₂ m₃).le

end Mode3ToTensorPerm

/-! ### 4. Vectorized Matrix Transposition (`vecTransposePerm`) -/

section VecTransposePerm

/-- Commutation permutation matrix `Q_{m₁ m₂}` mapping `Zᵀ.vec` to `Z.vec` for `Z : Matrix m₁ m₂ R`.
-/
def vecTransposePerm (m₁ m₂ R : Type*) [Semiring R] [DecidableEq m₁] [DecidableEq m₂] :
    Matrix (m₂ × m₁) (m₁ × m₂) R := Matrix.kroneckerComm R m₂ m₁

theorem vecTransposePerm_def (m₁ m₂ R : Type*) [Semiring R] [DecidableEq m₁] [DecidableEq m₂] :
    vecTransposePerm m₁ m₂ R = Matrix.kroneckerComm R m₂ m₁ := rfl

/-- `vecTransposePerm m₂ m₁ R` maps `Z.vec` to `Zᵀ.vec`. -/
@[simp] theorem vecTransposePerm_mulVec_vec {m₁ m₂ R : Type*} [Semiring R]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] (Z : Matrix m₁ m₂ R) :
    vecTransposePerm m₂ m₁ R *ᵥ Z.vec = Zᵀ.vec := Matrix.kroneckerComm_mulVec_vec Z

/-- `vecTransposePerm m₁ m₂ R` maps `Zᵀ.vec` to `Z.vec`. -/
theorem vecTransposePerm_mulVec_vec_transpose {m₁ m₂ R : Type*} [Semiring R]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] (Z : Matrix m₁ m₂ R) :
    vecTransposePerm m₁ m₂ R *ᵥ Zᵀ.vec = Z.vec := by simp

/-- Transposing `vecTransposePerm m₁ m₂ R` swaps `m₁` and `m₂`. -/
@[simp] theorem transpose_vecTransposePerm (m₁ m₂ R : Type*) [Semiring R] [DecidableEq m₁]
    [DecidableEq m₂] :
    (vecTransposePerm m₁ m₂ R)ᵀ = vecTransposePerm m₂ m₁ R := Matrix.transpose_kroneckerComm

/-- `(vecTransposePerm m₁ m₂ R)ᵀ` maps `Z.vec` to `Zᵀ.vec`. -/
theorem transpose_vecTransposePerm_mulVec_vec {m₁ m₂ R : Type*} [Semiring R]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] (Z : Matrix m₁ m₂ R) :
    (vecTransposePerm m₁ m₂ R)ᵀ *ᵥ Z.vec = Zᵀ.vec := by simp

@[simp] theorem vecTransposePerm_mul_self_swap (m₁ m₂ R : Type*) [Semiring R]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] :
    vecTransposePerm m₂ m₁ R * vecTransposePerm m₁ m₂ R = 1 := Matrix.kroneckerComm_mul_self_swap

/-- Left orthogonality of `vecTransposePerm`: `Qᵀ * Q = 1`. -/
theorem transpose_vecTransposePerm_mul_self (m₁ m₂ R : Type*) [Semiring R]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] :
    (vecTransposePerm m₁ m₂ R)ᵀ * vecTransposePerm m₁ m₂ R = 1 := by simp

/-- Right orthogonality of `vecTransposePerm`: `Q * Qᵀ = 1`. -/
theorem vecTransposePerm_mul_transpose_self (m₁ m₂ R : Type*) [Semiring R]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂] :
    vecTransposePerm m₁ m₂ R * (vecTransposePerm m₁ m₂ R)ᵀ = 1 := by simp

/-- Exact Frobenius norm of `vecTransposePerm m₁ m₂ ℝ`: `√(|m₁| * |m₂|)`. -/
theorem norm_vecTransposePerm (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] :
    ‖vecTransposePerm m₁ m₂ ℝ‖ = Real.sqrt (Fintype.card m₁ * Fintype.card m₂) := by
  rw [frobenius_norm_of_transpose_mul_self_eq_one (transpose_vecTransposePerm_mul_self m₁ m₂ ℝ)]
  simp [Fintype.card_prod]

/-- Upper bound form of `norm_vecTransposePerm`. -/
theorem norm_vecTransposePerm_le (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] :
    ‖vecTransposePerm m₁ m₂ ℝ‖ ≤ Real.sqrt (Fintype.card m₁ * Fintype.card m₂) :=
  (norm_vecTransposePerm m₁ m₂).le

end VecTransposePerm

/-! ### 5. Slicewise Block-Diagonal Operator (`blockDiagSlice`) & Standard Frobenius Bounds -/

section BlockDiagAndStandardBounds

/-- Slice-indexed block-diagonal matrix assembling `D : m₃ → Matrix α β R` along `m₃`. -/
def blockDiagSlice {m₃ α β R : Type*} [Zero R] [DecidableEq m₃]
    (D : m₃ → Matrix α β R) : Matrix (m₃ × α) (m₃ × β) R :=
  Matrix.of fun ka kb ↦ if ka.1 = kb.1 then D ka.1 ka.2 kb.2 else 0

theorem blockDiagSlice_def {m₃ α β R : Type*} [Zero R] [DecidableEq m₃]
    (D : m₃ → Matrix α β R) :
    blockDiagSlice D = Matrix.of fun ka kb ↦ if ka.1 = kb.1 then D ka.1 ka.2 kb.2 else 0 := rfl

@[simp] theorem blockDiagSlice_apply {m₃ α β R : Type*} [Zero R] [DecidableEq m₃]
    (D : m₃ → Matrix α β R) (ka : m₃ × α) (kb : m₃ × β) :
    blockDiagSlice D ka kb = if ka.1 = kb.1 then D ka.1 ka.2 kb.2 else 0 := rfl

@[simp] theorem transpose_blockDiagSlice {m₃ α β R : Type*} [Zero R] [DecidableEq m₃]
    (D : m₃ → Matrix α β R) :
    (blockDiagSlice D)ᵀ = blockDiagSlice (fun k ↦ (D k)ᵀ) := by
  ext ⟨k₁, b⟩ ⟨k₂, a⟩; by_cases h : k₁ = k₂ <;> simp [h, eq_comm]

/-- Action of `blockDiagSlice D` on a block vector `v : m₃ × β → R`. -/
theorem blockDiagSlice_mulVec {m₃ α β R : Type*} [Semiring R] [Fintype m₃] [Fintype β]
    [DecidableEq m₃] (D : m₃ → Matrix α β R) (v : m₃ × β → R) (k : m₃) (a : α) :
    (blockDiagSlice D *ᵥ v) (k, a) = (D k *ᵥ fun b ↦ v (k, b)) a := by
  simp only [Matrix.mulVec, dotProduct, blockDiagSlice_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [Ne.symm hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Vectorization of `A.facewiseProd B` with respect to `tensorVec A`. -/
theorem tensorVec_facewiseProd_eq_blockDiagSlice_left {n₁ p n₂ n₃ R : Type*} [CommSemiring R]
    [Fintype n₁] [Fintype p] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    tensorVec (A.facewiseProd B) =
      blockDiagSlice (fun i ↦ (B.frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *ᵥ tensorVec A := by
  ext ⟨i, j, r⟩
  rw [blockDiagSlice_mulVec, tensorVec_slice_eq_vec_frontalSlice,
    ← vec_mul_eq_transpose_kronecker_one_mulVec (A.frontalSlice i) (B.frontalSlice i)]; rfl

/-- Vectorization of `A.facewiseProd B` with respect to `tensorVec B`. -/
theorem tensorVec_facewiseProd_eq_blockDiagSlice_right {n₁ p n₂ n₃ R : Type*} [Semiring R]
    [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    tensorVec (A.facewiseProd B) =
      blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ R) ⊗ₖ A.frontalSlice i) *ᵥ tensorVec B := by
  ext ⟨i, j, r⟩
  rw [blockDiagSlice_mulVec, tensorVec_slice_eq_vec_frontalSlice,
    ← Matrix.vec_mul_eq_mulVec (A.frontalSlice i) (B.frontalSlice i)]; rfl

/-- Squared Frobenius norm of `blockDiagSlice D` equals the sum of squared block Frobenius norms. -/
theorem norm_sq_blockDiagSlice {m₃ α β : Type*} [Fintype m₃] [Fintype α] [Fintype β]
    [DecidableEq m₃] (D : m₃ → Matrix α β ℝ) :
    ‖blockDiagSlice D‖ ^ 2 = ∑ k : m₃, ‖D k‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    blockDiagSlice_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single k₁]
  · simp
  · intro k₂ _ hk₂; simp [Ne.symm hk₂]
  · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁

/-- Exact Frobenius norm of `blockDiagSlice (fun i ↦ C.frontalSlice i ⊗ₖ I_q)`: `√|q| * ‖C‖`. -/
theorem norm_blockDiagSlice_kronecker_one {m₁ m₂ m₃ q : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype m₃] [Fintype q] [DecidableEq m₃] [DecidableEq q] (C : TubalArray m₁ m₂ m₃ ℝ) :
    ‖blockDiagSlice (fun i ↦ C.frontalSlice i ⊗ₖ (1 : Matrix q q ℝ))‖ =
      Real.sqrt (Fintype.card q) * ‖C‖ := by
  have hone : ‖(1 : Matrix q q ℝ)‖ = Real.sqrt (Fintype.card q) :=
    frobenius_norm_of_transpose_mul_self_eq_one (by simp)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_blockDiagSlice, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    norm_sq_eq_sum_frontalSlice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_kronecker, hone, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

/-- Exact Frobenius norm of `blockDiagSlice (fun i ↦ I_q ⊗ₖ C.frontalSlice i)`: `√|q| * ‖C‖`. -/
theorem norm_blockDiagSlice_one_kronecker {m₁ m₂ m₃ q : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype m₃] [Fintype q] [DecidableEq m₃] [DecidableEq q] (C : TubalArray m₁ m₂ m₃ ℝ) :
    ‖blockDiagSlice (fun i ↦ (1 : Matrix q q ℝ) ⊗ₖ C.frontalSlice i)‖ =
      Real.sqrt (Fintype.card q) * ‖C‖ := by
  have hone : ‖(1 : Matrix q q ℝ)‖ = Real.sqrt (Fintype.card q) :=
    frobenius_norm_of_transpose_mul_self_eq_one (by simp)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_blockDiagSlice, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    norm_sq_eq_sum_frontalSlice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_kronecker, hone, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- For `M ∈ Matrix.orthogonalGroup n₃ ℝ`, `‖M‖ = √|n₃|`. -/
theorem norm_mem_orthogonalGroup {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖M‖ = Real.sqrt (Fintype.card n₃) :=
  frobenius_norm_of_transpose_mul_self_eq_one ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)

/-- For `M ∈ Matrix.orthogonalGroup n₃ ℝ`, `‖I_q ⊗ₖ M‖ = √(|q| * |n₃|)`. -/
theorem norm_one_kronecker_mem_orthogonalGroup (q : Type*) {n₃ : Type*} [Fintype q] [Fintype n₃]
    [DecidableEq q] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖(1 : Matrix q q ℝ) ⊗ₖ M‖ = Real.sqrt (Fintype.card q * Fintype.card n₃) := by
  rw [frobenius_norm_kronecker, frobenius_norm_of_transpose_mul_self_eq_one (by simp),
    norm_mem_orthogonalGroup hM, ← Real.sqrt_mul (Nat.cast_nonneg _)]

/-- For `M ∈ Matrix.orthogonalGroup n₃ ℝ`, `‖M ⊗ₖ I_q‖ = √(|q| * |n₃|)`. -/
theorem norm_mem_orthogonalGroup_kronecker_one (q : Type*) {n₃ : Type*} [Fintype q] [Fintype n₃]
    [DecidableEq q] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖M ⊗ₖ (1 : Matrix q q ℝ)‖ = Real.sqrt (Fintype.card q * Fintype.card n₃) := by
  rw [frobenius_norm_kronecker, norm_mem_orthogonalGroup hM,
    frobenius_norm_of_transpose_mul_self_eq_one (by simp), mul_comm,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]

/-- For `M ∈ Matrix.orthogonalGroup n₃ ℝ`, `‖C.mode3Prod M‖ = ‖C‖`. -/
theorem norm_mode3Prod_mem_orthogonalGroup {m₁ m₂ n₃ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₃] [DecidableEq n₃] (C : TubalArray m₁ m₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖C.mode3Prod M‖ = ‖C‖ :=
  norm_mode3Prod_of_isOrthonormalCols
    (Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)) C

end BlockDiagAndStandardBounds

/-! ### 6. Column-Major `Fin` Counterexamples for Un-Permuted Jacobian Formulas -/

section UnpermutedCounterexamples

/-- Column-major `Fin (m₁ * m₂)` flattening of `Z : Matrix (Fin m₁) (Fin m₂) R`. -/
def vecFin {m₁ m₂ : ℕ} {R : Type*} (Z : Matrix (Fin m₁) (Fin m₂) R) : Fin (m₁ * m₂) → R :=
  fun q ↦ Z (colMajorFinPairEquiv.symm q).1 (colMajorFinPairEquiv.symm q).2

@[simp] theorem vecFin_colMajorFinPairEquiv {m₁ m₂ : ℕ} {R : Type*}
    (Z : Matrix (Fin m₁) (Fin m₂) R) (i : Fin m₁) (j : Fin m₂) :
    vecFin Z (colMajorFinPairEquiv (i, j)) = Z i j := by simp [vecFin]

/-- Column-major `Fin (m₁ * m₂ * m₃)` slice-stacked flattening of
`C : TubalArray (Fin m₁) (Fin m₂) (Fin m₃) R`. -/
def tensorVecFin {m₁ m₂ m₃ : ℕ} {R : Type*}
    (C : TubalArray (Fin m₁) (Fin m₂) (Fin m₃) R) : Fin (m₁ * m₂ * m₃) → R :=
  fun q ↦
    let pk := colMajorFinPairEquiv.symm q
    let ij := colMajorFinPairEquiv.symm pk.1
    C ij.1 ij.2 pk.2

@[simp] theorem tensorVecFin_colMajorFinPairEquiv {m₁ m₂ m₃ : ℕ} {R : Type*}
    (C : TubalArray (Fin m₁) (Fin m₂) (Fin m₃) R) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    tensorVecFin C (colMajorFinPairEquiv (colMajorFinPairEquiv (i, j), k)) = C i j k := by
  simp [tensorVecFin]

/-- Standard block-ordered Kronecker product on `Fin`-indexed matrices. -/
def kroneckerFin {l m r s : ℕ} {R : Type*} [Mul R] (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin r) (Fin s) R) : Matrix (Fin (r * l)) (Fin (s * m)) R :=
  Matrix.of fun p q ↦
    let ii := colMajorFinPairEquiv.symm p
    let jj := colMajorFinPairEquiv.symm q
    A ii.2 jj.2 * B ii.1 jj.1

/-- `Fin`-indexed block-diagonal matrix assembling `n₃` blocks of size `r × s`. -/
def blockDiagSliceFin {r s n₃ : ℕ} {R : Type*} [Zero R]
    (D : Fin n₃ → Matrix (Fin r) (Fin s) R) : Matrix (Fin (r * n₃)) (Fin (s * n₃)) R :=
  Matrix.of fun p q ↦
    let ik := colMajorFinPairEquiv.symm p
    let jk := colMajorFinPairEquiv.symm q
    if ik.2 = jk.2 then D ik.2 ik.1 jk.1 else 0

/-- Column-major `Fin (m₁ * m₂ * m₃)` permutation matrix `P_{m₁ m₂ m₃}` mapping `vec(C_{(3)})`
(cast via `m₃ * (m₁ * m₂) = m₁ * m₂ * m₃`) to `tensorVecFin C`. -/
def mode3ToTensorPermFin (m₁ m₂ m₃ : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin (m₁ * m₂ * m₃)) (Fin (m₁ * m₂ * m₃)) R :=
  Matrix.of fun p q ↦
    let r_k := colMajorFinPairEquiv.symm p
    let k_r := colMajorFinPairEquiv.symm (Fin.cast (Nat.mul_comm (m₁ * m₂) m₃) q)
    if r_k.1 = k_r.2 ∧ r_k.2 = k_r.1 then 1 else 0

/-- `mode3ToTensorPermFin` maps `vecFin C.mode3UnfoldFin` (cast along `m₃ * (m₁ * m₂) =
m₁ * m₂ * m₃`) to `tensorVecFin C`. -/
theorem mode3ToTensorPermFin_mulVec {m₁ m₂ m₃ : ℕ} {R : Type*} [Semiring R]
    (C : TubalArray (Fin m₁) (Fin m₂) (Fin m₃) R) :
    mode3ToTensorPermFin m₁ m₂ m₃ R *ᵥ
        (vecFin C.mode3UnfoldFin ∘ Fin.cast (Nat.mul_comm (m₁ * m₂) m₃)) =
      tensorVecFin C := by
  ext p
  obtain ⟨⟨r, k⟩, rfl⟩ := colMajorFinPairEquiv.surjective p
  obtain ⟨⟨i, j⟩, rfl⟩ := colMajorFinPairEquiv.surjective r
  rw [tensorVecFin_colMajorFinPairEquiv]
  simp only [Matrix.mulVec, dotProduct, mode3ToTensorPermFin, Matrix.of_apply,
    Equiv.symm_apply_apply, Function.comp_apply, ite_mul, one_mul, zero_mul]
  let q₀ : Fin (m₁ * m₂ * m₃) :=
    Fin.cast (Nat.mul_comm m₃ (m₁ * m₂)) (colMajorFinPairEquiv (k, colMajorFinPairEquiv (i, j)))
  rw [Finset.sum_eq_single q₀]
  · simp [q₀]
  · intro q _ hq
    have hnot : ¬ (colMajorFinPairEquiv (i, j) =
        (colMajorFinPairEquiv.symm (Fin.cast (Nat.mul_comm (m₁ * m₂) m₃) q)).2 ∧
        k = (colMajorFinPairEquiv.symm (Fin.cast (Nat.mul_comm (m₁ * m₂) m₃) q)).1) := by
      rintro ⟨h1, h2⟩; apply hq; dsimp [q₀]
      have hpair : (k, colMajorFinPairEquiv (i, j)) =
          colMajorFinPairEquiv.symm (Fin.cast (Nat.mul_comm (m₁ * m₂) m₃) q) := Prod.ext h2 h1
      rw [hpair, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ q₀) hmem

/-- Literal displayed `Fin`-flattened matrix formula for `J_1(A, B, M)` without the intermediate
`(mode3ToTensorPermFin n₁ n₂ n₃ ℝ)ᵀ` factor. -/
def paperStarMVecJac₁Fin {n₁ p n₂ n₃ : ℕ}
    (A : TubalArray (Fin n₁) (Fin p) (Fin n₃) ℝ)
    (B : TubalArray (Fin p) (Fin n₂) (Fin n₃) ℝ) (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    Matrix (Fin (n₁ * n₂ * n₃)) (Fin (n₃ * n₃)) ℝ :=
  let crown := (kroneckerFin (1 : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ) Mᵀ).submatrix
    (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃)) (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃))
  let bdiag := blockDiagSliceFin
    (fun i ↦ kroneckerFin ((B.mode3Prod M).frontalSlice i)ᵀ (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
  let violet := (kroneckerFin A.mode3UnfoldFinᵀ (1 : Matrix (Fin n₃) (Fin n₃) ℝ)).submatrix
    (Fin.cast (Nat.mul_comm (n₁ * p) n₃)) id
  mode3ToTensorPermFin n₁ n₂ n₃ ℝ * crown * bdiag * mode3ToTensorPermFin n₁ p n₃ ℝ * violet

/-- Literal displayed `Fin`-flattened matrix formula for `J_2(A, B, M)` without the intermediate
`(mode3ToTensorPermFin n₁ n₂ n₃ ℝ)ᵀ` factor. -/
def paperStarMVecJac₂Fin {n₁ p n₂ n₃ : ℕ}
    (A : TubalArray (Fin n₁) (Fin p) (Fin n₃) ℝ)
    (B : TubalArray (Fin p) (Fin n₂) (Fin n₃) ℝ) (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    Matrix (Fin (n₁ * n₂ * n₃)) (Fin (n₃ * n₃)) ℝ :=
  let crown := (kroneckerFin (1 : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ) Mᵀ).submatrix
    (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃)) (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃))
  let bdiag := blockDiagSliceFin
    (fun i ↦ kroneckerFin (1 : Matrix (Fin n₂) (Fin n₂) ℝ) ((A.mode3Prod M).frontalSlice i))
  let violet := (kroneckerFin B.mode3UnfoldFinᵀ (1 : Matrix (Fin n₃) (Fin n₃) ℝ)).submatrix
    (Fin.cast (Nat.mul_comm (p * n₂) n₃)) id
  mode3ToTensorPermFin n₁ n₂ n₃ ℝ * crown * bdiag * mode3ToTensorPermFin p n₂ n₃ ℝ * violet

/-- Literal displayed `Fin`-flattened matrix formula for `J_4(B, M)` without the intermediate
`(mode3ToTensorPermFin n₁ n₂ n₃ ℝ)ᵀ` factor. -/
def paperStarMVecJac₄Fin (n₁ : ℕ) {p n₂ n₃ : ℕ}
    (B : TubalArray (Fin p) (Fin n₂) (Fin n₃) ℝ) (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    Matrix (Fin (n₁ * n₂ * n₃)) (Fin (n₁ * p * n₃)) ℝ :=
  let crown := (kroneckerFin (1 : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ) Mᵀ).submatrix
    (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃)) (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃))
  let bdiag := blockDiagSliceFin
    (fun i ↦ kroneckerFin ((B.mode3Prod M).frontalSlice i)ᵀ (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
  let mag := (kroneckerFin (1 : Matrix (Fin (n₁ * p)) (Fin (n₁ * p)) ℝ) M).submatrix
    (Fin.cast (Nat.mul_comm (n₁ * p) n₃)) (Fin.cast (Nat.mul_comm (n₁ * p) n₃))
  mode3ToTensorPermFin n₁ n₂ n₃ ℝ * crown * bdiag * mode3ToTensorPermFin n₁ p n₃ ℝ * mag *
    mode3ToTensorPermFin n₁ p n₃ ℝ

/-- Literal displayed `Fin`-flattened matrix formula for `J_5(A, M)` without the intermediate
`(mode3ToTensorPermFin n₁ n₂ n₃ ℝ)ᵀ` factor. -/
def paperStarMVecJac₅Fin (n₂ : ℕ) {n₁ p n₃ : ℕ}
    (A : TubalArray (Fin n₁) (Fin p) (Fin n₃) ℝ) (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    Matrix (Fin (n₁ * n₂ * n₃)) (Fin (p * n₂ * n₃)) ℝ :=
  let crown := (kroneckerFin (1 : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ) Mᵀ).submatrix
    (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃)) (Fin.cast (Nat.mul_comm (n₁ * n₂) n₃))
  let bdiag := blockDiagSliceFin
    (fun i ↦ kroneckerFin (1 : Matrix (Fin n₂) (Fin n₂) ℝ) ((A.mode3Prod M).frontalSlice i))
  let mag := (kroneckerFin (1 : Matrix (Fin (p * n₂)) (Fin (p * n₂)) ℝ) M).submatrix
    (Fin.cast (Nat.mul_comm (p * n₂) n₃)) (Fin.cast (Nat.mul_comm (p * n₂) n₃))
  mode3ToTensorPermFin n₁ n₂ n₃ ℝ * crown * bdiag * mode3ToTensorPermFin p n₂ n₃ ℝ * mag *
    mode3ToTensorPermFin p n₂ n₃ ℝ

/-- `2 × 1 × 2` real witness tensor `A` with `A 1 0 0 = 1` and all other entries `0`. -/
def erratumVecJacTensorA : TubalArray (Fin 2) (Fin 1) (Fin 2) ℝ :=
  TubalArray.of fun i _ k ↦ if i = 1 ∧ k = 0 then 1 else 0

/-- `1 × 1 × 2` real witness tensor `B` with `B 0 0 0 = 1` and `B 0 0 1 = 0`. -/
def erratumVecJacTensorB : TubalArray (Fin 1) (Fin 1) (Fin 2) ℝ :=
  TubalArray.of fun _ _ k ↦ if k = 0 then 1 else 0

private lemma symm_colMajorFinPairEquiv_eq {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (q : Fin (m₁ * m₂)) :
    colMajorFinPairEquiv.symm q =
      (⟨q.val % m₁, Nat.mod_lt q.val hm₁⟩,
        ⟨q.val / m₁, (Nat.div_lt_iff_lt_mul hm₁).mpr (Nat.mul_comm m₁ m₂ ▸ q.isLt)⟩) := by
  apply colMajorFinPairEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext
  rw [val_colMajorFinPairEquiv]
  dsimp only
  rw [Nat.mul_comm (q.val / m₁) m₁, Nat.mod_add_div]

/-- Counterexample on `Fin 2 × Fin 1 × Fin 2` at `M = 1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ`:
`paperStarMVecJac₁Fin` applied to `vecFin 1` does not equal `tensorVecFin (A ⋆_1 B)`. -/
theorem paperStarMVecJac₁Fin_mulVec_ne :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      paperStarMVecJac₁Fin erratumVecJacTensorA erratumVecJacTensorB 1 *ᵥ
          vecFin (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠
        tensorVecFin (erratumVecJacTensorA.starM erratumVecJacTensorB 1) := by
  refine ⟨Submonoid.one_mem _, fun h ↦ ?_⟩
  have h1 := congr_fun h ⟨1, by decide⟩
  simp [paperStarMVecJac₁Fin, erratumVecJacTensorA, erratumVecJacTensorB, mode3ToTensorPermFin,
    kroneckerFin, blockDiagSliceFin, vecFin, tensorVecFin,
    symm_colMajorFinPairEquiv_eq (by decide : 0 < 2),
    mode3UnfoldFin_apply, starM_def, mode3Prod_one, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four] at h1

/-- Counterexample on `Fin 2 × Fin 1 × Fin 2` at `M = 1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ`:
`paperStarMVecJac₂Fin` applied to `vecFin 1` does not equal `tensorVecFin (A ⋆_1 B)`. -/
theorem paperStarMVecJac₂Fin_mulVec_ne :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      paperStarMVecJac₂Fin erratumVecJacTensorA erratumVecJacTensorB 1 *ᵥ
          vecFin (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠
        tensorVecFin (erratumVecJacTensorA.starM erratumVecJacTensorB 1) := by
  refine ⟨Submonoid.one_mem _, fun h ↦ ?_⟩
  have h1 := congr_fun h ⟨1, by decide⟩
  simp [paperStarMVecJac₂Fin, erratumVecJacTensorA, erratumVecJacTensorB, mode3ToTensorPermFin,
    kroneckerFin, blockDiagSliceFin, vecFin, tensorVecFin,
    symm_colMajorFinPairEquiv_eq (by decide : 0 < 1),
    symm_colMajorFinPairEquiv_eq (by decide : 0 < 2),
    mode3UnfoldFin_apply, starM_def, mode3Prod_one, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four] at h1

/-- Counterexample on `Fin 2 × Fin 1 × Fin 2` at `M = 1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ`:
`paperStarMVecJac₄Fin` applied to `tensorVecFin A` does not equal `tensorVecFin (A ⋆_1 B)`. -/
theorem paperStarMVecJac₄Fin_mulVec_ne :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      paperStarMVecJac₄Fin 2 erratumVecJacTensorB 1 *ᵥ tensorVecFin erratumVecJacTensorA ≠
        tensorVecFin (erratumVecJacTensorA.starM erratumVecJacTensorB 1) := by
  refine ⟨Submonoid.one_mem _, fun h ↦ ?_⟩
  have h1 := congr_fun h ⟨1, by decide⟩
  simp [paperStarMVecJac₄Fin, erratumVecJacTensorA, erratumVecJacTensorB, mode3ToTensorPermFin,
    kroneckerFin, blockDiagSliceFin, tensorVecFin,
    symm_colMajorFinPairEquiv_eq (by decide : 0 < 2),
    starM_def, mode3Prod_one, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1

/-- Counterexample on `Fin 2 × Fin 1 × Fin 2` at `M = 1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ`:
`paperStarMVecJac₅Fin` applied to `tensorVecFin B` does not equal `tensorVecFin (A ⋆_1 B)`. -/
theorem paperStarMVecJac₅Fin_mulVec_ne :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      paperStarMVecJac₅Fin 1 erratumVecJacTensorA 1 *ᵥ tensorVecFin erratumVecJacTensorB ≠
        tensorVecFin (erratumVecJacTensorA.starM erratumVecJacTensorB 1) := by
  refine ⟨Submonoid.one_mem _, fun h ↦ ?_⟩
  have h1 := congr_fun h ⟨1, by decide⟩
  simp [paperStarMVecJac₅Fin, erratumVecJacTensorA, erratumVecJacTensorB, mode3ToTensorPermFin,
    kroneckerFin, blockDiagSliceFin, tensorVecFin,
    symm_colMajorFinPairEquiv_eq (by decide : 0 < 1),
    symm_colMajorFinPairEquiv_eq (by decide : 0 < 2),
    starM_def, mode3Prod_one, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1

end UnpermutedCounterexamples

/-! ### 7. Repaired `⋆_M`-Product Vectorization Jacobians (`starMVecJac₁`–`starMVecJac₅`) -/

section RepairedJacobians
variable {n₁ p n₂ n₃ R : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

/-- Third `M`-slot vectorization matrix `J_3(A, B, M)` of `A.starMOrth B M`. -/
def starMVecJac₃ [CommSemiring R] (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) : Matrix (n₃ × n₂ × n₁) (n₃ × n₃) R :=
  mode3ToTensorPerm n₁ n₂ n₃ R *
    ((((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Unfold)ᵀ ⊗ₖ (1 : Matrix n₃ n₃ R)) *
    vecTransposePerm n₃ n₃ R

theorem starMVecJac₃_def [CommSemiring R] (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) :
    starMVecJac₃ A B M = mode3ToTensorPerm n₁ n₂ n₃ R *
      ((((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Unfold)ᵀ ⊗ₖ (1 : Matrix n₃ n₃ R)) *
      vecTransposePerm n₃ n₃ R := rfl

/-- Directional action of `starMVecJac₃ A B M` on `N.vec` for any `N : Matrix n₃ n₃ R`. -/
theorem starMVecJac₃_mulVec_vec [CommSemiring R] (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) (M N : Matrix n₃ n₃ R) :
    starMVecJac₃ A B M *ᵥ N.vec =
      tensorVec (((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod Nᵀ) := by
  rw [starMVecJac₃_def]; simp only [← Matrix.mulVec_mulVec]
  have hN : vecTransposePerm n₃ n₃ R *ᵥ N.vec = Nᵀ.vec := vecTransposePerm_mulVec_vec_transpose Nᵀ
  rw [hN, ← vec_mul_eq_transpose_kronecker_one_mulVec Nᵀ, ← mode3Unfold_mode3Prod,
    mode3ToTensorPerm_mulVec_vec_mode3Unfold]

/-- For `M ∈ Matrix.orthogonalGroup n₃ R`, `tensorVec (A.starM B M) = starMVecJac₃ A B M *ᵥ M.vec`.
-/
theorem tensorVec_starM_eq_starMVecJac₃_mulVec [CommRing R] (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) {M : Matrix n₃ n₃ R} (hM : M ∈ Matrix.orthogonalGroup n₃ R) :
    tensorVec (A.starM B M) = starMVecJac₃ A B M *ᵥ M.vec := by
  rw [starM_eq_starMOrth A B hM, starMVecJac₃_mulVec_vec, starMOrth_def]

variable [DecidableEq p]

section CommSemiring
variable [CommSemiring R]

/-- First `M`-slot vectorization matrix `J_1(A, B, M)` of `A.starMOrth B M`, inserting the
required `(mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ` factor before `(1 ⊗ₖ Mᵀ)`. -/
def starMVecJac₁ (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    Matrix (n₃ × n₂ × n₁) (n₃ × n₃) R :=
  mode3ToTensorPerm n₁ n₂ n₃ R * ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) *
    (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
    blockDiagSlice (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *
    mode3ToTensorPerm n₁ p n₃ R * (A.mode3Unfoldᵀ ⊗ₖ (1 : Matrix n₃ n₃ R))

/-- Second `M`-slot vectorization matrix `J_2(A, B, M)` of `A.starMOrth B M`, inserting the
required `(mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ` factor before `(1 ⊗ₖ Mᵀ)`. -/
def starMVecJac₂ (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    Matrix (n₃ × n₂ × n₁) (n₃ × n₃) R :=
  mode3ToTensorPerm n₁ n₂ n₃ R * ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) *
    (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
    blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ R) ⊗ₖ (A.mode3Prod M).frontalSlice i) *
    mode3ToTensorPerm p n₂ n₃ R * (B.mode3Unfoldᵀ ⊗ₖ (1 : Matrix n₃ n₃ R))

/-- Left-tensor vectorization matrix `J_4(B, M)` mapping `tensorVec A` to
`tensorVec (A.starMOrth B M)`. -/
def starMVecJac₄ (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    Matrix (n₃ × n₂ × n₁) (n₃ × p × n₁) R :=
  mode3ToTensorPerm n₁ n₂ n₃ R * ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) *
    (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
    blockDiagSlice (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *
    mode3ToTensorPerm n₁ p n₃ R * ((1 : Matrix (n₁ × p) (n₁ × p) R) ⊗ₖ M) *
    (mode3ToTensorPerm n₁ p n₃ R)ᵀ

/-- Right-tensor vectorization matrix `J_5(A, M)` mapping `tensorVec B` to
`tensorVec (A.starMOrth B M)`. -/
def starMVecJac₅ (A : TubalArray n₁ p n₃ R) (M : Matrix n₃ n₃ R) :
    Matrix (n₃ × n₂ × n₁) (n₃ × n₂ × p) R :=
  mode3ToTensorPerm n₁ n₂ n₃ R * ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) *
    (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
    blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ R) ⊗ₖ (A.mode3Prod M).frontalSlice i) *
    mode3ToTensorPerm p n₂ n₃ R * ((1 : Matrix (p × n₂) (p × n₂) R) ⊗ₖ M) *
    (mode3ToTensorPerm p n₂ n₃ R)ᵀ

theorem starMVecJac₁_def (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) :
    starMVecJac₁ A B M = mode3ToTensorPerm n₁ n₂ n₃ R *
      ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) * (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
      blockDiagSlice (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *
      mode3ToTensorPerm n₁ p n₃ R * (A.mode3Unfoldᵀ ⊗ₖ (1 : Matrix n₃ n₃ R)) := rfl

theorem starMVecJac₂_def (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) :
    starMVecJac₂ A B M = mode3ToTensorPerm n₁ n₂ n₃ R *
      ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) * (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
      blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ R) ⊗ₖ (A.mode3Prod M).frontalSlice i) *
      mode3ToTensorPerm p n₂ n₃ R * (B.mode3Unfoldᵀ ⊗ₖ (1 : Matrix n₃ n₃ R)) := rfl

theorem starMVecJac₄_def (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    starMVecJac₄ (n₁ := n₁) B M = mode3ToTensorPerm n₁ n₂ n₃ R *
      ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) * (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
      blockDiagSlice (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *
      mode3ToTensorPerm n₁ p n₃ R * ((1 : Matrix (n₁ × p) (n₁ × p) R) ⊗ₖ M) *
      (mode3ToTensorPerm n₁ p n₃ R)ᵀ := rfl

theorem starMVecJac₅_def (A : TubalArray n₁ p n₃ R) (M : Matrix n₃ n₃ R) :
    starMVecJac₅ (n₂ := n₂) A M = mode3ToTensorPerm n₁ n₂ n₃ R *
      ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) * (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ *
      blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ R) ⊗ₖ (A.mode3Prod M).frontalSlice i) *
      mode3ToTensorPerm p n₂ n₃ R * ((1 : Matrix (p × n₂) (p × n₂) R) ⊗ₖ M) *
      (mode3ToTensorPerm p n₂ n₃ R)ᵀ := rfl

/-- Conjugation simplification `starMVecJac₄ B M = (Mᵀ ⊗ₖ 1) * bdiag(...) * (M ⊗ₖ 1)`. -/
theorem starMVecJac₄_eq_kronecker_mul (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    starMVecJac₄ (n₁ := n₁) B M =
      (Mᵀ ⊗ₖ (1 : Matrix (n₂ × n₁) (n₂ × n₁) R)) *
        blockDiagSlice (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *
        (M ⊗ₖ (1 : Matrix (p × n₁) (p × n₁) R)) := by
  calc starMVecJac₄ (n₁ := n₁) B M
      = (mode3ToTensorPerm n₁ n₂ n₃ R * ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) *
          (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ) *
        blockDiagSlice (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *
        (mode3ToTensorPerm n₁ p n₃ R * ((1 : Matrix (n₁ × p) (n₁ × p) R) ⊗ₖ M) *
          (mode3ToTensorPerm n₁ p n₃ R)ᵀ) := by rw [starMVecJac₄_def]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [mode3ToTensorPerm_mul_one_kronecker_mul_transpose,
          mode3ToTensorPerm_mul_one_kronecker_mul_transpose]

/-- Conjugation simplification `starMVecJac₅ A M = (Mᵀ ⊗ₖ 1) * bdiag(...) * (M ⊗ₖ 1)`. -/
theorem starMVecJac₅_eq_kronecker_mul (A : TubalArray n₁ p n₃ R) (M : Matrix n₃ n₃ R) :
    starMVecJac₅ (n₂ := n₂) A M =
      (Mᵀ ⊗ₖ (1 : Matrix (n₂ × n₁) (n₂ × n₁) R)) *
        blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ R) ⊗ₖ (A.mode3Prod M).frontalSlice i) *
        (M ⊗ₖ (1 : Matrix (n₂ × p) (n₂ × p) R)) := by
  calc starMVecJac₅ (n₂ := n₂) A M
      = (mode3ToTensorPerm n₁ n₂ n₃ R * ((1 : Matrix (n₁ × n₂) (n₁ × n₂) R) ⊗ₖ Mᵀ) *
          (mode3ToTensorPerm n₁ n₂ n₃ R)ᵀ) *
        blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ R) ⊗ₖ (A.mode3Prod M).frontalSlice i) *
        (mode3ToTensorPerm p n₂ n₃ R * ((1 : Matrix (p × n₂) (p × n₂) R) ⊗ₖ M) *
          (mode3ToTensorPerm p n₂ n₃ R)ᵀ) := by rw [starMVecJac₅_def]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [mode3ToTensorPerm_mul_one_kronecker_mul_transpose,
          mode3ToTensorPerm_mul_one_kronecker_mul_transpose]

/-- Directional action of `starMVecJac₁ A B M` on `N.vec` for any `N : Matrix n₃ n₃ R`. -/
theorem starMVecJac₁_mulVec_vec (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M N : Matrix n₃ n₃ R) :
    starMVecJac₁ A B M *ᵥ N.vec =
      tensorVec (((A.mode3Prod N).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ) := by
  rw [starMVecJac₁_def]; simp only [← Matrix.mulVec_mulVec]
  rw [← vec_mul_eq_transpose_kronecker_one_mulVec N A.mode3Unfold, ← mode3Unfold_mode3Prod,
    mode3ToTensorPerm_mulVec_vec_mode3Unfold, ← tensorVec_facewiseProd_eq_blockDiagSlice_left,
    transpose_mode3ToTensorPerm_mulVec_tensorVec, ← Matrix.vec_mul_eq_mulVec,
    ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold]

/-- Directional action of `starMVecJac₂ A B M` on `N.vec` for any `N : Matrix n₃ n₃ R`. -/
theorem starMVecJac₂_mulVec_vec (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M N : Matrix n₃ n₃ R) :
    starMVecJac₂ A B M *ᵥ N.vec =
      tensorVec (((A.mode3Prod M).facewiseProd (B.mode3Prod N)).mode3Prod Mᵀ) := by
  rw [starMVecJac₂_def]; simp only [← Matrix.mulVec_mulVec]
  rw [← vec_mul_eq_transpose_kronecker_one_mulVec N B.mode3Unfold, ← mode3Unfold_mode3Prod,
    mode3ToTensorPerm_mulVec_vec_mode3Unfold, ← tensorVec_facewiseProd_eq_blockDiagSlice_right,
    transpose_mode3ToTensorPerm_mulVec_tensorVec, ← Matrix.vec_mul_eq_mulVec,
    ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold]

/-- Unconditional `starMOrth` vectorization via `starMVecJac₁`, `starMVecJac₂`, and
`starMVecJac₃`. -/
theorem tensorVec_starMOrth_eq_starMVecJac_mulVec (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    tensorVec (A.starMOrth B M) = starMVecJac₁ A B M *ᵥ M.vec ∧
      tensorVec (A.starMOrth B M) = starMVecJac₂ A B M *ᵥ M.vec ∧
      tensorVec (A.starMOrth B M) = starMVecJac₃ A B M *ᵥ M.vec :=
  ⟨(starMVecJac₁_mulVec_vec A B M M).symm,
    (starMVecJac₂_mulVec_vec A B M M).symm,
    (starMVecJac₃_mulVec_vec A B M M).symm⟩

/-- Unconditional left-tensor vectorization `tensorVec (A.starMOrth B M) = starMVecJac₄ B M *ᵥ
tensorVec A`. -/
theorem tensorVec_starMOrth_eq_starMVecJac₄_mulVec (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    tensorVec (A.starMOrth B M) = starMVecJac₄ B M *ᵥ tensorVec A := by
  rw [starMVecJac₄_def]; simp only [← Matrix.mulVec_mulVec]
  rw [transpose_mode3ToTensorPerm_mulVec_tensorVec, ← Matrix.vec_mul_eq_mulVec,
    ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold,
    ← tensorVec_facewiseProd_eq_blockDiagSlice_left, transpose_mode3ToTensorPerm_mulVec_tensorVec,
    ← Matrix.vec_mul_eq_mulVec, ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold,
    starMOrth_def]

/-- Unconditional right-tensor vectorization `tensorVec (A.starMOrth B M) = starMVecJac₅ A M *ᵥ
tensorVec B`. -/
theorem tensorVec_starMOrth_eq_starMVecJac₅_mulVec (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    tensorVec (A.starMOrth B M) = starMVecJac₅ A M *ᵥ tensorVec B := by
  rw [starMVecJac₅_def]; simp only [← Matrix.mulVec_mulVec]
  rw [transpose_mode3ToTensorPerm_mulVec_tensorVec, ← Matrix.vec_mul_eq_mulVec,
    ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold,
    ← tensorVec_facewiseProd_eq_blockDiagSlice_right, transpose_mode3ToTensorPerm_mulVec_tensorVec,
    ← Matrix.vec_mul_eq_mulVec, ← mode3Unfold_mode3Prod, mode3ToTensorPerm_mulVec_vec_mode3Unfold,
    starMOrth_def]

end CommSemiring

section CommRing
variable [CommRing R]

/-- For `M ∈ Matrix.orthogonalGroup n₃ R`, `tensorVec (A.starM B M) = starMVecJac₁ A B M *ᵥ M.vec`.
-/
theorem tensorVec_starM_eq_starMVecJac₁_mulVec (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) {M : Matrix n₃ n₃ R} (hM : M ∈ Matrix.orthogonalGroup n₃ R) :
    tensorVec (A.starM B M) = starMVecJac₁ A B M *ᵥ M.vec := by
  rw [starM_eq_starMOrth A B hM, (tensorVec_starMOrth_eq_starMVecJac_mulVec A B M).1]

/-- For `M ∈ Matrix.orthogonalGroup n₃ R`, `tensorVec (A.starM B M) = starMVecJac₂ A B M *ᵥ M.vec`.
-/
theorem tensorVec_starM_eq_starMVecJac₂_mulVec (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) {M : Matrix n₃ n₃ R} (hM : M ∈ Matrix.orthogonalGroup n₃ R) :
    tensorVec (A.starM B M) = starMVecJac₂ A B M *ᵥ M.vec := by
  rw [starM_eq_starMOrth A B hM, (tensorVec_starMOrth_eq_starMVecJac_mulVec A B M).2.1]

/-- For `M ∈ Matrix.orthogonalGroup n₃ R`, `tensorVec (A.starM B M) = starMVecJac₄ B M *ᵥ
tensorVec A`. -/
theorem tensorVec_starM_eq_starMVecJac₄_mulVec (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) {M : Matrix n₃ n₃ R} (hM : M ∈ Matrix.orthogonalGroup n₃ R) :
    tensorVec (A.starM B M) = starMVecJac₄ B M *ᵥ tensorVec A := by
  rw [starM_eq_starMOrth A B hM, tensorVec_starMOrth_eq_starMVecJac₄_mulVec]

/-- For `M ∈ Matrix.orthogonalGroup n₃ R`, `tensorVec (A.starM B M) = starMVecJac₅ A M *ᵥ
tensorVec B`. -/
theorem tensorVec_starM_eq_starMVecJac₅_mulVec (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) {M : Matrix n₃ n₃ R} (hM : M ∈ Matrix.orthogonalGroup n₃ R) :
    tensorVec (A.starM B M) = starMVecJac₅ A M *ᵥ tensorVec B := by
  rw [starM_eq_starMOrth A B hM, tensorVec_starMOrth_eq_starMVecJac₅_mulVec]

end CommRing
end RepairedJacobians

/-! ### 8. Tight Orthogonal-Invariance and Dimension-Polynomial Frobenius Norm Bounds -/

section JacobianNormBounds
variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

private lemma orth_kronecker_one_transpose_mul_self (α : Type*) [Fintype α] [DecidableEq α]
    {M : Matrix n₃ n₃ ℝ} (hM : Mᵀ * M = 1) :
    (M ⊗ₖ (1 : Matrix α α ℝ))ᵀ * (M ⊗ₖ (1 : Matrix α α ℝ)) = 1 := by
  rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul, hM,
    Matrix.mul_one, Matrix.one_kronecker_one]

private lemma orth_kronecker_one_mul_transpose_self (α : Type*) [Fintype α] [DecidableEq α]
    {M : Matrix n₃ n₃ ℝ} (hM : M * Mᵀ = 1) :
    (M ⊗ₖ (1 : Matrix α α ℝ)) * (M ⊗ₖ (1 : Matrix α α ℝ))ᵀ = 1 := by
  rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul, hM,
    Matrix.mul_one, Matrix.one_kronecker_one]

private lemma sqrt_nat_le_self (k : ℕ) : Real.sqrt k ≤ (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

private lemma self_le_cube {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ 3 := by
  calc x = x * 1 ^ 2 := by ring
    _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hx 2) (by linarith)
    _ = x ^ 3 := by ring

private lemma matrix_eq_zero_of_card_zero_left {α β : Type*} [Fintype α]
    (h0 : Fintype.card α = 0) (X : Matrix α β ℝ) : X = 0 := by
  have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
  ext i; exact isEmptyElim i

private lemma matrix_eq_zero_of_card_zero_right {α β : Type*} [Fintype β]
    (h0 : Fintype.card β = 0) (X : Matrix α β ℝ) : X = 0 := by
  have : IsEmpty β := Fintype.card_eq_zero_iff.mp h0
  ext _ j; exact isEmptyElim j

private lemma tubalTensor_eq_zero_of_card_mid_zero {α β γ : Type*} [Fintype β]
    (h0 : Fintype.card β = 0) (C : TubalArray α β γ ℝ) : C = 0 := by
  have : IsEmpty β := Fintype.card_eq_zero_iff.mp h0
  ext _ j _; exact isEmptyElim j

/-- Exact Frobenius norm of `starMVecJac₃ A B M` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₃ A B M‖ = √|n₃| * ‖A.starM B M‖`. -/
theorem norm_starMVecJac₃ (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₃ A B M‖ = Real.sqrt (Fintype.card n₃) * ‖A.starM B M‖ := by
  have hMt : Mᵀ ∈ Matrix.orthogonalGroup n₃ ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa using (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM
  rw [starMVecJac₃_def,
    frobenius_norm_mul_right_of_orth _ (vecTransposePerm_mul_transpose_self n₃ n₃ ℝ),
    frobenius_norm_mul_left_of_orth (transpose_mode3ToTensorPerm_mul_self n₁ n₂ n₃ ℝ),
    frobenius_norm_kronecker, frobenius_norm_transpose, mode3Unfold_norm,
    frobenius_norm_of_transpose_mul_self_eq_one (by simp),
    ← norm_mode3Prod_mem_orthogonalGroup _ hMt, ← starMOrth_def, ← starM_eq_starMOrth A B hM,
    mul_comm]

/-- Sharp Frobenius norm bound on `starMVecJac₃ A B M` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₃ A B M‖ ≤ √|n₃| * ‖A‖ * ‖B‖`. -/
theorem norm_starMVecJac₃_le (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₃ A B M‖ ≤ Real.sqrt (Fintype.card n₃) * ‖A‖ * ‖B‖ := by
  rw [norm_starMVecJac₃ A B hM, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_starM_le A B hM) (Real.sqrt_nonneg _)

/-- Dimension-polynomial Frobenius bound on `starMVecJac₃ A B M` for
`M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₃ A B M‖ ≤ √|n₁| * √|n₂| * |n₃|^2 * ‖A‖ * ‖B‖`. -/
theorem norm_starMVecJac₃_le_dim_poly (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₃ A B M‖ ≤
      Real.sqrt (Fintype.card n₁) * Real.sqrt (Fintype.card n₂) * (Fintype.card n₃ : ℝ) ^ 2 *
        ‖A‖ * ‖B‖ := by
  by_cases hrow : Fintype.card (n₃ × n₂ × n₁) = 0
  · rw [matrix_eq_zero_of_card_zero_left hrow (starMVecJac₃ A B M), norm_zero]; positivity
  · simp only [Fintype.card_prod, mul_eq_zero, not_or] at hrow
    have hc₁ : (1 : ℝ) ≤ Real.sqrt (Fintype.card n₁) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
      exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hrow.2.2)
    have hc₂ : (1 : ℝ) ≤ Real.sqrt (Fintype.card n₂) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
      exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hrow.2.1)
    have hc₃ : (1 : ℝ) ≤ Fintype.card n₃ := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hrow.1)
    have hcoef : Real.sqrt (Fintype.card n₃) ≤
        Real.sqrt (Fintype.card n₁) * Real.sqrt (Fintype.card n₂) * (Fintype.card n₃ : ℝ) ^ 2 := by
      calc Real.sqrt (Fintype.card n₃)
          ≤ (Fintype.card n₃ : ℝ) := sqrt_nat_le_self _
        _ ≤ 1 * (Fintype.card n₃ : ℝ) ^ 2 := by nlinarith
        _ ≤ (Real.sqrt (Fintype.card n₁) * Real.sqrt (Fintype.card n₂)) *
              (Fintype.card n₃ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = _ := by ring
    exact (norm_starMVecJac₃_le A B hM).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg A)) (norm_nonneg B))

variable [DecidableEq p]

/-- Sharp Frobenius norm bound on `starMVecJac₁ A B M` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₁ A B M‖ ≤ √(|n₁| * |n₃|) * ‖A‖ * ‖B‖`. -/
theorem norm_starMVecJac₁_le (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₁ A B M‖ ≤ Real.sqrt (Fintype.card n₁ * Fintype.card n₃) * ‖A‖ * ‖B‖ := by
  have hMMt : Mᵀᵀ * Mᵀ = 1 := by simp [(Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM]
  have hrewrite : starMVecJac₁ A B M =
      (Mᵀ ⊗ₖ (1 : Matrix (n₂ × n₁) (n₂ × n₁) ℝ)) *
        (blockDiagSlice (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ ℝ)) *
          (mode3ToTensorPerm n₁ p n₃ ℝ * (A.mode3Unfoldᵀ ⊗ₖ (1 : Matrix n₃ n₃ ℝ)))) := by
    rw [starMVecJac₁_def, mode3ToTensorPerm_mul_one_kronecker_mul_transpose]
    simp only [Matrix.mul_assoc]
  rw [hrewrite, frobenius_norm_mul_left_of_orth (orth_kronecker_one_transpose_mul_self _ hMMt)]
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  rw [frobenius_norm_mul_left_of_orth (transpose_mode3ToTensorPerm_mul_self n₁ p n₃ ℝ),
    frobenius_norm_kronecker, frobenius_norm_transpose, mode3Unfold_norm,
    frobenius_norm_of_transpose_mul_self_eq_one (Q := (1 : Matrix n₃ n₃ ℝ)) (by simp)]
  have htr : (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ ℝ)) =
      fun i ↦ ((B.mode3Prod M).transpose).frontalSlice i ⊗ₖ (1 : Matrix n₁ n₁ ℝ) := rfl
  rw [htr, norm_blockDiagSlice_kronecker_one, TubalArray.norm_transpose,
    norm_mode3Prod_mem_orthogonalGroup B hM, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring_nf; exact le_rfl

/-- Sharp Frobenius norm bound on `starMVecJac₂ A B M` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₂ A B M‖ ≤ √(|n₂| * |n₃|) * ‖A‖ * ‖B‖`. -/
theorem norm_starMVecJac₂_le (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₂ A B M‖ ≤ Real.sqrt (Fintype.card n₂ * Fintype.card n₃) * ‖A‖ * ‖B‖ := by
  have hMMt : Mᵀᵀ * Mᵀ = 1 := by simp [(Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM]
  have hrewrite : starMVecJac₂ A B M =
      (Mᵀ ⊗ₖ (1 : Matrix (n₂ × n₁) (n₂ × n₁) ℝ)) *
        (blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ ℝ) ⊗ₖ (A.mode3Prod M).frontalSlice i) *
          (mode3ToTensorPerm p n₂ n₃ ℝ * (B.mode3Unfoldᵀ ⊗ₖ (1 : Matrix n₃ n₃ ℝ)))) := by
    rw [starMVecJac₂_def, mode3ToTensorPerm_mul_one_kronecker_mul_transpose]
    simp only [Matrix.mul_assoc]
  rw [hrewrite, frobenius_norm_mul_left_of_orth (orth_kronecker_one_transpose_mul_self _ hMMt)]
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  rw [frobenius_norm_mul_left_of_orth (transpose_mode3ToTensorPerm_mul_self p n₂ n₃ ℝ),
    frobenius_norm_kronecker, frobenius_norm_transpose, mode3Unfold_norm,
    frobenius_norm_of_transpose_mul_self_eq_one (Q := (1 : Matrix n₃ n₃ ℝ)) (by simp),
    norm_blockDiagSlice_one_kronecker, norm_mode3Prod_mem_orthogonalGroup A hM,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  ring_nf; exact le_rfl

private lemma sqrt_mul_le_sq_mul_sq_sqrt {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    Real.sqrt (a * c) ≤ (a : ℝ) ^ 2 * (b : ℝ) * (c : ℝ) ^ 2 * Real.sqrt d := by
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ha)
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hb)
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hc)
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
    exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd)
  calc Real.sqrt (a * c)
      = Real.sqrt a * Real.sqrt c := Real.sqrt_mul (Nat.cast_nonneg _) _
    _ ≤ (a : ℝ) * (c : ℝ) :=
        mul_le_mul (sqrt_nat_le_self _) (sqrt_nat_le_self _) (Real.sqrt_nonneg _)
          (Nat.cast_nonneg _)
    _ ≤ ((a : ℝ) ^ 2 * (b : ℝ)) * ((c : ℝ) ^ 2 * Real.sqrt d) :=
        mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Dimension-polynomial Frobenius bound on `starMVecJac₁ A B M` for
`M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₁ A B M‖ ≤ |n₁|^2 * |n₂| * |n₃|^2 * √|p| * ‖A‖ * ‖B‖`. -/
theorem norm_starMVecJac₁_le_dim_poly (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₁ A B M‖ ≤
      (Fintype.card n₁ : ℝ) ^ 2 * (Fintype.card n₂ : ℝ) * (Fintype.card n₃ : ℝ) ^ 2 *
        Real.sqrt (Fintype.card p) * ‖A‖ * ‖B‖ := by
  by_cases hrow : Fintype.card (n₃ × n₂ × n₁) = 0
  · rw [matrix_eq_zero_of_card_zero_left hrow (starMVecJac₁ A B M), norm_zero]; positivity
  · by_cases hp : Fintype.card p = 0
    · have hA0 : A = 0 := tubalTensor_eq_zero_of_card_mid_zero hp A
      exact (norm_starMVecJac₁_le A B hM).trans (by rw [hA0, norm_zero]; simp)
    · simp only [Fintype.card_prod, mul_eq_zero, not_or] at hrow
      exact (norm_starMVecJac₁_le A B hM).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (sqrt_mul_le_sq_mul_sq_sqrt hrow.2.2 hrow.2.1 hrow.1 hp) (norm_nonneg A))
        (norm_nonneg B))

/-- Dimension-polynomial Frobenius bound on `starMVecJac₂ A B M` for
`M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₂ A B M‖ ≤ |n₁| * |n₂|^2 * |n₃|^2 * √|p| * ‖A‖ * ‖B‖`. -/
theorem norm_starMVecJac₂_le_dim_poly (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₂ A B M‖ ≤
      (Fintype.card n₁ : ℝ) * (Fintype.card n₂ : ℝ) ^ 2 * (Fintype.card n₃ : ℝ) ^ 2 *
        Real.sqrt (Fintype.card p) * ‖A‖ * ‖B‖ := by
  by_cases hrow : Fintype.card (n₃ × n₂ × n₁) = 0
  · rw [matrix_eq_zero_of_card_zero_left hrow (starMVecJac₂ A B M), norm_zero]; positivity
  · by_cases hp : Fintype.card p = 0
    · have hA0 : A = 0 := tubalTensor_eq_zero_of_card_mid_zero hp A
      exact (norm_starMVecJac₂_le A B hM).trans (by rw [hA0, norm_zero]; simp)
    · simp only [Fintype.card_prod, mul_eq_zero, not_or] at hrow
      have hcoef : Real.sqrt (Fintype.card n₂ * Fintype.card n₃) ≤
          (Fintype.card n₁ : ℝ) * (Fintype.card n₂ : ℝ) ^ 2 * (Fintype.card n₃ : ℝ) ^ 2 *
            Real.sqrt (Fintype.card p) := by
        linarith [sqrt_mul_le_sq_mul_sq_sqrt hrow.2.1 hrow.2.2 hrow.1 hp]
      exact (norm_starMVecJac₂_le A B hM).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (norm_nonneg A)) (norm_nonneg B))

end JacobianNormBounds

section JacobianSpecialNormBounds

/-- Exact Frobenius norm of `starMVecJac₄ (n₁ := n₁) B M` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₄ B M‖ = √|n₁| * ‖B‖`. -/
theorem norm_starMVecJac₄ (n₁ : Type*) {p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq p] [DecidableEq n₂] [DecidableEq n₃]
    (B : TubalArray p n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₄ (n₁ := n₁) B M‖ = Real.sqrt (Fintype.card n₁) * ‖B‖ := by
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM
  rw [starMVecJac₄_eq_kronecker_mul,
    frobenius_norm_mul_right_of_orth _ (orth_kronecker_one_mul_transpose_self _ hMMt),
    frobenius_norm_mul_left_of_orth (orth_kronecker_one_transpose_mul_self _ (by simp [hMMt]))]
  have htr : (fun i ↦ ((B.mode3Prod M).frontalSlice i)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ ℝ)) =
      fun i ↦ ((B.mode3Prod M).transpose).frontalSlice i ⊗ₖ (1 : Matrix n₁ n₁ ℝ) := rfl
  rw [htr, norm_blockDiagSlice_kronecker_one, TubalArray.norm_transpose,
    norm_mode3Prod_mem_orthogonalGroup B hM]

/-- Exact Frobenius norm of `starMVecJac₅ (n₂ := n₂) A M` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₅ A M‖ = √|n₂| * ‖A‖`. -/
theorem norm_starMVecJac₅ (n₂ : Type*) {n₁ p n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq p] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₅ (n₂ := n₂) A M‖ = Real.sqrt (Fintype.card n₂) * ‖A‖ := by
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM
  rw [starMVecJac₅_eq_kronecker_mul,
    frobenius_norm_mul_right_of_orth _ (orth_kronecker_one_mul_transpose_self _ hMMt),
    frobenius_norm_mul_left_of_orth (orth_kronecker_one_transpose_mul_self _ (by simp [hMMt])),
    norm_blockDiagSlice_one_kronecker, norm_mode3Prod_mem_orthogonalGroup A hM]

private lemma sqrt_le_cube_mul_rpow {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    Real.sqrt a ≤
      (a : ℝ) ^ 3 * (b : ℝ) * (c : ℝ) ^ ((5 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) := by
  have ha1 := self_le_cube (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ha) : (1 : ℝ) ≤ a)
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hb)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ ((5 : ℝ) / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hc)) (by norm_num)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd)) (by norm_num)
  calc Real.sqrt a
      ≤ (a : ℝ) ^ 3 := (sqrt_nat_le_self _).trans ha1
    _ ≤ ((a : ℝ) ^ 3 * (b : ℝ)) * 1 := by nlinarith
    _ ≤ ((a : ℝ) ^ 3 * (b : ℝ)) * ((c : ℝ) ^ ((5 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

/-- Dimension-polynomial Frobenius bound on `starMVecJac₄ (n₁ := n₁) B M` for
`M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₄ B M‖ ≤ |n₁|^3 * |n₂| * |n₃|^(5/2) * |p|^(3/2) * ‖B‖`. -/
theorem norm_starMVecJac₄_le_dim_poly (n₁ : Type*) {p n₂ n₃ : Type*} [Fintype n₁] [Fintype p]
    [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq p] [DecidableEq n₂] [DecidableEq n₃]
    (B : TubalArray p n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₄ (n₁ := n₁) B M‖ ≤
      (Fintype.card n₁ : ℝ) ^ 3 * (Fintype.card n₂ : ℝ) *
        (Fintype.card n₃ : ℝ) ^ ((5 : ℝ) / 2) * (Fintype.card p : ℝ) ^ ((3 : ℝ) / 2) * ‖B‖ := by
  by_cases hrow : Fintype.card (n₃ × n₂ × n₁) = 0
  · rw [matrix_eq_zero_of_card_zero_left hrow (starMVecJac₄ (n₁ := n₁) B M), norm_zero]; positivity
  · by_cases hcol : Fintype.card (n₃ × p × n₁) = 0
    · rw [matrix_eq_zero_of_card_zero_right hcol (starMVecJac₄ (n₁ := n₁) B M), norm_zero]
      positivity
    · simp only [Fintype.card_prod, mul_eq_zero, not_or] at hrow hcol
      rw [norm_starMVecJac₄ n₁ B hM]
      exact mul_le_mul_of_nonneg_right
        (sqrt_le_cube_mul_rpow hrow.2.2 hrow.2.1 hrow.1 hcol.2.1) (norm_nonneg B)

/-- Dimension-polynomial Frobenius bound on `starMVecJac₅ (n₂ := n₂) A M` for
`M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖starMVecJac₅ A M‖ ≤ |n₁| * |n₂|^3 * |n₃|^(5/2) * |p|^(3/2) * ‖A‖`. -/
theorem norm_starMVecJac₅_le_dim_poly (n₂ : Type*) {n₁ p n₃ : Type*} [Fintype n₁] [Fintype p]
    [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq p] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₅ (n₂ := n₂) A M‖ ≤
      (Fintype.card n₁ : ℝ) * (Fintype.card n₂ : ℝ) ^ 3 *
        (Fintype.card n₃ : ℝ) ^ ((5 : ℝ) / 2) * (Fintype.card p : ℝ) ^ ((3 : ℝ) / 2) * ‖A‖ := by
  by_cases hrow : Fintype.card (n₃ × n₂ × n₁) = 0
  · rw [matrix_eq_zero_of_card_zero_left hrow (starMVecJac₅ (n₂ := n₂) A M), norm_zero]; positivity
  · by_cases hcol : Fintype.card (n₃ × n₂ × p) = 0
    · rw [matrix_eq_zero_of_card_zero_right hcol (starMVecJac₅ (n₂ := n₂) A M), norm_zero]
      positivity
    · simp only [Fintype.card_prod, mul_eq_zero, not_or] at hrow hcol
      have hcoef : Real.sqrt (Fintype.card n₂) ≤
          (Fintype.card n₁ : ℝ) * (Fintype.card n₂ : ℝ) ^ 3 *
            (Fintype.card n₃ : ℝ) ^ ((5 : ℝ) / 2) * (Fintype.card p : ℝ) ^ ((3 : ℝ) / 2) := by
        linarith [sqrt_le_cube_mul_rpow hrow.2.1 hrow.2.2 hrow.1 hcol.2.2]
      rw [norm_starMVecJac₅ n₂ A hM]
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg A)

end JacobianSpecialNormBounds

end Papers.arxiv_2406_06942
