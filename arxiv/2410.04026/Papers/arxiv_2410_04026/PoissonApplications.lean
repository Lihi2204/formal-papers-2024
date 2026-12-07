module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad,
   "Efficient tensor-based approach to solving linear systems involving Kronecker sum of
   matrices", arXiv:2410.04026 (v2), https://arxiv.org/abs/2410.04026. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2410_04026.NormalKroneckerSolver

/-!
# Explicit Tensor-Based Solvers for 2D and 3D Discrete Poisson Equations

This module formalizes the two- and three-dimensional discrete Dirichlet Poisson solvers and
manufactured benchmark PDE from Ahmad Y. Al-Dweik and Abdallah Sayyed-Ahmad,
*"Efficient tensor-based approach to solving linear systems involving Kronecker sum of matrices"*
(`arXiv:2410.04026v2`).

## Main declarations

* `Papers.arxiv_2410_04026.poisson2DOp`, `Papers.arxiv_2410_04026.poisson2DStepT1`,
  `Papers.arxiv_2410_04026.poisson2DStepT2`, `Papers.arxiv_2410_04026.poisson2DStepX`,
  `Papers.arxiv_2410_04026.poisson2DSolver`: 2D discrete Dirichlet Laplacian
  `A₂ = poissonTridiag N ⊕ poissonTridiag N` and six-step solver via DST-I orthogonal matrix
  `Matrix.dstOneMatrix N` and eigenvalues `Matrix.poissonTridiagEig N`.
* `Papers.arxiv_2410_04026.poisson2DSolver_solve_iff`,
  `Papers.arxiv_2410_04026.poisson2DSolver_unique`: exactness and uniqueness for
  `A₂ *ᵥ X.vec = Y.vec` via `normalKroneckerSum2_solve_real_iff`.
* `Papers.arxiv_2410_04026.poisson3DOp`, `Papers.arxiv_2410_04026.poisson3DStepT1`,
  `Papers.arxiv_2410_04026.poisson3DStepT2`, `Papers.arxiv_2410_04026.poisson3DStepX`,
  `Papers.arxiv_2410_04026.poisson3DSolver`: 3D discrete Dirichlet Laplacian
  `A₃ = poissonTridiag N ⊕ poissonTridiag N ⊕ poissonTridiag N` and six-step tensor solver.
* `Papers.arxiv_2410_04026.poisson3DSolver_solve_iff`,
  `Papers.arxiv_2410_04026.poisson3DSolver_unique`: exactness and uniqueness for
  `A₃ *ᵥ vec3 X = vec3 Y` via `normalKroneckerSum3_solve_iff`.
* `Papers.arxiv_2410_04026.poissonEig_eq_outer`,
  `Papers.arxiv_2410_04026.dstOneMatrix_eq_outer`: outer-product and elementwise expressions for
  `poissonTridiagEig` and `dstOneMatrix`.
* `Papers.arxiv_2410_04026.poisson2DOpCount`, `Papers.arxiv_2410_04026.poisson2DOpCount_eq`,
  `Papers.arxiv_2410_04026.poisson3DOpCount`, `Papers.arxiv_2410_04026.poisson3DOpCount_eq`:
  arithmetic operation counts (`8 * N ^ 3 - N ^ 2` and `12 * N ^ 4 - 2 * N ^ 3`).
* `Papers.arxiv_2410_04026.manufacturedPoisson2DSol`,
  `Papers.arxiv_2410_04026.manufacturedPoisson2DSol_laplacian`: manufactured 2D Poisson PDE
  solution `u(x, y) = sin(10 π x) sin(10 π y)` satisfying `u_xx + u_yy = -200 π² u` and zero
  boundary conditions on `[-1, 1] × [-1, 1]`.

## Source correspondence

* Section 5.1, Steps 1–6, Table 1, Remark 5.1, and manufactured 2D Poisson equation on
  `[-1, 1] × [-1, 1]` (`arXiv:2410.04026v2`, lines 412–506, 565–576).
* Section 5.2, Steps 1–6 and Table 2 (`arXiv:2410.04026v2`, lines 509–561).

## Formalization Notes

* On line 445 of `arXiv:2410.04026v2` (`X = U (C ⊙ (U* Y U)) U*`), `U` is the real orthogonal DST-I
  matrix (`dstOneMatrix`), so `Uᴴ = Uᵀ = U`; over `ℝ`, no conjugation discrepancy arises.
-/

public section

namespace Papers.arxiv_2410_04026

open Matrix
open scoped BigOperators Kronecker

/-! ### 1. Explicit Solution of the 2D Discrete Poisson Equation -/

section Poisson2D

/-- 2D discrete Dirichlet Laplacian `A₂ = A₁ ⊕ A₁` where `A₁ = Matrix.poissonTridiag N` (with
optional uniform grid scaling factored out or applied to `b`). -/
def poisson2DOp (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  kroneckerSum (Matrix.poissonTridiag N) (Matrix.poissonTridiag N)

/-- Definitional expansion of `poisson2DOp`. -/
theorem poisson2DOp_def (N : ℕ) :
    poisson2DOp N = kroneckerSum (Matrix.poissonTridiag N) (Matrix.poissonTridiag N) := by
  rw [poisson2DOp]

/-- Inverse-sum coefficient matrix `C_{i,j} = (λ_i + λ_j)⁻¹` for the 2D discrete Poisson solver. -/
noncomputable def poisson2DCoeff (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (Matrix.poissonTridiagEig N i + Matrix.poissonTridiagEig N j)⁻¹

/-- Spectral transform step `T₁ = Uᴴ * Y * U` where `U = Matrix.dstOneMatrix N`. -/
noncomputable def poisson2DStepT1 (N : ℕ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (Matrix.dstOneMatrix N)ᴴ * Y * Matrix.dstOneMatrix N

/-- Hadamard scaling step `T₂ = C ⊙ T₁`. -/
noncomputable def poisson2DStepT2 (N : ℕ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  poisson2DCoeff N ⊙ poisson2DStepT1 N Y

/-- Inverse spectral transform step `X = U * T₂ * Uᴴ`. -/
noncomputable def poisson2DStepX (N : ℕ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.dstOneMatrix N * poisson2DStepT2 N Y * (Matrix.dstOneMatrix N)ᴴ

/-- Vectorized solution `u = vec X` of the 2D discrete Poisson equation. -/
noncomputable def poisson2DSolver (N : ℕ) (b : Fin N × Fin N → ℝ) : Fin N × Fin N → ℝ :=
  (poisson2DStepX N ((Matrix.vecLinearEquiv ℝ (Fin N) (Fin N)).symm b)).vec

private lemma dstOneMatrix_mem_unitaryGroup (N : ℕ) :
    Matrix.dstOneMatrix N ∈ unitaryGroup (Fin N) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hconj : (Matrix.dstOneMatrix N)ᴴ = Matrix.dstOneMatrix N := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact congrFun (congrFun (Matrix.isSymm_dstOneMatrix N).eq i) j
  rw [hconj, Matrix.dstOneMatrix_mul_self]

private lemma poissonTridiag_eq_dstOneMatrix_conj (N : ℕ) :
    Matrix.poissonTridiag N =
      Matrix.dstOneMatrix N * diagonal (Matrix.poissonTridiagEig N) *
        (Matrix.dstOneMatrix N)ᴴ := by
  have hconj : (Matrix.dstOneMatrix N)ᴴ = Matrix.dstOneMatrix N := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact congrFun (congrFun (Matrix.isSymm_dstOneMatrix N).eq i) j
  rw [hconj]
  exact Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal N

private lemma poisson2DEigSum_ne_zero (N : ℕ) (i j : Fin N) :
    Matrix.poissonTridiagEig N i + Matrix.poissonTridiagEig N j ≠ 0 :=
  ne_of_gt (add_pos (Matrix.poissonTridiagEig_pos N i) (Matrix.poissonTridiagEig_pos N j))

/-- Identification of `poisson2DStepX N Y` with `normalMatrixSolver2`. -/
theorem poisson2DStepX_eq_normalMatrixSolver2 (N : ℕ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    poisson2DStepX N Y =
      normalMatrixSolver2 (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N)
        (Matrix.poissonTridiagEig N) (Matrix.poissonTridiagEig N) Y := by
  rw [poisson2DStepX, poisson2DStepT2, poisson2DCoeff, poisson2DStepT1, normalMatrixSolver2_def]

/-- Matrix-form exactness of the 2D discrete Poisson solver:
`poisson2DOp N *ᵥ X.vec = Y.vec ↔ X = poisson2DStepX N Y`. -/
theorem poisson2DStepX_solve_iff (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℝ) :
    poisson2DOp N *ᵥ X.vec = Y.vec ↔ X = poisson2DStepX N Y := by
  rw [poisson2DOp_def, poisson2DStepX_eq_normalMatrixSolver2]
  exact normalKroneckerSum2_solve_real_iff
    (Matrix.poissonTridiag N) (Matrix.poissonTridiag N)
    (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N)
    (Matrix.poissonTridiagEig N) (Matrix.poissonTridiagEig N)
    (dstOneMatrix_mem_unitaryGroup N) (dstOneMatrix_mem_unitaryGroup N)
    (poissonTridiag_eq_dstOneMatrix_conj N) (poissonTridiag_eq_dstOneMatrix_conj N)
    (poisson2DEigSum_ne_zero N) X Y

/-- Vector equivalence for the 2D discrete Poisson solver:
`poisson2DOp N *ᵥ u = b ↔ u = poisson2DSolver N b`. -/
theorem poisson2DSolver_solve_iff (N : ℕ) (u b : Fin N × Fin N → ℝ) :
    poisson2DOp N *ᵥ u = b ↔ u = poisson2DSolver N b := by
  let X := (Matrix.vecLinearEquiv ℝ (Fin N) (Fin N)).symm u
  let Y := (Matrix.vecLinearEquiv ℝ (Fin N) (Fin N)).symm b
  have hu : u = X.vec := by
    ext ⟨j, i⟩; simp [X]
  have hb : b = Y.vec := by
    ext ⟨j, i⟩; simp [Y]
  rw [hu, hb, poisson2DSolver, Matrix.vec_inj]
  simpa [Y, Matrix.vecLinearEquiv_symm_vec] using poisson2DStepX_solve_iff N X Y

/-- Existence and uniqueness of the solution of `poisson2DOp N *ᵥ u = b` given explicitly by
`poisson2DSolver N b`. -/
theorem poisson2DSolver_unique (N : ℕ) (b : Fin N × Fin N → ℝ) :
    (∃! u : Fin N × Fin N → ℝ, poisson2DOp N *ᵥ u = b) ∧
      poisson2DOp N *ᵥ poisson2DSolver N b = b :=
  ⟨⟨poisson2DSolver N b, (poisson2DSolver_solve_iff N _ b).mpr rfl,
    fun u hu ↦ (poisson2DSolver_solve_iff N u b).mp hu⟩,
    (poisson2DSolver_solve_iff N _ b).mpr rfl⟩

/-- Scaled Dirichlet Laplacian variant `h⁻² • (T_N ⊕ T_N)` (matching `Matrix.dirichletLaplacian1D`).
-/
theorem poisson2D_scaled_solve_iff (N : ℕ) {h : ℝ} (hh : h ≠ 0)
    (X Y : Matrix (Fin N) (Fin N) ℝ) :
    kroneckerSum (Matrix.dirichletLaplacian1D N h) (Matrix.dirichletLaplacian1D N h) *ᵥ X.vec =
        Y.vec ↔
      X = h ^ 2 • poisson2DStepX N Y := by
  have h1D : Matrix.dirichletLaplacian1D N h =
      Matrix.dstOneMatrix N * diagonal (fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig N k) *
        (Matrix.dstOneMatrix N)ᴴ := by
    have hconj : (Matrix.dstOneMatrix N)ᴴ = Matrix.dstOneMatrix N := by
      ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact congrFun (congrFun (Matrix.isSymm_dstOneMatrix N).eq i) j
    rw [hconj]
    exact Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal N h
  have hsum : ∀ i j : Fin N,
      (1 / h ^ 2) * Matrix.poissonTridiagEig N i +
        (1 / h ^ 2) * Matrix.poissonTridiagEig N j ≠ 0 := fun i j ↦ by
    have hp : 0 < Matrix.poissonTridiagEig N i + Matrix.poissonTridiagEig N j :=
      add_pos (Matrix.poissonTridiagEig_pos N i) (Matrix.poissonTridiagEig_pos N j)
    have hh2 : 0 < 1 / h ^ 2 := by positivity
    nlinarith
  rw [normalKroneckerSum2_solve_real_iff
    (Matrix.dirichletLaplacian1D N h) (Matrix.dirichletLaplacian1D N h)
    (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N)
    (fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig N k)
    (fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig N k)
    (dstOneMatrix_mem_unitaryGroup N) (dstOneMatrix_mem_unitaryGroup N)
    h1D h1D hsum X Y]
  have hsolver :
      normalMatrixSolver2 (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N)
        (fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig N k)
        (fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig N k) Y =
      h ^ 2 • poisson2DStepX N Y := by
    rw [poisson2DStepX_eq_normalMatrixSolver2, normalMatrixSolver2_def, normalMatrixSolver2_def]
    have hC : Matrix.of (fun i j : Fin N ↦
          ((1 / h ^ 2) * Matrix.poissonTridiagEig N i +
             (1 / h ^ 2) * Matrix.poissonTridiagEig N j)⁻¹) =
        h ^ 2 • Matrix.of (fun i j : Fin N ↦
          (Matrix.poissonTridiagEig N i + Matrix.poissonTridiagEig N j)⁻¹) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_add, mul_inv, one_div, inv_inv, mul_comm]
    rw [hC, Matrix.smul_hadamard, mul_smul_comm, smul_mul_assoc]
  rw [hsolver]

/-- Elementwise vector expression for the 1D Dirichlet Laplacian eigenvalues `poissonTridiagEig`. -/
theorem poissonEig_eq_outer (N : ℕ) (i : Fin N) :
    Matrix.poissonTridiagEig N i =
      4 * Real.sin ((Real.pi / (2 * ((N : ℝ) + 1))) * ((i.1 : ℝ) + 1)) ^ 2 := by
  rw [Matrix.poissonTridiagEig_def]
  congr 3
  ring

/-- Entrywise outer-product formula `U = √(2/(N+1)) sin(π/(N+1) * ([1..N]ᵀ [1..N]))` for
`Matrix.dstOneMatrix` via `Matrix.vecMulVec`. -/
theorem dstOneMatrix_eq_outer (N : ℕ) (i j : Fin N) :
    Matrix.dstOneMatrix N i j =
      Real.sqrt (2 / ((N : ℝ) + 1)) *
        Real.sin ((Real.pi / ((N : ℝ) + 1)) *
          Matrix.vecMulVec (fun r : Fin N ↦ (r.1 + 1 : ℝ))
            (fun c : Fin N ↦ (c.1 + 1 : ℝ)) i j) := by
  rw [Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply, Matrix.vecMulVec_apply]
  congr 2
  push_cast
  ring

/-- Arithmetic operation count across Steps 2–5 of the 2D Poisson solver:
Step 2 (`N²` adds + `N²` divs), Step 3 (`2N²(N-1)` adds + `2N³` muls), Step 4 (`N²` muls),
Step 5 (`2N²(N-1)` adds + `2N³` muls). -/
def poisson2DOpCount (N : ℕ) : ℕ :=
  (N ^ 2 + N ^ 2) + (2 * N ^ 2 * (N - 1) + 2 * N ^ 3) + N ^ 2 + (2 * N ^ 2 * (N - 1) + 2 * N ^ 3)

/-- Exact closed form `poisson2DOpCount N = 8 * N ^ 3 - N ^ 2` for every `N : ℕ`. -/
theorem poisson2DOpCount_eq (N : ℕ) : poisson2DOpCount N = 8 * N ^ 3 - N ^ 2 := by
  cases N with
  | zero => simp [poisson2DOpCount]
  | succ m =>
    have hle : (m + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by
      have h1 : (m + 1) ^ 2 * 1 ≤ (m + 1) ^ 2 * (8 * (m + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    simp only [poisson2DOpCount]
    zify [show 1 ≤ m + 1 by omega, hle]
    ring

end Poisson2D

/-! ### 2. Explicit Solution of the 3D Discrete Poisson Equation -/

section Poisson3D

/-- 3D discrete Dirichlet Laplacian `A₃ = A₁ ⊕ A₁ ⊕ A₁` where `A₁ = Matrix.poissonTridiag N`. -/
def poisson3DOp (N : ℕ) :
    Matrix ((Fin N × Fin N) × Fin N) ((Fin N × Fin N) × Fin N) ℝ :=
  kroneckerSum3 (Matrix.poissonTridiag N) (Matrix.poissonTridiag N) (Matrix.poissonTridiag N)

/-- Definitional expansion of `poisson3DOp`. -/
theorem poisson3DOp_def (N : ℕ) :
    poisson3DOp N =
      kroneckerSum3 (Matrix.poissonTridiag N) (Matrix.poissonTridiag N)
        (Matrix.poissonTridiag N) := by
  rw [poisson3DOp]

/-- Inverse-sum coefficient tensor `C_{i,j,k} = (λ_i + λ_j + λ_k)⁻¹` for the 3D Poisson solver. -/
noncomputable def poisson3DCoeff (N : ℕ) : Tensor3 N N N ℝ :=
  fun i j k ↦
    (Matrix.poissonTridiagEig N i + Matrix.poissonTridiagEig N j +
      Matrix.poissonTridiagEig N k)⁻¹

/-- Three-mode spectral transform `T₁ = Y ×₁ Uᴴ ×₂ Uᴴ ×₃ Uᴴ` where `U = Matrix.dstOneMatrix N`. -/
noncomputable def poisson3DStepT1 (N : ℕ) (Y : Tensor3 N N N ℝ) : Tensor3 N N N ℝ :=
  mode3Prod (mode2Prod (mode1Prod Y (Matrix.dstOneMatrix N)ᴴ) (Matrix.dstOneMatrix N)ᴴ)
    (Matrix.dstOneMatrix N)ᴴ

/-- Entrywise Hadamard scaling `T₂ = C ⊙₃ T₁`. -/
noncomputable def poisson3DStepT2 (N : ℕ) (Y : Tensor3 N N N ℝ) : Tensor3 N N N ℝ :=
  hadamard3 (poisson3DCoeff N) (poisson3DStepT1 N Y)

/-- Three-mode inverse spectral transform `X = T₂ ×₁ U ×₂ U ×₃ U`. -/
noncomputable def poisson3DStepX (N : ℕ) (Y : Tensor3 N N N ℝ) : Tensor3 N N N ℝ :=
  mode3Prod (mode2Prod (mode1Prod (poisson3DStepT2 N Y) (Matrix.dstOneMatrix N))
    (Matrix.dstOneMatrix N)) (Matrix.dstOneMatrix N)

/-- Vectorized solution `u = vec3 X` of the 3D discrete Poisson equation. -/
noncomputable def poisson3DSolver (N : ℕ) (b : (Fin N × Fin N) × Fin N → ℝ) :
    (Fin N × Fin N) × Fin N → ℝ :=
  vec3 (poisson3DStepX N ((vec3LinearEquiv ℝ N N N).symm b))

private lemma poisson3DEigSum_ne_zero (N : ℕ) (i j k : Fin N) :
    Matrix.poissonTridiagEig N i + Matrix.poissonTridiagEig N j +
      Matrix.poissonTridiagEig N k ≠ 0 := by
  have h1 := Matrix.poissonTridiagEig_pos N i
  have h2 := Matrix.poissonTridiagEig_pos N j
  have h3 := Matrix.poissonTridiagEig_pos N k
  linarith

/-- Identification of `poisson3DStepX N Y` with `normalTensorSolver3`. -/
theorem poisson3DStepX_eq_normalTensorSolver3 (N : ℕ) (Y : Tensor3 N N N ℝ) :
    poisson3DStepX N Y =
      normalTensorSolver3 (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N)
        (Matrix.poissonTridiagEig N) (Matrix.poissonTridiagEig N) (Matrix.poissonTridiagEig N)
        Y := by
  rw [poisson3DStepX, poisson3DStepT2, poisson3DStepT1, normalTensorSolver3_def]
  congr 4

/-- Tensor-form exactness of the 3D discrete Poisson solver:
`poisson3DOp N *ᵥ vec3 X = vec3 Y ↔ X = poisson3DStepX N Y`. -/
theorem poisson3DStepX_solve_iff (N : ℕ) (X Y : Tensor3 N N N ℝ) :
    poisson3DOp N *ᵥ vec3 X = vec3 Y ↔ X = poisson3DStepX N Y := by
  rw [poisson3DOp_def, poisson3DStepX_eq_normalTensorSolver3]
  exact normalKroneckerSum3_solve_iff
    (Matrix.poissonTridiag N) (Matrix.poissonTridiag N) (Matrix.poissonTridiag N)
    (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N) (Matrix.dstOneMatrix N)
    (Matrix.poissonTridiagEig N) (Matrix.poissonTridiagEig N) (Matrix.poissonTridiagEig N)
    (dstOneMatrix_mem_unitaryGroup N) (dstOneMatrix_mem_unitaryGroup N)
    (dstOneMatrix_mem_unitaryGroup N)
    (poissonTridiag_eq_dstOneMatrix_conj N) (poissonTridiag_eq_dstOneMatrix_conj N)
    (poissonTridiag_eq_dstOneMatrix_conj N)
    (poisson3DEigSum_ne_zero N) X Y

/-- Vector equivalence for the 3D discrete Poisson solver:
`poisson3DOp N *ᵥ u = b ↔ u = poisson3DSolver N b`. -/
theorem poisson3DSolver_solve_iff (N : ℕ) (u b : (Fin N × Fin N) × Fin N → ℝ) :
    poisson3DOp N *ᵥ u = b ↔ u = poisson3DSolver N b := by
  let X := (vec3LinearEquiv ℝ N N N).symm u
  let Y := (vec3LinearEquiv ℝ N N N).symm b
  have hu : u = vec3 X := by
    ext ⟨⟨k, j⟩, i⟩; simp [X]
  have hb : b = vec3 Y := by
    ext ⟨⟨k, j⟩, i⟩; simp [Y]
  have hY : (vec3LinearEquiv ℝ N N N).symm (vec3 Y) = Y := by
    ext i j k; simp
  rw [hu, hb, poisson3DSolver, vec3_inj, hY]
  exact poisson3DStepX_solve_iff N X Y

/-- Existence and uniqueness of the solution of `poisson3DOp N *ᵥ u = b` given explicitly by
`poisson3DSolver N b`. -/
theorem poisson3DSolver_unique (N : ℕ) (b : (Fin N × Fin N) × Fin N → ℝ) :
    (∃! u : (Fin N × Fin N) × Fin N → ℝ, poisson3DOp N *ᵥ u = b) ∧
      poisson3DOp N *ᵥ poisson3DSolver N b = b :=
  ⟨⟨poisson3DSolver N b, (poisson3DSolver_solve_iff N _ b).mpr rfl,
    fun u hu ↦ (poisson3DSolver_solve_iff N u b).mp hu⟩,
    (poisson3DSolver_solve_iff N _ b).mpr rfl⟩

/-- Arithmetic operation count across Steps 2–5 of the 3D Poisson solver:
Step 2 (`2N³` adds + `N³` divs), Step 3 (`3N³(N-1)` adds + `3N⁴` muls), Step 4 (`N³` muls),
Step 5 (`3N³(N-1)` adds + `3N⁴` muls). -/
def poisson3DOpCount (N : ℕ) : ℕ :=
  (2 * N ^ 3 + N ^ 3) + (3 * N ^ 3 * (N - 1) + 3 * N ^ 4) + N ^ 3 +
    (3 * N ^ 3 * (N - 1) + 3 * N ^ 4)

/-- Exact closed form `poisson3DOpCount N = 12 * N ^ 4 - 2 * N ^ 3` for every `N : ℕ`. -/
theorem poisson3DOpCount_eq (N : ℕ) : poisson3DOpCount N = 12 * N ^ 4 - 2 * N ^ 3 := by
  cases N with
  | zero => simp [poisson3DOpCount]
  | succ m =>
    have hle : 2 * (m + 1) ^ 3 ≤ 12 * (m + 1) ^ 4 := by
      have h1 : (m + 1) ^ 3 * 2 ≤ (m + 1) ^ 3 * (12 * (m + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    simp only [poisson3DOpCount]
    zify [show 1 ≤ m + 1 by omega, hle]
    ring

end Poisson3D

/-! ### 3. Manufactured 2D Poisson Solution on `[-1, 1] × [-1, 1]` -/

section ManufacturedPoisson2D

/-- Exact trigonometric solution `u(x, y) = sin(10 π x) * sin(10 π y)`. -/
noncomputable def manufacturedPoisson2DSol (x y : ℝ) : ℝ :=
  Real.sin (10 * Real.pi * x) * Real.sin (10 * Real.pi * y)

/-- Homogeneous Dirichlet boundary conditions on `∂([-1, 1] × [-1, 1])`:
`u(±1, y) = 0` and `u(x, ±1) = 0`. -/
theorem manufacturedPoisson2DSol_boundary {x y : ℝ} (hx : x = -1 ∨ x = 1 ∨ y = -1 ∨ y = 1) :
    manufacturedPoisson2DSol x y = 0 := by
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [manufacturedPoisson2DSol]
  · rw [mul_neg_one, Real.sin_neg, show (10 : ℝ) * Real.pi = ((10 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi]
    ring
  · rw [mul_one, show (10 : ℝ) * Real.pi = ((10 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi]
    ring
  · rw [mul_neg_one, Real.sin_neg, show (10 : ℝ) * Real.pi = ((10 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi]
    ring
  · rw [mul_one, show (10 : ℝ) * Real.pi = ((10 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi]
    ring

/-- Exact Laplacian identity `∂²_x u(x, y) + ∂²_y u(x, y) = -200 π² sin(10 π x) sin(10 π y)`
everywhere on `ℝ²`. -/
theorem manufacturedPoisson2DSol_laplacian (x y : ℝ) :
    iteratedDeriv 2 (fun s ↦ manufacturedPoisson2DSol s y) x +
      iteratedDeriv 2 (fun t ↦ manufacturedPoisson2DSol x t) y =
        -200 * Real.pi ^ 2 * Real.sin (10 * Real.pi * x) * Real.sin (10 * Real.pi * y) := by
  have hx1 : (fun s ↦ manufacturedPoisson2DSol s y) =
      fun s ↦ (Real.sin (10 * Real.pi * y)) * Real.sin (10 * Real.pi * s) := by
    ext s; simp only [manufacturedPoisson2DSol, mul_comm]
  have hy1 : (fun t ↦ manufacturedPoisson2DSol x t) =
      fun t ↦ (Real.sin (10 * Real.pi * x)) * Real.sin (10 * Real.pi * t) := by
    ext t; rfl
  have hcos_deriv (z : ℝ) : HasDerivAt (fun s ↦ Real.cos (10 * Real.pi * s))
      (-(Real.sin (10 * Real.pi * z)) * (10 * Real.pi)) z := by
    simpa [id, mul_one] using ((hasDerivAt_id z).const_mul (10 * Real.pi)).cos
  have hsin_deriv (z : ℝ) : HasDerivAt (fun s ↦ Real.sin (10 * Real.pi * s))
      (10 * Real.pi * Real.cos (10 * Real.pi * z)) z := by
    simpa [id, mul_comm] using ((hasDerivAt_id z).const_mul (10 * Real.pi)).sin
  have hdxx : HasDerivAt (fun s ↦ 10 * Real.pi * Real.cos (10 * Real.pi * s))
      (-(100 * Real.pi ^ 2 * Real.sin (10 * Real.pi * x))) x := by
    convert (hcos_deriv x).const_mul (10 * Real.pi) using 1
    ring
  have hdyy : HasDerivAt (fun t ↦ 10 * Real.pi * Real.cos (10 * Real.pi * t))
      (-(100 * Real.pi ^ 2 * Real.sin (10 * Real.pi * y))) y := by
    convert (hcos_deriv y).const_mul (10 * Real.pi) using 1
    ring
  have hderiv_sin : deriv (fun s ↦ Real.sin (10 * Real.pi * s)) =
      fun s ↦ 10 * Real.pi * Real.cos (10 * Real.pi * s) :=
    funext fun s ↦ (hsin_deriv s).deriv
  have hid2x : iteratedDeriv 2 (fun s ↦ Real.sin (10 * Real.pi * s)) x =
      -(100 * Real.pi ^ 2 * Real.sin (10 * Real.pi * x)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_sin]
    exact hdxx.deriv
  have hid2y : iteratedDeriv 2 (fun t ↦ Real.sin (10 * Real.pi * t)) y =
      -(100 * Real.pi ^ 2 * Real.sin (10 * Real.pi * y)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_sin]
    exact hdyy.deriv
  rw [hx1, hy1, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hid2x, hid2y]
  ring

end ManufacturedPoisson2D

end Papers.arxiv_2410_04026
