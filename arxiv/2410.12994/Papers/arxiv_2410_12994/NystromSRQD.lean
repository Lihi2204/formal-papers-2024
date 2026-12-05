module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Papers.arxiv_2410_12994.SeparableShapeTensors
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Nyström Functional Approximation and Square-Root Quadrature Decomposition (SRQD)

Formalization of Sections 3.1 and 3.2 of Zachary Grey, Nicholas Fisher, and Andrew Glaws,
*"Explainable Binary Classification of Separable Shape Ensembles"* (`arXiv:2410.12994v1`):

1. **Nyström's Method for Curves and Quadrature Weights (Section 3.1)**:
   - Discrete linear kernel matrix `discreteKernelMatrix T_n = T_n * T_nᵀ`, its symmetry,
     positive semidefiniteness, and inner-product entries.
   - Trapezoid rule weight matrix `trapezoidWeightMatrix n Δu = Δu • 1`, pushforward measure
     weight matrix `pushforwardWeightMatrix D_n T_n` built directly with Mathlib's Hadamard
     product `Matrix.hadamard` (`⊙`), its row-sum/Euclidean row-norm identities
     (`hadamard_self_mulVec_ones`, `sqrt_hadamard_self_mulVec_ones_eq_norm_row`), and the
     periodic Fourier spectral differentiation matrix `fourierDiffMatrix n Δu` (skew-symmetry,
     zero diagonal, and zero trace).
   - Equivalence of the asymmetric Nyström eigenvalue problem `(K * W) *ᵥ v = σ_tilde^2 • v` and
     the symmetrized weighted eigenvalue problem
     `(W^{1/2} * K * W^{1/2}) *ᵥ v_tilde = σ_tilde^2 • v_tilde` (`v_tilde = W^{1/2} *ᵥ v`),
     together with the weighted SVD factorization `K = W^{-1/2} V Σ_d^2 Vᵀ W^{-1/2}`.
2. **Functional Approximation, SRQD, and Weighted Polar Decomposition (Section 3.2)**:
   - Nyström kernel evaluation vector `nystromKernelVec`, eigenfunction evaluation functional
     `nystromEigfuncEval`, dual quadrature matrix `nystromDualMatrix` (`A = T_nᵀ W V`), and
     reduction to the `d × d` weighted Gram eigendecomposition `T_nᵀ W T_n = A Σ_d^2 Aᵀ`.
   - Square-Root Quadrature Decomposition (`SRQDData n d`) `T_nᵀ W^{1/2} = A Σ_d V_tildeᵀ`
     with positive quadrature weights `w > 0`, the weighted polar decomposition
     `W^{1/2} T_n = X_tilde P` into compact Stiefel undulations `X_tilde ∈ compactStiefel n d`
     (`SRQDData.undulation_mem_compactStiefel`), SPD scale variations `P ∈ spdCone d`
     (`SRQDData.scale_mem_spdCone`), full-column-rank recovery
     (`SRQDData.T_n_mem_noncompactStiefel`), and unconditional SRQD existence
     `exists_srqdData_of_mem_noncompactStiefel` with `A ∈ SO(d)` (`A.det = 1`) for every
     full-column-rank landmark matrix `T_n ∈ noncompactStiefel n d` and positive weights `w > 0`.

## Main declarations

- **Section 3.1 (Nyström's method & quadrature)**:
  `discreteKernelMatrix`, `discreteKernelMatrix_isSymm`, `discreteKernelMatrix_posSemidef`,
  `trapezoidWeightMatrix`, `hadamard_self_mulVec_ones`,
  `sqrt_hadamard_self_mulVec_ones_eq_norm_row`, `pushforwardWeightMatrix`,
  `pushforwardWeightMatrix_apply_diag_eq_inv_norm`, `fourierDiffMatrix`,
  `fourierDiffMatrix_transpose`, `weightDiag`, `sqrtWeightDiag`, `invSqrtWeightDiag`,
  `sqrtWeightDiag_mul_mem_noncompactStiefel`, `nystrom_weighted_eigenproblem_iff`,
  `nystrom_weighted_svd_iff`.
- **Section 3.2 (Functional approximation & SRQD)**:
  `nystromKernelVec`, `nystromEigfuncEval`, `nystromDualMatrix`, `nystromEigfuncEval_eq_dual`,
  `nystrom_collocation_gram_svd_iff`, `SRQDData`, `SRQDData.w_pos`, `SRQDData.w_nonneg`,
  `SRQDData.sqrtWeightDiag_mem_spdCone`, `SRQDData.T_n_mem_noncompactStiefel`,
  `SRQDData.undulation`, `SRQDData.scale`, `SRQDData.weighted_polar_decomp`,
  `SRQDData.undulation_mem_compactStiefel`, `SRQDData.scale_mem_spdCone`,
  `SRQDData.scale_sq_eq_gram`, `SRQDData.weighted_kernel_eigenvectors`,
  `exists_srqdData_of_mem_noncompactStiefel`.

## Source correspondence

- Section 3.1 (`\label{subsec:Nystrom}`, Eqs. 25–30, lines 531–586):
  `discreteKernelMatrix` through `nystrom_weighted_svd_iff`.
- Section 3.2 (`\label{subsec:func_approx}`, Eqs. 31–36, lines 587–659):
  `nystromKernelVec` through `exists_srqdData_of_mem_noncompactStiefel`.
-/

public noncomputable section

open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2410_12994

private lemma orthogonal_mul_transpose {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin k) ℝ) : A * Aᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hA

private lemma orthogonal_transpose_mul {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin k) ℝ) : Aᵀ * A = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hA

/-! ### 1. Nyström's Method for Curves and Quadrature Weights (Section 3.1) -/

section NystromQuadrature

/-- The discrete linear kernel matrix `K = T_n * T_nᵀ ∈ ℝ^{n × n}` of a landmark matrix
`T_n ∈ ℝ^{n × d}`, with entries `K_{i, i'} = τ(s_i) · τ(s_{i'})`. -/
@[expose] def discreteKernelMatrix {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  T_n * T_nᵀ

/-- Definitional expansion of `discreteKernelMatrix`. -/
theorem discreteKernelMatrix_def {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) :
    discreteKernelMatrix T_n = T_n * T_nᵀ := rfl

@[simp, grind =]
theorem discreteKernelMatrix_apply {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) (i i' : Fin n) :
    discreteKernelMatrix T_n i i' = ∑ j : Fin d, T_n i j * T_n i' j := by
  simp [discreteKernelMatrix, Matrix.mul_apply]

/-- The discrete kernel matrix `K = T_n * T_nᵀ` is symmetric. -/
theorem discreteKernelMatrix_isSymm {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) :
    (discreteKernelMatrix T_n).IsSymm := by
  simp [Matrix.IsSymm, discreteKernelMatrix]

/-- The discrete kernel matrix `K = T_n * T_nᵀ` is positive semidefinite. -/
theorem discreteKernelMatrix_posSemidef {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) :
    (discreteKernelMatrix T_n).PosSemidef := by
  simpa only [discreteKernelMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose T_n

/-- Trapezoid rule quadrature weight matrix `W_Δ = Δu • I_n` on a uniform partition of `n`
subintervals with arc-length gauge `Δu`. -/
@[expose] def trapezoidWeightMatrix (n : ℕ) (Δu : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Δu • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `trapezoidWeightMatrix`. -/
theorem trapezoidWeightMatrix_def (n : ℕ) (Δu : ℝ) :
    trapezoidWeightMatrix n Δu = Δu • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

@[simp, grind =]
theorem trapezoidWeightMatrix_apply (n : ℕ) (Δu : ℝ) (i j : Fin n) :
    trapezoidWeightMatrix n Δu i j = if i = j then Δu else 0 := by
  simp [trapezoidWeightMatrix, Matrix.one_apply]

/-- `trapezoidWeightMatrix n Δu` equals the diagonal matrix with constant diagonal `Δu`. -/
theorem trapezoidWeightMatrix_eq_diagonal (n : ℕ) (Δu : ℝ) :
    trapezoidWeightMatrix n Δu = Matrix.diagonal fun _ : Fin n ↦ Δu := by
  ext i j
  simp [trapezoidWeightMatrix, Matrix.diagonal, Matrix.one_apply]

/-- Applying the Hadamard square `M ⊙ M` (`Matrix.hadamard`) to the all-ones vector `1_{d, 1}`
produces the row-wise sum of squares `∑ j, (M i j)^2`. -/
theorem hadamard_self_mulVec_ones {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    ((M ⊙ M) *ᵥ fun _ : Fin d ↦ (1 : ℝ)) i = ∑ j : Fin d, (M i j) ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, sq]

/-- The square root of the `i`-th entry of `(M ⊙ M) 1_{d, 1}` equals the Euclidean `ℓ^2` norm of
the `i`-th row `M i`. -/
theorem sqrt_hadamard_self_mulVec_ones_eq_norm_row {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) :
    Real.sqrt (((M ⊙ M) *ᵥ fun _ : Fin d ↦ (1 : ℝ)) i) = ‖WithLp.toLp 2 (M i)‖ := by
  rw [hadamard_self_mulVec_ones, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Diagonal pushforward measure weight matrix
`W_μ = diag(((D_n T_n) ⊙ (D_n T_n)) 1_{d,1})^{-1/2}` built with Mathlib's Hadamard product
`Matrix.hadamard` (`⊙`), whose `i`-th diagonal entry is the inverse Euclidean speed at node
`s_i`. -/
@[expose] def pushforwardWeightMatrix {n d : ℕ} (D_n : Matrix (Fin n) (Fin n) ℝ)
    (T_n : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦
    (Real.sqrt ((((D_n * T_n) ⊙ (D_n * T_n)) *ᵥ fun _ : Fin d ↦ (1 : ℝ)) i))⁻¹

/-- Definitional expansion of `pushforwardWeightMatrix` via `Matrix.hadamard` (`⊙`). -/
theorem pushforwardWeightMatrix_def {n d : ℕ} (D_n : Matrix (Fin n) (Fin n) ℝ)
    (T_n : Matrix (Fin n) (Fin d) ℝ) :
    pushforwardWeightMatrix D_n T_n =
      Matrix.diagonal fun i ↦
        (Real.sqrt ((((D_n * T_n) ⊙ (D_n * T_n)) *ᵥ fun _ : Fin d ↦ (1 : ℝ)) i))⁻¹ := rfl

@[simp, grind =]
theorem pushforwardWeightMatrix_apply_diag {n d : ℕ} (D_n : Matrix (Fin n) (Fin n) ℝ)
    (T_n : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    pushforwardWeightMatrix D_n T_n i i =
      (Real.sqrt (∑ j : Fin d, ((D_n * T_n) i j) ^ 2))⁻¹ := by
  simp [pushforwardWeightMatrix, hadamard_self_mulVec_ones]

/-- Each diagonal entry of `pushforwardWeightMatrix D_n T_n` equals the inverse Euclidean `ℓ^2`
norm of the `i`-th discrete velocity row `(D_n * T_n) i`. -/
theorem pushforwardWeightMatrix_apply_diag_eq_inv_norm {n d : ℕ} (D_n : Matrix (Fin n) (Fin n) ℝ)
    (T_n : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    pushforwardWeightMatrix D_n T_n i i = ‖WithLp.toLp 2 ((D_n * T_n) i)‖⁻¹ := by
  rw [pushforwardWeightMatrix_def, Matrix.diagonal_apply_eq,
    sqrt_hadamard_self_mulVec_ones_eq_norm_row]

/-- Off-diagonal entries of `pushforwardWeightMatrix` vanish. -/
theorem pushforwardWeightMatrix_apply_ne {n d : ℕ} (D_n : Matrix (Fin n) (Fin n) ℝ)
    (T_n : Matrix (Fin n) (Fin d) ℝ) {i j : Fin n} (hij : i ≠ j) :
    pushforwardWeightMatrix D_n T_n i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- The `n × n` periodic Fourier spectral differentiation matrix `D_n` on the uniform grid
`s_i = i Δu`, with entries `0` on the diagonal and
`1/2 (-1)^{i + i'} cot((s_i - s_{i'}) / 2)` off the diagonal. -/
@[expose] def fourierDiffMatrix (n : ℕ) (Δu : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i i' : Fin n) ↦
    if i = i' then 0
    else
      (1 / 2 : ℝ) * (-1 : ℝ) ^ ((i : ℕ) + (i' : ℕ)) *
        Real.cot ((((i : ℕ) : ℝ) * Δu - ((i' : ℕ) : ℝ) * Δu) / 2)

/-- Definitional expansion of `fourierDiffMatrix`. -/
theorem fourierDiffMatrix_def (n : ℕ) (Δu : ℝ) :
    fourierDiffMatrix n Δu =
      Matrix.of fun (i i' : Fin n) ↦
        if i = i' then 0
        else
          (1 / 2 : ℝ) * (-1 : ℝ) ^ ((i : ℕ) + (i' : ℕ)) *
            Real.cot ((((i : ℕ) : ℝ) * Δu - ((i' : ℕ) : ℝ) * Δu) / 2) := rfl

@[simp, grind =]
theorem fourierDiffMatrix_apply_diag (n : ℕ) (Δu : ℝ) (i : Fin n) :
    fourierDiffMatrix n Δu i i = 0 := by
  simp [fourierDiffMatrix]

/-- The Fourier spectral differentiation matrix has trace zero. -/
@[simp]
theorem fourierDiffMatrix_trace (n : ℕ) (Δu : ℝ) :
    (fourierDiffMatrix n Δu).trace = 0 := by
  simp [Matrix.trace]

private lemma real_cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  simp [Real.cot_eq_cos_div_sin, div_neg]

/-- The Fourier spectral differentiation matrix `D_n` is skew-symmetric: `D_nᵀ = -D_n`. -/
theorem fourierDiffMatrix_transpose (n : ℕ) (Δu : ℝ) :
    (fourierDiffMatrix n Δu)ᵀ = -fourierDiffMatrix n Δu := by
  ext i i'
  simp only [fourierDiffMatrix, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  rcases eq_or_ne i i' with rfl | hne
  · simp
  · have hne' : i' ≠ i := hne.symm
    simp only [hne, hne', ↓reduceIte]
    have harg :
        (((i' : ℕ) : ℝ) * Δu - ((i : ℕ) : ℝ) * Δu) / 2 =
          -((((i : ℕ) : ℝ) * Δu - ((i' : ℕ) : ℝ) * Δu) / 2) := by ring
    rw [Nat.add_comm (i' : ℕ) (i : ℕ), harg, real_cot_neg]
    ring

/-- Diagonal quadrature weight matrix `W = diag(w_1, ..., w_n)`. -/
@[expose] def weightDiag {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal w

/-- Square-root quadrature weight matrix `W^{1/2} = diag(√w_1, ..., √w_n)`. -/
@[expose] def sqrtWeightDiag {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (w i)

/-- Inverse square-root quadrature weight matrix `W^{-1/2} = diag(1/√w_1, ..., 1/√w_n)`. -/
@[expose] def invSqrtWeightDiag {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (w i))⁻¹

/-- Definitional expansion of `weightDiag`. -/
theorem weightDiag_def {n : ℕ} (w : Fin n → ℝ) : weightDiag w = Matrix.diagonal w := rfl

/-- Definitional expansion of `sqrtWeightDiag`. -/
theorem sqrtWeightDiag_def {n : ℕ} (w : Fin n → ℝ) :
    sqrtWeightDiag w = Matrix.diagonal fun i ↦ Real.sqrt (w i) := rfl

/-- Definitional expansion of `invSqrtWeightDiag`. -/
theorem invSqrtWeightDiag_def {n : ℕ} (w : Fin n → ℝ) :
    invSqrtWeightDiag w = Matrix.diagonal fun i ↦ (Real.sqrt (w i))⁻¹ := rfl

@[simp]
theorem weightDiag_transpose {n : ℕ} (w : Fin n → ℝ) :
    (weightDiag w)ᵀ = weightDiag w :=
  Matrix.diagonal_transpose w

@[simp]
theorem sqrtWeightDiag_transpose {n : ℕ} (w : Fin n → ℝ) :
    (sqrtWeightDiag w)ᵀ = sqrtWeightDiag w :=
  Matrix.diagonal_transpose _

@[simp]
theorem invSqrtWeightDiag_transpose {n : ℕ} (w : Fin n → ℝ) :
    (invSqrtWeightDiag w)ᵀ = invSqrtWeightDiag w :=
  Matrix.diagonal_transpose _

/-- For nonnegative weights `w ≥ 0`, `W^{1/2} * W^{1/2} = W`. -/
theorem sqrtWeightDiag_mul_self {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    sqrtWeightDiag w * sqrtWeightDiag w = weightDiag w := by
  rw [sqrtWeightDiag, weightDiag, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  exact Real.mul_self_sqrt (hw i)

/-- For strictly positive weights `w > 0`, `W^{1/2} * W^{-1/2} = I_n`. -/
theorem sqrtWeightDiag_mul_invSqrtWeightDiag {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    sqrtWeightDiag w * invSqrtWeightDiag w = 1 := by
  rw [sqrtWeightDiag, invSqrtWeightDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i
  exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hw i))

/-- For strictly positive weights `w > 0`, `W^{-1/2} * W^{1/2} = I_n`. -/
theorem invSqrtWeightDiag_mul_sqrtWeightDiag {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    invSqrtWeightDiag w * sqrtWeightDiag w = 1 := by
  rw [invSqrtWeightDiag, sqrtWeightDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hw i))

/-- For strictly positive weights `w > 0`, `sqrtWeightDiag w` lies in `spdCone n`. -/
theorem sqrtWeightDiag_mem_spdCone {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 < w i) :
    sqrtWeightDiag w ∈ spdCone n :=
  diagonal_mem_spdCone fun i ↦ Real.sqrt_pos.mpr (hw i)

/-- Left multiplication by `sqrtWeightDiag w` (`w > 0`) preserves full column rank
(`noncompactStiefel n d`). -/
theorem sqrtWeightDiag_mul_mem_noncompactStiefel {n d : ℕ} {T_n : Matrix (Fin n) (Fin d) ℝ}
    (hT : T_n ∈ noncompactStiefel n d) {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 < w i) :
    sqrtWeightDiag w * T_n ∈ noncompactStiefel n d := by
  rw [mem_noncompactStiefel_iff] at hT ⊢
  intro x y hxy
  apply hT
  have h := congrArg (invSqrtWeightDiag w *ᵥ ·) hxy
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, invSqrtWeightDiag_mul_sqrtWeightDiag hw,
    Matrix.one_mul] using h

/-- Entrywise expansion of the discrete weighted Nyström eigenvalue equation
`K W v = σ_tilde^2 v`: for each node `i'`, `∑ i, w_i K_{i', i} v_i = σ_tilde^2 v_{i'}`. -/
theorem nystrom_asymmetric_eigenproblem_entrywise_iff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (w v : Fin n → ℝ) (σ_tilde : ℝ) :
    (K * weightDiag w) *ᵥ v = (σ_tilde ^ 2) • v ↔
      ∀ i' : Fin n, ∑ i : Fin n, w i * K i' i * v i = σ_tilde ^ 2 * v i' := by
  rw [funext_iff]
  refine forall_congr' fun i' ↦ ?_
  simp only [Matrix.mulVec, dotProduct, weightDiag, Matrix.mul_diagonal, Pi.smul_apply,
    smul_eq_mul]
  refine ⟨fun h ↦ by rw [← h]; refine Finset.sum_congr rfl fun i _ ↦ by ring,
    fun h ↦ by rw [← h]; refine Finset.sum_congr rfl fun i _ ↦ by ring⟩

/-- Equivalence between the asymmetric Nyström eigenvalue problem `K W v = σ_tilde^2 v` and the
symmetrized weighted eigenvalue problem `W^{1/2} K W^{1/2} (W^{1/2} v) = σ_tilde^2 (W^{1/2} v)`
under strictly positive quadrature weights `w > 0`. -/
theorem nystrom_weighted_eigenproblem_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (σ_tilde : ℝ) :
    (K * weightDiag w) *ᵥ v = (σ_tilde ^ 2) • v ↔
      (sqrtWeightDiag w * K * sqrtWeightDiag w) *ᵥ (sqrtWeightDiag w *ᵥ v) =
        (σ_tilde ^ 2) • (sqrtWeightDiag w *ᵥ v) := by
  have hsq : sqrtWeightDiag w * sqrtWeightDiag w = weightDiag w :=
    sqrtWeightDiag_mul_self fun i ↦ (hw i).le
  constructor
  · intro h
    calc (sqrtWeightDiag w * K * sqrtWeightDiag w) *ᵥ (sqrtWeightDiag w *ᵥ v)
        = sqrtWeightDiag w *ᵥ ((K * (sqrtWeightDiag w * sqrtWeightDiag w)) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = sqrtWeightDiag w *ᵥ ((σ_tilde ^ 2) • v) := by rw [hsq, h]
      _ = (σ_tilde ^ 2) • (sqrtWeightDiag w *ᵥ v) := Matrix.mulVec_smul _ _ _
  · intro h
    have hmul := congrArg (invSqrtWeightDiag w *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul, ← Matrix.mul_assoc] at hmul
    rwa [invSqrtWeightDiag_mul_sqrtWeightDiag hw, Matrix.one_mul, Matrix.one_mulVec,
      Matrix.mul_assoc K, hsq] at hmul

/-- Equivalence between the weighted SVD `W^{1/2} K W^{1/2} = V Σ_d^2 Vᵀ` and the re-weighted
kernel factorization `K = W^{-1/2} V Σ_d^2 Vᵀ W^{-1/2}` under positive weights `w > 0`. -/
theorem nystrom_weighted_svd_iff {n d : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (K : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) :
    sqrtWeightDiag w * K * sqrtWeightDiag w = V * (Matrix.diagonal σ) ^ 2 * Vᵀ ↔
      K = invSqrtWeightDiag w * V * (Matrix.diagonal σ) ^ 2 * Vᵀ * invSqrtWeightDiag w := by
  constructor
  · intro h
    calc K = (invSqrtWeightDiag w * sqrtWeightDiag w) * K *
            (sqrtWeightDiag w * invSqrtWeightDiag w) := by
          rw [invSqrtWeightDiag_mul_sqrtWeightDiag hw, sqrtWeightDiag_mul_invSqrtWeightDiag hw,
            Matrix.one_mul, Matrix.mul_one]
      _ = invSqrtWeightDiag w * (sqrtWeightDiag w * K * sqrtWeightDiag w) *
            invSqrtWeightDiag w := by simp only [Matrix.mul_assoc]
      _ = invSqrtWeightDiag w * V * (Matrix.diagonal σ) ^ 2 * Vᵀ * invSqrtWeightDiag w := by
          rw [h]; simp only [Matrix.mul_assoc]
  · intro h
    calc sqrtWeightDiag w * K * sqrtWeightDiag w
        = (sqrtWeightDiag w * invSqrtWeightDiag w) * V * (Matrix.diagonal σ) ^ 2 * Vᵀ *
            (invSqrtWeightDiag w * sqrtWeightDiag w) := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ) ^ 2 * Vᵀ := by
          rw [sqrtWeightDiag_mul_invSqrtWeightDiag hw, invSqrtWeightDiag_mul_sqrtWeightDiag hw,
            Matrix.one_mul, Matrix.mul_one]

end NystromQuadrature

/-! ### 2. Functional Approximation, SRQD, and Weighted Polar Decomposition (Section 3.2) -/

section FunctionalApproximationSRQD

/-- Nyström kernel evaluation vector `k(s) = T_n τ(s) ∈ ℝ^n` at a curve point with translated
coordinate vector `τ_s = τ(s) ∈ ℝ^d`. -/
@[expose] def nystromKernelVec {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) (τ_s : Fin d → ℝ) :
    Fin n → ℝ :=
  T_n *ᵥ τ_s

/-- Definitional expansion of `nystromKernelVec`. -/
theorem nystromKernelVec_def {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) (τ_s : Fin d → ℝ) :
    nystromKernelVec T_n τ_s = T_n *ᵥ τ_s := rfl

@[simp, grind =]
theorem nystromKernelVec_apply {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ) (τ_s : Fin d → ℝ)
    (i : Fin n) :
    nystromKernelVec T_n τ_s i = ∑ j : Fin d, T_n i j * τ_s j := rfl

/-- Nyström eigenfunction evaluation functional `v(s) = (Σ_d^{-2} Vᵀ Wᵀ T_n) τ(s) ∈ ℝ^d`
(corresponding to the row-vector form `vᵀ(s) = kᵀ(s) W V Σ_d^{-2} = τᵀ(s) T_nᵀ W V Σ_d^{-2}`). -/
@[expose] def nystromEigfuncEval {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ)
    (τ_s : Fin d → ℝ) : Fin d → ℝ :=
  ((Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) * Vᵀ * Wᵀ) *ᵥ nystromKernelVec T_n τ_s

/-- Definitional expansion of `nystromEigfuncEval`. -/
theorem nystromEigfuncEval_def {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ)
    (τ_s : Fin d → ℝ) :
    nystromEigfuncEval T_n W V σ τ_s =
      ((Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) * Vᵀ * Wᵀ) *ᵥ nystromKernelVec T_n τ_s := rfl

/-- Dual quadrature coefficient matrix `A = T_nᵀ W V ∈ ℝ^{d × d}` whose `j`-th column is
`α_j = T_nᵀ W v_j`. -/
@[expose] def nystromDualMatrix {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  T_nᵀ * W * V

/-- Definitional expansion of `nystromDualMatrix`. -/
theorem nystromDualMatrix_def {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) :
    nystromDualMatrix T_n W V = T_nᵀ * W * V := rfl

/-- Reduced Nyström eigenfunction evaluation in terms of `A = T_nᵀ W V`:
`v(s) = (Σ_d^{-2} Aᵀ) τ(s)` (row form `vᵀ(s) = τᵀ(s) A Σ_d^{-2}`). -/
theorem nystromEigfuncEval_eq_dual {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ)
    (τ_s : Fin d → ℝ) :
    nystromEigfuncEval T_n W V σ τ_s =
      ((Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) * (nystromDualMatrix T_n W V)ᵀ) *ᵥ τ_s := by
  simp only [nystromEigfuncEval, nystromKernelVec, nystromDualMatrix, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Componentwise Nyström eigenfunction evaluation formula:
`v_j(s) = (1 / σ_j^2) ∑ k, τ_k(s) A_{k, j} = (1 / σ_j^2) (τ(s) · α_j)`. -/
theorem nystromEigfuncEval_apply {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ)
    (τ_s : Fin d → ℝ) (j : Fin d) :
    nystromEigfuncEval T_n W V σ τ_s j =
      (σ j ^ 2)⁻¹ * ∑ k : Fin d, τ_s k * nystromDualMatrix T_n W V k j := by
  rw [nystromEigfuncEval_eq_dual]
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.transpose_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Collocating `vᵀ(s_i) = τᵀ(s_i) A Σ_d^{-2}` at the quadrature nodes `s_1, ..., s_n` yields
`V = T_n A Σ_d^{-2}`, and substituting into `T_nᵀ W V = A` produces
`(T_nᵀ W T_n) A Σ_d^{-2} = A`. -/
theorem nystrom_collocation_fixed_point {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ)
    (hA : nystromDualMatrix T_n W V = A)
    (hV : V = T_n * A * Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) :
    (T_nᵀ * W * T_n) * A * (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) = A := by
  calc (T_nᵀ * W * T_n) * A * (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹)
      = T_nᵀ * W * (T_n * A * (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹)) := by
        simp only [Matrix.mul_assoc]
    _ = nystromDualMatrix T_n W V := by rw [← hV, nystromDualMatrix]
    _ = A := hA

/-- For nonzero singular values `σ_j ≠ 0` and orthogonal `A ∈ O(d)`, the collocation relation
`(T_nᵀ W T_n) A Σ_d^{-2} = A` is equivalent to the `d × d` weighted Gram eigendecomposition
`T_nᵀ W T_n = A Σ_d^2 Aᵀ`. -/
theorem nystrom_collocation_gram_svd_iff {n d : ℕ} (T_n : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix.orthogonalGroup (Fin d) ℝ)
    {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    (T_nᵀ * W * T_n) * A.1 * (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) = A.1 ↔
      T_nᵀ * W * T_n = A.1 * (Matrix.diagonal fun j ↦ σ j ^ 2) * A.1ᵀ := by
  have hAAt : A.1 * A.1ᵀ = 1 := orthogonal_mul_transpose A.2
  have hAtA : A.1ᵀ * A.1 = 1 := orthogonal_transpose_mul A.2
  have hD_inv :
      (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) * (Matrix.diagonal fun j ↦ σ j ^ 2) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact inv_mul_cancel₀ (pow_ne_zero 2 (hσ j))
  have hD_inv' :
      (Matrix.diagonal fun j ↦ σ j ^ 2) * (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (pow_ne_zero 2 (hσ j))
  constructor
  · intro h
    calc T_nᵀ * W * T_n
        = (T_nᵀ * W * T_n) * A.1 *
            ((Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) * (Matrix.diagonal fun j ↦ σ j ^ 2)) *
            A.1ᵀ := by
          rw [hD_inv, Matrix.mul_one, Matrix.mul_assoc (T_nᵀ * W * T_n), hAAt, Matrix.mul_one]
      _ = ((T_nᵀ * W * T_n) * A.1 * (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹)) *
            (Matrix.diagonal fun j ↦ σ j ^ 2) * A.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = A.1 * (Matrix.diagonal fun j ↦ σ j ^ 2) * A.1ᵀ := by rw [h]
  · intro h
    calc (T_nᵀ * W * T_n) * A.1 * (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹)
        = A.1 * (Matrix.diagonal fun j ↦ σ j ^ 2) * (A.1ᵀ * A.1) *
            (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = A.1 * ((Matrix.diagonal fun j ↦ σ j ^ 2) *
            (Matrix.diagonal fun j ↦ (σ j ^ 2)⁻¹)) := by
          rw [hAtA, Matrix.mul_one, Matrix.mul_assoc]
      _ = A.1 := by rw [hD_inv', Matrix.mul_one]

/-- **Square-Root Quadrature Decomposition (SRQD)** of a discrete translated landmark curve
`T_n ∈ ℝ^{n × d}` under strictly positive quadrature weights `w : Fin n → ℝ` (`w > 0`):
`T_nᵀ W^{1/2} = A Σ_d V_tildeᵀ` with `A ∈ O(d)`, positive singular values `σ > 0`, and compact
Stiefel matrix `V_tilde ∈ compactStiefel n d` (`V_tildeᵀ V_tilde = I_d`). -/
structure SRQDData (n d : ℕ) where
  /-- Translated discrete landmark matrix `T_n ∈ ℝ^{n × d}`. -/
  T_n : Matrix (Fin n) (Fin d) ℝ
  /-- Strictly positive quadrature weight vector `w : Fin n → ℝ` (`w > 0`). -/
  w : Fin n → ℝ
  /-- Left orthogonal singular-vector matrix `A ∈ O(d)`. -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- Positive singular values `σ_1, ..., σ_d > 0`. -/
  σ : Fin d → ℝ
  /-- Orthonormal weighted eigenvector matrix `V_tilde ∈ ℝ^{n × d}`. -/
  V_tilde : Matrix (Fin n) (Fin d) ℝ
  /-- Orthogonality `A ∈ O(d)`. -/
  A_mem_orthogonal : A ∈ Matrix.orthogonalGroup (Fin d) ℝ
  /-- Compact Stiefel membership `V_tilde ∈ compactStiefel n d`. -/
  V_tilde_mem_compactStiefel : V_tilde ∈ compactStiefel n d
  /-- Strict positivity of the singular values. -/
  σ_pos : ∀ j : Fin d, 0 < σ j
  /-- Strict positivity of the quadrature weights `w > 0`. -/
  w_pos : ∀ i : Fin n, 0 < w i
  /-- Thin weighted-SVD factorization `T_nᵀ W^{1/2} = A Σ_d V_tildeᵀ`. -/
  srqd_eq : T_nᵀ * sqrtWeightDiag w = A * Matrix.diagonal σ * V_tildeᵀ

namespace SRQDData

variable {n d : ℕ} (S : SRQDData n d)

/-- Nonnegativity of the quadrature weights `w ≥ 0`. -/
theorem w_nonneg : ∀ i : Fin n, 0 ≤ S.w i := fun i ↦ (S.w_pos i).le

/-- The square-root quadrature weight matrix `W^{1/2}` lies in `spdCone n`. -/
theorem sqrtWeightDiag_mem_spdCone : sqrtWeightDiag S.w ∈ spdCone n :=
  Papers.arxiv_2410_12994.sqrtWeightDiag_mem_spdCone S.w_pos

/-- Stiefel orthonormality `V_tildeᵀ V_tilde = I_d`. -/
theorem V_tilde_orthonormal : S.V_tildeᵀ * S.V_tilde = 1 :=
  mem_compactStiefel_iff.mp S.V_tilde_mem_compactStiefel

/-- `V_tilde` belongs to `noncompactStiefel n d`. -/
theorem V_tilde_mem_noncompactStiefel : S.V_tilde ∈ noncompactStiefel n d :=
  compactStiefel_subset_noncompactStiefel n d S.V_tilde_mem_compactStiefel

/-- Representative preshape undulation matrix `X_tilde = V_tilde Aᵀ ∈ ℝ^{n × d}` rotated into the
unique polar view. -/
@[expose] def undulation : Matrix (Fin n) (Fin d) ℝ :=
  S.V_tilde * S.Aᵀ

/-- Generalized anisotropic scale matrix `P = A Σ_d Aᵀ ∈ spdCone d`. -/
@[expose] def scale : Matrix (Fin d) (Fin d) ℝ :=
  S.A * Matrix.diagonal S.σ * S.Aᵀ

/-- Definitional expansion of `SRQDData.undulation`. -/
theorem undulation_def : S.undulation = S.V_tilde * S.Aᵀ := rfl

/-- Definitional expansion of `SRQDData.scale`. -/
theorem scale_def : S.scale = S.A * Matrix.diagonal S.σ * S.Aᵀ := rfl

/-- Transposed SRQD factorization: `W^{1/2} T_n = V_tilde Σ_d Aᵀ`. -/
theorem sqrtWeightDiag_mul_eq :
    sqrtWeightDiag S.w * S.T_n = S.V_tilde * Matrix.diagonal S.σ * S.Aᵀ := by
  have h := congrArg Matrix.transpose S.srqd_eq
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, sqrtWeightDiag_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc] using h

/-- **Weighted Polar Decomposition**: `W^{1/2} T_n = X_tilde P`, separating preshape undulation
`X_tilde = V_tilde Aᵀ` from generalized scale `P = A Σ_d Aᵀ`. -/
theorem weighted_polar_decomp :
    sqrtWeightDiag S.w * S.T_n = S.undulation * S.scale := by
  have hAtA : S.Aᵀ * S.A = 1 := orthogonal_transpose_mul S.A_mem_orthogonal
  calc sqrtWeightDiag S.w * S.T_n
      = S.V_tilde * Matrix.diagonal S.σ * S.Aᵀ := S.sqrtWeightDiag_mul_eq
    _ = S.V_tilde * (S.Aᵀ * S.A) * Matrix.diagonal S.σ * S.Aᵀ := by
        rw [hAtA, Matrix.mul_one]
    _ = S.undulation * S.scale := by simp only [undulation, scale, Matrix.mul_assoc]

/-- The undulation factor `X_tilde = V_tilde Aᵀ` satisfies `X_tildeᵀ X_tilde = I_d`. -/
theorem undulation_transpose_mul_self :
    S.undulationᵀ * S.undulation = 1 := by
  have hAAt : S.A * S.Aᵀ = 1 := orthogonal_mul_transpose S.A_mem_orthogonal
  calc S.undulationᵀ * S.undulation
      = S.A * (S.V_tildeᵀ * S.V_tilde) * S.Aᵀ := by
        simp only [undulation, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = 1 := by rw [S.V_tilde_orthonormal, Matrix.mul_one, hAAt]

/-- The undulation factor `X_tilde` lies on the canonical compact Stiefel manifold
`compactStiefel n d`. -/
theorem undulation_mem_compactStiefel : S.undulation ∈ compactStiefel n d :=
  mem_compactStiefel_iff.mpr S.undulation_transpose_mul_self

/-- The undulation factor `X_tilde` lies in `noncompactStiefel n d`. -/
theorem undulation_mem_noncompactStiefel : S.undulation ∈ noncompactStiefel n d :=
  compactStiefel_subset_noncompactStiefel n d S.undulation_mem_compactStiefel

/-- The scale matrix `P = A Σ_d Aᵀ` lies in the canonical SPD cone `spdCone d`. -/
theorem scale_mem_spdCone : S.scale ∈ spdCone d := by
  rw [scale_def]
  exact orthogonal_conj_mem_spdCone S.A_mem_orthogonal (diagonal_mem_spdCone S.σ_pos)

/-- The scale matrix `P = A Σ_d Aᵀ` is symmetric. -/
theorem scale_isSymm : S.scale.IsSymm :=
  isSymm_of_mem_spdCone S.scale_mem_spdCone

/-- The scale matrix `P = A Σ_d Aᵀ` is symmetric positive definite (`P.PosDef`). -/
theorem scale_posDef : S.scale.PosDef :=
  mem_spdCone_iff.mp S.scale_mem_spdCone

/-- Every SRQD landmark matrix `T_n` has full column rank (`T_n ∈ noncompactStiefel n d`). -/
theorem T_n_mem_noncompactStiefel : S.T_n ∈ noncompactStiefel n d := by
  have hWT : sqrtWeightDiag S.w * S.T_n ∈ noncompactStiefel n d := by
    rw [S.sqrtWeightDiag_mul_eq, Matrix.mul_assoc]
    exact mul_mem_noncompactStiefel_of_mem_glMatrixSet
      (compactStiefel_subset_noncompactStiefel n d S.V_tilde_mem_compactStiefel)
      (mul_mem_glMatrixSet
        (spdCone_subset_glMatrixSet d (diagonal_mem_spdCone S.σ_pos))
        (transpose_mem_glMatrixSet (orthogonalGroup_subset_glMatrixSet d S.A_mem_orthogonal)))
  rw [mem_noncompactStiefel_iff] at hWT ⊢
  intro x y hxy
  apply hWT
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- The squared scale matrix recovers the weighted Gram eigendecomposition:
`P^2 = T_nᵀ W T_n = A Σ_d^2 Aᵀ`. -/
theorem scale_sq_eq_gram :
    S.scale ^ 2 = S.T_nᵀ * weightDiag S.w * S.T_n ∧
      S.T_nᵀ * weightDiag S.w * S.T_n =
        S.A * (Matrix.diagonal fun j ↦ S.σ j ^ 2) * S.Aᵀ := by
  have hAtA : S.Aᵀ * S.A = 1 := orthogonal_transpose_mul S.A_mem_orthogonal
  have hdiag_sq :
      Matrix.diagonal S.σ * Matrix.diagonal S.σ = Matrix.diagonal fun j ↦ S.σ j ^ 2 := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j; ring
  have hP2 : S.scale ^ 2 = S.A * (Matrix.diagonal fun j ↦ S.σ j ^ 2) * S.Aᵀ := by
    calc S.scale ^ 2
        = (S.A * Matrix.diagonal S.σ * S.Aᵀ) *
            (S.A * Matrix.diagonal S.σ * S.Aᵀ) := sq S.scale
      _ = S.A * Matrix.diagonal S.σ * (S.Aᵀ * S.A) * Matrix.diagonal S.σ * S.Aᵀ := by
          simp only [Matrix.mul_assoc]
      _ = S.A * (Matrix.diagonal S.σ * Matrix.diagonal S.σ) * S.Aᵀ := by
          rw [hAtA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S.A * (Matrix.diagonal fun j ↦ S.σ j ^ 2) * S.Aᵀ := by rw [hdiag_sq]
  have hGram : S.T_nᵀ * weightDiag S.w * S.T_n =
      S.A * (Matrix.diagonal fun j ↦ S.σ j ^ 2) * S.Aᵀ := by
    calc S.T_nᵀ * weightDiag S.w * S.T_n
        = (S.T_nᵀ * sqrtWeightDiag S.w) * (sqrtWeightDiag S.w * S.T_n) := by
          rw [← sqrtWeightDiag_mul_self S.w_nonneg]; simp only [Matrix.mul_assoc]
      _ = (S.A * Matrix.diagonal S.σ * S.V_tildeᵀ) *
            (S.V_tilde * Matrix.diagonal S.σ * S.Aᵀ) := by
          rw [S.srqd_eq, S.sqrtWeightDiag_mul_eq]
      _ = S.A * Matrix.diagonal S.σ * (S.V_tildeᵀ * S.V_tilde) *
            Matrix.diagonal S.σ * S.Aᵀ := by simp only [Matrix.mul_assoc]
      _ = S.A * (Matrix.diagonal fun j ↦ S.σ j ^ 2) * S.Aᵀ := by
          rw [S.V_tilde_orthonormal, Matrix.mul_one,
            Matrix.mul_assoc S.A (Matrix.diagonal S.σ) (Matrix.diagonal S.σ), hdiag_sq]
  exact ⟨hP2.trans hGram.symm, hGram⟩

/-- The right singular vectors `V_tilde` of the SRQD are simultaneous eigenvectors of the
symmetrized weighted Nyström kernel matrix `W^{1/2} K W^{1/2}` with eigenvalues `Σ_d^2`. -/
theorem weighted_kernel_eigenvectors :
    (sqrtWeightDiag S.w * discreteKernelMatrix S.T_n * sqrtWeightDiag S.w) * S.V_tilde =
      S.V_tilde * Matrix.diagonal fun j ↦ S.σ j ^ 2 := by
  have hAtA : S.Aᵀ * S.A = 1 := orthogonal_transpose_mul S.A_mem_orthogonal
  have hdiag_sq :
      Matrix.diagonal S.σ * Matrix.diagonal S.σ = Matrix.diagonal fun j ↦ S.σ j ^ 2 := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j; ring
  calc (sqrtWeightDiag S.w * discreteKernelMatrix S.T_n * sqrtWeightDiag S.w) * S.V_tilde
      = (sqrtWeightDiag S.w * S.T_n) * (S.T_nᵀ * sqrtWeightDiag S.w) * S.V_tilde := by
        simp only [discreteKernelMatrix, Matrix.mul_assoc]
    _ = (S.V_tilde * Matrix.diagonal S.σ * S.Aᵀ) *
          (S.A * Matrix.diagonal S.σ * S.V_tildeᵀ) * S.V_tilde := by
        rw [S.sqrtWeightDiag_mul_eq, S.srqd_eq]
    _ = S.V_tilde * Matrix.diagonal S.σ * (S.Aᵀ * S.A) * Matrix.diagonal S.σ *
          (S.V_tildeᵀ * S.V_tilde) := by simp only [Matrix.mul_assoc]
    _ = S.V_tilde * (Matrix.diagonal S.σ * Matrix.diagonal S.σ) := by
        rw [hAtA, S.V_tilde_orthonormal, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
    _ = S.V_tilde * Matrix.diagonal fun j ↦ S.σ j ^ 2 := by rw [hdiag_sq]

end SRQDData

/-- **Unconditional Existence of the SRQD**: for every full-column-rank discrete landmark curve
`T_n ∈ noncompactStiefel n d` and strictly positive quadrature weights `w > 0`, there exists an
`SRQDData n d` factorization `T_nᵀ W^{1/2} = A Σ_d V_tildeᵀ` with `A ∈ SO(d)` (`A.det = 1`),
`V_tilde ∈ compactStiefel n d`, `X_tilde ∈ compactStiefel n d`, and `P ∈ spdCone d`. -/
theorem exists_srqdData_of_mem_noncompactStiefel {n d : ℕ}
    {T_n : Matrix (Fin n) (Fin d) ℝ} (hT : T_n ∈ noncompactStiefel n d)
    {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 < w i) :
    ∃ S : SRQDData n d, S.T_n = T_n ∧ S.w = w ∧ S.A.det = 1 := by
  have hWT : sqrtWeightDiag w * T_n ∈ noncompactStiefel n d :=
    sqrtWeightDiag_mul_mem_noncompactStiefel hT hw
  obtain ⟨D, hX_c, hdet⟩ := exists_thinSVDData_of_mem_noncompactStiefel hWT
  have hsrqd : T_nᵀ * sqrtWeightDiag w = D.U * Matrix.diagonal D.σ * D.Vᵀ := by
    calc T_nᵀ * sqrtWeightDiag w
        = (sqrtWeightDiag w * T_n)ᵀ := by rw [Matrix.transpose_mul, sqrtWeightDiag_transpose]
      _ = D.X_cᵀ := by rw [hX_c]
      _ = D.U * Matrix.diagonal D.σ * D.Vᵀ := D.transpose_eq
  exact ⟨⟨T_n, w, D.U, D.σ, D.V, D.U_mem_orthogonal, D.V_mem_compactStiefel, D.σ_pos, hw,
    hsrqd⟩, rfl, rfl, hdet⟩

/-- Intended-domain SRQD witness on `planarDiamondLandmarks ∈ noncompactStiefel 4 2` with uniform
trapezoid weights `w_i = π / 2 > 0`. -/
theorem planarDiamondLandmarks_exists_srqdData :
    ∃ S : SRQDData 4 2,
      S.T_n = planarDiamondLandmarks ∧
      S.w = (fun _ : Fin 4 ↦ Real.pi / 2) ∧
      S.A.det = 1 ∧
      S.undulation ∈ compactStiefel 4 2 ∧
      S.scale ∈ spdCone 2 := by
  have hw : ∀ _ : Fin 4, 0 < Real.pi / 2 := fun _ ↦ by positivity
  obtain ⟨S, hT, hw_eq, hdet⟩ :=
    exists_srqdData_of_mem_noncompactStiefel planarDiamondLandmarks_mem_noncompactStiefel hw
  exact ⟨S, hT, hw_eq, hdet, S.undulation_mem_compactStiefel, S.scale_mem_spdCone⟩

end FunctionalApproximationSRQD

end Papers.arxiv_2410_12994

end
