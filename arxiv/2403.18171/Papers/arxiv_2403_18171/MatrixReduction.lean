module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "Higher order multi-dimension reduction methods via Einstein product",
   arXiv:2403.18171v3, https://arxiv.org/abs/2403.18171v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18171.Defs
public import PaperLib.Analysis.Matrix.DeflatedKyFan
public import PaperLib.Optimization.VariationalAnalysis.TraceRayleighKKT
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Matrix Dimension Reduction Methods and Variational Trace Formulations

This module formalizes the classical matrix-case linear and nonlinear dimension reduction methods,
their whitened data/embedding representations, trace-loss identities, and spectral/singular-vector
optimality theorems from `arXiv:2403.18171v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18171.whitenedDataMatrix`,
  `Papers.arxiv_2403_18171.whitenedEmbeddingMatrix`,
  `Papers.arxiv_2403_18171.whitenedDataMatrix_mul_transpose_of_nonneg`,
  `Papers.arxiv_2403_18171.whitenedEmbeddingMatrix_mul_transpose_of_nonneg`,
  `Papers.arxiv_2403_18171.whitenedDataMatrix_one_sub_normalizedWeight_mul_transpose_of_pos`,
  `Papers.arxiv_2403_18171.whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos`:
  degree-whitened data and embedding matrices `X̂ = X D^{1/2}` and `Ŷ = Y D^{1/2}` together with
  their Gram and Laplacian congruence identities.
* `Papers.arxiv_2403_18171.matrixLocalityLoss_eq_trace`,
  `Papers.arxiv_2403_18171.matrixLocalityLoss_eq_trace_conjTranspose`,
  `Papers.arxiv_2403_18171.matrixReconstructionLoss_eq_trace`,
  `Papers.arxiv_2403_18171.matrixReconstructionLoss_eq_trace_conjTranspose`,
  `Papers.arxiv_2403_18171.matrixVarianceLoss_eq_trace`,
  `Papers.arxiv_2403_18171.matrixVarianceLoss_eq_trace_conjTranspose`: trace representations of
  the locality, neighborhood-reconstruction, and centered-variance objectives `ϕ₁`, `ϕ₂`, `Φ₃`.
* `Papers.arxiv_2403_18171.not_exists_mul_transpose_eq_one_of_lt`,
  `Papers.arxiv_2403_18171.mul_transpose_ne_one_and_exists_transpose_mul_eq_one_fin_two_one`:
  impossibility of `V * Vᵀ = I_m` for tall projection matrices `V ∈ ℝ^{m × d}` with `d < m`.
* `Papers.arxiv_2403_18171.posSemidef_mul_centeringProj_mul_transpose`,
  `Papers.arxiv_2403_18171.isHermitian_mul_graphLaplacian_mul_transpose`,
  `Papers.arxiv_2403_18171.posSemidef_mul_lleMatrix_mul_transpose`,
  `Papers.arxiv_2403_18171.pca_varianceLoss_eq_trace`,
  `Papers.arxiv_2403_18171.pca_varianceLoss_le_sum_eigenvalues₀`,
  `Papers.arxiv_2403_18171.pca_exists_orthonormal_varianceLoss_eq_sum_eigenvalues₀`,
  `Papers.arxiv_2403_18171.pca_leftSingularVectors_optimal`,
  `Papers.arxiv_2403_18171.pca_exists_leftSingularVectors_optimal`: Principal Component Analysis
  via centered scatter eigenvectors and left singular vectors of `X H`.
* `Papers.arxiv_2403_18171.lpp_whitened_genEigen_iff`,
  `Papers.arxiv_2403_18171.lpp_localityLoss_ge_sum_genEigenvaluesInc`,
  `Papers.arxiv_2403_18171.lpp_exists_whitenedGenEigen_localityLoss_eq`,
  `Papers.arxiv_2403_18171.olpp_localityLoss_ge_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.olpp_exists_orthonormal_localityLoss_eq_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.onpp_reconstructionLoss_ge_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.onpp_exists_orthonormal_reconstructionLoss_eq_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.npp_reconstructionLoss_ge_sum_genEigenvaluesInc`,
  `Papers.arxiv_2403_18171.npp_exists_genEigen_reconstructionLoss_eq_sum_genEigenvaluesInc`:
  linear graph-based methods LPP, OLPP, ONPP, and NPP.
* `Papers.arxiv_2403_18171.lle_reconstructionLoss_ge_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.lle_exists_rowOrthonormal_reconstructionLoss_eq_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.lle_deflated_reconstructionLoss_ge_sum_eigenvaluesInc_succ`,
  `Papers.arxiv_2403_18171.lle_deflated_exists_reconstructionLoss_eq`,
  `Papers.arxiv_2403_18171.laplacianEigenmap_localityLoss_ge_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.laplacianEigenmap_exists_genEigen_localityLoss_eq`,
  `Papers.arxiv_2403_18171.laplacianEigenmap_deflated_localityLoss_ge_sum_eigenvaluesInc_succ`,
  `Papers.arxiv_2403_18171.laplacianEigenmap_deflated_exists_genEigen_localityLoss_eq`:
  nonlinear graph-based methods LLE and Laplacian Eigenmap in both unconstrained and constant-mode
  deflated forms.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2403.18171v3`, Section 2
, lines 82--141):
* Whitened matrices (lines 88--99): `whitenedDataMatrix`, `whitenedEmbeddingMatrix`, and algebraic
  identities relating `X̂`, `Ŷ` to `D`, `L`, `Ŵ`, and `L_n`.
* Matrix loss identities (, , , lines
  101--105): `matrixLocalityLoss_eq_trace`, `matrixReconstructionLoss_eq_trace`,
  `matrixVarianceLoss_eq_trace`, and their `conjTranspose` counterparts.
* Summary table of matrix dimension reduction methods (, lines 110--139): PCA,
  LPP, OLPP, ONPP, NPP, LLE, and Laplacian Eigenmap, including constant-eigenvector deflation
  (line 137).

## Formalization notes

In `Main.tex`, Section 2 (, lines 83, 117, 121,
123), the projection matrix `V ∈ ℝ^{m × d}` (`Y = Vᵀ X`) for PCA, OLPP, and ONPP is written with
constraint `V Vᵀ = I`. Whenever `d < m`, no `V ∈ ℝ^{m × d}` can satisfy `V Vᵀ = I_m` because
`rank(V Vᵀ) ≤ d < m`, as proved in `not_exists_mul_transpose_eq_one_of_lt` and witnessed for
`m = 2, d = 1` in `mul_transpose_ne_one_and_exists_transpose_mul_eq_one_fin_two_one`. The column
orthonormality condition is `Vᵀ V = I_d`, under which the PCA, OLPP, and ONPP variational bounds
and eigenvector/singular-vector solutions hold; see `Papers/arxiv_2403_18171/README.md`
(`## Formalization Notes`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2403_18171

open Matrix

/-! ### 1. Whitened Data and Embedding Matrices -/

/-- Degree-whitened data matrix `X̂ = X * D^{1/2}`. -/
noncomputable def whitenedDataMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  X * sqrtDegreeMatrix W

/-- Definitional expansion of `whitenedDataMatrix`. -/
theorem whitenedDataMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    whitenedDataMatrix X W = X * sqrtDegreeMatrix W := by rfl

/-- Entrywise formula for `whitenedDataMatrix`. -/
@[simp, grind =]
theorem whitenedDataMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    whitenedDataMatrix X W i j = X i j * Real.sqrt (∑ k : Fin n, W j k) := by
  simp [whitenedDataMatrix_def, sqrtDegreeMatrix_def, Matrix.mul_diagonal]

/-- Degree-whitened low-dimensional embedding matrix `Ŷ = Y * D^{1/2}`. -/
noncomputable def whitenedEmbeddingMatrix {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Y * sqrtDegreeMatrix W

/-- Definitional expansion of `whitenedEmbeddingMatrix`. -/
theorem whitenedEmbeddingMatrix_def {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    whitenedEmbeddingMatrix Y W = Y * sqrtDegreeMatrix W := by rfl

/-- Entrywise formula for `whitenedEmbeddingMatrix`. -/
@[simp, grind =]
theorem whitenedEmbeddingMatrix_apply {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    whitenedEmbeddingMatrix Y W i j = Y i j * Real.sqrt (∑ k : Fin n, W j k) := by
  simp [whitenedEmbeddingMatrix_def, sqrtDegreeMatrix_def, Matrix.mul_diagonal]

/-- When all row sums of `W` are nonnegative, `X̂ * X̂ᵀ = X * D * Xᵀ`. -/
theorem whitenedDataMatrix_mul_transpose_of_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, W i j) :
    whitenedDataMatrix X W * (whitenedDataMatrix X W)ᵀ = X * degreeMatrix W * Xᵀ := by
  calc whitenedDataMatrix X W * (whitenedDataMatrix X W)ᵀ
      = X * (sqrtDegreeMatrix W * sqrtDegreeMatrix W) * Xᵀ := by
        rw [whitenedDataMatrix_def, Matrix.transpose_mul, (isSymm_sqrtDegreeMatrix W).eq]
        simp only [Matrix.mul_assoc]
    _ = X * degreeMatrix W * Xᵀ := by rw [sqrtDegreeMatrix_mul_self_of_nonneg hnn]

/-- When all row sums of `W` are nonnegative, `Ŷ * Ŷᵀ = Y * D * Yᵀ`. -/
theorem whitenedEmbeddingMatrix_mul_transpose_of_nonneg {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, W i j) :
    whitenedEmbeddingMatrix Y W * (whitenedEmbeddingMatrix Y W)ᵀ = Y * degreeMatrix W * Yᵀ := by
  calc whitenedEmbeddingMatrix Y W * (whitenedEmbeddingMatrix Y W)ᵀ
      = Y * (sqrtDegreeMatrix W * sqrtDegreeMatrix W) * Yᵀ := by
        rw [whitenedEmbeddingMatrix_def, Matrix.transpose_mul, (isSymm_sqrtDegreeMatrix W).eq]
        simp only [Matrix.mul_assoc]
    _ = Y * degreeMatrix W * Yᵀ := by rw [sqrtDegreeMatrix_mul_self_of_nonneg hnn]

/-- When all row sums of `W` are strictly positive, `Ŷ * L_n * Ŷᵀ = Y * L * Yᵀ`. -/
theorem whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos {d n : ℕ}
    (Y : Matrix (Fin d) (Fin n) ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    whitenedEmbeddingMatrix Y W * normalizedLaplacian W * (whitenedEmbeddingMatrix Y W)ᵀ =
      Y * graphLaplacian W * Yᵀ := by
  calc whitenedEmbeddingMatrix Y W * normalizedLaplacian W * (whitenedEmbeddingMatrix Y W)ᵀ
      = Y * (sqrtDegreeMatrix W * invSqrtDegreeMatrix W) * graphLaplacian W *
          (invSqrtDegreeMatrix W * sqrtDegreeMatrix W) * Yᵀ := by
        rw [whitenedEmbeddingMatrix_def, normalizedLaplacian_def, Matrix.transpose_mul,
          (isSymm_sqrtDegreeMatrix W).eq]
        simp only [Matrix.mul_assoc]
    _ = Y * graphLaplacian W * Yᵀ := by
        rw [sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos hpos,
          invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos, Matrix.mul_one, Matrix.mul_one]

/-- When all row sums of `W` are strictly positive, `X̂ * (I_n - Ŵ) * X̂ᵀ = X * L * Xᵀ`. -/
theorem whitenedDataMatrix_one_sub_normalizedWeight_mul_transpose_of_pos {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    whitenedDataMatrix X W * (1 - normalizedWeightMatrix W) * (whitenedDataMatrix X W)ᵀ =
      X * graphLaplacian W * Xᵀ := by
  rw [← normalizedLaplacian_eq_one_sub_normalizedWeightMatrix_of_pos hpos, whitenedDataMatrix_def,
    ← whitenedEmbeddingMatrix_def]
  exact whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos X hpos

/-! ### 2. Trace Representations of the Matrix Loss Functions -/

private lemma euclidean_norm_sq_eq_sum {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ k : Fin d, (u.ofLp k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]

private lemma trace_mul_mul_transpose_eq_sum_row_dotProduct {d n : ℕ}
    (Y : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (Y * A * Yᵀ).trace = ∑ k : Fin d, Y k ⬝ᵥ (A *ᵥ Y k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For symmetric `W`, the locality loss equals `tr(Y L Yᵀ)`. -/
theorem matrixLocalityLoss_eq_trace {d n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixLocalityLoss W Y = (Y * graphLaplacian W * Yᵀ).trace := by
  rw [matrixLocalityLoss_def, trace_mul_mul_transpose_eq_sum_row_dotProduct]
  have hnorm : ∀ i j : Fin n,
      ‖matrixColVec Y i - matrixColVec Y j‖ ^ 2 = ∑ k : Fin d, (Y k i - Y k j) ^ 2 := fun i j ↦ by
    rw [euclidean_norm_sq_eq_sum]
    simp [matrixColVec_ofLp]
  simp_rw [hnorm, dotProduct_mulVec_graphLaplacian hW]
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Conjugate-transpose form `ϕ₁(Y) = tr(Y L Yᴴ)` over `ℝ` for symmetric `W`. -/
theorem matrixLocalityLoss_eq_trace_conjTranspose {d n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixLocalityLoss W Y = (Y * graphLaplacian W * Yᴴ).trace := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact matrixLocalityLoss_eq_trace hW Y

/-- For any weight matrix `W`, the neighborhood-reconstruction loss equals `tr(Y M Yᵀ)`. -/
theorem matrixReconstructionLoss_eq_trace {d n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixReconstructionLoss W Y = (Y * lleMatrix W * Yᵀ).trace := by
  rw [matrixReconstructionLoss_def, trace_mul_mul_transpose_eq_sum_row_dotProduct]
  have hnorm : ∀ i : Fin n,
      ‖matrixColVec Y i - ∑ j : Fin n, W i j • matrixColVec Y j‖ ^ 2 =
        ∑ k : Fin d, (((1 - W) *ᵥ Y k) i) ^ 2 := fun i ↦ by
    rw [euclidean_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ∑ i : Fin n, (((1 - W) *ᵥ Y k) i) ^ 2 =
      ((1 - W) *ᵥ Y k) ⬝ᵥ ((1 - W) *ᵥ Y k) := by simp [dotProduct, sq]
  rw [hsq, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← lleMatrix_eq_sub_transpose_mul_sub, dotProduct_comm]

/-- Conjugate-transpose form `ϕ₂(Y) = tr(Y M Yᴴ)` over `ℝ`. -/
theorem matrixReconstructionLoss_eq_trace_conjTranspose {d n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixReconstructionLoss W Y = (Y * lleMatrix W * Yᴴ).trace := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact matrixReconstructionLoss_eq_trace W Y

/-- The centered-variance objective equals `tr(Y H Yᵀ)` for every `d` and `n`. -/
theorem matrixVarianceLoss_eq_trace {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixVarianceLoss Y = (Y * centeringProj (Fin n) * Yᵀ).trace := by
  rw [matrixVarianceLoss_def, trace_mul_mul_transpose_eq_sum_row_dotProduct]
  have hnorm : ∀ i : Fin n,
      ‖matrixColVec Y i - (n : ℝ)⁻¹ • ∑ j : Fin n, matrixColVec Y j‖ ^ 2 =
        ∑ k : Fin d, ((centeringProj (Fin n) *ᵥ Y k) i) ^ 2 := fun i ↦ by
    rw [euclidean_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, matrixColVec_ofLp, smul_eq_mul, Matrix.mulVec, dotProduct,
      centeringProj_apply (Fin n), Fintype.card_fin, sub_mul, ite_mul, one_mul,
      MulZeroClass.zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← Finset.mul_sum]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ∑ i : Fin n, ((centeringProj (Fin n) *ᵥ Y k) i) ^ 2 =
      (centeringProj (Fin n) *ᵥ Y k) ⬝ᵥ (centeringProj (Fin n) *ᵥ Y k) := by
    simp [dotProduct, sq]
  rw [hsq, dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_centeringProj (Fin n)).eq,
    Matrix.mulVec_mulVec, centeringProj_mul_centeringProj (Fin n), dotProduct_comm]

/-- Conjugate-transpose form `Φ₃(Y) = tr(Y H Yᴴ)` over `ℝ`. -/
theorem matrixVarianceLoss_eq_trace_conjTranspose {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixVarianceLoss Y = (Y * centeringProj (Fin n) * Yᴴ).trace := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact matrixVarianceLoss_eq_trace Y

/-! ### 3. Impossibility of `V Vᵀ = I_m` for Tall Projection Matrices -/

/-- When `d < m`, no real `m × d` projection matrix `V` can satisfy `V * Vᵀ = I_m`. -/
theorem not_exists_mul_transpose_eq_one_of_lt {m d : ℕ} (hd : d < m) :
    ¬ ∃ V : Matrix (Fin m) (Fin d) ℝ, V * Vᵀ = 1 := by
  rintro ⟨V, hV⟩
  have hinj : Function.Injective (Vᵀ).mulVecLin := by
    intro x y hxy
    have hmul : V *ᵥ (Vᵀ *ᵥ x) = V *ᵥ (Vᵀ *ᵥ y) := congrArg (V *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hV] using hmul
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  omega

/-- Concrete `m = 2, d = 1` witness: `V * Vᵀ = I_2` has no solution in `ℝ^{2 × 1}`, whereas
column-orthonormality `Vᵀ * V = I_1` is satisfiable. -/
theorem mul_transpose_ne_one_and_exists_transpose_mul_eq_one_fin_two_one :
    (¬ ∃ V : Matrix (Fin 2) (Fin 1) ℝ, V * Vᵀ = 1) ∧
      (∃ V : Matrix (Fin 2) (Fin 1) ℝ, Vᵀ * V = 1) := by
  refine ⟨not_exists_mul_transpose_eq_one_of_lt (by decide), ?_⟩
  refine ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, ?_⟩
  ext r s
  fin_cases r
  fin_cases s
  simp [Matrix.mul_apply]

/-! ### 4. Matrix Dimension Reduction Methods -/

section LinearAndNonlinearMethods

/-- The centered data scatter matrix `(X H) (X H)ᵀ` is positive semidefinite. -/
theorem posSemidef_mul_centeringProj_mul_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ((X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (X * centeringProj (Fin n))ᵀ

/-- For symmetric `W`, the projected Laplacian matrix `X L Xᵀ` is Hermitian. -/
theorem isHermitian_mul_graphLaplacian_mul_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (X * graphLaplacian W * Xᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_graphLaplacian hW).eq,
    Matrix.mul_assoc]

/-- The projected reconstruction matrix `X M Xᵀ` is positive semidefinite for any `W`. -/
theorem posSemidef_mul_lleMatrix_mul_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    (X * lleMatrix W * Xᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_lleMatrix W).conjTranspose_mul_mul_same Xᵀ

/-! #### 4.1 Principal Component Analysis (PCA) -/

/-- Under linear projection `Y = Vᵀ X`, the centered-variance objective equals
`tr(Vᵀ ((X H)(X H)ᵀ) V)`. -/
theorem pca_varianceLoss_eq_trace {m n d : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin d) ℝ) :
    matrixVarianceLoss (Vᵀ * X) =
      (Vᵀ * ((X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ) * V).trace := by
  rw [matrixVarianceLoss_eq_trace]
  congr 1
  calc (Vᵀ * X) * centeringProj (Fin n) * (Vᵀ * X)ᵀ
      = Vᵀ * X * (centeringProj (Fin n) * (centeringProj (Fin n))ᵀ) * (Xᵀ * V) := by
        rw [(isSymm_centeringProj (Fin n)).eq, centeringProj_mul_centeringProj (Fin n),
          Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = Vᵀ * ((X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ) * V := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **PCA Ky Fan upper bound.** For every column-orthonormal `V ∈ ℝ^{m × d}` (`Vᵀ V = I_d`,
`d ≤ m`), the projected variance `Φ₃(Vᵀ X)` is at most the sum of the `d` largest eigenvalues of
`(X H)(X H)ᵀ`. -/
theorem pca_varianceLoss_le_sum_eigenvalues₀ {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) {V : Matrix (Fin m) (Fin d) ℝ} (hV : Vᵀ * V = 1) :
    matrixVarianceLoss (Vᵀ * X) ≤
      ∑ r : Fin d,
        (posSemidef_mul_centeringProj_mul_transpose X).isHermitian.eigenvalues₀
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) := by
  rw [pca_varianceLoss_eq_trace]
  have hV' : V ∈ stiefelMatrixSet (Fin m) (Fin d) :=
    mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr hV)
  exact IsHermitian.trace_transpose_mul_le_sum_eigenvalues₀
    (posSemidef_mul_centeringProj_mul_transpose X).isHermitian
    (hd.trans_eq (Fintype.card_fin m).symm) hV'

/-- **PCA eigenvector attainment.** For `d ≤ m`, the `d` largest orthonormal eigenvectors of
`(X H)(X H)ᵀ` form `V ∈ ℝ^{m × d}` with `Vᵀ V = I_d` attaining the maximum projected variance. -/
theorem pca_exists_orthonormal_varianceLoss_eq_sum_eigenvalues₀ {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ, Vᵀ * V = 1 ∧
      (∀ r : Fin d,
        ((X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ) *ᵥ (fun i ↦ V i r) =
          (posSemidef_mul_centeringProj_mul_transpose X).isHermitian.eigenvalues₀
            (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) • (fun i ↦ V i r)) ∧
      matrixVarianceLoss (Vᵀ * X) =
        ∑ r : Fin d,
          (posSemidef_mul_centeringProj_mul_transpose X).isHermitian.eigenvalues₀
            (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) := by
  obtain ⟨V, hV, heig, htr⟩ :=
    IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvalues₀
      (hd.trans_eq (Fintype.card_fin m).symm)
      (posSemidef_mul_centeringProj_mul_transpose X).isHermitian
  exact ⟨V, hV, heig, by rw [pca_varianceLoss_eq_trace, htr]⟩

private lemma trace_transpose_mul_diagonal_le_sum_of_antitone {m d : ℕ} (hd : d ≤ m)
    {δ : Fin m → ℝ} (hδ : Antitone δ) {Q : Matrix (Fin m) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * Matrix.diagonal δ * Q).trace ≤
      ∑ r : Fin d, δ ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [Matrix.trace]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let w : Fin m → ℝ := fun i ↦ ∑ r : Fin d, Q i r ^ 2
    have htr : (Qᵀ * Matrix.diagonal δ * Q).trace = ∑ i : Fin m, δ i * w i := by
      simp only [w, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have hw_nn : ∀ i : Fin m, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hw_le : ∀ i : Fin m, w i ≤ 1 := fun i ↦ by
      let P : Matrix (Fin m) (Fin m) ℝ := 1 - Q * Qᵀ
      have hPP : P * Pᵀ = P := by
        have hPT : Pᵀ = P := by
          simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
        rw [hPT]
        calc (1 - Q * Qᵀ) * (1 - Q * Qᵀ)
            = 1 - Q * Qᵀ - Q * Qᵀ + Q * (Qᵀ * Q) * Qᵀ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
                Matrix.mul_assoc]
              abel
          _ = 1 - Q * Qᵀ := by rw [hQ, Matrix.mul_one]; abel
      have hdiag : 0 ≤ (P * Pᵀ) i i := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun j _ ↦ by simp [Matrix.transpose_apply, mul_self_nonneg]
      rw [hPP] at hdiag
      have hPi : P i i = 1 - w i := by
        simp [P, w, Matrix.mul_apply, sq]
      linarith
    have hw_sum : ∑ i : Fin m, w i = (d : ℝ) := by
      simp only [w]
      rw [Finset.sum_comm]
      have hcol : ∀ r : Fin d, ∑ i : Fin m, Q i r ^ 2 = 1 := fun r ↦ by
        simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun hQ r) r
      simp [hcol]
    let c : ℝ := δ ⟨d - 1, by omega⟩
    have hpt : ∀ i : Fin m,
        (δ i - c) * w i ≤ if i.1 < d then δ i - c else 0 := fun i ↦ by
      by_cases hi : i.1 < d
      · simp only [hi, ↓reduceIte]
        have hle_idx : i ≤ (⟨d - 1, by omega⟩ : Fin m) := Fin.mk_le_mk.mpr (by omega)
        have hc : 0 ≤ δ i - c := sub_nonneg.mpr (hδ hle_idx)
        nlinarith [hw_le i]
      · simp only [hi, ↓reduceIte]
        have hge_idx : (⟨d - 1, by omega⟩ : Fin m) ≤ i := Fin.mk_le_mk.mpr (by omega)
        have hc : δ i - c ≤ 0 := sub_nonpos.mpr (hδ hge_idx)
        exact mul_nonpos_of_nonpos_of_nonneg hc (hw_nn i)
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    have hlhs : ∑ i : Fin m, (δ i - c) * w i = (∑ i : Fin m, δ i * w i) - c * (d : ℝ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
    have hrhs : (∑ i : Fin m, if i.1 < d then δ i - c else 0) =
        (∑ r : Fin d, δ ⟨r.1, lt_of_lt_of_le r.2 hd⟩) - c * (d : ℝ) := by
      rw [← Finset.sum_filter]
      have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < d), (δ i - c)) =
          ∑ r : Fin d, (δ ⟨r.1, lt_of_lt_of_le r.2 hd⟩ - c) :=
        Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hd⟩, by simp [r.2], Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, Finset.sum_sub_distrib]
      simp [mul_comm]
    rw [htr]
    linarith

/-- **PCA left-singular-vector optimality.** Given a singular value decomposition
`X * H = U * rectDiagMatrix σ * Wᵀ` with nonnegative nonincreasing singular values `σ` and
`d ≤ m`, the matrix `V` formed by the first `d` columns of `U` satisfies `Vᵀ * V = I_d`,
achieves variance `∑_{r < min d (min m n)} σ_r²`, and maximizes `Φ₃(V'ᵀ X)` over all `V'` with
`V'ᵀ * V' = I_d`. -/
theorem pca_leftSingularVectors_optimal {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) {U : unitaryGroup (Fin m) ℝ} {W : unitaryGroup (Fin n) ℝ}
    {σ : Fin (min m n) → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : X * centeringProj (Fin n) =
      (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.rectDiagMatrix (𝕜 := ℝ) σ *
        (W : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    ((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd))ᵀ *
      ((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd)) = 1 ∧
    matrixVarianceLoss
      (((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd))ᵀ * X) =
      (∑ r : Fin d, if h : r.1 < min m n then σ ⟨r.1, h⟩ ^ 2 else 0) ∧
    ∀ V' : Matrix (Fin m) (Fin d) ℝ, V'ᵀ * V' = 1 →
      matrixVarianceLoss (V'ᵀ * X) ≤
        matrixVarianceLoss
          (((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd))ᵀ * X) := by
  let V : Matrix (Fin m) (Fin d) ℝ :=
    (U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd)
  have hUTU : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem U.2
  have hUUT : (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem U.2
  have hVV : Vᵀ * V = 1 := by
    ext r s
    have hentry := congr_fun (congr_fun hUTU (Fin.castLE hd r)) (Fin.castLE hd s)
    simpa [V, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hentry
  let δ : Fin m → ℝ := fun i ↦ if h : i.1 < min m n then σ ⟨i.1, h⟩ ^ 2 else 0
  have hFull : Matrix.IsUnitaryFullSVD (X * centeringProj (Fin n)) U σ W :=
    (Matrix.isUnitaryFullSVD_iff).mpr
      ⟨hσ_nn, hσ_anti, by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD⟩
  have hgram : (X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ =
      (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal δ * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    have hdiag :
        Matrix.rectDiagMatrix (𝕜 := ℝ) σ * (Matrix.rectDiagMatrix (𝕜 := ℝ) σ)ᵀ =
          Matrix.diagonal δ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rectDiagMatrix_mul_conjTranspose]
      congr 1; funext i
      by_cases hi : i.1 < min m n
      · simp only [δ, hi, ↓reduceDIte, star_trivial, ← sq]
      · simp only [δ, hi, ↓reduceDIte]
    have h1 := congrArg (· * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ)
      (Matrix.mul_conjTranspose_mul_eq_of_isUnitaryFullSVD hFull)
    have h1' :
        (X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ *
            (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ =
          (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal δ *
            (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hdiag] using h1
    calc (X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ
        = ((X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ) *
            ((U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
          rw [hUUT, Matrix.mul_one]
      _ = ((X * centeringProj (Fin n)) * (X * centeringProj (Fin n))ᵀ) *
            (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
          rw [← Matrix.mul_assoc]
      _ = (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal δ *
            (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := h1'
  have hVU : Vᵀ * (U : Matrix (Fin m) (Fin m) ℝ) =
      Matrix.of fun (r : Fin d) (i : Fin m) ↦ if r.1 = i.1 then 1 else 0 := by
    ext r i
    have hentry := congr_fun (congr_fun hUTU (Fin.castLE hd r)) i
    simpa [V, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hentry
  have hval : matrixVarianceLoss (Vᵀ * X) =
      ∑ r : Fin d, if h : r.1 < min m n then σ ⟨r.1, h⟩ ^ 2 else 0 := by
    rw [pca_varianceLoss_eq_trace, hgram]
    have hmat : Vᵀ * ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal δ *
        (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * V =
        (Vᵀ * (U : Matrix (Fin m) (Fin m) ℝ)) * Matrix.diagonal δ *
          (Vᵀ * (U : Matrix (Fin m) (Fin m) ℝ))ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmat, hVU, Matrix.trace]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, ite_mul, one_mul, MulZeroClass.zero_mul, mul_ite, mul_one,
      MulZeroClass.mul_zero]
    rw [Finset.sum_eq_single (Fin.castLE hd r)
      (fun j _ hj ↦ by
        simp [show r.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (Fin.castLE hd r)
      (fun j _ hj ↦ by
        simp [show r.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [Fin.val_castLE, ↓reduceIte]
    rfl
  have hδ_anti : Antitone δ := by
    intro i j hij
    by_cases hj : j.1 < min m n
    · have hi : i.1 < min m n := lt_of_le_of_lt hij hj
      simp only [δ, hi, hj, ↓reduceDIte]
      have hle : σ ⟨j.1, hj⟩ ≤ σ ⟨i.1, hi⟩ := hσ_anti (Fin.mk_le_mk.mpr hij)
      exact sq_le_sq' (by linarith [hσ_nn ⟨j.1, hj⟩, hσ_nn ⟨i.1, hi⟩]) hle
    · simp only [δ, hj, ↓reduceDIte]
      by_cases hi : i.1 < min m n
      · simp only [hi, ↓reduceDIte]; exact sq_nonneg _
      · simp [hi]
  refine ⟨hVV, hval, fun V' hV' ↦ ?_⟩
  rw [hval, pca_varianceLoss_eq_trace, hgram]
  let Q : Matrix (Fin m) (Fin d) ℝ := (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * V'
  have hQQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = V'ᵀ * ((U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * V' :=
          by simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hUUT, Matrix.mul_one, hV']
  have hQtr : (V'ᵀ * ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal δ *
      (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * V').trace =
      (Qᵀ * Matrix.diagonal δ * Q).trace := by
    congr 1
    simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hQtr]
  refine (trace_transpose_mul_diagonal_le_sum_of_antitone hd hδ_anti hQQ).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rfl

/-- **Existence of optimal left-singular-vector PCA projector.** For every `X ∈ ℝ^{m × n}` and
`d ≤ m`, `X * H` admits a real SVD whose first `d` left singular vectors form an optimal
column-orthonormal PCA projection matrix. -/
theorem pca_exists_leftSingularVectors_optimal {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : unitaryGroup (Fin m) ℝ) (W : unitaryGroup (Fin n) ℝ) (σ : Fin (min m n) → ℝ),
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      X * centeringProj (Fin n) =
        (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.rectDiagMatrix (𝕜 := ℝ) σ *
          (W : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
      ((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd))ᵀ *
        ((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd)) = 1 ∧
      matrixVarianceLoss
        (((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd))ᵀ * X) =
        (∑ r : Fin d, if h : r.1 < min m n then σ ⟨r.1, h⟩ ^ 2 else 0) ∧
      ∀ V' : Matrix (Fin m) (Fin d) ℝ, V'ᵀ * V' = 1 →
        matrixVarianceLoss (V'ᵀ * X) ≤
          matrixVarianceLoss
            (((U : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hd))ᵀ * X) := by
  obtain ⟨U, W, σ, hFull, -⟩ := Matrix.exists_unitary_full_svd (X * centeringProj (Fin n))
  obtain ⟨hσ_nn, hσ_anti, hSVD⟩ := (Matrix.isUnitaryFullSVD_iff).mp hFull
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hSVD
  obtain ⟨hVV, hval, hopt⟩ := pca_leftSingularVectors_optimal hd X hσ_nn hσ_anti hSVD
  exact ⟨U, W, σ, hσ_nn, hσ_anti, hSVD, hVV, hval, hopt⟩

/-! #### 4.2 Locality Preserving Projections (LPP) -/

/-- When every row sum of `W` is strictly positive, the whitened generalized eigen-equation
`X̂ (I_n - Ŵ) X̂ᵀ u = λ X̂ X̂ᵀ u` is equivalent to `X L Xᵀ u = λ X D Xᵀ u`. -/
theorem lpp_whitened_genEigen_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    (u : Fin m → ℝ) (lam : ℝ) :
    (whitenedDataMatrix X W * (1 - normalizedWeightMatrix W) * (whitenedDataMatrix X W)ᵀ) *ᵥ u =
        lam • ((whitenedDataMatrix X W * (whitenedDataMatrix X W)ᵀ) *ᵥ u) ↔
      (X * graphLaplacian W * Xᵀ) *ᵥ u = lam • ((X * degreeMatrix W * Xᵀ) *ᵥ u) := by
  rw [whitenedDataMatrix_one_sub_normalizedWeight_mul_transpose_of_pos X hpos,
    whitenedDataMatrix_mul_transpose_of_nonneg X (fun i ↦ (hpos i).le)]

/-- **LPP lower bound.** For symmetric `W`, positive-definite `X D Xᵀ`, `d ≤ m`, and any `V`
satisfying `(Vᵀ X) D (Vᵀ X)ᵀ = I_d`, the locality loss `ϕ₁(Vᵀ X)` is at least the sum of the `d`
smallest generalized eigenvalues of `(X L Xᵀ, X D Xᵀ)`. -/
theorem lpp_localityLoss_ge_sum_genEigenvaluesInc {m n d : ℕ} (hd : d ≤ m)
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hPD : (X * degreeMatrix W * Xᵀ).PosDef) {V : Matrix (Fin m) (Fin d) ℝ}
    (hV : (Vᵀ * X) * degreeMatrix W * (Vᵀ * X)ᵀ = 1) :
    ∑ r : Fin d,
        (PaperLib.Matrix.IsHermitian.invSqrtMul
          (isHermitian_mul_graphLaplacian_mul_transpose X hW)
          (B := X * degreeMatrix W * Xᵀ)).eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) ≤
      matrixLocalityLoss W (Vᵀ * X) := by
  have hVB : Vᵀ * (X * degreeMatrix W * Xᵀ) * V = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hV
  have htr : matrixLocalityLoss W (Vᵀ * X) = (Vᵀ * (X * graphLaplacian W * Xᵀ) * V).trace := by
    rw [matrixLocalityLoss_eq_trace hW]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]
  exact Matrix.sum_genEigenvaluesInc_le_trace_transpose_mul
    (hd.trans_eq (Fintype.card_fin m).symm)
    (isHermitian_mul_graphLaplacian_mul_transpose X hW) hPD hVB

/-- **LPP whitened generalized eigenvector attainment.** When `W` is symmetric with positive row
sums, `X D Xᵀ` is positive definite, and `d ≤ m`, there exists `V ∈ ℝ^{m × d}` satisfying
`(Vᵀ X) D (Vᵀ X)ᵀ = I_d` whose columns solve `X̂ (I_n - Ŵ) X̂ᵀ u_r = λ_r X̂ X̂ᵀ u_r` for the `d`
smallest generalized eigenvalues and attain the minimum locality loss `ϕ₁(Vᵀ X)`. -/
theorem lpp_exists_whitenedGenEigen_localityLoss_eq {m n d : ℕ} (hd : d ≤ m)
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) (hPD : (X * degreeMatrix W * Xᵀ).PosDef) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ,
      (Vᵀ * X) * degreeMatrix W * (Vᵀ * X)ᵀ = 1 ∧
      (∀ r : Fin d,
        (whitenedDataMatrix X W * (1 - normalizedWeightMatrix W) *
            (whitenedDataMatrix X W)ᵀ) *ᵥ (fun i ↦ V i r) =
          (PaperLib.Matrix.IsHermitian.invSqrtMul
            (isHermitian_mul_graphLaplacian_mul_transpose X hW)
            (B := X * degreeMatrix W * Xᵀ)).eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) •
            ((whitenedDataMatrix X W * (whitenedDataMatrix X W)ᵀ) *ᵥ (fun i ↦ V i r))) ∧
      matrixLocalityLoss W (Vᵀ * X) =
        ∑ r : Fin d,
          (PaperLib.Matrix.IsHermitian.invSqrtMul
            (isHermitian_mul_graphLaplacian_mul_transpose X hW)
            (B := X * degreeMatrix W * Xᵀ)).eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) := by
  obtain ⟨V, hVB, heig, htr⟩ :=
    Matrix.exists_genOrthonormalCols_trace_eq_sum_genEigenvaluesInc
      (hd.trans_eq (Fintype.card_fin m).symm)
      (isHermitian_mul_graphLaplacian_mul_transpose X hW) hPD
  refine ⟨V, ?_, fun r ↦ ?_, ?_⟩
  · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hVB
  · exact (lpp_whitened_genEigen_iff X hpos _ _).mpr (heig r)
  · rw [matrixLocalityLoss_eq_trace hW, ← htr]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! #### 4.3 Orthogonal Locality Preserving Projections (OLPP) -/

/-- **OLPP lower bound.** For symmetric `W`, `d ≤ m`, and column-orthonormal `V` (`Vᵀ V = I_d`),
the locality loss `ϕ₁(Vᵀ X)` is at least the sum of the `d` smallest eigenvalues of `X L Xᵀ`. -/
theorem olpp_localityLoss_ge_sum_eigenvaluesInc {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {V : Matrix (Fin m) (Fin d) ℝ} (hV : Vᵀ * V = 1) :
    ∑ r : Fin d,
        (isHermitian_mul_graphLaplacian_mul_transpose X hW).eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) ≤
      matrixLocalityLoss W (Vᵀ * X) := by
  have htr : matrixLocalityLoss W (Vᵀ * X) = (Vᵀ * (X * graphLaplacian W * Xᵀ) * V).trace := by
    rw [matrixLocalityLoss_eq_trace hW]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]
  exact Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_transpose_mul
    (hd.trans_eq (Fintype.card_fin m).symm)
    (isHermitian_mul_graphLaplacian_mul_transpose X hW) hV

/-- **OLPP eigenvector attainment.** For symmetric `W` and `d ≤ m`, the `d` smallest orthonormal
eigenvectors of `X L Xᵀ` form `V ∈ ℝ^{m × d}` with `Vᵀ V = I_d` attaining the minimum locality
loss `ϕ₁(Vᵀ X)`. -/
theorem olpp_exists_orthonormal_localityLoss_eq_sum_eigenvaluesInc {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ, Vᵀ * V = 1 ∧
      (∀ r : Fin d, (X * graphLaplacian W * Xᵀ) *ᵥ (fun i ↦ V i r) =
        (isHermitian_mul_graphLaplacian_mul_transpose X hW).eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) • (fun i ↦ V i r)) ∧
      matrixLocalityLoss W (Vᵀ * X) =
        ∑ r : Fin d,
          (isHermitian_mul_graphLaplacian_mul_transpose X hW).eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) := by
  obtain ⟨V, hV, heig, htr⟩ :=
    Matrix.IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc
      (hd.trans_eq (Fintype.card_fin m).symm)
      (isHermitian_mul_graphLaplacian_mul_transpose X hW)
  refine ⟨V, hV, heig, ?_⟩
  rw [matrixLocalityLoss_eq_trace hW, ← htr]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! #### 4.4 Orthogonal Neighborhood Preserving Projections (ONPP) -/

/-- **ONPP lower bound.** For any weight matrix `W`, `d ≤ m`, and column-orthonormal `V`
(`Vᵀ V = I_d`), the reconstruction loss `ϕ₂(Vᵀ X)` is at least the sum of the `d` smallest
eigenvalues of `X M Xᵀ`. -/
theorem onpp_reconstructionLoss_ge_sum_eigenvaluesInc {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {V : Matrix (Fin m) (Fin d) ℝ} (hV : Vᵀ * V = 1) :
    ∑ r : Fin d,
        (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) ≤
      matrixReconstructionLoss W (Vᵀ * X) := by
  have htr : matrixReconstructionLoss W (Vᵀ * X) = (Vᵀ * (X * lleMatrix W * Xᵀ) * V).trace := by
    rw [matrixReconstructionLoss_eq_trace]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]
  exact Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_transpose_mul
    (hd.trans_eq (Fintype.card_fin m).symm)
    (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian hV

/-- **ONPP eigenvector attainment.** For any `W` and `d ≤ m`, the `d` smallest orthonormal
eigenvectors of `X M Xᵀ` form `V ∈ ℝ^{m × d}` with `Vᵀ V = I_d` attaining the minimum
reconstruction loss `ϕ₂(Vᵀ X)`. -/
theorem onpp_exists_orthonormal_reconstructionLoss_eq_sum_eigenvaluesInc {m n d : ℕ} (hd : d ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ, Vᵀ * V = 1 ∧
      (∀ r : Fin d, (X * lleMatrix W * Xᵀ) *ᵥ (fun i ↦ V i r) =
        (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) • (fun i ↦ V i r)) ∧
      matrixReconstructionLoss W (Vᵀ * X) =
        ∑ r : Fin d,
          (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian.eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) := by
  obtain ⟨V, hV, heig, htr⟩ :=
    Matrix.IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc
      (hd.trans_eq (Fintype.card_fin m).symm)
      (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian
  refine ⟨V, hV, heig, ?_⟩
  rw [matrixReconstructionLoss_eq_trace, ← htr]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! #### 4.5 Neighborhood Preserving Projections (NPP) -/

/-- **NPP lower bound.** When `X Xᵀ` is positive definite and `d ≤ m`, every `V ∈ ℝ^{m × d}`
satisfying `(Vᵀ X)(Vᵀ X)ᵀ = I_d` has reconstruction loss `ϕ₂(Vᵀ X)` at least the sum of the `d`
smallest generalized eigenvalues of `(X M Xᵀ, X Xᵀ)`. -/
theorem npp_reconstructionLoss_ge_sum_genEigenvaluesInc {m n d : ℕ} (hd : d ≤ m)
    {X : Matrix (Fin m) (Fin n) ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (hXX : (X * Xᵀ).PosDef)
    {V : Matrix (Fin m) (Fin d) ℝ} (hV : (Vᵀ * X) * (Vᵀ * X)ᵀ = 1) :
    ∑ r : Fin d,
        (PaperLib.Matrix.IsHermitian.invSqrtMul
          (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian
          (B := X * Xᵀ)).eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) ≤
      matrixReconstructionLoss W (Vᵀ * X) := by
  have hVB : Vᵀ * (X * Xᵀ) * V = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hV
  have htr : matrixReconstructionLoss W (Vᵀ * X) = (Vᵀ * (X * lleMatrix W * Xᵀ) * V).trace := by
    rw [matrixReconstructionLoss_eq_trace]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]
  exact Matrix.sum_genEigenvaluesInc_le_trace_transpose_mul
    (hd.trans_eq (Fintype.card_fin m).symm)
    (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian hXX hVB

/-- **NPP generalized eigenvector attainment.** When `X Xᵀ` is positive definite and `d ≤ m`,
there exists `V ∈ ℝ^{m × d}` satisfying `(Vᵀ X)(Vᵀ X)ᵀ = I_d` whose columns solve
`X M Xᵀ u_r = λ_r X Xᵀ u_r` for the `d` smallest generalized eigenvalues and attain the minimum
reconstruction loss `ϕ₂(Vᵀ X)`. -/
theorem npp_exists_genEigen_reconstructionLoss_eq_sum_genEigenvaluesInc {m n d : ℕ} (hd : d ≤ m)
    {X : Matrix (Fin m) (Fin n) ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (hXX : (X * Xᵀ).PosDef) :
    ∃ V : Matrix (Fin m) (Fin d) ℝ,
      (Vᵀ * X) * (Vᵀ * X)ᵀ = 1 ∧
      (∀ r : Fin d, (X * lleMatrix W * Xᵀ) *ᵥ (fun i ↦ V i r) =
        (PaperLib.Matrix.IsHermitian.invSqrtMul
          (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian
          (B := X * Xᵀ)).eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) • ((X * Xᵀ) *ᵥ (fun i ↦ V i r))) ∧
      matrixReconstructionLoss W (Vᵀ * X) =
        ∑ r : Fin d,
          (PaperLib.Matrix.IsHermitian.invSqrtMul
            (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian
            (B := X * Xᵀ)).eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin m).symm) r) := by
  obtain ⟨V, hVB, heig, htr⟩ :=
    Matrix.exists_genOrthonormalCols_trace_eq_sum_genEigenvaluesInc
      (hd.trans_eq (Fintype.card_fin m).symm)
      (posSemidef_mul_lleMatrix_mul_transpose X W).isHermitian hXX
  refine ⟨V, ?_, heig, ?_⟩
  · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hVB
  · rw [matrixReconstructionLoss_eq_trace, ← htr]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! #### 4.6 Locally Linear Embedding (LLE) -/

/-- **LLE unconstrained lower bound.** For `d ≤ n` and any row-orthonormal `Y ∈ ℝ^{d × n}`
(`Y Yᵀ = I_d`), the reconstruction loss `ϕ₂(Y)` is at least the sum of the `d` smallest
eigenvalues of `M = (I_n - Wᵀ)(I_n - W)`. -/
theorem lle_reconstructionLoss_ge_sum_eigenvaluesInc {n d : ℕ} (hd : d ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) {Y : Matrix (Fin d) (Fin n) ℝ} (hY : Y * Yᵀ = 1) :
    ∑ r : Fin d, (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
        (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) ≤
      matrixReconstructionLoss W Y := by
  rw [matrixReconstructionLoss_eq_trace]
  exact Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_mul_transpose
    (hd.trans_eq (Fintype.card_fin n).symm) (posSemidef_lleMatrix W).isHermitian hY

/-- **LLE unconstrained attainment.** For `d ≤ n`, there exists row-orthonormal `Y ∈ ℝ^{d × n}`
whose rows are eigenvectors for the `d` smallest eigenvalues of `M` attaining the minimum of
`ϕ₂(Y)`. -/
theorem lle_exists_rowOrthonormal_reconstructionLoss_eq_sum_eigenvaluesInc {n d : ℕ} (hd : d ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Y : Matrix (Fin d) (Fin n) ℝ, Y * Yᵀ = 1 ∧
      (∀ r : Fin d, lleMatrix W *ᵥ Y r =
        (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) • Y r) ∧
      matrixReconstructionLoss W Y =
        ∑ r : Fin d, (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) := by
  obtain ⟨Y, hY, heig, htr⟩ :=
    Matrix.IsHermitian.exists_rowOrthonormal_trace_eq_sum_eigenvaluesInc
      (hd.trans_eq (Fintype.card_fin n).symm) (posSemidef_lleMatrix W).isHermitian
  exact ⟨Y, hY, heig, by rw [matrixReconstructionLoss_eq_trace, htr]⟩

/-- **LLE zero-mean deflated lower bound.** When `W 𝟏 = 𝟏` and `d + 1 ≤ n`, every zero-mean
row-orthonormal embedding `Y` (`Y Yᵀ = I_d` and `Y 𝟏 = 0`) satisfies `ϕ₂(Y) ≥ ∑_{r=1}^d λ_r(M)`,
skipping the trivial zero eigenvalue `λ_0(M) = 0`. -/
theorem lle_deflated_reconstructionLoss_ge_sum_eigenvaluesInc_succ {n d : ℕ} (hd : d + 1 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W *ᵥ onesVec n = onesVec n)
    {Y : Matrix (Fin d) (Fin n) ℝ} (hY : Y * Yᵀ = 1) (hY0 : Y *ᵥ onesVec n = 0) :
    ∑ r : Fin d, (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
        ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ ≤
      matrixReconstructionLoss W Y := by
  rw [matrixReconstructionLoss_eq_trace]
  exact Matrix.sum_eigenvaluesInc_succ_le_trace_of_mulVec_eq_zero
    (hd.trans_eq (Fintype.card_fin n).symm) (posSemidef_lleMatrix W)
    (onesVec_ne_zero (by omega)) (lleMatrix_mulVec_onesVec_of_rowSum_one hW) hY hY0

/-- **LLE zero-mean deflated attainment.** When `W 𝟏 = 𝟏` and `d + 1 ≤ n`, taking the second
through `(d + 1)`-th orthonormal eigenvectors of `M` yields `Y ∈ ℝ^{d × n}` with `Y Yᵀ = I_d` and
`Y 𝟏 = 0` attaining the deflated minimum `∑_{r=1}^d λ_r(M)`. -/
theorem lle_deflated_exists_reconstructionLoss_eq
    {n d : ℕ} (hd : d + 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W *ᵥ onesVec n = onesVec n) :
    ∃ Y : Matrix (Fin d) (Fin n) ℝ, Y * Yᵀ = 1 ∧ Y *ᵥ onesVec n = 0 ∧
      (∀ r : Fin d, lleMatrix W *ᵥ Y r =
        (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ • Y r) ∧
      matrixReconstructionLoss W Y =
        ∑ r : Fin d, (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ := by
  obtain ⟨Y, hY, hY0, heig, htr⟩ :=
    Matrix.exists_orth_rowOrthonormal_trace_eq_sum_eigenvaluesInc_succ
      (hd.trans_eq (Fintype.card_fin n).symm) (posSemidef_lleMatrix W)
      (onesVec_ne_zero (by omega)) (lleMatrix_mulVec_onesVec_of_rowSum_one hW)
  exact ⟨Y, hY, hY0, heig, by rw [matrixReconstructionLoss_eq_trace, htr]⟩

/-! #### 4.7 Laplacian Eigenmap (LE) -/

private lemma sqrtDegree_onesVec_ne_zero {n : ℕ} (hn : 0 < n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    sqrtDegreeMatrix W *ᵥ onesVec n ≠ 0 := by
  intro hu0
  have hones : onesVec n = 0 := by
    calc onesVec n = (invSqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ onesVec n := by
          rw [invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos, Matrix.one_mulVec]
      _ = invSqrtDegreeMatrix W *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) := by
          rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hu0, Matrix.mulVec_zero]
  exact onesVec_ne_zero hn hones

private lemma unwhiten_row_genEigen {d n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) {Ŷ : Matrix (Fin d) (Fin n) ℝ}
    {lam : ℝ} {r : Fin d} (heig : normalizedLaplacian W *ᵥ Ŷ r = lam • Ŷ r) :
    graphLaplacian W *ᵥ ((Ŷ * invSqrtDegreeMatrix W) r) =
      lam • (degreeMatrix W *ᵥ ((Ŷ * invSqrtDegreeMatrix W) r)) := by
  have hrow : (Ŷ * invSqrtDegreeMatrix W) r = invSqrtDegreeMatrix W *ᵥ Ŷ r := by
    ext i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(isSymm_invSqrtDegreeMatrix W).apply i j, mul_comm]
  rw [hrow]
  have hmul := congrArg (sqrtDegreeMatrix W *ᵥ ·) heig
  have hlhs : sqrtDegreeMatrix W *ᵥ (normalizedLaplacian W *ᵥ Ŷ r) =
      graphLaplacian W *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ r) := by
    rw [normalizedLaplacian_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos hpos, Matrix.one_mul]
  have hrhs : sqrtDegreeMatrix W *ᵥ (lam • Ŷ r) =
      lam • (degreeMatrix W *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ r)) := by
    have hŶ : Ŷ r = (sqrtDegreeMatrix W * invSqrtDegreeMatrix W) *ᵥ Ŷ r := by
      rw [sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos hpos, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul]
    congr 1
    calc sqrtDegreeMatrix W *ᵥ Ŷ r
        = sqrtDegreeMatrix W *ᵥ ((sqrtDegreeMatrix W * invSqrtDegreeMatrix W) *ᵥ Ŷ r) := by
          rw [← hŶ]
      _ = (sqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ r) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = degreeMatrix W *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ r) := by
          rw [sqrtDegreeMatrix_mul_self_of_nonneg fun i ↦ (hpos i).le]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Laplacian Eigenmap unconstrained lower bound.** For symmetric nonnegative `W` with positive
row sums, `d ≤ n`, and any `Y ∈ ℝ^{d × n}` satisfying `Y D Yᵀ = I_d`, the locality loss `ϕ₁(Y)` is
at least the sum of the `d` smallest eigenvalues of `L_n = D^{-1/2} L D^{-1/2}`. -/
theorem laplacianEigenmap_localityLoss_ge_sum_eigenvaluesInc {n d : ℕ} (hd : d ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (hnn : ∀ i j : Fin n, 0 ≤ W i j)
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) {Y : Matrix (Fin d) (Fin n) ℝ}
    (hY : Y * degreeMatrix W * Yᵀ = 1) :
    ∑ r : Fin d, (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
        (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) ≤
      matrixLocalityLoss W Y := by
  have hŶ : whitenedEmbeddingMatrix Y W * (whitenedEmbeddingMatrix Y W)ᵀ = 1 := by
    rw [whitenedEmbeddingMatrix_mul_transpose_of_nonneg Y fun i ↦ (hpos i).le, hY]
  rw [matrixLocalityLoss_eq_trace hW,
    ← whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos Y hpos]
  exact Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_mul_transpose
    (hd.trans_eq (Fintype.card_fin n).symm)
    (posSemidef_normalizedLaplacian hW hnn).isHermitian hŶ

/-- **Laplacian Eigenmap unconstrained attainment.** For symmetric nonnegative `W` with positive
row sums and `d ≤ n`, there exists `Y ∈ ℝ^{d × n}` satisfying `Y D Yᵀ = I_d` whose rows solve the
generalized eigenvalue problem `L y_r = λ_r D y_r` for the `d` smallest eigenvalues of `L_n` and
attain the minimum locality loss `ϕ₁(Y)`. -/
theorem laplacianEigenmap_exists_genEigen_localityLoss_eq {n d : ℕ}
    (hd : d ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (hnn : ∀ i j : Fin n, 0 ≤ W i j)
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    ∃ Y : Matrix (Fin d) (Fin n) ℝ, Y * degreeMatrix W * Yᵀ = 1 ∧
      (∀ r : Fin d, graphLaplacian W *ᵥ Y r =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) • (degreeMatrix W *ᵥ Y r)) ∧
      matrixLocalityLoss W Y =
        ∑ r : Fin d, (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) := by
  obtain ⟨Ŷ, hŶ, heig, htr⟩ :=
    Matrix.IsHermitian.exists_rowOrthonormal_trace_eq_sum_eigenvaluesInc
      (hd.trans_eq (Fintype.card_fin n).symm)
      (posSemidef_normalizedLaplacian hW hnn).isHermitian
  let Y : Matrix (Fin d) (Fin n) ℝ := Ŷ * invSqrtDegreeMatrix W
  have hY_whiten : whitenedEmbeddingMatrix Y W = Ŷ := by
    rw [whitenedEmbeddingMatrix_def, Matrix.mul_assoc,
      invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos, Matrix.mul_one]
  refine ⟨Y, ?_, fun r ↦ unwhiten_row_genEigen hpos (heig r), ?_⟩
  · rw [← whitenedEmbeddingMatrix_mul_transpose_of_nonneg Y fun i ↦ (hpos i).le, hY_whiten, hŶ]
  · rw [matrixLocalityLoss_eq_trace hW,
      ← whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos Y hpos, hY_whiten, htr]

/-- **Laplacian Eigenmap degree-deflated lower bound.** For symmetric nonnegative `W` with
positive row sums and `d + 1 ≤ n`, every `Y ∈ ℝ^{d × n}` satisfying `Y D Yᵀ = I_d` and
`Y (D 𝟏) = 0` has `ϕ₁(Y) ≥ ∑_{r=1}^d λ_r(L_n)`, skipping the trivial zero eigenvalue
`λ_0(L_n) = 0`. -/
theorem laplacianEigenmap_deflated_localityLoss_ge_sum_eigenvaluesInc_succ {n d : ℕ}
    (hd : d + 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    {Y : Matrix (Fin d) (Fin n) ℝ} (hY : Y * degreeMatrix W * Yᵀ = 1)
    (hYd : Y *ᵥ (degreeMatrix W *ᵥ onesVec n) = 0) :
    ∑ r : Fin d, (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
        ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ ≤
      matrixLocalityLoss W Y := by
  have hŶ : whitenedEmbeddingMatrix Y W * (whitenedEmbeddingMatrix Y W)ᵀ = 1 := by
    rw [whitenedEmbeddingMatrix_mul_transpose_of_nonneg Y fun i ↦ (hpos i).le, hY]
  have hŶu : whitenedEmbeddingMatrix Y W *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) = 0 := by
    calc whitenedEmbeddingMatrix Y W *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n)
        = Y *ᵥ ((sqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ onesVec n) := by
          simp only [whitenedEmbeddingMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Y *ᵥ (degreeMatrix W *ᵥ onesVec n) := by
          rw [sqrtDegreeMatrix_mul_self_of_nonneg fun i ↦ (hpos i).le]
      _ = 0 := hYd
  rw [matrixLocalityLoss_eq_trace hW,
    ← whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos Y hpos]
  exact Matrix.sum_eigenvaluesInc_succ_le_trace_of_mulVec_eq_zero
    (hd.trans_eq (Fintype.card_fin n).symm)
    (posSemidef_normalizedLaplacian hW hnn) (sqrtDegree_onesVec_ne_zero (by omega) hpos)
    (normalizedLaplacian_mulVec_sqrtDegree_onesVec hpos) hŶ hŶu

/-- **Laplacian Eigenmap degree-deflated attainment.** For symmetric nonnegative `W` with positive
row sums and `d + 1 ≤ n`, there exists `Y ∈ ℝ^{d × n}` satisfying `Y D Yᵀ = I_d` and
`Y (D 𝟏) = 0` whose rows solve `L y_r = λ_{r+1}(L_n) D y_r` for `r = 0, …, d - 1` and attain the
deflated minimum `∑_{r=1}^d λ_r(L_n)`. -/
theorem laplacianEigenmap_deflated_exists_genEigen_localityLoss_eq
    {n d : ℕ} (hd : d + 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    ∃ Y : Matrix (Fin d) (Fin n) ℝ, Y * degreeMatrix W * Yᵀ = 1 ∧
      Y *ᵥ (degreeMatrix W *ᵥ onesVec n) = 0 ∧
      (∀ r : Fin d, graphLaplacian W *ᵥ Y r =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ • (degreeMatrix W *ᵥ Y r)) ∧
      matrixLocalityLoss W Y =
        ∑ r : Fin d, (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ := by
  obtain ⟨Ŷ, hŶ, hŶu, heig, htr⟩ :=
    Matrix.exists_orth_rowOrthonormal_trace_eq_sum_eigenvaluesInc_succ
      (hd.trans_eq (Fintype.card_fin n).symm)
      (posSemidef_normalizedLaplacian hW hnn) (sqrtDegree_onesVec_ne_zero (by omega) hpos)
      (normalizedLaplacian_mulVec_sqrtDegree_onesVec hpos)
  let Y : Matrix (Fin d) (Fin n) ℝ := Ŷ * invSqrtDegreeMatrix W
  have hY_whiten : whitenedEmbeddingMatrix Y W = Ŷ := by
    rw [whitenedEmbeddingMatrix_def, Matrix.mul_assoc,
      invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos, Matrix.mul_one]
  refine ⟨Y, ?_, ?_, fun r ↦ unwhiten_row_genEigen hpos (heig r), ?_⟩
  · rw [← whitenedEmbeddingMatrix_mul_transpose_of_nonneg Y fun i ↦ (hpos i).le, hY_whiten, hŶ]
  · calc Y *ᵥ (degreeMatrix W *ᵥ onesVec n)
        = (Ŷ * invSqrtDegreeMatrix W) *ᵥ
            ((sqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ onesVec n) := by
          rw [sqrtDegreeMatrix_mul_self_of_nonneg fun i ↦ (hpos i).le]
      _ = Ŷ *ᵥ ((invSqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ
            (sqrtDegreeMatrix W *ᵥ onesVec n)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Ŷ *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) := by
          rw [invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos, Matrix.one_mulVec]
      _ = 0 := hŶu
  · rw [matrixLocalityLoss_eq_trace hW,
      ← whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos Y hpos, hY_whiten, htr]

end LinearAndNonlinearMethods

end Papers.arxiv_2403_18171
