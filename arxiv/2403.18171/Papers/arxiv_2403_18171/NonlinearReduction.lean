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

public import Papers.arxiv_2403_18171.MatrixReduction
public import Papers.arxiv_2403_18171.TraceOptimization

/-!
# Higher-Order Nonlinear Dimension Reduction via Einstein Product

This module formalizes the nonlinear tensor dimension reduction methods via the Einstein product
together with their spectral trace reductions, local reconstruction weight solvers, out-of-sample
extensions, and matrix-order errata counterexamples from `arXiv:2403.18171v3` under standard Lean
axioms. All embedding results are stated for an arbitrary output dimension profile
`J : Fin l → ℕ`, covering both vector-slice embeddings (`singleDim d`) and higher-order reshaped
tensor embeddings.

## Main declarations

* `Papers.arxiv_2403_18171.olppObjective_eq_matrixLocalityLoss`,
  `Papers.arxiv_2403_18171.olppObjective_eq_trace_unfoldSliceMatrix`,
  `Papers.arxiv_2403_18171.olppObjective_eq_trace_lastModeProd`,
  `Papers.arxiv_2403_18171.lastModeProd_sqrtDegree_invSqrtDegree`,
  `Papers.arxiv_2403_18171.lastModeProd_invSqrtDegree_sqrtDegree`,
  `Papers.arxiv_2403_18171.degreeConstraint_iff_whitened_unitary`,
  `Papers.arxiv_2403_18171.olppObjective_eq_trace_normalizedLaplacian`: Einstein-tensor trace
  identities and degree-whitening equivalences for higher-order Laplacian Eigenmaps.
* `Papers.arxiv_2403_18171.leEinstein_olppObjective_ge_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.leEinstein_unwhiten_optimal`,
  `Papers.arxiv_2403_18171.leEinstein_exists_olppObjective_eq_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.sum_degree_smul_frontalSlice_eq_zero_iff`,
  `Papers.arxiv_2403_18171.leEinstein_deflated_olppObjective_ge_sum_eigenvaluesInc_succ`,
  `Papers.arxiv_2403_18171.leEinstein_deflated_exists_olppObjective_eq_sum_eigenvaluesInc_succ`:
  global optimality and unwhitened eigenvector attainment for unconstrained and degree-deflated
  Laplacian Eigenmap embeddings.
* `Papers.arxiv_2403_18171.leOutOfSampleVec`,
  `Papers.arxiv_2403_18171.leOutOfSampleTensor`,
  `Papers.arxiv_2403_18171.leOutOfSampleVec_training_consistency`,
  `Papers.arxiv_2403_18171.leOutOfSampleTensor_training_consistency`: Nyström eigenfunction
  out-of-sample projection and exact training-point consistency.
* `Papers.arxiv_2403_18171.localGramMatrix`,
  `Papers.arxiv_2403_18171.isSymm_localGramMatrix`,
  `Papers.arxiv_2403_18171.posSemidef_localGramMatrix`,
  `Papers.arxiv_2403_18171.localReconstruction_eq_quadForm`,
  `Papers.arxiv_2403_18171.sparseLleWeightMatrix`,
  `Papers.arxiv_2403_18171.sparseLleWeightMatrix_mulVec_onesVec`,
  `Papers.arxiv_2403_18171.onppObjective_sparseLleWeightMatrix`,
  `Papers.arxiv_2403_18171.lleLocalWeights`,
  `Papers.arxiv_2403_18171.lleLocalWeights_kkt_iff`,
  `Papers.arxiv_2403_18171.lleLocalWeights_reconstruction_le`,
  `Papers.arxiv_2403_18171.lleLocalWeights_reconstruction_eq_iff`,
  `Papers.arxiv_2403_18171.posDef_localGramMatrix_add_smul_one`,
  `Papers.arxiv_2403_18171.lleRegLocalWeights_reconstruction_le`,
  `Papers.arxiv_2403_18171.lleRegLocalWeights_reconstruction_eq_iff`: local Gramian matrices,
  sparse neighborhood decomposition, closed-form KKT reconstruction weights, and Tikhonov
  regularization.
* `Papers.arxiv_2403_18171.sum_frontalSlice_eq_zero_iff_mulVec_onesVec`,
  `Papers.arxiv_2403_18171.lleEinstein_deflated_onppObjective_ge_sum_eigenvaluesInc_succ`,
  `Papers.arxiv_2403_18171.lleEinstein_deflated_exists_onppObjective_eq_sum_eigenvaluesInc_succ`,
  `Papers.arxiv_2403_18171.lle_displayed_matrix_counterexample`: zero-mean deflated LLE
  embedding optimization via `lleMatrix W = (I_n - Wᵀ)(I_n - W)` and concrete counterexample to
  the transposed product `(I_n - W)(I_n - Wᵀ)`.
* `Papers.arxiv_2403_18171.lleOutOfSampleEmbedding`,
  `Papers.arxiv_2403_18171.not_posDef_localGramMatrix_of_affine_combination`,
  `Papers.arxiv_2403_18171.lleOutOfSampleEmbedding_orthogonal_affine_reproduction`,
  `Papers.arxiv_2403_18171.lleReconstruction_affine_reproduction_of_zero_error`: LLE linear
  reconstruction out-of-sample extension, affine-hull rank-deficiency characterization, and exact
  affine reproduction.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2403.18171v3`), Section 4
nonlinear methods (lines 695--837):
* Subsection 4.5 (`Main.tex`, lines 696--726): Laplacian Eigenmap via Einstein product.
* Subsection 4.5.1 (`Main.tex`, lines 727--732): Nyström / eigenfunction out-of-sample extension.
* Subsection 4.6 (`Main.tex`, lines 749--806): Locally Linear Embedding via Einstein product.
* Subsection 4.6.3 (`Main.tex`, lines 808--821): LLE linear reconstruction out-of-sample
  extension.

## Formalization notes

See `Papers/arxiv_2403_18171/README.md` (`## Formalization Notes`) for details on the transposed
factor order in Section 4.6 (`Main.tex`, lines 793 and 803, ): for
non-symmetric row-stochastic LLE weight matrices `W` (`W 𝟏 = 𝟏`), unfolding
`‖Y ×_{M+1} (I_n - W)‖_F^2` via `Ψ(Y ×_{M+1} (I_n - W)) = Ψ(Y) (I_n - W)ᵀ` produces
`lleMatrix W = (I_n - Wᵀ)(I_n - W)`, whereas the displayed product `(I_n - W)(I_n - Wᵀ)` neither
annihilates `onesVec n` nor equals `onppObjective W Y` (`lle_displayed_matrix_counterexample`).
-/

public section

namespace Papers.arxiv_2403_18171

open Matrix EinsteinTensor

/-! ### 1. Laplacian Eigenmap via Einstein Product -/

private lemma frobeniusNorm_sq_eq_sum_colMajorEquiv_symm {l : ℕ} {J : Fin l → ℕ}
    (A : Tensor J ℝ) :
    frobeniusNorm A ^ 2 =
      ∑ p : Fin (∏ s, J s), A ((colMajorEquiv J).symm p) * A ((colMajorEquiv J).symm p) := by
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  exact (Equiv.sum_comp (colMajorEquiv J).symm fun idx ↦ A idx * A idx).symm

private lemma sum_smul_frontalSlice_eq_zero_iff_mulVec {l n : ℕ} {J : Fin l → ℕ}
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) (v : Fin n → ℝ) :
    (∑ i : Fin n, v i • frontalSlice Y i = 0) ↔ unfoldSliceMatrix ℝ J Y *ᵥ v = 0 := by
  constructor
  · intro hsum
    ext p
    have hp := congrFun hsum ((colMajorEquiv J).symm p)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
    simp only [Matrix.mulVec, dotProduct, unfoldSliceMatrix_apply, Pi.zero_apply]
    calc ∑ i : Fin n, frontalSlice Y i ((colMajorEquiv J).symm p) * v i
        = ∑ i : Fin n, v i * frontalSlice Y i ((colMajorEquiv J).symm p) :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = 0 := hp
  · intro hvec
    ext idx
    have hp := congrFun hvec (colMajorEquiv J idx)
    simp only [Matrix.mulVec, dotProduct, unfoldSliceMatrix_apply_colMajorEquiv,
      Pi.zero_apply] at hp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc ∑ i : Fin n, v i * frontalSlice Y i idx
        = ∑ i : Fin n, frontalSlice Y i idx * v i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = 0 := hp

/-- The higher-order locality objective `olppObjective W Y` coincides with the matrix locality
loss `matrixLocalityLoss W` of the unfolded slice matrix `unfoldSliceMatrix ℝ J Y`. -/
theorem olppObjective_eq_matrixLocalityLoss {l n : ℕ} {J : Fin l → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    olppObjective W Y = matrixLocalityLoss W (unfoldSliceMatrix ℝ J Y) := by
  rw [olppObjective_def, matrixLocalityLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [frobeniusNorm_sq_eq_sum_colMajorEquiv_symm, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [matrixColVec_ofLp, unfoldSliceMatrix_apply, Real.norm_eq_abs, sq]

/-- For symmetric `W`, `olppObjective W Y` equals `tr(Ψ(Y) L Ψ(Y)ᵀ)` where `L = graphLaplacian W`
and `Ψ(Y) = unfoldSliceMatrix ℝ J Y`. -/
theorem olppObjective_eq_trace_unfoldSliceMatrix {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    olppObjective W Y =
      (unfoldSliceMatrix ℝ J Y * graphLaplacian W * (unfoldSliceMatrix ℝ J Y)ᵀ).trace := by
  rw [olppObjective_eq_matrixLocalityLoss, matrixLocalityLoss_eq_trace hW]

/-- For symmetric `W`, the locality objective equals the Einstein-tensor trace
`trace (mul (lastModeProd Y (graphLaplacian W)) (transpose Y))`. -/
theorem olppObjective_eq_trace_lastModeProd {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    olppObjective W Y = trace (mul (lastModeProd Y (graphLaplacian W)) (transpose Y)) := by
  rw [olppObjective_eq_trace_unfoldSliceMatrix hW, trace_eq_matrix_trace,
    unfoldEquiv_mul_lastModeProd_transpose, (isSymm_graphLaplacian hW).eq]

/-- Unwhitening `Ŷ = lastModeProd Y (sqrtDegreeMatrix W)` by `invSqrtDegreeMatrix W` along the
sample mode recovers `Y` whenever all row sums of `W` are strictly positive. -/
theorem lastModeProd_sqrtDegree_invSqrtDegree {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    lastModeProd (lastModeProd Y (sqrtDegreeMatrix W)) (invSqrtDegreeMatrix W) = Y := by
  rw [lastModeProd_lastModeProd, invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos,
    lastModeProd_one]

/-- Whitening `lastModeProd Ŷ (invSqrtDegreeMatrix W)` by `sqrtDegreeMatrix W` along the sample
mode recovers `Ŷ` whenever all row sums of `W` are strictly positive. -/
theorem lastModeProd_invSqrtDegree_sqrtDegree {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    (Ŷ : Tensor (Fin.append J (singleDim n)) ℝ) :
    lastModeProd (lastModeProd Ŷ (invSqrtDegreeMatrix W)) (sqrtDegreeMatrix W) = Ŷ := by
  rw [lastModeProd_lastModeProd, sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos hpos,
    lastModeProd_one]

/-- When all row sums of `W` are nonnegative, the degree-weighted Einstein product
`mul (lastModeProd Y (degreeMatrix W)) (transpose Y)` equals the Gram product of the whitened
tensor `lastModeProd Y (sqrtDegreeMatrix W)`. -/
theorem mul_lastModeProd_degreeMatrix_transpose_eq_whitened {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, W i j)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    mul (lastModeProd Y (degreeMatrix W)) (transpose Y) =
      mul (lastModeProd Y (sqrtDegreeMatrix W))
        (transpose (lastModeProd Y (sqrtDegreeMatrix W))) := by
  apply (unfoldEquiv ℝ J J).injective
  rw [unfoldEquiv_mul_lastModeProd_transpose, (isSymm_degreeMatrix W).eq,
    unfoldEquiv_mul_transpose_slice, unfoldSliceMatrix_lastModeProd,
    (isSymm_sqrtDegreeMatrix W).eq, ← whitenedEmbeddingMatrix_def,
    whitenedEmbeddingMatrix_mul_transpose_of_nonneg _ hnn]

/-- Equivalence between the degree-weighted normalization constraint
`mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ` and row-unitarity of the whitened
embedding `lastModeProd Y (sqrtDegreeMatrix W)`. -/
theorem degreeConstraint_iff_whitened_unitary {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, W i j)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ ↔
      mul (lastModeProd Y (sqrtDegreeMatrix W))
        (transpose (lastModeProd Y (sqrtDegreeMatrix W))) = id J ℝ := by
  rw [mul_lastModeProd_degreeMatrix_transpose_eq_whitened hnn]

/-- Normalized-Laplacian trace representation of `olppObjective W Y` in terms of the whitened
tensor `Ŷ = lastModeProd Y (sqrtDegreeMatrix W)` for symmetric `W` with positive row sums. -/
theorem olppObjective_eq_trace_normalizedLaplacian {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    olppObjective W Y =
      trace (mul (lastModeProd (lastModeProd Y (sqrtDegreeMatrix W)) (normalizedLaplacian W))
        (transpose (lastModeProd Y (sqrtDegreeMatrix W)))) := by
  rw [olppObjective_eq_trace_unfoldSliceMatrix hW, trace_eq_matrix_trace,
    unfoldEquiv_mul_lastModeProd_transpose, (isSymm_normalizedLaplacian hW).eq,
    unfoldSliceMatrix_lastModeProd, (isSymm_sqrtDegreeMatrix W).eq, ← whitenedEmbeddingMatrix_def,
    whitenedEmbeddingMatrix_normalizedLaplacian_mul_transpose_of_pos _ hpos]

private lemma degreeConstraint_iff_unfoldSliceMatrix {l n : ℕ} {J : Fin l → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ ↔
      unfoldSliceMatrix ℝ J Y * degreeMatrix W * (unfoldSliceMatrix ℝ J Y)ᵀ = 1 := by
  rw [← (unfoldEquiv ℝ J J).injective.eq_iff, unfoldEquiv_mul_lastModeProd_transpose,
    (isSymm_degreeMatrix W).eq, unfoldEquiv_id]

private lemma unwhiten_row_genEigen_tensor {d n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) {Ŷ_mat : Matrix (Fin d) (Fin n) ℝ}
    {lam : ℝ} {r : Fin d} (heig : normalizedLaplacian W *ᵥ Ŷ_mat r = lam • Ŷ_mat r) :
    graphLaplacian W *ᵥ ((Ŷ_mat * invSqrtDegreeMatrix W) r) =
      lam • (degreeMatrix W *ᵥ ((Ŷ_mat * invSqrtDegreeMatrix W) r)) := by
  have hrow : (Ŷ_mat * invSqrtDegreeMatrix W) r = invSqrtDegreeMatrix W *ᵥ Ŷ_mat r := by
    ext i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(isSymm_invSqrtDegreeMatrix W).apply i j, mul_comm]
  rw [hrow]
  have hmul := congrArg (sqrtDegreeMatrix W *ᵥ ·) heig
  have hlhs : sqrtDegreeMatrix W *ᵥ (normalizedLaplacian W *ᵥ Ŷ_mat r) =
      graphLaplacian W *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ_mat r) := by
    rw [normalizedLaplacian_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos hpos, Matrix.one_mul]
  have hrhs : sqrtDegreeMatrix W *ᵥ (lam • Ŷ_mat r) =
      lam • (degreeMatrix W *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ_mat r)) := by
    have hŶ : Ŷ_mat r = (sqrtDegreeMatrix W * invSqrtDegreeMatrix W) *ᵥ Ŷ_mat r := by
      rw [sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos hpos, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul]
    congr 1
    calc sqrtDegreeMatrix W *ᵥ Ŷ_mat r
        = sqrtDegreeMatrix W *ᵥ ((sqrtDegreeMatrix W * invSqrtDegreeMatrix W) *ᵥ Ŷ_mat r) := by
          rw [← hŶ]
      _ = (sqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ_mat r) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = degreeMatrix W *ᵥ (invSqrtDegreeMatrix W *ᵥ Ŷ_mat r) := by
          rw [sqrtDegreeMatrix_mul_self_of_nonneg fun i ↦ (hpos i).le]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Higher-order Laplacian Eigenmap unconstrained lower bound.** For symmetric nonnegative `W`
with positive row sums and `(∏ s, J s) ≤ n`, every tensor `Y` satisfying
`mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ` has objective `olppObjective W Y`
at least the sum of the `∏ s, J s` smallest eigenvalues of `normalizedLaplacian W`. -/
theorem leEinstein_olppObjective_ge_sum_eigenvaluesInc {l n : ℕ} {J : Fin l → ℕ}
    (hd : (∏ s, J s) ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    {Y : Tensor (Fin.append J (singleDim n)) ℝ}
    (hY : mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ) :
    ∑ r : Fin (∏ s, J s),
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) ≤
      olppObjective W Y := by
  rw [olppObjective_eq_matrixLocalityLoss]
  exact laplacianEigenmap_localityLoss_ge_sum_eigenvaluesInc hd hW hnn hpos
    ((degreeConstraint_iff_unfoldSliceMatrix W Y).mp hY)

/-- **Higher-order Laplacian Eigenmap unwhitening optimality.** Given any row-orthonormal matrix
`Ŷ_mat` of eigenvectors of `normalizedLaplacian W` for its `∏ s, J s` smallest eigenvalues, the
reshaped and unwhitened tensor
`Y = lastModeProd ((unfoldSliceMatrix ℝ J).symm Ŷ_mat) (invSqrtDegreeMatrix W)` satisfies the
degree-normalization constraint, solves the row-wise generalized eigenvalue problem, and attains
the global minimum of `olppObjective W`. -/
theorem leEinstein_unwhiten_optimal {l n : ℕ} {J : Fin l → ℕ} (hd : (∏ s, J s) ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (hnn : ∀ i j : Fin n, 0 ≤ W i j)
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    {Ŷ_mat : Matrix (Fin (∏ s, J s)) (Fin n) ℝ} (hŶ : Ŷ_mat * Ŷ_matᵀ = 1)
    (heig : ∀ r : Fin (∏ s, J s), normalizedLaplacian W *ᵥ Ŷ_mat r =
      (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
        (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) • Ŷ_mat r) :
    let Y : Tensor (Fin.append J (singleDim n)) ℝ :=
      lastModeProd ((unfoldSliceMatrix ℝ J).symm Ŷ_mat) (invSqrtDegreeMatrix W)
    mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ ∧
      (∀ r : Fin (∏ s, J s), graphLaplacian W *ᵥ (unfoldSliceMatrix ℝ J Y r) =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) •
            (degreeMatrix W *ᵥ (unfoldSliceMatrix ℝ J Y r))) ∧
      olppObjective W Y =
        ∑ r : Fin (∏ s, J s),
          (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) := by
  intro Y
  have hY_whiten : lastModeProd Y (sqrtDegreeMatrix W) = (unfoldSliceMatrix ℝ J).symm Ŷ_mat :=
    lastModeProd_invSqrtDegree_sqrtDegree hpos _
  have hY_mat : unfoldSliceMatrix ℝ J Y = Ŷ_mat * invSqrtDegreeMatrix W := by
    rw [unfoldSliceMatrix_lastModeProd, LinearEquiv.apply_symm_apply,
      (isSymm_invSqrtDegreeMatrix W).eq]
  have htr : (Ŷ_mat * normalizedLaplacian W * Ŷ_matᵀ).trace =
      ∑ r : Fin (∏ s, J s),
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : (Ŷ_mat * normalizedLaplacian W * Ŷ_matᵀ) r r =
        Ŷ_mat r ⬝ᵥ (normalizedLaplacian W *ᵥ Ŷ_mat r) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hunit : Ŷ_mat r ⬝ᵥ Ŷ_mat r = 1 := by
      have h1 := congrFun (congrFun hŶ r) r
      simpa [Matrix.mul_apply, dotProduct] using h1
    rw [hmul, heig r, dotProduct_smul, hunit, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [degreeConstraint_iff_whitened_unitary (fun i ↦ (hpos i).le), hY_whiten,
      ← (unfoldEquiv ℝ J J).injective.eq_iff, unfoldEquiv_mul_transpose_slice,
      LinearEquiv.apply_symm_apply, unfoldEquiv_id, hŶ]
  · intro r
    rw [hY_mat]
    exact unwhiten_row_genEigen_tensor hpos (heig r)
  · rw [olppObjective_eq_trace_normalizedLaplacian hW hpos, hY_whiten, trace_eq_matrix_trace,
      unfoldEquiv_mul_lastModeProd_transpose, LinearEquiv.apply_symm_apply,
      (isSymm_normalizedLaplacian hW).eq, htr]

/-- **Higher-order Laplacian Eigenmap unconstrained attainment.** For symmetric nonnegative `W`
with positive row sums and `(∏ s, J s) ≤ n`, there exists a row-orthonormal eigenvector matrix
`Ŷ_mat` of `normalizedLaplacian W` whose reshaped unwhitening
`Y = lastModeProd ((unfoldSliceMatrix ℝ J).symm Ŷ_mat) (invSqrtDegreeMatrix W)` attains the global
minimum of `olppObjective W`. -/
theorem leEinstein_exists_olppObjective_eq_sum_eigenvaluesInc {l n : ℕ} (J : Fin l → ℕ)
    (hd : (∏ s, J s) ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    ∃ Ŷ_mat : Matrix (Fin (∏ s, J s)) (Fin n) ℝ,
      Ŷ_mat * Ŷ_matᵀ = 1 ∧
      (∀ r : Fin (∏ s, J s), normalizedLaplacian W *ᵥ Ŷ_mat r =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) • Ŷ_mat r) ∧
      let Y : Tensor (Fin.append J (singleDim n)) ℝ :=
        lastModeProd ((unfoldSliceMatrix ℝ J).symm Ŷ_mat) (invSqrtDegreeMatrix W)
      mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ ∧
      (∀ r : Fin (∏ s, J s), graphLaplacian W *ᵥ (unfoldSliceMatrix ℝ J Y r) =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) •
            (degreeMatrix W *ᵥ (unfoldSliceMatrix ℝ J Y r))) ∧
      olppObjective W Y =
        ∑ r : Fin (∏ s, J s),
          (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) := by
  obtain ⟨Ŷ_mat, hŶ, heig, _⟩ :=
    Matrix.IsHermitian.exists_rowOrthonormal_trace_eq_sum_eigenvaluesInc
      (hd.trans_eq (Fintype.card_fin n).symm)
      (posSemidef_normalizedLaplacian hW hnn).isHermitian
  exact ⟨Ŷ_mat, hŶ, heig, leEinstein_unwhiten_optimal hd hW hnn hpos hŶ heig⟩

/-- Matricization equivalence for the degree-weighted zero-sum deflation condition
`∑ i, (∑ j, W i j) • frontalSlice Y i = 0`. -/
theorem sum_degree_smul_frontalSlice_eq_zero_iff {l n : ℕ} {J : Fin l → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    (∑ i : Fin n, (∑ j : Fin n, W i j) • frontalSlice Y i = 0) ↔
      unfoldSliceMatrix ℝ J Y *ᵥ (degreeMatrix W *ᵥ onesVec n) = 0 := by
  have hdeg : degreeMatrix W *ᵥ onesVec n = fun i ↦ ∑ j : Fin n, W i j := by
    ext i
    rw [degreeMatrix_def, Matrix.mulVec_diagonal, onesVec_apply, mul_one]
  rw [hdeg]
  exact sum_smul_frontalSlice_eq_zero_iff_mulVec Y _

/-- **Higher-order Laplacian Eigenmap degree-deflated lower bound.** For symmetric nonnegative `W`
with positive row sums and `(∏ s, J s) + 1 ≤ n`, every tensor `Y` satisfying
`mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ` and
`∑ i, (∑ j, W i j) • frontalSlice Y i = 0` has `olppObjective W Y` at least the sum of the second
through `((∏ s, J s) + 1)`-st smallest eigenvalues of `normalizedLaplacian W`. -/
theorem leEinstein_deflated_olppObjective_ge_sum_eigenvaluesInc_succ {l n : ℕ} {J : Fin l → ℕ}
    (hd : (∏ s, J s) + 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j)
    {Y : Tensor (Fin.append J (singleDim n)) ℝ}
    (hY : mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ)
    (hYd : ∑ i : Fin n, (∑ j : Fin n, W i j) • frontalSlice Y i = 0) :
    ∑ r : Fin (∏ s, J s),
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ ≤
      olppObjective W Y := by
  rw [olppObjective_eq_matrixLocalityLoss]
  exact laplacianEigenmap_deflated_localityLoss_ge_sum_eigenvaluesInc_succ hd hW hnn hpos
    ((degreeConstraint_iff_unfoldSliceMatrix W Y).mp hY)
    ((sum_degree_smul_frontalSlice_eq_zero_iff W Y).mp hYd)

/-- **Higher-order Laplacian Eigenmap degree-deflated attainment.** For symmetric nonnegative `W`
with positive row sums and `(∏ s, J s) + 1 ≤ n`, taking `Ŷ_mat` from the second through
`((∏ s, J s) + 1)`-st orthonormal eigenvectors of `normalizedLaplacian W` orthogonal to
`sqrtDegreeMatrix W *ᵥ onesVec n` and unwhitening via
`Y = lastModeProd ((unfoldSliceMatrix ℝ J).symm Ŷ_mat) (invSqrtDegreeMatrix W)` attains the
degree-deflated global minimum of `olppObjective W`. -/
theorem leEinstein_deflated_exists_olppObjective_eq_sum_eigenvaluesInc_succ {l n : ℕ}
    (J : Fin l → ℕ) (hd : (∏ s, J s) + 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    ∃ Ŷ_mat : Matrix (Fin (∏ s, J s)) (Fin n) ℝ,
      Ŷ_mat * Ŷ_matᵀ = 1 ∧
      Ŷ_mat *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) = 0 ∧
      (∀ r : Fin (∏ s, J s), normalizedLaplacian W *ᵥ Ŷ_mat r =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ • Ŷ_mat r) ∧
      let Y : Tensor (Fin.append J (singleDim n)) ℝ :=
        lastModeProd ((unfoldSliceMatrix ℝ J).symm Ŷ_mat) (invSqrtDegreeMatrix W)
      mul (lastModeProd Y (degreeMatrix W)) (transpose Y) = id J ℝ ∧
      (∑ i : Fin n, (∑ j : Fin n, W i j) • frontalSlice Y i = 0) ∧
      (∀ r : Fin (∏ s, J s), graphLaplacian W *ᵥ (unfoldSliceMatrix ℝ J Y r) =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ •
            (degreeMatrix W *ᵥ (unfoldSliceMatrix ℝ J Y r))) ∧
      olppObjective W Y =
        ∑ r : Fin (∏ s, J s),
          (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
            ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ := by
  have hsqrt_ne : sqrtDegreeMatrix W *ᵥ onesVec n ≠ 0 := by
    intro hu0
    have hones : onesVec n = 0 := by
      calc onesVec n = (invSqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ onesVec n := by
            rw [invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos, Matrix.one_mulVec]
        _ = invSqrtDegreeMatrix W *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) := by
            rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu0, Matrix.mulVec_zero]
    exact onesVec_ne_zero (by omega) hones
  obtain ⟨Ŷ_mat, hŶ, hŶu, heig, htr⟩ :=
    Matrix.exists_orth_rowOrthonormal_trace_eq_sum_eigenvaluesInc_succ
      (hd.trans_eq (Fintype.card_fin n).symm)
      (posSemidef_normalizedLaplacian hW hnn) hsqrt_ne
      (normalizedLaplacian_mulVec_sqrtDegree_onesVec hpos)
  refine ⟨Ŷ_mat, hŶ, hŶu, heig, ?_⟩
  let Y : Tensor (Fin.append J (singleDim n)) ℝ :=
    lastModeProd ((unfoldSliceMatrix ℝ J).symm Ŷ_mat) (invSqrtDegreeMatrix W)
  have hY_whiten : lastModeProd Y (sqrtDegreeMatrix W) = (unfoldSliceMatrix ℝ J).symm Ŷ_mat :=
    lastModeProd_invSqrtDegree_sqrtDegree hpos _
  have hY_mat : unfoldSliceMatrix ℝ J Y = Ŷ_mat * invSqrtDegreeMatrix W := by
    rw [unfoldSliceMatrix_lastModeProd, LinearEquiv.apply_symm_apply,
      (isSymm_invSqrtDegreeMatrix W).eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [degreeConstraint_iff_whitened_unitary (fun i ↦ (hpos i).le), hY_whiten,
      ← (unfoldEquiv ℝ J J).injective.eq_iff, unfoldEquiv_mul_transpose_slice,
      LinearEquiv.apply_symm_apply, unfoldEquiv_id, hŶ]
  · rw [sum_degree_smul_frontalSlice_eq_zero_iff, hY_mat]
    calc (Ŷ_mat * invSqrtDegreeMatrix W) *ᵥ (degreeMatrix W *ᵥ onesVec n)
        = (Ŷ_mat * invSqrtDegreeMatrix W) *ᵥ
            ((sqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ onesVec n) := by
          rw [sqrtDegreeMatrix_mul_self_of_nonneg fun i ↦ (hpos i).le]
      _ = Ŷ_mat *ᵥ ((invSqrtDegreeMatrix W * sqrtDegreeMatrix W) *ᵥ
            (sqrtDegreeMatrix W *ᵥ onesVec n)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Ŷ_mat *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) := by
          rw [invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos, Matrix.one_mulVec]
      _ = 0 := hŶu
  · intro r
    rw [hY_mat]
    exact unwhiten_row_genEigen_tensor hpos (heig r)
  · rw [olppObjective_eq_trace_normalizedLaplacian hW hpos, hY_whiten, trace_eq_matrix_trace,
      unfoldEquiv_mul_lastModeProd_transpose, LinearEquiv.apply_symm_apply,
      (isSymm_normalizedLaplacian hW).eq, htr]

/-! ### 2. Laplacian Eigenmap Out-of-Sample Nyström Extension -/

/-- Out-of-sample Nyström / eigenfunction coordinate vector
`diag(λ_1, …, λ_d)⁻¹ Vᵀ k_t` associated with eigenvalue vector `lam`, eigenvector columns `V`,
and test kernel vector `kt`. -/
noncomputable def leOutOfSampleVec {d n : ℕ} (lam : Fin d → ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (kt : Fin n → ℝ) : Fin d → ℝ :=
  (Matrix.diagonal lam)⁻¹ *ᵥ (Vᵀ *ᵥ kt)

/-- Definitional expansion of `leOutOfSampleVec`. -/
theorem leOutOfSampleVec_def {d n : ℕ} (lam : Fin d → ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (kt : Fin n → ℝ) :
    leOutOfSampleVec lam V kt = (Matrix.diagonal lam)⁻¹ *ᵥ (Vᵀ *ᵥ kt) := by rfl

/-- Componentwise Nyström coordinate formula `y_{t,r} = λ_r⁻¹ (k_t ⬝ᵥ v_r)` when all eigenvalues
`lam r` are nonzero. -/
@[simp, grind =]
theorem leOutOfSampleVec_apply {d n : ℕ} {lam : Fin d → ℝ} (hlam : ∀ r : Fin d, lam r ≠ 0)
    (V : Matrix (Fin n) (Fin d) ℝ) (kt : Fin n → ℝ) (r : Fin d) :
    leOutOfSampleVec lam V kt r = (lam r)⁻¹ * (kt ⬝ᵥ fun i ↦ V i r) := by
  have hinv : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun s ↦ (lam s)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin d) (α := ℝ) using 2
    ext s
    exact mul_inv_cancel₀ (hlam s)
  rw [leOutOfSampleVec_def, hinv, Matrix.mulVec_diagonal]
  congr 1
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Reshaped higher-order out-of-sample Nyström embedding tensor obtained by inverse column-major
vectorization of `leOutOfSampleVec`. -/
noncomputable def leOutOfSampleTensor {l n : ℕ} (J : Fin l → ℕ) (lam : Fin (∏ s, J s) → ℝ)
    (V : Matrix (Fin n) (Fin (∏ s, J s)) ℝ) (kt : Fin n → ℝ) : Tensor J ℝ :=
  (colMajorVecEquiv ℝ J).symm (leOutOfSampleVec lam V kt)

/-- Definitional expansion of `leOutOfSampleTensor`. -/
theorem leOutOfSampleTensor_def {l n : ℕ} (J : Fin l → ℕ) (lam : Fin (∏ s, J s) → ℝ)
    (V : Matrix (Fin n) (Fin (∏ s, J s)) ℝ) (kt : Fin n → ℝ) :
    leOutOfSampleTensor J lam V kt = (colMajorVecEquiv ℝ J).symm (leOutOfSampleVec lam V kt) := by
  rfl

/-- Entrywise evaluation of `leOutOfSampleTensor` at multi-index `idx : MultiIdx J`. -/
@[simp, grind =]
theorem leOutOfSampleTensor_apply {l n : ℕ} (J : Fin l → ℕ) (lam : Fin (∏ s, J s) → ℝ)
    (V : Matrix (Fin n) (Fin (∏ s, J s)) ℝ) (kt : Fin n → ℝ) (idx : MultiIdx J) :
    leOutOfSampleTensor J lam V kt idx = leOutOfSampleVec lam V kt (colMajorEquiv J idx) := by
  rw [leOutOfSampleTensor_def, Matrix.colMajorVecEquiv_symm_apply]

/-- **Nyström training-point consistency (vector form).** If `Kmat` is symmetric and each column
`r` of `V` is an eigenvector of `Kmat` with nonzero eigenvalue `lam r`, then evaluating
`leOutOfSampleVec` at the `i`-th training kernel column `fun j ↦ Kmat j i` recovers the `i`-th
training row `fun r ↦ V i r`. -/
theorem leOutOfSampleVec_training_consistency {d n : ℕ} {Kmat : Matrix (Fin n) (Fin n) ℝ}
    (hK : Kmat.IsSymm) {lam : Fin d → ℝ} {V : Matrix (Fin n) (Fin d) ℝ}
    (heig : ∀ r : Fin d, Kmat *ᵥ (fun k ↦ V k r) = lam r • (fun k ↦ V k r))
    (hlam : ∀ r : Fin d, lam r ≠ 0) (i : Fin n) :
    leOutOfSampleVec lam V (fun j ↦ Kmat j i) = fun r ↦ V i r := by
  ext r
  rw [leOutOfSampleVec_apply hlam]
  have hdot : ((fun j ↦ Kmat j i) ⬝ᵥ fun j ↦ V j r) = (Kmat *ᵥ fun j ↦ V j r) i := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hK.apply j i]
  rw [hdot, heig r, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hlam r)]

/-- **Nyström training-point consistency (tensor form).** If the transposed unfolded slices
`V = (unfoldSliceMatrix ℝ J Y)ᵀ` of an embedding tensor `Y` form eigenvectors of a symmetric
kernel matrix `Kmat` with nonzero eigenvalues `lam`, then `leOutOfSampleTensor` at the `i`-th
training kernel column recovers `frontalSlice Y i`. -/
theorem leOutOfSampleTensor_training_consistency {l n : ℕ} (J : Fin l → ℕ)
    {Kmat : Matrix (Fin n) (Fin n) ℝ} (hK : Kmat.IsSymm)
    {lam : Fin (∏ s, J s) → ℝ} {Y : Tensor (Fin.append J (singleDim n)) ℝ}
    (heig : ∀ r : Fin (∏ s, J s),
      Kmat *ᵥ (fun k ↦ (unfoldSliceMatrix ℝ J Y)ᵀ k r) =
        lam r • (fun k ↦ (unfoldSliceMatrix ℝ J Y)ᵀ k r))
    (hlam : ∀ r : Fin (∏ s, J s), lam r ≠ 0) (i : Fin n) :
    leOutOfSampleTensor J lam (unfoldSliceMatrix ℝ J Y)ᵀ (fun j ↦ Kmat j i) =
      frontalSlice Y i := by
  ext idx
  rw [leOutOfSampleTensor_apply, leOutOfSampleVec_training_consistency hK heig hlam i]
  simp [Matrix.transpose_apply, unfoldSliceMatrix_apply_colMajorEquiv]

/-! ### 3. Locally Linear Embedding via Einstein Product -/

/-- Local Gramian matrix `G_{j,l} = ⟨x - neighbors j, x - neighbors l⟩_F` of neighbor differences
around a tensor data point `x`. -/
def localGramMatrix {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j l ↦ frobeniusInner (x - neighbors j) (x - neighbors l)

/-- Definitional expansion of `localGramMatrix`. -/
theorem localGramMatrix_def {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) :
    localGramMatrix x neighbors =
      Matrix.of fun j l ↦ frobeniusInner (x - neighbors j) (x - neighbors l) := by rfl

/-- Entrywise evaluation of `localGramMatrix`. -/
@[simp, grind =]
theorem localGramMatrix_apply {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) (j l : Fin k) :
    localGramMatrix x neighbors j l = frobeniusInner (x - neighbors j) (x - neighbors l) := by
  rfl

/-- Symmetry of the local Gramian matrix `localGramMatrix x neighbors`. -/
theorem isSymm_localGramMatrix {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) : (localGramMatrix x neighbors).IsSymm := by
  ext j l
  simp [Matrix.frobeniusInner_comm]

private lemma frobeniusNorm_sq_sum_smul_sub_eq_quadForm {m k : ℕ} {I : Fin m → ℕ}
    (x : Tensor I ℝ) (neighbors : Fin k → Tensor I ℝ) (w : Fin k → ℝ) :
    frobeniusNorm (∑ j : Fin k, w j • (x - neighbors j)) ^ 2 =
      w ⬝ᵥ (localGramMatrix x neighbors *ᵥ w) := by
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_sum_left]
  simp only [dotProduct, Matrix.mulVec, localGramMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_sum_right]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.frobeniusInner_smul_right, mul_comm (w l)]

/-- Positive semidefiniteness of the local Gramian matrix `localGramMatrix x neighbors`. -/
theorem posSemidef_localGramMatrix {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) : (localGramMatrix x neighbors).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_localGramMatrix x neighbors
  · rw [star_trivial, ← frobeniusNorm_sq_sum_smul_sub_eq_quadForm]
    exact sq_nonneg _

/-- **Local LLE reconstruction quadratic-form identity.** Whenever `onesVec k ⬝ᵥ w = 1`, the
squared Frobenius reconstruction error `‖x - ∑_j w_j neighbors_j‖_F^2` equals the quadratic form
`w ⬝ᵥ (localGramMatrix x neighbors *ᵥ w)`. -/
theorem localReconstruction_eq_quadForm {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) {w : Fin k → ℝ} (hw : onesVec k ⬝ᵥ w = 1) :
    frobeniusNorm (x - ∑ j : Fin k, w j • neighbors j) ^ 2 =
      w ⬝ᵥ (localGramMatrix x neighbors *ᵥ w) := by
  have hsum_w : ∑ j : Fin k, w j = 1 := by
    simpa [dotProduct, onesVec_apply] using hw
  have hdiff : x - ∑ j : Fin k, w j • neighbors j = ∑ j : Fin k, w j • (x - neighbors j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul]
  rw [hdiff, frobeniusNorm_sq_sum_smul_sub_eq_quadForm]

/-- Sparse dataset-level `n × n` LLE weight matrix supported on `k`-nearest-neighbor embeddings
`nbrIdx : Fin n → Fin k ↪ Fin n` with local row weights `w : Fin n → Fin k → ℝ`. -/
def sparseLleWeightMatrix {n k : ℕ} (nbrIdx : Fin n → Fin k ↪ Fin n)
    (w : Fin n → Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i q ↦ ∑ j : Fin k, if nbrIdx i j = q then w i j else 0

/-- Definitional expansion of `sparseLleWeightMatrix`. -/
theorem sparseLleWeightMatrix_def {n k : ℕ} (nbrIdx : Fin n → Fin k ↪ Fin n)
    (w : Fin n → Fin k → ℝ) :
    sparseLleWeightMatrix nbrIdx w =
      Matrix.of fun i q ↦ ∑ j : Fin k, if nbrIdx i j = q then w i j else 0 := by rfl

/-- Entrywise evaluation of `sparseLleWeightMatrix`. -/
@[simp, grind =]
theorem sparseLleWeightMatrix_apply {n k : ℕ} (nbrIdx : Fin n → Fin k ↪ Fin n)
    (w : Fin n → Fin k → ℝ) (i q : Fin n) :
    sparseLleWeightMatrix nbrIdx w i q = ∑ j : Fin k, if nbrIdx i j = q then w i j else 0 := by
  rfl

/-- At a selected neighbor `nbrIdx i j`, `sparseLleWeightMatrix` equals the local weight
`w i j`. -/
theorem sparseLleWeightMatrix_apply_nbrIdx {n k : ℕ} (nbrIdx : Fin n → Fin k ↪ Fin n)
    (w : Fin n → Fin k → ℝ) (i : Fin n) (j : Fin k) :
    sparseLleWeightMatrix nbrIdx w i (nbrIdx i j) = w i j := by
  simp [(nbrIdx i).injective.eq_iff]

/-- Outside the neighborhood image of point `i`, `sparseLleWeightMatrix` vanishes. -/
theorem sparseLleWeightMatrix_eq_zero_of_forall_ne {n k : ℕ} (nbrIdx : Fin n → Fin k ↪ Fin n)
    (w : Fin n → Fin k → ℝ) {i q : Fin n} (hq : ∀ j : Fin k, nbrIdx i j ≠ q) :
    sparseLleWeightMatrix nbrIdx w i q = 0 := by
  simp [hq]

/-- Row-sum invariance of `sparseLleWeightMatrix`: if every local weight vector `w i` sums to `1`,
then `sparseLleWeightMatrix nbrIdx w *ᵥ onesVec n = onesVec n`. -/
theorem sparseLleWeightMatrix_mulVec_onesVec {n k : ℕ} (nbrIdx : Fin n → Fin k ↪ Fin n)
    {w : Fin n → Fin k → ℝ} (hw : ∀ i : Fin n, onesVec k ⬝ᵥ w i = 1) :
    sparseLleWeightMatrix nbrIdx w *ᵥ onesVec n = onesVec n := by
  ext i
  simp only [Matrix.mulVec, dotProduct, sparseLleWeightMatrix_apply, onesVec_apply, mul_one]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simpa [dotProduct, onesVec_apply] using hw i

/-- **Dataset sparsity decomposition of the LLE weight objective.** When each local weight vector
`w i` sums to `1`, the global reconstruction objective
`onppObjective (sparseLleWeightMatrix nbrIdx w) X` decomposes into the sum of independent local
Gramian quadratic forms. -/
theorem onppObjective_sparseLleWeightMatrix {m n k : ℕ} {I : Fin m → ℕ}
    (nbrIdx : Fin n → Fin k ↪ Fin n) {w : Fin n → Fin k → ℝ}
    (hw : ∀ i : Fin n, onesVec k ⬝ᵥ w i = 1) (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    onppObjective (sparseLleWeightMatrix nbrIdx w) X =
      ∑ i : Fin n, w i ⬝ᵥ
        (localGramMatrix (frontalSlice X i) (fun j ↦ frontalSlice X (nbrIdx i j)) *ᵥ w i) := by
  rw [onppObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum_nbr : ∑ q : Fin n, sparseLleWeightMatrix nbrIdx w i q • frontalSlice X q =
      ∑ j : Fin k, w i j • frontalSlice X (nbrIdx i j) := by
    simp only [sparseLleWeightMatrix_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ite_smul]
  rw [hsum_nbr, localReconstruction_eq_quadForm _ _ (hw i)]

/-- Closed-form local LLE reconstruction weight vector
`(𝟏ᵀ G⁻¹ 𝟏)⁻¹ (G⁻¹ 𝟏) = Matrix.affineQuadMinimizer (localGramMatrix x neighbors) (onesVec k)`. -/
noncomputable def lleLocalWeights {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) : Fin k → ℝ :=
  Matrix.affineQuadMinimizer (localGramMatrix x neighbors) (onesVec k)

/-- Definitional expansion of `lleLocalWeights`. -/
theorem lleLocalWeights_def {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) :
    lleLocalWeights x neighbors =
      Matrix.affineQuadMinimizer (localGramMatrix x neighbors) (onesVec k) := by rfl

/-- Explicit normalized inverse-Gramian formula `(𝟏ᵀ G⁻¹ 𝟏)⁻¹ • (G⁻¹ *ᵥ 𝟏)` for
`lleLocalWeights`. -/
theorem lleLocalWeights_eq_smul_inv_mulVec {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) :
    lleLocalWeights x neighbors =
      (onesVec k ⬝ᵥ (localGramMatrix x neighbors)⁻¹ *ᵥ onesVec k)⁻¹ •
        ((localGramMatrix x neighbors)⁻¹ *ᵥ onesVec k) := by
  rw [lleLocalWeights_def, Matrix.affineQuadMinimizer_def]

/-- When `0 < k` and `localGramMatrix x neighbors` is positive definite, `lleLocalWeights`
satisfies the affine invariance constraint `onesVec k ⬝ᵥ lleLocalWeights x neighbors = 1`. -/
theorem onesVec_dotProduct_lleLocalWeights {m k : ℕ} {I : Fin m → ℕ} (hk : 0 < k)
    {x : Tensor I ℝ} {neighbors : Fin k → Tensor I ℝ}
    (hG : (localGramMatrix x neighbors).PosDef) :
    onesVec k ⬝ᵥ lleLocalWeights x neighbors = 1 := by
  rw [lleLocalWeights_def]
  exact Matrix.dotProduct_affineQuadMinimizer hG (onesVec_ne_zero hk)

/-- **LLE local weight KKT stationarity equivalence.** For `0 < k` and positive definite local
Gramian `G = localGramMatrix x neighbors`, a weight vector `w` satisfies `𝟏ᵀ w = 1` and the
Lagrangian stationarity condition `2 G w - λ 𝟏 = 0` for some multiplier `λ ∈ ℝ` if and only if
`w = lleLocalWeights x neighbors`. -/
theorem lleLocalWeights_kkt_iff {m k : ℕ} {I : Fin m → ℕ} (hk : 0 < k)
    {x : Tensor I ℝ} {neighbors : Fin k → Tensor I ℝ}
    (hG : (localGramMatrix x neighbors).PosDef) (w : Fin k → ℝ) :
    (onesVec k ⬝ᵥ w = 1 ∧
        ∃ lam : ℝ, (2 : ℝ) • (localGramMatrix x neighbors *ᵥ w) - lam • onesVec k = 0) ↔
      w = lleLocalWeights x neighbors := by
  rw [lleLocalWeights_def, ← Matrix.affineQuadMinimizer_kkt_iff hG (onesVec_ne_zero hk) w]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨lam, hlam⟩
    refine ⟨lam / 2, ?_⟩
    have h2 : (2 : ℝ) • (localGramMatrix x neighbors *ᵥ w) = lam • onesVec k :=
      sub_eq_zero.mp hlam
    calc localGramMatrix x neighbors *ᵥ w
        = ((1 : ℝ) / 2) • ((2 : ℝ) • (localGramMatrix x neighbors *ᵥ w)) := by
          rw [smul_smul]; norm_num
      _ = ((1 : ℝ) / 2) • (lam • onesVec k) := by rw [h2]
      _ = (lam / 2) • onesVec k := by rw [smul_smul]; ring_nf
  · rintro ⟨μ, hμ⟩
    refine ⟨2 * μ, ?_⟩
    rw [hμ, smul_smul, sub_self]

/-- **Global optimality of `lleLocalWeights`.** When `0 < k` and `localGramMatrix x neighbors` is
positive definite, `lleLocalWeights x neighbors` minimizes the squared Frobenius reconstruction
error over all affine weight vectors `onesVec k ⬝ᵥ w = 1`. -/
theorem lleLocalWeights_reconstruction_le {m k : ℕ} {I : Fin m → ℕ} (hk : 0 < k)
    {x : Tensor I ℝ} {neighbors : Fin k → Tensor I ℝ}
    (hG : (localGramMatrix x neighbors).PosDef) {w : Fin k → ℝ} (hw : onesVec k ⬝ᵥ w = 1) :
    frobeniusNorm (x - ∑ j : Fin k, lleLocalWeights x neighbors j • neighbors j) ^ 2 ≤
      frobeniusNorm (x - ∑ j : Fin k, w j • neighbors j) ^ 2 := by
  rw [localReconstruction_eq_quadForm x neighbors (onesVec_dotProduct_lleLocalWeights hk hG),
    localReconstruction_eq_quadForm x neighbors hw, lleLocalWeights_def]
  exact Matrix.affineQuadMinimizer_le hG (onesVec_ne_zero hk) hw

/-- **Uniqueness of optimal LLE reconstruction weights.** When `0 < k` and
`localGramMatrix x neighbors` is positive definite, an affine weight vector `w`
(`onesVec k ⬝ᵥ w = 1`) attains the minimum squared reconstruction error if and only if
`w = lleLocalWeights x neighbors`. -/
theorem lleLocalWeights_reconstruction_eq_iff {m k : ℕ} {I : Fin m → ℕ} (hk : 0 < k)
    {x : Tensor I ℝ} {neighbors : Fin k → Tensor I ℝ}
    (hG : (localGramMatrix x neighbors).PosDef) {w : Fin k → ℝ} (hw : onesVec k ⬝ᵥ w = 1) :
    frobeniusNorm (x - ∑ j : Fin k, w j • neighbors j) ^ 2 =
        frobeniusNorm (x - ∑ j : Fin k, lleLocalWeights x neighbors j • neighbors j) ^ 2 ↔
      w = lleLocalWeights x neighbors := by
  rw [localReconstruction_eq_quadForm x neighbors hw,
    localReconstruction_eq_quadForm x neighbors (onesVec_dotProduct_lleLocalWeights hk hG),
    lleLocalWeights_def]
  exact Matrix.affineQuadMinimizer_eq_iff hG (onesVec_ne_zero hk) hw

/-- Tikhonov diagonal regularization `localGramMatrix x neighbors + reg • 1` is strictly positive
definite for every tensor `x`, neighbor family `neighbors`, and regularization parameter
`0 < reg`. -/
theorem posDef_localGramMatrix_add_smul_one {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) {reg : ℝ} (hreg : 0 < reg) :
    (localGramMatrix x neighbors + reg • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
  (posSemidef_localGramMatrix x neighbors).add_smul_one_posDef hreg

private lemma regularizedReconstruction_eq_quadForm {m k : ℕ} {I : Fin m → ℕ} (x : Tensor I ℝ)
    (neighbors : Fin k → Tensor I ℝ) (reg : ℝ) {w : Fin k → ℝ} (hw : onesVec k ⬝ᵥ w = 1) :
    frobeniusNorm (x - ∑ j : Fin k, w j • neighbors j) ^ 2 + reg * (w ⬝ᵥ w) =
      w ⬝ᵥ ((localGramMatrix x neighbors + reg • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ w) := by
  rw [localReconstruction_eq_quadForm x neighbors hw, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Affine feasibility of the Tikhonov-regularized LLE weight vector
`Matrix.affineQuadMinimizer (localGramMatrix x neighbors + reg • 1) (onesVec k)` for `0 < k` and
`0 < reg`. -/
theorem lleRegLocalWeights_dotProduct_onesVec {m k : ℕ} {I : Fin m → ℕ} (hk : 0 < k)
    (x : Tensor I ℝ) (neighbors : Fin k → Tensor I ℝ) {reg : ℝ} (hreg : 0 < reg) :
    onesVec k ⬝ᵥ
      Matrix.affineQuadMinimizer
        (localGramMatrix x neighbors + reg • (1 : Matrix (Fin k) (Fin k) ℝ)) (onesVec k) = 1 :=
  Matrix.dotProduct_affineQuadMinimizer (posDef_localGramMatrix_add_smul_one x neighbors hreg)
    (onesVec_ne_zero hk)

/-- **Tikhonov-regularized LLE weight global optimality.** For any `x`, `neighbors`, `0 < k`, and
`0 < reg`, `Matrix.affineQuadMinimizer (localGramMatrix x neighbors + reg • 1) (onesVec k)`
globally minimizes `‖x - ∑_j w_j neighbors_j‖_F^2 + reg * (w ⬝ᵥ w)` over `onesVec k ⬝ᵥ w = 1`. -/
theorem lleRegLocalWeights_reconstruction_le {m k : ℕ} {I : Fin m → ℕ} (hk : 0 < k)
    (x : Tensor I ℝ) (neighbors : Fin k → Tensor I ℝ) {reg : ℝ} (hreg : 0 < reg)
    {w : Fin k → ℝ} (hw : onesVec k ⬝ᵥ w = 1) :
    let w_reg := Matrix.affineQuadMinimizer
      (localGramMatrix x neighbors + reg • (1 : Matrix (Fin k) (Fin k) ℝ)) (onesVec k)
    frobeniusNorm (x - ∑ j : Fin k, w_reg j • neighbors j) ^ 2 + reg * (w_reg ⬝ᵥ w_reg) ≤
      frobeniusNorm (x - ∑ j : Fin k, w j • neighbors j) ^ 2 + reg * (w ⬝ᵥ w) := by
  intro w_reg
  have hw_reg : onesVec k ⬝ᵥ w_reg = 1 :=
    lleRegLocalWeights_dotProduct_onesVec hk x neighbors hreg
  rw [regularizedReconstruction_eq_quadForm x neighbors reg hw_reg,
    regularizedReconstruction_eq_quadForm x neighbors reg hw]
  exact Matrix.affineQuadMinimizer_le (posDef_localGramMatrix_add_smul_one x neighbors hreg)
    (onesVec_ne_zero hk) hw

/-- **Tikhonov-regularized LLE weight uniqueness.** For any `x`, `neighbors`, `0 < k`, and
`0 < reg`, an affine weight vector `w` (`onesVec k ⬝ᵥ w = 1`) attains the minimum Tikhonov
objective if and only if
`w = Matrix.affineQuadMinimizer (localGramMatrix x neighbors + reg • 1) (onesVec k)`. -/
theorem lleRegLocalWeights_reconstruction_eq_iff {m k : ℕ} {I : Fin m → ℕ} (hk : 0 < k)
    (x : Tensor I ℝ) (neighbors : Fin k → Tensor I ℝ) {reg : ℝ} (hreg : 0 < reg)
    {w : Fin k → ℝ} (hw : onesVec k ⬝ᵥ w = 1) :
    let w_reg := Matrix.affineQuadMinimizer
      (localGramMatrix x neighbors + reg • (1 : Matrix (Fin k) (Fin k) ℝ)) (onesVec k)
    frobeniusNorm (x - ∑ j : Fin k, w j • neighbors j) ^ 2 + reg * (w ⬝ᵥ w) =
        frobeniusNorm (x - ∑ j : Fin k, w_reg j • neighbors j) ^ 2 + reg * (w_reg ⬝ᵥ w_reg) ↔
      w = w_reg := by
  intro w_reg
  have hw_reg : onesVec k ⬝ᵥ w_reg = 1 :=
    lleRegLocalWeights_dotProduct_onesVec hk x neighbors hreg
  rw [regularizedReconstruction_eq_quadForm x neighbors reg hw,
    regularizedReconstruction_eq_quadForm x neighbors reg hw_reg]
  exact Matrix.affineQuadMinimizer_eq_iff (posDef_localGramMatrix_add_smul_one x neighbors hreg)
    (onesVec_ne_zero hk) hw

/-! #### Zero-Mean Deflated LLE Embedding Optimization and Matrix-Order Counterexample -/

/-- The higher-order reconstruction objective `onppObjective W Y` coincides with the matrix
reconstruction loss `matrixReconstructionLoss W` of `unfoldSliceMatrix ℝ J Y`. -/
theorem onppObjective_eq_matrixReconstructionLoss {l n : ℕ} {J : Fin l → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    onppObjective W Y = matrixReconstructionLoss W (unfoldSliceMatrix ℝ J Y) := by
  rw [onppObjective_def, matrixReconstructionLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobeniusNorm_sq_eq_sum_colMajorEquiv_symm, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, matrixColVec_ofLp, unfoldSliceMatrix_apply,
    Real.norm_eq_abs, sq]

/-- Trace representation `onppObjective W Y = tr(Ψ(Y) (lleMatrix W) Ψ(Y)ᵀ)` via the repaired LLE
matrix `lleMatrix W = (I_n - Wᵀ)(I_n - W)`. -/
theorem onppObjective_eq_trace_lleMatrix_unfoldSlice {l n : ℕ} {J : Fin l → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    onppObjective W Y =
      (unfoldSliceMatrix ℝ J Y * lleMatrix W * (unfoldSliceMatrix ℝ J Y)ᵀ).trace := by
  rw [onppObjective_eq_matrixReconstructionLoss, matrixReconstructionLoss_eq_trace]

/-- Matricization equivalence for the zero-mean frontal-slice constraint
`∑ i, frontalSlice Y i = 0`. -/
theorem sum_frontalSlice_eq_zero_iff_mulVec_onesVec {l n : ℕ} {J : Fin l → ℕ}
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    (∑ i : Fin n, frontalSlice Y i = 0) ↔ unfoldSliceMatrix ℝ J Y *ᵥ onesVec n = 0 := by
  simpa [onesVec_apply, one_smul] using sum_smul_frontalSlice_eq_zero_iff_mulVec Y (onesVec n)

private lemma mul_transpose_eq_id_iff_unfoldSliceMatrix {l n : ℕ} {J : Fin l → ℕ}
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    mul Y (transpose Y) = id J ℝ ↔
      unfoldSliceMatrix ℝ J Y * (unfoldSliceMatrix ℝ J Y)ᵀ = 1 := by
  rw [← (unfoldEquiv ℝ J J).injective.eq_iff, unfoldEquiv_mul_transpose_slice, unfoldEquiv_id]

/-- **Higher-order LLE zero-mean deflated lower bound.** When `W *ᵥ onesVec n = onesVec n` and
`(∏ s, J s) + 1 ≤ n`, every zero-mean orthonormal embedding tensor `Y`
(`mul Y (transpose Y) = id J ℝ` and `∑ i, frontalSlice Y i = 0`) has reconstruction loss
`onppObjective W Y` at least the sum of the second through `((∏ s, J s) + 1)`-st smallest
eigenvalues of `lleMatrix W`. -/
theorem lleEinstein_deflated_onppObjective_ge_sum_eigenvaluesInc_succ {l n : ℕ} {J : Fin l → ℕ}
    (hd : (∏ s, J s) + 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W *ᵥ onesVec n = onesVec n)
    {Y : Tensor (Fin.append J (singleDim n)) ℝ} (hY : mul Y (transpose Y) = id J ℝ)
    (hY0 : ∑ i : Fin n, frontalSlice Y i = 0) :
    ∑ r : Fin (∏ s, J s), (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
        ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ ≤
      onppObjective W Y := by
  rw [onppObjective_eq_matrixReconstructionLoss]
  exact lle_deflated_reconstructionLoss_ge_sum_eigenvaluesInc_succ hd hW
    ((mul_transpose_eq_id_iff_unfoldSliceMatrix Y).mp hY)
    ((sum_frontalSlice_eq_zero_iff_mulVec_onesVec Y).mp hY0)

/-- **Higher-order LLE zero-mean deflated attainment.** When `W *ᵥ onesVec n = onesVec n` and
`(∏ s, J s) + 1 ≤ n`, applying `(unfoldSliceMatrix ℝ J).symm` to the second through
`((∏ s, J s) + 1)`-st orthonormal eigenvectors of `lleMatrix W` orthogonal to `onesVec n` yields a
zero-mean orthonormal tensor `Y` attaining the global minimum of `onppObjective W`. -/
theorem lleEinstein_deflated_exists_onppObjective_eq_sum_eigenvaluesInc_succ {l n : ℕ}
    (J : Fin l → ℕ) (hd : (∏ s, J s) + 1 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W *ᵥ onesVec n = onesVec n) :
    ∃ Y_mat : Matrix (Fin (∏ s, J s)) (Fin n) ℝ,
      Y_mat * Y_matᵀ = 1 ∧
      Y_mat *ᵥ onesVec n = 0 ∧
      (∀ r : Fin (∏ s, J s), lleMatrix W *ᵥ Y_mat r =
        (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
          ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ • Y_mat r) ∧
      let Y : Tensor (Fin.append J (singleDim n)) ℝ := (unfoldSliceMatrix ℝ J).symm Y_mat
      mul Y (transpose Y) = id J ℝ ∧
      (∑ i : Fin n, frontalSlice Y i = 0) ∧
      onppObjective W Y =
        ∑ r : Fin (∏ s, J s),
          (posSemidef_lleMatrix W).isHermitian.eigenvaluesInc
            ⟨r.1 + 1, by rw [Fintype.card_fin]; omega⟩ := by
  obtain ⟨Y_mat, hY_orth, hY0, heig, hloss⟩ := lle_deflated_exists_reconstructionLoss_eq hd hW
  refine ⟨Y_mat, hY_orth, hY0, heig, ?_⟩
  let Y : Tensor (Fin.append J (singleDim n)) ℝ := (unfoldSliceMatrix ℝ J).symm Y_mat
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_transpose_eq_id_iff_unfoldSliceMatrix, LinearEquiv.apply_symm_apply, hY_orth]
  · rw [sum_frontalSlice_eq_zero_iff_mulVec_onesVec, LinearEquiv.apply_symm_apply, hY0]
  · rw [onppObjective_eq_matrixReconstructionLoss, LinearEquiv.apply_symm_apply, hloss]

/-- **Counterexample to the transposed LLE operator `(I_n - W)(I_n - Wᵀ)`.** For the genuine
`3 × 3` zero-diagonal nonnegative row-stochastic weight matrix `W = lleErrataWeightMatrix`:
1. `W *ᵥ onesVec 3 = onesVec 3`, `∀ i, W i i = 0`, and `∀ i j, 0 ≤ W i j`;
2. `((1 - W) * (1 - Wᵀ)) *ᵥ onesVec 3 ≠ 0` (violating the `onesVec` zero-eigenvalue property);
3. there exists a feasible zero-mean unit-norm embedding tensor `Y` (`mul Y (transpose Y) = id`
   and `∑ i, frontalSlice Y i = 0`) for which
   `tr(Ψ(Y) ((1 - W)(1 - Wᵀ)) Ψ(Y)ᵀ) ≠ onppObjective W Y`. -/
theorem lle_displayed_matrix_counterexample :
    (lleErrataWeightMatrix *ᵥ onesVec 3 = onesVec 3 ∧
      (∀ i : Fin 3, lleErrataWeightMatrix i i = 0) ∧
      (∀ i j : Fin 3, 0 ≤ lleErrataWeightMatrix i j)) ∧
    ((1 - lleErrataWeightMatrix) * (1 - lleErrataWeightMatrixᵀ)) *ᵥ onesVec 3 ≠ 0 ∧
    ∃ Y : Tensor (Fin.append (singleDim 1) (singleDim 3)) ℝ,
      mul Y (transpose Y) = id (singleDim 1) ℝ ∧
      (∑ i : Fin 3, frontalSlice Y i = 0) ∧
      (unfoldSliceMatrix ℝ (singleDim 1) Y *
        ((1 - lleErrataWeightMatrix) * (1 - lleErrataWeightMatrixᵀ)) *
        (unfoldSliceMatrix ℝ (singleDim 1) Y)ᵀ).trace ≠
        onppObjective lleErrataWeightMatrix Y := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, lleErrataWeightMatrix_apply, onesVec_apply, mul_one,
        Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    · simp [Matrix.mulVec, dotProduct, onesVec_apply]
    · simp [Matrix.mulVec, dotProduct, onesVec_apply]
  · intro i
    fin_cases i <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro hzero
    have h0 := congrFun hzero 0
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, onesVec_apply] at h0
  · let s : ℝ := (Real.sqrt 2)⁻¹
    have hs2 : s * s = 1 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
      dsimp [s]
      rw [← mul_inv, hsq]
      norm_num
    let Y_mat : Matrix (Fin (∏ _ : Fin 1, 1)) (Fin 3) ℝ :=
      Matrix.of fun _ j ↦ if j.1 = 0 then 0 else if j.1 = 1 then s else -s
    let Y : Tensor (Fin.append (singleDim 1) (singleDim 3)) ℝ :=
      (unfoldSliceMatrix ℝ (singleDim 1)).symm Y_mat
    have hcard : (∏ _ : Fin 1, 1) = 1 := by simp
    let p0 : Fin (∏ _ : Fin 1, 1) := ⟨0, by simp⟩
    have hsub : ∀ p : Fin (∏ _ : Fin 1, 1), p = p0 := fun p ↦
      Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq p.2 hcard))
    refine ⟨Y, ?_, ?_, ?_⟩
    · rw [mul_transpose_eq_id_iff_unfoldSliceMatrix, LinearEquiv.apply_symm_apply]
      ext p q
      have hp : p = p0 := hsub p
      have hq : q = p0 := hsub q
      subst hp hq
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
        ↓reduceIte, Y_mat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, p0]
      norm_num [hs2]
    · rw [sum_frontalSlice_eq_zero_iff_mulVec_onesVec, LinearEquiv.apply_symm_apply]
      ext p
      have hp : p = p0 := hsub p
      subst hp
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, onesVec_apply, Y_mat, p0]
    · rw [onppObjective_eq_trace_lleMatrix_unfoldSlice, LinearEquiv.apply_symm_apply]
      have huniv : (Finset.univ : Finset (Fin (∏ _ : Fin 1, 1))) = {p0} := by
        ext p; simp [hsub p]
      have hlhs : (Y_mat * ((1 - lleErrataWeightMatrix) * (1 - lleErrataWeightMatrixᵀ)) *
          Y_matᵀ).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag_apply]
        rw [huniv, Finset.sum_singleton]
        let M1 : Matrix (Fin (∏ _ : Fin 1, 1)) (Fin 3) ℝ := Y_mat * (1 - lleErrataWeightMatrix)
        have hfac : (Y_mat * ((1 - lleErrataWeightMatrix) * (1 - lleErrataWeightMatrixᵀ)) *
            Y_matᵀ) = M1 * M1ᵀ := by
          simp only [M1, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
            Matrix.mul_assoc]
        rw [hfac, Matrix.mul_apply, Fin.sum_univ_three]
        have hm : ∀ k : Fin 3, M1 p0 k =
            if k.1 = 0 then 0 else if k.1 = 1 then s else -s := by
          intro k
          fin_cases k <;>
            simp [M1, Matrix.mul_apply, Fin.sum_univ_three, Y_mat, p0]
        simp only [hm, Matrix.transpose_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        nlinarith [hs2]
      have hrhs : (Y_mat * lleMatrix lleErrataWeightMatrix * Y_matᵀ).trace = 3 / 2 := by
        rw [lleMatrix_def]
        simp only [Matrix.trace, Matrix.diag_apply]
        rw [huniv, Finset.sum_singleton]
        let M2 : Matrix (Fin (∏ _ : Fin 1, 1)) (Fin 3) ℝ := Y_mat * (1 - lleErrataWeightMatrixᵀ)
        have hfac : Y_mat * ((1 - lleErrataWeightMatrixᵀ) * (1 - lleErrataWeightMatrix)) *
            Y_matᵀ = M2 * M2ᵀ := by
          simp only [M2, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
            Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [hfac, Matrix.mul_apply, Fin.sum_univ_three]
        have hm : ∀ k : Fin 3, M2 p0 k =
            if k.1 = 0 then -s else if k.1 = 1 then s else -s := by
          intro k
          fin_cases k <;>
            simp [M2, Matrix.mul_apply, Fin.sum_univ_three, Y_mat, p0]
        simp only [hm, Matrix.transpose_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        nlinarith [hs2]
      rw [hlhs, hrhs]
      norm_num

/-! ### 4. LLE Out-of-Sample Linear Reconstruction -/

/-- Out-of-sample LLE embedding `∑_j w_j^{(t)} neighborEmbeddings_j` of a test tensor `xt` using
its closed-form local reconstruction weights `lleLocalWeights xt trainNeighbors` on its `k`
training neighbors. -/
noncomputable def lleOutOfSampleEmbedding {m l k : ℕ} {I : Fin m → ℕ} {J : Fin l → ℕ}
    (xt : Tensor I ℝ) (trainNeighbors : Fin k → Tensor I ℝ)
    (neighborEmbeddings : Fin k → Tensor J ℝ) : Tensor J ℝ :=
  ∑ j : Fin k, lleLocalWeights xt trainNeighbors j • neighborEmbeddings j

/-- Definitional expansion of `lleOutOfSampleEmbedding`. -/
theorem lleOutOfSampleEmbedding_def {m l k : ℕ} {I : Fin m → ℕ} {J : Fin l → ℕ}
    (xt : Tensor I ℝ) (trainNeighbors : Fin k → Tensor I ℝ)
    (neighborEmbeddings : Fin k → Tensor J ℝ) :
    lleOutOfSampleEmbedding xt trainNeighbors neighborEmbeddings =
      ∑ j : Fin k, lleLocalWeights xt trainNeighbors j • neighborEmbeddings j := by rfl

/-- Entrywise evaluation of `lleOutOfSampleEmbedding` at `idx : MultiIdx J`. -/
@[simp, grind =]
theorem lleOutOfSampleEmbedding_apply {m l k : ℕ} {I : Fin m → ℕ} {J : Fin l → ℕ}
    (xt : Tensor I ℝ) (trainNeighbors : Fin k → Tensor I ℝ)
    (neighborEmbeddings : Fin k → Tensor J ℝ) (idx : MultiIdx J) :
    lleOutOfSampleEmbedding xt trainNeighbors neighborEmbeddings idx =
      ∑ j : Fin k, lleLocalWeights xt trainNeighbors j * neighborEmbeddings j idx := by
  simp [lleOutOfSampleEmbedding_def]

private lemma mulVec_sum_smul {m l k : ℕ} {I : Fin m → ℕ} {J : Fin l → ℕ}
    (A : Tensor (Fin.append J I) ℝ) (w : Fin k → ℝ) (f : Fin k → Tensor I ℝ) :
    ∑ j : Fin k, w j • mulVec A (f j) = mulVec A (∑ j : Fin k, w j • f j) := by
  ext idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, EinsteinTensor.mulVec_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Affine-hull Gramian singularity.** Whenever `xt = ∑_j w₀_j • trainNeighbors_j` with
`onesVec k ⬝ᵥ w₀ = 1`, `w₀` lies in the nullspace of `localGramMatrix xt trainNeighbors`, so
`localGramMatrix xt trainNeighbors` is singular (hence not positive definite, motivating diagonal
regularization). -/
theorem not_posDef_localGramMatrix_of_affine_combination {m k : ℕ} {I : Fin m → ℕ}
    {xt : Tensor I ℝ} {trainNeighbors : Fin k → Tensor I ℝ} {w₀ : Fin k → ℝ}
    (hw₀ : onesVec k ⬝ᵥ w₀ = 1) (hxt : xt = ∑ j : Fin k, w₀ j • trainNeighbors j) :
    localGramMatrix xt trainNeighbors *ᵥ w₀ = 0 ∧
      ¬ (localGramMatrix xt trainNeighbors).PosDef := by
  have hquad : w₀ ⬝ᵥ (localGramMatrix xt trainNeighbors *ᵥ w₀) = 0 := by
    rw [← localReconstruction_eq_quadForm xt trainNeighbors hw₀, hxt, sub_self,
      Matrix.frobeniusNorm_zero, zero_pow two_ne_zero]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hw₀
    exact zero_ne_one hw₀
  refine ⟨?_, fun hPD ↦ (hPD.dotProduct_mulVec_pos hw₀_ne).ne'
      (by rw [star_trivial]; exact hquad)⟩
  ext l
  have hsum_zero : ∑ j : Fin k, w₀ j • (xt - trainNeighbors j) = 0 := by
    have hsum_w : ∑ j : Fin k, w₀ j = 1 := by simpa [dotProduct, onesVec_apply] using hw₀
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul, hxt,
      sub_self]
  calc (localGramMatrix xt trainNeighbors *ᵥ w₀) l
      = ∑ j : Fin k, frobeniusInner (xt - trainNeighbors l) (w₀ j • (xt - trainNeighbors j)) := by
        simp only [Matrix.mulVec, dotProduct, localGramMatrix_apply,
          Matrix.frobeniusInner_smul_right, mul_comm (w₀ _)]
    _ = frobeniusInner (xt - trainNeighbors l) (∑ j : Fin k, w₀ j • (xt - trainNeighbors j)) := by
        rw [← Matrix.frobeniusInner_sum_right]
    _ = 0 := by rw [hsum_zero, Matrix.frobeniusInner_zero_right]

/-- **Orthogonal-projection recovery of `lleLocalWeights`.** When `0 < k`,
`localGramMatrix xt trainNeighbors` is positive definite, `onesVec k ⬝ᵥ w₀ = 1`, and the affine
combination `p = ∑_l w₀_l • trainNeighbors_l` is the Frobenius-orthogonal projection of `xt` onto
the affine span of `trainNeighbors`, the closed-form LLE weights equal `w₀`. -/
theorem lleLocalWeights_eq_of_orthogonal_affine_projection {m k : ℕ} {I : Fin m → ℕ}
    (hk : 0 < k) {xt : Tensor I ℝ} {trainNeighbors : Fin k → Tensor I ℝ}
    (hG : (localGramMatrix xt trainNeighbors).PosDef) {w₀ : Fin k → ℝ}
    (hw₀ : onesVec k ⬝ᵥ w₀ = 1)
    (horth : ∀ j : Fin k,
      frobeniusInner (xt - ∑ l : Fin k, w₀ l • trainNeighbors l)
        (trainNeighbors j - ∑ l : Fin k, w₀ l • trainNeighbors l) = 0) :
    lleLocalWeights xt trainNeighbors = w₀ := by
  symm
  rw [lleLocalWeights_def, ← Matrix.affineQuadMinimizer_kkt_iff hG (onesVec_ne_zero hk) w₀]
  refine ⟨hw₀, frobeniusNorm (xt - ∑ l : Fin k, w₀ l • trainNeighbors l) ^ 2, ?_⟩
  let p : Tensor I ℝ := ∑ l : Fin k, w₀ l • trainNeighbors l
  have hsum_w : ∑ l : Fin k, w₀ l = 1 := by simpa [dotProduct, onesVec_apply] using hw₀
  have hp_zero : ∑ l : Fin k, w₀ l • (p - trainNeighbors l) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul, p, sub_self]
  have hdecomp : ∑ l : Fin k, w₀ l • (xt - trainNeighbors l) = xt - p := by
    calc ∑ l : Fin k, w₀ l • (xt - trainNeighbors l)
        = ∑ l : Fin k, (w₀ l • (xt - p) + w₀ l • (p - trainNeighbors l)) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [← smul_add, sub_add_sub_cancel]
      _ = (∑ l : Fin k, w₀ l) • (xt - p) + ∑ l : Fin k, w₀ l • (p - trainNeighbors l) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = xt - p := by rw [hsum_w, one_smul, hp_zero, add_zero]
  ext j
  calc (localGramMatrix xt trainNeighbors *ᵥ w₀) j
      = ∑ l : Fin k, frobeniusInner (xt - trainNeighbors j) (w₀ l • (xt - trainNeighbors l)) := by
        simp only [Matrix.mulVec, dotProduct, localGramMatrix_apply,
          Matrix.frobeniusInner_smul_right, mul_comm (w₀ _)]
    _ = frobeniusInner (xt - trainNeighbors j) (xt - p) := by
        rw [← Matrix.frobeniusInner_sum_right, hdecomp]
    _ = frobeniusInner ((xt - p) - (trainNeighbors j - p)) (xt - p) := by
        congr 1; abel
    _ = frobeniusInner (xt - p) (xt - p) -
          frobeniusInner (trainNeighbors j - p) (xt - p) := Matrix.frobeniusInner_sub_left _ _ _
    _ = frobeniusNorm (xt - p) ^ 2 := by
        rw [Matrix.frobeniusInner_comm (trainNeighbors j - p) (xt - p), horth j, sub_zero,
          Matrix.sq_frobeniusNorm]
    _ = (frobeniusNorm (xt - p) ^ 2 • onesVec k) j := by
        simp [onesVec_apply]

/-- **LLE out-of-sample affine reproduction under positive definite local Gramian.** When `0 < k`,
`localGramMatrix xt trainNeighbors` is positive definite, `p = ∑_l w₀_l • trainNeighbors_l`
(`onesVec k ⬝ᵥ w₀ = 1`) is the Frobenius-orthogonal affine projection of `xt`, and every neighbor
embedding satisfies `neighborEmbeddings j = mulVec A (trainNeighbors j) + b`, the out-of-sample
embedding reproduces `mulVec A p + b` (and equals `mulVec A xt + b` whenever `mulVec A`
annihilates the normal residual `xt - p`). -/
theorem lleOutOfSampleEmbedding_orthogonal_affine_reproduction {m l k : ℕ} {I : Fin m → ℕ}
    {J : Fin l → ℕ} (hk : 0 < k) {xt : Tensor I ℝ} {trainNeighbors : Fin k → Tensor I ℝ}
    (hG : (localGramMatrix xt trainNeighbors).PosDef) {w₀ : Fin k → ℝ}
    (hw₀ : onesVec k ⬝ᵥ w₀ = 1)
    (horth : ∀ j : Fin k,
      frobeniusInner (xt - ∑ q : Fin k, w₀ q • trainNeighbors q)
        (trainNeighbors j - ∑ q : Fin k, w₀ q • trainNeighbors q) = 0)
    (A : Tensor (Fin.append J I) ℝ) (b : Tensor J ℝ)
    {neighborEmbeddings : Fin k → Tensor J ℝ}
    (hemb : ∀ j : Fin k, neighborEmbeddings j = mulVec A (trainNeighbors j) + b) :
    lleOutOfSampleEmbedding xt trainNeighbors neighborEmbeddings =
        mulVec A (∑ j : Fin k, w₀ j • trainNeighbors j) + b ∧
      (mulVec A (xt - ∑ j : Fin k, w₀ j • trainNeighbors j) = 0 →
        lleOutOfSampleEmbedding xt trainNeighbors neighborEmbeddings = mulVec A xt + b) := by
  have hw_eq := lleLocalWeights_eq_of_orthogonal_affine_projection hk hG hw₀ horth
  have hsum_w : ∑ j : Fin k, w₀ j = 1 := by simpa [dotProduct, onesVec_apply] using hw₀
  have hmain : lleOutOfSampleEmbedding xt trainNeighbors neighborEmbeddings =
      mulVec A (∑ j : Fin k, w₀ j • trainNeighbors j) + b := by
    rw [lleOutOfSampleEmbedding_def, hw_eq]
    calc ∑ j : Fin k, w₀ j • neighborEmbeddings j
        = ∑ j : Fin k, (w₀ j • mulVec A (trainNeighbors j) + w₀ j • b) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hemb j, smul_add]
      _ = (∑ j : Fin k, w₀ j • mulVec A (trainNeighbors j)) + ∑ j : Fin k, w₀ j • b :=
          Finset.sum_add_distrib
      _ = mulVec A (∑ j : Fin k, w₀ j • trainNeighbors j) + b := by
          rw [mulVec_sum_smul, ← Finset.sum_smul, hsum_w, one_smul]
  refine ⟨hmain, fun hker ↦ ?_⟩
  rw [hmain]
  have hxt_eq : mulVec A xt = mulVec A (∑ j : Fin k, w₀ j • trainNeighbors j) := by
    have hsub : mulVec A xt - mulVec A (∑ j : Fin k, w₀ j • trainNeighbors j) = 0 := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ, ← EinsteinTensor.mulVec_smul,
        ← EinsteinTensor.mulVec_add, neg_one_smul, ← sub_eq_add_neg, hker]
    exact sub_eq_zero.mp hsub
  rw [hxt_eq]

/-- **Zero-error exact affine reproduction.** For any affine weight vector `w`
(`onesVec k ⬝ᵥ w = 1`) achieving zero local reconstruction error
`frobeniusNorm (xt - ∑_j w_j • trainNeighbors_j) = 0`, if every neighbor embedding satisfies
`neighborEmbeddings j = mulVec A (trainNeighbors j) + b`, then
`∑_j w_j • neighborEmbeddings_j = mulVec A xt + b`. -/
theorem lleReconstruction_affine_reproduction_of_zero_error {m l k : ℕ} {I : Fin m → ℕ}
    {J : Fin l → ℕ} {xt : Tensor I ℝ} {trainNeighbors : Fin k → Tensor I ℝ}
    {w : Fin k → ℝ} (hw : onesVec k ⬝ᵥ w = 1)
    (herr : frobeniusNorm (xt - ∑ j : Fin k, w j • trainNeighbors j) = 0)
    (A : Tensor (Fin.append J I) ℝ) (b : Tensor J ℝ)
    {neighborEmbeddings : Fin k → Tensor J ℝ}
    (hemb : ∀ j : Fin k, neighborEmbeddings j = mulVec A (trainNeighbors j) + b) :
    ∑ j : Fin k, w j • neighborEmbeddings j = mulVec A xt + b := by
  have hxt : xt = ∑ j : Fin k, w j • trainNeighbors j :=
    sub_eq_zero.mp ((Matrix.frobeniusNorm_eq_zero _).mp herr)
  have hsum_w : ∑ j : Fin k, w j = 1 := by simpa [dotProduct, onesVec_apply] using hw
  calc ∑ j : Fin k, w j • neighborEmbeddings j
      = ∑ j : Fin k, (w j • mulVec A (trainNeighbors j) + w j • b) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hemb j, smul_add]
    _ = (∑ j : Fin k, w j • mulVec A (trainNeighbors j)) + ∑ j : Fin k, w j • b :=
        Finset.sum_add_distrib
    _ = mulVec A xt + b := by
        rw [mulVec_sum_smul, ← hxt, ← Finset.sum_smul, hsum_w, one_smul]

/-- Concrete order-2 (`2 × 2`) tensor non-vacuity witness confirming joint satisfiability of
`(localGramMatrix xt trainNeighbors).PosDef`, orthogonal affine projection, and exact
out-of-sample affine reproduction
`lleOutOfSampleEmbedding xt trainNeighbors neighborEmbeddings = mulVec A xt + b`. -/
theorem exists_posDef_localGramMatrix_orthogonal_affine_witness :
    ∃ (xt : Tensor dimTwoTwo ℝ) (trainNeighbors : Fin 2 → Tensor dimTwoTwo ℝ)
      (w₀ : Fin 2 → ℝ) (A : Tensor (Fin.append (singleDim 1) dimTwoTwo) ℝ)
      (b : Tensor (singleDim 1) ℝ) (neighborEmbeddings : Fin 2 → Tensor (singleDim 1) ℝ),
      (localGramMatrix xt trainNeighbors).PosDef ∧
      onesVec 2 ⬝ᵥ w₀ = 1 ∧
      (∀ j : Fin 2,
        frobeniusInner (xt - ∑ q : Fin 2, w₀ q • trainNeighbors q)
          (trainNeighbors j - ∑ q : Fin 2, w₀ q • trainNeighbors q) = 0) ∧
      (∀ j : Fin 2, neighborEmbeddings j = mulVec A (trainNeighbors j) + b) ∧
      mulVec A (xt - ∑ j : Fin 2, w₀ j • trainNeighbors j) = 0 ∧
      lleOutOfSampleEmbedding xt trainNeighbors neighborEmbeddings = mulVec A xt + b := by
  let xt : Tensor dimTwoTwo ℝ := fun idx ↦ if (idx 0 : ℕ) = 0 then 1 else 0
  let trainNeighbors : Fin 2 → Tensor dimTwoTwo ℝ := fun j idx ↦
    if (idx 0 : ℕ) = 0 ∧ (idx 1 : ℕ) = 0 then (if j = 0 then 0 else 2) else 0
  let w₀ : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let A : Tensor (Fin.append (singleDim 1) dimTwoTwo) ℝ := fun ik ↦
    if (multiIdxRight (singleDim 1) dimTwoTwo ik 0 : ℕ) = 0 ∧
       (multiIdxRight (singleDim 1) dimTwoTwo ik 1 : ℕ) = 0 then 1 else 0
  let b : Tensor (singleDim 1) ℝ := fun _ ↦ 3
  let neighborEmbeddings : Fin 2 → Tensor (singleDim 1) ℝ := fun j ↦
    mulVec A (trainNeighbors j) + b
  have hd0 : dimTwoTwo 0 = 2 := by simp [dimTwoTwo_def]
  have hd1 : dimTwoTwo 1 = 2 := by simp [dimTwoTwo_def]
  let e : Fin 2 × Fin 2 ≃ MultiIdx dimTwoTwo :=
    { toFun := fun ac r ↦
        if hr : r = 0 then Fin.cast (hr ▸ hd0.symm) ac.1
        else
          have hr1 : r = 1 := Fin.ext (by have := Fin.val_ne_of_ne hr; omega)
          Fin.cast (hr1 ▸ hd1.symm) ac.2
      invFun := fun idx ↦ (Fin.cast hd0 (idx 0), Fin.cast hd1 (idx 1))
      left_inv := fun ⟨a, c⟩ ↦ by ext <;> simp
      right_inv := fun idx ↦ by
        ext r
        fin_cases r <;> simp }
  have he0 : ∀ a c : Fin 2, (e (a, c) 0 : ℕ) = a.1 := fun a c ↦ by simp [e]
  have he1 : ∀ a c : Fin 2, (e (a, c) 1 : ℕ) = c.1 := fun a c ↦ by simp [e]
  have hG_eq : localGramMatrix xt trainNeighbors = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j l
    have hsum : ∀ f : MultiIdx dimTwoTwo → ℝ,
        (∑ idx : MultiIdx dimTwoTwo, f idx) =
          f (e (0, 0)) + f (e (0, 1)) + f (e (1, 0)) + f (e (1, 1)) := by
      intro f
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      ring
    fin_cases j <;> fin_cases l <;>
      simp only [localGramMatrix_apply, Matrix.frobeniusInner_def, hsum, xt, trainNeighbors,
        he0, he1, Pi.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.val_zero, Fin.val_one] <;>
      norm_num
  have hG : (localGramMatrix xt trainNeighbors).PosDef := by
    rw [hG_eq]
    have h0 : localGramMatrix (0 : Tensor dimTwoTwo ℝ)
        (fun _ : Fin 2 ↦ (0 : Tensor dimTwoTwo ℝ)) = 0 := by
      ext j l; simp [localGramMatrix_apply]
    have hpd := posDef_localGramMatrix_add_smul_one (0 : Tensor dimTwoTwo ℝ)
      (fun _ : Fin 2 ↦ (0 : Tensor dimTwoTwo ℝ)) (reg := 2) (by positivity)
    simpa [h0] using hpd
  have hw₀ : onesVec 2 ⬝ᵥ w₀ = 1 := by
    simp [dotProduct, onesVec_apply, w₀]
  have horth : ∀ j : Fin 2,
      frobeniusInner (xt - ∑ q : Fin 2, w₀ q • trainNeighbors q)
        (trainNeighbors j - ∑ q : Fin 2, w₀ q • trainNeighbors q) = 0 := by
    intro j
    rw [Matrix.frobeniusInner_def]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, xt, trainNeighbors, w₀]
    simp only [Fin.sum_univ_two]
    by_cases h0 : (idx 0 : ℕ) = 0
    · by_cases h1 : (idx 1 : ℕ) = 0
      · simp [h0, h1]
      · simp [h0, h1]
    · simp [h0]
  have hker : mulVec A (xt - ∑ j : Fin 2, w₀ j • trainNeighbors j) = 0 := by
    ext i
    rw [EinsteinTensor.mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    simp only [A, multiIdxRight_multiIdxAppend, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, xt, trainNeighbors, w₀]
    simp only [Fin.sum_univ_two]
    by_cases h : (idx 0 : ℕ) = 0 ∧ (idx 1 : ℕ) = 0
    · rcases h with ⟨h0, h1⟩
      simp [h0, h1]
    · simp [h]
  have hrepro := (lleOutOfSampleEmbedding_orthogonal_affine_reproduction (by decide) hG hw₀ horth
    A b (fun _ ↦ rfl)).2 hker
  exact ⟨xt, trainNeighbors, w₀, A, b, neighborEmbeddings, hG, hw₀, horth, fun _ ↦ rfl,
    hker, hrepro⟩

end Papers.arxiv_2403_18171
