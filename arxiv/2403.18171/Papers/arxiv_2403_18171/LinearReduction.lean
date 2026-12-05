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

public import Papers.arxiv_2403_18171.EinsteinProperties
public import Papers.arxiv_2403_18171.TraceOptimization
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear and Multi-Weight Higher-Order Dimension Reduction via the Einstein Product

This module formalizes the linear and multi-weight higher-order tensor dimension reduction methods
via the Einstein product under standard Lean axioms, covering Gaussian and thresholded similarity
graphs, PCA-Einstein, ONPP-Einstein, Multi-weight ONPP, OLPP-Einstein, Multi-weight OLPP,
LPP-Einstein, and NPP-Einstein.

## Main declarations

* `Papers.arxiv_2403_18171.isSymm_gaussianWeightMatrix`,
  `Papers.arxiv_2403_18171.gaussianWeightMatrix_pos`,
  `Papers.arxiv_2403_18171.gaussianWeightMatrix_self`,
  `Papers.arxiv_2403_18171.gaussianWeightMatrix_le_one`,
  `Papers.arxiv_2403_18171.pos_rowSum_gaussianWeightMatrix`,
  `Papers.arxiv_2403_18171.posSemidef_graphLaplacian_gaussianWeightMatrix`,
  `Papers.arxiv_2403_18171.isSymm_gaussianThresholdWeightMatrix`,
  `Papers.arxiv_2403_18171.gaussianThresholdWeightMatrix_nonneg`,
  `Papers.arxiv_2403_18171.pos_rowSum_gaussianThresholdWeightMatrix`,
  `Papers.arxiv_2403_18171.posSemidef_graphLaplacian_gaussianThresholdWeightMatrix`:
  symmetry, positivity, unit diagonal, row-sum positivity, and graph-Laplacian positive
  semidefiniteness for dense and sparse thresholded Gaussian weight matrices.
* `Papers.arxiv_2403_18171.sub_meanTensor_eq_lastModeProd_centeringProj`,
  `Papers.arxiv_2403_18171.pcaObjective_mul_transpose_eq_frobeniusNorm_sub_meanTensor_sq`,
  `Papers.arxiv_2403_18171.pcaObjective_mul_transpose_eq_frobeniusNorm_lastModeProd_sq`,
  `Papers.arxiv_2403_18171.pcaObjective_mul_transpose_eq_trace`,
  `Papers.arxiv_2403_18171.pca_esvd_leftSingular_optimal`,
  `Papers.arxiv_2403_18171.pca_exists_leftSingular_maximizer`,
  `Papers.arxiv_2403_18171.pca_sampleSpace_gram_eigen_reduction`:
  centering mode-product identity, PCA-Einstein objective chain, global variance maximization by
  leading E-SVD left singular slices, and sample-space `n × n` Gram eigenproblem reduction.
* `Papers.arxiv_2403_18171.onppObjective_eq_frobeniusNorm_sq`,
  `Papers.arxiv_2403_18171.onppObjective_mul_transpose_eq_frobeniusNorm_sq`,
  `Papers.arxiv_2403_18171.onppObjective_mul_transpose_eq_trace`,
  `Papers.arxiv_2403_18171.onpp_esvd_leftSingular_optimal`,
  `Papers.arxiv_2403_18171.onpp_exists_leftSingular_minimizer`:
  ONPP-Einstein objective chain and global minimization by trailing E-SVD left singular slices.
* `Papers.arxiv_2403_18171.channelProjectedEmbedding`,
  `Papers.arxiv_2403_18171.multiWeightOnppObjective_channelProjectedEmbedding`,
  `Papers.arxiv_2403_18171.multiWeightOnpp_exists_channel_minimizer`,
  `Papers.arxiv_2403_18171.transpose_mul_ofChannelProjectors`,
  `Papers.arxiv_2403_18171.ofChannelProjectors_not_orthonormal_counterexample`:
  channel-wise projection decoupling, per-channel multi-weight ONPP global minimization, and the
  concatenated-projector scaling law `Pᵀ *_M P = c • I_d`.
* `Papers.arxiv_2403_18171.olppObjective_eq_frobeniusInner_lastModeProd`,
  `Papers.arxiv_2403_18171.olppObjective_mul_transpose_eq_trace`,
  `Papers.arxiv_2403_18171.olpp_exists_orthonormal_minimizer`,
  `Papers.arxiv_2403_18171.multiWeightOlppObjective_channelProjectedEmbedding`,
  `Papers.arxiv_2403_18171.multiWeightOlpp_exists_channel_minimizer`:
  OLPP-Einstein Laplacian quadratic-form and trace identities, global spectral minimization, and
  multi-weight OLPP channel decoupling and minimization.
* `Papers.arxiv_2403_18171.isPosSemidef_mul_lastModeProd_graphLaplacian_transpose`,
  `Papers.arxiv_2403_18171.isPosSemidef_mul_lastModeProd_degreeMatrix_transpose`,
  `Papers.arxiv_2403_18171.not_isPosDef_mul_lastModeProd_degreeMatrix_of_lt`,
  `Papers.arxiv_2403_18171.lpp_exists_genOrthonormal_minimizer`,
  `Papers.arxiv_2403_18171.multiWeightLpp_exists_channel_minimizer`:
  LPP-Einstein positive semidefiniteness, small-sample rank obstruction (`n < ∏ r, I r`), and
  generalized eigen-tensor global minimization.
* `Papers.arxiv_2403_18171.npp_constraint_iff`,
  `Papers.arxiv_2403_18171.npp_exists_genOrthonormal_minimizer`,
  `Papers.arxiv_2403_18171.multiWeightNpp_exists_channel_minimizer`,
  `Papers.arxiv_2403_18171.npp_displayed_transpose_order_counterexample`:
  NPP-Einstein covariance constraint equivalence, generalized eigen-tensor global minimization,
  and concrete non-symmetric row-stochastic counterexample for the transposed factor order.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2403.18171v3`), Section 4
(, lines 457--694, strictly ignoring `\iffalse...\fi` blocks):
* Gaussian and Gaussian-threshold similarity weights (lines 462--464).
* PCA-Einstein (, , lines 468--499).
* ONPP-Einstein (, , lines 501--533) and Multi-weight
  ONPP (lines 549--565).
* OLPP-Einstein (, lines 567--600) and Multi-weight OLPP (lines 617--627).
* LPP-Einstein (, , lines 628--652, 667).
* NPP-Einstein (, lines 669--693).

## Formalization notes

See `Papers/arxiv_2403_18171/README.md` (`## Formalization Notes`) for full details on two
Section 4 discrepancies verified here by genuine-carrier counterexamples:
1. **Multi-weight concatenated projector scaling**: When `c` per-channel projection tensors
   `P r` each satisfy `P_rᵀ *_m P_r = I_d`, the concatenated tensor `P = ofChannelProjectors P`
   satisfies `Pᵀ *_{m+1} P = c • I_d` (`transpose_mul_ofChannelProjectors`), which is distinct
   from `I_d` whenever `c ≥ 2` and `d ≥ 1` (`ofChannelProjectors_not_orthonormal_counterexample`),
   whereas applying `P r` independently to each channel `channelDataSlice X r` via
   `channelProjectedEmbedding P X` decouples the multi-weight objective into `c` independent
   orthonormal subproblems.
2. **NPP-Einstein transpose order**: For a non-symmetric weight matrix `W` (such as hollow
   row-stochastic LLE reconstruction weights), the reconstruction objective `onppObjective W`
   equals `trace (Pᵀ *_m (X ×_{m+1} lleMatrix W *_1 Xᵀ) *_m P)` with
   `lleMatrix W = (I_n - Wᵀ)(I_n - W)`, whereas the displayed factor `(I_n - W)(I_n - W)ᵀ` yields
   a strictly different trace value (`npp_displayed_transpose_order_counterexample`).
-/

public section

namespace Papers.arxiv_2403_18171

open Matrix EinsteinTensor

/-! ### 1. Gaussian and Sparse Threshold Similarity Matrices -/

section GaussianWeights

/-- The Gaussian similarity matrix `gaussianWeightMatrix X σ` is symmetric for any tensor dataset
`X` and bandwidth parameter `σ`. -/
theorem isSymm_gaussianWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) :
    (gaussianWeightMatrix X σ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gaussianWeightMatrix_apply, gaussianWeightMatrix_apply]
  have hsub : frontalSlice X j - frontalSlice X i = -(frontalSlice X i - frontalSlice X j) := by
    abel
  rw [hsub, frobeniusNorm_neg]

/-- Every entry of `gaussianWeightMatrix X σ` is strictly positive for nonzero bandwidth `σ ≠ 0`. -/
theorem gaussianWeightMatrix_pos {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (_hσ : σ ≠ 0) (i j : Fin n) :
    0 < gaussianWeightMatrix X σ i j := by
  rw [gaussianWeightMatrix_apply]
  exact Real.exp_pos _

/-- Diagonal self-similarity entries of `gaussianWeightMatrix X σ` equal `1` for nonzero
bandwidth `σ ≠ 0`. -/
theorem gaussianWeightMatrix_self {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (hσ : σ ≠ 0) (i : Fin n) :
    gaussianWeightMatrix X σ i i = 1 := by
  rw [gaussianWeightMatrix_apply, sub_self, frobeniusNorm_zero]
  have hzero : (0 : ℝ) ^ 2 / σ ^ 2 = 0 := (div_eq_iff (pow_ne_zero 2 hσ)).mpr (by ring)
  rw [hzero, neg_zero, Real.exp_zero]

/-- Every entry of `gaussianWeightMatrix X σ` is bounded above by `1`. -/
theorem gaussianWeightMatrix_le_one {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (i j : Fin n) :
    gaussianWeightMatrix X σ i j ≤ 1 := by
  rw [gaussianWeightMatrix_apply]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Every row sum of `gaussianWeightMatrix X σ` is strictly positive for nonzero bandwidth
`σ ≠ 0`. -/
theorem pos_rowSum_gaussianWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (hσ : σ ≠ 0) (i : Fin n) :
    0 < ∑ j : Fin n, gaussianWeightMatrix X σ i j := by
  have hle : gaussianWeightMatrix X σ i i ≤ ∑ j : Fin n, gaussianWeightMatrix X σ i j :=
    Finset.single_le_sum (fun j _ ↦ (gaussianWeightMatrix_pos X σ hσ i j).le) (Finset.mem_univ i)
  linarith [gaussianWeightMatrix_self X σ hσ i]

/-- The degree matrix of `gaussianWeightMatrix X σ` is positive definite for nonzero bandwidth
`σ ≠ 0`. -/
theorem posDef_degreeMatrix_gaussianWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (hσ : σ ≠ 0) :
    (degreeMatrix (gaussianWeightMatrix X σ)).PosDef :=
  posDef_degreeMatrix_of_pos (pos_rowSum_gaussianWeightMatrix X σ hσ)

/-- The combinatorial graph Laplacian of `gaussianWeightMatrix X σ` is positive semidefinite. -/
theorem posSemidef_graphLaplacian_gaussianWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) :
    (graphLaplacian (gaussianWeightMatrix X σ)).PosSemidef :=
  posSemidef_graphLaplacian (isSymm_gaussianWeightMatrix X σ)
    (fun i j ↦ by rw [gaussianWeightMatrix_apply]; exact (Real.exp_pos _).le)

/-- The sparse thresholded Gaussian matrix `gaussianThresholdWeightMatrix X σ τ` is symmetric. -/
theorem isSymm_gaussianThresholdWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ τ : ℝ) :
    (gaussianThresholdWeightMatrix X σ τ).IsSymm := by
  ext i j
  have hsym := congr_fun (congr_fun (isSymm_gaussianWeightMatrix X σ) i) j
  rw [Matrix.transpose_apply] at hsym
  rw [Matrix.transpose_apply, gaussianThresholdWeightMatrix_apply,
    gaussianThresholdWeightMatrix_apply, hsym]

/-- Every entry of `gaussianThresholdWeightMatrix X σ τ` is nonnegative for arbitrary
`σ, τ : ℝ`. -/
theorem gaussianThresholdWeightMatrix_nonneg {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ τ : ℝ) (i j : Fin n) :
    0 ≤ gaussianThresholdWeightMatrix X σ τ i j := by
  rw [gaussianThresholdWeightMatrix_apply]
  split_ifs
  · rw [gaussianWeightMatrix_apply]; exact (Real.exp_pos _).le
  · exact le_rfl

/-- Diagonal self-similarity entries of `gaussianThresholdWeightMatrix X σ τ` equal `1` whenever
`σ ≠ 0` and `τ ≤ 1`. -/
theorem gaussianThresholdWeightMatrix_self_of_le_one {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (hσ : σ ≠ 0) {τ : ℝ} (hτ : τ ≤ 1)
    (i : Fin n) :
    gaussianThresholdWeightMatrix X σ τ i i = 1 := by
  rw [gaussianThresholdWeightMatrix_apply, gaussianWeightMatrix_self X σ hσ, ite_eq_left_iff.mpr]
  intro hnot
  exact absurd hτ hnot

/-- Every row sum of `gaussianThresholdWeightMatrix X σ τ` is strictly positive when `σ ≠ 0` and
`τ ≤ 1`. -/
theorem pos_rowSum_gaussianThresholdWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (hσ : σ ≠ 0) {τ : ℝ} (hτ : τ ≤ 1)
    (i : Fin n) :
    0 < ∑ j : Fin n, gaussianThresholdWeightMatrix X σ τ i j := by
  have hle :
      gaussianThresholdWeightMatrix X σ τ i i ≤
        ∑ j : Fin n, gaussianThresholdWeightMatrix X σ τ i j :=
    Finset.single_le_sum (fun j _ ↦ gaussianThresholdWeightMatrix_nonneg X σ τ i j)
      (Finset.mem_univ i)
  linarith [gaussianThresholdWeightMatrix_self_of_le_one X σ hσ hτ i]

/-- The combinatorial graph Laplacian of `gaussianThresholdWeightMatrix X σ τ` is positive
semidefinite for arbitrary `σ, τ : ℝ`. -/
theorem posSemidef_graphLaplacian_gaussianThresholdWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ τ : ℝ) :
    (graphLaplacian (gaussianThresholdWeightMatrix X σ τ)).PosSemidef :=
  posSemidef_graphLaplacian (isSymm_gaussianThresholdWeightMatrix X σ τ)
    (gaussianThresholdWeightMatrix_nonneg X σ τ)

end GaussianWeights

/-! ### 2. Higher-Order PCA via the Einstein Product (PCA-Einstein) -/

section PCAEinstein

/-- Subtracting `meanTensor X` equals right last-mode contraction with `centeringProj (Fin n)`
for all sample counts `n : ℕ`. -/
theorem sub_meanTensor_eq_lastModeProd_centeringProj {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    X - meanTensor X = lastModeProd X (centeringProj (Fin n)) := by
  rw [← ofFrontalSlices_frontalSlice (X - meanTensor X),
    ← ofFrontalSlices_frontalSlice (lastModeProd X (centeringProj (Fin n)))]
  congr 1
  funext i
  rw [frontalSlice_sub, frontalSlice_meanTensor, frontalSlice_lastModeProd]
  have hterm : ∀ j : Fin n,
      centeringProj (Fin n) i j • frontalSlice X j =
        (if i = j then frontalSlice X j else 0) - (n : ℝ)⁻¹ • frontalSlice X j := fun j ↦ by
    rw [centeringProj_apply, Fintype.card_fin, sub_smul]
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i (frontalSlice X),
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h, ← Finset.smul_sum]

/-- The PCA objective on `Y` equals the squared Frobenius norm of the centered tensor
`Y - meanTensor Y`. -/
theorem pcaObjective_eq_frobeniusNorm_sub_meanTensor_sq {l n : ℕ} {J : Fin l → ℕ}
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    pcaObjective Y = frobeniusNorm (Y - meanTensor Y) ^ 2 := by
  rw [pcaObjective_def, frobeniusNorm_sq_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [frontalSlice_sub, frontalSlice_meanTensor]

/-- The PCA objective on `Y` equals `‖lastModeProd Y (centeringProj (Fin n))‖_F^2`. -/
theorem pcaObjective_eq_frobeniusNorm_lastModeProd_sq {l n : ℕ} {J : Fin l → ℕ}
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    pcaObjective Y = frobeniusNorm (lastModeProd Y (centeringProj (Fin n))) ^ 2 := by
  rw [pcaObjective_eq_frobeniusNorm_sub_meanTensor_sq,
    sub_meanTensor_eq_lastModeProd_centeringProj]

/-- Linear projection commutes with sample-mean tensor formation. -/
theorem meanTensor_mul_transpose {m d n : ℕ} {I : Fin m → ℕ}
    (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    meanTensor (mul (transpose P) X) = mul (transpose P) (meanTensor X) := by
  rw [← ofFrontalSlices_frontalSlice (meanTensor (mul (transpose P) X)),
    ← ofFrontalSlices_frontalSlice (mul (transpose P) (meanTensor X))]
  congr 1
  funext i
  rw [frontalSlice_meanTensor, frontalSlice_mul, frontalSlice_meanTensor,
    EinsteinTensor.mulVec_smul]
  congr 1
  have hsum : ∀ s : Finset (Fin n),
      mulVec (transpose P) (∑ j ∈ s, frontalSlice X j) =
        ∑ j ∈ s, mulVec (transpose P) (frontalSlice X j) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, EinsteinTensor.mulVec_add, ih]
  rw [hsum]; exact Finset.sum_congr rfl fun j _ ↦ frontalSlice_mul (transpose P) X j

/-- Slice-by-slice variance expansion for a linear projection `Y = Pᵀ *_m X`. -/
theorem pcaObjective_mul_transpose_eq_sum_frobeniusNorm_sq {m d n : ℕ} {I : Fin m → ℕ}
    (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    pcaObjective (mul (transpose P) X) =
      ∑ i : Fin n,
        frobeniusNorm (mulVec (transpose P) (frontalSlice X i - frontalSlice (meanTensor X) i)) ^
          2 := by
  rw [pcaObjective_eq_frobeniusNorm_sub_meanTensor_sq, meanTensor_mul_transpose,
    frobeniusNorm_sq_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub :
      frontalSlice (mul (transpose P) X - mul (transpose P) (meanTensor X)) i =
        mulVec (transpose P) (frontalSlice X i - frontalSlice (meanTensor X) i) := by
    have heq : frontalSlice X i =
        frontalSlice X i - frontalSlice (meanTensor X) i + frontalSlice (meanTensor X) i := by
      abel
    rw [frontalSlice_sub, frontalSlice_mul, frontalSlice_mul]
    conv_lhs => rw [heq, EinsteinTensor.mulVec_add]
    abel
  rw [hsub]

/-- Norm form of the PCA-Einstein objective in terms of the centered data tensor
`X - meanTensor X`. -/
theorem pcaObjective_mul_transpose_eq_frobeniusNorm_sub_meanTensor_sq {m d n : ℕ}
    {I : Fin m → ℕ} (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    pcaObjective (mul (transpose P) X) =
      frobeniusNorm (mul (transpose P) (X - meanTensor X)) ^ 2 := by
  rw [pcaObjective_eq_frobeniusNorm_lastModeProd_sq, ← mul_lastModeProd,
    ← sub_meanTensor_eq_lastModeProd_centeringProj]

/-- Norm form of the PCA-Einstein objective via `lastModeProd X (centeringProj (Fin n))`. -/
theorem pcaObjective_mul_transpose_eq_frobeniusNorm_lastModeProd_sq {m d n : ℕ}
    {I : Fin m → ℕ} (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    pcaObjective (mul (transpose P) X) =
      frobeniusNorm (mul (transpose P) (lastModeProd X (centeringProj (Fin n)))) ^ 2 := by
  rw [pcaObjective_mul_transpose_eq_frobeniusNorm_sub_meanTensor_sq,
    sub_meanTensor_eq_lastModeProd_centeringProj]

/-- Idempotence and symmetry collapse the centered covariance Gram tensor
`(X ×_{m+1} H) *_1 (X ×_{m+1} H)ᵀ` to `X ×_{m+1} H *_1 Xᵀ`. -/
theorem mul_lastModeProd_centeringProj_transpose_self {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    mul (lastModeProd X (centeringProj (Fin n)))
        (transpose (lastModeProd X (centeringProj (Fin n)))) =
      mul (lastModeProd X (centeringProj (Fin n))) (transpose X) := by
  have hfac := (mode_congruence_transpose_and_gram_factorization X
    (centeringProj (Fin n)) (centeringProj (Fin n))).2
  rw [isSymm_centeringProj (Fin n), centeringProj_mul_centeringProj (Fin n)] at hfac
  exact hfac.symm

/-- Trace quadratic-form representation of the PCA-Einstein objective. -/
theorem pcaObjective_mul_transpose_eq_trace {m d n : ℕ} {I : Fin m → ℕ}
    (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    pcaObjective (mul (transpose P) X) = trace (mul (mul (transpose P)
      (mul (lastModeProd X (centeringProj (Fin n))) (transpose X))) P) := by
  rw [pcaObjective_mul_transpose_eq_frobeniusNorm_lastModeProd_sq,
    frobeniusNorm_sq_transpose_mul_eq_trace, mul_lastModeProd_centeringProj_transpose_self]

/-- Spectral upper bound on the PCA-Einstein variance objective over orthonormal projection
tensors `P`. -/
theorem pcaObjective_mul_transpose_le_sum_eigenvalues₀ {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    pcaObjective (mul (transpose P) X) ≤
      ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv
          (mul (lastModeProd X (centeringProj (Fin n))) (transpose X))).mp
          (isSymmetric_mul_lastModeProd_transpose X
            (isSymm_centeringProj (Fin n)))).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  rw [pcaObjective_mul_transpose_eq_trace]
  exact trace_le_sum_symmEigenvalues₀ hd
    (isSymmetric_mul_lastModeProd_transpose X (isSymm_centeringProj (Fin n))) hP

/-- Given any E-SVD of the centered tensor `X - meanTensor X`, assembling `P` from the `d` leading
left singular slices produces an orthonormal projection tensor whose slices are eigen-tensors of
`mul (lastModeProd X (centeringProj (Fin n))) (transpose X)` and which globally maximizes
`pcaObjective (mul (transpose P') X)` over all orthonormal `P'`. -/
theorem pca_esvd_leftSingular_optimal {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r)
    {X : Tensor (Fin.append I (singleDim n)) ℝ}
    {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append (singleDim n) (singleDim n)) ℝ}
    {σ : Fin (min (∏ r, I r) (∏ s, singleDim n s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_anti : Antitone σ)
    (hZ : X - meanTensor X = mul (mul U (rectDiagTensor I (singleDim n) σ)) (transpose V)) :
    let P : Tensor (Fin.append I (singleDim d)) ℝ :=
      ofFrontalSlices fun r : Fin d ↦
        colSlice U ((colMajorEquiv I).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
    mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair (mul (lastModeProd X (centeringProj (Fin n))) (transpose X))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd X (centeringProj (Fin n))) (transpose X))).mp
            (isSymmetric_mul_lastModeProd_transpose X
              (isSymm_centeringProj (Fin n)))).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      pcaObjective (mul (transpose P) X) =
        ∑ r : Fin d,
          (if h : r.1 < min (∏ i, I i) (∏ j, singleDim n j) then σ ⟨r.1, h⟩ ^ 2 else 0) ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (transpose P') P' = id (singleDim d) ℝ →
          pcaObjective (mul (transpose P') X) ≤ pcaObjective (mul (transpose P) X)) := by
  intro P
  have hZ' : lastModeProd X (centeringProj (Fin n)) =
      mul (mul U (rectDiagTensor I (singleDim n) σ)) (transpose V) := by
    rwa [← sub_meanTensor_eq_lastModeProd_centeringProj]
  obtain ⟨hP_orth, _, heig_Z, hval_sv, _, hmax⟩ :=
    esvd_leftSingular_max_attainment hd hU hV hσ_nn hσ_anti hZ'
  have hgram : mul (lastModeProd X (centeringProj (Fin n)))
      (transpose (lastModeProd X (centeringProj (Fin n)))) =
      mul (lastModeProd X (centeringProj (Fin n))) (transpose X) :=
    mul_lastModeProd_centeringProj_transpose_self X
  refine ⟨hP_orth, fun r ↦ ?_, ?_, fun P' hP' ↦ ?_⟩
  · obtain ⟨hne, heq⟩ := isEigenpair_iff.mp (heig_Z r)
    refine isEigenpair_iff.mpr ⟨hne, ?_⟩
    conv_lhs => rw [← hgram]
    rw [heq]; congr
  · rw [pcaObjective_mul_transpose_eq_frobeniusNorm_lastModeProd_sq]; exact hval_sv
  · rw [pcaObjective_mul_transpose_eq_frobeniusNorm_lastModeProd_sq,
      pcaObjective_mul_transpose_eq_frobeniusNorm_lastModeProd_sq]
    exact hmax P' hP'

/-- Existence of a global PCA-Einstein maximizer constructed from the `d` leading left singular
slices of `X - meanTensor X`. -/
theorem pca_exists_leftSingular_maximizer {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    ∃ (U : Tensor (Fin.append I I) ℝ)
      (V : Tensor (Fin.append (singleDim n) (singleDim n)) ℝ)
      (σ : Fin (min (∏ r, I r) (∏ s, singleDim n s)) → ℝ),
      IsUnitary U ∧ IsUnitary V ∧ (∀ t, 0 ≤ σ t) ∧ Antitone σ ∧
      X - meanTensor X = mul (mul U (rectDiagTensor I (singleDim n) σ)) (transpose V) ∧
      let P : Tensor (Fin.append I (singleDim d)) ℝ :=
        ofFrontalSlices fun r : Fin d ↦
          colSlice U ((colMajorEquiv I).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
      mul (transpose P) P = id (singleDim d) ℝ ∧
        (∀ r : Fin d,
          IsEigenpair (mul (lastModeProd X (centeringProj (Fin n))) (transpose X))
            (((isSymmetric_iff_isHermitian_unfoldEquiv
              (mul (lastModeProd X (centeringProj (Fin n))) (transpose X))).mp
              (isSymmetric_mul_lastModeProd_transpose X
                (isSymm_centeringProj (Fin n)))).eigenvalues₀
              ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
            (frontalSlice P r)) ∧
        pcaObjective (mul (transpose P) X) =
          ∑ r : Fin d,
            (if h : r.1 < min (∏ i, I i) (∏ j, singleDim n j) then σ ⟨r.1, h⟩ ^ 2 else 0) ∧
        (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
          mul (transpose P') P' = id (singleDim d) ℝ →
            pcaObjective (mul (transpose P') X) ≤ pcaObjective (mul (transpose P) X)) := by
  obtain ⟨U, V, σ, hU, hV, hσ_nn, hσ_anti, _, hZ, _⟩ := exists_esvd (X - meanTensor X)
  exact ⟨U, V, σ, hU, hV, hσ_nn, hσ_anti, hZ,
    pca_esvd_leftSingular_optimal hd hU hV hσ_nn hσ_anti hZ⟩

/-- Sample-space `n × n` Gram eigenproblem reduction for PCA-Einstein: if `(lam, p)` is an
eigenpair of `mul (lastModeProd X (centeringProj (Fin n))) (transpose X)`, then
`z := singleDimVecEquiv ℝ n (mulVec (transpose X) p)` satisfies
`(unfoldMatrix ℝ n n (mul (transpose X) X) * centeringProj (Fin n)) *ᵥ z = lam • z`, and for
`lam ≠ 0`, `z ≠ 0` and `p` is recovered from `mulVec (transpose X) p` via
`p = lam⁻¹ • mulVec (lastModeProd X (centeringProj (Fin n))) (mulVec (transpose X) p)`. -/
theorem pca_sampleSpace_gram_eigen_reduction {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) {lam : ℝ} {p : Tensor I ℝ}
    (hp : IsEigenpair (mul (lastModeProd X (centeringProj (Fin n))) (transpose X)) lam p) :
    let z : Fin n → ℝ := singleDimVecEquiv ℝ n (mulVec (transpose X) p)
    (unfoldMatrix ℝ n n (mul (transpose X) X) * centeringProj (Fin n)) *ᵥ z = lam • z ∧
      (lam ≠ 0 → z ≠ 0 ∧
        p = lam⁻¹ • mulVec (lastModeProd X (centeringProj (Fin n))) (mulVec (transpose X) p)) :=
  by
  intro z
  obtain ⟨hp_ne, hp_eq⟩ := isEigenpair_iff.mp hp
  have hten :
      mulVec (mul (transpose X) (lastModeProd X (centeringProj (Fin n))))
        (mulVec (transpose X) p) = lam • mulVec (transpose X) p := by
    calc mulVec (mul (transpose X) (lastModeProd X (centeringProj (Fin n))))
          (mulVec (transpose X) p)
        = mulVec (transpose X)
            (mulVec (mul (lastModeProd X (centeringProj (Fin n))) (transpose X)) p) := by
          rw [EinsteinTensor.mulVec_mulVec, EinsteinTensor.mulVec_mulVec,
            EinsteinTensor.mul_assoc]
      _ = lam • mulVec (transpose X) p := by rw [hp_eq, EinsteinTensor.mulVec_smul]
  have hunf :
      unfoldMatrix ℝ n n (mul (transpose X) (lastModeProd X (centeringProj (Fin n)))) =
        unfoldMatrix ℝ n n (mul (transpose X) X) * centeringProj (Fin n) := by
    rw [unfoldMatrix_transpose_mul_slice, unfoldSliceMatrix_lastModeProd,
      unfoldMatrix_transpose_mul_slice, Matrix.mul_assoc, isSymm_centeringProj (Fin n)]
  have hmat :
      (unfoldMatrix ℝ n n (mul (transpose X) X) * centeringProj (Fin n)) *ᵥ z = lam • z := by
    rw [← hunf, ← singleDimVecEquiv_mulVec, hten, map_smul]
  refine ⟨hmat, fun hlam ↦ ⟨?_, ?_⟩⟩
  · intro hz0
    have hzt0 : mulVec (transpose X) p = 0 :=
      (singleDimVecEquiv ℝ n).injective (hz0.trans (map_zero _).symm)
    have hlp : lam • p = 0 := by
      rw [← hp_eq, ← EinsteinTensor.mulVec_mulVec, hzt0, EinsteinTensor.mulVec_zero]
    rcases smul_eq_zero.mp hlp with h0 | hp0
    · exact hlam h0
    · exact hp_ne hp0
  · rw [EinsteinTensor.mulVec_mulVec, hp_eq, smul_smul, inv_mul_cancel₀ hlam, one_smul]

end PCAEinstein

/-! ### 3. Higher-Order ONPP (ONPP-Einstein) and Multi-Weight ONPP -/

section ONPPEinstein

/-- The ONPP reconstruction objective on `Y` equals `‖lastModeProd Y (1 - W)‖_F^2`. -/
theorem onppObjective_eq_frobeniusNorm_sq {l n : ℕ} {J : Fin l → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    onppObjective W Y = frobeniusNorm (lastModeProd Y (1 - W)) ^ 2 := by
  rw [onppObjective_def, frobeniusNorm_sq_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hslice :
      frontalSlice (lastModeProd Y (1 - W)) i =
        frontalSlice Y i - ∑ j : Fin n, W i j • frontalSlice Y j := by
    rw [frontalSlice_lastModeProd]
    have hterm : ∀ j : Fin n,
        (1 - W) i j • frontalSlice Y j =
          (if i = j then frontalSlice Y j else 0) - W i j • frontalSlice Y j := fun j ↦ by
      rw [Matrix.sub_apply, Matrix.one_apply, sub_smul]
      by_cases hij : i = j <;> simp [hij]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i (frontalSlice Y),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  rw [hslice]

/-- Norm form of ONPP-Einstein via `lastModeProd (mul (transpose P) X) (1 - W)`. -/
theorem onppObjective_mul_transpose_eq_lastModeProd_sq {m d n : ℕ} {I : Fin m → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    onppObjective W (mul (transpose P) X) =
      frobeniusNorm (lastModeProd (mul (transpose P) X) (1 - W)) ^ 2 :=
  onppObjective_eq_frobeniusNorm_sq W (mul (transpose P) X)

/-- Norm form of ONPP-Einstein via `mul (transpose P) (lastModeProd X (1 - W))`. -/
theorem onppObjective_mul_transpose_eq_frobeniusNorm_sq {m d n : ℕ} {I : Fin m → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    onppObjective W (mul (transpose P) X) =
      frobeniusNorm (mul (transpose P) (lastModeProd X (1 - W))) ^ 2 := by
  rw [onppObjective_eq_frobeniusNorm_sq, ← mul_lastModeProd]

/-- Factorization identifying `(X ×_{m+1} (1 - W)) *_1 (X ×_{m+1} (1 - W))ᵀ` with
`X ×_{m+1} lleMatrix W *_1 Xᵀ`. -/
theorem mul_lastModeProd_one_sub_transpose_eq_lleMatrix {m n : ℕ} {I : Fin m → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    mul (lastModeProd X (1 - W)) (transpose (lastModeProd X (1 - W))) =
      mul (lastModeProd X (lleMatrix W)) (transpose X) := by
  have hfac := (mode_congruence_transpose_and_gram_factorization X (lleMatrix W) (1 - W)ᵀ).2
  rw [Matrix.transpose_transpose, ← lleMatrix_eq_sub_transpose_mul_sub W] at hfac
  exact hfac.symm

/-- Trace quadratic-form representation of ONPP-Einstein via `lleMatrix W`. -/
theorem onppObjective_mul_transpose_eq_trace {m d n : ℕ} {I : Fin m → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    onppObjective W (mul (transpose P) X) =
      trace (mul (mul (transpose P) (mul (lastModeProd X (lleMatrix W)) (transpose X))) P) := by
  rw [onppObjective_mul_transpose_eq_frobeniusNorm_sq, frobeniusNorm_sq_transpose_mul_eq_trace,
    mul_lastModeProd_one_sub_transpose_eq_lleMatrix]

/-- Spectral lower bound on the ONPP-Einstein objective over orthonormal projection tensors
`P`. -/
theorem sum_eigenvaluesInc_le_onppObjective_mul_transpose {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv
          (mul (lastModeProd X (lleMatrix W)) (transpose X))).mp
          (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W))).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ≤
      onppObjective W (mul (transpose P) X) := by
  rw [onppObjective_mul_transpose_eq_trace]
  exact sum_symmEigenvaluesInc_le_trace hd
    (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W)) hP

/-- Given any E-SVD of `lastModeProd X (1 - W)`, assembling `P` from the `d` trailing left
singular slices produces an orthonormal projection tensor whose slices are eigen-tensors of
`mul (lastModeProd X (lleMatrix W)) (transpose X)` and which globally minimizes
`onppObjective W (mul (transpose P') X)` over all orthonormal `P'`. -/
theorem onpp_esvd_leftSingular_optimal {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {X : Tensor (Fin.append I (singleDim n)) ℝ}
    {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append (singleDim n) (singleDim n)) ℝ}
    {σ : Fin (min (∏ r, I r) (∏ s, singleDim n s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_anti : Antitone σ)
    (hZ : lastModeProd X (1 - W) = mul (mul U (rectDiagTensor I (singleDim n) σ)) (transpose V)) :
    let P : Tensor (Fin.append I (singleDim d)) ℝ :=
      ofFrontalSlices fun r : Fin d ↦
        colSlice U ((colMajorEquiv I).symm (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩))
    mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair (mul (lastModeProd X (lleMatrix W)) (transpose X))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd X (lleMatrix W)) (transpose X))).mp
            (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W))).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      onppObjective W (mul (transpose P) X) =
        ∑ r : Fin d,
          (if h : (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1 <
              min (∏ i, I i) (∏ j, singleDim n j) then
            σ ⟨(Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1, h⟩ ^ 2
          else 0) ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (transpose P') P' = id (singleDim d) ℝ →
          onppObjective W (mul (transpose P) X) ≤ onppObjective W (mul (transpose P') X)) := by
  intro P
  obtain ⟨hP_orth, _, heig_Z, hval_sv, _, hmin⟩ :=
    esvd_leftSingular_min_attainment hd hU hV hσ_nn hσ_anti hZ
  have hgram :
      mul (lastModeProd X (1 - W)) (transpose (lastModeProd X (1 - W))) =
        mul (lastModeProd X (lleMatrix W)) (transpose X) :=
    mul_lastModeProd_one_sub_transpose_eq_lleMatrix W X
  refine ⟨hP_orth, fun r ↦ ?_, ?_, fun P' hP' ↦ ?_⟩
  · obtain ⟨hne, heq⟩ := isEigenpair_iff.mp (heig_Z r)
    refine isEigenpair_iff.mpr ⟨hne, ?_⟩
    conv_lhs => rw [← hgram]
    rw [heq]; congr
  · rw [onppObjective_mul_transpose_eq_frobeniusNorm_sq]; exact hval_sv
  · rw [onppObjective_mul_transpose_eq_frobeniusNorm_sq,
      onppObjective_mul_transpose_eq_frobeniusNorm_sq]
    exact hmin P' hP'

/-- Existence of a global ONPP-Einstein minimizer constructed from the `d` trailing left singular
slices of `lastModeProd X (1 - W)`. -/
theorem onpp_exists_leftSingular_minimizer {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    ∃ (U : Tensor (Fin.append I I) ℝ)
      (V : Tensor (Fin.append (singleDim n) (singleDim n)) ℝ)
      (σ : Fin (min (∏ r, I r) (∏ s, singleDim n s)) → ℝ),
      IsUnitary U ∧ IsUnitary V ∧ (∀ t, 0 ≤ σ t) ∧ Antitone σ ∧
      lastModeProd X (1 - W) = mul (mul U (rectDiagTensor I (singleDim n) σ)) (transpose V) ∧
      let P : Tensor (Fin.append I (singleDim d)) ℝ :=
        ofFrontalSlices fun r : Fin d ↦
          colSlice U ((colMajorEquiv I).symm (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩))
      mul (transpose P) P = id (singleDim d) ℝ ∧
        (∀ r : Fin d,
          IsEigenpair (mul (lastModeProd X (lleMatrix W)) (transpose X))
            (((isSymmetric_iff_isHermitian_unfoldEquiv
              (mul (lastModeProd X (lleMatrix W)) (transpose X))).mp
              (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W))).eigenvaluesInc
              ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
            (frontalSlice P r)) ∧
        onppObjective W (mul (transpose P) X) =
          ∑ r : Fin d,
            (if h : (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1 <
                min (∏ i, I i) (∏ j, singleDim n j) then
              σ ⟨(Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1, h⟩ ^ 2
            else 0) ∧
        (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
          mul (transpose P') P' = id (singleDim d) ℝ →
            onppObjective W (mul (transpose P) X) ≤ onppObjective W (mul (transpose P') X)) := by
  obtain ⟨U, V, σ, hU, hV, hσ_nn, hσ_anti, _, hZ, _⟩ := exists_esvd (lastModeProd X (1 - W))
  exact ⟨U, V, σ, hU, hV, hσ_nn, hσ_anti, hZ,
    onpp_esvd_leftSingular_optimal hd hU hV hσ_nn hσ_anti hZ⟩

/-- Per-channel projected embedding assembling `mul (transpose (P r)) (channelDataSlice X r)`
across all channels `r : Fin c` and samples `i : Fin n`. -/
def channelProjectedEmbedding {m c d n : ℕ} {I : Fin m → ℕ}
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) :
    Tensor (Fin.append (Fin.append (singleDim d) (singleDim c)) (singleDim n)) ℝ :=
  ofFrontalSlices fun i ↦
    ofFrontalSlices fun r ↦ frontalSlice (mul (transpose (P r)) (channelDataSlice X r)) i

/-- Definitional expansion of `channelProjectedEmbedding`. -/
theorem channelProjectedEmbedding_def {m c d n : ℕ} {I : Fin m → ℕ}
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) :
    channelProjectedEmbedding P X =
      ofFrontalSlices fun i ↦
        ofFrontalSlices fun r ↦ frontalSlice (mul (transpose (P r)) (channelDataSlice X r)) i
    := by rfl

/-- Extracting the `r`-th channel slice of `channelProjectedEmbedding P X` yields
`mul (transpose (P r)) (channelDataSlice X r)`. -/
@[simp, grind =]
theorem channelDataSlice_channelProjectedEmbedding {m c d n : ℕ} {I : Fin m → ℕ}
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) (r : Fin c) :
    channelDataSlice (channelProjectedEmbedding P X) r =
      mul (transpose (P r)) (channelDataSlice X r) := by
  rw [channelDataSlice_def, channelProjectedEmbedding_def]
  simp only [frontalSlice_ofFrontalSlices, ofFrontalSlices_frontalSlice]

/-- The multi-weight ONPP objective decomposes into the sum of per-channel `onppObjective`
terms. -/
theorem multiWeightOnppObjective_eq_sum_onppObjective {l c n : ℕ} {J : Fin l → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append (Fin.append J (singleDim c)) (singleDim n)) ℝ) :
    multiWeightOnppObjective W Y =
      ∑ r : Fin c, onppObjective (W r) (channelDataSlice Y r) := by
  rw [multiWeightOnppObjective_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [onppObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [frontalSlice_channelDataSlice]

/-- Decoupling of `multiWeightOnppObjective` across channels under `channelProjectedEmbedding`. -/
theorem multiWeightOnppObjective_channelProjectedEmbedding {m c d n : ℕ} {I : Fin m → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) :
    multiWeightOnppObjective W (channelProjectedEmbedding P X) =
      ∑ r : Fin c, onppObjective (W r) (mul (transpose (P r)) (channelDataSlice X r)) := by
  rw [multiWeightOnppObjective_eq_sum_onppObjective]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [channelDataSlice_channelProjectedEmbedding]

/-- Global minimization of `multiWeightOnppObjective` over per-channel orthonormal projector
families via the trailing `d` E-SVD left singular slices in each channel. -/
theorem multiWeightOnpp_exists_channel_minimizer {m c d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ s, I s)
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) :
    ∃ P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
      (∀ r : Fin c, mul (transpose (P r)) (P r) = id (singleDim d) ℝ) ∧
      (∀ r : Fin c, ∀ k : Fin d,
        IsEigenpair
          (mul (lastModeProd (channelDataSlice X r) (lleMatrix (W r)))
            (transpose (channelDataSlice X r)))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd (channelDataSlice X r) (lleMatrix (W r)))
              (transpose (channelDataSlice X r)))).mp
            (isSymmetric_mul_lastModeProd_transpose (channelDataSlice X r)
              (isSymm_lleMatrix (W r)))).eigenvaluesInc
            ⟨k.1, lt_of_lt_of_le k.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice (P r) k)) ∧
      (∀ P' : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
        (∀ r : Fin c, mul (transpose (P' r)) (P' r) = id (singleDim d) ℝ) →
          multiWeightOnppObjective W (channelProjectedEmbedding P X) ≤
            multiWeightOnppObjective W (channelProjectedEmbedding P' X)) := by
  classical
  have hex : ∀ r : Fin c,
      ∃ Pr : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (transpose Pr) Pr = id (singleDim d) ℝ ∧
        (∀ k : Fin d,
          IsEigenpair
            (mul (lastModeProd (channelDataSlice X r) (lleMatrix (W r)))
              (transpose (channelDataSlice X r)))
            (((isSymmetric_iff_isHermitian_unfoldEquiv
              (mul (lastModeProd (channelDataSlice X r) (lleMatrix (W r)))
                (transpose (channelDataSlice X r)))).mp
              (isSymmetric_mul_lastModeProd_transpose (channelDataSlice X r)
                (isSymm_lleMatrix (W r)))).eigenvaluesInc
              ⟨k.1, lt_of_lt_of_le k.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
            (frontalSlice Pr k)) ∧
        (∀ P'r : Tensor (Fin.append I (singleDim d)) ℝ,
          mul (transpose P'r) P'r = id (singleDim d) ℝ →
            onppObjective (W r) (mul (transpose Pr) (channelDataSlice X r)) ≤
              onppObjective (W r) (mul (transpose P'r) (channelDataSlice X r))) := fun r ↦ by
    obtain ⟨U, V, σ, _, _, _, _, _, hP_orth, heig, _, hmin⟩ :=
      onpp_exists_leftSingular_minimizer hd (W r) (channelDataSlice X r)
    exact ⟨_, hP_orth, heig, hmin⟩
  refine ⟨fun r ↦ (hex r).choose, fun r ↦ (hex r).choose_spec.1,
    fun r ↦ (hex r).choose_spec.2.1, fun P' hP' ↦ ?_⟩
  rw [multiWeightOnppObjective_channelProjectedEmbedding,
    multiWeightOnppObjective_channelProjectedEmbedding]
  exact Finset.sum_le_sum fun r _ ↦ (hex r).choose_spec.2.2 (P' r) (hP' r)

/-- The Gram tensor of `ofChannelProjectors P` equals the sum of the per-channel Gram tensors
`∑ r : Fin c, mul (transpose (P r)) (P r)`. -/
theorem transpose_mul_ofChannelProjectors_eq_sum {m c d : ℕ} {I : Fin m → ℕ}
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ) :
    mul (transpose (ofChannelProjectors P)) (ofChannelProjectors P) =
      ∑ r : Fin c, mul (transpose (P r)) (P r) := by
  funext uv
  rw [ ← multiIdxAppend_left_right (singleDim d) (singleDim d) uv]
  set u := multiIdxLeft (singleDim d) (singleDim d) uv
  set v := multiIdxRight (singleDim d) (singleDim d) uv
  have hu : u = fun _ ↦ u 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  have hv : v = fun _ ↦ v 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  rw [mul_apply_multiIdxAppend, Finset.sum_apply]
  have hsplit :
      (∑ ir : MultiIdx (Fin.append I (singleDim c)),
        transpose (ofChannelProjectors P)
            (multiIdxAppend (singleDim d) (Fin.append I (singleDim c)) u ir) *
          ofChannelProjectors P
            (multiIdxAppend (Fin.append I (singleDim c)) (singleDim d) ir v)) =
      ∑ p : MultiIdx I × MultiIdx (singleDim c),
        transpose (ofChannelProjectors P)
            (multiIdxAppend (singleDim d) (Fin.append I (singleDim c)) u
              (multiIdxAppend I (singleDim c) p.1 p.2)) *
          ofChannelProjectors P
            (multiIdxAppend (Fin.append I (singleDim c)) (singleDim d)
              (multiIdxAppend I (singleDim c) p.1 p.2) v) := by
    refine (Fintype.sum_equiv (multiIdxAppendEquiv I (singleDim c)) _ _ fun p ↦ ?_).symm
    rw [multiIdxAppendEquiv_apply]
  rw [hsplit, Fintype.sum_prod_type_right]
  let ec : Fin c ≃ MultiIdx (singleDim c) :=
    { toFun := fun r _ ↦ r
      invFun := fun k ↦ k 0
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ funext fun x ↦ by rw [Subsingleton.elim x 0] }
  refine (Fintype.sum_equiv ec.symm _ _ fun k ↦ ?_).trans rfl
  rw [mul_apply_multiIdxAppend]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk : k = fun _ ↦ k 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  rw [transpose_apply_multiIdxAppend, transpose_apply_multiIdxAppend, ofChannelProjectors_def]
  simp only [ec, Equiv.coe_fn_symm_mk]
  rw [ofFrontalSlices_apply_multiIdxAppend, ofFrontalSlices_apply_multiIdxAppend,
    ofFrontalSlices_apply_multiIdxAppend, ofFrontalSlices_apply_multiIdxAppend,
    frontalSlice_apply, frontalSlice_apply]
  rw [← hu, ← hv]

/-- If every per-channel projection tensor `P r` is orthonormal (`P_rᵀ *_m P_r = I_d`), then the
concatenated tensor `ofChannelProjectors P` satisfies
`mul (transpose (ofChannelProjectors P)) (ofChannelProjectors P) = (c : ℝ) • id (singleDim d) ℝ`.
-/
theorem transpose_mul_ofChannelProjectors {m c d : ℕ} {I : Fin m → ℕ}
    {P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : ∀ r : Fin c, mul (transpose (P r)) (P r) = id (singleDim d) ℝ) :
    mul (transpose (ofChannelProjectors P)) (ofChannelProjectors P) =
      (c : ℝ) • id (singleDim d) ℝ := by
  rw [transpose_mul_ofChannelProjectors_eq_sum]
  simp_rw [hP]
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Concrete two-channel (`c = 2`, `d = 1`) counterexample: each `P r` is orthonormal, yet the
concatenated projector `ofChannelProjectors P` does not satisfy `Pᵀ *_M P = I_d`. -/
theorem ofChannelProjectors_not_orthonormal_counterexample :
    ∃ P : Fin 2 → Tensor (Fin.append (singleDim 1) (singleDim 1)) ℝ,
      (∀ r : Fin 2, mul (transpose (P r)) (P r) = id (singleDim 1) ℝ) ∧
      mul (transpose (ofChannelProjectors P)) (ofChannelProjectors P) ≠ id (singleDim 1) ℝ := by
  let P : Fin 2 → Tensor (Fin.append (singleDim 1) (singleDim 1)) ℝ :=
    fun _ ↦ id (singleDim 1) ℝ
  have hP : ∀ r : Fin 2, mul (transpose (P r)) (P r) = id (singleDim 1) ℝ := fun _ ↦ by
    simp [P, transpose_id]
  refine ⟨P, hP, ?_⟩
  rw [transpose_mul_ofChannelProjectors hP]
  intro heq
  have h00 :=
    congr_fun heq (multiIdxAppend (singleDim 1) (singleDim 1) (fun _ ↦ 0) (fun _ ↦ 0))
  simp only [Pi.smul_apply, smul_eq_mul, id_apply_multiIdxAppend, ↓reduceIte] at h00
  norm_num at h00

end ONPPEinstein

/-! ### 4. Higher-Order OLPP (OLPP-Einstein) and Multi-Weight OLPP -/

section OLPPEinstein

private lemma sq_frobeniusNorm_sub_eq {m : ℕ} {I : Fin m → ℕ} (A B : Tensor I ℝ) :
    frobeniusNorm (A - B) ^ 2 =
      frobeniusInner A A + frobeniusInner B B - 2 * frobeniusInner A B := by
  have hsub : A - B = A + (-1 : ℝ) • B := by funext idx; simp [sub_eq_add_neg]
  rw [sq_frobeniusNorm, hsub, frobeniusInner_add_left, frobeniusInner_add_right,
    frobeniusInner_add_right, frobeniusInner_smul_left, frobeniusInner_smul_right,
    frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_comm B A]
  ring

/-- For symmetric `W`, `olppObjective W Y` expands to the graph-Laplacian bilinear sum
`∑_{i,j} L_{i,j} ⟨Y^{(i)}, Y^{(j)}⟩_F`. -/
theorem olppObjective_eq_sum_graphLaplacian_frobeniusInner {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    olppObjective W Y =
      ∑ i : Fin n, ∑ j : Fin n,
        graphLaplacian W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j) := by
  rw [olppObjective_def]
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n,
        W i j * frobeniusNorm (frontalSlice Y i - frontalSlice Y j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y i)) +
      (∑ i : Fin n, ∑ j : Fin n, W i j * frobeniusInner (frontalSlice Y j) (frontalSlice Y j)) -
      2 * ∑ i : Fin n, ∑ j : Fin n,
        W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j) := by
    simp_rw [sq_frobeniusNorm_sub_eq]
    have hterm : ∀ i j : Fin n,
        W i j * (frobeniusInner (frontalSlice Y i) (frontalSlice Y i) +
            frobeniusInner (frontalSlice Y j) (frontalSlice Y j) -
            2 * frobeniusInner (frontalSlice Y i) (frontalSlice Y j)) =
          (W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y i) +
            W i j * frobeniusInner (frontalSlice Y j) (frontalSlice Y j)) -
          2 * (W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j)) := fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, W i j * frobeniusInner (frontalSlice Y j) (frontalSlice Y j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hW.apply j i]
  have hdeg :
      (∑ i : Fin n, ∑ j : Fin n, W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y i)) =
        ∑ i : Fin n, ∑ j : Fin n,
          degreeMatrix W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    have hrhs :
        (∑ j : Fin n,
          degreeMatrix W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j)) =
        (∑ k : Fin n, W i k) * frobeniusInner (frontalSlice Y i) (frontalSlice Y i) := by
      have hite : ∀ j : Fin n,
          degreeMatrix W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j) =
            if i = j then
              (∑ k : Fin n, W i k) * frobeniusInner (frontalSlice Y i) (frontalSlice Y j)
            else 0 := fun j ↦ by
        rw [degreeMatrix_apply]
        by_cases hij : i = j <;> simp [hij]
      simp_rw [hite]
      rw [Finset.sum_ite_eq Finset.univ i,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
    exact hrhs.symm
  have hlap :
      (∑ i : Fin n, ∑ j : Fin n,
          degreeMatrix W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j)) -
        (∑ i : Fin n, ∑ j : Fin n,
          W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          graphLaplacian W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [graphLaplacian_def, Matrix.sub_apply, sub_mul]
  rw [hexp, hswap, hdeg, ← hlap]
  ring

/-- For symmetric `W`, `olppObjective W Y` equals
`frobeniusInner (lastModeProd Y (graphLaplacian W)) Y`. -/
theorem olppObjective_eq_frobeniusInner_lastModeProd {l n : ℕ} {J : Fin l → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    olppObjective W Y = frobeniusInner (lastModeProd Y (graphLaplacian W)) Y := by
  rw [olppObjective_eq_sum_graphLaplacian_frobeniusInner hW, frobeniusInner_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frontalSlice_lastModeProd]
  have hsum : ∀ s : Finset (Fin n),
      frobeniusInner (∑ j ∈ s, graphLaplacian W i j • frontalSlice Y j) (frontalSlice Y i) =
        ∑ j ∈ s, graphLaplacian W i j * frobeniusInner (frontalSlice Y i) (frontalSlice Y j) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [frobeniusInner_zero_left]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, frobeniusInner_add_left, frobeniusInner_smul_left,
        frobeniusInner_comm (frontalSlice Y a) (frontalSlice Y i), ih]
  exact (hsum Finset.univ).symm

/-- Trace quadratic-form representation of OLPP-Einstein for symmetric `W`. -/
theorem olppObjective_mul_transpose_eq_trace {m d n : ℕ} {I : Fin m → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    olppObjective W (mul (transpose P) X) =
      trace (mul (mul (transpose P) (mul (lastModeProd X (graphLaplacian W)) (transpose X))) P) :=
  by
  rw [olppObjective_eq_frobeniusInner_lastModeProd hW, ← mul_lastModeProd, frobeniusInner_comm,
    frobeniusInner_eq_trace_mul_transpose, EinsteinTensor.transpose_mul,
    EinsteinTensor.transpose_transpose]
  simp only [EinsteinTensor.mul_assoc]

/-- Spectral lower bound on the OLPP-Einstein objective over orthonormal projection tensors
`P`. -/
theorem sum_eigenvaluesInc_le_olppObjective_mul_transpose {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv
          (mul (lastModeProd X (graphLaplacian W)) (transpose X))).mp
          (isSymmetric_mul_lastModeProd_transpose X (isSymm_graphLaplacian hW))).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ≤
      olppObjective W (mul (transpose P) X) := by
  rw [olppObjective_mul_transpose_eq_trace hW]
  exact sum_symmEigenvaluesInc_le_trace hd
    (isSymmetric_mul_lastModeProd_transpose X (isSymm_graphLaplacian hW)) hP

/-- Global OLPP-Einstein minimization: for `d ≤ ∏ r, I r` and symmetric `W`, there exists an
orthonormal projection tensor `P` whose frontal slices are eigen-tensors for the `d` smallest
eigenvalues of `mul (lastModeProd X (graphLaplacian W)) (transpose X)` and which globally minimizes
`olppObjective W (mul (transpose P') X)` over all orthonormal `P'`. -/
theorem olpp_exists_orthonormal_minimizer {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair (mul (lastModeProd X (graphLaplacian W)) (transpose X))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd X (graphLaplacian W)) (transpose X))).mp
            (isSymmetric_mul_lastModeProd_transpose X (isSymm_graphLaplacian hW))).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      olppObjective W (mul (transpose P) X) =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd X (graphLaplacian W)) (transpose X))).mp
            (isSymmetric_mul_lastModeProd_transpose X (isSymm_graphLaplacian hW))).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (transpose P') P' = id (singleDim d) ℝ →
          olppObjective W (mul (transpose P) X) ≤ olppObjective W (mul (transpose P') X)) := by
  obtain ⟨P, hP_orth, heig, _, htr⟩ :=
    exists_orthonormal_trace_eq_sum_symmEigenvaluesInc hd
      (isSymmetric_mul_lastModeProd_transpose X (isSymm_graphLaplacian hW))
  refine ⟨P, hP_orth, heig, ?_, fun P' hP' ↦ ?_⟩
  · rw [olppObjective_mul_transpose_eq_trace hW, htr]
  · rw [olppObjective_mul_transpose_eq_trace hW, htr]
    exact sum_eigenvaluesInc_le_olppObjective_mul_transpose hd hW X hP'

/-- The multi-weight OLPP objective decomposes into the sum of per-channel `olppObjective`
terms. -/
theorem multiWeightOlppObjective_eq_sum_olppObjective {l c n : ℕ} {J : Fin l → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append (Fin.append J (singleDim c)) (singleDim n)) ℝ) :
    multiWeightOlppObjective W Y =
      ∑ r : Fin c, olppObjective (W r) (channelDataSlice Y r) := by
  rw [multiWeightOlppObjective_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [olppObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [frontalSlice_channelDataSlice]

/-- Decoupling of `multiWeightOlppObjective` across channels under `channelProjectedEmbedding`. -/
theorem multiWeightOlppObjective_channelProjectedEmbedding {m c d n : ℕ} {I : Fin m → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ)
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) :
    multiWeightOlppObjective W (channelProjectedEmbedding P X) =
      ∑ r : Fin c, olppObjective (W r) (mul (transpose (P r)) (channelDataSlice X r)) := by
  rw [multiWeightOlppObjective_eq_sum_olppObjective]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [channelDataSlice_channelProjectedEmbedding]

/-- Global minimization of `multiWeightOlppObjective` over per-channel orthonormal projector
families when every channel weight matrix `W r` is symmetric. -/
theorem multiWeightOlpp_exists_channel_minimizer {m c d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ s, I s)
    {W : Fin c → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r : Fin c, (W r).IsSymm)
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) :
    ∃ P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
      (∀ r : Fin c, mul (transpose (P r)) (P r) = id (singleDim d) ℝ) ∧
      (∀ r : Fin c, ∀ k : Fin d,
        IsEigenpair
          (mul (lastModeProd (channelDataSlice X r) (graphLaplacian (W r)))
            (transpose (channelDataSlice X r)))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd (channelDataSlice X r) (graphLaplacian (W r)))
              (transpose (channelDataSlice X r)))).mp
            (isSymmetric_mul_lastModeProd_transpose (channelDataSlice X r)
              (isSymm_graphLaplacian (hW r)))).eigenvaluesInc
            ⟨k.1, lt_of_lt_of_le k.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice (P r) k)) ∧
      (∀ P' : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
        (∀ r : Fin c, mul (transpose (P' r)) (P' r) = id (singleDim d) ℝ) →
          multiWeightOlppObjective W (channelProjectedEmbedding P X) ≤
            multiWeightOlppObjective W (channelProjectedEmbedding P' X)) := by
  classical
  have hex := fun r : Fin c ↦ olpp_exists_orthonormal_minimizer hd (hW r) (channelDataSlice X r)
  refine ⟨fun r ↦ (hex r).choose, fun r ↦ (hex r).choose_spec.1,
    fun r ↦ (hex r).choose_spec.2.1, fun P' hP' ↦ ?_⟩
  rw [multiWeightOlppObjective_channelProjectedEmbedding,
    multiWeightOlppObjective_channelProjectedEmbedding]
  exact Finset.sum_le_sum fun r _ ↦ (hex r).choose_spec.2.2.2 (P' r) (hP' r)

end OLPPEinstein

/-! ### 5. Higher-Order LPP (LPP-Einstein) and Small-Sample Rank Obstruction -/

section LPPEinstein

/-- Symmetry of the Laplacian-weighted tensor Gram operator
`mul (lastModeProd X (graphLaplacian W)) (transpose X)` for symmetric `W`. -/
theorem isSymmetric_mul_lastModeProd_graphLaplacian_transpose {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) :
    IsSymmetric (mul (lastModeProd X (graphLaplacian W)) (transpose X)) :=
  isSymmetric_mul_lastModeProd_transpose X (isSymm_graphLaplacian hW)

/-- Positive semidefiniteness of `mul (lastModeProd X (graphLaplacian W)) (transpose X)` for
symmetric entrywise-nonnegative `W`. -/
theorem isPosSemidef_mul_lastModeProd_graphLaplacian_transpose {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (hnn : ∀ i j : Fin n, 0 ≤ W i j) :
    IsPosSemidef (mul (lastModeProd X (graphLaplacian W)) (transpose X)) :=
  isPosSemidef_mul_lastModeProd_transpose X (posSemidef_graphLaplacian hW hnn)

/-- Symmetry of the degree-weighted tensor Gram operator
`mul (lastModeProd X (degreeMatrix W)) (transpose X)`. -/
theorem isSymmetric_mul_lastModeProd_degreeMatrix_transpose {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    IsSymmetric (mul (lastModeProd X (degreeMatrix W)) (transpose X)) :=
  isSymmetric_mul_lastModeProd_transpose X (isSymm_degreeMatrix W)

/-- Positive semidefiniteness of `mul (lastModeProd X (degreeMatrix W)) (transpose X)` for
entrywise-nonnegative `W`. -/
theorem isPosSemidef_mul_lastModeProd_degreeMatrix_transpose {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) :
    IsPosSemidef (mul (lastModeProd X (degreeMatrix W)) (transpose X)) :=
  isPosSemidef_mul_lastModeProd_transpose X
    (posSemidef_degreeMatrix_of_nonneg fun i ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)

/-- General small-sample rank obstruction: whenever the sample count `n` is strictly smaller than
the product of feature dimensions `∏ r, I r`, no mode-weighted Gram tensor
`mul (lastModeProd X S) (transpose X)` can be positive definite. -/
theorem not_isPosDef_mul_lastModeProd_of_lt {m n : ℕ} {I : Fin m → ℕ}
    (hn : n < ∏ r, I r) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsPosDef (mul (lastModeProd X S) (transpose X)) := by
  intro hPD
  let T : (Fin (∏ r, I r) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (unfoldSliceMatrix ℝ I X)ᵀ.mulVecLin
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv0, hv_ne⟩ := hnot_inj
  have hM_pd : (unfoldSliceMatrix ℝ I X * Sᵀ * (unfoldSliceMatrix ℝ I X)ᵀ).PosDef := by
    rw [← unfoldEquiv_mul_lastModeProd_transpose]
    exact (isPosDef_iff_unfoldEquiv _).mp hPD
  have hv_pos := hM_pd.dotProduct_mulVec_pos hv_ne
  have hMv : (unfoldSliceMatrix ℝ I X * Sᵀ * (unfoldSliceMatrix ℝ I X)ᵀ) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec]
    have hTv : (unfoldSliceMatrix ℝ I X)ᵀ *ᵥ v = 0 := hv0
    rw [hTv, Matrix.mulVec_zero]
  rw [star_trivial, hMv, dotProduct_zero] at hv_pos
  exact lt_irrefl 0 hv_pos

/-- Small-sample rank obstruction for LPP-Einstein: if `n < ∏ r, I r`, then
`mul (lastModeProd X (degreeMatrix W)) (transpose X)` is not positive definite. -/
theorem not_isPosDef_mul_lastModeProd_degreeMatrix_of_lt {m n : ℕ} {I : Fin m → ℕ}
    (hn : n < ∏ r, I r) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsPosDef (mul (lastModeProd X (degreeMatrix W)) (transpose X)) :=
  not_isPosDef_mul_lastModeProd_of_lt hn X (degreeMatrix W)

/-- Equivalence of the projected degree-normalization constraint on `Y = Pᵀ *_m X` and the
generalized `B`-orthonormality constraint on `P` in LPP-Einstein. -/
theorem lpp_constraint_iff {m d n : ℕ} {I : Fin m → ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    mul (lastModeProd (mul (transpose P) X) (degreeMatrix W))
        (transpose (mul (transpose P) X)) = id (singleDim d) ℝ ↔
      mul (mul (transpose P) (mul (lastModeProd X (degreeMatrix W)) (transpose X))) P =
        id (singleDim d) ℝ := by
  rw [← mul_lastModeProd, EinsteinTensor.transpose_mul, EinsteinTensor.transpose_transpose]
  simp only [EinsteinTensor.mul_assoc]

/-- Generalized eigenvalue lower bound for LPP-Einstein over degree-orthonormal projection
tensors `P`. -/
theorem sum_genTensorEigenvaluesInc_le_olppObjective_lpp {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {X : Tensor (Fin.append I (singleDim n)) ℝ}
    (hBD : IsPosDef (mul (lastModeProd X (degreeMatrix W)) (transpose X)))
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (mul (transpose P) (mul (lastModeProd X (degreeMatrix W)) (transpose X))) P =
      id (singleDim d) ℝ) :
    ∑ r : Fin d,
        genTensorEigenvaluesInc (isSymmetric_mul_lastModeProd_graphLaplacian_transpose X hW)
          hBD ⟨r.1, lt_of_lt_of_le r.2 hd⟩ ≤
      olppObjective W (mul (transpose P) X) := by
  rw [olppObjective_mul_transpose_eq_trace hW]
  exact sum_genTensorEigenvaluesInc_le_trace hd
    (isSymmetric_mul_lastModeProd_graphLaplacian_transpose X hW) hBD hP

/-- Global LPP-Einstein minimization: under symmetric `W` and positive-definite degree Gram tensor
`mul (lastModeProd X (degreeMatrix W)) (transpose X)`, there exists a projection tensor `P`
satisfying the degree-normalization constraint whose frontal slices are generalized eigen-tensors
for the `d` smallest generalized eigenvalues and which globally minimizes
`olppObjective W (mul (transpose P') X)`. -/
theorem lpp_exists_genOrthonormal_minimizer {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {X : Tensor (Fin.append I (singleDim n)) ℝ}
    (hBD : IsPosDef (mul (lastModeProd X (degreeMatrix W)) (transpose X))) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (mul (transpose P) (mul (lastModeProd X (degreeMatrix W)) (transpose X))) P =
        id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsGenEigenpair
          (mul (lastModeProd X (graphLaplacian W)) (transpose X))
          (mul (lastModeProd X (degreeMatrix W)) (transpose X))
          (genTensorEigenvaluesInc (isSymmetric_mul_lastModeProd_graphLaplacian_transpose X hW)
            hBD ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
          (frontalSlice P r)) ∧
      olppObjective W (mul (transpose P) X) =
        ∑ r : Fin d,
          genTensorEigenvaluesInc (isSymmetric_mul_lastModeProd_graphLaplacian_transpose X hW)
            hBD ⟨r.1, lt_of_lt_of_le r.2 hd⟩ ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (mul (transpose P') (mul (lastModeProd X (degreeMatrix W)) (transpose X))) P' =
          id (singleDim d) ℝ →
          olppObjective W (mul (transpose P) X) ≤ olppObjective W (mul (transpose P') X)) := by
  obtain ⟨P, hP_feas, heig, _, htr⟩ :=
    exists_genOrthonormal_trace_eq_sum_genTensorEigenvaluesInc hd
      (isSymmetric_mul_lastModeProd_graphLaplacian_transpose X hW) hBD
  refine ⟨P, hP_feas, heig, ?_, fun P' hP' ↦ ?_⟩
  · rw [olppObjective_mul_transpose_eq_trace hW, htr]
  · rw [olppObjective_mul_transpose_eq_trace hW, htr]
    exact sum_genTensorEigenvaluesInc_le_olppObjective_lpp hd hW hBD hP'

/-- Per-channel global minimization for Multi-weight LPP under per-channel degree-normalization
constraints. -/
theorem multiWeightLpp_exists_channel_minimizer {m c d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ s, I s)
    {W : Fin c → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ r : Fin c, (W r).IsSymm)
    {X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ}
    (hBD : ∀ r : Fin c,
      IsPosDef (mul (lastModeProd (channelDataSlice X r) (degreeMatrix (W r)))
        (transpose (channelDataSlice X r)))) :
    ∃ P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
      (∀ r : Fin c,
        mul (mul (transpose (P r))
          (mul (lastModeProd (channelDataSlice X r) (degreeMatrix (W r)))
            (transpose (channelDataSlice X r)))) (P r) = id (singleDim d) ℝ) ∧
      (∀ r : Fin c, ∀ k : Fin d,
        IsGenEigenpair
          (mul (lastModeProd (channelDataSlice X r) (graphLaplacian (W r)))
            (transpose (channelDataSlice X r)))
          (mul (lastModeProd (channelDataSlice X r) (degreeMatrix (W r)))
            (transpose (channelDataSlice X r)))
          (genTensorEigenvaluesInc
            (isSymmetric_mul_lastModeProd_graphLaplacian_transpose (channelDataSlice X r) (hW r))
            (hBD r) ⟨k.1, lt_of_lt_of_le k.2 hd⟩)
          (frontalSlice (P r) k)) ∧
      (∀ P' : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
        (∀ r : Fin c,
          mul (mul (transpose (P' r))
            (mul (lastModeProd (channelDataSlice X r) (degreeMatrix (W r)))
              (transpose (channelDataSlice X r)))) (P' r) = id (singleDim d) ℝ) →
          multiWeightOlppObjective W (channelProjectedEmbedding P X) ≤
            multiWeightOlppObjective W (channelProjectedEmbedding P' X)) := by
  classical
  have hex := fun r : Fin c ↦ lpp_exists_genOrthonormal_minimizer hd (hW r) (hBD r)
  refine ⟨fun r ↦ (hex r).choose, fun r ↦ (hex r).choose_spec.1,
    fun r ↦ (hex r).choose_spec.2.1, fun P' hP' ↦ ?_⟩
  rw [multiWeightOlppObjective_channelProjectedEmbedding,
    multiWeightOlppObjective_channelProjectedEmbedding]
  exact Finset.sum_le_sum fun r _ ↦ (hex r).choose_spec.2.2.2 (P' r) (hP' r)

end LPPEinstein

/-! ### 6. Higher-Order NPP (NPP-Einstein) and Non-Symmetric Weight Counterexample -/

section NPPEinstein

/-- Equivalence of the LLE unit-covariance constraint `Y *_1 Yᵀ = I_d` on `Y = Pᵀ *_m X` and the
generalized covariance constraint `Pᵀ *_m (X *_1 Xᵀ) *_m P = I_d` in NPP-Einstein. -/
theorem npp_constraint_iff {m d n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    mul (mul (transpose P) X) (transpose (mul (transpose P) X)) = id (singleDim d) ℝ ↔
      mul (mul (transpose P) (mul X (transpose X))) P = id (singleDim d) ℝ := by
  rw [EinsteinTensor.transpose_mul, EinsteinTensor.transpose_transpose]
  simp only [EinsteinTensor.mul_assoc]

/-- Small-sample rank obstruction for NPP-Einstein: if `n < ∏ r, I r`, then `mul X (transpose X)`
is not positive definite. -/
theorem not_isPosDef_mul_transpose_of_lt {m n : ℕ} {I : Fin m → ℕ}
    (hn : n < ∏ r, I r) (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    ¬ IsPosDef (mul X (transpose X)) := by
  have h := not_isPosDef_mul_lastModeProd_of_lt hn X 1
  rwa [lastModeProd_one] at h

/-- Generalized eigenvalue lower bound for NPP-Einstein over covariance-orthonormal projection
tensors `P`. -/
theorem sum_genTensorEigenvaluesInc_le_onppObjective_npp {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (W : Matrix (Fin n) (Fin n) ℝ)
    {X : Tensor (Fin.append I (singleDim n)) ℝ} (hXX : IsPosDef (mul X (transpose X)))
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (mul (transpose P) (mul X (transpose X))) P = id (singleDim d) ℝ) :
    ∑ r : Fin d,
        genTensorEigenvaluesInc (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W))
          hXX ⟨r.1, lt_of_lt_of_le r.2 hd⟩ ≤
      onppObjective W (mul (transpose P) X) := by
  rw [onppObjective_mul_transpose_eq_trace]
  exact sum_genTensorEigenvaluesInc_le_trace hd
    (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W)) hXX hP

/-- Global NPP-Einstein minimization: for `d ≤ ∏ r, I r` and positive-definite data Gram tensor
`mul X (transpose X)`, there exists a projection tensor `P` satisfying
`mul (mul (transpose P) (mul X (transpose X))) P = id (singleDim d) ℝ` whose frontal slices are
generalized eigen-tensors of
`(mul (lastModeProd X (lleMatrix W)) (transpose X), mul X (transpose X))` for the `d` smallest
generalized eigenvalues and which globally minimizes `onppObjective W (mul (transpose P') X)`. -/
theorem npp_exists_genOrthonormal_minimizer {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (W : Matrix (Fin n) (Fin n) ℝ)
    {X : Tensor (Fin.append I (singleDim n)) ℝ} (hXX : IsPosDef (mul X (transpose X))) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (mul (transpose P) (mul X (transpose X))) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsGenEigenpair
          (mul (lastModeProd X (lleMatrix W)) (transpose X))
          (mul X (transpose X))
          (genTensorEigenvaluesInc
            (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W))
            hXX ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
          (frontalSlice P r)) ∧
      onppObjective W (mul (transpose P) X) =
        ∑ r : Fin d,
          genTensorEigenvaluesInc
            (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W))
            hXX ⟨r.1, lt_of_lt_of_le r.2 hd⟩ ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (mul (transpose P') (mul X (transpose X))) P' = id (singleDim d) ℝ →
          onppObjective W (mul (transpose P) X) ≤ onppObjective W (mul (transpose P') X)) := by
  obtain ⟨P, hP_feas, heig, _, htr⟩ :=
    exists_genOrthonormal_trace_eq_sum_genTensorEigenvaluesInc hd
      (isSymmetric_mul_lastModeProd_transpose X (isSymm_lleMatrix W)) hXX
  refine ⟨P, hP_feas, heig, ?_, fun P' hP' ↦ ?_⟩
  · rw [onppObjective_mul_transpose_eq_trace, htr]
  · rw [onppObjective_mul_transpose_eq_trace, htr]
    exact sum_genTensorEigenvaluesInc_le_onppObjective_npp hd W hXX hP'

/-- Per-channel global minimization for Multi-weight NPP under per-channel
covariance-normalization constraints. -/
theorem multiWeightNpp_exists_channel_minimizer {m c d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ s, I s)
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    {X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ}
    (hXX : ∀ r : Fin c,
      IsPosDef (mul (channelDataSlice X r) (transpose (channelDataSlice X r)))) :
    ∃ P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
      (∀ r : Fin c,
        mul (mul (transpose (P r))
          (mul (channelDataSlice X r) (transpose (channelDataSlice X r)))) (P r) =
          id (singleDim d) ℝ) ∧
      (∀ r : Fin c, ∀ k : Fin d,
        IsGenEigenpair
          (mul (lastModeProd (channelDataSlice X r) (lleMatrix (W r)))
            (transpose (channelDataSlice X r)))
          (mul (channelDataSlice X r) (transpose (channelDataSlice X r)))
          (genTensorEigenvaluesInc
            (isSymmetric_mul_lastModeProd_transpose (channelDataSlice X r)
              (isSymm_lleMatrix (W r)))
            (hXX r) ⟨k.1, lt_of_lt_of_le k.2 hd⟩)
          (frontalSlice (P r) k)) ∧
      (∀ P' : Fin c → Tensor (Fin.append I (singleDim d)) ℝ,
        (∀ r : Fin c,
          mul (mul (transpose (P' r))
            (mul (channelDataSlice X r) (transpose (channelDataSlice X r)))) (P' r) =
            id (singleDim d) ℝ) →
          multiWeightOnppObjective W (channelProjectedEmbedding P X) ≤
            multiWeightOnppObjective W (channelProjectedEmbedding P' X)) := by
  classical
  have hex := fun r : Fin c ↦ npp_exists_genOrthonormal_minimizer hd (W r) (hXX r)
  refine ⟨fun r ↦ (hex r).choose, fun r ↦ (hex r).choose_spec.1,
    fun r ↦ (hex r).choose_spec.2.1, fun P' hP' ↦ ?_⟩
  rw [multiWeightOnppObjective_channelProjectedEmbedding,
    multiWeightOnppObjective_channelProjectedEmbedding]
  exact Finset.sum_le_sum fun r _ ↦ (hex r).choose_spec.2.2.2 (P' r) (hP' r)

/-- When `W` is symmetric, `(1 - W) * (1 - W)ᵀ = lleMatrix W`, so the transposed-factor trace
coincides with `onppObjective W (mul (transpose P) X)`. -/
theorem npp_displayed_trace_eq_onppObjective_of_isSymm {m d n : ℕ} {I : Fin m → ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    trace (mul (mul (transpose P) (mul (lastModeProd X ((1 - W) * (1 - W)ᵀ)) (transpose X))) P) =
      onppObjective W (mul (transpose P) X) := by
  have h1W : (1 - W)ᵀ = 1 - W := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hW.eq]
  rw [onppObjective_mul_transpose_eq_trace, lleMatrix_eq_sub_transpose_mul_sub, h1W]

private def nppCounterexampleWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0)
    else if i = 1 then (if j = 2 then 1 else 0)
    else (if j = 1 then 1 else 0)

private lemma trace_basisZero_id_lastModeProd (S : Matrix (Fin 3) (Fin 3) ℝ) :
    let X : Tensor (Fin.append (singleDim 3) (singleDim 3)) ℝ := id (singleDim 3) ℝ
    let P : Tensor (Fin.append (singleDim 3) (singleDim 1)) ℝ :=
      ofFrontalSlices fun _ idx ↦ if idx 0 = 0 then 1 else 0
    trace (mul (mul (transpose P) (mul (lastModeProd X S) (transpose X))) P) = S 0 0 := by
  intro X P
  have hX : mul (lastModeProd X S) (transpose X) = lastModeProd X S := by
    simp only [X, transpose_id, mul_id]
  rw [hX, trace_def]
  have hu1 : (Finset.univ : Finset (MultiIdx (singleDim 1))) = {fun _ ↦ 0} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext x
    fin_cases x
    exact Subsingleton.elim (u 0) 0
  rw [hu1, Finset.sum_singleton, EinsteinTensor.mul_assoc, mul_apply_multiIdxAppend]
  have heq_sum :
      (∑ i : MultiIdx (singleDim 3),
        transpose P (multiIdxAppend (singleDim 1) (singleDim 3) (fun _ ↦ 0) i) *
          mul (lastModeProd X S) P
            (multiIdxAppend (singleDim 3) (singleDim 1) i (fun _ ↦ 0))) =
      ∑ a : Fin 3,
        (if a = 0 then (1 : ℝ) else 0) *
          ∑ b : Fin 3,
            lastModeProd X S
              (multiIdxAppend (singleDim 3) (singleDim 3) (fun _ ↦ a) (fun _ ↦ b)) *
              (if b = 0 then (1 : ℝ) else 0) := by
    let e3 : Fin 3 ≃ MultiIdx (singleDim 3) :=
      { toFun := fun a _ ↦ a
        invFun := fun i ↦ i 0
        left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ funext fun x ↦ by rw [Subsingleton.elim x 0] }
    refine (Fintype.sum_equiv e3.symm _ _ fun i ↦ ?_).trans rfl
    have hi : i = fun _ ↦ i 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
    simp only [e3, Equiv.coe_fn_symm_mk]
    rw [transpose_apply_multiIdxAppend, mul_apply_multiIdxAppend]
    congr 1
    · simp [P, ofFrontalSlices_apply_multiIdxAppend]
    · rw [← hi]
      refine (Fintype.sum_equiv e3.symm _ _ fun j ↦ ?_).trans rfl
      have hj : j = fun _ ↦ j 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
      simp only [e3, Equiv.coe_fn_symm_mk]
      rw [← hj]
      congr 1
      simp [P, ofFrontalSlices_apply_multiIdxAppend]
  rw [heq_sum]
  simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, one_mul,
    MulZeroClass.zero_mul, mul_one, MulZeroClass.mul_zero, add_zero]
  rw [← frontalSlice_apply (lastModeProd X S) 0 (fun _ ↦ 0), frontalSlice_lastModeProd]
  simp [Finset.sum_apply, X, frontalSlice_apply, id_apply_multiIdxAppend, funext_iff]

/-- Concrete `3 × 3` hollow row-stochastic non-symmetric counterexample for NPP-Einstein: `W` has
zero diagonal, nonnegative entries, unit row sums (`W *ᵥ onesVec 3 = onesVec 3`), and
`¬ W.IsSymm`, `X` has positive-definite covariance `mul X (transpose X)`, and `P` satisfies the
NPP feasibility constraint, yet the trace formed with `(1 - W) * (1 - W)ᵀ` equals `2` while
`onppObjective W (mul (transpose P) X)` equals `1`. -/
theorem npp_displayed_transpose_order_counterexample :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ)
      (X : Tensor (Fin.append (singleDim 3) (singleDim 3)) ℝ)
      (P : Tensor (Fin.append (singleDim 3) (singleDim 1)) ℝ),
      (∀ i : Fin 3, W i i = 0) ∧
      (∀ i j : Fin 3, 0 ≤ W i j) ∧
      W *ᵥ onesVec 3 = onesVec 3 ∧
      ¬ W.IsSymm ∧
      IsPosDef (mul X (transpose X)) ∧
      mul (mul (transpose P) (mul X (transpose X))) P = id (singleDim 1) ℝ ∧
      trace (mul (mul (transpose P) (mul (lastModeProd X ((1 - W) * (1 - W)ᵀ)) (transpose X))) P)
        = 2 ∧
      onppObjective W (mul (transpose P) X) = 1 ∧
      trace (mul (mul (transpose P) (mul (lastModeProd X ((1 - W) * (1 - W)ᵀ)) (transpose X))) P)
        ≠ onppObjective W (mul (transpose P) X) := by
  let W := nppCounterexampleWeight
  let X : Tensor (Fin.append (singleDim 3) (singleDim 3)) ℝ := id (singleDim 3) ℝ
  let P : Tensor (Fin.append (singleDim 3) (singleDim 1)) ℝ :=
    ofFrontalSlices fun _ idx ↦ if idx 0 = 0 then 1 else 0
  have hdiag : ∀ i : Fin 3, W i i = 0 := by
    intro i; fin_cases i <;> simp [W, nppCounterexampleWeight]
  have hnn : ∀ i j : Fin 3, 0 ≤ W i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [W, nppCounterexampleWeight]
  have hrow : W *ᵥ onesVec 3 = onesVec 3 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, W, nppCounterexampleWeight, onesVec_apply]
  have hnsym : ¬ W.IsSymm := by
    intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    simp [Matrix.transpose_apply, W, nppCounterexampleWeight] at h01
  have hXX_eq : mul X (transpose X) = id (singleDim 3) ℝ := by
    simp [X, transpose_id]
  have hXX : IsPosDef (mul X (transpose X)) := by
    rw [hXX_eq]; exact isPosDef_id (singleDim 3)
  have hP_feas : mul (mul (transpose P) (mul X (transpose X))) P = id (singleDim 1) ℝ := by
    rw [hXX_eq, mul_id]
    funext uv
    rw [← multiIdxAppend_left_right (singleDim 1) (singleDim 1) uv]
    set u := multiIdxLeft (singleDim 1) (singleDim 1) uv
    set v := multiIdxRight (singleDim 1) (singleDim 1) uv
    have hu : u = fun _ ↦ 0 := funext fun x ↦ by fin_cases x; exact Subsingleton.elim (u 0) 0
    have hv : v = fun _ ↦ 0 := funext fun x ↦ by fin_cases x; exact Subsingleton.elim (v 0) 0
    rw [hu, hv, mul_apply_multiIdxAppend, id_apply_multiIdxAppend]
    simp only [↓reduceIte]
    let e3 : Fin 3 ≃ MultiIdx (singleDim 3) :=
      { toFun := fun a _ ↦ a
        invFun := fun i ↦ i 0
        left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ funext fun x ↦ by rw [Subsingleton.elim x 0] }
    rw [← Fintype.sum_equiv e3 _ (fun i ↦
      transpose P (multiIdxAppend (singleDim 1) (singleDim 3) (fun _ ↦ 0) i) *
        P (multiIdxAppend (singleDim 3) (singleDim 1) i (fun _ ↦ 0))) (fun _ ↦ rfl)]
    simp [e3, P, transpose_apply_multiIdxAppend, ofFrontalSlices_apply_multiIdxAppend]
  have htr_disp :
      trace (mul (mul (transpose P) (mul (lastModeProd X ((1 - W) * (1 - W)ᵀ)) (transpose X))) P)
        = 2 := by
    rw [trace_basisZero_id_lastModeProd ((1 - W) * (1 - W)ᵀ)]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, W, nppCounterexampleWeight, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
    norm_num
  have htr_onpp : onppObjective W (mul (transpose P) X) = 1 := by
    rw [onppObjective_mul_transpose_eq_trace, trace_basisZero_id_lastModeProd (lleMatrix W),
      lleMatrix_eq_sub_transpose_mul_sub]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, W, nppCounterexampleWeight, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
    norm_num
  exact ⟨W, X, P, hdiag, hnn, hrow, hnsym, hXX, hP_feas, htr_disp, htr_onpp, by linarith⟩

end NPPEinstein

end Papers.arxiv_2403_18171
