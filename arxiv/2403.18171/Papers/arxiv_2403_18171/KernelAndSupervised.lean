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
public import Papers.arxiv_2403_18171.EinsteinProperties
public import Papers.arxiv_2403_18171.TraceOptimization
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Kernel, Supervised, and Repulsion Multi-Dimension Reduction via the Einstein Product

This module formalizes the kernelized, supervised, and class-repulsion variants of higher-order
multi-dimension reduction via the Einstein product under standard Lean axioms, together with
three concrete errata counterexamples and a joint intended-domain non-vacuity verification on a
non-diagonal higher-order tensor dataset.

## Main declarations

* `Papers.arxiv_2403_18171.featureTensor`, `Papers.arxiv_2403_18171.kernelGramMatrix`,
  `Papers.arxiv_2403_18171.kernelGramMatrix_eq_unfoldMatrix`,
  `Papers.arxiv_2403_18171.isSymm_kernelGramMatrix`,
  `Papers.arxiv_2403_18171.posSemidef_kernelGramMatrix`,
  `Papers.arxiv_2403_18171.posDef_kernelGramMatrix_iff`: implicit feature-space tensor lift,
  `n × n` Frobenius kernel Gramian, unfolding factorizations, symmetry, positive semidefiniteness,
  and positive-definiteness equivalence with `IsLeftPsiInvertible`.
* `Papers.arxiv_2403_18171.kernelGramMatrix_sub_meanTensor`,
  `Papers.arxiv_2403_18171.centeredGramMatrix_apply_eq_four_terms`,
  `Papers.arxiv_2403_18171.sub_centeringProj_mul_eq_compl`,
  `Papers.arxiv_2403_18171.centeredGramMatrix_ne_literal_formula_counterexample`,
  `Papers.arxiv_2403_18171.kernelPca_frobeniusNorm_sq_le_sum_eigenvalues₀`,
  `Papers.arxiv_2403_18171.kernelPca_exists_orthonormal_max_attainment`,
  `Papers.arxiv_2403_18171.kernelPca_dual_eigenvec_of_primal`,
  `Papers.arxiv_2403_18171.kernelPca_lift_eigenpair_and_projection`: Kernel PCA-Einstein
  centered Gram identities, errata counterexample, primal E-SVD maximization, and dual `n × n`
  spectral correspondence with kernel-only sample projections.
* `Papers.arxiv_2403_18171.kernelLpp_trace_ge_sum_genTensorEigenvaluesInc`,
  `Papers.arxiv_2403_18171.kernelLpp_exists_genOrthonormal_trace_eq`,
  `Papers.arxiv_2403_18171.kernelLpp_dual_genEigen_of_isUnit_kernelGramMatrix`,
  `Papers.arxiv_2403_18171.kernelLpp_lift_genOrthonormalCols`,
  `Papers.arxiv_2403_18171.kernelLpp_exists_kernelOnly_minimizer`: Kernel LPP-Einstein primal
  generalized trace minimization, invertible-Gramian reduction to `L z = λ D z`, and converse
  kernel-only lifting via `α = K⁻¹ Z`.
* `Papers.arxiv_2403_18171.kernelOnpp_trace_ge_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.kernelOnpp_exists_orthonormal_trace_eq`,
  `Papers.arxiv_2403_18171.kernelOnpp_dual_eigenvec_of_primal`,
  `Papers.arxiv_2403_18171.kernelOnpp_literal_factor_order_counterexample`,
  `Papers.arxiv_2403_18171.kernelOlpp_trace_ge_sum_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.kernelOlpp_exists_orthonormal_trace_eq`,
  `Papers.arxiv_2403_18171.kernelOlpp_dual_eigenvec_of_primal`,
  `Papers.arxiv_2403_18171.kernelOlpp_dropped_laplacian_counterexample`: Kernel ONPP-Einstein
  and Kernel OLPP-Einstein primal minimizations, dual Gramian eigenproblems, and concrete errata
  counterexamples.
* `Papers.arxiv_2403_18171.supervisedPcaObjective`,
  `Papers.arxiv_2403_18171.isSymmetric_supervisedPcaCovTensor`,
  `Papers.arxiv_2403_18171.isPosSemidef_supervisedPcaCovTensor`,
  `Papers.arxiv_2403_18171.supervisedPcaObjective_le_sum_eigenvalues₀`,
  `Papers.arxiv_2403_18171.supervisedPca_exists_orthonormal_eq_sum_eigenvalues₀`,
  `Papers.arxiv_2403_18171.supervisedPcaObjective_one_eq_pcaObjective`: empirical-HSIC
  Supervised PCA-Einstein objective, covariance symmetry/positivity, global spectral maximization,
  and unsupervised specialization at `K_L = I_n`.
* `Papers.arxiv_2403_18171.repulsionWeightMatrix_diag_eq_zero`,
  `Papers.arxiv_2403_18171.repulsionWeightMatrix_nonneg`,
  `Papers.arxiv_2403_18171.isSymm_repulsionWeightMatrix`,
  `Papers.arxiv_2403_18171.isSymm_supervisedRepulsionWeightMatrix`,
  `Papers.arxiv_2403_18171.supervisedRepulsionWeightMatrix_nonneg`,
  `Papers.arxiv_2403_18171.repulsionWeightMatrix_eq_allOnes_sub_sameClass_of_complete`:
  structural properties of class-repulsion graph weights and complete-graph block complement
  decomposition.
* `Papers.arxiv_2403_18171.intendedDataset`, `Papers.arxiv_2403_18171.intendedWeights`,
  `Papers.arxiv_2403_18171.intendedLabels`,
  `Papers.arxiv_2403_18171.intendedDataset_joint_nonvacuity`: concrete non-diagonal `2 × 2 × 4`
  tensor dataset simultaneously witnessing all standing hypotheses of the linear, nonlinear,
  kernel, and supervised Einstein dimension-reduction methods.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2403.18171v3`), Section 5
(, lines 838--1007):
* Feature lift and kernel Gramian (`Main.tex`, lines 840--842): `featureTensor`,
  `kernelGramMatrix`, `kernelGramMatrix_eq_unfoldMatrix`.
* Kernel PCA-Einstein (, lines 843--877):
  `kernelGramMatrix_sub_meanTensor`, `centeredGramMatrix_apply_eq_four_terms`,
  `kernelPca_frobeniusNorm_sq_le_sum_eigenvalues₀`,
  `kernelPca_exists_orthonormal_max_attainment`, `kernelPca_dual_eigenvec_of_primal`,
  `kernelPca_lift_eigenpair_and_projection`.
* Kernel LPP-Einstein (lines 879--896): `kernelLpp_trace_ge_sum_genTensorEigenvaluesInc`,
  `kernelLpp_exists_genOrthonormal_trace_eq`,
  `kernelLpp_dual_genEigen_of_isUnit_kernelGramMatrix`, `kernelLpp_lift_genOrthonormalCols`,
  `kernelLpp_exists_kernelOnly_minimizer`.
* Kernel ONPP-Einstein (, lines 897--926) and Kernel OLPP-Einstein
  (, lines 928--955): `kernelOnpp_trace_ge_sum_eigenvaluesInc`,
  `kernelOnpp_exists_orthonormal_trace_eq`, `kernelOnpp_dual_eigenvec_of_primal`,
  `kernelOlpp_trace_ge_sum_eigenvaluesInc`, `kernelOlpp_exists_orthonormal_trace_eq`,
  `kernelOlpp_dual_eigenvec_of_primal`.
* Supervised PCA-Einstein (, ,
  lines 956--985): `supervisedPcaObjective`, `isSymmetric_supervisedPcaCovTensor`,
  `isPosSemidef_supervisedPcaCovTensor`, `supervisedPcaObjective_le_sum_eigenvalues₀`,
  `supervisedPca_exists_orthonormal_eq_sum_eigenvalues₀`,
  `supervisedPcaObjective_one_eq_pcaObjective`.
* Repulsion graph approaches (lines 992--1007): `repulsionWeightMatrix_diag_eq_zero`,
  `repulsionWeightMatrix_nonneg`, `isSymm_repulsionWeightMatrix`,
  `isSymm_supervisedRepulsionWeightMatrix`, `supervisedRepulsionWeightMatrix_nonneg`,
  `repulsionWeightMatrix_eq_allOnes_sub_sameClass_of_complete`.

## Formalization notes

See `Papers/arxiv_2403_18171/README.md` (`## Formalization Notes`) for details on three
inaccuracies in Section 5:
1. **Kernel PCA centered Gramian prose formula (`Main.tex:854`)**: With `H = I_n - n⁻¹ 𝟏_n`
   (`centeringProj (Fin n)`), the prose writes `K̂ = K - H K - K H + H K H`, which equals
   `(I_n - H) K (I_n - H)` (`sub_centeringProj_mul_eq_compl`) rather than the true centered
   Gramian `H K H = centeredGramMatrix K` derived in the displayed entrywise expansion on lines
   860--861 (`centeredGramMatrix_ne_literal_formula_counterexample`).
2. **Kernel ONPP transposed factor order (`Main.tex:902, 911`)**: The displayed Kernel ONPP
   equations write `(I - W)(I - Wᵀ)` instead of `lleMatrix W = (I - Wᵀ)(I - W)`, which fails to
   annihilate `onesVec` and alters the dual operator `K M` for non-symmetric row-stochastic
   weights (`kernelOnpp_literal_factor_order_counterexample`).
3. **Kernel OLPP dropped graph Laplacian (`Main.tex:940, 951`)**: Transforming
   `Φ(X) ×_{M+1} L *_1 Φ(X)ᵀ *_M Z = λ Z` via `z = Φ(X)ᵀ *_M Z` yields `(K * L) z = λ z`
   (`kernelOlpp_dual_eigenvec_of_primal`), whereas lines 940 and 951 omit `L` and write
   `K z = λ z` (`kernelOlpp_dropped_laplacian_counterexample`).
-/

public section

namespace Papers.arxiv_2403_18171

open Matrix EinsteinTensor

/-! ### 1. Feature-Space Tensor Lift and Kernel Gram Matrix -/

section FeatureAndKernelGram

private lemma sub_meanTensor_local {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    X - meanTensor X = lastModeProd X (centeringProj (Fin n)) := by
  rw [← ofFrontalSlices_frontalSlice (X - meanTensor X),
    ← ofFrontalSlices_frontalSlice (lastModeProd X (centeringProj (Fin n)))]
  congr 1
  funext i
  rw [frontalSlice_sub, frontalSlice_meanTensor, frontalSlice_lastModeProd]
  have hsum : (∑ j : Fin n, centeringProj (Fin n) i j • frontalSlice X j) =
      (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) • frontalSlice X j) -
        ∑ j : Fin n, (n : ℝ)⁻¹ • frontalSlice X j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [centeringProj_apply (Fin n), Fintype.card_fin, sub_smul]
  rw [hsum, ← Finset.smul_sum]
  congr 1
  simp

private lemma posDef_submatrix_equiv {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (e : Fin n ≃ Fin m) :
    (M.submatrix e e).PosDef ↔ M.PosDef := by
  constructor
  · intro h
    have hM : M = (M.submatrix e e).submatrix e.symm e.symm := by
      ext i j; simp
    rw [hM]
    exact h.submatrix e.symm.injective
  · exact fun h ↦ h.submatrix e.injective

private lemma mul_inv_of_posDef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    K * K⁻¹ = 1 ∧ K⁻¹ * K = 1 := by
  have hdet : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  exact ⟨Matrix.mul_nonsing_inv K hdet, Matrix.nonsing_inv_mul K hdet⟩

/-- Sample-wise lift of an order-`(m + 1)` dataset tensor `X` into a feature space of shape `F`
via an arbitrary feature map `Φ : Tensor I ℝ → Tensor F ℝ`. -/
def featureTensor {m p n : ℕ} {I : Fin m → ℕ} {F : Fin p → ℕ}
    (Φ : Tensor I ℝ → Tensor F ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    Tensor (Fin.append F (singleDim n)) ℝ :=
  ofFrontalSlices fun i ↦ Φ (frontalSlice X i)

/-- Definitional expansion of `featureTensor`. -/
theorem featureTensor_def {m p n : ℕ} {I : Fin m → ℕ} {F : Fin p → ℕ}
    (Φ : Tensor I ℝ → Tensor F ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    featureTensor Φ X = ofFrontalSlices fun i ↦ Φ (frontalSlice X i) := by rfl

@[simp, grind =]
theorem frontalSlice_featureTensor {m p n : ℕ} {I : Fin m → ℕ} {F : Fin p → ℕ}
    (Φ : Tensor I ℝ → Tensor F ℝ) (X : Tensor (Fin.append I (singleDim n)) ℝ) (i : Fin n) :
    frontalSlice (featureTensor Φ X) i = Φ (frontalSlice X i) := by
  simp [featureTensor_def]

/-- Sample-space `n × n` kernel Gram matrix `K_{i,j} = ⟨ΦX^{(i)}, ΦX^{(j)}⟩_F` of frontal slices
in feature space. -/
def kernelGramMatrix {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ frobeniusInner (frontalSlice ΦX i) (frontalSlice ΦX j)

/-- Definitional expansion of `kernelGramMatrix`. -/
theorem kernelGramMatrix_def {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) :
    kernelGramMatrix ΦX =
      Matrix.of fun i j ↦ frobeniusInner (frontalSlice ΦX i) (frontalSlice ΦX j) := by rfl

@[simp, grind =]
theorem kernelGramMatrix_apply {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) (i j : Fin n) :
    kernelGramMatrix ΦX i j = frobeniusInner (frontalSlice ΦX i) (frontalSlice ΦX j) := by rfl

/-- Identification of `kernelGramMatrix ΦX` with the Einstein Gramian unfolding
`unfoldMatrix ℝ n n (ΦXᵀ *_p ΦX)` and the slice-matrix Gramian `(Ψ_slice ΦX)ᵀ * Ψ_slice ΦX`. -/
theorem kernelGramMatrix_eq_unfoldMatrix {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) :
    kernelGramMatrix ΦX = unfoldMatrix ℝ n n (mul (transpose ΦX) ΦX) ∧
      kernelGramMatrix ΦX = (unfoldSliceMatrix ℝ F ΦX)ᵀ * unfoldSliceMatrix ℝ F ΦX := by
  have hslice : kernelGramMatrix ΦX =
      (unfoldSliceMatrix ℝ F ΦX)ᵀ * unfoldSliceMatrix ℝ F ΦX := by
    ext i j
    rw [kernelGramMatrix_apply, frobeniusInner_def, Matrix.mul_apply]
    rw [← Equiv.sum_comp (colMajorEquiv F)
      fun x ↦ (unfoldSliceMatrix ℝ F ΦX)ᵀ i x * unfoldSliceMatrix ℝ F ΦX x j]
    simp only [Matrix.transpose_apply, unfoldSliceMatrix_apply_colMajorEquiv]
  exact ⟨hslice.trans (unfoldMatrix_transpose_mul_slice ΦX ΦX).symm, hslice⟩

/-- Symmetry of `kernelGramMatrix ΦX`. -/
theorem isSymm_kernelGramMatrix {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) :
    (kernelGramMatrix ΦX).IsSymm := by
  ext i j
  simp [frobeniusInner_comm]

/-- Positive semidefiniteness of `kernelGramMatrix ΦX`. -/
theorem posSemidef_kernelGramMatrix {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) :
    (kernelGramMatrix ΦX).PosSemidef := by
  rw [(kernelGramMatrix_eq_unfoldMatrix ΦX).2, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (unfoldSliceMatrix ℝ F ΦX)

/-- `kernelGramMatrix ΦX` is positive definite if and only if `ΦX` is left `Ψ`-invertible. -/
theorem posDef_kernelGramMatrix_iff {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) :
    (kernelGramMatrix ΦX).PosDef ↔ IsLeftPsiInvertible ΦX := by
  rw [(kernelGramMatrix_eq_unfoldMatrix ΦX).1, unfoldMatrix_eq_submatrix,
    posDef_submatrix_equiv (singleDimProdEquiv n).symm, ← isPosDef_iff_unfoldEquiv,
    isLeftPsiInvertible_iff_isRightPsiInvertible_transpose,
    ← isPosDef_mul_transpose_iff (transpose ΦX), EinsteinTensor.transpose_transpose]

end FeatureAndKernelGram

/-! ### 2. Kernel PCA via the Einstein Product -/

section KernelPCA

/-- The kernel Gram matrix of centered feature data `ΦX - meanTensor ΦX` equals
`centeredGramMatrix (kernelGramMatrix ΦX) = H K H`. -/
theorem kernelGramMatrix_sub_meanTensor {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) :
    kernelGramMatrix (ΦX - meanTensor ΦX) = centeredGramMatrix (kernelGramMatrix ΦX) := by
  rw [sub_meanTensor_local, (kernelGramMatrix_eq_unfoldMatrix _).2,
    unfoldSliceMatrix_lastModeProd, (isSymm_centeringProj (Fin n)).eq, Matrix.transpose_mul,
    (isSymm_centeringProj (Fin n)).eq, centeredGramMatrix_def,
    (kernelGramMatrix_eq_unfoldMatrix ΦX).2]
  simp only [Matrix.mul_assoc]

/-- Entrywise four-term expansion of `centeredGramMatrix K` in terms of row, column, and grand
averages of `K`, holding unconditionally for all `n : ℕ`. -/
theorem centeredGramMatrix_apply_eq_four_terms {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centeredGramMatrix K i j =
      K i j - (n : ℝ)⁻¹ * (∑ k : Fin n, K i k) - (n : ℝ)⁻¹ * (∑ l : Fin n, K l j) +
        (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (∑ k : Fin n, ∑ l : Fin n, K k l) := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (n : ℝ)⁻¹
  have hH : centeringProj (Fin n) = 1 - J := by
    ext a b
    rw [centeringProj_def (Fin n), Fintype.card_fin n]
    simp [J, Matrix.one_apply]
  have halg : (1 - J) * K * (1 - J) = K - K * J - J * K + J * K * J := by noncomm_ring
  rw [centeredGramMatrix_def, hH, halg]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  have hKJ : (K * J) i j = (n : ℝ)⁻¹ * ∑ k : Fin n, K i k := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [J, mul_comm]
  have hJK : (J * K) i j = (n : ℝ)⁻¹ * ∑ l : Fin n, K l j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [J]
  have hJKJ : (J * K * J) i j = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, K k l := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, J, Matrix.of_apply]
    rw [Finset.mul_sum]
    have hswap : (∑ l : Fin n, (∑ k : Fin n, (n : ℝ)⁻¹ * K k l) * (n : ℝ)⁻¹) =
        ∑ l : Fin n, ∑ k : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * K k l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hKJ, hJK, hJKJ]

/-- Errata algebraic identity: replacing `n⁻¹ 𝟏_n` by `centeringProj (Fin n)` in the four-term
expansion produces `(1 - H) K (1 - H)` rather than `H K H`. -/
theorem sub_centeringProj_mul_eq_compl {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    K - centeringProj (Fin n) * K - K * centeringProj (Fin n) +
        centeringProj (Fin n) * K * centeringProj (Fin n) =
      (1 - centeringProj (Fin n)) * K * (1 - centeringProj (Fin n)) := by
  noncomm_ring

/-- Concrete `2 × 2` counterexample showing that `centeredGramMatrix K = H K H` differs from
`K - H K - K H + H K H` for `K = 1`. -/
theorem centeredGramMatrix_ne_literal_formula_counterexample :
    centeredGramMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠
      1 - centeringProj (Fin 2) * 1 - 1 * centeringProj (Fin 2) +
        centeringProj (Fin 2) * 1 * centeringProj (Fin 2) := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [sub_centeringProj_mul_eq_compl, centeredGramMatrix_def] at h01
  simp only [Matrix.mul_one, centeringProj_mul_centeringProj (Fin 2)] at h01
  have hR : (1 - centeringProj (Fin 2)) * (1 - centeringProj (Fin 2)) =
      1 - centeringProj (Fin 2) := by
    calc (1 - centeringProj (Fin 2)) * (1 - centeringProj (Fin 2))
        = 1 - centeringProj (Fin 2) - centeringProj (Fin 2) +
            centeringProj (Fin 2) * centeringProj (Fin 2) := by noncomm_ring
      _ = 1 - centeringProj (Fin 2) := by
          rw [centeringProj_mul_centeringProj (Fin 2)]; abel
  rw [hR, centeringProj_apply (Fin 2), Matrix.sub_apply, Matrix.one_apply,
    centeringProj_apply (Fin 2), Fintype.card_fin] at h01
  norm_num at h01

/-- Upper bound for primal Kernel PCA maximization over orthonormal projection tensors `P`. -/
theorem kernelPca_frobeniusNorm_sq_le_sum_eigenvalues₀ {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) (ΦX : Tensor (Fin.append F (singleDim n)) ℝ)
    {P : Tensor (Fin.append F (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    frobeniusNorm (mul (transpose P) (ΦX - meanTensor ΦX)) ^ 2 ≤
      ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv
          (mul (ΦX - meanTensor ΦX) (transpose (ΦX - meanTensor ΦX)))).mp
          (isSymmetric_mul_transpose (ΦX - meanTensor ΦX))).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ :=
  frobeniusNorm_sq_transpose_mul_le_sum_eigenvalues₀ hd (ΦX - meanTensor ΦX) hP

/-- Global maximization attainment for primal Kernel PCA via the `d` leading left singular slices
of `ΦX - meanTensor ΦX`. -/
theorem kernelPca_exists_orthonormal_max_attainment {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) :
    ∃ P : Tensor (Fin.append F (singleDim d)) ℝ,
      mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair (mul (ΦX - meanTensor ΦX) (transpose (ΦX - meanTensor ΦX)))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (ΦX - meanTensor ΦX) (transpose (ΦX - meanTensor ΦX)))).mp
            (isSymmetric_mul_transpose (ΦX - meanTensor ΦX))).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      frobeniusNorm (mul (transpose P) (ΦX - meanTensor ΦX)) ^ 2 =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (ΦX - meanTensor ΦX) (transpose (ΦX - meanTensor ΦX)))).mp
            (isSymmetric_mul_transpose (ΦX - meanTensor ΦX))).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ∧
      (∀ P' : Tensor (Fin.append F (singleDim d)) ℝ,
        mul (transpose P') P' = id (singleDim d) ℝ →
          frobeniusNorm (mul (transpose P') (ΦX - meanTensor ΦX)) ^ 2 ≤
            frobeniusNorm (mul (transpose P) (ΦX - meanTensor ΦX)) ^ 2) := by
  obtain ⟨U, V, σ, hU, hV, hσ_nn, hσ_anti, _, hsvd, _⟩ := exists_esvd (ΦX - meanTensor ΦX)
  have hatt := esvd_leftSingular_max_attainment hd hU hV hσ_nn hσ_anti hsvd
  dsimp only at hatt
  obtain ⟨hP_orth, _, heig, _, hval_eig, hmax⟩ := hatt
  exact ⟨_, hP_orth, heig, hval_eig, hmax⟩

private lemma singleDimVecEquiv_mulVec_transpose_apply {p n : ℕ} {F : Fin p → ℕ}
    (A : Tensor (Fin.append F (singleDim n)) ℝ) (w : Tensor F ℝ) (i : Fin n) :
    singleDimVecEquiv ℝ n (mulVec (transpose A) w) i =
      frobeniusInner (frontalSlice A i) w := by
  rw [singleDimVecEquiv_apply, EinsteinTensor.mulVec_apply, frobeniusInner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [transpose_apply_multiIdxAppend, frontalSlice_apply]

private lemma sum_smul_frontalSlice_eq_mulVec {p n : ℕ} {F : Fin p → ℕ}
    (A : Tensor (Fin.append F (singleDim n)) ℝ) (u : Fin n → ℝ) :
    (∑ i : Fin n, u i • frontalSlice A i) =
      mulVec A ((singleDimVecEquiv ℝ n).symm u) := by
  funext x
  rw [Finset.sum_apply, EinsteinTensor.mulVec_apply]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun k ↦ ?_).symm
  have hk : (fun _ : Fin 1 ↦ k 0) = k := by
    funext t; exact congrArg k (Subsingleton.elim 0 t)
  simp [Equiv.funUnique_apply, frontalSlice_apply, hk, mul_comm]

/-- Forward Kernel PCA dual reduction: any eigen-tensor `v` of centered feature covariance maps
via `z = (ΦX - meanTensor ΦX)ᵀ *_p v` to an eigenvector of
`centeredGramMatrix (kernelGramMatrix ΦX)` that is nonzero whenever `lam ≠ 0`. -/
theorem kernelPca_dual_eigenvec_of_primal {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) {lam : ℝ} {v : Tensor F ℝ}
    (hv : IsEigenpair (mul (ΦX - meanTensor ΦX) (transpose (ΦX - meanTensor ΦX))) lam v) :
    let z : Fin n → ℝ :=
      singleDimVecEquiv ℝ n (mulVec (transpose (ΦX - meanTensor ΦX)) v)
    centeredGramMatrix (kernelGramMatrix ΦX) *ᵥ z = lam • z ∧
      (lam ≠ 0 → z ≠ 0) := by
  intro z
  set ΦXc := ΦX - meanTensor ΦX
  obtain ⟨hv_ne, hv_eig⟩ := isEigenpair_iff.mp hv
  have hmul : mulVec (mul (transpose ΦXc) ΦXc) (mulVec (transpose ΦXc) v) =
      lam • mulVec (transpose ΦXc) v := by
    calc mulVec (mul (transpose ΦXc) ΦXc) (mulVec (transpose ΦXc) v)
        = mulVec (transpose ΦXc) (mulVec (mul ΦXc (transpose ΦXc)) v) := by
          rw [EinsteinTensor.mulVec_mulVec, EinsteinTensor.mulVec_mulVec,
            EinsteinTensor.mul_assoc]
      _ = lam • mulVec (transpose ΦXc) v := by rw [hv_eig, EinsteinTensor.mulVec_smul]
  have hz_eig : centeredGramMatrix (kernelGramMatrix ΦX) *ᵥ z = lam • z := by
    rw [← kernelGramMatrix_sub_meanTensor, (kernelGramMatrix_eq_unfoldMatrix ΦXc).1]
    have hvec := congrArg (singleDimVecEquiv ℝ n) hmul
    simpa [z, ΦXc, singleDimVecEquiv_mulVec] using hvec
  refine ⟨hz_eig, fun hlam hz0 ↦ hv_ne ?_⟩
  have htr0 : mulVec (transpose ΦXc) v = 0 :=
    (singleDimVecEquiv ℝ n).map_eq_zero_iff.mp hz0
  have hlamv : lam • v = 0 := by
    rw [← hv_eig, ← EinsteinTensor.mulVec_mulVec, htr0, EinsteinTensor.mulVec_zero]
  exact (smul_eq_zero.mp hlamv).resolve_left hlam

/-- Inverse Kernel PCA dual lifting and kernel-only projection formula: any unit eigenvector
`u` of `centeredGramMatrix (kernelGramMatrix ΦX)` with positive eigenvalue `lam` lifts to a unit
eigen-tensor `v` of centered feature covariance whose raw sample projections depend solely on
`kernelGramMatrix ΦX` and `u`. -/
theorem kernelPca_lift_eigenpair_and_projection {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) {lam : ℝ} {u : Fin n → ℝ}
    (hu_eig : centeredGramMatrix (kernelGramMatrix ΦX) *ᵥ u = lam • u)
    (hu_norm : u ⬝ᵥ u = 1) (hlam : 0 < lam) :
    let v : Tensor F ℝ :=
      (Real.sqrt lam)⁻¹ • ∑ i : Fin n, u i • frontalSlice (ΦX - meanTensor ΦX) i
    frobeniusNorm v = 1 ∧
      IsEigenpair (mul (ΦX - meanTensor ΦX) (transpose (ΦX - meanTensor ΦX))) lam v ∧
      singleDimVecEquiv ℝ n (mulVec (transpose ΦX) v) =
        (Real.sqrt lam)⁻¹ • (kernelGramMatrix ΦX *ᵥ (centeringProj (Fin n) *ᵥ u)) := by
  intro v
  set ΦXc := ΦX - meanTensor ΦX
  set uTen := (singleDimVecEquiv ℝ n).symm u
  let w : Tensor F ℝ := ∑ i : Fin n, u i • frontalSlice ΦXc i
  have hw_eq : w = mulVec ΦXc uTen := sum_smul_frontalSlice_eq_mulVec ΦXc u
  have htr_w : mulVec (transpose ΦXc) w = lam • uTen := by
    apply (singleDimVecEquiv ℝ n).injective
    rw [hw_eq, EinsteinTensor.mulVec_mulVec, singleDimVecEquiv_mulVec,
      ← (kernelGramMatrix_eq_unfoldMatrix ΦXc).1,
      LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
    simpa [ΦXc, kernelGramMatrix_sub_meanTensor] using hu_eig
  have hw_norm : frobeniusInner w w = lam := by
    calc frobeniusInner w w
        = ∑ i : Fin n, u i * frobeniusInner (frontalSlice ΦXc i) w := by
          simp only [w, frobeniusInner_sum_left, frobeniusInner_smul_left]
      _ = ∑ i : Fin n, u i * singleDimVecEquiv ℝ n (mulVec (transpose ΦXc) w) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [singleDimVecEquiv_mulVec_transpose_apply]
      _ = lam * (u ⬝ᵥ u) := by
          rw [htr_w, map_smul, LinearEquiv.apply_symm_apply, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      _ = lam := by rw [hu_norm, mul_one]
  have hv_inner : frobeniusInner v v = 1 := by
    have hv_def : v = (Real.sqrt lam)⁻¹ • w := rfl
    rw [hv_def, frobeniusInner_smul_left, frobeniusInner_smul_right, hw_norm]
    have hsq : (Real.sqrt lam)⁻¹ * ((Real.sqrt lam)⁻¹ * lam) =
        ((Real.sqrt lam) ^ 2)⁻¹ * lam := by ring
    rw [hsq, Real.sq_sqrt hlam.le, inv_mul_cancel₀ hlam.ne']
  have hv_norm : frobeniusNorm v = 1 := by
    rw [frobeniusNorm_def, hv_inner, Real.sqrt_one]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, frobeniusNorm_zero] at hv_norm
    norm_num at hv_norm
  have hv_eig : mulVec (mul ΦXc (transpose ΦXc)) v = lam • v := by
    have hv_def : v = (Real.sqrt lam)⁻¹ • w := rfl
    rw [hv_def, EinsteinTensor.mulVec_smul, ← EinsteinTensor.mulVec_mulVec, htr_w,
      EinsteinTensor.mulVec_smul, ← hw_eq, smul_comm]
  have hproj : singleDimVecEquiv ℝ n (mulVec (transpose ΦX) v) =
      (Real.sqrt lam)⁻¹ • (kernelGramMatrix ΦX *ᵥ (centeringProj (Fin n) *ᵥ u)) := by
    have hv_def : v = (Real.sqrt lam)⁻¹ • w := rfl
    rw [hv_def, EinsteinTensor.mulVec_smul, map_smul]
    congr 1
    funext i
    rw [singleDimVecEquiv_mulVec_transpose_apply]
    have hw_cent : w = ∑ j : Fin n, u j •
        ∑ k : Fin n, centeringProj (Fin n) j k • frontalSlice ΦX k := by
      simp only [w, ΦXc, sub_meanTensor_local, frontalSlice_lastModeProd]
    rw [hw_cent, frobeniusInner_sum_right]
    simp only [frobeniusInner_smul_right, frobeniusInner_sum_right, Matrix.mulVec, dotProduct]
    calc (∑ x : Fin n, u x * ∑ x_1 : Fin n,
            centeringProj (Fin n) x x_1 *
              frobeniusInner (frontalSlice ΦX i) (frontalSlice ΦX x_1))
        = ∑ x : Fin n, ∑ k : Fin n,
            kernelGramMatrix ΦX i k * (centeringProj (Fin n) k x * u x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hH : centeringProj (Fin n) x k = centeringProj (Fin n) k x :=
            congr_fun (congr_fun (isSymm_centeringProj (Fin n)).eq k) x
          rw [kernelGramMatrix_apply, hH]
          ring
      _ = ∑ k : Fin n, kernelGramMatrix ΦX i k *
            ∑ x : Fin n, centeringProj (Fin n) k x * u x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  exact ⟨hv_norm, isEigenpair_iff.mpr ⟨hv_ne, hv_eig⟩, hproj⟩

end KernelPCA

/-! ### 3. Kernel LPP via the Einstein Product -/

section KernelLPP

private lemma singleDimVecEquiv_mulVec_transpose_lastModeProd {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (v : Tensor F ℝ) :
    singleDimVecEquiv ℝ n
        (mulVec (transpose ΦX) (mulVec (mul (lastModeProd ΦX S) (transpose ΦX)) v)) =
      (kernelGramMatrix ΦX * Sᵀ) *ᵥ singleDimVecEquiv ℝ n (mulVec (transpose ΦX) v) := by
  have hmul : mulVec (transpose ΦX) (mulVec (mul (lastModeProd ΦX S) (transpose ΦX)) v) =
      mulVec (mul (transpose ΦX) (lastModeProd ΦX S)) (mulVec (transpose ΦX) v) := by
    rw [EinsteinTensor.mulVec_mulVec, EinsteinTensor.mulVec_mulVec, EinsteinTensor.mul_assoc]
  rw [hmul, singleDimVecEquiv_mulVec, unfoldMatrix_transpose_mul_slice,
    unfoldSliceMatrix_lastModeProd, ← Matrix.mul_assoc,
    ← (kernelGramMatrix_eq_unfoldMatrix ΦX).2]

/-- Primal Kernel LPP lower bound over `D`-orthonormal projection tensors in feature space. -/
theorem kernelLpp_trace_ge_sum_genTensorEigenvaluesInc {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) {ΦX : Tensor (Fin.append F (singleDim n)) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hPD : IsPosDef (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX)))
    {P : Tensor (Fin.append F (singleDim d)) ℝ}
    (hP : mul (mul (transpose P) (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))) P =
      id (singleDim d) ℝ) :
    ∑ r : Fin d,
        genTensorEigenvaluesInc
          (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_graphLaplacian hW))
          hPD ⟨r.1, lt_of_lt_of_le r.2 hd⟩ ≤
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) :=
  sum_genTensorEigenvaluesInc_le_trace hd
    (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_graphLaplacian hW)) hPD hP

/-- Primal Kernel LPP attainment via generalized eigen-tensors in feature space. -/
theorem kernelLpp_exists_genOrthonormal_trace_eq {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) {ΦX : Tensor (Fin.append F (singleDim n)) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hPD : IsPosDef (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))) :
    ∃ P : Tensor (Fin.append F (singleDim d)) ℝ,
      mul (mul (transpose P) (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))) P =
        id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsGenEigenpair
          (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))
          (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))
          (genTensorEigenvaluesInc
            (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_graphLaplacian hW))
            hPD ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
          (frontalSlice P r)) ∧
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) =
        ∑ r : Fin d,
          genTensorEigenvaluesInc
            (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_graphLaplacian hW))
            hPD ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := by
  obtain ⟨P, hP, heig, _, htr⟩ :=
    exists_genOrthonormal_trace_eq_sum_genTensorEigenvaluesInc hd
      (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_graphLaplacian hW)) hPD
  exact ⟨P, hP, heig, htr⟩

/-- Invertible-Gramian forward reduction for Kernel LPP: when `IsUnit (kernelGramMatrix ΦX)`,
any solution `v` of the feature-space generalized eigen-equation projects via `z = ΦXᵀ *_p v`
to a solution of `L z = λ D z`. -/
theorem kernelLpp_dual_genEigen_of_isUnit_kernelGramMatrix {p n : ℕ} {F : Fin p → ℕ}
    {ΦX : Tensor (Fin.append F (singleDim n)) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit (kernelGramMatrix ΦX)) (hW : W.IsSymm)
    {lam : ℝ} {v : Tensor F ℝ}
    (hv : mulVec (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX)) v =
      lam • mulVec (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX)) v) :
    let z : Fin n → ℝ := singleDimVecEquiv ℝ n (mulVec (transpose ΦX) v)
    graphLaplacian W *ᵥ z = lam • (degreeMatrix W *ᵥ z) := by
  intro z
  have h1 := congrArg (fun t ↦ singleDimVecEquiv ℝ n (mulVec (transpose ΦX) t)) hv
  rw [singleDimVecEquiv_mulVec_transpose_lastModeProd, EinsteinTensor.mulVec_smul, map_smul,
    singleDimVecEquiv_mulVec_transpose_lastModeProd, (isSymm_graphLaplacian hW).eq,
    (isSymm_degreeMatrix W).eq] at h1
  change (kernelGramMatrix ΦX * graphLaplacian W) *ᵥ z =
    lam • ((kernelGramMatrix ΦX * degreeMatrix W) *ᵥ z) at h1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul] at h1
  obtain ⟨u, hu⟩ := hK
  have h2 := congrArg (fun y ↦ (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) h1
  rw [← hu] at h2
  simpa [Matrix.mulVec_mulVec] using h2

/-- Converse kernel-only lifting for Kernel LPP: when `(kernelGramMatrix ΦX).PosDef`, any
`D`-orthonormal generalized eigenvector matrix `Z` of `(L, D)` lifts via `α = K⁻¹ Z` to a
feature-space projector `P = lastModeProd ΦX αᵀ` whose projected data unfolding is `Zᵀ` and
whose trace equals `∑ r, lam r`. -/
theorem kernelLpp_lift_genOrthonormalCols {p n d : ℕ} {F : Fin p → ℕ}
    {ΦX : Tensor (Fin.append F (singleDim n)) ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hK : (kernelGramMatrix ΦX).PosDef) (hW : W.IsSymm)
    {Z : Matrix (Fin n) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hZ : Zᵀ * degreeMatrix W * Z = 1)
    (heig : ∀ r : Fin d,
      graphLaplacian W *ᵥ (fun i ↦ Z i r) = lam r • (degreeMatrix W *ᵥ fun i ↦ Z i r)) :
    let α : Matrix (Fin n) (Fin d) ℝ := (kernelGramMatrix ΦX)⁻¹ * Z
    let P : Tensor (Fin.append F (singleDim d)) ℝ := lastModeProd ΦX αᵀ
    mul (mul (transpose P) (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))) P =
        id (singleDim d) ℝ ∧
      unfoldMatrix ℝ d n (mul (transpose P) ΦX) = Zᵀ ∧
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) = ∑ r : Fin d, lam r := by
  intro α P
  set K := kernelGramMatrix ΦX
  set Φmat := unfoldSliceMatrix ℝ F ΦX
  obtain ⟨_, hKinvK⟩ := mul_inv_of_posDef hK
  have hKinv_symm : (K⁻¹)ᵀ = K⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_kernelGramMatrix ΦX).eq]
  have hP_unf : unfoldSliceMatrix ℝ F P = Φmat * (K⁻¹ * Z) := by
    simp [P, α, Φmat, K, unfoldSliceMatrix_lastModeProd]
  have hPTPhi : (unfoldSliceMatrix ℝ F P)ᵀ * Φmat = Zᵀ := by
    rw [hP_unf, Matrix.transpose_mul, Matrix.transpose_mul, hKinv_symm]
    calc Zᵀ * K⁻¹ * Φmatᵀ * Φmat
        = Zᵀ * (K⁻¹ * (Φmatᵀ * Φmat)) := by simp only [Matrix.mul_assoc]
      _ = Zᵀ * (K⁻¹ * K) := by rw [← (kernelGramMatrix_eq_unfoldMatrix ΦX).2]
      _ = Zᵀ := by rw [hKinvK, Matrix.mul_one]
  have hPhiTP : Φmatᵀ * unfoldSliceMatrix ℝ F P = Z := by
    calc Φmatᵀ * unfoldSliceMatrix ℝ F P
        = ((unfoldSliceMatrix ℝ F P)ᵀ * Φmat)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Z := by rw [hPTPhi, Matrix.transpose_transpose]
  have hproj : unfoldMatrix ℝ d n (mul (transpose P) ΦX) = Zᵀ := by
    rw [unfoldMatrix_transpose_mul_slice, hPTPhi]
  have horth : mul (mul (transpose P)
      (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))) P = id (singleDim d) ℝ := by
    rw [transpose_mul_eq_id_iff_unfoldSliceMatrix, unfoldEquiv_mul_lastModeProd_transpose,
      (isSymm_degreeMatrix W).eq]
    calc (unfoldSliceMatrix ℝ F P)ᵀ * (Φmat * degreeMatrix W * Φmatᵀ) *
            unfoldSliceMatrix ℝ F P
        = ((unfoldSliceMatrix ℝ F P)ᵀ * Φmat) * degreeMatrix W *
            (Φmatᵀ * unfoldSliceMatrix ℝ F P) := by simp only [Matrix.mul_assoc]
      _ = Zᵀ * degreeMatrix W * Z := by rw [hPTPhi, hPhiTP]
      _ = 1 := hZ
  have hLZ : graphLaplacian W * Z = degreeMatrix W * Z * Matrix.diagonal lam := by
    ext i r
    have hr := congr_fun (heig r) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hr
    rw [Matrix.mul_diagonal, Matrix.mul_apply, hr, mul_comm, Matrix.mul_apply]
  have htr : trace (mul (mul (transpose P)
      (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) = ∑ r : Fin d, lam r := by
    rw [trace_transpose_mul_eq_unfoldSliceMatrix, unfoldEquiv_mul_lastModeProd_transpose,
      (isSymm_graphLaplacian hW).eq]
    have hprod : (unfoldSliceMatrix ℝ F P)ᵀ * (Φmat * graphLaplacian W * Φmatᵀ) *
        unfoldSliceMatrix ℝ F P = Matrix.diagonal lam := by
      calc (unfoldSliceMatrix ℝ F P)ᵀ * (Φmat * graphLaplacian W * Φmatᵀ) *
              unfoldSliceMatrix ℝ F P
          = ((unfoldSliceMatrix ℝ F P)ᵀ * Φmat) * graphLaplacian W *
              (Φmatᵀ * unfoldSliceMatrix ℝ F P) := by simp only [Matrix.mul_assoc]
        _ = Zᵀ * (graphLaplacian W * Z) := by rw [hPTPhi, hPhiTP, Matrix.mul_assoc]
        _ = (Zᵀ * degreeMatrix W * Z) * Matrix.diagonal lam := by
              rw [hLZ]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hZ, Matrix.one_mul]
    rw [hprod, Matrix.trace_diagonal]
  exact ⟨horth, hproj, htr⟩

/-- Global Kernel LPP optimality via kernel-only generalized eigenvectors of `(L, D)` for any
feature dimension `F` when `(kernelGramMatrix ΦX).PosDef`. -/
theorem kernelLpp_exists_kernelOnly_minimizer {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ n) {ΦX : Tensor (Fin.append F (singleDim n)) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hK : (kernelGramMatrix ΦX).PosDef)
    (hW : W.IsSymm) (hnn : ∀ i j : Fin n, 0 ≤ W i j)
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    ∃ Z : Matrix (Fin n) (Fin d) ℝ,
      let P := lastModeProd ΦX ((kernelGramMatrix ΦX)⁻¹ * Z)ᵀ
      Zᵀ * degreeMatrix W * Z = 1 ∧
      mul (mul (transpose P) (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))) P =
        id (singleDim d) ℝ ∧
      unfoldMatrix ℝ d n (mul (transpose P) ΦX) = Zᵀ ∧
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) =
        ∑ r : Fin d,
          (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
            (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) ∧
      (∀ P' : Tensor (Fin.append F (singleDim d)) ℝ,
        mul (mul (transpose P') (mul (lastModeProd ΦX (degreeMatrix W)) (transpose ΦX))) P' =
          id (singleDim d) ℝ →
        trace (mul (mul (transpose P)
          (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) ≤
          trace (mul (mul (transpose P')
            (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P')) := by
  obtain ⟨Y, hY_orth, hY_eig, _⟩ :=
    laplacianEigenmap_exists_genEigen_localityLoss_eq hd hW hnn hpos
  let Z : Matrix (Fin n) (Fin d) ℝ := Yᵀ
  have hZ_orth : Zᵀ * degreeMatrix W * Z = 1 := by
    simpa [Z] using hY_orth
  have hZ_eig : ∀ r : Fin d,
      graphLaplacian W *ᵥ (fun i ↦ Z i r) =
        (posSemidef_normalizedLaplacian hW hnn).isHermitian.eigenvaluesInc
          (Fin.castLE (hd.trans_eq (Fintype.card_fin n).symm) r) •
            (degreeMatrix W *ᵥ fun i ↦ Z i r) := fun r ↦ by
    simpa [Z] using hY_eig r
  obtain ⟨hP_orth, hP_proj, hP_tr⟩ := kernelLpp_lift_genOrthonormalCols hK hW hZ_orth hZ_eig
  refine ⟨Z, hZ_orth, hP_orth, ?_, hP_tr, fun P' hP' ↦ ?_⟩
  · simpa [Z] using hP_proj
  · rw [hP_tr]
    let Y' : Matrix (Fin d) (Fin n) ℝ := unfoldMatrix ℝ d n (mul (transpose P') ΦX)
    have hY'_eq : Y' = (unfoldSliceMatrix ℝ F P')ᵀ * unfoldSliceMatrix ℝ F ΦX :=
      unfoldMatrix_transpose_mul_slice P' ΦX
    have hY'_orth : Y' * degreeMatrix W * Y'ᵀ = 1 := by
      have h1 := (transpose_mul_eq_id_iff_unfoldSliceMatrix _ P').mp hP'
      rw [unfoldEquiv_mul_lastModeProd_transpose, (isSymm_degreeMatrix W).eq] at h1
      simpa [Y', hY'_eq, Matrix.transpose_mul, Matrix.mul_assoc] using h1
    have htr' : trace (mul (mul (transpose P')
        (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P') =
        matrixLocalityLoss W Y' := by
      rw [trace_transpose_mul_eq_unfoldSliceMatrix, unfoldEquiv_mul_lastModeProd_transpose,
        (isSymm_graphLaplacian hW).eq, matrixLocalityLoss_eq_trace hW]
      simp [Y', hY'_eq, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr']
    exact laplacianEigenmap_localityLoss_ge_sum_eigenvaluesInc hd hW hnn hpos hY'_orth

end KernelLPP

/-! ### 4. Kernel ONPP and Kernel OLPP via the Einstein Product -/

section KernelONPPAndOLPP

/-- Primal Kernel ONPP lower bound over orthonormal projection tensors in feature space. -/
theorem kernelOnpp_trace_ge_sum_eigenvaluesInc {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) (ΦX : Tensor (Fin.append F (singleDim n)) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) {P : Tensor (Fin.append F (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv
          (mul (lastModeProd ΦX (lleMatrix W)) (transpose ΦX))).mp
          (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_lleMatrix W))).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ≤
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (lleMatrix W)) (transpose ΦX))) P) :=
  sum_symmEigenvaluesInc_le_trace hd
    (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_lleMatrix W)) hP

/-- Primal Kernel ONPP global minimization attainment via orthonormal eigen-tensors. -/
theorem kernelOnpp_exists_orthonormal_trace_eq {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) (ΦX : Tensor (Fin.append F (singleDim n)) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ P : Tensor (Fin.append F (singleDim d)) ℝ,
      mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair (mul (lastModeProd ΦX (lleMatrix W)) (transpose ΦX))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd ΦX (lleMatrix W)) (transpose ΦX))).mp
            (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_lleMatrix W))).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (lleMatrix W)) (transpose ΦX))) P) =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd ΦX (lleMatrix W)) (transpose ΦX))).mp
            (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_lleMatrix W))).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  obtain ⟨P, hP, heig, _, htr⟩ :=
    exists_orthonormal_trace_eq_sum_symmEigenvaluesInc hd
      (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_lleMatrix W))
  exact ⟨P, hP, heig, htr⟩

/-- Dual Kernel ONPP eigen-equation: any eigen-tensor `v` of
`ΦX ×_{p+1} lleMatrix W *_1 ΦXᵀ` maps via `z = ΦXᵀ *_p v` to a solution of
`(kernelGramMatrix ΦX * lleMatrix W) *ᵥ z = lam • z`. -/
theorem kernelOnpp_dual_eigenvec_of_primal {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℝ} {v : Tensor F ℝ}
    (hv : IsEigenpair (mul (lastModeProd ΦX (lleMatrix W)) (transpose ΦX)) lam v) :
    let z : Fin n → ℝ := singleDimVecEquiv ℝ n (mulVec (transpose ΦX) v)
    (kernelGramMatrix ΦX * lleMatrix W) *ᵥ z = lam • z ∧
      (lam ≠ 0 → z ≠ 0) := by
  intro z
  obtain ⟨hv_ne, hv_eig⟩ := isEigenpair_iff.mp hv
  have h1 := congrArg (fun t ↦ singleDimVecEquiv ℝ n (mulVec (transpose ΦX) t)) hv_eig
  rw [singleDimVecEquiv_mulVec_transpose_lastModeProd, (isSymm_lleMatrix W).eq,
    EinsteinTensor.mulVec_smul, map_smul] at h1
  refine ⟨h1, fun hlam hz0 ↦ hv_ne ?_⟩
  have htr0 : mulVec (transpose ΦX) v = 0 :=
    (singleDimVecEquiv ℝ n).map_eq_zero_iff.mp hz0
  have hlamv : lam • v = 0 := by
    rw [← hv_eig, ← EinsteinTensor.mulVec_mulVec, htr0, EinsteinTensor.mulVec_zero]
  exact (smul_eq_zero.mp hlamv).resolve_left hlam

private def idxTwoTwo (i : Fin 2) : MultiIdx dimTwoTwo :=
  fun k ↦ Fin.cast (by rw [dimTwoTwo_def]; fin_cases k <;> rfl) i

private lemma idxTwoTwo_injective : Function.Injective idxTwoTwo := fun _ _ h ↦
  Fin.ext (congrArg (fun f ↦ (f 0 : ℕ)) h)

private def idxThreeTwoTwo (i : Fin 3) : MultiIdx dimTwoTwo :=
  (colMajorEquiv dimTwoTwo).symm ⟨i.1, by
    have : ∏ r : Fin 2, dimTwoTwo r = 4 := by simp [dimTwoTwo_def, Fin.prod_univ_two]
    omega⟩

private lemma idxThreeTwoTwo_injective : Function.Injective idxThreeTwoTwo := fun _ _ h ↦
  Fin.ext (Fin.mk.inj ((colMajorEquiv dimTwoTwo).symm.injective h))

/-- Concrete order-3 counterexample showing that the transposed factor order
`(1 - W) * (1 - Wᵀ)` differs from `lleMatrix W` in the dual Kernel ONPP operator for a
hollow, entrywise nonnegative, non-symmetric row-stochastic weight matrix `W`. -/
theorem kernelOnpp_literal_factor_order_counterexample :
    ∃ (ΦX : Tensor (Fin.append dimTwoTwo (singleDim 3)) ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ),
      W *ᵥ onesVec 3 = onesVec 3 ∧
      (∀ i : Fin 3, W i i = 0) ∧
      (∀ i j : Fin 3, 0 ≤ W i j) ∧
      kernelGramMatrix ΦX = 1 ∧
      (kernelGramMatrix ΦX * lleMatrix W) *ᵥ onesVec 3 = 0 ∧
      (kernelGramMatrix ΦX * ((1 - W) * (1 - Wᵀ))) *ᵥ onesVec 3 ≠ 0 := by
  let ΦX : Tensor (Fin.append dimTwoTwo (singleDim 3)) ℝ :=
    ofFrontalSlices fun i ↦ Pi.single (idxThreeTwoTwo i) 1
  let W : Matrix (Fin 3) (Fin 3) ℝ := lleErrataWeightMatrix
  have hW_row : W *ᵥ onesVec 3 = onesVec 3 := by
    funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [W, lleErrataWeightMatrix_apply]
  have hW_diag : ∀ i : Fin 3, W i i = 0 := fun i ↦ by
    fin_cases i <;> simp [W, lleErrataWeightMatrix_apply]
  have hW_nn : ∀ i j : Fin 3, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W, lleErrataWeightMatrix_apply]
  have hK : kernelGramMatrix ΦX = 1 := by
    ext i j
    rw [kernelGramMatrix_apply, Matrix.one_apply]
    simp only [ΦX, frontalSlice_ofFrontalSlices, frobeniusInner_def]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (idxThreeTwoTwo i)]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxi : x = idxThreeTwoTwo i
      · have hxj : x ≠ idxThreeTwoTwo j := fun h ↦
          hij (idxThreeTwoTwo_injective (hxi.symm.trans h))
        simp [Pi.single_eq_of_ne hxj]
      · simp [Pi.single_eq_of_ne hxi]
  refine ⟨ΦX, W, hW_row, hW_diag, hW_nn, hK, ?_, ?_⟩
  · rw [hK, Matrix.one_mul, lleMatrix_mulVec_onesVec_of_rowSum_one hW_row]
  · rw [hK, Matrix.one_mul]
    intro h0
    have h00 := congr_fun h0 0
    simp [W, Matrix.mulVec, dotProduct, Matrix.mul_apply, lleErrataWeightMatrix_apply,
      Fin.sum_univ_three] at h00

/-- Primal Kernel OLPP lower bound over orthonormal projection tensors in feature space. -/
theorem kernelOlpp_trace_ge_sum_eigenvaluesInc {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) (ΦX : Tensor (Fin.append F (singleDim n)) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {P : Tensor (Fin.append F (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv
          (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))).mp
          (isSymmetric_mul_lastModeProd_transpose ΦX
            (isSymm_graphLaplacian hW))).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ≤
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) :=
  sum_symmEigenvaluesInc_le_trace hd
    (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_graphLaplacian hW)) hP

/-- Primal Kernel OLPP global minimization attainment via orthonormal eigen-tensors. -/
theorem kernelOlpp_exists_orthonormal_trace_eq {p n d : ℕ} {F : Fin p → ℕ}
    (hd : d ≤ ∏ r, F r) (ΦX : Tensor (Fin.append F (singleDim n)) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    ∃ P : Tensor (Fin.append F (singleDim d)) ℝ,
      mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))).mp
            (isSymmetric_mul_lastModeProd_transpose ΦX
              (isSymm_graphLaplacian hW))).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      trace (mul (mul (transpose P)
        (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))) P) =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX))).mp
            (isSymmetric_mul_lastModeProd_transpose ΦX
              (isSymm_graphLaplacian hW))).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  obtain ⟨P, hP, heig, _, htr⟩ :=
    exists_orthonormal_trace_eq_sum_symmEigenvaluesInc hd
      (isSymmetric_mul_lastModeProd_transpose ΦX (isSymm_graphLaplacian hW))
  exact ⟨P, hP, heig, htr⟩

/-- Repaired dual Kernel OLPP eigen-equation: any eigen-tensor `v` of
`ΦX ×_{p+1} graphLaplacian W *_1 ΦXᵀ` maps via `z = ΦXᵀ *_p v` to a solution of
`(kernelGramMatrix ΦX * graphLaplacian W) *ᵥ z = lam • z`. -/
theorem kernelOlpp_dual_eigenvec_of_primal {p n : ℕ} {F : Fin p → ℕ}
    (ΦX : Tensor (Fin.append F (singleDim n)) ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) {lam : ℝ} {v : Tensor F ℝ}
    (hv : IsEigenpair (mul (lastModeProd ΦX (graphLaplacian W)) (transpose ΦX)) lam v) :
    let z : Fin n → ℝ := singleDimVecEquiv ℝ n (mulVec (transpose ΦX) v)
    (kernelGramMatrix ΦX * graphLaplacian W) *ᵥ z = lam • z ∧
      (lam ≠ 0 → z ≠ 0) := by
  intro z
  obtain ⟨hv_ne, hv_eig⟩ := isEigenpair_iff.mp hv
  have h1 := congrArg (fun t ↦ singleDimVecEquiv ℝ n (mulVec (transpose ΦX) t)) hv_eig
  rw [singleDimVecEquiv_mulVec_transpose_lastModeProd, (isSymm_graphLaplacian hW).eq,
    EinsteinTensor.mulVec_smul, map_smul] at h1
  refine ⟨h1, fun hlam hz0 ↦ hv_ne ?_⟩
  have htr0 : mulVec (transpose ΦX) v = 0 :=
    (singleDimVecEquiv ℝ n).map_eq_zero_iff.mp hz0
  have hlamv : lam • v = 0 := by
    rw [← hv_eig, ← EinsteinTensor.mulVec_mulVec, htr0, EinsteinTensor.mulVec_zero]
  exact (smul_eq_zero.mp hlamv).resolve_left hlam

/-- Concrete order-3 errata counterexample for Kernel OLPP showing that `onesVec 2 ≠ 0` is a
unit-eigenvalue eigenvector of `kernelGramMatrix ΦX` while lying in the kernel of
`kernelGramMatrix ΦX * graphLaplacian W`. -/
theorem kernelOlpp_dropped_laplacian_counterexample :
    ∃ (ΦX : Tensor (Fin.append dimTwoTwo (singleDim 2)) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧
      kernelGramMatrix ΦX = 1 ∧
      onesVec 2 ≠ 0 ∧
      kernelGramMatrix ΦX *ᵥ onesVec 2 = (1 : ℝ) • onesVec 2 ∧
      (kernelGramMatrix ΦX * graphLaplacian W) *ᵥ onesVec 2 = 0 ∧
      (kernelGramMatrix ΦX * graphLaplacian W) *ᵥ onesVec 2 ≠ (1 : ℝ) • onesVec 2 := by
  let ΦX : Tensor (Fin.append dimTwoTwo (singleDim 2)) ℝ :=
    ofFrontalSlices fun i ↦ Pi.single (idxTwoTwo i) 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
  have hW_symm : W.IsSymm := by
    ext i j; simp [W, eq_comm]
  have hW_nn : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by
    simp only [W, Matrix.of_apply]; split_ifs <;> norm_num
  have hK : kernelGramMatrix ΦX = 1 := by
    ext i j
    rw [kernelGramMatrix_apply, Matrix.one_apply]
    simp only [ΦX, frontalSlice_ofFrontalSlices, frobeniusInner_def]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (idxTwoTwo i)]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxi : x = idxTwoTwo i
      · have hxj : x ≠ idxTwoTwo j := fun h ↦ hij (idxTwoTwo_injective (hxi.symm.trans h))
        simp [Pi.single_eq_of_ne hxj]
      · simp [Pi.single_eq_of_ne hxi]
  have hones_ne : onesVec 2 ≠ 0 := onesVec_ne_zero (by decide)
  have hKL_zero : (kernelGramMatrix ΦX * graphLaplacian W) *ᵥ onesVec 2 = 0 := by
    rw [hK, Matrix.one_mul, graphLaplacian_mulVec_onesVec]
  refine ⟨ΦX, W, hW_symm, hW_nn, hK, hones_ne, ?_, hKL_zero, ?_⟩
  · rw [hK, Matrix.one_mulVec, one_smul]
  · rw [hKL_zero, one_smul]
    exact hones_ne.symm

end KernelONPPAndOLPP

/-! ### 5. Supervised PCA via Empirical HSIC and Class-Repulsion Graphs -/

section SupervisedAndRepulsion

/-- Empirical-HSIC Supervised PCA-Einstein trace objective
`trace (Pᵀ *_m (X ×_{m+1} (H K_L H) *_1 Xᵀ) *_m P)` for label kernel `KL`. -/
noncomputable def supervisedPcaObjective {m d n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (KL : Matrix (Fin n) (Fin n) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) : ℝ :=
  trace (mul (mul (transpose P)
    (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
      (transpose X))) P)

/-- Definitional expansion of `supervisedPcaObjective`. -/
theorem supervisedPcaObjective_def {m d n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (KL : Matrix (Fin n) (Fin n) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    supervisedPcaObjective X KL P =
      trace (mul (mul (transpose P)
        (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
          (transpose X))) P) := by
  rfl

/-- Symmetry of the empirical-HSIC covariance tensor `X ×_{m+1} (H K_L H) *_1 Xᵀ` for symmetric
label kernel `KL`. -/
theorem isSymmetric_supervisedPcaCovTensor {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) {KL : Matrix (Fin n) (Fin n) ℝ}
    (hKL : KL.IsSymm) :
    IsSymmetric
      (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
        (transpose X)) := by
  rw [← centeredGramMatrix_def]
  exact isSymmetric_mul_lastModeProd_transpose X (isSymm_centeredGramMatrix hKL)

/-- Positive semidefiniteness of the empirical-HSIC covariance tensor `X ×_{m+1} (H K_L H) *_1 Xᵀ`
for positive-semidefinite label kernel `KL`. -/
theorem isPosSemidef_supervisedPcaCovTensor {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) {KL : Matrix (Fin n) (Fin n) ℝ}
    (hKL : KL.PosSemidef) :
    IsPosSemidef
      (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
        (transpose X)) := by
  rw [← centeredGramMatrix_def]
  exact isPosSemidef_mul_lastModeProd_transpose X (posSemidef_centeredGramMatrix hKL)

/-- Global upper bound on `supervisedPcaObjective X KL P` over orthonormal projection tensors. -/
theorem supervisedPcaObjective_le_sum_eigenvalues₀ {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {KL : Matrix (Fin n) (Fin n) ℝ} (hKL : KL.IsSymm)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    supervisedPcaObjective X KL P ≤
      ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv
          (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
            (transpose X))).mp
          (isSymmetric_supervisedPcaCovTensor X hKL)).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  rw [supervisedPcaObjective_def]
  exact trace_le_sum_symmEigenvalues₀ hd (isSymmetric_supervisedPcaCovTensor X hKL) hP

/-- Global maximization attainment for `supervisedPcaObjective X KL` via the `d` leading
orthonormal eigen-tensors of the empirical-HSIC covariance tensor. -/
theorem supervisedPca_exists_orthonormal_eq_sum_eigenvalues₀ {m d n : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {KL : Matrix (Fin n) (Fin n) ℝ} (hKL : KL.IsSymm) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair
          (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
            (transpose X))
          (((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
              (transpose X))).mp
            (isSymmetric_supervisedPcaCovTensor X hKL)).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      supervisedPcaObjective X KL P =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv
            (mul (lastModeProd X (centeringProj (Fin n) * KL * centeringProj (Fin n)))
              (transpose X))).mp
            (isSymmetric_supervisedPcaCovTensor X hKL)).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (transpose P') P' = id (singleDim d) ℝ →
          supervisedPcaObjective X KL P' ≤ supervisedPcaObjective X KL P) := by
  obtain ⟨P, hP, heig, _, htr⟩ :=
    exists_orthonormal_trace_eq_sum_symmEigenvalues₀ hd
      (isSymmetric_supervisedPcaCovTensor X hKL)
  rw [← supervisedPcaObjective_def] at htr
  refine ⟨P, hP, heig, htr, fun P' hP' ↦ ?_⟩
  rw [htr]
  exact supervisedPcaObjective_le_sum_eigenvalues₀ hd X hKL hP'

/-- Setting `KL = 1` recovers the unsupervised higher-order PCA objective
`pcaObjective (mul (transpose P) X)`. -/
theorem supervisedPcaObjective_one_eq_pcaObjective {m d n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    supervisedPcaObjective X 1 P = pcaObjective (mul (transpose P) X) := by
  have hcov :
      mul (lastModeProd X (centeringProj (Fin n) * 1 * centeringProj (Fin n))) (transpose X) =
        mul (lastModeProd X (centeringProj (Fin n)))
          (transpose (lastModeProd X (centeringProj (Fin n)))) := by
    have hfac :=
      (mode_congruence_transpose_and_gram_factorization X (centeringProj (Fin n))
        (centeringProj (Fin n))).2
    rw [(isSymm_centeringProj (Fin n)).eq] at hfac
    rw [Matrix.mul_one]
    exact hfac
  rw [supervisedPcaObjective_def, hcov, ← frobeniusNorm_sq_transpose_mul_eq_trace,
    EinsteinTensor.mul_lastModeProd, ← sub_meanTensor_local, frobeniusNorm_sq_eq_sum_frontalSlice,
    pcaObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frontalSlice_sub, frontalSlice_meanTensor]

/-- Zero-diagonal property of `repulsionWeightMatrix`. -/
theorem repulsionWeightMatrix_diag_eq_zero {n : ℕ} {κ : Type*}
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] (i : Fin n) :
    repulsionWeightMatrix adj labels i i = 0 := by
  simp [repulsionWeightMatrix_apply]

/-- Entrywise nonnegativity of `repulsionWeightMatrix`. -/
theorem repulsionWeightMatrix_nonneg {n : ℕ} {κ : Type*}
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] (i j : Fin n) :
    0 ≤ repulsionWeightMatrix adj labels i j := by
  rw [repulsionWeightMatrix_apply]
  split_ifs <;> norm_num

/-- Symmetry of `repulsionWeightMatrix` when the underlying adjacency relation is symmetric. -/
theorem isSymm_repulsionWeightMatrix {n : ℕ} {κ : Type*}
    {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] (hadj : Std.Symm adj) :
    (repulsionWeightMatrix adj labels).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, repulsionWeightMatrix_apply]
  have hiff : (adj j i ∧ j ≠ i ∧ labels j ≠ labels i) ↔
      (adj i j ∧ i ≠ j ∧ labels i ≠ labels j) :=
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hadj.symm j i h1, h2.symm, h3.symm⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨hadj.symm i j h1, h2.symm, h3.symm⟩⟩
  simp [hiff]

/-- Symmetry of `supervisedRepulsionWeightMatrix W β adj labels` when `W` and `adj` are
symmetric. -/
theorem isSymm_supervisedRepulsionWeightMatrix {n : ℕ} {κ : Type*}
    {W : Matrix (Fin n) (Fin n) ℝ} (β : ℝ)
    {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] (hW : W.IsSymm) (hadj : Std.Symm adj) :
    (supervisedRepulsionWeightMatrix W β adj labels).IsSymm := by
  rw [supervisedRepulsionWeightMatrix_def]
  exact hW.add ((isSymm_repulsionWeightMatrix labels hadj).smul β)

/-- Entrywise nonnegativity of `supervisedRepulsionWeightMatrix W β adj labels` for nonnegative
base weights `W` and `0 ≤ β`. -/
theorem supervisedRepulsionWeightMatrix_nonneg {n : ℕ} {κ : Type*}
    {W : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ]
    (hW : ∀ i j : Fin n, 0 ≤ W i j) (hβ : 0 ≤ β) (i j : Fin n) :
    0 ≤ supervisedRepulsionWeightMatrix W β adj labels i j := by
  rw [supervisedRepulsionWeightMatrix_apply]
  exact add_nonneg (hW i j) (mul_nonneg hβ (repulsionWeightMatrix_nonneg adj labels i j))

/-- For a complete off-diagonal graph (`∀ i j, i ≠ j → adj i j`), `repulsionWeightMatrix`
decomposes as the all-ones matrix minus the same-class block indicator matrix. -/
theorem repulsionWeightMatrix_eq_allOnes_sub_sameClass_of_complete {n : ℕ} {κ : Type*}
    {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ]
    (hadj : ∀ i j : Fin n, i ≠ j → adj i j) :
    repulsionWeightMatrix adj labels =
      (Matrix.of fun _ _ ↦ (1 : ℝ)) -
        Matrix.of fun i j ↦ if labels i = labels j then (1 : ℝ) else 0 := by
  ext i j
  rw [repulsionWeightMatrix_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hadj_ij : adj i j := hadj i j hij
    by_cases hlbl : labels i = labels j <;> simp [hij, hadj_ij, hlbl]

end SupervisedAndRepulsion

/-! ### 6. Joint Intended-Domain Non-Vacuity on a Concrete Higher-Order Dataset -/

section IntendedDomainNonVacuity

/-- Non-diagonal `2 × 2 × 4` dataset tensor whose unfolding has `4` on the diagonal and `1` off
the diagonal, witnessing full right and left `Ψ`-invertibility. -/
noncomputable def intendedDataset : Tensor (Fin.append dimTwoTwo (singleDim 4)) ℝ :=
  (unfoldEquiv ℝ dimTwoTwo (singleDim 4)).symm
    (posDefWitnessMatrix.submatrix (fun p ↦ p)
      (finCongr (by simp [dimTwoTwo_def, Fin.prod_univ_two]) :
        Fin (∏ s, singleDim 4 s) ≃ Fin (∏ r, dimTwoTwo r)))

/-- Definitional expansion of `intendedDataset`. -/
theorem intendedDataset_def :
    intendedDataset =
      (unfoldEquiv ℝ dimTwoTwo (singleDim 4)).symm
        (posDefWitnessMatrix.submatrix (fun p ↦ p)
          (finCongr (by simp [dimTwoTwo_def, Fin.prod_univ_two]) :
            Fin (∏ s, singleDim 4 s) ≃ Fin (∏ r, dimTwoTwo r))) := by rfl

/-- Concrete `4 × 4` Gaussian similarity weight matrix (`σ = 1`) on `intendedDataset`. -/
noncomputable def intendedWeights : Matrix (Fin 4) (Fin 4) ℝ :=
  gaussianWeightMatrix intendedDataset 1

/-- Definitional expansion of `intendedWeights`. -/
theorem intendedWeights_def :
    intendedWeights = gaussianWeightMatrix intendedDataset 1 := by rfl

/-- Balanced two-class label assignment `![0, 0, 1, 1]` on the four samples of
`intendedDataset`. -/
def intendedLabels : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Definitional expansion of `intendedLabels`. -/
theorem intendedLabels_def : intendedLabels = ![0, 0, 1, 1] := by rfl

/-- Joint non-vacuity verification confirming simultaneously that `(intendedDataset,
intendedWeights, intendedLabels)` satisfies all standing positivity, `Ψ`-invertibility,
order-4 covariance positive-definiteness, Laplacian semidefiniteness, and nontrivial repulsion
hypotheses across all methods. -/
theorem intendedDataset_joint_nonvacuity :
    (intendedWeights.IsSymm ∧
      (∀ i j : Fin 4, 0 ≤ intendedWeights i j) ∧
      (∀ i : Fin 4, 0 < ∑ j : Fin 4, intendedWeights i j)) ∧
    (IsRightPsiInvertible intendedDataset ∧
      IsLeftPsiInvertible intendedDataset ∧
      (kernelGramMatrix intendedDataset).PosDef) ∧
    IsPosDef (mul intendedDataset (transpose intendedDataset)) ∧
    IsPosDef (mul (lastModeProd intendedDataset (degreeMatrix intendedWeights))
      (transpose intendedDataset)) ∧
    ((graphLaplacian intendedWeights).PosSemidef ∧
      (normalizedLaplacian intendedWeights).PosSemidef ∧
      repulsionWeightMatrix (fun i j : Fin 4 ↦ i ≠ j) intendedLabels ≠ 0) := by
  have hW_symm : intendedWeights.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, intendedWeights_def, gaussianWeightMatrix_apply,
      gaussianWeightMatrix_apply]
    have hneg : frontalSlice intendedDataset j - frontalSlice intendedDataset i =
        -(frontalSlice intendedDataset i - frontalSlice intendedDataset j) := by abel
    rw [hneg, frobeniusNorm_neg]
  have hW_pos_entry : ∀ i j : Fin 4, 0 < intendedWeights i j := fun i j ↦ by
    rw [intendedWeights_def, gaussianWeightMatrix_apply]
    exact Real.exp_pos _
  have hW_nn : ∀ i j : Fin 4, 0 ≤ intendedWeights i j := fun i j ↦ (hW_pos_entry i j).le
  have hW_row : ∀ i : Fin 4, 0 < ∑ j : Fin 4, intendedWeights i j := fun i ↦
    Finset.sum_pos (fun j _ ↦ hW_pos_entry i j) Finset.univ_nonempty
  have hinv_mat : posDefWitnessMatrix *
      unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness) = 1 ∧
      unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness) * posDefWitnessMatrix = 1 := by
    have hM : unfoldEquiv ℝ dimTwoTwo dimTwoTwo posDefWitness = posDefWitnessMatrix := by
      rw [posDefWitness_def, LinearEquiv.apply_symm_apply]
    have h1 := congrArg (unfoldEquiv ℝ dimTwoTwo dimTwoTwo)
      (mul_inv_of_isInvertible isInvertible_posDefWitness)
    have h2 := congrArg (unfoldEquiv ℝ dimTwoTwo dimTwoTwo)
      (inv_mul_of_isInvertible isInvertible_posDefWitness)
    rw [unfoldEquiv_mul, hM, unfoldEquiv_id] at h1 h2
    exact ⟨h1, h2⟩
  let e4 : Fin (∏ s, singleDim 4 s) ≃ Fin (∏ r, dimTwoTwo r) :=
    finCongr (by simp [dimTwoTwo_def, Fin.prod_univ_two])
  have hRight : IsRightPsiInvertible intendedDataset := by
    rw [isRightPsiInvertible_iff]
    refine ⟨(unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness)).submatrix
      e4 (fun q ↦ q), ?_⟩
    rw [intendedDataset_def, LinearEquiv.apply_symm_apply]
    ext p q
    rw [Matrix.mul_apply, ← hinv_mat.1, Matrix.mul_apply]
    exact Equiv.sum_comp e4 fun k' ↦
      posDefWitnessMatrix p k' * unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness) k' q
  have hLeft : IsLeftPsiInvertible intendedDataset := by
    rw [isLeftPsiInvertible_iff]
    refine ⟨(unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness)).submatrix
      e4 (fun q ↦ q), ?_⟩
    rw [intendedDataset_def, LinearEquiv.apply_symm_apply]
    have hmat :
        (unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness)).submatrix e4 (fun q ↦ q) *
          posDefWitnessMatrix.submatrix (fun p ↦ p) e4 = 1 := by
      ext p q
      rw [Matrix.mul_apply]
      simp only [Matrix.submatrix_apply]
      have hsum : (∑ k : Fin (∏ r, dimTwoTwo r),
          unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness) (e4 p) k *
            posDefWitnessMatrix k (e4 q)) =
          (unfoldEquiv ℝ dimTwoTwo dimTwoTwo (inv posDefWitness) * posDefWitnessMatrix)
            (e4 p) (e4 q) := by
        rw [Matrix.mul_apply]
      rw [hsum, hinv_mat.2, Matrix.one_apply, Matrix.one_apply]
      simp [e4.injective.eq_iff]
    exact hmat
  have hK_pd : (kernelGramMatrix intendedDataset).PosDef :=
    (posDef_kernelGramMatrix_iff intendedDataset).mpr hLeft
  have hXX_pd : IsPosDef (mul intendedDataset (transpose intendedDataset)) :=
    (isPosDef_mul_transpose_iff intendedDataset).mpr hRight
  have hD_pd : IsPosDef (mul (lastModeProd intendedDataset (degreeMatrix intendedWeights))
      (transpose intendedDataset)) :=
    (isPosDef_mul_lastModeProd_transpose_iff intendedDataset
      (posDef_degreeMatrix_of_pos hW_row)).mpr hRight
  have hRep_ne : repulsionWeightMatrix (fun i j : Fin 4 ↦ i ≠ j) intendedLabels ≠ 0 := by
    intro h0
    have h02 := congr_fun (congr_fun h0 0) 2
    simp [repulsionWeightMatrix_apply, intendedLabels_def] at h02
  exact ⟨⟨hW_symm, hW_nn, hW_row⟩, ⟨hRight, hLeft, hK_pd⟩, hXX_pd, hD_pd,
    ⟨posSemidef_graphLaplacian hW_symm hW_nn,
     posSemidef_normalizedLaplacian hW_symm hW_nn, hRep_ne⟩⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2403_18171
