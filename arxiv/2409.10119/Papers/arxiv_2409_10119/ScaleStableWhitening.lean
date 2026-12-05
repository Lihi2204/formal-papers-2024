module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, Giuseppe
   Toscani, "Extending the Gini Index to Higher Dimensions via Whitening Processes",
   arXiv:2409.10119, https://arxiv.org/abs/2409.10119, DOI: https://doi.org/10.4171/rlm/1050.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Procedures
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Scale-Stable Whitening Processes for Random Vectors and Probability Laws

Measure-theoretic and random-vector whitening processes on $\mathbb{R}^\iota$, coordinate
standardization, Gaussian whitening, and scale stability for Cholesky and correlation (ZCA-cor)
whitening.

## Main declarations

- `Papers.arxiv_2409_10119.memLp_two_map_toEuclideanLin`,
  `Papers.arxiv_2409_10119.memLp_two_map_add_const`,
  `Papers.arxiv_2409_10119.integral_map_toEuclideanLin`,
  `Papers.arxiv_2409_10119.integral_map_add_const`,
  `Papers.arxiv_2409_10119.covMatrix_map_toEuclideanLin`,
  `Papers.arxiv_2409_10119.covMatrix_map_add_const`: pushforward of second moments, means, and
  covariance matrices under Euclidean linear maps and translations.
- `Papers.arxiv_2409_10119.PosDef.conj_diagonal`,
  `Papers.arxiv_2409_10119.varDiag_conj_diagonal`,
  `Papers.arxiv_2409_10119.varDiagSqrt_conj_diagonal`,
  `Papers.arxiv_2409_10119.PosDef.varDiagInvSqrt_conj_diagonal`,
  `Papers.arxiv_2409_10119.PosDef.covToCorr_conj_diagonal`: positive diagonal congruence and scale
  invariance of correlation matrices.
- `Papers.arxiv_2409_10119.standardizeLaw`, `Papers.arxiv_2409_10119.standardizeVec`,
  `Papers.arxiv_2409_10119.covMatrix_standardizeLaw`,
  `Papers.arxiv_2409_10119.variance_eval_standardizeLaw`,
  `Papers.arxiv_2409_10119.exists_gaussian_covMatrix_standardizeLaw_ne_one`: coordinate
  standardization $V^{-1/2} X$, unit marginal variances, and persistence of off-diagonal
  correlations.
- `Papers.arxiv_2409_10119.IsWhiteningProcess`, `Papers.arxiv_2409_10119.linearWhitenLaw`,
  `Papers.arxiv_2409_10119.linearWhitenVec`,
  `Papers.arxiv_2409_10119.isWhiteningProcess_linearWhitenLaw_iff`,
  `Papers.arxiv_2409_10119.isWhiteningProcess_zcaWhiten`: general and linear whitening processes,
  precision factorization $W^T W = \Sigma^{-1}$, orthogonal rotational freedom, and ZCA whitening.
- `Papers.arxiv_2409_10119.map_whiteningMatrix_multivariateGaussian`,
  `Papers.arxiv_2409_10119.multivariateGaussianPDFReal_whitened_eq_prod`,
  `Papers.arxiv_2409_10119.iIndepFun_eval_whitened_multivariateGaussian`: Gaussian whitening,
  density factorization, and coordinate mutual independence.
- `Papers.arxiv_2409_10119.IsScaleStableProcess`,
  `Papers.arxiv_2409_10119.IsScaleStableWhitenMap`,
  `Papers.arxiv_2409_10119.isScaleStableProcess_linearWhitenLaw_iff`,
  `Papers.arxiv_2409_10119.IsScaleStableWhitenMap.linearWhitenVec_scale`: scale stability on laws
  and random vectors.
- `Papers.arxiv_2409_10119.choleskyWhitenMap`,
  `Papers.arxiv_2409_10119.choleskyPrecFactor_conj_diagonal`,
  `Papers.arxiv_2409_10119.isScaleStableProcess_choleskyWhitenMap`,
  `Papers.arxiv_2409_10119.lowerCholeskyWhiten`,
  `Papers.arxiv_2409_10119.lowerCholeskyWhitenMap`,
  `Papers.arxiv_2409_10119.isScaleStableProcess_lowerCholeskyWhitenMap`: scale stability of
  upper-triangular and lower-triangular Cholesky whitening.
- `Papers.arxiv_2409_10119.IsCorrInvSqrtSelector`,
  `Papers.arxiv_2409_10119.zcaCorrWhitenWith`, `Papers.arxiv_2409_10119.spectralInvSqrt`,
  `Papers.arxiv_2409_10119.isWhiteningProcess_zcaCorrWhitenWith`,
  `Papers.arxiv_2409_10119.isScaleStableProcess_zcaCorrWhitenWith`,
  `Papers.arxiv_2409_10119.isScaleStableProcess_zcaCorrWhiten`: scale stability of ZCA-cor
  whitening for every choice of matrix square root of $P^{-1}$.

## Source correspondence

- `main.tex` (`arXiv:2409.10119v1`, Sections 1–2, lines 146–366):
  `\label{sta}`,
  `\label{thm:ZCAcorrSS}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder ENNReal NNReal RealInnerProductSpace

/-! ### 1. Positive diagonal scaling and matrix whitening helpers -/

namespace Papers.arxiv_2409_10119

private lemma submatrix_equiv_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M N : Matrix α α ℝ) :
    (M * N).submatrix e e = M.submatrix e e * N.submatrix e e := by
  ext i j
  simp only [submatrix_apply]
  exact (e.sum_comp fun k ↦ M (e i) k * N k (e j)).symm

section DiagonalScaling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `diag(q⁻¹) * diag(q) = 1` for any strictly positive diagonal vector `q`. -/
theorem diagonal_inv_mul_diagonal {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    Matrix.diagonal (fun i ↦ (q i)⁻¹) * Matrix.diagonal q = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(hq i).ne']
  · simp [hij]

private lemma diagonal_mul_diagonal_inv {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    Matrix.diagonal q * Matrix.diagonal (fun i ↦ (q i)⁻¹) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(hq i).ne']
  · simp [hij]

private lemma inv_conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    (Matrix.diagonal q * S * Matrix.diagonal q)⁻¹ =
      Matrix.diagonal (fun i ↦ (q i)⁻¹) * S⁻¹ * Matrix.diagonal (fun i ↦ (q i)⁻¹) := by
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  refine inv_eq_right_inv ?_
  calc (Matrix.diagonal q * S * Matrix.diagonal q) *
        (Matrix.diagonal (fun i ↦ (q i)⁻¹) * S⁻¹ * Matrix.diagonal (fun i ↦ (q i)⁻¹))
    _ = Matrix.diagonal q * (S * ((Matrix.diagonal q * Matrix.diagonal (fun i ↦ (q i)⁻¹)) * S⁻¹)) *
          Matrix.diagonal (fun i ↦ (q i)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [diagonal_mul_diagonal_inv hq, one_mul, mul_nonsing_inv _ hSdet, mul_one,
          diagonal_mul_diagonal_inv hq]

/-- Positive diagonal congruence `diag(q) * S * diag(q)` preserves positive definiteness whenever
all scale factors `q i` are strictly positive. -/
theorem PosDef.conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    (Matrix.diagonal q * S * Matrix.diagonal q).PosDef := by
  have hQ : IsUnit (Matrix.diagonal q) := (PosDef.diagonal hq).isUnit
  have hform : Matrix.diagonal q * S * Matrix.diagonal q =
      Matrix.diagonal q * S * star (Matrix.diagonal q) := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hQ (x := S)).mpr hS

/-- Diagonal variance matrix under diagonal congruence `diag(q) * S * diag(q)`. -/
@[simp, grind =]
theorem varDiag_conj_diagonal (S : Matrix ι ι ℝ) (q : ι → ℝ) :
    varDiag (Matrix.diagonal q * S * Matrix.diagonal q) =
      Matrix.diagonal q * varDiag S * Matrix.diagonal q := by
  rw [varDiag_def, varDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; simp

/-- Standard-deviation diagonal matrix under positive diagonal congruence:
`varDiagSqrt (diag(q) * S * diag(q)) = diag(q) * varDiagSqrt S`. -/
theorem varDiagSqrt_conj_diagonal (S : Matrix ι ι ℝ) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    varDiagSqrt (Matrix.diagonal q * S * Matrix.diagonal q) =
      Matrix.diagonal q * varDiagSqrt S := by
  rw [varDiagSqrt_def, varDiagSqrt_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  have hdiag : (Matrix.diagonal q * S * Matrix.diagonal q) i i = (q i) ^ 2 * S i i := by
    simp [sq, mul_left_comm, mul_comm]
  rw [hdiag, Real.sqrt_mul (sq_nonneg (q i)), Real.sqrt_sq (hq i).le]

/-- Inverse standard-deviation diagonal matrix under positive diagonal congruence:
`varDiagInvSqrt (diag(q) * S * diag(q)) = varDiagInvSqrt S * diag(q⁻¹)`. -/
theorem PosDef.varDiagInvSqrt_conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    varDiagInvSqrt (Matrix.diagonal q * S * Matrix.diagonal q) =
      varDiagInvSqrt S * Matrix.diagonal (fun i ↦ (q i)⁻¹) := by
  rw [varDiagInvSqrt_def, varDiagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  have hdiag : (Matrix.diagonal q * S * Matrix.diagonal q) i i = S i i * (q i) ^ 2 := by
    simp [sq, mul_left_comm, mul_comm]
  rw [hdiag, Real.sqrt_mul hS.diag_pos.le, Real.sqrt_sq (hq i).le, mul_inv]

/-- Commuted form `varDiagInvSqrt (diag(q) * S * diag(q)) = diag(q⁻¹) * varDiagInvSqrt S`. -/
theorem PosDef.varDiagInvSqrt_conj_diagonal' {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    varDiagInvSqrt (Matrix.diagonal q * S * Matrix.diagonal q) =
      Matrix.diagonal (fun i ↦ (q i)⁻¹) * varDiagInvSqrt S := by
  rw [PosDef.varDiagInvSqrt_conj_diagonal hS hq, varDiagInvSqrt_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

/-- Scale invariance of correlation matrices: conjugating a positive-definite covariance matrix `S`
by any positive diagonal matrix leaves `covToCorr S` unchanged. -/
theorem PosDef.covToCorr_conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    covToCorr (Matrix.diagonal q * S * Matrix.diagonal q) = covToCorr S := by
  calc covToCorr (Matrix.diagonal q * S * Matrix.diagonal q)
    _ = (varDiagInvSqrt S * Matrix.diagonal (fun i ↦ (q i)⁻¹)) *
          (Matrix.diagonal q * S * Matrix.diagonal q) *
          (Matrix.diagonal (fun i ↦ (q i)⁻¹) * varDiagInvSqrt S) := by
        rw [covToCorr_def]
        conv_lhs => enter [1, 1]; rw [PosDef.varDiagInvSqrt_conj_diagonal hS hq]
        conv_lhs => enter [2]; rw [PosDef.varDiagInvSqrt_conj_diagonal' hS hq]
    _ = varDiagInvSqrt S * (Matrix.diagonal (fun i ↦ (q i)⁻¹) * Matrix.diagonal q) * S *
          (Matrix.diagonal q * Matrix.diagonal (fun i ↦ (q i)⁻¹)) * varDiagInvSqrt S := by
        simp only [Matrix.mul_assoc]
    _ = covToCorr S := by
        rw [diagonal_inv_mul_diagonal hq, diagonal_mul_diagonal_inv hq, mul_one, mul_one,
          covToCorr_def]

/-- Left-multiplying any whitening matrix `W` of `S` by an orthogonal matrix `Z` preserves the
whitening property. -/
theorem IsWhiteningMatrix.orthogonal_mul {S W Z : Matrix ι ι ℝ}
    (hW : IsWhiteningMatrix S W) (hZ : Z ∈ Matrix.orthogonalGroup ι ℝ) :
    IsWhiteningMatrix S (Z * W) := by
  rw [isWhiteningMatrix_iff] at hW ⊢
  have hZZt : Z * Zᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hZ
  calc (Z * W) * S * (Z * W)ᵀ
    _ = Z * (W * S * Wᵀ) * Zᵀ := by simp [transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hW, mul_one, hZZt]

/-- Spectral formula `zcaWhiten S = U * diag((√lam)⁻¹) * Uᵀ` for a sorted eigendecomposition of a
positive-definite covariance matrix `S`. -/
theorem IsSortedEigenDecomp.zcaWhiten_eq [Preorder ι] {S : Matrix ι ι ℝ} {lam : ι → ℝ}
    {U : Matrix ι ι ℝ} (hS : S.PosDef) (heig : IsSortedEigenDecomp S lam U) :
    zcaWhiten S = U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ := by
  rw [zcaWhiten_def, heig.posDefInvSqrt_eq hS]

end DiagonalScaling

/-! ### 2. Totalized Cholesky whitening maps (upper and lower triangular conventions) -/

section CholeskyMaps

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Totalized Cholesky whitening matrix map sending a positive-definite covariance matrix `S` to
`choleskyWhiten h` and any other matrix to `0`. -/
noncomputable def choleskyWhitenMap (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let _ : Decidable S.PosDef := Classical.propDecidable _
  if h : S.PosDef then choleskyWhiten h else 0

/-- Explicit formula for `choleskyWhitenMap`. -/
theorem choleskyWhitenMap_def (S : Matrix ι ι ℝ) :
    choleskyWhitenMap S =
      (let _ : Decidable S.PosDef := Classical.propDecidable _
        if h : S.PosDef then choleskyWhiten h else 0) := rfl

@[simp, grind =]
theorem choleskyWhitenMap_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyWhitenMap S = choleskyWhiten hS := by simp [choleskyWhitenMap, hS]

@[simp, grind =]
theorem choleskyWhitenMap_of_not_posDef {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) :
    choleskyWhitenMap S = 0 := by simp [choleskyWhitenMap, hS]

/-- Precision Cholesky factor under positive diagonal congruence:
`choleskyPrecFactor hQS = diag(q⁻¹) * choleskyPrecFactor hS`. -/
theorem choleskyPrecFactor_conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hQS : (Matrix.diagonal q * S * Matrix.diagonal q).PosDef) :
    choleskyPrecFactor hQS = Matrix.diagonal (fun i ↦ (q i)⁻¹) * choleskyPrecFactor hS := by
  let Qinv := Matrix.diagonal fun i ↦ (q i)⁻¹
  let M := Qinv * choleskyPrecFactor hS
  have htri : M.IsLowerTriangular :=
    (blockTriangular_diagonal _).mul (isLowerTriangular_choleskyPrecFactor hS)
  have hpos : ∀ i, 0 < M i i := fun i ↦ by
    simp only [M, Qinv, Matrix.diagonal_mul]
    exact mul_pos (inv_pos.mpr (hq i)) (choleskyPrecFactor_diag_pos hS i)
  have hgram : M * Mᵀ = (Matrix.diagonal q * S * Matrix.diagonal q)⁻¹ := by
    calc M * Mᵀ
      _ = Qinv * (choleskyPrecFactor hS * (choleskyPrecFactor hS)ᵀ) * Qinv := by
          simp [M, Qinv, transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (Matrix.diagonal q * S * Matrix.diagonal q)⁻¹ := by
          rw [choleskyPrecFactor_mul_transpose hS, inv_conj_diagonal hS hq]
  exact ((eq_choleskyPrecFactor_iff hQS).mpr ⟨htri, hpos, hgram⟩).symm

/-- Scale cancellation `choleskyWhiten hQS * diag(q) = choleskyWhiten hS`. -/
theorem choleskyWhiten_conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hQS : (Matrix.diagonal q * S * Matrix.diagonal q).PosDef) :
    choleskyWhiten hQS * Matrix.diagonal q = choleskyWhiten hS := by
  rw [choleskyWhiten_def, choleskyPrecFactor_conj_diagonal hS hq hQS, transpose_mul,
    Matrix.diagonal_transpose, Matrix.mul_assoc, diagonal_inv_mul_diagonal hq, mul_one,
    ← choleskyWhiten_def]

end CholeskyMaps

section LowerCholeskyMaps

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]

/-- The unique lower-triangular positive-diagonal whitening matrix `L` satisfying `Lᵀ * L = S⁻¹`,
obtained by dualizing `choleskyWhiten` along `OrderDual`. -/
noncomputable def lowerCholeskyWhiten {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  (choleskyWhiten (hS.submatrix (OrderDual.ofDual : ιᵒᵈ ≃ ι).injective)).submatrix
    OrderDual.toDual OrderDual.toDual

/-- Explicit formula for `lowerCholeskyWhiten`. -/
theorem lowerCholeskyWhiten_def {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    lowerCholeskyWhiten hS =
      (choleskyWhiten (hS.submatrix (OrderDual.ofDual : ιᵒᵈ ≃ ι).injective)).submatrix
        OrderDual.toDual OrderDual.toDual := rfl

/-- `lowerCholeskyWhiten hS` is lower triangular on `ι`. -/
theorem isLowerTriangular_lowerCholeskyWhiten {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (lowerCholeskyWhiten hS).IsLowerTriangular := fun _ _ hij ↦
  (hS.submatrix (OrderDual.ofDual : ιᵒᵈ ≃ ι).injective).choleskyWhiten_spec.2.1
    (OrderDual.toDual_lt_toDual.mpr hij)

/-- `lowerCholeskyWhiten hS` has strictly positive diagonal entries. -/
theorem lowerCholeskyWhiten_diag_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < lowerCholeskyWhiten hS i i := by
  rw [lowerCholeskyWhiten_def, submatrix_apply, choleskyWhiten_def, transpose_apply]
  exact choleskyPrecFactor_diag_pos (hS.submatrix (OrderDual.ofDual : ιᵒᵈ ≃ ι).injective)
    (OrderDual.toDual i)

/-- `lowerCholeskyWhiten hS` is a whitening matrix of `S`. -/
theorem isWhiteningMatrix_lowerCholeskyWhiten {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S (lowerCholeskyWhiten hS) := by
  rw [isWhiteningMatrix_iff]
  let hS' := hS.submatrix (OrderDual.ofDual : ιᵒᵈ ≃ ι).injective
  have hsub := congrArg (fun M : Matrix ιᵒᵈ ιᵒᵈ ℝ ↦ M.submatrix OrderDual.toDual OrderDual.toDual)
    (isWhiteningMatrix_iff.mp hS'.choleskyWhiten_spec.1)
  rw [submatrix_equiv_mul OrderDual.toDual, submatrix_equiv_mul OrderDual.toDual,
    submatrix_one_equiv] at hsub
  have hSid : (S.submatrix OrderDual.ofDual OrderDual.ofDual).submatrix
      OrderDual.toDual OrderDual.toDual = S := rfl
  have htr : ((choleskyWhiten hS')ᵀ).submatrix OrderDual.toDual OrderDual.toDual =
      (lowerCholeskyWhiten hS)ᵀ := rfl
  rwa [hSid, htr, ← lowerCholeskyWhiten_def] at hsub

/-- Precision Gram factorization `(lowerCholeskyWhiten hS)ᵀ * lowerCholeskyWhiten hS = S⁻¹`. -/
theorem transpose_lowerCholeskyWhiten_mul_self {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (lowerCholeskyWhiten hS)ᵀ * lowerCholeskyWhiten hS = S⁻¹ :=
  (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp (isWhiteningMatrix_lowerCholeskyWhiten hS)

/-- Uniqueness characterization of `lowerCholeskyWhiten hS` as the unique lower-triangular matrix
`L` with positive diagonal satisfying `Lᵀ * L = S⁻¹`. -/
theorem eq_lowerCholeskyWhiten_iff {S L : Matrix ι ι ℝ} (hS : S.PosDef) :
    L = lowerCholeskyWhiten hS ↔ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ Lᵀ * L = S⁻¹ := by
  refine ⟨fun h ↦ h ▸ ⟨isLowerTriangular_lowerCholeskyWhiten hS, lowerCholeskyWhiten_diag_pos hS,
    transpose_lowerCholeskyWhiten_mul_self hS⟩, ?_⟩
  rintro ⟨hLtri, hLpos, hLL⟩
  let e : ι ≃ ιᵒᵈ := OrderDual.toDual
  let A : Matrix ιᵒᵈ ιᵒᵈ ℝ := Lᵀ.submatrix e.symm e.symm
  let B : Matrix ιᵒᵈ ιᵒᵈ ℝ := (lowerCholeskyWhiten hS)ᵀ.submatrix e.symm e.symm
  have hAtri : A.IsLowerTriangular := fun _ _ hij ↦ hLtri (OrderDual.ofDual_lt_ofDual.mpr hij)
  have hBtri : B.IsLowerTriangular := fun _ _ hij ↦
    isLowerTriangular_lowerCholeskyWhiten hS (OrderDual.ofDual_lt_ofDual.mpr hij)
  have hgram : A * Aᵀ = B * Bᵀ := by
    have hA : A * Aᵀ = (Lᵀ * L).submatrix e.symm e.symm := (submatrix_equiv_mul e.symm Lᵀ L).symm
    have hB : B * Bᵀ = ((lowerCholeskyWhiten hS)ᵀ * lowerCholeskyWhiten hS).submatrix
        e.symm e.symm :=
      (submatrix_equiv_mul e.symm (lowerCholeskyWhiten hS)ᵀ (lowerCholeskyWhiten hS)).symm
    rw [hA, hB, hLL, transpose_lowerCholeskyWhiten_mul_self hS]
  have hAB : A = B := hAtri.eq_of_mul_transpose_self_eq hBtri
    (fun i ↦ hLpos (e.symm i)) (fun i ↦ lowerCholeskyWhiten_diag_pos hS (e.symm i)) hgram
  ext i j
  simpa [A, B, e] using congrArg (fun M : Matrix ιᵒᵈ ιᵒᵈ ℝ ↦ M (e j) (e i)) hAB

/-- Under positive diagonal congruence `Q * S * Q`, the lower-triangular precision factor satisfies
`lowerCholeskyWhiten hQS = lowerCholeskyWhiten hS * diag(q⁻¹)`. -/
theorem lowerCholeskyWhiten_conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hQS : (Matrix.diagonal q * S * Matrix.diagonal q).PosDef) :
    lowerCholeskyWhiten hQS = lowerCholeskyWhiten hS * Matrix.diagonal (fun i ↦ (q i)⁻¹) := by
  let Qinv := Matrix.diagonal fun i ↦ (q i)⁻¹
  let M := lowerCholeskyWhiten hS * Qinv
  have htri : M.IsLowerTriangular :=
    (isLowerTriangular_lowerCholeskyWhiten hS).mul (blockTriangular_diagonal _)
  have hpos : ∀ i, 0 < M i i := fun i ↦ by
    simp only [M, Qinv, Matrix.mul_diagonal]
    exact mul_pos (lowerCholeskyWhiten_diag_pos hS i) (inv_pos.mpr (hq i))
  have hgram : Mᵀ * M = (Matrix.diagonal q * S * Matrix.diagonal q)⁻¹ := by
    calc Mᵀ * M
      _ = Qinv * ((lowerCholeskyWhiten hS)ᵀ * lowerCholeskyWhiten hS) * Qinv := by
          simp [M, Qinv, transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (Matrix.diagonal q * S * Matrix.diagonal q)⁻¹ := by
          rw [transpose_lowerCholeskyWhiten_mul_self hS, inv_conj_diagonal hS hq]
  exact ((eq_lowerCholeskyWhiten_iff hQS).mpr ⟨htri, hpos, hgram⟩).symm

/-- Totalized lower-triangular Cholesky whitening map sending positive-definite `S` to
`lowerCholeskyWhiten h` and any other matrix to `0`. -/
noncomputable def lowerCholeskyWhitenMap (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let _ : Decidable S.PosDef := Classical.propDecidable _
  if h : S.PosDef then lowerCholeskyWhiten h else 0

/-- Explicit formula for `lowerCholeskyWhitenMap`. -/
theorem lowerCholeskyWhitenMap_def (S : Matrix ι ι ℝ) :
    lowerCholeskyWhitenMap S =
      (let _ : Decidable S.PosDef := Classical.propDecidable _
        if h : S.PosDef then lowerCholeskyWhiten h else 0) := rfl

@[simp, grind =]
theorem lowerCholeskyWhitenMap_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    lowerCholeskyWhitenMap S = lowerCholeskyWhiten hS := by simp [lowerCholeskyWhitenMap, hS]

@[simp, grind =]
theorem lowerCholeskyWhitenMap_of_not_posDef {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) :
    lowerCholeskyWhitenMap S = 0 := by simp [lowerCholeskyWhitenMap, hS]

end LowerCholeskyMaps

/-! ### 3. Correlation inverse-square-root selectors and parametric ZCA-cor maps -/

section ZCACorrWith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Predicate on a matrix map `R` selecting a Gram inverse square root `(R P)ᵀ * R P = P⁻¹` for
every positive-definite correlation matrix `P` (with unit diagonal). -/
def IsCorrInvSqrtSelector (R : Matrix ι ι ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ P : Matrix ι ι ℝ, P.PosDef → (∀ i, P i i = 1) → (R P)ᵀ * R P = P⁻¹

/-- Explicit definition of `IsCorrInvSqrtSelector`. -/
theorem isCorrInvSqrtSelector_def (R : Matrix ι ι ℝ → Matrix ι ι ℝ) :
    IsCorrInvSqrtSelector R ↔
      ∀ P : Matrix ι ι ℝ, P.PosDef → (∀ i, P i i = 1) → (R P)ᵀ * R P = P⁻¹ := Iff.rfl

@[simp, grind =]
theorem isCorrInvSqrtSelector_iff {R : Matrix ι ι ℝ → Matrix ι ι ℝ} :
    IsCorrInvSqrtSelector R ↔
      ∀ P : Matrix ι ι ℝ, P.PosDef → (∀ i, P i i = 1) → (R P)ᵀ * R P = P⁻¹ := Iff.rfl

/-- Correlation whitening matrix `R (covToCorr S) * varDiagInvSqrt S` associated to an inverse
square-root selector `R` on correlation matrices. -/
noncomputable def zcaCorrWhitenWith (R : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  R (covToCorr S) * varDiagInvSqrt S

/-- Explicit formula for `zcaCorrWhitenWith`. -/
theorem zcaCorrWhitenWith_def (R : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) :
    zcaCorrWhitenWith R S = R (covToCorr S) * varDiagInvSqrt S := rfl

/-- The symmetric positive-definite inverse square root `posDefInvSqrt` is a valid correlation
inverse-square-root selector. -/
theorem isCorrInvSqrtSelector_posDefInvSqrt :
    IsCorrInvSqrtSelector (posDefInvSqrt (ι := ι)) := fun _ hP _ ↦ by
  rw [hP.isSymm_posDefInvSqrt.eq]
  exact hP.posDefInvSqrt_mul_self

@[simp, grind =]
theorem zcaCorrWhitenWith_posDefInvSqrt :
    zcaCorrWhitenWith (posDefInvSqrt (ι := ι)) = zcaCorrWhiten := by
  funext S; rw [zcaCorrWhitenWith_def, zcaCorrWhiten_def]

/-- For every selector `R` satisfying `IsCorrInvSqrtSelector R` and every positive-definite `S`,
`zcaCorrWhitenWith R S` is a whitening matrix of `S`. -/
theorem IsCorrInvSqrtSelector.isWhiteningMatrix_zcaCorrWhitenWith
    {R : Matrix ι ι ℝ → Matrix ι ι ℝ} (hR : IsCorrInvSqrtSelector R) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsWhiteningMatrix S (zcaCorrWhitenWith R S) := by
  rw [hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv, zcaCorrWhitenWith_def]
  have hRP : (R (covToCorr S))ᵀ * R (covToCorr S) = (covToCorr S)⁻¹ :=
    hR (covToCorr S) hS.posDef_covToCorr hS.covToCorr_apply_same
  have hVsym : (varDiagInvSqrt S)ᵀ = varDiagInvSqrt S := isSymm_varDiagInvSqrt S
  calc (R (covToCorr S) * varDiagInvSqrt S)ᵀ * (R (covToCorr S) * varDiagInvSqrt S)
    _ = varDiagInvSqrt S * ((R (covToCorr S))ᵀ * R (covToCorr S)) * varDiagInvSqrt S := by
        simp [transpose_mul, hVsym, Matrix.mul_assoc]
    _ = (varDiagInvSqrt S * varDiagSqrt S) * S⁻¹ * (varDiagSqrt S * varDiagInvSqrt S) := by
        rw [hRP, hS.inv_covToCorr]; simp only [Matrix.mul_assoc]
    _ = S⁻¹ := by
        rw [hS.varDiagInvSqrt_mul_varDiagSqrt, hS.varDiagSqrt_mul_varDiagInvSqrt, one_mul, mul_one]

/-- Scale cancellation of `zcaCorrWhitenWith R` under positive diagonal congruence `diag(q)`. -/
theorem PosDef.zcaCorrWhitenWith_conj_diagonal (R : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    zcaCorrWhitenWith R (Matrix.diagonal q * S * Matrix.diagonal q) * Matrix.diagonal q =
      zcaCorrWhitenWith R S := by
  rw [zcaCorrWhitenWith_def, PosDef.covToCorr_conj_diagonal hS hq,
    PosDef.varDiagInvSqrt_conj_diagonal hS hq, Matrix.mul_assoc, Matrix.mul_assoc,
    diagonal_inv_mul_diagonal hq, mul_one, ← zcaCorrWhitenWith_def]

end ZCACorrWith

section SpectralSelector

/-- Spectral inverse-square-root selector `Λ^{-1/2} Oᵀ` on `n × n` real matrices, constructed from
a sorted orthogonal eigendecomposition `P = O Λ Oᵀ` whenever `P` is positive definite. -/
noncomputable def spectralInvSqrt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let _ : Decidable P.PosDef := Classical.propDecidable _
  if h : P.PosDef then
    pcaWhiten h.exists_isSortedEigenDecomp.choose h.exists_isSortedEigenDecomp.choose_spec.choose
  else 0

/-- Explicit formula for `spectralInvSqrt`. -/
theorem spectralInvSqrt_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    spectralInvSqrt P =
      (let _ : Decidable P.PosDef := Classical.propDecidable _
        if h : P.PosDef then
          pcaWhiten h.exists_isSortedEigenDecomp.choose
            h.exists_isSortedEigenDecomp.choose_spec.choose
        else 0) := rfl

@[simp, grind =]
theorem spectralInvSqrt_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    spectralInvSqrt P =
      pcaWhiten hP.exists_isSortedEigenDecomp.choose
        hP.exists_isSortedEigenDecomp.choose_spec.choose := by
  simp [spectralInvSqrt, hP]

/-- `spectralInvSqrt` (`Λ^{-1/2} Oᵀ`) is a valid correlation inverse-square-root selector on
`Fin n`. -/
theorem isCorrInvSqrtSelector_spectralInvSqrt {n : ℕ} :
    IsCorrInvSqrtSelector (spectralInvSqrt (n := n)) := fun P hP _ ↦ by
  rw [spectralInvSqrt_of_posDef hP]
  exact (hP.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp
    (hP.pcaWhiten_spec hP.exists_isSortedEigenDecomp.choose_spec.choose_spec).1

/-- For positive-definite `S` on `Fin n`, `zcaCorrWhitenWith spectralInvSqrt S` coincides with
`pcaCorrWhiten` (`Λ^{-1/2} Oᵀ V^{-1/2}`). -/
theorem PosDef.zcaCorrWhitenWith_spectralInvSqrt_eq_pcaCorrWhiten {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    zcaCorrWhitenWith spectralInvSqrt S =
      pcaCorrWhiten S hS.posDef_covToCorr.exists_isSortedEigenDecomp.choose
        hS.posDef_covToCorr.exists_isSortedEigenDecomp.choose_spec.choose := by
  rw [zcaCorrWhitenWith_def, spectralInvSqrt_of_posDef hS.posDef_covToCorr, pcaCorrWhiten_def]

end SpectralSelector

/-! ### 4. Affine moment pushforwards, standardization, whitening processes, and scale stability -/

/-! #### 4.1 Affine and linear moment pushforwards -/

section LinearMomentPushforward

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_mul_apply {τ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Finite second moment `MemLp id 2 μ` is preserved under pushforward by any Euclidean linear map
`A.toEuclideanLin`. -/
theorem memLp_two_map_toEuclideanLin [Fintype κ] {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : MemLp id 2 μ) (A : Matrix κ ι ℝ) :
    MemLp id 2 (μ.map A.toEuclideanLin) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  have hL : (⇑A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) = ⇑L := rfl
  rw [hL]
  exact (memLp_map_measure_iff aestronglyMeasurable_id L.measurable.aemeasurable).mpr
    (L.comp_memLp' hμ)

/-- Bochner mean pushforward under `A.toEuclideanLin`:
`∫ x, x ∂(μ.map A.toEuclideanLin) = A.toEuclideanLin (∫ x, x ∂μ)`. -/
theorem integral_map_toEuclideanLin [Fintype κ] {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : Integrable id μ) (A : Matrix κ ι ℝ) :
    ∫ x, x ∂(μ.map A.toEuclideanLin) = A.toEuclideanLin (∫ x, x ∂μ) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  simpa [L] using L.integral_id_map hμ

/-- Covariance matrix pushforward under `A.toEuclideanLin`:
`covMatrix (μ.map A.toEuclideanLin) = A * covMatrix μ * Aᵀ`. -/
theorem covMatrix_map_toEuclideanLin [Finite κ] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (A : Matrix κ ι ℝ) :
    TauCeti.covMatrix (μ.map A.toEuclideanLin) = A * TauCeti.covMatrix μ * Aᵀ := by
  classical
  let _ := Fintype.ofFinite κ
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  have hL : (⇑A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) = ⇑L := rfl
  have hfin : IsFiniteMeasure (μ.map L) := Measure.isFiniteMeasure_map μ L
  have hmap : MemLp id 2 (μ.map L) := hL ▸ memLp_two_map_toEuclideanLin hμ A
  ext i j
  let ei : EuclideanSpace ℝ κ := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ κ := EuclideanSpace.single j 1
  have hbilin := covarianceBilin_map hμ L ei ej
  rw [TauCeti.covarianceBilin_eq_covMatrix (μ.map L) hmap ei ej,
    TauCeti.covarianceBilin_eq_covMatrix μ hμ (L.adjoint ei) (L.adjoint ej)] at hbilin
  have hadj : L.adjoint ej = Aᵀ.toEuclideanLin ej := by
    change (LinearMap.adjoint A.toEuclideanLin) ej = Aᵀ.toEuclideanLin ej
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [ContinuousLinearMap.adjoint_inner_left, hadj, ← hL, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply] at hbilin
  simpa [ei, ej, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, PiLp.ofLp_single,
    Matrix.mul_apply, Matrix.mulVec, dotProduct] using hbilin

end LinearMomentPushforward

section AddConstMomentPushforward

variable {ι : Type*} [Fintype ι]

/-- Finite second moment `MemLp id 2 μ` of a finite measure is preserved under translation
`μ.map (· + c)`. -/
theorem memLp_two_map_add_const {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (c : EuclideanSpace ℝ ι) :
    MemLp id 2 (μ.map (· + c)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_add_const c).aemeasurable).mpr
    (hμ.add (memLp_const c))

/-- Bochner mean pushforward under translation for a probability measure:
`∫ x, x ∂(μ.map (· + c)) = (∫ x, x ∂μ) + c`. -/
theorem integral_map_add_const {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (c : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(μ.map (· + c)) = (∫ x, x ∂μ) + c := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  exact (integral_add hμ (integrable_const c)).trans (by simp)

/-- Translation invariance of covariance matrices: for a probability measure `μ` with finite second
moment, `covMatrix (μ.map (· + c)) = covMatrix μ`. -/
theorem covMatrix_map_add_const {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (c : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (· + c)) = TauCeti.covMatrix μ := by
  have hint (i : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)).integrable one_le_two
  ext i j
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map_fun (by fun_prop) (by fun_prop) (measurable_add_const c).aemeasurable]
  simp only [PiLp.add_apply]
  rw [covariance_add_const_left (hint i) (c i), covariance_add_const_right (hint j) (c j)]

end AddConstMomentPushforward

/-! #### 4.2 Standardization -/

section Standardization

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Standardization of a probability law `μ` on `ℝ^ι` by its inverse diagonal standard-deviation
matrix `V^{-1/2}`. -/
noncomputable def standardizeLaw (μ : Measure (EuclideanSpace ℝ ι)) :
    Measure (EuclideanSpace ℝ ι) :=
  μ.map (Matrix.varDiagInvSqrt (TauCeti.covMatrix μ)).toEuclideanLin

/-- Explicit formula for `standardizeLaw`. -/
theorem standardizeLaw_def (μ : Measure (EuclideanSpace ℝ ι)) :
    standardizeLaw μ = μ.map (Matrix.varDiagInvSqrt (TauCeti.covMatrix μ)).toEuclideanLin := rfl

/-- Pointwise standardization `X* = V^{-1/2} X` of a random vector `X : Ω → EuclideanSpace ℝ ι`
under a reference measure `P`. -/
noncomputable def standardizeVec (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  (Matrix.varDiagInvSqrt (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ω)

/-- Explicit formula for `standardizeVec`. -/
theorem standardizeVec_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    standardizeVec P X =
      fun ω ↦ (Matrix.varDiagInvSqrt (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ω) := rfl

@[simp, grind =]
theorem standardizeVec_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    standardizeVec P X ω =
      (Matrix.varDiagInvSqrt (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ω) := rfl

/-- The law of `standardizeVec P X` under `P` equals `standardizeLaw (P.map X)`. -/
theorem map_standardizeVec {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) :
    P.map (standardizeVec P X) = standardizeLaw (P.map X) := by
  let L :=
    (Matrix.varDiagInvSqrt (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  rw [standardizeLaw_def, standardizeVec_def]
  exact (AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hX).symm

/-- Covariance matrix of `standardizeLaw μ` equals the correlation matrix of `covMatrix μ`. -/
theorem covMatrix_standardizeLaw {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix (standardizeLaw μ) = Matrix.covToCorr (TauCeti.covMatrix μ) := by
  rw [standardizeLaw_def, covMatrix_map_toEuclideanLin hμ,
    (Matrix.isSymm_varDiagInvSqrt (TauCeti.covMatrix μ)).eq, ← Matrix.covToCorr_def]

/-- Every coordinate of `standardizeLaw μ` has unit variance when `covMatrix μ` is positive
definite. -/
theorem variance_eval_standardizeLaw {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef) (i : ι) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x i; standardizeLaw μ] = 1 := by
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i) (standardizeLaw μ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.aemeasurable
  rw [← covariance_self hm, ← TauCeti.covMatrix_apply, covMatrix_standardizeLaw hμ]
  exact hS.covToCorr_apply_same i

/-- Concrete correlated bivariate Gaussian witness showing that `standardizeLaw` preserves nonzero
off-diagonal correlations (`covMatrix (standardizeLaw μ) ≠ 1`). -/
theorem exists_gaussian_covMatrix_standardizeLaw_ne_one :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧ TauCeti.covMatrix (standardizeLaw (multivariateGaussian 0 S)) ≠ 1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1]]
  have hsymm : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
    have hquad : star x ⬝ᵥ S *ᵥ x = (x 0 + x 1 / 2) ^ 2 + 3 / 4 * (x 1) ^ 2 := by
      simp [S, Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
    rw [hquad]
    rcases hne with h0 | h1
    · by_cases h1' : x 1 = 0
      · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (x 0 + x 1 / 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1 / 2)]
  refine ⟨S, hS, fun heq ↦ ?_⟩
  rw [covMatrix_standardizeLaw IsGaussian.memLp_two_id,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef] at heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
  simp [Matrix.covToCorr_apply, S] at h01

end Standardization

/-! #### 4.3 General and linear whitening processes -/

section WhiteningProcess

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- A transformation `S` on probability laws on `ℝ^ι` is a *whitening process* if it maps every
probability measure `μ` with finite second moment and positive-definite covariance matrix to a
probability measure with finite second moment and identity covariance matrix. -/
def IsWhiteningProcess
    (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ],
    MemLp id 2 μ → (TauCeti.covMatrix μ).PosDef →
      IsProbabilityMeasure (S μ) ∧ MemLp id 2 (S μ) ∧ TauCeti.covMatrix (S μ) = 1

/-- Explicit definition of `IsWhiteningProcess`. -/
theorem isWhiteningProcess_def
    (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)) :
    IsWhiteningProcess S ↔
      ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ],
        MemLp id 2 μ → (TauCeti.covMatrix μ).PosDef →
          IsProbabilityMeasure (S μ) ∧ MemLp id 2 (S μ) ∧ TauCeti.covMatrix (S μ) = 1 := Iff.rfl

@[simp, grind =]
theorem isWhiteningProcess_iff
    {S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)} :
    IsWhiteningProcess S ↔
      ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ],
        MemLp id 2 μ → (TauCeti.covMatrix μ).PosDef →
          IsProbabilityMeasure (S μ) ∧ MemLp id 2 (S μ) ∧ TauCeti.covMatrix (S μ) = 1 := Iff.rfl

/-- Linear whitening law `μ ↦ μ.map (W (covMatrix μ))` associated to a covariance-indexed matrix
selector `W`. -/
noncomputable def linearWhitenLaw (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι) :=
  μ.map (W (TauCeti.covMatrix μ)).toEuclideanLin

/-- Explicit formula for `linearWhitenLaw`. -/
theorem linearWhitenLaw_def (W : Matrix ι ι ℝ → Matrix ι ι ℝ) (μ : Measure (EuclideanSpace ℝ ι)) :
    linearWhitenLaw W μ = μ.map (W (TauCeti.covMatrix μ)).toEuclideanLin := rfl

/-- Pointwise linear whitening `X* = W_{P.map X} X` of a random vector `X : Ω → EuclideanSpace ℝ ι`
under a measure `P`. -/
noncomputable def linearWhitenVec (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (ω : Ω) : EuclideanSpace ℝ ι :=
  (W (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ω)

/-- Explicit formula for `linearWhitenVec`. -/
theorem linearWhitenVec_def (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    linearWhitenVec W P X =
      fun ω ↦ (W (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ω) := rfl

@[simp, grind =]
theorem linearWhitenVec_apply (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    linearWhitenVec W P X ω = (W (TauCeti.covMatrix (P.map X))).toEuclideanLin (X ω) := rfl

/-- Standardization is `linearWhitenLaw` with `Matrix.varDiagInvSqrt`. -/
theorem standardizeLaw_eq_linearWhitenLaw (μ : Measure (EuclideanSpace ℝ ι)) :
    standardizeLaw μ = linearWhitenLaw Matrix.varDiagInvSqrt μ := rfl

/-- The law of `linearWhitenVec W P X` under `P` is `linearWhitenLaw W (P.map X)`. -/
theorem map_linearWhitenVec (W : Matrix ι ι ℝ → Matrix ι ι ℝ) {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) :
    P.map (linearWhitenVec W P X) = linearWhitenLaw W (P.map X) := by
  let L := (W (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  rw [linearWhitenLaw_def, linearWhitenVec_def]
  exact (AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hX).symm

/-- `linearWhitenLaw W μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_linearWhitenLaw (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (linearWhitenLaw W μ) := by
  rw [linearWhitenLaw_def]; infer_instance

/-- `linearWhitenLaw W μ` preserves finite second moments. -/
theorem memLp_two_linearWhitenLaw (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμ : MemLp id 2 μ) :
    MemLp id 2 (linearWhitenLaw W μ) :=
  memLp_two_map_toEuclideanLin hμ (W (TauCeti.covMatrix μ))

/-- Mean of `linearWhitenLaw W μ`: `∫ x, x ∂(linearWhitenLaw W μ) = W_μ (∫ x, x ∂μ)`. -/
theorem integral_linearWhitenLaw (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμ : Integrable id μ) :
    ∫ x, x ∂(linearWhitenLaw W μ) = (W (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ) :=
  integral_map_toEuclideanLin hμ (W (TauCeti.covMatrix μ))

/-- Mean of `linearWhitenVec W P X` equals `W_{P.map X} (∫ ω, X ω ∂P)`. -/
theorem integral_linearWhitenVec (W : Matrix ι ι ℝ → Matrix ι ι ℝ) {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : Integrable X P) :
    ∫ ω, linearWhitenVec W P X ω ∂P =
      (W (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P) := by
  let L := (W (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  simpa [linearWhitenVec_def, L] using (L.integral_comp_comm hX)

/-- Covariance matrix of `linearWhitenLaw W μ`. -/
theorem covMatrix_linearWhitenLaw (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix (linearWhitenLaw W μ) =
      W (TauCeti.covMatrix μ) * TauCeti.covMatrix μ * (W (TauCeti.covMatrix μ))ᵀ :=
  covMatrix_map_toEuclideanLin hμ (W (TauCeti.covMatrix μ))

/-- Behavior of `linearWhitenLaw W` under translation `μ.map (· + c)`. -/
theorem linearWhitenLaw_map_add_const (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (c : EuclideanSpace ℝ ι) :
    linearWhitenLaw W (μ.map (· + c)) =
      (linearWhitenLaw W μ).map (· + (W (TauCeti.covMatrix μ)).toEuclideanLin c) := by
  let L := (W (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap
  have hL : (⇑(W (TauCeti.covMatrix μ)).toEuclideanLin :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = ⇑L := rfl
  rw [linearWhitenLaw_def, covMatrix_map_add_const hμ c, linearWhitenLaw_def, hL,
    Measure.map_map L.measurable (measurable_add_const c),
    Measure.map_map (measurable_add_const (L c)) L.measurable]
  congr 1; funext x; exact map_add L x c

/-- Pointwise shift formula for `linearWhitenVec W` under translation by a constant vector `c`. -/
theorem linearWhitenVec_add_const (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) (c : EuclideanSpace ℝ ι) (ω : Ω) :
    linearWhitenVec W P (fun ω' ↦ X ω' + c) ω =
      linearWhitenVec W P X ω + (W (TauCeti.covMatrix (P.map X))).toEuclideanLin c := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap : P.map (fun ω' ↦ X ω' + c) = (P.map X).map (· + c) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_add_const c).aemeasurable hXm).symm
  have hXlp : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  rw [linearWhitenVec_apply, hmap, covMatrix_map_add_const hXlp c, map_add, linearWhitenVec_apply]

/-- Exact matrix characterization of linear whitening processes: `linearWhitenLaw W` is a whitening
process if and only if `W S` is a whitening matrix of `S` for every positive-definite `S`. -/
theorem isWhiteningProcess_linearWhitenLaw_iff {W : Matrix ι ι ℝ → Matrix ι ι ℝ} :
    IsWhiteningProcess (linearWhitenLaw W) ↔
      ∀ S : Matrix ι ι ℝ, S.PosDef → Matrix.IsWhiteningMatrix S (W S) := by
  constructor
  · intro hW S hS
    let μ := multivariateGaussian 0 S
    have hcov : TauCeti.covMatrix μ = S :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef
    have hres := (hW μ IsGaussian.memLp_two_id (hcov ▸ hS)).2.2
    rw [covMatrix_linearWhitenLaw W IsGaussian.memLp_two_id, hcov] at hres
    exact Matrix.isWhiteningMatrix_iff.mpr hres
  · intro hW μ _ hμ hS
    refine ⟨inferInstance, memLp_two_linearWhitenLaw W hμ, ?_⟩
    rw [covMatrix_linearWhitenLaw W hμ]
    exact Matrix.isWhiteningMatrix_iff.mp (hW (TauCeti.covMatrix μ) hS)

/-- Precision-matrix characterization of linear whitening processes (`W_Sᵀ * W_S = S⁻¹`). -/
theorem isWhiteningProcess_linearWhitenLaw_iff_transpose_mul_self
    {W : Matrix ι ι ℝ → Matrix ι ι ℝ} :
    IsWhiteningProcess (linearWhitenLaw W) ↔ ∀ S : Matrix ι ι ℝ, S.PosDef → (W S)ᵀ * W S = S⁻¹ := by
  rw [isWhiteningProcess_linearWhitenLaw_iff]
  exact forall₂_congr fun _ hS ↦ hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv

/-- Rotational freedom for linear whitening processes: left-multiplying `W` by any orthogonal
matrix `Z ∈ O(ι)` yields another linear whitening process. -/
theorem IsWhiteningProcess.orthogonal_mul {W : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hW : IsWhiteningProcess (linearWhitenLaw W)) {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ Matrix.orthogonalGroup ι ℝ) :
    IsWhiteningProcess (linearWhitenLaw (fun S ↦ Z * W S)) := by
  rw [isWhiteningProcess_linearWhitenLaw_iff] at hW ⊢
  exact fun S hS ↦ IsWhiteningMatrix.orthogonal_mul (hW S hS) hZ

/-- ZCA-Mahalanobis whitening (`S ↦ S^{-1/2}`) defines a linear whitening process. -/
theorem isWhiteningProcess_zcaWhiten :
    IsWhiteningProcess (linearWhitenLaw (Matrix.zcaWhiten (ι := ι))) :=
  isWhiteningProcess_linearWhitenLaw_iff.mpr fun _ hS ↦ hS.isWhiteningMatrix_zcaWhiten

end WhiteningProcess

/-! #### 4.4 Multivariate Gaussian whitening (densities and coordinate independence) -/

section GaussianWhitening

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Applying any whitening matrix `W` of a positive-definite covariance matrix `S` to
`multivariateGaussian m S` yields `multivariateGaussian (W m) 1`. -/
theorem map_whiteningMatrix_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W) :
    (multivariateGaussian m S).map W.toEuclideanLin =
      multivariateGaussian (W.toEuclideanLin m) 1 := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian m hS.posSemidef W 0
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ W.toEuclideanLin x + 0) = ⇑W.toEuclideanLin :=
    funext fun _ ↦ add_zero _
  rwa [hfun, add_zero, Matrix.isWhiteningMatrix_iff.mp hW] at h

/-- Applying any linear whitening process `linearWhitenLaw W` to `multivariateGaussian m S`
(`S.PosDef`) yields `multivariateGaussian ((W S) m) 1`. -/
theorem linearWhitenLaw_multivariateGaussian {W : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hW : IsWhiteningProcess (linearWhitenLaw W)) (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    linearWhitenLaw W (multivariateGaussian m S) =
      multivariateGaussian ((W S).toEuclideanLin m) 1 := by
  rw [linearWhitenLaw_def, TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef]
  exact map_whiteningMatrix_multivariateGaussian m hS
    (isWhiteningProcess_linearWhitenLaw_iff.mp hW S hS)

/-- Lebesgue-density representation of the whitened multivariate Gaussian law. -/
theorem whitened_multivariateGaussian_eq_withDensity (m : EuclideanSpace ℝ ι)
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W) :
    (multivariateGaussian m S).map W.toEuclideanLin =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (W.toEuclideanLin m) 1) ∧
    multivariateGaussian (W.toEuclideanLin m) 1 =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (W.toEuclideanLin m) 1) := by
  have hd := TauCeti.Probability.multivariateGaussian_eq_withDensity
    (Matrix.PosDef.one (n := ι)) (W.toEuclideanLin m)
  rw [map_whiteningMatrix_multivariateGaussian m hS hW]
  exact ⟨hd, hd⟩

/-- Joint Lebesgue density of `multivariateGaussian m' 1` factors into the product of its
univariate unit-variance Gaussian marginal densities. -/
theorem multivariateGaussianPDFReal_one_eq_prod (m' x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m' 1 x =
      ∏ i : ι, gaussianPDFReal (m' i) 1 (x i) := by
  have hshift (i : ι) : gaussianPDFReal (m' i) 1 (x i) = gaussianPDFReal 0 1 (x i - m' i) := by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one]; simp
  simp_rw [hshift]
  rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one ι (fun i ↦ x i - m' i),
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def m' 1) x]
  have h1 : (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (x - m') = x - m' := by simp
  rw [h1, Matrix.det_one, Real.one_rpow, mul_one, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- Joint real density factorization for a whitened Gaussian random vector with mean `W m` and unit
covariance: `f_{X*}(x) = ∏_i gaussianPDFReal ((W m)_i) 1 (x_i)`. -/
theorem multivariateGaussianPDFReal_whitened_eq_prod (m : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal (W.toEuclideanLin m) 1 x =
      ∏ i : ι, gaussianPDFReal ((W.toEuclideanLin m) i) 1 (x i) :=
  multivariateGaussianPDFReal_one_eq_prod (W.toEuclideanLin m) x

/-- Under `multivariateGaussian m' 1`, each coordinate `x ↦ x i` has marginal law
`gaussianReal (m' i) 1`. -/
theorem map_eval_multivariateGaussian_one (m' : EuclideanSpace ℝ ι) (i : ι) :
    (multivariateGaussian m' (1 : Matrix ι ι ℝ)).map (fun x : EuclideanSpace ℝ ι ↦ x i) =
      gaussianReal (m' i) 1 := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi m',
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun j : ι ↦ gaussianReal (m' j) 1) i).map_eq

/-- Under a whitened multivariate Gaussian `(multivariateGaussian m S).map W.toEuclideanLin`, each
coordinate `x ↦ x i` has marginal law `gaussianReal ((W m) i) 1`. -/
theorem map_eval_whitened_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W) (i : ι) :
    ((multivariateGaussian m S).map W.toEuclideanLin).map (fun x : EuclideanSpace ℝ ι ↦ x i) =
      gaussianReal ((W.toEuclideanLin m) i) 1 := by
  rw [map_whiteningMatrix_multivariateGaussian m hS hW, map_eval_multivariateGaussian_one]

/-- `HasLaw` form of the marginal Gaussian distribution of the `i`-th whitened coordinate. -/
theorem hasLaw_eval_whitened_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W) (i : ι) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ x i) (gaussianReal ((W.toEuclideanLin m) i) 1)
      ((multivariateGaussian m S).map W.toEuclideanLin) :=
  ⟨by fun_prop, map_eval_whitened_multivariateGaussian m hS hW i⟩

/-- Mutual independence of all coordinates of a whitened multivariate Gaussian vector. -/
theorem iIndepFun_eval_whitened_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W) :
    iIndepFun (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i)
      ((multivariateGaussian m S).map W.toEuclideanLin) := by
  rw [map_whiteningMatrix_multivariateGaussian m hS hW]
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ by fun_prop)).mpr ?_
  simp_rw [map_eval_multivariateGaussian_one]
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi (W.toEuclideanLin m),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

end GaussianWhitening

/-! #### 4.5 Scale stability of whitening processes (Definition 1, Theorem 1, Theorem 2) -/

section ScaleStability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- A transformation `S` on probability laws on `ℝ^ι` is *scale stable* if rescaling coordinates by
any strictly positive diagonal matrix `diag(q)` leaves the transformed law `S μ` invariant. -/
def IsScaleStableProcess
    (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ],
    MemLp id 2 μ → (TauCeti.covMatrix μ).PosDef →
    ∀ (q : ι → ℝ), (∀ i, 0 < q i) → S (μ.map (Matrix.diagonal q).toEuclideanLin) = S μ

/-- Explicit definition of `IsScaleStableProcess`. -/
theorem isScaleStableProcess_def
    (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)) :
    IsScaleStableProcess S ↔
      ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ],
        MemLp id 2 μ → (TauCeti.covMatrix μ).PosDef →
        ∀ (q : ι → ℝ), (∀ i, 0 < q i) →
          S (μ.map (Matrix.diagonal q).toEuclideanLin) = S μ := Iff.rfl

@[simp, grind =]
theorem isScaleStableProcess_iff
    {S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)} :
    IsScaleStableProcess S ↔
      ∀ (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ],
        MemLp id 2 μ → (TauCeti.covMatrix μ).PosDef →
        ∀ (q : ι → ℝ), (∀ i, 0 < q i) →
          S (μ.map (Matrix.diagonal q).toEuclideanLin) = S μ := Iff.rfl

/-- Matrix-level scale stability for a covariance-indexed whitening map `W`:
`W (diag(q) * S * diag(q)) * diag(q) = W S` for all positive-definite `S` and `q > 0`. -/
def IsScaleStableWhitenMap (W : Matrix ι ι ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ (S : Matrix ι ι ℝ), S.PosDef → ∀ (q : ι → ℝ), (∀ i, 0 < q i) →
    W (Matrix.diagonal q * S * Matrix.diagonal q) * Matrix.diagonal q = W S

/-- Explicit definition of `IsScaleStableWhitenMap`. -/
theorem isScaleStableWhitenMap_def (W : Matrix ι ι ℝ → Matrix ι ι ℝ) :
    IsScaleStableWhitenMap W ↔
      ∀ (S : Matrix ι ι ℝ), S.PosDef → ∀ (q : ι → ℝ), (∀ i, 0 < q i) →
        W (Matrix.diagonal q * S * Matrix.diagonal q) * Matrix.diagonal q = W S := Iff.rfl

@[simp, grind =]
theorem isScaleStableWhitenMap_iff {W : Matrix ι ι ℝ → Matrix ι ι ℝ} :
    IsScaleStableWhitenMap W ↔
      ∀ (S : Matrix ι ι ℝ), S.PosDef → ∀ (q : ι → ℝ), (∀ i, 0 < q i) →
        W (Matrix.diagonal q * S * Matrix.diagonal q) * Matrix.diagonal q = W S := Iff.rfl

/-- Every scale-stable matrix whitening selector `W` induces a scale-stable linear whitening
process `linearWhitenLaw W` on probability laws. -/
theorem IsScaleStableWhitenMap.isScaleStableProcess {W : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hW : IsScaleStableWhitenMap W) :
    IsScaleStableProcess (linearWhitenLaw W) := by
  intro μ _ hμ hS q hq
  let Q := Matrix.diagonal q
  let LQ := Q.toEuclideanLin.toContinuousLinearMap
  let LW := (W (Q * TauCeti.covMatrix μ * Q)).toEuclideanLin.toContinuousLinearMap
  have hLQ : (⇑Q.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = ⇑LQ := rfl
  have hLW : (⇑(W (Q * TauCeti.covMatrix μ * Q)).toEuclideanLin :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = ⇑LW := rfl
  rw [linearWhitenLaw_def, covMatrix_map_toEuclideanLin hμ Q, Matrix.diagonal_transpose, hLW, hLQ,
    Measure.map_map LW.measurable LQ.measurable, linearWhitenLaw_def]
  congr 1; funext x
  exact (toEuclideanLin_mul_apply _ Q x).trans
    (congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin x) (hW (TauCeti.covMatrix μ) hS q hq))

/-- Exact equivalence between law-level scale stability `IsScaleStableProcess (linearWhitenLaw W)`
and matrix-level scale stability `IsScaleStableWhitenMap W`. -/
theorem isScaleStableProcess_linearWhitenLaw_iff {W : Matrix ι ι ℝ → Matrix ι ι ℝ} :
    IsScaleStableProcess (linearWhitenLaw W) ↔ IsScaleStableWhitenMap W := by
  refine ⟨?_, IsScaleStableWhitenMap.isScaleStableProcess⟩
  intro hS_proc S hS q hq
  apply Matrix.toEuclideanLin.injective
  ext m i
  let μ := multivariateGaussian m S
  let Q := Matrix.diagonal q
  have hcov : TauCeti.covMatrix μ = S :=
    TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef
  have heq := hS_proc μ IsGaussian.memLp_two_id (hcov ▸ hS) q hq
  have hmean := congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ (∫ x, x ∂ν) i) heq
  have hμQ : Integrable id (μ.map Q.toEuclideanLin) :=
    (memLp_two_map_toEuclideanLin IsGaussian.memLp_two_id Q).integrable one_le_two
  rwa [integral_linearWhitenLaw W hμQ, integral_linearWhitenLaw W IsGaussian.integrable_id,
    covMatrix_map_toEuclideanLin IsGaussian.memLp_two_id Q, Matrix.diagonal_transpose, hcov,
    integral_map_toEuclideanLin IsGaussian.integrable_id Q, integral_id_multivariateGaussian,
    toEuclideanLin_mul_apply] at hmean

/-- Pointwise random-vector scale stability: for a scale-stable whitening selector `W`, rescaling
`X` by a positive diagonal matrix `diag(q)` leaves the whitened random vector `linearWhitenVec`
pointwise unchanged. -/
theorem IsScaleStableWhitenMap.linearWhitenVec_scale {W : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hW : IsScaleStableWhitenMap W) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hS : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    linearWhitenVec W P (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      linearWhitenVec W P X := by
  let Q := Matrix.diagonal q
  let LQ := Q.toEuclideanLin.toContinuousLinearMap
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap : P.map (fun ω ↦ Q.toEuclideanLin (X ω)) = (P.map X).map Q.toEuclideanLin :=
    (AEMeasurable.map_map_of_aemeasurable LQ.measurable.aemeasurable hXm).symm
  have hXlp : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  funext ω
  rw [linearWhitenVec_apply, hmap, covMatrix_map_toEuclideanLin hXlp Q, Matrix.diagonal_transpose,
    toEuclideanLin_mul_apply, hW (TauCeti.covMatrix (P.map X)) hS q hq, ← linearWhitenVec_apply]

end ScaleStability

/-! #### 4.6 Cholesky whitening is scale stable -/

section CholeskyScaleStability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- `choleskyWhitenMap` is a scale-stable whitening matrix selector. -/
theorem isScaleStableWhitenMap_choleskyWhitenMap :
    IsScaleStableWhitenMap (choleskyWhitenMap (ι := ι)) := fun S hS _ hq ↦ by
  have hQS : (Matrix.diagonal _ * S * Matrix.diagonal _).PosDef := PosDef.conj_diagonal hS hq
  rw [choleskyWhitenMap_of_posDef hQS, choleskyWhitenMap_of_posDef hS]
  exact choleskyWhiten_conj_diagonal hS hq hQS

/-- Cholesky whitening (`linearWhitenLaw choleskyWhitenMap`) is a whitening process. -/
theorem isWhiteningProcess_choleskyWhitenMap :
    IsWhiteningProcess (linearWhitenLaw (choleskyWhitenMap (ι := ι))) := by
  rw [isWhiteningProcess_linearWhitenLaw_iff]; intro S hS
  rw [choleskyWhitenMap_of_posDef hS]; exact hS.choleskyWhiten_spec.1

/-- Cholesky whitening (`linearWhitenLaw choleskyWhitenMap`) is scale stable. -/
theorem isScaleStableProcess_choleskyWhitenMap :
    IsScaleStableProcess (linearWhitenLaw (choleskyWhitenMap (ι := ι))) :=
  isScaleStableWhitenMap_choleskyWhitenMap.isScaleStableProcess

/-- Pointwise random-vector scale stability of Cholesky whitening. -/
theorem linearWhitenVec_choleskyWhitenMap_scale {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hS : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    linearWhitenVec choleskyWhitenMap P (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      linearWhitenVec choleskyWhitenMap P X :=
  isScaleStableWhitenMap_choleskyWhitenMap.linearWhitenVec_scale hX hS hq

end CholeskyScaleStability

section LowerCholeskyScaleStability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]

/-- Lower-triangular Cholesky whitening (`lowerCholeskyWhitenMap`, satisfying
`Lᵀ * L = S⁻¹`) is a scale-stable whitening matrix selector. -/
theorem isScaleStableWhitenMap_lowerCholeskyWhitenMap :
    IsScaleStableWhitenMap (lowerCholeskyWhitenMap (ι := ι)) := fun S hS q hq ↦ by
  have hQS : (Matrix.diagonal q * S * Matrix.diagonal q).PosDef := PosDef.conj_diagonal hS hq
  rw [lowerCholeskyWhitenMap_of_posDef hQS, lowerCholeskyWhitenMap_of_posDef hS,
    lowerCholeskyWhiten_conj_diagonal hS hq hQS, Matrix.mul_assoc,
    diagonal_inv_mul_diagonal hq, mul_one]

/-- Lower-triangular Cholesky whitening defines a whitening process. -/
theorem isWhiteningProcess_lowerCholeskyWhitenMap :
    IsWhiteningProcess (linearWhitenLaw (lowerCholeskyWhitenMap (ι := ι))) := by
  rw [isWhiteningProcess_linearWhitenLaw_iff]; intro S hS
  rw [lowerCholeskyWhitenMap_of_posDef hS]
  exact isWhiteningMatrix_lowerCholeskyWhiten hS

/-- Lower-triangular Cholesky whitening is scale stable on probability laws. -/
theorem isScaleStableProcess_lowerCholeskyWhitenMap :
    IsScaleStableProcess (linearWhitenLaw (lowerCholeskyWhitenMap (ι := ι))) :=
  isScaleStableWhitenMap_lowerCholeskyWhitenMap.isScaleStableProcess

/-- Pointwise random-vector scale stability of lower-triangular Cholesky whitening. -/
theorem linearWhitenVec_lowerCholeskyWhitenMap_scale {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hS : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    linearWhitenVec lowerCholeskyWhitenMap P
        (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      linearWhitenVec lowerCholeskyWhitenMap P X :=
  isScaleStableWhitenMap_lowerCholeskyWhitenMap.linearWhitenVec_scale hX hS hq

end LowerCholeskyScaleStability

/-! #### 4.7 ZCA-cor whitening is scale stable -/

section ZCACorrScaleStability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- For every correlation inverse-square-root selector `R` (`(R P)ᵀ * R P = P⁻¹`),
`linearWhitenLaw (zcaCorrWhitenWith R)` is a whitening process. -/
theorem isWhiteningProcess_zcaCorrWhitenWith {R : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hR : IsCorrInvSqrtSelector R) :
    IsWhiteningProcess (linearWhitenLaw (zcaCorrWhitenWith R)) :=
  isWhiteningProcess_linearWhitenLaw_iff.mpr fun _ hS ↦ hR.isWhiteningMatrix_zcaCorrWhitenWith hS

/-- `zcaCorrWhitenWith R` is a scale-stable whitening matrix selector regardless of how the
square-root map `R` on correlation matrices is chosen. -/
theorem isScaleStableWhitenMap_zcaCorrWhitenWith (R : Matrix ι ι ℝ → Matrix ι ι ℝ) :
    IsScaleStableWhitenMap (zcaCorrWhitenWith R) :=
  fun _ hS _ hq ↦ PosDef.zcaCorrWhitenWith_conj_diagonal R hS hq

/-- `linearWhitenLaw (zcaCorrWhitenWith R)` is scale stable on probability laws regardless of
how `R` is chosen. -/
theorem isScaleStableProcess_zcaCorrWhitenWith (R : Matrix ι ι ℝ → Matrix ι ι ℝ) :
    IsScaleStableProcess (linearWhitenLaw (zcaCorrWhitenWith R)) :=
  (isScaleStableWhitenMap_zcaCorrWhitenWith R).isScaleStableProcess

/-- Every selector `R` of a matrix square root of `P⁻¹` (`(R P)ᵀ * R P = P⁻¹`) yields a genuine
linear whitening process `linearWhitenLaw (zcaCorrWhitenWith R)` that is scale stable. -/
theorem zcaCorrWhitenWith_whitening_and_scaleStable {R : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hR : IsCorrInvSqrtSelector R) :
    IsWhiteningProcess (linearWhitenLaw (zcaCorrWhitenWith R)) ∧
    IsScaleStableWhitenMap (zcaCorrWhitenWith R) ∧
    IsScaleStableProcess (linearWhitenLaw (zcaCorrWhitenWith R)) :=
  ⟨isWhiteningProcess_zcaCorrWhitenWith hR, isScaleStableWhitenMap_zcaCorrWhitenWith R,
    isScaleStableProcess_zcaCorrWhitenWith R⟩

/-- Pointwise random-vector scale stability of `zcaCorrWhitenWith R` for any correlation
selector `R`. -/
theorem linearWhitenVec_zcaCorrWhitenWith_scale (R : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) (hS : (TauCeti.covMatrix (P.map X)).PosDef)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    linearWhitenVec (zcaCorrWhitenWith R) P
        (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      linearWhitenVec (zcaCorrWhitenWith R) P X :=
  (isScaleStableWhitenMap_zcaCorrWhitenWith R).linearWhitenVec_scale hX hS hq

/-- Canonical ZCA-cor whitening (`P^{-1/2} V^{-1/2}` with symmetric positive-definite `P^{-1/2}`)
defines a linear whitening process. -/
theorem isWhiteningProcess_zcaCorrWhiten :
    IsWhiteningProcess (linearWhitenLaw (Matrix.zcaCorrWhiten (ι := ι))) := by
  rw [← zcaCorrWhitenWith_posDefInvSqrt]
  exact isWhiteningProcess_zcaCorrWhitenWith isCorrInvSqrtSelector_posDefInvSqrt

/-- Canonical `Matrix.zcaCorrWhiten` is a scale-stable whitening matrix selector. -/
theorem isScaleStableWhitenMap_zcaCorrWhiten :
    IsScaleStableWhitenMap (Matrix.zcaCorrWhiten (ι := ι)) := by
  rw [← zcaCorrWhitenWith_posDefInvSqrt]
  exact isScaleStableWhitenMap_zcaCorrWhitenWith Matrix.posDefInvSqrt

/-- Canonical ZCA-cor whitening (`linearWhitenLaw Matrix.zcaCorrWhiten`) is scale stable. -/
theorem isScaleStableProcess_zcaCorrWhiten :
    IsScaleStableProcess (linearWhitenLaw (Matrix.zcaCorrWhiten (ι := ι))) :=
  isScaleStableWhitenMap_zcaCorrWhiten.isScaleStableProcess

/-- Pointwise random-vector scale stability of canonical ZCA-cor whitening. -/
theorem linearWhitenVec_zcaCorrWhiten_scale {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hS : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    linearWhitenVec Matrix.zcaCorrWhiten P (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      linearWhitenVec Matrix.zcaCorrWhiten P X :=
  isScaleStableWhitenMap_zcaCorrWhiten.linearWhitenVec_scale hX hS hq

/-- Spectral PCA-cor whitening on `Fin n` (`Λ^{-1/2} Oᵀ V^{-1/2}` via
`zcaCorrWhitenWith spectralInvSqrt`) is a scale-stable whitening process. -/
theorem zcaCorrWhitenWith_spectralInvSqrt_whitening_and_scaleStable {n : ℕ} :
    IsWhiteningProcess
      (linearWhitenLaw (zcaCorrWhitenWith (spectralInvSqrt (n := n)))) ∧
    IsScaleStableProcess
      (linearWhitenLaw (zcaCorrWhitenWith (spectralInvSqrt (n := n)))) := by
  have h := zcaCorrWhitenWith_whitening_and_scaleStable
    (isCorrInvSqrtSelector_spectralInvSqrt (n := n))
  exact ⟨h.1, h.2.2⟩

end ZCACorrScaleStability

end Papers.arxiv_2409_10119
