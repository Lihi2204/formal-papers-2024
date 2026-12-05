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

public import Papers.arxiv_2409_10119.ScaleStableWhitening

import PaperLib.Statistics.Whitening.PCAOptimality
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Non-Scale-Stability of PCA Whitening and the $\ell_p$ Mahalanobis Metrics

Sign-normalized Principal Components Analysis (PCA) whitening, exact sign-independent verification
of the bivariate Gaussian counterexample refuting scale stability of PCA whitening, rotational
invariance of the Euclidean Mahalanobis norm $m_2$, and scale invariance of the $\ell_p$ Mahalanobis
metrics $M_p$ induced by scale-stable whitening processes (Cholesky and ZCA-cor).

## Main declarations

- `Papers.arxiv_2409_10119.pcaWhitenMap`,
  `Papers.arxiv_2409_10119.PosDef.exists_signNormalized_pcaWhitenMap`,
  `Papers.arxiv_2409_10119.PosDef.isWhiteningMatrix_pcaWhitenMap`,
  `Papers.arxiv_2409_10119.IsSortedEigenDecomp.pcaWhiten_unique_of_pos_whitenCrossCov_diag`:
  canonical
  column-sign-normalized PCA whitening on `Fin n` with nonnegative cross-covariance and
  cross-correlation diagonals and uniqueness under simple spectrum.
- `Papers.arxiv_2409_10119.pcaCounterexampleMean`,
  `Papers.arxiv_2409_10119.pcaCounterexampleCov`,
  `Papers.arxiv_2409_10119.pcaCounterexampleScale`,
  `Papers.arxiv_2409_10119.posDef_pcaCounterexampleCov`,
  `Papers.arxiv_2409_10119.diagonal_pcaCounterexampleScale_conj_cov`,
  `Papers.arxiv_2409_10119.diagonal_pcaCounterexampleScale_mean`,
  `Papers.arxiv_2409_10119.pcaWhiten_pcaCounterexampleMean_ne`:
  the bivariate Gaussian counterexample parameters and exact sign-independent inequality
  $W_\nu^{\mathrm{PCA}} m_{\mathbf{X}} \neq W_{\tilde{\nu}}^{\mathrm{PCA}} m_{\mathbf{Y}}$ across
  all sorted eigendecompositions.
- `Papers.arxiv_2409_10119.map_pcaWhiten_multivariateGaussian_pcaCounterexample_ne`,
  `Papers.arxiv_2409_10119.not_isScaleStableWhitenMap_of_pcaWhiten`,
  `Papers.arxiv_2409_10119.not_isScaleStableProcess_linearWhitenLaw_of_pcaWhiten`,
  `Papers.arxiv_2409_10119.isWhiteningProcess_pcaWhitenMap`,
  `Papers.arxiv_2409_10119.not_isScaleStableProcess_pcaWhitenMap`: non-equality of the
  PCA-whitened
  Gaussian laws and failure of scale stability for every PCA whitening selector on `Fin 2`.
- `Papers.arxiv_2409_10119.mahalanobisTwo`,
  `Papers.arxiv_2409_10119.norm_whitened_mean_eq_mahalanobisTwo`,
  `Papers.arxiv_2409_10119.exists_isWhiteningMatrix_l1Norm_toEuclideanLin_ne`,
  `Papers.arxiv_2409_10119.exists_whiteningMatrix_l1Norm_whitened_mean_ne`: Euclidean Mahalanobis
  norm
  $m_2(\mu) = \sqrt{m^T \Sigma_\mu^{-1} m}$, invariance of $\|W_\mu m\|_2$ across all whitening
  matrices $W_\mu$, and non-invariance of $\|W_\mu m\|_1$ across whitening rotations.
- `Papers.arxiv_2409_10119.lpMahalanobis`, `Papers.arxiv_2409_10119.lpMahalanobisVec`,
  `Papers.arxiv_2409_10119.lpMahalanobis_linearWhitenLaw`,
  `Papers.arxiv_2409_10119.lpMahalanobis_one_linearWhitenLaw`,
  `Papers.arxiv_2409_10119.lpMahalanobis_two_linearWhitenLaw`,
  `Papers.arxiv_2409_10119.lpMahalanobis_linearWhitenLaw_pos_iff`,
  `Papers.arxiv_2409_10119.lpMahalanobisVec_eq_lpMahalanobis`: $\ell_p$ Mahalanobis norms on
  probability
  laws and random vectors with $p = 1$, $p = 2$, and strict positivity characterizations.
- `Papers.arxiv_2409_10119.IsScaleStableProcess.lpMahalanobis_map_diagonal`,
  `Papers.arxiv_2409_10119.lpMahalanobis_choleskyWhitenMap_scale`,
  `Papers.arxiv_2409_10119.lpMahalanobis_lowerCholeskyWhitenMap_scale`,
  `Papers.arxiv_2409_10119.lpMahalanobis_zcaCorrWhitenWith_scale`,
  `Papers.arxiv_2409_10119.lpMahalanobis_zcaCorrWhiten_scale`,
  `Papers.arxiv_2409_10119.lpMahalanobis_one_pcaWhiten_counterexample_ne`: scale invariance of
  $M_p$ for
  Cholesky and ZCA-cor whitening (laws and random vectors) contrasted with failure of scale
  invariance for PCA-induced $M_1$.

## Source correspondence

- `main.tex` (`arXiv:2409.10119v1`, Section 2, lines 367–498):
  `\label{PCA}`, `\label{M_p}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder ENNReal NNReal RealInnerProductSpace

/-! ### 1. Sign-normalized PCA whitening and the $2 \times 2$ counterexample -/

namespace Papers.arxiv_2409_10119

section WhiteningNormHelper

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_mul_apply' {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_self (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫ = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
  have hadj : (LinearMap.adjoint A.toEuclideanLin) (A.toEuclideanLin x) =
      Aᵀ.toEuclideanLin (A.toEuclideanLin x) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.adjoint_inner_right, hadj, toEuclideanLin_mul_apply']

/-- Squared Euclidean norm of `W x` equals the precision quadratic form `⟪x, S⁻¹ x⟫` for any
whitening matrix `W` of positive-definite `S`. -/
theorem PosDef.norm_sq_whiteningMatrix_toEuclideanLin {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) (hW : IsWhiteningMatrix S W) (x : EuclideanSpace ℝ ι) :
    ‖W.toEuclideanLin x‖ ^ 2 = ⟪x, S⁻¹.toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self,
    (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW]

/-- Euclidean norm of `W x` equals `√⟪x, S⁻¹ x⟫` for any whitening matrix `W` of positive-definite
`S`. -/
theorem PosDef.norm_whiteningMatrix_toEuclideanLin {S W : Matrix ι ι ℝ}
    (hS : S.PosDef) (hW : IsWhiteningMatrix S W) (x : EuclideanSpace ℝ ι) :
    ‖W.toEuclideanLin x‖ = Real.sqrt ⟪x, S⁻¹.toEuclideanLin x⟫ := by
  rw [← Real.sqrt_sq (norm_nonneg (W.toEuclideanLin x)),
    PosDef.norm_sq_whiteningMatrix_toEuclideanLin hS hW x]

end WhiteningNormHelper

section SignNormalizedPCA

private lemma isSortedEigenDecomp_mul_sign_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] {S Z : Matrix ι ι ℝ} {theta s : ι → ℝ}
    (heig : IsSortedEigenDecomp S theta Z) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    IsSortedEigenDecomp S theta (Z * Matrix.diagonal s) := by
  rw [isSortedEigenDecomp_iff] at heig ⊢
  rcases heig with ⟨hZ, hanti, hdecomp⟩
  have hsq : ∀ j, s j * s j = 1 := fun j ↦ by rcases hs j with h | h <;> simp [h]
  have hds_orth : Matrix.diagonal s ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := ℝ) with j; exact hsq j
  have hcomm : Matrix.diagonal s * Matrix.diagonal theta * Matrix.diagonal s =
      Matrix.diagonal theta := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; linear_combination theta j * hsq j
  refine ⟨Submonoid.mul_mem _ hZ hds_orth, hanti, ?_⟩
  calc S
    _ = Z * (Matrix.diagonal s * Matrix.diagonal theta * Matrix.diagonal s) * Zᵀ := by
        rw [hcomm, ← hdecomp]
    _ = (Z * Matrix.diagonal s) * Matrix.diagonal theta * (Z * Matrix.diagonal s)ᵀ := by
        simp only [transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Canonical column-sign-normalized PCA whitening map on `Fin n`: for positive-definite `S`, flips
each column `j` of a sorted eigenvector matrix `Z` with `Z j j < 0` so the eigenvector diagonal is
nonnegative; maps non-positive-definite matrices to `0`. -/
noncomputable def pcaWhitenMap {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let _ : Decidable S.PosDef := Classical.propDecidable _
  if h : S.PosDef then
    let theta := h.exists_isSortedEigenDecomp.choose
    let Z := h.exists_isSortedEigenDecomp.choose_spec.choose
    pcaWhiten theta (Z * Matrix.diagonal (fun j ↦ if Z j j < 0 then -1 else 1))
  else 0

/-- Explicit formula for `pcaWhitenMap`. -/
theorem pcaWhitenMap_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    pcaWhitenMap S =
      (let _ : Decidable S.PosDef := Classical.propDecidable _
        if h : S.PosDef then
          let theta := h.exists_isSortedEigenDecomp.choose
          let Z := h.exists_isSortedEigenDecomp.choose_spec.choose
          pcaWhiten theta (Z * Matrix.diagonal (fun j ↦ if Z j j < 0 then -1 else 1))
        else 0) := rfl

@[simp, grind =]
theorem pcaWhitenMap_of_not_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : ¬ S.PosDef) :
    pcaWhitenMap S = 0 := by simp [pcaWhitenMap, hS]

/-- For positive-definite `S` on `Fin n`, `pcaWhitenMap S` arises from a sorted orthogonal
eigendecomposition `(theta, Z)` whose eigenvector matrix has nonnegative diagonal entries. -/
theorem PosDef.exists_signNormalized_pcaWhitenMap {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    ∃ (theta : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
      IsSortedEigenDecomp S theta Z ∧ (∀ i, 0 ≤ Z i i) ∧ pcaWhitenMap S = pcaWhiten theta Z := by
  let theta := hS.exists_isSortedEigenDecomp.choose
  let Z₀ := hS.exists_isSortedEigenDecomp.choose_spec.choose
  have heig₀ : IsSortedEigenDecomp S theta Z₀ :=
    hS.exists_isSortedEigenDecomp.choose_spec.choose_spec
  let s : Fin n → ℝ := fun j ↦ if Z₀ j j < 0 then -1 else 1
  have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j ↦ by by_cases hlt : Z₀ j j < 0 <;> simp [s, hlt]
  refine ⟨theta, Z₀ * Matrix.diagonal s, isSortedEigenDecomp_mul_sign_diag heig₀ hs, fun i ↦ ?_,
    dite_eq_left hS⟩
  simp only [Matrix.mul_diagonal, s]
  by_cases hlt : Z₀ i i < 0 <;> simp only [hlt, ↓reduceIte] <;> linarith

/-- `pcaWhitenMap S` is a whitening matrix of `S` whenever `S` is positive definite. -/
theorem PosDef.isWhiteningMatrix_pcaWhitenMap {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : IsWhiteningMatrix S (pcaWhitenMap S) := by
  rcases PosDef.exists_signNormalized_pcaWhitenMap hS with ⟨theta, Z, heig, _, heq⟩
  exact heq ▸ (hS.pcaWhiten_spec heig).1

/-- Diagonal entries of `whitenCrossCov S (pcaWhitenMap S)` are nonnegative for `S.PosDef`. -/
theorem PosDef.whitenCrossCov_pcaWhitenMap_diag_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (i : Fin n) : 0 ≤ whitenCrossCov S (pcaWhitenMap S) i i := by
  rcases PosDef.exists_signNormalized_pcaWhitenMap hS with ⟨theta, Z, heig, hZdiag, heq⟩
  rw [heq, (hS.pcaWhiten_spec heig).2.2.1, Matrix.diagonal_mul, transpose_apply]
  exact mul_nonneg (Real.sqrt_nonneg _) (hZdiag i)

/-- Diagonal entries of `whitenCrossCorr S (pcaWhitenMap S)` are nonnegative for `S.PosDef`. -/
theorem PosDef.whitenCrossCorr_pcaWhitenMap_diag_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (i : Fin n) : 0 ≤ whitenCrossCorr S (pcaWhitenMap S) i i := by
  rw [whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt, varDiagInvSqrt_def, Matrix.mul_diagonal]
  exact mul_nonneg (PosDef.whitenCrossCov_pcaWhitenMap_diag_nonneg hS i)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Uniqueness of sign-normalized PCA whitening under simple spectrum (`StrictAnti`): any two sorted
eigendecompositions of `S` with strictly positive cross-covariance diagonal induce the exact same
PCA whitening matrix. -/
theorem IsSortedEigenDecomp.pcaWhiten_unique_of_pos_whitenCrossCov_diag {n : ℕ}
    {S Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ} {theta₁ theta₂ : Fin n → ℝ}
    (hS : S.PosDef) (heig₁ : IsSortedEigenDecomp S theta₁ Z₁)
    (heig₂ : IsSortedEigenDecomp S theta₂ Z₂) (hstrict : StrictAnti theta₁)
    (hpos₁ : ∀ i, 0 < whitenCrossCov S (pcaWhiten theta₁ Z₁) i i)
    (hpos₂ : ∀ i, 0 < whitenCrossCov S (pcaWhiten theta₂ Z₂) i i) :
    pcaWhiten theta₁ Z₁ = pcaWhiten theta₂ Z₂ := by
  have hlam : theta₁ = theta₂ := heig₁.lam_unique heig₂
  subst hlam
  have hZ₂t : Z₂ᵀ ∈ orthogonalGroup (Fin n) ℝ := by
    have hZtZ : Z₂ᵀ * Z₂ = 1 := by have h := heig₂.1; rwa [mem_orthogonalGroup_iff'] at h
    rwa [mem_orthogonalGroup_iff, transpose_transpose]
  rcases (heig₁.pcaCompVec_eq_iff_exists_sign_diag hstrict hZ₂t).mp heig₂.pcaCompVec_transpose with
    ⟨s, hs, hZ₂eq⟩
  have hs1 : s = fun _ ↦ 1 := funext fun i ↦ by
    have h1 := hpos₁ i; have h2 := hpos₂ i
    rw [(hS.pcaWhiten_spec heig₁).2.2.1, Matrix.diagonal_mul, transpose_apply] at h1
    rw [(hS.pcaWhiten_spec heig₂).2.2.1, hZ₂eq, Matrix.diagonal_mul, Matrix.diagonal_mul,
      transpose_apply] at h2
    rcases hs i with hi | hi; · exact hi
    rw [hi] at h2; linarith
  rw [pcaWhiten_def, pcaWhiten_def, hZ₂eq, hs1, Matrix.diagonal_one, one_mul]

end SignNormalizedPCA

section PCACounterexample

/-- Mean vector `m_X = (1, 1)` of the bivariate Gaussian PCA counterexample. -/
def pcaCounterexampleMean : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Explicit definition of `pcaCounterexampleMean`. -/
theorem pcaCounterexampleMean_def : pcaCounterexampleMean = WithLp.toLp 2 ![1, 1] := rfl

@[simp, grind =] theorem pcaCounterexampleMean_zero : pcaCounterexampleMean 0 = 1 := rfl
@[simp, grind =] theorem pcaCounterexampleMean_one : pcaCounterexampleMean 1 = 1 := rfl

/-- Covariance matrix `Σ_ν = ![![4, -2], ![-2, 3]]` of the bivariate Gaussian PCA counterexample. -/
def pcaCounterexampleCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, -2], ![-2, 3]]

/-- Explicit definition of `pcaCounterexampleCov`. -/
theorem pcaCounterexampleCov_def : pcaCounterexampleCov = Matrix.of ![![4, -2], ![-2, 3]] := rfl

/-- Positive-diagonal scaling vector `q = (2, 1)` multiplying the first coordinate by `2`. -/
def pcaCounterexampleScale : Fin 2 → ℝ := ![2, 1]

/-- Explicit definition of `pcaCounterexampleScale`. -/
theorem pcaCounterexampleScale_def : pcaCounterexampleScale = ![2, 1] := rfl

@[simp, grind =] theorem pcaCounterexampleScale_zero : pcaCounterexampleScale 0 = 2 := rfl
@[simp, grind =] theorem pcaCounterexampleScale_one : pcaCounterexampleScale 1 = 1 := rfl

/-- Both coordinates of `pcaCounterexampleScale` are strictly positive. -/
theorem pcaCounterexampleScale_pos (i : Fin 2) : 0 < pcaCounterexampleScale i := by
  fin_cases i <;> simp

/-- Scaled covariance matrix identity `diag(2, 1) * Σ_ν * diag(2, 1) = ![![16, -4], ![-4, 3]]`. -/
theorem diagonal_pcaCounterexampleScale_conj_cov :
    Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
        Matrix.diagonal pcaCounterexampleScale = Matrix.of ![![16, -4], ![-4, 3]] := by
  ext i j
  (fin_cases i <;> fin_cases j <;> simp [pcaCounterexampleScale, pcaCounterexampleCov]) <;>
    norm_num

/-- Scaled mean vector identity `diag(2, 1) m_X = (2, 1)`. -/
theorem diagonal_pcaCounterexampleScale_mean :
    (Matrix.diagonal pcaCounterexampleScale).toEuclideanLin pcaCounterexampleMean =
      WithLp.toLp 2 ![2, 1] := by
  ext i
  fin_cases i <;> simp [pcaCounterexampleScale, pcaCounterexampleMean, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `pcaCounterexampleCov` (`![![4, -2], ![-2, 3]]`) is symmetric and strictly positive definite. -/
theorem posDef_pcaCounterexampleCov : pcaCounterexampleCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pcaCounterexampleCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  have hquad : star x ⬝ᵥ pcaCounterexampleCov *ᵥ x = (2 * x 0 - x 1) ^ 2 + 2 * (x 1) ^ 2 := by
    simp [pcaCounterexampleCov, Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
  rw [hquad]
  rcases hne with h0 | h1
  · by_cases h1' : x 1 = 0
    · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
    · nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (2 * x 0 - x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (2 * x 0 - x 1)]

/-- The scaled covariance matrix `diag(2, 1) * pcaCounterexampleCov * diag(2, 1)` is positive
definite. -/
theorem posDef_diagonal_pcaCounterexampleScale_conj_cov :
    (Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
      Matrix.diagonal pcaCounterexampleScale).PosDef :=
  PosDef.conj_diagonal posDef_pcaCounterexampleCov pcaCounterexampleScale_pos

private lemma pcaWhiten_fin2_invariants {S U : Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 2 → ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp S lam U) (x : EuclideanSpace ℝ (Fin 2)) :
    let u := (pcaWhiten lam U).toEuclideanLin x
    lam 0 + lam 1 = S.trace ∧ lam 0 * lam 1 = S.det ∧
    u 0 ^ 2 + u 1 ^ 2 = ⟪x, S⁻¹.toEuclideanLin x⟫ ∧
    lam 0 * u 0 ^ 2 + lam 1 * u 1 ^ 2 = ‖x‖ ^ 2 := by
  intro u
  have hpos : ∀ i, 0 < lam i := heig.eigenvalues_pos hS
  rcases isSortedEigenDecomp_iff.mp heig with ⟨hU, _, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hUUt : U * Uᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU
  have htr : lam 0 + lam 1 = S.trace := by
    have h1 : S.trace = (Matrix.diagonal lam).trace := by
      rw [hdecomp, Matrix.trace_mul_comm (U * Matrix.diagonal lam) Uᵀ, ← Matrix.mul_assoc, hUtU,
        one_mul]
    rw [h1]; simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : lam 0 * lam 1 = S.det := by
    have hdetU : U.det * U.det = 1 := by
      simpa [det_mul, det_transpose] using congrArg Matrix.det hUUt
    have h1 : S.det = (Matrix.diagonal lam).det := by
      rw [hdecomp, det_mul, det_mul, det_transpose]
      linear_combination (Matrix.diagonal lam).det * hdetU
    rw [h1, det_diagonal, Fin.prod_univ_two]
  have hnorm_u : u 0 ^ 2 + u 1 ^ 2 = ⟪x, S⁻¹.toEuclideanLin x⟫ := by
    have hsq := PosDef.norm_sq_whiteningMatrix_toEuclideanLin hS (hS.pcaWhiten_spec heig).1 x
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [u] using hsq
  have hw_u : lam 0 * u 0 ^ 2 + lam 1 * u 1 ^ 2 = ‖x‖ ^ 2 := by
    have hterm : ∀ i : Fin 2, lam i * u i ^ 2 = (Uᵀ.toEuclideanLin x i) ^ 2 := fun i ↦ by
      have hui : u i = (Real.sqrt (lam i))⁻¹ * (Uᵀ.toEuclideanLin x i) := by
        simp [u, pcaWhiten_def, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.diagonal_mul,
          dotProduct, Fin.sum_univ_two]; ring
      have hsq_lam : (Real.sqrt (lam i)) ^ 2 = lam i := Real.sq_sqrt (hpos i).le
      have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
      calc lam i * u i ^ 2
        _ = (Real.sqrt (lam i)) ^ 2 * ((Real.sqrt (lam i))⁻¹ * (Uᵀ.toEuclideanLin x i)) ^ 2 := by
            rw [hsq_lam, hui]
        _ = (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) ^ 2 * (Uᵀ.toEuclideanLin x i) ^ 2 := by ring
        _ = (Uᵀ.toEuclideanLin x i) ^ 2 := by rw [mul_inv_cancel₀ hne, one_pow, one_mul]
    rw [hterm 0, hterm 1]
    have horth : ‖Uᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self, transpose_transpose, hUUt,
        Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at horth
  exact ⟨htr, hdet, hnorm_u, hw_u⟩

private lemma pcaFin2_disc_sq {lam : Fin 2 → ℝ} {u : EuclideanSpace ℝ (Fin 2)} {t d nsq : ℝ}
    (htr : lam 0 + lam 1 = t) (hdet : lam 0 * lam 1 = d) (hu_sq : u 0 ^ 2 + u 1 ^ 2 = 11 / 8)
    (hu_w : lam 0 * u 0 ^ 2 + lam 1 * u 1 ^ 2 = nsq) :
    (t ^ 2 - 4 * d) * (16 * u 0 ^ 2 - 11) ^ 2 = (16 * nsq - 11 * t) ^ 2 := by
  have hrel : (lam 0 - lam 1) * (16 * u 0 ^ 2 - 11) = 16 * nsq - 11 * t := by
    linear_combination 16 * hu_w - 16 * lam 1 * hu_sq - 11 * htr
  have hdisc : (lam 0 - lam 1) ^ 2 = t ^ 2 - 4 * d := by
    linear_combination (lam 0 + lam 1 + t) * htr - 4 * hdet
  calc (t ^ 2 - 4 * d) * (16 * u 0 ^ 2 - 11) ^ 2
    _ = ((lam 0 - lam 1) * (16 * u 0 ^ 2 - 11)) ^ 2 := by rw [← hdisc]; ring
    _ = (16 * nsq - 11 * t) ^ 2 := by rw [hrel]

private lemma pcaCounterexample_quad_unscaled {Z : Matrix (Fin 2) (Fin 2) ℝ} {theta : Fin 2 → ℝ}
    (hZ : IsSortedEigenDecomp pcaCounterexampleCov theta Z) :
    let u := (pcaWhiten theta Z).toEuclideanLin pcaCounterexampleMean
    u 0 ^ 2 + u 1 ^ 2 = 11 / 8 ∧ 17 * (16 * u 0 ^ 2 - 11) ^ 2 = 2025 := by
  intro u
  rcases pcaWhiten_fin2_invariants posDef_pcaCounterexampleCov hZ pcaCounterexampleMean with
    ⟨htr, hdet, hu_sq, hu_w⟩
  have hSinv : pcaCounterexampleCov⁻¹ = Matrix.of ![![(3 : ℝ) / 8, 2 / 8], ![2 / 8, 4 / 8]] :=
    inv_eq_right_inv (by
      ext i j; (fin_cases i <;> fin_cases j <;> simp [pcaCounterexampleCov]) <;> norm_num)
  have htr' : theta 0 + theta 1 = 7 := by
    rw [htr]; simp [pcaCounterexampleCov, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdet' : theta 0 * theta 1 = 8 := by
    rw [hdet]; simp [pcaCounterexampleCov, Matrix.det_fin_two]; norm_num
  have hu_sq' : u 0 ^ 2 + u 1 ^ 2 = 11 / 8 := by
    rw [hu_sq, hSinv]
    simp [pcaCounterexampleMean, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_two]; norm_num
  have hu_w' : theta 0 * u 0 ^ 2 + theta 1 * u 1 ^ 2 = 2 := by
    rw [hu_w, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [pcaCounterexampleMean]; norm_num
  refine ⟨hu_sq', ?_⟩
  have h := pcaFin2_disc_sq htr' hdet' hu_sq' hu_w'
  norm_num at h; exact h

private lemma pcaCounterexample_quad_scaled {W : Matrix (Fin 2) (Fin 2) ℝ} {eta : Fin 2 → ℝ}
    (hW : IsSortedEigenDecomp (Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
      Matrix.diagonal pcaCounterexampleScale) eta W) :
    let v := (pcaWhiten eta W).toEuclideanLin
      ((Matrix.diagonal pcaCounterexampleScale).toEuclideanLin pcaCounterexampleMean)
    v 0 ^ 2 + v 1 ^ 2 = 11 / 8 ∧ 233 * (16 * v 0 ^ 2 - 11) ^ 2 = 16641 := by
  intro v
  let S' := Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
    Matrix.diagonal pcaCounterexampleScale
  let m' := (Matrix.diagonal pcaCounterexampleScale).toEuclideanLin pcaCounterexampleMean
  rcases pcaWhiten_fin2_invariants posDef_diagonal_pcaCounterexampleScale_conj_cov hW m' with
    ⟨htr, hdet, hv_sq, hv_w⟩
  have hS' : S' = Matrix.of ![![16, -4], ![-4, 3]] := diagonal_pcaCounterexampleScale_conj_cov
  have hm' : m' = WithLp.toLp 2 ![2, 1] := diagonal_pcaCounterexampleScale_mean
  have hS'inv : S'⁻¹ = Matrix.of ![![(3 : ℝ) / 32, 4 / 32], ![4 / 32, 16 / 32]] :=
    inv_eq_right_inv (by rw [hS']; ext i j; (fin_cases i <;> fin_cases j <;> simp) <;> norm_num)
  have htr' : eta 0 + eta 1 = 19 := by
    rw [htr, diagonal_pcaCounterexampleScale_conj_cov]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdet' : eta 0 * eta 1 = 32 := by
    rw [hdet, diagonal_pcaCounterexampleScale_conj_cov]
    simp [Matrix.det_fin_two]; norm_num
  have hv_sq' : v 0 ^ 2 + v 1 ^ 2 = 11 / 8 := by
    rw [hv_sq, hS'inv, hm']
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_two]; norm_num
  have hv_w' : eta 0 * v 0 ^ 2 + eta 1 * v 1 ^ 2 = 5 := by
    rw [hv_w, hm', EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  refine ⟨hv_sq', ?_⟩
  have h := pcaFin2_disc_sq htr' hdet' hv_sq' hv_w'
  norm_num at h; exact h

/-- Exact sign-independent non-equality of the PCA-whitened means on the bivariate counterexample:
for **every** sorted eigendecomposition `(theta, Z)` of `pcaCounterexampleCov` and **every** sorted
eigendecomposition `(eta, W)` of the scaled covariance matrix, the whitened mean vectors are not
equal. -/
theorem pcaWhiten_pcaCounterexampleMean_ne {theta eta : Fin 2 → ℝ}
    {Z W : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : IsSortedEigenDecomp pcaCounterexampleCov theta Z)
    (hW : IsSortedEigenDecomp (Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
      Matrix.diagonal pcaCounterexampleScale) eta W) :
    (pcaWhiten theta Z).toEuclideanLin pcaCounterexampleMean ≠
      (pcaWhiten eta W).toEuclideanLin
        ((Matrix.diagonal pcaCounterexampleScale).toEuclideanLin pcaCounterexampleMean) := by
  intro heq
  have hu := (pcaCounterexample_quad_unscaled hZ).2
  have hv := (pcaCounterexample_quad_scaled hW).2
  rw [← congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq] at hv
  linarith

/-- Even the $\ell_1$ norms of the PCA-whitened means before and after coordinate scaling are
strictly unequal across **all** sorted eigendecompositions `(theta, Z)` and `(eta, W)`. -/
theorem l1Norm_pcaWhiten_pcaCounterexampleMean_ne {theta eta : Fin 2 → ℝ}
    {Z W : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : IsSortedEigenDecomp pcaCounterexampleCov theta Z)
    (hW : IsSortedEigenDecomp (Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
      Matrix.diagonal pcaCounterexampleScale) eta W) :
    ‖WithLp.toLp 1 ((pcaWhiten theta Z).toEuclideanLin pcaCounterexampleMean).ofLp‖ ≠
      ‖WithLp.toLp 1 ((pcaWhiten eta W).toEuclideanLin
        ((Matrix.diagonal pcaCounterexampleScale).toEuclideanLin pcaCounterexampleMean)).ofLp‖ := by
  let u := (pcaWhiten theta Z).toEuclideanLin pcaCounterexampleMean
  let v := (pcaWhiten eta W).toEuclideanLin
    ((Matrix.diagonal pcaCounterexampleScale).toEuclideanLin pcaCounterexampleMean)
  rcases pcaCounterexample_quad_unscaled hZ with ⟨hu_sq, hu_disc⟩
  rcases pcaCounterexample_quad_scaled hW with ⟨hv_sq, hv_disc⟩
  intro hnorm
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_two] at hnorm
  simp only [Real.norm_eq_abs] at hnorm
  have habs_sq : (|u 0| + |u 1|) ^ 2 = (|v 0| + |v 1|) ^ 2 := congrArg (· ^ 2) hnorm
  have hprod_abs : |u 0| * |u 1| = |v 0| * |v 1| := by
    have hsq_expand (a b : ℝ) : (|a| + |b|) ^ 2 = a ^ 2 + b ^ 2 + 2 * (|a| * |b|) := by
      nlinarith [sq_abs a, sq_abs b]
    linarith [hsq_expand (u 0) (u 1), hsq_expand (v 0) (v 1)]
  have hprod_sq : u 0 ^ 2 * u 1 ^ 2 = v 0 ^ 2 * v 1 ^ 2 := by
    calc u 0 ^ 2 * u 1 ^ 2
      _ = (|u 0| * |u 1|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
      _ = (|v 0| * |v 1|) ^ 2 := congrArg (· ^ 2) hprod_abs
      _ = v 0 ^ 2 * v 1 ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  have hu_prod : 256 * (u 0 ^ 2 * u 1 ^ 2) + (16 * u 0 ^ 2 - 11) ^ 2 = 121 := by
    linear_combination 256 * u 0 ^ 2 * hu_sq
  have hv_prod : 256 * (v 0 ^ 2 * v 1 ^ 2) + (16 * v 0 ^ 2 - 11) ^ 2 = 121 := by
    linear_combination 256 * v 0 ^ 2 * hv_sq
  have hdisc_eq : (16 * u 0 ^ 2 - 11) ^ 2 = (16 * v 0 ^ 2 - 11) ^ 2 := by linarith
  rw [← hdisc_eq] at hv_disc; linarith

end PCACounterexample

/-! ### 2. PCA whitening is not scale stable (`\label{PCA}`, lines 396–441) -/

section PCANonScaleStable

/-- Pushing the bivariate Gaussian counterexample law forward by `diag(2, 1)` yields the Gaussian
law with mean `(2, 1)` and covariance `diag(2, 1) * Σ_ν * diag(2, 1)`. -/
theorem map_diagonal_pcaCounterexample_multivariateGaussian :
    (multivariateGaussian pcaCounterexampleMean pcaCounterexampleCov).map
        (Matrix.diagonal pcaCounterexampleScale).toEuclideanLin =
      multivariateGaussian
        ((Matrix.diagonal pcaCounterexampleScale).toEuclideanLin
          pcaCounterexampleMean)
        (Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
          Matrix.diagonal pcaCounterexampleScale) := by
  let Q := Matrix.diagonal pcaCounterexampleScale
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    pcaCounterexampleMean posDef_pcaCounterexampleCov.posSemidef Q 0
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Q.toEuclideanLin x + 0) = ⇑Q.toEuclideanLin :=
    funext fun _ ↦ add_zero _
  rwa [hfun, add_zero, Matrix.diagonal_transpose] at h

/-- For **every** sorted eigendecomposition `(theta, Z)` of `pcaCounterexampleCov` and **every**
sorted eigendecomposition `(eta, W)` of its scaled counterpart, the resulting PCA-whitened
multivariate Gaussian laws are distinct. -/
theorem map_pcaWhiten_multivariateGaussian_pcaCounterexample_ne
    {theta eta : Fin 2 → ℝ} {Z W : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : Matrix.IsSortedEigenDecomp pcaCounterexampleCov theta Z)
    (hW : Matrix.IsSortedEigenDecomp
      (Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
        Matrix.diagonal pcaCounterexampleScale) eta W) :
    (multivariateGaussian pcaCounterexampleMean pcaCounterexampleCov).map
        (Matrix.pcaWhiten theta Z).toEuclideanLin ≠
      ((multivariateGaussian pcaCounterexampleMean pcaCounterexampleCov).map
        (Matrix.diagonal pcaCounterexampleScale).toEuclideanLin).map
          (Matrix.pcaWhiten eta W).toEuclideanLin := by
  intro hlaw
  rw [map_whiteningMatrix_multivariateGaussian pcaCounterexampleMean
      posDef_pcaCounterexampleCov (posDef_pcaCounterexampleCov.pcaWhiten_spec hZ).1,
    map_diagonal_pcaCounterexample_multivariateGaussian,
    map_whiteningMatrix_multivariateGaussian _
      posDef_diagonal_pcaCounterexampleScale_conj_cov
      (posDef_diagonal_pcaCounterexampleScale_conj_cov.pcaWhiten_spec hW).1] at hlaw
  have hmean := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∫ x, x ∂ν) hlaw
  rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian] at hmean
  exact pcaWhiten_pcaCounterexampleMean_ne hZ hW hmean

/-- **PCA Whitening Is Not Scale Stable (matrix-selector form)**: no matrix map `W_pca` on `Fin 2`
that selects a PCA whitening matrix `pcaWhiten theta Z` for every positive-definite covariance
matrix can satisfy `IsScaleStableWhitenMap`. -/
theorem not_isScaleStableWhitenMap_of_pcaWhiten
    {W_pca : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hW : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef →
      ∃ theta Z, Matrix.IsSortedEigenDecomp S theta Z ∧ W_pca S = Matrix.pcaWhiten theta Z) :
    ¬ IsScaleStableWhitenMap W_pca := by
  intro hSS
  rcases hW pcaCounterexampleCov posDef_pcaCounterexampleCov with
    ⟨theta, Z, hZ, hWZ⟩
  rcases hW (Matrix.diagonal pcaCounterexampleScale * pcaCounterexampleCov *
      Matrix.diagonal pcaCounterexampleScale)
    posDef_diagonal_pcaCounterexampleScale_conj_cov with ⟨eta, W, hW', hWW⟩
  have hmat := hSS pcaCounterexampleCov posDef_pcaCounterexampleCov
    pcaCounterexampleScale pcaCounterexampleScale_pos
  rw [hWZ, hWW] at hmat
  have hvec := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.toEuclideanLin pcaCounterexampleMean) hmat
  simp only [Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec] at hvec
  exact pcaWhiten_pcaCounterexampleMean_ne hZ hW' hvec.symm

/-- **PCA Whitening Is Not Scale Stable (law-level process form)**: for any matrix map `W_pca` on
`Fin 2` selecting a PCA whitening matrix on positive-definite covariances, `linearWhitenLaw W_pca`
is not scale stable. -/
theorem not_isScaleStableProcess_linearWhitenLaw_of_pcaWhiten
    {W_pca : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hW : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef →
      ∃ theta Z, Matrix.IsSortedEigenDecomp S theta Z ∧ W_pca S = Matrix.pcaWhiten theta Z) :
    ¬ IsScaleStableProcess (linearWhitenLaw W_pca) :=
  mt isScaleStableProcess_linearWhitenLaw_iff.mp (not_isScaleStableWhitenMap_of_pcaWhiten hW)

/-- Canonical sign-normalized PCA whitening `pcaWhitenMap` defines a valid linear whitening
process on `Fin n`. -/
theorem isWhiteningProcess_pcaWhitenMap {n : ℕ} :
    IsWhiteningProcess (linearWhitenLaw (pcaWhitenMap (n := n))) :=
  isWhiteningProcess_linearWhitenLaw_iff.mpr fun _ hS ↦ PosDef.isWhiteningMatrix_pcaWhitenMap hS

/-- Canonical sign-normalized PCA whitening `pcaWhitenMap` on `Fin 2` is not scale stable. -/
theorem not_isScaleStableWhitenMap_pcaWhitenMap :
    ¬ IsScaleStableWhitenMap (pcaWhitenMap (n := 2)) :=
  not_isScaleStableWhitenMap_of_pcaWhiten fun _ hS ↦ by
    rcases PosDef.exists_signNormalized_pcaWhitenMap hS with ⟨theta, Z, heig, _, heq⟩
    exact ⟨theta, Z, heig, heq⟩

/-- Canonical sign-normalized PCA whitening `linearWhitenLaw pcaWhitenMap` on `Fin 2` is a
valid whitening process that fails `IsScaleStableProcess`. -/
theorem not_isScaleStableProcess_pcaWhitenMap :
    ¬ IsScaleStableProcess (linearWhitenLaw (pcaWhitenMap (n := 2))) :=
  mt isScaleStableProcess_linearWhitenLaw_iff.mp not_isScaleStableWhitenMap_pcaWhitenMap

end PCANonScaleStable

/-! ### 3. Euclidean Mahalanobis norm $m_2$ and rotational invariance -/

section MahalanobisTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean ($p = 2$) Mahalanobis norm `m₂(μ) = √⟪∫ x ∂μ, (covMatrix μ)⁻¹ (∫ x ∂μ)⟫` of a
measure `μ` on `EuclideanSpace ℝ ι`. -/
noncomputable def mahalanobisTwo (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  Real.sqrt ⟪∫ x, x ∂μ, (TauCeti.covMatrix μ)⁻¹.toEuclideanLin (∫ x, x ∂μ)⟫

/-- Explicit formula for `mahalanobisTwo`. -/
theorem mahalanobisTwo_def (μ : Measure (EuclideanSpace ℝ ι)) :
    mahalanobisTwo μ =
      Real.sqrt ⟪∫ x, x ∂μ, (TauCeti.covMatrix μ)⁻¹.toEuclideanLin (∫ x, x ∂μ)⟫ := rfl

@[simp]
theorem mahalanobisTwo_nonneg (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ mahalanobisTwo μ :=
  Real.sqrt_nonneg _

/-- Rotational invariance of the Euclidean Mahalanobis norm: for any measure `μ` with
positive-definite covariance matrix and **any** whitening matrix `W` of `covMatrix μ`,
`‖W (∫ x, x ∂μ)‖ = mahalanobisTwo μ`. -/
theorem norm_whitened_mean_eq_mahalanobisTwo {μ : Measure (EuclideanSpace ℝ ι)}
    (hS : (TauCeti.covMatrix μ).PosDef) {W : Matrix ι ι ℝ}
    (hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) W) :
    ‖W.toEuclideanLin (∫ x, x ∂μ)‖ = mahalanobisTwo μ :=
  PosDef.norm_whiteningMatrix_toEuclideanLin hS hW (∫ x, x ∂μ)

/-- Any two whitening matrices `W₁, W₂` of positive-definite `covMatrix μ` yield the exact same
Euclidean norm on `∫ x, x ∂μ`. -/
theorem norm_whitened_mean_eq_of_isWhiteningMatrix {μ : Measure (EuclideanSpace ℝ ι)}
    (hS : (TauCeti.covMatrix μ).PosDef) {W₁ W₂ : Matrix ι ι ℝ}
    (hW₁ : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) W₁)
    (hW₂ : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) W₂) :
    ‖W₁.toEuclideanLin (∫ x, x ∂μ)‖ = ‖W₂.toEuclideanLin (∫ x, x ∂μ)‖ := by
  rw [norm_whitened_mean_eq_mahalanobisTwo hS hW₁, norm_whitened_mean_eq_mahalanobisTwo hS hW₂]

/-- Squared Euclidean Mahalanobis norm equals `⟪∫ x ∂μ, (covMatrix μ)⁻¹ (∫ x ∂μ)⟫` when
`covMatrix μ` is positive definite. -/
theorem sq_mahalanobisTwo {μ : Measure (EuclideanSpace ℝ ι)} (hS : (TauCeti.covMatrix μ).PosDef) :
    mahalanobisTwo μ ^ 2 = ⟪∫ x, x ∂μ, (TauCeti.covMatrix μ)⁻¹.toEuclideanLin (∫ x, x ∂μ)⟫ := by
  rw [← norm_whitened_mean_eq_mahalanobisTwo hS hS.isWhiteningMatrix_zcaWhiten,
    PosDef.norm_sq_whiteningMatrix_toEuclideanLin hS hS.isWhiteningMatrix_zcaWhiten]

/-- For positive-definite `covMatrix μ`, `mahalanobisTwo μ = 0` if and only if `∫ x, x ∂μ = 0`. -/
theorem mahalanobisTwo_eq_zero_iff {μ : Measure (EuclideanSpace ℝ ι)}
    (hS : (TauCeti.covMatrix μ).PosDef) : mahalanobisTwo μ = 0 ↔ ∫ x, x ∂μ = 0 := by
  rw [← norm_whitened_mean_eq_mahalanobisTwo hS hS.isWhiteningMatrix_zcaWhiten, norm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  have hcancel : (Matrix.covSqrt (TauCeti.covMatrix μ)).toEuclideanLin
      ((Matrix.zcaWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) = ∫ x, x ∂μ := by
    rw [Matrix.zcaWhiten_def, toEuclideanLin_mul_apply', hS.covSqrt_mul_posDefInvSqrt,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [h0, map_zero] at hcancel; exact hcancel.symm

/-- For positive-definite `covMatrix μ`, `0 < mahalanobisTwo μ` if and only if `∫ x, x ∂μ ≠ 0`. -/
theorem mahalanobisTwo_pos_iff {μ : Measure (EuclideanSpace ℝ ι)}
    (hS : (TauCeti.covMatrix μ).PosDef) : 0 < mahalanobisTwo μ ↔ ∫ x, x ∂μ ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, mahalanobisTwo_eq_zero_iff hS, ← Ne]
  exact and_iff_right (mahalanobisTwo_nonneg μ)

/-- Non-invariance of the $\ell_1$ norm across whitening matrices (matrix/vector form): on `Fin 2`,
there exist a positive-definite covariance matrix `S`, a mean vector `m`, and two whitening matrices
`W₁, W₂` of `S` such that `‖W₁ m‖₁ ≠ ‖W₂ m‖₁`. -/
theorem exists_isWhiteningMatrix_l1Norm_toEuclideanLin_ne :
    ∃ (S W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ) (m : EuclideanSpace ℝ (Fin 2)),
      S.PosDef ∧ Matrix.IsWhiteningMatrix S W₁ ∧ Matrix.IsWhiteningMatrix S W₂ ∧
      ‖WithLp.toLp 1 (W₁.toEuclideanLin m).ofLp‖ ≠
        ‖WithLp.toLp 1 (W₂.toEuclideanLin m).ofLp‖ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -4 / 5], ![4 / 5, 3 / 5]]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hW₁ : Matrix.IsWhiteningMatrix S W₁ := by simp [Matrix.isWhiteningMatrix_iff, S, W₁]
  have hW₂ : Matrix.IsWhiteningMatrix S W₂ := by
    rw [Matrix.isWhiteningMatrix_iff]; ext i j
    (fin_cases i <;> fin_cases j <;> simp [S, W₂, Matrix.mul_apply, Fin.sum_univ_two]) <;> norm_num
  refine ⟨S, W₁, W₂, m, Matrix.PosDef.one, hW₁, hW₂, ?_⟩
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [W₁, W₂, m, Matrix.toLpLin_apply]; norm_num

/-- Non-invariance of the $\ell_1$ norm across whitening matrices (probability-law form): on
`Fin 2`, there exist a Gaussian probability measure `μ` with positive-definite covariance and two
whitening matrices `W₁, W₂` of `covMatrix μ` giving distinct $\ell_1$ norms on `∫ x, x ∂μ`. -/
theorem exists_whiteningMatrix_l1Norm_whitened_mean_ne :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (TauCeti.covMatrix μ).PosDef ∧
      Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) W₁ ∧
      Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) W₂ ∧
      ‖WithLp.toLp 1 (W₁.toEuclideanLin (∫ x, x ∂μ)).ofLp‖ ≠
        ‖WithLp.toLp 1 (W₂.toEuclideanLin (∫ x, x ∂μ)).ofLp‖ := by
  rcases exists_isWhiteningMatrix_l1Norm_toEuclideanLin_ne with
    ⟨S, W₁, W₂, m, hS, hW₁, hW₂, hne⟩
  let μ := multivariateGaussian m S
  have hcov : TauCeti.covMatrix μ = S :=
    TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef
  have hmean : ∫ x, x ∂μ = m := integral_id_multivariateGaussian
  exact ⟨μ, W₁, W₂, inferInstance, IsGaussian.memLp_two_id, hcov ▸ hS, hcov ▸ hW₁, hcov ▸ hW₂,
    hmean.symm ▸ hne⟩

end MahalanobisTwo

/-! ### 4. The $\ell_p$ Mahalanobis norm -/

section LpMahalanobis

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private lemma piLp_norm_nonneg (p : ℝ≥0∞) (v : ι → ℝ) : 0 ≤ ‖WithLp.toLp p v‖ := by
  by_cases hp0 : p = 0
  · subst hp0; rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · by_cases hptop : p = ∞
    · subst hptop; exact norm_nonneg (WithLp.toLp ∞ v)
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hptop)]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _) _

/-- The $\ell_p$ Mahalanobis norm `M_p(μ) = ‖𝔼[S(μ)]‖_p` induced on probability laws `μ` by a
whitening transformation `S`. -/
noncomputable def lpMahalanobis (p : ℝ≥0∞)
    (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι))
    (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  ‖WithLp.toLp p (∫ x, x ∂(S μ)).ofLp‖

/-- Explicit formula for `lpMahalanobis`. -/
theorem lpMahalanobis_def (p : ℝ≥0∞)
    (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι))
    (μ : Measure (EuclideanSpace ℝ ι)) :
    lpMahalanobis p S μ = ‖WithLp.toLp p (∫ x, x ∂(S μ)).ofLp‖ := rfl

@[simp]
theorem lpMahalanobis_nonneg (p : ℝ≥0∞)
    (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι))
    (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ lpMahalanobis p S μ :=
  piLp_norm_nonneg p (∫ x, x ∂(S μ)).ofLp

@[simp, grind =]
theorem lpMahalanobis_two (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι))
    (μ : Measure (EuclideanSpace ℝ ι)) : lpMahalanobis 2 S μ = ‖∫ x, x ∂(S μ)‖ := rfl

/-- At `p = 1`, `lpMahalanobis 1 S μ` is the coordinate sum `∑ i, |(∫ x, x ∂(S μ)) i|`. -/
theorem lpMahalanobis_one (S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι))
    (μ : Measure (EuclideanSpace ℝ ι)) : lpMahalanobis 1 S μ = ∑ i : ι, |(∫ x, x ∂(S μ)) i| := by
  rw [lpMahalanobis_def, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

section WithDecidableEq

variable [DecidableEq ι]

/-- Random-vector $\ell_p$ Mahalanobis norm `M_p(X) = ‖∫ ω, linearWhitenVec W P X ω ∂P‖_p` under a
reference measure `P`. -/
noncomputable def lpMahalanobisVec (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) : ℝ :=
  ‖WithLp.toLp p (∫ ω, linearWhitenVec W P X ω ∂P).ofLp‖

/-- Explicit formula for `lpMahalanobisVec`. -/
theorem lpMahalanobisVec_def (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    lpMahalanobisVec p W P X = ‖WithLp.toLp p (∫ ω, linearWhitenVec W P X ω ∂P).ofLp‖ := rfl

@[simp]
theorem lpMahalanobisVec_nonneg (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) : 0 ≤ lpMahalanobisVec p W P X :=
  piLp_norm_nonneg p (∫ ω, linearWhitenVec W P X ω ∂P).ofLp

/-- Law-invariance bridge: for any `P`-almost-everywhere measurable random vector `X`,
`lpMahalanobisVec p W P X` coincides with `lpMahalanobis p (linearWhitenLaw W) (P.map X)`. -/
theorem lpMahalanobisVec_eq_lpMahalanobis (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X P) :
    lpMahalanobisVec p W P X = lpMahalanobis p (linearWhitenLaw W) (P.map X) := by
  let L := (W (TauCeti.covMatrix (P.map X))).toEuclideanLin.toContinuousLinearMap
  have hY : AEMeasurable (linearWhitenVec W P X) P :=
    linearWhitenVec_def W P X ▸ L.measurable.comp_aemeasurable hX
  have hint : ∫ x, x ∂(P.map (linearWhitenVec W P X)) = ∫ ω, linearWhitenVec W P X ω ∂P :=
    integral_map hY aestronglyMeasurable_id
  rw [lpMahalanobis_def, ← map_linearWhitenVec W hX, hint, lpMahalanobisVec_def]

/-- Evaluation of `lpMahalanobis` on a linear whitening process `linearWhitenLaw W`:
`lpMahalanobis p (linearWhitenLaw W) μ = ‖W_{covMatrix μ} (∫ x, x ∂μ)‖_p`. -/
theorem lpMahalanobis_linearWhitenLaw (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    lpMahalanobis p (linearWhitenLaw W) μ =
      ‖WithLp.toLp p ((W (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)).ofLp‖ := by
  rw [lpMahalanobis_def, integral_linearWhitenLaw W (hμ.integrable one_le_two)]

/-- At `p = 1`, `lpMahalanobis 1 (linearWhitenLaw W) μ` equals the sum of absolute coordinates of
`W_{covMatrix μ} (∫ x, x ∂μ)`. -/
theorem lpMahalanobis_one_linearWhitenLaw (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    lpMahalanobis 1 (linearWhitenLaw W) μ =
      ∑ i : ι, |((W (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i| := by
  rw [lpMahalanobis_linearWhitenLaw 1 W hμ, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- At `p = 2`, `lpMahalanobis 2 (linearWhitenLaw W) μ` equals the rotationally invariant Euclidean
Mahalanobis norm `mahalanobisTwo μ` for every whitening matrix `W (covMatrix μ)`. -/
theorem lpMahalanobis_two_linearWhitenLaw (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef)
    (hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) (W (TauCeti.covMatrix μ))) :
    lpMahalanobis 2 (linearWhitenLaw W) μ = mahalanobisTwo μ := by
  rw [lpMahalanobis_linearWhitenLaw 2 W hμ, WithLp.toLp_ofLp,
    norm_whitened_mean_eq_mahalanobisTwo hS hW]

/-- Vanishing characterization of `lpMahalanobis`: for `1 ≤ p` and any whitening matrix
`W (covMatrix μ)` of positive-definite `covMatrix μ`, `lpMahalanobis p (linearWhitenLaw W) μ = 0`
if and only if `∫ x, x ∂μ = 0`. -/
theorem lpMahalanobis_linearWhitenLaw_eq_zero_iff {p : ℝ≥0∞} (hp : 1 ≤ p)
    (W : Matrix ι ι ℝ → Matrix ι ι ℝ) {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    (hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) (W (TauCeti.covMatrix μ))) :
    lpMahalanobis p (linearWhitenLaw W) μ = 0 ↔ ∫ x, x ∂μ = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpMahalanobis_linearWhitenLaw p W hμ, norm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hw0 : (W (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ) = 0 :=
    funext_iff.mp (congrArg WithLp.ofLp h0) |> fun h ↦ by ext i; exact h i
  have hnorm0 : mahalanobisTwo μ = 0 := by
    rw [← norm_whitened_mean_eq_mahalanobisTwo hS hW, hw0, norm_zero]
  exact (mahalanobisTwo_eq_zero_iff hS).mp hnorm0

/-- Strict positivity characterization of `lpMahalanobis`: for `1 ≤ p` and any whitening matrix
`W (covMatrix μ)` of positive-definite `covMatrix μ`, `0 < lpMahalanobis p (linearWhitenLaw W) μ`
if and only if `∫ x, x ∂μ ≠ 0`. -/
theorem lpMahalanobis_linearWhitenLaw_pos_iff {p : ℝ≥0∞} (hp : 1 ≤ p)
    (W : Matrix ι ι ℝ → Matrix ι ι ℝ) {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef)
    (hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ) (W (TauCeti.covMatrix μ))) :
    0 < lpMahalanobis p (linearWhitenLaw W) μ ↔ ∫ x, x ∂μ ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, lpMahalanobis_linearWhitenLaw_eq_zero_iff hp W hμ hS hW, ← Ne]
  exact and_iff_right (lpMahalanobis_nonneg p (linearWhitenLaw W) μ)

/-- Random-vector evaluation of `lpMahalanobisVec` under finite second moment. -/
theorem lpMahalanobisVec_eq_norm (p : ℝ≥0∞) (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) :
    lpMahalanobisVec p W P X =
      ‖WithLp.toLp p ((W (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)).ofLp‖ := by
  rw [lpMahalanobisVec_def, integral_linearWhitenVec W (hX.integrable one_le_two)]

/-- Random-vector `p = 1` evaluation of `lpMahalanobisVec`. -/
theorem lpMahalanobisVec_one (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) :
    lpMahalanobisVec 1 W P X =
      ∑ i : ι, |((W (TauCeti.covMatrix (P.map X))).toEuclideanLin (∫ ω, X ω ∂P)) i| := by
  rw [lpMahalanobisVec_eq_norm 1 W hX, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

end WithDecidableEq

end LpMahalanobis

/-! ### 5. Scale invariance of $M_p$ for scale-stable processes (lines 492–496) -/

section ScaleInvariance

section GeneralScaleInvariance

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- **Scale Invariance of the $\ell_p$ Mahalanobis Norm (law form)**: for any scale-stable process
`S`, rescaling coordinates of `μ` by `diag(q)` (`q > 0`) leaves `lpMahalanobis p S` unchanged. -/
theorem IsScaleStableProcess.lpMahalanobis_map_diagonal (p : ℝ≥0∞)
    {S : Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)}
    (hS_proc : IsScaleStableProcess S) {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hcov : (TauCeti.covMatrix μ).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobis p S (μ.map (Matrix.diagonal q).toEuclideanLin) = lpMahalanobis p S μ := by
  rw [lpMahalanobis_def, hS_proc μ hμ hcov q hq, ← lpMahalanobis_def]

/-- **Scale Invariance of the $\ell_p$ Mahalanobis Norm (random-vector form)**: for any
scale-stable whitening selector `W`, rescaling `X` by `diag(q)` (`q > 0`) leaves
`lpMahalanobisVec p W P` unchanged. -/
theorem IsScaleStableWhitenMap.lpMahalanobisVec_scale (p : ℝ≥0∞)
    {W : Matrix ι ι ℝ → Matrix ι ι ℝ} (hW : IsScaleStableWhitenMap W) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hcov : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobisVec p W P (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      lpMahalanobisVec p W P X := by
  rw [lpMahalanobisVec_def, hW.linearWhitenVec_scale hX hcov hq, ← lpMahalanobisVec_def]

/-- Scale invariance of `lpMahalanobis p` induced by parametric ZCA-cor whitening
`zcaCorrWhitenWith R` on probability laws. -/
theorem lpMahalanobis_zcaCorrWhitenWith_scale (p : ℝ≥0∞) (R : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hcov : (TauCeti.covMatrix μ).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobis p (linearWhitenLaw (zcaCorrWhitenWith R))
        (μ.map (Matrix.diagonal q).toEuclideanLin) =
      lpMahalanobis p (linearWhitenLaw (zcaCorrWhitenWith R)) μ :=
  (isScaleStableProcess_zcaCorrWhitenWith R).lpMahalanobis_map_diagonal p hμ hcov hq

/-- Scale invariance of `lpMahalanobisVec p` induced by parametric ZCA-cor whitening
`zcaCorrWhitenWith R` on random vectors. -/
theorem lpMahalanobisVec_zcaCorrWhitenWith_scale (p : ℝ≥0∞) (R : Matrix ι ι ℝ → Matrix ι ι ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hcov : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobisVec p (zcaCorrWhitenWith R) P
        (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      lpMahalanobisVec p (zcaCorrWhitenWith R) P X :=
  (isScaleStableWhitenMap_zcaCorrWhitenWith R).lpMahalanobisVec_scale p hX hcov hq

/-- Scale invariance of `lpMahalanobis p` induced by canonical ZCA-cor whitening
`Matrix.zcaCorrWhiten` on probability laws. -/
theorem lpMahalanobis_zcaCorrWhiten_scale (p : ℝ≥0∞) {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hcov : (TauCeti.covMatrix μ).PosDef)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobis p (linearWhitenLaw Matrix.zcaCorrWhiten)
        (μ.map (Matrix.diagonal q).toEuclideanLin) =
      lpMahalanobis p (linearWhitenLaw Matrix.zcaCorrWhiten) μ :=
  isScaleStableProcess_zcaCorrWhiten.lpMahalanobis_map_diagonal p hμ hcov hq

/-- Scale invariance of `lpMahalanobisVec p` induced by canonical ZCA-cor whitening
`Matrix.zcaCorrWhiten` on random vectors. -/
theorem lpMahalanobisVec_zcaCorrWhiten_scale (p : ℝ≥0∞) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (hcov : (TauCeti.covMatrix (P.map X)).PosDef)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobisVec p Matrix.zcaCorrWhiten P
        (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      lpMahalanobisVec p Matrix.zcaCorrWhiten P X :=
  isScaleStableWhitenMap_zcaCorrWhiten.lpMahalanobisVec_scale p hX hcov hq

/-- Scale invariance of the Euclidean Mahalanobis norm `mahalanobisTwo` under positive diagonal
scaling of `μ`. -/
theorem mahalanobisTwo_map_diagonal {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hcov : (TauCeti.covMatrix μ).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    mahalanobisTwo (μ.map (Matrix.diagonal q).toEuclideanLin) = mahalanobisTwo μ := by
  let Q := Matrix.diagonal q
  have hμQ : MemLp id 2 (μ.map Q.toEuclideanLin) := memLp_two_map_toEuclideanLin hμ Q
  have hcovQ : (TauCeti.covMatrix (μ.map Q.toEuclideanLin)).PosDef := by
    rw [covMatrix_map_toEuclideanLin hμ Q, Matrix.diagonal_transpose]
    exact PosDef.conj_diagonal hcov hq
  rw [← lpMahalanobis_two_linearWhitenLaw Matrix.zcaCorrWhiten hμQ hcovQ
      hcovQ.zcaCorrWhiten_spec.1,
    ← lpMahalanobis_two_linearWhitenLaw Matrix.zcaCorrWhiten hμ hcov hcov.zcaCorrWhiten_spec.1,
    lpMahalanobis_zcaCorrWhiten_scale 2 hμ hcov hq]

end GeneralScaleInvariance

section CholeskyScaleInvariance

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Scale invariance of `lpMahalanobis p` induced by upper-triangular Cholesky whitening
`choleskyWhitenMap` on probability laws. -/
theorem lpMahalanobis_choleskyWhitenMap_scale (p : ℝ≥0∞) {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hcov : (TauCeti.covMatrix μ).PosDef)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobis p (linearWhitenLaw choleskyWhitenMap)
        (μ.map (Matrix.diagonal q).toEuclideanLin) =
      lpMahalanobis p (linearWhitenLaw choleskyWhitenMap) μ :=
  isScaleStableProcess_choleskyWhitenMap.lpMahalanobis_map_diagonal p hμ hcov hq

/-- Scale invariance of `lpMahalanobisVec p` induced by upper-triangular Cholesky whitening
`choleskyWhitenMap` on random vectors. -/
theorem lpMahalanobisVec_choleskyWhitenMap_scale (p : ℝ≥0∞) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (hcov : (TauCeti.covMatrix (P.map X)).PosDef)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobisVec p choleskyWhitenMap P
        (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      lpMahalanobisVec p choleskyWhitenMap P X :=
  isScaleStableWhitenMap_choleskyWhitenMap.lpMahalanobisVec_scale p hX hcov hq

end CholeskyScaleInvariance

section LowerCholeskyScaleInvariance

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderTop ι]

/-- Scale invariance of `lpMahalanobis p` induced by lower-triangular Cholesky whitening
`lowerCholeskyWhitenMap` on probability laws. -/
theorem lpMahalanobis_lowerCholeskyWhitenMap_scale (p : ℝ≥0∞) {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hcov : (TauCeti.covMatrix μ).PosDef)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobis p (linearWhitenLaw lowerCholeskyWhitenMap)
        (μ.map (Matrix.diagonal q).toEuclideanLin) =
      lpMahalanobis p (linearWhitenLaw lowerCholeskyWhitenMap) μ :=
  isScaleStableProcess_lowerCholeskyWhitenMap.lpMahalanobis_map_diagonal p hμ hcov hq

/-- Scale invariance of `lpMahalanobisVec p` induced by lower-triangular Cholesky whitening
`lowerCholeskyWhitenMap` on random vectors. -/
theorem lpMahalanobisVec_lowerCholeskyWhitenMap_scale (p : ℝ≥0∞) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P)
    (hcov : (TauCeti.covMatrix (P.map X)).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    lpMahalanobisVec p lowerCholeskyWhitenMap P
        (fun ω ↦ (Matrix.diagonal q).toEuclideanLin (X ω)) =
      lpMahalanobisVec p lowerCholeskyWhitenMap P X :=
  isScaleStableWhitenMap_lowerCholeskyWhitenMap.lpMahalanobisVec_scale p hX hcov hq

end LowerCholeskyScaleInvariance

section PCAMahalanobisContrast

/-- Failure of scale invariance for the $\ell_1$ Mahalanobis norm when PCA whitening (which is not
scale stable) is used in place of a scale-stable whitening process: for **any** PCA whitening
selector `W_pca` on `Fin 2`, scaling the bivariate Gaussian counterexample by `diag(2, 1)` changes
`lpMahalanobis 1 (linearWhitenLaw W_pca)`. -/
theorem lpMahalanobis_one_pcaWhiten_counterexample_ne
    {W_pca : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hW : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef →
      ∃ theta Z, Matrix.IsSortedEigenDecomp S theta Z ∧ W_pca S = Matrix.pcaWhiten theta Z) :
    lpMahalanobis 1 (linearWhitenLaw W_pca)
        ((multivariateGaussian pcaCounterexampleMean pcaCounterexampleCov).map
          (Matrix.diagonal pcaCounterexampleScale).toEuclideanLin) ≠
      lpMahalanobis 1 (linearWhitenLaw W_pca)
        (multivariateGaussian pcaCounterexampleMean pcaCounterexampleCov) := by
  intro heq
  let ν := multivariateGaussian pcaCounterexampleMean pcaCounterexampleCov
  let Q := Matrix.diagonal pcaCounterexampleScale
  rcases hW pcaCounterexampleCov posDef_pcaCounterexampleCov with
    ⟨theta, Z, hZ, hWZ⟩
  rcases hW (Q * pcaCounterexampleCov * Q)
    posDef_diagonal_pcaCounterexampleScale_conj_cov with ⟨eta, W, hW', hWW⟩
  have hcov : TauCeti.covMatrix ν = pcaCounterexampleCov :=
    TauCeti.Probability.covMatrix_multivariateGaussian _
      posDef_pcaCounterexampleCov.posSemidef
  have hcovQ : TauCeti.covMatrix (ν.map Q.toEuclideanLin) =
      Q * pcaCounterexampleCov * Q := by
    rw [covMatrix_map_toEuclideanLin IsGaussian.memLp_two_id Q, Matrix.diagonal_transpose, hcov]
  have hmean : ∫ x, x ∂ν = pcaCounterexampleMean := integral_id_multivariateGaussian
  have hmeanQ : ∫ x, x ∂(ν.map Q.toEuclideanLin) =
      Q.toEuclideanLin pcaCounterexampleMean := by
    rw [integral_map_toEuclideanLin IsGaussian.integrable_id Q, hmean]
  have hνQ : MemLp id 2 (ν.map Q.toEuclideanLin) :=
    memLp_two_map_toEuclideanLin IsGaussian.memLp_two_id Q
  rw [lpMahalanobis_linearWhitenLaw 1 W_pca hνQ,
    lpMahalanobis_linearWhitenLaw 1 W_pca IsGaussian.memLp_two_id,
    hcovQ, hcov, hWW, hWZ, hmeanQ, hmean] at heq
  exact l1Norm_pcaWhiten_pcaCounterexampleMean_ne hZ hW' heq.symm

end PCAMahalanobisContrast

end ScaleInvariance

end Papers.arxiv_2409_10119
