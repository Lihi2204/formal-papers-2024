module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Merkley, Alice Y. Nam, Y. Kate Hong,
   Pulkit Grover, "Message-Relevant Dimension Reduction of Neural Populations", arXiv:2407.02450
   (v1), https://arxiv.org/abs/2407.02450v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02450.Regression
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Tactic.Positivity

/-!
# Spectral Relationship Between PCA and Iterative Regression (Theorem 1)

Formalization of Section 2.3 Theorem 1 and its proof in Appendix A from Merkley, Nam, Hong, and
Grover (`arXiv:2407.02450v1`).

## Main declarations

- `Papers.arxiv_2407_02450.unbiasedSampleStdDev`: unbiased sample standard deviation
  $s_M = \sqrt{\frac{1}{Q - 1} \sum_{j=1}^Q (M_j - \bar{M})^2}$ matching Appendix A.
- `Papers.arxiv_2407_02450.pca_ir_correlation_eq`: **Theorem 1**,
  proving that for any unit eigenvector $p_i$ of $\Sigma_X = \frac{1}{Q - 1} X X^{\mathsf{T}}$ with
  eigenvalue $\lambda_i$,
  $$r(p_i^{\mathsf{T}} X, M) = \alpha \sqrt{\lambda_i} \langle v^*, p_i \rangle,$$
  where $\alpha = \|v\|_2 / s_M$, $v = (X X^{\mathsf{T}})^{-1} X M$, and $v^* = v / \|v\|_2$.
- `Papers.arxiv_2407_02450.pca_ir_eigenvalue_pos`,
  `Papers.arxiv_2407_02450.pca_ir_correlation_eigenvectorBasis`:
  positivity of eigenvalues of `sampleCovMatrix X` when `1 < Q` and `IsUnit (X * Xᵀ).det`, and
  direct instantiation of Theorem 1 on Mathlib's `Matrix.IsHermitian.eigenvectorBasis`.
- `Papers.arxiv_2407_02450.spectral_pca_fin_two_three_witness`:
  concrete 2-neuron, 3-trial non-vacuity witness verifying Theorem 1 explicitly.

## Source correspondence

- Section 2.3 (`\label{thm:pca_ir}`, eq. (7)) & Appendix A (`\textbf{Proof of Theorem 1}`):
  `unbiasedSampleStdDev`, `pca_ir_correlation_eq`, `pca_ir_eigenvalue_pos`,
  `pca_ir_correlation_eigenvectorBasis`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix ProbabilityTheory RealInnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2407_02450

/-! ### 1. Unbiased Sample Standard Deviation and Eigenvalue Positivity -/

section Helpers

variable {n Q : ℕ}

/-- Unbiased (Bessel-corrected) sample standard deviation
$s_M = \sqrt{\frac{1}{Q - 1} \sum_{j=1}^Q (M_j - \bar{M})^2}$ used in Theorem 1 and Appendix A. -/
noncomputable def unbiasedSampleStdDev (M : Fin Q → ℝ) : ℝ :=
  Real.sqrt ((∑ j : Fin Q, centerVec M j ^ 2) / ((Q : ℝ) - 1))

theorem unbiasedSampleStdDev_def (M : Fin Q → ℝ) :
    unbiasedSampleStdDev M =
      Real.sqrt ((∑ j : Fin Q, centerVec M j ^ 2) / ((Q : ℝ) - 1)) := rfl

/-- When `M` has zero sample mean and `1 < Q`, `√(Q - 1) * unbiasedSampleStdDev M = ‖M‖₂`. -/
theorem sqrt_sub_one_mul_unbiasedSampleStdDev {M : Fin Q → ℝ} (hM : sampleMean M = 0)
    (hQ : 1 < Q) :
    Real.sqrt ((Q : ℝ) - 1) * unbiasedSampleStdDev M = ‖WithLp.toLp 2 M‖ := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (1 : ℝ) < Q := Nat.one_lt_cast.mpr hQ
    linarith
  have hsum : (∑ j : Fin Q, centerVec M j ^ 2) = ‖WithLp.toLp 2 M‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [centerVec_def, hM, sub_zero, Real.norm_eq_abs, sq_abs]
  rw [unbiasedSampleStdDev_def, hsum, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hQ1)]

/-- Every eigenvalue of `sampleCovMatrix X = (Q - 1)⁻¹ • (X * Xᵀ)` is strictly positive when
`1 < Q` and `X * Xᵀ` is invertible. -/
theorem pca_ir_eigenvalue_pos {X : Matrix (Fin n) (Fin Q) ℝ} (hQ : 1 < Q)
    (hUnit : IsUnit (X * Xᵀ).det) (i : Fin n) :
    0 < (isHermitian_sampleCovMatrix X).eigenvalues i := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (1 : ℝ) < Q := Nat.one_lt_cast.mpr hQ
    linarith
  let hHerm := isHermitian_sampleCovMatrix X
  let p : EuclideanSpace ℝ (Fin n) := hHerm.eigenvectorBasis i
  have hp_norm : ‖p‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
  have hp_ne : (⇑p : Fin n → ℝ) ≠ 0 := by
    intro h0
    have hp0 : p = 0 := by
      ext k
      exact congrFun h0 k
    rw [hp0, norm_zero] at hp_norm
    exact zero_ne_one hp_norm
  have heig : sampleCovMatrix X *ᵥ ⇑p = (hHerm.eigenvalues i) • ⇑p :=
    hHerm.mulVec_eigenvectorBasis i
  have hinj : Function.Injective Xᵀ.mulVec := by
    have hG : IsUnit (gramMatrix Xᵀ).det := by simpa [gramMatrix_def] using hUnit
    exact (isUnit_det_gramMatrix_iff_injective Xᵀ).mp hG
  have hXp_ne : Xᵀ *ᵥ ⇑p ≠ 0 := fun h0 ↦ hp_ne (hinj (h0.trans (Matrix.mulVec_zero Xᵀ).symm))
  have hquad_pos : 0 < (⇑p : Fin n → ℝ) ⬝ᵥ ((X * Xᵀ) *ᵥ ⇑p) := by
    have hG_eq : (⇑p : Fin n → ℝ) ⬝ᵥ ((X * Xᵀ) *ᵥ ⇑p) =
        ∑ j : Fin Q, (Xᵀ *ᵥ ⇑p) j ^ 2 := by
      simpa [gramMatrix_def] using dotProduct_gramMatrix_mulVec Xᵀ ⇑p
    rw [hG_eq]
    refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hXp_ne
    exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hquad_eig : (⇑p : Fin n → ℝ) ⬝ᵥ (sampleCovMatrix X *ᵥ ⇑p) = hHerm.eigenvalues i := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hpp : (⇑p : Fin n → ℝ) ⬝ᵥ ⇑p = 1 := by
      have hsq : ‖p‖ ^ 2 = (⇑p : Fin n → ℝ) ⬝ᵥ ⇑p := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq, Real.norm_eq_abs]
      rw [← hsq, hp_norm, one_pow]
    rw [hpp, mul_one]
  have hcov_quad : (⇑p : Fin n → ℝ) ⬝ᵥ (sampleCovMatrix X *ᵥ ⇑p) =
      ((Q : ℝ) - 1)⁻¹ * ((⇑p : Fin n → ℝ) ⬝ᵥ ((X * Xᵀ) *ᵥ ⇑p)) := by
    rw [sampleCovMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← hquad_eig, hcov_quad]
  exact mul_pos (inv_pos.mpr hQ1) hquad_pos

end Helpers

/-! ### 2. Theorem 1: Sample Correlation of Principal Components -/

section TheoremOne

variable {n Q : ℕ}

/-- **Theorem 1**: Let $X \in \mathbb{R}^{n \times Q}$ ($1 < Q$) be
row-mean-centered with $X X^{\mathsf{T}}$ invertible, and let $M \in \mathbb{R}^Q$ be
mean-centered with unbiased sample standard deviation $s_M > 0$. For any unit eigenvector $p_i$
of $\Sigma_X = \frac{1}{Q - 1} X X^{\mathsf{T}}$ with eigenvalue $\lambda_i$,
$$r(p_i^{\mathsf{T}} X, M) = \alpha \sqrt{\lambda_i} \langle v^*, p_i \rangle,$$
where $v = (X X^{\mathsf{T}})^{-1} X M$, $v^* = v / \|v\|_2$, and $\alpha = \|v\|_2 / s_M$. -/
theorem pca_ir_correlation_eq {X : Matrix (Fin n) (Fin Q) ℝ}
    (hMeanX : ∀ k : Fin n, sampleMean (X k) = 0) (hUnit : IsUnit (X * Xᵀ).det)
    {M : Fin Q → ℝ} (hMeanM : sampleMean M = 0) (hQ : 1 < Q)
    (hsM : 0 < unbiasedSampleStdDev M)
    {p : EuclideanSpace ℝ (Fin n)} (hp_norm : ‖p‖ = 1) {lam : ℝ}
    (hp_eig : sampleCovMatrix X *ᵥ ⇑p = lam • ⇑p) :
    empiricalCorrelation (Xᵀ *ᵥ ⇑p) M =
      (‖WithLp.toLp 2 (regressionVec X M)‖ / unbiasedSampleStdDev M) *
        Real.sqrt lam * ⟪firstIRVec X M, p⟫ := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (1 : ℝ) < Q := Nat.one_lt_cast.mpr hQ
    linarith
  have hpp : (⇑p : Fin n → ℝ) ⬝ᵥ ⇑p = 1 := by
    have hsq : ‖p‖ ^ 2 = (⇑p : Fin n → ℝ) ⬝ᵥ ⇑p := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq, Real.norm_eq_abs]
    rw [← hsq, hp_norm, one_pow]
  have hXXp : (X * Xᵀ) *ᵥ ⇑p = (((Q : ℝ) - 1) * lam) • ⇑p := by
    have h1 : sampleCovMatrix X *ᵥ ⇑p = ((Q : ℝ) - 1)⁻¹ • ((X * Xᵀ) *ᵥ ⇑p) := by
      rw [sampleCovMatrix_def, Matrix.smul_mulVec]
    rw [h1] at hp_eig
    have h2 := congrArg (fun w : Fin n → ℝ ↦ ((Q : ℝ) - 1) • w) hp_eig
    dsimp only at h2
    rw [smul_smul, mul_inv_cancel₀ hQ1.ne', one_smul, smul_smul] at h2
    exact h2
  have hlam_nonneg : 0 ≤ lam := by
    have hquad : 0 ≤ (⇑p : Fin n → ℝ) ⬝ᵥ ((X * Xᵀ) *ᵥ ⇑p) := by
      simpa [gramMatrix_def] using dotProduct_gramMatrix_mulVec_nonneg Xᵀ ⇑p
    rw [hXXp, dotProduct_smul, hpp, smul_eq_mul, mul_one] at hquad
    exact nonneg_of_mul_nonneg_right hquad hQ1
  -- Denominator factor: `‖Xᵀ *ᵥ p‖ = √(Q - 1) * √lam`
  have hXp_norm_sq : ‖WithLp.toLp 2 (Xᵀ *ᵥ ⇑p)‖ ^ 2 = ((Q : ℝ) - 1) * lam := by
    calc ‖WithLp.toLp 2 (Xᵀ *ᵥ ⇑p)‖ ^ 2
        = ∑ j : Fin Q, (Xᵀ *ᵥ ⇑p) j ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs]
      _ = (⇑p : Fin n → ℝ) ⬝ᵥ ((X * Xᵀ) *ᵥ ⇑p) := by
            simpa [gramMatrix_def] using (dotProduct_gramMatrix_mulVec Xᵀ ⇑p).symm
      _ = ((Q : ℝ) - 1) * lam := by
            rw [hXXp, dotProduct_smul, hpp, smul_eq_mul, mul_one]
  have hXp_norm : ‖WithLp.toLp 2 (Xᵀ *ᵥ ⇑p)‖ =
      Real.sqrt ((Q : ℝ) - 1) * Real.sqrt lam := by
    rw [← Real.sqrt_sq (norm_nonneg _), hXp_norm_sq, Real.sqrt_mul hQ1.le]
  -- Numerator factor: `⟪Xᵀ *ᵥ p, M⟫ = (Q - 1) * lam * ⟪v, p⟫`
  have hnum : ⟪WithLp.toLp 2 (Xᵀ *ᵥ ⇑p), WithLp.toLp 2 M⟫ =
      ((Q : ℝ) - 1) * lam * ⟪WithLp.toLp 2 (regressionVec X M), p⟫ := by
    have hnorm_eq : (X * Xᵀ) *ᵥ regressionVec X M = X *ᵥ M :=
      mul_transpose_mulVec_regressionVec hUnit M
    have hinner_v : ⟪WithLp.toLp 2 (regressionVec X M), p⟫ =
        (⇑p : Fin n → ℝ) ⬝ᵥ regressionVec X M := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [hinner_v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    calc M ⬝ᵥ (Xᵀ *ᵥ ⇑p)
        = (Xᵀ *ᵥ ⇑p) ⬝ᵥ M := dotProduct_comm _ _
      _ = ((⇑p : Fin n → ℝ) ᵥ* X) ⬝ᵥ M := by rw [Matrix.mulVec_transpose]
      _ = (⇑p : Fin n → ℝ) ⬝ᵥ (X *ᵥ M) := by rw [← Matrix.dotProduct_mulVec]
      _ = (⇑p : Fin n → ℝ) ⬝ᵥ ((X * Xᵀ) *ᵥ regressionVec X M) := by rw [hnorm_eq]
      _ = (((⇑p : Fin n → ℝ) ᵥ* (X * Xᵀ)) ⬝ᵥ regressionVec X M) := by
          rw [Matrix.dotProduct_mulVec]
      _ = (((X * Xᵀ)ᵀ *ᵥ ⇑p) ⬝ᵥ regressionVec X M) := by rw [← Matrix.mulVec_transpose]
      _ = (((X * Xᵀ) *ᵥ ⇑p) ⬝ᵥ regressionVec X M) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (((Q : ℝ) - 1) * lam) * ((⇑p : Fin n → ℝ) ⬝ᵥ regressionVec X M) := by
          rw [hXXp, smul_dotProduct, smul_eq_mul]
  -- Combine numerator and denominator
  have hM_norm : ‖WithLp.toLp 2 M‖ = Real.sqrt ((Q : ℝ) - 1) * unbiasedSampleStdDev M :=
    (sqrt_sub_one_mul_unbiasedSampleStdDev hMeanM hQ).symm
  have hv_scale : ⟪WithLp.toLp 2 (regressionVec X M), p⟫ =
      ‖WithLp.toLp 2 (regressionVec X M)‖ * ⟪firstIRVec X M, p⟫ := by
    conv_lhs => rw [← norm_smul_firstIRVec X M]
    rw [inner_smul_left, RCLike.conj_to_real]
  rw [empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM ⇑p, hnum, hXp_norm, hM_norm, hv_scale]
  by_cases hlam0 : lam = 0
  · simp [hlam0]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
    have hsqrt_Q1 : Real.sqrt ((Q : ℝ) - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hQ1
    have hsqrt_lam : Real.sqrt lam ≠ 0 := Real.sqrt_ne_zero'.mpr hlam_pos
    field_simp [hsqrt_Q1, hsqrt_lam, hsM.ne']
    rw [Real.sq_sqrt hQ1.le, Real.sq_sqrt hlam_pos.le]
    ring

/-- **Spectral-basis instantiation of Theorem 1**: for every index `i : Fin n`, the `i`-th
eigenvector `pᵢ = (isHermitian_sampleCovMatrix X).eigenvectorBasis i` of `sampleCovMatrix X`
satisfies $r(p_i^{\mathsf{T}} X, M) = \alpha \sqrt{\lambda_i} \langle v^*, p_i \rangle$. -/
theorem pca_ir_correlation_eigenvectorBasis {X : Matrix (Fin n) (Fin Q) ℝ}
    (hMeanX : ∀ k : Fin n, sampleMean (X k) = 0) (hUnit : IsUnit (X * Xᵀ).det)
    {M : Fin Q → ℝ} (hMeanM : sampleMean M = 0) (hQ : 1 < Q)
    (hsM : 0 < unbiasedSampleStdDev M) (i : Fin n) :
    let hHerm := isHermitian_sampleCovMatrix X
    let p := hHerm.eigenvectorBasis i
    let lam := hHerm.eigenvalues i
    empiricalCorrelation (Xᵀ *ᵥ ⇑p) M =
      (‖WithLp.toLp 2 (regressionVec X M)‖ / unbiasedSampleStdDev M) *
        Real.sqrt lam * ⟪firstIRVec X M, p⟫ := by
  dsimp only
  exact pca_ir_correlation_eq hMeanX hUnit hMeanM hQ hsM
    ((isHermitian_sampleCovMatrix X).eigenvectorBasis.orthonormal.1 i)
    ((isHermitian_sampleCovMatrix X).mulVec_eigenvectorBasis i)

end TheoremOne

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete 2-neuron, 3-trial witness verifying Theorem 1 on an explicit principal component
`p = e₀` of `sampleCovMatrix X = diag(1, 3)`. -/
theorem spectral_pca_fin_two_three_witness :
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![-1, 0, 1], ![-1, 2, -1]]
    let M : Fin 3 → ℝ := ![-2, 1, 1]
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    empiricalCorrelation (Xᵀ *ᵥ ⇑p) M =
      (‖WithLp.toLp 2 (regressionVec X M)‖ / unbiasedSampleStdDev M) *
        Real.sqrt 1 * ⟪firstIRVec X M, p⟫ := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![-1, 0, 1], ![-1, 2, -1]]
  set M : Fin 3 → ℝ := ![-2, 1, 1]
  set p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hMeanX : ∀ k : Fin 2, sampleMean (X k) = 0 := by
    intro k
    fin_cases k
    · rw [sampleMean_def]; simp [X, Fin.sum_univ_three]
    · rw [sampleMean_def]; simp [X, Fin.sum_univ_three]; norm_num
  have hMeanM : sampleMean M = 0 := by
    rw [sampleMean_def]; simp [M, Fin.sum_univ_three]; norm_num
  have hXX : X * Xᵀ = Matrix.of ![![2, 0], ![0, 6]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hUnit : IsUnit (X * Xᵀ).det := by
    rw [hXX, Matrix.det_fin_two_of]; norm_num
  have hsM : 0 < unbiasedSampleStdDev M := by
    rw [unbiasedSampleStdDev_def, centerVec_def]
    refine Real.sqrt_pos.mpr ?_
    simp [M, Fin.sum_univ_three]
    norm_num
  have hp_norm : ‖p‖ = 1 := by simp [p]
  have hp_eig : sampleCovMatrix X *ᵥ ⇑p = (1 : ℝ) • ⇑p := by
    rw [sampleCovMatrix_def, hXX]
    ext i; fin_cases i <;>
      simp [p, Matrix.mulVec, dotProduct]; norm_num
  exact pca_ir_correlation_eq hMeanX hUnit hMeanM (by decide) hsM hp_norm hp_eig

end Witness

end Papers.arxiv_2407_02450
