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

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# Sample Correlation Maximization, LMMSE Regression, and First IR Vector

Formalization of Section 2.1 (`\subsection{A measure of $M$-relevance}`), the linear dimension
reduction objectives of Section 2.3 (IR, PCA, CCA, PLS), and the LMMSE / sample-correlation
equivalence of Appendix A from Merkley, Nam, Hong, and Grover
(`arXiv:2407.02450v1`).

## Main declarations

- `Papers.arxiv_2407_02450.centerRows`, `Papers.arxiv_2407_02450.sampleCovMatrix`,
  `Papers.arxiv_2407_02450.regressionVec`, `Papers.arxiv_2407_02450.firstIRVec`:
  row-wise mean-centering of neural population data $X \in \mathbb{R}^{n \times Q}$, unbiased
  sample covariance $\Sigma_X = \frac{1}{Q - 1} X X^{\mathsf{T}}$, ordinary least-squares
  regression vector $v = (X X^{\mathsf{T}})^{-1} X M$, and unit-normalized first Iterative
  Regression vector $v^* = v / \|v\|_2$.
- `Papers.arxiv_2407_02450.regressionVec_isMinOn_empiricalLMMSE`,
  `Papers.arxiv_2407_02450.isMinOn_empiricalLMMSE_iff_eq_regressionVec`:
  equivalence between $v = (X X^{\mathsf{T}})^{-1} X M$ and empirical linear minimum mean square
  error (LMMSE) estimation.
- `Papers.arxiv_2407_02450.populationLMMSE_quad_expansion`,
  `Papers.arxiv_2407_02450.populationLMMSE_isMin`:
  population-covariance quadratic LMMSE optimality of $v = \Sigma_X^{-1} \Sigma_{XM}$.
- `Papers.arxiv_2407_02450.empiricalCorrelation_proj_le_regressionVec`,
  `Papers.arxiv_2407_02450.empiricalCorrelation_proj_eq_regressionVec_iff`:
  global maximization of sample correlation $r(u^{\mathsf{T}} X, M)$ by the regression vector $v$
  (and positive scalar multiples thereof, including $v^*$).
- `Papers.arxiv_2407_02450.irObjective`, `Papers.arxiv_2407_02450.pcaObjective`,
  `Papers.arxiv_2407_02450.ccaObjective`, `Papers.arxiv_2407_02450.plsObjective`,
  `Papers.arxiv_2407_02450.ccaObjective_pos_eq_irObjective`:
  formal objectives of IR, PCA, CCA, and PLS and equivalence of 1D CCA with IR.

## Source correspondence

- Section 2.1: `regressionVec`, `firstIRVec`,
  `empiricalCorrelation_proj_le_regressionVec`.
- Section 2.3: `irObjective`, `pcaObjective`, `ccaObjective`, `plsObjective`,
  `ccaObjective_pos_eq_irObjective`.
- Appendix A: `regressionVec_isMinOn_empiricalLMMSE`,
  `isMinOn_empiricalLMMSE_iff_eq_regressionVec`, `populationLMMSE_isMin`,
  `empiricalCorrelation_proj_eq_regressionVec_iff`.

## Formalization Notes

None in this module (in Appendix A eq. (11), the change of variables $c = X^{\mathsf{T}} u$ attains
$c = M$ when $M \in \mathrm{range}(X^{\mathsf{T}})$ and attains the orthogonal projection
$X^{\mathsf{T}} v$ of $M$ onto $\mathrm{range}(X^{\mathsf{T}})$ in general; both yield the
same global maximizer $v = (X X^{\mathsf{T}})^{-1} X M$).
-/

@[expose] public section

open Matrix ProbabilityTheory RealInnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2407_02450

/-! ### 1. Mean-Centering, Sample Covariance, and Regression Vectors -/

section Defs

variable {n Q : ℕ}

/-- Row-wise mean-centering of a neural population recording matrix `X : Matrix (Fin n) (Fin Q) ℝ`
across the `Q` experimental trials. -/
noncomputable def centerRows (X : Matrix (Fin n) (Fin Q) ℝ) : Matrix (Fin n) (Fin Q) ℝ :=
  Matrix.of fun i ↦ centerVec (X i)

theorem centerRows_def (X : Matrix (Fin n) (Fin Q) ℝ) :
    centerRows X = Matrix.of fun i ↦ centerVec (X i) := rfl

@[simp, grind =]
theorem centerRows_apply (X : Matrix (Fin n) (Fin Q) ℝ) (i : Fin n) (j : Fin Q) :
    centerRows X i j = X i j - sampleMean (X i) := rfl

/-- Each row of `centerRows X` has zero sample mean. -/
theorem sampleMean_centerRows_row (X : Matrix (Fin n) (Fin Q) ℝ) (i : Fin n) :
    sampleMean (centerRows X i) = 0 :=
  sampleMean_centerVec (X i)

/-- Unbiased sample covariance matrix $\Sigma_X = \frac{1}{Q - 1} X X^{\mathsf{T}}$ of a
mean-centered data matrix `X : Matrix (Fin n) (Fin Q) ℝ`. -/
noncomputable def sampleCovMatrix (X : Matrix (Fin n) (Fin Q) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((Q : ℝ) - 1)⁻¹ • (X * Xᵀ)

theorem sampleCovMatrix_def (X : Matrix (Fin n) (Fin Q) ℝ) :
    sampleCovMatrix X = ((Q : ℝ) - 1)⁻¹ • (X * Xᵀ) := rfl

/-- The unbiased sample covariance matrix `sampleCovMatrix X` is symmetric (`IsHermitian`). -/
theorem isHermitian_sampleCovMatrix (X : Matrix (Fin n) (Fin Q) ℝ) :
    (sampleCovMatrix X).IsHermitian := by
  ext i j
  simp [sampleCovMatrix_def, Matrix.mul_apply, mul_comm]

/-- Ordinary least-squares regression vector $v = (X X^{\mathsf{T}})^{-1} X M$ for neural activity
matrix `X : Matrix (Fin n) (Fin Q) ℝ` and scalar message vector `M : Fin Q → ℝ`. -/
noncomputable def regressionVec (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) : Fin n → ℝ :=
  multipleOlsEstimate Xᵀ M

theorem regressionVec_def (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    regressionVec X M = (X * Xᵀ)⁻¹ *ᵥ (X *ᵥ M) := by
  simp [regressionVec, multipleOlsEstimate_def, gramMatrix_def]

/-- Unit-normalized first Iterative Regression (IR) basis vector $v_1^* = v / \|v\|_2$ in
`EuclideanSpace ℝ (Fin n)` (totalized to `0` when `v = 0`). -/
noncomputable def firstIRVec (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let v := WithLp.toLp 2 (regressionVec X M)
  ‖v‖⁻¹ • v

theorem firstIRVec_def (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    firstIRVec X M =
      let v := WithLp.toLp 2 (regressionVec X M)
      ‖v‖⁻¹ • v := rfl

/-- When `regressionVec X M ≠ 0`, `firstIRVec X M` has unit Euclidean norm. -/
theorem norm_firstIRVec {X : Matrix (Fin n) (Fin Q) ℝ} {M : Fin Q → ℝ}
    (hv : regressionVec X M ≠ 0) :
    ‖firstIRVec X M‖ = 1 := by
  have hv' : (WithLp.toLp 2 (regressionVec X M) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h
    apply hv
    ext i
    exact congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
  rw [firstIRVec_def]
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]

/-- Scaling relation `‖v‖₂ • v₁* = v` between `firstIRVec` and `regressionVec`. -/
theorem norm_smul_firstIRVec (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) :
    ‖WithLp.toLp 2 (regressionVec X M)‖ • firstIRVec X M =
      WithLp.toLp 2 (regressionVec X M) := by
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (regressionVec X M)
  by_cases hv : v = 0
  · simp [firstIRVec_def, v, hv]
  · rw [firstIRVec_def]
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

end Defs

/-! ### 2. LMMSE Optimality (Empirical and Population Forms) -/

section LMMSE

variable {n Q : ℕ}

/-- Empirical mean-square prediction error $\frac{1}{Q} \sum_{j=1}^Q ((u^{\mathsf{T}} X)_j - M_j)^2$
of a linear projection `u : Fin n → ℝ`. -/
noncomputable def empiricalLMMSE (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  olsObjective Xᵀ M u / (Q : ℝ)

theorem empiricalLMMSE_def (X : Matrix (Fin n) (Fin Q) ℝ) (M : Fin Q → ℝ) (u : Fin n → ℝ) :
    empiricalLMMSE X M u = (∑ j : Fin Q, (M j - (Xᵀ *ᵥ u) j) ^ 2) / (Q : ℝ) := rfl

/-- Normal equations $(X X^{\mathsf{T}}) v = X M$ satisfied by `regressionVec X M` when
`X * Xᵀ` is invertible. -/
theorem mul_transpose_mulVec_regressionVec {X : Matrix (Fin n) (Fin Q) ℝ}
    (hX : IsUnit (X * Xᵀ).det) (M : Fin Q → ℝ) :
    (X * Xᵀ) *ᵥ regressionVec X M = X *ᵥ M := by
  have hG : IsUnit (gramMatrix Xᵀ).det := by simpa [gramMatrix_def] using hX
  simpa [regressionVec, gramMatrix_def] using gramMatrix_mulVec_multipleOlsEstimate hG M

/-- **Empirical LMMSE optimality** (Appendix A, eq. (8)): `regressionVec X M` globally minimizes
the empirical mean-square prediction error over all `u : Fin n → ℝ`. -/
theorem regressionVec_isMinOn_empiricalLMMSE {X : Matrix (Fin n) (Fin Q) ℝ}
    (hX : IsUnit (X * Xᵀ).det) (M : Fin Q → ℝ) :
    IsMinOn (empiricalLMMSE X M) Set.univ (regressionVec X M) := by
  intro u _
  have hG : IsUnit (gramMatrix Xᵀ).det := by simpa [gramMatrix_def] using hX
  exact div_le_div_of_nonneg_right (olsObjective_multipleOlsEstimate_le hG M u) (Nat.cast_nonneg Q)

/-- **Strict uniqueness of the LMMSE vector** when `0 < Q` and `X * Xᵀ` is invertible. -/
theorem isMinOn_empiricalLMMSE_iff_eq_regressionVec (hQ : 0 < Q) {X : Matrix (Fin n) (Fin Q) ℝ}
    (hX : IsUnit (X * Xᵀ).det) (M : Fin Q → ℝ) (u : Fin n → ℝ) :
    IsMinOn (empiricalLMMSE X M) Set.univ u ↔ u = regressionVec X M := by
  have hG : IsUnit (gramMatrix Xᵀ).det := by simpa [gramMatrix_def] using hX
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [regressionVec, ← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hG M u]
  constructor
  · intro hmin w hw
    exact (div_le_div_iff_of_pos_right hQpos).mp (hmin hw)
  · intro hmin w hw
    exact div_le_div_of_nonneg_right (hmin hw) hQpos.le

/-- **Population LMMSE quadratic expansion** (Appendix A, eq. (8)): for any symmetric covariance
matrix `SigmaX`, cross-covariance `SigmaXM`, message variance `sigmaMSq`, and solution
`v = SigmaX⁻¹ *ᵥ SigmaXM` of `SigmaX *ᵥ v = SigmaXM`, the expected squared error decomposes
cleanly around `v`. -/
theorem populationLMMSE_quad_expansion {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : SigmaX.IsSymm) {SigmaXM : Fin n → ℝ} {v : Fin n → ℝ}
    (hv : SigmaX *ᵥ v = SigmaXM) (sigmaMSq : ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (SigmaX *ᵥ u) - 2 * (u ⬝ᵥ SigmaXM) + sigmaMSq =
      (v ⬝ᵥ (SigmaX *ᵥ v) - 2 * (v ⬝ᵥ SigmaXM) + sigmaMSq) +
        (u - v) ⬝ᵥ (SigmaX *ᵥ (u - v)) := by
  have hcross : (u - v) ⬝ᵥ (SigmaX *ᵥ v) = v ⬝ᵥ (SigmaX *ᵥ (u - v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq]
    exact dotProduct_comm _ _
  have hquad : (u - v) ⬝ᵥ (SigmaX *ᵥ (u - v)) =
      u ⬝ᵥ (SigmaX *ᵥ u) - v ⬝ᵥ (SigmaX *ᵥ v) - 2 * ((u - v) ⬝ᵥ (SigmaX *ᵥ v)) := by
    have h1 : (u - v) ⬝ᵥ (SigmaX *ᵥ (u - v)) =
        u ⬝ᵥ (SigmaX *ᵥ u) - v ⬝ᵥ (SigmaX *ᵥ u) - (u ⬝ᵥ (SigmaX *ᵥ v) - v ⬝ᵥ (SigmaX *ᵥ v)) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have h2 : (u - v) ⬝ᵥ (SigmaX *ᵥ v) = u ⬝ᵥ (SigmaX *ᵥ v) - v ⬝ᵥ (SigmaX *ᵥ v) :=
      sub_dotProduct u v (SigmaX *ᵥ v)
    have h3 : v ⬝ᵥ (SigmaX *ᵥ (u - v)) = v ⬝ᵥ (SigmaX *ᵥ u) - v ⬝ᵥ (SigmaX *ᵥ v) := by
      rw [Matrix.mulVec_sub, dotProduct_sub]
    linarith [hcross, h1, h2, h3]
  rw [hquad, hv, sub_dotProduct]
  ring

/-- **Population LMMSE global optimality**: when `SigmaX` is positive definite (`SigmaX.PosDef`),
`v = SigmaX⁻¹ *ᵥ SigmaXM` uniquely minimizes
`u ↦ u ⬝ᵥ (SigmaX *ᵥ u) - 2 * (u ⬝ᵥ SigmaXM) + sigmaMSq`. -/
theorem populationLMMSE_isMin {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosDef)
    (SigmaXM : Fin n → ℝ) (sigmaMSq : ℝ) :
    IsMinOn (fun u : Fin n → ℝ ↦ u ⬝ᵥ (SigmaX *ᵥ u) - 2 * (u ⬝ᵥ SigmaXM) + sigmaMSq)
      Set.univ (SigmaX⁻¹ *ᵥ SigmaXM) := by
  intro u _
  change (SigmaX⁻¹ *ᵥ SigmaXM) ⬝ᵥ (SigmaX *ᵥ (SigmaX⁻¹ *ᵥ SigmaXM)) -
      2 * ((SigmaX⁻¹ *ᵥ SigmaXM) ⬝ᵥ SigmaXM) + sigmaMSq ≤
    u ⬝ᵥ (SigmaX *ᵥ u) - 2 * (u ⬝ᵥ SigmaXM) + sigmaMSq
  have hv : SigmaX *ᵥ (SigmaX⁻¹ *ᵥ SigmaXM) = SigmaXM := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'), Matrix.one_mulVec]
  have hSymm : SigmaX.IsSymm := hSigma.isHermitian
  rw [populationLMMSE_quad_expansion hSymm hv sigmaMSq u]
  have hnonneg : 0 ≤ (u - SigmaX⁻¹ *ᵥ SigmaXM) ⬝ᵥ (SigmaX *ᵥ (u - SigmaX⁻¹ *ᵥ SigmaXM)) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSigma.posSemidef).2
      (u - SigmaX⁻¹ *ᵥ SigmaXM)
  exact le_add_of_nonneg_right hnonneg

end LMMSE

/-! ### 3. Sample Correlation Maximization Equivalence -/

section CorrelationMaximization

variable {n Q : ℕ}

/-- Any linear combination `Xᵀ *ᵥ u` of row-centered data has zero sample mean. -/
theorem sampleMean_transpose_mulVec_eq_zero {X : Matrix (Fin n) (Fin Q) ℝ}
    (hX : ∀ i : Fin n, sampleMean (X i) = 0) (u : Fin n → ℝ) :
    sampleMean (Xᵀ *ᵥ u) = 0 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · rw [sampleMean_def]
    simp
  · have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    have hcard : (Fintype.card (Fin Q) : ℝ) ≠ 0 := by
      rw [Fintype.card_fin]
      exact hQpos.ne'
    rw [sampleMean_def, div_eq_zero_iff]
    left
    have hsum : (∑ j : Fin Q, (Xᵀ *ᵥ u) j) = ∑ i : Fin n, u i * ∑ j : Fin Q, X i j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hX i
    rw [sampleMean_def, div_eq_zero_iff] at hi
    rcases hi with h0 | hc
    · rw [h0, mul_zero]
    · exact absurd hc hcard

/-- Exact Euclidean inner-product formula for `empiricalCorrelation (Xᵀ *ᵥ u) M` when `X` has
zero row means and `M` has zero sample mean (Appendix A, eq. (10)). -/
theorem empiricalCorrelation_transpose_mulVec_eq {X : Matrix (Fin n) (Fin Q) ℝ}
    (hX : ∀ i : Fin n, sampleMean (X i) = 0) {M : Fin Q → ℝ} (hM : sampleMean M = 0)
    (u : Fin n → ℝ) :
    empiricalCorrelation (Xᵀ *ᵥ u) M =
      ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 M⟫ /
        (‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ * ‖WithLp.toLp 2 M‖) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have hM0 : (WithLp.toLp 2 M : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    simp [hM0]
  · have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    have hXu_mean : sampleMean (Xᵀ *ᵥ u) = 0 := sampleMean_transpose_mulVec_eq_zero hX u
    have hcov : sampleCovariance (Xᵀ *ᵥ u) M =
        ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 M⟫ / (Q : ℝ) := by
      rw [sampleCovariance_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [hXu_mean, hM, sub_zero, star_trivial, dotProduct, Fintype.card_fin]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hvar_u : sampleVariance (Xᵀ *ᵥ u) = ‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ ^ 2 / (Q : ℝ) := by
      rw [sampleVariance_def, sampleCentralMoment_def, EuclideanSpace.norm_sq_eq]
      simp only [hXu_mean, sub_zero, Real.norm_eq_abs, sq_abs, Fintype.card_fin]
    have hvar_M : sampleVariance M = ‖WithLp.toLp 2 M‖ ^ 2 / (Q : ℝ) := by
      rw [sampleVariance_def, sampleCentralMoment_def, EuclideanSpace.norm_sq_eq]
      simp only [hM, sub_zero, Real.norm_eq_abs, sq_abs, Fintype.card_fin]
    have hstd_u : sampleStdDev (Xᵀ *ᵥ u) = ‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ / Real.sqrt Q := by
      rw [sampleStdDev_def, hvar_u, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hstd_M : sampleStdDev M = ‖WithLp.toLp 2 M‖ / Real.sqrt Q := by
      rw [sampleStdDev_def, hvar_M, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [empiricalCorrelation_def, hcov, hstd_u, hstd_M, div_mul_div_comm,
      Real.mul_self_sqrt hQpos.le, div_div_div_cancel_right₀ hQpos.ne']

/-- Orthogonal-projection inner-product identity: for `v = regressionVec X M`,
`⟪Xᵀ *ᵥ u, M⟫ = ⟪Xᵀ *ᵥ u, Xᵀ *ᵥ v⟫` for every `u : Fin n → ℝ`. -/
theorem inner_transpose_mulVec_eq_inner_regressionVec {X : Matrix (Fin n) (Fin Q) ℝ}
    (hX : IsUnit (X * Xᵀ).det) (M : Fin Q → ℝ) (u : Fin n → ℝ) :
    ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 M⟫ =
      ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)⟫ := by
  have hnorm : (X * Xᵀ) *ᵥ regressionVec X M = X *ᵥ M := mul_transpose_mulVec_regressionVec hX M
  have hvec : X *ᵥ (Xᵀ *ᵥ regressionVec X M) = X *ᵥ M := by
    rwa [Matrix.mulVec_mulVec]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  calc M ⬝ᵥ (Xᵀ *ᵥ u)
      = (Xᵀ *ᵥ u) ⬝ᵥ M := dotProduct_comm _ _
    _ = (u ᵥ* X) ⬝ᵥ M := by rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (X *ᵥ M) := by rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ regressionVec X M)) := by rw [hvec]
    _ = (u ᵥ* X) ⬝ᵥ (Xᵀ *ᵥ regressionVec X M) := by rw [Matrix.dotProduct_mulVec]
    _ = (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ regressionVec X M) := by rw [← Matrix.mulVec_transpose]
    _ = (Xᵀ *ᵥ regressionVec X M) ⬝ᵥ (Xᵀ *ᵥ u) := dotProduct_comm _ _

/-- Closed-form sample correlation achieved by the regression vector `v = regressionVec X M`:
$r(v^{\mathsf{T}} X, M) = \|X^{\mathsf{T}} v\|_2 / \|M\|_2$ when `Xᵀ *ᵥ v ≠ 0`. -/
theorem empiricalCorrelation_regressionVec_eq {X : Matrix (Fin n) (Fin Q) ℝ}
    (hMeanX : ∀ i : Fin n, sampleMean (X i) = 0) (hUnit : IsUnit (X * Xᵀ).det)
    {M : Fin Q → ℝ} (hMeanM : sampleMean M = 0)
    (hv : Xᵀ *ᵥ regressionVec X M ≠ 0) :
    empiricalCorrelation (Xᵀ *ᵥ regressionVec X M) M =
      ‖WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)‖ / ‖WithLp.toLp 2 M‖ := by
  rw [empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM,
    inner_transpose_mulVec_eq_inner_regressionVec hUnit M (regressionVec X M),
    real_inner_self_eq_norm_sq, sq, mul_div_mul_left]
  intro hnorm
  apply hv
  ext j
  have h0 : (WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M) : EuclideanSpace ℝ (Fin Q)) = 0 :=
    norm_eq_zero.mp hnorm
  exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0

/-- **Sample correlation maximization by OLS regression** (Section 2.1 eq. (1) & Appendix A
eqs. (9)–(11)): for mean-centered `X` (with invertible `X * Xᵀ`) and mean-centered `M`, the
regression vector `v = (X * Xᵀ)⁻¹ *ᵥ (X *ᵥ M)` globally maximizes `u ↦ r(uᵀ X, M)` over
all `u : Fin n → ℝ`. -/
theorem empiricalCorrelation_proj_le_regressionVec {X : Matrix (Fin n) (Fin Q) ℝ}
    (hMeanX : ∀ i : Fin n, sampleMean (X i) = 0) (hUnit : IsUnit (X * Xᵀ).det)
    {M : Fin Q → ℝ} (hMeanM : sampleMean M = 0) (u : Fin n → ℝ) :
    empiricalCorrelation (Xᵀ *ᵥ u) M ≤
      empiricalCorrelation (Xᵀ *ᵥ regressionVec X M) M := by
  by_cases hv : Xᵀ *ᵥ regressionVec X M = 0
  · have hinner : ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 M⟫ = 0 := by
      rw [inner_transpose_mulVec_eq_inner_regressionVec hUnit M u, hv]
      simp
    rw [empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM u, hinner, zero_div,
      empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM (regressionVec X M), hv]
    simp
  · by_cases hu : Xᵀ *ᵥ u = 0
    · rw [empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM u, hu]
      simp only [WithLp.toLp_zero, inner_zero_left, norm_zero, zero_mul, div_zero]
      rw [empiricalCorrelation_regressionVec_eq hMeanX hUnit hMeanM hv]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hu_pos : 0 < ‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ := by
        rw [norm_pos_iff]
        intro h0
        apply hu
        ext j
        exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0
      have hv_pos : 0 < ‖WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)‖ := by
        rw [norm_pos_iff]
        intro h0
        apply hv
        ext j
        exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0
      have hM_pos : 0 < ‖WithLp.toLp 2 M‖ := by
        rw [norm_pos_iff]
        intro h0
        have hM0 : M = 0 := by
          ext j
          exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0
        apply hv
        simp [regressionVec_def, hM0]
      rw [empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM u,
        inner_transpose_mulVec_eq_inner_regressionVec hUnit M u,
        empiricalCorrelation_regressionVec_eq hMeanX hUnit hMeanM hv]
      have hcs : ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)⟫ ≤
          ‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ * ‖WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)‖ :=
        real_inner_le_norm _ _
      calc ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)⟫ /
            (‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ * ‖WithLp.toLp 2 M‖)
          ≤ (‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ * ‖WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)‖) /
              (‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ * ‖WithLp.toLp 2 M‖) :=
            div_le_div_of_nonneg_right hcs (mul_nonneg hu_pos.le hM_pos.le)
        _ = ‖WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)‖ / ‖WithLp.toLp 2 M‖ :=
            mul_div_mul_left _ _ hu_pos.ne'

private lemma eq_pos_smul_of_inner_eq_norm_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ⟪x, y⟫ = ‖x‖ * ‖y‖) : ∃ c : ℝ, 0 < c ∧ x = c • y := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_sq : ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_norm, abs_norm, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h]
    ring
  have hdiff : ‖y‖ • x = ‖x‖ • y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  refine ⟨‖x‖ / ‖y‖, div_pos hx_pos hy_pos, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← hdiff, smul_smul, inv_mul_cancel₀ hy_pos.ne', one_smul]

/-- Positive-ray equality characterization: when `X * Xᵀ` is invertible and `X *ᵥ M ≠ 0`,
a vector `u : Fin n → ℝ` achieves the maximum sample correlation `r(vᵀ X, M)` if and only if
`u = c • regressionVec X M` for some `c > 0`. -/
theorem empiricalCorrelation_proj_eq_regressionVec_iff {X : Matrix (Fin n) (Fin Q) ℝ}
    (hMeanX : ∀ i : Fin n, sampleMean (X i) = 0) (hUnit : IsUnit (X * Xᵀ).det)
    {M : Fin Q → ℝ} (hMeanM : sampleMean M = 0) (hXM : X *ᵥ M ≠ 0) (u : Fin n → ℝ) :
    empiricalCorrelation (Xᵀ *ᵥ u) M =
      empiricalCorrelation (Xᵀ *ᵥ regressionVec X M) M ↔
      ∃ c : ℝ, 0 < c ∧ u = c • regressionVec X M := by
  have hinj : Function.Injective Xᵀ.mulVec := by
    have hG : IsUnit (gramMatrix Xᵀ).det := by simpa [gramMatrix_def] using hUnit
    exact (isUnit_det_gramMatrix_iff_injective Xᵀ).mp hG
  have hv_ne : regressionVec X M ≠ 0 := by
    intro h0
    have h1 := mul_transpose_mulVec_regressionVec hUnit M
    rw [h0, Matrix.mulVec_zero] at h1
    exact hXM h1.symm
  have hXv_ne : Xᵀ *ᵥ regressionVec X M ≠ 0 := fun h0 ↦
    hv_ne (hinj (h0.trans (Matrix.mulVec_zero Xᵀ).symm))
  have hv_pos : 0 < ‖WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hXv_ne
    ext j
    exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0
  have hM_pos : 0 < ‖WithLp.toLp 2 M‖ := by
    rw [norm_pos_iff]
    intro h0
    have hM0 : M = 0 := by
      ext j
      exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0
    exact hXM (by simp [hM0])
  constructor
  · intro heq
    have hu_ne : Xᵀ *ᵥ u ≠ 0 := by
      intro hu0
      rw [empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM u, hu0,
        empiricalCorrelation_regressionVec_eq hMeanX hUnit hMeanM hXv_ne] at heq
      simp only [WithLp.toLp_zero, inner_zero_left, norm_zero, zero_mul, div_zero] at heq
      exact (div_pos hv_pos hM_pos).ne heq
    have hu_pos : 0 < ‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hu_ne
      ext j
      exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0
    rw [empiricalCorrelation_transpose_mulVec_eq hMeanX hMeanM u,
      inner_transpose_mulVec_eq_inner_regressionVec hUnit M u,
      empiricalCorrelation_regressionVec_eq hMeanX hUnit hMeanM hXv_ne,
      div_eq_div_iff (mul_ne_zero hu_pos.ne' hM_pos.ne') hM_pos.ne'] at heq
    have hcs_eq : ⟪WithLp.toLp 2 (Xᵀ *ᵥ u), WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)⟫ =
        ‖WithLp.toLp 2 (Xᵀ *ᵥ u)‖ * ‖WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M)‖ := by
      apply mul_right_cancel₀ hM_pos.ne'
      linarith
    obtain ⟨c, hc_pos, hc_eq⟩ := eq_pos_smul_of_inner_eq_norm_mul
      (x := (WithLp.toLp 2 (Xᵀ *ᵥ u) : EuclideanSpace ℝ (Fin Q)))
      (y := (WithLp.toLp 2 (Xᵀ *ᵥ regressionVec X M) : EuclideanSpace ℝ (Fin Q)))
      (by
        intro h0
        apply hu_ne
        ext j
        exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0)
      (by
        intro h0
        apply hXv_ne
        ext j
        exact congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) h0) hcs_eq
    refine ⟨c, hc_pos, hinj ?_⟩
    rw [Matrix.mulVec_smul]
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin Q) ↦ x j) hc_eq
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hj ⊢
    exact hj
  · rintro ⟨c, hc, rfl⟩
    rw [Matrix.mulVec_smul]
    exact empiricalCorrelation_const_mul_pos_left hc (Xᵀ *ᵥ regressionVec X M) M

end CorrelationMaximization

/-! ### 4. Comparison of Linear Dimension Reduction Objectives (Section 2.3) -/

section RelatedObjectives

variable {n : ℕ}

/-- Iterative Regression (IR) first-dimension objective (Section 2.3 eq. (3)):
$\frac{\Sigma_{MX} u}{\sqrt{\sigma_M^2}\sqrt{u^{\mathsf{T}} \Sigma_X u}}$. -/
noncomputable def irObjective (SigmaX : Matrix (Fin n) (Fin n) ℝ) (SigmaXM : Fin n → ℝ)
    (sigmaMSq : ℝ) (u : Fin n → ℝ) : ℝ :=
  (SigmaXM ⬝ᵥ u) / (Real.sqrt sigmaMSq * Real.sqrt (u ⬝ᵥ (SigmaX *ᵥ u)))

/-- Principal Component Analysis (PCA) first-dimension Rayleigh quotient objective
(Section 2.3 eq. (4)): $\frac{u^{\mathsf{T}} \Sigma_X u}{u^{\mathsf{T}} u}$. -/
noncomputable def pcaObjective (SigmaX : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  (u ⬝ᵥ (SigmaX *ᵥ u)) / (u ⬝ᵥ u)

/-- Canonical Correlation Analysis (CCA) objective for a scalar message (Section 2.3 eq. (5)):
$\frac{v \Sigma_{MX} u}{\sqrt{v^2 \sigma_M^2}\sqrt{u^{\mathsf{T}} \Sigma_X u}}$. -/
noncomputable def ccaObjective (SigmaX : Matrix (Fin n) (Fin n) ℝ) (SigmaXM : Fin n → ℝ)
    (sigmaMSq : ℝ) (v : ℝ) (u : Fin n → ℝ) : ℝ :=
  (v * (SigmaXM ⬝ᵥ u)) / (Real.sqrt (v ^ 2 * sigmaMSq) * Real.sqrt (u ⬝ᵥ (SigmaX *ᵥ u)))

/-- Partial Least Squares (PLS) covariance objective for a scalar message (Section 2.3 eq. (6)):
$\frac{v \Sigma_{MX} u}{\sqrt{v^2}\sqrt{u^{\mathsf{T}} u}}$. -/
noncomputable def plsObjective (SigmaXM : Fin n → ℝ) (v : ℝ) (u : Fin n → ℝ) : ℝ :=
  (v * (SigmaXM ⬝ᵥ u)) / (Real.sqrt (v ^ 2) * Real.sqrt (u ⬝ᵥ u))

/-- For a scalar message and any positive message weight `v > 0`, the CCA objective coincides
identically with the IR objective (Section 2.3). -/
theorem ccaObjective_pos_eq_irObjective (SigmaX : Matrix (Fin n) (Fin n) ℝ) (SigmaXM : Fin n → ℝ)
    (sigmaMSq : ℝ) {v : ℝ} (hv : 0 < v) (u : Fin n → ℝ) :
    ccaObjective SigmaX SigmaXM sigmaMSq v u = irObjective SigmaX SigmaXM sigmaMSq u := by
  rw [ccaObjective, irObjective, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le, mul_assoc,
    mul_div_mul_left _ _ hv.ne']

/-- For a scalar message and `v > 0`, the PLS objective is maximized over nonzero `u` by the
cross-covariance direction `u = SigmaXM` (`plsObjective SigmaXM v u ≤ ‖SigmaXM‖₂`). -/
theorem plsObjective_le_norm (SigmaXM : Fin n → ℝ) {v : ℝ} (hv : 0 < v) (u : Fin n → ℝ) :
    plsObjective SigmaXM v u ≤ ‖WithLp.toLp 2 SigmaXM‖ := by
  rw [plsObjective, Real.sqrt_sq hv.le, mul_div_mul_left _ _ hv.ne']
  have hnorm_u : Real.sqrt (u ⬝ᵥ u) = ‖WithLp.toLp 2 u‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq, Real.norm_eq_abs]
  rw [hnorm_u]
  by_cases hu : ‖WithLp.toLp 2 u‖ = 0
  · simp [hu]
  · have hcs : SigmaXM ⬝ᵥ u ≤ ‖WithLp.toLp 2 SigmaXM‖ * ‖WithLp.toLp 2 u‖ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        real_inner_le_norm (WithLp.toLp 2 SigmaXM) (WithLp.toLp 2 u)
    exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))).mpr hcs

end RelatedObjectives

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete 2-neuron, 3-trial mean-centered neural recording witness verifying that
`regressionVec` strictly achieves positive sample correlation with the message. -/
theorem regressionVec_fin_two_three_witness :
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![-1, 0, 1], ![-1, 2, -1]]
    let M : Fin 3 → ℝ := ![-2, 1, 1]
    (∀ i, sampleMean (X i) = 0) ∧ sampleMean M = 0 ∧ IsUnit (X * Xᵀ).det ∧
      0 < empiricalCorrelation (Xᵀ *ᵥ regressionVec X M) M := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · rw [sampleMean_def]; simp [Fin.sum_univ_three]
    · rw [sampleMean_def]; simp [Fin.sum_univ_three]; norm_num
  · rw [sampleMean_def]; simp [Fin.sum_univ_three]; norm_num
  · have hXX : (Matrix.of ![![-1, 0, 1], ![-1, 2, -1]] : Matrix (Fin 2) (Fin 3) ℝ) *
        (Matrix.of ![![-1, 0, 1], ![-1, 2, -1]] : Matrix (Fin 2) (Fin 3) ℝ)ᵀ =
        Matrix.of ![![2, 0], ![0, 6]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [hXX, Matrix.det_fin_two_of]
    norm_num
  · have hXX : (Matrix.of ![![-1, 0, 1], ![-1, 2, -1]] : Matrix (Fin 2) (Fin 3) ℝ) *
        (Matrix.of ![![-1, 0, 1], ![-1, 2, -1]] : Matrix (Fin 2) (Fin 3) ℝ)ᵀ =
        Matrix.of ![![2, 0], ![0, 6]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    have hXM : (Matrix.of ![![-1, 0, 1], ![-1, 2, -1]] : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ
        (![-2, 1, 1] : Fin 3 → ℝ) = ![3, 3] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hv : regressionVec (Matrix.of ![![-1, 0, 1], ![-1, 2, -1]]) ![-2, 1, 1] =
        ![3 / 2, 1 / 2] := by
      rw [regressionVec_def, hXX, hXM, Matrix.inv_def, Matrix.det_fin_two_of]
      ext i; fin_cases i <;>
        simp [Matrix.adjugate_fin_two_of, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    rw [hv, empiricalCorrelation_def, sampleCovariance_def, sampleStdDev_def, sampleStdDev_def,
      sampleVariance_def, sampleVariance_def, sampleCentralMoment_def, sampleCentralMoment_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num

end Witness

end Papers.arxiv_2407_02450
