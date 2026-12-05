module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Vassilis Kalantzis,
   Yousef Saad, "Cucheb: A GPU implementation of the filtered Lanczos procedure",
   arXiv:2409.15053, https://arxiv.org/abs/2409.15053, DOI:
   https://doi.org/10.1016/j.cpc.2017.06.016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
public import Papers.arxiv_2409_15053.BlockLanczos
public import Papers.arxiv_2409_15053.ChebyshevFilters
public import Papers.arxiv_2409_15053.ClenshawAlgorithm
public import Papers.arxiv_2409_15053.SpectralTransformations

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End Filtered Block Lanczos Procedure, Spectral Folding Analysis, and Eigenpair Recovery

This module integrates polynomial spectral transformations (`SpectralTransformations`), truncated
Chebyshev filter series and optimal degree selection (`ChebyshevFilters`), matrix-free vectorized
Clenshaw evaluation (`ClenshawAlgorithm`), and symmetric block Lanczos projection (`BlockLanczos`)
into the Filtered Lanczos Procedure (FLP) of Jared L. Aurentz, Vassilis Kalantzis, and Yousef Saad,
*Cucheb: a GPU implementation of the filtered Lanczos procedure*
(`intro_paper.tex`).

## Main declarations

- **Filter and Clenshaw bridges**: `coeFn_idealFilterLp_ae_eq_idealFilter`,
  `chebyshevFilterCoeff_eq_integral_idealFilter`,
  `not_tendstoUniformlyOn_chebyshevFilterPoly_idealFilter`,
  `tendstoUniformlyOn_chebyshevFilterPoly_idealFilter_iff`, `vecClenshaw_chebyshevFilterCoeff`,
  `blockClenshaw_chebyshevFilterCoeff`, `blockClenshawWithCount_chebyshevFilterCoeff`,
  `flpIteratedWithCount_chebyshevFilterCoeff_snd`.
- **Rayleigh quotient optimality, unscaling, and Parlett `sin θ` bounds**:
  `rayleighQuotient_affineRescaleMatrix`, `affineUnscaleScalar_rayleighQuotient`,
  `norm_sq_mulVec_sub_smul_eq_rayleighQuotient`, `norm_mulVec_sub_rayleighQuotient_smul_le`,
  `IsBlockLanczosDecomp.norm_ritz_residual_col_le`,
  `IsBlockLanczosDecomp.eigengap_mul_sin_vecAngle_ritzVector_le`,
  `eigengap_mul_sin_vecAngle_filtered_ritzVector_le`,
  `sin_vecAngle_filtered_ritzVector_le_div_eigengap`.
- **Spectral folding witnesses and sharp eigenpair recovery**:
  `foldingSymmMatrix2`, `foldingVec2`, `foldingSymmMatrix2_isHermitian`,
  `spectrum_foldingSymmMatrix2`, `spectrum_foldingSymmMatrix2_subset_Icc`,
  `spectral_folding_rayleigh_counterexample_all_deg`, `foldingSymmMatrix3`, `foldingVec3`,
  `foldingSymmMatrix3_isHermitian`, `spectrum_foldingSymmMatrix3`,
  `spectrum_foldingSymmMatrix3_subset_Icc`, `spectral_folding_exterior_separating_counterexample`,
  `rayleighQuotient_mem_spectrum_and_eigenvector_of_subsingleton_preimage`,
  `rayleighQuotient_mem_spectrum_and_eigenvector_of_injOn`,
  `eigenspace_aeval_eq_pointSpectralSubspace`, `subspace_rayleighRitz_recovery`.
- **End-to-end pipeline and `Fin 4` witness**:
  `exists_filteredBlockLanczos_pipeline`, `exists_nondegenerate_filteredBlockLanczos_fin_four`.

## Source correspondence

Coverage of `intro_paper.tex`:
- Section 2.2 (`\label{transf}`, `\label{def:cheb1}`, `lines 286–422`):
  `coeFn_idealFilterLp_ae_eq_idealFilter`, `chebyshevFilterCoeff_eq_integral_idealFilter`,
  `not_tendstoUniformlyOn_chebyshevFilterPoly_idealFilter`, `vecClenshaw_chebyshevFilterCoeff`,
  `blockClenshaw_chebyshevFilterCoeff`.
- Section 2.3 (`\label{eq:krylov}`, `\label{eq:lanczos}`, `\label{eq:rayleigh}`, `\label{eq:proj}`,
  `lines 424–497`): `affineUnscaleScalar_rayleighQuotient`,
  `norm_mulVec_sub_rayleighQuotient_smul_le`, `eigengap_mul_sin_vecAngle_filtered_ritzVector_le`,
  `rayleighQuotient_mem_spectrum_and_eigenvector_of_subsingleton_preimage`,
  `eigenspace_aeval_eq_pointSpectralSubspace`, `subspace_rayleighRitz_recovery`.
- Section 3.2.3 (`\label{eq:optimaldegree}`, `lines 696–742`) and Section 4.1 (`\label{tab:parsec}`,
  `lines 840–864`): `blockClenshawWithCount_chebyshevFilterCoeff`,
  `flpIteratedWithCount_chebyshevFilterCoeff_snd`, `exists_filteredBlockLanczos_pipeline`,
  `exists_nondegenerate_filteredBlockLanczos_fin_four`.

## Formalization Notes

In `intro_paper.tex` (Eq. (17), `lines 478–484`), the
text states that $p(A)$ has the same eigenvectors as $A$ and recovers an eigenvalue of $A$ from an
eigenvector $v$ of $p(A)$ via $\lambda = (v^T A v)/(v^T v)$. When $p(\lambda_1) = p(\lambda_2)$ for
$\lambda_1 \neq \lambda_2 \in \sigma(A)$, vectors mixing $\ker(A - \lambda_1 I)$ and
$\ker(A - \lambda_2 I)$ are exact eigenvectors of $p(A)$ whose scalar Rayleigh quotient need not lie
in $\sigma(A)$ (`spectral_folding_rayleigh_counterexample_all_deg`,
`spectral_folding_exterior_separating_counterexample`). Scalar recovery holds under
`{lam ∈ spectrum ℝ A | p.eval lam = μ}.Subsingleton`
(`rayleighQuotient_mem_spectrum_and_eigenvector_of_subsingleton_preimage`), and general subspace
recovery holds via Rayleigh–Ritz compression (`subspace_rayleighRitz_recovery`).
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2409_15053

/-! ### 1. Cross-Module Filter and Clenshaw Bridges -/

section FilterBridges

/-- Almost-everywhere agreement under `Polynomial.Chebyshev.measureT` between `idealFilterLp α β`
and `idealFilter α β`. -/
theorem coeFn_idealFilterLp_ae_eq_idealFilter (α β : ℝ) :
    ⇑(idealFilterLp α β) =ᵐ[Polynomial.Chebyshev.measureT] idealFilter α β := by
  rw [idealFilter_def]; exact coeFn_idealFilterLp α β

/-- Representation of `chebyshevFilterCoeff α β i` as the weighted Chebyshev interval integral
against `idealFilter α β` on `[-1, 1]` for `[α, β] ⊆ [-1, 1]`. -/
theorem chebyshevFilterCoeff_eq_integral_idealFilter {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (i : ℕ) :
    chebyshevFilterCoeff α β i =
      ((2 - if i = 0 then (1 : ℝ) else 0) / Real.pi) *
        ∫ z in (-1 : ℝ)..1,
          (idealFilter α β z * (Polynomial.Chebyshev.T ℝ i).eval z) / Real.sqrt (1 - z ^ 2) := by
  rw [← chebyshevFilterIntegralCoeff_eq_chebyshevFilterCoeff hα hαβ hβ i,
    chebyshevFilterIntegralCoeff_def, idealFilter_def]

/-- Failure of uniform convergence of `chebyshevFilterPoly α β m` to `idealFilter α β` on `[-1, 1]`
whenever `[α, β] ⊆ [-1, 1]` satisfies `(α, β) ≠ (-1, 1)`. -/
theorem not_tendstoUniformlyOn_chebyshevFilterPoly_idealFilter {α β : ℝ} (hα : -1 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 1) (hne : (α, β) ≠ (-1, 1)) :
    ¬ TendstoUniformlyOn (fun m z ↦ (chebyshevFilterPoly α β m).eval z) (idealFilter α β)
        Filter.atTop (Set.Icc (-1) 1) := by
  rw [idealFilter_def]; exact not_tendstoUniformlyOn_chebyshevFilterPoly hα hαβ hβ hne

/-- Uniform convergence of `chebyshevFilterPoly α β m` to `idealFilter α β` on `[-1, 1]` for
`[α, β] ⊆ [-1, 1]` holds if and only if `α = -1 ∧ β = 1`. -/
theorem tendstoUniformlyOn_chebyshevFilterPoly_idealFilter_iff {α β : ℝ} (hα : -1 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 1) :
    TendstoUniformlyOn (fun m z ↦ (chebyshevFilterPoly α β m).eval z) (idealFilter α β)
        Filter.atTop (Set.Icc (-1) 1) ↔ α = -1 ∧ β = 1 := by
  rw [idealFilter_def]; exact tendstoUniformlyOn_chebyshevFilterPoly_iff hα hαβ hβ

end FilterBridges

section ClenshawBridges

variable {n : Type*} [Fintype n]

/-- Across `iters` outer filtered block Lanczos steps of block size `r` and Chebyshev filter degree
`m`, instrumented block Clenshaw evaluation executes `r * m * iters` matrix-vector products. -/
theorem flpIteratedWithCount_chebyshevFilterCoeff_snd {r : ℕ} (m : ℕ) (α β : ℝ)
    (A : Matrix n n ℝ) (nextBlock : ℕ → Matrix n (Fin r) ℝ → Matrix n (Fin r) ℝ)
    (Q₀ : Matrix n (Fin r) ℝ) (iters : ℕ) :
    (flpIteratedWithCount m (chebyshevFilterCoeff α β) A nextBlock Q₀ iters).2 = r * m * iters := by
  rw [flpIteratedWithCount_snd, flpTotalMatVecs_def]

variable [DecidableEq n]

/-- Single-vector Clenshaw evaluation with `chebyshevFilterCoeff α β` computes
`Polynomial.aeval A (chebyshevFilterPoly α β m) *ᵥ v`. -/
@[simp, grind =]
theorem vecClenshaw_chebyshevFilterCoeff (m : ℕ) (α β : ℝ) (A : Matrix n n ℝ) (v : n → ℝ) :
    vecClenshaw m (chebyshevFilterCoeff α β) A v =
      Polynomial.aeval A (chebyshevFilterPoly α β m) *ᵥ v := by
  rw [vecClenshaw_eq_aeval_mulVec, ← chebyshevFilterPoly_def]

/-- Vectorized block Clenshaw evaluation with `chebyshevFilterCoeff α β` computes
`Polynomial.aeval A (chebyshevFilterPoly α β m) * Q`. -/
@[simp, grind =]
theorem blockClenshaw_chebyshevFilterCoeff {r : Type*} (m : ℕ) (α β : ℝ) (A : Matrix n n ℝ)
    (Q : Matrix n r ℝ) :
    blockClenshaw m (chebyshevFilterCoeff α β) A Q =
      Polynomial.aeval A (chebyshevFilterPoly α β m) * Q := by
  rw [blockClenshaw_eq_aeval_mul, ← chebyshevFilterPoly_def]

/-- Instrumented block Clenshaw evaluation of `chebyshevFilterPoly α β m` on an `n × r` block `Q`
returns `(Polynomial.aeval A (chebyshevFilterPoly α β m) * Q, r * m)`. -/
@[simp, grind =]
theorem blockClenshawWithCount_chebyshevFilterCoeff {r m : ℕ} (α β : ℝ) (A : Matrix n n ℝ)
    (Q : Matrix n (Fin r) ℝ) :
    blockClenshawWithCount m (chebyshevFilterCoeff α β) A Q =
      (Polynomial.aeval A (chebyshevFilterPoly α β m) * Q, r * m) := by
  ext1
  · rw [blockClenshawWithCount_fst, blockClenshaw_chebyshevFilterCoeff]
  · exact blockClenshawWithCount_snd m (chebyshevFilterCoeff α β) A Q

end ClenshawBridges

/-! ### 2. Rayleigh Quotient Unscaling, Minimal-Residual Optimality, and Parlett `sin θ` Bounds -/

section RayleighOptimality

variable {n : Type*} [Fintype n]

private lemma dotProduct_self_ne_zero {v : n → ℝ} (hv : v ≠ 0) : v ⬝ᵥ v ≠ 0 := fun h0 ↦
  hv <| funext fun i ↦ mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0 i (Finset.mem_univ i)

private lemma norm_col_toLp_of_isUnitaryCols {s : Type*} [DecidableEq s] {U : Matrix n s ℝ}
    (hU : U.IsUnitaryCols) (j : s) : ‖WithLp.toLp 2 (Matrix.col U j)‖ = 1 := by
  have hUU : Uᵀ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hU
  have h1 : (Uᵀ * U) j j = 1 := by rw [hUU, Matrix.one_apply_eq]
  have hsq : ‖WithLp.toLp 2 (Matrix.col U j)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow, ← h1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun row _ ↦ by
      simp only [Real.norm_eq_abs, Matrix.transpose_apply, Matrix.col_apply, sq, abs_mul_abs_self]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma col_ne_zero_of_isUnitaryCols {s : Type*} [DecidableEq s] {U : Matrix n s ℝ}
    (hU : U.IsUnitaryCols) (j : s) : Matrix.col U j ≠ 0 := fun h0 ↦ by
  have h1 := norm_col_toLp_of_isUnitaryCols hU j
  rw [h0, WithLp.toLp_zero, norm_zero] at h1; exact zero_ne_one h1

variable [DecidableEq n]

/-- Forward affine scaling law for the Rayleigh quotient at any nonzero vector `v ≠ 0`. -/
theorem rayleighQuotient_affineRescaleMatrix (lam_min lam_max : ℝ) (A : Matrix n n ℝ)
    {v : n → ℝ} (hv : v ≠ 0) :
    Matrix.rayleighQuotient (affineRescaleMatrix lam_min lam_max A) v =
      affineRescaleScalar lam_min lam_max (Matrix.rayleighQuotient A v) := by
  have hvv : v ⬝ᵥ v ≠ 0 := dotProduct_self_ne_zero hv
  rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, affineRescaleMatrix_def,
    affineRescaleScalar_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    div_eq_inv_mul (a := _ - spectralCenter lam_min lam_max), mul_div_assoc]
  congr 1; field_simp [hvv]

/-- Unscaling recovery of the Rayleigh quotient: for `lam_min < lam_max` and `v ≠ 0`, applying
`affineUnscaleScalar lam_min lam_max` to the rescaled Rayleigh quotient recovers
`Matrix.rayleighQuotient A v`. -/
theorem affineUnscaleScalar_rayleighQuotient {lam_min lam_max : ℝ} (hlt : lam_min < lam_max)
    (A : Matrix n n ℝ) {v : n → ℝ} (hv : v ≠ 0) :
    affineUnscaleScalar lam_min lam_max
      (Matrix.rayleighQuotient (affineRescaleMatrix lam_min lam_max A) v) =
      Matrix.rayleighQuotient A v := by
  rw [rayleighQuotient_affineRescaleMatrix lam_min lam_max A hv,
    affineUnscaleScalar_affineRescaleScalar hlt]

/-- Orthogonal Pythagorean residual decomposition around `Matrix.rayleighQuotient A v` for `v ≠ 0`:
`‖A v - μ v‖₂² = ‖A v - ρ(A, v) v‖₂² + (ρ(A, v) - μ)² ‖v‖₂²`. -/
theorem norm_sq_mulVec_sub_smul_eq_rayleighQuotient (A : Matrix n n ℝ) {v : n → ℝ} (hv : v ≠ 0)
    (μ : ℝ) :
    ‖A.toEuclideanLin (WithLp.toLp 2 v) - μ • WithLp.toLp 2 v‖ ^ 2 =
      ‖A.toEuclideanLin (WithLp.toLp 2 v) -
          Matrix.rayleighQuotient A v • WithLp.toLp 2 v‖ ^ 2 +
        (Matrix.rayleighQuotient A v - μ) ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
  let ρ : ℝ := Matrix.rayleighQuotient A v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (by simpa only [x, WithLp.toLp_eq_zero] using h0)
  have hx_sq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
  have hρ : ρ = ⟪A.toEuclideanLin x, x⟫_ℝ / ‖x‖ ^ 2 := by
    simpa only [x, ρ, WithLp.ofLp_toLp, RCLike.re_to_real] using
      Matrix.rayleighQuotient_eq_re_inner_div_sq_norm A x
  have horth : ⟪A.toEuclideanLin x - ρ • x, (ρ - μ) • x⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real, hρ]
    field_simp [hx_sq_ne]; ring
  have hsplit : A.toEuclideanLin x - μ • x = (A.toEuclideanLin x - ρ • x) + (ρ - μ) • x := by
    rw [sub_smul]; abel
  change ‖A.toEuclideanLin x - μ • x‖ ^ 2 =
    ‖A.toEuclideanLin x - ρ • x‖ ^ 2 + (ρ - μ) ^ 2 * ‖x‖ ^ 2
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- **Minimal-Residual Optimality of the Rayleigh Quotient**: for any `A : Matrix n n ℝ`, nonzero
vector `v ≠ 0`, and scalar shift `μ : ℝ`, `Matrix.rayleighQuotient A v` minimizes `‖A v - μ v‖₂`. -/
theorem norm_mulVec_sub_rayleighQuotient_smul_le (A : Matrix n n ℝ) {v : n → ℝ} (hv : v ≠ 0)
    (μ : ℝ) :
    ‖A.toEuclideanLin (WithLp.toLp 2 v) - Matrix.rayleighQuotient A v • WithLp.toLp 2 v‖ ≤
      ‖A.toEuclideanLin (WithLp.toLp 2 v) - μ • WithLp.toLp 2 v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_mulVec_sub_smul_eq_rayleighQuotient A hv μ]
    nlinarith [sq_nonneg (Matrix.rayleighQuotient A v - μ), sq_nonneg ‖WithLp.toLp 2 v‖]

/-- Each Ritz value `θ j` of a symmetric block Lanczos decomposition minimizes the Euclidean
residual norm `‖B \hat{v}_j - μ \hat{v}_j‖₂` over all scalar shifts `μ : ℝ`. -/
theorem IsBlockLanczosDecomp.norm_ritz_residual_col_le {k r : ℕ} {B : Matrix n n ℝ}
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ} (hL : IsBlockLanczosDecomp B Q Q_ext D S)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ) (j : Fin (k * r)) (μ : ℝ) :
    ‖B.toEuclideanLin
        (WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)) -
      θ j • WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)‖ ≤
      ‖B.toEuclideanLin
          (WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)) -
        μ • WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)‖ := by
  rw [← hL.rayleighQuotient_ritzVector_col hW hproj j]
  exact norm_mulVec_sub_rayleighQuotient_smul_le B
    (col_ne_zero_of_isUnitaryCols (hL.ritzVectorMatrix_isUnitaryCols hW) j) μ

end RayleighOptimality

section ParlettGapBounds

variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] {k r : ℕ}

/-- **Parlett `sin θ` Ritz-Vector Accuracy Bound for Block Lanczos**: for any Hermitian matrix `B`
on a nontrivial finite index type `n` and any `k`-step block Lanczos decomposition (`1 ≤ k`),
`eigengap(θ_j, i) * sin ∠(\hat{v}_j, u_i) ≤ ‖S_{k-1} E_kᵀ w_j‖₂`. -/
theorem IsBlockLanczosDecomp.eigengap_mul_sin_vecAngle_ritzVector_le
    {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (hL : IsBlockLanczosDecomp B Q Q_ext D S) (hk : 1 ≤ k)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ)
    (j : Fin (k * r)) (i : n) :
    hB.eigengap (θ j) i *
      Real.sin (Submodule.vecAngle ℝ
        (WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j))
        (hB.eigenvectorBasis i)) ≤
      ‖(S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector k r)ᵀ).toEuclideanLin
        (WithLp.toLp 2 (Matrix.col W_k j))‖ := by
  let v : EuclideanSpace ℝ n :=
    WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)
  have hv_norm : ‖v‖ = 1 :=
    norm_col_toLp_of_isUnitaryCols (hL.ritzVectorMatrix_isUnitaryCols hW) j
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  have hgap := hB.eigengap_mul_norm_mul_sin_vecAngle_le hv_ne (θ j) i
  rw [hv_norm, mul_one] at hgap
  exact hgap.trans_eq (hL.norm_ritz_residual_col_eq hk hproj j)

/-- **Parlett `sin θ` Ritz-Vector Accuracy Bound for Filtered Block Lanczos**: for a real Hermitian
matrix `A`, filter polynomial `p : ℝ[X]`, and block Lanczos decomposition of `Polynomial.aeval A p`
(`1 ≤ k`), the `j`-th Ritz vector approximates the `i`-th eigenvector of `p(A)` within
`‖S_{k-1} E_kᵀ w_j‖₂` scaled by the filtered eigengap. -/
theorem eigengap_mul_sin_vecAngle_filtered_ritzVector_le
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X])
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (hL : IsBlockLanczosDecomp (Polynomial.aeval A p) Q Q_ext D S) (hk : 1 ≤ k)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ)
    (j : Fin (k * r)) (i : n) :
    (isHermitian_aeval hA p).eigengap (θ j) i *
      Real.sin (Submodule.vecAngle ℝ
        (WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j))
        ((isHermitian_aeval hA p).eigenvectorBasis i)) ≤
      ‖(S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector k r)ᵀ).toEuclideanLin
        (WithLp.toLp 2 (Matrix.col W_k j))‖ :=
  hL.eigengap_mul_sin_vecAngle_ritzVector_le (isHermitian_aeval hA p) hk hW hproj j i

/-- Divided Parlett `sin θ` Ritz-vector bound for filtered block Lanczos when the filtered eigengap
`(isHermitian_aeval hA p).eigengap (θ j) i` is strictly positive. -/
theorem sin_vecAngle_filtered_ritzVector_le_div_eigengap
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X])
    {Q : Matrix n (Fin r) ℝ} {Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ}
    {D S : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (hL : IsBlockLanczosDecomp (Polynomial.aeval A p) Q Q_ext D S) (hk : 1 ≤ k)
    {W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ}
    (hW : W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ) {θ : Fin (k * r) → ℝ}
    (hproj : blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ)
    (j : Fin (k * r)) (i : n) (hgap : 0 < (isHermitian_aeval hA p).eigengap (θ j) i) :
    Real.sin (Submodule.vecAngle ℝ
      (WithLp.toLp 2 (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j))
      ((isHermitian_aeval hA p).eigenvectorBasis i)) ≤
      ‖(S ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * (lastBlockSelector k r)ᵀ).toEuclideanLin
        (WithLp.toLp 2 (Matrix.col W_k j))‖ /
        (isHermitian_aeval hA p).eigengap (θ j) i :=
  (le_div_iff₀' hgap).mpr (eigengap_mul_sin_vecAngle_filtered_ritzVector_le hA p hL hk hW hproj j i)

end ParlettGapBounds

/-! ### 3. Spectral Folding Counterexamples and Sharp Eigenpair Recovery Theorems -/

section SpectralFoldingCounterexamples

private lemma aeval_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (p : ℝ[X]) (v : ι → ℝ) :
    Polynomial.aeval (Matrix.diagonal d) p *ᵥ v = fun i ↦ p.eval (d i) * v i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    ext i; simp only [map_add, Matrix.add_mulVec, Pi.add_apply, hp, hq, Polynomial.eval_add,
      add_mul]
  | monomial m c =>
    ext i
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.diagonal_pow, Matrix.smul_mulVec]
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
      Polynomial.eval_monomial, mul_assoc]

private lemma spectrum_diagonal_fin2 (a b : ℝ) :
    spectrum ℝ (Matrix.diagonal ![a, b]) = {a, b} := by
  rw [spectrum_diagonal]; ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

private lemma spectrum_diagonal_fin3 (a b c : ℝ) :
    spectrum ℝ (Matrix.diagonal ![a, b, c]) = {a, b, c} := by
  rw [spectrum_diagonal]; ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma arccos_half_eq_pi_div_three : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three]; exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

private lemma sqrt_three_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 9 / 5 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- Symmetric `2 × 2` matrix `diag(-1/4, 1/4)` witnessing even Chebyshev filter folding. -/
noncomputable def foldingSymmMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-(1 / 4 : ℝ), 1 / 4]

theorem foldingSymmMatrix2_def :
    foldingSymmMatrix2 = Matrix.diagonal ![-(1 / 4 : ℝ), 1 / 4] := rfl

/-- Nonzero vector `![1, 1]` mixing the `-1/4` and `1/4` eigenspaces of `foldingSymmMatrix2`. -/
def foldingVec2 : Fin 2 → ℝ := ![1, 1]

theorem foldingVec2_def : foldingVec2 = ![1, 1] := rfl

/-- `foldingSymmMatrix2` is Hermitian. -/
theorem foldingSymmMatrix2_isHermitian : foldingSymmMatrix2.IsHermitian := by
  rw [foldingSymmMatrix2_def, Matrix.isHermitian_iff_isSymm]; exact Matrix.isSymm_diagonal _

/-- The real spectrum of `foldingSymmMatrix2` is `{-1/4, 1/4}`. -/
theorem spectrum_foldingSymmMatrix2 :
    spectrum ℝ foldingSymmMatrix2 = {-(1 / 4 : ℝ), 1 / 4} := by
  rw [foldingSymmMatrix2_def]; exact spectrum_diagonal_fin2 _ _

/-- Every eigenvalue of `foldingSymmMatrix2` lies in `[-1, 1]`. -/
theorem spectrum_foldingSymmMatrix2_subset_Icc :
    spectrum ℝ foldingSymmMatrix2 ⊆ Set.Icc (-1) 1 := by
  rw [spectrum_foldingSymmMatrix2]; rintro x (rfl | rfl) <;> norm_num

/-- **All-Degree Spectral Folding Witness (`Fin 2`)**: for every `m : ℕ`, `foldingVec2` is an exact
nonzero eigenvector of `p_m(foldingSymmMatrix2)`, yet its `foldingSymmMatrix2` Rayleigh quotient is
`0 ∉ spectrum ℝ foldingSymmMatrix2` and `foldingVec2` is not an eigenvector of
`foldingSymmMatrix2`. -/
theorem spectral_folding_rayleigh_counterexample_all_deg (m : ℕ) :
    foldingVec2 ≠ 0 ∧
    Polynomial.aeval foldingSymmMatrix2 (chebyshevFilterPoly (-(1 / 2)) (1 / 2) m) *ᵥ
        foldingVec2 =
      (chebyshevFilterPoly (-(1 / 2)) (1 / 2) m).eval (1 / 4) • foldingVec2 ∧
    Matrix.rayleighQuotient foldingSymmMatrix2 foldingVec2 = 0 ∧
    (0 : ℝ) ∉ spectrum ℝ foldingSymmMatrix2 ∧
    ∀ lam : ℝ, foldingSymmMatrix2 *ᵥ foldingVec2 ≠ lam • foldingVec2 := by
  refine ⟨fun h0 ↦ by have h1 := congrFun h0 0; norm_num [foldingVec2_def] at h1, ?_, ?_,
    by rw [spectrum_foldingSymmMatrix2]; norm_num, ?_⟩
  · rw [foldingSymmMatrix2_def, aeval_diagonal_mulVec]; ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, foldingVec2_def, Pi.smul_apply, smul_eq_mul]
      rw [chebyshevFilterPoly_eval_neg_symm (1 / 2) m (1 / 4)]
    · simp [foldingVec2_def]
  · rw [Matrix.rayleighQuotient_def, foldingSymmMatrix2_def, foldingVec2_def]
    norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  · intro lam hlam; have h0 := congrFun hlam 0; have h1 := congrFun hlam 1
    simp only [foldingSymmMatrix2_def, foldingVec2_def, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1; linarith

/-- Symmetric `3 × 3` matrix `diag(-1/4, 1/4, 1)` with passband `±1/4` and exterior `1`. -/
noncomputable def foldingSymmMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-(1 / 4 : ℝ), 1 / 4, 1]

theorem foldingSymmMatrix3_def :
    foldingSymmMatrix3 = Matrix.diagonal ![-(1 / 4 : ℝ), 1 / 4, 1] := rfl

/-- Nonzero vector `![1, 1, 0]` mixing the two passband eigenvectors of `foldingSymmMatrix3`. -/
def foldingVec3 : Fin 3 → ℝ := ![1, 1, 0]

theorem foldingVec3_def : foldingVec3 = ![1, 1, 0] := rfl

/-- `foldingSymmMatrix3` is Hermitian. -/
theorem foldingSymmMatrix3_isHermitian : foldingSymmMatrix3.IsHermitian := by
  rw [foldingSymmMatrix3_def, Matrix.isHermitian_iff_isSymm]; exact Matrix.isSymm_diagonal _

/-- The real spectrum of `foldingSymmMatrix3` is `{-1/4, 1/4, 1}`. -/
theorem spectrum_foldingSymmMatrix3 :
    spectrum ℝ foldingSymmMatrix3 = {-(1 / 4 : ℝ), 1 / 4, 1} := by
  rw [foldingSymmMatrix3_def]; exact spectrum_diagonal_fin3 _ _ _

/-- Every eigenvalue of `foldingSymmMatrix3` lies in `[-1, 1]`. -/
theorem spectrum_foldingSymmMatrix3_subset_Icc :
    spectrum ℝ foldingSymmMatrix3 ⊆ Set.Icc (-1) 1 := by
  rw [spectrum_foldingSymmMatrix3]; rintro x (rfl | rfl | rfl) <;> norm_num

private lemma chebyshevFilterPoly_symm_half_two_eval (z : ℝ) :
    (chebyshevFilterPoly (-(1 / 2)) (1 / 2) 2).eval z =
      1 / 3 - (Real.sqrt 3 / Real.pi) * (2 * z ^ 2 - 1) := by
  have harc_pos : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := arccos_half_eq_pi_div_three
  have harc_neg : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    rw [Real.arccos_neg, harc_pos]; ring
  have hb0 : chebyshevFilterCoeff (-(1 / 2)) (1 / 2) 0 = 1 / 3 := by
    rw [chebyshevFilterCoeff_zero, harc_neg, harc_pos]; field_simp [Real.pi_ne_zero]; ring
  have hb2 : chebyshevFilterCoeff (-(1 / 2)) (1 / 2) 2 = -(Real.sqrt 3 / Real.pi) := by
    rw [chebyshevFilterCoeff_of_pos _ _ (by decide : 0 < 2), harc_neg, harc_pos,
      show ((2 : ℕ) : ℝ) * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring,
      show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [chebyshevFilterPoly_eval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, hb0, chebyshevFilterCoeff_symm_odd (1 / 2) 0, hb2]
  simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one, zero_mul,
    add_zero, Nat.cast_ofNat, Polynomial.Chebyshev.T_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- **Exterior-Separating Spectral Folding Witness (`Fin 3`, `m = 2`)**: the degree-`2` Chebyshev
filter `chebyshevFilterPoly (-1/2) (1/2) 2` satisfies `IsExteriorSeparatingFilter` on
`foldingSymmMatrix3`, and `foldingVec3 = ![1, 1, 0]` is an exact nonzero eigenvector of
`p_2(foldingSymmMatrix3)` for its dominant passband eigenvalue, yet
`Matrix.rayleighQuotient foldingSymmMatrix3 foldingVec3 = 0 ∉ spectrum ℝ foldingSymmMatrix3`. -/
theorem spectral_folding_exterior_separating_counterexample :
    foldingSymmMatrix3.IsHermitian ∧ spectrum ℝ foldingSymmMatrix3 ⊆ Set.Icc (-1) 1 ∧
    IsExteriorSeparatingFilter (chebyshevFilterPoly (-(1 / 2)) (1 / 2) 2) (-(1 / 2)) (1 / 2)
      foldingSymmMatrix3 ∧ foldingVec3 ≠ 0 ∧
    Polynomial.aeval foldingSymmMatrix3 (chebyshevFilterPoly (-(1 / 2)) (1 / 2) 2) *ᵥ
        foldingVec3 = (chebyshevFilterPoly (-(1 / 2)) (1 / 2) 2).eval (1 / 4) • foldingVec3 ∧
    Matrix.rayleighQuotient foldingSymmMatrix3 foldingVec3 = 0 ∧
    (0 : ℝ) ∉ spectrum ℝ foldingSymmMatrix3 := by
  refine ⟨foldingSymmMatrix3_isHermitian, spectrum_foldingSymmMatrix3_subset_Icc, ?_,
    fun h0 ↦ by have h1 := congrFun h0 0; norm_num [foldingVec3_def] at h1, ?_, ?_,
    by rw [spectrum_foldingSymmMatrix3]; norm_num⟩
  · rw [isExteriorSeparatingFilter_iff]; intro lam mu hlamA hlamI hmuA hmuI
    rw [spectrum_foldingSymmMatrix3] at hlamA hmuA
    have heval_lam : (chebyshevFilterPoly (-(1 / 2)) (1 / 2) 2).eval lam =
        (chebyshevFilterPoly (-(1 / 2)) (1 / 2) 2).eval (1 / 4) := by
      rcases hlamA with rfl | rfl | rfl
      · exact chebyshevFilterPoly_eval_neg_symm (1 / 2) 2 (1 / 4)
      · rfl
      · exfalso; norm_num [Set.mem_Icc] at hlamI
    have hmu_eq : mu = 1 := by
      rcases hmuA with rfl | rfl | rfl
      · exfalso; exact hmuI (by norm_num)
      · exfalso; exact hmuI (by norm_num)
      · rfl
    subst hmu_eq
    rw [heval_lam, chebyshevFilterPoly_symm_half_two_eval, chebyshevFilterPoly_symm_half_two_eval]
    set s : ℝ := Real.sqrt 3 / Real.pi
    have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos
    have hs_lt : s < 1 :=
      (div_lt_one Real.pi_pos).mpr (by linarith [sqrt_three_bounds.2, Real.pi_gt_three])
    rw [abs_of_pos (by linarith : 0 < 1 / 3 - s * (2 * (1 / 4 : ℝ) ^ 2 - 1)), abs_lt]
    constructor <;> linarith
  · rw [foldingSymmMatrix3_def, aeval_diagonal_mulVec]; ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, foldingVec3_def, Pi.smul_apply, smul_eq_mul]
      rw [chebyshevFilterPoly_eval_neg_symm (1 / 2) 2 (1 / 4)]
    · simp [foldingVec3_def]
    · simp [foldingVec3_def]
  · rw [Matrix.rayleighQuotient_def, foldingSymmMatrix3_def, foldingVec3_def]
    norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]

end SpectralFoldingCounterexamples

section SharpRecoveryTheorems

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_eigenvectorBasis_apply {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (i : n) : A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i :=
  WithLp.ofLp_injective 2 (hA.mulVec_eigenvectorBasis i)

private lemma eval_eigenvalues_eq_of_inner_ne_zero {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) {μ : ℝ} {x : EuclideanSpace ℝ n}
    (hx : (Polynomial.aeval A p).toEuclideanLin x = μ • x) {i : n}
    (hi : ⟪hA.eigenvectorBasis i, x⟫_ℝ ≠ 0) : p.eval (hA.eigenvalues i) = μ := by
  let b := hA.eigenvectorBasis
  have hpb : (Polynomial.aeval A p).toEuclideanLin (b i) = p.eval (hA.eigenvalues i) • b i :=
    WithLp.ofLp_injective 2 (aeval_mulVec_of_mulVec_eq_smul hA p (hA.mulVec_eigenvectorBasis i))
  have hsymm : (Polynomial.aeval A p).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_aeval hA p)
  have h1 : ⟪(Polynomial.aeval A p).toEuclideanLin (b i), x⟫_ℝ =
      p.eval (hA.eigenvalues i) * ⟪b i, x⟫_ℝ := by rw [hpb, inner_smul_left, RCLike.conj_to_real]
  have h2 : ⟪(Polynomial.aeval A p).toEuclideanLin (b i), x⟫_ℝ = μ * ⟪b i, x⟫_ℝ := by
    rw [hsymm (b i) x, hx, inner_smul_right]
  exact mul_right_cancel₀ hi (h1.symm.trans h2)

private lemma mem_spectrum_of_mulVec_eq_smul {s : Type*} [Fintype s] [DecidableEq s]
    {B : Matrix s s ℝ} {lam : ℝ} {w : s → ℝ} (hw : w ≠ 0) (hBw : B *ᵥ w = lam • w) :
    lam ∈ spectrum ℝ B := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hunit
  rcases isUnit_iff_exists_inv'.mp hunit with ⟨C, hCB⟩
  have hsub : (lam • (1 : Matrix s s ℝ) - B) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBw, sub_self]
  exact hw <| calc
    w = (C * (lam • (1 : Matrix s s ℝ) - B)) *ᵥ w := by rw [hCB, Matrix.one_mulVec]
    _ = C *ᵥ ((lam • (1 : Matrix s s ℝ) - B) *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hsub, Matrix.mulVec_zero]

/-- **Sharp Non-Folding Scalar Rayleigh Quotient Recovery**: if `A` is Hermitian, `v ≠ 0` satisfies
`Polynomial.aeval A p *ᵥ v = μ • v`, and `{lam ∈ spectrum ℝ A | p.eval lam = μ}.Subsingleton`, then
`v` is an exact eigenvector of `A` with eigenvalue `Matrix.rayleighQuotient A v ∈ spectrum ℝ A`
satisfying `p.eval (Matrix.rayleighQuotient A v) = μ`. -/
theorem rayleighQuotient_mem_spectrum_and_eigenvector_of_subsingleton_preimage
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0)
    (hpv : Polynomial.aeval A p *ᵥ v = μ • v)
    (hsub : {lam ∈ spectrum ℝ A | p.eval lam = μ}.Subsingleton) :
    A *ᵥ v = Matrix.rayleighQuotient A v • v ∧
      Matrix.rayleighQuotient A v ∈ spectrum ℝ A ∧
      p.eval (Matrix.rayleighQuotient A v) = μ := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (by simpa only [x, WithLp.toLp_eq_zero] using h0)
  have hpx : (Polynomial.aeval A p).toEuclideanLin x = μ • x := WithLp.ofLp_injective 2 hpv
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, ⟪b i, x⟫_ℝ ≠ 0 := by
    by_contra! hall; apply hx_ne; rw [← b.sum_repr' x]
    simp only [hall, zero_smul, Finset.sum_const_zero]
  let lam₀ : ℝ := hA.eigenvalues i₀
  have hlam₀_spec : lam₀ ∈ spectrum ℝ A := hA.eigenvalues_mem_spectrum_real i₀
  have hlam₀_eval : p.eval lam₀ = μ := eval_eigenvalues_eq_of_inner_ne_zero hA p hpx hi₀
  have hlam₀_mem : lam₀ ∈ {lam ∈ spectrum ℝ A | p.eval lam = μ} := ⟨hlam₀_spec, hlam₀_eval⟩
  have hAx : A.toEuclideanLin x = lam₀ • x := by
    conv_lhs => rw [← b.sum_repr' x]
    conv_rhs => rw [← b.sum_repr' x]
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ⟪b i, x⟫_ℝ = 0
    · simp only [hi, zero_smul, map_zero, smul_zero]
    · have hi_mem : hA.eigenvalues i ∈ {lam ∈ spectrum ℝ A | p.eval lam = μ} :=
        ⟨hA.eigenvalues_mem_spectrum_real i, eval_eigenvalues_eq_of_inner_ne_zero hA p hpx hi⟩
      rw [map_smul, toEuclideanLin_eigenvectorBasis_apply hA i, hsub hi_mem hlam₀_mem, smul_comm]
  have hAv : A *ᵥ v = lam₀ • v := congrArg (WithLp.ofLp (p := 2)) hAx
  rw [rayleighQuotient_eq_of_mulVec_eq_smul hv hAv]
  exact ⟨hAv, hlam₀_spec, hlam₀_eval⟩

/-- Scalar Rayleigh quotient recovery under injectivity of `p.eval` on `spectrum ℝ A`. -/
theorem rayleighQuotient_mem_spectrum_and_eigenvector_of_injOn
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {p : ℝ[X]} (hinj : Set.InjOn p.eval (spectrum ℝ A))
    {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (hpv : Polynomial.aeval A p *ᵥ v = μ • v) :
    A *ᵥ v = Matrix.rayleighQuotient A v • v ∧
      Matrix.rayleighQuotient A v ∈ spectrum ℝ A ∧
      p.eval (Matrix.rayleighQuotient A v) = μ :=
  rayleighQuotient_mem_spectrum_and_eigenvector_of_subsingleton_preimage hA p hv hpv
    fun _ ⟨hxA, hxμ⟩ _ ⟨hyA, hyμ⟩ ↦ hinj hxA hyA (hxμ.trans hyμ.symm)

/-- **Filtered Eigenspace Decomposition**: for any real Hermitian matrix `A`, polynomial `p`, and
scalar `μ`, the `μ`-eigenspace of `Polynomial.aeval A p` equals the point-spectral subspace of `A`
associated with `{lam : ℝ | p.eval lam = μ}`. -/
theorem eigenspace_aeval_eq_pointSpectralSubspace {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) (μ : ℝ) :
    Module.End.eigenspace (Polynomial.aeval A p).toEuclideanLin μ =
      Module.End.pointSpectralSubspace A.toEuclideanLin {lam : ℝ | p.eval lam = μ} := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Module.End.pointSpectralSubspace_le_iff.mpr fun lam hlam x hx ↦ ?_)
  · rw [Module.End.mem_eigenspace_iff] at hx
    let b := hA.eigenvectorBasis; rw [← b.sum_repr' x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : ⟪b i, x⟫_ℝ = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · have hmem : hA.eigenvalues i ∈ {lam : ℝ | p.eval lam = μ} :=
        eval_eigenvalues_eq_of_inner_ne_zero hA p hx hi
      have hbi : b i ∈ Module.End.eigenspace A.toEuclideanLin (hA.eigenvalues i) :=
        Module.End.mem_eigenspace_iff.mpr (toEuclideanLin_eigenvectorBasis_apply hA i)
      exact Submodule.smul_mem _ _ (Module.End.eigenspace_le_pointSpectralSubspace hmem hbi)
  · rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hAv : A *ᵥ x.ofLp = lam • x.ofLp := congrArg (WithLp.ofLp (p := 2)) hx
    have hpv : Polynomial.aeval A p *ᵥ x.ofLp = μ • x.ofLp := by
      rw [aeval_mulVec_of_mulVec_eq_smul hA p hAv, hlam]
    exact WithLp.ofLp_injective 2 hpv

/-- **General Subspace Rayleigh–Ritz Eigenpair Recovery (Without Non-Folding)**: if the columns of
`U : Matrix n s ℝ` form an orthonormal basis of the `μ`-eigenspace of `Polynomial.aeval A p`, then
`Uᵀ * A * U` is Hermitian, satisfies `A * U = U * (Uᵀ * A * U)`, and has real spectrum equal to
`{lam ∈ spectrum ℝ A | p.eval lam = μ}`. -/
theorem subspace_rayleighRitz_recovery {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) (μ : ℝ) {U : Matrix n s ℝ}
    (hU : U.IsUnitaryCols)
    (hrange : LinearMap.range U.toEuclideanLin =
      Module.End.eigenspace (Polynomial.aeval A p).toEuclideanLin μ) :
    (Uᵀ * A * U).IsHermitian ∧
      A * U = U * (Uᵀ * A * U) ∧
      spectrum ℝ (Uᵀ * A * U) = {lam ∈ spectrum ℝ A | p.eval lam = μ} := by
  have hUTU : Uᵀ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hU
  have hB : (Uᵀ * A * U).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U hA
  have hinv : ∀ y : EuclideanSpace ℝ s,
      A.toEuclideanLin (U.toEuclideanLin y) ∈ LinearMap.range U.toEuclideanLin := fun y ↦ by
    rw [hrange, eigenspace_aeval_eq_pointSpectralSubspace hA p μ]
    have hy : U.toEuclideanLin y ∈
        Module.End.pointSpectralSubspace A.toEuclideanLin {lam : ℝ | p.eval lam = μ} := by
      rw [← eigenspace_aeval_eq_pointSpectralSubspace hA p μ, ← hrange]; exact ⟨y, rfl⟩
    exact Module.End.map_pointSpectralSubspace_le ⟨U.toEuclideanLin y, hy, rfl⟩
  have hinter : A * U = U * (Uᵀ * A * U) := by
    apply Matrix.ext_of_mulVec_single; intro c
    obtain ⟨z, hz⟩ := hinv (WithLp.toLp 2 (Pi.single c 1))
    have hz_vec : A *ᵥ (U *ᵥ Pi.single c 1) = U *ᵥ z.ofLp :=
      (congrArg (WithLp.ofLp (p := 2)) hz).symm
    have hz_eq : (Uᵀ * A * U) *ᵥ Pi.single c 1 = z.ofLp := by
      calc (Uᵀ * A * U) *ᵥ Pi.single c 1
          = Uᵀ *ᵥ (A *ᵥ (U *ᵥ Pi.single c 1)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Uᵀ * U) *ᵥ z.ofLp := by rw [hz_vec, Matrix.mulVec_mulVec]
        _ = z.ofLp := by rw [hUTU, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz_eq, hz_vec]
  refine ⟨hB, hinter, Set.ext fun lam ↦ ⟨fun hlamB ↦ ?_, fun ⟨hlamA, hlam_eval⟩ ↦ ?_⟩⟩
  · rw [hB.spectrum_real_eq_range_eigenvalues] at hlamB; rcases hlamB with ⟨j, rfl⟩
    let w : s → ℝ := (hB.eigenvectorBasis j).ofLp
    have hw_ne : w ≠ 0 := fun h0 ↦
      (hB.eigenvectorBasis.orthonormal.ne_zero j) (WithLp.ofLp_injective 2 h0)
    have hBw : (Uᵀ * A * U) *ᵥ w = hB.eigenvalues j • w := hB.mulVec_eigenvectorBasis j
    let v : n → ℝ := U *ᵥ w
    have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne <| by
      calc w = (Uᵀ * U) *ᵥ w := by rw [hUTU, Matrix.one_mulVec]
        _ = Uᵀ *ᵥ v := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    have hAv : A *ᵥ v = hB.eigenvalues j • v := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, hinter, ← Matrix.mulVec_mulVec, hBw,
        Matrix.mulVec_smul]
    have hv_mem :
        WithLp.toLp 2 v ∈ Module.End.eigenspace (Polynomial.aeval A p).toEuclideanLin μ := by
      rw [← hrange]; exact ⟨WithLp.toLp 2 w, rfl⟩
    have hpv1 : Polynomial.aeval A p *ᵥ v = μ • v :=
      congrArg (WithLp.ofLp (p := 2)) (Module.End.mem_eigenspace_iff.mp hv_mem)
    have hpv2 : Polynomial.aeval A p *ᵥ v = p.eval (hB.eigenvalues j) • v :=
      aeval_mulVec_eq_smul_of_mulVec_eq_smul hAv p
    obtain ⟨r, hr⟩ : ∃ r : n, v r ≠ 0 := Function.ne_iff.mp hv_ne
    exact ⟨mem_spectrum_of_mulVec_eq_smul hv_ne hAv,
      mul_right_cancel₀ hr (congrFun (hpv2.symm.trans hpv1) r)⟩
  · rw [hA.spectrum_real_eq_range_eigenvalues] at hlamA; rcases hlamA with ⟨i, rfl⟩
    let x : EuclideanSpace ℝ n := hA.eigenvectorBasis i
    have hx_ne : x ≠ 0 := hA.eigenvectorBasis.orthonormal.ne_zero i
    have hAx : A *ᵥ x.ofLp = hA.eigenvalues i • x.ofLp := hA.mulVec_eigenvectorBasis i
    have hpx : x ∈ Module.End.eigenspace (Polynomial.aeval A p).toEuclideanLin μ := by
      rw [Module.End.mem_eigenspace_iff]; apply WithLp.ofLp_injective 2
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, hlam_eval] using
        aeval_mulVec_eq_smul_of_mulVec_eq_smul hAx p
    rw [← hrange] at hpx; rcases hpx with ⟨y, hy⟩
    have hy_vec : U *ᵥ y.ofLp = x.ofLp := congrArg (WithLp.ofLp (p := 2)) hy
    have hy_ne : y.ofLp ≠ 0 := fun hy0 ↦ by
      rw [hy0, Matrix.mulVec_zero] at hy_vec; exact hx_ne (WithLp.ofLp_injective 2 hy_vec.symm)
    have hBy : (Uᵀ * A * U) *ᵥ y.ofLp = hA.eigenvalues i • y.ofLp := by
      calc (Uᵀ * A * U) *ᵥ y.ofLp
          = Uᵀ *ᵥ (A *ᵥ (U *ᵥ y.ofLp)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = hA.eigenvalues i • ((Uᵀ * U) *ᵥ y.ofLp) := by
            rw [hy_vec, hAx, Matrix.mulVec_smul, ← hy_vec, Matrix.mulVec_mulVec]
        _ = hA.eigenvalues i • y.ofLp := by rw [hUTU, Matrix.one_mulVec]
    exact mem_spectrum_of_mulVec_eq_smul hy_ne hBy

end SharpRecoveryTheorems

/-! ### 4. End-to-End Filtered Block Lanczos Pipeline and Concrete `Fin 4` Non-Vacuity Witness -/

section FilteredLanczosPipeline

/-- **End-to-End Filtered Block Lanczos Pipeline**: given Hermitian `A` with spectrum in
`[lam_min, lam_max]` (`lam_min < lam_max`), target passband `[α, β] ⊆ [-1, 1]` (`α < β`), tolerance
`0 < ε`, and orthonormal starting block `Q : Matrix n (Fin r) ℝ` with full `k`-step filtered block
Krylov rank (`1 ≤ k`, `(k + 1) * r ≤ |n|`), packages the joint existence of `(Q_ext, D, S, W_k, θ)`
realizing optimal-degree Chebyshev `L²` approximation, rescaled spectrum containment, `(r, r)`
banded block Lanczos projection, matrix-free block Clenshaw evaluation, and Rayleigh recovery. -/
theorem exists_filteredBlockLanczos_pipeline
    {n : Type*} [Fintype n] [DecidableEq n] {k r : ℕ}
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {lam_min lam_max : ℝ} (hlt : lam_min < lam_max)
    (hspec : spectrum ℝ A ⊆ Set.Icc lam_min lam_max)
    {α β ε : ℝ} (hα : -1 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (hε : 0 < ε)
    {Q : Matrix n (Fin r) ℝ} (hQ : Q.IsUnitaryCols) (hk : 1 ≤ k)
    (hcard : (k + 1) * r ≤ Fintype.card n)
    (hrank : Module.finrank ℝ
      (blockKrylovSubspace
        (Polynomial.aeval (affineRescaleMatrix lam_min lam_max A)
          (chebyshevFilterPoly α β (optimalFilterDegree α β ε))) Q k) = k * r) :
    ∃ (Q_ext : Matrix n (Fin ((k + 1) * r)) ℝ) (D S : Fin k → Matrix (Fin r) (Fin r) ℝ)
      (W_k : Matrix (Fin (k * r)) (Fin (k * r)) ℝ) (θ : Fin (k * r) → ℝ),
      0 < optimalFilterDegree α β ε ∧
      ‖chebyshevFilterLp α β (optimalFilterDegree α β ε) - idealFilterLp α β‖ <
        ε * ‖idealFilterLp α β‖ ∧
      spectrum ℝ (affineRescaleMatrix lam_min lam_max A) ⊆ Set.Icc (-1) 1 ∧
      IsBlockLanczosDecomp
        (Polynomial.aeval (affineRescaleMatrix lam_min lam_max A)
          (chebyshevFilterPoly α β (optimalFilterDegree α β ε))) Q Q_ext D S ∧
      (blockLanczosTridiag D S).IsBanded r r ∧
      W_k ∈ Matrix.orthogonalGroup (Fin (k * r)) ℝ ∧
      blockLanczosTridiag D S * W_k = W_k * Matrix.diagonal θ ∧
      (∀ Z : Matrix n (Fin r) ℝ,
        blockClenshaw (optimalFilterDegree α β ε) (chebyshevFilterCoeff α β)
          (affineRescaleMatrix lam_min lam_max A) Z =
          Polynomial.aeval (affineRescaleMatrix lam_min lam_max A)
            (chebyshevFilterPoly α β (optimalFilterDegree α β ε)) * Z) ∧
      (∀ j : Fin (k * r),
        affineUnscaleScalar lam_min lam_max
          (Matrix.rayleighQuotient (affineRescaleMatrix lam_min lam_max A)
            (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)) =
          Matrix.rayleighQuotient A
            (Matrix.col (ritzVectorMatrix (firstBlockCols Q_ext) W_k) j)) := by
  let m := optimalFilterDegree α β ε
  let A_sc := affineRescaleMatrix lam_min lam_max A
  have hB_symm : (Polynomial.aeval A_sc (chebyshevFilterPoly α β m)).IsSymm :=
    isSymm_aeval (isHermitian_affineRescaleMatrix hA lam_min lam_max) (chebyshevFilterPoly α β m)
  obtain ⟨Q_ext, D, S, hL⟩ := exists_isBlockLanczosDecomp hB_symm hQ hk hcard hrank
  obtain ⟨W_k, hW, θ, hproj⟩ := hL.exists_projected_eigendecomp
  exact ⟨Q_ext, D, S, W_k, θ,
    optimalFilterDegree_pos hα hαβ hβ hε,
    norm_sub_chebyshevFilterLp_optimalFilterDegree_lt hα hαβ hβ hε,
    (spectrum_subset_Icc_iff_spectrum_affineRescaleMatrix_subset hlt).mp hspec,
    hL, hL.isBanded_tridiag, hW, hproj,
    fun Z ↦ blockClenshaw_chebyshevFilterCoeff m α β A_sc Z,
    fun j ↦ affineUnscaleScalar_rayleighQuotient hlt A
      (col_ne_zero_of_isUnitaryCols (hL.ritzVectorMatrix_isUnitaryCols hW) j)⟩

private lemma spectrum_diagonal_fin4 (a b c d : ℝ) :
    spectrum ℝ (Matrix.diagonal ![a, b, c, d]) = {a, b, c, d} := by
  rw [spectrum_diagonal]; ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma chebyshevFilterCoeff_zero_half_values :
    chebyshevFilterCoeff 0 (1 / 2) 0 = 1 / 6 ∧
    chebyshevFilterCoeff 0 (1 / 2) 1 = (2 - Real.sqrt 3) / Real.pi ∧
    chebyshevFilterCoeff 0 (1 / 2) 2 = -Real.sqrt 3 / (2 * Real.pi) := by
  have harc0 : Real.arccos (0 : ℝ) = Real.pi / 2 := Real.arccos_zero
  have harc_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := arccos_half_eq_pi_div_three
  refine ⟨by rw [chebyshevFilterCoeff_zero, harc0, harc_half]; field_simp [Real.pi_ne_zero]; ring,
    ?_, ?_⟩
  · rw [chebyshevFilterCoeff_of_pos _ _ (by decide : 0 < 1), harc0, harc_half]
    push_cast; rw [one_mul, one_mul, Real.sin_pi_div_two, Real.sin_pi_div_three]
    field_simp [Real.pi_ne_zero]
  · rw [chebyshevFilterCoeff_of_pos _ _ (by decide : 0 < 2), harc0, harc_half,
      show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring,
      show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
    push_cast; field_simp [Real.pi_ne_zero]; ring

private lemma chebyshevFilterPoly_zero_half_two_eval (z : ℝ) :
    (chebyshevFilterPoly 0 (1 / 2) 2).eval z =
      1 / 6 + ((2 - Real.sqrt 3) / Real.pi) * z -
        (Real.sqrt 3 / (2 * Real.pi)) * (2 * z ^ 2 - 1) := by
  obtain ⟨hb0, hb1, hb2⟩ := chebyshevFilterCoeff_zero_half_values
  rw [chebyshevFilterPoly_eval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, hb0, hb1, hb2]
  simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one,
    Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, Nat.cast_ofNat,
    Polynomial.Chebyshev.T_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow]
  ring

private lemma chebyshevFilterPoly_zero_half_two_strict_order :
    -(1 / 4 : ℝ) < (chebyshevFilterPoly 0 (1 / 2) 2).eval (-1) ∧
    (chebyshevFilterPoly 0 (1 / 2) 2).eval (-1) < (chebyshevFilterPoly 0 (1 / 2) 2).eval 1 ∧
    (chebyshevFilterPoly 0 (1 / 2) 2).eval 1 < 1 / 4 ∧
    (1 / 3 : ℝ) < (chebyshevFilterPoly 0 (1 / 2) 2).eval (1 / 4) ∧
    (chebyshevFilterPoly 0 (1 / 2) 2).eval (1 / 4) < (chebyshevFilterPoly 0 (1 / 2) 2).eval 0 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  have hpi_lo : 3 < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  have h16pi : 0 < 16 * Real.pi := by positivity
  have hg (z : ℝ) : (chebyshevFilterPoly 0 (1 / 2) 2).eval z * (16 * Real.pi) =
      8 * Real.pi / 3 + 16 * (2 - Real.sqrt 3) * z - 8 * Real.sqrt 3 * (2 * z ^ 2 - 1) := by
    rw [chebyshevFilterPoly_zero_half_two_eval]; field_simp [Real.pi_ne_zero]; ring
  exact ⟨lt_of_mul_lt_mul_right (by linarith [hg (-1)]) h16pi.le,
    lt_of_mul_lt_mul_right (by linarith [hg (-1), hg 1]) h16pi.le,
    lt_of_mul_lt_mul_right (by linarith [hg 1]) h16pi.le,
    lt_of_mul_lt_mul_right (by linarith [hg (1 / 4)]) h16pi.le,
    lt_of_mul_lt_mul_right (by linarith [hg (1 / 4), hg 0]) h16pi.le⟩

private lemma optimalFilterDegree_zero_half_seven_eighths :
    optimalFilterDegree 0 (1 / 2) (7 / 8) = 2 := by
  obtain ⟨hb0, hb1, hb2⟩ := chebyshevFilterCoeff_zero_half_values
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  have hpi_lo : 3 < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harc_diff : Real.arccos (0 : ℝ) - Real.arccos (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [Real.arccos_zero, arccos_half_eq_pi_div_three]; ring
  have hφ_sq : ‖idealFilterLp 0 (1 / 2)‖ ^ 2 = Real.pi / 6 := by
    rw [norm_sq_idealFilterLp (by norm_num) (by norm_num) (by norm_num), harc_diff]
  have hm2_mem : 2 ∈ admissibleFilterDegrees 0 (1 / 2) (7 / 8) := by
    rw [mem_admissibleFilterDegrees_iff]
    refine ⟨by decide, (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rw [norm_sq_sub_chebyshevFilterLp (by norm_num) (by norm_num) (by norm_num) 2,
      mul_pow, hφ_sq, harc_diff, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), hb0, hb1, hb2]
    have hterm1 : 0 ≤ (Real.pi / 2) * ((2 - Real.sqrt 3) / Real.pi) ^ 2 := by positivity
    have hterm2 : (Real.pi / 2) * (-Real.sqrt 3 / (2 * Real.pi)) ^ 2 = 3 / (8 * Real.pi) := by
      field_simp [hpi_pos.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have h3_div : (13 / 1152 : ℝ) * Real.pi < 3 / (8 * Real.pi) :=
      (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hm1_not_mem : 1 ∉ admissibleFilterDegrees 0 (1 / 2) (7 / 8) := by
    rw [mem_admissibleFilterDegrees_iff]; rintro ⟨_, hlt1⟩
    have hsq_lt := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hlt1
    rw [norm_sq_sub_chebyshevFilterLp (by norm_num) (by norm_num) (by norm_num) 1,
      mul_pow, hφ_sq, harc_diff, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_singleton, hb0, hb1] at hsq_lt
    have hterm1_hi : (Real.pi / 2) * ((2 - Real.sqrt 3) / Real.pi) ^ 2 < 3 / 200 := by
      rw [show (Real.pi / 2) * ((2 - Real.sqrt 3) / Real.pi) ^ 2 =
        (2 - Real.sqrt 3) ^ 2 / (2 * Real.pi) by field_simp [hpi_pos.ne'],
        div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hle2 : optimalFilterDegree 0 (1 / 2) (7 / 8) ≤ 2 := by
    rw [optimalFilterDegree_def]; exact Nat.sInf_le hm2_mem
  have hpos : 0 < optimalFilterDegree 0 (1 / 2) (7 / 8) :=
    optimalFilterDegree_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne1 : optimalFilterDegree 0 (1 / 2) (7 / 8) ≠ 1 := fun h1 ↦ by
    have hmem := optimalFilterDegree_mem (α := 0) (β := 1 / 2) (ε := 7 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [h1] at hmem; exact hm1_not_mem hmem
  omega

/-- **Concrete Non-Degenerate `Fin 4` Intended-Domain Witness**: `A = diag(-3, 1, 2, 5)` on
`[-3, 5]` has interior eigenvalues (`1, 2`, rescaling to `0, 1/4 ∈ [0, 1/2]`) and exterior
eigenvalues (`-3, 5`, rescaling to `-1, 1`), `optimalFilterDegree 0 (1/2) (7/8) = 2`, the optimal
Chebyshev filter `p = chebyshevFilterPoly 0 (1/2) (optimalFilterDegree 0 (1/2) (7/8))` satisfies
both `IsExteriorSeparatingFilter` and `Set.InjOn` on the rescaled spectrum, and both `Q2`
(`r = 2, k = 1`) and `Q1` (`r = 1, k = 2`) have full filtered block Krylov rank `2`. -/
theorem exists_nondegenerate_filteredBlockLanczos_fin_four :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (Q2 : Matrix (Fin 4) (Fin 2) ℝ)
      (Q1 : Matrix (Fin 4) (Fin 1) ℝ),
      let A_sc := affineRescaleMatrix (-3) 5 A
      let m := optimalFilterDegree 0 (1 / 2) (7 / 8)
      let p := chebyshevFilterPoly 0 (1 / 2) m
      A.IsHermitian ∧ spectrum ℝ A ⊆ Set.Icc (-3) 5 ∧
      (spectrum ℝ A_sc ∩ Set.Icc 0 (1 / 2)).Nonempty ∧
      (spectrum ℝ A_sc \ Set.Icc 0 (1 / 2)).Nonempty ∧
      m = 2 ∧ IsExteriorSeparatingFilter p 0 (1 / 2) A_sc ∧ Set.InjOn p.eval (spectrum ℝ A_sc) ∧
      Q2.IsUnitaryCols ∧
      Module.finrank ℝ (blockKrylovSubspace (Polynomial.aeval A_sc p) Q2 1) = 1 * 2 ∧
      Q1.IsUnitaryCols ∧
      Module.finrank ℝ (blockKrylovSubspace (Polynomial.aeval A_sc p) Q1 2) = 2 * 1 := by
  let d : Fin 4 → ℝ := ![-3, 1, 2, 5]
  let d_sc : Fin 4 → ℝ := ![-1, 0, 1 / 4, 1]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  let Q2 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i u ↦ if i.val = u.val then 1 else 0
  let Q1 : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ (![3 / 5, 4 / 5, 0, 0] : Fin 4 → ℝ) i
  refine ⟨A, Q2, Q1, ?_⟩; dsimp only
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)
  have hAsc_eq : affineRescaleMatrix (-3) 5 A = Matrix.diagonal d_sc := by
    rw [affineRescaleMatrix_def, spectralHalfWidth_def, spectralCenter_def]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, d, d_sc, Matrix.diagonal]
  have hspec_A : spectrum ℝ A = {-3, 1, 2, 5} := spectrum_diagonal_fin4 _ _ _ _
  have hspec_Asc : spectrum ℝ (affineRescaleMatrix (-3) 5 A) = {-1, 0, 1 / 4, 1} := by
    rw [hAsc_eq]; exact spectrum_diagonal_fin4 _ _ _ _
  have hm_eq : optimalFilterDegree 0 (1 / 2) (7 / 8) = 2 :=
    optimalFilterDegree_zero_half_seven_eighths
  obtain ⟨h1, h2, h3, h4, h5⟩ := chebyshevFilterPoly_zero_half_two_strict_order
  have hQ2_unit : Q2.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext u v
    fin_cases u <;> fin_cases v <;> simp [Q2, Matrix.mul_apply, Fin.sum_univ_four]
  have hQ1_unit : Q1.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext u v; fin_cases u; fin_cases v
    norm_num [Q1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Function.swap, Fin.sum_univ_four]
  refine ⟨hA, ?_, ⟨0, by rw [hspec_Asc]; simp, by norm_num⟩,
    ⟨1, by rw [hspec_Asc]; simp, by norm_num⟩, hm_eq, ?_, ?_, hQ2_unit, ?_, hQ1_unit, ?_⟩
  · rw [hspec_A]; rintro x (rfl | rfl | rfl | rfl) <;> norm_num
  · rw [hm_eq, isExteriorSeparatingFilter_iff]
    intro lam mu hlamA hlamI hmuA hmuI; rw [hspec_Asc] at hlamA hmuA
    have hlam_gt : 1 / 3 < |(chebyshevFilterPoly 0 (1 / 2) 2).eval lam| := by
      rcases hlamA with rfl | rfl | rfl | rfl
      · exfalso; norm_num [Set.mem_Icc] at hlamI
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h4
      · exfalso; norm_num [Set.mem_Icc] at hlamI
    have hmu_lt : |(chebyshevFilterPoly 0 (1 / 2) 2).eval mu| < 1 / 4 := by
      rcases hmuA with rfl | rfl | rfl | rfl <;>
        first | (rw [abs_lt]; constructor <;> linarith) | (exfalso; exact hmuI (by norm_num))
    linarith
  · rw [hm_eq, hspec_Asc]; intro x hx y hy hxy
    change (chebyshevFilterPoly 0 (1 / 2) 2).eval x =
      (chebyshevFilterPoly 0 (1 / 2) 2).eval y at hxy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;> first | rfl | exfalso; linarith
  · rw [blockKrylovSubspace_one, LinearMap.finrank_range_of_inj hQ2_unit.mulVecLin_injective,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · rw [hm_eq, hAsc_eq]
    let p2 := chebyshevFilterPoly 0 (1 / 2) 2
    let B := Polynomial.aeval (Matrix.diagonal d_sc) p2
    have hneq : p2.eval 0 - p2.eval (-1) ≠ 0 := by dsimp only [p2]; linarith
    have hQ2c : ∀ (c : Fin 2 → ℝ) (i : Fin 4),
        (Q2 *ᵥ c) i = if i = 0 then c 0 else if i = 1 then c 1 else 0 := fun c i ↦ by
      fin_cases i <;> simp [Q2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hQ1v : ∀ (γ : Fin 1 → ℝ) (i : Fin 4), (Q1 *ᵥ γ) i =
        if i = 0 then (3 / 5 : ℝ) * γ 0 else if i = 1 then (4 / 5 : ℝ) * γ 0 else 0 :=
      fun γ i ↦ by fin_cases i <;> simp [Q1, Matrix.mulVec, dotProduct]
    have hK2 : blockKrylovSubspace B Q1 2 = LinearMap.range Q2.mulVecLin := by
      rw [blockKrylovSubspace_succ B Q1 1, blockKrylovSubspace_one, pow_one]
      refine le_antisymm (sup_le ?_ ?_) ?_
      · rintro _ ⟨c, rfl⟩
        refine ⟨![(3 / 5 : ℝ) * c 0, (4 / 5 : ℝ) * c 0], ?_⟩
        ext i; rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hQ2c, hQ1v]
        fin_cases i <;> simp
      · rintro _ ⟨c, rfl⟩
        change (B * Q1) *ᵥ c ∈ LinearMap.range Q2.mulVecLin
        refine ⟨![p2.eval (-1) * ((3 / 5 : ℝ) * c 0), p2.eval 0 * ((4 / 5 : ℝ) * c 0)], ?_⟩
        ext i; rw [Matrix.mulVecLin_apply, hQ2c, ← Matrix.mulVec_mulVec]; dsimp only [B]
        rw [aeval_diagonal_mulVec]; dsimp only; rw [hQ1v]; fin_cases i <;> simp [d_sc]
      · rintro _ ⟨c, rfl⟩
        let δ : ℝ := p2.eval 0 - p2.eval (-1)
        let α₁ : Fin 1 → ℝ := fun _ ↦
          ((5 / 3 : ℝ) * p2.eval 0 * c 0 - (5 / 4 : ℝ) * p2.eval (-1) * c 1) / δ
        let α₂ : Fin 1 → ℝ := fun _ ↦ ((5 / 4 : ℝ) * c 1 - (5 / 3 : ℝ) * c 0) / δ
        have hlin : Q2 *ᵥ c = Q1 *ᵥ α₁ + (B * Q1) *ᵥ α₂ := by
          ext i; rw [Pi.add_apply, ← Matrix.mulVec_mulVec]; dsimp only [B]
          rw [aeval_diagonal_mulVec]; dsimp only; rw [hQ2c, hQ1v, hQ1v]; fin_cases i
          · dsimp only [d_sc, α₁, α₂, δ]
            simp only [Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero]; field_simp [hneq]; ring
          · dsimp only [d_sc, α₁, α₂, δ]
            simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
              Matrix.cons_val_zero]; field_simp [hneq]; ring
          · simp
          · simp
        change Q2 *ᵥ c ∈ _; rw [hlin]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨α₁, rfl⟩)
          (Submodule.mem_sup_right ⟨α₂, rfl⟩)
    rw [hK2, LinearMap.finrank_range_of_inj hQ2_unit.mulVecLin_injective,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end FilteredLanczosPipeline

end Papers.arxiv_2409_15053
