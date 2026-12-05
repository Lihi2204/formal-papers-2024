module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristian Kuznetsov, Eduard Tulchinskii,
   Laida Kushnareva, German Magai, Serguei Barannikov, Sergey Nikolenko, Irina Piontkovskaya,
   "Robust AI-Generated Text Detection by Restricted Embeddings", arXiv:2410.08113 (v1),
   https://arxiv.org/abs/2410.08113v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SampleSecondMoment
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subspace Explained Variance and $\alpha$-Residual Subspaces

This module formalizes the variance-decomposition framework of Appendix A.1 of Kuznetsov et al.,
*Robust AI-Generated Text Detection by Restricted Embeddings* (`arXiv:2410.08113v1`).

## Main declarations

- `Papers.arxiv_2410_08113.sampleMean`: sample mean
  $\boldsymbol{\mu} = \frac{1}{N} \sum_i \mathbf{x}_i$.
- `Papers.arxiv_2410_08113.centeredMatrix`: $N \times d$ centered data matrix $\bar{X}$.
- `Papers.arxiv_2410_08113.sampleCovMatrix`: sample covariance
  $\Sigma = \frac{1}{N} \bar{X}^T \bar{X}$.
- `Papers.arxiv_2410_08113.explainedVariance`: subspace explained variance
  $\mathrm{EV}^{\mathcal{D}}(S)$.
- `Papers.arxiv_2410_08113.explainedVariance_eq_sum_orthonormalBasis`: orthonormal basis sum.
- `Papers.arxiv_2410_08113.trace_centeredProj_sq_eq`: matrix trace identity
  $\mathrm{Tr}(\mathrm{Pr}(\bar{X})^T \mathrm{Pr}(\bar{X})) = N \cdot \mathrm{EV}^{\mathcal{D}}(S)$.
- `Papers.arxiv_2410_08113.relativeExplainedVariance`: relative explained variance
  $\mathrm{RV}^{\mathcal{D}}(S)$.
- `Papers.arxiv_2410_08113.relativeExplainedVariance_of_isotropic`: isotropic formula
  $\dim(S) / d$.
- `Papers.arxiv_2410_08113.IsAlphaResidualSubspace`: $\alpha$-residual subspace predicate.
- `Papers.arxiv_2410_08113.exists_alphaResidualSubspace_not_coordinate`: $\mathbb{R}^2$ witness
  showing an $\alpha$-residual subspace need not be spanned by standard basis vectors.

## Source correspondence

- `arXiv:2410.08113v1`, Appendix A.1: Definition 1
  (subspace explained variance), Equations `(4)`–`(7)`, Definition 2
  ($\alpha$-residual subspace), and the coordinate-vs-general residual subspace counterexample.

## Formalization Notes

- Equation `(4)` in `arXiv:2410.08113v1` writes
  $\mathrm{EV}^{\mathcal{D}}(S) = \mathrm{Tr}(\mathrm{Pr}(\bar{X})^T \mathrm{Pr}(\bar{X}))$,
  omitting the sample-size normalization factor $1/N$ present in Definition 1 and Equation `(6)`.
  We prove $\mathrm{Tr}(\mathrm{Pr}(\bar{X})^T \mathrm{Pr}(\bar{X})) =
  N \cdot \mathrm{EV}^{\mathcal{D}}(S)$ (`trace_centeredProj_sq_eq`) and provide a counterexample
  (`trace_centeredProj_sq_ne_explainedVariance_witness`).
- The orthonormal-basis remark after Equation `(5)` (`main.tex`, line 549) writes
  $V^T V = \mathbf{I}$ for the $k \times d$ row-basis matrix $V$ of Equation `(5)`; when $k < d$,
  orthonormality of rows is $V V^T = \mathbf{I}_k$ while $V^T V \ne \mathbf{I}_d$
  (`orthonormalRows_transpose_mul_ne_one_witness`).
-/

public section

namespace Papers.arxiv_2410_08113

open scoped InnerProductSpace RealInnerProductSpace Matrix BigOperators

section Definitions

variable {N d : ℕ}

/-- The empirical mean $\boldsymbol{\mu} = \frac{1}{N} \sum_{i=1}^N \mathbf{x}_i$ of a finite
dataset `X : Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sampleMean (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, X i

/-- Unfolding lemma for `sampleMean`. -/
theorem sampleMean_def (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleMean X = ((N : ℝ)⁻¹) • ∑ i : Fin N, X i := by rfl

/-- Bridge identifying `sampleMean X` with `TauCeti.finiteMean ℝ X`. -/
theorem sampleMean_eq_finiteMean (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleMean X = TauCeti.finiteMean ℝ X := by
  rw [sampleMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]

/-- The $N \times d$ row-wise centered data matrix $\bar{X}$ with entries
$\bar{X}_{i, j} = (\mathbf{x}_i - \boldsymbol{\mu})_j$. -/
noncomputable def centeredMatrix (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (X i - sampleMean X).ofLp j

/-- Unfolding lemma for `centeredMatrix`. -/
theorem centeredMatrix_def (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    centeredMatrix X = Matrix.of fun i j ↦ (X i - sampleMean X).ofLp j := by rfl

/-- Entrywise evaluation of `centeredMatrix`. -/
@[simp, grind =]
theorem centeredMatrix_apply (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (j : Fin d) :
    centeredMatrix X i j = (X i - sampleMean X).ofLp j := by rfl

/-- The $d \times d$ empirical covariance matrix $\Sigma = \frac{1}{N} \bar{X}^T \bar{X}$
of a finite dataset `X : Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sampleCovMatrix (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((N : ℝ)⁻¹) • ((centeredMatrix X)ᵀ * centeredMatrix X)

/-- Unfolding lemma for `sampleCovMatrix`. -/
theorem sampleCovMatrix_def (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix X = ((N : ℝ)⁻¹) • ((centeredMatrix X)ᵀ * centeredMatrix X) := by rfl

/-- Entrywise evaluation of `sampleCovMatrix`. -/
theorem sampleCovMatrix_apply (X : Fin N → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    sampleCovMatrix X j k =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (X i - sampleMean X).ofLp j * (X i - sampleMean X).ofLp k := by
  simp [sampleCovMatrix_def, Matrix.mul_apply]

/-- Bridge identifying `sampleCovMatrix X` with `Matrix.sampleCovariance (centeredMatrix X)ᵀ`. -/
theorem sampleCovMatrix_eq_sampleCovariance (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix X = Matrix.sampleCovariance (centeredMatrix X)ᵀ := by
  rw [sampleCovMatrix_def, Matrix.sampleCovariance_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Fintype.card_fin, one_div]

/-- Bridge identifying `sampleCovMatrix X` with `TauCeti.sampleSecondMoment` of centered rows. -/
theorem sampleCovMatrix_eq_sampleSecondMoment (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix X = TauCeti.sampleSecondMoment fun i j ↦ (X i - sampleMean X).ofLp j := by
  rw [sampleCovMatrix_eq_sampleCovariance, Matrix.sampleCovariance_eq_sampleSecondMoment]
  rfl

/-- The empirical covariance matrix is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_sampleCovMatrix (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (sampleCovMatrix X).IsHermitian := by
  ext i j
  simp [sampleCovMatrix_def, Matrix.mul_apply, mul_comm]

/-- The empirical covariance matrix is positive semidefinite. -/
theorem posSemidef_sampleCovMatrix (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (sampleCovMatrix X).PosSemidef := by
  have hgram : ((centeredMatrix X)ᴴ * centeredMatrix X).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (centeredMatrix X)
  have hnonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  simpa [sampleCovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hgram.smul hnonneg

/-- Directional sample variance $\mathcal{V}^{\mathcal{D}}(\mathbf{v}) =
\frac{1}{N} \sum_{i=1}^N \langle \mathbf{x}_i - \boldsymbol{\mu}, \mathbf{v} \rangle^2$
of a dataset `X` along a vector `v : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def directionalVariance (X : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ⟪X i - sampleMean X, v⟫ ^ 2

/-- Unfolding lemma for `directionalVariance`. -/
theorem directionalVariance_def (X : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    directionalVariance X v = ((N : ℝ)⁻¹) * ∑ i : Fin N, ⟪X i - sampleMean X, v⟫ ^ 2 := by rfl

/-- Directional sample variance is always nonnegative. -/
theorem directionalVariance_nonneg (X : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ directionalVariance X v := by
  rw [directionalVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Quadratic-form identity $\mathcal{V}^{\mathcal{D}}(\mathbf{v}) =
\langle \mathbf{v}, \Sigma \mathbf{v} \rangle$ expressing directional variance through the
empirical covariance matrix `sampleCovMatrix X`. -/
theorem directionalVariance_eq_inner_sampleCovMatrix (X : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    directionalVariance X v = ⟪v, (sampleCovMatrix X).toEuclideanLin v⟫ := by
  rw [directionalVariance_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hmul :
      star v.ofLp ⬝ᵥ ((sampleCovMatrix X).toEuclideanLin v).ofLp =
        ((N : ℝ)⁻¹) * (v.ofLp ⬝ᵥ (((centeredMatrix X)ᵀ * centeredMatrix X) *ᵥ v.ofLp)) := by
    simp [sampleCovMatrix_def, Matrix.toLpLin_apply, dotProduct_smul]
  rw [hmul]
  congr 1
  have hlhs :
      ∑ i : Fin N, ⟪X i - sampleMean X, v⟫ ^ 2 =
        ∑ i : Fin N, ∑ j : Fin d, ∑ k : Fin d,
          v.ofLp j * (X i - sampleMean X).ofLp j * (v.ofLp k * (X i - sampleMean X).ofLp k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply, sq]
    simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hrhs :
      v.ofLp ⬝ᵥ (((centeredMatrix X)ᵀ * centeredMatrix X) *ᵥ v.ofLp) =
        ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin N,
          v.ofLp j * ((X i - sampleMean X).ofLp j * (X i - sampleMean X).ofLp k * v.ofLp k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      centeredMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The **explained variance** $\mathrm{EV}^{\mathcal{D}}(S) =
\frac{1}{N} \sum_{i=1}^N \| \mathrm{Pr}_S(\mathbf{x}_i) - \mathrm{Pr}_S(\boldsymbol{\mu}) \|^2$
of a subspace `S : Submodule ℝ (EuclideanSpace ℝ (Fin d))` with respect to a dataset `X`, where
`S.starProjection` is the orthogonal projection onto `S`. -/
noncomputable def explainedVariance (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖S.starProjection (X i) - S.starProjection (sampleMean X)‖ ^ 2

/-- Unfolding lemma for `explainedVariance`. -/
theorem explainedVariance_def (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    explainedVariance X S =
      ((N : ℝ)⁻¹) * ∑ i : Fin N,
        ‖S.starProjection (X i) - S.starProjection (sampleMean X)‖ ^ 2 := by
  rfl

/-- Centered form of `explainedVariance`:
$\mathrm{EV}^{\mathcal{D}}(S) =
\frac{1}{N} \sum_{i=1}^N \| \mathrm{Pr}_S(\mathbf{x}_i - \boldsymbol{\mu}) \|^2$. -/
theorem explainedVariance_eq_centered (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    explainedVariance X S =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖S.starProjection (X i - sampleMean X)‖ ^ 2 := by
  simp [explainedVariance_def, map_sub]

/-- Subspace explained variance is always nonnegative. -/
theorem explainedVariance_nonneg (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    0 ≤ explainedVariance X S := by
  rw [explainedVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Explained variance of the trivial zero subspace is `0`. -/
@[simp]
theorem explainedVariance_bot (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    explainedVariance X ⊥ = 0 := by
  simp [explainedVariance_def]

/-- Total sample variance $\mathrm{Var}(\mathcal{D}) =
\frac{1}{N} \sum_{i=1}^N \| \mathbf{x}_i - \boldsymbol{\mu} \|^2$. -/
noncomputable def totalVariance (X : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖X i - sampleMean X‖ ^ 2

/-- Unfolding lemma for `totalVariance`. -/
theorem totalVariance_def (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalVariance X = ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖X i - sampleMean X‖ ^ 2 := by rfl

/-- Total sample variance equals the explained variance of the whole ambient space `⊤`. -/
theorem explainedVariance_top (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    explainedVariance X ⊤ = totalVariance X := by
  rw [explainedVariance_eq_centered, totalVariance_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htop :
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).starProjection (X i - sampleMean X) =
        X i - sampleMean X :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero trivial (fun _ _ ↦ by simp)
  rw [htop]

/-- Total sample variance equals the trace of `sampleCovMatrix X`. -/
theorem totalVariance_eq_trace_sampleCovMatrix (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalVariance X = (sampleCovMatrix X).trace := by
  rw [totalVariance_def, sampleCovMatrix_def, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    centeredMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (i : Fin N) _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun (j : Fin d) _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Total sample variance is always nonnegative. -/
theorem totalVariance_nonneg (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ totalVariance X := by
  rw [← explainedVariance_top]
  exact explainedVariance_nonneg X ⊤

/-- Pythagorean decomposition of total sample variance into a subspace `S` and its orthogonal
complement `Sᗮ`:
$\mathrm{EV}^{\mathcal{D}}(S) + \mathrm{EV}^{\mathcal{D}}(S^\perp) = \mathrm{Var}(\mathcal{D})$. -/
theorem explainedVariance_add_orthogonal (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    explainedVariance X S + explainedVariance X Sᗮ = totalVariance X := by
  rw [explainedVariance_eq_centered, explainedVariance_eq_centered, totalVariance_def,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (Submodule.norm_sq_eq_add_norm_sq_starProjection (X i - sampleMean X) S).symm

/-- Subspace explained variance never exceeds total sample variance. -/
theorem explainedVariance_le_totalVariance (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    explainedVariance X S ≤ totalVariance X := by
  linarith [explainedVariance_add_orthogonal X S, explainedVariance_nonneg X Sᗮ]

/-- Monotonicity of explained variance with respect to subspace inclusion `S₁ ≤ S₂`. -/
theorem explainedVariance_mono (X : Fin N → EuclideanSpace ℝ (Fin d))
    {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : S₁ ≤ S₂) :
    explainedVariance X S₁ ≤ explainedVariance X S₂ := by
  rw [explainedVariance_eq_centered, explainedVariance_eq_centered]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hproj : S₁.starProjection (S₂.starProjection (X i - sampleMean X)) =
      S₁.starProjection (X i - sampleMean X) :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_starProjection_of_le h _)
  have hnorm : ‖S₁.starProjection (S₂.starProjection (X i - sampleMean X))‖ ≤
      ‖S₂.starProjection (X i - sampleMean X)‖ := by
    have hle := Submodule.orthogonalProjectionOnto_norm_le (K := S₁)
    rw [Submodule.starProjection_apply]
    exact (S₁.orthogonalProjectionOnto.le_opNorm (S₂.starProjection (X i - sampleMean X))).trans
      (mul_le_of_le_one_left (norm_nonneg _) hle)
  rw [hproj] at hnorm
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])

end Definitions

section BasisAndMatrixFormulas

variable {N d k : ℕ}

/-- Orthonormal basis decomposition of subspace explained variance: for any orthonormal basis
`v : OrthonormalBasis (Fin k) ℝ S`,
$\mathrm{EV}^{\mathcal{D}}(S) = \sum_{j=1}^k \mathcal{V}^{\mathcal{D}}(v_j)$. -/
theorem explainedVariance_eq_sum_orthonormalBasis (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (v : OrthonormalBasis (Fin k) ℝ S) :
    explainedVariance X S =
      ∑ j : Fin k, directionalVariance X (v j : EuclideanSpace ℝ (Fin d)) := by
  rw [explainedVariance_eq_centered]
  simp_rw [directionalVariance_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : S.starProjection (X i - sampleMean X) =
      ∑ j : Fin k, ⟪(v j : EuclideanSpace ℝ (Fin d)), X i - sampleMean X⟫ •
        (v j : EuclideanSpace ℝ (Fin d)) := by
    rw [Submodule.starProjection_apply, v.orthogonalProjectionOnto_apply_eq_sum,
      Submodule.coe_sum]
    rfl
  rw [hproj, ← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, sum_inner]
  have horth : (∑ l : Fin k, ⟪⟪(v l : EuclideanSpace ℝ (Fin d)), X i - sampleMean X⟫ •
      (v l : EuclideanSpace ℝ (Fin d)), (v j : EuclideanSpace ℝ (Fin d))⟫) =
      ⟪(v j : EuclideanSpace ℝ (Fin d)), X i - sampleMean X⟫ := by
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        Submodule.norm_coe, v.orthonormal.norm_eq_one j]
      simp
    · intro l _ hlj
      rw [inner_smul_left, ← Submodule.coe_inner, v.orthonormal.inner_eq_zero hlj]
      simp
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [horth, real_inner_comm, sq]

/-- If a matrix `V : Matrix (Fin k) (Fin d) ℝ` has linearly independent rows
(`Function.Injective V.vecMul`), then its Gram matrix `V * Vᵀ` is invertible
(`IsUnit (V * Vᵀ)`). -/
theorem isUnit_mul_transpose_of_vecMul_injective {V : Matrix (Fin k) (Fin d) ℝ}
    (hV : Function.Injective V.vecMul) :
    IsUnit (V * Vᵀ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  suffices h0 : (x - y) = 0 from sub_eq_zero.mp h0
  have hmul0 : (V * Vᵀ) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdot : (x - y) ⬝ᵥ ((V * Vᵀ) *ᵥ (x - y)) = ((x - y) ᵥ* V) ⬝ᵥ ((x - y) ᵥ* V) := by
    have hlhs :
        (x - y) ⬝ᵥ ((V * Vᵀ) *ᵥ (x - y)) =
          ∑ a : Fin k, ∑ j : Fin d, ∑ b : Fin k,
            (x - y) a * (V a j * V b j) * (x - y) b := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hrhs :
        ((x - y) ᵥ* V) ⬝ᵥ ((x - y) ᵥ* V) =
          ∑ j : Fin d, ∑ a : Fin k, ∑ b : Fin k,
            ((x - y) a * V a j) * ((x - y) b * V b j) := by
      simp only [dotProduct, Matrix.vecMul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hnorm0 : ((x - y) ᵥ* V) ⬝ᵥ ((x - y) ᵥ* V) = 0 := by
    rw [← hdot, hmul0, dotProduct_zero]
  have hv0 : (x - y) ᵥ* V = 0 := dotProduct_self_eq_zero.mp hnorm0
  exact hV (hv0.trans (Matrix.zero_vecMul V).symm)

/-- For a full-row-rank basis matrix `V : Matrix (Fin k) (Fin d) ℝ` spanning a subspace `S`
(`S = LinearMap.range Vᵀ.toEuclideanLin`), the projection matrix `P_V = Vᵀ * (V * Vᵀ)⁻¹ * V`
implements the orthogonal projection `S.starProjection` on `EuclideanSpace ℝ (Fin d)`. -/
theorem toEuclideanLin_basisProjection_eq_starProjection {V : Matrix (Fin k) (Fin d) ℝ}
    (hV : Function.Injective V.vecMul)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hS : S = LinearMap.range Vᵀ.toEuclideanLin) :
    (Vᵀ * (V * Vᵀ)⁻¹ * V).toEuclideanLin =
      (S.starProjection : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) := by
  have hunit : IsUnit (V * Vᵀ) := isUnit_mul_transpose_of_vecMul_injective hV
  have hdet : IsUnit (V * Vᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  ext u : 1
  have hmem : (Vᵀ * (V * Vᵀ)⁻¹ * V).toEuclideanLin u ∈ S := by
    rw [hS]
    refine ⟨WithLp.toLp 2 (((V * Vᵀ)⁻¹ * V) *ᵥ u.ofLp), ?_⟩
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_).symm
  intro w hw
  rw [hS] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_sub]
  have hV_sub : V *ᵥ (u.ofLp - (Vᵀ * (V * Vᵀ)⁻¹ * V) *ᵥ u.ofLp) = 0 := by
    rw [Matrix.mulVec_sub]
    have hassoc : V *ᵥ ((Vᵀ * (V * Vᵀ)⁻¹ * V) *ᵥ u.ofLp) =
        (V * (Vᵀ * (V * Vᵀ)⁻¹ * V)) *ᵥ u.ofLp := by
      rw [Matrix.mulVec_mulVec]
    have hmat : V * (Vᵀ * (V * Vᵀ)⁻¹ * V) = V := by
      calc
        V * (Vᵀ * (V * Vᵀ)⁻¹ * V) = (V * Vᵀ) * (V * Vᵀ)⁻¹ * V := by
          simp [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin k) (Fin k) ℝ) * V := by
          rw [Matrix.mul_nonsing_inv _ hdet]
        _ = V := Matrix.one_mul V
    rw [hassoc, hmat, sub_self]
  have hdot : (Vᵀ *ᵥ c.ofLp) ⬝ᵥ (u.ofLp - (Vᵀ * (V * Vᵀ)⁻¹ * V) *ᵥ u.ofLp) =
      (V *ᵥ (u.ofLp - (Vᵀ * (V * Vᵀ)⁻¹ * V) *ᵥ u.ofLp)) ⬝ᵥ c.ofLp := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot, hV_sub, zero_dotProduct]

/-- Symmetry of the projection matrix `Vᵀ * (V * Vᵀ)⁻¹ * V`. -/
private theorem isSymm_basisProjection {V : Matrix (Fin k) (Fin d) ℝ} :
    (Vᵀ * (V * Vᵀ)⁻¹ * V).IsSymm := by
  have hgram_symm : (V * Vᵀ)ᵀ = V * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hgram_symm, Matrix.mul_assoc]

/-- Matrix trace identity for subspace explained variance: if `P = Vᵀ * (V * Vᵀ)⁻¹ * V` is the
projection matrix for a basis `V` of `S` and `X_proj = centeredMatrix X * P`, then
$\mathrm{Tr}(X_{\mathrm{proj}}^T X_{\mathrm{proj}}) = N \cdot \mathrm{EV}^{\mathcal{D}}(S)$. -/
theorem trace_centeredProj_sq_eq (X : Fin N → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin k) (Fin d) ℝ} (hV : Function.Injective V.vecMul)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hS : S = LinearMap.range Vᵀ.toEuclideanLin) :
    Matrix.trace ((centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V))ᵀ *
      (centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V))) =
      (N : ℝ) * explainedVariance X S := by
  by_cases hN : N = 0
  · subst hN
    simp [explainedVariance_def, Matrix.trace]
  · have hproj := toEuclideanLin_basisProjection_eq_starProjection hV hS
    have hsymm : (Vᵀ * (V * Vᵀ)⁻¹ * V).IsSymm := isSymm_basisProjection
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [explainedVariance_eq_centered, mul_inv_cancel_left₀ hNne]
    have hrow (i : Fin N) (j : Fin d) :
        (centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V)) i j =
          (S.starProjection (X i - sampleMean X)).ofLp j := by
      have hvec :
          ((Vᵀ * (V * Vᵀ)⁻¹ * V).toEuclideanLin (X i - sampleMean X)).ofLp j =
            (S.starProjection (X i - sampleMean X)).ofLp j :=
        congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun hproj (X i - sampleMean X))) j
      rw [← hvec]
      calc
        (centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V)) i j
          = ∑ m : Fin d, centeredMatrix X i m * (Vᵀ * (V * Vᵀ)⁻¹ * V) m j := Matrix.mul_apply
        _ = ∑ m : Fin d, (Vᵀ * (V * Vᵀ)⁻¹ * V) j m * centeredMatrix X i m := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have h := congrFun (congrFun hsymm j) m
              rw [Matrix.transpose_apply] at h
              rw [h, mul_comm]
        _ = ((Vᵀ * (V * Vᵀ)⁻¹ * V).toEuclideanLin (X i - sampleMean X)).ofLp j := by
              rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [centeredMatrix_apply, Matrix.row_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (i : Fin N) _ ↦ ?_
    have hdiag_i :
        (∑ j : Fin d,
          (centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V)) i j *
            (centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V)) i j) =
          ‖S.starProjection (X i - sampleMean X)‖ ^ 2 := by
      simp_rw [hrow i]
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun (j : Fin d) _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    exact hdiag_i

/-- Orthonormal row-matrix form of explained variance decomposition: when a `k × d` row-basis
matrix `V` has orthonormal rows (`V * Vᵀ = 1`), the subspace projection reduces to `Vᵀ * V` and
`explainedVariance` decomposes as the sum of directional variances along the rows of `V`. -/
theorem explainedVariance_eq_sum_orthonormalRows (X : Fin N → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin k) (Fin d) ℝ} (hVV : V * Vᵀ = 1)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hS : S = LinearMap.range Vᵀ.toEuclideanLin) :
    explainedVariance X S =
      ∑ j : Fin k, directionalVariance X (WithLp.toLp 2 (V j)) := by
  have hV : Function.Injective V.vecMul := by
    intro x y hxy
    change x ᵥ* V = y ᵥ* V at hxy
    have hmul : x - y = 0 := by
      calc
        x - y = (x - y) ᵥ* (V * Vᵀ) := by rw [hVV, Matrix.vecMul_one]
        _ = ((x - y) ᵥ* V) ᵥ* Vᵀ := (Matrix.vecMul_vecMul _ _ _).symm
        _ = (x ᵥ* V - y ᵥ* V) ᵥ* Vᵀ := by rw [Matrix.sub_vecMul]
        _ = 0 := by rw [hxy, sub_self, Matrix.zero_vecMul]
    exact sub_eq_zero.mp hmul
  have horth : Orthonormal ℝ (fun j : Fin k ↦ WithLp.toLp 2 (V j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hij := congrFun (congrFun hVV j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    simpa [dotProduct, eq_comm] using hij
  have hproj_eq : (Vᵀ * V).toEuclideanLin =
      (S.starProjection : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) := by
    have h1 := toEuclideanLin_basisProjection_eq_starProjection hV hS
    simpa [hVV] using h1
  rw [explainedVariance_eq_centered]
  simp_rw [directionalVariance_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx : S.starProjection (X i - sampleMean X) =
      ∑ j : Fin k, ⟪WithLp.toLp 2 (V j), X i - sampleMean X⟫ • WithLp.toLp 2 (V j) := by
    have hv : S.starProjection (X i - sampleMean X) =
        (Vᵀ * V).toEuclideanLin (X i - sampleMean X) :=
      (LinearMap.congr_fun hproj_eq (X i - sampleMean X)).symm
    rw [hv]
    ext a
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct,
      WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Matrix.row_apply, Matrix.mul_apply, Matrix.transpose_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hx, ← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, sum_inner]
  have hsum : (∑ l : Fin k, ⟪⟪WithLp.toLp 2 (V l), X i - sampleMean X⟫ •
      WithLp.toLp 2 (V l), WithLp.toLp 2 (V j)⟫) =
      ⟪WithLp.toLp 2 (V j), X i - sampleMean X⟫ := by
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        horth.norm_eq_one j]
      simp
    · intro l _ hlj
      rw [inner_smul_left, horth.inner_eq_zero hlj]
      simp
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [hsum, real_inner_comm, sq]

end BasisAndMatrixFormulas

section RelativeVarianceAndResidualSubspaces

variable {N d : ℕ}

/-- The **relative explained variance**
$\mathrm{RV}^{\mathcal{D}}(S) = \frac{\mathrm{EV}^{\mathcal{D}}(S)}{\mathrm{Var}(\mathcal{D})}$
of a subspace `S` with respect to a dataset `X`. -/
noncomputable def relativeExplainedVariance (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  explainedVariance X S / totalVariance X

/-- Unfolding lemma for `relativeExplainedVariance`. -/
theorem relativeExplainedVariance_def (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    relativeExplainedVariance X S = explainedVariance X S / totalVariance X := by rfl

/-- Relative explained variance is nonnegative. -/
theorem relativeExplainedVariance_nonneg (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    0 ≤ relativeExplainedVariance X S :=
  div_nonneg (explainedVariance_nonneg X S) (totalVariance_nonneg X)

/-- Relative explained variance is at most `1`. -/
theorem relativeExplainedVariance_le_one (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    relativeExplainedVariance X S ≤ 1 := by
  rcases eq_or_lt_of_le (totalVariance_nonneg X) with h0 | hpos
  · simp [relativeExplainedVariance_def, ← h0]
  · exact (div_le_one hpos).mpr (explainedVariance_le_totalVariance X S)

/-- Isotropic explained variance formula: if the empirical covariance matrix is isotropic
(`sampleCovMatrix X = σSq • 1`), then $\mathrm{EV}^{\mathcal{D}}(S) = \sigma^2 \cdot \dim(S)$. -/
theorem explainedVariance_of_isotropic (X : Fin N → EuclideanSpace ℝ (Fin d))
    {σSq : ℝ} (hiso : sampleCovMatrix X = σSq • (1 : Matrix (Fin d) (Fin d) ℝ))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    explainedVariance X S = σSq * (Module.finrank ℝ S : ℝ) := by
  let v := stdOrthonormalBasis ℝ S
  rw [explainedVariance_eq_sum_orthonormalBasis X S v]
  have hterm (j : Fin (Module.finrank ℝ S)) :
      directionalVariance X (v j : EuclideanSpace ℝ (Fin d)) = σSq := by
    rw [directionalVariance_eq_inner_sampleCovMatrix, hiso]
    have hlin : (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (v j : EuclideanSpace ℝ (Fin d)) = σSq • (v j : EuclideanSpace ℝ (Fin d)) := by
      ext i
      simp
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, Submodule.norm_coe,
      v.orthonormal.norm_eq_one j]
    simp
  simp [hterm, mul_comm]

/-- Isotropic relative explained variance formula: for an isotropic covariance matrix
`sampleCovMatrix X = σSq • 1` with `0 < σSq`,
$\mathrm{RV}^{\mathcal{D}}(S) = \frac{\dim(S)}{d}$. -/
theorem relativeExplainedVariance_of_isotropic
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    {σSq : ℝ} (hσ : 0 < σSq)
    (hiso : sampleCovMatrix X = σSq • (1 : Matrix (Fin d) (Fin d) ℝ))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    relativeExplainedVariance X S = (Module.finrank ℝ S : ℝ) / (d : ℝ) := by
  rw [relativeExplainedVariance_def, ← explainedVariance_top,
    explainedVariance_of_isotropic X hiso S, explainedVariance_of_isotropic X hiso ⊤,
    finrank_top, finrank_euclideanSpace_fin]
  exact mul_div_mul_left _ _ hσ.ne'

/-- A subspace `S` is an **$\alpha$-residual subspace** with respect to `X` iff
$\mathrm{RV}^{\mathcal{D}}(S) \le \alpha$. -/
def IsAlphaResidualSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  relativeExplainedVariance X S ≤ α

/-- Unfolding characterization of `IsAlphaResidualSubspace`. -/
@[simp, grind =]
theorem isAlphaResidualSubspace_iff (X : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsAlphaResidualSubspace X α S ↔ relativeExplainedVariance X S ≤ α := by rfl

/-- Multiplication form of `IsAlphaResidualSubspace` when total variance is strictly positive. -/
theorem isAlphaResidualSubspace_iff_explainedVariance_le {X : Fin N → EuclideanSpace ℝ (Fin d)}
    (hvar : 0 < totalVariance X) (α : ℝ) (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsAlphaResidualSubspace X α S ↔ explainedVariance X S ≤ α * totalVariance X := by
  rw [isAlphaResidualSubspace_iff, relativeExplainedVariance_def, div_le_iff₀ hvar]

/-- Geometric counterexample showing that an $\alpha$-residual subspace need not be spanned by
any subset of the standard basis: there exists a dataset in $\mathbb{R}^2$ admitting a
$1$-dimensional $0$-residual subspace (the anti-diagonal $\mathrm{span}\{(1, -1)\}$), whereas
every $1$-dimensional subspace spanned by a subset of the standard basis has relative explained
variance $1/2$ and hence fails to be $\alpha$-residual for every $\alpha < 1/2$. -/
theorem exists_alphaResidualSubspace_not_coordinate :
    ∃ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∃ R : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        Module.finrank ℝ R = 1 ∧ IsAlphaResidualSubspace X 0 R) ∧
      (∀ I : Finset (Fin 2),
        let R_coord := Submodule.span ℝ
          ((fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i) '' (I : Set (Fin 2)))
        Module.finrank ℝ R_coord = 1 →
        ∀ {α : ℝ}, α < 1 / 2 → ¬ IsAlphaResidualSubspace X α R_coord) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  have hmean : sampleMean X = 0 := by
    ext j
    fin_cases j <;> simp [sampleMean, X, x₀, x₁, Fin.sum_univ_two]
  have htot : totalVariance X = 2 := by
    rw [totalVariance_def]
    simp only [hmean, sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.norm_sq_eq, X, x₀, x₁]
    norm_num
  refine ⟨X, ?_, ?_⟩
  · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    refine ⟨ℝ ∙ u, ?_, ?_⟩
    · have hu : u ≠ 0 := by
        intro h
        have := congrFun (congrArg WithLp.ofLp h) 0
        simp [u] at this
      exact finrank_span_singleton hu
    · rw [isAlphaResidualSubspace_iff, relativeExplainedVariance_def, htot]
      have hev : explainedVariance X (ℝ ∙ u) = 0 := by
        rw [explainedVariance_eq_centered]
        have horth0 : x₀ ∈ (ℝ ∙ u)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
            EuclideanSpace.inner_eq_star_dotProduct]
          simp [x₀, u, dotProduct, Fin.sum_univ_two]
        have horth1 : x₁ ∈ (ℝ ∙ u)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
            EuclideanSpace.inner_eq_star_dotProduct]
          simp [x₁, u, dotProduct, Fin.sum_univ_two]
        have hp0 : (ℝ ∙ u).starProjection x₀ = 0 := by
          rw [Submodule.starProjection_apply]
          exact congrArg Subtype.val ((ℝ ∙ u).orthogonalProjectionOnto_eq_zero_iff.mpr horth0)
        have hp1 : (ℝ ∙ u).starProjection x₁ = 0 := by
          rw [Submodule.starProjection_apply]
          exact congrArg Subtype.val ((ℝ ∙ u).orthogonalProjectionOnto_eq_zero_iff.mpr horth1)
        simp [hmean, Fin.sum_univ_two, X, hp0, hp1]
      rw [hev]
      norm_num
  · intro I R_coord hrank α hα hres
    have hcard : I.card = 1 := by
      have hli : LinearIndependent ℝ
          (fun i : I ↦ EuclideanSpace.basisFun (Fin 2) ℝ i.1) :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.comp
          Subtype.val Subtype.val_injective
      have hsp : R_coord = Submodule.span ℝ
          (Set.range (fun i : I ↦ EuclideanSpace.basisFun (Fin 2) ℝ i.1)) := by
        dsimp [R_coord]
        congr 1
        ext y
        simp
      rw [hsp, finrank_span_eq_card hli, Fintype.card_coe] at hrank
      exact hrank
    rw [Finset.card_eq_one] at hcard
    obtain ⟨idx, rfl⟩ := hcard
    have hev_coord : explainedVariance X R_coord = 1 := by
      have hR : R_coord = ℝ ∙ EuclideanSpace.single idx (1 : ℝ) := by
        simp [R_coord, EuclideanSpace.basisFun_apply]
      rw [hR, explainedVariance_eq_centered]
      have hproj_single (v : EuclideanSpace ℝ (Fin 2)) :
          (ℝ ∙ EuclideanSpace.single idx (1 : ℝ)).starProjection v =
            (v.ofLp idx) • EuclideanSpace.single idx (1 : ℝ) := by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
          (Submodule.mem_span_singleton.mpr ⟨v.ofLp idx, rfl⟩) ?_
        intro w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
        fin_cases idx <;> simp [dotProduct, EuclideanSpace.single]
      have hnorm_single : ‖EuclideanSpace.single idx (1 : ℝ)‖ = 1 := by
        rw [PiLp.norm_single]
        norm_num
      rw [Fin.sum_univ_two]
      simp only [hmean, sub_zero, X, Matrix.cons_val_zero, Matrix.cons_val_one, hproj_single,
        norm_smul, Real.norm_eq_abs, hnorm_single, mul_one]
      fin_cases idx <;> simp [x₀, x₁] <;> norm_num
    rw [isAlphaResidualSubspace_iff, relativeExplainedVariance_def, hev_coord, htot] at hres
    linarith

end RelativeVarianceAndResidualSubspaces

section SourceErrata

/-- Counterexample showing that the unnormalized trace $\mathrm{Tr}(\mathrm{Pr}(\bar{X})^T
\mathrm{Pr}(\bar{X}))$ differs from $\mathrm{EV}^{\mathcal{D}}(S)$ by the sample-size factor
$N$: for the 2-point dataset `X = ![![1, 0], ![-1, 0]]` in $\mathbb{R}^2$ and
`S = span {e₀}`, `Tr(Pr(X̄)ᵀ Pr(X̄)) = 2 ≠ 1 = EV^D(S)`. -/
theorem trace_centeredProj_sq_ne_explainedVariance_witness :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.range Vᵀ.toEuclideanLin
    Matrix.trace ((centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V))ᵀ *
      (centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V))) = 2 ∧
    explainedVariance X S = 1 ∧
    Matrix.trace ((centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V))ᵀ *
      (centeredMatrix X * (Vᵀ * (V * Vᵀ)⁻¹ * V))) ≠ explainedVariance X S := by
  intro X V S
  have hV : Function.Injective V.vecMul := by
    intro x y hxy
    ext i
    fin_cases i
    have h0 := congrFun hxy 0
    simpa [Matrix.vecMul, dotProduct, V] using h0
  have hVV : V * Vᵀ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply]
  have hmean : sampleMean X = 0 := by
    ext j
    fin_cases j <;> simp [sampleMean, X, Fin.sum_univ_two]
  have hev : explainedVariance X S = 1 := by
    rw [explainedVariance_eq_sum_orthonormalRows X hVV rfl, Fin.sum_univ_one,
      directionalVariance_def]
    simp only [hmean, sub_zero, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, V, Matrix.of_apply]
    norm_num
  have htr := trace_centeredProj_sq_eq X hV (S := S) rfl
  rw [hev, mul_one] at htr
  refine ⟨by linarith, hev, by linarith⟩

/-- Counterexample showing that a `1 × 2` row-basis matrix `V` with orthonormal rows
(`V * Vᵀ = 1`) does not satisfy `Vᵀ * V = 1`. -/
theorem orthonormalRows_transpose_mul_ne_one_witness :
    let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    V * Vᵀ = 1 ∧ Vᵀ * V ≠ 1 := by
  intro V
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply]
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [V, Matrix.mul_apply] at h11

end SourceErrata

end Papers.arxiv_2410_08113
