module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biao Chen, Joshua Kortje, "Divergence
   Maximizing Linear Projection for Supervised Dimension Reduction", arXiv:2408.05827,
   https://arxiv.org/abs/2408.05827, DOI: https://doi.org/10.1109/tit.2025.3528340. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LQFactorization
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2408_05827.Defs

import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multiclass LDA and Pairwise Divergence Preservation (`arxiv-2408.05827`, Section 6)

Formalization of Section 6 of Chen and Kortje, *Divergence Maximizing Linear Projection for
Supervised Dimension Reduction* (`arXiv:2408.05827`, DOI `10.1109/tit.2025.3528340`), under
standard Lean axioms on top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main results

* `Papers.arxiv_2408_05827.inv_mulVec_sub_mem_multiclassKldSubspace`: every pairwise LDA
  direction `Σ⁻¹ (μ_j - μ_i)` belongs to `S_KLD = multiclassKldSubspace hK μ Σ` (Step 1).
* `Papers.arxiv_2408_05827.klDiv_projectedGaussian_same_cov_eq_of_mem_range_transpose` and
  `Papers.arxiv_2408_05827.chernoffInfo_projectedGaussian_same_cov_eq_of_mem_range_transpose`:
  any full-row-rank projection matrix whose row space contains `Σ⁻¹ (μ_j - μ_i)` preserves both
  the KL divergence and Chernoff information between common-covariance Gaussians `N(μ_i, Σ)` and
  `N(μ_j, Σ)`.
* `Papers.arxiv_2408_05827.whitenedCov_scatterBetween_eq_scatterBetween`,
  `Papers.arxiv_2408_05827.isPencilEigenpair_scatterBetween_iff`, and
  `Papers.arxiv_2408_05827.multiclassKldSubspace_eq_multiclassLdaSubspace`: whitening by
  `Σ⁻¹/²` converts the pencil `(S_μ, Σ)` to `S_γ = Σ⁻¹/² S_μ Σ⁻¹/²`, identifying `S_KLD = S_LDA`
  unconditionally for all `0 < K` and `Σ.PosDef` (Step 2).
* `Papers.arxiv_2408_05827.finrank_multiclassLdaSubspace_eq_rank`: `dim S_LDA = rank S_μ` (and
  equals `K - 1` when `rank S_μ = K - 1`).
* `Papers.arxiv_2408_05827.pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range`:
  Theorem `thm:K` for any projection matrix whose row space contains `S_LDA`.
* `Papers.arxiv_2408_05827.exists_projection_multiclassLda_preserving_pairwise_klDiv_chernoffInfo`
  and `Papers.arxiv_2408_05827.exists_pencilEigenProjection_preserving_pairwise_klDiv_ci`:
  constructs both an orthonormal-row projection and a `Σ`-orthonormal generalized-eigenvector
  projection onto `S_LDA` preserving all pairwise KLDs and Chernoff informations.
* `Papers.arxiv_2408_05827.hasFDerivAt_rayleigh_scatterBetween_zero_iff_isPencilEigenpair` and
  `Papers.arxiv_2408_05827.exists_isPencilEigenpair_max_rayleigh_on_orthogonal`: generalized
  Rayleigh quotient characterization (`eq:Kclass`) connecting nonzero generalized eigenvectors of
  `(S_μ, Σ)` to stationary points and sequential constrained maxima of `⟪w, S_μ w⟫ / ⟪w, Σ w⟫`.

## Source correspondence

* `arxiv.tex`: Section 6, Step 1, Step 2, and `\label{eq:CI}` (Section 3.1).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set PaperLib
open scoped ENNReal Matrix RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2408_05827

/-! ### 1. Centered means, scatter algebra, and Step 1 (`S_KLD`) -/

section Step1

/-- Centered class means sum to zero whenever `0 < K`. -/
theorem sum_sub_classMeanAvg {ι : Type*} {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) :
    ∑ k : Fin K, (μ k - classMeanAvg μ) = 0 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ K,
    classMeanAvg_def, smul_smul, mul_inv_cancel₀ hKne, one_smul, sub_self]

/-- Linear maps commute with `classMeanAvg`. -/
theorem classMeanAvg_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (B : Matrix κ ι ℝ) (μ : Fin K → EuclideanSpace ℝ ι) :
    classMeanAvg (fun k ↦ B.toEuclideanLin (μ k)) = B.toEuclideanLin (classMeanAvg μ) := by
  simp [classMeanAvg_def, map_smul, map_sum]

private theorem inv_mulVec_sub_zero_mem_multiclassKldSubspace {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : ℕ} (hK : 0 < K) (μ : Fin K → EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (k : Fin K) :
    S⁻¹.toEuclideanLin (μ k - μ ⟨0, hK⟩) ∈ multiclassKldSubspace hK μ S := by
  rw [multiclassKldSubspace_def]
  by_cases hk0 : k.1 = 0
  · have hk : k = ⟨0, hK⟩ := Fin.ext hk0
    rw [hk, sub_self, map_zero]
    exact Submodule.zero_mem _
  · let m : Fin (K - 1) := ⟨k.1 - 1, by omega⟩
    have hm : (⟨m.1 + 1, by omega⟩ : Fin K) = k := by
      ext
      dsimp [m]
      omega
    refine Submodule.subset_span ?_
    refine ⟨m, ?_⟩
    dsimp only
    rw [hm]

/-- **Step 1 of `thm:K`**: every pairwise LDA direction `S⁻¹ (μ_j - μ_i)` lies in `S_KLD`. -/
theorem inv_mulVec_sub_mem_multiclassKldSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : 0 < K) (μ : Fin K → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i j : Fin K) :
    S⁻¹.toEuclideanLin (μ j - μ i) ∈ multiclassKldSubspace hK μ S := by
  have hsub : μ j - μ i = (μ j - μ ⟨0, hK⟩) - (μ i - μ ⟨0, hK⟩) := by abel
  rw [hsub, map_sub]
  exact Submodule.sub_mem _
    (inv_mulVec_sub_zero_mem_multiclassKldSubspace hK μ S j)
    (inv_mulVec_sub_zero_mem_multiclassKldSubspace hK μ S i)

/-- `multiclassKldSubspace` equals the span of all pairwise LDA differences
`S⁻¹ (μ_j - μ_i)`. -/
theorem multiclassKldSubspace_eq_span_all_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : 0 < K) (μ : Fin K → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multiclassKldSubspace hK μ S =
      Submodule.span ℝ
        {v : EuclideanSpace ℝ ι | ∃ i j : Fin K, v = S⁻¹.toEuclideanLin (μ j - μ i)} := by
  apply le_antisymm
  · rw [multiclassKldSubspace_def, Submodule.span_le]
    rintro v ⟨k, rfl⟩
    exact Submodule.subset_span ⟨⟨0, hK⟩, ⟨k.1 + 1, by omega⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro v ⟨i, j, rfl⟩
    exact inv_mulVec_sub_mem_multiclassKldSubspace hK μ S i j

end Step1

/-! ### 2. Pairwise KLD and Chernoff information preservation under common covariance -/

section PairwiseDivergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem inner_toEuclideanLin_eq_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (x y : EuclideanSpace ℝ m) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    dotProduct, mul_comm]

/-- Invariance of the Mahalanobis quadratic form when `S⁻¹ (μ₂ - μ₁)` lies in the row space of
`A` (i.e., `LinearMap.range Aᵀ.toEuclideanLin`). -/
theorem inner_inv_projected_eq_of_mem_range_transpose (A : Matrix κ ι ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hASA : (A * S * Aᵀ).PosDef)
    (hmem : S⁻¹.toEuclideanLin (μ₂ - μ₁) ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    ⟪A.toEuclideanLin μ₂ - A.toEuclideanLin μ₁,
        (A * S * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin μ₂ - A.toEuclideanLin μ₁)⟫_ℝ =
      ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ := by
  rcases hmem with ⟨c, hc⟩
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hASA_det : IsUnit (A * S * Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det (A * S * Aᵀ)).mp hASA.isUnit
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hASA_inv_mul : (A * S * Aᵀ)⁻¹ * (A * S * Aᵀ) = 1 :=
    Matrix.nonsing_inv_mul (A * S * Aᵀ) hASA_det
  have hdiff : (S * Aᵀ).toEuclideanLin c = μ₂ - μ₁ := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hc, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, hS_mul_inv, Matrix.toLpLin_one, LinearMap.id_apply]
  have hAdiff : (A * S * Aᵀ).toEuclideanLin c = A.toEuclideanLin (μ₂ - μ₁) := by
    rw [Matrix.mul_assoc, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, hdiff]
  have hc_eq : (A * S * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin (μ₂ - μ₁)) = c := by
    rw [← hAdiff, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hASA_inv_mul,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [← map_sub, hc_eq]
  have hadj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [← LinearMap.adjoint_inner_right, hadj, hc]

/-- **Pairwise KLD preservation (`lem:LDA` / `thm:K` Step 1)**: if `(A * S * Aᵀ).PosDef` and
`S⁻¹ (μ₂ - μ₁)` lies in the row space of `A`, then `projectedGaussian A` preserves the KLD. -/
theorem klDiv_projectedGaussian_same_cov_eq_of_mem_range_transpose (A : Matrix κ ι ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hASA : (A * S * Aᵀ).PosDef)
    (hmem : S⁻¹.toEuclideanLin (μ₂ - μ₁) ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    InformationTheory.klDiv (projectedGaussian A μ₁ S) (projectedGaussian A μ₂ S) =
      InformationTheory.klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) := by
  rw [projectedGaussian_eq A μ₁ hS.posSemidef, projectedGaussian_eq A μ₂ hS.posSemidef,
    InformationTheory.klDiv_multivariateGaussian_same_cov _ _ hASA,
    InformationTheory.klDiv_multivariateGaussian_same_cov _ _ hS,
    inner_inv_projected_eq_of_mem_range_transpose A μ₁ μ₂ hS hASA hmem]

private theorem multivariateGaussian_ac_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    (μ₁ μ₂ : EuclideanSpace ℝ m) {S : Matrix m m ℝ} (hS : S.PosDef) :
    multivariateGaussian μ₁ S ≪ multivariateGaussian μ₂ S := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ₁,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ₂]
  refine (MeasureTheory.withDensity_absolutelyContinuous _ _).trans ?_
  refine MeasureTheory.withDensity_absolutelyContinuous'
    (TauCeti.Probability.measurable_multivariateGaussianPDF μ₂ S).aemeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦
    (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos μ₂ x).ne'

private lemma hellingerIntegral_multivariateGaussian_same_cov {m : Type*} [Fintype m]
    [DecidableEq m] {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : EuclideanSpace ℝ m) {S : Matrix m m ℝ} (hS : S.PosDef) :
    InformationTheory.hellingerIntegral s (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      ENNReal.ofReal (Real.exp (-(1 / 2) * s * (1 - s) *
        ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hdet : 0 < S.det := hS.det_pos
  have hac₂ : multivariateGaussian μ₂ S ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ₂]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  rw [InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul hac₂ hs.1 hs.2]
  let μm : EuclideanSpace ℝ m := s • μ₁ + (1 - s) • μ₂
  have hsymm : ∀ a b : EuclideanSpace ℝ m,
      ⟪a, S⁻¹.toEuclideanLin b⟫_ℝ = ⟪b, S⁻¹.toEuclideanLin a⟫_ℝ := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change (S⁻¹ *ᵥ b.ofLp) ⬝ᵥ a.ofLp = (S⁻¹ *ᵥ a.ofLp) ⬝ᵥ b.ofLp
    have hST : S⁻¹ᵀ = S⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
    rw [dotProduct_comm (S⁻¹ *ᵥ b.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hST]
  have hquad : ∀ x : EuclideanSpace ℝ m,
      s * ⟪x - μ₁, S⁻¹.toEuclideanLin (x - μ₁)⟫_ℝ +
          (1 - s) * ⟪x - μ₂, S⁻¹.toEuclideanLin (x - μ₂)⟫_ℝ =
        ⟪x - μm, S⁻¹.toEuclideanLin (x - μm)⟫_ℝ +
          s * (1 - s) * ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ := fun x ↦ by
    set u := x - μm
    set d := μ₂ - μ₁
    have h1 : x - μ₁ = u + (1 - s) • d := by
      dsimp [u, d, μm]; module
    have h2 : x - μ₂ = u + (-s) • d := by
      dsimp [u, d, μm]; module
    rw [h1, h2, map_add, map_add, map_smul, map_smul,
      inner_add_left, inner_add_right, inner_add_right,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hsymm d u]
    simp only [RCLike.conj_to_real]
    ring
  have hpt : ∀ x : EuclideanSpace ℝ m,
      TauCeti.Probability.multivariateGaussianPDF μ₁ S x ^ s *
          TauCeti.Probability.multivariateGaussianPDF μ₂ S x ^ (1 - s) =
        ENNReal.ofReal (Real.exp (-(1 / 2) * s * (1 - s) *
            ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ)) *
          TauCeti.Probability.multivariateGaussianPDF μm S x := fun x ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [ENNReal.ofReal_rpow_of_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet μ₁ x),
      ENNReal.ofReal_rpow_of_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet μ₂ x),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₁ S x) _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    set C : ℝ := (2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    have hC : 0 < C := by positivity
    rw [Real.mul_rpow hC.le (Real.exp_pos _).le, Real.mul_rpow hC.le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    have hCpow : C ^ s * C ^ (1 - s) = C := by
      rw [← Real.rpow_add hC, add_sub_cancel, Real.rpow_one]
    calc C ^ s * Real.exp (-⟪x - μ₁, S⁻¹.toEuclideanLin (x - μ₁)⟫_ℝ / 2 * s) *
          (C ^ (1 - s) * Real.exp (-⟪x - μ₂, S⁻¹.toEuclideanLin (x - μ₂)⟫_ℝ / 2 * (1 - s)))
        = (C ^ s * C ^ (1 - s)) *
            Real.exp (-⟪x - μ₁, S⁻¹.toEuclideanLin (x - μ₁)⟫_ℝ / 2 * s +
              -⟪x - μ₂, S⁻¹.toEuclideanLin (x - μ₂)⟫_ℝ / 2 * (1 - s)) := by
          rw [Real.exp_add]; ring
      _ = C * Real.exp (-(1 / 2) * s * (1 - s) * ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ +
            -⟪x - μm, S⁻¹.toEuclideanLin (x - μm)⟫_ℝ / 2) := by
          rw [hCpow]; congr 2; linarith [hquad x]
      _ = Real.exp (-(1 / 2) * s * (1 - s) * ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ) *
            (C * Real.exp (-⟪x - μm, S⁻¹.toEuclideanLin (x - μm)⟫_ℝ / 2)) := by
          rw [Real.exp_add]; ring
  have hae : (fun x ↦ (multivariateGaussian μ₁ S).rnDeriv volume x ^ s *
        (multivariateGaussian μ₂ S).rnDeriv volume x ^ (1 - s)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (Real.exp (-(1 / 2) * s * (1 - s) *
          ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ)) *
        TauCeti.Probability.multivariateGaussianPDF μm S x := by
    filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS μ₁,
      TauCeti.Probability.rnDeriv_multivariateGaussian hS μ₂] with x h₁ h₂
    rw [h₁, h₂, hpt x]
  rw [lintegral_congr_ae hae, lintegral_const_mul _
    (TauCeti.Probability.measurable_multivariateGaussianPDF μm S)]
  have hint : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF μm S x ∂volume = 1 := by
    have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hS μm
    have h1 : (multivariateGaussian μm S) Set.univ = 1 := measure_univ
    rw [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  rw [hint, mul_one]

/-- **Closed-form Chernoff information under common covariance (`eq:CI`)**:
`C(N(μ₁, S), N(μ₂, S)) = 8⁻¹ * ⟪μ₂ - μ₁, S⁻¹ (μ₂ - μ₁)⟫`. -/
theorem chernoffInfo_multivariateGaussian_same_cov (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    chernoffInfo (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      ENNReal.ofReal (8⁻¹ * ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ) := by
  let P₁ := multivariateGaussian μ₁ S
  let P₂ := multivariateGaussian μ₂ S
  let Q : ℝ := ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫_ℝ
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q]
    rw [inner_toEuclideanLin_eq_dotProduct]
    have hdot := hS.inv.posSemidef.dotProduct_mulVec_nonneg (μ₂ - μ₁).ofLp
    simpa only [star_trivial] using hdot
  have hP₁₂ : P₁ ≪ P₂ := multivariateGaussian_ac_of_posDef μ₁ μ₂ hS
  have hP₂₁ : P₂ ≪ P₁ := multivariateGaussian_ac_of_posDef μ₂ μ₁ hS
  have hIoo_eval : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (-ENNReal.log (InformationTheory.hellingerIntegral s P₁ P₂)).toENNReal =
        ENNReal.ofReal (2⁻¹ * s * (1 - s) * Q) := by
    intro s hs
    have h_hi : InformationTheory.hellingerIntegral s P₁ P₂ =
        ENNReal.ofReal (Real.exp (-(1 / 2) * s * (1 - s) * Q)) :=
      hellingerIntegral_multivariateGaussian_same_cov hs μ₁ μ₂ hS
    have hexp_pos : 0 < Real.exp (-(1 / 2) * s * (1 - s) * Q) := Real.exp_pos _
    rw [h_hi, ENNReal.log_ofReal_of_pos hexp_pos, Real.log_exp]
    have hneg_eq : -((-(1 / 2) * s * (1 - s) * Q : ℝ) : EReal) =
        ((2⁻¹ * s * (1 - s) * Q : ℝ) : EReal) := by
      rw [← EReal.coe_neg]
      congr 1
      ring
    rw [hneg_eq]
    exact EReal.real_coe_toENNReal _
  rw [chernoffInfo_def]
  apply le_antisymm
  · refine iSup₂_le fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have h0 : InformationTheory.hellingerIntegral 0 P₁ P₂ = 1 :=
        InformationTheory.hellingerIntegral_zero_eq_one_iff.mpr hP₂₁
      change (-ENNReal.log (InformationTheory.hellingerIntegral 0 P₁ P₂)).toENNReal ≤ _
      rw [h0]
      simp
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · have h1 : InformationTheory.hellingerIntegral 1 P₁ P₂ = 1 := by
          have : IsProbabilityMeasure P₁ :=
            inferInstanceAs (IsProbabilityMeasure (multivariateGaussian μ₁ S))
          have : IsProbabilityMeasure P₂ :=
            inferInstanceAs (IsProbabilityMeasure (multivariateGaussian μ₂ S))
          have : P₁.HaveLebesgueDecomposition P₂ :=
            MeasureTheory.Measure.haveLebesgueDecomposition_of_finiteMeasure
          rw [InformationTheory.hellingerIntegral_one_of_ac hP₁₂, measure_univ]
        change (-ENNReal.log (InformationTheory.hellingerIntegral 1 P₁ P₂)).toENNReal ≤ _
        rw [h1]
        simp
      · rw [hIoo_eval s ⟨hs0, hs1⟩]
        refine ENNReal.ofReal_le_ofReal ?_
        have hquad : s * (1 - s) ≤ (4 : ℝ)⁻¹ := by nlinarith [sq_nonneg (s - 2⁻¹)]
        have hmul : 2⁻¹ * s * (1 - s) ≤ 8⁻¹ := by linarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul hQ_nonneg
  · have hhalf : (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hhalf_oo : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine le_trans ?_ (le_iSup₂ (f := fun s _ ↦
      (-ENNReal.log (InformationTheory.hellingerIntegral s P₁ P₂)).toENNReal) (2⁻¹ : ℝ) hhalf)
    rw [hIoo_eval (2⁻¹ : ℝ) hhalf_oo]
    refine le_of_eq ?_
    congr 1
    dsimp [Q]
    ring

/-- **Pairwise Chernoff information preservation (`thm:K` Step 1)**: if `(A * S * Aᵀ).PosDef`
and `S⁻¹ (μ₂ - μ₁)` lies in the row space of `A`, then `projectedGaussian A` preserves
`chernoffInfo`. -/
theorem chernoffInfo_projectedGaussian_same_cov_eq_of_mem_range_transpose (A : Matrix κ ι ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hASA : (A * S * Aᵀ).PosDef)
    (hmem : S⁻¹.toEuclideanLin (μ₂ - μ₁) ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    chernoffInfo (projectedGaussian A μ₁ S) (projectedGaussian A μ₂ S) =
      chernoffInfo (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) := by
  rw [projectedGaussian_eq A μ₁ hS.posSemidef, projectedGaussian_eq A μ₂ hS.posSemidef,
    chernoffInfo_multivariateGaussian_same_cov _ _ hASA,
    chernoffInfo_multivariateGaussian_same_cov _ _ hS,
    inner_inv_projected_eq_of_mem_range_transpose A μ₁ μ₂ hS hASA hmem]

/-- Any full-row-rank projection matrix whose row space contains `multiclassKldSubspace`
preserves all pairwise KL divergences and Chernoff informations. -/
theorem pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_multiclassKldSubspace_le
    {K : ℕ} (hK : 0 < K) (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {A : Matrix κ ι ℝ} (hASA : (A * S * Aᵀ).PosDef)
    (hle : multiclassKldSubspace hK μ S ≤ LinearMap.range Aᵀ.toEuclideanLin) :
    ∀ i j : Fin K,
      InformationTheory.klDiv (projectedGaussian A (μ i) S) (projectedGaussian A (μ j) S) =
        InformationTheory.klDiv (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) ∧
      chernoffInfo (projectedGaussian A (μ i) S) (projectedGaussian A (μ j) S) =
        chernoffInfo (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) := by
  intro i j
  have hmem : S⁻¹.toEuclideanLin (μ j - μ i) ∈ LinearMap.range Aᵀ.toEuclideanLin :=
    hle (inv_mulVec_sub_mem_multiclassKldSubspace hK μ S i j)
  exact ⟨klDiv_projectedGaussian_same_cov_eq_of_mem_range_transpose A (μ i) (μ j) hS hASA hmem,
    chernoffInfo_projectedGaussian_same_cov_eq_of_mem_range_transpose A (μ i) (μ j) hS hASA hmem⟩

end PairwiseDivergence

/-! ### 3. Whitening equivalence and `S_KLD = S_LDA` (Step 2, `eq:LDAKLD`) -/

section Step2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mul_vecMulVec_mul_transpose {m : Type*} [Fintype m]
    (B : Matrix m m ℝ) (x : m → ℝ) :
    B * Matrix.vecMulVec x x * Bᵀ = Matrix.vecMulVec (B *ᵥ x) (B *ᵥ x) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Step 2 scatter identity**: whitening `S_μ = scatterBetween μ` yields `S_γ = scatterBetween γ`
for whitened means `γ_k = S⁻¹/² μ_k`. -/
theorem whitenedCov_scatterBetween_eq_scatterBetween {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    whitenedCov S (scatterBetween μ) =
      scatterBetween (fun k ↦ (Matrix.posDefInvSqrt S).toEuclideanLin (μ k)) := by
  have hRinv_symm : (Matrix.posDefInvSqrt S)ᵀ = Matrix.posDefInvSqrt S := by
    rw [Matrix.posDefInvSqrt_def, Matrix.transpose_nonsing_inv, (Matrix.isSymm_covSqrt S).eq]
  rw [whitenedCov_def, scatterBetween_def, scatterBetween_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [classMeanAvg_map (Matrix.posDefInvSqrt S) μ, ← map_sub]
  nth_rw 2 [← hRinv_symm]
  rw [mul_vecMulVec_mul_transpose (Matrix.posDefInvSqrt S) (μ k - classMeanAvg μ).ofLp,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- Generalized eigenpairs of `(A, S)` correspond bijectively via `v = S¹/² w` to eigenpairs of
`whitenedCov S A = S⁻¹/² A S⁻¹/²`. -/
theorem isPencilEigenpair_whitenedCov_iff (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (lam : ℝ) (w : ι → ℝ) :
    Matrix.IsPencilEigenpair A S lam w ↔
      Matrix.IsPencilEigenpair (whitenedCov S A) 1 lam (Matrix.covSqrt S *ᵥ w) := by
  let R := Matrix.covSqrt S
  let Rinv := Matrix.posDefInvSqrt S
  have hRRinv : R * Rinv = 1 := hS.covSqrt_mul_posDefInvSqrt
  have hRinvR : Rinv * R = 1 := hS.posDefInvSqrt_mul_covSqrt
  have hRR : R * R = S := hS.posSemidef.covSqrt_mul_self
  have hne : w ≠ 0 ↔ R *ᵥ w ≠ 0 := by
    constructor
    · intro hw hRw
      apply hw
      have h := congrArg (Rinv *ᵥ ·) hRw
      rwa [Matrix.mulVec_mulVec, hRinvR, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    · intro hRw hw
      exact hRw (by rw [hw, Matrix.mulVec_zero])
  have heq : A *ᵥ w = lam • (S *ᵥ w) ↔
      whitenedCov S A *ᵥ (R *ᵥ w) = lam • ((1 : Matrix ι ι ℝ) *ᵥ (R *ᵥ w)) := by
    rw [whitenedCov_def, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (Rinv * A) Rinv R, hRinvR, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hRS : Rinv *ᵥ (S *ᵥ w) = R *ᵥ w := by
      rw [Matrix.mulVec_mulVec, ← hRR, ← Matrix.mul_assoc, hRinvR, Matrix.one_mul]
    constructor
    · intro h
      rw [h, Matrix.mulVec_smul, hRS]
    · intro h
      have h' := congrArg (R *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec, Matrix.mulVec_smul,
        ← hRS, Matrix.mulVec_mulVec, hRRinv, Matrix.one_mulVec] at h'
      exact h'
  rw [Matrix.isPencilEigenpair_iff, Matrix.isPencilEigenpair_iff, hne, heq]

/-- **Step 2 eigenpair correspondence**: `(lam, w)` is a generalized eigenpair of `(S_μ, S)` iff
`v = S¹/² w` is an eigenpair of `S_γ = whitenedCov S (scatterBetween μ)` with eigenvalue `lam`. -/
theorem isPencilEigenpair_scatterBetween_iff {K : ℕ} (μ : Fin K → EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (lam : ℝ) (w : EuclideanSpace ℝ ι) :
    Matrix.IsPencilEigenpair (scatterBetween μ) S lam w.ofLp ↔
      Matrix.IsPencilEigenpair (whitenedCov S (scatterBetween μ)) 1 lam
        ((Matrix.covSqrt S).toEuclideanLin w).ofLp := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  exact isPencilEigenpair_whitenedCov_iff (scatterBetween μ) hS lam w.ofLp

/-- Under `S¹/²`, `multiclassLdaSubspace μ S` maps onto `LinearMap.range S_γ.toEuclideanLin`. -/
theorem map_covSqrt_multiclassLdaSubspace_eq_range {K : ℕ} (μ : Fin K → EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multiclassLdaSubspace μ S).map (Matrix.covSqrt S).toEuclideanLin =
      LinearMap.range (whitenedCov S (scatterBetween μ)).toEuclideanLin := by
  let Sγ := whitenedCov S (scatterBetween μ)
  have hSγ_herm : Sγ.IsHermitian := isHermitian_whitenedCov hS (isHermitian_scatterBetween μ)
  have hR_inv : Matrix.covSqrt S * Matrix.posDefInvSqrt S = 1 := hS.covSqrt_mul_posDefInvSqrt
  rw [multiclassLdaSubspace_def, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨w, ⟨lam, hlam, hw⟩, rfl⟩
    have hv := (Matrix.isPencilEigenpair_iff.mp
      ((isPencilEigenpair_scatterBetween_iff μ hS lam w).mp hw)).2
    have hmul : Sγ.toEuclideanLin ((Matrix.covSqrt S).toEuclideanLin w) =
        lam • (Matrix.covSqrt S).toEuclideanLin w := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul]
      simpa only [Matrix.one_mulVec, Sγ] using hv
    refine ⟨lam⁻¹ • (Matrix.covSqrt S).toEuclideanLin w, ?_⟩
    rw [map_smul, hmul, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  · rintro _ ⟨x, rfl⟩
    let b := hSγ_herm.eigenvectorBasis
    have hSγ_basis : ∀ j : ι,
        Sγ.toEuclideanLin (b j) = hSγ_herm.eigenvalues j • b j := by
      intro j
      apply WithLp.ofLp_injective 2
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, b] using
        hSγ_herm.mulVec_eigenvectorBasis j
    have hx : x = ∑ j : ι, ⟪b j, x⟫_ℝ • b j := (b.sum_repr' x).symm
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, hSγ_basis j, smul_smul]
    by_cases hlam : hSγ_herm.eigenvalues j = 0
    · rw [hlam, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      let w : EuclideanSpace ℝ ι := (Matrix.posDefInvSqrt S).toEuclideanLin (b j)
      refine ⟨w, ⟨hSγ_herm.eigenvalues j, hlam, ?_⟩, ?_⟩
      · have hRw : (Matrix.covSqrt S).toEuclideanLin w = b j := by
          dsimp [w]
          rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hR_inv,
            Matrix.toLpLin_one, LinearMap.id_apply]
        rw [isPencilEigenpair_scatterBetween_iff μ hS _ w, hRw, Matrix.isPencilEigenpair_iff]
        refine ⟨?_, ?_⟩
        · intro h0
          have hb0 : b j = 0 := WithLp.ofLp_injective 2 h0
          exact b.orthonormal.ne_zero j hb0
        · rw [Matrix.one_mulVec]
          exact hSγ_herm.mulVec_eigenvectorBasis j
      · dsimp [w]
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hR_inv,
          Matrix.toLpLin_one, LinearMap.id_apply]

/-- The column space of `scatterBetween γ` equals `span { γ_k - γ̄ | k : Fin K }`. -/
theorem range_scatterBetween_eq_span_sub_classMeanAvg {K : ℕ}
    (γ : Fin K → EuclideanSpace ℝ ι) :
    LinearMap.range (scatterBetween γ).toEuclideanLin =
      Submodule.span ℝ (Set.range fun k : Fin K ↦ γ k - classMeanAvg γ) := by
  let V := Submodule.span ℝ (Set.range fun k : Fin K ↦ γ k - classMeanAvg γ)
  have hmul : ∀ x : EuclideanSpace ℝ ι, (scatterBetween γ).toEuclideanLin x =
      ∑ k : Fin K, ⟪γ k - classMeanAvg γ, x⟫_ℝ • (γ k - classMeanAvg γ) := by
    intro x
    ext i
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, scatterBetween_def, Matrix.sum_mulVec,
      WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [hmul x]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have hker : LinearMap.ker (scatterBetween γ).toEuclideanLin ≤ Vᗮ := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hzero : ⟪x, (scatterBetween γ).toEuclideanLin x⟫_ℝ = 0 := by
        rw [hx, inner_zero_right]
      rw [hmul x, inner_sum] at hzero
      have hsq : ∑ k : Fin K, ⟪γ k - classMeanAvg γ, x⟫_ℝ ^ 2 = 0 := by
        refine Eq.trans ?_ hzero
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_right, real_inner_comm x (γ k - classMeanAvg γ), sq]
      have hcomp : ∀ k : Fin K, ⟪γ k - classMeanAvg γ, x⟫_ℝ = 0 := by
        intro k
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq k
          (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp hsq0
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ h => rcases h with ⟨k, rfl⟩; exact hcomp k
      | zero => exact inner_zero_left x
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul a _ _ ha => rw [inner_smul_left, ha, mul_zero]
    have hsym : (scatterBetween γ).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_scatterBetween γ)
    have horth : (LinearMap.range (scatterBetween γ).toEuclideanLin)ᗮ =
        LinearMap.ker (scatterBetween γ).toEuclideanLin := hsym.orthogonal_range
    change V ≤ LinearMap.range (scatterBetween γ).toEuclideanLin
    rw [← V.orthogonal_orthogonal,
      ← (LinearMap.range (scatterBetween γ).toEuclideanLin).orthogonal_orthogonal, horth]
    exact Submodule.orthogonal_le hker

/-- Under `S¹/²`, `multiclassKldSubspace hK μ S` maps onto `LinearMap.range S_γ.toEuclideanLin`.
-/
theorem map_covSqrt_multiclassKldSubspace_eq_range {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multiclassKldSubspace hK μ S).map (Matrix.covSqrt S).toEuclideanLin =
      LinearMap.range (whitenedCov S (scatterBetween μ)).toEuclideanLin := by
  let γ : Fin K → EuclideanSpace ℝ ι := fun k ↦ (Matrix.posDefInvSqrt S).toEuclideanLin (μ k)
  have hSγ_eq : whitenedCov S (scatterBetween μ) = scatterBetween γ :=
    whitenedCov_scatterBetween_eq_scatterBetween μ S
  rw [hSγ_eq, range_scatterBetween_eq_span_sub_classMeanAvg γ]
  have hR_inv_S : Matrix.covSqrt S * S⁻¹ = Matrix.posDefInvSqrt S := by
    rw [← hS.posDefInvSqrt_mul_self, ← Matrix.mul_assoc, hS.covSqrt_mul_posDefInvSqrt,
      Matrix.one_mul]
  have hgen : ∀ k : Fin K,
      (Matrix.covSqrt S).toEuclideanLin (S⁻¹.toEuclideanLin (μ k - μ ⟨0, hK⟩)) =
        γ k - γ ⟨0, hK⟩ := by
    intro k
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hR_inv_S, map_sub]
  rw [multiclassKldSubspace_def, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨w, ⟨m, rfl⟩, rfl⟩
    rw [hgen ⟨m.1 + 1, by omega⟩]
    have hsub : γ ⟨m.1 + 1, by omega⟩ - γ ⟨0, hK⟩ =
        (γ ⟨m.1 + 1, by omega⟩ - classMeanAvg γ) - (γ ⟨0, hK⟩ - classMeanAvg γ) := by abel
    rw [hsub]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨⟨m.1 + 1, by omega⟩, rfl⟩)
      (Submodule.subset_span ⟨⟨0, hK⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro v ⟨k, rfl⟩
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have havg : γ k - classMeanAvg γ =
        (γ k - γ ⟨0, hK⟩) - ((K : ℝ)⁻¹ • ∑ l : Fin K, (γ l - γ ⟨0, hK⟩)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ K, smul_sub, smul_smul, inv_mul_cancel₀ hKne, one_smul,
        ← classMeanAvg_def γ]
      abel
    have hdiff_mem : ∀ l : Fin K, γ l - γ ⟨0, hK⟩ ∈
        Submodule.span ℝ ((Matrix.covSqrt S).toEuclideanLin ''
          Set.range fun m : Fin (K - 1) ↦
            S⁻¹.toEuclideanLin (μ ⟨m.1 + 1, by omega⟩ - μ ⟨0, hK⟩)) := by
      intro l
      by_cases hl0 : l.1 = 0
      · have hl : l = ⟨0, hK⟩ := Fin.ext hl0
        rw [hl, sub_self]
        exact Submodule.zero_mem _
      · let m : Fin (K - 1) := ⟨l.1 - 1, by omega⟩
        have hm : (⟨m.1 + 1, by omega⟩ : Fin K) = l := by ext; dsimp [m]; omega
        rw [← hm, ← hgen ⟨m.1 + 1, by omega⟩]
        exact Submodule.subset_span ⟨_, ⟨m, rfl⟩, rfl⟩
    change γ k - classMeanAvg γ ∈ _
    rw [havg]
    exact Submodule.sub_mem _ (hdiff_mem k)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ ↦ hdiff_mem l))

/-- **Step 2 (`eq:LDAKLD`)**: `multiclassKldSubspace hK μ S = multiclassLdaSubspace μ S`,
unconditionally for all `0 < K` and `S.PosDef`. -/
theorem multiclassKldSubspace_eq_multiclassLdaSubspace {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multiclassKldSubspace hK μ S = multiclassLdaSubspace μ S := by
  have hinj : Function.Injective (Matrix.covSqrt S).toEuclideanLin := by
    intro x y hxy
    have h := congrArg (Matrix.posDefInvSqrt S).toEuclideanLin hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hS.posDefInvSqrt_mul_covSqrt, Matrix.toLpLin_one, LinearMap.id_apply,
      LinearMap.id_apply] at h
  apply Submodule.map_injective_of_injective hinj
  rw [map_covSqrt_multiclassKldSubspace_eq_range hK μ hS,
    map_covSqrt_multiclassLdaSubspace_eq_range μ hS]

/-- Every pairwise LDA difference `S⁻¹ (μ_j - μ_i)` belongs to `multiclassLdaSubspace μ S`. -/
theorem inv_mulVec_sub_mem_multiclassLdaSubspace {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (i j : Fin K) :
    S⁻¹.toEuclideanLin (μ j - μ i) ∈ multiclassLdaSubspace μ S := by
  rw [← multiclassKldSubspace_eq_multiclassLdaSubspace hK μ hS]
  exact inv_mulVec_sub_mem_multiclassKldSubspace hK μ S i j

private theorem finrank_range_mul_isUnit_right {A B : Matrix ι ι ℝ} (hB : IsUnit B) :
    Module.finrank ℝ (LinearMap.range (A * B).toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range A.toEuclideanLin) := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hsurj : Function.Surjective B.toEuclideanLin := by
    intro y
    refine ⟨B⁻¹.toEuclideanLin y, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv B hB_det, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [Matrix.toLpLin_mul_same, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr hsurj)]

private theorem finrank_range_isUnit_mul_left {A B : Matrix ι ι ℝ} (hA : IsUnit A) :
    Module.finrank ℝ (LinearMap.range (A * B).toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range B.toEuclideanLin) := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinj : Function.Injective A.toEuclideanLin := by
    intro x y hxy
    have h := congrArg A⁻¹.toEuclideanLin hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hA_det, Matrix.toLpLin_one, LinearMap.id_apply,
      LinearMap.id_apply] at h
  rw [Matrix.toLpLin_mul_same, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective A.toEuclideanLin hinj _).finrank_eq.symm

omit [DecidableEq ι] in
/-- Dimension of `multiclassLdaSubspace μ S` equals `(scatterBetween μ).rank`. -/
theorem finrank_multiclassLdaSubspace_eq_rank {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Module.finrank ℝ (multiclassLdaSubspace μ S) = (scatterBetween μ).rank := by
  classical
  have hinj : Function.Injective (Matrix.covSqrt S).toEuclideanLin := by
    intro x y hxy
    have h := congrArg (Matrix.posDefInvSqrt S).toEuclideanLin hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hS.posDefInvSqrt_mul_covSqrt, Matrix.toLpLin_one, LinearMap.id_apply,
      LinearMap.id_apply] at h
  rw [← (Submodule.equivMapOfInjective (Matrix.covSqrt S).toEuclideanLin hinj
      (multiclassLdaSubspace μ S)).finrank_eq.symm]
  rw [map_covSqrt_multiclassLdaSubspace_eq_range μ hS, whitenedCov_def,
    finrank_range_mul_isUnit_right hS.posDef_posDefInvSqrt.isUnit,
    finrank_range_isUnit_mul_left hS.posDef_posDefInvSqrt.isUnit,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]

omit [DecidableEq ι] in
/-- Rank of the between-class scatter matrix is at most `K - 1` whenever `0 < K`. -/
theorem rank_scatterBetween_le_sub_one {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) :
    (scatterBetween μ).rank ≤ K - 1 := by
  classical
  rw [← finrank_multiclassLdaSubspace_eq_rank μ Matrix.PosDef.one,
    ← multiclassKldSubspace_eq_multiclassLdaSubspace hK μ Matrix.PosDef.one,
    multiclassKldSubspace_def]
  have hle := finrank_range_le_card (R := ℝ) (fun k : Fin (K - 1) ↦
    (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (μ ⟨k.1 + 1, by omega⟩ - μ ⟨0, hK⟩))
  simpa only [Set.finrank, Fintype.card_fin] using hle

omit [DecidableEq ι] in
/-- When `(scatterBetween μ).rank = K - 1`, `multiclassLdaSubspace μ S` has dimension `K - 1`. -/
theorem finrank_multiclassLdaSubspace_eq_sub_one {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hrank : (scatterBetween μ).rank = K - 1) :
    Module.finrank ℝ (multiclassLdaSubspace μ S) = K - 1 := by
  rw [finrank_multiclassLdaSubspace_eq_rank μ hS, hrank]

end Step2

/-! ### 4. Theorem `thm:K`: Pairwise KLD/CI preservation and LDA projections -/

section TheoremK

variable {ι : Type*} [Fintype ι]

/-- Any matrix `A` with injective transpose (`Aᵀ.mulVec`) preserves positive definiteness
`A * S * Aᵀ` whenever `S.PosDef`. -/
theorem posDef_mul_mul_transpose_of_injective {κ : Type*} [Fintype κ]
    {A : Matrix κ ι ℝ} (hA : Function.Injective Aᵀ.mulVec) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (A * S * Aᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS.isHermitian.isSymm.eq, Matrix.mul_assoc]
  · intro x hx
    have hAx : Aᵀ *ᵥ x ≠ 0 := by
      intro h0
      exact hx (hA (h0.trans (Matrix.mulVec_zero Aᵀ).symm))
    have hpos := hS.dotProduct_mulVec_pos hAx
    have hid : star x ⬝ᵥ (A * S * Aᵀ) *ᵥ x = star (Aᵀ *ᵥ x) ⬝ᵥ S *ᵥ (Aᵀ *ᵥ x) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc A S Aᵀ, ← Matrix.mulVec_mulVec x A (S * Aᵀ), Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose A x, ← Matrix.mulVec_mulVec x S Aᵀ]
    rw [hid]
    exact hpos

/-- Any unitary-row matrix `A` (`A * Aᴴ = 1`) preserves positive definiteness `(A * S * Aᵀ).PosDef`
when `S.PosDef`. -/
theorem posDef_mul_mul_transpose_of_isUnitaryRows {κ : Type*} [Finite κ] [DecidableEq κ]
    {A : Matrix κ ι ℝ} (hA : A.IsUnitaryRows) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (A * S * Aᵀ).PosDef := by
  have := Fintype.ofFinite κ
  refine posDef_mul_mul_transpose_of_injective ?_ hS
  intro x y hxy
  have h1 : A * Aᵀ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryRows_iff.mp hA)
  have h' := congrArg (A *ᵥ ·) hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.one_mulVec] at h'

/-- **Theorem `thm:K` (pairwise KLD and Chernoff information preservation)**:
for any projection matrix `A` with `(A * S * Aᵀ).PosDef` whose row space contains
`multiclassLdaSubspace μ S`, all pairwise KL divergences and Chernoff informations between
`projectedGaussian A (μ i) S` and `projectedGaussian A (μ j) S` equal those of the original
distributions. -/
theorem pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range_transpose
    {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ] {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {A : Matrix κ ι ℝ} (hASA : (A * S * Aᵀ).PosDef)
    (hle : multiclassLdaSubspace μ S ≤ LinearMap.range Aᵀ.toEuclideanLin) :
    ∀ i j : Fin K,
      InformationTheory.klDiv (projectedGaussian A (μ i) S) (projectedGaussian A (μ j) S) =
        InformationTheory.klDiv (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) ∧
      chernoffInfo (projectedGaussian A (μ i) S) (projectedGaussian A (μ j) S) =
        chernoffInfo (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) := by
  rw [← multiclassKldSubspace_eq_multiclassLdaSubspace hK μ hS] at hle
  exact pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_multiclassKldSubspace_le
    hK μ hS hASA hle

/-- **Existence of an orthonormal-row LDA projection preserving all pairwise KLDs and CIs**:
for `r = Module.finrank ℝ (multiclassLdaSubspace μ S)`, there exists `A : Matrix (Fin r) ι ℝ`
with `A.IsUnitaryRows`, `(A * S * Aᵀ).PosDef`, row space equal to `multiclassLdaSubspace μ S`,
preserving all pairwise KL divergences and Chernoff informations. -/
theorem exists_projection_multiclassLda_preserving_pairwise_klDiv_chernoffInfo
    [DecidableEq ι] {K : ℕ} (hK : 0 < K) (μ : Fin K → EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let r := Module.finrank ℝ (multiclassLdaSubspace μ S)
    ∃ A : Matrix (Fin r) ι ℝ,
      A.IsUnitaryRows ∧
      (A * S * Aᵀ).PosDef ∧
      LinearMap.range Aᵀ.toEuclideanLin = multiclassLdaSubspace μ S ∧
      ∀ i j : Fin K,
        InformationTheory.klDiv (projectedGaussian A (μ i) S) (projectedGaussian A (μ j) S) =
          InformationTheory.klDiv (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) ∧
        chernoffInfo (projectedGaussian A (μ i) S) (projectedGaussian A (μ j) S) =
          chernoffInfo (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) := by
  intro r
  let V := multiclassLdaSubspace μ S
  let b : OrthonormalBasis (Fin r) ℝ V := stdOrthonormalBasis ℝ V
  let row : Fin r → EuclideanSpace ℝ ι := fun i ↦ (b i : EuclideanSpace ℝ ι)
  let A : Matrix (Fin r) ι ℝ := Matrix.of fun i j ↦ row i j
  have hA_unit : A.IsUnitaryRows := by
    rw [Matrix.isUnitaryRows_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, A]
    have hinner : ∑ j : ι, row i j * row k j = ⟪b i, b k⟫_ℝ := by
      have hsub : ⟪(b i : EuclideanSpace ℝ ι), (b k : EuclideanSpace ℝ ι)⟫_ℝ = ⟪b i, b k⟫_ℝ := rfl
      rw [← hsub, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [row, mul_comm]
    rw [hinner]
    exact orthonormal_iff_ite.mp b.orthonormal i k
  have hASA : (A * S * Aᵀ).PosDef := posDef_mul_mul_transpose_of_isUnitaryRows hA_unit hS
  have hAt_apply : ∀ y : EuclideanSpace ℝ (Fin r),
      Aᵀ.toEuclideanLin y = ∑ i : Fin r, y i • row i := by
    intro y
    ext j
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, A]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hrange : LinearMap.range Aᵀ.toEuclideanLin = V := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [hAt_apply y]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b i).2
    · intro v hv
      have hv_repr : (⟨v, hv⟩ : V) = ∑ i : Fin r, ⟪b i, (⟨v, hv⟩ : V)⟫_ℝ • b i :=
        (b.sum_repr' ⟨v, hv⟩).symm
      refine ⟨WithLp.toLp 2 fun i ↦ ⟪b i, (⟨v, hv⟩ : V)⟫_ℝ, ?_⟩
      rw [hAt_apply]
      have hcoe := congrArg (fun z : V ↦ (z : EuclideanSpace ℝ ι)) hv_repr
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hcoe.symm
  refine ⟨A, hA_unit, hASA, hrange, ?_⟩
  exact pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range_transpose
    hK μ hS hASA hrange.ge

/-- **Generalized-eigenvector LDA projection (`thm:K`)**: using
`Matrix.PosDef.exists_isPencilEigenbasis`, there exist `r = finrank (multiclassLdaSubspace μ S)`
`S`-orthonormal generalized eigenvectors `W k` of `(scatterBetween μ, S)` with strictly positive
generalized eigenvalues `lam k > 0`, spanning `multiclassLdaSubspace μ S` and preserving all
pairwise KLDs and Chernoff informations. -/
theorem exists_pencilEigenProjection_preserving_pairwise_klDiv_chernoffInfo
    [DecidableEq ι] {K : ℕ} (hK : 0 < K) (μ : Fin K → EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let r := Module.finrank ℝ (multiclassLdaSubspace μ S)
    ∃ (W : Matrix (Fin r) ι ℝ) (lam : Fin r → ℝ),
      (∀ k : Fin r, 0 < lam k ∧ Matrix.IsPencilEigenpair (scatterBetween μ) S (lam k) (W k)) ∧
      W * S * Wᵀ = 1 ∧
      (W * S * Wᵀ).PosDef ∧
      LinearMap.range Wᵀ.toEuclideanLin = multiclassLdaSubspace μ S ∧
      ∀ i j : Fin K,
        InformationTheory.klDiv (projectedGaussian W (μ i) S) (projectedGaussian W (μ j) S) =
          InformationTheory.klDiv (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) ∧
        chernoffInfo (projectedGaussian W (μ i) S) (projectedGaussian W (μ j) S) =
          chernoffInfo (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) := by
  intro r
  rcases hS.exists_isPencilEigenbasis (isHermitian_scatterBetween μ).isSymm with
    ⟨V, d, hBV, hVunit⟩
  have hBV_iff := Matrix.isPencilEigenbasis_iff.mp hBV
  have hd_nonneg : ∀ j : ι, 0 ≤ d j := by
    intro j
    have hdiag : (Vᵀ * scatterBetween μ * V) j j = d j := by
      rw [hBV_iff.2, Matrix.diagonal_apply_eq]
    have hdot : (fun i ↦ V i j) ⬝ᵥ scatterBetween μ *ᵥ (fun i ↦ V i j) =
        (Vᵀ * scatterBetween μ * V) j j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hpsd := (posSemidef_scatterBetween μ).dotProduct_mulVec_nonneg (fun i ↦ V i j)
    rw [star_trivial, hdot, hdiag] at hpsd
    exact hpsd
  have hdiag_finrank :
      Module.finrank ℝ (LinearMap.range (Matrix.diagonal d).toEuclideanLin) =
        Fintype.card {j : ι // d j ≠ 0} := by
    let s : {j : ι // d j ≠ 0} → EuclideanSpace ℝ ι := fun k ↦ EuclideanSpace.single k.1 (1 : ℝ)
    have hrange_diag :
        LinearMap.range (Matrix.diagonal d).toEuclideanLin = Submodule.span ℝ (Set.range s) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        have hsum : (Matrix.diagonal d).toEuclideanLin x =
            ∑ k : {j : ι // d j ≠ 0}, (d k.1 * x k.1) • s k := by
          ext i
          rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, WithLp.ofLp_sum,
            Finset.sum_apply]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, s, PiLp.single_apply]
          by_cases hi : d i = 0
          · simp only [hi, zero_mul]
            symm
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hne : i ≠ k.1 := fun h ↦ k.2 (h ▸ hi)
            simp [hne]
          · have hmem : (⟨i, hi⟩ : {j : ι // d j ≠ 0}) ∈ Finset.univ := Finset.mem_univ _
            rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro k _ hk
              have hne : i ≠ k.1 := fun h ↦ hk (Subtype.ext h.symm)
              simp [hne]
            · intro habs; exact absurd hmem habs
        rw [hsum]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine ⟨EuclideanSpace.single k.1 (d k.1)⁻¹, ?_⟩
        ext i
        rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal]
        simp only [s, PiLp.single_apply]
        by_cases hik : i = k.1
        · subst hik; simp [mul_inv_cancel₀ k.2]
        · simp [hik]
    have hli : LinearIndependent ℝ s := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hk := congrArg (fun v : EuclideanSpace ℝ ι ↦ v k.1) hc
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hk
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.zero_apply, s,
        PiLp.single_apply] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro l _ hlk
        have hne : k.1 ≠ l.1 := fun h ↦ hlk (Subtype.ext h.symm)
        simp [hne]
      · intro habs; exact absurd (Finset.mem_univ k) habs
    rw [hrange_diag, finrank_span_eq_card hli]
  have hcard : r = Fintype.card {j : ι // d j ≠ 0} := by
    dsimp [r]
    rw [finrank_multiclassLdaSubspace_eq_rank μ hS, Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hVunit
    have hVt_unit : IsUnit Vᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact hV_det
    have hrank_eq : Module.finrank ℝ (LinearMap.range (scatterBetween μ).toEuclideanLin) =
        Module.finrank ℝ (LinearMap.range (Matrix.diagonal d).toEuclideanLin) := by
      rw [← hBV_iff.2, finrank_range_mul_isUnit_right hVunit,
        finrank_range_isUnit_mul_left hVt_unit]
    rw [hrank_eq, hdiag_finrank]
  let e : Fin r ≃ {j : ι // d j ≠ 0} :=
    (Equiv.cast (congrArg Fin hcard)).trans (Fintype.equivFin {j : ι // d j ≠ 0}).symm
  let idx : Fin r → ι := fun k ↦ (e k).1
  have hidx_inj : Function.Injective idx := Subtype.coe_injective.comp e.injective
  let W : Matrix (Fin r) ι ℝ := (V.submatrix id idx)ᵀ
  let lam : Fin r → ℝ := fun k ↦ d (idx k)
  have hWSW : W * S * Wᵀ = 1 := by
    dsimp [W]
    rw [Matrix.transpose_transpose]
    exact hBV.transpose_submatrix_mul_mul_eq_one hidx_inj
  have hWSW_pd : (W * S * Wᵀ).PosDef := by
    rw [hWSW]
    exact Matrix.PosDef.one
  have heig : ∀ k : Fin r,
      0 < lam k ∧ Matrix.IsPencilEigenpair (scatterBetween μ) S (lam k) (W k) := by
    intro k
    have hne : d (idx k) ≠ 0 := (e k).2
    have hpos : 0 < lam k := lt_of_le_of_ne (hd_nonneg (idx k)) hne.symm
    have hpair : Matrix.IsPencilEigenpair (scatterBetween μ) S (d (idx k)) (fun i ↦ V i (idx k)) :=
      hBV.isPencilEigenpair (idx k)
    have hrow : W k = fun i ↦ V i (idx k) := rfl
    exact ⟨hpos, hrow ▸ hpair⟩
  have hWt_apply : ∀ y : EuclideanSpace ℝ (Fin r),
      Wᵀ.toEuclideanLin y = ∑ k : Fin r, y k • WithLp.toLp 2 (W k) := by
    intro y
    ext i
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hle_lda : LinearMap.range Wᵀ.toEuclideanLin ≤ multiclassLdaSubspace μ S := by
    rintro _ ⟨y, rfl⟩
    rw [hWt_apply y]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [multiclassLdaSubspace_def]
    refine Submodule.subset_span ⟨lam k, (heig k).1.ne', (heig k).2⟩
  have hfin_Wt : Module.finrank ℝ (LinearMap.range Wᵀ.toEuclideanLin) = r := by
    have hinj : Function.Injective Wᵀ.toEuclideanLin := by
      intro x y hxy
      have h := congrArg (W * S).toEuclideanLin hxy
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2,
        hWSW, Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.id_apply] at h
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hrange_eq : LinearMap.range Wᵀ.toEuclideanLin = multiclassLdaSubspace μ S :=
    Submodule.eq_of_le_of_finrank_eq hle_lda (hfin_Wt.trans rfl)
  refine ⟨W, lam, heig, hWSW, hWSW_pd, hrange_eq, ?_⟩
  exact pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range_transpose
    hK μ hS hWSW_pd hrange_eq.ge

/-- Specialization of `exists_pencilEigenProjection_preserving_pairwise_klDiv_chernoffInfo`
when `(scatterBetween μ).rank = K - 1` (`arxiv.tex:483–554`). -/
theorem exists_sub_one_pencilEigenProjection_of_rank_eq [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hrank : (scatterBetween μ).rank = K - 1) :
    ∃ (W : Matrix (Fin (K - 1)) ι ℝ) (lam : Fin (K - 1) → ℝ),
      (∀ k : Fin (K - 1),
        0 < lam k ∧ Matrix.IsPencilEigenpair (scatterBetween μ) S (lam k) (W k)) ∧
      W * S * Wᵀ = 1 ∧
      (W * S * Wᵀ).PosDef ∧
      LinearMap.range Wᵀ.toEuclideanLin = multiclassLdaSubspace μ S ∧
      ∀ i j : Fin K,
        InformationTheory.klDiv (projectedGaussian W (μ i) S) (projectedGaussian W (μ j) S) =
          InformationTheory.klDiv (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) ∧
        chernoffInfo (projectedGaussian W (μ i) S) (projectedGaussian W (μ j) S) =
          chernoffInfo (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) := by
  have hdim : Module.finrank ℝ (multiclassLdaSubspace μ S) = K - 1 :=
    finrank_multiclassLdaSubspace_eq_sub_one μ hS hrank
  rcases exists_pencilEigenProjection_preserving_pairwise_klDiv_chernoffInfo hK μ hS with
    ⟨W0, lam0, heig0, hWSW0, _, hrange0, _⟩
  let e : Fin (K - 1) ≃ Fin (Module.finrank ℝ (multiclassLdaSubspace μ S)) :=
    (Fin.castOrderIso hdim.symm).toEquiv
  let W : Matrix (Fin (K - 1)) ι ℝ := Matrix.of fun k i ↦ W0 (e k) i
  let lam : Fin (K - 1) → ℝ := fun k ↦ lam0 (e k)
  have heig : ∀ k : Fin (K - 1),
      0 < lam k ∧ Matrix.IsPencilEigenpair (scatterBetween μ) S (lam k) (W k) := fun k ↦ by
    have hrow : W k = W0 (e k) := rfl
    rw [hrow]
    exact heig0 (e k)
  have hWSW : W * S * Wᵀ = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, W]
    have h0 := congr_fun₂ hWSW0 (e k₁) (e k₂)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h0
    rw [h0]
    simp [e.apply_eq_iff_eq]
  have hWSW_pd : (W * S * Wᵀ).PosDef := by
    rw [hWSW]
    exact Matrix.PosDef.one
  have hrange : LinearMap.range Wᵀ.toEuclideanLin = multiclassLdaSubspace μ S := by
    rw [← hrange0]
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      refine ⟨WithLp.toLp 2 fun l ↦ y (e.symm l), ?_⟩
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, WithLp.ofLp_toLp, W]
      exact (e.sum_comp fun m ↦ W0 m i * y (e.symm m)).symm.trans (by simp)
    · rintro _ ⟨y, rfl⟩
      refine ⟨WithLp.toLp 2 fun k ↦ y (e k), ?_⟩
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, WithLp.ofLp_toLp, W]
      exact e.sum_comp fun m ↦ W0 m i * y m
  refine ⟨W, lam, heig, hWSW, hWSW_pd, hrange, ?_⟩
  exact pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range_transpose
    hK μ hS hWSW_pd hrange.ge

end TheoremK

/-! ### 5. Generalized Rayleigh quotient characterization (`eq:Kclass`) -/

section RayleighQuotient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inner_toEuclideanLin_eq_dotProduct' (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    ⟪w, M.toEuclideanLin w⟫_ℝ = w.ofLp ⬝ᵥ M *ᵥ w.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    dotProduct, mul_comm]

/-- Whitening relates the generalized Rayleigh quotient `⟪w, S_μ w⟫ / ⟪w, S w⟫` to the standard
Rayleigh quotient of `whitenedCov S (scatterBetween μ)`. -/
theorem rayleigh_scatterBetween_eq_rayleighQuotient_whitenedCov {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (w : EuclideanSpace ℝ ι) :
    ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ / ⟪w, S.toEuclideanLin w⟫_ℝ =
      Matrix.rayleighQuotient (whitenedCov S (scatterBetween μ))
        ((Matrix.covSqrt S).toEuclideanLin w).ofLp := by
  let R := Matrix.covSqrt S
  let Rinv := Matrix.posDefInvSqrt S
  let v := R.toEuclideanLin w
  have hw_eq : w = Rinv.toEuclideanLin v := by
    dsimp [v]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hS.posDefInvSqrt_mul_covSqrt,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hRinv_symm : Rinvᵀ = Rinv := hS.isSymm_posDefInvSqrt.eq
  have hRinv_adj : Rinv.toEuclideanLin.adjoint = Rinv.toEuclideanLin := by
    have h := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Rinv).symm
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRinv_symm] using h
  have hnum : ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ =
      ⟪v, (whitenedCov S (scatterBetween μ)).toEuclideanLin v⟫_ℝ := by
    nth_rw 1 [hw_eq]
    rw [← LinearMap.adjoint_inner_right, hRinv_adj, hw_eq]
    rw [whitenedCov_def, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.comp_apply]
  have hden : ⟪w, S.toEuclideanLin w⟫_ℝ = ⟪v, v⟫_ℝ := by
    nth_rw 1 [hw_eq]
    rw [← LinearMap.adjoint_inner_right, hRinv_adj, hw_eq, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
      ← hS.posSemidef.covSqrt_mul_self, ← Matrix.mul_assoc, hS.posDefInvSqrt_mul_covSqrt,
      Matrix.one_mul, hS.covSqrt_mul_posDefInvSqrt, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hnum, hden, Matrix.rayleighQuotient_eq_re_inner_div_sq_norm]
  have hsym : ⟪v, (whitenedCov S (scatterBetween μ)).toEuclideanLin v⟫_ℝ =
      ⟪(whitenedCov S (scatterBetween μ)).toEuclideanLin v, v⟫_ℝ := real_inner_comm _ _
  rw [hsym, RCLike.re_to_real, real_inner_self_eq_norm_sq]

/-- Any nonzero generalized eigenvector `(lam, w)` of `(scatterBetween μ, S)` achieves generalized
Rayleigh quotient `lam ≥ 0`. -/
theorem rayleigh_scatterBetween_eq_of_isPencilEigenpair {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {lam : ℝ} {w : EuclideanSpace ℝ ι}
    (hw : Matrix.IsPencilEigenpair (scatterBetween μ) S lam w.ofLp) :
    ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ / ⟪w, S.toEuclideanLin w⟫_ℝ = lam ∧ 0 ≤ lam := by
  have hray : ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ / ⟪w, S.toEuclideanLin w⟫_ℝ = lam := by
    rw [inner_toEuclideanLin_eq_dotProduct', inner_toEuclideanLin_eq_dotProduct']
    exact (hw.eq_rayleigh_div_of_posDef hS).symm
  have hden_pos : 0 < ⟪w, S.toEuclideanLin w⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct']
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hw.ne_zero
  have hnum_nonneg : 0 ≤ ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct']
    simpa only [star_trivial] using (posSemidef_scatterBetween μ).dotProduct_mulVec_nonneg w.ofLp
  exact ⟨hray, hray ▸ div_nonneg hnum_nonneg hden_pos.le⟩

private lemma hasFDerivAt_inner_toEuclideanLin_self {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ ⟪x, M.toEuclideanLin x⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (M.toEuclideanLin w)) w := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hT : ∀ x, T x = M.toEuclideanLin x := fun x ↦ Matrix.toEuclideanCLM_apply M x
  have hT_sym : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ ⟪x, T x⟫_ℝ)
      ((fderivInnerCLM ℝ (w, T w)).comp ((ContinuousLinearMap.id ℝ _).prod T)) w :=
    HasFDerivAt.inner ℝ (hasFDerivAt_id w) T.hasFDerivAt
  have heq : (fderivInnerCLM ℝ (w, T w)).comp ((ContinuousLinearMap.id ℝ _).prod T) =
      (2 : ℝ) • innerSL ℝ (M.toEuclideanLin w) := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, hT]
    have h1 : ⟪w, M.toEuclideanLin h⟫_ℝ = ⟪M.toEuclideanLin w, h⟫_ℝ := (hT_sym w h).symm
    have h2 : ⟪h, M.toEuclideanLin w⟫_ℝ = ⟪M.toEuclideanLin w, h⟫_ℝ := real_inner_comm _ _
    rw [h1, h2]
    ring
  rw [heq] at hf
  simpa only [hT] using hf

/-- **Stationary-point characterization of `eq:Kclass`**: a nonzero vector `w` is a stationary
point of the generalized Rayleigh quotient `x ↦ ⟪x, S_μ x⟫ / ⟪x, S x⟫` if and only if `w` is a
generalized eigenvector of `(scatterBetween μ, S)` with generalized eigenvalue equal to its Rayleigh
quotient. -/
theorem hasFDerivAt_rayleigh_scatterBetween_zero_iff_isPencilEigenpair {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    HasFDerivAt
        (fun x : EuclideanSpace ℝ ι ↦
          ⟪x, (scatterBetween μ).toEuclideanLin x⟫_ℝ / ⟪x, S.toEuclideanLin x⟫_ℝ)
        (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) w ↔
      Matrix.IsPencilEigenpair (scatterBetween μ) S
        (⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ / ⟪w, S.toEuclideanLin w⟫_ℝ) w.ofLp := by
  let num : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, (scatterBetween μ).toEuclideanLin x⟫_ℝ
  let den : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, S.toEuclideanLin x⟫_ℝ
  have hne : w.ofLp ≠ 0 := fun h0 ↦ hw (WithLp.ofLp_injective 2 h0)
  have hden_pos : 0 < den w := by
    dsimp [den]
    rw [inner_toEuclideanLin_eq_dotProduct']
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hne
  have hden_ne : den w ≠ 0 := hden_pos.ne'
  have hnum_deriv : HasFDerivAt num
      ((2 : ℝ) • innerSL ℝ ((scatterBetween μ).toEuclideanLin w)) w :=
    hasFDerivAt_inner_toEuclideanLin_self (isHermitian_scatterBetween μ) w
  have hden_deriv : HasFDerivAt den ((2 : ℝ) • innerSL ℝ (S.toEuclideanLin w)) w :=
    hasFDerivAt_inner_toEuclideanLin_self hS.isHermitian w
  have hinv_deriv : HasFDerivAt (fun x ↦ (den x)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(den w ^ 2)⁻¹)).comp
        ((2 : ℝ) • innerSL ℝ (S.toEuclideanLin w))) w :=
    (hasFDerivAt_inv hden_ne).comp w hden_deriv
  have hmul_deriv := hnum_deriv.mul hinv_deriv
  have hdiv_fun : (num * fun x ↦ (den x)⁻¹) = (fun x ↦ num x / den x) := by
    ext x
    rw [Pi.mul_apply, div_eq_mul_inv]
  rw [hdiv_fun] at hmul_deriv
  let D : EuclideanSpace ℝ ι →L[ℝ] ℝ := ((2 / den w) : ℝ) •
    innerSL ℝ ((scatterBetween μ).toEuclideanLin w - (num w / den w) • S.toEuclideanLin w)
  have hclm : num w • ((ContinuousLinearMap.toSpanSingleton ℝ (-(den w ^ 2)⁻¹)).comp
        ((2 : ℝ) • innerSL ℝ (S.toEuclideanLin w))) +
      (den w)⁻¹ • ((2 : ℝ) • innerSL ℝ ((scatterBetween μ).toEuclideanLin w)) = D := by
    ext h
    simp only [D, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul,
      inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    field_simp [hden_ne]
    ring
  rw [hclm] at hmul_deriv
  have hstat_iff :
      HasFDerivAt (fun x ↦ num x / den x) (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) w ↔ D = 0 := by
    constructor
    · intro h0; exact hmul_deriv.unique h0
    · intro h0; rwa [← h0]
  have hD_iff : D = 0 ↔
      (scatterBetween μ).toEuclideanLin w - (num w / den w) • S.toEuclideanLin w = 0 := by
    have htwo : (2 / den w : ℝ) ≠ 0 := div_ne_zero two_ne_zero hden_ne
    constructor
    · intro hD
      have hinner : innerSL ℝ
          ((scatterBetween μ).toEuclideanLin w - (num w / den w) • S.toEuclideanLin w) = 0 := by
        have := smul_eq_zero.mp hD
        exact this.resolve_left htwo
      have hself := congrArg (· ((scatterBetween μ).toEuclideanLin w -
        (num w / den w) • S.toEuclideanLin w)) hinner
      simp only [innerSL_apply_apply, zero_apply, inner_self_eq_zero] at hself
      exact hself
    · intro hv
      dsimp [D]
      rw [hv, map_zero, smul_zero]
  change HasFDerivAt (fun x ↦ num x / den x) (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) w ↔
    Matrix.IsPencilEigenpair (scatterBetween μ) S (num w / den w) w.ofLp
  rw [hstat_iff, hD_iff, sub_eq_zero, Matrix.isPencilEigenpair_iff]
  constructor
  · intro heq
    refine ⟨hne, ?_⟩
    have := congrArg WithLp.ofLp heq
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using this
  · intro hpair
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using hpair.2

/-- Any nonzero vector `S`-orthogonal to `multiclassLdaSubspace μ S` lies in `ker S_μ` and has
zero generalized Rayleigh quotient. -/
theorem rayleigh_scatterBetween_eq_zero_of_orthogonal {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {w : EuclideanSpace ℝ ι}
    (horth : ∀ u ∈ multiclassLdaSubspace μ S, ⟪u, S.toEuclideanLin w⟫_ℝ = 0) :
    (scatterBetween μ).toEuclideanLin w = 0 ∧
      ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ / ⟪w, S.toEuclideanLin w⟫_ℝ = 0 := by
  let R := Matrix.covSqrt S
  let Rinv := Matrix.posDefInvSqrt S
  let v := R.toEuclideanLin w
  have hR_symm : Rᵀ = R := (Matrix.isSymm_covSqrt S).eq
  have hR_adj : R.toEuclideanLin.adjoint = R.toEuclideanLin := by
    have h := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint R).symm
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm] using h
  have hv_orth : v ∈ (LinearMap.range (whitenedCov S (scatterBetween μ)).toEuclideanLin)ᗮ := by
    rw [← map_covSqrt_multiclassLdaSubspace_eq_range μ hS, Submodule.mem_orthogonal]
    rintro _ ⟨u, hu, rfl⟩
    rw [← LinearMap.adjoint_inner_right, hR_adj, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, hS.posSemidef.covSqrt_mul_self]
    exact horth u hu
  have hsym : (whitenedCov S (scatterBetween μ)).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_whitenedCov hS (isHermitian_scatterBetween μ))
  rw [hsym.orthogonal_range, LinearMap.mem_ker] at hv_orth
  have hSmu_w : (scatterBetween μ).toEuclideanLin w = 0 := by
    have h0 : Rinv.toEuclideanLin ((scatterBetween μ).toEuclideanLin w) = 0 := by
      have hv' : (Rinv * scatterBetween μ * Rinv * R).toEuclideanLin w = 0 := by
        simpa only [v, whitenedCov_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hv_orth
      rwa [Matrix.mul_assoc (Rinv * scatterBetween μ), hS.posDefInvSqrt_mul_covSqrt,
        Matrix.mul_one, Matrix.toLpLin_mul_same, LinearMap.comp_apply] at hv'
    have h1 := congrArg R.toEuclideanLin h0
    rwa [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hS.covSqrt_mul_posDefInvSqrt,
      Matrix.toLpLin_one, LinearMap.id_apply, map_zero] at h1
  exact ⟨hSmu_w, by rw [hSmu_w, inner_zero_right, zero_div]⟩

/-- **Sequential generalized Rayleigh maximization (`eq:Kclass`)**: given a generalized
eigenbasis `(V, d)` of `(scatterBetween μ, S)` and any set `s` of already-selected eigenbasis
directions with `(Finset.univ \ s).Nonempty`, choosing `j₀ ∉ s` maximizing `d` yields a
generalized eigenvector `w₀` `S`-orthogonal to `{V_j | j ∈ s}` that maximizes the generalized
Rayleigh quotient `⟪w, S_μ w⟫ / ⟪w, S w⟫` over all nonzero `w` `S`-orthogonal to `{V_j | j ∈ s}`. -/
theorem exists_isPencilEigenpair_max_rayleigh_on_orthogonal {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {V : Matrix ι ι ℝ} {d : ι → ℝ}
    (hV : Matrix.IsPencilEigenbasis (scatterBetween μ) S V d)
    (s : Finset ι) (hs : (Finset.univ \ s).Nonempty) :
    ∃ j₀ ∉ s,
      let w₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ V i j₀
      Matrix.IsPencilEigenpair (scatterBetween μ) S (d j₀) w₀.ofLp ∧
      (∀ j ∈ s, ⟪WithLp.toLp 2 fun i ↦ V i j, S.toEuclideanLin w₀⟫_ℝ = 0) ∧
      ⟪w₀, (scatterBetween μ).toEuclideanLin w₀⟫_ℝ / ⟪w₀, S.toEuclideanLin w₀⟫_ℝ = d j₀ ∧
      ∀ w : EuclideanSpace ℝ ι, w ≠ 0 →
        (∀ j ∈ s, ⟪WithLp.toLp 2 fun i ↦ V i j, S.toEuclideanLin w⟫_ℝ = 0) →
        ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ / ⟪w, S.toEuclideanLin w⟫_ℝ ≤ d j₀ := by
  rcases Finset.exists_max_image (Finset.univ \ s) d hs with ⟨j₀, hj₀_mem, hj₀_max⟩
  have hj₀_not : j₀ ∉ s := (Finset.mem_sdiff.mp hj₀_mem).2
  refine ⟨j₀, hj₀_not, ?_⟩
  let w₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ V i j₀
  have hV_iff := Matrix.isPencilEigenbasis_iff.mp hV
  have hw₀_pair : Matrix.IsPencilEigenpair (scatterBetween μ) S (d j₀) w₀.ofLp :=
    hV.isPencilEigenpair j₀
  have hw₀_orth : ∀ j ∈ s, ⟪WithLp.toLp 2 fun i ↦ V i j, S.toEuclideanLin w₀⟫_ℝ = 0 := by
    intro j hj
    rw [inner_toEuclideanLin_eq_dotProduct]
    have hne : j ≠ j₀ := fun h ↦ hj₀_not (h ▸ hj)
    exact hV.col_dotProduct_mulVec_eq_zero_of_ne hne
  have hw₀_ray :
      ⟪w₀, (scatterBetween μ).toEuclideanLin w₀⟫_ℝ / ⟪w₀, S.toEuclideanLin w₀⟫_ℝ = d j₀ :=
    (rayleigh_scatterBetween_eq_of_isPencilEigenpair μ hS hw₀_pair).1
  refine ⟨hw₀_pair, hw₀_orth, hw₀_ray, ?_⟩
  intro w hw hw_orth
  let c : ι → ℝ := fun j ↦ ⟪WithLp.toLp 2 fun i ↦ V i j, S.toEuclideanLin w⟫_ℝ
  have hc_zero : ∀ j ∈ s, c j = 0 := hw_orth
  have hc_vec : c = Vᵀ *ᵥ (S *ᵥ w.ofLp) := by
    ext j
    dsimp [c]
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hw_repr : w.ofLp = V *ᵥ c := by
    rw [hc_vec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hV.inv_right_eq,
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit),
      Matrix.one_mulVec]
  have hS_quad : ⟪w, S.toEuclideanLin w⟫_ℝ = ∑ j : ι, c j ^ 2 := by
    rw [inner_toEuclideanLin_eq_dotProduct', hw_repr]
    have hdot : (V *ᵥ c) ⬝ᵥ S *ᵥ (V *ᵥ c) = c ⬝ᵥ (Vᵀ * S * V) *ᵥ c := by
      rw [Matrix.mulVec_mulVec c S V, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec V (S * V) c,
        ← Matrix.mul_assoc Vᵀ S V, ← Matrix.dotProduct_mulVec]
    rw [hdot, hV_iff.1, Matrix.one_mulVec]
    simp only [dotProduct, sq]
  have hSmu_quad : ⟪w, (scatterBetween μ).toEuclideanLin w⟫_ℝ = ∑ j : ι, d j * c j ^ 2 := by
    rw [inner_toEuclideanLin_eq_dotProduct', hw_repr]
    have hdot : (V *ᵥ c) ⬝ᵥ scatterBetween μ *ᵥ (V *ᵥ c) =
        c ⬝ᵥ (Vᵀ * scatterBetween μ * V) *ᵥ c := by
      rw [Matrix.mulVec_mulVec c (scatterBetween μ) V, Matrix.dotProduct_mulVec,
        Matrix.vecMul_mulVec V (scatterBetween μ * V) c, ← Matrix.mul_assoc Vᵀ _ V,
        ← Matrix.dotProduct_mulVec]
    rw [hdot, hV_iff.2]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hden_pos : 0 < ⟪w, S.toEuclideanLin w⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct']
    have hne : w.ofLp ≠ 0 := fun h0 ↦ hw (WithLp.ofLp_injective 2 h0)
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hne
  have hle_sum : ∑ j : ι, d j * c j ^ 2 ≤ d j₀ * ∑ j : ι, c j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hjs : j ∈ s
    · simp [hc_zero j hjs]
    · have hj_sdiff : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjs⟩
      exact mul_le_mul_of_nonneg_right (hj₀_max j hj_sdiff) (sq_nonneg (c j))
  rw [hSmu_quad, hS_quad]
  rw [hS_quad] at hden_pos
  exact (div_le_iff₀ hden_pos).mpr hle_sum

end RayleighQuotient

/-! ### 6. Non-vacuity witness (`K = 3`, `d = 3`) -/

section NonVacuityWitness

/-- Concrete `K = 3`, `d = 3` non-vacuity witness with a non-diagonal positive-definite covariance
matrix `S ≠ 1` and three non-collinear class means `μ`, showing `(scatterBetween μ).rank = 2`
(`= K - 1`), `multiclassLdaSubspace μ S = multiclassKldSubspace`,
`Module.finrank ℝ (multiclassLdaSubspace μ S) = 2`, and joint satisfiability of
`exists_sub_one_pencilEigenProjection_of_rank_eq` and
`pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range_transpose`. -/
theorem exists_multiclassLda_nonvacuous_witness :
    ∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ),
      S.PosDef ∧
      S ≠ 1 ∧
      (¬ ∃ d : Fin 3 → ℝ, S = Matrix.diagonal d) ∧
      (scatterBetween μ).rank = 2 ∧
      multiclassLdaSubspace μ S = multiclassKldSubspace (by omega : 0 < 3) μ S ∧
      Module.finrank ℝ (multiclassLdaSubspace μ S) = 2 ∧
      ∃ (W : Matrix (Fin 2) (Fin 3) ℝ) (lam : Fin 2 → ℝ),
        (∀ k : Fin 2, 0 < lam k ∧ Matrix.IsPencilEigenpair (scatterBetween μ) S (lam k) (W k)) ∧
        W * S * Wᵀ = 1 ∧
        (W * S * Wᵀ).PosDef ∧
        LinearMap.range Wᵀ.toEuclideanLin = multiclassLdaSubspace μ S ∧
        ∀ i j : Fin 3,
          InformationTheory.klDiv (projectedGaussian W (μ i) S)
              (projectedGaussian W (μ j) S) =
            InformationTheory.klDiv (multivariateGaussian (μ i) S)
              (multivariateGaussian (μ j) S) ∧
          chernoffInfo (projectedGaussian W (μ i) S) (projectedGaussian W (μ j) S) =
            chernoffInfo (multivariateGaussian (μ i) S) (multivariateGaussian (μ j) S) := by
  let μ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else if i.1 + j.1 = 1 then 1 else 0
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S]
    · intro x hx
      have hid : star x ⬝ᵥ S *ᵥ x =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
        simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        ring
      rw [hid]
      by_contra hle
      push Not at hle
      apply hx
      ext i
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hS_ne_one : S ≠ 1 := by
    intro h
    have h01 := congr_fun₂ h 0 1
    simp [S] at h01
  have hS_not_diag : ¬ ∃ d : Fin 3 → ℝ, S = Matrix.diagonal d := by
    rintro ⟨d, hd⟩
    have h01 := congr_fun₂ hd 0 1
    simp [S] at h01
  have hrank : (scatterBetween μ).rank = 2 := by
    rw [← finrank_multiclassLdaSubspace_eq_rank μ Matrix.PosDef.one,
      ← multiclassKldSubspace_eq_multiclassLdaSubspace (by omega : 0 < 3) μ Matrix.PosDef.one,
      multiclassKldSubspace_def]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun k ↦
      (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.toEuclideanLin
        (μ ⟨k.1 + 1, by omega⟩ - μ ⟨0, by omega⟩)
    have hv_eq : ∀ k : Fin 2, v k = μ ⟨k.1 + 1, by omega⟩ - μ 0 := by
      intro k
      dsimp [v]
      rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply]
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have h1 : c 0 = 0 := by
        have h1' : (∑ j : Fin 2, c j • v j).ofLp 1 = 0 := by
          rw [hc]
          simp
        rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two] at h1'
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv_eq, μ, WithLp.ofLp_sub,
          Pi.sub_apply, PiLp.single_apply] at h1'
        simpa using h1'
      have h2 : c 1 = 0 := by
        have h2' : (∑ j : Fin 2, c j • v j).ofLp 2 = 0 := by
          rw [hc]
          simp
        rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two] at h2'
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv_eq, μ, WithLp.ofLp_sub,
          Pi.sub_apply, PiLp.single_apply] at h2'
        simpa using h2'
      fin_cases k
      · exact h1
      · exact h2
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin 2)
  have hsub_eq : multiclassLdaSubspace μ S = multiclassKldSubspace (by omega : 0 < 3) μ S :=
    (multiclassKldSubspace_eq_multiclassLdaSubspace (by omega : 0 < 3) μ hS).symm
  have hdim : Module.finrank ℝ (multiclassLdaSubspace μ S) = 2 :=
    finrank_multiclassLdaSubspace_eq_sub_one μ hS hrank
  rcases exists_sub_one_pencilEigenProjection_of_rank_eq (by omega : 0 < 3) μ hS hrank with
    ⟨W, lam, heig, hWSW, hWSW_pd, hrange, _⟩
  have hpair := pairwise_klDiv_and_chernoffInfo_eq_projectedGaussian_of_le_range_transpose
    (by omega : 0 < 3) μ hS hWSW_pd hrange.ge
  exact ⟨μ, S, hS, hS_ne_one, hS_not_diag, hrank, hsub_eq, hdim, W, lam, heig, hWSW, hWSW_pd,
    hrange, hpair⟩

end NonVacuityWitness

end Papers.arxiv_2408_05827

end
