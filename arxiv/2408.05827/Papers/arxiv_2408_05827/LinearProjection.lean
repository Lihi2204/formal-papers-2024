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
public import Papers.arxiv_2408_05827.Defs

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank

/-!
# Linear Projection KLD Decomposition, Orthogonal Reduction, and Equal-Mean Optimality

Formalizes Sections 2 and 3 (problem formulation, data processing, unitary row reduction,
equal-covariance and equal-mean specializations, spectral `g(λ)` monotonicity, and the
Poincaré separation optimality theorem) of Chen and Kortje, *Divergence Maximizing Linear
Projection for Supervised Dimension Reduction* (`arXiv:2408.05827`, DOI
`10.1109/tit.2025.3528340`), under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2408_05827.klDiv_multivariateGaussian_eq_kldMeanTerm_add_kldCovTerm`:
  KLD decomposition into `kldMeanTerm + kldCovTerm`.
* `Papers.arxiv_2408_05827.posDef_congr_of_rank_eq` and
  `Papers.arxiv_2408_05827.toReal_klDiv_projectedGaussian`: positive definiteness and
  closed-form KLD under full-row-rank linear projections.
* `Papers.arxiv_2408_05827.klDiv_projectedGaussian_le` and
  `Papers.arxiv_2408_05827.exists_isUnitaryRows_klDiv_projectedGaussian_eq`: data-processing
  inequality and unitary-row reduction via LQ factorization.
* `Papers.arxiv_2408_05827.toReal_klDiv_same_cov`,
  `Papers.arxiv_2408_05827.klDiv_multivariateGaussian_same_cov_comm`,
  `Papers.arxiv_2408_05827.toReal_klDiv_same_mean`,
  `Papers.arxiv_2408_05827.kldCovTerm_eq_whitened`, and
  `Papers.arxiv_2408_05827.kldCovTerm_eq_sum_gFun`: equal-covariance and equal-mean KLD
  identities and spectral sum representation via `gFun`.
* `Papers.arxiv_2408_05827.gFun_nonneg`, `Papers.arxiv_2408_05827.gFun_eq_zero_iff`,
  `Papers.arxiv_2408_05827.strictAntiOn_gFun`, and
  `Papers.arxiv_2408_05827.strictMonoOn_gFun`: positivity and strict monotonicity of `gFun`.
* `Papers.arxiv_2408_05827.whitenedCov_congr_eq_conjTranspose_mul_mul`,
  `Papers.arxiv_2408_05827.toReal_klDiv_projectedGaussian_same_mean_le_topG`, and
  `Papers.arxiv_2408_05827.topGProjMatrix`: whitened compression identity, Poincaré separation
  optimality upper bound, and explicit generalized-eigenvector attainment matrix.

## Source correspondence

* `arxiv.tex`: `\label{eq:kld}`, and equal-mean Poincaré separation optimality in Section 3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set PaperLib
open scoped ENNReal NNReal Matrix RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2408_05827

/-! ### 1. KLD closed forms, full-rank projection PD, and data processing -/

section ClosedFormsAndDPI

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Multivariate Gaussian KLD splits into the mean term `D_μ` and the covariance term `D_Σ`. -/
theorem klDiv_multivariateGaussian_eq_kldMeanTerm_add_kldCovTerm
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal =
      kldMeanTerm μ₁ μ₂ S₂ + kldCovTerm S₁ S₂ := by
  rw [toReal_klDiv_multivariateGaussian μ₁ μ₂ hS₁ hS₂, kldMeanTerm_add_kldCovTerm]

/-- Congruence `A * S * Aᵀ` preserves positive definiteness when `A : Matrix (Fin r) (Fin d) ℝ`
has full row rank `r`. -/
theorem posDef_congr_of_rank_eq {r d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    (A * S * Aᵀ).PosDef :=
  (hS.mul_mul_transpose_same_iff_rank_eq_card A).mpr (by simpa only [Fintype.card_fin] using hA)

/-- Closed-form KLD between projected multivariate Gaussians under a full-row-rank matrix `A`. -/
theorem toReal_klDiv_projectedGaussian {r d : ℕ} {A : Matrix (Fin r) (Fin d) ℝ}
    (hA : A.rank = r) (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (projectedGaussian A μ₁ S₁) (projectedGaussian A μ₂ S₂)).toReal =
      2⁻¹ * (Real.log ((A * S₂ * Aᵀ).det / (A * S₁ * Aᵀ).det) - (r : ℝ) +
        ((A * S₂ * Aᵀ)⁻¹ * (A * S₁ * Aᵀ)).trace +
        ⟪A.toEuclideanLin (μ₂ - μ₁),
          (A * S₂ * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin (μ₂ - μ₁))⟫) := by
  rw [projectedGaussian_eq A μ₁ hS₁.posSemidef, projectedGaussian_eq A μ₂ hS₂.posSemidef,
    toReal_klDiv_multivariateGaussian _ _ (posDef_congr_of_rank_eq hS₁ hA)
      (posDef_congr_of_rank_eq hS₂ hA),
    Fintype.card_fin, ← map_sub]

omit [Fintype κ] [DecidableEq κ] in
/-- **Data processing inequality** for linearly projected multivariate Gaussians (in `ℝ≥0∞`). -/
theorem klDiv_projectedGaussian_le [Finite κ] (A : Matrix κ ι ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    klDiv (projectedGaussian A μ₁ S₁) (projectedGaussian A μ₂ S₂) ≤
      klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by
  have := Fintype.ofFinite κ
  have := Classical.decEq κ
  rw [projectedGaussian_def, projectedGaussian_def]
  exact InformationTheory.klDiv_map_le _ _
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable

omit [Fintype κ] [DecidableEq κ] in
/-- Real-valued data processing inequality for linearly projected nondegenerate Gaussians. -/
theorem toReal_klDiv_projectedGaussian_le [Finite κ] (A : Matrix κ ι ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (projectedGaussian A μ₁ S₁) (projectedGaussian A μ₂ S₂)).toReal ≤
      (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal :=
  ENNReal.toReal_mono (klDiv_multivariateGaussian_ne_top hS₁ hS₂)
    (klDiv_projectedGaussian_le A μ₁ μ₂ S₁ S₂)

end ClosedFormsAndDPI

/-! ### 2. Invertible left-factor invariance and unitary row reduction (`lem:matrix`) -/

section UnitaryReduction

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Applying an invertible linear transformation on the left preserves the KLD between
linearly pushed-forward measures. -/
theorem klDiv_map_toEuclideanLin_eq_of_isUnit_mul
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {T : Matrix κ κ ℝ} (hT : IsUnit T)
    {A B : Matrix κ ι ℝ} (hAB : A = T * B) :
    klDiv (P.map A.toEuclideanLin) (Q.map A.toEuclideanLin) =
      klDiv (P.map B.toEuclideanLin) (Q.map B.toEuclideanLin) := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hBA : B = T⁻¹ * A := by
    rw [hAB, ← Matrix.mul_assoc, hTinv, Matrix.one_mul]
  have hlinA : A.toEuclideanLin = T.toEuclideanLin ∘ₗ B.toEuclideanLin := by
    rw [hAB]
    exact Matrix.toLpLin_mul_same 2 T B
  have hlinB : B.toEuclideanLin = T⁻¹.toEuclideanLin ∘ₗ A.toEuclideanLin := by
    rw [hBA]
    exact Matrix.toLpLin_mul_same 2 T⁻¹ A
  have hmA : Measurable A.toEuclideanLin :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmB : Measurable B.toEuclideanLin :=
    B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmT : Measurable T.toEuclideanLin :=
    T.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmTinv : Measurable T⁻¹.toEuclideanLin :=
    T⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hmapP : P.map A.toEuclideanLin = (P.map B.toEuclideanLin).map T.toEuclideanLin := by
    rw [Measure.map_map hmT hmB, hlinA]
    rfl
  have hmapQ : Q.map A.toEuclideanLin = (Q.map B.toEuclideanLin).map T.toEuclideanLin := by
    rw [Measure.map_map hmT hmB, hlinA]
    rfl
  have hmapP' : P.map B.toEuclideanLin = (P.map A.toEuclideanLin).map T⁻¹.toEuclideanLin := by
    rw [Measure.map_map hmTinv hmA, hlinB]
    rfl
  have hmapQ' : Q.map B.toEuclideanLin = (Q.map A.toEuclideanLin).map T⁻¹.toEuclideanLin := by
    rw [Measure.map_map hmTinv hmA, hlinB]
    rfl
  have := Measure.isFiniteMeasure_map P B.toEuclideanLin
  have := Measure.isFiniteMeasure_map Q B.toEuclideanLin
  have := Measure.isFiniteMeasure_map P A.toEuclideanLin
  have := Measure.isFiniteMeasure_map Q A.toEuclideanLin
  refine le_antisymm ?_ ?_
  · rw [hmapP, hmapQ]
    exact InformationTheory.klDiv_map_le _ _ hmT
  · rw [hmapP', hmapQ']
    exact InformationTheory.klDiv_map_le _ _ hmTinv

/-- KLD invariance for `projectedGaussian` under left multiplication by an invertible matrix. -/
theorem klDiv_projectedGaussian_eq_of_isUnit_mul
    {T : Matrix κ κ ℝ} (hT : IsUnit T) {A B : Matrix κ ι ℝ} (hAB : A = T * B)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    klDiv (projectedGaussian A μ₁ S₁) (projectedGaussian A μ₂ S₂) =
      klDiv (projectedGaussian B μ₁ S₁) (projectedGaussian B μ₂ S₂) := by
  rw [projectedGaussian_def, projectedGaussian_def, projectedGaussian_def, projectedGaussian_def]
  exact klDiv_map_toEuclideanLin_eq_of_isUnit_mul
    (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) hT hAB

/-- General pushforward version of Lemma 1: for any full-row-rank matrix
`A : Matrix (Fin r) (Fin d) ℝ`, there exists an orthonormal-row matrix `B` achieving identical
pushforward KLD for all measures. -/
theorem exists_isUnitaryRows_klDiv_map_eq {r d : ℕ}
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    ∃ B : Matrix (Fin r) (Fin d) ℝ, B.IsUnitaryRows ∧
      ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d)))
        [IsFiniteMeasure P] [IsFiniteMeasure Q],
        klDiv (P.map B.toEuclideanLin) (Q.map B.toEuclideanLin) =
          klDiv (P.map A.toEuclideanLin) (Q.map A.toEuclideanLin) := by
  have hrd : r ≤ d := hA ▸ A.rank_le_width
  obtain ⟨L₁, Q₁, _, _, _, hL₁_unit, hQ₁_unitary, _, _, _, hA_eq, _⟩ :=
    Matrix.exists_full_row_rank_lq_factorization hrd hA
  exact ⟨Q₁, hQ₁_unitary, fun P Q [IsFiniteMeasure P] [IsFiniteMeasure Q] ↦
    (klDiv_map_toEuclideanLin_eq_of_isUnit_mul P Q hL₁_unit hA_eq).symm⟩

/-- **Lemma 1** (`\label{lem:matrix}`, Theorem 1 of Dwivedi et al.): for any `r × d` matrix `A`
of rank `r`, there exists an `r × d` matrix `B` with orthonormal rows (`B.IsUnitaryRows`) that
achieves the exact same projected Gaussian KLD. -/
theorem exists_isUnitaryRows_klDiv_projectedGaussian_eq {r d : ℕ}
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    ∃ B : Matrix (Fin r) (Fin d) ℝ, B.IsUnitaryRows ∧
      ∀ (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
        klDiv (projectedGaussian B μ₁ S₁) (projectedGaussian B μ₂ S₂) =
          klDiv (projectedGaussian A μ₁ S₁) (projectedGaussian A μ₂ S₂) := by
  obtain ⟨B, hB, hkl⟩ := exists_isUnitaryRows_klDiv_map_eq hA
  refine ⟨B, hB, fun μ₁ μ₂ S₁ S₂ ↦ ?_⟩
  rw [projectedGaussian_def, projectedGaussian_def, projectedGaussian_def, projectedGaussian_def]
  exact hkl (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)

end UnitaryReduction

/-! ### 3. Equal-covariance, equal-mean, whitened KLD, and properties of `gFun` -/

section SpecializationsAndGFun

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equal-covariance KLD formula:
`D(N(μ₁, Σ) ‖ N(μ₂, Σ)) = kldMeanTerm μ₁ μ₂ Σ`. -/
theorem toReal_klDiv_same_cov (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S)).toReal =
      kldMeanTerm μ₁ μ₂ S := by
  rw [toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ hS, kldMeanTerm_def]

/-- Symmetry of `kldMeanTerm` in the two mean vectors. -/
theorem kldMeanTerm_comm (μ₁ μ₂ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    kldMeanTerm μ₁ μ₂ S = kldMeanTerm μ₂ μ₁ S := by
  rw [kldMeanTerm_def, kldMeanTerm_def]
  have h : μ₁ - μ₂ = -(μ₂ - μ₁) := by abel
  rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Symmetry of equal-covariance multivariate Gaussian KLD. -/
theorem klDiv_multivariateGaussian_same_cov_comm (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      klDiv (multivariateGaussian μ₂ S) (multivariateGaussian μ₁ S) := by
  rw [klDiv_multivariateGaussian_same_cov μ₁ μ₂ hS,
    klDiv_multivariateGaussian_same_cov μ₂ μ₁ hS]
  have h : μ₁ - μ₂ = -(μ₂ - μ₁) := by abel
  rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Equal-mean KLD formula:
`D(N(μ, Σ₁) ‖ N(μ, Σ₂)) = kldCovTerm Σ₁ Σ₂`. -/
theorem toReal_klDiv_same_mean (μ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian μ S₁) (multivariateGaussian μ S₂)).toReal =
      kldCovTerm S₁ S₂ := by
  rw [toReal_klDiv_multivariateGaussian_same_mean μ hS₁ hS₂, kldCovTerm_def]

/-- Whitening identity for the covariance KLD term:
`D_Σ(S₁ ‖ S₂) = D_Σ(I ‖ S₁⁻¹/² S₂ S₁⁻¹/²)`. -/
theorem kldCovTerm_eq_whitened {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    kldCovTerm S₁ S₂ = kldCovTerm (1 : Matrix ι ι ℝ) (whitenedCov S₁ S₂) := by
  let R := Matrix.posDefInvSqrt S₁
  let C := Matrix.covSqrt S₁
  have hRC : R * C = 1 := hS₁.posDefInvSqrt_mul_covSqrt
  have hRR : R * R = S₁⁻¹ := hS₁.posDefInvSqrt_mul_self
  have hCC : C * C = S₁ := hS₁.posSemidef.covSqrt_mul_self
  have hS₂_inv : S₂ * S₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S₂ (isUnit_iff_ne_zero.mpr hS₂.det_pos.ne')
  have hdet : (whitenedCov S₁ S₂).det / (1 : Matrix ι ι ℝ).det = S₂.det / S₁.det := by
    rw [Matrix.det_one, div_one, whitenedCov_def, Matrix.det_mul, Matrix.det_mul]
    calc
      R.det * S₂.det * R.det = S₂.det * (R.det * R.det) := by ring
      _ = S₂.det * (R * R).det := by rw [Matrix.det_mul]
      _ = S₂.det * S₁⁻¹.det := by rw [hRR]
      _ = S₂.det / S₁.det := by
            rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]
  have hinv_eq : (whitenedCov S₁ S₂)⁻¹ = C * S₂⁻¹ * C := by
    refine Matrix.inv_eq_right_inv ?_
    rw [whitenedCov_def]
    calc
      (R * S₂ * R) * (C * S₂⁻¹ * C) = R * S₂ * (R * C) * S₂⁻¹ * C := by simp only [mul_assoc]
      _ = R * (S₂ * S₂⁻¹) * C := by rw [hRC, mul_one]; simp only [mul_assoc]
      _ = R * C := by rw [hS₂_inv, mul_one]
      _ = 1 := hRC
  have htr : ((whitenedCov S₁ S₂)⁻¹ * (1 : Matrix ι ι ℝ)).trace = (S₂⁻¹ * S₁).trace := by
    rw [mul_one, hinv_eq, mul_assoc, Matrix.trace_mul_comm C (S₂⁻¹ * C), Matrix.mul_assoc, hCC]
  rw [kldCovTerm_def, kldCovTerm_def, hdet, htr]

/-- Spectral sum expansion of `kldCovTerm 1 W` for any positive-definite `W`. -/
theorem kldCovTerm_one_eq_sum_gFun {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    kldCovTerm (1 : Matrix ι ι ℝ) W = ∑ i : ι, gFun (hW.isHermitian.eigenvalues i) := by
  let hWh := hW.isHermitian
  let U : Matrix ι ι ℝ := hWh.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal hWh.eigenvalues
  let Dinv : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (hWh.eigenvalues i)⁻¹
  have hpos : ∀ i, 0 < hWh.eigenvalues i := fun i ↦ hW.eigenvalues_pos i
  have hW_eq : W = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hWh.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hWh.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hWh.eigenvectorUnitary
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Dinv, (hpos i).ne']
    · simp [D, Dinv, hij]
  have hW_inv : W⁻¹ = U * Dinv * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      W * (U * Dinv * star U) = (U * D * star U) * (U * Dinv * star U) := by rw [hW_eq]
      _ = U * D * ((star U * U) * Dinv) * star U := by simp only [mul_assoc]
      _ = U * (D * Dinv) * star U := by rw [hUU, one_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hDDinv, mul_one, hUU']
  have hdet : Real.log (W.det / (1 : Matrix ι ι ℝ).det) =
      ∑ i : ι, Real.log (hWh.eigenvalues i) := by
    rw [Matrix.det_one, div_one, hWh.det_eq_prod_eigenvalues]
    exact Real.log_prod fun i _ ↦ (hpos i).ne'
  have htr : (W⁻¹ * (1 : Matrix ι ι ℝ)).trace = ∑ i : ι, (hWh.eigenvalues i)⁻¹ := by
    rw [mul_one, hW_inv, mul_assoc, Matrix.trace_mul_comm U (Dinv * star U),
      Matrix.mul_assoc, hUU, mul_one, Matrix.trace_diagonal]
  have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  rw [kldCovTerm_def, hdet, htr, hcard]
  simp_rw [gFun_def, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- Spectral sum formula for `kldCovTerm S₁ S₂` in terms of `gFun` evaluated on the eigenvalues of
`whitenedCov S₁ S₂`. -/
theorem kldCovTerm_eq_sum_gFun {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    kldCovTerm S₁ S₂ =
      ∑ i : ι, gFun ((isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvalues i) := by
  rw [kldCovTerm_eq_whitened hS₁ hS₂]
  exact kldCovTerm_one_eq_sum_gFun (posDef_whitenedCov hS₁ hS₂)

/-- Nonnegativity of `gFun` on `(0, ∞)`. -/
theorem gFun_nonneg {lam : ℝ} (hlam : 0 < lam) : 0 ≤ gFun lam := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hlam)
  rw [Real.log_inv] at hlog
  rw [gFun_def]
  linarith

/-- `gFun λ = 0` on `(0, ∞)` if and only if `λ = 1`. -/
theorem gFun_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) : gFun lam = 0 ↔ lam = 1 := by
  constructor
  · intro hzero
    by_contra hne
    have hinv_ne : lam⁻¹ ≠ 1 := inv_ne_one.mpr hne
    have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr hlam) hinv_ne
    rw [Real.log_inv] at hlog
    rw [gFun_def] at hzero
    linarith
  · intro h1
    rw [h1, gFun_one]

/-- `gFun` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_gFun : StrictAntiOn gFun (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hyx_pos : 0 < y / x := div_pos hy0 hx0
  have hyx_ne : y / x ≠ 1 := fun h ↦ hxy.ne' ((div_eq_one_iff_eq hx0.ne').mp h)
  have hlog := Real.log_lt_sub_one_of_pos hyx_pos hyx_ne
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hdiff : y / x - 1 + (y⁻¹ - x⁻¹) ≤ 0 := by
    have hinv : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
    have hfactor : y / x - 1 + (y⁻¹ - x⁻¹) = (y - x) / x * (1 - y⁻¹) := by
      field_simp [hx0.ne', hy0.ne']
      ring
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hxy.le) hx0.le)
      (sub_nonpos.mpr hinv)
  rw [gFun_def, gFun_def]
  linarith

/-- `gFun` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_gFun : StrictMonoOn gFun (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hy0 : 0 < y := lt_trans hx0 hxy
  have hxy_pos : 0 < x / y := div_pos hx0 hy0
  have hxy_ne : x / y ≠ 1 := fun h ↦ hxy.ne ((div_eq_one_iff_eq hy0.ne').mp h)
  have hlog := Real.log_lt_sub_one_of_pos hxy_pos hxy_ne
  rw [Real.log_div hx0.ne' hy0.ne'] at hlog
  have hdiff : 0 ≤ 1 - x / y + (y⁻¹ - x⁻¹) := by
    have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    have hfactor : 1 - x / y + (y⁻¹ - x⁻¹) = (y - x) / y * (1 - x⁻¹) := by
      field_simp [hx0.ne', hy0.ne']
      ring
    rw [hfactor]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hxy.le) hy0.le) (sub_nonneg.mpr hinv)
  rw [gFun_def, gFun_def]
  linarith

/-- `gFun` is antitone on `(0, 1]`. -/
theorem antitoneOn_gFun : AntitoneOn gFun (Set.Ioc 0 1) :=
  strictAntiOn_gFun.antitoneOn

/-- `gFun` is monotone on `[1, ∞)`. -/
theorem monotoneOn_gFun : MonotoneOn gFun (Set.Ici 1) :=
  strictMonoOn_gFun.monotoneOn

end SpecializationsAndGFun

/-! ### 4. Whitened compression, Poincaré optimality, and attainment -/

section PoincareOptimality

/-- **Whitened covariance compression identity**: for any full-row-rank
`A : Matrix (Fin r) (Fin d) ℝ`, setting `S₁r = A * S₁ * Aᵀ`, `S₂r = A * S₂ * Aᵀ`, and
`U = S₁¹/² * Aᵀ * S₁r⁻¹/²`, we have `Uᵀ * U = 1` and
`whitenedCov S₁r S₂r = Uᵀ * whitenedCov S₁ S₂ * U`. -/
theorem whitenedCov_congr_eq_conjTranspose_mul_mul {r d : ℕ}
    {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (S₂ : Matrix (Fin d) (Fin d) ℝ)
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    let S₁r := A * S₁ * Aᵀ
    let S₂r := A * S₂ * Aᵀ
    let U := Matrix.covSqrt S₁ * Aᵀ * Matrix.posDefInvSqrt S₁r
    Uᵀ * U = 1 ∧ whitenedCov S₁r S₂r = Uᵀ * whitenedCov S₁ S₂ * U := by
  intro S₁r S₂r U
  have hS₁r : S₁r.PosDef := posDef_congr_of_rank_eq hS₁ hA
  have hUT : Uᵀ = Matrix.posDefInvSqrt S₁r * A * Matrix.covSqrt S₁ := by
    simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS₁r.isSymm_posDefInvSqrt.eq, (Matrix.isSymm_covSqrt S₁).eq]
    simp only [Matrix.mul_assoc]
  have hS₁_sq : Matrix.covSqrt S₁ * Matrix.covSqrt S₁ = S₁ :=
    hS₁.posSemidef.covSqrt_mul_self
  have hS₁r_sq : Matrix.covSqrt S₁r * Matrix.covSqrt S₁r = S₁r :=
    hS₁r.posSemidef.covSqrt_mul_self
  have hS₁_id₁ : Matrix.covSqrt S₁ * Matrix.posDefInvSqrt S₁ = 1 :=
    hS₁.covSqrt_mul_posDefInvSqrt
  have hS₁_id₂ : Matrix.posDefInvSqrt S₁ * Matrix.covSqrt S₁ = 1 :=
    hS₁.posDefInvSqrt_mul_covSqrt
  have hS₁r_id₁ : Matrix.covSqrt S₁r * Matrix.posDefInvSqrt S₁r = 1 :=
    hS₁r.covSqrt_mul_posDefInvSqrt
  have hS₁r_id₂ : Matrix.posDefInvSqrt S₁r * Matrix.covSqrt S₁r = 1 :=
    hS₁r.posDefInvSqrt_mul_covSqrt
  refine ⟨?_, ?_⟩
  · have hleft : Uᵀ * U = Matrix.posDefInvSqrt S₁r *
        (A * (Matrix.covSqrt S₁ * Matrix.covSqrt S₁) * Aᵀ) * Matrix.posDefInvSqrt S₁r := by
      rw [hUT]
      dsimp only [U]
      simp only [Matrix.mul_assoc]
    have hmid : Matrix.posDefInvSqrt S₁r * S₁r * Matrix.posDefInvSqrt S₁r = 1 := by
      calc
        Matrix.posDefInvSqrt S₁r * S₁r * Matrix.posDefInvSqrt S₁r
          = Matrix.posDefInvSqrt S₁r * (Matrix.covSqrt S₁r * Matrix.covSqrt S₁r) *
              Matrix.posDefInvSqrt S₁r := by rw [hS₁r_sq]
        _ = (Matrix.posDefInvSqrt S₁r * Matrix.covSqrt S₁r) *
              (Matrix.covSqrt S₁r * Matrix.posDefInvSqrt S₁r) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS₁r_id₂, hS₁r_id₁, mul_one]
    rw [hleft, hS₁_sq]
    exact hmid
  · have hright : Uᵀ * whitenedCov S₁ S₂ * U = Matrix.posDefInvSqrt S₁r *
        (A * ((Matrix.covSqrt S₁ * Matrix.posDefInvSqrt S₁) * S₂ *
          (Matrix.posDefInvSqrt S₁ * Matrix.covSqrt S₁)) * Aᵀ) *
        Matrix.posDefInvSqrt S₁r := by
      rw [hUT, whitenedCov_def]
      dsimp only [U]
      simp only [Matrix.mul_assoc]
    rw [hright, hS₁_id₁, hS₁_id₂, Matrix.one_mul, Matrix.mul_one, ← whitenedCov_def]

private lemma sum_comp_le_top_of_antitone {d r : ℕ} (hrd : r ≤ d) {g : Fin d → ℝ}
    (hg : Antitone g) (σ : Fin r ↪ Fin d) :
    ∑ i : Fin r, g (σ i) ≤ ∑ i : Fin r, g ⟨i.1, lt_of_lt_of_le i.2 hrd⟩ := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let topFun : Fin r → Fin d := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hrd⟩
    have htopInj : Function.Injective topFun := fun i j hij ↦
      Fin.ext (by simpa [topFun] using congrArg Fin.val hij)
    let S : Finset (Fin d) := Finset.univ.image σ
    let T : Finset (Fin d) := Finset.univ.image topFun
    have hS_sum : ∑ i : Fin r, g (σ i) = ∑ x ∈ S, g x := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)]
    have hT_sum : ∑ i : Fin r, g (topFun i) = ∑ y ∈ T, g y := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ htopInj hab)]
    have hS_card : S.card = r := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_fin]
    have hT_card : T.card = r := by
      rw [Finset.card_image_of_injective _ htopInj, Finset.card_fin]
    have hdiff_card : (S \ T).card = (T \ S).card := by
      have h1 : (S ∩ T).card + (S \ T).card = r := by
        rw [Finset.card_inter_add_card_sdiff, hS_card]
      have h2 : (T ∩ S).card + (T \ S).card = r := by
        rw [Finset.card_inter_add_card_sdiff, hT_card]
      rw [Finset.inter_comm] at h2
      omega
    let x₀ : Fin d := ⟨r - 1, by omega⟩
    have hS_le : ∑ x ∈ S \ T, g x ≤ ∑ _x ∈ S \ T, g x₀ := by
      refine Finset.sum_le_sum fun x hx ↦ hg ?_
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      have hle : r ≤ x.1 := by
        by_contra hlt
        have hlt' : x.1 < r := Nat.lt_of_not_ge hlt
        exact hxT (Finset.mem_image.mpr ⟨⟨x.1, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      change r - 1 ≤ x.1
      omega
    have hT_ge : ∑ _y ∈ T \ S, g x₀ ≤ ∑ y ∈ T \ S, g y := by
      refine Finset.sum_le_sum fun y hy ↦ hg ?_
      have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hyT
      have hlt : y.1 < r := by
        rw [← hi]
        exact i.2
      change y.1 ≤ r - 1
      omega
    have hconst : ∑ _x ∈ S \ T, g x₀ = ∑ _y ∈ T \ S, g x₀ := by
      simp [Finset.sum_const, hdiff_card]
    have hST_eq : S \ (S ∩ T) = S \ T := by ext x; simp
    have hTS_eq : T \ (T ∩ S) = T \ S := by ext x; simp
    rw [hS_sum, hT_sum, ← Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S),
      ← Finset.sum_sdiff (Finset.inter_subset_left : T ∩ S ⊆ T), hST_eq, hTS_eq,
      Finset.inter_comm T S]
    linarith

/-- Any sum of `r` distinct values of `f : Fin d → ℝ` is bounded above by the sum of the top `r`
values ordered by `descOrderPerm f`. -/
theorem sum_comp_le_sum_descOrderPerm {d r : ℕ} (hrd : r ≤ d) (f : Fin d → ℝ)
    (σ : Fin r ↪ Fin d) :
    ∑ i : Fin r, f (σ i) ≤
      ∑ i : Fin r, f (descOrderPerm f ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) := by
  let perm := descOrderPerm f
  let σ' : Fin r ↪ Fin d := σ.trans perm.symm.toEmbedding
  have hrewrite : ∀ i : Fin r, f (σ i) = (fun k ↦ f (perm k)) (σ' i) := fun i ↦ by
    simp [σ', perm]
  simp_rw [hrewrite]
  exact sum_comp_le_top_of_antitone hrd (antitone_comp_descOrderPerm f) σ'

private lemma eigenvaluesInc_eq_eigenvalues_revEquiv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (i : Fin (Fintype.card (Fin d))) :
    hM.eigenvaluesInc i =
      hM.eigenvalues
        ((Fin.revPerm.trans
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))) i) := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def, Equiv.trans_apply, Fin.revPerm_apply]
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- **Equal-mean Poincaré separation optimality**: for any rank-`r` matrix
`A : Matrix (Fin r) (Fin d) ℝ` (`r ≤ d`) and positive-definite covariances `S₁, S₂`, the
equal-mean projected KLD is bounded above by the sum of the top `r` values of `gFun` on the
eigenvalues of `whitenedCov S₁ S₂`. -/
theorem toReal_klDiv_projectedGaussian_same_mean_le_topG {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {A : Matrix (Fin r) (Fin d) ℝ} (hA : A.rank = r) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal ≤
      ∑ i : Fin r, gFun (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) := by
  intro hW perm
  let S₁r := A * S₁ * Aᵀ
  let S₂r := A * S₂ * Aᵀ
  have hS₁r : S₁r.PosDef := posDef_congr_of_rank_eq hS₁ hA
  have hS₂r : S₂r.PosDef := posDef_congr_of_rank_eq hS₂ hA
  let hWr := isHermitian_whitenedCov hS₁r hS₂r.isHermitian
  have hW_pos : ∀ k : Fin d, 0 < hW.eigenvalues k :=
    fun k ↦ (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos k
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  let er : Fin (Fintype.card (Fin r)) ≃ Fin r :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r))))
  have he_eig : ∀ j, hW.eigenvaluesInc j = hW.eigenvalues (e j) :=
    fun j ↦ eigenvaluesInc_eq_eigenvalues_revEquiv hW j
  have her_eig : ∀ i, hWr.eigenvaluesInc i = hWr.eigenvalues (er i) :=
    fun i ↦ eigenvaluesInc_eq_eigenvalues_revEquiv hWr i
  let U := Matrix.covSqrt S₁ * Aᵀ * Matrix.posDefInvSqrt S₁r
  obtain ⟨hUTU, hW_comp⟩ := whitenedCov_congr_eq_conjTranspose_mul_mul hS₁ S₂ hA
  have hU_conj : Uᴴ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hUTU
  have hinter_raw := Matrix.Interlaces.conjTranspose_mul_mul hW hU_conj
  have hcong : hWr.eigenvaluesInc =
      (Matrix.isHermitian_conjTranspose_mul_mul U hW).eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW_comp)
      hWr (Matrix.isHermitian_conjTranspose_mul_mul U hW)
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin d) := by
    simpa only [Fintype.card_fin] using hrd
  have hinter_lo : ∀ i : Fin (Fintype.card (Fin r)),
      hW.eigenvaluesInc (Fin.castLE hcard i) ≤ hWr.eigenvaluesInc i := fun i ↦ by
    rw [hcong]
    exact hinter_raw.le_eigenvaluesInc i
  have hinter_hi : ∀ i : Fin (Fintype.card (Fin r)),
      hWr.eigenvaluesInc i ≤
        hW.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)),
          by have := i.2; omega⟩ := fun i ↦ by
    rw [hcong]
    exact hinter_raw.eigenvaluesInc_le i
  let σ₀Fun : Fin (Fintype.card (Fin r)) → Fin (Fintype.card (Fin d)) := fun i ↦
    if hWr.eigenvaluesInc i ≤ 1 then Fin.castLE hcard i
    else ⟨i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)), by have := i.2; omega⟩
  have hσ₀_inj : Function.Injective σ₀Fun := by
    intro i j hij
    by_cases hi : hWr.eigenvaluesInc i ≤ 1 <;> by_cases hj : hWr.eigenvaluesInc j ≤ 1
    · simp only [σ₀Fun, hi, hj, ↓reduceIte] at hij
      exact Fin.ext (by simpa using congrArg Fin.val hij)
    · have hlt : hWr.eigenvaluesInc i < hWr.eigenvaluesInc j :=
        lt_of_le_of_lt hi (lt_of_not_ge hj)
      have hij_lt : i < j := by
        by_contra hji
        exact absurd (hWr.eigenvaluesInc_mono (not_lt.mp hji)) (not_le.mpr hlt)
      simp only [σ₀Fun, hi, hj, ↓reduceIte] at hij
      have hval : i.1 = j.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)) :=
        congrArg Fin.val hij
      have hij_val : i.1 < j.1 := hij_lt
      omega
    · have hlt : hWr.eigenvaluesInc j < hWr.eigenvaluesInc i :=
        lt_of_le_of_lt hj (lt_of_not_ge hi)
      have hji_lt : j < i := by
        by_contra hij'
        exact absurd (hWr.eigenvaluesInc_mono (not_lt.mp hij')) (not_le.mpr hlt)
      simp only [σ₀Fun, hi, hj, ↓reduceIte] at hij
      have hval : i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)) = j.1 :=
        congrArg Fin.val hij
      have hji_val : j.1 < i.1 := hji_lt
      omega
    · simp only [σ₀Fun, hi, hj, ↓reduceIte] at hij
      have hval : i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)) =
          j.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)) := congrArg Fin.val hij
      exact Fin.ext (by omega)
  let σ₀ : Fin (Fintype.card (Fin r)) ↪ Fin (Fintype.card (Fin d)) := ⟨σ₀Fun, hσ₀_inj⟩
  have hg_dom : ∀ i : Fin (Fintype.card (Fin r)),
      gFun (hWr.eigenvaluesInc i) ≤ gFun (hW.eigenvaluesInc (σ₀ i)) := fun i ↦ by
    by_cases hi : hWr.eigenvaluesInc i ≤ 1
    · simp only [σ₀, σ₀Fun, Function.Embedding.coeFn_mk, hi, ↓reduceIte]
      have hlo_pos : 0 < hW.eigenvaluesInc (Fin.castLE hcard i) := by
        rw [he_eig]
        exact hW_pos _
      have hlo_le : hW.eigenvaluesInc (Fin.castLE hcard i) ≤ hWr.eigenvaluesInc i := hinter_lo i
      exact antitoneOn_gFun ⟨hlo_pos, hlo_le.trans hi⟩ ⟨lt_of_lt_of_le hlo_pos hlo_le, hi⟩ hlo_le
    · simp only [σ₀, σ₀Fun, Function.Embedding.coeFn_mk, hi, ↓reduceIte]
      have hi1 : 1 ≤ hWr.eigenvaluesInc i := (lt_of_not_ge hi).le
      have hhi_le : hWr.eigenvaluesInc i ≤
          hW.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin d) - Fintype.card (Fin r)),
            by have := i.2; omega⟩ := hinter_hi i
      exact monotoneOn_gFun hi1 (hi1.trans hhi_le) hhi_le
  let τ : Fin r ↪ Fin d := er.symm.toEmbedding.trans (σ₀.trans e.toEmbedding)
  have hkl_eq : (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal =
      ∑ i : Fin (Fintype.card (Fin r)), gFun (hWr.eigenvaluesInc i) := by
    rw [projectedGaussian_eq A μ hS₁.posSemidef, projectedGaussian_eq A μ hS₂.posSemidef,
      toReal_klDiv_same_mean _ hS₁r hS₂r, kldCovTerm_eq_sum_gFun hS₁r hS₂r]
    rw [← Equiv.sum_comp er (fun k ↦ gFun (hWr.eigenvalues k))]
    simp_rw [her_eig]
  have hsum_le_τ : ∑ i : Fin (Fintype.card (Fin r)), gFun (hWr.eigenvaluesInc i) ≤
      ∑ i : Fin r, gFun (hW.eigenvalues (τ i)) := by
    have hsum1 : ∑ i : Fin (Fintype.card (Fin r)), gFun (hWr.eigenvaluesInc i) ≤
        ∑ i : Fin (Fintype.card (Fin r)), gFun (hW.eigenvaluesInc (σ₀ i)) :=
      Finset.sum_le_sum fun i _ ↦ hg_dom i
    have hsum2 : ∑ i : Fin (Fintype.card (Fin r)), gFun (hW.eigenvaluesInc (σ₀ i)) =
        ∑ i : Fin r, gFun (hW.eigenvalues (τ i)) := by
      rw [← Equiv.sum_comp er (fun j ↦ gFun (hW.eigenvalues (τ j)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [τ, he_eig]
    exact hsum1.trans_eq hsum2
  rw [hkl_eq]
  exact hsum_le_τ.trans
    (sum_comp_le_sum_descOrderPerm hrd (fun k : Fin d ↦ gFun (hW.eigenvalues k)) τ)

/-- Explicit generalized-eigenvector projection matrix `A : Matrix (Fin r) (Fin d) ℝ` with rows
`v_i = S₁⁻¹/² u_{perm i}` achieving the Poincaré upper bound for equal-mean Gaussian KLD. -/
def topGProjMatrix {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    Matrix (Fin r) (Fin d) ℝ :=
  let hW := isHermitian_whitenedCov hS₁ hS₂
  let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
  Matrix.of fun i j ↦
    let u := hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)
    (Matrix.posDefInvSqrt S₁ *ᵥ u.ofLp) j

/-- Definitional unfolding of `topGProjMatrix`. -/
theorem topGProjMatrix_def {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    topGProjMatrix hrd S₁ S₂ hS₁ hS₂ =
      let hW := isHermitian_whitenedCov hS₁ hS₂
      let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
      Matrix.of fun i j ↦
        let u := hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)
        (Matrix.posDefInvSqrt S₁ *ᵥ u.ofLp) j := by
  unfold topGProjMatrix
  rfl

/-- Entrywise evaluation of `topGProjMatrix`. -/
@[simp, grind =]
theorem topGProjMatrix_apply {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian)
    (i : Fin r) (j : Fin d) :
    topGProjMatrix hrd S₁ S₂ hS₁ hS₂ i j =
      let hW := isHermitian_whitenedCov hS₁ hS₂
      let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
      let u := hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)
      (Matrix.posDefInvSqrt S₁ *ᵥ u.ofLp) j := by
  rw [topGProjMatrix_def]
  rfl

private lemma topGProjMatrix_eq_mul_posDefInvSqrt {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    let hW := isHermitian_whitenedCov hS₁ hS₂
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let U : Matrix (Fin r) (Fin d) ℝ := Matrix.of fun i j ↦
      hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) j
    topGProjMatrix hrd S₁ S₂ hS₁ hS₂ = U * Matrix.posDefInvSqrt S₁ := by
  intro hW perm U
  ext i j
  rw [topGProjMatrix_apply, Matrix.mul_apply, Matrix.mulVec]
  dsimp only [U, Matrix.of_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym : Matrix.posDefInvSqrt S₁ j k = Matrix.posDefInvSqrt S₁ k j := by
    simpa [Matrix.transpose_apply] using
      (congrFun (congrFun hS₁.isSymm_posDefInvSqrt.eq j) k).symm
  rw [hsym, mul_comm]

private lemma topGProjBasis_mul_transpose {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    let hW := isHermitian_whitenedCov hS₁ hS₂
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let U : Matrix (Fin r) (Fin d) ℝ := Matrix.of fun i j ↦
      hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) j
    U * Uᵀ = 1 := by
  intro hW perm U
  let idx : Fin r → Fin d := fun i ↦ perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦ by
    have h' := perm.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h')
  ext i₁ i₂
  rw [Matrix.mul_apply]
  have hinner :
      (∑ k : Fin d, U i₁ k * Uᵀ k i₂) =
        ⟪hW.eigenvectorBasis (idx i₁), hW.eigenvectorBasis (idx i₂)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [U, idx, Matrix.transpose_apply, Matrix.of_apply, dotProduct, star_trivial,
      mul_comm]
  rw [hinner, orthonormal_iff_ite.mp hW.eigenvectorBasis.orthonormal (idx i₁) (idx i₂)]
  simp only [Matrix.one_apply, hidx_inj.eq_iff]

/-- Orthonormality with respect to `S₁`: `A * S₁ * Aᵀ = 1` for `A = topGProjMatrix`. -/
theorem topGProjMatrix_mul_mul_transpose_eq_one {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    let A := topGProjMatrix hrd S₁ S₂ hS₁ hS₂
    A * S₁ * Aᵀ = 1 := by
  intro A
  let hW := isHermitian_whitenedCov hS₁ hS₂
  let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
  let U : Matrix (Fin r) (Fin d) ℝ := Matrix.of fun i j ↦
    hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) j
  have hA_eq : A = U * Matrix.posDefInvSqrt S₁ :=
    topGProjMatrix_eq_mul_posDefInvSqrt hrd S₁ S₂ hS₁ hS₂
  have hUU : U * Uᵀ = 1 := topGProjBasis_mul_transpose hrd S₁ S₂ hS₁ hS₂
  have hR_symm : (Matrix.posDefInvSqrt S₁)ᵀ = Matrix.posDefInvSqrt S₁ :=
    hS₁.isSymm_posDefInvSqrt.eq
  have hS₁_sq : Matrix.covSqrt S₁ * Matrix.covSqrt S₁ = S₁ :=
    hS₁.posSemidef.covSqrt_mul_self
  have hmiddle : Matrix.posDefInvSqrt S₁ * S₁ * Matrix.posDefInvSqrt S₁ = 1 := by
    calc
      Matrix.posDefInvSqrt S₁ * S₁ * Matrix.posDefInvSqrt S₁
        = Matrix.posDefInvSqrt S₁ * (Matrix.covSqrt S₁ * Matrix.covSqrt S₁) *
            Matrix.posDefInvSqrt S₁ := by rw [hS₁_sq]
      _ = (Matrix.posDefInvSqrt S₁ * Matrix.covSqrt S₁) *
            (Matrix.covSqrt S₁ * Matrix.posDefInvSqrt S₁) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hS₁.posDefInvSqrt_mul_covSqrt, hS₁.covSqrt_mul_posDefInvSqrt, mul_one]
  have hassoc : A * S₁ * Aᵀ =
      U * (Matrix.posDefInvSqrt S₁ * S₁ * Matrix.posDefInvSqrt S₁) * Uᵀ := by
    rw [hA_eq, Matrix.transpose_mul, hR_symm]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hmiddle, Matrix.mul_one]
  exact hUU

/-- Diagonalization of `S₂` under `topGProjMatrix`: `A * S₂ * Aᵀ` is the diagonal matrix of the
selected eigenvalues of `whitenedCov S₁ S₂`. -/
theorem topGProjMatrix_mul_right_mul_transpose_eq_diagonal {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    let hW := isHermitian_whitenedCov hS₁ hS₂
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let A := topGProjMatrix hrd S₁ S₂ hS₁ hS₂
    A * S₂ * Aᵀ = Matrix.diagonal fun i : Fin r ↦
      hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) := by
  intro hW perm A
  let idx : Fin r → Fin d := fun i ↦ perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦ by
    have h' := perm.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h')
  let U : Matrix (Fin r) (Fin d) ℝ := Matrix.of fun i j ↦ hW.eigenvectorBasis (idx i) j
  have hA_eq : A = U * Matrix.posDefInvSqrt S₁ :=
    topGProjMatrix_eq_mul_posDefInvSqrt hrd S₁ S₂ hS₁ hS₂
  have hR_symm : (Matrix.posDefInvSqrt S₁)ᵀ = Matrix.posDefInvSqrt S₁ :=
    hS₁.isSymm_posDefInvSqrt.eq
  have hAW : A * S₂ * Aᵀ = U * whitenedCov S₁ S₂ * Uᵀ := by
    rw [hA_eq, Matrix.transpose_mul, hR_symm, whitenedCov_def]
    simp only [Matrix.mul_assoc]
  rw [hAW]
  ext i₁ i₂
  rw [Matrix.mul_apply]
  have hW_col : ∀ k : Fin d, (whitenedCov S₁ S₂ * Uᵀ) k i₂ =
      hW.eigenvalues (idx i₂) * (hW.eigenvectorBasis (idx i₂)) k := fun k ↦ by
    rw [Matrix.mul_apply]
    have hmul : (∑ l : Fin d, whitenedCov S₁ S₂ k l * Uᵀ l i₂) =
        (whitenedCov S₁ S₂ *ᵥ (hW.eigenvectorBasis (idx i₂)).ofLp) k := by
      simp [U, Matrix.mulVec, dotProduct]
    rw [hmul, hW.mulVec_eigenvectorBasis (idx i₂)]
    simp [smul_eq_mul]
  calc
    ∑ k : Fin d, (U * whitenedCov S₁ S₂) i₁ k * Uᵀ k i₂
      = ∑ k : Fin d, U i₁ k * (whitenedCov S₁ S₂ * Uᵀ) k i₂ := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = hW.eigenvalues (idx i₂) *
          ⟪hW.eigenvectorBasis (idx i₁), hW.eigenvectorBasis (idx i₂)⟫_ℝ := by
          simp_rw [hW_col, U, Matrix.of_apply]
          have hterm : ∀ k : Fin d,
              (hW.eigenvectorBasis (idx i₁)).ofLp k *
                (hW.eigenvalues (idx i₂) * (hW.eigenvectorBasis (idx i₂)).ofLp k) =
              hW.eigenvalues (idx i₂) *
                ((hW.eigenvectorBasis (idx i₂)).ofLp k *
                  (hW.eigenvectorBasis (idx i₁)).ofLp k) := fun k ↦ by ring
          simp_rw [hterm, ← Finset.mul_sum]
          congr 1
    _ = (Matrix.diagonal fun i : Fin r ↦ hW.eigenvalues (idx i)) i₁ i₂ := by
          simp only [orthonormal_iff_ite.mp hW.eigenvectorBasis.orthonormal (idx i₁) (idx i₂),
            hidx_inj.eq_iff, Matrix.diagonal_apply]
          split_ifs with h <;> simp [h]

/-- `topGProjMatrix` has full row rank `r`. -/
theorem topGProjMatrix_rank {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    (topGProjMatrix hrd S₁ S₂ hS₁ hS₂).rank = r := by
  have hpd : (topGProjMatrix hrd S₁ S₂ hS₁ hS₂ * S₁ *
      (topGProjMatrix hrd S₁ S₂ hS₁ hS₂)ᵀ).PosDef := by
    rw [topGProjMatrix_mul_mul_transpose_eq_one hrd S₁ S₂ hS₁ hS₂]
    exact Matrix.PosDef.one
  simpa only [Fintype.card_fin] using
    (hS₁.mul_mul_transpose_same_iff_rank_eq_card (topGProjMatrix hrd S₁ S₂ hS₁ hS₂)).mp hpd

/-- Each row of `topGProjMatrix` is a generalized eigenvector of the matrix pair `(S₂, S₁)` for
the corresponding selected eigenvalue of `whitenedCov S₁ S₂`. -/
theorem isPencilEigenpair_topGProjMatrix_row {d r : ℕ} (hrd : r ≤ d)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian)
    (i : Fin r) :
    let hW := isHermitian_whitenedCov hS₁ hS₂
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    Matrix.IsPencilEigenpair S₂ S₁
      (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩))
      (topGProjMatrix hrd S₁ S₂ hS₁ hS₂ i) := by
  intro hW perm
  let idx : Fin d := perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩
  let u := hW.eigenvectorBasis idx
  let R := Matrix.posDefInvSqrt S₁
  let C := Matrix.covSqrt S₁
  have hrow : topGProjMatrix hrd S₁ S₂ hS₁ hS₂ i = R *ᵥ u.ofLp := by
    ext j
    exact topGProjMatrix_apply hrd S₁ S₂ hS₁ hS₂ i j
  rw [hrow, Matrix.isPencilEigenpair_iff]
  refine ⟨?_, ?_⟩
  · intro hv
    have hu0 : u.ofLp = 0 := by
      calc
        u.ofLp = (C * R) *ᵥ u.ofLp := by rw [hS₁.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
        _ = C *ᵥ (R *ᵥ u.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    have hu_norm : ‖u‖ = 1 := hW.eigenvectorBasis.orthonormal.1 idx
    have hu_zero : u = 0 := PiLp.ext fun k ↦ congrFun hu0 k
    rw [hu_zero, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  · have hW_eig : (R * S₂ * R) *ᵥ u.ofLp = hW.eigenvalues idx • u.ofLp := by
      rw [← whitenedCov_def]
      exact hW.mulVec_eigenvectorBasis idx
    have hS₂_eq : S₂ *ᵥ (R *ᵥ u.ofLp) = C *ᵥ (hW.eigenvalues idx • u.ofLp) := by
      calc
        S₂ *ᵥ (R *ᵥ u.ofLp)
          = (C * R) *ᵥ (S₂ *ᵥ (R *ᵥ u.ofLp)) := by
              rw [hS₁.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
        _ = C *ᵥ ((R * S₂ * R) *ᵥ u.ofLp) := by
              simp only [Matrix.mulVec_mulVec, mul_assoc]
        _ = C *ᵥ (hW.eigenvalues idx • u.ofLp) := by rw [hW_eig]
    have hS₁_eq : S₁ *ᵥ (R *ᵥ u.ofLp) = C *ᵥ u.ofLp := by
      calc
        S₁ *ᵥ (R *ᵥ u.ofLp)
          = ((C * C) * R) *ᵥ u.ofLp := by
              rw [hS₁.posSemidef.covSqrt_mul_self, Matrix.mulVec_mulVec]
        _ = C *ᵥ ((C * R) *ᵥ u.ofLp) := by
              simp only [mul_assoc, Matrix.mulVec_mulVec]
        _ = C *ᵥ u.ofLp := by
              rw [hS₁.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
    rw [hS₂_eq, hS₁_eq, Matrix.mulVec_smul]

/-- **Attainment of the Poincaré upper bound**: projecting along `topGProjMatrix` achieves the
exact top-`r` sum of `gFun` on the eigenvalues of `whitenedCov S₁ S₂`. -/
theorem toReal_klDiv_projectedGaussian_same_mean_topGProjMatrix {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    let A := topGProjMatrix hrd S₁ S₂ hS₁ hS₂.isHermitian
    (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal =
      ∑ i : Fin r, gFun (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) := by
  intro hW perm A
  have hA_rank : A.rank = r := topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian
  have hS₁r : (A * S₁ * Aᵀ).PosDef := posDef_congr_of_rank_eq hS₁ hA_rank
  have hS₂r : (A * S₂ * Aᵀ).PosDef := posDef_congr_of_rank_eq hS₂ hA_rank
  have h1 : A * S₁ * Aᵀ = 1 :=
    topGProjMatrix_mul_mul_transpose_eq_one hrd S₁ S₂ hS₁ hS₂.isHermitian
  let lam : Fin r → ℝ := fun i ↦ hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)
  have h2 : A * S₂ * Aᵀ = Matrix.diagonal lam :=
    topGProjMatrix_mul_right_mul_transpose_eq_diagonal hrd S₁ S₂ hS₁ hS₂.isHermitian
  have hlam_pos : ∀ i : Fin r, 0 < lam i :=
    fun i ↦ (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos _
  have h2_inv : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal fun i ↦ (lam i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [(hlam_pos i).ne']
    · simp [hij]
  rw [projectedGaussian_eq A μ hS₁.posSemidef, projectedGaussian_eq A μ hS₂.posSemidef,
    toReal_klDiv_same_mean _ hS₁r hS₂r, kldCovTerm_def, h1, h2, Matrix.det_one, div_one,
    Matrix.det_diagonal, Real.log_prod (fun i _ ↦ (hlam_pos i).ne'), h2_inv,
    mul_one, Matrix.trace_diagonal, Fintype.card_fin]
  have hcard : (r : ℝ) = ∑ _i : Fin r, (1 : ℝ) := by simp
  rw [hcard]
  dsimp only [lam]
  simp_rw [gFun_def, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- Existence of a full-row-rank `r × d` projection matrix attaining the equal-mean Poincaré
upper bound. -/
theorem exists_rank_eq_klDiv_projectedGaussian_same_mean_eq_topG {d r : ℕ} (hrd : r ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
    let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
    ∃ A : Matrix (Fin r) (Fin d) ℝ, A.rank = r ∧
      (klDiv (projectedGaussian A μ S₁) (projectedGaussian A μ S₂)).toReal =
        ∑ i : Fin r, gFun (hW.eigenvalues (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩)) :=
  ⟨topGProjMatrix hrd S₁ S₂ hS₁ hS₂.isHermitian,
    topGProjMatrix_rank hrd S₁ S₂ hS₁ hS₂.isHermitian,
    toReal_klDiv_projectedGaussian_same_mean_topGProjMatrix hrd μ hS₁ hS₂⟩

end PoincareOptimality

end Papers.arxiv_2408_05827

end
