module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, and
   Giuseppe Toscani, "How to measure multidimensional variation?", arXiv:2411.19529,
   https://arxiv.org/abs/2411.19529, 2024. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19529.Properties
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The Squared Multivariate Gini Index `G₂`, Axiomatic Properties, and Influence Function

This module formalizes Sections 3 (remarks and coherence) and 4.1 of `arXiv:2411.19529`,
establishing the equivalence $G_2(\mu) = \sqrt{n}\,\gamma_{VN}(\mu)$,
the six axiomatic properties of $G_2$ (coherence, scale invariance, splitting uncorrelated features
and its harmonic-mean bounds Corollary 1, rising tide, cloning, and dimension
stability), the failures of $\gamma_{VN}$ on the harmonic-mean bounds, cloning, and dimension
stability, and the influence function of $G_2$ together with the sign/missing-term discrepancy in
the printed influence-function formula (`Erratum 4`).

## Main declarations

- **Section 3 remarks & coherence**: `IsScaleInvariant.eq_zcaCorrWhiten`,
  `inner_whitening_nonneg_iff`, `inner_covMatrix_inv_fin1_nonneg_iff`,
  `inner_covMatrix_inv_fin1_pos_iff`, `mcvVN_coherent`, `mcvR_coherent`, `mcvVV_coherent`,
  `giniMCV_coherent`.
- **Main equivalence**: `integral_mahalanobisForm_sub_prod`,
  `giniMCV_eq_sqrt_card_div_mahalanobis`, `giniMCV_eq_sqrt_card_mul_mcvVN`.
- **Scale invariance**: `mcvVN_map_linear`, `giniMCV_map_linear`, `mcvVN_isScaleInvariant`,
  `giniMCV_isScaleInvariant`.
- **SUF & harmonic-mean bounds**: `mahalanobisForm_eq_sum_inv_univCV_sq`,
  `giniMCV_eq_harmonic_univCV`, `giniMCV_isSUF`, `mcvVN_eq_unnorm_harmonic_univCV`, `mcvVN_isSUF`,
  `whitenZCA`, `isRegular_whitenZCA`, `covMatrix_whitenZCA`, `giniMCV_whitenZCA`,
  `univCV_whitenZCA_proj`, `inf_univCV_whitenZCA_le_giniMCV`, `giniMCV_le_sup_univCV_whitenZCA`,
  `giniMCV_eq_const_of_univCV_whitenZCA_eq`, `restrictSub`, `isRegular_map_restrictSub`,
  `giniMCV_replace_principalComponents`, `mcvVN_not_cor1`.
- **Rising tide**: `mcvVN_map_add_const_le`, `giniMCV_map_add_const_le`, `mcvVN_isRisingTide`,
  `giniMCV_isRisingTide`.
- **Cloning**: `meanVec_cloneMeasure`, `covMatrix_cloneMeasure`, `mahalanobisForm_cloneMeasure`,
  `giniMCV_isCloning`, `mcvVN_not_isCloning`.
- **Dimension stability**: `meanVec_projCastSucc`, `covMatrix_projCastSucc`, `consistent_meanVec`,
  `consistent_var_proj`, `covMatrix_consistent_indep`, `mahalanobisForm_consistent_indep`,
  `giniMCV_isDimensionStable`, `mcvVN_not_isDimensionStable`.
- **Influence function & Erratum 4**: `contaminate`, `isProbabilityMeasure_contaminate`,
  `memLp_contaminate`, `meanVec_contaminate`, `covMatrix_contaminate`,
  `posDef_covMatrix_contaminate`, `covMatrix_contaminate_inv`,
  `mahalanobisForm_contaminate_meanVec`, `giniMCV_contaminate_eq`,
  `giniMCV_influenceFunction_hasDerivWithinAt`, `erratum_influenceFunction_giniMCV_printed_ne`.

## Source correspondence

Corresponds to Sections 3 and 4.1 of `arxiv_MCV.tex`
(`lines 446–837`): coherence (`line 446`, `673–680`), scale-invariance & rising-tide remarks
(`463`, `515–519`), Theorem 1 (`609–645`), scale invariance (`684–687`), SUF and
Corollary 1 (`689–734`), rising tide (`742–765`), cloning (`772–798`), dimension
stability (`802–818`), and influence function (`821–837`).

## Formalization Notes

- Section 4.1 (`line 832`): the printed influence function
  $\frac{\sqrt{n}}{2(\bm^T\Sigma^{-1}\bm)^{3/2}}\big((\bm^T\Sigma^{-1}\bm)^2 -
  2\bm^T\Sigma^{-1}(\bx-\bm)\big)$ omits the quadratic term
  $\big((\bx-\bm)^T\Sigma^{-1}\bm\big)^2$ and writes $+(\bm^T\Sigma^{-1}\bm)^2$ instead of
  $-\bm^T\Sigma^{-1}\bm$, giving the opposite sign at $\bx = \bm$
  (`giniMCV_influenceFunction_hasDerivWithinAt`, `erratum_influenceFunction_giniMCV_printed_ne`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_19529

/-! ### 1. Section 3 Remarks and Remaining Coherence Lemmas -/

section Section3Remarks

/-- If `γ` is scale invariant, then evaluating `γ` on the ZCA-cor whitened pushforward
`μ.map (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin` yields `γ n μ`. -/
theorem IsScaleInvariant.eq_zcaCorrWhiten
    {γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hγ : IsScaleInvariant γ) {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    γ n (μ.map (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin) = γ n μ := by
  have hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ)
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)) :=
    hμ.covPosDef.zcaCorrWhiten_spec.1
  have hdet : IsUnit (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit_left
  exact (isScaleInvariant_def γ).mp hγ n μ hμ _ hdet

/-- For any positive-definite covariance matrix `S` and whitening matrix `W` of `S`,
the whitened inner product `⟪W c, W m⟫` is nonnegative iff `⟪c, S⁻¹ m⟫` is nonnegative. -/
theorem inner_whitening_nonneg_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W)
    (c m : EuclideanSpace ℝ ι) :
    0 ≤ inner ℝ (W.toEuclideanLin c) (W.toEuclideanLin m) ↔
      0 ≤ inner ℝ c (S⁻¹.toEuclideanLin m) := by
  have hWtW : Wᵀ * W = S⁻¹ := hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv.mp hW
  have heq : inner ℝ (W.toEuclideanLin c) (W.toEuclideanLin m) =
      inner ℝ c (S⁻¹.toEuclideanLin m) := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change inner ℝ c ((Matrix.toLpLin 2 2 Wᵀ ∘ₗ Matrix.toLpLin 2 2 W) m) = _
    rw [← Matrix.toLpLin_mul_same, hWtW]
  rw [heq]

private lemma covMatrix_fin1_inv_apply {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsRegular μ) :
    (TauCeti.covMatrix μ)⁻¹ 0 0 = (TauCeti.covMatrix μ 0 0)⁻¹ := by
  have hS : (TauCeti.covMatrix μ).PosDef := hμ.covPosDef
  have hdet : IsUnit (TauCeti.covMatrix μ).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hmul : (TauCeti.covMatrix μ * (TauCeti.covMatrix μ)⁻¹) 0 0 = 1 := by
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_one] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma inner_covMatrix_inv_fin1_eq {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsRegular μ) (c : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) =
      (TauCeti.covMatrix μ 0 0)⁻¹ * (c 0 * meanVec μ 0) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, covMatrix_fin1_inv_apply hμ]
  ring

/-- On `Fin 1` with `IsRegular μ`, `0 ≤ ⟪c, Σ⁻¹ m⟫` iff `0 ≤ c 0 * meanVec μ 0`. -/
theorem inner_covMatrix_inv_fin1_nonneg_iff {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsRegular μ) (c : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) ↔
      0 ≤ c 0 * meanVec μ 0 := by
  rw [inner_covMatrix_inv_fin1_eq hμ c]
  exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hμ.covPosDef.diag_pos)

/-- On `Fin 1` with `IsRegular μ`, `0 < ⟪c, Σ⁻¹ m⟫` iff `0 < c 0 * meanVec μ 0`. -/
theorem inner_covMatrix_inv_fin1_pos_iff {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsRegular μ) (c : EuclideanSpace ℝ (Fin 1)) :
    0 < inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) ↔
      0 < c 0 * meanVec μ 0 := by
  rw [inner_covMatrix_inv_fin1_eq hμ c]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hμ.covPosDef.diag_pos)

private lemma meanVec_fin1_ne_zero {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hμ : IsRegular μ) :
    meanVec μ 0 ≠ 0 := fun h0 ↦ hμ.meanNeZero (by ext i; fin_cases i; exact h0)

/-- The Voinov–Nikulin multivariate coefficient of variation `mcvVN` is coherent. -/
theorem mcvVN_coherent : IsCoherent (fun _ μ ↦ mcvVN μ) := by
  intro μ _ hμ; dsimp only
  rw [mcvVN_def, univCV_def, integral_id_map_fin1Equiv hμ.integrable,
    variance_id_map_fin1Equiv hμ.memLp]
  have hm0 : meanVec μ 0 ≠ 0 := meanVec_fin1_ne_zero hμ
  have hvar : 0 < TauCeti.covMatrix μ 0 0 := hμ.covPosDef.diag_pos
  have hform : mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) =
      (TauCeti.covMatrix μ 0 0)⁻¹ * (meanVec μ 0) ^ 2 := by
    rw [mahalanobisForm_def, inner_covMatrix_inv_fin1_eq hμ (meanVec μ)]; ring
  have hdiv : 1 / ((TauCeti.covMatrix μ 0 0)⁻¹ * (meanVec μ 0) ^ 2) =
      TauCeti.covMatrix μ 0 0 / (meanVec μ 0) ^ 2 := by
    field_simp [hvar.ne', hm0]
  rw [hform, hdiv, Real.sqrt_div hvar.le, Real.sqrt_sq_eq_abs]

/-- The Reyment multivariate coefficient of variation `mcvR` is coherent. -/
theorem mcvR_coherent : IsCoherent (fun _ μ ↦ mcvR μ) := by
  intro μ _ hμ; dsimp only
  rw [mcvR_def, univCV_def, integral_id_map_fin1Equiv hμ.integrable,
    variance_id_map_fin1Equiv hμ.memLp, Matrix.det_fin_one, Fintype.card_fin]
  have hnorm : ‖meanVec μ‖ ^ 2 = (meanVec μ 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, show ((1 : ℕ) : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one,
    Real.sqrt_div hμ.covPosDef.diag_pos.le, Real.sqrt_sq_eq_abs]

/-- The Van Valen multivariate coefficient of variation `mcvVV` is coherent. -/
theorem mcvVV_coherent : IsCoherent (fun _ μ ↦ mcvVV μ) := by
  intro μ _ hμ; dsimp only
  rw [mcvVV_def, univCV_def, integral_id_map_fin1Equiv hμ.integrable,
    variance_id_map_fin1Equiv hμ.memLp]
  have htr : (TauCeti.covMatrix μ).trace = TauCeti.covMatrix μ 0 0 := by simp [Matrix.trace]
  have hnorm : ‖meanVec μ‖ ^ 2 = (meanVec μ 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
  rw [htr, hnorm, Real.sqrt_div hμ.covPosDef.diag_pos.le, Real.sqrt_sq_eq_abs]

end Section3Remarks

/-! ### 2. Main Equivalence Theorem (`G₂ = √n γ_VN`) and Coherence of `G₂` -/

section MainEquivalence

/-- For any regular probability measure `μ` on `EuclideanSpace ℝ ι`, the mean squared Mahalanobis
distance between two independent samples equals `2 * Fintype.card ι`. -/
theorem integral_mahalanobisForm_sub_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2) ∂(μ.prod μ) =
      2 * (Fintype.card ι : ℝ) := by
  let S := TauCeti.covMatrix μ
  let W := Matrix.zcaCorrWhiten S
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := W.toEuclideanLin.toContinuousLinearMap
  have hW : Matrix.IsWhiteningMatrix S W := hμ.covPosDef.zcaCorrWhiten_spec.1
  have hpt : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      mahalanobisForm S (z.1 - z.2)) = fun z ↦ ‖L z.1 - L z.2‖ ^ 2 := by
    ext z; rw [mahalanobisForm_eq_norm_sq_whitening hμ.covPosDef hW, map_sub]; rfl
  have hmemL : MemLp (fun x ↦ L x) 2 μ := hμ.memLp.continuousLinearMap_comp L
  have hprod := TauCeti.integral_norm_sub_sq_prod hmemL
  let ν : Measure (EuclideanSpace ℝ ι) := μ.map L
  have hν_mem : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id L.continuous.aemeasurable).mpr hmemL
  have hcovν : TauCeti.covMatrix ν = 1 := by
    change TauCeti.covMatrix (μ.map W.toEuclideanLin) = 1
    rw [covMatrix_map_linear hμ.memLp W]
    exact Matrix.isWhiteningMatrix_iff.mp hW
  have hint_sq : ∫ x, ‖L x‖ ^ 2 ∂μ = ∫ y, ‖y‖ ^ 2 ∂ν :=
    (integral_map L.continuous.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hint_id : ∫ x, L x ∂μ = ∫ y, y ∂ν :=
    (integral_map L.continuous.aemeasurable aestronglyMeasurable_id).symm
  have htrace := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    ν hν_mem 0
  simp only [sub_zero, hcovν, Matrix.trace_one] at htrace
  rw [hpt, hprod, probReal_univ, one_mul, hint_sq, hint_id, htrace]
  ring

/-- Squared Gini multivariate coefficient of variation in terms of dimension and Mahalanobis form:
`giniMCV μ = √(n / (mᵀ Σ⁻¹ m))`. -/
theorem giniMCV_eq_sqrt_card_div_mahalanobis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    giniMCV μ =
      Real.sqrt ((Fintype.card ι : ℝ) / mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)) := by
  have hpos : 0 < mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) :=
    mahalanobisForm_pos_of_ne_zero hμ.covPosDef hμ.meanNeZero
  rw [giniMCV_def, integral_mahalanobisForm_sub_prod hμ]; congr 1; field_simp [hpos.ne']

/-- Fundamental equivalence between `G₂` and Voinov–Nikulin's MCV:
`giniMCV μ = √(Fintype.card ι) * mcvVN μ`. -/
theorem giniMCV_eq_sqrt_card_mul_mcvVN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    giniMCV μ = Real.sqrt (Fintype.card ι : ℝ) * mcvVN μ := by
  rw [giniMCV_eq_sqrt_card_div_mahalanobis hμ, mcvVN_def,
    ← Real.sqrt_mul (Nat.cast_nonneg (Fintype.card ι))]
  congr 1; ring

/-- The squared Gini multivariate coefficient of variation `giniMCV` is coherent. -/
theorem giniMCV_coherent : IsCoherent (fun _ μ ↦ giniMCV μ) := by
  intro μ _ hμ
  dsimp only
  rw [giniMCV_eq_sqrt_card_mul_mcvVN hμ, Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_mul]
  exact mcvVN_coherent μ hμ

end MainEquivalence

/-! ### 3. Scale Invariance -/

section ScaleInvariance

/-- Pushforward along an invertible linear map leaves `mcvVN` invariant. -/
theorem mcvVN_map_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    mcvVN (μ.map A.toEuclideanLin) = mcvVN μ := by
  rw [mcvVN_def, mcvVN_def, covMatrix_map_linear hμ.memLp A, meanVec_map_linear hμ.integrable A,
    mahalanobisForm_map_linear hA]

/-- Pushforward along an invertible linear map leaves `giniMCV` invariant. -/
theorem giniMCV_map_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    giniMCV (μ.map A.toEuclideanLin) = giniMCV μ := by
  have hμA : IsRegular (μ.map A.toEuclideanLin) := hμ.map_linear hA
  rw [giniMCV_eq_sqrt_card_mul_mcvVN hμA, giniMCV_eq_sqrt_card_mul_mcvVN hμ,
    mcvVN_map_linear hμ A hA]

/-- Voinov–Nikulin's coefficient of variation `mcvVN` is scale invariant. -/
theorem mcvVN_isScaleInvariant : IsScaleInvariant (fun _ μ ↦ mcvVN μ) := by
  intro n μ _ hμ A hA
  exact mcvVN_map_linear hμ A hA

/-- The squared Gini coefficient of variation `giniMCV` is scale invariant. -/
theorem giniMCV_isScaleInvariant : IsScaleInvariant (fun _ μ ↦ giniMCV μ) := by
  intro n μ _ hμ A hA
  exact giniMCV_map_linear hμ A hA

end ScaleInvariance

/-! ### 4. Splitting Uncorrelated Features (SUF) and Harmonic-Mean Bounds -/

section SUFAndHarmonicBounds

private lemma univCV_proj_eq {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) (i : ι) :
    univCV (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) =
      Real.sqrt (TauCeti.covMatrix μ i i) / |meanVec μ i| := by
  have hcoord : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hint : ∫ x : ℝ, x ∂(μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) = meanVec μ i := by
    rw [show (fun x : ℝ ↦ x) = id from rfl,
      integral_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable
        aestronglyMeasurable_id,
      meanVec_apply hμ.integrable i]
    rfl
  have hvar : Var[id; μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)] = TauCeti.covMatrix μ i i := by
    rw [variance_map aemeasurable_id (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable,
      TauCeti.covMatrix_apply, covariance_self hcoord.aemeasurable]
    rfl
  rw [univCV_def, hint, hvar]

/-- For a regular probability measure with diagonal covariance matrix and nonzero marginal means,
the Mahalanobis form `mᵀ Σ⁻¹ m` equals the sum of reciprocal squared univariate coefficients of
variation `∑ i, (CV(X_i)²)⁻¹`. -/
theorem mahalanobisForm_eq_sum_inv_univCV_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (hdiag : ∀ i j, i ≠ j → TauCeti.covMatrix μ i j = 0) (hmean : ∀ i, meanVec μ i ≠ 0) :
    mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) =
      ∑ i : ι, ((univCV (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹ := by
  have hS : TauCeti.covMatrix μ = Matrix.diagonal (fun i ↦ TauCeti.covMatrix μ i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]; exact hdiag i j hij
  have hSinv : (TauCeti.covMatrix μ)⁻¹ =
      Matrix.diagonal (fun i ↦ (TauCeti.covMatrix μ i i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => enter [1]; rw [hS]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, mul_inv_cancel₀ hμ.covPosDef.diag_pos.ne', Matrix.one_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [mahalanobisForm_def, hSinv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [univCV_proj_eq hμ i]
  have hvar : 0 < TauCeti.covMatrix μ i i := hμ.covPosDef.diag_pos
  have hsq : (Real.sqrt (TauCeti.covMatrix μ i i) / |meanVec μ i|) ^ 2 =
      TauCeti.covMatrix μ i i / (meanVec μ i) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hvar.le, sq_abs]
  rw [hsq, inv_div]
  have hm : meanVec μ i ≠ 0 := hmean i
  field_simp [hvar.ne', hm]

/-- Harmonic-mean formula for `giniMCV` on uncorrelated (diagonal-covariance) regular measures. -/
theorem giniMCV_eq_harmonic_univCV {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (hdiag : ∀ i j, i ≠ j → TauCeti.covMatrix μ i j = 0) (hmean : ∀ i, meanVec μ i ≠ 0) :
    giniMCV μ =
      Real.sqrt ((Fintype.card ι : ℝ) /
        ∑ i : ι, ((univCV (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹) := by
  rw [giniMCV_eq_sqrt_card_div_mahalanobis hμ, mahalanobisForm_eq_sum_inv_univCV_sq hμ hdiag hmean]

/-- The squared Gini coefficient of variation `giniMCV` satisfies SUF. -/
theorem giniMCV_isSUF : IsSUF (fun _ μ ↦ giniMCV μ) := by
  intro n
  refine ⟨fun y ↦ Real.sqrt ((n : ℝ) / ∑ i : Fin n, ((y i) ^ 2)⁻¹),
    fun _ ↦ Real.sqrt_nonneg _, fun μ _ hμ hdiag hmean ↦ ?_⟩
  simp only [giniMCV_coherent.proj_fin1Equiv hμ (hmean _)]
  simpa only [Fintype.card_fin] using giniMCV_eq_harmonic_univCV hμ hdiag hmean

/-- Unnormalized harmonic-mean formula for `mcvVN` on uncorrelated regular measures. -/
theorem mcvVN_eq_unnorm_harmonic_univCV {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (hdiag : ∀ i j, i ≠ j → TauCeti.covMatrix μ i j = 0) (hmean : ∀ i, meanVec μ i ≠ 0) :
    mcvVN μ =
      Real.sqrt (1 / ∑ i : ι, ((univCV (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹) := by
  rw [mcvVN_def, mahalanobisForm_eq_sum_inv_univCV_sq hμ hdiag hmean]

/-- Voinov–Nikulin's coefficient of variation `mcvVN` satisfies SUF. -/
theorem mcvVN_isSUF : IsSUF (fun _ μ ↦ mcvVN μ) := by
  intro n
  refine ⟨fun y ↦ Real.sqrt (1 / ∑ i : Fin n, ((y i) ^ 2)⁻¹),
    fun _ ↦ Real.sqrt_nonneg _, fun μ _ hμ hdiag hmean ↦ ?_⟩
  simp only [mcvVN_coherent.proj_fin1Equiv hμ (hmean _)]
  exact mcvVN_eq_unnorm_harmonic_univCV hμ hdiag hmean

/-- The ZCA-cor whitened (principal-component) measure `μ.map (W_μ^{ZCA})`. -/
@[expose, nolint defsWithUnderscore]
def whitenZCA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι) :=
  μ.map (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin

/-- Unfolding lemma for `whitenZCA`. -/
theorem whitenZCA_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    whitenZCA μ = μ.map (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin := rfl

instance isProbabilityMeasure_whitenZCA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (whitenZCA μ) := by
  rw [whitenZCA_def]
  infer_instance

/-- `whitenZCA μ` is regular whenever `μ` is a regular probability measure. -/
theorem isRegular_whitenZCA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    IsRegular (whitenZCA μ) := by
  have hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ)
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)) :=
    hμ.covPosDef.zcaCorrWhiten_spec.1
  rw [whitenZCA_def]
  exact hμ.map_linear ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit_left)

/-- The covariance matrix of `whitenZCA μ` is the identity matrix `1`. -/
theorem covMatrix_whitenZCA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    TauCeti.covMatrix (whitenZCA μ) = 1 := by
  rw [whitenZCA_def, covMatrix_map_linear hμ.memLp _]
  exact Matrix.isWhiteningMatrix_iff.mp hμ.covPosDef.zcaCorrWhiten_spec.1

/-- `giniMCV` is invariant under ZCA-cor whitening. -/
theorem giniMCV_whitenZCA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    giniMCV (whitenZCA μ) = giniMCV μ := by
  have hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ)
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)) :=
    hμ.covPosDef.zcaCorrWhiten_spec.1
  rw [whitenZCA_def]
  exact giniMCV_map_linear hμ _ ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit_left)

/-- The univariate coefficient of variation of the `i`-th ZCA-cor principal component equals
`1 / |meanVec (whitenZCA μ) i|`. -/
theorem univCV_whitenZCA_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) (i : ι) :
    univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i)) =
      1 / |meanVec (whitenZCA μ) i| := by
  rw [univCV_proj_eq (isRegular_whitenZCA hμ) i, covMatrix_whitenZCA hμ, Matrix.one_apply_eq,
    Real.sqrt_one]

private lemma covMatrix_whitenZCA_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    ∀ i j, i ≠ j → TauCeti.covMatrix (whitenZCA μ) i j = 0 := by
  intro i j hij
  rw [covMatrix_whitenZCA hμ, Matrix.one_apply_ne hij]

private lemma univCV_whitenZCA_proj_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (hmean : ∀ i, meanVec (whitenZCA μ) i ≠ 0) (i : ι) :
    0 < univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i)) := by
  rw [univCV_whitenZCA_proj hμ i]
  exact div_pos one_pos (abs_pos.mpr (hmean i))

/-- Lower harmonic-mean bound (`Corollary 1(1)`): the minimum univariate CV of the ZCA-cor
principal components is at most `giniMCV μ`. -/
theorem inf_univCV_whitenZCA_le_giniMCV {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (hmean : ∀ i, meanVec (whitenZCA μ) i ≠ 0) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hμ.nonempty)
        (fun i ↦ univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))) ≤
      giniMCV μ := by
  let hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.mpr hμ.nonempty
  let y : ι → ℝ := fun i ↦ univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))
  let m : ℝ := Finset.univ.inf' hne y
  have hy_pos : ∀ i, 0 < y i := univCV_whitenZCA_proj_pos hμ hmean
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hy_pos i
  have hm_le : ∀ i, m ≤ y i := fun i ↦ Finset.inf'_le y (Finset.mem_univ i)
  have hsum_le : ∑ i : ι, ((y i) ^ 2)⁻¹ ≤ (Fintype.card ι : ℝ) * (m ^ 2)⁻¹ := by
    calc ∑ i : ι, ((y i) ^ 2)⁻¹
      _ ≤ ∑ _i : ι, (m ^ 2)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          rw [inv_le_inv₀ (sq_pos_of_pos (hy_pos i)) (sq_pos_of_pos hm_pos)]
          nlinarith [hm_le i]
      _ = (Fintype.card ι : ℝ) * (m ^ 2)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_pos : 0 < ∑ i : ι, ((y i) ^ 2)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (sq_pos_of_pos (hy_pos i))) hne
  have hdiv : m ^ 2 ≤ (Fintype.card ι : ℝ) / ∑ i : ι, ((y i) ^ 2)⁻¹ := by
    rw [le_div_iff₀ hsum_pos]
    calc m ^ 2 * ∑ i : ι, ((y i) ^ 2)⁻¹
      _ ≤ m ^ 2 * ((Fintype.card ι : ℝ) * (m ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg m)
      _ = (Fintype.card ι : ℝ) := by field_simp [hm_pos.ne']
  rw [← giniMCV_whitenZCA hμ,
    giniMCV_eq_harmonic_univCV (isRegular_whitenZCA hμ) (covMatrix_whitenZCA_diag hμ) hmean]
  simpa only [Real.sqrt_sq hm_pos.le] using Real.sqrt_le_sqrt hdiv

/-- Upper harmonic-mean bound (`Corollary 1(1)`): `giniMCV μ` is at most the maximum univariate CV
of the ZCA-cor principal components. -/
theorem giniMCV_le_sup_univCV_whitenZCA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (hmean : ∀ i, meanVec (whitenZCA μ) i ≠ 0) :
    giniMCV μ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hμ.nonempty)
        (fun i ↦ univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))) := by
  let hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.mpr hμ.nonempty
  let y : ι → ℝ := fun i ↦ univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))
  let M : ℝ := Finset.univ.sup' hne y
  have hy_pos : ∀ i, 0 < y i := univCV_whitenZCA_proj_pos hμ hmean
  have hle_M : ∀ i, y i ≤ M := fun i ↦ Finset.le_sup' y (Finset.mem_univ i)
  have hM_pos : 0 < M := by rcases hne with ⟨i₀, _⟩; exact lt_of_lt_of_le (hy_pos i₀) (hle_M i₀)
  have hsum_ge : (Fintype.card ι : ℝ) * (M ^ 2)⁻¹ ≤ ∑ i : ι, ((y i) ^ 2)⁻¹ := by
    calc (Fintype.card ι : ℝ) * (M ^ 2)⁻¹
      _ = ∑ _i : ι, (M ^ 2)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : ι, ((y i) ^ 2)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          rw [inv_le_inv₀ (sq_pos_of_pos hM_pos) (sq_pos_of_pos (hy_pos i))]
          nlinarith [hy_pos i, hle_M i]
  have hsum_pos : 0 < ∑ i : ι, ((y i) ^ 2)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (sq_pos_of_pos (hy_pos i))) hne
  have hdiv : (Fintype.card ι : ℝ) / ∑ i : ι, ((y i) ^ 2)⁻¹ ≤ M ^ 2 := by
    rw [div_le_iff₀ hsum_pos]
    calc (Fintype.card ι : ℝ)
      _ = M ^ 2 * ((Fintype.card ι : ℝ) * (M ^ 2)⁻¹) := by field_simp [hM_pos.ne']
      _ ≤ M ^ 2 * ∑ i : ι, ((y i) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg M)
  rw [← giniMCV_whitenZCA hμ,
    giniMCV_eq_harmonic_univCV (isRegular_whitenZCA hμ) (covMatrix_whitenZCA_diag hμ) hmean]
  simpa only [Real.sqrt_sq hM_pos.le] using Real.sqrt_le_sqrt hdiv

/-- Equality case of `Corollary 1(1)`: if every ZCA-cor principal component has the same univariate
CV `c`, then `giniMCV μ = c`. -/
theorem giniMCV_eq_const_of_univCV_whitenZCA_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) {c : ℝ}
    (hc : ∀ i, univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i)) = c) :
    giniMCV μ = c := by
  let hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.mpr hμ.nonempty
  let y : ι → ℝ := fun i ↦ univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))
  have hne_mean : ∃ i₀ : ι, meanVec (whitenZCA μ) i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact (isRegular_whitenZCA hμ).meanNeZero (by ext i; exact h0 i)
  rcases hne_mean with ⟨i₀, hi₀⟩
  have hc_pos : 0 < c := by
    rw [← hc i₀, univCV_whitenZCA_proj hμ i₀]; exact div_pos one_pos (abs_pos.mpr hi₀)
  have hmean : ∀ i, meanVec (whitenZCA μ) i ≠ 0 := fun i hi ↦ by
    have hci := hc i
    rw [univCV_whitenZCA_proj hμ i, hi, abs_zero, div_zero] at hci; exact hc_pos.ne' hci.symm
  have hle : c ≤ giniMCV μ := by
    have hinf := inf_univCV_whitenZCA_le_giniMCV hμ hmean
    have heq : Finset.univ.inf' hne y = c := le_antisymm
      (by rcases hne with ⟨j, hj⟩; exact (Finset.inf'_le y hj).trans (hc j).le)
      ((Finset.le_inf'_iff hne y).mpr fun j _ ↦ (hc j).ge)
    exact heq.symm.le.trans hinf
  have hge : giniMCV μ ≤ c := by
    have hsup := giniMCV_le_sup_univCV_whitenZCA hμ hmean
    have heq : Finset.univ.sup' hne y = c := le_antisymm
      ((Finset.sup'_le_iff hne y).mpr fun j _ ↦ (hc j).le)
      (by rcases hne with ⟨j, hj⟩; exact (hc j).ge.trans (Finset.le_sup' y hj))
    exact hsup.trans heq.le
  exact le_antisymm hge hle

/-- Coordinate restriction continuous linear map from `EuclideanSpace ℝ ι` onto the coordinates
indexed by `s : Finset ι`. -/
@[expose, nolint defsWithUnderscore]
def restrictSub {ι : Type*} (s : Finset ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ {i // i ∈ s} where
  toFun x := WithLp.toLp 2 (fun i : {i // i ∈ s} ↦ x i.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.1).continuous)

@[simp]
theorem restrictSub_apply {ι : Type*} (s : Finset ι) (x : EuclideanSpace ℝ ι)
    (i : {i // i ∈ s}) : restrictSub s x i = x i.1 := rfl

private lemma covMatrix_map_restrictSub {ι : Type*} [Finite ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (s : Finset ι) :
    TauCeti.covMatrix (μ.map (restrictSub s)) =
      (TauCeti.covMatrix μ).submatrix Subtype.val Subtype.val := by
  ext i j
  rw [TauCeti.covMatrix_apply, Matrix.submatrix_apply, TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (restrictSub s).continuous.aemeasurable]
  rfl

private lemma meanVec_map_clm {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} (hμ : Integrable id μ)
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    meanVec (μ.map L) = L (meanVec μ) := by
  rw [meanVec_def, show (fun y : EuclideanSpace ℝ κ ↦ y) = id from rfl,
    integral_map L.continuous.aemeasurable aestronglyMeasurable_id]
  simpa [meanVec_def] using L.integral_comp_comm hμ

/-- Pushing a regular probability measure `μ` forward along coordinate restriction `restrictSub s`
preserves regularity whenever at least one coordinate in `s` has nonzero mean. -/
theorem isRegular_map_restrictSub {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    {s : Finset ι} (hmean : ∃ i ∈ s, meanVec μ i ≠ 0) :
    IsRegular (μ.map (restrictSub s)) := by
  have hmem : MemLp id 2 (μ.map (restrictSub s)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (restrictSub s).continuous.aemeasurable]
    exact hμ.memLp.continuousLinearMap_comp (restrictSub s)
  have hcov : (TauCeti.covMatrix (μ.map (restrictSub s))).PosDef := by
    rw [covMatrix_map_restrictSub s]; exact hμ.covPosDef.submatrix Subtype.val_injective
  have hmean_ne : meanVec (μ.map (restrictSub s)) ≠ 0 := by
    rcases hmean with ⟨i, hi, hmi⟩
    intro h0
    have hi0 := congrArg (fun v : EuclideanSpace ℝ {j // j ∈ s} ↦ v ⟨i, hi⟩) h0
    rw [meanVec_map_clm hμ.integrable (restrictSub s), restrictSub_apply] at hi0
    exact hmi hi0
  exact ⟨hmem, hcov, hmean_ne⟩

/-- Associativity of the harmonic mean (`Corollary 1(2)`): replacing any nonempty subset `s` of
ZCA-cor principal components by uncorrelated components whose univariate CV equals `giniMCV` of the
`s`-subvector leaves `giniMCV` unchanged. -/
theorem giniMCV_replace_principalComponents {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsRegular μ) (hmean : ∀ i, meanVec (whitenZCA μ) i ≠ 0)
    (s : Finset ι) (hs : s.Nonempty)
    (hν : IsRegular ν) (hν_diag : ∀ i j, i ≠ j → TauCeti.covMatrix ν i j = 0)
    (hν_mean : ∀ i, meanVec ν i ≠ 0)
    (hs_eq : ∀ i ∈ s, univCV (ν.map (EuclideanSpace.proj (𝕜 := ℝ) i)) =
      giniMCV ((whitenZCA μ).map (restrictSub s)))
    (hns_eq : ∀ i ∉ s, univCV (ν.map (EuclideanSpace.proj (𝕜 := ℝ) i)) =
      univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))) :
    giniMCV ν = giniMCV μ := by
  let μW := whitenZCA μ
  let μK := μW.map (restrictSub s)
  have hμW : IsRegular μW := isRegular_whitenZCA hμ
  have hK_reg : IsRegular μK := by
    rcases hs with ⟨i₀, hi₀⟩; exact isRegular_map_restrictSub hμW ⟨i₀, hi₀, hmean i₀⟩
  have hK_diag : ∀ a b : {i // i ∈ s}, a ≠ b → TauCeti.covMatrix μK a b = 0 := fun a b hab ↦ by
    rw [covMatrix_map_restrictSub s, Matrix.submatrix_apply]
    exact covMatrix_whitenZCA_diag hμ a.1 b.1 (fun h ↦ hab (Subtype.ext h))
  have hK_mean : ∀ a : {i // i ∈ s}, meanVec μK a ≠ 0 := fun a ↦ by
    rw [meanVec_map_clm hμW.integrable (restrictSub s), restrictSub_apply]; exact hmean a.1
  have hK_proj (a : {i // i ∈ s}) :
      μK.map (EuclideanSpace.proj (𝕜 := ℝ) a) = μW.map (EuclideanSpace.proj (𝕜 := ℝ) a.1) := by
    rw [Measure.map_map (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
      (restrictSub s).continuous.measurable]; congr 1
  have hK_harm := giniMCV_eq_harmonic_univCV hK_reg hK_diag hK_mean
  simp_rw [hK_proj] at hK_harm
  have hK_sum_pos :
      0 < ∑ a : {i // i ∈ s},
        ((univCV (μW.map (EuclideanSpace.proj (𝕜 := ℝ) a.1))) ^ 2)⁻¹ := by
    rcases hs with ⟨i₀, hi₀⟩
    exact Finset.sum_pos (fun a _ ↦ inv_pos.mpr (sq_pos_of_pos
      (univCV_whitenZCA_proj_pos hμ hmean a.1))) ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
  have hK_card_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hK_sq : (giniMCV μK) ^ 2 =
      (s.card : ℝ) / ∑ i ∈ s, ((univCV (μW.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹ := by
    rw [hK_harm, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hK_sum_pos.le), Fintype.card_coe,
      Finset.sum_coe_sort s (fun i ↦ ((univCV (μW.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹)]
  have hs_sum : ∑ i ∈ s, ((univCV (ν.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹ =
      ∑ i ∈ s, ((univCV (μW.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹ := by
    have hconst : ∑ i ∈ s, ((univCV (ν.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹ =
        (s.card : ℝ) * ((giniMCV μK) ^ 2)⁻¹ := by
      calc ∑ i ∈ s, ((univCV (ν.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹
        _ = ∑ _i ∈ s, ((giniMCV μK) ^ 2)⁻¹ := Finset.sum_congr rfl fun i hi ↦ by rw [hs_eq i hi]
        _ = (s.card : ℝ) * ((giniMCV μK) ^ 2)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, hK_sq, inv_div]
    field_simp [hK_card_pos.ne']
  have hsum_all : ∑ i : ι, ((univCV (ν.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹ =
      ∑ i : ι, ((univCV (μW.map (EuclideanSpace.proj (𝕜 := ℝ) i))) ^ 2)⁻¹ := by
    rw [← Finset.sum_sdiff (Finset.subset_univ s),
      ← Finset.sum_sdiff (Finset.subset_univ s), hs_sum]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [hns_eq i (Finset.mem_sdiff.mp hi).2]
  rw [giniMCV_eq_harmonic_univCV hν hν_diag hν_mean, hsum_all,
    ← giniMCV_eq_harmonic_univCV hμW (covMatrix_whitenZCA_diag hμ) hmean, giniMCV_whitenZCA hμ]

private lemma twoPoint02_var : Var[id; twoPointMeasure 0 2] = 1 := by
  rw [variance_id_twoPointMeasure]; norm_num

private lemma twoPoint02_mean : ∫ t, t ∂twoPointMeasure 0 2 = 1 := by
  rw [integral_id_twoPointMeasure]; norm_num

private lemma indep_twoPoint02_spec (n : ℕ) :
    let μ : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
      indepMeasure (fun _ ↦ twoPointMeasure 0 2)
    IsRegular μ ∧ TauCeti.covMatrix μ = 1 ∧ ∀ i : Fin (n + 1), meanVec μ i = 1 := by
  intro μ
  have hreg : IsRegular μ :=
    isRegular_indepMeasure (fun _ ↦ memLp_twoPointMeasure id 2 0 2)
      (fun _ ↦ by rw [twoPoint02_var]; exact one_pos)
      ⟨0, by rw [twoPoint02_mean]; exact one_ne_zero⟩
  have hcov : TauCeti.covMatrix μ = 1 := by
    rw [covMatrix_indepMeasure (fun _ ↦ memLp_twoPointMeasure id 2 0 2)]
    ext i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact twoPoint02_var
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hm : ∀ i : Fin (n + 1), meanVec μ i = 1 := fun i ↦ by
    rw [meanVec_indepMeasure (fun _ ↦ integrable_twoPointMeasure id 0 2) i, twoPoint02_mean]
  exact ⟨hreg, hcov, hm⟩

private lemma fin1_twoPoint02_spec :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 0 2).map fin1Equiv.symm
    IsRegular μ ∧ TauCeti.covMatrix μ 0 0 = 1 ∧ meanVec μ 0 = 1 ∧
      mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) = 1 := by
  intro μ
  have hreg : IsRegular μ :=
    isRegular_map_fin1Equiv_symm (memLp_twoPointMeasure id 2 0 2)
      (by rw [twoPoint02_var]; norm_num) (by rw [twoPoint02_mean]; norm_num)
  have hmap : μ.map fin1Equiv = twoPointMeasure 0 2 := by
    dsimp only [μ]
    rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
    simp
  have hcov : TauCeti.covMatrix μ 0 0 = 1 := by
    rw [← variance_id_map_fin1Equiv hreg.memLp, hmap, twoPoint02_var]
  have hm0 : meanVec μ 0 = 1 := by
    rw [← integral_id_map_fin1Equiv hreg.integrable, hmap, twoPoint02_mean]
  have hform : mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) = 1 := by
    rw [mahalanobisForm_def, inner_covMatrix_inv_fin1_eq hreg (meanVec μ), hcov, hm0]
    norm_num
  exact ⟨hreg, hcov, hm0, hform⟩

/-- Concrete `Fin 2` counterexample showing `mcvVN` fails the lower harmonic-mean bound of
`Corollary 1(1)`: for two independent copies of `twoPointMeasure 0 2`,
`mcvVN μ = 1 / √2 < 1 = inf_i CV(X_i^*)`. -/
theorem mcvVN_not_cor1 :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ),
      IsRegular μ ∧ (∀ i, meanVec (whitenZCA μ) i ≠ 0) ∧
        mcvVN μ <
          Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := indepMeasure (fun _ ↦ twoPointMeasure 0 2)
  rcases indep_twoPoint02_spec 1 with ⟨hreg, hcov, hmean_eq⟩
  have hZCA1 : Matrix.zcaCorrWhiten (TauCeti.covMatrix μ) = 1 := by
    rw [hcov, ← Matrix.diagonal_one, zcaCorrWhiten_diagonal (fun _ ↦ one_pos)]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hW_mean : ∀ i, meanVec (whitenZCA μ) i = 1 := fun i ↦ by
    rw [whitenZCA_def, meanVec_map_linear hreg.integrable, hZCA1, Matrix.toLpLin_one,
      LinearMap.id_apply]
    exact hmean_eq i
  refine ⟨μ, inferInstance, hreg, fun i ↦ by rw [hW_mean i]; norm_num, ?_⟩
  have hmcv : mcvVN μ = Real.sqrt (1 / 2) := by
    have hm : ∀ i : Fin 2, meanVec μ i = 1 := hmean_eq
    rw [mcvVN_def, hcov, mahalanobisForm_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      hm 0, hm 1]
    norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i))) = 1 := by
    have hconst : ∀ i : Fin 2,
        univCV ((whitenZCA μ).map (EuclideanSpace.proj (𝕜 := ℝ) i)) = 1 := fun i ↦ by
      rw [univCV_whitenZCA_proj hreg i, hW_mean i]; norm_num
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (hconst 0).le)
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hconst i).ge)
  rw [hmcv, hinf, Real.sqrt_lt' one_pos]; norm_num

end SUFAndHarmonicBounds

/-! ### 5. Rising Tide Property -/

section RisingTide

private lemma inner_symm_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u w : EuclideanSpace ℝ ι) :
    inner ℝ u (A.toEuclideanLin w) = inner ℝ w (A.toEuclideanLin u) := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hA.eq, real_inner_comm]

private lemma mahalanobisForm_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m c : EuclideanSpace ℝ ι) :
    mahalanobisForm S (m + c) =
      mahalanobisForm S m + 2 * inner ℝ c (S⁻¹.toEuclideanLin m) + mahalanobisForm S c := by
  rw [mahalanobisForm_def, mahalanobisForm_def, mahalanobisForm_def, map_add,
    inner_add_left, inner_add_right, inner_add_right, inner_symm_comm hS.inv.isHermitian m c]
  ring

/-- General rising-tide monotonicity for `mcvVN`: shifting a regular probability measure by `c`
with `0 ≤ ⟪c, Σ⁻¹ m⟫` does not increase `mcvVN`. -/
theorem mcvVN_map_add_const_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (c : EuclideanSpace ℝ ι)
    (hc : 0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))) :
    mcvVN (μ.map (fun x ↦ x + c)) ≤ mcvVN μ := by
  have hle : mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) ≤
      mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ + c) := by
    rw [mahalanobisForm_add_eq hμ.covPosDef]
    have hcnn : 0 ≤ mahalanobisForm (TauCeti.covMatrix μ) c :=
      mahalanobisForm_nonneg hμ.covPosDef c
    linarith
  have hpos : 0 < mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) :=
    mahalanobisForm_pos_of_ne_zero hμ.covPosDef hμ.meanNeZero
  rw [mcvVN_def, mcvVN_def, covMatrix_map_add_const hμ.memLp c,
    meanVec_map_add_const hμ.integrable c]
  exact Real.sqrt_le_sqrt (one_div_le_one_div_of_le hpos hle)

/-- General rising-tide monotonicity for `giniMCV`: shifting a regular probability measure by `c`
with `0 ≤ ⟪c, Σ⁻¹ m⟫` does not increase `giniMCV`. -/
theorem giniMCV_map_add_const_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (c : EuclideanSpace ℝ ι)
    (hc : 0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))) :
    giniMCV (μ.map (fun x ↦ x + c)) ≤ giniMCV μ := by
  have hμc : IsRegular (μ.map (fun x ↦ x + c)) := hμ.map_add_const_of_inner_nonneg hc
  rw [giniMCV_eq_sqrt_card_mul_mcvVN hμc, giniMCV_eq_sqrt_card_mul_mcvVN hμ]
  exact mul_le_mul_of_nonneg_left (mcvVN_map_add_const_le hμ c hc) (Real.sqrt_nonneg _)

/-- Voinov–Nikulin's coefficient of variation `mcvVN` satisfies the rising-tide property. -/
theorem mcvVN_isRisingTide : IsRisingTide (fun _ μ ↦ mcvVN μ) := by
  intro n μ _ hμ c hc
  exact mcvVN_map_add_const_le hμ c hc

/-- The squared Gini coefficient of variation `giniMCV` satisfies the rising-tide property. -/
theorem giniMCV_isRisingTide : IsRisingTide (fun _ μ ↦ giniMCV μ) := by
  intro n μ _ hμ c hc
  exact giniMCV_map_add_const_le hμ c hc

end RisingTide

/-! ### 6. Cloning Property -/

section Cloning

/-- The mean vector of `cloneMeasure μ` equals `(meanVec μ, meanVec μ)` under `sumFinEquiv` and
`sumProdEquiv`. -/
theorem meanVec_cloneMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    meanVec (cloneMeasure μ) =
      sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (meanVec μ, meanVec μ)) := by
  have hc_int : Integrable id (indepCoupling μ μ) := by
    rw [indepCoupling_def, integrable_map_measure aestronglyMeasurable_id
      (sumProdEquiv (Fin n) (Fin n)).continuous.aemeasurable]
    let inlL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
      (sumProdEquiv (Fin n) (Fin n)).toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    let inrL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
      (sumProdEquiv (Fin n) (Fin n)).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    have hsum : (id ∘ sumProdEquiv (Fin n) (Fin n)) =
        fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          inlL z.1 + inrL z.2 := by
      ext z x
      cases x <;> simp [inlL, inrL]
    rw [hsum]
    exact (inlL.integrable_comp (hμ.comp_fst μ)).add (inrL.integrable_comp (hμ.comp_snd μ))
  rw [cloneMeasure_def, meanVec_def,
    show (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ x) = id from rfl,
    integral_map (sumFinEquiv n).continuous.aemeasurable aestronglyMeasurable_id]
  have hcomm := (sumFinEquiv n).toContinuousLinearMap.integral_comp_comm hc_int
  simp only [id_eq] at hcomm
  change ∫ x, (sumFinEquiv n).toContinuousLinearMap x ∂(indepCoupling μ μ) = _
  rw [hcomm, ← meanVec_def, meanVec_indepCoupling hμ hμ]; rfl

/-- The covariance matrix of `cloneMeasure μ` is the permutation reindexing of the block-diagonal
matrix `fromBlocks (covMatrix μ) 0 0 (covMatrix μ)`. -/
theorem covMatrix_cloneMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix (cloneMeasure μ) =
      (Matrix.fromBlocks (TauCeti.covMatrix μ) 0 0 (TauCeti.covMatrix μ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  let P : Matrix (Fin (n + n)) (Fin n ⊕ Fin n) ℝ :=
    Matrix.of fun i x ↦ if finSumFinEquiv.symm i = x then 1 else 0
  have hsub : P * TauCeti.covMatrix (indepCoupling μ μ) * Pᵀ =
      (TauCeti.covMatrix (indepCoupling μ μ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j; simp [P, Matrix.mul_apply]
  rw [cloneMeasure_eq_map_permMatrix, covMatrix_map_linear (memLp_indepCoupling hμ hμ) P, hsub,
    covMatrix_indepCoupling hμ hμ]

private lemma inv_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : IsUnit S.det) (e : κ ≃ ι) :
    (S.submatrix e e)⁻¹ = (S⁻¹).submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Equiv.sum_comp e fun k ↦ S (e i) k * S⁻¹ k (e j)]
  have h1 : (S * S⁻¹) (e i) (e j) = if e i = e j then 1 else 0 := by
    rw [Matrix.mul_nonsing_inv _ hS, Matrix.one_apply]
  simpa only [Matrix.mul_apply, e.injective.eq_iff] using h1

/-- Additivity of `mahalanobisForm` on `cloneMeasure μ`. -/
theorem mahalanobisForm_cloneMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) (x y : EuclideanSpace ℝ (Fin n)) :
    mahalanobisForm (TauCeti.covMatrix (cloneMeasure μ))
        (sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (x, y))) =
      mahalanobisForm (TauCeti.covMatrix μ) x + mahalanobisForm (TauCeti.covMatrix μ) y := by
  let S := TauCeti.covMatrix μ
  let B := Matrix.fromBlocks S 0 0 S
  let w := sumProdEquiv (Fin n) (Fin n) (x, y)
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hμ.covPosDef.det_pos.ne'
  have hBdet : IsUnit B.det := by rw [Matrix.det_fromBlocks_zero₂₁]; exact hSdet.mul hSdet
  have hinv : (TauCeti.covMatrix (cloneMeasure μ))⁻¹ =
      (B⁻¹).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [covMatrix_cloneMeasure hμ.memLp, inv_submatrix_equiv hBdet finSumFinEquiv.symm]
  have hquad : mahalanobisForm (TauCeti.covMatrix (cloneMeasure μ)) (sumFinEquiv n w) =
      mahalanobisForm B w := by
    rw [mahalanobisForm_def, mahalanobisForm_def, hinv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, sumFinEquiv_apply]
    have hinner (i : Fin (n + n)) :
        (∑ j, B⁻¹ (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) *
            w.ofLp (finSumFinEquiv.symm j)) =
          ∑ b, B⁻¹ (finSumFinEquiv.symm i) b * w.ofLp b :=
      Equiv.sum_comp finSumFinEquiv.symm (fun b ↦ B⁻¹ (finSumFinEquiv.symm i) b * w.ofLp b)
    simp_rw [hinner]
    exact Equiv.sum_comp finSumFinEquiv.symm (fun a ↦ (∑ b, B⁻¹ a b * w.ofLp b) * w.ofLp a)
  rw [hquad, mahalanobisForm_fromBlocks_zero hSdet hSdet x y]

/-- The squared Gini coefficient of variation `giniMCV` satisfies the cloning property. -/
theorem giniMCV_isCloning : IsCloning (fun _ μ ↦ giniMCV μ) := by
  intro n μ _ hμ; dsimp only
  rw [giniMCV_eq_sqrt_card_div_mahalanobis hμ.cloneMeasure,
    giniMCV_eq_sqrt_card_div_mahalanobis hμ, meanVec_cloneMeasure hμ.integrable,
    mahalanobisForm_cloneMeasure hμ, Fintype.card_fin, Fintype.card_fin]
  congr 1; push_cast
  have hpos : 0 < mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) :=
    mahalanobisForm_pos_of_ne_zero hμ.covPosDef hμ.meanNeZero
  field_simp [hpos.ne']

/-- Voinov–Nikulin's coefficient of variation `mcvVN` fails the cloning property. -/
theorem mcvVN_not_isCloning : ¬ IsCloning (fun _ μ ↦ mcvVN μ) := by
  intro hcl
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 0 2).map fin1Equiv.symm
  rcases fin1_twoPoint02_spec with ⟨hreg, _, _, hform⟩
  have heq := hcl 1 μ hreg; dsimp only at heq
  have hL : mcvVN (cloneMeasure μ) = Real.sqrt (1 / 2) := by
    rw [mcvVN_def, meanVec_cloneMeasure hreg.integrable, mahalanobisForm_cloneMeasure hreg, hform]
    norm_num
  have hR : mcvVN μ = 1 := by rw [mcvVN_def, hform]; norm_num
  rw [hL, hR] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

end Cloning

/-! ### 7. Dimension Stability -/

section DimensionStability

/-- Mean vector of a projected measure along `projCastSucc n`. -/
theorem meanVec_projCastSucc {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin (n + 2)))}
    (hν : Integrable id ν) (i : Fin (n + 1)) :
    meanVec (ν.map (projCastSucc n)) i = meanVec ν i.castSucc := by
  rw [meanVec_map_clm hν (projCastSucc n), projCastSucc_apply]

/-- Covariance matrix entries of a projected measure along `projCastSucc n`. -/
theorem covMatrix_projCastSucc {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin (n + 2)))}
    (i j : Fin (n + 1)) :
    TauCeti.covMatrix (ν.map (projCastSucc n)) i j =
      TauCeti.covMatrix ν i.castSucc j.castSucc := by
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (projCastSucc n).continuous.aemeasurable]
  rfl

private lemma map_proj_consistent
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    (n : ℕ) (j : Fin (n + 1)) :
    (μ n).map (EuclideanSpace.proj (𝕜 := ℝ) j) =
      (μ j.1).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1)) := by
  induction n with
  | zero => obtain rfl : j = 0 := Fin.eq_zero j; rfl
  | succ n ih =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast i =>
          have hcomp : (μ n).map (EuclideanSpace.proj (𝕜 := ℝ) i) =
              (μ (n + 1)).map (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc) := by
            rw [← hcons n, Measure.map_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
              (projCastSucc n).continuous.measurable]; rfl
          rw [← hcomp, ih i, Fin.val_castSucc]

/-- Consistency of marginal mean vectors along a projective sequence `{μ n}`: the `j`-th
coordinate mean of `μ n` equals the last-coordinate mean of `μ j.1`. -/
theorem consistent_meanVec
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    (hint : ∀ n, Integrable id (μ n)) (n : ℕ) (j : Fin (n + 1)) :
    meanVec (μ n) j = meanVec (μ j.1) (Fin.last j.1) := by
  rw [meanVec_apply (hint n), meanVec_apply (hint j.1)]
  have h1 : ∫ x : EuclideanSpace ℝ (Fin (n + 1)), x j ∂(μ n) =
      ∫ y : ℝ, y ∂((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) j)) :=
    (integral_map (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aemeasurable
      aestronglyMeasurable_id).symm
  have h2 : ∫ x : EuclideanSpace ℝ (Fin (j.1 + 1)), x (Fin.last j.1) ∂(μ j.1) =
      ∫ y : ℝ, y ∂((μ j.1).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1))) :=
    (integral_map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1)).continuous.aemeasurable
      aestronglyMeasurable_id).symm
  rw [h1, h2, map_proj_consistent μ hcons n j]

/-- Consistency of marginal variances along a projective sequence `{μ n}`. -/
theorem consistent_var_proj
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    (n : ℕ) (j : Fin (n + 1)) :
    Var[fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j; μ n] =
      Var[fun x : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦ x (Fin.last j.1); μ j.1] := by
  have h1 : Var[fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j; μ n] =
      Var[id; (μ n).map (EuclideanSpace.proj (𝕜 := ℝ) j)] := by
    rw [variance_map aemeasurable_id (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aemeasurable]; rfl
  have h2 : Var[fun x : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦ x (Fin.last j.1); μ j.1] =
      Var[id; (μ j.1).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1))] := by
    rw [variance_map aemeasurable_id
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1)).continuous.aemeasurable]; rfl
  rw [h1, h2, map_proj_consistent μ hcons n j]

/-- Diagonal covariance representation of a consistent independent sequence `{μ n}`. -/
theorem covMatrix_consistent_indep
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (hmem : ∀ n, MemLp id 2 (μ n))
    (hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) (n : ℕ) :
    TauCeti.covMatrix (μ n) =
      Matrix.diagonal (fun j : Fin (n + 1) ↦
        Var[fun x : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦ x (Fin.last j.1); μ j.1]) := by
  rw [covMatrix_eq_diagonal_of_iIndepFun (hmem n) (hindep n)]
  congr 1; funext j
  exact consistent_var_proj μ hcons n j

/-- Mahalanobis form of a consistent independent sequence `{μ n}` as a partial sum of reciprocal
squared marginal CVs. -/
theorem mahalanobisForm_consistent_indep
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hreg : ∀ n, IsRegular (μ n))
    (hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    (hmean : ∀ n, meanVec (μ n) (Fin.last n) ≠ 0) (n : ℕ) :
    mahalanobisForm (TauCeti.covMatrix (μ n)) (meanVec (μ n)) =
      ∑ k ∈ Finset.range (n + 1),
        ((univCV ((μ k).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)))) ^ 2)⁻¹ := by
  have hdiag : ∀ i j, i ≠ j → TauCeti.covMatrix (μ n) i j = 0 := fun i j hij ↦ by
    rw [covMatrix_consistent_indep μ (fun k ↦ (hreg k).memLp) hindep hcons n,
      Matrix.diagonal_apply_ne _ hij]
  have hmean_all : ∀ j : Fin (n + 1), meanVec (μ n) j ≠ 0 := fun j ↦ by
    rw [consistent_meanVec μ hcons (fun k ↦ (hreg k).integrable) n j]; exact hmean j.1
  rw [mahalanobisForm_eq_sum_inv_univCV_sq (hreg n) hdiag hmean_all]
  have hproj (j : Fin (n + 1)) :
      ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) j)) =
        ((μ j.1).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1))) :=
    map_proj_consistent μ hcons n j
  simp_rw [hproj]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ ((univCV ((μ k).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)))) ^ 2)⁻¹) (n + 1)

private lemma tendsto_cesaro_atTop_of_tendsto_atTop {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (htop : Tendsto u atTop atTop) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, u k) atTop atTop := by
  rw [tendsto_atTop_atTop] at htop ⊢
  intro b
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨0, fun m _ ↦ hb.trans (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun k _ ↦ hu k))⟩
  · rcases htop (2 * b) with ⟨K, hK⟩
    refine ⟨max (2 * K) 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hm2K : 2 * K ≤ m := le_trans (le_max_left _ _) hm
    have hKm : K ≤ m := le_trans (Nat.le_mul_of_pos_left K (by norm_num)) hm2K
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hsub : Finset.Ico K m ⊆ Finset.range m := fun k hk ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hsum_ge : (m - K : ℝ) * (2 * b) ≤ ∑ k ∈ Finset.range m, u k := calc
      (m - K : ℝ) * (2 * b)
        = ∑ _k ∈ Finset.Ico K m, (2 * b) := by
            simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hKm]
      _ ≤ ∑ k ∈ Finset.Ico K m, u k :=
            Finset.sum_le_sum fun k hk ↦ hK k (Finset.mem_Ico.mp hk).1
      _ ≤ ∑ k ∈ Finset.range m, u k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hu k
    have h2 : (m : ℝ) ≤ 2 * (m - K : ℝ) := by
      have : (2 * K : ℝ) ≤ m := by exact_mod_cast hm2K
      linarith
    calc b = (m : ℝ)⁻¹ * ((m : ℝ) * b) := by field_simp [hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * ((2 * (m - K : ℝ)) * b) := by gcongr
      _ = (m : ℝ)⁻¹ * ((m - K : ℝ) * (2 * b)) := by ring
      _ ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, u k := by gcongr

/-- The squared Gini coefficient of variation `giniMCV` is dimension stable (for both `L > 0`
and `L = 0`). -/
theorem giniMCV_isDimensionStable : IsDimensionStable (fun _ μ ↦ giniMCV μ) := by
  intro μ _ hreg hindep hcons hmean L hL
  let c : ℕ → ℝ := fun k ↦ univCV ((μ k).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)))
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    dsimp only [c]
    rw [univCV_proj_eq (hreg k) (Fin.last k)]
    exact div_pos (Real.sqrt_pos.mpr (hreg k).covPosDef.diag_pos) (abs_pos.mpr (hmean k))
  have hL_nn : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun k ↦ (hc_pos k).le)
  have hgini (n : ℕ) : giniMCV (μ n) =
      Real.sqrt (1 / (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (c k ^ 2)⁻¹)) := by
    rw [giniMCV_eq_sqrt_card_div_mahalanobis (hreg n),
      mahalanobisForm_consistent_indep μ hreg hindep hcons hmean n, Fintype.card_fin]
    dsimp only [c]
    congr 1
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  simp_rw [hgini]
  rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
  · have hc2 : Tendsto (fun k ↦ c k ^ 2) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ sq_pos_of_pos (hc_pos k)⟩
      dsimp only [c]
      simpa using hL.pow 2
    have hces_shift :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (c k ^ 2)⁻¹)
          atTop atTop :=
      (tendsto_cesaro_atTop_of_tendsto_atTop (fun k ↦ inv_nonneg.mpr (sq_nonneg _))
        (tendsto_inv_nhdsGT_zero.comp hc2)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hces_shift)
  · have hinv_lim : Tendsto (fun k ↦ (c k ^ 2)⁻¹) atTop (𝓝 ((L ^ 2)⁻¹)) :=
      (hL.pow 2).inv₀ (pow_ne_zero 2 hL_pos.ne')
    have hces_shift :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (c k ^ 2)⁻¹)
          atTop (𝓝 ((L ^ 2)⁻¹)) :=
      (Filter.Tendsto.cesaro hinv_lim).comp (tendsto_add_atTop_nat 1)
    have hdiv_lim := (tendsto_const_nhds (x := (1 : ℝ))).div hces_shift
      (inv_ne_zero (pow_ne_zero 2 hL_pos.ne'))
    simpa only [Function.comp_def, Pi.div_apply, one_div, inv_inv, Real.sqrt_sq hL_pos.le] using
      (Real.continuous_sqrt.tendsto (1 / (L ^ 2)⁻¹)).comp hdiv_lim

/-- Voinov–Nikulin's coefficient of variation `mcvVN` fails dimension stability. -/
theorem mcvVN_not_isDimensionStable : ¬ IsDimensionStable (fun _ μ ↦ mcvVN μ) := by
  intro hds
  let ν := twoPointMeasure 0 2
  let μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))) := fun _ ↦ indepMeasure (fun _ ↦ ν)
  have hreg : ∀ n, IsRegular (μ n) := fun n ↦ (indep_twoPoint02_spec n).1
  have hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n) :=
    fun _ ↦ iIndepFun_indepMeasure _
  have hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n := by
    intro n; dsimp only [μ]
    have hsnd := measurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ ν) (Fin.last (n + 1)))
    have hmap_pi : (Measure.pi (fun _ : Fin (n + 2) ↦ ν)).map
        (fun f : Fin (n + 2) → ℝ ↦ fun i : Fin (n + 1) ↦ f i.castSucc) =
        Measure.pi (fun _ : Fin (n + 1) ↦ ν) := by
      have hfun : (fun f : Fin (n + 2) → ℝ ↦ fun i : Fin (n + 1) ↦ f i.castSucc) =
          Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (n + 1)) := by
        ext f i; simp [MeasurableEquiv.piFinSuccAbove]; rfl
      rw [hfun, hsnd.map_eq]
    rw [indepMeasure_def, indepMeasure_def,
      Measure.map_map (projCastSucc n).continuous.measurable (PiLp.continuous_toLp 2 _).measurable,
      ← hmap_pi, Measure.map_map (PiLp.continuous_toLp 2 _).measurable (by fun_prop)]
    rfl
  have hmean : ∀ n, meanVec (μ n) (Fin.last n) ≠ 0 := fun n ↦ by
    rw [(indep_twoPoint02_spec n).2.2 (Fin.last n)]; exact one_ne_zero
  have hL : Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 1) := by
    have hconst : ∀ n, univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))) = 1 :=
      fun n ↦ by
        dsimp only [μ]
        rw [indepMeasure_map_proj, univCV_def, twoPoint02_var, twoPoint02_mean]; norm_num
    simp_rw [hconst]; exact tendsto_const_nhds
  have hmcv_lim := hds μ hreg hindep hcons hmean 1 hL
  have hmcv_eq : ∀ n, mcvVN (μ n) = Real.sqrt (1 / (n + 1 : ℝ)) := fun n ↦ by
    have hm_all : ∀ i : Fin (n + 1), meanVec (μ n) i = 1 := (indep_twoPoint02_spec n).2.2
    rw [mcvVN_def, (indep_twoPoint02_spec n).2.1, mahalanobisForm_one, EuclideanSpace.norm_sq_eq]
    simp [hm_all]
  have hzero : Tendsto (fun n : ℕ ↦ mcvVN (μ n)) atTop (𝓝 0) := by
    simp_rw [hmcv_eq]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinv
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hmcv_lim
  norm_num at h01

end DimensionStability

end Papers.arxiv_2411_19529
