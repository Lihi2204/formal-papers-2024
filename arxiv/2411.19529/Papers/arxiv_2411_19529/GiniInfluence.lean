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

public import Papers.arxiv_2411_19529.GiniMCV

/-!
# Influence Function of the Squared Multivariate Gini Index `G₂` and Erratum 4

This module formalizes the influence-function remark at the end of Section 4.1 of Gennaro
Auricchio, Paolo Giudici, and Giuseppe Toscani, *How to measure multidimensional variation?*
(`arXiv:2411.19529`, `lines 821–837`), establishing the mean vector, covariance matrix,
Sherman–Morrison inverse, and closed-form Mahalanobis quadratic form of a point-mass contaminated
distribution $(1 - \varepsilon)\mu + \varepsilon\delta_x$, the right-hand derivative formula for
$IF_{G_2}(x; \mu)$, and the counterexample refuting the printed expression (`Erratum 4`).

## Main declarations

- **Point-mass contamination**: `Papers.arxiv_2411_19529.contaminate`,
  `Papers.arxiv_2411_19529.contaminate_def`,
  `Papers.arxiv_2411_19529.isProbabilityMeasure_contaminate`,
  `Papers.arxiv_2411_19529.memLp_contaminate`,
  `Papers.arxiv_2411_19529.meanVec_contaminate`,
  `Papers.arxiv_2411_19529.covMatrix_contaminate`,
  `Papers.arxiv_2411_19529.posDef_covMatrix_contaminate`,
  `Papers.arxiv_2411_19529.covMatrix_contaminate_inv`,
  `Papers.arxiv_2411_19529.mahalanobisForm_contaminate_meanVec`,
  `Papers.arxiv_2411_19529.giniMCV_contaminate_eq`.
- **Influence function & Erratum 4**:
  `Papers.arxiv_2411_19529.giniMCV_influenceFunction_hasDerivWithinAt`,
  `Papers.arxiv_2411_19529.erratum_influenceFunction_giniMCV_printed_ne`.

## Source correspondence

Corresponds to the Influence Function remark in Section 4.1 of
`arxiv_MCV.tex` (`lines 821–837`):
`giniMCV_influenceFunction_hasDerivWithinAt` and
`erratum_influenceFunction_giniMCV_printed_ne`.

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

section InfluenceFunction

private lemma inner_symm_comm_inf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u w : EuclideanSpace ℝ ι) :
    inner ℝ u (A.toEuclideanLin w) = inner ℝ w (A.toEuclideanLin u) := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hA.eq, real_inner_comm]

private lemma mahalanobisForm_add_eq_inf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m c : EuclideanSpace ℝ ι) :
    mahalanobisForm S (m + c) =
      mahalanobisForm S m + 2 * inner ℝ c (S⁻¹.toEuclideanLin m) + mahalanobisForm S c := by
  rw [mahalanobisForm_def, mahalanobisForm_def, mahalanobisForm_def, map_add,
    inner_add_left, inner_add_right, inner_add_right, inner_symm_comm_inf hS.inv.isHermitian m c]
  ring

private lemma fin1_twoPoint02_spec_inf :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 0 2).map fin1Equiv.symm
    IsRegular μ ∧ TauCeti.covMatrix μ 0 0 = 1 ∧ meanVec μ 0 = 1 ∧
      mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) = 1 := by
  intro μ
  have hvar : Var[id; twoPointMeasure 0 2] = 1 := by rw [variance_id_twoPointMeasure]; norm_num
  have hmean : ∫ t, t ∂twoPointMeasure 0 2 = 1 := by rw [integral_id_twoPointMeasure]; norm_num
  have hreg : IsRegular μ :=
    isRegular_map_fin1Equiv_symm (memLp_twoPointMeasure id 2 0 2)
      (by rw [hvar]; norm_num) (by rw [hmean]; norm_num)
  have hmap : μ.map fin1Equiv = twoPointMeasure 0 2 := by
    dsimp only [μ]
    rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
    simp
  have hcov : TauCeti.covMatrix μ 0 0 = 1 := by
    rw [← variance_id_map_fin1Equiv hreg.memLp, hmap, hvar]
  have hm0 : meanVec μ 0 = 1 := by
    rw [← integral_id_map_fin1Equiv hreg.integrable, hmap, hmean]
  have hform : mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) = 1 := by
    rw [mahalanobisForm_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hinv : (TauCeti.covMatrix μ)⁻¹ 0 0 = 1 := by
      have hdet : IsUnit (TauCeti.covMatrix μ).det :=
        isUnit_iff_ne_zero.mpr hreg.covPosDef.det_pos.ne'
      have hmul : (TauCeti.covMatrix μ * (TauCeti.covMatrix μ)⁻¹) 0 0 = 1 := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Fin.sum_univ_one, hcov, one_mul] at hmul
      exact hmul
    rw [hinv, hm0]
    norm_num
  exact ⟨hreg, hcov, hm0, hform⟩

/-- Point-mass contamination `(1 - ε) μ + ε δ_x` of a measure `μ` on `EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
def contaminate {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι)
    (ε : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • Measure.dirac x

/-- Unfolding lemma for `contaminate`. -/
theorem contaminate_def {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι)
    (ε : ℝ) :
    contaminate μ x ε = ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • Measure.dirac x := rfl

/-- For `ε ∈ [0, 1]`, `contaminate μ x ε` is a probability measure whenever `μ` is. -/
theorem isProbabilityMeasure_contaminate {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (x : EuclideanSpace ℝ ι) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (contaminate μ x ε) := by
  refine ⟨?_⟩
  rw [contaminate_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, measure_univ, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) hε.1]
  simp

/-- `contaminate μ x ε` preserves `MemLp id p` whenever `MemLp id p μ`. -/
theorem memLp_contaminate {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (x : EuclideanSpace ℝ ι) (ε : ℝ) {p : ℝ≥0∞} (hμ : MemLp id p μ) :
    MemLp id p (contaminate μ x ε) := by
  rw [contaminate_def]
  exact (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((memLp_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top)

private lemma integrable_contaminate {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (x : EuclideanSpace ℝ ι) (ε : ℝ) (hμ : Integrable id μ) :
    Integrable id (contaminate μ x ε) := by
  rw [contaminate_def]
  exact (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_contaminate {ι : Type*} [Finite ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (x : EuclideanSpace ℝ ι) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ ι → E} (hf : Integrable f μ) :
    ∫ z, f z ∂(contaminate μ x ε) = (1 - ε) • ∫ z, f z ∂μ + ε • f x := by
  rw [contaminate_def,
    integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2), ENNReal.toReal_ofReal hε.1]

/-- Mean vector of the contaminated measure `contaminate μ x ε` for `ε ∈ [0, 1]`. -/
theorem meanVec_contaminate {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (x : EuclideanSpace ℝ ι) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hμ : Integrable id μ) :
    meanVec (contaminate μ x ε) = (1 - ε) • meanVec μ + ε • x := by
  rw [meanVec_def, meanVec_def]
  exact integral_contaminate x hε hμ

/-- Covariance matrix of the contaminated measure `contaminate μ x ε` for `ε ∈ [0, 1]`. -/
theorem covMatrix_contaminate {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (x : EuclideanSpace ℝ ι) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.covMatrix (contaminate μ x ε) =
      (1 - ε) • TauCeti.covMatrix μ +
        (ε * (1 - ε)) • Matrix.of fun i j ↦ (x i - meanVec μ i) * (x j - meanVec μ j) := by
  have hprob := isProbabilityMeasure_contaminate μ x hε
  have hmem := memLp_contaminate x ε hμ
  have hcoord_μ (i : ι) : MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hcoord_c (i : ι) : MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) 2 (contaminate μ x ε) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hmean_μ (i : ι) : ∫ z : EuclideanSpace ℝ ι, z i ∂μ = meanVec μ i :=
    (meanVec_apply (hμ.integrable one_le_two) i).symm
  have hmean_c (i : ι) :
      ∫ z : EuclideanSpace ℝ ι, z i ∂(contaminate μ x ε) =
        (1 - ε) * meanVec μ i + ε * x i := by
    rw [← meanVec_apply (integrable_contaminate x ε (hμ.integrable one_le_two)) i,
      meanVec_contaminate x hε (hμ.integrable one_le_two)]
    simp
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord_c i) (hcoord_c j),
    integral_contaminate x hε ((hcoord_μ i).integrable_mul (hcoord_μ j)),
    hmean_c i, hmean_c j]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.mul_apply,
    TauCeti.covMatrix_apply, covariance_eq_sub (hcoord_μ i) (hcoord_μ j), hmean_μ i, hmean_μ j]
  ring

/-- For `ε ∈ [0, 1)` and regular `μ`, `TauCeti.covMatrix (contaminate μ x ε)` is positive
definite. -/
theorem posDef_covMatrix_contaminate {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (x : EuclideanSpace ℝ ι) {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    (TauCeti.covMatrix (contaminate μ x ε)).PosDef := by
  have hε' : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  rw [covMatrix_contaminate hμ.memLp x hε']
  have h1 : 0 < 1 - ε := sub_pos.mpr hε.2
  have h2 : 0 ≤ ε * (1 - ε) := mul_nonneg hε.1 h1.le
  let D : Matrix ι ι ℝ := Matrix.of fun i j ↦ (x i - meanVec μ i) * (x j - meanVec μ j)
  have hD : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; simp [D, mul_comm]
    · have hquad : star v ⬝ᵥ D.mulVec v = (∑ i, (x i - meanVec μ i) * v i) ^ 2 := by
        simp only [D, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Finset.sum_mul, Finset.mul_sum, sq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad]
      exact sq_nonneg _
  exact (hμ.covPosDef.smul h1).add_posSemidef (hD.smul h2)

/-- Explicit Sherman–Morrison inverse of `TauCeti.covMatrix (contaminate μ x ε)` for
`ε ∈ [0, 1)`. -/
theorem covMatrix_contaminate_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (x : EuclideanSpace ℝ ι) {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    let S := TauCeti.covMatrix μ
    let d := x - meanVec μ
    let v := S⁻¹.toEuclideanLin d
    let q := mahalanobisForm S d
    (TauCeti.covMatrix (contaminate μ x ε))⁻¹ =
      (1 - ε)⁻¹ • (S⁻¹ - (ε / (1 + ε * q)) • Matrix.of fun i j ↦ v i * v j) := by
  intro S d v q
  have hε' : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  have h1 : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
  have hq_nn : 0 ≤ q := mahalanobisForm_nonneg hμ.covPosDef d
  have hden : 1 + ε * q ≠ 0 := by linarith [mul_nonneg hε.1 hq_nn]
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hμ.covPosDef.det_pos.ne'
  have hSsym : S⁻¹.IsSymm := hμ.covPosDef.inv.isHermitian
  have hSv (i : ι) : ∑ k, S i k * v k = d i := by
    have hmul : (S * S⁻¹).toEuclideanLin d = d := by
      rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.toLpLin_one, LinearMap.id_apply]
    have hmul' : S.toEuclideanLin v = d := by
      simpa only [v, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply] using hmul
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      congrArg (fun u : EuclideanSpace ℝ ι ↦ u i) hmul'
  have hdv : ∑ k, d k * v k = q := by
    simp only [q, mahalanobisForm_def, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hds (j : ι) : ∑ k, d k * S⁻¹ k j = v j := by
    have hsym (k : ι) : S⁻¹ k j = S⁻¹ j k :=
      (congrArg (fun M : Matrix ι ι ℝ ↦ M k j) hSsym).symm
    simp_rw [hsym]; simp [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  refine Matrix.inv_eq_right_inv ?_
  rw [covMatrix_contaminate hμ.memLp x hε']
  let D : Matrix ι ι ℝ := Matrix.of fun i j ↦ d i * d j
  let V : Matrix ι ι ℝ := Matrix.of fun i j ↦ v i * v j
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSdet
  have hSV : S * V = Matrix.of fun i j ↦ d i * v j := by
    ext i j; simp only [Matrix.mul_apply, V, Matrix.of_apply]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hSv i]
  have hDSinv : D * S⁻¹ = Matrix.of fun i j ↦ d i * v j := by
    ext i j; simp only [Matrix.mul_apply, D, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hds j]
  have hDV : D * V = q • Matrix.of fun i j ↦ d i * v j := by
    ext i j; simp only [Matrix.mul_apply, D, V, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k, d i * d k * (v k * v j)
      _ = d i * (∑ k, d k * v k) * v j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = q * (d i * v j) := by rw [hdv]; ring
  have hprod : (S + ε • D) * (S⁻¹ - (ε / (1 + ε * q)) • V) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hSSinv, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hSV, hDSinv, hDV, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.one_apply]
    have hcancel : -(ε / (1 + ε * q) * (d i * v j)) +
        (ε * (d i * v j) - ε * (ε / (1 + ε * q) * q) * (d i * v j)) = 0 := by
      field_simp [hden]; ring
    linarith
  have hfactor : ((1 - ε) • S + (ε * (1 - ε)) • D) = (1 - ε) • (S + ε • D) := by
    ext i j; simp [D]; ring
  rw [show (Matrix.of fun i j ↦ (x i - meanVec μ i) * (x j - meanVec μ j)) = D from rfl,
    hfactor, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1, one_smul, hprod]

/-- Closed-form Mahalanobis quadratic form of `contaminate μ x ε` evaluated at its mean. -/
theorem mahalanobisForm_contaminate_meanVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (x : EuclideanSpace ℝ ι) {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    let a := mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)
    let b := inner ℝ (x - meanVec μ) ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))
    let q := mahalanobisForm (TauCeti.covMatrix μ) (x - meanVec μ)
    mahalanobisForm (TauCeti.covMatrix (contaminate μ x ε)) (meanVec (contaminate μ x ε)) =
      (a + ε * (2 * b - b ^ 2 + a * q) + ε ^ 2 * q) / ((1 - ε) * (1 + ε * q)) := by
  intro a b q
  let S := TauCeti.covMatrix μ; let m := meanVec μ; let d := x - m; let v := S⁻¹.toEuclideanLin d
  have hε' : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  have h1 : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
  have hq_nn : 0 ≤ q := mahalanobisForm_nonneg hμ.covPosDef d
  have hden : 1 + ε * q ≠ 0 := by linarith [mul_nonneg hε.1 hq_nn]
  have hm_eq : meanVec (contaminate μ x ε) = m + ε • d := by
    rw [meanVec_contaminate x hε' hμ.integrable]; ext i; simp [m, d]; ring
  have hSsym : S⁻¹.IsSymm := hμ.covPosDef.inv.isHermitian
  have hmv : inner ℝ (m + ε • d) v = b + ε * q := by
    rw [inner_add_left, real_inner_smul_left, inner_symm_comm_inf hμ.covPosDef.inv.isHermitian m d]
    rfl
  have hSinv_quad : mahalanobisForm S (m + ε • d) = a + 2 * ε * b + ε ^ 2 * q := by
    rw [mahalanobisForm_add_eq_inf hμ.covPosDef m (ε • d), real_inner_smul_left,
      mahalanobisForm_smul]
    dsimp only [a, b, q, S, m, d]; ring
  have hV_quad : inner ℝ (m + ε • d) ((Matrix.of fun i j ↦ v i * v j).toEuclideanLin (m + ε • d)) =
      (b + ε * q) ^ 2 := by
    have hinner_v :
        inner ℝ (m + ε • d) ((Matrix.of fun i j ↦ v i * v j).toEuclideanLin (m + ε • d)) =
          (inner ℝ (m + ε • d) v) ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, sq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner_v, hmv]
  have hlin_smul (c : ℝ) (M : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
      (c • M).toEuclideanLin u = c • M.toEuclideanLin u := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hlin_sub (M₁ M₂ : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
      (M₁ - M₂).toEuclideanLin u = M₁.toEuclideanLin u - M₂.toEuclideanLin u := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [mahalanobisForm_def, hm_eq, covMatrix_contaminate_inv hμ x hε, hlin_smul, hlin_sub,
    hlin_smul, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  change (1 - ε)⁻¹ * (mahalanobisForm S (m + ε • d) -
    ε / (1 + ε * q) * inner ℝ (m + ε • d)
      ((Matrix.of fun i j ↦ v i * v j).toEuclideanLin (m + ε • d))) = _
  rw [hSinv_quad, hV_quad]
  field_simp [h1, hden]
  ring

/-- Explicit formula for `giniMCV (contaminate μ x ε)` when `ε ∈ [0, 1)` and the contaminated
mean is nonzero. -/
theorem giniMCV_contaminate_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (x : EuclideanSpace ℝ ι) {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hmε : (1 - ε) • meanVec μ + ε • x ≠ 0) :
    let a := mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)
    let b := inner ℝ (x - meanVec μ) ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))
    let q := mahalanobisForm (TauCeti.covMatrix μ) (x - meanVec μ)
    giniMCV (contaminate μ x ε) =
      Real.sqrt ((Fintype.card ι : ℝ) * ((1 - ε) * (1 + ε * q)) /
        (a + ε * (2 * b - b ^ 2 + a * q) + ε ^ 2 * q)) := by
  have hε' : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  have hprob := isProbabilityMeasure_contaminate μ x hε'
  have hreg : IsRegular (contaminate μ x ε) := by
    refine ⟨memLp_contaminate x ε hμ.memLp, posDef_covMatrix_contaminate hμ x hε, ?_⟩
    rw [meanVec_contaminate x hε' hμ.integrable]
    exact hmε
  rw [giniMCV_eq_sqrt_card_div_mahalanobis hreg, mahalanobisForm_contaminate_meanVec hμ x hε]
  congr 1
  rw [div_div_eq_mul_div]

/-- Influence function (`HasDerivWithinAt` at `0` from the right on `Set.Ici 0`) of `giniMCV`
under point-mass contamination `contaminate μ x ε`. -/
theorem giniMCV_influenceFunction_hasDerivWithinAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (x : EuclideanSpace ℝ ι) :
    HasDerivWithinAt (fun ε ↦ giniMCV (contaminate μ x ε))
      ((Real.sqrt (Fintype.card ι : ℝ) /
        (2 * (mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)) ^ (3 / 2 : ℝ))) *
        ((inner ℝ (x - meanVec μ) ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))) ^ 2 -
          2 * inner ℝ (x - meanVec μ) ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) -
          mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)))
      (Set.Ici (0 : ℝ)) 0 := by
  let a := mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)
  let b := inner ℝ (x - meanVec μ) ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))
  let q := mahalanobisForm (TauCeti.covMatrix μ) (x - meanVec μ)
  let n : ℝ := (Fintype.card ι : ℝ)
  have ha_pos : 0 < a := mahalanobisForm_pos_of_ne_zero hμ.covPosDef hμ.meanNeZero
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hμ.nonempty)
  let P : ℝ → ℝ := fun ε ↦ n * ((1 - ε) * (1 + ε * q))
  let Q : ℝ → ℝ := fun ε ↦ a + ε * (2 * b - b ^ 2 + a * q) + ε ^ 2 * q
  have hP : HasDerivAt P (n * (q - 1)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ 1 - ε) (-1) 0 := (hasDerivAt_id 0).const_sub 1
    have h2 : HasDerivAt (fun ε : ℝ ↦ 1 + ε * q) q 0 := by
      simpa only [id, mul_one, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add 1
    convert (h1.mul h2).const_mul n using 1; ring
  have hQ : HasDerivAt Q (2 * b - b ^ 2 + a * q) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ a + ε * (2 * b - b ^ 2 + a * q))
        (2 * b - b ^ 2 + a * q) 0 := by
      simpa only [id, mul_one, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (2 * b - b ^ 2 + a * q)).const_add a
    have hsq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * q) 0 0 := by
      simpa using ((hasDerivAt_pow 2 0).mul_const q)
    convert hlin.add hsq using 1; ring
  have hQ0 : Q 0 ≠ 0 := by
    simp only [Q, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact ha_pos.ne'
  have hP0 : P 0 = n := by simp [P]
  have hQ0_val : Q 0 = a := by simp [Q]
  have hPQ0 : (P / Q) 0 ≠ 0 := by
    change P 0 / Q 0 ≠ 0; rw [hP0, hQ0_val]; exact (div_pos hn_pos ha_pos).ne'
  have hsqrt := (hP.div hQ hQ0).sqrt hPQ0
  simp only [Pi.div_apply] at hsqrt
  have hderiv_val : (n * (q - 1) * Q 0 - P 0 * (2 * b - b ^ 2 + a * q)) / Q 0 ^ 2 /
      (2 * Real.sqrt (P 0 / Q 0)) =
      (Real.sqrt n / (2 * a ^ (3 / 2 : ℝ))) * (b ^ 2 - 2 * b - a) := by
    rw [hP0, hQ0_val]
    have ha32 : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have ha_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    have hn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    calc (n * (q - 1) * a - n * (2 * b - b ^ 2 + a * q)) / a ^ 2 / (2 * Real.sqrt (n / a))
      _ = ((Real.sqrt n * Real.sqrt n) * (b ^ 2 - 2 * b - a)) / (Real.sqrt a * Real.sqrt a) ^ 2 /
            (2 * (Real.sqrt n / Real.sqrt a)) := by
          rw [Real.mul_self_sqrt hn_pos.le, Real.mul_self_sqrt ha_pos.le,
            Real.sqrt_div hn_pos.le]; ring_nf
      _ = (Real.sqrt n / (2 * (a * Real.sqrt a))) * (b ^ 2 - 2 * b - a) := by
          rw [Real.mul_self_sqrt ha_pos.le]; field_simp [ha_ne, hn_ne]
          rw [Real.sq_sqrt ha_pos.le]; ring
      _ = (Real.sqrt n / (2 * a ^ (3 / 2 : ℝ))) * (b ^ 2 - 2 * b - a) := by rw [ha32]
  have hcont_m : Continuous (fun ε : ℝ ↦ (1 - ε) • meanVec μ + ε • x) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hne0 : (1 - (0 : ℝ)) • meanVec μ + (0 : ℝ) • x ≠ 0 := by simpa using hμ.meanNeZero
  have hmem_nhds : {ε : ℝ | (1 - ε) • meanVec μ + ε • x ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_ne.preimage hcont_m).mem_nhds hne0
  have hev : (fun ε ↦ giniMCV (contaminate μ x ε)) =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0]
      fun ε ↦ Real.sqrt (P ε / Q ε) := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0)
      (Filter.inter_mem hmem_nhds (Iio_mem_nhds one_pos))] with ε hε
    exact giniMCV_contaminate_eq hμ x ⟨hε.1, hε.2.2⟩ hε.2.1
  rw [hderiv_val] at hsqrt
  exact (hsqrt.hasDerivWithinAt).congr_of_eventuallyEq hev (by
    simpa [P, Q, a, b, q, n] using giniMCV_contaminate_eq hμ x ⟨le_rfl, one_pos⟩ hne0)

/-- **Erratum 4 counterexample** (`arXiv:2411.19529`, Section 4.1, line 832):
for `μ := (twoPointMeasure 0 2).map fin1Equiv.symm` (`n = 1`, `m = 1`, `Σ = 1`) and `x = m`,
the true right derivative of `ε ↦ giniMCV (contaminate μ x ε)` at `0` is `-(1 / 2)`, whereas the
printed formula `(√n / (2 (mᵀ Σ⁻¹ m)^(3/2))) * ((mᵀ Σ⁻¹ m)^2 - 2 mᵀ Σ⁻¹ (x - m))` evaluates to
`1 / 2 ≠ -(1 / 2)`. -/
theorem erratum_influenceFunction_giniMCV_printed_ne :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 0 2).map fin1Equiv.symm
    let x : EuclideanSpace ℝ (Fin 1) := meanVec μ
    let S := TauCeti.covMatrix μ
    let m := meanVec μ
    let printed : ℝ :=
      (Real.sqrt (Fintype.card (Fin 1) : ℝ) / (2 * (mahalanobisForm S m) ^ (3 / 2 : ℝ))) *
        ((mahalanobisForm S m) ^ 2 - 2 * inner ℝ m (S⁻¹.toEuclideanLin (x - m)))
    IsRegular μ ∧
      derivWithin (fun ε ↦ giniMCV (contaminate μ x ε)) (Set.Ici (0 : ℝ)) 0 = -(1 / 2) ∧
      printed = 1 / 2 ∧
      derivWithin (fun ε ↦ giniMCV (contaminate μ x ε)) (Set.Ici (0 : ℝ)) 0 ≠ printed := by
  intro μ x S m printed
  rcases fin1_twoPoint02_spec_inf with ⟨hreg, _, _, hform⟩
  have hdiff : x - m = 0 := sub_self (meanVec μ)
  have hderiv :
      derivWithin (fun ε ↦ giniMCV (contaminate μ x ε)) (Set.Ici (0 : ℝ)) 0 = -(1 / 2) := by
    rw [(giniMCV_influenceFunction_hasDerivWithinAt hreg x).derivWithin (uniqueDiffWithinAt_Ici 0)]
    change (Real.sqrt (Fintype.card (Fin 1) : ℝ) / (2 * (mahalanobisForm S m) ^ (3 / 2 : ℝ))) *
      ((inner ℝ (x - m) (S⁻¹.toEuclideanLin m)) ^ 2 -
        2 * inner ℝ (x - m) (S⁻¹.toEuclideanLin m) - mahalanobisForm S m) = -(1 / 2)
    rw [hdiff, inner_zero_left, hform, Fintype.card_fin]; norm_num
  have hprinted : printed = 1 / 2 := by
    dsimp only [printed]; rw [hdiff, map_zero, inner_zero_right, hform, Fintype.card_fin]; norm_num
  refine ⟨hreg, hderiv, hprinted, ?_⟩
  rw [hderiv, hprinted]; norm_num

end InfluenceFunction

end Papers.arxiv_2411_19529
