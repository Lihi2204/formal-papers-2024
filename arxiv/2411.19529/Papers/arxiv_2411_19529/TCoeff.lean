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
# Toscani's Multivariate `T` Coefficient of Variation (`\mathcal{G}`)

This module formalizes Section 5.4 of Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani,
*How to measure multidimensional variation?* (`arXiv:2411.19529`, `lines 1282–1382`),
establishing the axiomatic properties of Toscani's multivariate `T` coefficient of variation
`tCoeff` (scale invariance, rising tide, and failure of coherence), a counterexample refuting the
claimed cloning property (`Erratum 7(a)`), the sharp upper bound
`tCoeff μ ≤ giniMCV μ = √n * mcvVN μ`, a counterexample refuting the unguarded uniform lower bound
across `L³` consistent independent sequences (`Erratum 7(b)`), and the repaired lower bound and
two-sided sandwich under bounded standardized third central moments.

## Main declarations

- **Axiomatic properties**: `Papers.arxiv_2411_19529.tCoeff_map_linear`,
  `Papers.arxiv_2411_19529.tCoeff_isScaleInvariant`,
  `Papers.arxiv_2411_19529.tCoeff_map_add_const_le`,
  `Papers.arxiv_2411_19529.tCoeff_isRisingTide`,
  `Papers.arxiv_2411_19529.tCoeff_fin1`,
  `Papers.arxiv_2411_19529.tCoeff_fin1_eq_sqrt_two_mul_univGini`,
  `Papers.arxiv_2411_19529.tCoeff_twoPoint_1_3`,
  `Papers.arxiv_2411_19529.tCoeff_not_isCoherent`.
- **Cloning failure (`Erratum 7(a)`)**:
  `Papers.arxiv_2411_19529.tCoeff_cloneMeasure_twoPoint_1_3`,
  `Papers.arxiv_2411_19529.tCoeff_not_isCloning`.
- **Upper bound**: `Papers.arxiv_2411_19529.tCoeff_le_giniMCV`,
  `Papers.arxiv_2411_19529.tCoeff_le_sqrt_card_mul_mcvVN`.
- **Unguarded lower-bound counterexample (`Erratum 7(b)`)**:
  `Papers.arxiv_2411_19529.tailSpikeMeasure`,
  `Papers.arxiv_2411_19529.tailSpikeMeasure_def`,
  `Papers.arxiv_2411_19529.isProbabilityMeasure_tailSpikeMeasure`,
  `Papers.arxiv_2411_19529.erratum_tCoeff_per_sequence_lower_bound_false`,
  `Papers.arxiv_2411_19529.erratum_tCoeff_lower_bound_false`.
- **Repaired lower bound and two-sided sandwich**:
  `Papers.arxiv_2411_19529.tCoeff_ge_of_whitenZCA_third_moment_le`,
  `Papers.arxiv_2411_19529.tCoeff_sequence_sandwich_of_third_moment_le`.

## Source correspondence

Corresponds to Section 5.4 of `arxiv_MCV.tex` (`lines 1282–1382`):
- Definition of $\mathcal{G}(\mu)$ (`line 1285`): `tCoeff` in
  `Papers/arxiv_2411_19529/Properties.lean`.
- Scale invariance and rising tide (`line 1289`): `tCoeff_isScaleInvariant`, `tCoeff_isRisingTide`.
- Failure of cloning (`line 1289`): `tCoeff_not_isCloning` (`Erratum 7(a)`).
- Univariate formula and failure of coherence (`lines 1293–1298`): `tCoeff_fin1`,
  `tCoeff_not_isCoherent`.
- Upper bound $\mathcal{G}(\mu) \le G_2(\mu) = \sqrt{n}\,\gamma_{VN}(\mu)$
  (`lines 1306, 1315–1322`): `tCoeff_le_giniMCV`, `tCoeff_le_sqrt_card_mul_mcvVN`.
- Lower bound refutation and repaired bound under bounded standardized 3rd central moments
  (`lines 1303–1312, 1326–1378`): `erratum_tCoeff_lower_bound_false`,
  `tCoeff_ge_of_whitenZCA_third_moment_le`, `tCoeff_sequence_sandwich_of_third_moment_le`.

## Formalization Notes

- **Erratum 7(a)** (Section 5.4, `line 1289`): the source claims that $\mathcal{G}$ satisfies the
  cloning property. For the regular symmetric two-point measure
  $\mu = \frac{1}{2}(\delta_1 + \delta_3)$ on $\mathbb{R}$, $\mathcal{G}(\mu) = 1/(2\sqrt{2})$
  whereas $\mathcal{G}(\mu \otimes \mu) = (2 + \sqrt{2})/8 \neq 1/(2\sqrt{2})$
  (`tCoeff_not_isCloning`).
- **Erratum 7(b)** (Section 5.4, `lines 1303–1312, 1345–1377`): the source states that there
  exists a constant $c > 0$ such that $c\sqrt{n}\,\gamma_{VN}(\mu^{(n)}) \le \mathcal{G}(\mu^{(n)})$
  for every consistent independent sequence $\mu^{(n)} \in \mathcal{P}_3(\mathbb{R}^n)$ satisfying
  the dimension-stability hypotheses. Because the standardized third central moments
  $K_{3,k} = \int |X_k^* - m_k^*|^3\,d\mu^*$ may grow unboundedly in $k$, no such constant $c > 0$
  exists even for a fixed sequence with marginal CVs identically $1$
  (`erratum_tCoeff_lower_bound_false`). Assuming a uniform bound $K > 0$ on the whitened
  coordinate third central moments (and accounting for the $1/\sqrt{2}$ prefactor in
  $\mathcal{G}$ vs $\gamma_{VN}$) repairs the lower bound with constant $1/(4\sqrt{2}\,K)$
  (`tCoeff_ge_of_whitenZCA_third_moment_le`, `tCoeff_sequence_sandwich_of_third_moment_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_19529

/-! ### 1. Scale Invariance, Rising Tide, and Coherence Failure -/

section AxiomaticProperties

private lemma aestronglyMeasurable_sqrt_mahalanobisForm_sub {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : Matrix ι ι ℝ)
    (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.sqrt (mahalanobisForm S (z.1 - z.2))) P := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.sqrt (mahalanobisForm S (z.1 - z.2))) := by
    have hlin : Continuous (fun v : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin v) :=
      S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
    have hquad : Continuous (fun v : EuclideanSpace ℝ ι ↦ mahalanobisForm S v) := by
      simp only [mahalanobisForm_def]
      exact continuous_id.inner hlin
    exact (hquad.comp (continuous_fst.sub continuous_snd)).sqrt
  exact hcont.aestronglyMeasurable

/-- Pushforward along an invertible linear map leaves `tCoeff` invariant. -/
theorem tCoeff_map_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    tCoeff (μ.map A.toEuclideanLin) = tCoeff μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    A.toEuclideanLin.toContinuousLinearMap
  have hcov : TauCeti.covMatrix (μ.map A.toEuclideanLin) = A * TauCeti.covMatrix μ * Aᵀ :=
    covMatrix_map_linear hμ.memLp A
  have hmean : meanVec (μ.map A.toEuclideanLin) = A.toEuclideanLin (meanVec μ) :=
    meanVec_map_linear hμ.integrable A
  have hprod : (μ.map A.toEuclideanLin).prod (μ.map A.toEuclideanLin) =
      (μ.prod μ).map (Prod.map L L) :=
    Measure.map_prod_map μ μ L.continuous.measurable L.continuous.measurable
  have hint :
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix (μ.map A.toEuclideanLin)) (z.1 - z.2))
          ∂((μ.map A.toEuclideanLin).prod (μ.map A.toEuclideanLin)) =
        ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2)) ∂(μ.prod μ) := by
    rw [hprod, integral_map (L.continuous.prodMap L.continuous).aemeasurable
      (aestronglyMeasurable_sqrt_mahalanobisForm_sub _ _)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hsub : (Prod.map (⇑L) (⇑L) z).1 - (Prod.map (⇑L) (⇑L) z).2 =
        A.toEuclideanLin (z.1 - z.2) := by
      change A.toEuclideanLin z.1 - A.toEuclideanLin z.2 = _
      rw [← map_sub]
    dsimp only
    rw [hsub, hcov, mahalanobisForm_map_linear hA]
  rw [tCoeff_def, tCoeff_def, hcov, hmean, mahalanobisForm_map_linear hA, ← hcov, hint]

/-- Toscani's coefficient of variation `tCoeff` is scale invariant. -/
theorem tCoeff_isScaleInvariant : IsScaleInvariant (fun _ μ ↦ tCoeff μ) := by
  rw [isScaleInvariant_def]
  intro n μ _ hμ A hA
  exact tCoeff_map_linear hμ A hA

private lemma mahalanobisForm_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m c : EuclideanSpace ℝ ι) :
    mahalanobisForm S (m + c) =
      mahalanobisForm S m + 2 * inner ℝ c (S⁻¹.toEuclideanLin m) + mahalanobisForm S c := by
  have hsym : inner ℝ m (S⁻¹.toEuclideanLin c) = inner ℝ c (S⁻¹.toEuclideanLin m) := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS.inv.isHermitian.eq, real_inner_comm]
  rw [mahalanobisForm_def, mahalanobisForm_def, mahalanobisForm_def, map_add,
    inner_add_left, inner_add_right, inner_add_right, hsym]
  ring

/-- Shifting a regular probability measure by `c` with `0 ≤ ⟪c, Σ⁻¹ m⟫` does not increase
`tCoeff`. -/
theorem tCoeff_map_add_const_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    (c : EuclideanSpace ℝ ι)
    (hc : 0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))) :
    tCoeff (μ.map (fun x ↦ x + c)) ≤ tCoeff μ := by
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ x + c
  have hT : Continuous T := continuous_id.add continuous_const
  have hcov : TauCeti.covMatrix (μ.map T) = TauCeti.covMatrix μ :=
    covMatrix_map_add_const hμ.memLp c
  have hmean : meanVec (μ.map T) = meanVec μ + c := meanVec_map_add_const hμ.integrable c
  have hprod : (μ.map T).prod (μ.map T) = (μ.prod μ).map (Prod.map T T) :=
    Measure.map_prod_map μ μ hT.measurable hT.measurable
  have hint :
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix (μ.map T)) (z.1 - z.2))
          ∂((μ.map T).prod (μ.map T)) =
        ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2)) ∂(μ.prod μ) := by
    rw [hprod, integral_map (hT.prodMap hT).aemeasurable
      (aestronglyMeasurable_sqrt_mahalanobisForm_sub _ _), hcov]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [T, add_sub_add_right_eq_sub]
  have hle : mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) ≤
      mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ + c) := by
    rw [mahalanobisForm_add_eq hμ.covPosDef]
    have hcnn : 0 ≤ mahalanobisForm (TauCeti.covMatrix μ) c :=
      mahalanobisForm_nonneg hμ.covPosDef c
    linarith
  have hpos : 0 < Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two
      (mahalanobisForm_pos_of_ne_zero hμ.covPosDef hμ.meanNeZero))
  have hsqrt_le : Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)) ≤
      Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ + c)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle zero_le_two)
  have hinv_le :
      (Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ + c)))⁻¹ ≤
        (Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)))⁻¹ :=
    (inv_le_inv₀ (lt_of_lt_of_le hpos hsqrt_le) hpos).mpr hsqrt_le
  have hint_nn : 0 ≤ ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2)) ∂(μ.prod μ) :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  rw [tCoeff_def, tCoeff_def, hint, hcov, hmean]
  exact mul_le_mul_of_nonneg_right hinv_le hint_nn

/-- Toscani's coefficient of variation `tCoeff` satisfies the rising-tide property. -/
theorem tCoeff_isRisingTide : IsRisingTide (fun _ μ ↦ tCoeff μ) := by
  rw [isRisingTide_def]
  intro n μ _ hμ c hc
  exact tCoeff_map_add_const_le hμ c hc

private lemma mahalanobisForm_fin1_eq {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsRegular μ) (v : EuclideanSpace ℝ (Fin 1)) :
    mahalanobisForm (TauCeti.covMatrix μ) v = (TauCeti.covMatrix μ 0 0)⁻¹ * (v 0) ^ 2 := by
  have hS : (TauCeti.covMatrix μ).PosDef := hμ.covPosDef
  have hdet : IsUnit (TauCeti.covMatrix μ).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hmul : (TauCeti.covMatrix μ * (TauCeti.covMatrix μ)⁻¹) 0 0 = 1 := by
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_one] at hmul
  have hinv : (TauCeti.covMatrix μ)⁻¹ 0 0 = (TauCeti.covMatrix μ 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  rw [mahalanobisForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hinv]
  ring

/-- Dimension-1 characterization of `tCoeff` in terms of `univCV` and standardized pairwise
differences. -/
theorem tCoeff_fin1 {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    (hμ : IsRegular μ) :
    tCoeff μ =
      univCV (μ.map fin1Equiv) *
        ∫ z : ℝ × ℝ, |z.1 - z.2| /
          (Real.sqrt 2 * Real.sqrt (Var[id; μ.map fin1Equiv]))
          ∂((μ.map fin1Equiv).prod (μ.map fin1Equiv)) := by
  let ν := μ.map fin1Equiv
  have hvar : Var[id; ν] = TauCeti.covMatrix μ 0 0 := variance_id_map_fin1Equiv hμ.memLp
  have hmean : ∫ x : ℝ, x ∂ν = meanVec μ 0 := integral_id_map_fin1Equiv hμ.integrable
  have hvar_pos : 0 < TauCeti.covMatrix μ 0 0 := hμ.covPosDef.diag_pos
  have hσ_pos : 0 < Real.sqrt (TauCeti.covMatrix μ 0 0) := Real.sqrt_pos.mpr hvar_pos
  have hm0 : meanVec μ 0 ≠ 0 := fun h0 ↦ hμ.meanNeZero (by ext i; fin_cases i; exact h0)
  have hpref :
      (Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)))⁻¹ =
        (Real.sqrt 2 * |meanVec μ 0|)⁻¹ * Real.sqrt (TauCeti.covMatrix μ 0 0) := by
    rw [mahalanobisForm_fin1_eq hμ (meanVec μ),
      show 2 * ((TauCeti.covMatrix μ 0 0)⁻¹ * (meanVec μ 0) ^ 2) =
        2 * (meanVec μ 0) ^ 2 / TauCeti.covMatrix μ 0 0 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hm_abs : |meanVec μ 0| ≠ 0 := abs_ne_zero.mpr hm0
    field_simp [hσ_pos.ne', hsq2, hm_abs]
  have hprod_map : ν.prod ν = (μ.prod μ).map (Prod.map fin1Equiv fin1Equiv) :=
    Measure.map_prod_map μ μ fin1Equiv.continuous.measurable fin1Equiv.continuous.measurable
  have hint_eq :
      ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2)) ∂(μ.prod μ) =
        (Real.sqrt (TauCeti.covMatrix μ 0 0))⁻¹ *
          ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν.prod ν) := by
    have hpt : (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2))) =
        fun z ↦ (Real.sqrt (TauCeti.covMatrix μ 0 0))⁻¹ * |z.1 0 - z.2 0| := by
      ext z
      rw [mahalanobisForm_fin1_eq hμ, PiLp.sub_apply, Real.sqrt_mul (inv_nonneg.mpr hvar_pos.le),
        Real.sqrt_inv, Real.sqrt_sq_eq_abs]
    have hmap : ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν.prod ν) =
        ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), |z.1 0 - z.2 0| ∂(μ.prod μ) := by
      rw [hprod_map, integral_map (f := fun z : ℝ × ℝ ↦ |z.1 - z.2|)
        (fin1Equiv.continuous.prodMap fin1Equiv.continuous).aemeasurable
        (continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable]
      simp [fin1Equiv_apply]
    rw [hpt, integral_const_mul, hmap]
  have hint_div :
      ∫ z : ℝ × ℝ, |z.1 - z.2| / (Real.sqrt 2 * Real.sqrt (Var[id; ν])) ∂(ν.prod ν) =
        (Real.sqrt 2 * Real.sqrt (TauCeti.covMatrix μ 0 0))⁻¹ *
          ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν.prod ν) := by
    simp_rw [div_eq_mul_inv, mul_comm _ (Real.sqrt 2 * Real.sqrt (Var[id; ν]))⁻¹]
    rw [integral_const_mul, hvar]
  rw [tCoeff_def, hpref, hint_eq, univCV_def, hint_div, hvar, hmean]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hm_abs : |meanVec μ 0| ≠ 0 := abs_ne_zero.mpr hm0
  field_simp [hσ_pos.ne', hsq2, hm_abs]

/-- In dimension 1, `tCoeff μ = √2 * univGini (μ.map fin1Equiv)`. -/
theorem tCoeff_fin1_eq_sqrt_two_mul_univGini {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    tCoeff μ = Real.sqrt 2 * univGini (μ.map fin1Equiv) := by
  let ν := μ.map fin1Equiv
  have hvar_pos : 0 < Var[id; ν] := by
    rw [variance_id_map_fin1Equiv hμ.memLp]
    exact hμ.covPosDef.diag_pos
  have hσ_ne : Real.sqrt (Var[id; ν]) ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hm_ne : |∫ x : ℝ, x ∂ν| ≠ 0 := by
    rw [integral_id_map_fin1Equiv hμ.integrable]
    exact abs_ne_zero.mpr fun h0 ↦ hμ.meanNeZero (by ext i; fin_cases i; exact h0)
  rw [tCoeff_fin1 hμ, univCV_def, univGini_def]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc (Real.sqrt (Var[id; ν]) / |∫ x, x ∂ν|) *
        ((∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν.prod ν)) * (Real.sqrt 2 * Real.sqrt (Var[id; ν]))⁻¹)
    _ = (Real.sqrt 2)⁻¹ * |∫ x, x ∂ν|⁻¹ * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν.prod ν) := by
        field_simp [hσ_ne, hsq2_ne, hm_ne]
    _ = Real.sqrt 2 * ((2 * |∫ x, x ∂ν|)⁻¹ * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν.prod ν)) := by
        field_simp [hsq2_ne, hm_ne]
        rw [h2]
        ring

private lemma integrable_prod_twoPointMeasure {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (a b c d : ℝ) :
    Integrable f ((twoPointMeasure a b).prod (twoPointMeasure c d)) := by
  rw [integrable_prod_iff hf.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun _ ↦ integrable_twoPointMeasure _ c d,
    integrable_twoPointMeasure _ a b⟩

private lemma integral_prod_twoPointMeasure {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (a b c d : ℝ) :
    ∫ z : ℝ × ℝ, f z ∂((twoPointMeasure a b).prod (twoPointMeasure c d)) =
      (1 / 4 : ℝ) * f (a, c) + (1 / 4 : ℝ) * f (a, d) +
        (1 / 4 : ℝ) * f (b, c) + (1 / 4 : ℝ) * f (b, d) := by
  rw [integral_prod f (integrable_prod_twoPointMeasure hf a b c d)]
  simp_rw [integral_twoPointMeasure (E := ℝ), smul_eq_mul]
  ring

private lemma fin1_twoPoint13_regular :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 1 3).map fin1Equiv.symm
    IsRegular μ ∧ μ.map fin1Equiv = twoPointMeasure 1 3 ∧
      TauCeti.covMatrix μ 0 0 = 1 ∧ meanVec μ 0 = 2 ∧
      mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) = 4 := by
  intro μ
  have hvar : Var[id; twoPointMeasure 1 3] = 1 := by
    rw [variance_id_twoPointMeasure]; norm_num
  have hmean : ∫ x : ℝ, x ∂twoPointMeasure 1 3 = 2 := by
    rw [integral_id_twoPointMeasure]; norm_num
  have hreg : IsRegular μ :=
    isRegular_map_fin1Equiv_symm (memLp_twoPointMeasure id 2 1 3)
      (by rw [hvar]; norm_num) (by rw [hmean]; norm_num)
  have hmap : μ.map fin1Equiv = twoPointMeasure 1 3 := by
    dsimp only [μ]
    rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
    simp
  have hcov : TauCeti.covMatrix μ 0 0 = 1 := by
    rw [← variance_id_map_fin1Equiv hreg.memLp, hmap, hvar]
  have hm0 : meanVec μ 0 = 2 := by
    rw [← integral_id_map_fin1Equiv hreg.integrable, hmap, hmean]
  have hform : mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) = 4 := by
    rw [mahalanobisForm_fin1_eq hreg, hcov, hm0]
    norm_num
  exact ⟨hreg, hmap, hcov, hm0, hform⟩

/-- Value of `tCoeff` on the one-dimensional symmetric two-point distribution on `{1, 3}`. -/
theorem tCoeff_twoPoint_1_3 :
    tCoeff ((twoPointMeasure 1 3).map fin1Equiv.symm) = 1 / (2 * Real.sqrt 2) := by
  rcases fin1_twoPoint13_regular with ⟨hreg, hmap, _, _, _⟩
  have hf : Measurable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  have hint : ∫ z : ℝ × ℝ, |z.1 - z.2| ∂((twoPointMeasure 1 3).prod (twoPointMeasure 1 3)) = 1 := by
    rw [integral_prod_twoPointMeasure hf 1 3 1 3]
    norm_num
  have hgini : univGini (twoPointMeasure 1 3) = 1 / 4 := by
    rw [univGini_def, hint, integral_id_twoPointMeasure]
    norm_num
  rw [tCoeff_fin1_eq_sqrt_two_mul_univGini hreg, hmap, hgini]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hne]
  linarith [hsq2]

/-- Toscani's coefficient of variation `tCoeff` is not coherent. -/
theorem tCoeff_not_isCoherent : ¬ IsCoherent (fun _ μ ↦ tCoeff μ) := by
  rw [isCoherent_def]
  intro hcoh
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 1 3).map fin1Equiv.symm
  rcases fin1_twoPoint13_regular with ⟨hreg, hmap, _, _, _⟩
  have heq := hcoh μ hreg
  have hcv : univCV (μ.map fin1Equiv) = 1 / 2 := by
    rw [hmap, univCV_def, variance_id_twoPointMeasure, integral_id_twoPointMeasure]
    norm_num
  rw [tCoeff_twoPoint_1_3, hcv] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [div_pow, mul_pow, h2] at hsq
  norm_num at hsq

end AxiomaticProperties

/-! ### 2. Erratum 7(a): Failure of the Cloning Property -/

section CloningErratum

/-- Value of `tCoeff` on `cloneMeasure ((twoPointMeasure 1 3).map fin1Equiv.symm)`. -/
theorem tCoeff_cloneMeasure_twoPoint_1_3 :
    tCoeff (cloneMeasure ((twoPointMeasure 1 3).map fin1Equiv.symm)) =
      (2 + Real.sqrt 2) / 8 := by
  let ν := twoPointMeasure 1 3
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := ν.map fin1Equiv.symm
  rcases fin1_twoPoint13_regular with ⟨hreg, _, hcov, _, hform⟩
  let e : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (1 + 1)) :=
    (sumProdEquiv (Fin 1) (Fin 1)).trans (sumFinEquiv 1)
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin (1 + 1)) :=
    fun p ↦ e (fin1Equiv.symm p.1, fin1Equiv.symm p.2)
  have hφ_cont : Continuous φ :=
    e.continuous.comp (fin1Equiv.symm.continuous.prodMap fin1Equiv.symm.continuous)
  have hclone_eq : cloneMeasure μ = (ν.prod ν).map φ := by
    have h1 : μ.prod μ = (ν.prod ν).map (Prod.map fin1Equiv.symm fin1Equiv.symm) :=
      Measure.map_prod_map ν ν fin1Equiv.symm.continuous.measurable
        fin1Equiv.symm.continuous.measurable
    rw [cloneMeasure_def, indepCoupling_def,
      Measure.map_map (sumFinEquiv 1).continuous.measurable
        (sumProdEquiv (Fin 1) (Fin 1)).continuous.measurable,
      h1, Measure.map_map ((sumFinEquiv 1).continuous.comp
          (sumProdEquiv (Fin 1) (Fin 1)).continuous).measurable
        (fin1Equiv.symm.continuous.prodMap fin1Equiv.symm.continuous).measurable]
    rfl
  have hprod_eq : (cloneMeasure μ).prod (cloneMeasure μ) =
      ((ν.prod ν).prod (ν.prod ν)).map (Prod.map φ φ) := by
    rw [hclone_eq]
    exact Measure.map_prod_map (ν.prod ν) (ν.prod ν) hφ_cont.measurable hφ_cont.measurable
  have hden : Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix (cloneMeasure μ))
      (meanVec (cloneMeasure μ))) = 4 := by
    rw [meanVec_cloneMeasure hreg.integrable, mahalanobisForm_cloneMeasure hreg, hform,
      show (2 : ℝ) * (4 + 4) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w ↦
    Real.sqrt ((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2)
  have hg_cont : Continuous g :=
    (((continuous_fst.fst.sub continuous_snd.fst).pow 2).add
      ((continuous_fst.snd.sub continuous_snd.snd).pow 2)).sqrt
  have hg_meas : Measurable g := hg_cont.measurable
  have hpt (w : (ℝ × ℝ) × (ℝ × ℝ)) :
      Real.sqrt (mahalanobisForm (TauCeti.covMatrix (cloneMeasure μ)) (φ w.1 - φ w.2)) = g w := by
    have hdiff : φ w.1 - φ w.2 =
        sumFinEquiv 1 (sumProdEquiv (Fin 1) (Fin 1)
          (fin1Equiv.symm (w.1.1 - w.2.1), fin1Equiv.symm (w.1.2 - w.2.2))) := by
      change e (fin1Equiv.symm w.1.1, fin1Equiv.symm w.1.2) -
          e (fin1Equiv.symm w.2.1, fin1Equiv.symm w.2.2) = _
      rw [← map_sub]
      rfl
    rw [hdiff, mahalanobisForm_cloneMeasure hreg,
      mahalanobisForm_fin1_eq hreg, mahalanobisForm_fin1_eq hreg,
      fin1Equiv_symm_apply, fin1Equiv_symm_apply, hcov]
    simp [g]
  have hg_int : Integrable g ((ν.prod ν).prod (ν.prod ν)) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u ↦ integrable_prod_twoPointMeasure
      (hg_meas.comp (measurable_const.prodMk measurable_id)) 1 3 1 3, ?_⟩
    have hnorm_meas : Measurable (fun u : ℝ × ℝ ↦ ∫ v : ℝ × ℝ, ‖g (u, v)‖ ∂(ν.prod ν)) := by
      have hfg : (fun u : ℝ × ℝ ↦ ∫ v : ℝ × ℝ, ‖g (u, v)‖ ∂(ν.prod ν)) = fun u ↦
          (1 / 4 : ℝ) * ‖g (u, (1, 1))‖ + (1 / 4 : ℝ) * ‖g (u, (1, 3))‖ +
            (1 / 4 : ℝ) * ‖g (u, (3, 1))‖ + (1 / 4 : ℝ) * ‖g (u, (3, 3))‖ := by
        ext u
        exact integral_prod_twoPointMeasure
          (continuous_norm.measurable.comp (hg_meas.comp (measurable_const.prodMk measurable_id)))
          1 3 1 3
      rw [hfg]
      have hm (a b : ℝ) : Measurable (fun u : ℝ × ℝ ↦ ‖g (u, (a, b))‖) :=
        continuous_norm.measurable.comp (hg_meas.comp (measurable_id.prodMk measurable_const))
      exact (((measurable_const.mul (hm 1 1)).add (measurable_const.mul (hm 1 3))).add
        (measurable_const.mul (hm 3 1))).add (measurable_const.mul (hm 3 3))
    exact integrable_prod_twoPointMeasure hnorm_meas 1 3 1 3
  have hnum :
      ∫ z : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)),
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix (cloneMeasure μ)) (z.1 - z.2))
          ∂((cloneMeasure μ).prod (cloneMeasure μ)) =
        (2 + Real.sqrt 2) / 2 := by
    rw [hprod_eq, integral_map (hφ_cont.prodMap hφ_cont).aemeasurable
      (aestronglyMeasurable_sqrt_mahalanobisForm_sub _ _)]
    have hcongr :
        ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
          Real.sqrt (mahalanobisForm (TauCeti.covMatrix (cloneMeasure μ))
            ((Prod.map φ φ w).1 - (Prod.map φ φ w).2)) ∂((ν.prod ν).prod (ν.prod ν)) =
          ∫ w : (ℝ × ℝ) × (ℝ × ℝ), g w ∂((ν.prod ν).prod (ν.prod ν)) := by
      refine integral_congr_ae (ae_of_all _ fun w ↦ hpt w)
    rw [hcongr, integral_prod g hg_int]
    have hinner (u : ℝ × ℝ) : ∫ v : ℝ × ℝ, g (u, v) ∂(ν.prod ν) =
        (1 / 4 : ℝ) * g (u, (1, 1)) + (1 / 4 : ℝ) * g (u, (1, 3)) +
          (1 / 4 : ℝ) * g (u, (3, 1)) + (1 / 4 : ℝ) * g (u, (3, 3)) :=
      integral_prod_twoPointMeasure (hg_meas.comp (measurable_const.prodMk measurable_id)) 1 3 1 3
    simp_rw [hinner]
    have houter_meas : Measurable (fun u : ℝ × ℝ ↦
        (1 / 4 : ℝ) * g (u, (1, 1)) + (1 / 4 : ℝ) * g (u, (1, 3)) +
          (1 / 4 : ℝ) * g (u, (3, 1)) + (1 / 4 : ℝ) * g (u, (3, 3))) := by
      have hm (a b : ℝ) : Measurable (fun u : ℝ × ℝ ↦ g (u, (a, b))) :=
        hg_meas.comp (measurable_id.prodMk measurable_const)
      exact (((measurable_const.mul (hm 1 1)).add (measurable_const.mul (hm 1 3))).add
        (measurable_const.mul (hm 3 1))).add (measurable_const.mul (hm 3 3))
    rw [integral_prod_twoPointMeasure houter_meas 1 3 1 3]
    simp only [g]
    norm_num
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq zero_le_two]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h8, h4]
    ring
  rw [tCoeff_def, hden, hnum]
  ring

/-- **Erratum 7(a)** (`arXiv:2411.19529`, Section 5.4, line 1289): Toscani's coefficient of
variation `tCoeff` does not satisfy the cloning property. Witness: `twoPointMeasure 1 3`. -/
theorem tCoeff_not_isCloning : ¬ IsCloning (fun _ μ ↦ tCoeff μ) := by
  rw [isCloning_def]
  intro hcl
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (twoPointMeasure 1 3).map fin1Equiv.symm
  have hreg : IsRegular μ := fin1_twoPoint13_regular.1
  have heq := hcl 1 μ hreg
  rw [tCoeff_cloneMeasure_twoPoint_1_3, tCoeff_twoPoint_1_3] at heq
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hmul : (2 + Real.sqrt 2) * Real.sqrt 2 = 4 := by
    have h := congrArg (· * (8 * Real.sqrt 2)) heq
    field_simp [hne] at h
    linarith
  have h1 : Real.sqrt 2 = 1 := by linarith [hsq2, hmul]
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h1
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

end CloningErratum

/-! ### 3. Upper Bound via `giniMCV` and `mcvVN` -/

section UpperBound

/-- Upper bound: for every regular probability measure `μ` on `EuclideanSpace ℝ ι`,
`tCoeff μ ≤ giniMCV μ`. -/
theorem tCoeff_le_giniMCV {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    tCoeff μ ≤ giniMCV μ := by
  let S := TauCeti.covMatrix μ
  let W := Matrix.zcaCorrWhiten S
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := W.toEuclideanLin.toContinuousLinearMap
  have hW : Matrix.IsWhiteningMatrix S W := hμ.covPosDef.zcaCorrWhiten_spec.1
  let g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ Real.sqrt (mahalanobisForm S (z.1 - z.2))
  have hg_eq (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : g z = ‖L z.1 - L z.2‖ := by
    dsimp only [g]
    rw [mahalanobisForm_eq_norm_sq_whitening hμ.covPosDef hW, map_sub]
    exact Real.sqrt_sq (norm_nonneg _)
  have hmemL : MemLp (fun x ↦ L x) 2 μ := hμ.memLp.continuousLinearMap_comp L
  have hg_mem : MemLp g 2 (μ.prod μ) := by
    have hdiff : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖L z.1 - L z.2‖)
        2 (μ.prod μ) := ((hmemL.comp_fst μ).sub (hmemL.comp_snd μ)).norm
    have hfun : g = fun z ↦ ‖L z.1 - L z.2‖ := funext hg_eq
    rwa [hfun]
  have hint_le : ∫ z, g z ∂(μ.prod μ) ≤ Real.sqrt (∫ z, g z ^ 2 ∂(μ.prod μ)) :=
    MeasureTheory.integral_le_sqrt_integral_sq hg_mem
  have hg_sq : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ g z ^ 2) =
      fun z ↦ mahalanobisForm S (z.1 - z.2) := by
    ext z
    exact Real.sq_sqrt (mahalanobisForm_nonneg hμ.covPosDef (z.1 - z.2))
  rw [hg_sq] at hint_le
  have hpref_nn : 0 ≤ (2 * mahalanobisForm S (meanVec μ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg zero_le_two (mahalanobisForm_nonneg hμ.covPosDef (meanVec μ)))
  rw [tCoeff_def, giniMCV_def]
  calc (Real.sqrt (2 * mahalanobisForm S (meanVec μ)))⁻¹ * ∫ z, g z ∂(μ.prod μ)
    _ ≤ (Real.sqrt (2 * mahalanobisForm S (meanVec μ)))⁻¹ *
          Real.sqrt (∫ z, mahalanobisForm S (z.1 - z.2) ∂(μ.prod μ)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = Real.sqrt ((2 * mahalanobisForm S (meanVec μ))⁻¹ *
          ∫ z, mahalanobisForm S (z.1 - z.2) ∂(μ.prod μ)) := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul hpref_nn]

/-- Upper bound: for every regular probability measure `μ` on `EuclideanSpace ℝ ι`,
`tCoeff μ ≤ √(Fintype.card ι) * mcvVN μ`. -/
theorem tCoeff_le_sqrt_card_mul_mcvVN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    tCoeff μ ≤ Real.sqrt (Fintype.card ι : ℝ) * mcvVN μ := by
  rw [← giniMCV_eq_sqrt_card_mul_mcvVN hμ]
  exact tCoeff_le_giniMCV hμ

end UpperBound

/-! ### 4. Erratum 7(b): Counterexample to the Unguarded Lower Bound -/

section LowerBoundErratum

/-- Symmetric three-point measure `(2 a²)⁻¹ δ_{1 - a} + (1 - a⁻²) δ_1 + (2 a²)⁻¹ δ_{1 + a}` on `ℝ`
with mean `1`, variance `1`, and third central moment `|a|` (for `1 ≤ a`). -/
@[expose, nolint defsWithUnderscore]
def tailSpikeMeasure (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 * a ^ 2)⁻¹ • Measure.dirac (1 - a) +
    ENNReal.ofReal (1 - a⁻¹ ^ 2) • Measure.dirac 1 +
    ENNReal.ofReal (2 * a ^ 2)⁻¹ • Measure.dirac (1 + a)

/-- Unfolding lemma for `tailSpikeMeasure`. -/
theorem tailSpikeMeasure_def (a : ℝ) :
    tailSpikeMeasure a =
      ENNReal.ofReal (2 * a ^ 2)⁻¹ • Measure.dirac (1 - a) +
        ENNReal.ofReal (1 - a⁻¹ ^ 2) • Measure.dirac 1 +
        ENNReal.ofReal (2 * a ^ 2)⁻¹ • Measure.dirac (1 + a) := rfl

/-- For `1 ≤ a`, `tailSpikeMeasure a` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_tailSpikeMeasure {a : ℝ} (ha : 1 ≤ a) :
    IsProbabilityMeasure (tailSpikeMeasure a) := by
  have ha0 : a ≠ 0 := (lt_of_lt_of_le zero_lt_one ha).ne'
  have h1 : 0 ≤ (2 * a ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ 1 - a⁻¹ ^ 2 := by
    have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    nlinarith [inv_nonneg.mpr (zero_le_one.trans ha)]
  refine ⟨?_⟩
  rw [tailSpikeMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
    Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h1]
  have hsum : (2 * a ^ 2)⁻¹ + (1 - a⁻¹ ^ 2) + (2 * a ^ 2)⁻¹ = 1 := by
    field_simp [ha0]
    ring
  rw [hsum, ENNReal.ofReal_one]

private lemma integrable_tailSpikeMeasure {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (a : ℝ) : Integrable f (tailSpikeMeasure a) := by
  rw [tailSpikeMeasure_def]
  exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top |>.add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

private lemma memLp_tailSpikeMeasure {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (p : ℝ≥0∞) (a : ℝ) : MemLp f p (tailSpikeMeasure a) := by
  rw [tailSpikeMeasure_def]
  exact (((memLp_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((memLp_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((memLp_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_tailSpikeMeasure {a : ℝ} (ha : 1 ≤ a) (f : ℝ → ℝ) :
    ∫ x, f x ∂(tailSpikeMeasure a) =
      (2 * a ^ 2)⁻¹ * f (1 - a) + (1 - a⁻¹ ^ 2) * f 1 + (2 * a ^ 2)⁻¹ * f (1 + a) := by
  have h1 : 0 ≤ (2 * a ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ 1 - a⁻¹ ^ 2 := by
    have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    nlinarith [inv_nonneg.mpr (zero_le_one.trans ha)]
  rw [tailSpikeMeasure_def,
    integral_add_measure
      (((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top))
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
  simp only [smul_eq_mul]

private lemma integral_id_tailSpikeMeasure {a : ℝ} (ha : 1 ≤ a) :
    ∫ x : ℝ, x ∂(tailSpikeMeasure a) = 1 := by
  have ha0 : a ≠ 0 := (lt_of_lt_of_le zero_lt_one ha).ne'
  rw [integral_tailSpikeMeasure ha]
  field_simp [ha0]
  ring

private lemma variance_id_tailSpikeMeasure {a : ℝ} (ha : 1 ≤ a) :
    Var[id; tailSpikeMeasure a] = 1 := by
  have ha0 : a ≠ 0 := (lt_of_lt_of_le zero_lt_one ha).ne'
  rw [variance_eq_integral (memLp_tailSpikeMeasure id 2 a).aemeasurable]
  simp only [id_eq]
  rw [integral_id_tailSpikeMeasure ha, integral_tailSpikeMeasure ha]
  field_simp [ha0]
  ring

private lemma univCV_tailSpikeMeasure {a : ℝ} (ha : 1 ≤ a) :
    univCV (tailSpikeMeasure a) = 1 := by
  rw [univCV_def, variance_id_tailSpikeMeasure ha, integral_id_tailSpikeMeasure ha]
  norm_num

private lemma integral_prod_abs_sub_tailSpikeMeasure_le {a : ℝ} (ha : 1 ≤ a) :
    ∫ w : ℝ × ℝ, |w.1 - w.2| ∂((tailSpikeMeasure a).prod (tailSpikeMeasure a)) ≤ 2 / a := by
  let ν := tailSpikeMeasure a
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_tailSpikeMeasure ha
  have hpos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hmeas : Measurable (fun w : ℝ × ℝ ↦ |w.1 - w.2|) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  have hint_w : Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2|) (ν.prod ν) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    exact ⟨ae_of_all _ fun _ ↦ integrable_tailSpikeMeasure _ a, integrable_tailSpikeMeasure _ a⟩
  have h1 : Integrable (fun w : ℝ × ℝ ↦ |w.1 - 1|) (ν.prod ν) :=
    (integrable_tailSpikeMeasure (fun x : ℝ ↦ |x - 1|) a).comp_fst ν
  have h2 : Integrable (fun w : ℝ × ℝ ↦ |w.2 - 1|) (ν.prod ν) :=
    (integrable_tailSpikeMeasure (fun y : ℝ ↦ |y - 1|) a).comp_snd ν
  have hmono : ∀ w : ℝ × ℝ, |w.1 - w.2| ≤ |w.1 - 1| + |w.2 - 1| := fun w ↦ by
    rw [abs_sub_comm w.2 1]
    exact abs_sub_le w.1 1 w.2
  have h_abs1 : ∫ x : ℝ, |x - 1| ∂ν = a⁻¹ := by
    dsimp only [ν]
    rw [integral_tailSpikeMeasure ha]
    have hsub1 : |(1 - a) - 1| = a := by
      rw [show (1 - a) - 1 = -a by ring, abs_neg, abs_of_pos hpos]
    have hsub2 : |(1 : ℝ) - 1| = 0 := by simp
    have hsub3 : |(1 + a) - 1| = a := by
      rw [show (1 + a) - 1 = a by ring, abs_of_pos hpos]
    rw [hsub1, hsub2, hsub3]
    field_simp [hpos.ne']
    ring
  calc ∫ w : ℝ × ℝ, |w.1 - w.2| ∂(ν.prod ν)
    _ ≤ ∫ w : ℝ × ℝ, (|w.1 - 1| + |w.2 - 1|) ∂(ν.prod ν) :=
        integral_mono hint_w (h1.add h2) hmono
    _ = (∫ w : ℝ × ℝ, |w.1 - 1| ∂(ν.prod ν)) + ∫ w : ℝ × ℝ, |w.2 - 1| ∂(ν.prod ν) :=
        integral_add h1 h2
    _ = (∫ x : ℝ, |x - 1| ∂ν) + ∫ y : ℝ, |y - 1| ∂ν := by
        rw [integral_fun_fst (μ := ν) (ν := ν) (fun x : ℝ ↦ |x - 1|),
          integral_fun_snd (μ := ν) (ν := ν) (fun y : ℝ ↦ |y - 1|)]
        simp [probReal_univ]
    _ = 2 / a := by rw [h_abs1]; ring

private lemma indepMeasure_map_projCastSucc_seq (νs : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (νs k)] (n : ℕ) :
    (indepMeasure (fun j : Fin (n + 2) ↦ νs j.1)).map (projCastSucc n) =
      indepMeasure (fun j : Fin (n + 1) ↦ νs j.1) := by
  rw [indepMeasure_def, indepMeasure_def,
    Measure.map_map (projCastSucc n).continuous.measurable
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).measurable]
  have hcomp : (⇑(projCastSucc n) ∘ WithLp.toLp 2 :
      (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) =
      WithLp.toLp 2 ∘ fun (x : Fin (n + 2) → ℝ) (i : Fin (n + 1)) ↦ x i.castSucc := by
    ext x i
    rfl
  rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurable
    (continuous_pi fun i ↦ continuous_apply i.castSucc).measurable]
  congr 1
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (continuous_pi fun i ↦ continuous_apply i.castSucc).measurable
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin (n + 2) → ℝ) (i : Fin (n + 1)) ↦ x i.castSucc) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Fin.snoc s Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    conv_rhs => rw [Fin.forall_fin_succ']
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hpre, Measure.pi_pi]
  conv_lhs => rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, measure_univ, mul_one]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    ∑ i ∈ s, u i ^ 2 ≤ (∑ i ∈ s, u i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, u i :=
        Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      have ih' := ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      nlinarith

private lemma sqrt_sum_sq_le_sum_abs {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, u i ^ 2) ≤ ∑ i ∈ s, |u i| := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hsq : ∑ i ∈ s, u i ^ 2 = ∑ i ∈ s, |u i| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq_abs]
  rw [hsq]
  exact sum_sq_le_sq_sum_of_nonneg s (fun _ _ ↦ abs_nonneg _)

private lemma sum_half_pow_lt_two (m : ℕ) : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k < 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ', ← Finset.mul_sum]
      linarith

private def tailSpikeSeq (n : ℕ) : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  indepMeasure (fun j : Fin (n + 1) ↦ tailSpikeMeasure ((2 : ℝ) ^ (j.1 + 1)))

private lemma tailSpike_a_ge_one (k : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
  exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num)

private lemma tailSpikeSeq_basic :
    (∀ n, IsProbabilityMeasure (tailSpikeSeq n)) ∧
    (∀ n, IsRegular (tailSpikeSeq n)) ∧
    (∀ n, MemLp id 3 (tailSpikeSeq n)) ∧
    (∀ n, TauCeti.covMatrix (tailSpikeSeq n) = 1) ∧
    (∀ n, ∀ j : Fin (n + 1), meanVec (tailSpikeSeq n) j = 1) ∧
    (∀ n : ℕ, mahalanobisForm (TauCeti.covMatrix (tailSpikeSeq n)) (meanVec (tailSpikeSeq n)) =
      (n + 1 : ℝ)) := by
  have hprob_ν (k : ℕ) : IsProbabilityMeasure (tailSpikeMeasure ((2 : ℝ) ^ (k + 1))) :=
    isProbabilityMeasure_tailSpikeMeasure (tailSpike_a_ge_one k)
  have hprob (n : ℕ) : IsProbabilityMeasure (tailSpikeSeq n) := isProbabilityMeasure_indepMeasure _
  have hreg (n : ℕ) : IsRegular (tailSpikeSeq n) :=
    isRegular_indepMeasure (fun j ↦ memLp_tailSpikeMeasure id 2 _)
      (fun j ↦ by rw [variance_id_tailSpikeMeasure (tailSpike_a_ge_one j.1)]; exact one_pos)
      ⟨0, by
        rw [Fin.val_zero, integral_id_tailSpikeMeasure (tailSpike_a_ge_one 0)]
        exact one_ne_zero⟩
  have hmem3 (n : ℕ) : MemLp id 3 (tailSpikeSeq n) :=
    memLp_indepMeasure (fun j ↦ memLp_tailSpikeMeasure id 3 _)
  have hcov (n : ℕ) : TauCeti.covMatrix (tailSpikeSeq n) = 1 := by
    dsimp only [tailSpikeSeq]
    rw [covMatrix_indepMeasure (fun j ↦ memLp_tailSpikeMeasure id 2 _)]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [variance_id_tailSpikeMeasure (tailSpike_a_ge_one i.1)]
    · simp [hij]
  have hmean_val (n : ℕ) (j : Fin (n + 1)) : meanVec (tailSpikeSeq n) j = 1 := by
    dsimp only [tailSpikeSeq]
    rw [meanVec_indepMeasure (fun k ↦ integrable_tailSpikeMeasure id _),
      integral_id_tailSpikeMeasure (tailSpike_a_ge_one j.1)]
  have hform (n : ℕ) :
      mahalanobisForm (TauCeti.covMatrix (tailSpikeSeq n)) (meanVec (tailSpikeSeq n)) =
        (n + 1 : ℝ) := by
    rw [hcov n, mahalanobisForm_one, EuclideanSpace.norm_sq_eq]
    simp [hmean_val n]
  exact ⟨hprob, hreg, hmem3, hcov, hmean_val, hform⟩

private lemma tailSpikeSeq_proj_abs_sub_le (n : ℕ) (j : Fin (n + 1)) :
    ∫ z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      |z.1 j - z.2 j| ∂((tailSpikeSeq n).prod (tailSpikeSeq n)) ≤ (1 / 2 : ℝ) ^ j.1 := by
  let νs : ℕ → Measure ℝ := fun k ↦ tailSpikeMeasure ((2 : ℝ) ^ (k + 1))
  have hprob_ν (k : ℕ) : IsProbabilityMeasure (νs k) :=
    isProbabilityMeasure_tailSpikeMeasure (tailSpike_a_ge_one k)
  have hprob_n : IsProbabilityMeasure (tailSpikeSeq n) := tailSpikeSeq_basic.1 n
  have hmap_prod :
      ((tailSpikeSeq n).prod (tailSpikeSeq n)).map
        (Prod.map (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.proj (𝕜 := ℝ) j)) =
        (νs j.1).prod (νs j.1) := by
    rw [← Measure.map_prod_map _ _ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable]
    dsimp only [tailSpikeSeq]
    rw [indepMeasure_map_proj]
  have hmeas_map : Measurable
      (Prod.map (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.proj (𝕜 := ℝ) j)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.prodMap
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have heq_int :
      ∫ z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        |z.1 j - z.2 j| ∂((tailSpikeSeq n).prod (tailSpikeSeq n)) =
        ∫ w : ℝ × ℝ, |w.1 - w.2| ∂((νs j.1).prod (νs j.1)) := by
    rw [← hmap_prod, integral_map (f := fun w : ℝ × ℝ ↦ |w.1 - w.2|) hmeas_map.aemeasurable
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable]
    rfl
  rw [heq_int]
  have hle := integral_prod_abs_sub_tailSpikeMeasure_le (tailSpike_a_ge_one j.1)
  have heq_pow : 2 / (2 : ℝ) ^ (j.1 + 1) = (1 / 2 : ℝ) ^ j.1 := by
    rw [pow_succ, one_div, inv_pow]
    field_simp
  exact hle.trans_eq heq_pow

private lemma tailSpikeSeq_tCoeff_lt (n : ℕ) :
    tCoeff (tailSpikeSeq n) < Real.sqrt 2 / Real.sqrt (n + 1 : ℝ) := by
  rcases tailSpikeSeq_basic with ⟨hprob, hreg, _, hcov, _, hform⟩
  have hint_le :
      ∫ z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix (tailSpikeSeq n)) (z.1 - z.2))
          ∂((tailSpikeSeq n).prod (tailSpikeSeq n)) < 2 := by
    have hterm_int (j : Fin (n + 1)) :
        Integrable (fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          |z.1 j - z.2 j|) ((tailSpikeSeq n).prod (tailSpikeSeq n)) := by
      have hcoord : MemLp (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) 2 (tailSpikeSeq n) := by
        simpa only [id_eq, EuclideanSpace.coe_proj] using
          (hreg n).memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
      exact (((hcoord.comp_fst _).sub (hcoord.comp_snd _)).integrable one_le_two).abs
    have hsum_int :
        Integrable (fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ j : Fin (n + 1), |z.1 j - z.2 j|) ((tailSpikeSeq n).prod (tailSpikeSeq n)) :=
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j
    have hpt_le (z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix (tailSpikeSeq n)) (z.1 - z.2)) ≤
          ∑ j : Fin (n + 1), |z.1 j - z.2 j| := by
      rw [hcov n, mahalanobisForm_one, EuclideanSpace.norm_sq_eq]
      simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
        sqrt_sum_sq_le_sum_abs Finset.univ (fun j : Fin (n + 1) ↦ z.1 j - z.2 j)
    have hsqrt_int :
        Integrable (fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          Real.sqrt (mahalanobisForm (TauCeti.covMatrix (tailSpikeSeq n)) (z.1 - z.2)))
          ((tailSpikeSeq n).prod (tailSpikeSeq n)) := by
      refine hsum_int.mono' (aestronglyMeasurable_sqrt_mahalanobisForm_sub _ _)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hpt_le z
    calc ∫ z, Real.sqrt (mahalanobisForm (TauCeti.covMatrix (tailSpikeSeq n)) (z.1 - z.2))
          ∂((tailSpikeSeq n).prod (tailSpikeSeq n))
      _ ≤ ∫ z, ∑ j : Fin (n + 1), |z.1 j - z.2 j|
            ∂((tailSpikeSeq n).prod (tailSpikeSeq n)) := integral_mono hsqrt_int hsum_int hpt_le
      _ = ∑ j : Fin (n + 1), ∫ z, |z.1 j - z.2 j|
            ∂((tailSpikeSeq n).prod (tailSpikeSeq n)) :=
          integral_finsetSum Finset.univ fun j _ ↦ hterm_int j
      _ ≤ ∑ j : Fin (n + 1), (1 / 2 : ℝ) ^ j.1 :=
          Finset.sum_le_sum fun j _ ↦ tailSpikeSeq_proj_abs_sub_le n j
      _ = ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k :=
          Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ k) (n + 1)
      _ < 2 := sum_half_pow_lt_two (n + 1)
  have hpref_pos : 0 < (Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hmul : (Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ * 2 = Real.sqrt 2 / Real.sqrt (n + 1 : ℝ) := by
    rw [Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hn_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq2_ne, hn_ne]
    linarith [h2]
  rw [tCoeff_def, hform n]
  exact (mul_lt_mul_of_pos_left hint_le hpref_pos).trans_eq hmul

private lemma tailSpikeSeq_spec :
    (∀ n, IsProbabilityMeasure (tailSpikeSeq n)) ∧
    (∀ n, IsRegular (tailSpikeSeq n)) ∧
    (∀ n, MemLp id 3 (tailSpikeSeq n)) ∧
    (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (tailSpikeSeq n)) ∧
    (∀ n, (tailSpikeSeq (n + 1)).map (projCastSucc n) = tailSpikeSeq n) ∧
    (∀ n, meanVec (tailSpikeSeq n) (Fin.last n) ≠ 0) ∧
    Tendsto (fun n ↦ univCV ((tailSpikeSeq n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 1) ∧
    (∀ n : ℕ, Real.sqrt (n + 1 : ℝ) * mcvVN (tailSpikeSeq n) = 1) ∧
    (∀ n : ℕ, tCoeff (tailSpikeSeq n) < Real.sqrt 2 / Real.sqrt (n + 1 : ℝ)) := by
  rcases tailSpikeSeq_basic with ⟨hprob, hreg, hmem3, _, hmean_val, hform⟩
  let νs : ℕ → Measure ℝ := fun k ↦ tailSpikeMeasure ((2 : ℝ) ^ (k + 1))
  have hprob_ν (k : ℕ) : IsProbabilityMeasure (νs k) :=
    isProbabilityMeasure_tailSpikeMeasure (tailSpike_a_ge_one k)
  have hindep (n : ℕ) :
      iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (tailSpikeSeq n) :=
    iIndepFun_indepMeasure _
  have hcons (n : ℕ) : (tailSpikeSeq (n + 1)).map (projCastSucc n) = tailSpikeSeq n :=
    indepMeasure_map_projCastSucc_seq νs n
  have hmean_last (n : ℕ) : meanVec (tailSpikeSeq n) (Fin.last n) ≠ 0 := by
    rw [hmean_val n (Fin.last n)]; exact one_ne_zero
  have hcv :
      Tendsto (fun n ↦ univCV ((tailSpikeSeq n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
        atTop (𝓝 1) := by
    have hconst :
        (fun n ↦ univCV ((tailSpikeSeq n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)))) =
          fun _ ↦ 1 := by
      ext n
      dsimp only [tailSpikeSeq]
      rw [indepMeasure_map_proj, univCV_tailSpikeMeasure (tailSpike_a_ge_one _)]
    rw [hconst]
    exact tendsto_const_nhds
  have hmcv (n : ℕ) : Real.sqrt (n + 1 : ℝ) * mcvVN (tailSpikeSeq n) = 1 := by
    rw [mcvVN_def, hform n, one_div, Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  exact ⟨hprob, hreg, hmem3, hindep, hcons, hmean_last, hcv, hmcv, tailSpikeSeq_tCoeff_lt⟩

/-- **Erratum 7(b) (per-sequence failure)** (`arXiv:2411.19529`, Section 5.4, lines 1303–1312):
there exists a consistent independent `L³` regular sequence `μ` whose marginal CVs equal `1`
for which NO constant `c > 0` satisfies `c * (√(n + 1) * mcvVN (μ n)) ≤ tCoeff (μ n)` for all
`n`. -/
theorem erratum_tCoeff_per_sequence_lower_bound_false :
    ∃ (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (_ : ∀ n, IsProbabilityMeasure (μ n)),
      (∀ n, IsRegular (μ n)) ∧
      (∀ n, MemLp id 3 (μ n)) ∧
      (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n)) ∧
      (∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) ∧
      (∀ n, meanVec (μ n) (Fin.last n) ≠ 0) ∧
      Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
        atTop (𝓝 1) ∧
      ¬ ∃ c > 0, ∀ n : ℕ, c * (Real.sqrt (n + 1 : ℝ) * mcvVN (μ n)) ≤ tCoeff (μ n) := by
  rcases tailSpikeSeq_spec with
    ⟨hprob, hreg, hmem3, hindep, hcons, hmean, hcv, hmcv, ht⟩
  refine ⟨tailSpikeSeq, hprob, hreg, hmem3, hindep, hcons, hmean, hcv, ?_⟩
  rintro ⟨c, hc_pos, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c ^ 2)
  have hc_lt : c < Real.sqrt 2 / Real.sqrt (N + 1 : ℝ) := by
    have h1 := hbound N
    rw [hmcv N, mul_one] at h1
    exact lt_of_le_of_lt h1 (ht N)
  have hN_pos : (0 : ℝ) < N + 1 := by positivity
  have hN_gt : 2 / c ^ 2 < (N + 1 : ℝ) := lt_trans hN (by linarith)
  have hsq : 2 < c ^ 2 * (N + 1 : ℝ) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    exact (div_lt_iff₀' hc2).mp hN_gt
  have hlt : Real.sqrt 2 < c * Real.sqrt (N + 1 : ℝ) := by
    rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  have hle : c * Real.sqrt (N + 1 : ℝ) ≤ Real.sqrt 2 := by
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hN_pos)).mp hc_lt.le
  linarith

/-- **Erratum 7(b)** (`arXiv:2411.19529`, Section 5.4, lines 1303–1312): there does not exist a
uniform constant `c > 0` such that `c * (√(n + 1) * mcvVN (μ n)) ≤ tCoeff (μ n)` across all
`L³` regular consistent independent sequences with marginal CVs converging to `1`. -/
theorem erratum_tCoeff_lower_bound_false :
    ¬ ∃ c > 0,
      ∀ (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
        [∀ n, IsProbabilityMeasure (μ n)],
        (∀ n, IsRegular (μ n)) →
        (∀ n, MemLp id 3 (μ n)) →
        (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n)) →
        (∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) →
        (∀ n, meanVec (μ n) (Fin.last n) ≠ 0) →
        Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
          atTop (𝓝 1) →
        ∀ n : ℕ, c * (Real.sqrt (n + 1 : ℝ) * mcvVN (μ n)) ≤ tCoeff (μ n) := by
  rintro ⟨c, hc_pos, hfor⟩
  rcases erratum_tCoeff_per_sequence_lower_bound_false with
    ⟨μ, hprob, hreg, hmem3, hindep, hcons, hmean, hcv, hfalse⟩
  exact hfalse ⟨c, hc_pos, hfor μ hreg hmem3 hindep hcons hmean hcv⟩

end LowerBoundErratum

/-! ### 5. Repaired Lower Bound and Two-Sided Sandwich -/

section RepairedSandwich

private lemma map_proj_consistent_tcoeff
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
              (projCastSucc n).continuous.measurable]
            rfl
          rw [← hcomp, ih i, Fin.val_castSucc]

private lemma sum_abs_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ∑ i : ι, |v i| ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι ↦ (1 : ℝ)) (fun i : ι ↦ |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hnorm_sq : ∑ i : ι, (v i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

private lemma abs_integral_ge_of_sq_one_cube_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ}
    (hf1 : Integrable (fun x ↦ |f x|) ν)
    (hf2 : Integrable (fun x ↦ |f x| ^ 2) ν)
    (hf3 : Integrable (fun x ↦ |f x| ^ 3) ν)
    (hsq : ∫ x, |f x| ^ 2 ∂ν = 1) {K : ℝ} (hK : 0 < K)
    (hcube : ∫ x, |f x| ^ 3 ∂ν ≤ K) :
    1 / (4 * K) ≤ ∫ x, |f x| ∂ν := by
  let R : ℝ := 2 * K
  have hR : 0 < R := by positivity
  have hpt (x : α) : |f x| ^ 2 ≤ R⁻¹ * |f x| ^ 3 + R * |f x| := by
    set t : ℝ := |f x|
    have ht_nn : 0 ≤ t := abs_nonneg _
    rcases le_or_gt R t with hRt | htR
    · have hcube_pt : t ^ 2 ≤ R⁻¹ * t ^ 3 := by
        have h1 : R * t ^ 2 ≤ t ^ 3 := by
          calc R * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right hRt (sq_nonneg t)
            _ = t ^ 3 := by ring
        calc t ^ 2 = R⁻¹ * (R * t ^ 2) := by field_simp [hR.ne']
          _ ≤ R⁻¹ * t ^ 3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR.le)
      linarith [mul_nonneg hR.le ht_nn]
    · have hlin : t ^ 2 ≤ R * t := by
        calc t ^ 2 = t * t := by ring
          _ ≤ R * t := mul_le_mul_of_nonneg_right htR.le ht_nn
      have hcube_nn : 0 ≤ R⁻¹ * t ^ 3 := mul_nonneg (inv_nonneg.mpr hR.le) (pow_nonneg ht_nn 3)
      linarith
  have hint_le : (1 : ℝ) ≤ R⁻¹ * ∫ x, |f x| ^ 3 ∂ν + R * ∫ x, |f x| ∂ν := by
    calc (1 : ℝ) = ∫ x, |f x| ^ 2 ∂ν := hsq.symm
      _ ≤ ∫ x, (R⁻¹ * |f x| ^ 3 + R * |f x|) ∂ν :=
          integral_mono hf2 ((hf3.const_mul R⁻¹).add (hf1.const_mul R)) hpt
      _ = R⁻¹ * ∫ x, |f x| ^ 3 ∂ν + R * ∫ x, |f x| ∂ν := by
          rw [integral_add (hf3.const_mul R⁻¹) (hf1.const_mul R),
            integral_const_mul, integral_const_mul]
  have hK_step : R⁻¹ * ∫ x, |f x| ^ 3 ∂ν ≤ 1 / 2 := by
    calc R⁻¹ * ∫ x, |f x| ^ 3 ∂ν
      _ ≤ R⁻¹ * K := mul_le_mul_of_nonneg_left hcube (inv_nonneg.mpr hR.le)
      _ = 1 / 2 := by dsimp only [R]; field_simp [hK.ne']
  have hRM1 : 1 / 2 ≤ (2 * K) * ∫ x, |f x| ∂ν := by
    change 1 / 2 ≤ R * ∫ x, |f x| ∂ν
    linarith
  rw [div_le_iff₀ (by positivity : 0 < 4 * K)]
  linarith

private lemma integral_prod_abs_sub_ge_sub_mean {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Integrable g ν)
    (hg_sub : Integrable (fun x ↦ |g x - ∫ y, g y ∂ν|) ν)
    (hg_prod : Integrable (fun w : α × α ↦ |g w.1 - g w.2|) (ν.prod ν)) :
    ∫ x, |g x - ∫ y, g y ∂ν| ∂ν ≤ ∫ w : α × α, |g w.1 - g w.2| ∂(ν.prod ν) := by
  have hpt (x : α) : |g x - ∫ y, g y ∂ν| ≤ ∫ y, |g x - g y| ∂ν := by
    have heq_int : ∫ y, (g x - g y) ∂ν = g x - ∫ y, g y ∂ν := by
      rw [integral_sub (integrable_const (g x)) hg, integral_const, probReal_univ, one_smul]
    calc |g x - ∫ y, g y ∂ν| = ‖∫ y, (g x - g y) ∂ν‖ := by rw [heq_int, Real.norm_eq_abs]
      _ ≤ ∫ y, ‖g x - g y‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ y, |g x - g y| ∂ν := by simp [Real.norm_eq_abs]
  calc ∫ x, |g x - ∫ y, g y ∂ν| ∂ν
    _ ≤ ∫ x, (∫ y, |g x - g y| ∂ν) ∂ν :=
        integral_mono hg_sub hg_prod.integral_prod_left hpt
    _ = ∫ w : α × α, |g w.1 - g w.2| ∂(ν.prod ν) := (integral_prod _ hg_prod).symm

private lemma whitenZCA_sqrt_mahalanobisForm_prod_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : IsRegular μ) (hmem3 : MemLp id 3 μ) {K : ℝ} (hK : 0 < K)
    (hbound : ∀ i : ι,
      ∫ x, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
        (x - meanVec μ)) i| ^ 3 ∂μ ≤ K) :
    Real.sqrt (Fintype.card ι : ℝ) / (4 * K) ≤
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2)) ∂(μ.prod μ) := by
  let S := TauCeti.covMatrix μ
  let W := Matrix.zcaCorrWhiten S
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := W.toEuclideanLin.toContinuousLinearMap
  let ν : Measure (EuclideanSpace ℝ ι) := whitenZCA μ
  have hW : Matrix.IsWhiteningMatrix S W := hμ.covPosDef.zcaCorrWhiten_spec.1
  have hν : IsRegular ν := isRegular_whitenZCA hμ
  have hcovν : TauCeti.covMatrix ν = 1 := covMatrix_whitenZCA hμ
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_map : ν = μ.map L := whitenZCA_def μ
  have hν_mem3 : MemLp id 3 ν := by
    rw [hν_map, memLp_map_measure_iff aestronglyMeasurable_id L.continuous.aemeasurable]
    exact hmem3.continuousLinearMap_comp L
  have hmeanν : meanVec ν = L (meanVec μ) := by
    dsimp only [ν]
    rw [whitenZCA_def]
    exact meanVec_map_linear hμ.integrable W
  have hprod_map : ν.prod ν = (μ.prod μ).map (Prod.map L L) := by
    rw [hν_map]
    exact Measure.map_prod_map μ μ L.continuous.measurable L.continuous.measurable
  have hcoord_mem2 (i : ι) : MemLp (fun y : EuclideanSpace ℝ ι ↦ y i - meanVec ν i) 2 ν :=
    (hν.memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).sub (memLp_const _)
  have hcoord_mem3 (i : ι) : MemLp (fun y : EuclideanSpace ℝ ι ↦ y i - meanVec ν i) 3 ν :=
    (hν_mem3.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).sub (memLp_const _)
  have hcoord_int (i : ι) : Integrable (fun y : EuclideanSpace ℝ ι ↦ y i) ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hν.integrable
  have hcoord_sub_abs_int (i : ι) :
      Integrable (fun y : EuclideanSpace ℝ ι ↦ |y i - meanVec ν i|) ν :=
    ((hcoord_mem2 i).integrable one_le_two).abs
  have hcoord_sub_sq_int (i : ι) :
      Integrable (fun y : EuclideanSpace ℝ ι ↦ |y i - meanVec ν i| ^ 2) ν := by
    simpa [Real.norm_eq_abs] using (hcoord_mem2 i).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hcoord_sub_cube_int (i : ι) :
      Integrable (fun y : EuclideanSpace ℝ ι ↦ |y i - meanVec ν i| ^ 3) ν := by
    simpa [Real.norm_eq_abs] using (hcoord_mem3 i).integrable_norm_pow (by norm_num : 3 ≠ 0)
  have hsq_eq_one (i : ι) : ∫ y, |y i - meanVec ν i| ^ 2 ∂ν = 1 := by
    have hvar : Var[fun y : EuclideanSpace ℝ ι ↦ y i; ν] = 1 := by
      have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M i i) hcovν
      have hc : MemLp (fun y : EuclideanSpace ℝ ι ↦ y i) 2 ν := by
        simpa only [id_eq, EuclideanSpace.coe_proj] using
          hν.memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
      rw [TauCeti.covMatrix_apply, covariance_self hc.aemeasurable, Matrix.one_apply_eq] at h1
      exact h1
    have hae : AEMeasurable (fun y : EuclideanSpace ℝ ι ↦ y i) ν :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable
    rw [variance_eq_integral hae] at hvar
    have hm_i : ∫ y : EuclideanSpace ℝ ι, y i ∂ν = meanVec ν i :=
      (meanVec_apply hν.integrable i).symm
    simpa [hm_i, sq_abs] using hvar
  have hcube_le (i : ι) : ∫ y, |y i - meanVec ν i| ^ 3 ∂ν ≤ K := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦ |y i - (L (meanVec μ)) i| ^ 3) :=
      (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const)).pow 3
    rw [hmeanν, hν_map,
      integral_map (f := fun y : EuclideanSpace ℝ ι ↦ |y i - (L (meanVec μ)) i| ^ 3)
        L.continuous.aemeasurable hcont.aestronglyMeasurable]
    refine (le_of_eq ?_).trans (hbound i)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hLx : (L x) i - (L (meanVec μ)) i = W.toEuclideanLin (x - meanVec μ) i := by
      rw [← PiLp.sub_apply, ← map_sub]
      rfl
    dsimp only
    rw [hLx]
  have hprod_coord_int (i : ι) :
      Integrable (fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ |w.1 i - w.2 i|)
        (ν.prod ν) := by
    have hproj : MemLp (fun y : EuclideanSpace ℝ ι ↦ y i) 2 ν := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hν.memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    exact (((hproj.comp_fst _).sub (hproj.comp_snd _)).integrable one_le_two).abs
  have hprod_coord_ge (i : ι) :
      1 / (4 * K) ≤ ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, |w.1 i - w.2 i| ∂(ν.prod ν) := by
    have hM1 := abs_integral_ge_of_sq_one_cube_le (hcoord_sub_abs_int i)
      (hcoord_sub_sq_int i) (hcoord_sub_cube_int i) (hsq_eq_one i) hK (hcube_le i)
    have hsub_ge := integral_prod_abs_sub_ge_sub_mean (hcoord_int i)
      (by simpa [meanVec_apply hν.integrable i] using hcoord_sub_abs_int i) (hprod_coord_int i)
    rw [← meanVec_apply hν.integrable i] at hsub_ge
    exact hM1.trans hsub_ge
  have hnorm_int :
      Integrable (fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖w.1 - w.2‖) (ν.prod ν) :=
    ((hν.memLp.comp_fst _).sub (hν.memLp.comp_snd _)).integrable one_le_two |>.norm
  have hsum_int :
      Integrable (fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ∑ i : ι, |w.1 i - w.2 i|) (ν.prod ν) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hprod_coord_int i
  have hnum_mu_eq :
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.sqrt (mahalanobisForm S (z.1 - z.2)) ∂(μ.prod μ) =
        ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖w.1 - w.2‖ ∂(ν.prod ν) := by
    have hpt (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
        Real.sqrt (mahalanobisForm S (z.1 - z.2)) = ‖L z.1 - L z.2‖ := by
      rw [mahalanobisForm_eq_norm_sq_whitening hμ.covPosDef hW, map_sub]
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hprod_map, integral_map (f := fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖w.1 - w.2‖)
      (L.continuous.prodMap L.continuous).aemeasurable
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ hpt z)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hμ.nonempty)
  have hsqrt_n_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [hnum_mu_eq]
  have hcs_int :
      (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, |w.1 i - w.2 i| ∂(ν.prod ν) ≤
        ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖w.1 - w.2‖ ∂(ν.prod ν) := by
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hprod_coord_int i), ← integral_const_mul]
    refine integral_mono (hsum_int.const_mul _) hnorm_int fun w ↦ ?_
    rw [inv_mul_le_iff₀ hsqrt_n_pos]
    simpa only [PiLp.sub_apply] using sum_abs_le_sqrt_card_mul_norm (w.1 - w.2)
  have hsum_ge :
      (Fintype.card ι : ℝ) * (1 / (4 * K)) ≤
        ∑ i : ι, ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, |w.1 i - w.2 i| ∂(ν.prod ν) := by
    calc (Fintype.card ι : ℝ) * (1 / (4 * K))
      _ = ∑ _ : ι, (1 / (4 * K)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : ι, ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, |w.1 i - w.2 i| ∂(ν.prod ν) :=
          Finset.sum_le_sum fun i _ ↦ hprod_coord_ge i
  have hcard_eq :
      (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ((Fintype.card ι : ℝ) * (1 / (4 * K))) =
        Real.sqrt (Fintype.card ι : ℝ) / (4 * K) := by
    have hsq_n : Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ) =
        (Fintype.card ι : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hsqrt_n_pos.ne']
    linarith [hsq_n]
  calc Real.sqrt (Fintype.card ι : ℝ) / (4 * K)
    _ = (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ((Fintype.card ι : ℝ) * (1 / (4 * K))) :=
        hcard_eq.symm
    _ ≤ (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
          ∑ i : ι, ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, |w.1 i - w.2 i| ∂(ν.prod ν) :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hsqrt_n_pos.le)
    _ ≤ ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖w.1 - w.2‖ ∂(ν.prod ν) := hcs_int

/-- Repaired lower bound for `tCoeff`: if `μ` is a regular `L³` probability measure on
`EuclideanSpace ℝ ι` whose ZCA-cor whitened coordinate third central moments are all bounded by
`K > 0`, then `(1 / (4 * √2 * K)) * (√(Fintype.card ι) * mcvVN μ) ≤ tCoeff μ`. -/
theorem tCoeff_ge_of_whitenZCA_third_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : IsRegular μ) (hmem3 : MemLp id 3 μ) {K : ℝ} (hK : 0 < K)
    (hbound : ∀ i : ι,
      ∫ x, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
        (x - meanVec μ)) i| ^ 3 ∂μ ≤ K) :
    (1 / (4 * Real.sqrt 2 * K)) * (Real.sqrt (Fintype.card ι : ℝ) * mcvVN μ) ≤ tCoeff μ := by
  have hnum_ge := whitenZCA_sqrt_mahalanobisForm_prod_ge hμ hmem3 hK hbound
  have hpref_eq :
      (Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)))⁻¹ =
        (Real.sqrt 2)⁻¹ * mcvVN μ := by
    rw [mcvVN_def, one_div, Real.sqrt_inv, Real.sqrt_mul zero_le_two, mul_inv]
  rw [tCoeff_def, hpref_eq]
  have hconst_eq :
      (1 / (4 * Real.sqrt 2 * K)) * (Real.sqrt (Fintype.card ι : ℝ) * mcvVN μ) =
        ((Real.sqrt 2)⁻¹ * mcvVN μ) * (Real.sqrt (Fintype.card ι : ℝ) / (4 * K)) := by
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hsq2_ne, hK.ne']
  rw [hconst_eq]
  exact mul_le_mul_of_nonneg_left hnum_ge (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (mcvVN_nonneg μ))

/-- Repaired two-sided sandwich: for any consistent independent `L³` regular sequence `μ` whose
standardized marginal third central moments are uniformly bounded by `K > 0`,
`(1 / (4 * √2 * K)) * (√(n + 1) * mcvVN (μ n)) ≤ tCoeff (μ n) ≤ √(n + 1) * mcvVN (μ n)`
for every `n : ℕ`. -/
theorem tCoeff_sequence_sandwich_of_third_moment_le
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hreg : ∀ n, IsRegular (μ n))
    (hmem3 : ∀ n, MemLp id 3 (μ n))
    (hindep : ∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n))
    (hcons : ∀ n, (μ (n + 1)).map (projCastSucc n) = μ n)
    {K : ℝ} (hK : 0 < K)
    (hmom : ∀ n,
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        |(x (Fin.last n) - meanVec (μ n) (Fin.last n)) /
          Real.sqrt (Var[fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y (Fin.last n); μ n])| ^ 3
          ∂(μ n) ≤ K)
    (n : ℕ) :
    (1 / (4 * Real.sqrt 2 * K)) * (Real.sqrt (n + 1 : ℝ) * mcvVN (μ n)) ≤ tCoeff (μ n) ∧
      tCoeff (μ n) ≤ Real.sqrt (n + 1 : ℝ) * mcvVN (μ n) := by
  have hcov : TauCeti.covMatrix (μ n) =
      Matrix.diagonal (fun j : Fin (n + 1) ↦
        Var[fun y : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦ y (Fin.last j.1); μ j.1]) :=
    covMatrix_consistent_indep μ (fun k ↦ (hreg k).memLp) hindep hcons n
  have hvar_pos (j : Fin (n + 1)) :
      0 < Var[fun y : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦ y (Fin.last j.1); μ j.1] :=
    (hreg j.1).proj_var_pos (Fin.last j.1)
  have hW : Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ n)) =
      Matrix.diagonal (fun j : Fin (n + 1) ↦
        (Real.sqrt (Var[fun y : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦
          y (Fin.last j.1); μ j.1]))⁻¹) := by
    rw [hcov]
    exact zcaCorrWhiten_diagonal hvar_pos
  have hbound (j : Fin (n + 1)) :
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ n))).toEuclideanLin
          (x - meanVec (μ n))) j| ^ 3 ∂(μ n) ≤ K := by
    have hpt (x : EuclideanSpace ℝ (Fin (n + 1))) :
        ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ n))).toEuclideanLin
          (x - meanVec (μ n))) j =
          (x j - meanVec (μ j.1) (Fin.last j.1)) /
            Real.sqrt (Var[fun y : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦
              y (Fin.last j.1); μ j.1]) := by
      rw [hW]
      change (Matrix.toLpLin 2 2 (Matrix.diagonal _) (x - meanVec (μ n))).ofLp j = _
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.sub_apply]
      rw [consistent_meanVec μ hcons (fun k ↦ (hreg k).integrable) n j, div_eq_inv_mul]
    have hcongr :
        ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ n))).toEuclideanLin
            (x - meanVec (μ n))) j| ^ 3 ∂(μ n) =
          ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
            |(x j - meanVec (μ j.1) (Fin.last j.1)) /
              Real.sqrt (Var[fun y : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦
                y (Fin.last j.1); μ j.1])| ^ 3 ∂(μ n) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hpt x]
    let f : ℝ → ℝ := fun t ↦
      |(t - meanVec (μ j.1) (Fin.last j.1)) /
        Real.sqrt (Var[fun y : EuclideanSpace ℝ (Fin (j.1 + 1)) ↦
          y (Fin.last j.1); μ j.1])| ^ 3
    have hf_cont : Continuous f :=
      (continuous_abs.comp ((continuous_id.sub continuous_const).div_const _)).pow 3
    have hint1 :
        ∫ x : EuclideanSpace ℝ (Fin (n + 1)), f (x j) ∂(μ n) =
          ∫ t : ℝ, f t ∂((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) j)) :=
      (integral_map (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aemeasurable
        hf_cont.aestronglyMeasurable).symm
    have hint2 :
        ∫ x : EuclideanSpace ℝ (Fin (j.1 + 1)), f (x (Fin.last j.1)) ∂(μ j.1) =
          ∫ t : ℝ, f t ∂((μ j.1).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1))) :=
      (integral_map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last j.1)).continuous.aemeasurable
        hf_cont.aestronglyMeasurable).symm
    rw [hcongr]
    change ∫ x : EuclideanSpace ℝ (Fin (n + 1)), f (x j) ∂(μ n) ≤ K
    rw [hint1, map_proj_consistent_tcoeff μ hcons n j, ← hint2]
    exact hmom j.1
  have hlow := tCoeff_ge_of_whitenZCA_third_moment_le (hreg n) (hmem3 n) hK hbound
  have hup := tCoeff_le_sqrt_card_mul_mcvVN (hreg n)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hlow hup
  exact ⟨hlow, hup⟩

end RepairedSandwich

end Papers.arxiv_2411_19529
