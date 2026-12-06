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

import Mathlib.MeasureTheory.Measure.Support

/-!
# Generalized $L^q$ Gini Multivariate Coefficient of Variation

This module formalizes Section 4.2 of Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani,
*How to measure multidimensional variation?* (`arXiv:2411.19529`, `lines 852–967`), covering the
ZCA-cor principal component functional, the dimension-1 characterization and comparison with
`univCV`, failure of coherence, dimension stability, splitting uncorrelated features (SUF), and
general scale invariance for `q ≠ 2`, positive diagonal scale stability, cloning invariance, and
the `q → ∞` asymptotic limit for bounded-support distributions.

## Main declarations

- **Principal components**: `Papers.arxiv_2411_19529.principalComponent`,
  `Papers.arxiv_2411_19529.principalComponent_def`,
  `Papers.arxiv_2411_19529.principalComponent_apply`.
- **Dimension-1 characterization**: `Papers.arxiv_2411_19529.giniLp_fin1`,
  `Papers.arxiv_2411_19529.giniLp_fin1_eq_univCV_iff`.
- **Axiomatic counterexamples (`q ≠ 2`)**:
  `Papers.arxiv_2411_19529.giniLp_not_isCoherent`,
  `Papers.arxiv_2411_19529.giniLp_not_isDimensionStable`,
  `Papers.arxiv_2411_19529.giniLp_not_isSUF`,
  `Papers.arxiv_2411_19529.giniLp_not_isScaleInvariant`.
- **Diagonal scale stability and cloning**:
  `Papers.arxiv_2411_19529.giniLp_map_diagonal`,
  `Papers.arxiv_2411_19529.covMatrix_cloneMeasure_eq`,
  `Papers.arxiv_2411_19529.zcaCorrWhiten_cloneMeasure`,
  `Papers.arxiv_2411_19529.zcaCorrWhiten_cloneMeasure_apply`,
  `Papers.arxiv_2411_19529.giniLp_isCloning`.
- **Asymptotic limit (`q → ∞`)**:
  `Papers.arxiv_2411_19529.tendsto_lp_norm_atTop`,
  `Papers.arxiv_2411_19529.tendsto_prod_abs_sub_rpow_atTop`,
  `Papers.arxiv_2411_19529.tendsto_giniLp_atTop`.

## Source correspondence

Corresponds to Section 4.2 of `arxiv_MCV.tex` (`lines 852–967`):
- Principal components and eq. (21) (`lines 859–863`): `principalComponent`.
- Univariate reduction and coherence failure (`lines 869–880`): `giniLp_fin1`,
  `giniLp_fin1_eq_univCV_iff`, `giniLp_not_isCoherent`.
- Failure of dimension stability (`line 881`): `giniLp_not_isDimensionStable`.
- Failure of SUF (`lines 883–885`): `giniLp_not_isSUF`.
- Failure of full scale invariance (`line 887`): `giniLp_not_isScaleInvariant`.
- Positive diagonal scale stability (`line 889`): `giniLp_map_diagonal`.
- Cloning invariance (`line 893`): `covMatrix_cloneMeasure_eq`, `zcaCorrWhiten_cloneMeasure`,
  `giniLp_isCloning`.
- Asymptotic limit as $q \to \infty$ (`lines 900–966`): `tendsto_giniLp_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_19529

/-! ### 1. Principal Components and Dimension-1 Characterization -/

/-- The `i`-th ZCA-cor principal component continuous linear functional
`x ↦ (W_μ^{ZCA} x)_i` on `EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
def principalComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap

/-- Unfolding lemma for `principalComponent`. -/
theorem principalComponent_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (i : ι) :
    principalComponent μ i =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap :=
  rfl

/-- Evaluation of `principalComponent`. -/
@[simp]
theorem principalComponent_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (i : ι) (x : EuclideanSpace ℝ ι) :
    principalComponent μ i x = (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin x i :=
  rfl

private lemma zcaCorrWhiten_fin1 {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : 0 < S 0 0) :
    Matrix.zcaCorrWhiten S = Matrix.diagonal (fun _ : Fin 1 ↦ (Real.sqrt (S 0 0))⁻¹) := by
  have hdiag : S = Matrix.diagonal (fun _ : Fin 1 ↦ S 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  conv_lhs => rw [hdiag]
  exact zcaCorrWhiten_diagonal (fun _ ↦ hS)

private lemma aestronglyMeasurable_abs_sub_rpow (q : ℝ) (μ : Measure (ℝ × ℝ)) :
    AEStronglyMeasurable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q) μ :=
  ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const
    q).aestronglyMeasurable

private lemma aestronglyMeasurable_sum_abs_whiten_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (q : ℝ) (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ∑ i : ι, |W.toEuclideanLin (z.1 - z.2) i| ^ q) P := by
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
  have hcont : Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      |W.toEuclideanLin (z.1 - z.2) i|) :=
    continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      W.toEuclideanLin.toContinuousLinearMap).continuous.comp (continuous_fst.sub continuous_snd))
  exact hcont.measurable.pow_const q

/-- In dimension 1 (`Fin 1`), the `L^q` Gini index `giniLp q μ` reduces to
`((2 * |m| ^ q)⁻¹ * ∫∫ |x - y| ^ q dν(x) dν(y)) ^ q⁻¹` for `ν = μ.map fin1Equiv`. -/
theorem giniLp_fin1 (q : ℝ) {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    giniLp q μ =
      ((2 * |meanVec μ 0| ^ q)⁻¹ *
        ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂((μ.map fin1Equiv).prod (μ.map fin1Equiv))) ^ q⁻¹ := by
  have hS0 : 0 < TauCeti.covMatrix μ 0 0 := hμ.covPosDef.diag_pos
  have hW : Matrix.zcaCorrWhiten (TauCeti.covMatrix μ) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (Real.sqrt (TauCeti.covMatrix μ 0 0))⁻¹) :=
    zcaCorrWhiten_fin1 hS0
  set c : ℝ := (Real.sqrt (TauCeti.covMatrix μ 0 0))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hS0)
  have hcq_ne : c ^ q ≠ 0 := (Real.rpow_pos_of_pos hc q).ne'
  have hW_apply (v : EuclideanSpace ℝ (Fin 1)) :
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin v 0 = c * v 0 := by
    rw [hW]
    change (Matrix.toLpLin 2 2 (Matrix.diagonal fun _ : Fin 1 ↦ c) v).ofLp 0 = c * v 0
    simp [Matrix.toLpLin_apply]
  have hpow (r : ℝ) : |c * r| ^ q = c ^ q * |r| ^ q := by
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg r)]
  have hprod_map : (μ.map fin1Equiv).prod (μ.map fin1Equiv) =
      (μ.prod μ).map (Prod.map fin1Equiv fin1Equiv) :=
    Measure.map_prod_map μ μ fin1Equiv.continuous.measurable fin1Equiv.continuous.measurable
  have hint_map :
      ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂((μ.map fin1Equiv).prod (μ.map fin1Equiv)) =
        ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          |z.1 0 - z.2 0| ^ q ∂(μ.prod μ) := by
    rw [hprod_map, integral_map (fin1Equiv.continuous.prodMap fin1Equiv.continuous).aemeasurable
      (aestronglyMeasurable_abs_sub_rpow q _)]
    simp [fin1Equiv_apply]
  rw [giniLp_def, Fin.sum_univ_one, hW_apply, hpow, hint_map]
  have hsum_int : (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ∑ i : Fin 1,
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q) =
      fun z ↦ c ^ q * |z.1 0 - z.2 0| ^ q := by
    ext z
    rw [Fin.sum_univ_one, hW_apply]
    exact hpow (z.1 0 - z.2 0)
  rw [hsum_int, integral_const_mul]
  congr 1
  field_simp [hcq_ne]

/-- For `0 < q` and a regular `L^q` probability measure `μ` on `EuclideanSpace ℝ (Fin 1)`,
`giniLp q μ = univCV (μ.map fin1Equiv)` iff `∫∫ |x - y| ^ q dν dν = 2 * √(Var[id; ν]) ^ q`. -/
theorem giniLp_fin1_eq_univCV_iff {q : ℝ} (hq : 0 < q)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    (hμ : IsRegularLp (ENNReal.ofReal q) μ) :
    giniLp q μ = univCV (μ.map fin1Equiv) ↔
      ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂((μ.map fin1Equiv).prod (μ.map fin1Equiv)) =
        2 * (Real.sqrt (Var[id; μ.map fin1Equiv])) ^ q := by
  have hreg : IsRegular μ := hμ.isRegular
  have hm_ne : meanVec μ 0 ≠ 0 := by
    intro h0
    exact hreg.meanNeZero (by ext i; fin_cases i; exact h0)
  have hm_pos : 0 < |meanVec μ 0| := abs_pos.mpr hm_ne
  have hm_pow_ne : 2 * |meanVec μ 0| ^ q ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hm_pos q).ne'
  let ν := μ.map fin1Equiv
  let I : ℝ := ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν)
  let σ : ℝ := Real.sqrt (Var[id; ν])
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hcv : univCV ν = ((2 * |meanVec μ 0| ^ q)⁻¹ * (2 * σ ^ q)) ^ q⁻¹ := by
    rw [univCV_def, integral_id_map_fin1Equiv hreg.integrable]
    have hfrac : (2 * |meanVec μ 0| ^ q)⁻¹ * (2 * σ ^ q) = (σ / |meanVec μ 0|) ^ q := by
      rw [Real.div_rpow hσ_nonneg hm_pos.le]
      field_simp [hm_pow_ne, (Real.rpow_pos_of_pos hm_pos q).ne']
    rw [hfrac, Real.rpow_rpow_inv (div_nonneg hσ_nonneg hm_pos.le) hq.ne']
  rw [giniLp_fin1 q hreg]
  change ((2 * |meanVec μ 0| ^ q)⁻¹ * I) ^ q⁻¹ = univCV ν ↔ I = 2 * σ ^ q
  rw [hcv]
  have hL_nonneg : 0 ≤ (2 * |meanVec μ 0| ^ q)⁻¹ * I :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)))
      hI_nonneg
  have hR_nonneg : 0 ≤ (2 * |meanVec μ 0| ^ q)⁻¹ * (2 * σ ^ q) :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hσ_nonneg _))
  rw [Real.rpow_left_inj hL_nonneg hR_nonneg (inv_ne_zero hq.ne')]
  constructor
  · intro h
    have hmul := congrArg ((2 * |meanVec μ 0| ^ q) * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hm_pow_ne, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hm_pow_ne, one_mul] at hmul
    exact hmul
  · intro h
    rw [h]

/-! ### 2. Discrete Witness Helpers and Product Gini Formulas -/

private lemma univCV_twoPointMeasure_1_3 : univCV (twoPointMeasure 1 3) = 1 / 2 := by
  rw [univCV_def, variance_id_twoPointMeasure, integral_id_twoPointMeasure]
  norm_num

private lemma integrable_prod_twoPointMeasure {f : ℝ × ℝ → ℝ} (hf : Measurable f) (a b c d : ℝ) :
    Integrable f ((twoPointMeasure a b).prod (twoPointMeasure c d)) := by
  rw [integrable_prod_iff hf.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun _ ↦ integrable_twoPointMeasure _ c d,
    integrable_twoPointMeasure _ a b⟩

private lemma integral_prod_twoPointMeasure {f : ℝ × ℝ → ℝ} (hf : Measurable f) (a b c d : ℝ) :
    ∫ z : ℝ × ℝ, f z ∂((twoPointMeasure a b).prod (twoPointMeasure c d)) =
      (1 / 4 : ℝ) * f (a, c) + (1 / 4 : ℝ) * f (a, d) +
        (1 / 4 : ℝ) * f (b, c) + (1 / 4 : ℝ) * f (b, d) := by
  rw [integral_prod f (integrable_prod_twoPointMeasure hf a b c d)]
  simp_rw [integral_twoPointMeasure (E := ℝ), smul_eq_mul]
  ring

private lemma integral_abs_sub_rpow_twoPoint_1_3 {q : ℝ} (hq : q ≠ 0) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂((twoPointMeasure 1 3).prod (twoPointMeasure 1 3)) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ q := by
  have hf : Measurable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const q
  rw [integral_prod_twoPointMeasure (f := fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q) hf 1 3 1 3]
  norm_num [Real.zero_rpow hq]
  ring

private def midThreePointMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • twoPointMeasure 0 2 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

private instance isProbabilityMeasure_midThreePointMeasure :
    IsProbabilityMeasure midThreePointMeasure :=
  ⟨by simp [midThreePointMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integrable_midThreePointMeasure (f : ℝ → ℝ) :
    Integrable f midThreePointMeasure :=
  ((integrable_twoPointMeasure f 0 2).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

private lemma memLp_midThreePointMeasure (f : ℝ → ℝ) (p : ℝ≥0∞) :
    MemLp f p midThreePointMeasure :=
  ((memLp_twoPointMeasure f p 0 2).smul_measure (by simp)).add_measure
    ((memLp_dirac eNorm_lt_top).smul_measure (by simp))

private lemma integral_midThreePointMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂midThreePointMeasure =
      (1 / 4 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 + (1 / 4 : ℝ) * f 2 := by
  rw [midThreePointMeasure, integral_add_measure
      ((integrable_twoPointMeasure f 0 2).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_twoPointMeasure, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma integral_id_midThreePointMeasure : ∫ x : ℝ, x ∂midThreePointMeasure = 1 := by
  rw [integral_midThreePointMeasure]; norm_num

private lemma variance_id_midThreePointMeasure : Var[id; midThreePointMeasure] = 1 / 2 := by
  rw [variance_eq_integral (memLp_midThreePointMeasure id 2).aemeasurable]
  simp only [id_eq]; rw [integral_id_midThreePointMeasure, integral_midThreePointMeasure]; norm_num

private lemma integrable_prod_midThreePointMeasure {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Integrable f (midThreePointMeasure.prod midThreePointMeasure) :=
  (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun _ ↦ integrable_midThreePointMeasure _, integrable_midThreePointMeasure _⟩

private lemma integral_abs_sub_rpow_midThreePoint {q : ℝ} (hq : q ≠ 0) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(midThreePointMeasure.prod midThreePointMeasure) =
      (1 / 2 : ℝ) + (1 / 8 : ℝ) * (2 : ℝ) ^ q := by
  have hf : Measurable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const q
  rw [integral_prod _ (integrable_prod_midThreePointMeasure hf)]
  simp_rw [integral_midThreePointMeasure]; norm_num [Real.zero_rpow hq]; ring

private lemma integral_abs_sub_rpow_twoPoint_symm {q s : ℝ} (hq : q ≠ 0) (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q
        ∂((twoPointMeasure (1 - s) (1 + s)).prod (twoPointMeasure (1 - s) (1 + s))) =
      (1 / 2 : ℝ) * (2 * s) ^ q := by
  have hf : Measurable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const q
  rw [integral_prod_twoPointMeasure (f := fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q) hf
    (1 - s) (1 + s) (1 - s) (1 + s)]
  have h1 : |(1 - s) - (1 + s)| = 2 * s := by
    rw [show (1 - s) - (1 + s) = -(2 * s) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have h2 : |(1 + s) - (1 - s)| = 2 * s := by
    rw [show (1 + s) - (1 - s) = 2 * s by ring, abs_of_nonneg (by linarith)]
  simp only [sub_self, abs_zero, Real.zero_rpow hq, h1, h2]; ring

private lemma giniLp_indepMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    {μs : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μs i)]
    (hmem : ∀ i, MemLp id 2 (μs i)) (hvar : ∀ i, 0 < Var[id; μs i])
    (hint : ∀ i, Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q) ((μs i).prod (μs i))) :
    giniLp q (indepMeasure μs) =
      ((2 * ∑ i : ι, (Real.sqrt (Var[id; μs i]))⁻¹ ^ q * |∫ x, x ∂(μs i)| ^ q)⁻¹ *
        ∑ i : ι, (Real.sqrt (Var[id; μs i]))⁻¹ ^ q *
          ∫ w : ℝ × ℝ, |w.1 - w.2| ^ q ∂((μs i).prod (μs i))) ^ q⁻¹ := by
  have hcov : TauCeti.covMatrix (indepMeasure μs) = Matrix.diagonal (fun i ↦ Var[id; μs i]) :=
    covMatrix_indepMeasure hmem
  have hW : Matrix.zcaCorrWhiten (TauCeti.covMatrix (indepMeasure μs)) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (Var[id; μs i]))⁻¹) := by
    rw [hcov, zcaCorrWhiten_diagonal hvar]
  have hW_apply (v : EuclideanSpace ℝ ι) (i : ι) :
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix (indepMeasure μs))).toEuclideanLin v i =
        (Real.sqrt (Var[id; μs i]))⁻¹ * v i := by
    rw [hW]
    change (Matrix.toLpLin 2 2
      (Matrix.diagonal fun k ↦ (Real.sqrt (Var[id; μs k]))⁻¹) v).ofLp i = _
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hσ_pos (i : ι) : 0 < (Real.sqrt (Var[id; μs i]))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (hvar i))
  have hpow (i : ι) (r : ℝ) :
      |(Real.sqrt (Var[id; μs i]))⁻¹ * r| ^ q =
        (Real.sqrt (Var[id; μs i]))⁻¹ ^ q * |r| ^ q := by
    rw [abs_mul, abs_of_pos (hσ_pos i), Real.mul_rpow (hσ_pos i).le (abs_nonneg r)]
  have hmean_sum :
      ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (indepMeasure μs))).toEuclideanLin
          (meanVec (indepMeasure μs)) i| ^ q =
        ∑ i : ι, (Real.sqrt (Var[id; μs i]))⁻¹ ^ q * |∫ x, x ∂(μs i)| ^ q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hW_apply, hpow, meanVec_indepMeasure (fun k ↦ (hmem k).integrable one_le_two)]
  have hproj (i : ι) :
      (μs i).prod (μs i) = ((indepMeasure μs).prod (indepMeasure μs)).map
        (Prod.map (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.proj (𝕜 := ℝ) i)) := by
    rw [← indepMeasure_map_proj μs i,
      Measure.map_prod_map _ _ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable]
  have hterm_int (i : ι) :
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (Real.sqrt (Var[id; μs i]))⁻¹ ^ q * |z.1 i - z.2 i| ^ q)
        ((indepMeasure μs).prod (indepMeasure μs)) := by
    have hmeas : Measurable (Prod.map (EuclideanSpace.proj (𝕜 := ℝ) i)
        (EuclideanSpace.proj (𝕜 := ℝ) i)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.prodMap
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    have hi : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        |z.1 i - z.2 i| ^ q) ((indepMeasure μs).prod (indepMeasure μs)) := by
      have h0 : Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q)
          (((indepMeasure μs).prod (indepMeasure μs)).map
            (Prod.map (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.proj (𝕜 := ℝ) i))) := by
        rw [← hproj i]
        exact hint i
      exact (integrable_map_measure (aestronglyMeasurable_abs_sub_rpow q _)
        hmeas.aemeasurable).mp h0
    exact hi.const_mul _
  have hint_eq :
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (indepMeasure μs))).toEuclideanLin
          (z.1 - z.2) i| ^ q ∂((indepMeasure μs).prod (indepMeasure μs)) =
        ∑ i : ι, (Real.sqrt (Var[id; μs i]))⁻¹ ^ q *
          ∫ w : ℝ × ℝ, |w.1 - w.2| ^ q ∂((μs i).prod (μs i)) := by
    have hfun : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (indepMeasure μs))).toEuclideanLin
          (z.1 - z.2) i| ^ q) =
        fun z ↦ ∑ i : ι,
          (Real.sqrt (Var[id; μs i]))⁻¹ ^ q * |z.1 i - z.2 i| ^ q := by
      ext z
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hW_apply, hpow]
      rfl
    rw [hfun, integral_finsetSum _ (fun i _ ↦ hterm_int i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hmeas : Measurable (Prod.map (EuclideanSpace.proj (𝕜 := ℝ) i)
        (EuclideanSpace.proj (𝕜 := ℝ) i)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.prodMap
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    rw [hproj i, integral_map hmeas.aemeasurable (aestronglyMeasurable_abs_sub_rpow q _)]
    rfl
  rw [giniLp_def, hmean_sum, hint_eq]

private lemma rpow_inv_eq_rpow_inv_iff {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 < q) :
    x ^ q⁻¹ = y ^ q⁻¹ ↔ x = y :=
  Real.rpow_left_inj hx hy (inv_ne_zero hq.ne')

/-! ### 3. Failure of Coherence, Dimension Stability, SUF, and Scale Invariance -/

/-- For `1 ≤ q` with `q ≠ 2`, `giniLp q` is not coherent. Witness: `twoPointMeasure 1 3`. -/
theorem giniLp_not_isCoherent {q : ℝ} (hq : 1 ≤ q) (hne : q ≠ 2) :
    ¬ IsCoherent (fun _ μ ↦ giniLp q μ) := by
  intro hcoh
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let ν := twoPointMeasure 1 3
  let μ := ν.map fin1Equiv.symm
  have hvar : Var[id; ν] = 1 := by rw [variance_id_twoPointMeasure]; norm_num
  have hmean : ∫ x, x ∂ν = 2 := by rw [integral_id_twoPointMeasure]; norm_num
  have hreg : IsRegular μ :=
    isRegular_map_fin1Equiv_symm (memLp_twoPointMeasure id 2 1 3) (by rw [hvar]; norm_num)
      (by rw [hmean]; norm_num)
  have heq := hcoh μ hreg
  dsimp only at heq
  have hmap : μ.map fin1Equiv = ν := by
    rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
    simp
  rw [giniLp_fin1 q hreg, ← integral_id_map_fin1Equiv hreg.integrable, hmap, hmean,
    integral_abs_sub_rpow_twoPoint_1_3 hq0.ne', univCV_twoPointMeasure_1_3] at heq
  have hLHS : ((2 * |(2 : ℝ)| ^ q)⁻¹ * ((1 / 2 : ℝ) * (2 : ℝ) ^ q)) = 1 / 4 := by
    have h2 : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
    norm_num
    field_simp [h2]
    norm_num
  have hRHS : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ)⁻¹ := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.rpow_rpow_inv (by norm_num) (by norm_num)]
  rw [hLHS, hRHS] at heq
  have hinj : q⁻¹ = (2 : ℝ)⁻¹ :=
    (Real.strictAnti_rpow_of_base_lt_one (by norm_num) (by norm_num)).injective heq
  exact hne (inv_inj.mp hinj)

private lemma indepMeasure_map_projCastSucc (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (indepMeasure (fun _ : Fin (n + 2) ↦ ν)).map (projCastSucc n) =
      indepMeasure (fun _ : Fin (n + 1) ↦ ν) := by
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
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- For `1 ≤ q` with `q ≠ 2`, `giniLp q` is not dimension stable. Witness: constant i.i.d.
product sequence of `twoPointMeasure 1 3`. -/
theorem giniLp_not_isDimensionStable {q : ℝ} (hq : 1 ≤ q) (hne : q ≠ 2) :
    ¬ IsDimensionStable (fun _ μ ↦ giniLp q μ) := by
  intro hdim
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let ν := twoPointMeasure 1 3
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun n ↦ indepMeasure (fun _ : Fin (n + 1) ↦ ν)
  have hreg (n : ℕ) : IsRegular (μ n) :=
    isRegular_indepMeasure (fun _ ↦ memLp_twoPointMeasure id 2 1 3)
      (fun _ ↦ by rw [variance_id_twoPointMeasure]; norm_num)
      ⟨0, by rw [integral_id_twoPointMeasure]; norm_num⟩
  have hindep (n : ℕ) : iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n) :=
    iIndepFun_indepMeasure _
  have hcons (n : ℕ) : (μ (n + 1)).map (projCastSucc n) = μ n :=
    indepMeasure_map_projCastSucc n ν
  have hmean (n : ℕ) : meanVec (μ n) (Fin.last n) ≠ 0 := by
    rw [meanVec_indepMeasure (fun _ ↦ integrable_twoPointMeasure id 1 3),
      integral_id_twoPointMeasure]
    norm_num
  have hcv : Tendsto
      (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hconst : (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)))) =
        fun _ ↦ (1 / 2 : ℝ) := by
      ext n
      rw [indepMeasure_map_proj, univCV_twoPointMeasure_1_3]
    rw [hconst]
    exact tendsto_const_nhds
  have htend := hdim μ hreg hindep hcons hmean (1 / 2) hcv
  dsimp only at htend
  have hgini (n : ℕ) : giniLp q (μ n) = (1 / 4 : ℝ) ^ q⁻¹ := by
    have hint : Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q) (ν.prod ν) :=
      integrable_prod_twoPointMeasure
        ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const q)
        1 3 1 3
    rw [giniLp_indepMeasure q (fun _ ↦ memLp_twoPointMeasure id 2 1 3)
      (fun _ ↦ by rw [variance_id_twoPointMeasure]; norm_num) (fun _ ↦ hint)]
    simp only [variance_id_twoPointMeasure, integral_id_twoPointMeasure]
    norm_num [integral_abs_sub_rpow_twoPoint_1_3 hq0.ne']
    have h2 : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    congr 1
    field_simp [h2, hn]
    norm_num
  have hconst_gini : (fun n ↦ giniLp q (μ n)) = fun _ ↦ (1 / 4 : ℝ) ^ q⁻¹ :=
    funext hgini
  rw [hconst_gini] at htend
  have heq : (1 / 4 : ℝ) ^ q⁻¹ = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds htend
  have hRHS : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ)⁻¹ := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.rpow_rpow_inv (by norm_num) (by norm_num)]
  rw [hRHS] at heq
  have hinj : q⁻¹ = (2 : ℝ)⁻¹ :=
    (Real.strictAnti_rpow_of_base_lt_one (by norm_num) (by norm_num)).injective heq
  exact hne (inv_inj.mp hinj)

private lemma giniLp_pair_twoPoint13 {q : ℝ} (hq0 : 0 < q) (α : Measure ℝ)
    [IsProbabilityMeasure α] (hmem : MemLp id 2 α) (hvar : 0 < Var[id; α])
    (hm : ∫ x : ℝ, x ∂α = 1)
    (hint : Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q) (α.prod α))
    (hI : ∫ w : ℝ × ℝ, |w.1 - w.2| ^ q ∂(α.prod α) = 1 / 2 + (1 / 8 : ℝ) * (2 : ℝ) ^ q) :
    let μ := indepMeasure ![α, twoPointMeasure 1 3]
    IsProbabilityMeasure μ ∧ IsRegular μ ∧
      (∀ i j : Fin 2, i ≠ j → TauCeti.covMatrix μ i j = 0) ∧
      (∀ i : Fin 2, meanVec μ i ≠ 0) ∧
      (∀ i : Fin 2, giniLp q ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm) =
          if i = 0 then ((2 : ℝ)⁻¹ * (1 / 2 + (1 / 8 : ℝ) * (2 : ℝ) ^ q)) ^ q⁻¹
          else giniLp q ((twoPointMeasure 1 3).map fin1Equiv.symm)) ∧
      giniLp q μ =
        ((((Real.sqrt Var[id; α])⁻¹ ^ q) * (1 / 2 + (1 / 8 : ℝ) * (2 : ℝ) ^ q) +
            (1 / 2 : ℝ) * (2 : ℝ) ^ q) /
          (2 * ((Real.sqrt Var[id; α])⁻¹ ^ q + (2 : ℝ) ^ q))) ^ q⁻¹ := by
  let μs : Fin 2 → Measure ℝ := ![α, twoPointMeasure 1 3]
  have : ∀ i : Fin 2, IsProbabilityMeasure (μs i) :=
    fun i ↦ by fin_cases i <;> dsimp [μs] <;> infer_instance
  have hmem' : ∀ i : Fin 2, MemLp id 2 (μs i) :=
    Fin.forall_fin_two.mpr ⟨hmem, memLp_twoPointMeasure id 2 1 3⟩
  have hvar' : ∀ i : Fin 2, 0 < Var[id; μs i] := Fin.forall_fin_two.mpr
    ⟨hvar, by dsimp [μs]; rw [variance_id_twoPointMeasure]; norm_num⟩
  have hmean' : ∀ i : Fin 2, ∫ x, x ∂(μs i) ≠ 0 := Fin.forall_fin_two.mpr
    ⟨by dsimp [μs]; rw [hm]; norm_num, by dsimp [μs]; rw [integral_id_twoPointMeasure]; norm_num⟩
  have hf_meas : Measurable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const q
  have hint' : ∀ i : Fin 2, Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q) ((μs i).prod (μs i)) :=
    Fin.forall_fin_two.mpr ⟨hint, integrable_prod_twoPointMeasure hf_meas 1 3 1 3⟩
  refine ⟨isProbabilityMeasure_indepMeasure μs, isRegular_indepMeasure hmem' hvar' ⟨0, hmean' 0⟩,
    fun i j hij ↦ by rw [covMatrix_indepMeasure hmem', Matrix.diagonal_apply_ne _ hij],
    fun i ↦ by rw [meanVec_indepMeasure (fun k ↦ (hmem' k).integrable one_le_two)]; exact hmean' i,
    fun i ↦ ?_, ?_⟩
  · fin_cases i
    · rw [indepMeasure_map_proj]
      dsimp [μs]
      have hreg_m := isRegular_map_fin1Equiv_symm hmem hvar.ne' (by rw [hm]; norm_num)
      have : IsProbabilityMeasure (α.map fin1Equiv.symm) :=
        ⟨by rw [Measure.map_apply fin1Equiv.symm.continuous.measurable MeasurableSet.univ]; simp⟩
      have hm_eq : (α.map fin1Equiv.symm).map fin1Equiv = α := by
        rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
        simp
      have hmean_m : meanVec (α.map fin1Equiv.symm) 0 = 1 := by
        rw [← integral_id_map_fin1Equiv hreg_m.integrable, hm_eq, hm]
      rw [giniLp_fin1 q hreg_m, hm_eq, hmean_m, hI]
      simp only [abs_one, Real.one_rpow, mul_one]
    · rw [indepMeasure_map_proj]; rfl
  · rw [giniLp_indepMeasure q hmem' hvar' hint']
    simp only [Fin.sum_univ_two, μs, Matrix.cons_val_zero, Matrix.cons_val_one,
      variance_id_twoPointMeasure, integral_id_twoPointMeasure, hm, hI,
      integral_abs_sub_rpow_twoPoint_1_3 hq0.ne']
    have hvar2 : (Real.sqrt ((1 - 3 : ℝ) ^ 2 / 4))⁻¹ ^ q = 1 := by norm_num
    have hm2 : |(1 + 3 : ℝ) / 2| ^ q = (2 : ℝ) ^ q := by norm_num
    have hden : 2 * ((Real.sqrt Var[id; α])⁻¹ ^ q + (2 : ℝ) ^ q) ≠ 0 := by positivity
    rw [hvar2, hm2, abs_one, Real.one_rpow]
    congr 1; field_simp [hden]

/-- For `1 ≤ q` with `q ≠ 2`, `giniLp q` does not satisfy splitting uncorrelated features (SUF).
Witness: `Fin 2` independent products `![midThreePointMeasure, twoPointMeasure 1 3]` vs
`![twoPointMeasure (1 - s) (1 + s), twoPointMeasure 1 3]` with `s = (1/4 + 2^(-q))^(1/q)`. -/
theorem giniLp_not_isSUF {q : ℝ} (hq : 1 ≤ q) (hne : q ≠ 2) :
    ¬ IsSUF (fun _ μ ↦ giniLp q μ) := by
  intro hsuf
  rcases hsuf 2 with ⟨G, _, hG⟩
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let s : ℝ := ((1 / 4 : ℝ) + (2 : ℝ) ^ (-q)) ^ q⁻¹
  have hs_base_pos : 0 < (1 / 4 : ℝ) + (2 : ℝ) ^ (-q) := by positivity
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hs_base_pos _
  have hs_rpow : s ^ q = (1 / 4 : ℝ) + (2 : ℝ) ^ (-q) := Real.rpow_inv_rpow hs_base_pos.le hq0.ne'
  have hf_meas : Measurable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const q
  let ν₂ := twoPointMeasure (1 - s) (1 + s)
  have hv₂ : Var[id; ν₂] = s ^ 2 := by dsimp [ν₂]; rw [variance_id_twoPointMeasure]; ring
  have hm₂ : ∫ x : ℝ, x ∂ν₂ = 1 := by dsimp [ν₂]; rw [integral_id_twoPointMeasure]; ring
  have hI₂ : ∫ w : ℝ × ℝ, |w.1 - w.2| ^ q ∂(ν₂.prod ν₂) = 1 / 2 + (1 / 8 : ℝ) * (2 : ℝ) ^ q := by
    dsimp [ν₂]; rw [integral_abs_sub_rpow_twoPoint_symm hq0.ne' hs_pos.le,
      Real.mul_rpow (by norm_num) hs_pos.le, hs_rpow]
    have : (2 : ℝ) ^ q * (2 : ℝ) ^ (-q) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    linarith
  rcases giniLp_pair_twoPoint13 hq0 midThreePointMeasure (memLp_midThreePointMeasure id 2)
      (by rw [variance_id_midThreePointMeasure]; norm_num) integral_id_midThreePointMeasure
      (integrable_prod_midThreePointMeasure hf_meas)
      (integral_abs_sub_rpow_midThreePoint hq0.ne') with
    ⟨hprob₁, hreg₁, hdiag₁, hm₁_ne, hmarg₁, hval₁⟩
  rcases giniLp_pair_twoPoint13 hq0 ν₂ (memLp_twoPointMeasure id 2 (1 - s) (1 + s))
      (by rw [hv₂]; exact sq_pos_of_pos hs_pos) hm₂
      (integrable_prod_twoPointMeasure hf_meas (1 - s) (1 + s) (1 - s) (1 + s)) hI₂ with
    ⟨hprob₂, hreg₂, hdiag₂, hm₂_ne, hmarg₂, hval₂⟩
  have hmarg_eq :
      (fun i : Fin 2 ↦ giniLp q (((indepMeasure ![midThreePointMeasure, twoPointMeasure 1 3]).map
          (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm)) =
        fun i : Fin 2 ↦ giniLp q (((indepMeasure ![ν₂, twoPointMeasure 1 3]).map
          (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm) :=
    funext fun i ↦ (hmarg₁ i).trans (hmarg₂ i).symm
  have heq₁ := @hG (indepMeasure ![midThreePointMeasure, twoPointMeasure 1 3])
    hprob₁ hreg₁ hdiag₁ hm₁_ne
  have heq₂ := @hG (indepMeasure ![ν₂, twoPointMeasure 1 3]) hprob₂ hreg₂ hdiag₂ hm₂_ne
  rw [hmarg_eq] at heq₁
  have hg_eq : giniLp q (indepMeasure ![midThreePointMeasure, twoPointMeasure 1 3]) =
      giniLp q (indepMeasure ![ν₂, twoPointMeasure 1 3]) := heq₁.trans heq₂.symm
  rw [hval₁, hval₂, variance_id_midThreePointMeasure, hv₂] at hg_eq
  let I₁ : ℝ := 1 / 2 + (1 / 8 : ℝ) * (2 : ℝ) ^ q
  let I₀ : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ q
  let w₁ : ℝ := (2 : ℝ) ^ (q / 2)
  let w₂ : ℝ := ((1 / 4 : ℝ) + (2 : ℝ) ^ (-q))⁻¹
  have hw₁ : (Real.sqrt (1 / 2 : ℝ))⁻¹ ^ q = w₁ := by
    rw [show (Real.sqrt (1 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (1 / 2 : ℝ) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv, Real.sqrt_eq_rpow],
      ← Real.rpow_mul (by norm_num), show (1 / 2 : ℝ) * q = q / 2 by ring]
  have hw₂ : (Real.sqrt (s ^ 2))⁻¹ ^ q = w₂ := by
    rw [Real.sqrt_sq hs_pos.le, Real.inv_rpow hs_pos.le, hs_rpow]
  rw [hw₁, hw₂, rpow_inv_eq_rpow_inv_iff (by dsimp [w₁, I₁, I₀]; positivity)
      (by dsimp [w₂, I₁, I₀]; positivity) hq0,
    div_eq_div_iff (by dsimp [w₁]; positivity) (by dsimp [w₂]; positivity)] at hg_eq
  have hfac : 2 * (w₁ - w₂) * (I₁ * (2 : ℝ) ^ q - I₀) = 0 := by dsimp only [I₁, I₀] at *; linarith
  have hdiff : I₁ * (2 : ℝ) ^ q - I₀ ≠ 0 := by
    rw [show I₁ * (2 : ℝ) ^ q - I₀ = (1 / 8 : ℝ) * (2 : ℝ) ^ q * (2 : ℝ) ^ q by
      dsimp [I₁, I₀]; ring]; positivity
  rcases mul_eq_zero.mp hfac with h12 | h0
  · have hprod : w₁ * ((1 / 4 : ℝ) + (2 : ℝ) ^ (-q)) = 1 := by
      rw [show w₁ = w₂ by linarith]; exact inv_mul_cancel₀ hs_base_pos.ne'
    have hw₁_sq_inv : w₁ ^ 2 * (2 : ℝ) ^ (-q) = 1 := by
      have : w₁ ^ 2 = (2 : ℝ) ^ q := by dsimp [w₁]; rw [sq, ← Real.rpow_add (by norm_num)]; ring_nf
      rw [this, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hquad : (w₁ - 2) ^ 2 = 0 := by
      have hmul := congrArg (· * (4 * w₁)) hprod; nlinarith
    have hpow : (2 : ℝ) ^ (q / 2) = (2 : ℝ) ^ (1 : ℝ) := by
      simpa [w₁] using sub_eq_zero.mp (sq_eq_zero_iff.mp hquad)
    exact hne (by linarith [(Real.strictMono_rpow_of_base_gt_one (by norm_num)).injective hpow])
  · exact hdiff h0

private lemma indepMeasure_fin2_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    indepMeasure (fun _ : Fin 2 ↦ ν) =
      (ν.prod ν).map (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
  rw [indepMeasure_def]
  have hcomp : (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) =
      WithLp.toLp 2 ∘ fun p : ℝ × ℝ ↦ ![p.1, p.2] := rfl
  have hcont_pi : Continuous (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    hcont_pi.measurable]
  have hpi : Measure.pi (fun _ : Fin 2 ↦ ν) =
      Measure.map (fun p : ℝ × ℝ ↦ ![p.1, p.2]) (ν.prod ν) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hcont_pi.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (fun p : ℝ × ℝ ↦ ![p.1, p.2]) ⁻¹' Set.univ.pi s = s 0 ×ˢ s 1 := by
      ext p
      simp [Fin.forall_fin_two]
    rw [hpre, Measure.prod_prod, Fin.prod_univ_two]
  rw [hpi]

private lemma integral_twoPoint13_fin2_pm_sum {q : ℝ} (hq0 : 0 < q) :
    let ν := twoPointMeasure 1 3
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := indepMeasure (fun _ : Fin 2 ↦ ν)
    ∫ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (|z.1 0 - z.2 0 + (z.1 1 - z.2 1)| ^ q +
        |z.1 0 - z.2 0 - (z.1 1 - z.2 1)| ^ q) ∂(μ.prod μ) =
      (2 : ℝ) ^ q + (1 / 4 : ℝ) * (4 : ℝ) ^ q := by
  intro ν μ
  let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have he_cont : Continuous e :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hμ_prod_eq : μ.prod μ = ((ν.prod ν).prod (ν.prod ν)).map (Prod.map e e) := by
    rw [show μ = (ν.prod ν).map e from indepMeasure_fin2_eq ν]
    exact Measure.map_prod_map (ν.prod ν) (ν.prod ν) he_cont.measurable he_cont.measurable
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      |z.1 0 - z.2 0 + (z.1 1 - z.2 1)| ^ q + |z.1 0 - z.2 0 - (z.1 1 - z.2 1)| ^ q) := by
    have hp (k : Fin 2) :
        Continuous (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 k - z.2 k) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd)
    exact ((continuous_abs.comp ((hp 0).add (hp 1))).measurable.pow_const q).add
      ((continuous_abs.comp ((hp 0).sub (hp 1))).measurable.pow_const q)
  rw [hμ_prod_eq, integral_map (he_cont.prodMap he_cont).aemeasurable
    hf_meas.aestronglyMeasurable]
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w ↦
    |(w.1.1 - w.2.1) + (w.1.2 - w.2.2)| ^ q + |(w.1.1 - w.2.1) - (w.1.2 - w.2.2)| ^ q
  have hg_meas : Measurable g :=
    ((continuous_abs.comp (by fun_prop)).measurable.pow_const q).add
      ((continuous_abs.comp (by fun_prop)).measurable.pow_const q)
  have hg_int : Integrable g ((ν.prod ν).prod (ν.prod ν)) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun _ ↦ integrable_prod_twoPointMeasure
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
  change ∫ w : (ℝ × ℝ) × (ℝ × ℝ), g w ∂((ν.prod ν).prod (ν.prod ν)) = _
  rw [integral_prod g hg_int]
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
  norm_num [Real.zero_rpow hq0.ne']
  ring

/-- For `1 ≤ q` with `q ≠ 2`, `giniLp q` is not scale invariant. Witness: `Fin 2` i.i.d.
product of `twoPointMeasure 1 3` under `A = [[1, 1], [1, -1]]`. -/
theorem giniLp_not_isScaleInvariant {q : ℝ} (hq : 1 ≤ q) (hne : q ≠ 2) :
    ¬ IsScaleInvariant (fun _ μ ↦ giniLp q μ) := by
  intro hscale
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let ν := twoPointMeasure 1 3
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := indepMeasure (fun _ : Fin 2 ↦ ν)
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  have hmem : ∀ i : Fin 2, MemLp id 2 ((fun _ : Fin 2 ↦ ν) i) := fun _ ↦
    memLp_twoPointMeasure id 2 1 3
  have hvar : ∀ i : Fin 2, 0 < Var[id; (fun _ : Fin 2 ↦ ν) i] := fun _ ↦ by
    dsimp only [ν]
    rw [variance_id_twoPointMeasure]
    norm_num
  have hreg : IsRegular μ := isRegular_indepMeasure hmem hvar
    ⟨0, by dsimp only [ν]; rw [integral_id_twoPointMeasure]; norm_num⟩
  have hAdet : A.det = -2 := by
    simp [Matrix.det_fin_two, A]
    norm_num
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; norm_num)
  have heq := hscale 2 μ hreg A hAunit
  dsimp only at heq
  have hg₁ : giniLp q μ = (1 / 4 : ℝ) ^ q⁻¹ := by
    have hf_meas : Measurable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q) :=
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const q
    have hint (i : Fin 2) :
        Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q)
          (((fun _ : Fin 2 ↦ ν) i).prod ((fun _ : Fin 2 ↦ ν) i)) :=
      integrable_prod_twoPointMeasure hf_meas 1 3 1 3
    rw [giniLp_indepMeasure q hmem hvar hint]
    dsimp only [ν]
    simp only [Fin.sum_univ_two, variance_id_twoPointMeasure, integral_id_twoPointMeasure]
    norm_num [integral_abs_sub_rpow_twoPoint_1_3 hq0.ne']
    have h2 : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
    congr 1
    field_simp [h2]
    norm_num
  have hcov_μ : TauCeti.covMatrix μ = 1 := by
    rw [covMatrix_indepMeasure hmem]
    ext i j
    dsimp only [ν]
    fin_cases i <;> fin_cases j <;> simp [variance_id_twoPointMeasure] <;> norm_num
  have hcov_map :
      TauCeti.covMatrix (μ.map A.toEuclideanLin) = Matrix.diagonal (fun _ : Fin 2 ↦ 2) := by
    rw [covMatrix_map_linear hreg.memLp A, hcov_μ, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hW_map : Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map A.toEuclideanLin)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (Real.sqrt 2)⁻¹) := by
    rw [hcov_map, zcaCorrWhiten_diagonal (fun _ ↦ by norm_num)]
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hcq_ne : c ^ q ≠ 0 := (Real.rpow_pos_of_pos hc q).ne'
  have hW_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map A.toEuclideanLin))).toEuclideanLin v i =
        c * v i := by
    rw [hW_map]
    change (Matrix.toLpLin 2 2 (Matrix.diagonal fun _ : Fin 2 ↦ c) v).ofLp i = c * v i
    simp [Matrix.toLpLin_apply]
  have hmean_map : meanVec (μ.map A.toEuclideanLin) = WithLp.toLp 2 ![4, 0] := by
    rw [meanVec_map_linear hreg.integrable A]
    have hm0 : meanVec μ 0 = 2 := by
      rw [meanVec_indepMeasure (fun k ↦ (hmem k).integrable one_le_two)]
      dsimp only [ν]; rw [integral_id_twoPointMeasure]; norm_num
    have hm1 : meanVec μ 1 = 2 := by
      rw [meanVec_indepMeasure (fun k ↦ (hmem k).integrable one_le_two)]
      dsimp only [ν]; rw [integral_id_twoPointMeasure]; norm_num
    ext i
    change (Matrix.toLpLin 2 2 A (meanVec μ)).ofLp i = _
    fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A, hm0, hm1]
    norm_num
  have hmean_sum :
      ∑ i : Fin 2,
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map A.toEuclideanLin))).toEuclideanLin
          (meanVec (μ.map A.toEuclideanLin)) i| ^ q = c ^ q * (4 : ℝ) ^ q := by
    rw [Fin.sum_univ_two, hW_apply, hW_apply, hmean_map]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, abs_zero,
      Real.zero_rpow hq0.ne', add_zero]
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (by norm_num),
      show |(4 : ℝ)| = 4 by norm_num]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hprod_map : (μ.map A.toEuclideanLin).prod (μ.map A.toEuclideanLin) =
      (μ.prod μ).map (Prod.map L L) :=
    Measure.map_prod_map μ μ L.continuous.measurable L.continuous.measurable
  have hg₂ : giniLp q (μ.map A.toEuclideanLin) = ((1 + 4 * (2 : ℝ) ^ (-q)) / 8) ^ q⁻¹ := by
    have hmeas_int := aestronglyMeasurable_sum_abs_whiten_sub
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map A.toEuclideanLin))) q
      (Measure.map (Prod.map L L) (μ.prod μ))
    rw [giniLp_def, hmean_sum, hprod_map,
      integral_map (L.continuous.prodMap L.continuous).aemeasurable hmeas_int]
    have hintegrand (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
        ∑ i : Fin 2,
          |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map A.toEuclideanLin))).toEuclideanLin
            (L z.1 - L z.2) i| ^ q =
          c ^ q * (|z.1 0 - z.2 0 + (z.1 1 - z.2 1)| ^ q +
            |z.1 0 - z.2 0 - (z.1 1 - z.2 1)| ^ q) := by
      rw [Fin.sum_univ_two, hW_apply, hW_apply]
      have h0 : (L z.1 - L z.2) 0 = (z.1 0 - z.2 0) + (z.1 1 - z.2 1) := by
        change (Matrix.toLpLin 2 2 A z.1).ofLp 0 - (Matrix.toLpLin 2 2 A z.2).ofLp 0 = _
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A]
        ring
      have h1 : (L z.1 - L z.2) 1 = (z.1 0 - z.2 0) - (z.1 1 - z.2 1) := by
        change (Matrix.toLpLin 2 2 A z.1).ofLp 1 - (Matrix.toLpLin 2 2 A z.2).ofLp 1 = _
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A]
        ring
      rw [h0, h1, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _),
        abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _), mul_add]
    have hint_rw :
        ∫ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ∑ i : Fin 2,
            |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map A.toEuclideanLin))).toEuclideanLin
              ((Prod.map (⇑L) (⇑L) x).1 - (Prod.map (⇑L) (⇑L) x).2) i| ^ q ∂(μ.prod μ) =
          c ^ q * ∫ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            (|z.1 0 - z.2 0 + (z.1 1 - z.2 1)| ^ q +
              |z.1 0 - z.2 0 - (z.1 1 - z.2 1)| ^ q) ∂(μ.prod μ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      exact hintegrand z
    rw [hint_rw, integral_twoPoint13_fin2_pm_sum hq0]
    congr 1
    have h2 : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
    have h4 : (4 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ q := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    have hneg : (2 : ℝ) ^ (-q) = ((2 : ℝ) ^ q)⁻¹ := Real.rpow_neg (by norm_num) q
    rw [h4, hneg]
    field_simp [hcq_ne, h2]
    ring
  rw [hg₁, hg₂, rpow_inv_eq_rpow_inv_iff (by positivity) (by norm_num) hq0] at heq
  have h2 : (2 : ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  have h2val : (2 : ℝ) ^ (-q) = 1 / 4 := by linarith
  have h2neg : (2 : ℝ) ^ (-q) = (2 : ℝ) ^ (-2 : ℝ) := h2val.trans h2.symm
  have hinj := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective h2neg
  exact hne (by linarith)

/-! ### 4. Diagonal Scale Stability and Cloning -/

/-- `giniLp` is invariant under positive diagonal rescaling (`X ↦ diag(v) X` with `v_i > 0`). -/
theorem giniLp_map_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    giniLp q (μ.map (Matrix.diagonal v).toEuclideanLin) = giniLp q μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.diagonal v).toEuclideanLin.toContinuousLinearMap
  have hmean :
      (Matrix.zcaCorrWhiten
        (TauCeti.covMatrix (μ.map (Matrix.diagonal v).toEuclideanLin))).toEuclideanLin
          (meanVec (μ.map (Matrix.diagonal v).toEuclideanLin)) =
        (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (meanVec μ) := by
    rw [meanVec_map_linear hμ.integrable (Matrix.diagonal v)]
    exact zcaCorrWhiten_map_diagonal_apply hμ.memLp hμ.covPosDef hv (meanVec μ)
  have hprod_map : (μ.map (Matrix.diagonal v).toEuclideanLin).prod
      (μ.map (Matrix.diagonal v).toEuclideanLin) =
      (μ.prod μ).map (Prod.map L L) :=
    Measure.map_prod_map μ μ L.continuous.measurable L.continuous.measurable
  have hmeas_int := aestronglyMeasurable_sum_abs_whiten_sub
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (Matrix.diagonal v).toEuclideanLin))) q
    (Measure.map (Prod.map L L) (μ.prod μ))
  have hint_eq :
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ∑ i : ι, |(Matrix.zcaCorrWhiten
          (TauCeti.covMatrix (μ.map (Matrix.diagonal v).toEuclideanLin))).toEuclideanLin
            (z.1 - z.2) i| ^ q ∂((μ.map (Matrix.diagonal v).toEuclideanLin).prod
          (μ.map (Matrix.diagonal v).toEuclideanLin)) =
        ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
            (z.1 - z.2) i| ^ q ∂(μ.prod μ) := by
    rw [hprod_map, integral_map (L.continuous.prodMap L.continuous).aemeasurable hmeas_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : (Prod.map (⇑L) (⇑L) z).1 - (Prod.map (⇑L) (⇑L) z).2 =
        (Matrix.diagonal v).toEuclideanLin (z.1 - z.2) := by
      change (Matrix.diagonal v).toEuclideanLin z.1 - (Matrix.diagonal v).toEuclideanLin z.2 = _
      rw [← map_sub]
    rw [hsub, zcaCorrWhiten_map_diagonal_apply hμ.memLp hμ.covPosDef hv (z.1 - z.2)]
  rw [giniLp_def, giniLp_def, hmean, hint_eq]

/-- Covariance matrix of `cloneMeasure μ` is the `finSumFinEquiv.symm`-reindexed block diagonal
`fromBlocks (covMatrix μ) 0 0 (covMatrix μ)`. -/
theorem covMatrix_cloneMeasure_eq {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix (cloneMeasure μ) =
      (Matrix.fromBlocks (TauCeti.covMatrix μ) 0 0 (TauCeti.covMatrix μ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  let P : Matrix (Fin (n + n)) (Fin n ⊕ Fin n) ℝ :=
    Matrix.of fun i x ↦ if finSumFinEquiv.symm i = x then 1 else 0
  have hc : MemLp id 2 (indepCoupling μ μ) := memLp_indepCoupling hμ hμ
  rw [cloneMeasure_eq_map_permMatrix, covMatrix_map_linear hc P, covMatrix_indepCoupling hμ hμ]
  ext i j
  simp [P, Matrix.mul_apply]

/-- ZCA-cor whitening matrix of `cloneMeasure μ` is the `finSumFinEquiv.symm`-reindexed block
diagonal `fromBlocks (zcaCorrWhiten (covMatrix μ)) 0 0 (zcaCorrWhiten (covMatrix μ))`. -/
theorem zcaCorrWhiten_cloneMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) :
    Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ)) =
      (Matrix.fromBlocks (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)) 0 0
        (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [covMatrix_cloneMeasure_eq hμ.memLp,
    zcaCorrWhiten_submatrix_equiv (fromBlocks_zero_posDef_iff.mpr ⟨hμ.covPosDef, hμ.covPosDef⟩)
      finSumFinEquiv.symm,
    zcaCorrWhiten_fromBlocks_zero hμ.covPosDef hμ.covPosDef]

/-- Action of `Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))` on
`sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (x, y))`. -/
theorem zcaCorrWhiten_cloneMeasure_apply {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) (x y : EuclideanSpace ℝ (Fin n)) :
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))).toEuclideanLin
        (sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (x, y))) =
      sumFinEquiv n (sumProdEquiv (Fin n) (Fin n)
        ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin x,
         (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin y)) := by
  rw [zcaCorrWhiten_cloneMeasure hμ]
  let W := Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)
  ext j
  change (Matrix.toLpLin 2 2
    ((Matrix.fromBlocks W 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (x, y)))).ofLp j = _
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    sumFinEquiv_apply]
  rw [Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm fun b ↦
    Matrix.fromBlocks W 0 0 W (finSumFinEquiv.symm j) b *
      (sumProdEquiv (Fin n) (Fin n) (x, y)) b]
  rcases h : finSumFinEquiv.symm j with r | r <;>
    simp [Fintype.sum_sum_type, W, Matrix.mulVec, dotProduct]

private lemma sum_abs_rpow_sumFinEquiv {n : ℕ} (q : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin (n + n), |(sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (u, v))) i| ^ q =
      (∑ k : Fin n, |u k| ^ q) + (∑ k : Fin n, |v k| ^ q) := by
  simp only [sumFinEquiv_apply]
  rw [Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm fun b ↦
    |(sumProdEquiv (Fin n) (Fin n) (u, v)) b| ^ q, Fintype.sum_sum_type]
  simp

private lemma measurePreserving_prodSwapMiddle (α : Type*) [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving
      (fun w : (α × α) × (α × α) ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2)))
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  let τ : (α × α) × (α × α) → (α × α) × (α × α) :=
    fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))
  have hτ : Measurable τ := by fun_prop
  refine ⟨hτ, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hτ (hs.prod ht)]
  let f : α × α → ℝ≥0∞ := s.indicator 1
  let g : α × α → ℝ≥0∞ := t.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have hg : Measurable g := measurable_const.indicator ht
  have hind : (τ ⁻¹' (s ×ˢ t)).indicator 1 =
      fun w ↦ f (w.1.1, w.2.1) * g (w.1.2, w.2.2) := by
    ext w
    by_cases h1 : (w.1.1, w.2.1) ∈ s <;> by_cases h2 : (w.1.2, w.2.2) ∈ t <;>
      simp [τ, f, g, h1, h2]
  have hlhs : ((μ.prod μ).prod (μ.prod μ)) (τ ⁻¹' (s ×ˢ t)) =
      ∫⁻ w : (α × α) × (α × α), f (w.1.1, w.2.1) * g (w.1.2, w.2.2)
        ∂((μ.prod μ).prod (μ.prod μ)) := by
    rw [← lintegral_indicator_one ((hs.prod ht).preimage hτ), hind]
  rw [hlhs]
  have hfg : Measurable (fun w : (α × α) × (α × α) ↦ f (w.1.1, w.2.1) * g (w.1.2, w.2.2)) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hg.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have hinner (u : α × α) :
      ∫⁻ v : α × α, f (u.1, v.1) * g (u.2, v.2) ∂(μ.prod μ) =
        ∫⁻ x : α, ∫⁻ y : α, f (u.1, x) * g (u.2, y) ∂μ ∂μ :=
    lintegral_prod _ (hfg.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [lintegral_prod _ hfg.aemeasurable]
  simp_rw [hinner]
  have hstep1 (a b : α) :
      ∫⁻ x : α, (∫⁻ y : α, f (a, x) * g (b, y) ∂μ) ∂μ =
        (∫⁻ x : α, f (a, x) ∂μ) * ∫⁻ y : α, g (b, y) ∂μ := by
    have hin (x : α) :
        ∫⁻ y : α, f (a, x) * g (b, y) ∂μ = f (a, x) * ∫⁻ y : α, g (b, y) ∂μ :=
      lintegral_const_mul _ (hg.comp (measurable_const.prodMk measurable_id))
    simp_rw [hin]
    exact lintegral_mul_const _ (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [hstep1]
  rw [lintegral_prod_mul hf.lintegral_prod_right'.aemeasurable
      hg.lintegral_prod_right'.aemeasurable,
    ← lintegral_prod _ hf.aemeasurable, ← lintegral_prod _ hg.aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

private lemma integral_prod_add_eq_two_mul {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {g : α → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ w : α × α, (g w.1 + g w.2) ∂(P.prod P) = 2 * ∫ x : α, g x ∂P := by
  have hF : Measurable (fun x ↦ ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg_meas
  have hL1 : ∫⁻ w : α × α, ENNReal.ofReal (g w.1) ∂(P.prod P) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂P :=
    (MeasureTheory.measurePreserving_fst (μ := P) (ν := P)).lintegral_comp hF
  have hL2 : ∫⁻ w : α × α, ENNReal.ofReal (g w.2) ∂(P.prod P) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂P :=
    (MeasureTheory.measurePreserving_snd (μ := P) (ν := P)).lintegral_comp hF
  have hlin : ∫⁻ w : α × α, ENNReal.ofReal (g w.1 + g w.2) ∂(P.prod P) =
      2 * ∫⁻ x, ENNReal.ofReal (g x) ∂P := by
    have hadd : (fun w : α × α ↦ ENNReal.ofReal (g w.1 + g w.2)) =
        fun w : α × α ↦ ENNReal.ofReal (g w.1) + ENNReal.ofReal (g w.2) := by
      ext w; exact ENNReal.ofReal_add (hg_nn w.1) (hg_nn w.2)
    rw [hadd,
      lintegral_add_left (f := fun w : α × α ↦ ENNReal.ofReal (g w.1)) (hF.comp measurable_fst),
      hL1, hL2, two_mul]
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P.prod P)
    (f := fun w : α × α ↦ g w.1 + g w.2)
    (ae_of_all _ fun w : α × α ↦ add_nonneg (hg_nn w.1) (hg_nn w.2))
    ((hg_meas.comp measurable_fst).add (hg_meas.comp measurable_snd)).aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := g)
    (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable
  rw [h1, h2, hlin, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

/-- `giniLp q` satisfies the cloning property for every `q : ℝ`. -/
theorem giniLp_isCloning (q : ℝ) : IsCloning (fun _ μ ↦ giniLp q μ) := by
  intro n μ _ hμ
  dsimp only
  let e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + n)) :=
    (sumProdEquiv (Fin n) (Fin n)).trans (sumFinEquiv n)
  have he_apply (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      e p = sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) p) := rfl
  have hclone_map : cloneMeasure μ = (μ.prod μ).map e := by
    rw [cloneMeasure_def, indepCoupling_def,
      Measure.map_map (sumFinEquiv n).continuous.measurable
        (sumProdEquiv (Fin n) (Fin n)).continuous.measurable]
    rfl
  have hmean_clone : meanVec (cloneMeasure μ) = e (meanVec μ, meanVec μ) := by
    rw [cloneMeasure_def, meanVec_def,
      show (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ x) = id from rfl,
      integral_map (sumFinEquiv n).continuous.aemeasurable aestronglyMeasurable_id]
    have hc_int : Integrable id (indepCoupling μ μ) := (isRegular_indepCoupling hμ hμ).integrable
    have hcomm := (sumFinEquiv n).toContinuousLinearMap.integral_comp_comm hc_int
    change ∫ x, (sumFinEquiv n).toContinuousLinearMap (id x) ∂(indepCoupling μ μ) = _
    rw [hcomm]
    change sumFinEquiv n (meanVec (indepCoupling μ μ)) = _
    rw [meanVec_indepCoupling hμ.integrable hμ.integrable]
    rfl
  have hmean_sum :
      ∑ i : Fin (n + n),
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))).toEuclideanLin
          (meanVec (cloneMeasure μ)) i| ^ q =
        2 * ∑ k : Fin n,
          |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (meanVec μ) k| ^ q := by
    rw [hmean_clone, he_apply, zcaCorrWhiten_cloneMeasure_apply hμ, sum_abs_rpow_sumFinEquiv]
    ring
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    ∑ k : Fin n, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (p.1 - p.2) k| ^ q
  have hg_nonneg (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : 0 ≤ g p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (p.1 - p.2) k|) :=
      continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ) k).comp
        (Matrix.zcaCorrWhiten
          (TauCeti.covMatrix μ)).toEuclideanLin.toContinuousLinearMap).continuous.comp
        (continuous_fst.sub continuous_snd))
    exact hcont.measurable.pow_const q
  have hprod_clone : (cloneMeasure μ).prod (cloneMeasure μ) =
      ((μ.prod μ).prod (μ.prod μ)).map (Prod.map e e) := by
    rw [hclone_map]
    exact Measure.map_prod_map (μ.prod μ) (μ.prod μ) e.continuous.measurable e.continuous.measurable
  have hmeas_clone_int := aestronglyMeasurable_sum_abs_whiten_sub
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))) q
    (Measure.map (Prod.map e e) ((μ.prod μ).prod (μ.prod μ)))
  have hint_clone :
      ∫ z : EuclideanSpace ℝ (Fin (n + n)) × EuclideanSpace ℝ (Fin (n + n)),
        ∑ i : Fin (n + n),
          |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))).toEuclideanLin
            (z.1 - z.2) i| ^ q ∂((cloneMeasure μ).prod (cloneMeasure μ)) =
        2 * ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), g p ∂(μ.prod μ) := by
    rw [hprod_clone, integral_map (e.continuous.prodMap e.continuous).aemeasurable hmeas_clone_int]
    have hpull :
        ∫ x : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          ∑ i : Fin (n + n),
            |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))).toEuclideanLin
              ((Prod.map (⇑e) (⇑e) x).1 - (Prod.map (⇑e) (⇑e) x).2) i| ^ q
            ∂((μ.prod μ).prod (μ.prod μ)) =
          ∫ w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
            (g (w.1.1, w.2.1) + g (w.1.2, w.2.2)) ∂((μ.prod μ).prod (μ.prod μ)) := by
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      change ∑ i : Fin (n + n),
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))).toEuclideanLin
          (e w.1 - e w.2) i| ^ q = _
      rw [← map_sub]
      change ∑ i : Fin (n + n),
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix (cloneMeasure μ))).toEuclideanLin
          (sumFinEquiv n (sumProdEquiv (Fin n) (Fin n) (w.1.1 - w.2.1, w.1.2 - w.2.2))) i| ^ q =
        _
      rw [zcaCorrWhiten_cloneMeasure_apply hμ, sum_abs_rpow_sumFinEquiv]
    rw [hpull]
    have hmp := measurePreserving_prodSwapMiddle (EuclideanSpace ℝ (Fin n)) μ
    have hswap :
        ∫ w, (g (w.1.1, w.2.1) + g (w.1.2, w.2.2)) ∂((μ.prod μ).prod (μ.prod μ)) =
          ∫ w, (g w.1 + g w.2) ∂((μ.prod μ).prod (μ.prod μ)) := by
      conv_rhs => rw [← hmp.map_eq]
      rw [integral_map (f := fun w ↦ g w.1 + g w.2) hmp.measurable.aemeasurable
        ((hg_meas.comp measurable_fst).add (hg_meas.comp measurable_snd)).aestronglyMeasurable]
    rw [hswap]
    exact integral_prod_add_eq_two_mul (μ.prod μ) hg_meas hg_nonneg
  rw [giniLp_def, giniLp_def, hmean_sum, hint_clone]
  congr 1
  have h_alg (a b : ℝ) : (2 * (2 * a))⁻¹ * (2 * b) = (2 * a)⁻¹ * b := by
    by_cases ha : a = 0
    · simp [ha]
    · field_simp [ha]
  exact h_alg _ _

/-! ### 5. Asymptotic Limit as `q → ∞` -/

private lemma tendsto_const_rpow_inv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ ↦ c ^ q⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun q : ℝ ↦ c ^ q⁻¹) atTop (𝓝 (c ^ (0 : ℝ))) :=
    tendsto_const_nhds.rpow tendsto_inv_atTop_zero (Or.inl hc.ne')
  simpa using h

private lemma tendsto_finset_sup' {ι α : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → α → ℝ) {l : Filter α} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ s.sup' hs (fun i ↦ f i x)) l (𝓝 (s.sup' hs L)) := by
  revert hf
  refine Finset.Nonempty.cons_induction (fun a ha ↦ ?_) (fun a s ha hs' ih hmem ↦ ?_) hs
  · simp only [Finset.sup'_singleton]
    exact ha a (Finset.mem_singleton_self a)
  · simp only [Finset.sup'_cons (H := hs')]
    change Tendsto (fun x ↦ max (f a x) (s.sup' hs' fun i ↦ f i x)) l (𝓝 (max (L a) (s.sup' hs' L)))
    exact (hmem a (Finset.mem_cons_self a s)).max
      (ih (fun i hi ↦ hmem i (Finset.mem_cons_of_mem hi)))

private lemma sup'_le_lp_norm {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {q : ℝ}
    (hq : 0 < q) :
    Finset.univ.sup' hne a ≤ (∑ i : ι, a i ^ q) ^ q⁻¹ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne a
  have hA_nn : 0 ≤ Finset.univ.sup' hne a := by
    rcases hne with ⟨j₀, _⟩
    exact le_trans (ha j₀) (Finset.le_sup' a (Finset.mem_univ j₀))
  have hterm : (Finset.univ.sup' hne a) ^ q ≤ ∑ i : ι, a i ^ q := by
    rw [hi₀]
    exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (ha i) _) (Finset.mem_univ i₀)
  calc Finset.univ.sup' hne a
    _ = ((Finset.univ.sup' hne a) ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv hA_nn hq.ne').symm
    _ ≤ (∑ i : ι, a i ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hterm (inv_nonneg.mpr hq.le)

private lemma lp_norm_le_card_mul_sup' {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {q : ℝ}
    (hq : 0 < q) :
    (∑ i : ι, a i ^ q) ^ q⁻¹ ≤ (Fintype.card ι : ℝ) ^ q⁻¹ * Finset.univ.sup' hne a := by
  have hA_nn : 0 ≤ Finset.univ.sup' hne a := by
    rcases hne with ⟨j₀, _⟩
    exact le_trans (ha j₀) (Finset.le_sup' a (Finset.mem_univ j₀))
  have hsum : ∑ i : ι, a i ^ q ≤ (Fintype.card ι : ℝ) * (Finset.univ.sup' hne a) ^ q := by
    calc ∑ i : ι, a i ^ q
      _ ≤ ∑ _ : ι, (Finset.univ.sup' hne a) ^ q :=
          Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (ha i) (Finset.le_sup' a (Finset.mem_univ i)) hq.le
      _ = (Fintype.card ι : ℝ) * (Finset.univ.sup' hne a) ^ q := by simp
  calc (∑ i : ι, a i ^ q) ^ q⁻¹
    _ ≤ ((Fintype.card ι : ℝ) * (Finset.univ.sup' hne a) ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _) hsum
          (inv_nonneg.mpr hq.le)
    _ = (Fintype.card ι : ℝ) ^ q⁻¹ * ((Finset.univ.sup' hne a) ^ q) ^ q⁻¹ :=
        Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hA_nn _)
    _ = (Fintype.card ι : ℝ) ^ q⁻¹ * Finset.univ.sup' hne a := by
        rw [Real.rpow_rpow_inv hA_nn hq.ne']

/-- For any finite vector `u : ι → ℝ` on a nonempty finite index type,
`(∑ i, |u i| ^ q) ^ q⁻¹ → max_i |u i|` as `q → ∞`. -/
theorem tendsto_lp_norm_atTop {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    (u : ι → ℝ) :
    Tendsto (fun q : ℝ ↦ (∑ i : ι, |u i| ^ q) ^ q⁻¹) atTop
      (𝓝 (Finset.univ.sup' hne fun i ↦ |u i|)) := by
  let M : ℝ := Finset.univ.sup' hne fun i ↦ |u i|
  have hlower : ∀ᶠ q : ℝ in atTop, M ≤ (∑ i : ι, |u i| ^ q) ^ q⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact sup'_le_lp_norm hne (fun i ↦ abs_nonneg (u i)) hq
  have hupper : ∀ᶠ q : ℝ in atTop,
      (∑ i : ι, |u i| ^ q) ^ q⁻¹ ≤ (Fintype.card ι : ℝ) ^ q⁻¹ * M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact lp_norm_le_card_mul_sup' hne (fun i ↦ abs_nonneg (u i)) hq
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hne.card_pos
  have hlim_up : Tendsto (fun q : ℝ ↦ (Fintype.card ι : ℝ) ^ q⁻¹ * M) atTop (𝓝 M) := by
    simpa using (tendsto_const_rpow_inv_atTop hcard_pos).mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlower hupper

private lemma integrable_abs_sub_rpow_of_isBounded {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hbdd : Bornology.IsBounded ν.support) {q : ℝ} (hq : 0 < q) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q) (ν.prod ν) := by
  let D : ℝ := Metric.diam ν.support
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hae : ∀ᵐ z : ℝ × ℝ ∂(ν.prod ν), ‖|z.1 - z.2| ^ q‖ ≤ D ^ q := by
    have h1 : ∀ᵐ x : ℝ ∂ν, x ∈ ν.support := Measure.support_mem_ae
    have hprod_ae : ∀ᵐ z : ℝ × ℝ ∂(ν.prod ν), z.1 ∈ ν.support ∧ z.2 ∈ ν.support :=
      (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)
    filter_upwards [hprod_ae] with z ⟨hz1, hz2⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hdist : |z.1 - z.2| ≤ D := by
      simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd hz1 hz2
    exact Real.rpow_le_rpow (abs_nonneg _) hdist hq.le
  exact Integrable.of_bound (aestronglyMeasurable_abs_sub_rpow q _) (D ^ q) hae

/-- For any bounded-support probability measure `ν` on `ℝ`,
`(∫∫ |x - y| ^ q dν dν) ^ q⁻¹ → Metric.diam ν.support` as `q → ∞`. -/
theorem tendsto_prod_abs_sub_rpow_atTop {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hbdd : Bornology.IsBounded ν.support) :
    Tendsto (fun q : ℝ ↦ (∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν)) ^ q⁻¹) atTop
      (𝓝 (Metric.diam ν.support)) := by
  set D : ℝ := Metric.diam ν.support
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hupper : ∀ᶠ q : ℝ in atTop,
      (∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν)) ^ q⁻¹ ≤ D := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have h1 : ∀ᵐ x : ℝ ∂ν, x ∈ ν.support := Measure.support_mem_ae
    have hprod_ae : ∀ᵐ z : ℝ × ℝ ∂(ν.prod ν), |z.1 - z.2| ^ q ≤ D ^ q := by
      have hprod_supp : ∀ᵐ z : ℝ × ℝ ∂(ν.prod ν), z.1 ∈ ν.support ∧ z.2 ∈ ν.support :=
        (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)
      filter_upwards [hprod_supp] with z ⟨hz1, hz2⟩
      have hdist : |z.1 - z.2| ≤ D := by
        simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd hz1 hz2
      exact Real.rpow_le_rpow (abs_nonneg _) hdist hq.le
    have hint : ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν) ≤ D ^ q := by
      have hle := integral_mono_ae (integrable_abs_sub_rpow_of_isBounded hbdd hq)
        (integrable_const (D ^ q)) hprod_ae
      simpa [probReal_univ] using hle
    calc (∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν)) ^ q⁻¹
      _ ≤ (D ^ q) ^ q⁻¹ :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint
            (inv_nonneg.mpr hq.le)
      _ = D := Real.rpow_rpow_inv hD hq.ne'
  rcases eq_or_lt_of_le hD with hD0 | hDpos
  · have hev : ∀ᶠ q : ℝ in atTop,
        (∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν)) ^ q⁻¹ = 0 := by
      filter_upwards [hupper] with q hq
      exact le_antisymm (hq.trans hD0.symm.le)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    rw [← hD0]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · refine Metric.tendsto_nhds.mpr fun r hr_pos ↦ ?_
    let ε : ℝ := min (D / 2) (r / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hDpos) (half_pos hr_pos)
    have hε_lt_D : ε < D := (min_le_left _ _).trans_lt (half_lt_self hDpos)
    have hε_lt_r : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
    have hxy : ∃ x₀ ∈ ν.support, ∃ y₀ ∈ ν.support, D - ε / 2 < |x₀ - y₀| := by
      by_contra h
      push Not at h
      have hle : D ≤ D - ε / 2 :=
        Metric.diam_le_of_forall_dist_le_of_nonempty
          (Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν))
          fun x hx y hy ↦ by simpa [Real.dist_eq] using h x hx y hy
      linarith
    rcases hxy with ⟨x₀, hx₀, y₀, hy₀, hxy_dist⟩
    let U : Set ℝ := Metric.ball x₀ (ε / 4)
    let V : Set ℝ := Metric.ball y₀ (ε / 4)
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hV_open : IsOpen V := Metric.isOpen_ball
    have hU_pos : 0 < ν U :=
      Measure.mem_support_iff_forall x₀ |>.mp hx₀ U (Metric.ball_mem_nhds x₀ (by positivity))
    have hV_pos : 0 < ν V :=
      Measure.mem_support_iff_forall y₀ |>.mp hy₀ V (Metric.ball_mem_nhds y₀ (by positivity))
    let δ : ℝ := (ν U).toReal * (ν V).toReal
    have hδ_pos : 0 < δ := mul_pos (ENNReal.toReal_pos hU_pos.ne' (measure_ne_top ν U))
      (ENNReal.toReal_pos hV_pos.ne' (measure_ne_top ν V))
    have hlim_δ : Tendsto (fun q : ℝ ↦ δ ^ q⁻¹ * (D - ε)) atTop (𝓝 (D - ε)) := by
      simpa using (tendsto_const_rpow_inv_atTop hδ_pos).mul_const (D - ε)
    have hlower : ∀ᶠ q : ℝ in atTop,
        δ ^ q⁻¹ * (D - ε) ≤ (∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν)) ^ q⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have hUV_meas : MeasurableSet (U ×ˢ V) := hU_open.measurableSet.prod hV_open.measurableSet
      have hmono : (U ×ˢ V).indicator (fun _ ↦ (D - ε) ^ q) ≤
          fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ q := by
        intro z
        by_cases hz : z ∈ U ×ˢ V
        · rw [Set.indicator_of_mem hz]
          have hzx : |z.1 - x₀| < ε / 4 := by
            simpa [U, Metric.mem_ball, Real.dist_eq] using hz.1
          have hzy : |z.2 - y₀| < ε / 4 := by
            simpa [V, Metric.mem_ball, Real.dist_eq] using hz.2
          have htri : D - ε ≤ |z.1 - z.2| := by
            have h1 : |x₀ - y₀| ≤ |x₀ - z.1| + |z.1 - z.2| + |z.2 - y₀| := by
              calc |x₀ - y₀| = |(x₀ - z.1) + (z.1 - z.2) + (z.2 - y₀)| := by ring_nf
                _ ≤ |(x₀ - z.1) + (z.1 - z.2)| + |z.2 - y₀| := abs_add_le _ _
                _ ≤ |x₀ - z.1| + |z.1 - z.2| + |z.2 - y₀| := by
                    linarith [abs_add_le (x₀ - z.1) (z.1 - z.2)]
            rw [abs_sub_comm x₀ z.1] at h1
            linarith
          exact Real.rpow_le_rpow (sub_nonneg.mpr hε_lt_D.le) htri hq.le
        · rw [Set.indicator_of_notMem hz]
          exact Real.rpow_nonneg (abs_nonneg _) _
      have hint_ind :
          ∫ z : ℝ × ℝ, (U ×ˢ V).indicator (fun _ ↦ (D - ε) ^ q) z ∂(ν.prod ν) =
            δ * (D - ε) ^ q := by
        rw [integral_indicator hUV_meas, setIntegral_const, smul_eq_mul]
        congr 1
        rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
      have hint_le : δ * (D - ε) ^ q ≤ ∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν) := by
        rw [← hint_ind]
        exact integral_mono ((integrable_const _).indicator hUV_meas)
          (integrable_abs_sub_rpow_of_isBounded hbdd hq) hmono
      calc δ ^ q⁻¹ * (D - ε)
        _ = δ ^ q⁻¹ * ((D - ε) ^ q) ^ q⁻¹ := by
            rw [Real.rpow_rpow_inv (sub_nonneg.mpr hε_lt_D.le) hq.ne']
        _ = (δ * (D - ε) ^ q) ^ q⁻¹ :=
            (Real.mul_rpow hδ_pos.le (Real.rpow_nonneg (sub_nonneg.mpr hε_lt_D.le) _)).symm
        _ ≤ (∫ z : ℝ × ℝ, |z.1 - z.2| ^ q ∂(ν.prod ν)) ^ q⁻¹ :=
            Real.rpow_le_rpow (mul_nonneg hδ_pos.le
              (Real.rpow_nonneg (sub_nonneg.mpr hε_lt_D.le) _)) hint_le (inv_nonneg.mpr hq.le)
    have hgt : ∀ᶠ q : ℝ in atTop, D - r < δ ^ q⁻¹ * (D - ε) :=
      hlim_δ.eventually (eventually_gt_nhds (by linarith : D - r < D - ε))
    filter_upwards [hupper, hlower, hgt] with q hqu hql hqgt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

private lemma isBounded_support_map_clm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} (hbdd : Bornology.IsBounded μ.support) (T : E →L[ℝ] ℝ) :
    Bornology.IsBounded (μ.map T).support := by
  have hsub : (μ.map T).support ⊆ closure (T '' μ.support) := by
    refine Measure.support_subset_of_isClosed isClosed_closure ?_
    rw [mem_ae_iff,
      Measure.map_apply T.continuous.measurable isClosed_closure.isOpen_compl.measurableSet]
    have hpre : T ⁻¹' (closure (T '' μ.support))ᶜ ⊆ μ.supportᶜ := by
      intro x hx hx_mem
      exact hx (subset_closure ⟨x, hx_mem, rfl⟩)
    exact measure_mono_null hpre Measure.measure_compl_support
  exact (T.lipschitzWith.isBounded_image hbdd).closure.subset hsub

/-- **Asymptotic limit of `giniLp q μ` as `q → ∞`**: for any regular probability measure `μ` on
`EuclideanSpace ℝ ι` with bounded support, `giniLp q μ` converges to
`(max_i diam (supp (μ.map (principalComponent μ i)))) / max_i |principalComponent μ i (meanVec μ)|`.
-/
theorem tendsto_giniLp_atTop {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : IsRegular μ) (hbdd : Bornology.IsBounded μ.support) :
    Tendsto (fun q : ℝ ↦ giniLp q μ) atTop
      (𝓝 ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hμ.nonempty) fun i ↦
          Metric.diam (μ.map (principalComponent μ i)).support) /
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hμ.nonempty) fun i ↦
          |principalComponent μ i (meanVec μ)|)) := by
  let hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.mpr hμ.nonempty
  let M : ℝ := Finset.univ.sup' hne fun i ↦ |principalComponent μ i (meanVec μ)|
  have hM_pos : 0 < M := by
    have hM_nonneg : 0 ≤ M := by
      rcases hne with ⟨i₀, _⟩
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i ↦ |principalComponent μ i (meanVec μ)|) (Finset.mem_univ i₀))
    refine lt_of_le_of_ne hM_nonneg (Ne.symm fun hM0 ↦ ?_)
    have hcoord0 : ∀ i : ι, principalComponent μ i (meanVec μ) = 0 := fun i ↦ by
      have hle : |principalComponent μ i (meanVec μ)| ≤ 0 :=
        hM0 ▸ Finset.le_sup' (fun j ↦ |principalComponent μ j (meanVec μ)|) (Finset.mem_univ i)
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    let W := Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)
    have hW0 : W.toEuclideanLin (meanVec μ) = 0 := by
      ext i
      exact hcoord0 i
    have hWunit : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp
      (hμ.covPosDef.zcaCorrWhiten_spec).1.isUnit_left
    have hinv : meanVec μ = 0 := by
      calc meanVec μ
        _ = (1 : Matrix ι ι ℝ).toEuclideanLin (meanVec μ) := by simp
        _ = (W⁻¹ * W).toEuclideanLin (meanVec μ) := by rw [Matrix.nonsing_inv_mul _ hWunit]
        _ = W⁻¹.toEuclideanLin (W.toEuclideanLin (meanVec μ)) := by
            rw [Matrix.toLpLin_mul_same]; rfl
        _ = 0 := by rw [hW0, map_zero]
    exact hμ.meanNeZero hinv
  have hdenom :
      Tendsto (fun q : ℝ ↦ (2 * ∑ i : ι, |principalComponent μ i (meanVec μ)| ^ q) ^ q⁻¹)
        atTop (𝓝 M) := by
    have hnorm := tendsto_lp_norm_atTop hne (fun i ↦ principalComponent μ i (meanVec μ))
    have hmul : Tendsto (fun q : ℝ ↦ (2 : ℝ) ^ q⁻¹ *
        (∑ i : ι, |principalComponent μ i (meanVec μ)| ^ q) ^ q⁻¹) atTop (𝓝 (1 * M)) :=
      (tendsto_const_rpow_inv_atTop (by norm_num)).mul hnorm
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q _
    exact (Real.mul_rpow (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  let ν : ι → Measure ℝ := fun i ↦ μ.map (principalComponent μ i)
  have hν_prob (i : ι) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (principalComponent μ i).continuous.aemeasurable).mpr
      inferInstance
  have hν_bdd (i : ι) : Bornology.IsBounded (ν i).support :=
    isBounded_support_map_clm hbdd (principalComponent μ i)
  let a : ι → ℝ → ℝ := fun i q ↦ (∫ w : ℝ × ℝ, |w.1 - w.2| ^ q ∂((ν i).prod (ν i))) ^ q⁻¹
  have ha_tendsto (i : ι) : Tendsto (a i) atTop (𝓝 (Metric.diam (ν i).support)) :=
    tendsto_prod_abs_sub_rpow_atTop (hν_bdd i)
  have ha_nonneg (i : ι) (q : ℝ) : 0 ≤ a i q :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  let Dmax : ℝ := Finset.univ.sup' hne fun i ↦ Metric.diam (ν i).support
  have hA_tendsto : Tendsto (fun q : ℝ ↦ Finset.univ.sup' hne fun i ↦ a i q) atTop (𝓝 Dmax) :=
    tendsto_finset_sup' Finset.univ hne a (fun i _ ↦ ha_tendsto i)
  have hnum_int_eq (q : ℝ) (hq : 0 < q) :
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q
          ∂(μ.prod μ) =
        ∑ i : ι, (a i q) ^ q := by
    have hproj (i : ι) : (ν i).prod (ν i) =
        (μ.prod μ).map (Prod.map (principalComponent μ i) (principalComponent μ i)) :=
      Measure.map_prod_map μ μ (principalComponent μ i).continuous.measurable
        (principalComponent μ i).continuous.measurable
    have hmeas (i : ι) : Measurable (Prod.map (principalComponent μ i) (principalComponent μ i)) :=
      (principalComponent μ i).continuous.measurable.prodMap
        (principalComponent μ i).continuous.measurable
    have hterm_int (i : ι) :
        Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q)
          (μ.prod μ) := by
      have h0 : Integrable (fun w : ℝ × ℝ ↦ |w.1 - w.2| ^ q)
          ((μ.prod μ).map (Prod.map (principalComponent μ i) (principalComponent μ i))) := by
        rw [← hproj i]
        exact integrable_abs_sub_rpow_of_isBounded (hν_bdd i) hq
      have h1 := (integrable_map_measure (aestronglyMeasurable_abs_sub_rpow q _)
        (hmeas i).aemeasurable).mp h0
      refine h1.congr (ae_of_all _ fun z ↦ ?_)
      change |principalComponent μ i z.1 - principalComponent μ i z.2| ^ q =
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q
      rw [← map_sub, principalComponent_apply]
    rw [integral_finsetSum _ (fun i _ ↦ hterm_int i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hI_nonneg : 0 ≤ ∫ w : ℝ × ℝ, |w.1 - w.2| ^ q ∂((ν i).prod (ν i)) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hmap_int :
        ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q
            ∂(μ.prod μ) = ∫ w : ℝ × ℝ, |w.1 - w.2| ^ q ∂((ν i).prod (ν i)) := by
      rw [hproj i, integral_map (hmeas i).aemeasurable (aestronglyMeasurable_abs_sub_rpow q _)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q =
        |principalComponent μ i z.1 - principalComponent μ i z.2| ^ q
      rw [← map_sub, principalComponent_apply]
    rw [hmap_int]; exact (Real.rpow_inv_rpow hI_nonneg hq.ne').symm
  have hnum :
      Tendsto (fun q : ℝ ↦ (∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
          (z.1 - z.2) i| ^ q ∂(μ.prod μ)) ^ q⁻¹) atTop (𝓝 Dmax) := by
    have hlower : ∀ᶠ q : ℝ in atTop, Finset.univ.sup' hne (fun i ↦ a i q) ≤
        (∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ∑ i : ι,
          |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q
            ∂(μ.prod μ)) ^ q⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      rw [hnum_int_eq q hq]; exact sup'_le_lp_norm hne (fun i ↦ ha_nonneg i q) hq
    have hupper : ∀ᶠ q : ℝ in atTop, (∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
          (z.1 - z.2) i| ^ q ∂(μ.prod μ)) ^ q⁻¹ ≤
        (Fintype.card ι : ℝ) ^ q⁻¹ * Finset.univ.sup' hne (fun i ↦ a i q) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      rw [hnum_int_eq q hq]; exact lp_norm_le_card_mul_sup' hne (fun i ↦ ha_nonneg i q) hq
    have hlim_up : Tendsto (fun q : ℝ ↦
        (Fintype.card ι : ℝ) ^ q⁻¹ * Finset.univ.sup' hne (fun i ↦ a i q)) atTop (𝓝 Dmax) := by
      simpa using (tendsto_const_rpow_inv_atTop (Nat.cast_pos.mpr hne.card_pos)).mul hA_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA_tendsto hlim_up hlower hupper
  refine (hnum.div hdenom hM_pos.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q _
  have hB_nn : 0 ≤ ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q
        ∂(μ.prod μ) :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hA_nn : 0 ≤ 2 * ∑ i : ι, |principalComponent μ i (meanVec μ)| ^ q :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hmean_eq :
      (∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (meanVec μ) i| ^ q) =
        ∑ i : ι, |principalComponent μ i (meanVec μ)| ^ q := rfl
  rw [Pi.div_apply, giniLp_def, hmean_eq, ← Real.div_rpow hB_nn hA_nn, inv_mul_eq_div]

end Papers.arxiv_2411_19529
