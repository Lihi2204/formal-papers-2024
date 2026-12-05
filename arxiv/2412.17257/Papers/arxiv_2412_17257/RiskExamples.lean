module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Lin, Daniel Zhuoyu Long, Viet Anh
   Nguyen, Jin Qi, "Asymptotically Optimal Distributionally Robust Solutions through Forecasting
   and Operations Decentralization", arXiv:2412.17257, https://arxiv.org/abs/2412.17257.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17257.RiskMeasures
public import PaperLib.Probability.Decision.RiskMeasure

import PaperLib.Probability.Moments.Cantelli
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Quantile

/-!
# Table 1 Risk Measures and Standard Risk Coefficients (`arXiv:2412.17257`, Section 2)

This module formalizes the three concrete families of risk measures listed in Table 1 of Section 2
of `arXiv:2412.17257`—Conditional Value-at-Risk (`cvarRisk`), Value-at-Risk (`varRisk`), and
mean-semideviation (`meanSemideviationRisk`)—all under standard Lean axioms.

## Main declarations

* `cvarRisk`, `cvarRisk_eq_sInf_rockafellarUryasev`, `riskMeasureAssumption_cvarRisk`,
  `cvarRisk_ge_expectation`, `standardRiskCoeff_cvarRisk`: Conditional Value-at-Risk at level
  `β ∈ (0, 1)`, verifying Assumption 1, `ρ ≥ E`, and `α = √((1 - β) / β)`.
* `varRisk`, `varRisk_eq_sInf_prob`, `riskMeasureAssumption_varRisk`, `standardRiskCoeff_varRisk`,
  `varRisk_lt_expectation_witness`: Value-at-Risk at level `β ∈ (0, 1)`, verifying Assumption 1 and
  `α = √((1 - β) / β)`, together with a concrete witness showing `VaR` fails `ρ ≥ E`.
* `meanSemideviationRisk`, `riskMeasureAssumption_meanSemideviationRisk`,
  `meanSemideviationRisk_ge_expectation`, `standardRiskCoeff_meanSemideviation_le`,
  `standardRiskCoeff_meanSemideviation_two`, `standardRiskCoeff_meanSemideviation_one`,
  `standardRiskCoeff_meanSemideviation_lt_of_lt_two`,
  `standardRiskCoeff_meanSemideviation_one_one_ne_one`: mean-semideviation risk for `λ ∈ [0, 1]`
  and `β ∈ [1, 2]`, proving Assumption 1, `ρ ≥ E`, `α ≤ λ`, `α = λ` at `β = 2`, `α = λ / 2` at
  `β = 1`, and the strict gap `α < λ` throughout `β ∈ [1, 2)` when `0 < λ ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2412_17257

/-! ### Shared dimension-zero and two-point extremal helpers -/

private theorem standardRiskCoeff_eq_zero_of_zero (ρ : RiskFamily 0) :
    standardRiskCoeff ρ = 0 := by
  rw [standardRiskCoeff_def]
  have hempty : standardRiskCoeffSet ρ = ∅ := by
    ext r
    simp only [mem_standardRiskCoeffSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro P Z hP _ _ hmean hsq _
    have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    have hZconst : ∀ d : DemandVec 0, Z d = Z 0 := fun d ↦ by
      have hd : d = 0 := by ext i; exact Fin.elim0 i
      rw [hd]
    have hZ0 : Z 0 = 0 := by rw [← hmean]; simp [hZconst]
    have hsq0 : ∫ d, Z d ^ 2 ∂P = 0 := by simp [hZconst, hZ0]
    linarith
  rw [hempty, Real.sSup_empty]

private lemma eLpNorm_two_sub_toReal_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zseq : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (htend : Tendsto (fun k ↦ eLpNorm (fun ω ↦ Zseq k ω - Z ω) 2 P) atTop (nhds 0)) :
    Tendsto (fun k ↦ (eLpNorm (fun ω ↦ Zseq k ω - Z ω) 2 P).toReal) atTop (nhds 0) :=
  (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma integral_abs_sub_le_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, |X ω - Y ω| ∂P ≤ (eLpNorm (fun ω ↦ X ω - Y ω) 2 P).toReal := by
  have h := MemLp.integral_norm_le_mul_eLpNorm one_le_two (hX.sub hY)
  have hsub : X - Y = fun ω ↦ X ω - Y ω := rfl
  rw [hsub] at h
  simpa only [Real.norm_eq_abs, measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using h

private noncomputable def twoPointProb {Nd : ℕ} (hNd : 0 < Nd) (q : ℝ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : Measure (DemandVec Nd) :=
  let e₀ : DemandVec Nd := EuclideanSpace.single ⟨0, hNd⟩ (1 : ℝ)
  let b : ℝ := Real.sqrt ((1 - q) / q)
  let a : ℝ := -Real.sqrt (q / (1 - q))
  ProbabilityTheory.bernoulliMeasure (b • e₀) (a • e₀) ⟨q, hq.1.le, hq.2.le⟩

private def twoPointVar {Nd : ℕ} (hNd : 0 < Nd) (d : DemandVec Nd) : ℝ := d ⟨0, hNd⟩

private lemma twoPointProb_props {Nd : ℕ} (hNd : 0 < Nd) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let P := twoPointProb hNd q hq
    let Z := twoPointVar hNd
    let b := Real.sqrt ((1 - q) / q)
    let a := -Real.sqrt (q / (1 - q))
    IsFiniteSecondMomentProb P ∧ Measurable Z ∧ MemLp Z 2 P ∧
      (∫ d, Z d ∂P = 0) ∧ (∫ d, Z d ^ 2 ∂P = 1) ∧
      P.map Z = ProbabilityTheory.bernoulliMeasure b a ⟨q, hq.1.le, hq.2.le⟩ ∧ a < b := by
  intro P Z b a
  let i₀ : Fin Nd := ⟨0, hNd⟩
  let e₀ : DemandVec Nd := EuclideanSpace.single i₀ (1 : ℝ)
  let t : unitInterval := ⟨q, hq.1.le, hq.2.le⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hP : IsFiniteSecondMomentProb P :=
    isFiniteSecondMomentProb_bernoulliMeasure (b • e₀) (a • e₀) t
  have hZ : Measurable Z := (EuclideanSpace.proj i₀).continuous.measurable
  have hZLp : MemLp Z 2 P := hP.memLp_coord i₀
  have hZb : Z (b • e₀) = b := by simp [Z, twoPointVar, i₀, e₀]
  have hZa : Z (a • e₀) = a := by simp [Z, twoPointVar, i₀, e₀]
  have hmean : ∫ d, Z d ∂P = 0 := by
    change ∫ d, Z d ∂ProbabilityTheory.bernoulliMeasure (b • e₀) (a • e₀) t = 0
    rw [integral_bernoulliMeasure, hZb, hZa]
    simp only [smul_eq_mul, t, a, b, Real.sqrt_div h1q.le, Real.sqrt_div hq.1.le]
    have hs1 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq.1
    have hs2 : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
    field_simp [hs1.ne', hs2.ne']
    rw [Real.sq_sqrt hq.1.le, Real.sq_sqrt h1q.le]
    ring
  have hsq : ∫ d, Z d ^ 2 ∂P = 1 := by
    change ∫ d, Z d ^ 2 ∂ProbabilityTheory.bernoulliMeasure (b • e₀) (a • e₀) t = 1
    rw [integral_bernoulliMeasure (b • e₀) (a • e₀) t (fun d ↦ Z d ^ 2), hZb, hZa]
    simp only [smul_eq_mul, t, a, b, neg_sq,
      Real.sq_sqrt (div_nonneg h1q.le hq.1.le), Real.sq_sqrt (div_nonneg hq.1.le h1q.le)]
    field_simp [hq.1.ne', h1q.ne']
    ring
  have hmap : P.map Z = ProbabilityTheory.bernoulliMeasure b a t := by
    change (ProbabilityTheory.bernoulliMeasure (b • e₀) (a • e₀) t).map Z =
      ProbabilityTheory.bernoulliMeasure b a t
    rw [map_bernoulliMeasure, hZb, hZa]
  have hab : a < b :=
    (neg_neg_iff_pos.mpr (Real.sqrt_pos.mpr (div_pos hq.1 h1q))).trans
      (Real.sqrt_pos.mpr (div_pos h1q hq.1))
  exact ⟨hP, hZ, hZLp, hmean, hsq, hmap, hab⟩

private lemma quantile_bernoulliMeasure_of_lt {a b γ : ℝ} {t : unitInterval} (hab : a < b)
    (hγ0 : 1 - (t : ℝ) < γ) (hγ1 : γ < 1) :
    (ProbabilityTheory.bernoulliMeasure b a t).quantile γ = b := by
  have : IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure b a t) := inferInstance
  have hset : {x : ℝ | γ ≤ cdf (ProbabilityTheory.bernoulliMeasure b a t) x} = Set.Ici b := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_eq_real]
    by_cases hbx : b ≤ x
    · rw [bernoulliMeasure_real_apply_of_mem_of_mem t measurableSet_Iic hbx (hab.le.trans hbx)]
      exact iff_of_true hγ1.le hbx
    · have hcdf : (ProbabilityTheory.bernoulliMeasure b a t).real (Set.Iic x) ≤ 1 - (t : ℝ) := by
        by_cases hax : a ≤ x
        · rw [bernoulliMeasure_real_apply_of_notMem_of_mem t measurableSet_Iic hbx hax]
        · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem t measurableSet_Iic hbx hax]
          exact sub_nonneg.mpr t.2.2
      exact iff_of_false (not_le_of_gt (hcdf.trans_lt hγ0)) hbx
  rw [Measure.quantile_def, hset, csInf_Ici]

/-! ### Conditional Value-at-Risk (`cvarRisk`) -/

/-- Conditional Value-at-Risk `CVaR_β` at risk level `β ∈ (0, 1)` (quantile level `1 - β`),
defined via `ProbabilityTheory.rvExpectedShortfall`. -/
noncomputable def cvarRisk {Nd : ℕ} (β : ℝ) : RiskFamily Nd :=
  fun P ℓ ↦ ProbabilityTheory.rvExpectedShortfall P (1 - β) ℓ

/-- Definitional equality for `cvarRisk`. -/
theorem cvarRisk_def {Nd : ℕ} (β : ℝ) :
    cvarRisk (Nd := Nd) β = fun P ℓ ↦ ProbabilityTheory.rvExpectedShortfall P (1 - β) ℓ := rfl

/-- Pointwise evaluation of `cvarRisk`. -/
@[simp, grind =]
theorem cvarRisk_apply {Nd : ℕ} (β : ℝ) (P : Measure (DemandVec Nd)) (ℓ : DemandVec Nd → ℝ) :
    cvarRisk β P ℓ = ProbabilityTheory.rvExpectedShortfall P (1 - β) ℓ := rfl

/-- Rockafellar–Uryasev variational formula for `cvarRisk`: for `β ∈ (0, 1)` and `ℓ ∈ L²(P)`,
`cvarRisk β P ℓ = sInf { t + β⁻¹ * ∫ d, max (ℓ d - t) 0 ∂P | t ∈ ℝ }`. -/
theorem cvarRisk_eq_sInf_rockafellarUryasev {Nd : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {ℓ : DemandVec Nd → ℝ} (hℓ : Measurable ℓ) (hℓLp : MemLp ℓ 2 P) :
    cvarRisk β P ℓ =
      sInf { r : ℝ | ∃ t : ℝ, t + β⁻¹ * ∫ d, max (ℓ d - t) 0 ∂P = r } := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr this
  have hμ : Integrable id (P.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ.aemeasurable).mpr
      (hℓLp.integrable one_le_two)
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hleast := isLeast_range_rockafellarUryasevObj hμ h1β
  have hrange : Set.range (rockafellarUryasevObj (P.map ℓ) (1 - β)) =
      { r : ℝ | ∃ t : ℝ, t + β⁻¹ * ∫ d, max (ℓ d - t) 0 ∂P = r } := by
    ext r
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine exists_congr fun t ↦ ?_
    rw [rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hℓ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [cvarRisk_apply, rvExpectedShortfall_apply, ← hleast.csInf_eq, hrange]

/-- Expectation lower bound for `cvarRisk`: for `β ∈ (0, 1)` and `Z ∈ L²(P)`,
`∫ d, Z d ∂P ≤ cvarRisk β P Z`. -/
theorem cvarRisk_ge_expectation {Nd : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P) :
    ∫ d, Z d ∂P ≤ cvarRisk β P Z := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr this
  have hμ : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr
      (hZLp.integrable one_le_two)
  have h1β : 1 - β ∈ Set.Ico (0 : ℝ) 1 := ⟨(sub_pos.mpr hβ.2).le, sub_lt_self 1 hβ.1⟩
  have hid : ∫ d, Z d ∂P = ∫ x : ℝ, x ∂(P.map Z) :=
    (integral_map (f := fun x : ℝ ↦ x) hZ.aemeasurable aestronglyMeasurable_id).symm
  rw [hid, cvarRisk_apply, rvExpectedShortfall_apply]
  exact integral_le_expectedShortfall hμ h1β

private lemma cvarRisk_sub_le_inv_mul_integral_abs {Nd : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {A B : DemandVec Nd → ℝ} (hA : Measurable A) (hALp : MemLp A 2 P)
    (hB : Measurable B) (hBLp : MemLp B 2 P) :
    cvarRisk β P A - cvarRisk β P B ≤ β⁻¹ * ∫ d, |A d - B d| ∂P := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr this
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr ‹IsProbabilityMeasure P›
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hA_int : Integrable A P := hALp.integrable one_le_two
  have hB_int : Integrable B P := hBLp.integrable one_le_two
  have hA_id : Integrable id (P.map A) :=
    (integrable_map_measure aestronglyMeasurable_id hA.aemeasurable).mpr hA_int
  have hB_id : Integrable id (P.map B) :=
    (integrable_map_measure aestronglyMeasurable_id hB.aemeasurable).mpr hB_int
  set t := valueAtRisk (P.map B) (1 - β)
  have hA_le : cvarRisk β P A ≤ t + β⁻¹ * ∫ d, max (A d - t) 0 ∂P := by
    have hru := expectedShortfall_le_rockafellarUryasevObj hA_id h1β t
    rw [rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hA.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
    rw [cvarRisk_apply, rvExpectedShortfall_apply]; exact hru
  have hB_eq : cvarRisk β P B = t + β⁻¹ * ∫ d, max (B d - t) 0 ∂P := by
    have hru := rockafellarUryasevObj_valueAtRisk hB_id h1β
    rw [rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hB.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
    rw [cvarRisk_apply, rvExpectedShortfall_apply]; exact hru.symm
  have hcall : ∀ {Z : DemandVec Nd → ℝ}, Integrable Z P →
      Integrable (fun d ↦ max (Z d - t) 0) P :=
    fun hZ ↦ (hZ.sub (integrable_const t)).sup (integrable_zero _ _ _)
  have hpt : ∀ d, max (A d - t) 0 - max (B d - t) 0 ≤ |A d - B d| := fun d ↦
    (le_abs_self _).trans ((abs_max_sub_max_le_abs (A d - t) (B d - t) 0).trans_eq
      (by rw [sub_sub_sub_cancel_right]))
  have hint : (∫ d, max (A d - t) 0 ∂P) - ∫ d, max (B d - t) 0 ∂P ≤ ∫ d, |A d - B d| ∂P := by
    rw [← integral_sub (hcall hA_int) (hcall hB_int)]
    exact integral_mono ((hcall hA_int).sub (hcall hB_int)) (hA_int.sub hB_int).abs hpt
  linarith [mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hβ.1.le)]

/-- Assumption 1 holds for Conditional Value-at-Risk `cvarRisk β` whenever `β ∈ (0, 1)`. -/
theorem riskMeasureAssumption_cvarRisk {Nd : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    RiskMeasureAssumption (cvarRisk (Nd := Nd) β) := by
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hLaw : IsLawInvariantRisk (cvarRisk (Nd := Nd) β) := by
    rw [isLawInvariantRisk_def]
    intro P₁ P₂ _ _ ℓ₁ ℓ₂ _ _ _ _ hmap
    simp only [cvarRisk_apply, rvExpectedShortfall_apply, hmap]
  have hTrans : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsTranslationInvariantOnL2 P (cvarRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isTranslationInvariantOnL2_def]; intro Z _ hZLp t
    simpa only [cvarRisk_apply] using
      rvExpectedShortfall_add_const h1β (hZLp.integrable one_le_two) t
  have hPos : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsPosHomogeneousOnL2 P (cvarRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isPosHomogeneousOnL2_def]; intro Z _ hZLp lam hlam
    simpa only [cvarRisk_apply] using
      rvExpectedShortfall_const_mul_of_nonneg h1β (hZLp.integrable one_le_two) hlam
  have hMono : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsMonotonicOnL2 P (cvarRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isMonotonicOnL2_def]; intro Z Z' _ hZLp _ hZ'Lp hae
    simpa only [cvarRisk_apply] using
      rvExpectedShortfall_mono_ae h1β (hZLp.integrable one_le_two) (hZ'Lp.integrable one_le_two) hae
  have hClosed : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsL2Closed P (cvarRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isL2Closed_def]; intro t Zseq Z hZseq hZseqLp hZ hZLp hle htend
    have hbound (k : ℕ) : |cvarRisk β P (Zseq k) - cvarRisk β P Z| ≤
        β⁻¹ * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
      rw [abs_sub_le_iff]
      have hL2 := integral_abs_sub_le_eLpNorm_two (hZseqLp k) hZLp
      have hL2' : ∫ d, |Z d - Zseq k d| ∂P ≤ (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
        simpa only [abs_sub_comm] using hL2
      exact ⟨(cvarRisk_sub_le_inv_mul_integral_abs hβ hP (hZseq k) (hZseqLp k) hZ hZLp).trans
          (mul_le_mul_of_nonneg_left hL2 (inv_nonneg.mpr hβ.1.le)),
        (cvarRisk_sub_le_inv_mul_integral_abs hβ hP hZ hZLp (hZseq k) (hZseqLp k)).trans
          (mul_le_mul_of_nonneg_left hL2' (inv_nonneg.mpr hβ.1.le))⟩
    have htend_rhs : Tendsto
        (fun k ↦ β⁻¹ * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal) atTop (nhds 0) := by
      simpa only [mul_zero] using (eLpNorm_two_sub_toReal_tendsto htend).const_mul β⁻¹
    have htend_cvar : Tendsto (fun k ↦ cvarRisk β P (Zseq k)) atTop (nhds (cvarRisk β P Z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ by
        simpa only [Real.norm_eq_abs] using hbound k) htend_rhs
    exact le_of_tendsto htend_cvar (Eventually.of_forall hle)
  have hAlpha : 0 ≤ standardRiskCoeff (cvarRisk (Nd := Nd) β) := by
    by_cases hNd : Nd = 0
    · subst hNd; rw [standardRiskCoeff_eq_zero_of_zero]
    have hNd_pos : 0 < Nd := Nat.pos_of_ne_zero hNd
    obtain ⟨hP, hZ, hZLp, hmean, hsq, _, _⟩ := twoPointProb_props hNd_pos hβ
    have hbdd := bddAbove_standardRiskCoeffSet hLaw hTrans hPos hMono hClosed
    have hmem : cvarRisk β (twoPointProb hNd_pos β hβ) (twoPointVar hNd_pos) ∈
        standardRiskCoeffSet (cvarRisk (Nd := Nd) β) :=
      ⟨_, _, hP, hZ, hZLp, hmean, hsq, rfl⟩
    exact (hmean ▸ cvarRisk_ge_expectation hβ hP hZ hZLp).trans (le_csSup hbdd hmem)
  exact ⟨hLaw, hTrans, hPos, hMono, hClosed, hAlpha⟩

private lemma cvarRisk_le_sqrt_of_std {Nd : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P)
    (hmean : ∫ d, Z d ∂P = 0) (hsq : ∫ d, Z d ^ 2 ∂P = 1) :
    cvarRisk β P Z ≤ Real.sqrt ((1 - β) / β) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hs_pos : 0 < Real.sqrt (β * (1 - β)) := Real.sqrt_pos.mpr (mul_pos hβ.1 h1β)
  set s := Real.sqrt (β * (1 - β))
  set t := (1 - 2 * β) / (2 * s)
  have hs2 : s ^ 2 = β * (1 - β) := Real.sq_sqrt (mul_pos hβ.1 h1β).le
  have hru : cvarRisk β P Z ≤ t + β⁻¹ * ∫ d, max (Z d - t) 0 ∂P := by
    rw [cvarRisk_eq_sInf_rockafellarUryasev hβ hP hZ hZLp]
    refine csInf_le ⟨∫ d, Z d ∂P, ?_⟩ ⟨t, rfl⟩
    rintro _ ⟨u, rfl⟩
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹IsProbabilityMeasure P›
    have hμ : Integrable id (P.map Z) :=
      (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr
        (hZLp.integrable one_le_two)
    have hru_obj := expectedShortfall_le_rockafellarUryasevObj hμ ⟨h1β, sub_lt_self 1 hβ.1⟩ u
    rw [rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru_obj
    have hint := integral_le_expectedShortfall hμ ⟨h1β.le, sub_lt_self 1 hβ.1⟩
    rw [integral_map (f := fun x : ℝ ↦ x) hZ.aemeasurable aestronglyMeasurable_id] at hint
    exact hint.trans hru_obj
  have hZtLp : MemLp (fun d ↦ Z d - t) 2 P := by
    have hsub := hZLp.sub (memLp_const t)
    simpa only [Pi.sub_def] using hsub
  have hgal := gallego_posPart_integral_le hZtLp
  have hmean_sub : ∫ d, (Z d - t) ∂P = -t := by
    rw [integral_sub (hZLp.integrable one_le_two) (integrable_const t), integral_const,
      probReal_univ, one_smul, hmean]; ring
  have hvar_sub : variance (fun d ↦ Z d - t) P = 1 := by
    rw [variance_sub_const hZ.aestronglyMeasurable t,
      variance_of_integral_eq_zero hZ.aemeasurable hmean, hsq]
  rw [hmean_sub, hvar_sub] at hgal
  have hmax_comm : (fun d ↦ max (Z d - t) 0) = fun d ↦ max 0 (Z d - t) := by
    ext d; exact max_comm _ _
  rw [hmax_comm] at hru
  have hsqrt_id : Real.sqrt (1 + (-t) ^ 2) = 1 / (2 * s) := by
    have hsq_eq : 1 + (-t) ^ 2 = (1 / (2 * s)) ^ 2 := by
      dsimp only [t]; field_simp [hs_pos.ne']; nlinarith [hs2]
    rw [hsq_eq, Real.sqrt_sq (by positivity)]
  rw [hsqrt_id] at hgal
  have hcomb : t + β⁻¹ * ((1 / (2 * s) + -t) / 2) = Real.sqrt ((1 - β) / β) := by
    have hrhs : Real.sqrt ((1 - β) / β) = s / β := by
      rw [show (1 - β) / β = (β * (1 - β)) / β ^ 2 by field_simp [hβ.1.ne'],
        Real.sqrt_div (mul_pos hβ.1 h1β).le, Real.sqrt_sq hβ.1.le]
    rw [hrhs]; dsimp only [t]; field_simp [hβ.1.ne', hs_pos.ne']; nlinarith [hs2]
  linarith [mul_le_mul_of_nonneg_left hgal (inv_nonneg.mpr hβ.1.le)]

/-- Table 1 entry for Conditional Value-at-Risk: for `0 < Nd` and `β ∈ (0, 1)`,
`standardRiskCoeff (cvarRisk β) = Real.sqrt ((1 - β) / β)`. -/
theorem standardRiskCoeff_cvarRisk {Nd : ℕ} (hNd : 0 < Nd) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    standardRiskCoeff (cvarRisk (Nd := Nd) β) = Real.sqrt ((1 - β) / β) := by
  obtain ⟨hP, hZ, hZLp, hmean, hsq, hmap, ha_lt_b⟩ := twoPointProb_props hNd hβ
  have : IsProbabilityMeasure (twoPointProb hNd β hβ) := hP.isProbabilityMeasure
  have hcvar_att : cvarRisk β (twoPointProb hNd β hβ) (twoPointVar hNd) =
      Real.sqrt ((1 - β) / β) := by
    rw [cvarRisk_apply, rvExpectedShortfall_apply, expectedShortfall_apply, hmap, sub_sub_cancel]
    have hcongr : ∫ u in Set.Ioo (1 - β) 1,
        (ProbabilityTheory.bernoulliMeasure (Real.sqrt ((1 - β) / β))
          (-Real.sqrt (β / (1 - β))) ⟨β, hβ.1.le, hβ.2.le⟩).quantile u =
        ∫ u in Set.Ioo (1 - β) 1, Real.sqrt ((1 - β) / β) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        quantile_bernoulliMeasure_of_lt ha_lt_b hu.1 hu.2
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
      show 1 - (1 - β) = β by ring, ENNReal.toReal_ofReal hβ.1.le, smul_eq_mul,
      inv_mul_cancel_left₀ hβ.1.ne']
  have hmem : Real.sqrt ((1 - β) / β) ∈ standardRiskCoeffSet (cvarRisk (Nd := Nd) β) :=
    ⟨_, _, hP, hZ, hZLp, hmean, hsq, hcvar_att⟩
  have hbdd := (riskMeasureAssumption_cvarRisk (Nd := Nd) hβ).bddAbove_standardRiskCoeffSet
  rw [standardRiskCoeff_def]
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup hbdd hmem)
  rintro r ⟨P, Z, hP', hZ', hZ'Lp, hmean', hsq', rfl⟩
  exact cvarRisk_le_sqrt_of_std hβ hP' hZ' hZ'Lp hmean' hsq'

/-! ### Value-at-Risk (`varRisk`) -/

/-- Value-at-Risk `VaR_β` at risk level `β ∈ (0, 1)` (quantile level `1 - β`), defined via
`ProbabilityTheory.rvValueAtRisk`. -/
noncomputable def varRisk {Nd : ℕ} (β : ℝ) : RiskFamily Nd :=
  fun P ℓ ↦ ProbabilityTheory.rvValueAtRisk P (1 - β) ℓ

/-- Definitional equality for `varRisk`. -/
theorem varRisk_def {Nd : ℕ} (β : ℝ) :
    varRisk (Nd := Nd) β = fun P ℓ ↦ ProbabilityTheory.rvValueAtRisk P (1 - β) ℓ := rfl

/-- Pointwise evaluation of `varRisk`. -/
@[simp, grind =]
theorem varRisk_apply {Nd : ℕ} (β : ℝ) (P : Measure (DemandVec Nd)) (ℓ : DemandVec Nd → ℝ) :
    varRisk β P ℓ = ProbabilityTheory.rvValueAtRisk P (1 - β) ℓ := rfl

/-- Characterization of `varRisk` as `sInf { t : ℝ | 1 - β ≤ P.real {d | ℓ d ≤ t} }`. -/
theorem varRisk_eq_sInf_prob {Nd : ℕ} {β : ℝ} {P : Measure (DemandVec Nd)}
    [IsProbabilityMeasure P] {ℓ : DemandVec Nd → ℝ} (hℓ : Measurable ℓ) :
    varRisk β P ℓ = sInf { t : ℝ | 1 - β ≤ P.real {d | ℓ d ≤ t} } := by
  rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply, Measure.quantile_def]
  congr 1; ext t
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Measure.cdf_map P ℓ hℓ.aemeasurable t]; rfl

/-- Assumption 1 holds for Value-at-Risk `varRisk β` whenever `β ∈ (0, 1)`. -/
theorem riskMeasureAssumption_varRisk {Nd : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    RiskMeasureAssumption (varRisk (Nd := Nd) β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1β_lt : 1 - β < 1 := sub_lt_self 1 hβ.1
  have hLaw : IsLawInvariantRisk (varRisk (Nd := Nd) β) := by
    rw [isLawInvariantRisk_def]; intro P₁ P₂ _ _ ℓ₁ ℓ₂ _ _ _ _ hmap
    simp only [varRisk_apply, rvValueAtRisk_apply, hmap]
  have hTrans : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsTranslationInvariantOnL2 P (varRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isTranslationInvariantOnL2_def]; intro Z hZ _ t
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr this
    have hcomp : (fun d ↦ Z d + t) = (fun x ↦ t + 1 * x) ∘ Z := by ext d; simp [add_comm]
    rw [varRisk_apply, varRisk_apply, rvValueAtRisk_apply, rvValueAtRisk_apply,
      valueAtRisk_apply, valueAtRisk_apply, hcomp, ← Measure.map_map (by fun_prop) hZ,
      TauCeti.Probability.quantile_map_affine_pos zero_lt_one h1β h1β_lt, one_mul, add_comm]
  have hPos : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsPosHomogeneousOnL2 P (varRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isPosHomogeneousOnL2_def]; intro Z hZ _ lam hlam
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr this
    have hcomp : (fun d ↦ lam * Z d) = (fun x ↦ 0 + lam * x) ∘ Z := by ext d; simp
    rw [varRisk_apply, varRisk_apply, rvValueAtRisk_apply, rvValueAtRisk_apply,
      valueAtRisk_apply, valueAtRisk_apply, hcomp, ← Measure.map_map (by fun_prop) hZ,
      TauCeti.Probability.quantile_map_affine h1β h1β_lt]
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · simp
    · simp [hlam_pos]
  have hMono : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsMonotonicOnL2 P (varRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isMonotonicOnL2_def]; intro Z Z' hZ _ hZ' _ hae
    have hcdf : ∀ x : ℝ, cdf (P.map Z') x ≤ cdf (P.map Z) x := fun x ↦ by
      rw [Measure.cdf_map P Z' hZ'.aemeasurable x, Measure.cdf_map P Z hZ.aemeasurable x]
      exact ENNReal.toReal_mono (measure_ne_top P _)
        (measure_mono_ae (hae.mono fun d hd hx ↦ hd.trans hx))
    rw [varRisk_apply, varRisk_apply, rvValueAtRisk_apply, rvValueAtRisk_apply,
      valueAtRisk_apply, valueAtRisk_apply]
    exact (Measure.cdf_le_iff_quantile_le (P.map Z) (P.map Z')).mp hcdf (1 - β) h1β h1β_lt
  have hClosed : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsL2Closed P (varRisk β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isL2Closed_def]; intro t Zseq Z hZseq hZseqLp hZ hZLp hle htend
    rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.quantile_le_iff (P.map Z) h1β h1β_lt]
    have hseq_prob (k : ℕ) : 1 - β ≤ P.real {d | Zseq k d ≤ t} := by
      have hk := hle k
      rwa [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply,
        Measure.quantile_le_iff (P.map (Zseq k)) h1β h1β_lt,
        Measure.cdf_map P (Zseq k) (hZseq k).aemeasurable t] at hk
    have heps_bound : ∀ ε : ℝ, 0 < ε → 1 - β ≤ cdf (P.map Z) (t + ε) := by
      intro ε hε
      rw [Measure.cdf_map P Z hZ.aemeasurable (t + ε)]
      have hmarkov (k : ℕ) : ε * P.real {d | ε ≤ |Zseq k d - Z d|} ≤
          (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
        have hint : Integrable (fun d ↦ |Zseq k d - Z d|) P :=
          ((hZseqLp k).sub hZLp).integrable one_le_two |>.abs
        exact (mul_meas_ge_le_integral_of_nonneg (μ := P)
          (Eventually.of_forall fun d ↦ abs_nonneg (Zseq k d - Z d)) hint ε).trans
          (integral_abs_sub_le_eLpNorm_two (hZseqLp k) hZLp)
      have hprob_k (k : ℕ) : 1 - β ≤ P.real (Z ⁻¹' Set.Iic (t + ε)) +
          ε⁻¹ * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
        have hsub : {d | Zseq k d ≤ t} ⊆
            (Z ⁻¹' Set.Iic (t + ε)) ∪ {d | ε ≤ |Zseq k d - Z d|} := by
          intro d hd
          by_cases hzd : Z d ≤ t + ε
          · exact Or.inl hzd
          · refine Or.inr ?_
            have hlt : t + ε < Z d := not_le.mp hzd
            have hdiff : ε ≤ Z d - Zseq k d := by linarith [Set.mem_ofPred_eq.mp hd]
            exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
        have hmono := measureReal_mono hsub (measure_ne_top P _)
        have hunion := measureReal_union_le (μ := P) (Z ⁻¹' Set.Iic (t + ε))
          {d | ε ≤ |Zseq k d - Z d|}
        have hdiv : P.real {d | ε ≤ |Zseq k d - Z d|} ≤
            ε⁻¹ * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
          rw [inv_mul_eq_div, le_div_iff₀' hε]; exact hmarkov k
        linarith [hseq_prob k]
      have htend_rhs : Tendsto (fun k ↦ P.real (Z ⁻¹' Set.Iic (t + ε)) +
          ε⁻¹ * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal)
          atTop (nhds (P.real (Z ⁻¹' Set.Iic (t + ε)))) := by
        simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add ((eLpNorm_two_sub_toReal_tendsto htend).const_mul ε⁻¹)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hprob_k)
    have hrc : Tendsto (fun ε ↦ cdf (P.map Z) (t + ε)) (𝓝[>] 0) (𝓝 (cdf (P.map Z) t)) := by
      have hsub : Tendsto (fun ε : ℝ ↦ t + ε) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ici t] t) := by
        have ht : Tendsto (fun ε : ℝ ↦ t + ε) (𝓝[>] (0 : ℝ)) (𝓝 (t + 0)) :=
          ((tendsto_const_nhds (x := t)).add (tendsto_id (α := ℝ))).mono_left nhdsWithin_le_nhds
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa only [add_zero] using ht
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact Set.mem_Ici.mpr (by linarith)
      exact (cdf (P.map Z)).right_continuous t |>.tendsto.comp hsub
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hrc
      (eventually_nhdsWithin_of_forall fun ε hε ↦ heps_bound ε hε)
  have hAlpha : 0 ≤ standardRiskCoeff (varRisk (Nd := Nd) β) := by
    by_cases hNd : Nd = 0
    · subst hNd; rw [standardRiskCoeff_eq_zero_of_zero]
    have hNd_pos : 0 < Nd := Nat.pos_of_ne_zero hNd
    have hq_Ioo : (β + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    set q := (β + 1) / 2
    obtain ⟨hP, hZ, hZLp, hmean, hsq, hmap, ha_lt_b⟩ := twoPointProb_props hNd_pos hq_Ioo
    have : IsProbabilityMeasure (twoPointProb hNd_pos q hq_Ioo) := hP.isProbabilityMeasure
    have hvar_eq : varRisk β (twoPointProb hNd_pos q hq_Ioo) (twoPointVar hNd_pos) =
        Real.sqrt ((1 - q) / q) := by
      rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply, hmap]
      exact quantile_bernoulliMeasure_of_lt ha_lt_b (by dsimp [q]; linarith [hβ.2]) h1β_lt
    have hbdd := bddAbove_standardRiskCoeffSet hLaw hTrans hPos hMono hClosed
    exact (Real.sqrt_nonneg _).trans
      (le_csSup hbdd ⟨_, _, hP, hZ, hZLp, hmean, hsq, hvar_eq⟩)
  exact ⟨hLaw, hTrans, hPos, hMono, hClosed, hAlpha⟩

/-- Table 1 entry for Value-at-Risk: for `0 < Nd` and `β ∈ (0, 1)`,
`standardRiskCoeff (varRisk β) = Real.sqrt ((1 - β) / β)`. -/
theorem standardRiskCoeff_varRisk {Nd : ℕ} (hNd : 0 < Nd) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    standardRiskCoeff (varRisk (Nd := Nd) β) = Real.sqrt ((1 - β) / β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1β_lt : 1 - β < 1 := sub_lt_self 1 hβ.1
  have hbdd := (riskMeasureAssumption_varRisk (Nd := Nd) hβ).bddAbove_standardRiskCoeffSet
  have hmem_of_gt : ∀ q ∈ Set.Ioo β 1,
      Real.sqrt ((1 - q) / q) ∈ standardRiskCoeffSet (varRisk (Nd := Nd) β) := by
    intro q hq
    have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ.1.trans hq.1, hq.2⟩
    obtain ⟨hP, hZ, hZLp, hmean, hsq, hmap, ha_lt_b⟩ := twoPointProb_props hNd hq01
    have : IsProbabilityMeasure (twoPointProb hNd q hq01) := hP.isProbabilityMeasure
    have hvar_eq : varRisk β (twoPointProb hNd q hq01) (twoPointVar hNd) =
        Real.sqrt ((1 - q) / q) := by
      rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply, hmap]
      exact quantile_bernoulliMeasure_of_lt ha_lt_b (by linarith [hq.1]) h1β_lt
    exact ⟨_, _, hP, hZ, hZLp, hmean, hsq, hvar_eq⟩
  have hne : (standardRiskCoeffSet (varRisk (Nd := Nd) β)).Nonempty :=
    ⟨_, hmem_of_gt ((β + 1) / 2) ⟨by linarith [hβ.2], by linarith [hβ.2]⟩⟩
  rw [standardRiskCoeff_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro r ⟨P, Z, hP, hZ, hZLp, hmean, hsq, rfl⟩
    have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr this
    have hμ : Integrable id (P.map Z) :=
      (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr
        (hZLp.integrable one_le_two)
    have hle_cvar : varRisk β P Z ≤ cvarRisk β P Z := by
      rw [varRisk_apply, rvValueAtRisk_apply, cvarRisk_apply, rvExpectedShortfall_apply]
      exact valueAtRisk_le_expectedShortfall hμ ⟨h1β, h1β_lt⟩
    exact hle_cvar.trans (cvarRisk_le_sqrt_of_std hβ hP hZ hZLp hmean hsq)
  · have htend : Tendsto (fun q : ℝ ↦ Real.sqrt ((1 - q) / q))
        (𝓝[Set.Ioo β 1] β) (𝓝 (Real.sqrt ((1 - β) / β))) :=
      ((Real.continuous_sqrt.continuousAt).comp
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id hβ.1.ne')).tendsto.mono_left
        nhdsWithin_le_nhds
    have hne_filter : (𝓝[Set.Ioo β 1] β).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hβ.2.ne]; exact ⟨le_rfl, hβ.2.le⟩
    exact le_of_tendsto htend
      (eventually_nhdsWithin_of_forall fun q hq ↦ le_csSup hbdd (hmem_of_gt q hq))

/-- Concrete witness that `varRisk (1 / 2)` does not satisfy `ρ_P(Z) ≥ E_P[Z]`. -/
theorem varRisk_lt_expectation_witness {Nd : ℕ} (hNd : 0 < Nd) :
    ∃ (P : Measure (DemandVec Nd)) (Z : DemandVec Nd → ℝ),
      IsFiniteSecondMomentProb P ∧ Measurable Z ∧ MemLp Z 2 P ∧
        varRisk (Nd := Nd) (1 / 2) P Z < ∫ d, Z d ∂P := by
  let i₀ : Fin Nd := ⟨0, hNd⟩
  let e₀ : DemandVec Nd := EuclideanSpace.single i₀ (1 : ℝ)
  let t : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let P : Measure (DemandVec Nd) := ProbabilityTheory.bernoulliMeasure ((3 : ℝ) • e₀) 0 t
  let Z : DemandVec Nd → ℝ := fun d ↦ d i₀
  have hP := isFiniteSecondMomentProb_bernoulliMeasure ((3 : ℝ) • e₀) (0 : DemandVec Nd) t
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hZ : Measurable Z := (EuclideanSpace.proj i₀).continuous.measurable
  have hZLp : MemLp Z 2 P := hP.memLp_coord i₀
  have hZ3 : Z ((3 : ℝ) • e₀) = 3 := by simp [Z, e₀]
  have hZ0 : Z 0 = 0 := by simp [Z]
  have hmean : ∫ d, Z d ∂P = 1 := by
    rw [integral_bernoulliMeasure, hZ3, hZ0]; simp only [smul_eq_mul, t]; norm_num
  have hmap : P.map Z = ProbabilityTheory.bernoulliMeasure (3 : ℝ) 0 t := by
    rw [map_bernoulliMeasure, hZ3, hZ0]
  have hvar_le : varRisk (Nd := Nd) (1 / 2) P Z ≤ 0 := by
    rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply, hmap,
      Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real,
      bernoulliMeasure_real_apply_of_notMem_of_mem t measurableSet_Iic (by simp) (by simp)]
    simp only [t]; norm_num
  exact ⟨P, Z, hP, hZ, hZLp, hvar_le.trans_lt (by rw [hmean]; exact zero_lt_one)⟩

/-! ### Mean-semideviation risk (`meanSemideviationRisk`) -/

/-- Mean-semideviation risk measure
`E_P[ℓ] + λ * (E_P[(max (ℓ - E_P[ℓ]) 0) ^ β]) ^ (1 / β)` for `λ ∈ [0, 1]` and `β ∈ [1, 2]`. -/
noncomputable def meanSemideviationRisk {Nd : ℕ} (lam β : ℝ) : RiskFamily Nd :=
  fun P ℓ ↦ (∫ d, ℓ d ∂P) + lam * (∫ d, (max (ℓ d - ∫ d', ℓ d' ∂P) 0) ^ β ∂P) ^ (1 / β)

/-- Definitional equality for `meanSemideviationRisk`. -/
theorem meanSemideviationRisk_def {Nd : ℕ} (lam β : ℝ) :
    meanSemideviationRisk (Nd := Nd) lam β = fun P ℓ ↦
      (∫ d, ℓ d ∂P) + lam * (∫ d, (max (ℓ d - ∫ d', ℓ d' ∂P) 0) ^ β ∂P) ^ (1 / β) := rfl

/-- Pointwise evaluation of `meanSemideviationRisk`. -/
@[simp, grind =]
theorem meanSemideviationRisk_apply {Nd : ℕ} (lam β : ℝ) (P : Measure (DemandVec Nd))
    (ℓ : DemandVec Nd → ℝ) :
    meanSemideviationRisk lam β P ℓ =
      (∫ d, ℓ d ∂P) + lam * (∫ d, (max (ℓ d - ∫ d', ℓ d' ∂P) 0) ^ β ∂P) ^ (1 / β) := rfl

/-- Unconditional expectation lower bound for mean-semideviation: for `0 ≤ lam`,
`∫ d, Z d ∂P ≤ meanSemideviationRisk lam β P Z`. -/
theorem meanSemideviationRisk_ge_expectation {Nd : ℕ} {lam β : ℝ} (hlam : 0 ≤ lam)
    {P : Measure (DemandVec Nd)} {Z : DemandVec Nd → ℝ} :
    ∫ d, Z d ∂P ≤ meanSemideviationRisk lam β P Z := by
  rw [meanSemideviationRisk_apply]
  exact le_add_of_nonneg_right (mul_nonneg hlam
    (Real.rpow_nonneg (integral_nonneg fun d ↦ Real.rpow_nonneg (le_max_right _ _) β) _))

private lemma rpow_integral_eq_eLpNorm_toReal {Nd : ℕ} {P : Measure (DemandVec Nd)}
    {β : ℝ} (hβ : β ∈ Set.Icc (1 : ℝ) 2) {f : DemandVec Nd → ℝ}
    (hf_nn : ∀ d, 0 ≤ f d) (hfLp : MemLp f (ENNReal.ofReal β) P) :
    (∫ d, f d ^ β ∂P) ^ (1 / β) = (eLpNorm f (ENNReal.ofReal β) P).toReal := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ.1
  have hp0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ_pos).ne'
  have hpTop : ENNReal.ofReal β ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_real : (ENNReal.ofReal β).toReal = β := ENNReal.toReal_ofReal hβ_pos.le
  have hf_int : Integrable (fun d ↦ f d ^ β) P := by
    have hint := hfLp.integrable_norm_rpow hp0 hpTop
    rw [hp_real] at hint
    simpa only [Real.norm_of_nonneg (hf_nn _)] using hint
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hfLp.aestronglyMeasurable, hp_real]
  have hlin : ∫⁻ d, ‖f d‖ₑ ^ β ∂P = ENNReal.ofReal (∫ d, f d ^ β ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun d ↦ Real.rpow_nonneg (hf_nn d) β)]
    refine lintegral_congr fun d ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn d),
      ← ENNReal.ofReal_rpow_of_nonneg (hf_nn d) hβ_pos.le]
  have hint_nn : 0 ≤ ∫ d, f d ^ β ∂P := integral_nonneg fun d ↦ Real.rpow_nonneg (hf_nn d) β
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity : (0 : ℝ) ≤ 1 / β),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]

private lemma posPart_sub_mean_memLp {Nd : ℕ} {P : Measure (DemandVec Nd)}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Icc (1 : ℝ) 2)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P) :
    MemLp (fun d ↦ max (Z d - ∫ d', Z d' ∂P) 0) (ENNReal.ofReal β) P := by
  have h2 : MemLp (fun d ↦ max (Z d - ∫ d', Z d' ∂P) 0) 2 P := by
    refine MemLp.of_le_mul (hZLp.sub (memLp_const (∫ d', Z d' ∂P))) (c := 1)
      ((hZ.sub measurable_const).max measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun d ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  exact h2.mono_exponent (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hβ.2)

private lemma eLpNorm_posPart_sub_le {Nd : ℕ} {P : Measure (DemandVec Nd)}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Icc (1 : ℝ) 2)
    {A B : DemandVec Nd → ℝ} (hA : Measurable A) (hALp : MemLp A 2 P)
    (hB : Measurable B) (hBLp : MemLp B 2 P) (mA mB : ℝ) :
    (eLpNorm (fun d ↦ max (A d - mA) 0) (ENNReal.ofReal β) P).toReal -
        (eLpNorm (fun d ↦ max (B d - mB) 0) (ENNReal.ofReal β) P).toReal ≤
      (eLpNorm (fun d ↦ A d - B d) 2 P).toReal + |mA - mB| := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ.1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hβ.1
  have hp2 : ENNReal.ofReal β ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hβ.2
  have hp0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ_pos).ne'
  set p := ENNReal.ofReal β
  let gA : DemandVec Nd → ℝ := fun d ↦ max (A d - mA) 0
  let gB : DemandVec Nd → ℝ := fun d ↦ max (B d - mB) 0
  have hgA_meas : Measurable gA := (hA.sub measurable_const).max measurable_const
  have hgB_meas : Measurable gB := (hB.sub measurable_const).max measurable_const
  have hgB_lp2 : MemLp gB 2 P := by
    refine MemLp.of_le_mul (hBLp.sub (memLp_const mB)) (c := 1) hgB_meas.aestronglyMeasurable
      (Eventually.of_forall fun d ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgB_lp : MemLp gB p P := hgB_lp2.mono_exponent hp2
  have hdiff_lp2 : MemLp (fun d ↦ A d - B d) 2 P := hALp.sub hBLp
  have hpt : ∀ᵐ d ∂P, ‖gA d‖ ≤ ‖gB d + (|A d - B d| + |mA - mB|)‖ := by
    refine Eventually.of_forall fun d ↦ ?_
    have h1 : 0 ≤ gA d := le_max_right _ _
    have hdiff : gA d - gB d ≤ |A d - B d| + |mA - mB| := by
      have hmax := abs_max_sub_max_le_abs (A d - mA) (B d - mB) 0
      have htri : |(A d - mA) - (B d - mB)| ≤ |A d - B d| + |mA - mB| := by
        rw [show (A d - mA) - (B d - mB) = (A d - B d) - (mA - mB) by ring]
        exact abs_sub _ _
      exact (le_abs_self _).trans (hmax.trans htri)
    have h2 : gA d ≤ gB d + (|A d - B d| + |mA - mB|) := by linarith
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]; exact h2
  have hstep1 : eLpNorm gA p P ≤
      eLpNorm gB p P + (eLpNorm (fun d ↦ |A d - B d|) p P + ENNReal.ofReal |mA - mB|) := by
    refine (eLpNorm_mono_ae hgA_meas.aestronglyMeasurable hpt).trans ?_
    refine (eLpNorm_add_le hp1).trans (add_le_add le_rfl ?_)
    refine (eLpNorm_add_le hp1).trans (add_le_add le_rfl ?_)
    rw [eLpNorm_const |mA - mB| hp0 (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_abs]
  have habs_le : eLpNorm (fun d ↦ |A d - B d|) p P ≤ eLpNorm (fun d ↦ A d - B d) 2 P := by
    have heq : eLpNorm (fun d ↦ |A d - B d|) p P = eLpNorm (fun d ↦ A d - B d) p P :=
      eLpNorm_congr_norm_ae
        ((continuous_abs (G := ℝ)).measurable.comp (hA.sub hB)).aestronglyMeasurable
        (hA.sub hB).aestronglyMeasurable
        (Eventually.of_forall fun d ↦ by simp only [Real.norm_eq_abs, abs_abs])
    rw [heq]; exact eLpNorm_le_eLpNorm_of_exponent_le hp2
  have hstep2 := hstep1.trans (add_le_add le_rfl (add_le_add habs_le le_rfl))
  have hne1 : eLpNorm (fun d ↦ A d - B d) 2 P ≠ ∞ := hdiff_lp2.eLpNorm_lt_top.ne
  have hne2 : eLpNorm (fun d ↦ A d - B d) 2 P + ENNReal.ofReal |mA - mB| ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hne1, ENNReal.ofReal_ne_top⟩
  have hne3 : eLpNorm gB p P +
      (eLpNorm (fun d ↦ A d - B d) 2 P + ENNReal.ofReal |mA - mB|) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hgB_lp.eLpNorm_lt_top.ne, hne2⟩
  have htoReal := ENNReal.toReal_mono hne3 hstep2
  rw [ENNReal.toReal_add hgB_lp.eLpNorm_lt_top.ne hne2,
    ENNReal.toReal_add hne1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (abs_nonneg _)] at htoReal
  linarith

/-- Assumption 1 holds for `meanSemideviationRisk lam β` whenever `lam ∈ [0, 1]` and
`β ∈ [1, 2]`. -/
theorem riskMeasureAssumption_meanSemideviationRisk {Nd : ℕ} {lam β : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 1 2) :
    RiskMeasureAssumption (meanSemideviationRisk (Nd := Nd) lam β) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ.1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hβ.1
  have hp0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ_pos).ne'
  have hLaw : IsLawInvariantRisk (meanSemideviationRisk (Nd := Nd) lam β) := by
    rw [isLawInvariantRisk_def]; intro P₁ P₂ _ _ ℓ₁ ℓ₂ h₁ _ h₂ _ hmap
    simp only [meanSemideviationRisk_apply]
    have hm : ∫ d, ℓ₁ d ∂P₁ = ∫ d, ℓ₂ d ∂P₂ := by
      change ∫ d, id (ℓ₁ d) ∂P₁ = ∫ d, id (ℓ₂ d) ∂P₂
      rw [← integral_map h₁.aemeasurable aestronglyMeasurable_id, hmap,
        integral_map h₂.aemeasurable aestronglyMeasurable_id]
    have hcont : Continuous (fun x : ℝ ↦ (max (x - ∫ d', ℓ₂ d' ∂P₂) 0) ^ β) :=
      ((continuous_id.sub continuous_const).max continuous_const).rpow_const
        fun _ ↦ Or.inr hβ_pos.le
    have hdev : ∫ d, (max (ℓ₁ d - ∫ d', ℓ₁ d' ∂P₁) 0) ^ β ∂P₁ =
        ∫ d, (max (ℓ₂ d - ∫ d', ℓ₂ d' ∂P₂) 0) ^ β ∂P₂ := by
      rw [hm, ← integral_map h₁.aemeasurable hcont.aestronglyMeasurable, hmap,
        integral_map h₂.aemeasurable hcont.aestronglyMeasurable]
    rw [hdev, hm]
  have hTrans : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P →
        IsTranslationInvariantOnL2 P (meanSemideviationRisk lam β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isTranslationInvariantOnL2_def]; intro Z _ hZLp t
    have hm : ∫ d, (Z d + t) ∂P = (∫ d, Z d ∂P) + t := by
      rw [integral_add (hZLp.integrable one_le_two) (integrable_const t), integral_const,
        probReal_univ, one_smul]
    simp only [meanSemideviationRisk_apply, hm, add_sub_add_right_eq_sub]; ring
  have hPos : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P →
        IsPosHomogeneousOnL2 P (meanSemideviationRisk lam β P) := by
    intro P _; rw [isPosHomogeneousOnL2_def]; intro Z _ _ c hc
    have hint_c : ∫ d', c * Z d' ∂P = c * ∫ d', Z d' ∂P := integral_const_mul c Z
    have hmul : (fun d ↦ (max (c * Z d - c * ∫ d', Z d' ∂P) 0) ^ β) =
        fun d ↦ c ^ β * (max (Z d - ∫ d', Z d' ∂P) 0) ^ β := by
      ext d
      have hmax : max (c * (Z d - ∫ d', Z d' ∂P)) 0 = c * max (Z d - ∫ d', Z d' ∂P) 0 := by
        simpa only [mul_zero] using (mul_max_of_nonneg (Z d - ∫ d', Z d' ∂P) 0 hc).symm
      rw [← mul_sub, hmax, Real.mul_rpow hc (le_max_right _ _)]
    rw [meanSemideviationRisk_apply, meanSemideviationRisk_apply, hint_c]
    rw [hmul, integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hc β)
        (integral_nonneg fun d ↦ Real.rpow_nonneg (le_max_right _ _) β),
      one_div, Real.rpow_rpow_inv hc hβ_pos.ne']
    ring
  have hMono : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P →
        IsMonotonicOnL2 P (meanSemideviationRisk lam β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isMonotonicOnL2_def]; intro Z Z' hZ hZLp hZ' hZ'Lp hae
    set m := ∫ d, Z d ∂P; set m' := ∫ d, Z' d ∂P
    have hm_le : m ≤ m' :=
      integral_mono_ae (hZLp.integrable one_le_two) (hZ'Lp.integrable one_le_two) hae
    have hfLp := posPart_sub_mean_memLp hβ hZ hZLp
    have hf'Lp := posPart_sub_mean_memLp hβ hZ' hZ'Lp
    let f : DemandVec Nd → ℝ := fun d ↦ max (Z d - m) 0
    let f' : DemandVec Nd → ℝ := fun d ↦ max (Z' d - m') 0
    have hf'Lp' : MemLp f' (ENNReal.ofReal β) P := hf'Lp
    have hpt : ∀ᵐ d ∂P, ‖f d‖ ≤ ‖f' d + (m' - m)‖ := by
      filter_upwards [hae] with d hd
      have h1 : 0 ≤ f d := le_max_right _ _
      have h2 : f d ≤ f' d + (m' - m) := max_le
        (by linarith [le_max_left (Z' d - m') 0])
        (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hm_le))
      rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]; exact h2
    have heLp : eLpNorm f (ENNReal.ofReal β) P ≤
        eLpNorm f' (ENNReal.ofReal β) P + ENNReal.ofReal (m' - m) := by
      refine (eLpNorm_mono_ae hfLp.aestronglyMeasurable hpt).trans
        ((eLpNorm_add_le hp1).trans_eq ?_)
      rw [eLpNorm_const (m' - m) hp0 (IsProbabilityMeasure.ne_zero P), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr hm_le)]
    have htop : eLpNorm f' (ENNReal.ofReal β) P + ENNReal.ofReal (m' - m) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hf'Lp'.eLpNorm_lt_top.ne, ENNReal.ofReal_ne_top⟩
    have htoReal := ENNReal.toReal_mono htop heLp
    rw [ENNReal.toReal_add hf'Lp'.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hm_le)] at htoReal
    have h1 := rpow_integral_eq_eLpNorm_toReal hβ (fun _ ↦ le_max_right _ _) hfLp
    have h2 := rpow_integral_eq_eLpNorm_toReal hβ (fun _ ↦ le_max_right _ _) hf'Lp'
    simp only [meanSemideviationRisk_apply]; nlinarith [hlam.1, hlam.2]
  have hClosed : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsL2Closed P (meanSemideviationRisk lam β P) := by
    intro P hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    rw [isL2Closed_def]; intro t Zseq Z hZseq hZseqLp hZ hZLp hle htend
    have hlip (k : ℕ) : |meanSemideviationRisk lam β P (Zseq k) - meanSemideviationRisk lam β P Z| ≤
        (1 + 2 * lam) * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
      set mk := ∫ d, Zseq k d ∂P; set m := ∫ d, Z d ∂P
      have hmean_diff : |mk - m| ≤ (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
        rw [← integral_sub ((hZseqLp k).integrable one_le_two) (hZLp.integrable one_le_two),
          ← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans (by
          simpa only [Real.norm_eq_abs] using integral_abs_sub_le_eLpNorm_two (hZseqLp k) hZLp)
      have hfk := rpow_integral_eq_eLpNorm_toReal hβ (fun _ ↦ le_max_right _ _)
        (posPart_sub_mean_memLp hβ (hZseq k) (hZseqLp k))
      have hf := rpow_integral_eq_eLpNorm_toReal hβ (fun _ ↦ le_max_right _ _)
        (posPart_sub_mean_memLp hβ hZ hZLp)
      have hsymm : eLpNorm (fun d ↦ Z d - Zseq k d) 2 P = eLpNorm (fun d ↦ Zseq k d - Z d) 2 P :=
        eLpNorm_congr_norm_ae (hZ.sub (hZseq k)).aestronglyMeasurable
          ((hZseq k).sub hZ).aestronglyMeasurable
          (Eventually.of_forall fun d ↦ by simp only [Real.norm_eq_abs, abs_sub_comm])
      have h1 := eLpNorm_posPart_sub_le hβ (hZseq k) (hZseqLp k) hZ hZLp mk m
      have h2 := eLpNorm_posPart_sub_le hβ hZ hZLp (hZseq k) (hZseqLp k) m mk
      rw [hsymm, abs_sub_comm m mk] at h2
      have hdev_abs : |(∫ d, (max (Zseq k d - mk) 0) ^ β ∂P) ^ (1 / β) -
            (∫ d, (max (Z d - m) 0) ^ β ∂P) ^ (1 / β)| ≤
          2 * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
        rw [hfk, hf, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
      simp only [meanSemideviationRisk_apply]
      have htri : |mk + lam * (∫ d, (max (Zseq k d - mk) 0) ^ β ∂P) ^ (1 / β) -
          (m + lam * (∫ d, (max (Z d - m) 0) ^ β ∂P) ^ (1 / β))| ≤
          |mk - m| + lam * |(∫ d, (max (Zseq k d - mk) 0) ^ β ∂P) ^ (1 / β) -
            (∫ d, (max (Z d - m) 0) ^ β ∂P) ^ (1 / β)| := by
        rw [show mk + lam * (∫ d, (max (Zseq k d - mk) 0) ^ β ∂P) ^ (1 / β) -
            (m + lam * (∫ d, (max (Z d - m) 0) ^ β ∂P) ^ (1 / β)) =
            (mk - m) + lam * ((∫ d, (max (Zseq k d - mk) 0) ^ β ∂P) ^ (1 / β) -
              (∫ d, (max (Z d - m) 0) ^ β ∂P) ^ (1 / β)) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hlam.1])
      nlinarith [hlam.1]
    have htend_rhs : Tendsto (fun k ↦ (1 + 2 * lam) * (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal)
        atTop (nhds 0) := by
      simpa only [mul_zero] using (eLpNorm_two_sub_toReal_tendsto htend).const_mul (1 + 2 * lam)
    have htend_msd : Tendsto (fun k ↦ meanSemideviationRisk lam β P (Zseq k))
        atTop (nhds (meanSemideviationRisk lam β P Z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k ↦ norm_nonneg _)
        (fun k ↦ by simpa only [Real.norm_eq_abs] using hlip k) htend_rhs
    exact le_of_tendsto htend_msd (Eventually.of_forall hle)
  have hAlpha : 0 ≤ standardRiskCoeff (meanSemideviationRisk (Nd := Nd) lam β) := by
    by_cases hNd : Nd = 0
    · subst hNd; rw [standardRiskCoeff_eq_zero_of_zero]
    have hNd_pos : 0 < Nd := Nat.pos_of_ne_zero hNd
    have hq : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    obtain ⟨hP, hZ, hZLp, hmean, hsq, _, _⟩ := twoPointProb_props hNd_pos hq
    have hbdd := bddAbove_standardRiskCoeffSet hLaw hTrans hPos hMono hClosed
    have hmem :
        meanSemideviationRisk lam β (twoPointProb hNd_pos (1 / 2) hq) (twoPointVar hNd_pos) ∈
          standardRiskCoeffSet (meanSemideviationRisk (Nd := Nd) lam β) :=
      ⟨_, _, hP, hZ, hZLp, hmean, hsq, rfl⟩
    exact (hmean ▸ meanSemideviationRisk_ge_expectation hlam.1).trans (le_csSup hbdd hmem)
  exact ⟨hLaw, hTrans, hPos, hMono, hClosed, hAlpha⟩

private lemma posPart_rpow_integral_le_two_rpow {Nd : ℕ} {β : ℝ} (hβ : β ∈ Set.Icc (1 : ℝ) 2)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P)
    (hmean : ∫ d, Z d ∂P = 0) (hsq : ∫ d, Z d ^ 2 ∂P = 1) :
    (∫ d, (max (Z d) 0) ^ β ∂P) ^ (1 / β) ≤ (2 : ℝ) ^ ((β - 2) / β) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ.1
  have hpos_lp2 : MemLp (fun d ↦ max (Z d) 0) 2 P := by
    refine MemLp.of_le_mul hZLp (c := 1) (hZ.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun d ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hmean_pos : ∫ d, max (Z d) 0 ∂P ≤ 1 / 2 := by
    have hgal := gallego_posPart_integral_le hZLp
    rw [variance_of_integral_eq_zero hZ.aemeasurable hmean, hmean, hsq] at hgal
    have hcomm : (fun d ↦ max (Z d) 0) = fun d ↦ max 0 (Z d) := by ext d; exact max_comm _ _
    rw [hcomm]; linarith [show (Real.sqrt (1 + 0 ^ 2) + 0) / 2 = 1 / 2 by norm_num]
  have hsq_pos : ∫ d, (max (Z d) 0) ^ 2 ∂P ≤ 1 := by
    have hpt : ∀ d, (max (Z d) 0) ^ 2 ≤ Z d ^ 2 := fun d ↦ by
      rcases le_total 0 (Z d) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, zero_pow (by norm_num)]; exact sq_nonneg _
    exact (integral_mono hpos_lp2.integrable_sq hZLp.integrable_sq hpt).trans_eq hsq
  have hpt_amgm : ∀ d, (2 : ℝ) ^ (2 - β) * (max (Z d) 0) ^ β ≤
      (2 - β) * (2 * max (Z d) 0) + (β - 1) * (max (Z d) 0) ^ 2 := by
    intro d
    set z := max (Z d) 0
    have hz : 0 ≤ z := le_max_right _ _
    rcases hz.eq_or_lt with hz0 | hz_pos
    · rw [← hz0, Real.zero_rpow hβ_pos.ne']; norm_num
    · have hgm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ.2)
        (sub_nonneg.mpr hβ.1) (by positivity : 0 ≤ 2 * z) (sq_nonneg z)
        (by ring : (2 - β) + (β - 1) = 1)
      have hlhs : (2 * z) ^ (2 - β) * (z ^ 2) ^ (β - 1) = (2 : ℝ) ^ (2 - β) * z ^ β := by
        rw [Real.mul_rpow zero_le_two hz_pos.le, ← Real.rpow_natCast z 2,
          ← Real.rpow_mul hz_pos.le, mul_assoc, ← Real.rpow_add hz_pos]
        congr 2; push_cast; ring
      rwa [hlhs] at hgm
  have hpos_lp_beta : MemLp (fun d ↦ max (Z d) 0) (ENNReal.ofReal β) P := by
    simpa only [hmean, sub_zero] using posPart_sub_mean_memLp hβ hZ hZLp
  have hlhs_int : Integrable (fun d ↦ (2 : ℝ) ^ (2 - β) * (max (Z d) 0) ^ β) P := by
    have hp0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ_pos).ne'
    have hint := hpos_lp_beta.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hβ_pos.le] at hint
    exact (hint.congr (Eventually.of_forall fun d ↦ by
      simp only [Real.norm_of_nonneg (le_max_right _ _)])).const_mul _
  have hrhs_int : Integrable
      (fun d ↦ (2 - β) * (2 * max (Z d) 0) + (β - 1) * (max (Z d) 0) ^ 2) P :=
    (((hpos_lp2.integrable one_le_two).const_mul 2).const_mul (2 - β)).add
      (hpos_lp2.integrable_sq.const_mul (β - 1))
  have hint_le : (2 : ℝ) ^ (2 - β) * ∫ d, (max (Z d) 0) ^ β ∂P ≤ 1 := by
    calc
      (2 : ℝ) ^ (2 - β) * ∫ d, (max (Z d) 0) ^ β ∂P
          = ∫ d, (2 : ℝ) ^ (2 - β) * (max (Z d) 0) ^ β ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ d, ((2 - β) * (2 * max (Z d) 0) + (β - 1) * (max (Z d) 0) ^ 2) ∂P :=
          integral_mono hlhs_int hrhs_int hpt_amgm
      _ = (2 - β) * (2 * ∫ d, max (Z d) 0 ∂P) + (β - 1) * ∫ d, (max (Z d) 0) ^ 2 ∂P := by
          rw [integral_add (((hpos_lp2.integrable one_le_two).const_mul 2).const_mul (2 - β))
            (hpos_lp2.integrable_sq.const_mul (β - 1)),
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ (2 - β) * (2 * (1 / 2)) + (β - 1) * 1 := by gcongr <;> linarith [hβ.1, hβ.2]
      _ = 1 := by ring
  have hle_two : ∫ d, (max (Z d) 0) ^ β ∂P ≤ (2 : ℝ) ^ (β - 2) := by
    have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos zero_lt_two (2 - β))).mpr hint_le
    rwa [one_div, ← Real.rpow_neg zero_le_two, show -(2 - β) = β - 2 by ring] at hdiv
  have hrpow := Real.rpow_le_rpow
    (integral_nonneg fun d ↦ Real.rpow_nonneg (le_max_right _ _) β) hle_two
    (by positivity : (0 : ℝ) ≤ 1 / β)
  rwa [← Real.rpow_mul zero_le_two, mul_one_div] at hrpow

/-- For `lam ∈ [0, 1]` and `β ∈ [1, 2]`, `standardRiskCoeff (meanSemideviationRisk lam β) ≤ lam`. -/
theorem standardRiskCoeff_meanSemideviation_le {Nd : ℕ} {lam β : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 1 2) :
    standardRiskCoeff (meanSemideviationRisk (Nd := Nd) lam β) ≤ lam := by
  by_cases hNd : Nd = 0
  · subst hNd; rw [standardRiskCoeff_eq_zero_of_zero]; exact hlam.1
  have hNd_pos : 0 < Nd := Nat.pos_of_ne_zero hNd
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  obtain ⟨hP0, hZ0, hZ0Lp, hmean0, hsq0, _, _⟩ := twoPointProb_props hNd_pos hq
  have hne : (standardRiskCoeffSet (meanSemideviationRisk (Nd := Nd) lam β)).Nonempty :=
    ⟨_, _, _, hP0, hZ0, hZ0Lp, hmean0, hsq0, rfl⟩
  rw [standardRiskCoeff_def]
  refine csSup_le hne ?_
  rintro r ⟨P, Z, hP, hZ, hZLp, hmean, hsq, rfl⟩
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ.1
  have hle_two := posPart_rpow_integral_le_two_rpow hβ hP hZ hZLp hmean hsq
  have hexp_le : (2 : ℝ) ^ ((β - 2) / β) ≤ 1 := by
    have hnonpos : (β - 2) / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ.2) hβ_pos.le
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hnonpos
  simp only [meanSemideviationRisk_apply, hmean, sub_zero, zero_add]
  exact (mul_le_mul_of_nonneg_left (hle_two.trans hexp_le) hlam.1).trans_eq (mul_one lam)

/-- Table 1 holds at `β = 2`: for `0 < Nd` and `lam ∈ [0, 1]`,
`standardRiskCoeff (meanSemideviationRisk lam 2) = lam`. -/
theorem standardRiskCoeff_meanSemideviation_two {Nd : ℕ} (hNd : 0 < Nd) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    standardRiskCoeff (meanSemideviationRisk (Nd := Nd) lam 2) = lam := by
  have hbdd := (riskMeasureAssumption_meanSemideviationRisk (Nd := Nd) hlam
    ⟨by norm_num, le_rfl⟩).bddAbove_standardRiskCoeffSet
  have hmem_of : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      lam * Real.sqrt (1 - q) ∈ standardRiskCoeffSet (meanSemideviationRisk (Nd := Nd) lam 2) := by
    intro q hq
    have h1q : 0 < 1 - q := sub_pos.mpr hq.2
    obtain ⟨hP, hZ, hZLp, hmean, hsq, hmap, _⟩ := twoPointProb_props hNd hq
    have : IsProbabilityMeasure (twoPointProb hNd q hq) := hP.isProbabilityMeasure
    have hcont : Continuous (fun x : ℝ ↦ (max x 0) ^ (2 : ℝ)) :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
    have hmsd : meanSemideviationRisk lam 2 (twoPointProb hNd q hq) (twoPointVar hNd) =
        lam * Real.sqrt (1 - q) := by
      simp only [meanSemideviationRisk_apply, hmean, sub_zero, zero_add]
      have hint : ∫ d, (max (twoPointVar hNd d) 0) ^ (2 : ℝ) ∂(twoPointProb hNd q hq) = 1 - q := by
        rw [← integral_map hZ.aemeasurable hcont.aestronglyMeasurable, hmap,
          integral_bernoulliMeasure]
        have hb_pos : 0 < Real.sqrt ((1 - q) / q) := Real.sqrt_pos.mpr (div_pos h1q hq.1)
        have ha_neg : -Real.sqrt (q / (1 - q)) < 0 :=
          neg_neg_iff_pos.mpr (Real.sqrt_pos.mpr (div_pos hq.1 h1q))
        rw [max_eq_left hb_pos.le, max_eq_right ha_neg.le, Real.zero_rpow (by norm_num)]
        simp only [smul_eq_mul, mul_zero, add_zero, Real.rpow_two,
          Real.sq_sqrt (div_nonneg h1q.le hq.1.le)]
        field_simp [hq.1.ne']
      rw [hint, ← Real.sqrt_eq_rpow]
    exact ⟨_, _, hP, hZ, hZLp, hmean, hsq, hmsd⟩
  refine le_antisymm (standardRiskCoeff_meanSemideviation_le hlam ⟨by norm_num, le_rfl⟩) ?_
  have htend : Tendsto (fun q : ℝ ↦ lam * Real.sqrt (1 - q))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 lam) := by
    have hcont : ContinuousAt (fun q : ℝ ↦ lam * Real.sqrt (1 - q)) 0 :=
      continuousAt_const.mul ((Real.continuous_sqrt.continuousAt).comp
        (continuousAt_const.sub continuousAt_id))
    simpa only [sub_zero, Real.sqrt_one, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne_filter : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  rw [standardRiskCoeff_def]
  exact le_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun q hq ↦ le_csSup hbdd (hmem_of q hq))

/-- At `β = 1`, `standardRiskCoeff (meanSemideviationRisk lam 1) = lam / 2`, half of the value
claimed in Table 1. -/
theorem standardRiskCoeff_meanSemideviation_one {Nd : ℕ} (hNd : 0 < Nd) {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) :
    standardRiskCoeff (meanSemideviationRisk (Nd := Nd) lam 1) = lam / 2 := by
  have hbdd := (riskMeasureAssumption_meanSemideviationRisk (Nd := Nd) hlam
    ⟨le_rfl, by norm_num⟩).bddAbove_standardRiskCoeffSet
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  obtain ⟨hP, hZ, hZLp, hmean, hsq, hmap, _⟩ := twoPointProb_props hNd hq
  have : IsProbabilityMeasure (twoPointProb hNd (1 / 2) hq) := hP.isProbabilityMeasure
  have hcont : Continuous (fun x : ℝ ↦ (max x 0) ^ (1 : ℝ)) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr zero_le_one
  have hmsd : meanSemideviationRisk lam 1 (twoPointProb hNd (1 / 2) hq) (twoPointVar hNd) =
      lam / 2 := by
    simp only [meanSemideviationRisk_apply, hmean, sub_zero, zero_add, div_one, Real.rpow_one]
    have hint : ∫ d, max (twoPointVar hNd d) 0 ∂(twoPointProb hNd (1 / 2) hq) = 1 / 2 := by
      have hint_eq : ∫ d, (max (twoPointVar hNd d) 0) ^ (1 : ℝ) ∂(twoPointProb hNd (1 / 2) hq) =
          ∫ d, max (twoPointVar hNd d) 0 ∂(twoPointProb hNd (1 / 2) hq) := by
        simp only [Real.rpow_one]
      rw [← hint_eq, ← integral_map hZ.aemeasurable hcont.aestronglyMeasurable, hmap,
        integral_bernoulliMeasure]
      norm_num
    rw [hint]; ring
  have hmem : lam / 2 ∈ standardRiskCoeffSet (meanSemideviationRisk (Nd := Nd) lam 1) :=
    ⟨_, _, hP, hZ, hZLp, hmean, hsq, hmsd⟩
  rw [standardRiskCoeff_def]
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup hbdd hmem)
  rintro r ⟨P', Z', hP', hZ', hZ'Lp, hmean', hsq', rfl⟩
  have hle := posPart_rpow_integral_le_two_rpow ⟨le_rfl, by norm_num⟩ hP' hZ' hZ'Lp hmean' hsq'
  have hhalf : (2 : ℝ) ^ (((1 : ℝ) - 2) / 1) = 1 / 2 := by
    rw [show ((1 : ℝ) - 2) / 1 = -1 by ring, Real.rpow_neg_one, one_div]
  rw [hhalf] at hle
  simp only [meanSemideviationRisk_apply, hmean', sub_zero, zero_add]
  exact (mul_le_mul_of_nonneg_left hle hlam.1).trans_eq (by ring)

/-- Throughout `β ∈ [1, 2)` and `0 < lam ≤ 1`, the true standard risk coefficient of
`meanSemideviationRisk lam β` is strictly smaller than `lam`. -/
theorem standardRiskCoeff_meanSemideviation_lt_of_lt_two {Nd : ℕ} {lam β : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ico 1 2) :
    standardRiskCoeff (meanSemideviationRisk (Nd := Nd) lam β) < lam := by
  by_cases hNd : Nd = 0
  · subst hNd; rw [standardRiskCoeff_eq_zero_of_zero]; exact hlam.1
  have hNd_pos : 0 < Nd := Nat.pos_of_ne_zero hNd
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  obtain ⟨hP0, hZ0, hZ0Lp, hmean0, hsq0, _, _⟩ := twoPointProb_props hNd_pos hq
  have hne : (standardRiskCoeffSet (meanSemideviationRisk (Nd := Nd) lam β)).Nonempty :=
    ⟨_, _, _, hP0, hZ0, hZ0Lp, hmean0, hsq0, rfl⟩
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ.1
  have hbound : standardRiskCoeff (meanSemideviationRisk (Nd := Nd) lam β) ≤
      lam * (2 : ℝ) ^ ((β - 2) / β) := by
    rw [standardRiskCoeff_def]
    refine csSup_le hne ?_
    rintro r ⟨P, Z, hP, hZ, hZLp, hmean, hsq, rfl⟩
    have hle := posPart_rpow_integral_le_two_rpow ⟨hβ.1, hβ.2.le⟩ hP hZ hZLp hmean hsq
    simp only [meanSemideviationRisk_apply, hmean, sub_zero, zero_add]
    exact mul_le_mul_of_nonneg_left hle hlam.1.le
  have hexp_lt : (2 : ℝ) ^ ((β - 2) / β) < 1 := by
    have hneg : (β - 2) / β < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hβ.2) hβ_pos
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hneg
  exact hbound.trans_lt (by nlinarith [hlam.1])

/-- Concrete counterexample refuting Table 1's `α = λ` claim for `β ∈ [1, 2)`: at `λ = 1` and
`β = 1`, `standardRiskCoeff (meanSemideviationRisk 1 1) = 1 / 2 ≠ 1`. -/
theorem standardRiskCoeff_meanSemideviation_one_one_ne_one {Nd : ℕ} (hNd : 0 < Nd) :
    standardRiskCoeff (meanSemideviationRisk (Nd := Nd) 1 1) ≠ 1 := by
  rw [standardRiskCoeff_meanSemideviation_one hNd ⟨zero_le_one, le_rfl⟩]
  norm_num

end Papers.arxiv_2412_17257
