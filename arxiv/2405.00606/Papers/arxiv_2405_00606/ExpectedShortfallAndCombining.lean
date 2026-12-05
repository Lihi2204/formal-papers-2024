module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
public import Mathlib.Probability.Distributions.Pareto
import Papers.arxiv_2405_00606.EulerAllocation
import Papers.arxiv_2405_00606.VaRPropertiesAndEx1
import PaperLib.Probability.Decision.DisutilityRisk
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Expected Shortfall, Mixed VaR-ES Allocation, and Example 3

This module formalizes Sections 4 and 5 of Lars Holden, *Some properties of Euler capital
allocation* (`arXiv:2405.00606v1`):

1. **Expected Shortfall (Section 4)**: Integral-of-VaR representation (`cashFlowES_eq_integral`),
   conditional tail-expectation formula (`cashFlowES_eq_cond_tail_integral`), domination
   `cashFlowVaR ≤ cashFlowES` (`cashFlowVaR_le_cashFlowES`), an explicit finite witness showing
   strict inequality `cashFlowVaR < cashFlowES` (`cashFlowVaR_lt_cashFlowES_witness`, refuting
   the reversed inequality on line 349 of the paper), and the coherence and law-invariance
   properties (`cashFlowES_mono_ae`, `cashFlowES_mono_cdf`, `cashFlowES_subadditive`,
   `cashFlowES_posHom`, `cashFlowES_transInv`, `cashFlowES_lawInvariant`,
   `cashFlowES_isCashFlowCoherent`).
2. **Combining ES and VaR (Section 5)**: The mixed allocation `mixedVaRESAllocation`, its full
   allocation property (`mixedVaRESAllocation_full`), RORAC identity
   (`mixedVaRES_allocatedRorac_eq`), RORAC equality characterization
   (`mixedVaRES_rorac_equal_iff_es`), and failure of RORAC compatibility
   (`mixedVaRES_conflict_of_interest`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00606

/-! ### Section 4: Expected Shortfall -/

section ExpectedShortfallProps

/-- Tail-average representation of cash-flow Expected Shortfall: for `α ∈ (0, 1)`,
`ES_α(X) = (1 - α)⁻¹ * ∫ τ in (α, 1), VaR_τ(X)`. -/
theorem cashFlowES_eq_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) (X : Ω → ℝ) :
    cashFlowES P α X = (1 - α)⁻¹ * ∫ τ in Set.Ioo α 1, cashFlowVaR P τ X := by
  rw [cashFlowES_apply, rvExpectedShortfall_apply, expectedShortfall_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]

/-- Conditional tail-expectation formula for cash-flow Expected Shortfall when `X` is integrable
and has no atom at `-VaR_α(X)`. -/
theorem cashFlowES_eq_cond_tail_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ}
    (hX : Integrable X P) (hnoatom : P {ω | X ω = -cashFlowVaR P α X} = 0) :
    cashFlowES P α X =
      -(P.real {ω | X ω ≤ -cashFlowVaR P α X})⁻¹ *
        ∫ ω in {ω | X ω ≤ -cashFlowVaR P α X}, X ω ∂P := by
  have hnoatom_neg : P {ω | (-X) ω = rvValueAtRisk P α (-X)} = 0 := by
    convert hnoatom using 2
    ext ω
    simp only [mem_ofPred_eq, Pi.neg_apply, cashFlowVaR_apply]
    constructor <;> intro h <;> linarith
  have htail := rvExpectedShortfall_eq_cond_tail_integral hX.neg hα hnoatom_neg
  have hset : {ω | rvValueAtRisk P α (-X) ≤ (-X) ω} = {ω | X ω ≤ -cashFlowVaR P α X} := by
    ext ω
    simp only [mem_ofPred_eq, Pi.neg_apply, cashFlowVaR_apply]
    constructor <;> intro h <;> linarith
  rw [cashFlowES_apply, htail, hset]
  have hint : ∫ ω in {ω | X ω ≤ -cashFlowVaR P α X}, (-X) ω ∂P =
      -(∫ ω in {ω | X ω ≤ -cashFlowVaR P α X}, X ω ∂P) := by
    change ∫ ω in {ω | X ω ≤ -cashFlowVaR P α X}, -(X ω) ∂P = _
    exact integral_neg X
  rw [hint]
  ring

/-- Conditional tail-expectation formula for Expected Shortfall Euler allocation (Section 4):
when `portfolio X` and each `X j` are integrable, `portfolio X` has no atom at
`-VaR_α(portfolio X)`, and `portfolioRisk (cashFlowES P α) X` is differentiable at unit weights,
`ES_α(Xᵢ, X) = - E{ Xᵢ | X ≤ -VaR_α(X) }`. -/
theorem cashFlowES_eulerAllocation_eq_cond_tail_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    (hInt : ∀ j, Integrable (X j) P)
    (hnoatom : P {ω | portfolio X ω = -cashFlowVaR P α (portfolio X)} = 0)
    (hdiff : DifferentiableAt ℝ (portfolioRisk (cashFlowES P α) X) (fun _ ↦ 1))
    (i : ι) :
    eulerAllocation (cashFlowES P α) X i =
      -(P.real {ω | portfolio X ω ≤ -cashFlowVaR P α (portfolio X)})⁻¹ *
        ∫ ω in {ω | portfolio X ω ≤ -cashFlowVaR P α (portfolio X)}, X i ω ∂P := by
  have hIntPort : Integrable (portfolio X) P := by
    rw [portfolio_def]
    have hsum : ∀ s : Finset ι, Integrable (fun ω ↦ ∑ j ∈ s, X j ω) P := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        convert (hInt a).add ih using 1
    exact hsum Finset.univ
  set X_port : Ω → ℝ := portfolio X
  set g : Ω → ℝ := hIntPort.aemeasurable.mk X_port
  have hg_meas : Measurable g := hIntPort.aemeasurable.measurable_mk
  have hg_ae : X_port =ᵐ[P] g := hIntPort.aemeasurable.ae_eq_mk
  set q : ℝ := cashFlowVaR P α X_port
  set B : Set Ω := {ω | X_port ω ≤ -q}
  set B_meas : Set Ω := {ω | g ω ≤ -q}
  have hB_meas : MeasurableSet B_meas := measurableSet_le hg_meas measurable_const
  have hB_ae : B =ᵐ[P] B_meas := by
    filter_upwards [hg_ae] with ω hω
    change (X_port ω ≤ -q) ↔ (g ω ≤ -q)
    rw [hω]
  have hB_real : P.real B = P.real B_meas := measureReal_congr hB_ae
  have hB_int_eq : (∫ ω in B, X i ω ∂P) = ∫ ω in B_meas, X i ω ∂P :=
    setIntegral_congr_set hB_ae
  have hB_port_eq : (∫ ω in B, X_port ω ∂P) = ∫ ω in B_meas, X_port ω ∂P :=
    setIntegral_congr_set hB_ae
  have hP_B_meas : P.real B_meas = 1 - α := by
    let _ : IsProbabilityMeasure (P.map (-g)) :=
      (Measure.isProbabilityMeasure_map_iff hg_meas.neg.aemeasurable).mpr ‹_›
    have hmap_eq : P.map (-g) = P.map (-X_port) := Measure.map_congr hg_ae.neg.symm
    have hq_map : (P.map (-g)).quantile α = q := by
      rw [hmap_eq]
      exact (valueAtRisk_apply (P.map (-X_port)) α).symm.trans
        ((rvValueAtRisk_apply P α (-X_port)).symm.trans (cashFlowVaR_apply P α X_port).symm)
    have hnoatom_g : P {ω | g ω = -q} = 0 := by
      have heq_ae : {ω | X_port ω = -q} =ᵐ[P] {ω | g ω = -q} := by
        filter_upwards [hg_ae] with ω hω
        simp only [hω]
      exact (measure_congr heq_ae).symm.trans hnoatom
    have hmap_sing : (P.map (-g)) {(P.map (-g)).quantile α} = 0 := by
      rw [hq_map, Measure.map_apply hg_meas.neg (measurableSet_singleton q)]
      convert hnoatom_g using 2
      ext ω
      simp [neg_eq_iff_eq_neg]
    have hcdf := Measure.cdf_quantile' (P.map (-g)) hα.1 hα.2 hmap_sing
    rw [hq_map, cdf_eq_real, measureReal_def,
      Measure.map_apply hg_meas.neg measurableSet_Iic, ← measureReal_def] at hcdf
    have hcompl_eq : B_measᶜ = {ω | (-g) ω < q} := by
      ext ω
      simp [B_meas, not_le, neg_lt]
    have hlt_ae : {ω | (-g) ω < q} =ᵐ[P] (-g) ⁻¹' Set.Iic q := by
      change ∀ᵐ ω ∂P, (ω ∈ {ω | (-g) ω < q}) ↔ (ω ∈ (-g) ⁻¹' Set.Iic q)
      rw [ae_iff]
      have hsub : {ω | ¬ (ω ∈ {ω | (-g) ω < q} ↔ ω ∈ (-g) ⁻¹' Set.Iic q)} ⊆
          {ω | g ω = -q} := by
        intro ω hω
        simp only [mem_ofPred_eq, mem_preimage, mem_Iic] at hω ⊢
        by_contra hne
        apply hω
        constructor
        · intro hlt; exact hlt.le
        · intro hle
          refine lt_of_le_of_ne hle (fun h ↦ hne ?_)
          simp only [Pi.neg_apply] at h
          linarith
      exact measure_mono_null hsub hnoatom_g
    have hcompl_real : P.real B_measᶜ = α := by
      rw [hcompl_eq, measureReal_congr hlt_ae, hcdf]
    have hadd := probReal_compl_eq_one_sub (μ := P) hB_meas
    linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlower : ∀ {Y : Ω → ℝ}, Integrable Y P →
      -(1 - α)⁻¹ * ∫ ω in B_meas, Y ω ∂P ≤ cashFlowES P α Y := by
    intro Y hY
    let _ : IsProbabilityMeasure (P.map (-Y)) :=
      (Measure.isProbabilityMeasure_map_iff hY.neg.aemeasurable).mpr ‹_›
    have hmap_id : Integrable id (P.map (-Y)) :=
      (integrable_map_measure aestronglyMeasurable_id hY.neg.aemeasurable).mpr hY.neg
    set t : ℝ := valueAtRisk (P.map (-Y)) α
    have hf_int : Integrable (fun ω ↦ -Y ω - t) P := hY.neg.sub (integrable_const t)
    have hpos_int : Integrable (fun ω ↦ max (-Y ω - t) 0) P := by
      refine hf_int.norm.mono'
        (hf_int.aestronglyMeasurable.sup aestronglyMeasurable_const) (ae_of_all _ fun ω ↦ ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hind_le : ∫ ω in B_meas, (-Y ω - t) ∂P ≤ ∫ ω, max (-Y ω - t) 0 ∂P := by
      rw [← integral_indicator hB_meas]
      refine integral_mono (hf_int.indicator hB_meas) hpos_int fun ω ↦ ?_
      rw [Set.indicator_apply]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hint_map : (∫ x, max (x - t) 0 ∂P.map (-Y)) = ∫ ω, max (-Y ω - t) 0 ∂P :=
      integral_map hY.neg.aemeasurable
        ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable
    have hB_split : (∫ ω in B_meas, (-Y ω - t) ∂P) =
        -(∫ ω in B_meas, Y ω ∂P) - t * (1 - α) := by
      have hY_on : IntegrableOn Y B_meas P := hY.integrableOn
      have hfun : (fun ω ↦ -Y ω - t) = (fun ω ↦ (-Y) ω - t) := rfl
      rw [hfun, integral_sub hY_on.neg (integrableOn_const (by simp))]
      simp only [Pi.neg_apply, integral_neg, setIntegral_const, smul_eq_mul, hP_B_meas,
        mul_comm (1 - α) t]
    have hru := ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hmap_id hα
    rw [rockafellarUryasevObj_apply, hint_map, ← rvExpectedShortfall_apply P α (-Y),
      ← cashFlowES_apply] at hru
    have hmul : (1 - α)⁻¹ * (-(∫ ω in B_meas, Y ω ∂P) - t * (1 - α)) ≤
        (1 - α)⁻¹ * ∫ ω, max (-Y ω - t) 0 ∂P :=
      mul_le_mul_of_nonneg_left (hB_split ▸ hind_le) (inv_nonneg.mpr h1α.le)
    have h1α_ne : 1 - α ≠ 0 := h1α.ne'
    have hcalc : -(1 - α)⁻¹ * ∫ ω in B_meas, Y ω ∂P =
        t + (1 - α)⁻¹ * (-(∫ ω in B_meas, Y ω ∂P) - t * (1 - α)) := by
      field_simp [h1α_ne]
      ring
    linarith
  have hes0 : cashFlowES P α X_port = -(1 - α)⁻¹ * ∫ ω in B_meas, X_port ω ∂P := by
    rw [cashFlowES_eq_cond_tail_integral hα hIntPort hnoatom, hB_real, hP_B_meas, hB_port_eq]
  set φ : ℝ → ℝ := fun h ↦ cashFlowES P α (X_port + h • X i)
  set c : ℝ := -(1 - α)⁻¹ * ∫ ω in B_meas, X i ω ∂P
  have hderiv : HasDerivAt φ (eulerAllocation (cashFlowES P α) X i) 0 :=
    hasDerivAt_risk_add_smul_asset hdiff i
  have hdiff_h : ∀ h : ℝ, φ h - φ 0 ≥ h * c := by
    intro h
    have hInt_h : Integrable (X_port + h • X i) P := hIntPort.add ((hInt i).smul h)
    have hlo := hlower hInt_h
    have hsplit_Y : (∫ ω in B_meas, (X_port + h • X i) ω ∂P) =
        (∫ ω in B_meas, X_port ω ∂P) + h * ∫ ω in B_meas, X i ω ∂P := by
      have h1 : IntegrableOn X_port B_meas P := hIntPort.integrableOn
      have h2 : IntegrableOn (h • X i) B_meas P := ((hInt i).smul h).integrableOn
      rw [Pi.add_def, integral_add h1 h2]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    change φ h ≥ -(1 - α)⁻¹ * ∫ ω in B_meas, (X_port + h • X i) ω ∂P at hlo
    rw [hsplit_Y] at hlo
    have hrhs : -(1 - α)⁻¹ * ((∫ ω in B_meas, X_port ω ∂P) + h * ∫ ω in B_meas, X i ω ∂P) =
        φ 0 + h * c := by
      dsimp only [φ, c]
      simp only [zero_smul, add_zero]
      rw [hes0]
      ring
    linarith
  have hpos_lim : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (eulerAllocation (cashFlowES P α) X i)) := by
    have h1 : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
        (nhdsWithin 0 {0}ᶜ) (nhds (eulerAllocation (cashFlowES P α) X i)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero
    exact h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev_pos : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), c ≤ (φ h - φ 0) / h := by
    refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
    exact (le_div_iff₀ hh).mpr (by linarith [hdiff_h h])
  have hneg_lim : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Iio 0)) (nhds (eulerAllocation (cashFlowES P α) X i)) := by
    have h1 : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
        (nhdsWithin 0 {0}ᶜ) (nhds (eulerAllocation (cashFlowES P α) X i)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero
    exact h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
  have hev_neg : ∀ᶠ h : ℝ in nhdsWithin 0 (Iio 0), (φ h - φ 0) / h ≤ c := by
    refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
    exact (div_le_iff_of_neg hh).mpr (by linarith [hdiff_h h])
  have hc_le : c ≤ eulerAllocation (cashFlowES P α) X i := ge_of_tendsto hpos_lim hev_pos
  have hle_c : eulerAllocation (cashFlowES P α) X i ≤ c := le_of_tendsto hneg_lim hev_neg
  have heq : eulerAllocation (cashFlowES P α) X i = c := le_antisymm hle_c hc_le
  rw [heq]
  dsimp only [c]
  rw [hB_real, hP_B_meas, hB_int_eq]

/-- Fréchet differentiability of Expected Shortfall portfolio risk under a no-atom condition:
if `α ∈ (0, 1)`, every asset `X j` is `P`-integrable, and the weighted portfolio
`Z₀ = ∑ j, w₀ j * X j` has zero probability mass at `-VaR_α(Z₀)`, then
`w ↦ cashFlowES P α (∑ j, w j * X j)` is Fréchet differentiable at `w₀` with derivative
`v ↦ ∑ i, (-(1 - α)⁻¹ * ∫ ω in {ω | Z₀ ω ≤ -VaR_α(Z₀)}, X i ω ∂P) * v i`. -/
theorem hasFDerivAt_portfolioRisk_cashFlowES_of_no_atom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hInt : ∀ j, Integrable (X j) P) (w₀ : ι → ℝ)
    (hnoatom : P {ω | (∑ j, w₀ j * X j ω) =
      -cashFlowVaR P α (fun ω ↦ ∑ j, w₀ j * X j ω)} = 0) :
    let Z₀ : Ω → ℝ := fun ω ↦ ∑ j, w₀ j * X j ω
    let B : Set Ω := {ω | Z₀ ω ≤ -cashFlowVaR P α Z₀}
    HasFDerivAt (portfolioRisk (cashFlowES P α) X)
      (∑ i : ι, (-(1 - α)⁻¹ * ∫ ω in B, X i ω ∂P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) w₀ := by
  dsimp only
  classical
  have hint_finset : ∀ (s : Finset ι) {f : ι → Ω → ℝ}, (∀ j, Integrable (f j) P) →
      Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  let gX : ι → Ω → ℝ := fun j ↦ (hInt j).aemeasurable.mk (X j)
  have hgX_meas : ∀ j, Measurable (gX j) := fun j ↦ (hInt j).aemeasurable.measurable_mk
  have hgX_ae : ∀ j, X j =ᵐ[P] gX j := fun j ↦ (hInt j).aemeasurable.ae_eq_mk
  have hX_ae : ∀ᵐ ω ∂P, ∀ j, X j ω = gX j ω := ae_all_iff.mpr hgX_ae
  let Z : (ι → ℝ) → Ω → ℝ := fun w ω ↦ ∑ j, w j * X j ω
  let Zg : (ι → ℝ) → Ω → ℝ := fun w ω ↦ ∑ j, w j * gX j ω
  have hZg_meas : ∀ w, Measurable (Zg w) := fun w ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hgX_meas j)
  have hZ_ae : ∀ w, Z w =ᵐ[P] Zg w := fun w ↦ by
    filter_upwards [hX_ae] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  have hInt_Z : ∀ w, Integrable (Z w) P := fun w ↦
    hint_finset Finset.univ fun j ↦ (hInt j).const_mul (w j)
  have hInt_Zg : ∀ w, Integrable (Zg w) P := fun w ↦
    (hInt_Z w).congr (hZ_ae w)
  let S : Ω → ℝ := fun ω ↦ ∑ j : ι, |gX j ω|
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ continuous_abs.measurable.comp (hgX_meas j)
  have hS_int : Integrable S P :=
    hint_finset Finset.univ fun j ↦ ((hInt j).congr (hgX_ae j)).abs
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set q₀ : ℝ := cashFlowVaR P α (Z w₀)
  set B : Set Ω := {ω | Z w₀ ω ≤ -q₀}
  set B_meas : Set Ω := {ω | Zg w₀ ω ≤ -q₀}
  have hB_meas : MeasurableSet B_meas := measurableSet_le (hZg_meas w₀) measurable_const
  have hB_ae : B =ᵐ[P] B_meas := by
    filter_upwards [hZ_ae w₀] with ω hω
    change (Z w₀ ω ≤ -q₀) ↔ (Zg w₀ ω ≤ -q₀)
    rw [hω]
  have hnoatom_g : P {ω | Zg w₀ ω = -q₀} = 0 := by
    have heq_ae : {ω | Z w₀ ω = -q₀} =ᵐ[P] {ω | Zg w₀ ω = -q₀} := by
      filter_upwards [hZ_ae w₀] with ω hω
      simp only [hω]
    exact (measure_congr heq_ae).symm.trans hnoatom
  have hP_B_meas : P.real B_meas = 1 - α := by
    let _ : IsProbabilityMeasure (P.map (-Zg w₀)) :=
      (Measure.isProbabilityMeasure_map_iff (hZg_meas w₀).neg.aemeasurable).mpr ‹_›
    have hmap_eq : P.map (-Zg w₀) = P.map (-Z w₀) := Measure.map_congr (hZ_ae w₀).neg.symm
    have hq_map : (P.map (-Zg w₀)).quantile α = q₀ := by
      rw [hmap_eq]
      exact (valueAtRisk_apply (P.map (-Z w₀)) α).symm.trans
        ((rvValueAtRisk_apply P α (-Z w₀)).symm.trans (cashFlowVaR_apply P α (Z w₀)).symm)
    have hmap_sing : (P.map (-Zg w₀)) {(P.map (-Zg w₀)).quantile α} = 0 := by
      rw [hq_map, Measure.map_apply (hZg_meas w₀).neg (measurableSet_singleton q₀)]
      convert hnoatom_g using 2
      ext ω
      simp [neg_eq_iff_eq_neg]
    have hcdf := Measure.cdf_quantile' (P.map (-Zg w₀)) hα.1 hα.2 hmap_sing
    rw [hq_map, cdf_eq_real, measureReal_def,
      Measure.map_apply (hZg_meas w₀).neg measurableSet_Iic, ← measureReal_def] at hcdf
    have hcompl_eq : B_measᶜ = {ω | (-Zg w₀) ω < q₀} := by
      ext ω
      simp [B_meas, not_le, neg_lt]
    have hlt_ae : {ω | (-Zg w₀) ω < q₀} =ᵐ[P] (-Zg w₀) ⁻¹' Set.Iic q₀ := by
      change ∀ᵐ ω ∂P, (ω ∈ {ω | (-Zg w₀) ω < q₀}) ↔ (ω ∈ (-Zg w₀) ⁻¹' Set.Iic q₀)
      rw [ae_iff]
      have hsub : {ω | ¬ (ω ∈ {ω | (-Zg w₀) ω < q₀} ↔ ω ∈ (-Zg w₀) ⁻¹' Set.Iic q₀)} ⊆
          {ω | Zg w₀ ω = -q₀} := by
        intro ω hω
        simp only [mem_ofPred_eq, mem_preimage, mem_Iic] at hω ⊢
        by_contra hne
        apply hω
        constructor
        · intro hlt; exact hlt.le
        · intro hle
          refine lt_of_le_of_ne hle (fun h ↦ hne ?_)
          simp only [Pi.neg_apply] at h
          linarith
      exact measure_mono_null hsub hnoatom_g
    have hcompl_real : P.real B_measᶜ = α := by
      rw [hcompl_eq, measureReal_congr hlt_ae, hcdf]
    have hadd := probReal_compl_eq_one_sub (μ := P) hB_meas
    linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hB_real : P.real B = P.real B_meas := measureReal_congr hB_ae
  have hB_int_eq : ∀ i : ι, (∫ ω in B, X i ω ∂P) = ∫ ω in B_meas, X i ω ∂P :=
    fun i ↦ setIntegral_congr_set hB_ae
  let L : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ i : ι, (-(1 - α)⁻¹ * ∫ ω in B, X i ω ∂P) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hL_eval : ∀ v : ι → ℝ, L v = -(1 - α)⁻¹ * ∫ ω in B_meas, Z v ω ∂P := by
    intro v
    have hint_sum : ∀ s : Finset ι,
        (∫ ω in B_meas, (∑ i ∈ s, v i * X i ω) ∂P) =
          ∑ i ∈ s, v i * ∫ ω in B_meas, X i ω ∂P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add ((hInt a).const_mul (v a)).integrableOn
          (hint_finset s fun j ↦ (hInt j).const_mul (v j)).integrableOn,
          integral_const_mul, ih]
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    change _ = -(1 - α)⁻¹ * ∫ ω in B_meas, (∑ i : ι, v i * X i ω) ∂P
    rw [hint_sum Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB_int_eq i]
    ring
  have hes_w₀ : cashFlowES P α (Z w₀) = -(1 - α)⁻¹ * ∫ ω in B_meas, Z w₀ ω ∂P := by
    rw [cashFlowES_eq_cond_tail_integral hα (hInt_Z w₀) hnoatom, hB_real, hP_B_meas]
    exact congrArg (-(1 - α)⁻¹ * ·) (setIntegral_congr_set hB_ae)
  have hlower : ∀ w : ι → ℝ,
      cashFlowES P α (Z w₀) + L (w - w₀) ≤ cashFlowES P α (Z w) := by
    intro w
    have hY := hInt_Z w
    let _ : IsProbabilityMeasure (P.map (-Z w)) :=
      (Measure.isProbabilityMeasure_map_iff hY.neg.aemeasurable).mpr ‹_›
    have hmap_id : Integrable id (P.map (-Z w)) :=
      (integrable_map_measure aestronglyMeasurable_id hY.neg.aemeasurable).mpr hY.neg
    set t : ℝ := valueAtRisk (P.map (-Z w)) α
    have hf_int : Integrable (fun ω ↦ -Z w ω - t) P := hY.neg.sub (integrable_const t)
    have hpos_int : Integrable (fun ω ↦ max (-Z w ω - t) 0) P := by
      refine hf_int.norm.mono'
        (hf_int.aestronglyMeasurable.sup aestronglyMeasurable_const) (ae_of_all _ fun ω ↦ ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hind_le : ∫ ω in B_meas, (-Z w ω - t) ∂P ≤ ∫ ω, max (-Z w ω - t) 0 ∂P := by
      rw [← integral_indicator hB_meas]
      refine integral_mono (hf_int.indicator hB_meas) hpos_int fun ω ↦ ?_
      rw [Set.indicator_apply]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hint_map : (∫ x, max (x - t) 0 ∂P.map (-Z w)) = ∫ ω, max (-Z w ω - t) 0 ∂P :=
      integral_map hY.neg.aemeasurable
        ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable
    have hB_split : (∫ ω in B_meas, (-Z w ω - t) ∂P) =
        -(∫ ω in B_meas, Z w ω ∂P) - t * (1 - α) := by
      have hY_on : IntegrableOn (Z w) B_meas P := hY.integrableOn
      have hfun : (fun ω ↦ -Z w ω - t) = (fun ω ↦ (-Z w) ω - t) := rfl
      rw [hfun, integral_sub hY_on.neg (integrableOn_const (by simp))]
      simp only [Pi.neg_apply, integral_neg, setIntegral_const, smul_eq_mul, hP_B_meas,
        mul_comm (1 - α) t]
    have hru := ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hmap_id hα
    rw [rockafellarUryasevObj_apply, hint_map, ← rvExpectedShortfall_apply P α (-Z w),
      ← cashFlowES_apply] at hru
    have hmul : (1 - α)⁻¹ * (-(∫ ω in B_meas, Z w ω ∂P) - t * (1 - α)) ≤
        (1 - α)⁻¹ * ∫ ω, max (-Z w ω - t) 0 ∂P :=
      mul_le_mul_of_nonneg_left (hB_split ▸ hind_le) (inv_nonneg.mpr h1α.le)
    have h1α_ne : 1 - α ≠ 0 := h1α.ne'
    have hcalc : -(1 - α)⁻¹ * ∫ ω in B_meas, Z w ω ∂P =
        t + (1 - α)⁻¹ * (-(∫ ω in B_meas, Z w ω ∂P) - t * (1 - α)) := by
      field_simp [h1α_ne]
      ring
    have hZ_split : (∫ ω in B_meas, Z w ω ∂P) =
        (∫ ω in B_meas, Z w₀ ω ∂P) + ∫ ω in B_meas, Z (w - w₀) ω ∂P := by
      have hfun : Z w = Z w₀ + Z (w - w₀) := by
        ext ω
        simp only [Z, Pi.add_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hfun]
      exact integral_add (hInt_Z w₀).integrableOn (hInt_Z (w - w₀)).integrableOn
    rw [hes_w₀, hL_eval (w - w₀), ← mul_add, ← hZ_split]
    linarith
  have hupper_err : ∀ w : ι → ℝ,
      cashFlowES P α (Z w) - (cashFlowES P α (Z w₀) + L (w - w₀)) ≤
        (1 - α)⁻¹ * ∫ ω,
          {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator (fun ω ↦ ‖w - w₀‖ * S ω) ω ∂P := by
    intro w
    have hYw := hInt_Z w
    have hYwg := hInt_Zg w
    let _ : IsProbabilityMeasure (P.map (-Z w)) :=
      (Measure.isProbabilityMeasure_map_iff hYw.neg.aemeasurable).mpr ‹_›
    have hmap_id : Integrable id (P.map (-Z w)) :=
      (integrable_map_measure aestronglyMeasurable_id hYw.neg.aemeasurable).mpr hYw.neg
    have hru_le := ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj hmap_id hα q₀
    rw [rockafellarUryasevObj_apply, ← rvExpectedShortfall_apply P α (-Z w),
      ← cashFlowES_apply] at hru_le
    have hint_map : (∫ x, max (x - q₀) 0 ∂P.map (-Z w)) = ∫ ω, max (-Z w ω - q₀) 0 ∂P :=
      integral_map hYw.neg.aemeasurable
        ((measurable_id.sub_const q₀).max measurable_const).aestronglyMeasurable
    have hmax_ae : (fun ω ↦ max (-Z w ω - q₀) 0) =ᵐ[P] fun ω ↦ max (-Zg w ω - q₀) 0 := by
      filter_upwards [hZ_ae w] with ω hω
      simp only [hω]
    have hind_ae : B_meas.indicator (fun ω ↦ -Z w ω - q₀) =ᵐ[P]
        B_meas.indicator (fun ω ↦ -Zg w ω - q₀) := by
      filter_upwards [hZ_ae w] with ω hω
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp [hω]
    have hmax_int : Integrable (fun ω ↦ max (-Zg w ω - q₀) 0) P := by
      have hfg : Integrable (fun ω ↦ -Zg w ω - q₀) P := hYwg.neg.sub (integrable_const q₀)
      refine hfg.norm.mono'
        (hfg.aestronglyMeasurable.sup aestronglyMeasurable_const) (ae_of_all _ fun ω ↦ ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hind_int : Integrable (B_meas.indicator (fun ω ↦ -Zg w ω - q₀)) P :=
      ((hYwg.neg.sub (integrable_const q₀)).indicator hB_meas)
    have hbase_eq : cashFlowES P α (Z w₀) + L (w - w₀) =
        q₀ + (1 - α)⁻¹ * ∫ ω, B_meas.indicator (fun ω ↦ -Zg w ω - q₀) ω ∂P := by
      have hZ_split : (∫ ω in B_meas, Z w ω ∂P) =
          (∫ ω in B_meas, Z w₀ ω ∂P) + ∫ ω in B_meas, Z (w - w₀) ω ∂P := by
        have hfun : Z w = Z w₀ + Z (w - w₀) := by
          ext ω
          simp only [Z, Pi.add_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [hfun]
        exact integral_add (hInt_Z w₀).integrableOn (hInt_Z (w - w₀)).integrableOn
      have hB_split : (∫ ω in B_meas, (-Z w ω - q₀) ∂P) =
          -(∫ ω in B_meas, Z w ω ∂P) - q₀ * (1 - α) := by
        have hfun : (fun ω ↦ -Z w ω - q₀) = (fun ω ↦ (-Z w) ω - q₀) := rfl
        rw [hfun, integral_sub hYw.neg.integrableOn (integrableOn_const (by simp))]
        simp only [Pi.neg_apply, integral_neg, setIntegral_const, smul_eq_mul, hP_B_meas,
          mul_comm (1 - α) q₀]
      have h1α_ne : 1 - α ≠ 0 := h1α.ne'
      rw [hes_w₀, hL_eval (w - w₀), ← mul_add, ← hZ_split,
        ← integral_congr_ae hind_ae, integral_indicator hB_meas, hB_split]
      field_simp [h1α_ne]
      ring
    have hint_diff :
        (∫ ω, max (-Zg w ω - q₀) 0 ∂P) - ∫ ω, B_meas.indicator (fun ω ↦ -Zg w ω - q₀) ω ∂P =
          ∫ ω, (max (-Zg w ω - q₀) 0 - B_meas.indicator (fun ω ↦ -Zg w ω - q₀) ω) ∂P :=
      (integral_sub hmax_int hind_int).symm
    have hE_meas : MeasurableSet {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω} :=
      measurableSet_le (continuous_abs.measurable.comp ((hZg_meas w₀).add_const q₀))
        (hS_meas.const_mul _)
    have hE_int : Integrable
        ({ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator (fun ω ↦ ‖w - w₀‖ * S ω)) P :=
      (hS_int.const_mul _).indicator hE_meas
    have hpt_le : ∀ ω,
        max (-Zg w ω - q₀) 0 - B_meas.indicator (fun ω ↦ -Zg w ω - q₀) ω ≤
          {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator (fun ω ↦ ‖w - w₀‖ * S ω) ω := by
      intro ω
      have hdelta : |Zg w ω - Zg w₀ ω| ≤ ‖w - w₀‖ * S ω := by
        have hsub : Zg w ω - Zg w₀ ω = ∑ j : ι, (w j - w₀ j) * gX j ω := by
          simp only [Zg, ← Finset.sum_sub_distrib, sub_mul]
        rw [hsub]
        calc |∑ j : ι, (w j - w₀ j) * gX j ω|
            ≤ ∑ j : ι, |(w j - w₀ j) * gX j ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : ι, |w j - w₀ j| * |gX j ω| := by
              refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ ∑ j : ι, ‖w - w₀‖ * |gX j ω| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj : |w j - w₀ j| ≤ ‖w - w₀‖ := by
                simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (w - w₀) j
              exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
          _ = ‖w - w₀‖ * S ω := by rw [← Finset.mul_sum]
      have hdelta_le : Zg w ω - Zg w₀ ω ≤ ‖w - w₀‖ * S ω := (le_abs_self _).trans hdelta
      have hneg_delta_le : -(Zg w ω - Zg w₀ ω) ≤ ‖w - w₀‖ * S ω :=
        (neg_le_abs _).trans hdelta
      have hnormS_nn : 0 ≤ ‖w - w₀‖ * S ω := mul_nonneg (norm_nonneg _) (hS_nn ω)
      by_cases hBω : ω ∈ B_meas
      · have hle0 : Zg w₀ ω ≤ -q₀ := hBω
        rw [Set.indicator_of_mem hBω]
        by_cases hw_le : Zg w ω + q₀ ≤ 0
        · have hdiff0 : max (-Zg w ω - q₀) 0 - (-Zg w ω - q₀) = 0 := by
            rw [max_eq_left (by linarith)]
            ring
          have hind_nn : 0 ≤
              {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator (fun ω ↦ ‖w - w₀‖ * S ω) ω :=
            Set.indicator_nonneg (fun _ _ ↦ hnormS_nn) _
          linarith
        · push Not at hw_le
          have hmem : ω ∈ {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω} := by
            rw [mem_ofPred_eq, abs_of_nonpos (by linarith)]
            linarith
          rw [Set.indicator_of_mem hmem, max_eq_right (by linarith)]
          linarith
      · have hgt0 : -q₀ < Zg w₀ ω := not_le.mp hBω
        rw [Set.indicator_of_notMem hBω, sub_zero]
        by_cases hw_nn : 0 ≤ Zg w ω + q₀
        · rw [max_eq_right (by linarith)]
          exact Set.indicator_nonneg (fun _ _ ↦ hnormS_nn) _
        · push Not at hw_nn
          have hmem : ω ∈ {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω} := by
            rw [mem_ofPred_eq, abs_of_pos (by linarith)]
            linarith
          rw [Set.indicator_of_mem hmem, max_eq_left (by linarith)]
          linarith
    have hint_le :
        ∫ ω, (max (-Zg w ω - q₀) 0 - B_meas.indicator (fun ω ↦ -Zg w ω - q₀) ω) ∂P ≤
          ∫ ω, {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator (fun ω ↦ ‖w - w₀‖ * S ω) ω ∂P :=
      integral_mono (hmax_int.sub hind_int) hE_int hpt_le
    rw [hint_map, integral_congr_ae hmax_ae] at hru_le
    rw [hbase_eq]
    have hdiff_le : cashFlowES P α (Z w) - (q₀ + (1 - α)⁻¹ *
        ∫ ω, B_meas.indicator (fun ω ↦ -Zg w ω - q₀) ω ∂P) ≤
        (1 - α)⁻¹ *
          ((∫ ω, max (-Zg w ω - q₀) 0 ∂P) -
            ∫ ω, B_meas.indicator (fun ω ↦ -Zg w ω - q₀) ω ∂P) := by
      linarith
    rw [hint_diff] at hdiff_le
    exact hdiff_le.trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h1α.le))
  rw [hasFDerivAt_iff_tendsto]
  let F : (ι → ℝ) → Ω → ℝ := fun w ω ↦
    {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator S ω
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) P := by
    refine Eventually.of_forall fun w ↦ ?_
    have hEm : MeasurableSet {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω} :=
      measurableSet_le (continuous_abs.measurable.comp ((hZg_meas w₀).add_const q₀))
        (hS_meas.const_mul _)
    exact (hS_meas.indicator hEm).aestronglyMeasurable
  have hF_bound : ∀ᶠ w in 𝓝 w₀, ∀ᵐ ω ∂P, ‖F w ω‖ ≤ S ω := by
    refine Eventually.of_forall fun w ↦ ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hS_nn _) _)]
    change {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator S ω ≤ S ω
    rw [Set.indicator_apply]
    split_ifs
    · exact le_rfl
    · exact hS_nn ω
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun w ↦ F w ω) (𝓝 w₀) (𝓝 (0 : ℝ)) := by
    have hae_ne : ∀ᵐ ω ∂P, Zg w₀ ω ≠ -q₀ := by
      change P {ω | ¬ (Zg w₀ ω ≠ -q₀)} = 0
      simpa using hnoatom_g
    refine hae_ne.mono fun ω hω ↦ ?_
    have hpos_gap : 0 < |Zg w₀ ω + q₀| := abs_pos.mpr (by intro h; apply hω; linarith)
    refine tendsto_const_nhds.congr' ?_
    by_cases hS0 : S ω = 0
    · refine Eventually.of_forall fun w ↦ ?_
      have hnot : ω ∉ {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω} := by
        simp [hS0, not_le.mpr hpos_gap]
      simp [F, Set.indicator_of_notMem hnot]
    · have hS_pos : 0 < S ω := lt_of_le_of_ne (hS_nn ω) (Ne.symm hS0)
      let δ : ℝ := |Zg w₀ ω + q₀| / S ω
      have hδ_pos : 0 < δ := div_pos hpos_gap hS_pos
      filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos] with w hw
      have hlt : ‖w - w₀‖ * S ω < |Zg w₀ ω + q₀| := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        calc ‖w - w₀‖ * S ω < δ * S ω := mul_lt_mul_of_pos_right hw hS_pos
          _ = |Zg w₀ ω + q₀| := div_mul_cancel₀ _ hS_pos.ne'
      have hnot : ω ∉ {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω} := not_le.mpr hlt
      simp [F, Set.indicator_of_notMem hnot]
  have hlim_int : Tendsto (fun w ↦ (1 - α)⁻¹ * ∫ ω, F w ω ∂P) (𝓝 w₀) (𝓝 (0 : ℝ)) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence S hF_meas hF_bound hS_int hF_lim
    simpa only [integral_zero, mul_zero] using hdct.const_mul (1 - α)⁻¹
  refine squeeze_zero (fun w ↦ by positivity) (fun w ↦ ?_) hlim_int
  have hport_rw : portfolioRisk (cashFlowES P α) X w = cashFlowES P α (Z w) :=
    portfolioRisk_apply (cashFlowES P α) X w
  have hport0_rw : portfolioRisk (cashFlowES P α) X w₀ = cashFlowES P α (Z w₀) :=
    portfolioRisk_apply (cashFlowES P α) X w₀
  have hL_rw : (∑ i : ι, (-(1 - α)⁻¹ * ∫ ω in B, X i ω ∂P) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) (w - w₀) = L (w - w₀) := rfl
  rw [hport_rw, hport0_rw, hL_rw]
  have hnonneg_diff : 0 ≤ cashFlowES P α (Z w) - cashFlowES P α (Z w₀) - L (w - w₀) := by
    linarith [hlower w]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_diff]
  by_cases hw : w = w₀
  · subst hw
    simp only [sub_self, norm_zero, inv_zero, zero_mul]
    exact mul_nonneg (inv_nonneg.mpr h1α.le)
      (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hS_nn _) _)
  · have hnw_pos : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    have hind_smul : {ω | |Zg w₀ ω + q₀| ≤ ‖w - w₀‖ * S ω}.indicator (fun ω ↦ ‖w - w₀‖ * S ω) =
        fun ω ↦ ‖w - w₀‖ * F w ω := by
      ext ω
      dsimp only [F]
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> ring
    have hup := hupper_err w
    rw [hind_smul, integral_const_mul] at hup
    have hmul : ‖w - w₀‖⁻¹ * (cashFlowES P α (Z w) - cashFlowES P α (Z w₀) - L (w - w₀)) ≤
        ‖w - w₀‖⁻¹ * ((1 - α)⁻¹ * (‖w - w₀‖ * ∫ ω, F w ω ∂P)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnw_pos.le)
    refine hmul.trans_eq ?_
    field_simp [hnw_pos.ne']

/-- Cash-flow Value-at-Risk never exceeds cash-flow Expected Shortfall for integrable cash flows
at `α ∈ (0, 1)`. -/
theorem cashFlowVaR_le_cashFlowES {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ}
    (hX : Integrable X P) :
    cashFlowVaR P α X ≤ cashFlowES P α X := by
  let _ : IsProbabilityMeasure (P.map (-X)) :=
    (Measure.isProbabilityMeasure_map_iff hX.neg.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map (-X)) :=
    (integrable_map_measure aestronglyMeasurable_id hX.neg.aemeasurable).mpr hX.neg
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, cashFlowES_apply, rvExpectedShortfall_apply]
  exact ProbabilityTheory.valueAtRisk_le_expectedShortfall hid hα

private lemma ex_witness_quantile (τ : ℝ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    ((uniformOn (Set.univ : Set (Fin 2))).map
      (-(fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1))).quantile τ =
      if τ ≤ 1 / 2 then -1 else 1 := by
  let P : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
  change (P.map (-X)).quantile τ = if τ ≤ 1 / 2 then -1 else 1
  rw [TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff (-X) hτ, Fintype.card_fin]
  split_ifs with hle
  · refine ⟨?_, ?_⟩
    · have hlt : (Finset.univ.filter fun i : Fin 2 ↦ (-X) i < -1) = ∅ := by
        ext i; fin_cases i <;> simp [X]
      rw [hlt, Finset.card_empty]
      simpa using hτ.1
    · have hle_set : (Finset.univ.filter fun i : Fin 2 ↦ (-X) i ≤ -1) = {1} := by
        ext i; fin_cases i <;> simp [X]
      rw [hle_set, Finset.card_singleton]
      norm_num; exact hle
  · push Not at hle
    refine ⟨?_, ?_⟩
    · have hlt : (Finset.univ.filter fun i : Fin 2 ↦ (-X) i < 1) = {1} := by
        ext i; fin_cases i <;> simp [X]
      rw [hlt, Finset.card_singleton]
      norm_num; exact hle
    · have hle_set : (Finset.univ.filter fun i : Fin 2 ↦ (-X) i ≤ 1) = Finset.univ := by
        ext i; fin_cases i <;> simp [X]
      rw [hle_set, Finset.card_univ, Fintype.card_fin]
      norm_num; exact hτ.2.le

/-- Explicit finite counterexample refuting the reversed inequality `ES_α(X) ≤ VaR_α(X)` on line
349 of the paper: on `Fin 2` with uniform probability measure and `X = ![(-1), 1]`,
`VaR_{1/2}(X) = -1 < 1 = ES_{1/2}(X)`. -/
theorem cashFlowVaR_lt_cashFlowES_witness :
    let P : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    let X : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    cashFlowVaR P (1 / 2) X = -1 ∧ cashFlowES P (1 / 2) X = 1 ∧
      cashFlowVaR P (1 / 2) X < cashFlowES P (1 / 2) X := by
  dsimp only
  let P : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
  have hvar : cashFlowVaR P (1 / 2) X = -1 := by
    rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply,
      ex_witness_quantile (1 / 2) ⟨by norm_num, by norm_num⟩]
    simp
  have hes : cashFlowES P (1 / 2) X = 1 := by
    rw [cashFlowES_apply, rvExpectedShortfall_apply, expectedShortfall_apply]
    have hcongr : ∫ τ in Set.Ioo (1 / 2 : ℝ) 1, (P.map (-X)).quantile τ =
        ∫ τ in Set.Ioo (1 / 2 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [ex_witness_quantile τ ⟨by linarith [hτ.1], hτ.2⟩,
        ite_eq_right (not_le.mpr hτ.1)]
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hlt : cashFlowVaR P (1 / 2) X < cashFlowES P (1 / 2) X := by
    rw [hvar, hes]
    norm_num
  exact ⟨hvar, hes, hlt⟩

/-- Almost-everywhere monotonicity of cash-flow Expected Shortfall: `X ≤ᵐ[P] Y` implies
`ES_α(Y) ≤ ES_α(X)` on integrable cash flows for `α ∈ (0, 1)`. -/
theorem cashFlowES_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (hXY : X ≤ᵐ[P] Y) :
    cashFlowES P α Y ≤ cashFlowES P α X := by
  rw [cashFlowES_apply, cashFlowES_apply]
  exact ProbabilityTheory.rvExpectedShortfall_mono_ae hα hY.neg hX.neg
    (hXY.mono fun _ hω ↦ neg_le_neg hω)

/-- First-order stochastic dominance monotonicity of cash-flow Expected Shortfall: if
`P(Y ≤ z) ≤ P(X ≤ z)` for all `z : ℝ`, then `ES_α(Y) ≤ ES_α(X)` for integrable `X, Y` and
`α ∈ (0, 1)`. -/
theorem cashFlowES_mono_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hcdf : ∀ z : ℝ, P.real {ω | Y ω ≤ z} ≤ P.real {ω | X ω ≤ z}) :
    cashFlowES P α Y ≤ cashFlowES P α X := by
  let _ : IsProbabilityMeasure (P.map (-Y)) :=
    (Measure.isProbabilityMeasure_map_iff hY.neg.aemeasurable).mpr ‹_›
  let _ : IsProbabilityMeasure (P.map (-X)) :=
    (Measure.isProbabilityMeasure_map_iff hX.neg.aemeasurable).mpr ‹_›
  have hdom : IsStochasticallyDominated (P.map (-Y)) (P.map (-X)) := by
    rw [isStochasticallyDominated_map_iff_measureReal_Ioi_le P hY.neg.aemeasurable
      hX.neg.aemeasurable]
    intro c
    have hpreY : {ω | c < (-Y) ω} = Y ⁻¹' Iio (-c) := by
      ext ω
      simp only [mem_ofPred_eq, Pi.neg_apply, mem_preimage, mem_Iio]
      exact lt_neg
    have hpreX : {ω | c < (-X) ω} = X ⁻¹' Iio (-c) := by
      ext ω
      simp only [mem_ofPred_eq, Pi.neg_apply, mem_preimage, mem_Iio]
      exact lt_neg
    change P.real {ω | c < (-Y) ω} ≤ P.real {ω | c < (-X) ω}
    rw [hpreY, hpreX, measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Iio,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iio,
      ← measureReal_def, ← measureReal_def,
      Measure.measureReal_Iio_le_iff_forall_cdf_le]
    intro y hy
    rw [Measure.cdf_map P Y hY.aemeasurable y]
    calc P.real (Y ⁻¹' Iic y)
        = P.real {ω | Y ω ≤ y} := rfl
      _ ≤ P.real {ω | X ω ≤ y} := hcdf y
      _ = (P.map X).real (Iic y) := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic]
          rfl
      _ ≤ (P.map X).real (Iio (-c)) := measureReal_mono (Iic_subset_Iio.mpr hy)
  rw [cashFlowES_apply, cashFlowES_apply]
  exact ProbabilityTheory.rvExpectedShortfall_le_of_isStochasticallyDominated hY.neg hX.neg hdom
    ⟨hα.1.le, hα.2⟩

/-- Subadditivity of cash-flow Expected Shortfall on integrable cash flows for `α ∈ (0, 1)`. -/
theorem cashFlowES_subadditive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    cashFlowES P α (X + Y) ≤ cashFlowES P α X + cashFlowES P α Y := by
  rw [cashFlowES_apply, cashFlowES_apply, cashFlowES_apply, neg_add]
  exact ProbabilityTheory.rvExpectedShortfall_add_le hα hX.neg hY.neg

/-- Positive homogeneity of cash-flow Expected Shortfall on integrable cash flows for `h > 0`
and `α ∈ (0, 1)`. -/
theorem cashFlowES_posHom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P) {h : ℝ} (hh : 0 < h) :
    cashFlowES P α (h • X) = h * cashFlowES P α X := by
  have hneg : -(h • X) = h • (-X) := by ext ω; simp
  rw [cashFlowES_apply, cashFlowES_apply, hneg]
  exact ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg hα hX.neg hh.le

/-- Cash-flow translation invariance of Expected Shortfall on integrable cash flows for
`α ∈ (0, 1)`: `ES_α(X + h) = ES_α(X) - h`. -/
theorem cashFlowES_transInv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P) (h : ℝ) :
    cashFlowES P α (fun ω ↦ X ω + h) = cashFlowES P α X - h := by
  have hneg : -(fun ω ↦ X ω + h) = fun ω ↦ (-X) ω + (-h) := by
    ext ω; simp only [Pi.neg_apply]; ring
  rw [cashFlowES_apply, cashFlowES_apply, hneg,
    ProbabilityTheory.rvExpectedShortfall_add_const hα hX.neg (-h)]
  ring

/-- Law invariance of cash-flow Expected Shortfall: equal cumulative distribution functions under
`P` imply equal `ES_α`. -/
theorem cashFlowES_lawInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hcdf : ∀ z : ℝ, P.real {ω | X ω ≤ z} = P.real {ω | Y ω ≤ z}) :
    cashFlowES P α X = cashFlowES P α Y :=
  le_antisymm
    (cashFlowES_mono_cdf hα hY hX fun z ↦ le_of_eq (hcdf z))
    (cashFlowES_mono_cdf hα hX hY fun z ↦ le_of_eq (hcdf z).symm)

/-- Cash-flow coherence of Expected Shortfall on `P`-integrable cash flows for `α ∈ (0, 1)`. -/
theorem cashFlowES_isCashFlowCoherent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsCashFlowCoherent P {X : Ω → ℝ | Integrable X P} (cashFlowES P α) := by
  rw [isCashFlowCoherent_iff, isCashFlowMonotone_iff, isSubadditive_iff,
    isPosHomogeneous_iff, isCashFlowTranslationInvariant_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX Y hY hXY
    exact cashFlowES_mono_ae hα hX hY hXY
  · intro X hX Y hY
    exact cashFlowES_subadditive hα hX hY
  · intro X hX h hh
    exact cashFlowES_posHom hα hX hh
  · intro X hX h
    exact cashFlowES_transInv hα hX h

end ExpectedShortfallProps

/-! ### Section 5: Combining ES and VaR -/

section CombiningESAndVaR

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mixed VaR--ES capital allocation (Section 5): allocates proportional to Expected Shortfall
Euler allocation scaled to match total portfolio VaR:
`ρ_{VaR-ES}(Xᵢ, X) = ES_α(Xᵢ, X) * (VaR_α(X) / ES_α(X))`. -/
noncomputable def mixedVaRESAllocation (P : Measure Ω) (α : ℝ) (X : ι → Ω → ℝ) (i : ι) : ℝ :=
  eulerAllocation (cashFlowES P α) X i *
    (cashFlowVaR P α (portfolio X) / cashFlowES P α (portfolio X))

/-- Definitional equality for `mixedVaRESAllocation`. -/
lemma mixedVaRESAllocation_def (P : Measure Ω) (α : ℝ) :
    mixedVaRESAllocation P α = fun (X : ι → Ω → ℝ) (i : ι) ↦
      eulerAllocation (cashFlowES P α) X i *
        (cashFlowVaR P α (portfolio X) / cashFlowES P α (portfolio X)) := by
  unfold mixedVaRESAllocation; rfl

/-- Pointwise evaluation of `mixedVaRESAllocation`. -/
@[simp] lemma mixedVaRESAllocation_apply (P : Measure Ω) (α : ℝ) (X : ι → Ω → ℝ) (i : ι) :
    mixedVaRESAllocation P α X i =
      eulerAllocation (cashFlowES P α) X i *
        (cashFlowVaR P α (portfolio X) / cashFlowES P α (portfolio X)) := by
  unfold mixedVaRESAllocation; rfl

/-- Full allocation property of the mixed VaR--ES rule: for `α ∈ (0, 1)` and `P`-integrable
`portfolio X`, the allocations sum to total portfolio Value-at-Risk `VaR_α(X)` whenever
`portfolioRisk (cashFlowES P α) X` is differentiable at unit weights and `ES_α(X) ≠ 0`. -/
theorem mixedVaRESAllocation_full {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {X : ι → Ω → ℝ}
    (hInt : Integrable (portfolio X) P)
    (hdiff : DifferentiableAt ℝ (portfolioRisk (cashFlowES P α) X) (fun _ ↦ 1))
    (hes0 : cashFlowES P α (portfolio X) ≠ 0) :
    ∑ i : ι, mixedVaRESAllocation P α X i = cashFlowVaR P α (portfolio X) := by
  have hpos : IsPosHomogeneous {Y : Ω → ℝ | Integrable Y P} (cashFlowES P α) :=
    isPosHomogeneous_iff.mpr fun _ hY _ hh ↦ cashFlowES_posHom hα hY hh
  simp only [mixedVaRESAllocation_apply, ← Finset.sum_mul]
  rw [euler_full_allocation hpos hInt hdiff, mul_div_cancel₀ _ hes0]

/-- Asset RORAC under the mixed VaR--ES allocation equals ES-allocated RORAC multiplied by the
portfolio ratio `ES_α(X) / VaR_α(X)`. -/
theorem mixedVaRES_allocatedRorac_eq {P : Measure Ω} {α : ℝ} {X : ι → Ω → ℝ} (i : ι)
    (hvar0 : cashFlowVaR P α (portfolio X) ≠ 0)
    (hes0 : cashFlowES P α (portfolio X) ≠ 0) :
    allocatedRorac P (mixedVaRESAllocation P α) X i =
      allocatedRorac P (eulerAllocation (cashFlowES P α)) X i *
        (cashFlowES P α (portfolio X) / cashFlowVaR P α (portfolio X)) := by
  simp only [allocatedRorac_apply, mixedVaRESAllocation_apply]
  field_simp

/-- Two assets have equal allocated RORAC under `mixedVaRESAllocation` if and only if they have
equal allocated RORAC under ES Euler allocation. -/
theorem mixedVaRES_rorac_equal_iff_es {P : Measure Ω} {α : ℝ} {X : ι → Ω → ℝ} (i j : ι)
    (hvar0 : cashFlowVaR P α (portfolio X) ≠ 0)
    (hes0 : cashFlowES P α (portfolio X) ≠ 0) :
    allocatedRorac P (mixedVaRESAllocation P α) X i =
        allocatedRorac P (mixedVaRESAllocation P α) X j ↔
      allocatedRorac P (eulerAllocation (cashFlowES P α)) X i =
        allocatedRorac P (eulerAllocation (cashFlowES P α)) X j := by
  rw [mixedVaRES_allocatedRorac_eq i hvar0 hes0, mixedVaRES_allocatedRorac_eq j hvar0 hes0]
  exact mul_left_inj' (div_ne_zero hes0 hvar0)

/-- In a two-asset portfolio satisfying ES full allocation and equal mixed VaR--ES RORACs, the
common asset RORAC equals the total portfolio VaR RORAC (Figures 1--3 crossing point). -/
theorem mixedVaRES_rorac_equal_eq_portfolio {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {W : Fin 2 → Ω → ℝ}
    (hInt0 : Integrable (W 0) P) (hInt1 : Integrable (W 1) P)
    (hes_diff : DifferentiableAt ℝ (portfolioRisk (cashFlowES P α) W) (fun _ ↦ 1))
    (hvar0 : cashFlowVaR P α (portfolio W) ≠ 0)
    (hes0 : cashFlowES P α (portfolio W) ≠ 0)
    (hmix0 : mixedVaRESAllocation P α W 0 ≠ 0)
    (hmix1 : mixedVaRESAllocation P α W 1 ≠ 0)
    (heq : allocatedRorac P (mixedVaRESAllocation P α) W 0 =
      allocatedRorac P (mixedVaRESAllocation P α) W 1) :
    allocatedRorac P (mixedVaRESAllocation P α) W 0 =
      portfolioRorac P (cashFlowVaR P α) (portfolio W) := by
  have hp : portfolio W = W 0 + W 1 := by
    ext ω; simp [portfolio_apply, Fin.sum_univ_two]
  have hIntPort : Integrable (portfolio W) P := by
    rw [hp]
    exact hInt0.add hInt1
  have hfull : mixedVaRESAllocation P α W 0 + mixedVaRESAllocation P α W 1 =
      cashFlowVaR P α (portfolio W) := by
    have h := mixedVaRESAllocation_full hα hIntPort hes_diff hes0
    rwa [Fin.sum_univ_two] at h
  have hport_int : (∫ ω, portfolio W ω ∂P) = (∫ ω, W 0 ω ∂P) + ∫ ω, W 1 ω ∂P := by
    rw [hp, Pi.add_def, integral_add hInt0 hInt1]
  simp only [allocatedRorac_apply] at heq ⊢
  rw [portfolioRorac_apply, hport_int]
  set r : ℝ := (∫ ω, W 0 ω ∂P) / mixedVaRESAllocation P α W 0
  have hE0 : (∫ ω, W 0 ω ∂P) = r * mixedVaRESAllocation P α W 0 := by
    dsimp only [r]
    field_simp [hmix0]
  have hE1 : (∫ ω, W 1 ω ∂P) = r * mixedVaRESAllocation P α W 1 := by
    rw [heq]
    field_simp [hmix1]
  rw [hE0, hE1, ← mul_add, hfull, mul_div_cancel_right₀ _ hvar0]

private lemma exists_Ioo_gt_of_hasDerivAt_neg {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d 0) (hd : d < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε, g h < g 0 := by
  have hslope := hg.neg.tendsto_slope_zero
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 {0}ᶜ, 0 < h⁻¹ • ((-g) h - (-g) 0) := by
    simpa using hslope.eventually (Ioi_mem_nhds (neg_pos.mpr hd))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun h hh ↦ ?_⟩
  have hmem : h ∈ Metric.ball (0 : ℝ) ε ∩ ({0}ᶜ : Set ℝ) := by
    refine ⟨?_, ne_of_gt hh.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hh.2
  have hpos : 0 < h⁻¹ * (-g h - -g 0) := by
    simpa [smul_eq_mul] using hball hmem
  have hdiff_pos : 0 < -g h - -g 0 := by
    have := mul_pos hh.1 hpos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hh.1), one_mul] at this
  linarith

/-- Conflict of interest when combining VaR for total portfolio evaluation with ES for capital
allocation (Section 5, Figures 1--3): in a two-asset portfolio `W = ![u • X₁, (1 - u) • X₂]`
(`u ∈ (0, 1)`) where both assets have the same positive expected return `μ > 0`, asset 1 has
smaller ES Euler allocation per unit weight than asset 2, and asset 1 has larger VaR Euler
allocation per unit weight than asset 2, asset 1 enjoys a strictly higher mixed RORAC than both
the portfolio and asset 2, yet increasing the weight of asset 1 (reducing the weight of the
lowest-RORAC asset 2) strictly decreases the portfolio VaR RORAC, refuting RORAC compatibility. -/
theorem mixedVaRES_conflict_of_interest {P : Measure Ω} [IsProbabilityMeasure P]
    {α u : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X₁ X₂ : Ω → ℝ}
    (hInt1 : Integrable X₁ P) (hInt2 : Integrable X₂ P)
    (hmean_eq : (∫ ω, X₁ ω ∂P) = ∫ ω, X₂ ω ∂P)
    (hmean_pos : 0 < ∫ ω, X₁ ω ∂P)
    (hvar_diff : DifferentiableAt ℝ
      (portfolioRisk (cashFlowVaR P α) ![u • X₁, (1 - u) • X₂]) (fun _ ↦ 1))
    (hes_diff : DifferentiableAt ℝ
      (portfolioRisk (cashFlowES P α) ![u • X₁, (1 - u) • X₂]) (fun _ ↦ 1))
    (hvar_pos : 0 < cashFlowVaR P α (portfolio ![u • X₁, (1 - u) • X₂]))
    (hes_pos : 0 < cashFlowES P α (portfolio ![u • X₁, (1 - u) • X₂]))
    (hes0_pos : 0 < eulerAllocation (cashFlowES P α) ![u • X₁, (1 - u) • X₂] 0)
    (hes_order : eulerAllocation (cashFlowES P α) ![u • X₁, (1 - u) • X₂] 0 / u <
      eulerAllocation (cashFlowES P α) ![u • X₁, (1 - u) • X₂] 1 / (1 - u))
    (hvar_order : eulerAllocation (cashFlowVaR P α) ![u • X₁, (1 - u) • X₂] 1 / (1 - u) <
      eulerAllocation (cashFlowVaR P α) ![u • X₁, (1 - u) • X₂] 0 / u) :
    let W : Fin 2 → Ω → ℝ := ![u • X₁, (1 - u) • X₂]
    allocatedRorac P (mixedVaRESAllocation P α) W 1 <
        portfolioRorac P (cashFlowVaR P α) (portfolio W) ∧
      portfolioRorac P (cashFlowVaR P α) (portfolio W) <
        allocatedRorac P (mixedVaRESAllocation P α) W 0 ∧
      ¬ IsRoracCompatible P (cashFlowVaR P α) (mixedVaRESAllocation P α) W 0 := by
  dsimp only
  set W : Fin 2 → Ω → ℝ := ![u • X₁, (1 - u) • X₂]
  set μ : ℝ := ∫ ω, X₁ ω ∂P
  set var_tot : ℝ := cashFlowVaR P α (portfolio W)
  set es_tot : ℝ := cashFlowES P α (portfolio W)
  set e₀ : ℝ := eulerAllocation (cashFlowES P α) W 0
  set e₁ : ℝ := eulerAllocation (cashFlowES P α) W 1
  set v₀ : ℝ := eulerAllocation (cashFlowVaR P α) W 0
  set v₁ : ℝ := eulerAllocation (cashFlowVaR P α) W 1
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hport : portfolio W = u • X₁ + (1 - u) • X₂ := by
    ext ω; simp [W, portfolio_apply, Fin.sum_univ_two]
  have hIntW : Integrable (portfolio W) P := by
    rw [hport]
    exact (hInt1.smul u).add (hInt2.smul (1 - u))
  have hpos_es : IsPosHomogeneous {Y : Ω → ℝ | Integrable Y P} (cashFlowES P α) :=
    isPosHomogeneous_iff.mpr fun _ hY _ hh ↦ cashFlowES_posHom hα hY hh
  have hpos_var : IsPosHomogeneous {Y : Ω → ℝ | AEMeasurable Y P} (cashFlowVaR P α) :=
    isPosHomogeneous_iff.mpr fun Y hY _ hh ↦ cashFlowVaR_posHom hα Y hY hh
  have hfull_es : e₀ + e₁ = es_tot := by
    have h := euler_full_allocation hpos_es hIntW hes_diff
    rwa [Fin.sum_univ_two] at h
  have hfull_var : v₀ + v₁ = var_tot := by
    have h := euler_full_allocation hpos_var hIntW.aemeasurable hvar_diff
    rwa [Fin.sum_univ_two] at h
  have he_cross : e₀ * (1 - u) < e₁ * u :=
    (div_lt_div_iff₀ hu0 hu1).mp hes_order
  have he₀_lt : e₀ < u * es_tot := by nlinarith
  have he₁_gt : (1 - u) * es_tot < e₁ := by nlinarith
  have he₁_pos : 0 < e₁ := by nlinarith [mul_pos hu1 hes_pos]
  have hv_cross : v₁ * u < v₀ * (1 - u) :=
    (div_lt_div_iff₀ hu1 hu0).mp hvar_order
  have hv₀_gt : u * var_tot < v₀ := by nlinarith
  have hEW0 : (∫ ω, W 0 ω ∂P) = u * μ := by
    simp only [W, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, integral_const_mul, μ]
  have hEW1 : (∫ ω, W 1 ω ∂P) = (1 - u) * μ := by
    simp only [W, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul,
      integral_const_mul, hmean_eq, μ]
  have hEW : (∫ ω, portfolio W ω ∂P) = μ := by
    rw [hport, Pi.add_def, integral_add (hInt1.smul u) (hInt2.smul (1 - u))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hmean_eq, μ]
    ring
  have hrorac1_lt :
      allocatedRorac P (mixedVaRESAllocation P α) W 1 <
        portfolioRorac P (cashFlowVaR P α) (portfolio W) := by
    rw [allocatedRorac_apply, portfolioRorac_apply, mixedVaRESAllocation_apply, hEW1, hEW]
    change (1 - u) * μ / (e₁ * (var_tot / es_tot)) < μ / var_tot
    rw [div_lt_div_iff₀ (mul_pos he₁_pos (div_pos hvar_pos hes_pos)) hvar_pos]
    have hmul : ((1 - u) * μ) * var_tot = (μ * (var_tot / es_tot)) * ((1 - u) * es_tot) := by
      field_simp
    have hfactor_pos : 0 < μ * (var_tot / es_tot) :=
      mul_pos hmean_pos (div_pos hvar_pos hes_pos)
    nlinarith
  have hrorac0_gt :
      portfolioRorac P (cashFlowVaR P α) (portfolio W) <
        allocatedRorac P (mixedVaRESAllocation P α) W 0 := by
    rw [allocatedRorac_apply, portfolioRorac_apply, mixedVaRESAllocation_apply, hEW0, hEW]
    change μ / var_tot < u * μ / (e₀ * (var_tot / es_tot))
    rw [div_lt_div_iff₀ hvar_pos (mul_pos hes0_pos (div_pos hvar_pos hes_pos))]
    have hmul : (u * μ) * var_tot = (μ * (var_tot / es_tot)) * (u * es_tot) := by
      field_simp
    have hfactor_pos : 0 < μ * (var_tot / es_tot) :=
      mul_pos hmean_pos (div_pos hvar_pos hes_pos)
    nlinarith
  refine ⟨hrorac1_lt, hrorac0_gt, fun hcompat ↦ ?_⟩
  rcases (isRoracCompatible_iff.mp hcompat) hrorac0_gt with ⟨ε₁, hε₁, hinc⟩
  have hIntW0 : Integrable (W 0) P := by
    simpa [W] using hInt1.smul u
  have hderiv := hasDerivAt_portfolioRorac_add_smul_asset hvar_diff hIntW hIntW0 (ne_of_gt hvar_pos)
  have hd_neg :
      ((∫ ω, W 0 ω ∂P) * cashFlowVaR P α (portfolio W) -
        (∫ ω, portfolio W ω ∂P) * eulerAllocation (cashFlowVaR P α) W 0) /
        cashFlowVaR P α (portfolio W) ^ 2 < 0 := by
    rw [hEW0, hEW]
    change (u * μ * var_tot - μ * v₀) / var_tot ^ 2 < 0
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hvar_pos)
  rcases exists_Ioo_gt_of_hasDerivAt_neg hderiv hd_neg with ⟨ε₂, hε₂, hdec⟩
  simp only [zero_smul, add_zero] at hdec
  set h : ℝ := min (ε₁ / 2) (ε₂ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hε₁) (half_pos hε₂)
  have hh1 : h ∈ Set.Ioo (0 : ℝ) ε₁ :=
    ⟨hh_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)⟩
  have hh2 : h ∈ Set.Ioo (0 : ℝ) ε₂ :=
    ⟨hh_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩
  exact lt_asymm (hinc h hh1) (hdec h hh2)

end CombiningESAndVaR

end Papers.arxiv_2405_00606
