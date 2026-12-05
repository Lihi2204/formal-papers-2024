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
public import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2405_00606.EulerAllocation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic

/-!
# Smoothness Formula for Value-at-Risk Euler Capital Allocation

This module formalizes Equation `(1)` of Lars Holden, *Some properties of Euler
capital allocation* (`arXiv:2405.00606v1`, Section 3):
`VaR_α(X_i, X) = -E{X_i | X = -VaR_α(X)}` under continuous joint density smoothness and
integrable slice domination.

1. `condExpGivenJointDensity g x` defines the density-induced conditional expectation, verified
   against `∫_{X ∈ B} Y dP` on bounded Borel sets `B` (`setIntegral_eq_condExpGivenJointDensity`).
2. `hasDerivAt_cashFlowVaR_add_smul_eq_neg_condExp` and `eulerAllocation_cashFlowVaR_eq_neg_condExp`
   prove Equation `(1)` via `hasFDerivAt_integral_of_dominated_loc_of_lip` and a two-ray squeeze.
3. `indepGaussian_smoothVaR_witness` verifies all smoothness, domination, marginal positivity,
   and differentiability hypotheses on independent `gaussianReal 0 1` assets.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2405_00606

/-! ### Density-Induced Conditional Expectation -/

section CondExpDensity

/-- Conditional expectation `E[Y | X = x]` induced by a joint density `g(y, x)` of `(Y, X)`:
`(∫ y, y * g (y, x)) / (∫ y, g (y, x))`. -/
noncomputable def condExpGivenJointDensity (g : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y : ℝ, y * g (y, x)) / (∫ y : ℝ, g (y, x))

/-- Definitional equality for `condExpGivenJointDensity`. -/
lemma condExpGivenJointDensity_def (g : ℝ × ℝ → ℝ) :
    condExpGivenJointDensity g = fun x ↦ (∫ y : ℝ, y * g (y, x)) / (∫ y : ℝ, g (y, x)) := by
  unfold condExpGivenJointDensity; rfl

/-- Pointwise evaluation of `condExpGivenJointDensity`. -/
@[simp] lemma condExpGivenJointDensity_apply (g : ℝ × ℝ → ℝ) (x : ℝ) :
    condExpGivenJointDensity g x = (∫ y : ℝ, y * g (y, x)) / (∫ y : ℝ, g (y, x)) := by
  unfold condExpGivenJointDensity; rfl

private lemma integrable_joint_of_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X)
    {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p) (hg_cont : Continuous g)
    (hmap : P.map (fun ω ↦ (Y ω, X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p))) :
    Integrable g (volume.prod volume) := by
  have hfin : (∫⁻ p : ℝ × ℝ, ‖g p‖ₑ ∂(volume.prod volume)) < ⊤ := by
    rw [show (fun p : ℝ × ℝ ↦ (‖g p‖ₑ : ℝ≥0∞)) = fun p ↦ ENNReal.ofReal (g p) by
        ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg p)],
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmap,
      Measure.map_apply (hY.prodMk hX) MeasurableSet.univ, preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  exact ⟨hg_cont.aestronglyMeasurable, hfin⟩

private lemma integrable_slice_first_moment {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg_cont : Continuous g) {M₀ M₁ : ℝ → ℝ} (hM₀ : Integrable M₀ volume)
    (hM₁ : Integrable M₁ volume) (hdom₀ : ∀ y x, g (y, x) ≤ M₀ y)
    (hdom₁ : ∀ y x, |y| * g (y, x) ≤ M₁ y) (x : ℝ) :
    Integrable (fun y : ℝ ↦ g (y, x)) volume ∧
      Integrable (fun y : ℝ ↦ y * g (y, x)) volume := by
  have hc0 : Continuous (fun y : ℝ ↦ g (y, x)) :=
    hg_cont.comp (continuous_id.prodMk continuous_const)
  refine ⟨hM₀.mono' hc0.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_),
    hM₁.mono' (continuous_id.mul hc0).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg (y, x))]; exact hdom₀ y x
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg (y, x))]; exact hdom₁ y x

/-- Radon--Nikodym characterization on bounded Borel events: if `(Y, X)` has continuous joint
density `g` with integrable slice domination `M₀, M₁`, then for every bounded measurable set
`B : Set ℝ`, `∫ ω in {ω | X ω ∈ B}, Y ω ∂P = ∫ x in B, condExpGivenJointDensity g x *
(∫ y, g (y, x))`. -/
theorem setIntegral_eq_condExpGivenJointDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y X : Ω → ℝ} (hY : Measurable Y)
    (hX : Measurable X) {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p) (hg_cont : Continuous g)
    (hmap : P.map (fun ω ↦ (Y ω, X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p)))
    {M₀ M₁ : ℝ → ℝ} (hM₀ : Integrable M₀ volume) (hM₁ : Integrable M₁ volume)
    (hdom₀ : ∀ y x, g (y, x) ≤ M₀ y) (hdom₁ : ∀ y x, |y| * g (y, x) ≤ M₁ y)
    {B : Set ℝ} (hB : MeasurableSet B) {a b : ℝ} (hB_sub : B ⊆ Icc a b) :
    (∫ ω in {ω | X ω ∈ B}, Y ω ∂P) =
      ∫ x in B, condExpGivenJointDensity g x * (∫ y : ℝ, g (y, x)) := by
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ B) := MeasurableSet.univ.prod hB
  have hIcc : Integrable ((Icc a b).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hI_dom : Integrable (fun p : ℝ × ℝ ↦
      ((univ : Set ℝ) ×ˢ B).indicator (fun p ↦ p.1 * g p) p) (volume.prod volume) := by
    refine (hM₁.mul_prod hIcc).mono'
      (((continuous_fst.mul hg_cont).measurable.indicator hS).aestronglyMeasurable)
      (ae_of_all _ fun ⟨y, x⟩ ↦ ?_)
    by_cases hx : x ∈ B
    · rw [indicator_of_mem (⟨mem_univ y, hx⟩ : (y, x) ∈ (univ : Set ℝ) ×ˢ B),
        indicator_of_mem (hB_sub hx), mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hg_nonneg (y, x))]
      exact hdom₁ y x
    · rw [indicator_of_notMem (fun (h : (y, x) ∈ (univ : Set ℝ) ×ˢ B) ↦ hx h.2), norm_zero]
      have hM1 : 0 ≤ M₁ y := (mul_nonneg (abs_nonneg y) (hg_nonneg (y, x))).trans (hdom₁ y x)
      by_cases hxab : x ∈ Icc a b <;> simp [hxab, hM1]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • p.1)
      (fun p : ℝ × ℝ ↦ p.1 * g p) ((univ : Set ℝ) ×ˢ B) := fun p _ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hg_nonneg p), smul_eq_mul, mul_comm]
  rw [show {ω | X ω ∈ B} = (fun ω ↦ (Y ω, X ω)) ⁻¹' ((univ : Set ℝ) ×ˢ B) by ext ω; simp,
    ← setIntegral_map hS measurable_fst.aestronglyMeasurable (hY.prodMk hX).aemeasurable, hmap,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (Measurable.ennreal_ofReal hg_cont.measurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hS, setIntegral_congr_fun hS hcongr,
    ← integral_indicator hS, integral_prod_symm _ hI_dom, ← integral_indicator hB]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, show (fun y : ℝ ↦ ((univ : Set ℝ) ×ˢ B).indicator
      (fun p ↦ p.1 * g p) (y, x)) = fun y ↦ y * g (y, x) by ext y; simp [hx],
      condExpGivenJointDensity_apply]
    by_cases hden : (∫ y : ℝ, g (y, x)) = 0
    · have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ hg_nonneg (y, x))
        (integrable_slice_first_moment hg_nonneg hg_cont hM₀ hM₁ hdom₀ hdom₁ x).1).mp hden
      have hzero : (fun y : ℝ ↦ g (y, x)) = fun _ ↦ 0 :=
        (Continuous.ae_eq_iff_eq volume (hg_cont.comp (continuous_id.prodMk continuous_const))
          continuous_zero).mp hae
      simp [show ∀ y : ℝ, g (y, x) = 0 from fun y ↦ congr_fun hzero y]
    · rw [div_mul_cancel₀ _ hden]
  · rw [indicator_of_notMem hx, show (fun y : ℝ ↦ ((univ : Set ℝ) ×ˢ B).indicator
      (fun p ↦ p.1 * g p) (y, x)) = fun _ ↦ 0 by ext y; simp [hx], integral_zero]

end CondExpDensity

/-! ### Equation `(1)`: Smooth VaR Euler Allocation Formula -/

section SmoothVaRAllocation

private lemma prob_linear_comb_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X)
    {g : ℝ × ℝ → ℝ} (hmap : P.map (fun ω ↦ (Y ω, X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p))) (h t : ℝ) :
    P {ω | X ω + h * Y ω = t} = 0 := by
  let S : Set (ℝ × ℝ) := {p | p.2 + h * p.1 = t}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_snd.add (measurable_const.mul measurable_fst)) measurable_const
  rw [show {ω | X ω + h * Y ω = t} = (fun ω ↦ (Y ω, X ω)) ⁻¹' S from rfl,
    ← Measure.map_apply (hY.prodMk hX) hS, hmap, withDensity_apply _ hS]
  refine setLIntegral_measure_zero S _ (by
    rw [Measure.prod_apply hS]
    simp_rw [show ∀ y : ℝ, volume (Prod.mk y ⁻¹' S) = 0 from fun y ↦ by
      rw [show Prod.mk y ⁻¹' S = ({t - h * y} : Set ℝ) by
        ext x; simp only [S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        constructor <;> intro hx <;> linarith, Real.volume_singleton], lintegral_zero])

private lemma probReal_linear_comb_le_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y X : Ω → ℝ} (hY : Measurable Y)
    (hX : Measurable X) {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p)
    (hmap : P.map (fun ω ↦ (Y ω, X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p)))
    (hg_int : Integrable g (volume.prod volume)) (h t : ℝ) :
    P.real {ω | X ω + h * Y ω ≤ t} = ∫ y : ℝ, ∫ x in Iic (t - h * y), g (y, x) := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ t - h * p.1}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_snd (measurable_const.sub (measurable_const.mul measurable_fst))
  rw [show P.real {ω | X ω + h * Y ω ≤ t} = ∫ p in S, g p ∂(volume.prod volume) by
      rw [show {ω | X ω + h * Y ω ≤ t} = (fun ω ↦ (Y ω, X ω)) ⁻¹' S by
          ext ω; simp only [S, mem_preimage, mem_ofPred_eq]; constructor <;> intro hx <;> linarith,
        measureReal_def, ← Measure.map_apply (hY.prodMk hX) hS, hmap, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ fun p ↦ hg_nonneg p),
        ENNReal.toReal_ofReal (setIntegral_nonneg hS fun p _ ↦ hg_nonneg p)],
    ← integral_indicator hS, integral_prod _ (hg_int.indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [show (fun x : ℝ ↦ S.indicator g (y, x)) = (Iic (t - h * y)).indicator (fun x ↦ g (y, x)) by
    ext x; by_cases hx : x ≤ t - h * y <;> simp [S, hx], integral_indicator measurableSet_Iic]

private lemma cdf_neg_linear_comb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X)
    {g : ℝ × ℝ → ℝ} (hmap : P.map (fun ω ↦ (Y ω, X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p))) (h t : ℝ) :
    cdf (P.map (-(X + h • Y))) (-t) = 1 - P.real {ω | X ω + h * Y ω ≤ t} := by
  have hZ : Measurable (X + h • Y) := hX.add (measurable_const.mul hY)
  have hprob : IsProbabilityMeasure (P.map (-(X + h • Y))) :=
    ⟨by rw [Measure.map_apply hZ.neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [Measure.cdf_map P (-(X + h • Y)) hZ.neg.aemeasurable (-t)]
  change P.real {ω | -(X ω + h * Y ω) ≤ -t} = 1 - P.real {ω | X ω + h * Y ω ≤ t}
  have hm_lt : MeasurableSet {ω | X ω + h * Y ω < t} :=
    measurableSet_lt (hX.add (measurable_const.mul hY)) measurable_const
  have hm_eq : MeasurableSet {ω | X ω + h * Y ω = t} :=
    measurableSet_eq_fun (hX.add (measurable_const.mul hY)) measurable_const
  rw [show {ω | -(X ω + h * Y ω) ≤ -t} = ({ω | X ω + h * Y ω < t})ᶜ by
      ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_lt, neg_le_neg_iff],
    probReal_compl_eq_one_sub hm_lt,
    show {ω | X ω + h * Y ω ≤ t} = {ω | X ω + h * Y ω < t} ∪ {ω | X ω + h * Y ω = t} by
      ext ω; simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq],
    measureReal_union (Set.disjoint_iff.mpr fun ω ⟨hlt, heq⟩ ↦ hlt.ne heq) hm_eq,
    show P.real {ω | X ω + h * Y ω = t} = 0 by
      rw [measureReal_def, prob_linear_comb_eq_zero hY hX hmap h t, ENNReal.toReal_zero], add_zero]

private lemma slice_Iic_lipschitz {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p)
    {M₀ M₁ : ℝ → ℝ} (hdom₀ : ∀ y x, g (y, x) ≤ M₀ y) (hdom₁ : ∀ y x, |y| * g (y, x) ≤ M₁ y)
    {y : ℝ} (hy : Integrable (fun x : ℝ ↦ g (y, x)) volume) :
    LipschitzOnWith (Real.nnabs (M₀ y + M₁ y))
      (fun (p : ℝ × ℝ) ↦ ∫ x in Iic (p.2 - p.1 * y), g (y, x)) univ := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p₁ _ p₂ _
  have hM0 : 0 ≤ M₀ y := (hg_nonneg (y, 0)).trans (hdom₀ y 0)
  have hM1 : 0 ≤ M₁ y := (mul_nonneg (abs_nonneg y) (hg_nonneg (y, 0))).trans (hdom₁ y 0)
  rw [Real.coe_nnabs, abs_of_nonneg (add_nonneg hM0 hM1)]
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ∫ x in Iic (p.2 - p.1 * y), g (y, x)
  have hdt : dist (Φ p₁) (Φ (p₁.1, p₂.2)) ≤ M₀ y * |p₁.2 - p₂.2| := by
    rw [Real.dist_eq, show Φ p₁ - Φ (p₁.1, p₂.2) =
      ∫ x in (p₂.2 - p₁.1 * y)..(p₁.2 - p₁.1 * y), g (y, x) from
        intervalIntegral.integral_Iic_sub_Iic hy.integrableOn hy.integrableOn, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := p₂.2 - p₁.1 * y)
      (b := p₁.2 - p₁.1 * y) (f := fun x ↦ g (y, x)) (C := M₀ y) fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg (y, x))]; exact hdom₀ y x
    rwa [show |(p₁.2 - p₁.1 * y) - (p₂.2 - p₁.1 * y)| = |p₁.2 - p₂.2| by ring_nf] at hle
  have hdh : dist (Φ (p₁.1, p₂.2)) (Φ p₂) ≤ M₁ y * |p₁.1 - p₂.1| := by
    rw [Real.dist_eq]; by_cases hy0 : y = 0
    · subst hy0; simp only [Φ, mul_zero, sub_zero, sub_self, abs_zero]
      exact mul_nonneg hM1 (abs_nonneg _)
    · have hy_pos : 0 < |y| := abs_pos.mpr hy0
      rw [show Φ (p₁.1, p₂.2) - Φ p₂ = ∫ x in (p₂.2 - p₂.1 * y)..(p₂.2 - p₁.1 * y), g (y, x) from
        intervalIntegral.integral_Iic_sub_Iic hy.integrableOn hy.integrableOn, ← Real.norm_eq_abs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := p₂.2 - p₂.1 * y)
        (b := p₂.2 - p₁.1 * y) (f := fun x ↦ g (y, x)) (C := M₁ y / |y|) fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg (y, x)), le_div_iff₀ hy_pos, mul_comm]
        exact hdom₁ y x
      rw [show |(p₂.2 - p₁.1 * y) - (p₂.2 - p₂.1 * y)| = |p₁.1 - p₂.1| * |y| by
        rw [show (p₂.2 - p₁.1 * y) - (p₂.2 - p₂.1 * y) = -(p₁.1 - p₂.1) * y by ring,
          abs_mul, abs_neg]] at hle
      exact hle.trans_eq
        (by rw [mul_comm |p₁.1 - p₂.1| |y|, ← mul_assoc, div_mul_cancel₀ _ hy_pos.ne'])
  have hp2 : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_snd_le (p₁ - p₂)
  have hp1 : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_fst_le (p₁ - p₂)
  calc dist (Φ p₁) (Φ p₂) ≤ M₀ y * |p₁.2 - p₂.2| + M₁ y * |p₁.1 - p₂.1| :=
        (dist_triangle _ _ _).trans (add_le_add hdt hdh)
    _ ≤ M₀ y * dist p₁ p₂ + M₁ y * dist p₁ p₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hp2 hM0) (mul_le_mul_of_nonneg_left hp1 hM1)
    _ = (M₀ y + M₁ y) * dist p₁ p₂ := by ring

private lemma hasFDerivAt_cdf_joint_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X)
    {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p) (hg_cont : Continuous g)
    (hmap : P.map (fun ω ↦ (Y ω, X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p)))
    {M₀ M₁ : ℝ → ℝ} (hM₀ : Integrable M₀ volume) (hM₁ : Integrable M₁ volume)
    (hdom₀ : ∀ y x, g (y, x) ≤ M₀ y) (hdom₁ : ∀ y x, |y| * g (y, x) ≤ M₁ y) (t₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ P.real {ω | X ω + p.1 * Y ω ≤ p.2})
      ((∫ y : ℝ, g (y, t₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (∫ y : ℝ, y * g (y, t₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, t₀) := by
  have hg_int := integrable_joint_of_withDensity hY hX hg_nonneg hg_cont hmap
  let Φ : ℝ × ℝ → ℝ → ℝ := fun p y ↦ ∫ x in Iic (p.2 - p.1 * y), g (y, x)
  let Φ' : ℝ → ℝ × ℝ →L[ℝ] ℝ :=
    fun y ↦ g (y, t₀) • (ContinuousLinearMap.snd ℝ ℝ ℝ - y • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hΦ_int : ∀ p : ℝ × ℝ, Integrable (Φ p) volume := fun p ↦ by
    let S : Set (ℝ × ℝ) := {q | q.2 ≤ p.2 - p.1 * q.1}
    have hS : MeasurableSet S :=
      measurableSet_le measurable_snd (measurable_const.sub (measurable_const.mul measurable_fst))
    have hint := (hg_int.indicator hS).integral_prod_left
    rwa [show (fun y : ℝ ↦ ∫ x : ℝ, S.indicator g (y, x)) = Φ p by
      ext y; rw [show (fun x : ℝ ↦ S.indicator g (y, x)) =
        (Iic (p.2 - p.1 * y)).indicator (fun x ↦ g (y, x)) by
          ext x; by_cases hx : x ≤ p.2 - p.1 * y <;> simp [S, hx],
        integral_indicator measurableSet_Iic]] at hint
  have hΦ'_meas : AEStronglyMeasurable Φ' volume :=
    ((hg_cont.comp (continuous_id.prodMk continuous_const)).smul
      (continuous_const.sub (continuous_id.smul continuous_const))).aestronglyMeasurable
  have hae_slice : ∀ᵐ y : ℝ ∂volume, Integrable (fun x : ℝ ↦ g (y, x)) volume :=
    ((integrable_prod_iff hg_int.aestronglyMeasurable).mp hg_int).1
  have h_diff : ∀ᵐ y : ℝ ∂volume, HasFDerivAt (Φ · y) (Φ' y) (0, t₀) := by
    refine hae_slice.mono fun y hy ↦ ?_
    have hc_y : Continuous (fun x : ℝ ↦ g (y, x)) :=
      hg_cont.comp (continuous_const.prodMk continuous_id)
    have hIic : HasDerivAt (fun s : ℝ ↦ ∫ x in Iic s, g (y, x)) (g (y, t₀)) t₀ := by
      have hftc :=
        ((hc_y.integral_hasStrictDerivAt t₀ t₀).hasDerivAt).const_add (∫ x in Iic t₀, g (y, x))
      rwa [show (fun s : ℝ ↦ (∫ x in Iic t₀, g (y, x)) + ∫ x in t₀..s, g (y, x)) =
          fun s ↦ ∫ x in Iic s, g (y, x) by
        ext s; rw [← intervalIntegral.integral_Iic_sub_Iic hy.integrableOn hy.integrableOn]; ring]
        at hftc
    let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - y • ContinuousLinearMap.fst ℝ ℝ ℝ
    have hL : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - p.1 * y) L (0, t₀) := by
      rw [show (fun p : ℝ × ℝ ↦ p.2 - p.1 * y) = fun p ↦ L p by
        ext p; simp [L, smul_eq_mul, mul_comm]]
      exact L.hasFDerivAt
    rw [show t₀ = (0, t₀).2 - (0, t₀).1 * y by simp] at hIic
    refine (hIic.comp_hasFDerivAt (0, t₀) hL).congr_fderiv ?_; simp [Φ', L]
  have hparam := hasFDerivAt_integral_of_dominated_loc_of_lip univ_mem
    (Eventually.of_forall fun p ↦ (hΦ_int p).aestronglyMeasurable) (hΦ_int (0, t₀)) hΦ'_meas
    (hae_slice.mono fun y hy ↦ slice_Iic_lipschitz hg_nonneg hdom₀ hdom₁ hy) (hM₀.add hM₁) h_diff
  have hD_eq : (∫ y : ℝ, Φ' y) = (∫ y : ℝ, g (y, t₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
      (∫ y : ℝ, y * g (y, t₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun ⟨dh, dt⟩ ↦ ?_
    rw [ContinuousLinearMap.integral_apply hparam.1]
    have hs := integrable_slice_first_moment hg_nonneg hg_cont hM₀ hM₁ hdom₀ hdom₁ t₀
    rw [show (fun y : ℝ ↦ Φ' y (dh, dt)) = fun y ↦ dt * g (y, t₀) - dh * (y * g (y, t₀)) by
        ext y; simp [Φ', smul_eq_mul]; ring,
      integral_sub (hs.1.const_mul dt) (hs.2.const_mul dh), integral_const_mul, integral_const_mul]
    simp [smul_eq_mul]; ring
  rw [show (fun p : ℝ × ℝ ↦ P.real {ω | X ω + p.1 * Y ω ≤ p.2}) = fun p ↦ ∫ y : ℝ, Φ p y from
    funext fun p ↦ probReal_linear_comb_le_eq_integral hY hX hg_nonneg hmap hg_int p.1 p.2, ← hD_eq]
  exact hparam.2

/-- **Equation `(1)`, directional derivative form**: if `(X_i, X)` has a
continuous joint density `g(y, x)` with integrable slice domination `M₀, M₁` and strictly positive
marginal density `0 < ∫ y, g(y, -VaR_α(X))` at the quantile threshold, then
`d/dh|_{h=0} VaR_α(X + h X_i) = -E{X_i | X = -VaR_α(X)}`. -/
theorem hasDerivAt_cashFlowVaR_add_smul_eq_neg_condExp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (i : ι)
    (hport : Measurable (portfolio X)) (hXi : Measurable (X i))
    {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p) (hg_cont : Continuous g)
    (hmap : P.map (fun ω ↦ (X i ω, portfolio X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p)))
    {M₀ M₁ : ℝ → ℝ} (hM₀ : Integrable M₀ volume) (hM₁ : Integrable M₁ volume)
    (hdom₀ : ∀ y x, g (y, x) ≤ M₀ y) (hdom₁ : ∀ y x, |y| * g (y, x) ≤ M₁ y)
    (hmarg_pos : 0 < ∫ y : ℝ, g (y, -cashFlowVaR P α (portfolio X))) :
    HasDerivAt (fun h : ℝ ↦ cashFlowVaR P α (portfolio X + h • X i))
      (-condExpGivenJointDensity g (-cashFlowVaR P α (portfolio X))) 0 := by
  set q₀ : ℝ := cashFlowVaR P α (portfolio X); set t₀ : ℝ := -q₀
  set D_t : ℝ := ∫ y : ℝ, g (y, t₀); set D_h : ℝ := ∫ y : ℝ, y * g (y, t₀)
  set L : ℝ := D_h / D_t
  set F : ℝ × ℝ → ℝ := fun p ↦ P.real {ω | portfolio X ω + p.1 * X i ω ≤ p.2}
  set φ : ℝ → ℝ := fun h ↦ -cashFlowVaR P α (portfolio X + h • X i)
  have hF_deriv :=
    hasFDerivAt_cdf_joint_density hXi hport hg_nonneg hg_cont hmap hM₀ hM₁ hdom₀ hdom₁ t₀
  have hprob0 : IsProbabilityMeasure (P.map (-portfolio X)) :=
    ⟨by rw [Measure.map_apply hport.neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hF0 : F (0, t₀) = 1 - α := by
    have hsing0 : (P.map (-portfolio X)) {(P.map (-portfolio X)).quantile α} = 0 := by
      rw [Measure.map_apply hport.neg (measurableSet_singleton _),
        show (-portfolio X) ⁻¹' {(P.map (-portfolio X)).quantile α} =
          {ω | portfolio X ω + 0 * X i ω = -((P.map (-portfolio X)).quantile α)} by
          ext ω; simp only [mem_preimage, mem_singleton_iff, Pi.neg_apply, mem_ofPred_eq, zero_mul,
            add_zero]; constructor <;> intro h <;> linarith]
      exact prob_linear_comb_eq_zero hXi hport hmap 0 _
    have hcdf0 : cdf (P.map (-portfolio X)) q₀ = α := by
      rw [show q₀ = (P.map (-portfolio X)).quantile α by
        simp [q₀, cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]]
      exact Measure.cdf_quantile' (P.map (-portfolio X)) hα.1 hα.2 hsing0
    have hcdf_eq := cdf_neg_linear_comb_eq hXi hport hmap 0 t₀
    rw [show portfolio X + (0 : ℝ) • X i = portfolio X by simp, show -t₀ = q₀ by simp [t₀],
      hcdf0] at hcdf_eq
    change α = 1 - F (0, t₀) at hcdf_eq; linarith
  have hφ0 : φ 0 = t₀ := by simp [φ, t₀, q₀]
  have h_line_deriv : ∀ c : ℝ,
      HasDerivAt (fun h : ℝ ↦ F (h, t₀ + h * c)) (c * D_t - D_h) 0 := fun c ↦ by
    have hline : HasDerivAt (fun h : ℝ ↦ (h, t₀ + h * c)) (1, c) 0 :=
      (hasDerivAt_id 0).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add t₀)
    have hF' : HasFDerivAt F
        (D_t • ContinuousLinearMap.snd ℝ ℝ ℝ - D_h • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((fun h : ℝ ↦ (h, t₀ + h * c)) 0) := by simpa only [zero_mul, add_zero] using hF_deriv
    have hcomp := hF'.comp_hasDerivAt (0 : ℝ) hline
    rwa [show (D_t • ContinuousLinearMap.snd ℝ ℝ ℝ - D_h • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (1, c) = c * D_t - D_h by simp [smul_eq_mul, mul_comm]] at hcomp
  have h_littleO : (fun h : ℝ ↦ φ h - φ 0 - h • L) =o[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) := by
    rw [Asymptotics.isLittleO_iff]; intro r hr
    have hLD : L * D_t = D_h := div_mul_cancel₀ D_h hmarg_pos.ne'
    have hslopes : ∀ c : ℝ, Tendsto (fun h : ℝ ↦ (F (h, t₀ + h * c) - (1 - α)) / h)
        (𝓝[≠] 0) (𝓝 (c * D_t - D_h)) := fun c ↦ by
      simpa [hF0, smul_eq_mul, div_eq_inv_mul] using (h_line_deriv c).tendsto_slope_zero
    have h_hi_ev : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), (0 < h → 1 - α < F (h, t₀ + h * (L + r))) ∧
        (h < 0 → F (h, t₀ + h * (L + r)) < 1 - α) := by
      filter_upwards [eventually_nhdsWithin_iff.mp ((hslopes (L + r)).eventually
        (Ioi_mem_nhds (by nlinarith : (0 : ℝ) < (L + r) * D_t - D_h)))] with h hh
      exact ⟨fun hp ↦ sub_pos.mp ((div_pos_iff_of_pos_right hp).mp (hh hp.ne')), fun hn ↦ by
        have := mul_neg_of_pos_of_neg (hh hn.ne) hn; rw [div_mul_cancel₀ _ hn.ne] at this; linarith⟩
    have h_lo_ev : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), (0 < h → F (h, t₀ + h * (L - r)) < 1 - α) ∧
        (h < 0 → 1 - α < F (h, t₀ + h * (L - r))) := by
      filter_upwards [eventually_nhdsWithin_iff.mp ((hslopes (L - r)).eventually
        (Iio_mem_nhds (by nlinarith : (L - r) * D_t - D_h < 0)))] with h hh
      exact ⟨fun hp ↦ by
          have := mul_neg_of_neg_of_pos (hh hp.ne') hp; rw [div_mul_cancel₀ _ hp.ne'] at this
          linarith,
        fun hn ↦ by
          have := mul_pos_of_neg_of_neg (hh hn.ne) hn; rw [div_mul_cancel₀ _ hn.ne] at this
          linarith⟩
    filter_upwards [h_hi_ev, h_lo_ev] with h hhi hlo
    have hq_def : -φ h = (P.map (-(portfolio X + h • X i))).quantile α := by
      simp [φ, cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]
    have hcdf_eq : ∀ s : ℝ, cdf (P.map (-(portfolio X + h • X i))) (-s) = 1 - F (h, s) :=
      fun s ↦ cdf_neg_linear_comb_eq hXi hport hmap h s
    rcases lt_trichotomy h 0 with hn | rfl | hp
    · have h1 : -φ h ≤ -(t₀ + h * (L + r)) := by
        rw [hq_def, Measure.quantile_le_iff _ hα.1 hα.2, hcdf_eq]; linarith [hhi.2 hn]
      have h2 : -(t₀ + h * (L - r)) < -φ h := by
        rw [hq_def, Measure.lt_quantile_iff _ hα.1 hα.2, hcdf_eq]; linarith [hlo.2 hn]
      rw [hφ0, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hn, abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp [hφ0]
    · have h1 : -(t₀ + h * (L + r)) < -φ h := by
        rw [hq_def, Measure.lt_quantile_iff _ hα.1 hα.2, hcdf_eq]; linarith [hhi.1 hp]
      have h2 : -φ h ≤ -(t₀ + h * (L - r)) := by
        rw [hq_def, Measure.quantile_le_iff _ hα.1 hα.2, hcdf_eq]; linarith [hlo.1 hp]
      rw [hφ0, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hderiv_φ : HasDerivAt φ L 0 := hasDerivAt_iff_isLittleO.mpr (by simpa using h_littleO)
  rw [show (fun h : ℝ ↦ cashFlowVaR P α (portfolio X + h • X i)) = -φ by ext h; simp [φ]]
  simpa [condExpGivenJointDensity_apply, L, D_h, D_t, t₀, q₀] using hderiv_φ.neg

/-- **Equation `(1)`**: Under continuous joint density smoothness, integrable
slice domination `M₀, M₁`, positive marginal density at `-VaR_α(X)`, and differentiability of
portfolio VaR at unit weights, Euler capital allocation equals the negative conditional expectation
`VaR_α(X_i, X) = -E{X_i | X = -VaR_α(X)}`. -/
theorem eulerAllocation_cashFlowVaR_eq_neg_condExp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} (i : ι) (hport : Measurable (portfolio X)) (hXi : Measurable (X i))
    {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p) (hg_cont : Continuous g)
    (hmap : P.map (fun ω ↦ (X i ω, portfolio X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p)))
    {M₀ M₁ : ℝ → ℝ} (hM₀ : Integrable M₀ volume) (hM₁ : Integrable M₁ volume)
    (hdom₀ : ∀ y x, g (y, x) ≤ M₀ y) (hdom₁ : ∀ y x, |y| * g (y, x) ≤ M₁ y)
    (hmarg_pos : 0 < ∫ y : ℝ, g (y, -cashFlowVaR P α (portfolio X)))
    (hdiff : DifferentiableAt ℝ (portfolioRisk (cashFlowVaR P α) X) (fun _ ↦ 1)) :
    eulerAllocation (cashFlowVaR P α) X i =
      -condExpGivenJointDensity g (-cashFlowVaR P α (portfolio X)) :=
  (hasDerivAt_risk_add_smul_asset hdiff i).unique
    (hasDerivAt_cashFlowVaR_add_smul_eq_neg_condExp hα i hport hXi hg_nonneg hg_cont hmap hM₀ hM₁
      hdom₀ hdom₁ hmarg_pos)

end SmoothVaRAllocation

/-! ### Concrete Non-Vacuity Witness on Independent Standard Gaussians -/

section GaussianWitness

private noncomputable def indepGaussianJointDensity (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 (p.2 - p.1)

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

private lemma gaussianPDFReal_zero_one_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹ := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)

private lemma indepGaussian_map_eq :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun ω : ℝ × ℝ ↦ (ω.1, ω.1 + ω.2)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (indepGaussianJointDensity p)) := by
  have hm_map : Measurable (fun ω : ℝ × ℝ ↦ (ω.1, ω.1 + ω.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  ext s hs
  rw [Measure.map_apply hm_map hs, Measure.prod_apply (hs.preimage hm_map), withDensity_apply _ hs]
  have h_inner : ∀ y : ℝ,
      (gaussianReal 0 1) (Prod.mk y ⁻¹' ((fun ω : ℝ × ℝ ↦ (ω.1, ω.1 + ω.2)) ⁻¹' s)) =
        ∫⁻ x : ℝ, s.indicator (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 (p.2 - p.1)) (y, x) ∂volume :=
    fun y ↦ by
      rw [show Prod.mk y ⁻¹' ((fun ω : ℝ × ℝ ↦ (ω.1, ω.1 + ω.2)) ⁻¹' s) =
          (fun z : ℝ ↦ y + z) ⁻¹' (Prod.mk y ⁻¹' s) from rfl,
        gaussianReal_apply 0 one_ne_zero,
        ← lintegral_indicator ((hs.preimage measurable_prodMk_left).preimage
          (measurable_const_add y))]
      have h_ind : (fun z : ℝ ↦ ((fun z ↦ y + z) ⁻¹' (Prod.mk y ⁻¹' s)).indicator
            (gaussianPDF 0 1) z) =
          fun z : ℝ ↦ s.indicator (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 (p.2 - p.1)) (y, y + z) := by
        ext z; by_cases hz : (y, y + z) ∈ s
        · rw [indicator_of_mem (show z ∈ (fun z ↦ y + z) ⁻¹' (Prod.mk y ⁻¹' s) from hz),
            indicator_of_mem hz, add_sub_cancel_left]
        · rw [indicator_of_notMem (show z ∉ (fun z ↦ y + z) ⁻¹' (Prod.mk y ⁻¹' s) from hz),
            indicator_of_notMem hz]
      rw [h_ind]
      exact lintegral_add_left_eq_self
        (fun x ↦ s.indicator (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 (p.2 - p.1)) (y, x)) y
  simp_rw [h_inner]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable]
  · have h_comb : (fun y : ℝ ↦ (gaussianPDF 0 1 * fun y ↦
        ∫⁻ x : ℝ, s.indicator (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 (p.2 - p.1)) (y, x) ∂volume) y) =
        fun y : ℝ ↦ ∫⁻ x : ℝ, s.indicator
          (fun p ↦ ENNReal.ofReal (indepGaussianJointDensity p)) (y, x) ∂volume := by
      ext y
      have hm_y : Measurable (fun x : ℝ ↦
          s.indicator (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 (p.2 - p.1)) (y, x)) :=
        (((measurable_gaussianPDF 0 1).comp (measurable_snd.sub measurable_fst)).indicator hs).comp
          measurable_prodMk_left
      rw [Pi.mul_apply, ← lintegral_const_mul _ hm_y]
      congr 1; ext x; by_cases hxy : (y, x) ∈ s
      · simp only [indicator_of_mem hxy, indepGaussianJointDensity, gaussianPDF_def,
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y)]
      · simp [indicator_of_notMem hxy]
    have h_prod := lintegral_prod
      (fun p : ℝ × ℝ ↦ s.indicator (fun p ↦ ENNReal.ofReal (indepGaussianJointDensity p)) p)
      ((Measurable.ennreal_ofReal ((continuous_gaussianPDFReal_zero_one.comp
        continuous_fst).mul (continuous_gaussianPDFReal_zero_one.comp
        (continuous_snd.sub continuous_fst))).measurable).indicator hs).aemeasurable
      (μ := volume) (ν := volume)
    rw [h_comb, ← h_prod, lintegral_indicator hs]
  · exact Measurable.aemeasurable (Measurable.lintegral_prod_right'
      (((measurable_gaussianPDF 0 1).comp (measurable_snd.sub measurable_fst)).indicator hs))

private lemma quantile_gaussianReal_eq_sqrt_mul {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).quantile α = √(v : ℝ) * (gaussianReal 0 1).quantile α := by
  have hmap_mul : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  conv_lhs => rw [← hmap_mul, Measure.quantile_def]
  have hset : {z : ℝ | α ≤ cdf ((gaussianReal 0 1).map (√(v : ℝ) * ·)) z} =
      Ici (√(v : ℝ) * (gaussianReal 0 1).quantile α) := by
    ext z; simp only [mem_ofPred_eq, mem_Ici]
    rw [Measure.cdf_map _ _ (measurable_const_mul _).aemeasurable z]
    have hpre : (√(v : ℝ) * ·) ⁻¹' Iic z = Iic (z / √(v : ℝ)) := by
      ext x; simp only [mem_preimage, mem_Iic, le_div_iff₀' hsqrt_pos]
    change α ≤ (gaussianReal 0 1).real ((√(v : ℝ) * ·) ⁻¹' Iic z) ↔ _
    rw [hpre, ← cdf_eq_real, ← Measure.quantile_le_iff _ hα.1 hα.2, le_div_iff₀' hsqrt_pos]
  rw [hset, csInf_Ici]

/-- Concrete non-vacuity witness for Equation `(1)` on two independent
standard Gaussians `X₀, X₁ ~ gaussianReal 0 1`: all smooth joint-density, slice-domination,
marginal-positivity, and differentiability hypotheses are jointly satisfied, and
`VaR_α(X₀, X₀ + X₁) = -E{X₀ | X₀ + X₁ = -VaR_α(X₀ + X₁)} = VaR_α(X₀ + X₁) / 2`. -/
theorem indepGaussian_smoothVaR_witness {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let X : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, Prod.snd]
    let g : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 (p.2 - p.1)
    (∀ p, 0 ≤ g p) ∧ Continuous g ∧
      P.map (fun ω ↦ (X 0 ω, portfolio X ω)) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p)) ∧
      (∃ M₀ M₁ : ℝ → ℝ, Integrable M₀ volume ∧ Integrable M₁ volume ∧
        (∀ y x, g (y, x) ≤ M₀ y) ∧ (∀ y x, |y| * g (y, x) ≤ M₁ y)) ∧
      0 < (∫ y : ℝ, g (y, -cashFlowVaR P α (portfolio X))) ∧
      DifferentiableAt ℝ (portfolioRisk (cashFlowVaR P α) X) (fun _ ↦ 1) ∧
      eulerAllocation (cashFlowVaR P α) X 0 =
        -condExpGivenJointDensity g (-cashFlowVaR P α (portfolio X)) ∧
      eulerAllocation (cashFlowVaR P α) X 0 = cashFlowVaR P α (portfolio X) / 2 := by
  dsimp only
  set P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set X : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, Prod.snd]
  set g : ℝ × ℝ → ℝ := indepGaussianJointDensity
  have hport_eq : portfolio X = fun ω : ℝ × ℝ ↦ ω.1 + ω.2 := by
    ext ω; simp [X, portfolio_apply, Fin.sum_univ_two]
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦
    mul_nonneg (gaussianPDFReal_nonneg 0 1 p.1) (gaussianPDFReal_nonneg 0 1 (p.2 - p.1))
  have hg_cont : Continuous g :=
    (continuous_gaussianPDFReal_zero_one.comp continuous_fst).mul
      (continuous_gaussianPDFReal_zero_one.comp (continuous_snd.sub continuous_fst))
  have hmap : P.map (fun ω ↦ (X 0 ω, portfolio X ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
    rw [show X 0 = Prod.fst from rfl, hport_eq]; exact indepGaussian_map_eq
  set M₀ : ℝ → ℝ := fun y ↦ (√(2 * π))⁻¹ * gaussianPDFReal 0 1 y
  set M₁ : ℝ → ℝ := fun y ↦ (√(2 * π))⁻¹ * (|y| * gaussianPDFReal 0 1 y)
  have hM₀ : Integrable M₀ volume := (integrable_gaussianPDFReal 0 1).const_mul _
  have hM₁ : Integrable M₁ volume := by
    have hmem : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hmem
    refine (hmem.const_mul (√(2 * π))⁻¹).congr (ae_of_all _ fun y ↦ ?_)
    dsimp [M₁]; rw [toReal_gaussianPDF]
  have hdom₀ : ∀ y x, g (y, x) ≤ M₀ y := fun y x ↦
    (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le (x - y))
      (gaussianPDFReal_nonneg 0 1 y)).trans_eq (mul_comm _ _)
  have hdom₁ : ∀ y x, |y| * g (y, x) ≤ M₁ y := fun y x ↦ by
    dsimp [g, indepGaussianJointDensity, M₁]; rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le (x - y))
      (mul_nonneg (abs_nonneg y) (gaussianPDFReal_nonneg 0 1 y))).trans_eq (by ring)
  have hmarg_pos : 0 < ∫ y : ℝ, g (y, -cashFlowVaR P α (portfolio X)) := by
    have hint := (integrable_slice_first_moment hg_nonneg hg_cont hM₀ hM₁ hdom₀ hdom₁
      (-cashFlowVaR P α (portfolio X))).1
    have hsub : 0 < ∫ y in Icc (0 : ℝ) 1, g (y, -cashFlowVaR P α (portfolio X)) := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ hg_nonneg _)
        hint.integrableOn).mpr ?_
      rw [show Function.support (fun y : ℝ ↦ g (y, -cashFlowVaR P α (portfolio X))) = univ by
        ext y; simp only [Function.mem_support, mem_univ, iff_true]
        exact (mul_pos (gaussianPDFReal_pos 0 1 y one_ne_zero)
          (gaussianPDFReal_pos 0 1 _ one_ne_zero)).ne', univ_inter, Real.volume_Icc]
      norm_num
    exact lt_of_lt_of_le hsub (setIntegral_le_integral hint (ae_of_all _ fun y ↦ hg_nonneg _))
  have hdiff : DifferentiableAt ℝ (portfolioRisk (cashFlowVaR P α) X) (fun _ ↦ 1) := by
    let q₁ : ℝ := (gaussianReal 0 1).quantile α
    let U : Set (Fin 2 → ℝ) := {u | 0 < u 0 ^ 2 + u 1 ^ 2}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
    have h_eq_on : (fun u : Fin 2 → ℝ ↦ portfolioRisk (cashFlowVaR P α) X u) =ᶠ[𝓝 (fun _ ↦ 1)]
        fun u ↦ √(u 0 ^ 2 + u 1 ^ 2) * q₁ := by
      filter_upwards [hU_open.mem_nhds (by simp only [U, mem_ofPred_eq]; norm_num)] with u hu
      have hind_u : IndepFun (fun ω : ℝ × ℝ ↦ (-u 0) * ω.1) (fun ω : ℝ × ℝ ↦ (-u 1) * ω.2) P :=
        (indepFun_prod measurable_id measurable_id).comp
          (measurable_const_mul _) (measurable_const_mul _)
      have hlaw0 : HasLaw Prod.fst (gaussianReal 0 1) P :=
        ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
      have hlaw1 : HasLaw Prod.snd (gaussianReal 0 1) P :=
        ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
      have hmap_sum := gaussianReal_add_gaussianReal_of_indepFun hind_u
        (gaussianReal_const_mul hlaw0 (-u 0)) (gaussianReal_const_mul hlaw1 (-u 1))
      have hneg_sum : -(fun ω : ℝ × ℝ ↦ ∑ j : Fin 2, u j * X j ω) =
          (fun ω : ℝ × ℝ ↦ (-u 0) * ω.1) + (fun ω : ℝ × ℝ ↦ (-u 1) * ω.2) := by
        ext ω; simp [X, Fin.sum_univ_two]; ring
      rw [portfolioRisk_apply, cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply,
        hneg_sum, hmap_sum, show (-u 0 * 0 + -u 1 * 0 : ℝ) = 0 by ring]
      let v : ℝ≥0 := ⟨u 0 ^ 2 + u 1 ^ 2, by positivity⟩
      have hv_pos : (0 : ℝ≥0) < v := hu
      have hv_eq : NNReal.mk ((-u 0) ^ 2) (sq_nonneg _) * 1 +
          NNReal.mk ((-u 1) ^ 2) (sq_nonneg _) * 1 = v := by
        apply NNReal.coe_inj.mp
        change (-u 0) ^ 2 * 1 + (-u 1) ^ 2 * 1 = u 0 ^ 2 + u 1 ^ 2
        ring
      rw [hv_eq]
      exact quantile_gaussianReal_eq_sqrt_mul hα hv_pos
    exact ((((differentiableAt_apply 0 _).pow 2).add
      ((differentiableAt_apply 1 _).pow 2)).sqrt (by norm_num)).mul_const q₁
        |>.congr_of_eventuallyEq h_eq_on
  have heuler := eulerAllocation_cashFlowVaR_eq_neg_condExp hα 0
    (by rw [hport_eq]; exact measurable_fst.add measurable_snd) measurable_fst
    hg_nonneg hg_cont hmap hM₀ hM₁ hdom₀ hdom₁ hmarg_pos hdiff
  have hsym : -condExpGivenJointDensity g (-cashFlowVaR P α (portfolio X)) =
      cashFlowVaR P α (portfolio X) / 2 := by
    set t₀ := -cashFlowVaR P α (portfolio X)
    have hs := integrable_slice_first_moment hg_nonneg hg_cont hM₀ hM₁ hdom₀ hdom₁ t₀
    have h_eq : (∫ y : ℝ, y * g (y, t₀)) = t₀ * (∫ y : ℝ, g (y, t₀)) - ∫ y : ℝ, y * g (y, t₀) :=
      calc (∫ y : ℝ, y * g (y, t₀))
          = ∫ y : ℝ, (t₀ - y) * g (t₀ - y, t₀) :=
              (integral_sub_left_eq_self (fun y : ℝ ↦ y * g (y, t₀)) volume t₀).symm
        _ = ∫ y : ℝ, (t₀ * g (y, t₀) - y * g (y, t₀)) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only
              rw [show g (t₀ - y, t₀) = g (y, t₀) by
                simp [g, indepGaussianJointDensity, mul_comm, sub_sub_cancel]]; ring)
        _ = t₀ * (∫ y : ℝ, g (y, t₀)) - ∫ y : ℝ, y * g (y, t₀) := by
            rw [integral_sub (hs.1.const_mul t₀) hs.2, integral_const_mul]
    rw [condExpGivenJointDensity_apply, show (∫ y : ℝ, y * g (y, t₀)) / (∫ y : ℝ, g (y, t₀)) =
      t₀ / 2 by rw [div_eq_div_iff hmarg_pos.ne' (by norm_num)]; linarith]
    simp only [t₀]; ring
  refine ⟨hg_nonneg, hg_cont, hmap, ⟨M₀, M₁, hM₀, hM₁, hdom₀, hdom₁⟩, hmarg_pos, hdiff,
    heuler, heuler.trans hsym⟩

end GaussianWitness

end Papers.arxiv_2405_00606
