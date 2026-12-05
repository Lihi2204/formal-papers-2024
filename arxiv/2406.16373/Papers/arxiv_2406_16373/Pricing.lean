module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Estimation of bid
   and ask pricing for European option under mixed fractional Brownian motion environment with
   superimposed jumps", arXiv:2406.16373 (v1), https://arxiv.org/abs/2406.16373. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16373.Distortion

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts

/-!
# Option-Payoff Choquet-to-Stieltjes Identities and Wang Bid–Ask Pricing

This module formalizes the option-payoff Choquet-to-Stieltjes representation chains and the
Wang-transform conic-finance bid/ask pricing theory from Sections 2–3 of Prakasa Rao
(`arXiv:2406.16373v1`):

1. **Option-payoff Choquet-to-Stieltjes chains**: exact Choquet-to-Stieltjes chains for
   call `(Y - K)^+`, negated call `-(Y - K)^+`, put `(K - Y)^+`, and negated put `-(K - Y)^+`
   payoffs, matching all shifted, reflected, and interval Stieltjes forms.
2. **Wang transform and conic-finance bid/ask pricing**: `wangTransform`, continuity, strict
   monotonicity on `[0, 1]`, dual symmetry, $L^2$ tail integrability
   (`isDistortedIntegrable_wangTransform_of_memLp_two`), acceptability (`IsAcceptableByMeasures`,
   `IsWangAcceptable`), closed-form bid and ask pricing (`bidPrice_eq`, `askPrice_eq`,
   `askPrice_eq_dual`), bid–ask ordering (`bidPrice_le_askPrice`), and zero-stress collapse
   (`bidPrice_zero_eq_askPrice_zero`).

## Main declarations

* `Papers.«arxiv-2406.16373».distortedExpectation_callPayoff_eq_stieltjes`,
  `Papers.«arxiv-2406.16373».neg_distortedExpectation_neg_callPayoff_eq_stieltjes`,
  `Papers.«arxiv-2406.16373».neg_distortedExpectation_neg_callPayoff_eq_stieltjes_sub`,
  `Papers.«arxiv-2406.16373».distortedExpectation_putPayoff_eq_stieltjes`,
  `Papers.«arxiv-2406.16373».neg_distortedExpectation_neg_putPayoff_eq_stieltjes`
* `Papers.«arxiv-2406.16373».wangTransform`,
  `Papers.«arxiv-2406.16373».isDistortedIntegrable_wangTransform_of_memLp_two`,
  `Papers.«arxiv-2406.16373».bidPrice`, `Papers.«arxiv-2406.16373».askPrice`,
  `Papers.«arxiv-2406.16373».bidPrice_eq`, `Papers.«arxiv-2406.16373».askPrice_eq`,
  `Papers.«arxiv-2406.16373».bidPrice_le_askPrice`

## Source correspondence

* Section 2 (`arXiv:2406.16373v1`, lines 226–250): `wangTransform`, `IsAcceptableByMeasures`,
  `IsWangAcceptable`, `bidPrice`, `askPrice`, `bidPrice_eq`, `askPrice_eq`.
* Section 3 (`arXiv:2406.16373v1`, lines 324–362): call, negated call, put, and negated put
  Choquet-to-Stieltjes representation lemmas.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_16373

/-! ### 1. Reusable option-payoff Choquet-to-Stieltjes chains -/

section OptionPayoffs

private lemma cdf_map_eq_measureReal_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    cdf (P.map X) x = P.real {ω | X ω ≤ x} :=
  Measure.cdf_map P X hX x

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ x ∂volume, x ≠ c := by
  simp [ae_iff, measure_singleton]

private lemma vectorMeasure_one_sub_eq_neg {g : ℝ → ℝ} (hg_bv : BoundedVariationOn g Set.univ)
    (hneg_bv : BoundedVariationOn (fun x ↦ 1 - g x) Set.univ) :
    hneg_bv.vectorMeasure = -hg_bv.vectorMeasure := by
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have hr : (fun x ↦ 1 - g x).rightLim b = 1 - g.rightLim b :=
    rightLim_eq_of_tendsto (tendsto_const_nhds.sub (hg_bv.tendsto_rightLim b))
  have hl : (fun x ↦ 1 - g x).leftLim a = 1 - g.leftLim a :=
    leftLim_eq_of_tendsto (tendsto_const_nhds.sub (hg_bv.tendsto_leftLim a))
  rw [hneg_bv.vectorMeasure_Icc hab, hr, hl, neg_apply, hg_bv.vectorMeasure_Icc hab]
  ring

private lemma vectorMeasure_one_sub_cdf_eq_neg_dual {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) (ν : Measure ℝ) :
    (bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν).vectorMeasure =
      -(bv_comp_cdf (.of_isDistortionFun hf.dualDistortion) ν).vectorMeasure := by
  have heq : (fun x ↦ f (1 - cdf ν x)) =
      fun x ↦ 1 - ProbabilityTheory.dualDistortion f (cdf ν x) := by
    ext x; simp [ProbabilityTheory.dualDistortion_apply]
  let hbv1 := bv_comp_cdf (.of_isDistortionFun hf.dualDistortion) ν
  let hbv2 : BoundedVariationOn (fun x ↦ 1 - ProbabilityTheory.dualDistortion f (cdf ν x))
      Set.univ := heq ▸ bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν
  have hbv_eq : hbv2.vectorMeasure = -hbv1.vectorMeasure :=
    vectorMeasure_one_sub_eq_neg hbv1 hbv2
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have h1 := (bv_comp_one_sub_cdf (.of_isDistortionFun hf) ν).vectorMeasure_Icc hab
  have h2 := hbv2.vectorMeasure_Icc hab
  have h3 := congrArg (fun μ : SignedMeasure ℝ ↦ μ (Set.Icc a b)) hbv_eq
  rw [h2, neg_apply] at h3
  rw [neg_apply, h1]
  simpa only [heq] using h3

private lemma vectorMeasure_sub_eq_neg_map {g : ℝ → ℝ} (hg_bv : BoundedVariationOn g Set.univ)
    (K : ℝ) (hsub_bv : BoundedVariationOn (fun x ↦ g (K - x)) Set.univ) :
    hsub_bv.vectorMeasure =
      -(hg_bv.vectorMeasure.map ((Homeomorph.subLeft K).toMeasurableEquiv)) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft K).toMeasurableEquiv
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  have he_pre : e ⁻¹' Set.Icc a b = Set.Icc (K - b) (K - a) := by
    ext y
    simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply, Set.mem_preimage,
      Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hr : (fun x ↦ g (K - x)).rightLim b = g.leftLim (K - b) := by
    apply rightLim_eq_of_tendsto
    have hcont : Tendsto (fun x : ℝ ↦ K - x) (𝓝[>] b) (𝓝[<] (K - b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
        exact sub_lt_sub_left hx K
    exact (hg_bv.tendsto_leftLim (K - b)).comp hcont
  have hl : (fun x ↦ g (K - x)).leftLim a = g.rightLim (K - a) := by
    apply leftLim_eq_of_tendsto
    have hcont : Tendsto (fun x : ℝ ↦ K - x) (𝓝[<] a) (𝓝[>] (K - a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
        exact sub_lt_sub_left hx K
    exact (hg_bv.tendsto_rightLim (K - a)).comp hcont
  rw [hsub_bv.vectorMeasure_Icc hab, hr, hl, neg_apply,
    VectorMeasure.map_apply _ e.measurable measurableSet_Icc, he_pre,
    hg_bv.vectorMeasure_Icc (sub_le_sub_left hab K)]
  ring

private lemma cdf_map_eq_zero_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω) {y : ℝ} (hy : y < 0) : cdf (P.map Y) y = 0 := by
  have hnull : P {ω | Y ω ≤ y} = 0 := by
    refine measure_mono_null (fun ω (hω : Y ω ≤ y) ↦ ?_) (ae_iff.mp hY_nonneg)
    intro h0
    change Y ω ≤ y at hω
    linarith
  rw [cdf_map_eq_measureReal_le P hY y, measureReal_def, hnull, ENNReal.toReal_zero]

/-- For an almost surely nonnegative random variable `Y`, the distorted Stieltjes measure of
`(-∞, 0)` vanishes. -/
theorem isDistortionFun_stieltjes_measure_Iio_zero {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    (bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure.variation (Set.Iio 0) = 0 := by
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun hf
  have hprob : IsProbabilityMeasure hCdf.toStieltjesFunction.measure :=
    hCdf.isProbabilityMeasure_measure
  have hbot : Tendsto (hCdf.toStieltjesFunction : ℝ → ℝ) atBot (𝓝 0) :=
    hCdf.tendsto_atBot.congr fun x ↦ by simp [ProbabilityTheory.IsCdf.coe_toStieltjesFunction]
  rw [isCdf_vectorMeasure_eq_bv hf (P.map Y), Measure.variation_toSignedMeasure,
    hCdf.toStieltjesFunction.measure_Iio hbot]
  have hleft : Function.leftLim (hCdf.toStieltjesFunction : ℝ → ℝ) 0 = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    simp only [hCdf.coe_toStieltjesFunction]
    change f (cdf (P.map Y) y) = 0
    rw [cdf_map_eq_zero_of_ae_nonneg hY hY_nonneg hy, hf.map_zero]
  rw [hleft, sub_zero, ENNReal.ofReal_zero]

/-- Tail integrability of the European call payoff `(Y - K)^+` under a distorted probability. -/
theorem isDistortedIntegrable_callPayoff {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hint : IsDistortedIntegrable f P Y) (K : ℝ) :
    IsDistortedIntegrable f P (fun ω ↦ max (Y ω - K) 0) := by
  let g : ℝ → ℝ := fun x ↦ f (P.real {ω | Y ω ≤ x})
  have hg : Monotone g := fun x y hxy ↦
    hf.monotoneOn ⟨measureReal_nonneg, measureReal_le_one⟩
      ⟨measureReal_nonneg, measureReal_le_one⟩ (measureReal_mono fun _ h ↦ le_trans h hxy)
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ hf.nonneg ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg1 : ∀ x, g x ≤ 1 := fun _ ↦ hf.le_one ⟨measureReal_nonneg, measureReal_le_one⟩
  have h1 : IntegrableOn (fun x : ℝ ↦ 1 - f (P.real {ω | max (Y ω - K) 0 ≤ x})) (Set.Ioi 0) := by
    have heq : EqOn (fun x : ℝ ↦ 1 - f (P.real {ω | max (Y ω - K) 0 ≤ x}))
        (fun x ↦ 1 - g (x + K)) (Set.Ioi 0) := by
      intro x (hx : 0 < x)
      have hset : {ω | max (Y ω - K) 0 ≤ x} = {ω | Y ω ≤ x + K} := by
        ext ω
        simp only [Set.mem_ofPred_eq, max_le_iff, sub_le_iff_le_add]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.le⟩⟩
      change 1 - f (P.real {ω | max (Y ω - K) 0 ≤ x}) = 1 - g (x + K)
      rw [hset]
    refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
    have hmp : MeasurePreserving (fun x : ℝ ↦ x + K) volume volume :=
      measurePreserving_add_right volume K
    have hme : MeasurableEmbedding (fun x : ℝ ↦ x + K) :=
      (Homeomorph.addRight K).isClosedEmbedding.measurableEmbedding
    have hpre : (fun x : ℝ ↦ x + K) ⁻¹' Set.Ioi K = Set.Ioi 0 := by ext x; simp
    have hmap := (hmp.integrableOn_comp_preimage hme (f := fun u ↦ 1 - g u) (s := Set.Ioi K)).symm
    rw [hpre] at hmap
    refine hmap.mp ?_
    rcases le_or_gt 0 K with hK | hK
    · exact hint.1.mono_set (Set.Ioi_subset_Ioi hK)
    · rw [← Set.Ioc_union_Ioi_eq_Ioi hK.le]
      exact (integrableOn_one_sub_monotone_bdd_Ioc hg hg0 hg1 K 0).union hint.1
  have h2 : IntegrableOn (fun x : ℝ ↦ f (P.real {ω | max (Y ω - K) 0 ≤ x})) (Set.Iic 0) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae (ae_ne_volume 0)] with
      x hx hne
    have hxlt : x < 0 := lt_of_le_of_ne hx hne
    have hset : {ω | max (Y ω - K) 0 ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (h : max (Y ω - K) 0 ≤ x) ↦
        hxlt.not_ge ((le_max_right _ _).trans h)
    change 0 = f (P.real {ω | max (Y ω - K) 0 ≤ x})
    rw [hset, measureReal_empty, hf.map_zero]
  exact ⟨h1, h2⟩

private lemma callPayoff_integrable_stieltjes {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hint : IsDistortedIntegrable f P Y) (K : ℝ) :
    Integrable (fun x : ℝ ↦ max (x - K) 0)
      ((ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun
        hf).toStieltjesFunction.measure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun hf
  let μ := hCdf.toStieltjesFunction.measure
  have : IsProbabilityMeasure μ := hCdf.isProbabilityMeasure_measure
  let g : ℝ → ℝ := fun x ↦ f (cdf (P.map Y) x)
  have hlt : ∫⁻ x, ENNReal.ofReal (max (x - K) 0) ∂μ < ⊤ := by
    have hkey := lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max (x - K) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _)
      ((measurable_id.sub measurable_const).max measurable_const).aemeasurable
    rw [hkey]
    have hcongr_ae : (fun t : ℝ ↦ μ {a : ℝ | t < max (a - K) 0}) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t ↦ ENNReal.ofReal (1 - g (t + K)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hset : {a : ℝ | t < max (a - K) 0} = (Set.Iic (t + K))ᶜ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, lt_max_iff, not_le,
          lt_sub_iff_add_lt]
        exact ⟨fun h ↦ h.resolve_right ht.not_gt, fun h ↦ Or.inl h⟩
      rw [hset, ← ofReal_measureReal, probReal_compl_eq_one_sub measurableSet_Iic,
        ← cdf_eq_real, hCdf.cdf_measure]
      rfl
    rw [lintegral_congr_ae hcongr_ae]
    have heq := (isDistortedIntegrable_callPayoff (.of_isDistortionFun hf) hint K).1
    have hint_t : IntegrableOn (fun t : ℝ ↦ 1 - g (t + K)) (Set.Ioi 0) := by
      refine heq.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      have hset : {ω | max (Y ω - K) 0 ≤ x} = {ω | Y ω ≤ x + K} := by
        ext ω
        simp only [Set.mem_ofPred_eq, max_le_iff, sub_le_iff_le_add]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.le⟩⟩
      change 1 - f (P.real {ω | max (Y ω - K) 0 ≤ x}) = 1 - g (x + K)
      rw [hset, ← cdf_map_eq_measureReal_le P hY (x + K)]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t ↦ 1 - g (t + K) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact sub_nonneg.mpr (hCdf.le_one _)
    exact (hasFiniteIntegral_iff_ofReal hnn).mp hint_t.hasFiniteIntegral
  refine ⟨((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine (lintegral_mono fun x ↦ ?_).trans_lt hlt
  simp [Real.norm_of_nonneg (le_max_right (x - K) 0)]

/-- Choquet-to-Stieltjes identity for a European call payoff `(Y - K)^+`. -/
theorem distortedExpectation_callPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hint : IsDistortedIntegrable f P Y) (K : ℝ) :
    distortedExpectation f P (fun ω ↦ max (Y ω - K) 0) =
      ∫ᵛ x in Set.Ioi K, (x - K) ∂<•(bv_comp_cdf (.of_isDistortionFun hf)
        (P.map Y)).vectorMeasure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun hf
  let μ := hCdf.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure μ := hCdf.isProbabilityMeasure_measure
  let g : ℝ → ℝ := fun x ↦ f (cdf (P.map Y) x)
  have hmax_int : Integrable (fun x : ℝ ↦ max (x - K) 0) μ :=
    callPayoff_integrable_stieltjes hf hY hint K
  have h_choquet_eq : distortedExpectation f P (fun ω ↦ max (Y ω - K) 0) =
      ∫ x in Set.Ioi (0 : ℝ), (1 - g (x + K)) := by
    rw [distortedExpectation_apply]
    have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | max (Y ω - K) 0 ≤ x})) =
        ∫ x in Set.Ioi (0 : ℝ), (1 - g (x + K)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hset : {ω | max (Y ω - K) 0 ≤ x} = {ω | Y ω ≤ x + K} := by
        ext ω
        simp only [Set.mem_ofPred_eq, max_le_iff, sub_le_iff_le_add]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.le⟩⟩
      change 1 - f (P.real {ω | max (Y ω - K) 0 ≤ x}) = 1 - g (x + K)
      rw [hset, ← cdf_map_eq_measureReal_le P hY (x + K)]
    have h2 : ∫ x in Set.Iic (0 : ℝ), f (P.real {ω | max (Y ω - K) 0 ≤ x}) = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_ne_volume 0] with x hne (hx : x ≤ 0)
      have hset : {ω | max (Y ω - K) 0 ≤ x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω (h : max (Y ω - K) 0 ≤ x) ↦
          (lt_of_le_of_ne hx hne).not_ge ((le_max_right _ _).trans h)
      change f (P.real {ω | max (Y ω - K) 0 ≤ x}) = 0
      rw [hset, measureReal_empty, hf.map_zero]
    rw [h1, h2, sub_zero]
  have h_lc : ∫ x, max (x - K) 0 ∂μ = ∫ x in Set.Ioi (0 : ℝ), (1 - g (x + K)) := by
    rw [hmax_int.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hset : {a : ℝ | t < max (a - K) 0} = (Set.Iic (t + K))ᶜ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, lt_max_iff, not_le,
        lt_sub_iff_add_lt]
      exact ⟨fun h ↦ h.resolve_right ht.not_gt, fun h ↦ Or.inl h⟩
    rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hCdf.cdf_measure]
    rfl
  have h_set : ∫ x, max (x - K) 0 ∂μ = ∫ x in Set.Ioi K, (x - K) ∂μ := by
    have hcompl : ∫ x in Set.Ioi K, max (x - K) 0 ∂μ = ∫ x, max (x - K) 0 ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))
    rw [← hcompl]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : K < x) ↦ ?_
    exact max_eq_left (sub_nonneg.mpr hx.le)
  rw [h_choquet_eq, ← h_lc, h_set, isCdf_vectorMeasure_eq_bv hf (P.map Y),
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioi]

/-- Splitting `∫ᵛ x in Ioi K, (x - K)` into `(∫ᵛ x in Ioi K, x) - ∫ᵛ x in Ioi K, K` for a
call payoff under `IsDistortedIntegrable f P Y`. -/
theorem stieltjes_callPayoff_sub {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hint : IsDistortedIntegrable f P Y) (K : ℝ) :
    ∫ᵛ x in Set.Ioi K, (x - K) ∂<•(bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure =
      (∫ᵛ x in Set.Ioi K, x ∂<•(bv_comp_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure) -
        ∫ᵛ _ in Set.Ioi K, K ∂<•(bv_comp_cdf (.of_isDistortionFun hf)
          (P.map Y)).vectorMeasure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun hf
  let μ := hCdf.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure μ := hCdf.isProbabilityMeasure_measure
  have hmax_int : Integrable (fun x : ℝ ↦ max (x - K) 0) μ :=
    callPayoff_integrable_stieltjes hf hY hint K
  have hsub_int : IntegrableOn (fun x : ℝ ↦ x - K) (Set.Ioi K) μ := by
    refine hmax_int.integrableOn.congr_fun (fun x (hx : K < x) ↦ ?_) measurableSet_Ioi
    exact max_eq_left (sub_nonneg.mpr hx.le)
  have hK_int : IntegrableOn (fun _ : ℝ ↦ K) (Set.Ioi K) μ := integrableOn_const
  have hid_int : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi K) μ := by
    refine (hsub_int.add hK_int).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp [sub_add_cancel]
  rw [isCdf_vectorMeasure_eq_bv hf (P.map Y)]
  simp only [VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioi]
  exact integral_sub hid_int hK_int

/-- Tail integrability of the negated European call payoff `-(Y - K)^+` under `f` when `Y` is
distorted-integrable under `dualDistortion f`. -/
theorem isDistortedIntegrable_neg_callPayoff {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    IsDistortedIntegrable f P (fun ω ↦ -max (Y ω - K) 0) := by
  have hmeas : AEMeasurable (fun ω ↦ max (Y ω - K) 0) P :=
    (hY.sub aemeasurable_const).max aemeasurable_const
  rw [show (fun ω ↦ -max (Y ω - K) 0) = -(fun ω ↦ max (Y ω - K) 0) from rfl,
    isDistortedIntegrable_neg_iff_dualDistortion f P hmeas]
  exact isDistortedIntegrable_callPayoff hf.dualDistortion hint_dual K

/-- Stieltjes integral representation of `-E_f[-(Y - K)^+]` over `(K, ∞)` with dual distortion. -/
theorem neg_distortedExpectation_neg_callPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    -distortedExpectation f P (fun ω ↦ -max (Y ω - K) 0) =
      ∫ᵛ x in Set.Ioi K, (x - K) ∂<•(bv_comp_cdf (.of_isDistortionFun hf.dualDistortion)
        (P.map Y)).vectorMeasure := by
  have hmeas : AEMeasurable (fun ω ↦ max (Y ω - K) 0) P :=
    (hY.sub aemeasurable_const).max aemeasurable_const
  rw [show (fun ω ↦ -max (Y ω - K) 0) = -(fun ω ↦ max (Y ω - K) 0) from rfl,
    neg_distortedExpectation_neg_eq_dualDistortion f P hmeas,
    distortedExpectation_callPayoff_eq_stieltjes hf.dualDistortion hY hint_dual K]

/-- Shifted-reflected Stieltjes representation of `-E_f[-(Y - K)^+]` over `(-∞, 0]`. -/
theorem neg_distortedExpectation_neg_callPayoff_eq_stieltjes_sub {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    -distortedExpectation f P (fun ω ↦ -max (Y ω - K) 0) =
      -∫ᵛ x in Set.Iic 0, x ∂<•(bv_comp_one_sub_cdf_sub (.of_isDistortionFun hf)
        (P.map Y) K).vectorMeasure := by
  rw [neg_distortedExpectation_neg_callPayoff_eq_stieltjes hf hY hint_dual K]
  let ν := (bv_comp_cdf (.of_isDistortionFun hf.dualDistortion) (P.map Y)).vectorMeasure
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun hf.dualDistortion
  let μ := hCdf.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure μ := hCdf.isProbabilityMeasure_measure
  have h1 : (bv_comp_one_sub_cdf (.of_isDistortionFun hf) (P.map Y)).vectorMeasure = -ν :=
    vectorMeasure_one_sub_cdf_eq_neg_dual hf (P.map Y)
  have h2 := vectorMeasure_sub_eq_neg_map
    (bv_comp_one_sub_cdf (.of_isDistortionFun hf) (P.map Y)) K
    (bv_comp_one_sub_cdf_sub (.of_isDistortionFun hf) (P.map Y) K)
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft K).toMeasurableEquiv
  have hpre : e ⁻¹' Set.Iic 0 = Set.Ici K := by
    ext y; simp [e, Homeomorph.toMeasurableEquiv_coe]
  have he_map : (-ν).map e = -(ν.map e) := by
    ext s hs
    simp [VectorMeasure.map_apply _ e.measurable hs]
  rw [h2, h1, he_map, neg_neg,
    VectorMeasure.setIntegral_map_equiv (e := e) measurableSet_Iic, hpre]
  have hν_eq : ν = μ.toSignedMeasure := isCdf_vectorMeasure_eq_bv hf.dualDistortion (P.map Y)
  change ∫ᵛ y in Set.Ioi K, (y - K) ∂<•ν = -(∫ᵛ y in Set.Ici K, (e y) ∂<•ν)
  rw [hν_eq, VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioi,
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ici, ← integral_neg]
  have h_eq : ∫ y in Set.Ici K, -(e y) ∂μ = ∫ y in Set.Ioi K, (y - K) ∂μ := by
    have hsplit : Set.Ici K = {K} ∪ Set.Ioi K := by
      ext y; simp [le_iff_eq_or_lt]
    have hint_K : IntegrableOn (fun y : ℝ ↦ y - K) {K} μ := integrableOn_singleton
    have hmax_int : Integrable (fun y : ℝ ↦ max (y - K) 0) μ :=
      callPayoff_integrable_stieltjes hf.dualDistortion hY hint_dual K
    have hint_Ioi : IntegrableOn (fun y : ℝ ↦ y - K) (Set.Ioi K) μ :=
      hmax_int.integrableOn.congr_fun (fun y (hy : K < y) ↦ max_eq_left (sub_nonneg.mpr hy.le))
        measurableSet_Ioi
    have hneg_eq : (fun y : ℝ ↦ -(e y)) = fun y ↦ y - K := by
      ext y; simp [e, Homeomorph.toMeasurableEquiv_coe]
    rw [hneg_eq, hsplit,
      setIntegral_union (Set.disjoint_singleton_left.mpr (lt_irrefl K)) measurableSet_Ioi
        hint_K hint_Ioi]
    simp
  exact h_eq.symm

/-- Tail integrability of the European put payoff `(K - Y)^+` under a distorted probability when `Y`
is distorted-integrable under `dualDistortion f`. -/
theorem isDistortedIntegrable_putPayoff {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    IsDistortedIntegrable f P (fun ω ↦ max (K - Y ω) 0) := by
  have heq : (fun ω ↦ max (K - Y ω) 0) = fun ω ↦ max ((-Y) ω - (-K)) 0 := by
    ext ω; simp [sub_eq_add_neg, add_comm]
  rw [heq]
  refine isDistortedIntegrable_callPayoff hf ?_ (-K)
  rwa [isDistortedIntegrable_neg_iff_dualDistortion f P hY]

private lemma putPayoff_integrable_stieltjes {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    Integrable (fun x : ℝ ↦ max (K - x) 0)
      ((ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun
        hf.dualDistortion).toStieltjesFunction.measure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun hf.dualDistortion
  let μ := hCdf.toStieltjesFunction.measure
  have : IsProbabilityMeasure μ := hCdf.isProbabilityMeasure_measure
  let g : ℝ → ℝ := fun x ↦ ProbabilityTheory.dualDistortion f (cdf (P.map Y) x)
  have hlt : ∫⁻ x, ENNReal.ofReal (max (K - x) 0) ∂μ < ⊤ := by
    have hkey := lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max (K - x) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _)
      ((measurable_const.sub measurable_id).max measurable_const).aemeasurable
    rw [hkey]
    have hcount : {t : ℝ | μ (Set.Iio (K - t)) ≠ μ (Set.Iic (K - t))}.Countable := by
      refine (countable_meas_le_ne_meas_lt μ (fun x : ℝ ↦ -x)).preimage_of_injOn
        (f := fun t ↦ t - K) (fun a _ b _ h ↦ by linarith) |>.mono ?_
      intro t ht
      change μ {a | t - K ≤ -a} ≠ μ {a | t - K < -a}
      have hA : {a : ℝ | t - K ≤ -a} = Set.Iic (K - t) := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith
      have hB : {a : ℝ | t - K < -a} = Set.Iio (K - t) := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_Iio]; constructor <;> intro h <;> linarith
      rw [hA, hB]
      exact fun h ↦ ht h.symm
    have hcongr_ae : (fun t : ℝ ↦ μ {a : ℝ | t < max (K - a) 0}) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t ↦ ENNReal.ofReal (g (K - t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (ae_iff.mpr (hcount.measure_zero volume))] with t (ht : 0 < t) hct
      have hset : {a : ℝ | t < max (K - a) 0} = Set.Iio (K - t) := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_Iio, lt_max_iff, lt_sub_iff_add_lt, add_comm]
        exact ⟨fun h ↦ h.resolve_right ht.not_gt, fun h ↦ Or.inl h⟩
      have hmeq : μ (Set.Iio (K - t)) = μ (Set.Iic (K - t)) := by simpa using hct
      rw [hset, hmeq, ← ofReal_measureReal, ← cdf_eq_real, hCdf.cdf_measure]
      rfl
    rw [lintegral_congr_ae hcongr_ae]
    have hint_t : IntegrableOn (fun t : ℝ ↦ g (K - t)) (Set.Ioi 0) := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ K - t) volume volume := by
        have h1 : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
          Measure.measurePreserving_neg volume
        have h2 : MeasurePreserving (fun u : ℝ ↦ K + u) volume volume :=
          measurePreserving_add_left volume K
        simpa only [Function.comp_def, sub_eq_add_neg] using h2.comp h1
      have hme : MeasurableEmbedding (fun t : ℝ ↦ K - t) :=
        (Homeomorph.subLeft K).isClosedEmbedding.measurableEmbedding
      have hpre : (fun t : ℝ ↦ K - t) ⁻¹' Set.Iio K = Set.Ioi 0 := by ext t; simp
      have hmap := (hmp.integrableOn_comp_preimage hme (f := g) (s := Set.Iio K)).mpr
      have hIio : IntegrableOn g (Set.Iio K) := by
        have hint2 : IntegrableOn g (Set.Iic 0) := by
          refine hint_dual.2.congr_fun (fun u _ ↦ ?_) measurableSet_Iic
          simp [g, cdf_map_eq_measureReal_le P hY u]
        rcases le_or_gt K 0 with hK | hK
        · exact hint2.mono_set (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hK))
        · have hIic_K : Set.Iio K ⊆ Set.Iic 0 ∪ Set.Ioc 0 K := by
            intro x hx
            exact (le_or_gt x 0).imp id fun h ↦ ⟨h, hx.le⟩
          refine (hint2.union (integrableOn_monotone_bdd_Ioc hCdf.monotone
            (fun x ↦ hCdf.nonneg x) (fun x ↦ hCdf.le_one x) 0 K)).mono_set hIic_K
      have h' := hmap hIio
      rw [hpre] at h'
      exact h'
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ hCdf.nonneg _)).mp
      hint_t.hasFiniteIntegral
  refine ⟨((continuous_const.sub continuous_id).max continuous_const).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine (lintegral_mono fun x ↦ ?_).trans_lt hlt
  simp [Real.norm_of_nonneg (le_max_right (K - x) 0)]

/-- Choquet-to-Stieltjes identity for a European put payoff `(K - Y)^+` over `(-∞, K]`. -/
theorem distortedExpectation_putPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion f) P Y) (K : ℝ) :
    distortedExpectation f P (fun ω ↦ max (K - Y ω) 0) =
      ∫ᵛ x in Set.Iic K, (K - x) ∂<•(bv_comp_cdf (.of_isDistortionFun hf.dualDistortion)
        (P.map Y)).vectorMeasure := by
  let hCdf := (ProbabilityTheory.isCdf_cdf (P.map Y)).comp_isDistortionFun hf.dualDistortion
  let μ := hCdf.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure μ := hCdf.isProbabilityMeasure_measure
  let g : ℝ → ℝ := fun x ↦ ProbabilityTheory.dualDistortion f (cdf (P.map Y) x)
  have hmax_int : Integrable (fun x : ℝ ↦ max (K - x) 0) μ :=
    putPayoff_integrable_stieltjes hf hY hint_dual K
  have h_choquet_eq : distortedExpectation f P (fun ω ↦ max (K - Y ω) 0) =
      ∫ x in Set.Ioi (0 : ℝ), g (K - x) := by
    rw [distortedExpectation_apply]
    have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 - f (P.real {ω | max (K - Y ω) 0 ≤ x})) =
        ∫ x in Set.Ioi (0 : ℝ), g (K - x) := by
      have hcount : {x : ℝ | P {ω | K - x ≤ Y ω} ≠ P {ω | K - x < Y ω}}.Countable := by
        refine (countable_meas_le_ne_meas_lt P (fun ω ↦ Y ω)).preimage_of_injOn
          (f := fun x ↦ K - x) (fun a _ b _ h ↦ by linarith) |>.mono ?_
        intro x hx
        exact hx
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [ae_iff.mpr (hcount.measure_zero volume)] with x hx (hx0 : 0 < x)
      have hset : {ω | max (K - Y ω) 0 ≤ x} = {ω | K - x ≤ Y ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, max_le_iff, sub_le_iff_le_add]
        exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, hx0.le⟩⟩
      have hmeq : P {ω | K - x ≤ Y ω} = P {ω | K - x < Y ω} := by simpa using hx
      have hcompl : P.real {ω | K - x < Y ω} = 1 - P.real {ω | Y ω ≤ K - x} := by
        have hlt_eq : {ω | K - x < Y ω} = (Y ⁻¹' Set.Iic (K - x))ᶜ := by
          ext ω; simp [not_le]
        rw [hlt_eq, probReal_compl_eq_one_sub₀ (hY.nullMeasurable measurableSet_Iic)]
        rfl
      rw [hset, measureReal_def, hmeq, ← measureReal_def, hcompl,
        ← cdf_map_eq_measureReal_le P hY (K - x)]
      simp [g, ProbabilityTheory.dualDistortion_apply]
    have h2 : ∫ x in Set.Iic (0 : ℝ), f (P.real {ω | max (K - Y ω) 0 ≤ x}) = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_ne_volume 0] with x hne (hx : x ≤ 0)
      have hset : {ω | max (K - Y ω) 0 ≤ x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω (h : max (K - Y ω) 0 ≤ x) ↦
          (lt_of_le_of_ne hx hne).not_ge ((le_max_right _ _).trans h)
      change f (P.real {ω | max (K - Y ω) 0 ≤ x}) = 0
      rw [hset, measureReal_empty, hf.map_zero]
    rw [h1, h2, sub_zero]
  have h_lc : ∫ x, max (K - x) 0 ∂μ = ∫ x in Set.Ioi (0 : ℝ), g (K - x) := by
    rw [hmax_int.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hcount : {t : ℝ | μ (Set.Iio (K - t)) ≠ μ (Set.Iic (K - t))}.Countable := by
      refine (countable_meas_le_ne_meas_lt μ (fun x : ℝ ↦ -x)).preimage_of_injOn
        (f := fun t ↦ t - K) (fun a _ b _ h ↦ by linarith) |>.mono ?_
      intro t ht
      change μ {a | t - K ≤ -a} ≠ μ {a | t - K < -a}
      have hA : {a : ℝ | t - K ≤ -a} = Set.Iic (K - t) := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith
      have hB : {a : ℝ | t - K < -a} = Set.Iio (K - t) := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_Iio]; constructor <;> intro h <;> linarith
      rw [hA, hB]
      exact fun h ↦ ht h.symm
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [ae_iff.mpr (hcount.measure_zero volume)] with t ht (ht0 : 0 < t)
    have hset : {a : ℝ | t < max (K - a) 0} = Set.Iio (K - t) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, lt_max_iff, lt_sub_iff_add_lt, add_comm]
      exact ⟨fun h ↦ h.resolve_right ht0.not_gt, fun h ↦ Or.inl h⟩
    have hmeq : μ (Set.Iio (K - t)) = μ (Set.Iic (K - t)) := by simpa using ht
    rw [hset, measureReal_def, hmeq, ← measureReal_def, ← cdf_eq_real, hCdf.cdf_measure]
    rfl
  have h_set : ∫ x, max (K - x) 0 ∂μ = ∫ x in Set.Iic K, (K - x) ∂μ := by
    have hcompl : ∫ x in Set.Iic K, max (K - x) 0 ∂μ = ∫ x, max (K - x) 0 ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))
    rw [← hcompl]
    refine setIntegral_congr_fun measurableSet_Iic fun x (hx : x ≤ K) ↦ ?_
    exact max_eq_left (sub_nonneg.mpr hx)
  rw [h_choquet_eq, ← h_lc, h_set, isCdf_vectorMeasure_eq_bv hf.dualDistortion (P.map Y),
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Iic]

/-- Tail integrability of the negated European put payoff `-(K - Y)^+` under `f` when `Y` is
distorted-integrable under `f`. -/
theorem isDistortedIntegrable_neg_putPayoff {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : IsMonotoneDistortion f) {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hint : IsDistortedIntegrable f P Y) (K : ℝ) :
    IsDistortedIntegrable f P (fun ω ↦ -max (K - Y ω) 0) := by
  have hmeas : AEMeasurable (fun ω ↦ max (K - Y ω) 0) P :=
    (aemeasurable_const.sub hY).max aemeasurable_const
  rw [show (fun ω ↦ -max (K - Y ω) 0) = -(fun ω ↦ max (K - Y ω) 0) from rfl,
    isDistortedIntegrable_neg_iff_dualDistortion f P hmeas]
  have h_dual : ProbabilityTheory.dualDistortion (ProbabilityTheory.dualDistortion f) = f := by
    ext u; simp [ProbabilityTheory.dualDistortion_apply]
  refine isDistortedIntegrable_putPayoff hf.dualDistortion hY ?_ K
  simpa only [h_dual] using hint

/-- Stieltjes integral representation of `-E_f[-(K - Y)^+]` over `(-∞, K]` with `f`. -/
theorem neg_distortedExpectation_neg_putPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ProbabilityTheory.IsDistortionFun f) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hint : IsDistortedIntegrable f P Y) (K : ℝ) :
    -distortedExpectation f P (fun ω ↦ -max (K - Y ω) 0) =
      ∫ᵛ x in Set.Iic K, (K - x) ∂<•(bv_comp_cdf (.of_isDistortionFun hf)
        (P.map Y)).vectorMeasure := by
  have hmeas : AEMeasurable (fun ω ↦ max (K - Y ω) 0) P :=
    (aemeasurable_const.sub hY).max aemeasurable_const
  have h_dual : ProbabilityTheory.dualDistortion (ProbabilityTheory.dualDistortion f) = f := by
    ext u; simp [ProbabilityTheory.dualDistortion_apply]
  rw [show (fun ω ↦ -max (K - Y ω) 0) = -(fun ω ↦ max (K - Y ω) 0) from rfl,
    neg_distortedExpectation_neg_eq_dualDistortion f P hmeas,
    distortedExpectation_putPayoff_eq_stieltjes hf.dualDistortion hY
      (by simpa only [h_dual] using hint) K]
  simp only [h_dual]

end OptionPayoffs

/-! ### 2. Wang transform, L² tail integrability, and conic-finance bid/ask pricing -/

section WangPricing

private noncomputable def stdPhi (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

private noncomputable def stdPhiInv (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

private lemma stdPhi_pos (x : ℝ) : 0 < stdPhi x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

private lemma stdPhi_lt_one (x : ℝ) : stdPhi x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

private lemma strictMono_stdPhi : StrictMono stdPhi :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

private lemma continuous_stdPhi : Continuous stdPhi := by
  have heq : stdPhi = fun x ↦ (1 + TauCeti.Real.erf (x / √2)) / 2 := by
    ext x; exact TauCeti.Probability.cdf_gaussianReal_zero_one x
  rw [heq]
  exact (continuous_const.add
    (TauCeti.Real.continuous_erf.comp (continuous_id.div_const _))).div_const _

private lemma stdPhi_stdPhiInv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    stdPhi (stdPhiInv u) = u := by
  rw [stdPhi, stdPhiInv, TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
    Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  ring

private lemma stdPhiInv_stdPhi (x : ℝ) : stdPhiInv (stdPhi x) = x := by
  have hu : stdPhi x ∈ Set.Ioo (0 : ℝ) 1 := ⟨stdPhi_pos x, stdPhi_lt_one x⟩
  exact strictMono_stdPhi.injective (stdPhi_stdPhiInv hu)

private lemma stdPhiInv_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    stdPhiInv (1 - u) = -stdPhiInv u := by
  have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [stdPhiInv, stdPhiInv, TauCeti.Probability.quantile_gaussianReal_zero_one h1u,
    TauCeti.Probability.quantile_gaussianReal_zero_one hu]
  rw [show 2 * (1 - u) - 1 = -(2 * u - 1) by ring, Real.erfInv_neg]
  ring

private lemma strictMonoOn_stdPhiInv : StrictMonoOn stdPhiInv (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have hiff := strictMono_stdPhi.lt_iff_lt (a := stdPhiInv a) (b := stdPhiInv b)
  rw [stdPhi_stdPhiInv ha, stdPhi_stdPhiInv hb] at hiff
  exact hiff.mp hab

private lemma continuousOn_stdPhiInv : ContinuousOn stdPhiInv (Set.Ioo 0 1) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have heq : (Set.Ioo (0 : ℝ) 1).domRestrict stdPhiInv =
      fun p : Set.Ioo (0 : ℝ) 1 ↦ √2 * Real.erfInv (2 * p.1 - 1) := by
    ext p
    exact TauCeti.Probability.quantile_gaussianReal_zero_one p.2
  rw [heq]
  refine continuous_const.mul (Real.continuousOn_erfInv.comp_continuous ?_ fun p ↦
    ⟨by linarith [p.2.1], by linarith [p.2.2]⟩)
  exact (continuous_const.mul continuous_subtype_val).sub continuous_const

private lemma tendsto_stdPhi_atBot : Tendsto stdPhi atBot (𝓝 0) :=
  tendsto_cdf_atBot (gaussianReal 0 1)

private lemma tendsto_stdPhi_atTop : Tendsto stdPhi atTop (𝓝 1) :=
  tendsto_cdf_atTop (gaussianReal 0 1)

private lemma tendsto_stdPhiInv_zero : Tendsto stdPhiInv (𝓝[>] 0) atBot := by
  refine tendsto_atBot.mpr fun b ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (stdPhi_pos b)] with u hu
  have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (stdPhi_lt_one b)⟩
  rw [← stdPhiInv_stdPhi b]
  exact (strictMonoOn_stdPhiInv hu_mem ⟨stdPhi_pos b, stdPhi_lt_one b⟩ hu.2).le

private lemma tendsto_stdPhiInv_one : Tendsto stdPhiInv (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [Ioo_mem_nhdsLT (stdPhi_lt_one b)] with u hu
  have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨(stdPhi_pos b).trans hu.1, hu.2⟩
  rw [← stdPhiInv_stdPhi b]
  exact (strictMonoOn_stdPhiInv ⟨stdPhi_pos b, stdPhi_lt_one b⟩ hu_mem hu.1).le

/-- Wang distortion transform `g_λ(u) = Φ(Φ⁻¹(u) + λ)` on `(0, 1)`, extended by `0` at `u ≤ 0`
and `1` at `1 ≤ u`. -/
noncomputable def wangTransform (lam u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1
  else cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u + lam)

/-- Unfolding of `wangTransform`. -/
theorem wangTransform_def (lam u : ℝ) :
    wangTransform lam u =
      if u ≤ 0 then 0 else if 1 ≤ u then 1
      else cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u + lam) :=
  rfl

/-- Evaluation of `wangTransform` on `u ≤ 0`. -/
@[simp, grind =]
theorem wangTransform_of_nonpos (lam : ℝ) {u : ℝ} (hu : u ≤ 0) :
    wangTransform lam u = 0 := by
  simp [wangTransform_def, hu]

/-- Evaluation of `wangTransform` on `1 ≤ u`. -/
@[simp, grind =]
theorem wangTransform_of_one_le (lam : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    wangTransform lam u = 1 := by
  have hnot : ¬ u ≤ 0 := by linarith
  simp [wangTransform_def, hnot, hu]

/-- Evaluation of `wangTransform` on the open interval `(0, 1)`. -/
theorem wangTransform_of_mem_Ioo (lam : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    wangTransform lam u = cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u + lam) := by
  have h0 : ¬ u ≤ 0 := not_le.mpr hu.1
  have h1 : ¬ 1 ≤ u := not_le.mpr hu.2
  simp [wangTransform_def, h0, h1]

/-- At zero stress (`λ = 0`), the Wang transform reduces to the identity on `[0, 1]`. -/
theorem wangTransform_zero_eq_on_Icc : Set.EqOn (wangTransform 0) id (Set.Icc 0 1) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | h0
  · simp
  rcases eq_or_lt_of_le hu.2 with rfl | h1
  · simp
  rw [wangTransform_of_mem_Ioo 0 ⟨h0, h1⟩, add_zero]
  exact stdPhi_stdPhiInv ⟨h0, h1⟩

/-- Strict monotonicity of `wangTransform lam` on `[0, 1]`. -/
theorem strictMonoOn_wangTransform (lam : ℝ) : StrictMonoOn (wangTransform lam) (Set.Icc 0 1) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [wangTransform_of_nonpos lam le_rfl]
    rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · rw [wangTransform_of_one_le lam le_rfl]; exact zero_lt_one
    · rw [wangTransform_of_mem_Ioo lam ⟨huv, hv1⟩]
      exact stdPhi_pos _
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [wangTransform_of_one_le lam le_rfl]
    rw [wangTransform_of_mem_Ioo lam ⟨hu0, huv⟩]
    exact stdPhi_lt_one _
  rw [wangTransform_of_mem_Ioo lam ⟨hu0, huv.trans hv1⟩,
    wangTransform_of_mem_Ioo lam ⟨hu0.trans huv, hv1⟩]
  have hlt : stdPhiInv u < stdPhiInv v :=
    strictMonoOn_stdPhiInv ⟨hu0, huv.trans hv1⟩ ⟨hu0.trans huv, hv1⟩ huv
  exact strictMono_stdPhi (by linarith : stdPhiInv u + lam < stdPhiInv v + lam)

/-- Monotonicity of `wangTransform lam` on all of `ℝ`. -/
theorem monotone_wangTransform (lam : ℝ) : Monotone (wangTransform lam) := by
  intro u v huv
  by_cases hu0 : u ≤ 0
  · rw [wangTransform_of_nonpos lam hu0]
    by_cases hv0 : v ≤ 0
    · rw [wangTransform_of_nonpos lam hv0]
    · by_cases hv1 : 1 ≤ v
      · rw [wangTransform_of_one_le lam hv1]; exact zero_le_one
      · rw [wangTransform_of_mem_Ioo lam ⟨not_le.mp hv0, not_le.mp hv1⟩]
        exact (stdPhi_pos _).le
  · by_cases hu1 : 1 ≤ u
    · have hv1 : 1 ≤ v := hu1.trans huv
      rw [wangTransform_of_one_le lam hu1, wangTransform_of_one_le lam hv1]
    · have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨(not_le.mp hu0).le, (not_le.mp hu1).le⟩
      by_cases hv1 : 1 ≤ v
      · rw [wangTransform_of_one_le lam hv1]
        rw [wangTransform_of_mem_Ioo lam ⟨not_le.mp hu0, not_le.mp hu1⟩]
        exact (stdPhi_lt_one _).le
      · have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨((not_le.mp hu0).trans_le huv).le, (not_le.mp hv1).le⟩
        exact (strictMonoOn_wangTransform lam).monotoneOn hu_mem hv_mem huv

/-- Continuity of `wangTransform lam` on `ℝ`. -/
theorem continuous_wangTransform (lam : ℝ) : Continuous (wangTransform lam) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx0 : x < 0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Eventually.mono (Iio_mem_nhds hx0) fun y hy ↦ (wangTransform_of_nonpos lam hy.le).symm)
  · by_cases hx1 : 1 < x
    · exact (continuousAt_const (y := (1 : ℝ))).congr
        (Eventually.mono (Ioi_mem_nhds hx1) fun y hy ↦ (wangTransform_of_one_le lam hy.le).symm)
    · rcases eq_or_lt_of_le (not_lt.mp hx0) with rfl | hx_pos
      · rw [ContinuousAt, wangTransform_of_nonpos lam le_rfl]
        have hbot : Tendsto (fun u : ℝ ↦ stdPhiInv u + lam) (𝓝[>] 0) atBot :=
          tendsto_stdPhiInv_zero.atBot_add tendsto_const_nhds
        have hright : Tendsto (wangTransform lam) (𝓝[>] 0) (𝓝 0) := by
          refine (tendsto_stdPhi_atBot.comp hbot).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
          exact (wangTransform_of_mem_Ioo lam hy).symm
        have hleft : Tendsto (wangTransform lam) (𝓝[≤] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun y hy ↦
            (wangTransform_of_nonpos lam hy).symm)
        have hsup : 𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] 0 = 𝓝 0 := by
          rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ]
        change Tendsto (wangTransform lam) (𝓝 0) (𝓝 0)
        conv_lhs => rw [← hsup]
        exact hleft.sup hright
      · rcases eq_or_lt_of_le (not_lt.mp hx1) with rfl | hx_lt1
        · rw [ContinuousAt, wangTransform_of_one_le lam le_rfl]
          have htop : Tendsto (fun u : ℝ ↦ stdPhiInv u + lam) (𝓝[<] 1) atTop :=
            tendsto_stdPhiInv_one.atTop_add tendsto_const_nhds
          have hleft : Tendsto (wangTransform lam) (𝓝[<] 1) (𝓝 1) := by
            refine (tendsto_stdPhi_atTop.comp htop).congr' ?_
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
            exact (wangTransform_of_mem_Ioo lam hy).symm
          have hright : Tendsto (wangTransform lam) (𝓝[≥] 1) (𝓝 1) :=
            tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun y hy ↦
              (wangTransform_of_one_le lam hy).symm)
          have hsup : 𝓝[<] (1 : ℝ) ⊔ 𝓝[≥] 1 = 𝓝 1 := by
            rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]
          change Tendsto (wangTransform lam) (𝓝 1) (𝓝 1)
          conv_lhs => rw [← hsup]
          exact hleft.sup hright
        · have hcont_q : ContinuousAt (fun u ↦ stdPhi (stdPhiInv u + lam)) x :=
            (continuous_stdPhi.continuousAt).comp
              ((continuousOn_stdPhiInv.continuousAt
                (Ioo_mem_nhds hx_pos hx_lt1)).add continuousAt_const)
          exact hcont_q.congr
            (Eventually.mono (Ioo_mem_nhds hx_pos hx_lt1) fun y hy ↦
              (wangTransform_of_mem_Ioo lam hy).symm)

/-- Every Wang transform `wangTransform lam` is a continuous distortion function. -/
theorem isDistortionFun_wangTransform (lam : ℝ) :
    ProbabilityTheory.IsDistortionFun (wangTransform lam) where
  continuousOn := (continuous_wangTransform lam).continuousOn
  monotoneOn := (monotone_wangTransform lam).monotoneOn _
  map_zero := wangTransform_of_nonpos lam le_rfl
  map_one := wangTransform_of_one_le lam le_rfl

/-- Every Wang transform `wangTransform lam` satisfies `IsMonotoneDistortion`. -/
instance instIsMonotoneDistortionWangTransform (lam : ℝ) :
    IsMonotoneDistortion (wangTransform lam) :=
  .of_isDistortionFun (isDistortionFun_wangTransform lam)

/-- Monotonicity of `wangTransform lam u` with respect to the stress parameter `lam`. -/
theorem wangTransform_mono_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (u : ℝ) :
    wangTransform lam₁ u ≤ wangTransform lam₂ u := by
  by_cases hu0 : u ≤ 0
  · simp [hu0]
  · by_cases hu1 : 1 ≤ u
    · simp [hu1]
    · have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hu0, not_le.mp hu1⟩
      rw [wangTransform_of_mem_Ioo lam₁ hu, wangTransform_of_mem_Ioo lam₂ hu]
      exact strictMono_stdPhi.monotone (by linarith : stdPhiInv u + lam₁ ≤ stdPhiInv u + lam₂)

/-- Dual symmetry of the Wang transform:
`dualDistortion (wangTransform lam) = wangTransform (-lam)`. -/
theorem dualDistortion_wangTransform (lam : ℝ) :
    ProbabilityTheory.dualDistortion (wangTransform lam) = wangTransform (-lam) := by
  ext u
  rw [ProbabilityTheory.dualDistortion_apply]
  by_cases hu0 : u ≤ 0
  · have h1u : 1 ≤ 1 - u := by linarith
    rw [wangTransform_of_nonpos (-lam) hu0, wangTransform_of_one_le lam h1u, sub_self]
  · by_cases hu1 : 1 ≤ u
    · have h1u : 1 - u ≤ 0 := by linarith
      rw [wangTransform_of_one_le (-lam) hu1, wangTransform_of_nonpos lam h1u, sub_zero]
    · have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hu0, not_le.mp hu1⟩
      have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [wangTransform_of_mem_Ioo lam h1u, wangTransform_of_mem_Ioo (-lam) hu]
      change 1 - stdPhi (stdPhiInv (1 - u) + lam) = stdPhi (stdPhiInv u + -lam)
      rw [stdPhiInv_one_sub hu, show -stdPhiInv u + lam = -(stdPhiInv u + -lam) by ring,
        stdPhi, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      change 1 - (1 - stdPhi (stdPhiInv u + -lam)) = stdPhi (stdPhiInv u + -lam)
      ring

private lemma wangTransform_rpow_tail_bound (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
      wangTransform lam u ≤ C * u ^ (3 / 4 : ℝ) ∧
        1 - wangTransform lam u ≤ C * (1 - u) ^ (3 / 4 : ℝ) := by
  suffices h_one : ∀ μ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, wangTransform μ u ≤ C * u ^ (3 / 4 : ℝ) by
    obtain ⟨C₁, hC₁, h₁⟩ := h_one lam
    obtain ⟨C₂, hC₂, h₂⟩ := h_one (-lam)
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun u hu ↦ ⟨?_, ?_⟩⟩
    · exact (h₁ u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hu.1 _))
    · have hdual : 1 - wangTransform lam u = wangTransform (-lam) (1 - u) := by
        have := congrFun (dualDistortion_wangTransform lam) (1 - u)
        simp only [ProbabilityTheory.dualDistortion_apply, sub_sub_cancel] at this
        linarith
      rw [hdual]
      exact (h₂ (1 - u) (Set.Icc.one_sub_mem hu)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
  intro μ
  let q₀ : ℝ := -max (4 * |μ| + 4) 12
  let u₀ : ℝ := stdPhi q₀
  have hu₀_pos : 0 < u₀ := stdPhi_pos q₀
  have hu₀_lt_one : u₀ < 1 := stdPhi_lt_one q₀
  have hM_pos : 12 ≤ max (4 * |μ| + 4) 12 := le_max_right _ _
  let K0 : ℝ := (2 * Real.sqrt (2 * Real.pi)) ^ (3 / 4 : ℝ)
  let C : ℝ := max (1 / u₀ ^ (3 / 4 : ℝ)) (K0 * Real.exp (9 / 2 * μ ^ 2 + 1))
  have hC_pos : 0 ≤ C := le_max_of_le_left (one_div_nonneg.mpr (Real.rpow_nonneg hu₀_pos.le _))
  refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  rcases le_or_gt u₀ u with hu_ge | hu_lt
  · have hu₀_rpow : 0 < u₀ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hu₀_pos _
    have h_rpow : 1 ≤ (1 / u₀ ^ (3 / 4 : ℝ)) * u ^ (3 / 4 : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hu₀_rpow, one_mul]
      exact Real.rpow_le_rpow hu₀_pos.le hu_ge (by norm_num)
    have hw_le_one : wangTransform μ u ≤ 1 :=
      (instIsMonotoneDistortionWangTransform μ).le_one hu
    exact hw_le_one.trans (h_rpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hu.1 _)))
  · have hu_lt1 : u < 1 := hu_lt.trans hu₀_lt_one
    have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_pos, hu_lt1⟩
    rw [wangTransform_of_mem_Ioo μ hu_mem]
    let z : ℝ := stdPhiInv u
    have hz_lt : z < q₀ := by
      have h1 : stdPhi z < stdPhi q₀ := by
        simpa [z, stdPhi_stdPhiInv hu_mem, u₀] using hu_lt
      exact strictMono_stdPhi.lt_iff_lt.mp h1
    have hzm_neg : z + μ ≤ -1 := by
      have hz_neg : z ≤ -(4 * |μ| + 4) := hz_lt.le.trans (neg_le_neg (le_max_left _ _))
      have : μ ≤ |μ| := le_abs_self μ
      linarith
    have hz_neg12 : z ≤ -12 := hz_lt.le.trans (neg_le_neg hM_pos)
    have h_u_eq : u = stdPhi z := (stdPhi_stdPhiInv hu_mem).symm
    have h_cdf_z_ge :
        2 * gaussianPDFReal 0 1 (-z) / (Real.sqrt ((-z) ^ 2 + 4) + (-z)) < u := by
      rw [h_u_eq, stdPhi, show cdf (gaussianReal 0 1) z = cdf (gaussianReal 0 1) (-(-z)) by simp,
        ← ProbabilityTheory.gaussianQ_eq_cdf_neg]
      exact ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (-z)
    have h_cdf_zm_le : stdPhi (z + μ) ≤ (1 / 2) * Real.exp (-(z + μ) ^ 2 / 2) := by
      rw [stdPhi, show cdf (gaussianReal 0 1) (z + μ) =
        cdf (gaussianReal 0 1) (-(-(z + μ))) by simp, ← ProbabilityTheory.gaussianQ_eq_cdf_neg]
      have hnonneg : 0 ≤ -(z + μ) := by linarith
      simpa only [neg_sq] using ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hnonneg
    have h_rad_le : Real.sqrt ((-z) ^ 2 + 4) + (-z) ≤ -4 * z := by
      have h1 : (-z) ^ 2 + 4 ≤ (-3 * z) ^ 2 := by nlinarith
      have h2 : Real.sqrt ((-z) ^ 2 + 4) ≤ -3 * z :=
        (Real.sqrt_le_iff).mpr ⟨by linarith, h1⟩
      linarith
    have h_phi_eq : gaussianPDFReal 0 1 (-z) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      simp [neg_div]
    have hpos_2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hpos_mz : 0 < -z := by linarith
    have h_u_lb : Real.exp (-z ^ 2 / 2) / (2 * Real.sqrt (2 * Real.pi) * (-z)) < u := by
      have hpos_rad : 0 < Real.sqrt ((-z) ^ 2 + 4) + (-z) := by positivity
      have h_eq : 2 * gaussianPDFReal 0 1 (-z) / (-4 * z) =
          Real.exp (-z ^ 2 / 2) / (2 * Real.sqrt (2 * Real.pi) * (-z)) := by
        rw [h_phi_eq]; field_simp [hpos_2pi.ne', hpos_mz.ne']; ring
      rw [← h_eq]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_left
        (mul_nonneg zero_le_two (gaussianPDFReal_nonneg _ _ _)) hpos_rad h_rad_le) h_cdf_z_ge
    have h_u_rpow_lb :
        (Real.exp (-z ^ 2 / 2)) ^ (3 / 4 : ℝ) /
            (2 * Real.sqrt (2 * Real.pi) * (-z)) ^ (3 / 4 : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
      have hden_pos : 0 < 2 * Real.sqrt (2 * Real.pi) * (-z) :=
        mul_pos (mul_pos zero_lt_two hpos_2pi) hpos_mz
      have hdiv_nonneg : 0 ≤ Real.exp (-z ^ 2 / 2) / (2 * Real.sqrt (2 * Real.pi) * (-z)) :=
        div_nonneg (Real.exp_pos _).le hden_pos.le
      have hdiv : (Real.exp (-z ^ 2 / 2) / (2 * Real.sqrt (2 * Real.pi) * (-z))) ^ (3 / 4 : ℝ) =
          (Real.exp (-z ^ 2 / 2)) ^ (3 / 4 : ℝ) /
            (2 * Real.sqrt (2 * Real.pi) * (-z)) ^ (3 / 4 : ℝ) :=
        Real.div_rpow (Real.exp_pos _).le hden_pos.le (3 / 4 : ℝ)
      rw [← hdiv]
      exact Real.rpow_le_rpow hdiv_nonneg h_u_lb.le (by norm_num)
    have h_exp_rpow : (Real.exp (-z ^ 2 / 2)) ^ (3 / 4 : ℝ) = Real.exp (-3 * z ^ 2 / 8) := by
      rw [← Real.exp_mul]; congr 1; ring
    have h_den_split : (2 * Real.sqrt (2 * Real.pi) * (-z)) ^ (3 / 4 : ℝ) =
        K0 * (-z) ^ (3 / 4 : ℝ) := by
      dsimp only [K0]
      exact Real.mul_rpow (by positivity) hpos_mz.le
    have h_mz_le_exp : (-z) ^ (3 / 4 : ℝ) ≤ Real.exp 1 * Real.exp (z ^ 2 / 16) := by
      have h1 : -z ≤ 1 + z ^ 2 / 12 := by nlinarith
      have h2 : (-z) ^ (3 / 4 : ℝ) ≤ -z := by
        have hz1 : 1 ≤ -z := by linarith
        conv_rhs => rw [← Real.rpow_one (-z)]
        exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
      have h3 : 1 + z ^ 2 / 16 ≤ Real.exp (z ^ 2 / 16) := by
        linarith [Real.add_one_le_exp (z ^ 2 / 16)]
      have h4 : -z ≤ Real.exp 1 * Real.exp (z ^ 2 / 16) := by
        have h_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp_pos : 0 < Real.exp (z ^ 2 / 16) := Real.exp_pos _
        have h_half : 1 + z ^ 2 / 12 ≤ 2 * (1 + z ^ 2 / 16) := by nlinarith
        calc
          -z ≤ 1 + z ^ 2 / 12 := h1
          _ ≤ 2 * (1 + z ^ 2 / 16) := h_half
          _ ≤ Real.exp 1 * Real.exp (z ^ 2 / 16) := by gcongr
      exact h2.trans h4
    have h_quad : -(z + μ) ^ 2 / 2 ≤ -3 * z ^ 2 / 8 - z ^ 2 / 16 + 9 / 2 * μ ^ 2 := by
      have : -3 * z ^ 2 / 8 - z ^ 2 / 16 + 9 / 2 * μ ^ 2 - -(z + μ) ^ 2 / 2 =
          (z / 4 + 2 * μ) ^ 2 + μ ^ 2 := by ring
      nlinarith [sq_nonneg (z / 4 + 2 * μ), sq_nonneg μ]
    have h_exp_prod : (1 / 2 : ℝ) * Real.exp (-(z + μ) ^ 2 / 2) ≤
        K0 * Real.exp (9 / 2 * μ ^ 2 + 1) * (u ^ (3 / 4 : ℝ)) := by
      have h_e1 : Real.exp (-(z + μ) ^ 2 / 2) ≤
          Real.exp (9 / 2 * μ ^ 2) * Real.exp (-z ^ 2 / 16) * Real.exp (-3 * z ^ 2 / 8) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [h_quad])
      have hK0_pos : 0 < K0 := Real.rpow_pos_of_pos (by positivity) _
      have h_div_le :
          Real.exp (9 / 2 * μ ^ 2) * Real.exp (-z ^ 2 / 16) * Real.exp (-3 * z ^ 2 / 8) ≤
          K0 * Real.exp (9 / 2 * μ ^ 2 + 1) *
            (Real.exp (-3 * z ^ 2 / 8) / (K0 * (-z) ^ (3 / 4 : ℝ))) := by
        have hzr_pos : 0 < (-z) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos_mz _
        rw [show K0 * Real.exp (9 / 2 * μ ^ 2 + 1) *
          (Real.exp (-3 * z ^ 2 / 8) / (K0 * (-z) ^ (3 / 4 : ℝ))) =
          Real.exp (9 / 2 * μ ^ 2) * Real.exp (-3 * z ^ 2 / 8) *
            (Real.exp 1 / (-z) ^ (3 / 4 : ℝ)) by
          rw [Real.exp_add]; field_simp [hK0_pos.ne', hzr_pos.ne']]
        have h_recip : Real.exp (-z ^ 2 / 16) ≤ Real.exp 1 / (-z) ^ (3 / 4 : ℝ) := by
          rw [le_div_iff₀ hzr_pos]
          calc
            Real.exp (-z ^ 2 / 16) * (-z) ^ (3 / 4 : ℝ)
                ≤ Real.exp (-z ^ 2 / 16) * (Real.exp 1 * Real.exp (z ^ 2 / 16)) :=
                  mul_le_mul_of_nonneg_left h_mz_le_exp (Real.exp_pos _).le
            _ = Real.exp 1 * (Real.exp (-z ^ 2 / 16) * Real.exp (z ^ 2 / 16)) := by ring
            _ = Real.exp 1 := by
                rw [← Real.exp_add, show -z ^ 2 / 16 + z ^ 2 / 16 = 0 by ring,
                  Real.exp_zero, mul_one]
        have h_eq' :
            Real.exp (9 / 2 * μ ^ 2) * Real.exp (-z ^ 2 / 16) * Real.exp (-3 * z ^ 2 / 8) =
            Real.exp (9 / 2 * μ ^ 2) * Real.exp (-3 * z ^ 2 / 8) *
              Real.exp (-z ^ 2 / 16) := by
          ring
        rw [h_eq']
        exact mul_le_mul_of_nonneg_left h_recip (by positivity)
      have h_half_le : (1 / 2 : ℝ) * Real.exp (-(z + μ) ^ 2 / 2) ≤
          Real.exp (-(z + μ) ^ 2 / 2) := by
        linarith [Real.exp_pos (-(z + μ) ^ 2 / 2)]
      have h_u_ge' : Real.exp (-3 * z ^ 2 / 8) / (K0 * (-z) ^ (3 / 4 : ℝ)) ≤ u ^ (3 / 4 : ℝ) := by
        rwa [← h_exp_rpow, ← h_den_split]
      calc
        (1 / 2 : ℝ) * Real.exp (-(z + μ) ^ 2 / 2) ≤ Real.exp (-(z + μ) ^ 2 / 2) := h_half_le
        _ ≤ Real.exp (9 / 2 * μ ^ 2) * Real.exp (-z ^ 2 / 16) * Real.exp (-3 * z ^ 2 / 8) := h_e1
        _ ≤ K0 * Real.exp (9 / 2 * μ ^ 2 + 1) *
              (Real.exp (-3 * z ^ 2 / 8) / (K0 * (-z) ^ (3 / 4 : ℝ))) := h_div_le
        _ ≤ K0 * Real.exp (9 / 2 * μ ^ 2 + 1) * u ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left h_u_ge' (by positivity)
    change stdPhi (stdPhiInv u + μ) ≤ C * u ^ (3 / 4 : ℝ)
    have hC_ge : K0 * Real.exp (9 / 2 * μ ^ 2 + 1) ≤ C := le_max_right _ _
    calc
      stdPhi (stdPhiInv u + μ) = stdPhi (z + μ) := rfl
      _ ≤ (1 / 2) * Real.exp (-(z + μ) ^ 2 / 2) := h_cdf_zm_le
      _ ≤ K0 * Real.exp (9 / 2 * μ ^ 2 + 1) * u ^ (3 / 4 : ℝ) := h_exp_prod
      _ ≤ C * u ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hu.1 _)

/-- Every square-integrable random variable (`MemLp X 2 P`) is distorted-integrable under any Wang
transform `wangTransform lam`. -/
theorem isDistortedIntegrable_wangTransform_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (lam : ℝ) :
    IsDistortedIntegrable (wangTransform lam) P X := by
  obtain ⟨C, hC0, hC⟩ := wangTransform_rpow_tail_bound lam
  have hX_sq : Integrable (fun ω ↦ (X ω) ^ 2) P := hX.integrable_sq
  have hX_meas : NullMeasurable X P := hX.aestronglyMeasurable.aemeasurable.nullMeasurable
  set M : ℝ := ∫ ω, (X ω) ^ 2 ∂P
  have hM : 0 ≤ M := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have h_pos_bound : ∀ x : ℝ, 0 < x → 1 - P.real {ω | X ω ≤ x} ≤ M / x ^ 2 := by
    intro x hx
    have hset : {ω | x < X ω} = (X ⁻¹' Set.Iic x)ᶜ := by ext ω; simp [not_le]
    have hcompl : 1 - P.real {ω | X ω ≤ x} = P.real {ω | x < X ω} := by
      rw [hset, probReal_compl_eq_one_sub₀ (hX_meas measurableSet_Iic)]
      rfl
    rw [hcompl]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg (X ω))
      hX_sq (x ^ 2)
    have hsub : {ω | x < X ω} ⊆ {ω | x ^ 2 ≤ (X ω) ^ 2} := fun ω (hω : x < X ω) ↦
      pow_le_pow_left₀ hx.le hω.le 2
    have hmono : P.real {ω | x < X ω} ≤ P.real {ω | x ^ 2 ≤ (X ω) ^ 2} :=
      measureReal_mono hsub (measure_ne_top P _)
    have hmul : x ^ 2 * P.real {ω | x < X ω} ≤ M :=
      (mul_le_mul_of_nonneg_left hmono (sq_nonneg x)).trans hmarkov
    exact (le_div_iff₀ (sq_pos_of_pos hx)).mpr (by linarith)
  have h_neg_bound : ∀ x : ℝ, x < 0 → P.real {ω | X ω ≤ x} ≤ M / x ^ 2 := by
    intro x hx
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg (X ω))
      hX_sq (x ^ 2)
    have hsub : {ω | X ω ≤ x} ⊆ {ω | x ^ 2 ≤ (X ω) ^ 2} := fun ω (hω : X ω ≤ x) ↦ by
      have hpow : (-x) ^ 2 ≤ (-X ω) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      change x ^ 2 ≤ (X ω) ^ 2
      linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-X ω) ^ 2 = (X ω) ^ 2 by ring]
    have hmono : P.real {ω | X ω ≤ x} ≤ P.real {ω | x ^ 2 ≤ (X ω) ^ 2} :=
      measureReal_mono hsub (measure_ne_top P _)
    have hmul : x ^ 2 * P.real {ω | X ω ≤ x} ≤ M :=
      (mul_le_mul_of_nonneg_left hmono (sq_nonneg x)).trans hmarkov
    exact (le_div_iff₀ (sq_pos_of_neg hx)).mpr (by linarith)
  have h_rpow_Ioi : IntegrableOn (fun x : ℝ ↦ C * M ^ (3 / 4 : ℝ) * x ^ (-3 / 2 : ℝ)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  let hw := instIsMonotoneDistortionWangTransform lam
  let g : ℝ → ℝ := fun x ↦ wangTransform lam (P.real {ω | X ω ≤ x})
  have hg : Monotone g := fun x y hxy ↦
    hw.monotoneOn ⟨measureReal_nonneg, measureReal_le_one⟩
      ⟨measureReal_nonneg, measureReal_le_one⟩ (measureReal_mono fun _ h ↦ le_trans h hxy)
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ hw.nonneg ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg1 : ∀ x, g x ≤ 1 := fun _ ↦ hw.le_one ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg_meas : Measurable g := hg.measurable
  have h1 : IntegrableOn (fun x ↦ 1 - g x) (Set.Ioi 0) := by
    have h_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [h_split, integrableOn_union]
    refine ⟨integrableOn_one_sub_monotone_bdd_Ioc hg hg0 hg1 0 1, ?_⟩
    refine h_rpow_Ioi.mono' (measurable_const.sub hg_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have h_nn : 0 ≤ 1 - g x := sub_nonneg.mpr (hg1 x)
    rw [Real.norm_of_nonneg h_nn]
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have h_rpow_eq : (M / x ^ 2) ^ (3 / 4 : ℝ) = M ^ (3 / 4 : ℝ) * x ^ (-3 / 2 : ℝ) := by
      rw [Real.div_rpow hM (sq_nonneg x), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
      norm_num
    have h_rpow_bound : (1 - P.real {ω | X ω ≤ x}) ^ (3 / 4 : ℝ) ≤ (M / x ^ 2) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (sub_nonneg.mpr measureReal_le_one) (h_pos_bound x hx_pos) (by norm_num)
    calc
      1 - g x ≤ C * (1 - P.real {ω | X ω ≤ x}) ^ (3 / 4 : ℝ) :=
        (hC (P.real {ω | X ω ≤ x}) ⟨measureReal_nonneg, measureReal_le_one⟩).2
      _ ≤ C * (M / x ^ 2) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left h_rpow_bound hC0
      _ = C * M ^ (3 / 4 : ℝ) * x ^ (-3 / 2 : ℝ) := by
        rw [h_rpow_eq]; ring
  have h2 : IntegrableOn g (Set.Iic 0) := by
    have h_split : Set.Iic (0 : ℝ) = Set.Iio (-1) ∪ Set.Icc (-1) 0 := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      constructor
      · intro hx
        rcases lt_or_ge x (-1) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hx⟩
      · rintro (h | h)
        · linarith
        · exact h.2
    rw [h_split, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h_rpow_Iio : IntegrableOn (fun x : ℝ ↦ C * M ^ (3 / 4 : ℝ) * (-x) ^ (-3 / 2 : ℝ))
          (Set.Iio (-1)) := by
        have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
          Measure.measurePreserving_neg volume
        have hme : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
          (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
        have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 1 = Set.Iio (-1) := by
          ext x; simp [lt_neg]
        have hmap := hmp.integrableOn_comp_preimage hme
          (f := fun y : ℝ ↦ C * M ^ (3 / 4 : ℝ) * y ^ (-3 / 2 : ℝ)) (s := Set.Ioi 1)
        rw [hpre] at hmap
        exact hmap.mpr h_rpow_Ioi
      refine h_rpow_Iio.mono' hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x (hx : x < -1)
      rw [Real.norm_of_nonneg (hg0 x)]
      have hx_neg : x < 0 := hx.trans (by norm_num)
      have hmx_pos : 0 < -x := neg_pos.mpr hx_neg
      have h_rpow_eq : (M / x ^ 2) ^ (3 / 4 : ℝ) = M ^ (3 / 4 : ℝ) * (-x) ^ (-3 / 2 : ℝ) := by
        rw [show x ^ 2 = (-x) ^ 2 by ring, Real.div_rpow hM (sq_nonneg (-x)),
          ← Real.rpow_natCast (-x) 2, ← Real.rpow_mul hmx_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hmx_pos.le]
        norm_num
      have h_rpow_bound : (P.real {ω | X ω ≤ x}) ^ (3 / 4 : ℝ) ≤ (M / x ^ 2) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow measureReal_nonneg (h_neg_bound x hx_neg) (by norm_num)
      calc
        g x ≤ C * (P.real {ω | X ω ≤ x}) ^ (3 / 4 : ℝ) :=
          (hC (P.real {ω | X ω ≤ x}) ⟨measureReal_nonneg, measureReal_le_one⟩).1
        _ ≤ C * (M / x ^ 2) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left h_rpow_bound hC0
        _ = C * M ^ (3 / 4 : ℝ) * (-x) ^ (-3 / 2 : ℝ) := by
          rw [h_rpow_eq]; ring
    · have hsub : Set.Icc (-1 : ℝ) 0 ⊆ Set.Ioc (-2) 0 := Set.Icc_subset_Ioc_left (by norm_num)
      exact (integrableOn_monotone_bdd_Ioc hg hg0 hg1 (-2) 0).mono_set hsub
  exact ⟨h1, h2⟩

/-- Acceptability of a cash flow `X` with respect to a family `𝓜` of probability measures on `Ω`:
`E_Q[X] ≥ 0` for every measure `Q ∈ 𝓜`. -/
def IsAcceptableByMeasures {Ω : Type*} [MeasurableSpace Ω] (𝓜 : Set (Measure Ω))
    (X : Ω → ℝ) : Prop :=
  ∀ Q ∈ 𝓜, Integrable X Q ∧ 0 ≤ ∫ ω, X ω ∂Q

/-- Unfolding of `IsAcceptableByMeasures`. -/
theorem isAcceptableByMeasures_def {Ω : Type*} [MeasurableSpace Ω] (𝓜 : Set (Measure Ω))
    (X : Ω → ℝ) : IsAcceptableByMeasures 𝓜 X ↔ ∀ Q ∈ 𝓜, Integrable X Q ∧ 0 ≤ ∫ ω, X ω ∂Q :=
  Iff.rfl

/-- Wang-distortion acceptability at stress level `lam ≥ 0`: `E_{g_lam}[X] ≥ 0`. -/
def IsWangAcceptable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ)
    (X : Ω → ℝ) : Prop :=
  IsDistortedIntegrable (wangTransform lam) P X ∧ 0 ≤ distortedExpectation (wangTransform lam) P X

/-- Unfolding of `IsWangAcceptable`. -/
theorem isWangAcceptable_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ)
    (X : Ω → ℝ) :
    IsWangAcceptable P lam X ↔
      IsDistortedIntegrable (wangTransform lam) P X ∧
        0 ≤ distortedExpectation (wangTransform lam) P X :=
  Iff.rfl

/-- Translation invariance characterization of acceptability: `X - p` is `g_lam`-acceptable if
and only if `p ≤ E_{g_lam}[X]` (assuming `IsDistortedIntegrable (wangTransform lam) P X`). -/
theorem isWangAcceptable_sub_const_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (lam : ℝ) {X : Ω → ℝ}
    (hint : IsDistortedIntegrable (wangTransform lam) P X) (p : ℝ) :
    IsWangAcceptable P lam (fun ω ↦ X ω - p) ↔
      p ≤ distortedExpectation (wangTransform lam) P X := by
  have hint_sub : IsDistortedIntegrable (wangTransform lam) P (fun ω ↦ X ω - p) :=
    (isDistortedIntegrable_sub_const (instIsMonotoneDistortionWangTransform lam) P X p).mpr hint
  rw [isWangAcceptable_def,
    distortedExpectation_sub_const (instIsMonotoneDistortionWangTransform lam) P hint p]
  exact ⟨fun h ↦ sub_nonneg.mp h.2, fun hp ↦ ⟨hint_sub, sub_nonneg.mpr hp⟩⟩

/-- Two-price conic-finance bid price of a random cash flow `X` at stress level `lam`:
`sup {p ∈ ℝ | IsWangAcceptable P lam (X - p)}`. -/
noncomputable def bidPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ)
    (X : Ω → ℝ) : ℝ :=
  sSup {p : ℝ | IsWangAcceptable P lam (fun ω ↦ X ω - p)}

/-- Unfolding of `bidPrice`. -/
theorem bidPrice_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ) (X : Ω → ℝ) :
    bidPrice P lam X = sSup {p : ℝ | IsWangAcceptable P lam (fun ω ↦ X ω - p)} :=
  rfl

/-- Two-price conic-finance ask price of a random cash flow `X` at stress level `lam`:
`inf {p ∈ ℝ | IsWangAcceptable P lam (p - X)}`. -/
noncomputable def askPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ)
    (X : Ω → ℝ) : ℝ :=
  sInf {p : ℝ | IsWangAcceptable P lam (fun ω ↦ p - X ω)}

/-- Unfolding of `askPrice`. -/
theorem askPrice_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ) (X : Ω → ℝ) :
    askPrice P lam X = sInf {p : ℝ | IsWangAcceptable P lam (fun ω ↦ p - X ω)} :=
  rfl

/-- Closed-form bid price `bidPrice P lam X = E_{g_lam}[X]`. -/
theorem bidPrice_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {lam : ℝ} {X : Ω → ℝ} (hint : IsDistortedIntegrable (wangTransform lam) P X) :
    bidPrice P lam X = distortedExpectation (wangTransform lam) P X := by
  rw [bidPrice_def]
  have hset : {p : ℝ | IsWangAcceptable P lam (fun ω ↦ X ω - p)} =
      Set.Iic (distortedExpectation (wangTransform lam) P X) := by
    ext p
    exact isWangAcceptable_sub_const_iff P lam hint p
  rw [hset, csSup_Iic]

/-- Closed-form ask price `askPrice P lam X = -E_{g_lam}[-X]`. -/
theorem askPrice_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {lam : ℝ} {X : Ω → ℝ}
    (hint_neg : IsDistortedIntegrable (wangTransform lam) P (fun ω ↦ -X ω)) :
    askPrice P lam X = -distortedExpectation (wangTransform lam) P (fun ω ↦ -X ω) := by
  rw [askPrice_def]
  have hset : {p : ℝ | IsWangAcceptable P lam (fun ω ↦ p - X ω)} =
      Set.Ici (-distortedExpectation (wangTransform lam) P (fun ω ↦ -X ω)) := by
    ext p
    have heq : (fun ω ↦ p - X ω) = fun ω ↦ -X ω - (-p) := by ext ω; ring
    change IsWangAcceptable P lam (fun ω ↦ p - X ω) ↔
      -distortedExpectation (wangTransform lam) P (fun ω ↦ -X ω) ≤ p
    rw [heq, isWangAcceptable_sub_const_iff P lam hint_neg (-p)]
    exact neg_le
  rw [hset, csInf_Ici]

/-- Dual-distortion closed-form ask price `askPrice P lam X = E_{g_{-lam}}[X]`. -/
theorem askPrice_eq_dual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {lam : ℝ} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hint_dual : IsDistortedIntegrable (wangTransform (-lam)) P X) :
    askPrice P lam X = distortedExpectation (wangTransform (-lam)) P X := by
  have h_dual : ProbabilityTheory.dualDistortion (wangTransform lam) = wangTransform (-lam) :=
    dualDistortion_wangTransform lam
  have hint_neg : IsDistortedIntegrable (wangTransform lam) P (fun ω ↦ -X ω) := by
    rw [show (fun ω ↦ -X ω) = -X from rfl,
      isDistortedIntegrable_neg_iff_dualDistortion (wangTransform lam) P hX, h_dual]
    exact hint_dual
  rw [askPrice_eq P hint_neg,
    show (fun ω ↦ -X ω) = -X from rfl,
    neg_distortedExpectation_neg_eq_dualDistortion (wangTransform lam) P hX, h_dual]

/-- Bid–ask ordering `bidPrice P lam X ≤ askPrice P lam X` for any stress `lam ≥ 0`. -/
theorem bidPrice_le_askPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {lam : ℝ} (hlam : 0 ≤ lam)
    (hint_pos : IsDistortedIntegrable (wangTransform lam) P X)
    (hint_neg : IsDistortedIntegrable (wangTransform (-lam)) P X) :
    bidPrice P lam X ≤ askPrice P lam X := by
  rw [bidPrice_eq P hint_pos, askPrice_eq_dual P hX hint_neg]
  exact distortedExpectation_le_of_le_on_Icc (fun u _ ↦ wangTransform_mono_lam (by linarith) u)
    P hint_neg hint_pos

/-- Bid and ask prices coincide with the physical expectation when `lam = 0`. -/
theorem bidPrice_zero_eq_askPrice_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    bidPrice P 0 X = ∫ ω, X ω ∂P ∧ askPrice P 0 X = ∫ ω, X ω ∂P := by
  have hint_id : IsDistortedIntegrable id P X := isDistortedIntegrable_id_of_integrable hX
  have hint0 : IsDistortedIntegrable (wangTransform 0) P X := by
    refine ⟨?_, ?_⟩
    · refine hint_id.1.congr (ae_of_all _ fun x ↦ ?_)
      simp [wangTransform_zero_eq_on_Icc ⟨measureReal_nonneg, measureReal_le_one⟩]
    · refine hint_id.2.congr (ae_of_all _ fun x ↦ ?_)
      simp [wangTransform_zero_eq_on_Icc ⟨measureReal_nonneg, measureReal_le_one⟩]
  have h_eq : distortedExpectation (wangTransform 0) P X = ∫ ω, X ω ∂P := by
    have heq : distortedExpectation (wangTransform 0) P X = distortedExpectation id P X := by
      rw [distortedExpectation_apply, distortedExpectation_apply]
      have h1 : (fun x : ℝ ↦ 1 - wangTransform 0 (P.real {ω | X ω ≤ x})) =
          fun x ↦ 1 - id (P.real {ω | X ω ≤ x}) := by
        ext x; simp [wangTransform_zero_eq_on_Icc ⟨measureReal_nonneg, measureReal_le_one⟩]
      have h2 : (fun x : ℝ ↦ wangTransform 0 (P.real {ω | X ω ≤ x})) =
          fun x ↦ id (P.real {ω | X ω ≤ x}) := by
        ext x; simp [wangTransform_zero_eq_on_Icc ⟨measureReal_nonneg, measureReal_le_one⟩]
      rw [h1, h2]
    rw [heq, distortedExpectation_id_eq_integral hX]
  refine ⟨?_, ?_⟩
  · rw [bidPrice_eq P hint0, h_eq]
  · have h_neg0 : (-0 : ℝ) = 0 := neg_zero
    rw [askPrice_eq_dual P hX.aemeasurable (by simpa [h_neg0] using hint0), h_neg0, h_eq]

/-- Bid price of a European call payoff `(Y - K)^+` as a Stieltjes integral over `(K, ∞)`. -/
theorem bidPrice_callPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (lam : ℝ)
    (hint : IsDistortedIntegrable (wangTransform lam) P Y) (K : ℝ) :
    bidPrice P lam (fun ω ↦ max (Y ω - K) 0) =
      ∫ᵛ x in Set.Ioi K, (x - K) ∂<•(bv_comp_cdf
        (instIsMonotoneDistortionWangTransform lam) (P.map Y)).vectorMeasure := by
  have hint_call : IsDistortedIntegrable (wangTransform lam) P (fun ω ↦ max (Y ω - K) 0) :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform lam) hint K
  rw [bidPrice_eq P hint_call,
    distortedExpectation_callPayoff_eq_stieltjes (isDistortionFun_wangTransform lam) hY hint K]

/-- Ask price of a European call payoff `(Y - K)^+` as a Stieltjes integral over `(K, ∞)`. -/
theorem askPrice_callPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (lam : ℝ)
    (hint_neg : IsDistortedIntegrable (wangTransform (-lam)) P Y) (K : ℝ) :
    askPrice P lam (fun ω ↦ max (Y ω - K) 0) =
      ∫ᵛ x in Set.Ioi K, (x - K) ∂<•(bv_comp_cdf
        (instIsMonotoneDistortionWangTransform (-lam)) (P.map Y)).vectorMeasure := by
  have hint_call : IsDistortedIntegrable (wangTransform (-lam)) P (fun ω ↦ max (Y ω - K) 0) :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform (-lam)) hint_neg K
  have hmeas_call : AEMeasurable (fun ω ↦ max (Y ω - K) 0) P :=
    (hY.sub aemeasurable_const).max aemeasurable_const
  rw [askPrice_eq_dual P hmeas_call hint_call,
    distortedExpectation_callPayoff_eq_stieltjes (isDistortionFun_wangTransform (-lam))
      hY hint_neg K]

/-- Bid price of a European put payoff `(K - Y)^+` as a Stieltjes integral over `(-∞, K]`. -/
theorem bidPrice_putPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (lam : ℝ)
    (hint_neg : IsDistortedIntegrable (wangTransform (-lam)) P Y) (K : ℝ) :
    bidPrice P lam (fun ω ↦ max (K - Y ω) 0) =
      ∫ᵛ x in Set.Iic K, (K - x) ∂<•(bv_comp_cdf
        (instIsMonotoneDistortionWangTransform (-lam)) (P.map Y)).vectorMeasure := by
  have hint_dual : IsDistortedIntegrable (ProbabilityTheory.dualDistortion (wangTransform lam))
      P Y := by
    rwa [dualDistortion_wangTransform lam]
  have hint_put : IsDistortedIntegrable (wangTransform lam) P (fun ω ↦ max (K - Y ω) 0) :=
    isDistortedIntegrable_putPayoff (instIsMonotoneDistortionWangTransform lam) hY hint_dual K
  rw [bidPrice_eq P hint_put,
    distortedExpectation_putPayoff_eq_stieltjes (isDistortionFun_wangTransform lam) hY hint_dual K]
  have hbv : (bv_comp_cdf (.of_isDistortionFun (isDistortionFun_wangTransform lam).dualDistortion)
      (P.map Y)).vectorMeasure =
      (bv_comp_cdf (instIsMonotoneDistortionWangTransform (-lam)) (P.map Y)).vectorMeasure := by
    apply VectorMeasure.ext_of_Icc
    intro a b hab
    rw [(bv_comp_cdf (.of_isDistortionFun (isDistortionFun_wangTransform lam).dualDistortion)
        (P.map Y)).vectorMeasure_Icc hab,
      (bv_comp_cdf (instIsMonotoneDistortionWangTransform (-lam))
        (P.map Y)).vectorMeasure_Icc hab]
    have hfun : (fun x : ℝ ↦
        ProbabilityTheory.dualDistortion (wangTransform lam) (cdf (P.map Y) x)) =
        fun x ↦ wangTransform (-lam) (cdf (P.map Y) x) := by
      ext x; rw [dualDistortion_wangTransform lam]
    simp only [hfun]
  rw [hbv]

/-- Ask price of a European put payoff `(K - Y)^+` as a Stieltjes integral over `(-∞, K]`. -/
theorem askPrice_putPayoff_eq_stieltjes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (lam : ℝ)
    (hint : IsDistortedIntegrable (wangTransform lam) P Y) (K : ℝ) :
    askPrice P lam (fun ω ↦ max (K - Y ω) 0) =
      ∫ᵛ x in Set.Iic K, (K - x) ∂<•(bv_comp_cdf
        (instIsMonotoneDistortionWangTransform lam) (P.map Y)).vectorMeasure := by
  have hint_put : IsDistortedIntegrable (wangTransform (-lam)) P (fun ω ↦ max (K - Y ω) 0) := by
    refine isDistortedIntegrable_putPayoff (instIsMonotoneDistortionWangTransform (-lam)) hY ?_ K
    simpa [dualDistortion_wangTransform] using hint
  have hmeas_put : AEMeasurable (fun ω ↦ max (K - Y ω) 0) P :=
    (aemeasurable_const.sub hY).max aemeasurable_const
  rw [askPrice_eq_dual P hmeas_put hint_put,
    distortedExpectation_putPayoff_eq_stieltjes (isDistortionFun_wangTransform (-lam)) hY
      (by simpa [dualDistortion_wangTransform] using hint) K]
  have hbv : (bv_comp_cdf (.of_isDistortionFun
        (isDistortionFun_wangTransform (-lam)).dualDistortion) (P.map Y)).vectorMeasure =
      (bv_comp_cdf (instIsMonotoneDistortionWangTransform lam) (P.map Y)).vectorMeasure := by
    apply VectorMeasure.ext_of_Icc
    intro a b hab
    rw [(bv_comp_cdf (.of_isDistortionFun
        (isDistortionFun_wangTransform (-lam)).dualDistortion) (P.map Y)).vectorMeasure_Icc hab,
      (bv_comp_cdf (instIsMonotoneDistortionWangTransform lam)
        (P.map Y)).vectorMeasure_Icc hab]
    have hfun : (fun x : ℝ ↦
        ProbabilityTheory.dualDistortion (wangTransform (-lam)) (cdf (P.map Y) x)) =
        fun x ↦ wangTransform lam (cdf (P.map Y) x) := by
      ext x; rw [dualDistortion_wangTransform (-lam), neg_neg]
    simp only [hfun]
  rw [hbv]

end WangPricing

end Papers.arxiv_2406_16373
