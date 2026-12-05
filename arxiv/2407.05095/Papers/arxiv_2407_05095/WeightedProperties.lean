module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Weighted cone-volume
   measures of pseudo-cones", arXiv:2407.05095v1, https://arxiv.org/abs/2407.05095v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05095.Measures

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Representation, Support-Function Identity, and Finiteness of Weighted Measures

Formalization of Lemmas 3, 4, and 5 (`\label{L3.3}`, `\label{L3.5}`, `\label{L3.6a}`) from
Section 4 (`\label{sec3}`) of Rolf Schneider, *Weighted cone-volume measures of pseudo-cones*
(`arXiv:2407.05095`):

- **Spherical radial integration for $S_{n-1}^\Theta(K, \cdot)$**
  (`weightedSurfaceAreaMeasure_eq_map_omegaCone`,
  `lintegral_weightedSurfaceAreaMeasure_eq_lintegral_omegaCone`, and
  `integral_weightedSurfaceAreaMeasure_eq_integral_omegaCone`, Lemma 3 / `\label{L3.3}`).
- **Support-weighted representation of $V_K^\Theta$**
  (`weightedConeVolumeMeasure_eq_div_lintegral` and
  `weightedConeVolumeMeasure_eq_div_integral`, Lemma 4 / `\label{L3.5}`):
  $V_K^\Theta(\omega) = \frac{1}{n - q}
  \int_\omega \overline{h}_K \, \mathrm{d}S_{n-1}^\Theta(K, \cdot)$.
- **Finiteness of $S_{n-1}^\Theta(K, \cdot)$ and $V_K^\Theta$**
  (`isFiniteMeasure_weightedSurfaceAreaMeasure` and `isFiniteMeasure_weightedConeVolumeMeasure`,
  Lemma 5 / `\label{L3.6a}`).

## Source correspondence

`main.tex` (Section `\label{sec3}`):
- `\label{L3.3}`: `weightedSurfaceAreaMeasure_eq_map_omegaCone`,
  `lintegral_weightedSurfaceAreaMeasure_eq_lintegral_omegaCone`,
  `integral_weightedSurfaceAreaMeasure_eq_integral_omegaCone`.
- `\label{L3.5}`, `\label{3.1x}`, `\label{3.3a}`:
  `weightedConeVolumeMeasure_eq_div_lintegral`, `weightedConeVolumeMeasure_eq_div_integral`.
- `\label{L3.6a}`: `isFiniteMeasure_weightedSurfaceAreaMeasure`,
  `isFiniteMeasure_weightedConeVolumeMeasure`.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric Module Set Topology TauCeti
open scoped ENNReal Function NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_05095

section WeightedProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Partial spherical Gauss map sending `v : Metric.sphere (0 : E) 1` to `Sum.inr u` when
`radialGaussMapPC K v = u ∈ omegaDualCone C`, and to `Sum.inl ()` otherwise. -/
noncomputable def rayDualOpt (C : ProperCone ℝ E) (K : Set E)
    (v : Metric.sphere (0 : E) 1) : Unit ⊕ omegaDualCone C := by
  classical
  exact if hv : radialGaussMapPC K v ∈ omegaDualCone C then
    Sum.inr ⟨radialGaussMapPC K v, hv⟩
  else
    Sum.inl ()

/-- Surface area Jacobian density
$\Theta(\bm{r}_K(v))\,\rho_K(v)^{n - 1} / |\langle v, \alpha_K(v) \rangle|$ on the spherical
cone $\Omega_C$. -/
noncomputable def surfDensity (K : Set E) (Θ : E → ℝ)
    (v : Metric.sphere (0 : E) 1) : ℝ≥0∞ :=
  ENNReal.ofReal (Θ (pseudoRadialMap K v) *
    (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) / |⟪v.1, (radialGaussMapPC K v).1⟫|))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `surfDensity`. -/
theorem surfDensity_def (K : Set E) (Θ : E → ℝ) (v : Metric.sphere (0 : E) 1) :
    surfDensity K Θ v = ENNReal.ofReal (Θ (pseudoRadialMap K v) *
      (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) / |⟪v.1, (radialGaussMapPC K v).1⟫|)) := rfl

private lemma aemeasurable_surfDensity {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} (hΘ_cont : ContinuousOn Θ ((C : Set E) \ {0})) :
    AEMeasurable (surfDensity K Θ) (((volume : Measure E).toSphere).restrict (omegaCone C)) := by
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  let U : Set (Metric.sphere (0 : E) 1) := omegaCone C \ singularRadialDirs K
  have hU_eq : ((volume : Measure E).toSphere).restrict (omegaCone C) =
      ((volume : Measure E).toSphere).restrict U := by
    refine Measure.restrict_congr_set ?_
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun v hv ↦ ?_) (toSphere_singularRadialDirs_eq_zero hK),
      measure_mono_null (fun v hv ↦ False.elim (hv.2 hv.1.1))
        (toSphere_singularRadialDirs_eq_zero hK)⟩
    by_contra hnot
    exact hv.2 ⟨hv.1, hnot⟩
  have hcont_U : ContinuousOn (surfDensity K Θ) U := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ ?_)
    · refine hΘ_cont.comp ((continuousOn_pseudoRadialMap hK).mono Set.sdiff_subset) (fun v hv ↦ ?_)
      have hfr := pseudoRadialMap_mem_innerFrontier hK hv.1
      exact ⟨interior_subset hfr.2,
        fun h0 ↦ hK.zero_notMem (h0 ▸ hK.isClosed.frontier_subset hfr.1)⟩
    · refine ContinuousOn.div
        (((continuousOn_pseudoRadialFun_omegaCone hK).mono Set.sdiff_subset).pow _)
        (continuous_abs.comp_continuousOn (ContinuousOn.inner continuous_subtype_val.continuousOn
          (continuous_subtype_val.comp_continuousOn (continuousOn_radialGaussMapPC hK hint))))
        (fun v hv ↦ (abs_inner_radialGaussMapPC_pos hK hv.1).ne')
  rw [hU_eq]
  exact hcont_U.aemeasurable₀
    ((isOpen_omegaCone C).measurableSet.nullMeasurableSet.diff
      (NullMeasurableSet.of_null (toSphere_singularRadialDirs_eq_zero hK)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma preimage_rayDualOpt_inr (C : ProperCone ℝ E) (K : Set E)
    (s : Set (omegaDualCone C)) :
    rayDualOpt C K ⁻¹' (Sum.inr '' s) = (radialGaussMapPC K) ⁻¹' coeDualSet C s := by
  classical
  ext v
  by_cases hv : radialGaussMapPC K v ∈ omegaDualCone C
  · have hr : rayDualOpt C K v = Sum.inr ⟨radialGaussMapPC K v, hv⟩ := by
      simp [rayDualOpt, hv]
    simp only [mem_preimage, hr, mem_image, Sum.inr.injEq, coeDualSet_def]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, congrArg Subtype.val heq⟩,
      fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, Subtype.ext heq⟩⟩
  · have hr : rayDualOpt C K v = Sum.inl () := by
      simp [rayDualOpt, hv]
    simp only [mem_preimage, hr, mem_image, reduceCtorEq, and_false, exists_false, false_iff,
      coeDualSet_def]
    rintro ⟨u, _, hsu⟩
    exact hv (hsu ▸ u.2)

private lemma nullMeasurableSet_omegaCone_inter_preimage {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {A : Set (omegaDualCone C)} (hA : MeasurableSet A) :
    NullMeasurableSet (omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C A)
      ((volume : Measure E).toSphere) := by
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  let N : Set (Metric.sphere (0 : E) 1) :=
    toMeasurable ((volume : Measure E).toSphere) (singularRadialDirs K)
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : ((volume : Measure E).toSphere) N = 0 := by
    rw [measure_toMeasurable]; exact toSphere_singularRadialDirs_eq_zero hK
  let U : Set (Metric.sphere (0 : E) 1) := omegaCone C \ N
  have hU_meas : MeasurableSet U := (isOpen_omegaCone C).measurableSet.diff hN_meas
  have hU_sub : U ⊆ omegaCone C \ singularRadialDirs K := fun v hv ↦
    ⟨hv.1, fun hs ↦ hv.2 (subset_toMeasurable _ _ hs)⟩
  have hcont : ContinuousOn (radialGaussMapPC K) U :=
    (continuousOn_radialGaussMapPC hK hint).mono hU_sub
  have hsub_meas : Measurable (U.domRestrict (radialGaussMapPC K)) := hcont.domRestrict.measurable
  have hAs : MeasurableSet (coeDualSet C A) :=
    (MeasurableEmbedding.subtype_coe
      (isOpen_omegaDualCone C).measurableSet).measurableSet_image.mpr hA
  have himg_meas : MeasurableSet
      (Subtype.val '' ((U.domRestrict (radialGaussMapPC K)) ⁻¹' coeDualSet C A)) :=
    (MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.mpr (hsub_meas hAs)
  have heq : Subtype.val '' ((U.domRestrict (radialGaussMapPC K)) ⁻¹' coeDualSet C A) =
      U ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C A := by
    ext v
    simp only [mem_image, mem_preimage, Set.domRestrict_apply, Subtype.exists, exists_and_right,
      exists_eq_right, mem_inter_iff]
    tauto
  rw [heq] at himg_meas
  refine himg_meas.nullMeasurableSet.congr ?_
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (fun v hv ↦ False.elim (hv.2 ⟨hv.1.1.1, hv.1.2⟩)) hN_zero,
    measure_mono_null (fun v hv ↦ ?_) hN_zero⟩
  by_contra hvN
  exact hv.2 ⟨⟨hv.1.1, hvN⟩, hv.1.2⟩

private lemma nullMeasurableSet_preimage_on_restrict {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {A : Set (omegaDualCone C)} (hA : MeasurableSet A) :
    NullMeasurableSet ((radialGaussMapPC K) ⁻¹' coeDualSet C A)
      (((volume : Measure E).toSphere).restrict (omegaCone C)) := by
  have h1 := (nullMeasurableSet_omegaCone_inter_preimage hint hK hA).mono_ac
    (Measure.restrict_le_self (s := omegaCone C)).absolutelyContinuous
  refine h1.congr ?_
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 h.1.2)) measure_empty, ?_⟩
  rw [Measure.restrict_apply' (isOpen_omegaCone C).measurableSet]
  have hemp : ((radialGaussMapPC K) ⁻¹' coeDualSet C A \
      (omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C A)) ∩ omegaCone C = ∅ := by
    ext v; simp
  rw [hemp, measure_empty]

private lemma measurableEmbedding_inr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : β → α ⊕ β) where
  injective := Sum.inr_injective
  measurable := measurable_inr
  measurableSet_image' s hs := by
    rw [measurableSet_sum_iff]
    exact ⟨by simp, by simpa [Set.preimage_image_eq _ Sum.inr_injective] using hs⟩

private lemma aemeasurable_of_continuousOn_diff_null {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} {S U : Set α} {g₀ : α → β} {f : α → Unit ⊕ β}
    (hU_meas : MeasurableSet U) (_hU_sub : U ⊆ S) (hdiff : μ (S \ U) = 0)
    (hcont : ContinuousOn g₀ U)
    (hf_in : ∀ x ∈ U, f x = Sum.inr (g₀ x))
    (hf_out : ∀ x ∉ S, f x = Sum.inl ()) :
    AEMeasurable f μ := by
  classical
  let B : Set α := toMeasurable μ (S \ U)
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ (S \ U)
  have hB_zero : μ B = 0 := by rw [measure_toMeasurable]; exact hdiff
  let G : Set α := U \ B
  have hG_meas : MeasurableSet G := hU_meas.diff hB_meas
  have hG_cont : ContinuousOn g₀ G := hcont.mono Set.sdiff_subset
  have hG_sub : Measurable (G.domRestrict g₀) := hG_cont.domRestrict.measurable
  let f' : α → Unit ⊕ β := fun x ↦ if hx : x ∈ G then Sum.inr (g₀ x) else Sum.inl ()
  refine ⟨f', fun t ht ↦ ?_, ?_⟩
  · have hpre : f' ⁻¹' t = (if Sum.inl () ∈ t then Gᶜ else ∅) ∪
        Subtype.val '' ((G.domRestrict g₀) ⁻¹' (Sum.inr ⁻¹' t)) := by
      ext x; by_cases hx : x ∈ G <;> simp [f', hx]
    rw [hpre]
    refine MeasurableSet.union (by split_ifs <;> simp [hG_meas.compl]) ?_
    exact (MeasurableEmbedding.subtype_coe hG_meas).measurableSet_image.mpr
      (hG_sub (ht.preimage measurable_inr))
  · change μ {x | ¬ (f x = f' x)} = 0
    refine measure_mono_null (fun x hx ↦ ?_) hB_zero
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hxB
    apply hx
    by_cases hxU : x ∈ U
    · have hxG : x ∈ G := ⟨hxU, hxB⟩
      simp [f', hxG, hf_in x hxU]
    · have hxS : x ∉ S := fun hS ↦ hxB (subset_toMeasurable μ (S \ U) ⟨hS, hxU⟩)
      have hxG : x ∉ G := fun hG ↦ hxU hG.1
      simp [f', hxG, hf_out x hxS]

private lemma aemeasurable_rayDualOpt {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (μ : Measure (Metric.sphere (0 : E) 1))
    (hμ : μ ≪ ((volume : Measure E).toSphere).restrict (omegaCone C)) :
    AEMeasurable (rayDualOpt C K) μ := by
  classical
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  let N : Set (Metric.sphere (0 : E) 1) := singularRadialDirs K ∪ (omegaCone C)ᶜ
  let B : Set (Metric.sphere (0 : E) 1) := toMeasurable μ N
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ N
  have hB_zero : μ B = 0 := by
    rw [measure_toMeasurable]
    refine hμ (measure_union_null ?_ ?_)
    · rw [Measure.restrict_apply_eq_zero' (isOpen_omegaCone C).measurableSet.nullMeasurableSet]
      exact measure_mono_null Set.inter_subset_left (toSphere_singularRadialDirs_eq_zero hK)
    · rw [Measure.restrict_apply' (isOpen_omegaCone C).measurableSet]
      simp
  let G₀ : Set (Metric.sphere (0 : E) 1) := omegaCone C \ B
  have hG₀_meas : MeasurableSet G₀ := (isOpen_omegaCone C).measurableSet.diff hB_meas
  have hG₀_sub : G₀ ⊆ omegaCone C \ singularRadialDirs K := fun v hv ↦
    ⟨hv.1, fun hs ↦ hv.2 (subset_toMeasurable μ N (Or.inl hs))⟩
  have hcont₀ : ContinuousOn (radialGaussMapPC K) G₀ :=
    (continuousOn_radialGaussMapPC hK hint).mono hG₀_sub
  have hsub_meas : Measurable (G₀.domRestrict (radialGaussMapPC K)) := hcont₀.domRestrict.measurable
  have hom_sphere : MeasurableSet (coeDualSet C (Set.univ : Set (omegaDualCone C))) :=
    (MeasurableEmbedding.subtype_coe (isOpen_omegaDualCone C).measurableSet).measurableSet_image.mpr
      MeasurableSet.univ
  let U : Set (Metric.sphere (0 : E) 1) :=
    Subtype.val '' ((G₀.domRestrict (radialGaussMapPC K)) ⁻¹'
      coeDualSet C (Set.univ : Set (omegaDualCone C)))
  have hU_meas : MeasurableSet U :=
    (MeasurableEmbedding.subtype_coe hG₀_meas).measurableSet_image.mpr (hsub_meas hom_sphere)
  let S : Set (Metric.sphere (0 : E) 1) :=
    (radialGaussMapPC K) ⁻¹' coeDualSet C Set.univ
  have hU_sub : U ⊆ S := by
    rintro _ ⟨⟨v, _⟩, hv_mem, rfl⟩
    exact hv_mem
  have hdiff : μ (S \ U) = 0 := by
    refine measure_mono_null (fun v ⟨hvS, hnotU⟩ ↦ ?_) hB_zero
    by_contra hvB
    apply hnotU
    have hv_om : v ∈ omegaCone C := by
      by_contra hnot_om
      exact hvB (subset_toMeasurable μ N (Or.inr hnot_om))
    have hvG₀ : v ∈ G₀ := ⟨hv_om, hvB⟩
    exact ⟨⟨v, hvG₀⟩, hvS, rfl⟩
  by_cases hnonempty_dual : Nonempty (omegaDualCone C)
  · let g₁ : Metric.sphere (0 : E) 1 → omegaDualCone C := fun v ↦
      if hv : radialGaussMapPC K v ∈ omegaDualCone C then
        ⟨radialGaussMapPC K v, hv⟩
      else
        Classical.choice hnonempty_dual
    have hU_sub_om : ∀ v ∈ U, radialGaussMapPC K v ∈ omegaDualCone C := by
      rintro _ ⟨⟨v, hvG₀⟩, hv_mem, rfl⟩
      obtain ⟨u, _, hsu⟩ := hv_mem
      change (G₀.domRestrict (radialGaussMapPC K) ⟨v, hvG₀⟩) ∈ omegaDualCone C
      rw [← hsu]
      exact u.2
    have hcont₁ : ContinuousOn g₁ U := by
      have hcontU : ContinuousOn (radialGaussMapPC K) U :=
        hcont₀.mono (fun _ ⟨⟨v, hvG₀⟩, _, hv_eq⟩ ↦ hv_eq ▸ hvG₀)
      have hrestrict : U.domRestrict g₁ = Set.codRestrict (U.domRestrict (radialGaussMapPC K))
          (omegaDualCone C) (fun v ↦ hU_sub_om v.1 v.2) := by
        ext v
        dsimp [g₁]
        split_ifs with h
        · rfl
        · exact False.elim (h (hU_sub_om v.1 v.2))
      rw [continuousOn_iff_continuous_domRestrict, hrestrict]
      exact (continuousOn_iff_continuous_domRestrict.mp hcontU).codRestrict _
    refine aemeasurable_of_continuousOn_diff_null hU_meas hU_sub hdiff hcont₁
      (fun v hvU ↦ ?_) (fun v hnotS ↦ ?_)
    · dsimp [rayDualOpt, g₁]
      split_ifs with h
      · rfl
      · exact False.elim (h (hU_sub_om v hvU))
    · have hnot_om : radialGaussMapPC K v ∉ omegaDualCone C := fun hα ↦
        hnotS ⟨⟨radialGaussMapPC K v, hα⟩, mem_univ _, rfl⟩
      simp [rayDualOpt, hnot_om]
  · have hconst : rayDualOpt C K = fun _ ↦ Sum.inl () := by
      ext v
      simp only [rayDualOpt]
      split_ifs with hα
      · exact False.elim (hnonempty_dual ⟨⟨radialGaussMapPC K v, hα⟩⟩)
      · rfl
    rw [hconst]
    exact aemeasurable_const

/-- Pushforward representation of `weightedSurfaceAreaMeasure C K Θ` via `radialGaussMapPC K` on
`omegaCone C` (underlying Lemma 3 / `\label{L3.3}`). -/
theorem weightedSurfaceAreaMeasure_eq_map_omegaCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} (_hΘ_cont : ContinuousOn Θ ((C : Set E) \ {0})) :
    weightedSurfaceAreaMeasure C K Θ =
      (((((volume : Measure E).toSphere).restrict (omegaCone C)).withDensity
        (surfDensity K Θ)).map (rayDualOpt C K)).comap Sum.inr := by
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  ext A hA
  have hnull_res := nullMeasurableSet_preimage_on_restrict hint hK hA
  have hemb : MeasurableEmbedding (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C) :=
    measurableEmbedding_inr
  rw [weightedSurfaceAreaMeasure_apply hsal hint hK Θ hA, hemb.comap_apply,
    Measure.map_apply_of_aemeasurable
      (aemeasurable_rayDualOpt hint hK _ (withDensity_absolutelyContinuous _ _))
      (hemb.measurableSet_image.mpr hA),
    preimage_rayDualOpt_inr, withDensity_apply₀ _ hnull_res,
    Measure.restrict_restrict₀ hnull_res]
  have hnu_null : NullMeasurableSet (nuPreimage C K (coeDualSet C A))
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) := by
    let N_fr : Set E := toMeasurable μHE[Module.finrank ℝ E - 1] (singularBoundary K)
    have hN_fr_meas : MeasurableSet N_fr := measurableSet_toMeasurable _ _
    have hN_fr_zero : μHE[Module.finrank ℝ E - 1] N_fr = 0 := by
      rw [measure_toMeasurable]
      exact euclideanHausdorffMeasure_singularBoundary_eq_zero hsal hint hK
    let U_fr : Set E := frontier K \ N_fr
    have hU_fr_meas : MeasurableSet U_fr := isClosed_frontier.measurableSet.diff hN_fr_meas
    have hU_fr_sub : U_fr ⊆ frontier K \ singularBoundary K := fun y hy ↦
      ⟨hy.1, fun hs ↦ hy.2 (subset_toMeasurable _ _ hs)⟩
    have hcont : ContinuousOn (sphericalImageMap K) U_fr :=
      (continuousOn_sphericalImageMap hK.convex hK.isClosed
        (hK.interior_nonempty hint)).mono hU_fr_sub
    have hsub_meas : Measurable (U_fr.domRestrict (sphericalImageMap K)) :=
      hcont.domRestrict.measurable
    have hAs : MeasurableSet (coeDualSet C A) :=
      (MeasurableEmbedding.subtype_coe
        (isOpen_omegaDualCone C).measurableSet).measurableSet_image.mpr hA
    have h1 : NullMeasurableSet
        (interior (C : Set E) ∩ (U_fr ∩ sphericalImageMap K ⁻¹' coeDualSet C A))
        μHE[Module.finrank ℝ E - 1] := by
      have himg : MeasurableSet
          (Subtype.val '' ((U_fr.domRestrict (sphericalImageMap K)) ⁻¹' coeDualSet C A)) :=
        (MeasurableEmbedding.subtype_coe hU_fr_meas).measurableSet_image.mpr (hsub_meas hAs)
      have heq : Subtype.val '' ((U_fr.domRestrict (sphericalImageMap K)) ⁻¹' coeDualSet C A) =
          U_fr ∩ sphericalImageMap K ⁻¹' coeDualSet C A := by
        ext y
        simp only [mem_image, mem_preimage, Set.domRestrict_apply, Subtype.exists, exists_and_right,
          exists_eq_right, mem_inter_iff]
        tauto
      rw [← heq]
      exact isOpen_interior.measurableSet.nullMeasurableSet.inter himg.nullMeasurableSet
    have h1_congr : NullMeasurableSet (nuPreimage C K (coeDualSet C A))
        μHE[Module.finrank ℝ E - 1] := by
      refine h1.congr ?_
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun y ⟨hy1, hnot⟩ ↦ ?_) hN_fr_zero,
        measure_mono_null (fun y ⟨hynu, hnot⟩ ↦ ?_) hN_fr_zero⟩
      · by_contra hyN
        apply hnot
        rcases hy1 with ⟨hyint, ⟨hyfr, _⟩, u, hu, hsu⟩
        have hynot : y ∉ singularBoundary K := fun hs ↦ hyN (subset_toMeasurable _ _ hs)
        have hex : ∃ v : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y v.1 := by
          obtain ⟨v, hv⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
            (hK.interior_nonempty hint) hyfr
          exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv.2.1⟩, hv⟩
        have hnor : IsPseudoOuterNormal K y u.1.1 := by
          rw [hsu]; exact isPseudoOuterNormal_sphericalImageMap hex
        exact ⟨⟨⟨⟨hyfr, hyint⟩, hynot⟩, u.1, u.2, hnor⟩, u.1, ⟨u, hu, rfl⟩, hnor⟩
      · by_contra hyN
        apply hnot
        rcases hynu with ⟨⟨⟨⟨hyfr, hyint⟩, hynot⟩, _⟩, _, ⟨u, hu, rfl⟩, hnu⟩
        exact ⟨hyint, ⟨hyfr, hyN⟩, u, hu,
          eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hyfr, hynot⟩ hnu⟩
    exact h1_congr.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hnu_ind :
      ∫⁻ y in nuPreimage C K (coeDualSet C A), ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E - 1] =
      ∫⁻ y in innerFrontier C K,
        (nuPreimage C K (coeDualSet C A)).indicator (fun y ↦ ENNReal.ofReal (Θ y)) y
        ∂μHE[Module.finrank ℝ E - 1] := by
    rw [lintegral_indicator₀ hnu_null,
      Measure.restrict_restrict₀ hnu_null,
      Set.inter_eq_left.mpr (nuPreimage_subset_innerFrontier C K _)]
  rw [hnu_ind, lintegral_innerFrontier_eq_lintegral_omegaCone hK]
  have hae : ∀ᵐ v ∂((volume : Measure E).toSphere).restrict (omegaCone C),
      (nuPreimage C K (coeDualSet C A)).indicator (fun y ↦ ENNReal.ofReal (Θ y))
        (pseudoRadialMap K v) *
        ENNReal.ofReal (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) /
          |⟪v.1, (radialGaussMapPC K v).1⟫|) =
      ((radialGaussMapPC K) ⁻¹' coeDualSet C A).indicator (surfDensity K Θ) v := by
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (toSphere_singularRadialDirs_eq_zero hK)]
      with v hnot_sing hv_om
    have hiff : pseudoRadialMap K v ∈ nuPreimage C K (coeDualSet C A) ↔
        v ∈ (radialGaussMapPC K) ⁻¹' coeDualSet C A := by
      simp only [mem_nuPreimage, mem_smoothInnerBoundary, mem_preimage, coeDualSet_def, mem_image]
      constructor
      · rintro ⟨_, _, ⟨w, hw, rfl⟩, hnu⟩
        have hα : radialGaussMapPC K v = w.1 :=
          (eq_sphericalImageMap_of_isPseudoOuterNormal
            ⟨(pseudoRadialMap_mem_innerFrontier hK hv_om).1, hnot_sing⟩ hnu).symm
        exact ⟨w, hw, hα.symm⟩
      · rintro ⟨w, hw, hα⟩
        have hnor := hα ▸ isPseudoOuterNormal_radialGaussMapPC hK hv_om
        refine ⟨⟨⟨pseudoRadialMap_mem_innerFrontier hK hv_om, hnot_sing⟩,
          w.1, w.2, hnor⟩, w.1, ⟨w, hw, rfl⟩, hnor⟩
    by_cases hvA : v ∈ (radialGaussMapPC K) ⁻¹' coeDualSet C A
    · rw [Set.indicator_of_mem (hiff.mpr hvA), Set.indicator_of_mem hvA, surfDensity,
        ENNReal.ofReal_mul'
          (div_nonneg (pow_nonneg (pseudoRadialFun_nonneg K v.1) _) (abs_nonneg _))]
    · rw [Set.indicator_of_notMem (mt hiff.mp hvA), Set.indicator_of_notMem hvA, zero_mul]
  rw [← Measure.restrict_restrict₀ hnull_res, ← lintegral_indicator₀ hnull_res]
  refine setLIntegral_congr_fun_ae (isOpen_omegaCone C).measurableSet ?_
  rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet] at hae
  exact hae

/-- **Lemma 3 (`\label{L3.3}`, `ENNReal` `lintegral` form)**: for any $C$-pseudo-cone `K`,
measurable `s : Set (omegaDualCone C)`, and measurable `F : omegaDualCone C → ℝ≥0∞`,
$$\int_s F(u)\,S_{n-1}^\Theta(K, \mathrm{d}u)
  = \int_{\Omega_C \cap \alpha_K^{-1}(s)} F(\alpha_K(v))\,
    \Theta(r_K(v))\,\frac{\varrho_K^{n-1}(v)}{|\langle v, \alpha_K(v)\rangle|}\,\mathrm{d}v.$$ -/
theorem lintegral_weightedSurfaceAreaMeasure_eq_lintegral_omegaCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} (hΘ_cont : ContinuousOn Θ ((C : Set E) \ {0}))
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s)
    {F : omegaDualCone C → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u in s, F u ∂weightedSurfaceAreaMeasure C K Θ =
      ∫⁻ v in omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C s,
        (@dite _ (radialGaussMapPC K v ∈ omegaDualCone C) (Classical.propDecidable _)
          (fun hv ↦ F ⟨radialGaussMapPC K v, hv⟩) (fun _ ↦ 0)) * surfDensity K Θ v
        ∂(volume : Measure E).toSphere := by
  classical
  have hemb : MeasurableEmbedding (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C) :=
    measurableEmbedding_inr
  let Fext : Unit ⊕ omegaDualCone C → ℝ≥0∞ := Sum.elim (fun _ ↦ 0) F
  have hFext : Measurable Fext := Measurable.sumElim measurable_const hF
  have hmap_eq : ∫⁻ u in s, F u ∂weightedSurfaceAreaMeasure C K Θ =
      ∫⁻ x in Sum.inr '' s, Fext x
        ∂((((volume : Measure E).toSphere).restrict (omegaCone C)).withDensity
          (surfDensity K Θ)).map (rayDualOpt C K) := by
    rw [weightedSurfaceAreaMeasure_eq_map_omegaCone hsal hint hK hΘ_cont]
    have h1 :
        ∫⁻ u, s.indicator F u
          ∂(((((volume : Measure E).toSphere).restrict (omegaCone C)).withDensity
            (surfDensity K Θ)).map (rayDualOpt C K)).comap Sum.inr =
        ∫⁻ x, (Sum.inr '' s).indicator Fext x
          ∂((((volume : Measure E).toSphere).restrict (omegaCone C)).withDensity
            (surfDensity K Θ)).map (rayDualOpt C K) := by
      have hind : (Sum.inr '' s).indicator Fext ∘ Sum.inr = s.indicator F := by
        ext u; by_cases hu : u ∈ s <;> simp [Fext, hu]
      have hsupp : ∀ x ∉ range (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C),
          (Sum.inr '' s).indicator Fext x = 0 := by
        rintro (u | u) hu
        · simp [Set.indicator_of_notMem]
        · exact False.elim (hu ⟨u, rfl⟩)
      rw [← hind]
      simp_rw [Function.comp_apply]
      rw [← hemb.lintegral_map,
        hemb.map_comap, ← lintegral_indicator measurableSet_range_inr]
      congr 1; ext x
      by_cases hx : x ∈ range (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hsupp x hx]
    simpa [lintegral_indicator hs, lintegral_indicator (hemb.measurableSet_image.mpr hs)] using h1
  rw [hmap_eq, ← lintegral_indicator (hemb.measurableSet_image.mpr hs),
    lintegral_map' (hFext.indicator (hemb.measurableSet_image.mpr hs)).aemeasurable
      (aemeasurable_rayDualOpt hint hK _ (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀
      (((volume : Measure E).toSphere).restrict (omegaCone C))
      (aemeasurable_surfDensity hint hK hΘ_cont)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind_rw :
      ∫⁻ v in omegaCone C,
        (surfDensity K Θ v) * (Sum.inr '' s).indicator Fext (rayDualOpt C K v)
        ∂(volume : Measure E).toSphere =
      ∫⁻ v in omegaCone C, ((radialGaussMapPC K) ⁻¹' coeDualSet C s).indicator
        (fun v ↦ (surfDensity K Θ v) * Fext (rayDualOpt C K v)) v
        ∂(volume : Measure E).toSphere := by
    congr 1; ext v
    by_cases hvS : v ∈ (radialGaussMapPC K) ⁻¹' coeDualSet C s
    · have hv1 : rayDualOpt C K v ∈ Sum.inr '' s := by
        rw [← mem_preimage, preimage_rayDualOpt_inr]; exact hvS
      rw [Set.indicator_of_mem hv1, Set.indicator_of_mem hvS]
    · have hv1 : rayDualOpt C K v ∉ Sum.inr '' s := by
        rw [← mem_preimage, preimage_rayDualOpt_inr]; exact hvS
      rw [Set.indicator_of_notMem hv1, Set.indicator_of_notMem hvS, mul_zero]
  rw [show (∫⁻ a in omegaCone C,
      (surfDensity K Θ * fun a ↦ (Sum.inr '' s).indicator Fext (rayDualOpt C K a)) a
      ∂(volume : Measure E).toSphere) =
      ∫⁻ v in omegaCone C,
        (surfDensity K Θ v) * (Sum.inr '' s).indicator Fext (rayDualOpt C K v)
        ∂(volume : Measure E).toSphere from rfl,
    hind_rw,
    lintegral_indicator₀ (nullMeasurableSet_preimage_on_restrict hint hK hs),
    Measure.restrict_restrict₀ (nullMeasurableSet_preimage_on_restrict hint hK hs),
    Set.inter_comm]
  refine setLIntegral_congr_fun_ae₀ (nullMeasurableSet_omegaCone_inter_preimage hint hK hs)
    (Eventually.of_forall fun v _ ↦ ?_)
  dsimp [Fext, rayDualOpt]
  split_ifs with hv <;> simp [mul_comm]

/-- **Lemma 3 (`\label{L3.3}`, Bochner `integral` form)**: for any $C$-pseudo-cone `K`,
nonnegative continuous density `Θ` on `C \ {0}`, measurable `s : Set (omegaDualCone C)`, and
measurable `g : omegaDualCone C → ℝ`,
$$\int_s g(u)\,S_{n-1}^\Theta(K, \mathrm{d}u)
  = \int_{\Omega_C \cap \alpha_K^{-1}(s)} g(\alpha_K(v))\,
    \Theta(r_K(v))\,\frac{\varrho_K^{n-1}(v)}{|\langle v, \alpha_K(v)\rangle|}\,\mathrm{d}v.$$ -/
theorem integral_weightedSurfaceAreaMeasure_eq_integral_omegaCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} (hΘ_nonneg : ∀ y ∈ (C : Set E) \ {0}, 0 ≤ Θ y)
    (hΘ_cont : ContinuousOn Θ ((C : Set E) \ {0}))
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s)
    {g : omegaDualCone C → ℝ} (hg : Measurable g) :
    ∫ u in s, g u ∂weightedSurfaceAreaMeasure C K Θ =
      ∫ v in omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C s,
        (@dite _ (radialGaussMapPC K v ∈ omegaDualCone C) (Classical.propDecidable _)
          (fun hv ↦ g ⟨radialGaussMapPC K v, hv⟩) (fun _ ↦ 0)) *
          (Θ (pseudoRadialMap K v) *
            (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) / |⟪v.1, (radialGaussMapPC K v).1⟫|))
        ∂(volume : Measure E).toSphere := by
  classical
  have hemb : MeasurableEmbedding (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C) :=
    measurableEmbedding_inr
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  let gext : Unit ⊕ omegaDualCone C → ℝ := Sum.elim (fun _ ↦ 0) g
  have hgext : Measurable gext := Measurable.sumElim measurable_const hg
  have hmap_eq : ∫ u in s, g u ∂weightedSurfaceAreaMeasure C K Θ =
      ∫ x in Sum.inr '' s, gext x
        ∂((((volume : Measure E).toSphere).restrict (omegaCone C)).withDensity
          (surfDensity K Θ)).map (rayDualOpt C K) := by
    rw [weightedSurfaceAreaMeasure_eq_map_omegaCone hsal hint hK hΘ_cont]
    have h1 :
        ∫ u, s.indicator g u
          ∂(((((volume : Measure E).toSphere).restrict (omegaCone C)).withDensity
            (surfDensity K Θ)).map (rayDualOpt C K)).comap Sum.inr =
        ∫ x, (Sum.inr '' s).indicator gext x
          ∂((((volume : Measure E).toSphere).restrict (omegaCone C)).withDensity
            (surfDensity K Θ)).map (rayDualOpt C K) := by
      have hind : (Sum.inr '' s).indicator gext ∘ Sum.inr = s.indicator g := by
        ext u; by_cases hu : u ∈ s <;> simp [gext, hu]
      have hsupp : ∀ x ∉ range (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C),
          (Sum.inr '' s).indicator gext x = 0 := by
        rintro (u | u) hu
        · simp [Set.indicator_of_notMem]
        · exact False.elim (hu ⟨u, rfl⟩)
      rw [← hind]
      simp_rw [Function.comp_apply]
      rw [← hemb.integral_map,
        hemb.map_comap, ← integral_indicator measurableSet_range_inr]
      congr 1; ext x
      by_cases hx : x ∈ range (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hsupp x hx]
    simpa [integral_indicator hs, integral_indicator (hemb.measurableSet_image.mpr hs)] using h1
  rw [hmap_eq, ← integral_indicator (hemb.measurableSet_image.mpr hs),
    integral_map (aemeasurable_rayDualOpt hint hK _ (withDensity_absolutelyContinuous _ _))
      (hgext.indicator (hemb.measurableSet_image.mpr hs)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_surfDensity hint hK hΘ_cont)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind_rw :
      ∫ v in omegaCone C, (surfDensity K Θ v).toReal •
        (Sum.inr '' s).indicator gext (rayDualOpt C K v) ∂(volume : Measure E).toSphere =
      ∫ v in omegaCone C, ((radialGaussMapPC K) ⁻¹' coeDualSet C s).indicator
        (fun v ↦ (surfDensity K Θ v).toReal • gext (rayDualOpt C K v)) v
        ∂(volume : Measure E).toSphere := by
    congr 1; ext v
    by_cases hvS : v ∈ (radialGaussMapPC K) ⁻¹' coeDualSet C s
    · have hv1 : rayDualOpt C K v ∈ Sum.inr '' s := by
        rw [← mem_preimage, preimage_rayDualOpt_inr]; exact hvS
      rw [Set.indicator_of_mem hv1, Set.indicator_of_mem hvS]
    · have hv1 : rayDualOpt C K v ∉ Sum.inr '' s := by
        rw [← mem_preimage, preimage_rayDualOpt_inr]; exact hvS
      rw [Set.indicator_of_notMem hv1, Set.indicator_of_notMem hvS, smul_zero]
  rw [hind_rw,
    integral_indicator₀ (nullMeasurableSet_preimage_on_restrict hint hK hs),
    Measure.restrict_restrict₀ (nullMeasurableSet_preimage_on_restrict hint hK hs),
    Set.inter_comm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_omegaCone_inter_preimage hint hK hs)]
    with v hv_mem
  have hrK_mem : pseudoRadialMap K v ∈ (C : Set E) \ {0} := by
    have hfr := pseudoRadialMap_mem_innerFrontier hK hv_mem.1
    have hrK : pseudoRadialMap K v ∈ K := hK.isClosed.frontier_subset hfr.1
    exact ⟨hK.subset hrK, fun h0 ↦ hK.zero_notMem (h0 ▸ hrK)⟩
  have hdens_nonneg : 0 ≤ Θ (pseudoRadialMap K v) *
      (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) / |⟪v.1, (radialGaussMapPC K v).1⟫|) :=
    mul_nonneg (hΘ_nonneg _ hrK_mem)
      (div_nonneg (pow_nonneg (pseudoRadialFun_nonneg K v.1) _) (abs_nonneg _))
  dsimp [gext, rayDualOpt, surfDensity]
  rw [mul_comm, ENNReal.toReal_ofReal hdens_nonneg]
  split_ifs with hv <;> simp

private lemma setLIntegral_Ioc_rpow {α R : ℝ} (hα : -1 < α) (hR : 0 < R) :
    ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ α) ∂volume =
      ENNReal.ofReal (R ^ (α + 1) / (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hint_Ioo : IntegrableOn (fun r : ℝ ↦ r ^ α) (Set.Ioo 0 R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
  have hint_Ioc : IntegrableOn (fun r : ℝ ↦ r ^ α) (Set.Ioc 0 R) volume :=
    hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun x : ℝ ↦ x ^ (α + 1) / (α + 1)) (r ^ α) r := fun r hr ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hr.1.ne')).div_const (α + 1)
    convert h1 using 1
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα1.ne']
  have htend0 : Tendsto (fun x : ℝ ↦ x ^ (α + 1) / (α + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α + 1) / (α + 1)) 0 :=
      ((Real.continuous_rpow_const hα1.le).div_const _).continuousAt
    have h0 : (0 : ℝ) ^ (α + 1) / (α + 1) = 0 := by rw [Real.zero_rpow hα1.ne', zero_div]
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htendR : Tendsto (fun x : ℝ ↦ x ^ (α + 1) / (α + 1)) (𝓝[<] R)
      (𝓝 (R ^ (α + 1) / (α + 1))) :=
    (((Real.continuous_rpow_const hα1.le).div_const _).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have heq_Ioo : ∫ r in Set.Ioo (0 : ℝ) R, r ^ α = R ^ (α + 1) / (α + 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hderiv
      (intervalIntegral.intervalIntegrable_rpow' hα) htend0 htendR
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo] at h
    simpa using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr ↦
        Real.rpow_nonneg hr.1.le _)),
    integral_Ioc_eq_integral_Ioo, heq_Ioo]

private lemma measurable_indicator_of_continuousOn {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {S : Set α} (hS : MeasurableSet S) {g : α → ℝ≥0∞} (hg : ContinuousOn g S) :
    Measurable (S.indicator g) := by
  classical
  intro t ht
  have hpre : S.indicator g ⁻¹' t =
      (if (0 : ℝ≥0∞) ∈ t then Sᶜ else ∅) ∪ Subtype.val '' ((S.domRestrict g) ⁻¹' t) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [hpre]
  exact MeasurableSet.union (by split_ifs <;> simp [hS.compl])
    ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hg.domRestrict.measurable ht))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_ge_one_of_isCPseudoCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) : 1 ≤ Module.finrank ℝ E := by
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

/-- **Lemma 4 (`\label{L3.5}`, `ENNReal` `lintegral` form)**: for any $C$-pseudo-cone `K`,
weight density `Θ` of degree `-q` (`IsWeightDensity C q Θ`), and measurable
`s : Set (omegaDualCone C)`,
$$V_K^\Theta(s) = \frac{1}{n - q} \int_s \overline{h}_K(u)\,S_{n-1}^\Theta(K, \mathrm{d}u).$$ -/
theorem weightedConeVolumeMeasure_eq_div_lintegral {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    weightedConeVolumeMeasure C K Θ s =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) - q)⁻¹) *
        ∫⁻ u in s, ENNReal.ofReal (absPseudoSupportFun K u.1)
          ∂weightedSurfaceAreaMeasure C K Θ := by
  have hn : 1 ≤ Module.finrank ℝ E := finrank_ge_one_of_isCPseudoCone hK
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  have hnull_diff : NullMeasurableSet (coneStarSet C K (coeDualSet C s) \ {(0 : E)})
      (volume : Measure E) := by
    have h0 := nullMeasurableSet_coneStarSet_diff_zero hn hint hK hs
    rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h0
  let B_star : Set E :=
    toMeasurable (volume : Measure E) (coneStarSet C K (coeDualSet C s) \ {(0 : E)})
  let S_star : Set E := B_star ∩ ((C : Set E) \ {(0 : E)})
  have hS_meas : MeasurableSet S_star :=
    (measurableSet_toMeasurable _ _).inter
      (C.isClosed.measurableSet.diff (measurableSet_singleton 0))
  have hstar_diff_sub_C :
      coneStarSet C K (coeDualSet C s) \ {(0 : E)} ⊆ (C : Set E) \ {(0 : E)} := by
    rintro y ⟨hy_star, hy0⟩
    refine ⟨?_, hy0⟩
    obtain ⟨x, hx_nu, a, b, ha, hb, hab, rfl⟩ := mem_coneStarSet.mp hy_star
    rw [mem_nuPreimage, mem_smoothInnerBoundary, mem_innerFrontier] at hx_nu
    simp only [smul_zero, zero_add]
    exact C.smul_mem (interior_subset hx_nu.1.1.1.2) hb
  have hS_ae : S_star =ᵐ[volume] coneStarSet C K (coeDualSet C s) := by
    have hB_ae : B_star =ᵐ[volume] (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) :=
      hnull_diff.toMeasurable_ae_eq
    have h1 : S_star =ᵐ[volume] (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) := by
      refine hB_ae.mono fun y hy ↦ ?_
      dsimp only [S_star] at hy ⊢
      rw [mem_inter_iff, hy]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hstar_diff_sub_C h⟩⟩
    refine h1.trans ?_
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 h.1.1)) (measure_singleton 0),
      measure_mono_null (fun _ h ↦ ?_) (measure_singleton 0)⟩
    by_contra hy0
    exact h.2 ⟨h.1, hy0⟩
  have hS_ind_meas : Measurable (S_star.indicator (fun y ↦ ENNReal.ofReal (Θ y))) :=
    measurable_indicator_of_continuousOn hS_meas
      (ENNReal.continuous_ofReal.comp_continuousOn (hΘ.continuousOn.mono Set.inter_subset_right))
  have hsymm_zero :
      (volume : Measure E) (symmDiff S_star (coneStarSet C K (coeDualSet C s))) = 0 := by
    rw [symmDiff_def]
    exact measure_union_null (ae_eq_set.mp hS_ae).1 (ae_eq_set.mp hS_ae).2
  let Z : Set E :=
    toMeasurable (volume : Measure E) (symmDiff S_star (coneStarSet C K (coeDualSet C s)))
  have hsymm_sub_Z : symmDiff S_star (coneStarSet C K (coeDualSet C s)) ⊆ Z :=
    subset_toMeasurable _ _
  have hZ_meas : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ_zero : (volume : Measure E) Z = 0 := by
    rw [measure_toMeasurable]; exact hsymm_zero
  have hZ_sphere_ae : ∀ᵐ v ∂(volume : Measure E).toSphere,
      ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), (r • v.1) ∉ Z := by
    have h0 : ∫⁻ v : Metric.sphere (0 : E) 1,
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          Z.indicator (1 : E → ℝ≥0∞) (r • v.1) ∂volume ∂(volume : Measure E).toSphere = 0 := by
      rw [← TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
          (measurable_one.indicator hZ_meas), lintegral_indicator hZ_meas]
      simp [hZ_zero]
    rw [lintegral_eq_zero_iff (by fun_prop)] at h0
    filter_upwards [h0] with v hv
    have hv_meas : Measurable ((Set.Ioi (0 : ℝ)).indicator fun r : ℝ ↦
        ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          Z.indicator (1 : E → ℝ≥0∞) (r • v.1)) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        ((measurable_one.indicator hZ_meas).comp
          (measurable_id.smul measurable_const))).indicator measurableSet_Ioi
    rw [Pi.zero_apply, ← lintegral_indicator measurableSet_Ioi,
      lintegral_eq_zero_iff hv_meas] at hv
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hv] with r hr hrIoi
    rw [Set.indicator_of_mem hrIoi, Pi.zero_apply, mul_eq_zero] at hr
    rcases hr with hpow0 | hind0
    · have : 0 < ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) :=
        ENNReal.ofReal_pos.mpr (pow_pos hrIoi _)
      exact absurd hpow0 this.ne'
    · by_contra hrZ
      rw [Set.indicator_of_mem hrZ, Pi.one_apply] at hind0
      exact one_ne_zero hind0
  rw [weightedConeVolumeMeasure_apply hn hint hK Θ hs,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    setLIntegral_congr hS_ae.symm, ← lintegral_indicator hS_meas,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hS_ind_meas]
  have hrad_sphere :
      ∫⁻ v : Metric.sphere (0 : E) 1,
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          S_star.indicator (fun y ↦ ENNReal.ofReal (Θ y)) (r • v.1)
          ∂volume ∂(volume : Measure E).toSphere =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) - q)⁻¹) *
        ∫⁻ v in omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C s,
          ENNReal.ofReal (Θ v.1 * pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q))
          ∂(volume : Measure E).toSphere := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator₀ (nullMeasurableSet_omegaCone_inter_preimage hint hK hs)]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (toSphere_singularRadialDirs_eq_zero hK),
      hZ_sphere_ae] with v hnot_sing hvZ
    have hv0 : v.1 ≠ 0 := fun h0 ↦ by have h1 := mem_sphere_zero_iff_norm.mp v.2; simp [h0] at h1
    by_cases hv_set : v ∈ omegaCone C ∩ (radialGaussMapPC K) ⁻¹' coeDualSet C s
    · rw [Set.indicator_of_mem hv_set]
      have hv_dom := interior_cone_subset_radialConeDomain hK hv_set.1
      have hρ_pos : 0 < pseudoRadialFun K v.1 :=
        (exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom).1
      have hinner_Ioi :
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
            S_star.indicator (fun y ↦ ENNReal.ofReal (Θ y)) (r • v.1)
            ∂volume =
          ∫⁻ r in Set.Ioc (0 : ℝ) (pseudoRadialFun K v.1),
            ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - 1 - q)) * ENNReal.ofReal (Θ v.1)
            ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr_ae
          ((ae_restrict_iff' measurableSet_Ioi).mp hvZ |>.mono fun r hrZ ↦ ?_)
        by_cases hr : r ∈ Set.Ioi (0 : ℝ)
        · have hind_eq : S_star.indicator (fun y ↦ ENNReal.ofReal (Θ y)) (r • v.1) =
              (coneStarSet C K (coeDualSet C s)).indicator
                (fun y ↦ ENNReal.ofReal (Θ y)) (r • v.1) := by
            have hiff : r • v.1 ∈ S_star ↔ r • v.1 ∈ coneStarSet C K (coeDualSet C s) := by
              by_contra hneq
              refine hrZ hr (hsymm_sub_Z ?_)
              simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff]
              tauto
            by_cases hmem : r • v.1 ∈ coneStarSet C K (coeDualSet C s)
            · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
            · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
          rw [Set.indicator_of_mem hr, hind_eq]
          have hr0 : r • v.1 ≠ 0 := smul_ne_zero (ne_of_gt hr) hv0
          have hunit : unitVec hr0 = v := by
            apply Subtype.ext
            rw [coe_unitVec, norm_smul, Real.norm_of_nonneg hr.le,
              mem_sphere_zero_iff_norm.mp v.2, mul_one, inv_smul_smul₀ hr.ne']
          have hnorm : ‖r • v.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr),
              mem_sphere_zero_iff_norm.mp v.2, mul_one]
          by_cases hr_le : r ≤ pseudoRadialFun K v.1
          · have hmem_star : r • v.1 ∈ coneStarSet C K (coeDualSet C s) :=
              (mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C s) hr0).mpr
                (by rw [hunit, hnorm]; exact ⟨hv_set.1, hr_le, hnot_sing, hv_set.2⟩)
            have hmem_ioc : r ∈ Set.Ioc (0 : ℝ) (pseudoRadialFun K v.1) := ⟨hr, hr_le⟩
            rw [Set.indicator_of_mem hmem_star, Set.indicator_of_mem hmem_ioc,
              hΘ.smul_pos ⟨interior_subset hv_set.1, hv0⟩ hr,
              ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hr) _), ← mul_assoc,
              ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _),
              ← Real.rpow_natCast r (Module.finrank ℝ E - 1),
              ← Real.rpow_add hr, Nat.cast_sub hn, Nat.cast_one]
            ring_nf
          · have hnot_star : r • v.1 ∉ coneStarSet C K (coeDualSet C s) := by
              rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C s) hr0,
                hunit, hnorm]
              exact fun h ↦ hr_le h.2.1
            have hnot_ioc : r ∉ Set.Ioc (0 : ℝ) (pseudoRadialFun K v.1) := fun h ↦ hr_le h.2
            rw [Set.indicator_of_notMem hnot_star, Set.indicator_of_notMem hnot_ioc, mul_zero]
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem
            (fun (h : r ∈ Set.Ioc (0 : ℝ) (pseudoRadialFun K v.1)) ↦ hr h.1)]
      have hΘv_nn : 0 ≤ Θ v.1 := hΘ.nonneg ⟨interior_subset hv_set.1, hv0⟩
      rw [hinner_Ioi, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_Ioc_rpow (by linarith [hΘ.finrank_sub_one_lt]) hρ_pos,
        ← ENNReal.ofReal_mul
          (div_nonneg (Real.rpow_nonneg hρ_pos.le _) (by linarith [hΘ.finrank_sub_one_lt]))]
      have hpow_eq :
          (Module.finrank ℝ E : ℝ) - 1 - q + 1 = (Module.finrank ℝ E : ℝ) - q := by ring
      rw [hpow_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hnq_pos.le)]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hv_set]
      have hzero : ∀ᵐ r ∂volume, r ∈ Set.Ioi (0 : ℝ) →
          ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
            S_star.indicator (fun y ↦ ENNReal.ofReal (Θ y)) (r • v.1) = 0 := by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hvZ] with r hrZ hr
        have hr0 : r • v.1 ≠ 0 := smul_ne_zero (ne_of_gt hr) hv0
        have hunit : unitVec hr0 = v := by
          apply Subtype.ext
          rw [coe_unitVec, norm_smul, Real.norm_of_nonneg hr.le,
            mem_sphere_zero_iff_norm.mp v.2, mul_one, inv_smul_smul₀ hr.ne']
        have hnot_star : r • v.1 ∉ coneStarSet C K (coeDualSet C s) := by
          rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C s) hr0, hunit]
          rintro ⟨hv_om, _, _, hv_α⟩
          exact hv_set ⟨hv_om, hv_α⟩
        have hnot_S : r • v.1 ∉ S_star := fun hmem_S ↦
          hrZ hr (hsymm_sub_Z (Or.inl ⟨hmem_S, hnot_star⟩))
        rw [Set.indicator_of_notMem hnot_S, mul_zero]
      rw [setLIntegral_congr_fun_ae measurableSet_Ioi hzero, lintegral_zero]
  have hsupp_meas :
      Measurable (fun u : omegaDualCone C ↦ ENNReal.ofReal (absPseudoSupportFun K u.1)) :=
    ENNReal.measurable_ofReal.comp
      ((continuousOn_absPseudoSupportFun hK.nonempty hK.subset).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val)
        (fun u ↦ u.2)).measurable
  rw [hrad_sphere, lintegral_weightedSurfaceAreaMeasure_eq_lintegral_omegaCone
    hsal hint hK hΘ.continuousOn hs hsupp_meas]
  congr 1
  refine setLIntegral_congr_fun_ae₀ (nullMeasurableSet_omegaCone_inter_preimage hint hK hs)
    (Eventually.of_forall fun v hv_set ↦ ?_)
  have hv0 : v.1 ≠ 0 := fun h0 ↦ by have h1 := mem_sphere_zero_iff_norm.mp v.2; simp [h0] at h1
  have hv_dom := interior_cone_subset_radialConeDomain hK hv_set.1
  have hρ_pos : 0 < pseudoRadialFun K v.1 :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom).1
  have hinner_pos : 0 < |⟪v.1, (radialGaussMapPC K v).1⟫| :=
    abs_inner_radialGaussMapPC_pos hK hv_set.1
  have hα_mem : radialGaussMapPC K v ∈ omegaDualCone C :=
    (coeDualSet_subset_omegaDualCone C s) hv_set.2
  have hΘv_nn : 0 ≤ Θ v.1 := hΘ.nonneg ⟨interior_subset hv_set.1, hv0⟩
  have hdite : (@dite _ (radialGaussMapPC K v ∈ omegaDualCone C) (Classical.propDecidable _)
      (fun hv ↦ ENNReal.ofReal
        (absPseudoSupportFun K (⟨radialGaussMapPC K v, hv⟩ : omegaDualCone C).1))
      (fun _ ↦ 0)) = ENNReal.ofReal (absPseudoSupportFun K (radialGaussMapPC K v).1) := by
    split_ifs
    rfl
  rw [hdite, surfDensity_def,
    ← ENNReal.ofReal_mul (absPseudoSupportFun_nonneg hK.subset (interior_subset hα_mem))]
  congr 1
  rw [absPseudoSupportFun_radialGaussMapPC_eq hK hv_set.1, pseudoRadialMap_def,
    hΘ.smul_pos ⟨interior_subset hv_set.1, hv0⟩ hρ_pos]
  have hpow1 : pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) =
      pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  rw [hpow1]
  have hsplit : pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - q) =
      pseudoRadialFun K v.1 * (pseudoRadialFun K v.1 ^ (-q) *
        pseudoRadialFun K v.1 ^ ((Module.finrank ℝ E : ℝ) - 1)) := by
    rw [← Real.rpow_add hρ_pos,
      ← Real.rpow_one_add' hρ_pos.le (by linarith [hΘ.finrank_sub_one_lt])]
    congr 1; ring
  rw [hsplit]
  field_simp [hinner_pos.ne']

/-- **Lemma 6 (`\label{L3.6a}`, part 1)**: for every $C$-pseudo-cone `K` and weight density `Θ`,
the $\Theta$-weighted surface area measure $S_{n-1}^\Theta(K, \cdot)$ is finite. -/
theorem isFiniteMeasure_weightedSurfaceAreaMeasure {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    IsFiniteMeasure (weightedSurfaceAreaMeasure C K Θ) := by
  have hn : 1 ≤ Module.finrank ℝ E := finrank_ge_one_of_isCPseudoCone hK
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  constructor
  rw [weightedSurfaceAreaMeasure_apply hsal hint hK Θ MeasurableSet.univ]
  have hsub_if : nuPreimage C K (coeDualSet C Set.univ) ⊆ innerFrontier C K :=
    nuPreimage_subset_innerFrontier C K _
  refine lt_of_le_of_lt ((lintegral_mono_set hsub_if).trans
    (setLIntegral_mono' (isClosed_frontier.measurableSet.inter isOpen_interior.measurableSet)
      fun _ _ ↦ le_rfl)) ?_
  · obtain ⟨p, hp⟩ := id hint
    have hp0 : p ≠ 0 := by
      rintro rfl
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
      obtain ⟨w, hw0⟩ := exists_ne (0 : E)
      have hmem : (r / (2 * ‖w‖)) • w ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).le,
          div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
        linarith
      exact hsal _ (interior_subset (hball hmem))
        (smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0)
        (interior_subset (hball (by simpa [Metric.mem_ball] using hmem)))
    obtain ⟨c₁_w, M, hc₁_pos, hM_le, hΘ_bound⟩ :=
      hΘ.exists_norm_rpow_bounds ⟨p, interior_subset hp, hp0⟩
    have hM_pos : 0 < M := lt_of_lt_of_le hc₁_pos hM_le
    set b : ℝ := pseudoConeDist K
    have hb_pos : 0 < b := hK.isPseudoCone.pseudoConeDist_pos
    obtain ⟨z, hz_int⟩ := hK.interior_nonempty hint
    let shell : ℕ → Set E := fun k ↦
      (innerFrontier C K ∩ Metric.closedBall (0 : E) ((2 : ℝ) ^ (k + 1) * b)) \
        Metric.ball (0 : E) ((2 : ℝ) ^ k * b)
    have hcover : innerFrontier C K ⊆ ⋃ k : ℕ, shell k := by
      intro y hy
      have hyK : y ∈ K := hK.isClosed.frontier_subset hy.1
      have hby : b ≤ ‖y‖ := pseudoConeDist_le_norm hyK
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖y‖ / b) (by norm_num : (1 : ℝ) < 2)
      have hex : ∃ k : ℕ, (2 : ℝ) ^ k ≤ ‖y‖ / b ∧ ‖y‖ / b ≤ (2 : ℝ) ^ (k + 1) := by
        induction N with
        | zero =>
          simp only [pow_zero] at hN
          have : 1 ≤ ‖y‖ / b := (one_le_div hb_pos).mpr hby
          linarith
        | succ m ih =>
          by_cases hm : (2 : ℝ) ^ m ≤ ‖y‖ / b
          · exact ⟨m, hm, hN.le⟩
          · push Not at hm; exact ih hm
      obtain ⟨k, hk1, hk2⟩ := hex
      refine mem_iUnion.mpr ⟨k, ⟨hy, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (div_le_iff₀ hb_pos).mp hk2
      · rw [Metric.mem_ball, dist_zero_right, not_lt]
        exact (le_div_iff₀ hb_pos).mp hk1
    have hsp_lt_top : μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) < ⊤ := by
      have h1 : ((μHE[Module.finrank ℝ E - 1]).comap (Subtype.val : Metric.sphere (0 : E) 1 → E))
          Set.univ = μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) := by
        rw [(MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply,
          Set.image_univ, Subtype.range_val]
      rw [← h1, ← TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure]
      exact measure_lt_top _ _
    let α : ℝ := 1 + (‖z‖ + 1) / (2 * b)
    have hα_pos : 0 < α := by dsimp [α]; positivity
    let C₀ : ℝ≥0∞ := ENNReal.ofReal (M * b ^ (-q) * (α * 2 * b) ^ (Module.finrank ℝ E - 1)) *
      μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1)
    let r : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - q)
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
    have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (sub_neg.mpr hΘ.finrank_sub_one_lt)
    have hshell_bound : ∀ k : ℕ,
        ∫⁻ y in shell k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E - 1] ≤
          C₀ * ENNReal.ofReal (r ^ k) := by
      intro k
      let R : ℝ := (2 : ℝ) ^ (k + 1) * b
      have hR_ge : 2 * b ≤ R := by
        dsimp [R]
        have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ one_le_two (Nat.le_add_left 1 k)
        calc 2 * b = (2 : ℝ) ^ 1 * b := by ring
          _ ≤ (2 : ℝ) ^ (k + 1) * b := mul_le_mul_of_nonneg_right hpow hb_pos.le
      let R' : ℝ := α * R
      have hR'_pos : 0 < R' := mul_pos hα_pos (by dsimp [R]; positivity)
      have hR_le_R' : R ≤ R' := by
        dsimp [R']; exact le_mul_of_one_le_left (by dsimp [R]; positivity)
          (by dsimp [α]; linarith [show 0 ≤ (‖z‖ + 1) / (2 * b) by positivity])
      have hz_lt_R' : ‖z‖ < R' := by
        have h1 : R + ‖z‖ + 1 ≤ R' := by
          have hmul : (‖z‖ + 1) / (2 * b) * (2 * b) ≤ (‖z‖ + 1) / (2 * b) * R :=
            mul_le_mul_of_nonneg_left hR_ge (by positivity)
          have hcancel : (‖z‖ + 1) / (2 * b) * (2 * b) = ‖z‖ + 1 :=
            div_mul_cancel₀ _ (by positivity)
          dsimp [R', α]
          linarith
        linarith
      have hΘ_shell : ∀ y ∈ shell k,
          ENNReal.ofReal (Θ y) ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ k * b) ^ (-q)) := by
        rintro y ⟨⟨hy_if, _⟩, hy_ball⟩
        have hyK : y ∈ K := hK.isClosed.frontier_subset hy_if.1
        have hyC0 : y ∈ (C : Set E) \ {0} := ⟨hK.subset hyK, fun h0 ↦ hK.zero_notMem (h0 ▸ hyK)⟩
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hy_ball
        refine ENNReal.ofReal_le_ofReal ((hΘ_bound y hyC0).2.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
        have hq_nonpos : -q ≤ 0 := by
          have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
          linarith [hΘ.finrank_sub_one_lt]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hy_ball hq_nonpos
      have hshell_sub_fr : shell k ⊆ frontier (K ∩ Metric.closedBall (0 : E) R') := by
        rintro y ⟨⟨hy_if, hy_cb⟩, _⟩
        have hyK : y ∈ K := hK.isClosed.frontier_subset hy_if.1
        have hy_cb' : y ∈ Metric.closedBall (0 : E) R' :=
          Metric.closedBall_subset_closedBall hR_le_R' hy_cb
        refine ⟨subset_closure ⟨hyK, hy_cb'⟩, fun hy_int ↦ hy_if.1.2 ?_⟩
        exact (interior_mono Set.inter_subset_left) hy_int
      have hint_ne : (interior (K ∩ Metric.closedBall (0 : E) R')).Nonempty := by
        refine ⟨z, ?_⟩
        rw [interior_inter]
        exact ⟨hz_int, by rw [interior_closedBall (0 : E) hR'_pos.ne', Metric.mem_ball,
          dist_zero_right]; exact hz_lt_R'⟩
      let KB : ConvexBody E :=
        ⟨K ∩ Metric.closedBall (0 : E) R', hK.convex.inter (convex_closedBall 0 R'),
          (isCompact_closedBall 0 R').inter_left hK.isClosed,
          ⟨z, interior_subset hz_int,
            Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz_lt_R'.le)⟩⟩
      let BB : ConvexBody E :=
        ⟨Metric.closedBall (0 : E) R', convex_closedBall 0 R',
          isCompact_closedBall 0 R', ⟨0, Metric.mem_closedBall_self hR'_pos.le⟩⟩
      have hmeas_shell : μHE[Module.finrank ℝ E - 1] (shell k) ≤
          ENNReal.ofReal (R' ^ (Module.finrank ℝ E - 1)) *
            μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) := by
        calc μHE[Module.finrank ℝ E - 1] (shell k)
            ≤ μHE[Module.finrank ℝ E - 1] (frontier (K ∩ Metric.closedBall (0 : E) R')) :=
              measure_mono hshell_sub_fr
          _ ≤ μHE[Module.finrank ℝ E - 1] (frontier (Metric.closedBall (0 : E) R')) :=
              euclideanHausdorffMeasure_frontier_mono (A := KB) (B := BB)
                Set.inter_subset_right hint_ne
          _ = μHE[Module.finrank ℝ E - 1] (R' • Metric.sphere (0 : E) 1) := by
              rw [frontier_closedBall (0 : E) hR'_pos.ne']
              congr 1; ext y
              simp only [Metric.mem_sphere, dist_zero_right, Set.mem_smul_set]
              refine ⟨fun hy ↦ ⟨R'⁻¹ • y, ?_, smul_inv_smul₀ hR'_pos.ne' y⟩, ?_⟩
              · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR'_pos.le), hy,
                  inv_mul_cancel₀ hR'_pos.ne']
              · rintro ⟨w, hw, rfl⟩
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR'_pos), hw, mul_one]
          _ = ENNReal.ofReal (R' ^ (Module.finrank ℝ E - 1)) *
                μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) := by
              rw [euclideanHausdorffMeasure_smul_pos (Module.finrank ℝ E - 1) hR'_pos,
                ENNReal.ofReal_pow hR'_pos.le]
      have hsh_meas : MeasurableSet (shell k) :=
        ((isClosed_frontier.measurableSet.inter isOpen_interior.measurableSet).inter
          isClosed_closedBall.measurableSet).diff isOpen_ball.measurableSet
      calc ∫⁻ y in shell k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E - 1]
          ≤ ∫⁻ _ in shell k, ENNReal.ofReal (M * ((2 : ℝ) ^ k * b) ^ (-q))
              ∂μHE[Module.finrank ℝ E - 1] :=
            setLIntegral_mono' hsh_meas hΘ_shell
        _ = ENNReal.ofReal (M * ((2 : ℝ) ^ k * b) ^ (-q)) *
              μHE[Module.finrank ℝ E - 1] (shell k) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ k * b) ^ (-q)) *
              (ENNReal.ofReal (R' ^ (Module.finrank ℝ E - 1)) *
                μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1)) :=
            mul_le_mul_right hmeas_shell _
        _ = (ENNReal.ofReal (M * ((2 : ℝ) ^ k * b) ^ (-q)) *
              ENNReal.ofReal (R' ^ (Module.finrank ℝ E - 1))) *
              μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) := by
            rw [mul_assoc]
        _ = C₀ * ENNReal.ofReal (r ^ k) := by
            have hlhs : (ENNReal.ofReal (M * ((2 : ℝ) ^ k * b) ^ (-q)) *
                ENNReal.ofReal (R' ^ (Module.finrank ℝ E - 1))) *
                μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) =
              ENNReal.ofReal (M * ((2 : ℝ) ^ k * b) ^ (-q) * R' ^ (Module.finrank ℝ E - 1)) *
                μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
            rw [hlhs]
            dsimp [C₀]
            rw [mul_right_comm
                (ENNReal.ofReal (M * b ^ (-q) * (α * 2 * b) ^ (Module.finrank ℝ E - 1))),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [R', R, r]
            rw [Real.mul_rpow (pow_nonneg zero_le_two _) hb_pos.le,
              ← Real.rpow_natCast (2 : ℝ) k,
              ← Real.rpow_mul zero_le_two,
              show (α * ((2 : ℝ) ^ (k + 1) * b)) ^ (Module.finrank ℝ E - 1) =
                ((2 : ℝ) ^ k) ^ (Module.finrank ℝ E - 1) *
                  (α * 2 * b) ^ (Module.finrank ℝ E - 1) by
                rw [pow_succ', ← mul_pow]; congr 1; ring,
              ← Real.rpow_natCast ((2 : ℝ) ^ k) (Module.finrank ℝ E - 1),
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1 - q)) k,
              ← Real.rpow_mul zero_le_two]
            have h1 : (2 : ℝ) ^ ((k : ℝ) * (-q)) * (2 : ℝ) ^ ((k : ℝ) * ↑(Module.finrank ℝ E - 1)) =
                (2 : ℝ) ^ (((Module.finrank ℝ E : ℝ) - 1 - q) * (k : ℝ)) := by
              rw [← Real.rpow_add zero_lt_two, Nat.cast_sub hn, Nat.cast_one]
              congr 1; ring
            congr 1
            calc M * ((2 : ℝ) ^ ((k : ℝ) * (-q)) * b ^ (-q)) *
                    ((2 : ℝ) ^ ((k : ℝ) * ↑(Module.finrank ℝ E - 1)) *
                      (α * 2 * b) ^ (Module.finrank ℝ E - 1))
                = M * b ^ (-q) * (α * 2 * b) ^ (Module.finrank ℝ E - 1) *
                    ((2 : ℝ) ^ ((k : ℝ) * (-q)) *
                      (2 : ℝ) ^ ((k : ℝ) * ↑(Module.finrank ℝ E - 1))) := by
                  ring
              _ = M * b ^ (-q) * (α * 2 * b) ^ (Module.finrank ℝ E - 1) *
                    (2 : ℝ) ^ (((Module.finrank ℝ E : ℝ) - 1 - q) * (k : ℝ)) := by
                  rw [h1]
    calc ∫⁻ y in innerFrontier C K, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E - 1]
        ≤ ∫⁻ y in ⋃ k : ℕ, shell k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E - 1] :=
          lintegral_mono_set hcover
      _ ≤ ∑' k : ℕ, ∫⁻ y in shell k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E - 1] :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, C₀ * ENNReal.ofReal (r ^ k) :=
          tsum_le_tsum hshell_bound
      _ = C₀ * ∑' k : ℕ, ENNReal.ofReal (r ^ k) := ENNReal.tsum_mul_left
      _ = C₀ * ∑' k : ℕ, (ENNReal.ofReal r) ^ k := by
          congr 1; refine tsum_congr fun k ↦ ?_
          rw [ENNReal.ofReal_pow hr_nonneg]
      _ = C₀ * (1 - ENNReal.ofReal r)⁻¹ := by
          rw [ENNReal.tsum_geometric]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ ?_
          · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsp_lt_top
          · rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
            exact ENNReal.ofReal_lt_one.mpr hr_lt_one

/-- **Lemma 5 (`\label{L3.5}`, Bochner `integral` form)**: for any $C$-pseudo-cone `K`,
weight density `Θ` of degree `-q` (`IsWeightDensity C q Θ`), and measurable
`s : Set (omegaDualCone C)`,
$$V_K^\Theta(s) = \frac{1}{n - q} \int_s \overline{h}_K(u)\,S_{n-1}^\Theta(K, \mathrm{d}u).$$ -/
theorem weightedConeVolumeMeasure_eq_div_integral {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    (weightedConeVolumeMeasure C K Θ s).toReal =
      ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
        ∫ u in s, absPseudoSupportFun K u.1 ∂weightedSurfaceAreaMeasure C K Θ := by
  have : IsFiniteMeasure (weightedSurfaceAreaMeasure C K Θ) :=
    isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint hK hΘ
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  rw [weightedConeVolumeMeasure_eq_div_lintegral hsal hint hK hΘ hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hnq_pos.le)]
  congr 1
  have hcont : Continuous (fun u : omegaDualCone C ↦ absPseudoSupportFun K u.1) :=
    (continuousOn_absPseudoSupportFun hK.nonempty hK.subset).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      fun u ↦ u.2
  have hbound_K : ∀ u : omegaDualCone C, absPseudoSupportFun K u.1 ≤ pseudoConeDist K := by
    intro u
    obtain ⟨z, hzK, hznorm, _⟩ := hK.isPseudoCone.exists_norm_eq_pseudoConeDist
    have hle_neg : absPseudoSupportFun K u.1 ≤ -⟪z, u.1⟫ := by
      rw [absPseudoSupportFun_def, pseudoSupportFun_def, neg_le]
      exact le_csSup (bddAbove_inner_image_of_mem_polarCone hK.subset
        (interior_subset u.2 : u.1.1 ∈ (polarCone C : Set E)))
        ⟨z, hzK, by simp [real_inner_comm]⟩
    calc absPseudoSupportFun K u.1
        ≤ -⟪z, u.1⟫ := hle_neg
      _ ≤ |⟪z, u.1⟫| := neg_le_abs _
      _ ≤ ‖z‖ * ‖(u.1 : E)‖ := abs_real_inner_le_norm z u.1
      _ = pseudoConeDist K := by rw [hznorm, mem_sphere_zero_iff_norm.mp u.1.2, mul_one]
  have hint_g : IntegrableOn (fun u : omegaDualCone C ↦ absPseudoSupportFun K u.1) s
      (weightedSurfaceAreaMeasure C K Θ) :=
    ((integrable_const (pseudoConeDist K)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (absPseudoSupportFun_pos hK u.2).le]
        exact hbound_K u)).integrableOn
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun u ↦ (absPseudoSupportFun_pos hK u.2).le)
    hint_g.aestronglyMeasurable]

/-- **Lemma 6 (`\label{L3.6a}`, part 2)**: for every $C$-pseudo-cone `K` and weight density `Θ`,
the $\Theta$-weighted cone-volume measure $V_K^\Theta$ is finite. -/
theorem isFiniteMeasure_weightedConeVolumeMeasure {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    IsFiniteMeasure (weightedConeVolumeMeasure C K Θ) := by
  have : IsFiniteMeasure (weightedSurfaceAreaMeasure C K Θ) :=
    isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint hK hΘ
  have hn : 1 ≤ Module.finrank ℝ E := finrank_ge_one_of_isCPseudoCone hK
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  constructor
  rw [weightedConeVolumeMeasure_eq_div_lintegral hsal hint hK hΘ MeasurableSet.univ]
  have hbound : ∀ u : omegaDualCone C,
      ENNReal.ofReal (absPseudoSupportFun K u.1) ≤ ENNReal.ofReal (pseudoConeDist K) := by
    intro u
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨z, hzK, hznorm, _⟩ := hK.isPseudoCone.exists_norm_eq_pseudoConeDist
    have hle_neg : absPseudoSupportFun K u.1 ≤ -⟪z, u.1⟫ := by
      rw [absPseudoSupportFun_def, pseudoSupportFun_def, neg_le]
      exact le_csSup (bddAbove_inner_image_of_mem_polarCone hK.subset
        (interior_subset u.2 : u.1.1 ∈ (polarCone C : Set E)))
        ⟨z, hzK, by simp [real_inner_comm]⟩
    calc absPseudoSupportFun K u.1
        ≤ -⟪z, u.1⟫ := hle_neg
      _ ≤ |⟪z, u.1⟫| := neg_le_abs _
      _ ≤ ‖z‖ * ‖(u.1 : E)‖ := abs_real_inner_le_norm z u.1
      _ = pseudoConeDist K := by rw [hznorm, mem_sphere_zero_iff_norm.mp u.1.2, mul_one]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc ∫⁻ u in Set.univ, ENNReal.ofReal (absPseudoSupportFun K u.1)
        ∂weightedSurfaceAreaMeasure C K Θ
      ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (pseudoConeDist K)
          ∂weightedSurfaceAreaMeasure C K Θ :=
        setLIntegral_mono' MeasurableSet.univ fun u _ ↦ hbound u
    _ = ENNReal.ofReal (pseudoConeDist K) *
          weightedSurfaceAreaMeasure C K Θ Set.univ := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end WeightedProperties

end Papers.arxiv_2407_05095
